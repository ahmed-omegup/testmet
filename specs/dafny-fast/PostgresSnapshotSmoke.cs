using FastPostgresPlugin;
using FastServicePlugins;
using Npgsql;

internal static class PostgresSnapshotSmoke
{
    private sealed class FailingSource : SnapshotSource
    {
        public _ISnapshotResult ReadSnapshot() =>
            SnapshotResult.create_SnapshotError(Dafny.Sequence<Dafny.Rune>.UnicodeFromString("unavailable"));
    }

    private static void Check(bool condition, string message)
    {
        if (!condition) throw new InvalidOperationException(message);
    }

    private static async Task Main()
    {
        var connectionString = Environment.GetEnvironmentVariable("POSTGRES_TEST_CONNECTION")
            ?? throw new InvalidOperationException("POSTGRES_TEST_CONNECTION is required.");
        await using var dataSource = NpgsqlDataSource.Create(connectionString);
        await using var connection = await dataSource.OpenConnectionAsync();

        async Task Execute(string sql)
        {
            await using var command = new NpgsqlCommand(sql, connection);
            await command.ExecuteNonQueryAsync();
        }

        // The caller must provide an empty, disposable database.
        await Execute("CREATE TABLE public.docs (id bigint NOT NULL, score integer NOT NULL)");
        var emptySource = await PostgresSnapshotSource.CreateAsync(dataSource);
        FastServiceBootstrap.__default.Initialize(emptySource, 0, out var emptySnapshot, out var emptyEngine);
        Check(emptySnapshot.is_SnapshotOk && emptySnapshot.dtor_documents.Count == 0 && emptyEngine != null,
            "empty snapshot initialization");
        ArgumentNullException.ThrowIfNull(emptyEngine);
        emptyEngine.Lookup(9, out var emptyFound, out _);
        Check(!emptyFound, "empty engine must have no documents");

        await Execute("INSERT INTO public.docs (id, score) VALUES (9, 40), (-2, -10)");

        var source = await PostgresSnapshotSource.CreateAsync(dataSource);
        var framework = new Framework();
        framework.__ctor(source);
        var snapshot = framework.ReadInitialDocuments();
        Check(snapshot.is_SnapshotOk && snapshot.dtor_documents.Count == 2, "snapshot size");
        Check(snapshot.dtor_documents.Select(0).dtor_id == -2 &&
              snapshot.dtor_documents.Select(0).dtor_score == -10, "first row");
        Check(snapshot.dtor_documents.Select(1).dtor_id == 9 &&
              snapshot.dtor_documents.Select(1).dtor_score == 40, "second row");

        FastServiceBootstrap.__default.Initialize(source, 2, out var initializedSnapshot, out var engine);
        Check(initializedSnapshot.Equals(snapshot) && engine != null, "engine initialization");
        ArgumentNullException.ThrowIfNull(engine);
        engine.Lookup(-2, out var firstFound, out var firstScore);
        engine.Lookup(9, out var secondFound, out var secondScore);
        engine.Lookup(42, out var missingFound, out _);
        Check(firstFound && firstScore == -10 && secondFound && secondScore == 40 && !missingFound,
            "engine must contain exactly the captured documents");

        FastServiceBootstrap.__default.Initialize(new FailingSource(), 2, out var failure, out var failedEngine);
        Check(failure.is_SnapshotError && failedEngine == null, "snapshot failure must not create an engine");

        await Execute("UPDATE public.docs SET score = 55 WHERE id = 9");
        var repeated = framework.ReadInitialDocuments();
        Check(repeated.Equals(snapshot), "the injected snapshot must remain stable");
        var freshSource = await PostgresSnapshotSource.CreateAsync(dataSource);
        Check(freshSource.ReadSnapshot().dtor_documents.Select(1).dtor_score == 55,
            "a newly created plugin must capture a new snapshot");

        await Execute("INSERT INTO public.docs (id, score) VALUES (9, 60)");
        try
        {
            await PostgresSnapshotSource.CreateAsync(dataSource);
            throw new InvalidOperationException("duplicate IDs must be rejected");
        }
        catch (InvalidDataException)
        {
        }
        await Execute("DELETE FROM public.docs WHERE score = 60");
        await Execute("ALTER TABLE public.docs ALTER COLUMN score DROP NOT NULL");
        await Execute("UPDATE public.docs SET score = NULL WHERE id = 9");
        try
        {
            await PostgresSnapshotSource.CreateAsync(dataSource);
            throw new InvalidOperationException("null scores must be rejected");
        }
        catch (InvalidDataException)
        {
        }
        await Execute("UPDATE public.docs SET score = 55 WHERE id = 9");
        await Execute("ALTER TABLE public.docs ALTER COLUMN score TYPE text USING score::text");
        try
        {
            await PostgresSnapshotSource.CreateAsync(dataSource);
            throw new InvalidOperationException("non-integer scores must be rejected");
        }
        catch (InvalidDataException)
        {
        }
        Console.WriteLine("PostgreSQL snapshot plugin smoke passed");
    }
}
