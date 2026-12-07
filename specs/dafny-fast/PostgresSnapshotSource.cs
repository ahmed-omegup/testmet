using System.Data;
using System.IO;
using System.Numerics;
using FastServicePlugins;
using Npgsql;

namespace FastPostgresPlugin;

// Host adapter: PostgreSQL and Npgsql are trusted to implement snapshot isolation.
public sealed class PostgresSnapshotSource : SnapshotSource
{
    private readonly Dafny.ISequence<_ISnapshotDocument> documents;

    private PostgresSnapshotSource(Dafny.ISequence<_ISnapshotDocument> documents)
    {
        this.documents = documents;
    }

    public static async Task<PostgresSnapshotSource> CreateAsync(
        NpgsqlDataSource dataSource, CancellationToken cancellationToken = default)
    {
        ArgumentNullException.ThrowIfNull(dataSource);
        await using var connection = await dataSource.OpenConnectionAsync(cancellationToken);
        await using var transaction = await connection.BeginTransactionAsync(
            IsolationLevel.RepeatableRead, cancellationToken);
        await using (var readOnly = new NpgsqlCommand("SET TRANSACTION READ ONLY", connection, transaction))
        {
            await readOnly.ExecuteNonQueryAsync(cancellationToken);
        }

        var rows = new List<_ISnapshotDocument>();
        var ids = new HashSet<BigInteger>();
        await using (var command = new NpgsqlCommand(
            "SELECT id, score FROM public.docs ORDER BY id", connection, transaction))
        await using (var reader = await command.ExecuteReaderAsync(cancellationToken))
        {
            while (await reader.ReadAsync(cancellationToken))
            {
                var id = ReadInteger(reader, 0);
                var score = ReadInteger(reader, 1);
                if (!ids.Add(id))
                    throw new InvalidDataException("PostgreSQL snapshot contains duplicate document IDs.");
                rows.Add(new SnapshotDocument(id, score));
            }
        }

        await transaction.CommitAsync(cancellationToken);
        return new PostgresSnapshotSource(
            Dafny.Sequence<_ISnapshotDocument>.FromArray(rows.ToArray()));
    }

    private static BigInteger ReadInteger(NpgsqlDataReader reader, int ordinal)
    {
        return reader.GetValue(ordinal) switch
        {
            short value => new BigInteger(value),
            int value => new BigInteger(value),
            long value => new BigInteger(value),
            _ => throw new InvalidDataException("Snapshot document IDs and scores must be non-null PostgreSQL integers.")
        };
    }

    public _ISnapshotResult ReadSnapshot()
    {
        return SnapshotResult.create_SnapshotOk(documents);
    }
}
