using System.Globalization;
using System.Security.Cryptography;

/// <summary>
/// The test vectors of EthLib (https://github.com/ethereum/EthLib, "formally verified Ethereum primitives, written
/// in Lean", CC0-1.0): the specification of leanSPHINCS and leanXMSS and the cases it publishes for them, directory
/// tests/cryptography. Data/EthLib/sphincs and Data/EthLib/xmss hold the files unchanged, at the EthLib commit that
/// each folder's COMMIT file names, as leanVM carries them at commit 324c10bd (its last one with leanXMSS in two
/// layers). Each folder's format.md files describe the cases.
/// </summary>
/// <remarks>
/// A case is a data.yaml of a fixed shape: "input:", indented "name: value" lines, and "output: value". A value is
/// a hexadecimal string in quotes, a decimal number, true, false, or null. A null output marks an input that
/// EthLib refuses: one of a wrong length.
/// </remarks>
internal static class EthLibCases
{
    internal sealed class Case(string name)
    {
        internal string Name { get; } = name;
        internal Dictionary<string, object?> Input { get; } = [];
        internal object? Output { get; set; }

        internal byte[] Bytes(string key) => (byte[])Input[key]!;
        internal ulong Number(string key) => (ulong)Input[key]!;
    }

    private static string Folder(string scheme) => Check.DataFile(Path.Combine("EthLib", scheme));

    /// <summary>The cases of one function of one scheme, by name.</summary>
    internal static List<Case> Read(string scheme, string handler)
    {
        var cases = new List<Case>();
        foreach (string directory in Directory.GetDirectories(Path.Combine(Folder(scheme), handler)).Order(StringComparer.Ordinal))
        {
            var c = new Case($"EthLib {scheme} {handler}/{Path.GetFileName(directory)}");
            string[] lines = File.ReadAllLines(Path.Combine(directory, "data.yaml"));
            bool hasOutput = false;
            if (lines.Length == 0 || lines[0] != "input:") throw new InvalidDataException($"{c.Name}: no input.");
            foreach (string line in lines.AsSpan(1))
            {
                if (line.Length == 0) continue;
                int colon = line.IndexOf(": ", StringComparison.Ordinal);
                if (colon < 0) throw new InvalidDataException($"{c.Name}: {line}");
                string key = line[..colon];
                object? value = Value(line[(colon + 2)..]);
                if (key.StartsWith("  ", StringComparison.Ordinal) && !hasOutput) c.Input[key.Trim()] = value;
                else if (key == "output" && !hasOutput)
                {
                    c.Output = value;
                    hasOutput = true;
                }
                else throw new InvalidDataException($"{c.Name}: {line}");
            }
            if (!hasOutput) throw new InvalidDataException($"{c.Name}: no output.");
            cases.Add(c);
        }
        return cases;
    }

    private static object? Value(string text) => text switch
    {
        "null" => null,
        "true" => true,
        "false" => false,
        _ when text.StartsWith("'0x", StringComparison.Ordinal) && text.EndsWith('\'') => Convert.FromHexString(text.AsSpan(3, text.Length - 4)),
        _ => ulong.Parse(text, NumberStyles.None, CultureInfo.InvariantCulture),
    };

    /// <summary>
    /// The files are the ones EthLib published: each case file has the SHA-256 that the folder's SHA256SUMS gives
    /// it, and the folder has no other case.
    /// </summary>
    internal static void Unchanged(string scheme, int expectedCases)
    {
        string folder = Folder(scheme);
        int listed = 0;
        foreach (string line in File.ReadAllLines(Path.Combine(folder, "SHA256SUMS")))
        {
            if (line.Length == 0 || line[0] == '#') continue;
            string[] parts = line.Split("  ", 2);
            byte[] content = File.ReadAllBytes(Path.Combine(folder, parts[1].Replace('/', Path.DirectorySeparatorChar)));
            Check.Equal(parts[0], Convert.ToHexStringLower(SHA256.HashData(content)), $"EthLib {scheme}: the file {parts[1]} is unchanged");
            listed++;
        }
        Check.Equal(expectedCases, listed, $"EthLib {scheme}: the number of listed cases");
        Check.Equal(expectedCases, Directory.GetFiles(folder, "data.yaml", SearchOption.AllDirectories).Length, $"EthLib {scheme}: the number of case files");
    }

    /// <summary>
    /// A function that returns bytes gives EthLib's bytes; for an input that EthLib refuses it throws an
    /// <see cref="ArgumentException"/>.
    /// </summary>
    internal static void SameBytes(Case c, Func<byte[]> run)
    {
        if (c.Output is byte[] expected) Check.Equal((ReadOnlySpan<byte>)expected, run(), c.Name);
        else Check.Throws<ArgumentException>(() => run(), c.Name);
    }

    /// <summary>
    /// A verification gives EthLib's answer. An input that EthLib refuses is not accepted: the library answers
    /// false or throws an <see cref="ArgumentException"/>, as the documentation of each function says.
    /// </summary>
    internal static void SameAnswer(Case c, Func<bool> verify)
    {
        if (c.Output is bool expected)
        {
            Check.Equal(expected, verify(), c.Name);
            return;
        }
        bool accepted;
        try { accepted = verify(); }
        catch (ArgumentException) { accepted = false; }
        Check.True(!accepted, c.Name);
    }
}
