# Checking the full library

After [building the library](../README.md#check-it), export it from the repository root with Lean 4.36.0.

```sh
lake env leanexport EntropyFormula1324 Verify > library.jsonl
```

`library.jsonl` · 2524632699 bytes · SHA-256 `8b20484ae4b49dd88f476a275bbeebae16e0f88b427ff32d67c81251984a80eb`

Lean 4.37.1 includes a [fix for a memory problem of nanoda on large exports](https://github.com/ammkrn/nanoda_lib/issues/44).

Install that toolchain separately so the project stays on Lean 4.36.0.

```sh
elan toolchain install leanprover/lean4:v4.37.1
```

Save this configuration as `kernel.json` beside the export.

```json
{
  "use_stdin": false,
  "export_file_path": "library.jsonl",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": false,
  "num_threads": 4,
  "nat_extension": true,
  "string_extension": true
}
```

We ran the six executables from the Lean 4.37.1 `bin` directory one at a time in a bubblewrap sandbox. The commands below use paths relative to the export directory.

```sh
leanchecker-paranoid --silent --from-export library.jsonl
lean4lean --import library.jsonl
nanoda_bin kernel.json
con-leche library.jsonl
con-ron library.jsonl
leanchecker --silent --from-export library.jsonl
```

We used x86-64 Linux with 16 cores and 32 hardware threads. Time and peak memory were measured for the whole job, including the hash check. Memory is rounded down to whole MiB.

| Checker | Seconds | Peak memory (MiB) | Result |
| --- | ---: | ---: | --- |
| `leanchecker-paranoid` | 339 | 4503 | Accepted |
| `lean4lean` | 471 | 4948 | Accepted |
| `nanoda_bin` | 63 | 6230 | Accepted |
| `con-leche` | 15 | 2883 | Accepted |
| `con-ron` | 21 | 2666 | Accepted |
| `leanchecker` | 286 | 3558 | Accepted |

nanoda reports `Skipped exported but unpermitted axioms ["sorryAx"]` because the export includes Lean’s own declaration of `sorryAx`, which no declaration in this library uses.

`elan run leanprover/lean4:v4.37.1 lake check --paranoid --from-export library.jsonl` runs the same six checkers in one command. All six accepted the export in this combined run. It took 1250 seconds and peaked at 7218 MiB. Both this command and `lake comparator --paranoid` require Linux with bubblewrap and user namespaces enabled.

The export file alone does not establish which commit produced it. To check a particular commit, build it and make your own export.
