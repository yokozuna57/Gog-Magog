# Lean verification record — English translation

[Original Japanese record](verification-ja.txt) · [Repository](../README.md)

This is a translation of the archived verification record, **not a new build log**. The release packaging check independently reproduced the recorded digest.

- Lean 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release.
- Lake 5.0.0-6caaee8, Lean 4.19.0.
- mathlib v4.19.0, revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` pinned in the manifest.

The default Lake target was built from an empty project build directory. The external dependency packages used the local mathlib cache for Lean 4.19.0. No previous project .olean files were loaded. The --packages argument mapped the external dependencies in the included manifest to their local locations. For normal installation, see the README.

```text
$ lake --packages=<local-dependencies.json> build
✔ [2470/2473] Built GogMagog.TW10FirstPartner
✔ [2471/2473] Built GogMagog.Krattenthaler
✔ [2472/2473] Built GogMagog
Build completed successfully.

$ lake --packages=<local-dependencies.json> env lean Audit.lean
'GogMagog.krattenthaler' depends on axioms: [propext, Classical.choice, Quot.sound]
'GogMagog.gog_magog_card' depends on axioms: [propext, Classical.choice, Quot.sound]
Checked 286 source modules. All 1793 explicitly declared theorems and lemmas occur in the project dependency closure of the two public results.
```

The public entry point was also checked by saving the examples in the README as Reader.lean, with the following two additional commands:

```lean
#print axioms GogMagog.gog_magog_card
#print axioms GogMagog.krattenthaler
```

```text
$ lake --packages=<local-dependencies.json> env lean --trust=0 Reader.lean
'GogMagog.gog_magog_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'GogMagog.krattenthaler' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Exit code 0.

In a second independent empty build directory, Lean was invoked directly in module import order. All 286 proof modules, the public entry point and Audit.lean (288 files in total) exited with code 0. The three audit output lines agreed with those above.

The count covers all .lean files under GogMagog/: the older version contained 395 modules and 2,687 explicit theorem/lemma declarations; the compact version contains 286 modules and 1,793 explicit declarations.

The SHA-256 digest of the 288 Lean source files and 3 configuration files, using relative UTF-8 path order and concatenating each path, a NUL byte, the file content, and a NUL byte, is

```text
54e2e713fe7e6f9a6d1c272a05904d6f5cab1b015071a004b05e7ef11992220a
```

Run `python3 scripts/check_source_hash.py` to compare the packaged copy with this digest.
