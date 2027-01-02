# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic pure-stdlib exact computation script for the 4x4 Holbrook commuting-product counterexample for quadratic operators. | Sections 3, 4, 5 | 1 s |
| `paper/figures/make_figures.py` | Generate publication-grade 300-DPI figures for `holbrook-quadratic-commuting-product-counterexample`. | Section 5 | 2 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. The `numbers.json` that they gave is the copy here, not the original that Checksums names beside it. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

`compute.py` looks for the Lean files in a folder `lean`. Before you start it, run `ln -s .. lean` in `paper/`.

These files belong to the edition 2027-01-01-v6 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2027-01-01-v8 -->

## Checksums

`SHA256SUMS` covers the files that were laid into this folder and its subfolders for the paper, except this `README.md` and `SHA256SUMS` itself. A file here that it does not list comes with the Lean package. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `8e99d3e278f928d54c60e493dba6428c064e05eb55923fe45a58815ad36dc7e2`; of this copy: `5a950080a6f2e90775d5023dcb24d70d8027af792adbf2306724088631bdb4d0`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and where no path is given the output goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `f245cd8dc8f3f65e4d49bec20a572a6dde5f5c840217ad704ec00c9a5c02dfe7`; of this copy: `98db0bd859e653e80484ee9a2eed72885645221265d69d22ad8dcecf7737f99f`.
