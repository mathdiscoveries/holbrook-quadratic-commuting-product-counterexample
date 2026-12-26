# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic pure-stdlib exact computation script for the 4x4 Holbrook commuting-product counterexample for quadratic operators. | Sections 3, 4, 5 | 1 s |
| `paper/figures/make_figures.py` | Generate publication-grade 300-DPI figures for `holbrook-quadratic-commuting-product-counterexample`. | Section 5 | 2 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

`compute.py` looks for the Lean files in a folder `lean`. Before you start it, run `ln -s .. lean` in `paper/`.

A folder that the paper names is here inside `paper/`: `figures/` is `paper/figures/`.

The paper also names files that are not here. Not complete, or not here at all: `figures/`.

These files belong to the edition 2026-12-21-v5 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `b464b1ca6ca70db69e837051db16bbbd103854fda69d1b380add8a54a1bdbaeb`; of this copy: `61ccf3b17fbdcdaf16c52e506624b98b21293acf3fb79668db5bad029f2bca2a`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `6ed4c98af6db0664427e4670d1ef631ee7724a4eecff6aac7a512e547d13d909`; of this copy: `3855edb38821d31d7aa7525c48513ba40e03f3e503b5572763d0d4b18cc09f99`.
