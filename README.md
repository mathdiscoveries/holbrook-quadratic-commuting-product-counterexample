# Counterexample to Holbrook's commuting-product inequality for quadratic operators

Standalone pure-kernel Lean 4 + Mathlib formalization refuting the open question of Hwa-Long Gau and Pei Yuan Wu (*Excursions in Numerical Ranges*, *Bull. Inst. Math. Acad. Sin. (N.S.)* **9** (2014), No. 3, Section 4, p. 364): whether the commuting-product numerical radius inequality

$$w(AB) \le \|A\|\, w(B)$$

holds for every quadratic operator $A$ (satisfying $(A - \lambda_1 I)(A - \lambda_2 I) = 0$) and every operator $B$ commuting with $A$.

> **Authorship & Review Notice:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Main Result

Consider the explicit $4 \times 4$ commuting integer matrices

$$A = 20 I_4 + 9 (J_2 \otimes I_2) = \begin{pmatrix} 20 & 0 & 9 & 0 \\ 0 & 20 & 0 & 9 \\ 0 & 0 & 20 & 0 \\ 0 & 0 & 0 & 20 \end{pmatrix}, \qquad B = \begin{pmatrix} -4 & 15 & -4 & 5 \\ -1 & 7 & -1 & 0 \\ 0 & 0 & -4 & 15 \\ 0 & 0 & -1 & 7 \end{pmatrix}.$$

1. $AB = BA$ and $(A - 20 I_4)^2 = 0$ (so $A$ is quadratic).
2. $\|A\| = 25$ exactly (singular values $25, 25, 16, 16$; attained at the unit vector $(4, 0, 5, 0)/\sqrt{41}$).
3. $w(B) \le 11$ (certified via an exact rational $8 \times 8$ Ando dilation $M = L D L^T$ with positive diagonal $D$; numerically $w(B) \approx 10.949802$).
4. $w(AB) \ge 28890/105 = 1926/7 \approx 275.142857 > 275 = 25 \cdot 11$ (the unit vector $x_0 = (4, 6, 2, 7)/\sqrt{105}$ gives $x_0^* (AB) x_0 = 1926/7$ as a lower bound, numerically $w(AB) \approx 275.694703$).
5. Therefore $w(AB) / (\|A\|\, w(B)) \ge 1926/1925 > 1$ (numerically $\approx 1.007122$).
6. By direct-sum embedding $(A \oplus 20 I_{n-4},\, B \oplus 0_{n-4})$, the inequality fails in every finite dimension $n \ge 4$. Since it is known to hold for $n \le 2$, the only remaining finite dimension is $n = 3$.

## Compared Theorems (`Challenge.lean` / `Solution.lean`)

All 4 compared theorems are proved unconditionally in pure-kernel Lean 4 (`0 sorry` outside `Challenge.lean`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only):

- `HolbrookQuadraticCounterexample.not_holbrook_commuting_product_quadratic`
- `HolbrookQuadraticCounterexample.witness_refutes_holbrook_quadratic`
- `HolbrookQuadraticCounterexample.holbrook_quadratic_ratio_exceeds`
- `HolbrookQuadraticCounterexample.holbrook_quadratic_fails_for_all_dim_ge_four`

## Building & Verification

```bash
lake build HolbrookQuadraticCounterexample Challenge Solution \
  HolbrookQuadraticCounterexample.Sanity HolbrookQuadraticCounterexample.Verify
```

## Prior Work and Antecedents

- John A. R. Holbrook, *Multiplicative properties of the numerical radius in operator theory*, *J. Reine Angew. Math.* **237** (1969), 166–174, `doi:10.1515/crll.1969.237.166` (`Zbl 0176.43502`): posed the commuting-product numerical radius conjecture, established the sharp constants $4$ (general) and $2$ (commuting) in $w(AB) \le C\,w(A)\,w(B)$, and proved the doubly commuting / normal case.
- Tsuyoshi Ando, [*Structure of operators with numerical radius one*](https://acta.bibl.u-szeged.hu/14381/1/math_034_011-015.pdf), *Acta Sci. Math. (Szeged)* **34** (1973), 11–15. Theorem 1 characterizes $w(T) \le 1$ by factorization. Its proof relates the factors to a positive block matrix on pp. 13–14. For $r \ge 0$, a direct phase argument independently proves sufficiency of the block criterion for $w(B) \le r$ in `Main.lean` for real 4 × 4 blocks tested on complex vectors and in the companion preprint for complex blocks of arbitrary finite size.
- Kazuyoshi Okubo and Tsuyoshi Ando, *Operator radii of commuting products*, *Proc. Amer. Math. Soc.* **56** (1976), 203–210, `doi:10.1090/s0002-9939-1976-0405132-6`: records Crabb's general commuting upper bound $w(AB) \le (\sqrt{2 + 2\sqrt{3}}/2)\,\|A\|\,w(B) \approx 1.1688\,\|A\|\,w(B)$.
- Vladimír Müller, *The numerical radius of a commuting product*, *Michigan Math. J.* **35** (1988), 255–260, `doi:10.1307/mmj/1029003752` (`Zbl 0692.47004`): first counterexample for general commuting operators ($12$-dimensional, $c > 1.01$).
- Kenneth R. Davidson and John A. R. Holbrook, *Numerical radii of zero-one matrices*, *Michigan Math. J.* **35** (1988), 261–267, `doi:10.1307/mmj/1029003753` (`Zbl 0692.47005`): elementary $9 \times 9$ zero-one counterexample giving $c \ge 1/\cos(\pi/10) \approx 1.0515$, and cubic nilpotent counterexample breaking $w(AB) \le w(A)\|B\|$.
- John A. R. Holbrook, *Inequalities of von Neumann type for small matrices*, in *Function Spaces* (K. Jarosz, ed.), Marcel Dekker, New York (1992), 189–193. The [CRC Press reissue](https://doi.org/10.1201/9781003066804-17) is dated 2020, pp. 189–194. Holbrook proved $w(AB) \le w(A)w(B) \le \|A\|\,w(B)$ for all commuting $2 \times 2$ matrices.
- Shu-Hsien Tso and Pei Yuan Wu, *Matricial ranges of quadratic operators*, *Rocky Mountain J. Math.* **29** (1999), no. 3, 1139–1152, `doi:10.1216/rmjm/1181071625`: unitary canonical model for quadratic operators.
- Hwa-Long Gau, Chin-Ying Huang, and Pei Yuan Wu, *Numerical radius inequalities for square-zero and idempotent operators*, *Oper. Matrices* **2** (2008), no. 1, 137–141, `doi:10.7153/oam-02-08`: posed the quadratic-operator open question on p. 137, proved the affirmative special cases $A^2 = 0$ (Proposition 2) and $A^2 = A$ (Theorem 3), and noted D. K. M. Rao's 1993 $A^2 = aI$ result (*Rev. Colombiana Mat.* **27** (1993), 231–233) in Remark (3).
- Pei Yuan Wu, Hwa-Long Gau, and Ming-Cheng Tsai, *Numerical radius inequality for $C_0$ contractions*, *Linear Algebra Appl.* **430** (2009), no. 5–6, 1509–1516, `doi:10.1016/j.laa.2007.11.017` (`Zbl 1157.47005`): proved the companion inequality $w(AB) \le w(A)\|B\|$ for every quadratic operator $A$ and commuting $B$ (Theorem 4.7 of Gau and Wu 2014).
- John A. R. Holbrook and Jean-Pierre Schoch, *Theory vs. Experiment: Multiplicative Inequalities for the Numerical Radius of Commuting Matrices*, *Oper. Theory Adv. Appl.* **202**, Birkhäuser (2010), 273–284, `doi:10.1007/978-3-0346-0158-0_14`: general (non-quadratic) $3 \times 3$ commuting counterexamples (as reported in Gau and Wu 2014, p. 363).
- Hwa-Long Gau and Pei Yuan Wu, *Excursions in numerical ranges*, *Bull. Inst. Math. Acad. Sin. (N.S.)* **9** (2014), no. 3, 351–370 (`Zbl 1302.15026`, `https://www.math.sinica.edu.tw/bulletins/20143/2014303.pdf`): Section 4 surveys Holbrook's conjecture (Theorems 4.1–4.9) and reiterates on p. 364 the open question whether $w(AB) \le \|A\|\,w(B)$ holds for quadratic $A$ and commuting $B$.
- Pei Yuan Wu and Hwa-Long Gau, *Numerical Ranges of Hilbert Space Operators*, Cambridge University Press (2021), `doi:10.1017/9781108782296` (`Zbl 1506.47002`).
- Amit Kumar, Khole Timothy Poumai, and S. K. Kaushik, *Operator radii of commuting products*, *Operators and Matrices* **19** (2025), no. 1, 85–100, `doi:10.7153/oam-2025-19-06` (Theorem 2.1 gives $c \le 1.1396023296$ for commuting products).
- Lluís Eriksson, *The Exact Commuting Numerical Radius Constant Is sqrt(5)/2*, unrefereed Zenodo preprint (2026), `doi:10.5281/zenodo.25161298` (unrestricted commuting operators, using non-quadratic witnesses with three independent orbit vectors).
- Pintu Bhunia and Rukaya Majeed, *Refined numerical radius estimates and Euclidean operator radius*, `arXiv:2603.03962` (2026) (operator-dependent bounds for numerical radii and generalized commutators, Corollaries 3.7–3.8).

## License

Apache 2.0 (see `LICENSE`).

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` lists shipped files whose bytes differ from those digests: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones. Where there is a folder `paper/`, its own `README.md` names the files there that are copies.
