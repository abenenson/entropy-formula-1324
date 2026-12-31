# An entropy formula for the growth rate of 1324-avoiding permutations

[![Lean CI](https://github.com/abenenson/entropy-formula-1324/actions/workflows/lean.yml/badge.svg)](https://github.com/abenenson/entropy-formula-1324/actions/workflows/lean.yml) [![Release](https://img.shields.io/github/v/release/abenenson/entropy-formula-1324)](https://github.com/abenenson/entropy-formula-1324/releases/latest)

**The logarithm of the growth rate of the permutations that avoid 1324 is the maximum of a difference of two entropy rates over an explicit class of stationary random words.**

Adam Benenson · [Paper (PDF)](paper/entropy-formula-1324.pdf) · [TeX source](paper/entropy-formula-1324.tex) · [Paper on Zenodo](https://doi.org/10.5281/zenodo.25804284) · [How the library is checked](docs/verification.md) · [Citation](CITATION.cff) · [Apache 2.0](LICENSE)

This repository has the paper and a proof of all its numbered results in Lean 4.

## The theorem

A permutation contains **1324** if it has four entries, read from left to right, that are ordered by size like 1, 3, 2, 4. They need not be adjacent. For example, **2 4 1 3 5** contains the pattern, because of the entries 2, 4, 3 and 5.

Let $a_n$ be the number of permutations of length $n$ that avoid this pattern. From $n=0$ on these numbers are $1,1,2,6,23,103,\ldots$ Their growth rate, also called the Stanley-Wilf limit of 1324, is $L=\lim_{n\to\infty}a_n^{1/n}$.

**Theorem 2.** The logarithm of the growth rate is

$$\log L=\max_P\lbrace 4h(P)-2h(Q)\rbrace .$$

Here $P$ ranges over the laws of the random words of Definition 1, $Q$ is the law that the two rows of the word share, and $h$ is the entropy rate. The maximum is attained.

In [Definition 1](paper/entropy-formula-1324.pdf#page=2), a stationary random word encodes an endless join, or interleaving, of an earlier and a later row. Each of its four letters is an open or a close in one of the rows and has probability one quarter. Two rules hold almost surely.

- **Grouping.** A change of row never leads into a close of the earlier row and never follows an open of the later row.
- **Closing.** Start at any open of the earlier row and read on until its matching close, if there is one. At every step before that close, the later row has had at least as many opens as closes since the start. This excludes the joins that would create a 1324.

For each row, condition on the initial letter belonging to that row. Keep it, delete all letters of the other row and read the opens and closes. The two rows must give the same law, and this law is $Q$.

The paper also proves

- an equivalent formula, as a maximum over feasible choices of nine functions (Theorem 22)
- that $L$ is the limit and the supremum of $\rho(N_m)^{1/m}$, where $\rho$ is the spectral radius and the matrix $N_m$ counts the legal joins of two forests on $m$ vertices each, with an explicit error bound (Corollary 17)
- the error bound $0 \le L-a_n^{1/n} \le 345 n^{-1/4}$ for every $n \ge 1$

The rate in the error bound is too slow for practical use. The paper does not improve the known bounds $11.359 \lt L \lt 11.97$, which are proved in [growth-1324](https://github.com/abenenson/growth-1324). The upper bound there starts from the entropy formula above.

## Read the statement in Lean

The [counting definitions](https://github.com/abenenson/growth-1324/blob/2bda31c5da9eb33e6c78e1cf5153615bfd308cd4/Growth1324/Statement.lean) specify the pattern and the number of avoiders.

### Theorem 2

Here is the statement of [`EntropyFormula1324.stationary_growth`](EntropyFormula1324/Attained.lean). Row 0 is the earlier row in the paper. The following snippets use `import EntropyFormula1324`.

```lean
open Filter Topology EntropyFormula1324

theorem stationary_growth :
    ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ (Growth1324.a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      IsGreatest ((fun P : RowLaw.Law 4 ↦ ProjectedEntropy.score P 0) '' {P | Admissible P})
        (Real.log L) := by
  exact EntropyFormula1324.stationary_growth
```

In [`Admissible`](EntropyFormula1324/RowLaw.lean), `badPair` detects a failure of grouping and `witness` a failure of closing. The last line requires the two rows to agree in law.

```lean
open EntropyFormula1324.RowLaw

def Admissible (P : Law 4) : Prop :=
  Stationary P ∧
  (∀ a, mass P (initialLetter a) = 1/4) ∧
  (∀ n, ∀ w : Word 4 n, badPair w → prob P w = 0) ∧
  (∀ n, ∀ w : Word 4 n, witness w → prob P w = 0) ∧
  Q P 0 = Q P 1
```

### Theorem 22

The [integral formulation](EntropyFormula1324/Statement.lean) defines the feasible functions and the set `values` of exponentiated scores. The maximum assertion is

```lean
def AttainedGrowth : Prop :=
  ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ (Growth1324.a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
    IsGreatest values L
```

[`EntropyFormula1324.attainedGrowth`](EntropyFormula1324/Attained.lean) proves this proposition. [EntropyFormula1324/RealScores.lean](EntropyFormula1324/RealScores.lean) proves the equality of the two sets of scores.

## Follow the proof

The proof uses the staircase of Bevan, Brignall, Elvey Price and Pantone in Gu's forest form. Section 1.3 of the paper describes related work.

1. [Theorem 2](EntropyFormula1324/Attained.lean) combines the [lower](EntropyFormula1324/StationaryLower.lean) and [upper](EntropyFormula1324/StationaryUpper.lean) inequalities to identify the maximum stationary score.
2. [Theorem 22](EntropyFormula1324/RealScores.lean) identifies the two sets of real scores. The [realization](EntropyFormula1324/Attained/Realization.lean) codes words by points of the unit interval and supplies two clocks, which record the position in each row as the word advances. The final proof of [attainment](EntropyFormula1324/Attained.lean) uses both.
3. The [finite bound](EntropyFormula1324/FiniteCorollary.lean) gives the estimate for each positive length, and [RootError.lean](EntropyFormula1324/RootError.lean) turns it into an error bound for the roots $a_n^{1/n}$.

The last table of the paper leads from each numbered result to its Lean name. Some worked examples of the paper are outside the formalization.

## Use the library

To use the result in another project, add this entry to `lakefile.toml`.

```toml
[[require]]
name = "EntropyFormula1324"
git = "https://github.com/abenenson/entropy-formula-1324.git"
rev = "v1.0.0"
```

Then import the library and check the theorem.

```lean
import EntropyFormula1324

example : EntropyFormula1324.AttainedGrowth := EntropyFormula1324.attainedGrowth
```

The library imports only `Growth1324.Statement` from [growth-1324 v1.1.0](https://doi.org/10.5281/zenodo.25758231), pinned by commit in [lakefile.toml](lakefile.toml). Both proofs use the same counting function `Growth1324.a`. That version proves $11 \lt L \lt 12$. The entropy formula uses neither those bounds nor the tables needed to prove them.

## Check it

The commit named in the paper holds the proof sources. To run the full check script, use the release tag `v1.0.0`.

The [toolchain](lean-toolchain) pins Lean 4.36.0. With Git, Bash, Python 3 and elan installed, run these commands from the root of a fresh clone.

```sh
lake exe cache get
lake build
bash scripts/check.sh
```

The build covers Theorems 2 and 22, Corollaries 15–17 and all other numbered results. [Verify.lean](Verify.lean) makes the build fail if any declaration in the 150 library modules depends on an axiom other than `propext`, `Classical.choice` or `Quot.sound`. The [script](scripts/check.sh) checks the 61 axiom reports in table order. The proofs do not depend on the scripts.

The separate comparison covers only Theorems 2 and 22. It checks both in full, including equality of the score sets. [Challenge.lean](Challenge.lean) imports only Mathlib and gives the definitions and three statements in the `EntropyFormula` namespace. It is outside the default build and leaves the three proofs as placeholders. [EntropyFormula1324/Comparison.lean](EntropyFormula1324/Comparison.lean) proves the same statements from the library.

Run the comparison with Lean 4.36.0 on Linux with bubblewrap and user namespaces enabled.

```sh
lake comparator --paranoid
```

All six checkers accepted the three proofs in the comparison.

We exported the full library with Lean 4.36.0. We ran the six checkers bundled with Lean 4.37.1 one at a time in a sandbox. All six accepted the 2.35 GiB export. Peak memory for the largest job, including the hash check, was about 6.1 GiB.

[Full verification commands and results](docs/verification.md)

DigiCert and FreeTSA timestamped a list of SHA-256 digests of the release files on 30 December 2026. The list, the signatures and the commands that check them are in [timestamps](timestamps/README.md).

## Citation and licence

To cite the paper or the library, see [`CITATION.cff`](CITATION.cff). The [software archive](https://doi.org/10.5281/zenodo.25804196) has a DOI of its own. The licence is Apache 2.0, see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).
