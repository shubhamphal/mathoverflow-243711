# Approximation of Monotone Sequences in von Neumann Algebras by Countably Decomposable Subalgebras (MathOverflow 243711)

Complete, self-contained Lean 4 disproof and sharp commutativity dichotomy for
[MathOverflow question 243711](https://mathoverflow.net/questions/243711) (*"Countably decomposable
von Neumann algebras"*, posed by Nik Weaver on July 5, 2016; edited July 8, 2016), together with a
standalone AMS LaTeX paper.

## Main Results

A von Neumann algebra $M \subseteq B(H)$ is *countably decomposable* (or *$\sigma$-finite*;
`Mathoverflow243711.CountablyDecomposable M`) if every set of pairwise orthogonal nonzero
self-adjoint projections in $M$ is countable. Nik Weaver asked whether, for every von Neumann
algebra $M$, every increasing sequence $(x_n)_{n \ge 0}$ of positive elements of $M$ converging
weak$^*$ (equivalently, in the weak operator topology) to $1$, and every $\varepsilon > 0$, there
exist a countably decomposable von Neumann subalgebra $M_0 \subseteq M$ and a sequence $(y_n)$ in
$M_0$ with $\|x_n - y_n\| \le \varepsilon$ for all $n$. We resolve this question in the negative and
establish the sharp commutativity dichotomy:

1. **`Mathoverflow243711.exists_vonNeumann_monotone_wot_one_not_approx`**: On
   $H = \ell^2(\{0, 1\}^{\mathbb{N}} \times \mathbb{N}, \mathbb{C})$ inside the
   Type $\mathrm{I}_\infty$ block-diagonal von Neumann algebra
   $M = \{Q_\omega : \omega \in \{0, 1\}^{\mathbb{N}}\}' \cong
   \ell^\infty(\{0, 1\}^{\mathbb{N}}, B(\ell^2(\mathbb{N}, \mathbb{C})))$, an explicit four-step
   noncommuting rank-one ladder $0 \le x_n \le x_{n+1} \le 1$ increases strongly (hence weakly and
   weak$^*$) to $1$, yet for every $\varepsilon \le 1/64$, every von Neumann subalgebra
   $M_0 \subseteq M$ containing a sequence $(y_n)$ with $\sup_n \|x_n - y_n\| \le \varepsilon$
   contains a continuum $\{z_\omega : \omega \in \{0, 1\}^{\mathbb{N}}\}$ of pairwise orthogonal
   nonzero self-adjoint projections and fails to be countably decomposable.
2. **`Mathoverflow243711.mathoverflow_243711`**: Unconditional negative answer to MathOverflow
   question 243711.
3. **`Mathoverflow243711.exists_countablyDecomposable_approx_of_commute`** &
   **`Mathoverflow243711.exists_countablyDecomposable_approx_of_commutative`**: Conversely, in every
   von Neumann algebra $M$ (arbitrary universe), whenever $(x_n)$ commutes pairwise (in particular,
   whenever $M$ is commutative), for every $\varepsilon > 0$ there exist a commutative countably
   decomposable von Neumann subalgebra $M_0 \subseteq M$ and an increasing sequence
   $0 \le y_n \le x_n$ in $M_0$ with $\sup_n \|x_n - y_n\| \le \varepsilon$.
4. **`Mathoverflow243711.exists_countablyDecomposable_approx_of_half_le`**: For every $M$, every
   monotone positive sequence $x_n \to 1$ in the weak operator topology, and every
   $\varepsilon \ge 1/2$, the scalar subalgebra $\{1\}'' \subseteq M$ and
   $y_n = \frac{1}{2} \cdot 1$ satisfy $\|x_n - y_n\| \le \varepsilon$.

All theorems use strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`,
zero custom axioms, zero `decide` tactic or `native_decide`, zero `maxHeartbeats` overrides) and
only three Mathlib imports (`Mathlib.Analysis.InnerProductSpace.Positive`,
`Mathlib.Analysis.VonNeumannAlgebra.Basic`, and `Mathlib.Analysis.InnerProductSpace.l2Space`).

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (94 lines).
- `Solution.lean` — re-exports `Mathoverflow243711` for mechanical verification by `lake comparator`.
- `Mathoverflow243711.lean` — complete self-contained Lean 4 formalization (3,933 lines).
- `paper/mathoverflow_243711.tex`, `paper/mathoverflow_243711.pdf` — standalone 9-page AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification (5 exported theorems).
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
