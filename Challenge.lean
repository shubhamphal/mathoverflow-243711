module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.VonNeumannAlgebra.Basic

@[expose] public section

namespace Mathoverflow243711

open Filter Topology
open scoped ComplexOrder

/-- A von Neumann algebra is countably decomposable if every family of pairwise orthogonal
nonzero self-adjoint projections in it is countable. -/
def CountablyDecomposable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Prop :=
  ∀ S : Set (H →L[ℂ] H), (∀ p ∈ S, p ∈ M ∧ IsStarProjection p ∧ p ≠ 0) →
    S.Pairwise (fun p q => p * q = 0) → S.Countable

/-- Quantitative disproof of Weaver's question (MathOverflow #243711) at every `ε ≤ 1 / 64`. -/
theorem exists_vonNeumann_monotone_wot_one_not_approx :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (M : VonNeumannAlgebra H) (x : ℕ → H →L[ℂ] H),
      (∀ n, x n ∈ M) ∧
      (∀ n, 0 ≤ x n) ∧
      (∀ n, x n ≤ 1) ∧
      Monotone x ∧
      (∀ v : H, Tendsto (fun n => x n v) atTop (𝓝 v)) ∧
      (∀ v w : H, Tendsto (fun n => inner ℂ (x n v) w) atTop (𝓝 (inner ℂ v w))) ∧
      ∀ (ε : ℝ), ε ≤ 1 / 64 →
        ∀ (M₀ : VonNeumannAlgebra H), M₀ ≤ M →
          (∃ y : ℕ → H →L[ℂ] H, (∀ n, y n ∈ M₀) ∧ ∀ n, ‖x n - y n‖ ≤ ε) →
            (∃ z : (ℕ → Bool) → H →L[ℂ] H,
              (∀ ω, z ω ∈ M₀ ∧ IsStarProjection (z ω) ∧ z ω ≠ 0) ∧
              (∀ ω₁ ω₂, ω₁ ≠ ω₂ → z ω₁ * z ω₂ = 0)) ∧
            ¬ CountablyDecomposable M₀ := by
  sorry

/-- Disproof of Nik Weaver's question (MathOverflow #243711). -/
theorem mathoverflow_243711 :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (x : ℕ → H →L[ℂ] H),
      (∀ n, x n ∈ M) → (∀ n, 0 ≤ x n) → Monotone x →
      (∀ v w : H, Tendsto (fun n => inner ℂ (x n v) w) atTop (𝓝 (inner ℂ v w))) →
      ∀ ε : ℝ, 0 < ε →
        ∃ M₀ : VonNeumannAlgebra H, M₀ ≤ M ∧ CountablyDecomposable M₀ ∧
          ∃ y : ℕ → H →L[ℂ] H, (∀ n, y n ∈ M₀) ∧ ∀ n, ‖x n - y n‖ ≤ ε) := by
  sorry

section PositiveDichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Sharp positive counterpart for pairwise commuting monotone positive sequences. -/
theorem exists_countablyDecomposable_approx_of_commute
    (M : VonNeumannAlgebra H) (x : ℕ → H →L[ℂ] H)
    (hxM : ∀ n, x n ∈ M) (hpos : ∀ n, 0 ≤ x n) (hmono : Monotone x)
    (hcomm : ∀ m n, x m * x n = x n * x m)
    (hwot : ∀ v w : H, Tendsto (fun n => inner ℂ (x n v) w) atTop (𝓝 (inner ℂ v w)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : VonNeumannAlgebra H,
      M₀ ≤ M ∧
      (∀ a ∈ M₀, ∀ b ∈ M₀, a * b = b * a) ∧
      CountablyDecomposable M₀ ∧
      ∃ y : ℕ → H →L[ℂ] H,
        (∀ n, y n ∈ M₀) ∧ (∀ n, 0 ≤ y n) ∧ (∀ n, y n ≤ x n) ∧ Monotone y ∧
        ∀ n, ‖x n - y n‖ ≤ ε := by
  sorry

/-- Unconditional affirmative answer for every commutative von Neumann algebra `M`. -/
theorem exists_countablyDecomposable_approx_of_commutative
    (M : VonNeumannAlgebra H) (hcomm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    (x : ℕ → H →L[ℂ] H) (hxM : ∀ n, x n ∈ M) (hpos : ∀ n, 0 ≤ x n) (hmono : Monotone x)
    (hwot : ∀ v w : H, Tendsto (fun n => inner ℂ (x n v) w) atTop (𝓝 (inner ℂ v w)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : VonNeumannAlgebra H, M₀ ≤ M ∧ CountablyDecomposable M₀ ∧
      ∃ y : ℕ → H →L[ℂ] H, (∀ n, y n ∈ M₀) ∧ ∀ n, ‖x n - y n‖ ≤ ε := by
  sorry

/-- Universal scalar threshold `ε ≥ 1 / 2` for every von Neumann algebra `M`. -/
theorem exists_countablyDecomposable_approx_of_half_le
    (M : VonNeumannAlgebra H) (x : ℕ → H →L[ℂ] H)
    (_hxM : ∀ n, x n ∈ M) (hpos : ∀ n, 0 ≤ x n) (hmono : Monotone x)
    (hwot : ∀ v w : H, Tendsto (fun n => inner ℂ (x n v) w) atTop (𝓝 (inner ℂ v w)))
    (ε : ℝ) (hε : (1 / 2 : ℝ) ≤ ε) :
    ∃ M₀ : VonNeumannAlgebra H, M₀ ≤ M ∧ CountablyDecomposable M₀ ∧
      ∃ y : ℕ → H →L[ℂ] H, (∀ n, y n ∈ M₀) ∧ ∀ n, ‖x n - y n‖ ≤ ε := by
  sorry

end PositiveDichotomy

end Mathoverflow243711

end
