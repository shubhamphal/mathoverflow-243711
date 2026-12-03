module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Countably Decomposable von Neumann Algebras (Disproof of MathOverflow #243711)

We resolve in the negative a question of Nik Weaver (MathOverflow #243711, 2016): given an
arbitrary von Neumann algebra `M` acting on a complex Hilbert space `H`, a monotone sequence
`(x_n)` of positive operators in `M` increasing weak* (equivalently in the weak operator
topology) to `1`, and `ε > 0`, need there exist a countably decomposable von Neumann subalgebra
`M₀ ≤ M` and a sequence `(y_n)` in `M₀` such that `‖x_n - y_n‖ ≤ ε` for all `n`?

We also establish the sharp positive counterpart for pairwise commuting sequences (and hence for
all commutative von Neumann algebras), together with the universal scalar threshold `ε ≥ 1 / 2`.

## Main results

1. `exists_vonNeumann_monotone_wot_one_not_approx`: On the Hilbert space
   `H = ℓ²((ℕ → Bool) × ℕ, ℂ)` and the Type `I_∞` block-diagonal von Neumann algebra
   `M ≅ ⨁_{ω ∈ {0,1}^ℕ} B(ℓ²(ℕ, ℂ))`, an explicit four-step noncommuting rank-one ladder
   `0 ≤ x_n ≤ x_{n+1} ≤ 1` in `M` converges strongly (and hence in the weak operator topology)
   to `1`, yet for every `ε ≤ 1 / 64`, every von Neumann subalgebra `M₀ ≤ M` containing a
   sequence `(y_n)` with `sup_n ‖x_n - y_n‖ ≤ ε` contains a continuum-indexed family of pairwise
   orthogonal nonzero projections and therefore fails to be countably decomposable.
2. `mathoverflow_243711`: Unconditional negation of Weaver's question.
3. `exists_countablyDecomposable_approx_of_commute` and
   `exists_countablyDecomposable_approx_of_commutative`: Whenever the operators `(x_n)` commute
   pairwise (in particular, whenever `M` is commutative), the answer is affirmative for every
   `ε > 0`, with `M₀ ≤ M` commutative and countably decomposable and `0 ≤ y_n ≤ x_n` monotone.
4. `exists_countablyDecomposable_approx_of_half_le`: For every `M`, every positive monotone
   sequence `x_n → 1` in the weak operator topology, and every `ε ≥ 1 / 2`, the answer is
   affirmative via the scalar subalgebra `⊥ ≤ M` and `y_n = (1 / 2) • 1`.
-/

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

/-! ### Self-adjoint and positive operator calculus on complex Hilbert spaces -/

section OperatorCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma star_eq_adjoint (T : H →L[ℂ] H) : star T = T.adjoint := rfl

private lemma inner_star_left (T : H →L[ℂ] H) (x y : H) :
    inner ℂ (T x) y = inner ℂ x ((star T) y) := by
  rw [star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

private instance clmIsOrderedAddMonoid : IsOrderedAddMonoid (H →L[ℂ] H) where
  add_le_add_left a b hab c := by simpa [ContinuousLinearMap.le_def] using hab

omit [CompleteSpace H] in
private lemma nonneg_one : (0 : H →L[ℂ] H) ≤ 1 :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one

omit [CompleteSpace H] in
private lemma norm_one_clm_le : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

omit [CompleteSpace H] in
private lemma norm_pow_le_one_of_le_one {C : H →L[ℂ] H} (hC : ‖C‖ ≤ 1) (d : ℕ) :
    ‖C ^ d‖ ≤ 1 := by
  induction d with
  | zero => exact norm_one_clm_le
  | succ d ih =>
      rw [pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_one₀ ih (norm_nonneg C) hC)

private lemma nonneg_of_isStarProjection {e : H →L[ℂ] H} (he : IsStarProjection e) :
    0 ≤ e :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.IsPositive.of_isStarProjection he)

private lemma isStarProjection_one_sub {e : H →L[ℂ] H} (he : IsStarProjection e) :
    IsStarProjection (1 - e) :=
  ⟨by
     change (1 - e) * (1 - e) = 1 - e
     rw [mul_sub, sub_mul, sub_mul, mul_one, one_mul, he.1.eq]; abel,
   (IsSelfAdjoint.one _).sub he.2⟩

private lemma isStarProjection_zero : IsStarProjection (0 : H →L[ℂ] H) :=
  ⟨by change (0 : H →L[ℂ] H) * 0 = 0; simp, IsSelfAdjoint.zero _⟩

private lemma isStarProjection_one : IsStarProjection (1 : H →L[ℂ] H) :=
  ⟨by change (1 : H →L[ℂ] H) * 1 = 1; simp, IsSelfAdjoint.one _⟩

private lemma isStarProjection_starProj (U : Submodule ℂ H) [U.HasOrthogonalProjection] :
    IsStarProjection U.starProjection :=
  ⟨U.isIdempotentElem_starProjection, isSelfAdjoint_iff.mpr <| by
    rw [star_eq_adjoint]
    exact ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => by
      rw [ContinuousLinearMap.adjoint_inner_left]
      have hx : x - U.starProjection x ∈ Uᗮ := U.sub_starProjection_mem_orthogonal x
      have hy : y - U.starProjection y ∈ Uᗮ := U.sub_starProjection_mem_orthogonal y
      have h1 : inner ℂ (U.starProjection x) (y - U.starProjection y) = 0 := by
        rw [← inner_conj_symm,
          (U.mem_orthogonal' _).mp hy _ (U.starProjection_apply_mem x), map_zero]
      have h2 : inner ℂ (x - U.starProjection x) (U.starProjection y) = 0 :=
        (U.mem_orthogonal' _).mp hx _ (U.starProjection_apply_mem y)
      rw [inner_sub_right, sub_eq_zero] at h1
      rw [inner_sub_left, sub_eq_zero] at h2
      exact h2.trans h1.symm⟩

private lemma inner_selfAdjoint_apply (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (x y : H) :
    inner ℂ (T x) y = inner ℂ x (T y) := by
  rw [inner_star_left, hT.star_eq]

private lemma inner_selfAdjoint_self_eq_re (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (x : H) :
    ((inner ℂ (T x) x).re : ℂ) = inner ℂ (T x) x := by
  have hsym : starRingEnd ℂ (inner ℂ (T x) x) = inner ℂ (T x) x := by
    rw [inner_conj_symm, inner_selfAdjoint_apply T hT]
  exact Complex.conj_eq_iff_re.mp hsym

private lemma isSelfAdjoint_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) : IsSelfAdjoint T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at hT
  rw [isSelfAdjoint_iff, star_eq_adjoint]
  exact ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => by
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact (hT.1 x y).symm

private lemma isSelfAdjoint_of_le {S T : H →L[ℂ] H} (h : S ≤ T) : IsSelfAdjoint (T - S) :=
  isSelfAdjoint_of_nonneg (sub_nonneg.mpr h)

private lemma nonneg_iff_selfAdjoint_and_re (T : H →L[ℂ] H) :
    0 ≤ T ↔ IsSelfAdjoint T ∧ ∀ x : H, 0 ≤ (inner ℂ (T x) x).re := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  constructor
  · intro h
    refine ⟨?_, fun x => (h x).2⟩
    have hsym : LinearMap.IsSymmetric T.toLinearMap :=
      (LinearMap.isSymmetric_iff_inner_map_self_real T.toLinearMap).mpr fun x => by
        change starRingEnd ℂ (inner ℂ (T x) x) = inner ℂ (T x) x
        rw [← (h x).1]; exact Complex.conj_ofReal _
    rw [isSelfAdjoint_iff, star_eq_adjoint]
    exact ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => by
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact (hsym x y).symm
  · rintro ⟨hsa, hre⟩ x
    exact ⟨inner_selfAdjoint_self_eq_re T hsa x, hre x⟩

private lemma re_inner_nonneg_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) (x : H) :
    0 ≤ (inner ℂ (T x) x).re :=
  ((nonneg_iff_selfAdjoint_and_re T).mp hT).2 x

private lemma re_inner_mono {S T : H →L[ℂ] H} (h : S ≤ T) (x : H) :
    (inner ℂ (S x) x).re ≤ (inner ℂ (T x) x).re := by
  have h0 : 0 ≤ (inner ℂ ((T - S) x) x).re := re_inner_nonneg_of_nonneg (sub_nonneg.mpr h) x
  simp only [sub_apply, inner_sub_left, Complex.sub_re] at h0
  linarith

private lemma le_iff_of_selfAdjoint {S T : H →L[ℂ] H} (hS : IsSelfAdjoint S)
    (hT : IsSelfAdjoint T) :
    S ≤ T ↔ ∀ x : H, (inner ℂ (S x) x).re ≤ (inner ℂ (T x) x).re := by
  rw [← sub_nonneg, nonneg_iff_selfAdjoint_and_re]
  refine ⟨fun h x => ?_, fun h => ⟨hT.sub hS, fun x => ?_⟩⟩
  · have hx := h.2 x
    simp only [sub_apply, inner_sub_left, Complex.sub_re] at hx
    linarith
  · have hx := h x
    simp only [sub_apply, inner_sub_left, Complex.sub_re]
    linarith

private lemma smul_real_selfAdjoint (r : ℝ) {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint ((r : ℂ) • T) := by
  rw [isSelfAdjoint_iff, star_smul, Complex.star_def, Complex.conj_ofReal, hT.star_eq]

private lemma smul_real_nonneg {r : ℝ} (hr : 0 ≤ r) {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    0 ≤ (r : ℂ) • T := by
  rw [nonneg_iff_selfAdjoint_and_re]
  refine ⟨smul_real_selfAdjoint r (isSelfAdjoint_of_nonneg hT), fun x => ?_⟩
  rw [smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg hr (re_inner_nonneg_of_nonneg hT x)

private lemma conj_nonneg (A : H →L[ℂ] H) {T : H →L[ℂ] H} (hT : 0 ≤ T) :
    0 ≤ star A * T * A := by
  rw [nonneg_iff_selfAdjoint_and_re]
  have hsa : IsSelfAdjoint T := isSelfAdjoint_of_nonneg hT
  refine ⟨?_, fun x => ?_⟩
  · rw [isSelfAdjoint_iff, star_mul, star_mul, star_star, hsa.star_eq, mul_assoc]
  · change 0 ≤ (inner ℂ ((star A) (T (A x))) x).re
    rw [inner_star_left, star_star]
    exact re_inner_nonneg_of_nonneg hT (A x)

private lemma sq_nonneg_of_selfAdjoint {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    0 ≤ T * T := by
  rw [nonneg_iff_selfAdjoint_and_re]
  refine ⟨by rw [isSelfAdjoint_iff, star_mul, hT.star_eq], fun x => ?_⟩
  change 0 ≤ (inner ℂ (T (T x)) x).re
  rw [inner_selfAdjoint_apply T hT]
  exact inner_self_nonneg (𝕜 := ℂ)

private lemma pow_selfAdjoint {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (d : ℕ) :
    IsSelfAdjoint (T ^ d) := hT.pow d

private lemma pow_nonneg_of_nonneg {T : H →L[ℂ] H} (hT : 0 ≤ T) (d : ℕ) :
    0 ≤ T ^ d := by
  have hsa : IsSelfAdjoint T := isSelfAdjoint_of_nonneg hT
  rw [nonneg_iff_selfAdjoint_and_re]
  refine ⟨pow_selfAdjoint hsa d, fun x => ?_⟩
  rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : T ^ (k + k) = star (T ^ k) * (T ^ k) := by
      rw [(pow_selfAdjoint hsa k).star_eq, pow_add]
    rw [hpow]
    change 0 ≤ (inner ℂ ((star (T ^ k)) ((T ^ k) x)) x).re
    rw [inner_star_left, star_star]
    exact inner_self_nonneg (𝕜 := ℂ)
  · have hpow : T ^ (2 * k + 1) = star (T ^ k) * T * (T ^ k) := by
      rw [(pow_selfAdjoint hsa k).star_eq,
        show 2 * k + 1 = k + 1 + k by omega, pow_add, pow_succ]
    rw [hpow]
    exact re_inner_nonneg_of_nonneg (conj_nonneg (T ^ k) hT) x

private lemma opNorm_le_of_re_inner_abs_le {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {c : ℝ}
    (hc : 0 ≤ c) (hb : ∀ x : H, |(inner ℂ (T x) x).re| ≤ c * ‖x‖ ^ 2) :
    ‖T‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound T hc fun x => ?_
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]; exact mul_nonneg hc (norm_nonneg x)
  by_cases hx : x = 0
  · subst hx; simp
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hTxpos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
  let u : H := (‖x‖⁻¹ : ℂ) • x
  let v : H := ((‖T x‖⁻¹ : ℝ) : ℂ) • T x
  have hu : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hxpos.ne']
  have hv : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ hTxpos.ne']
  -- Polarization on real parts: `4 Re ⟪T u, v⟫ = Re ⟪T(u+v), u+v⟫ - Re ⟪T(u-v), u-v⟫`.
  have hpol : 4 * (inner ℂ (T u) v).re =
      (inner ℂ (T (u + v)) (u + v)).re - (inner ℂ (T (u - v)) (u - v)).re := by
    have hvu : (inner ℂ (T v) u).re = (inner ℂ (T u) v).re := by
      rw [inner_selfAdjoint_apply T hT v u, ← inner_conj_symm, Complex.conj_re]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      Complex.add_re, Complex.sub_re, hvu]
    ring
  -- Parallelogram law: `‖u + v‖² + ‖u - v‖² = 2 (‖u‖² + ‖v‖²) = 4`.
  have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
    have h1 := parallelogram_law_with_norm ℂ u v
    nlinarith [hu, hv]
  have h1 : (inner ℂ (T (u + v)) (u + v)).re ≤ c * ‖u + v‖ ^ 2 :=
    (le_abs_self _).trans (hb (u + v))
  have h2 : -(inner ℂ (T (u - v)) (u - v)).re ≤ c * ‖u - v‖ ^ 2 :=
    (neg_le_abs _).trans (hb (u - v))
  have h4 : 4 * (inner ℂ (T u) v).re ≤ 4 * c := by nlinarith
  have huv : (inner ℂ (T u) v).re = ‖T x‖ / ‖x‖ := by
    have hTx2 : inner ℂ (T x) (T x) = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    have hux : u = ((‖x‖⁻¹ : ℝ) : ℂ) • x := by simp [u]
    simp only [hux, v, map_smul, inner_smul_left, inner_smul_right, hTx2, Complex.conj_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  rw [huv] at h4
  have hdiv : ‖T x‖ / ‖x‖ ≤ c := by linarith
  exact (div_le_iff₀ hxpos).mp hdiv

private lemma opNorm_le_of_interval {T : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c)
    (hlow : -((c : ℂ) • (1 : H →L[ℂ] H)) ≤ T) (hhigh : T ≤ (c : ℂ) • (1 : H →L[ℂ] H)) :
    ‖T‖ ≤ c := by
  have hsa1 : IsSelfAdjoint ((c : ℂ) • (1 : H →L[ℂ] H)) :=
    smul_real_selfAdjoint c (IsSelfAdjoint.one _)
  have hsa : IsSelfAdjoint T := by
    have h := isSelfAdjoint_of_le hhigh
    have : T = (c : ℂ) • (1 : H →L[ℂ] H) - ((c : ℂ) • (1 : H →L[ℂ] H) - T) := by abel
    rw [this]; exact hsa1.sub h
  refine opNorm_le_of_re_inner_abs_le hsa hc fun x => abs_le.mpr ⟨?_, ?_⟩
  · have h := re_inner_mono hlow x
    have hx2 : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    simp only [neg_apply, smul_apply, one_apply_eq_self, inner_neg_left, inner_smul_left,
      Complex.conj_ofReal, hx2, ← Complex.ofReal_mul, Complex.neg_re, Complex.ofReal_re] at h
    linarith
  · have h := re_inner_mono hhigh x
    have hx2 : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    simp only [smul_apply, one_apply_eq_self, inner_smul_left, Complex.conj_ofReal, hx2,
      ← Complex.ofReal_mul, Complex.ofReal_re] at h
    exact h

private lemma opNorm_le_of_nonneg_of_le {T : H →L[ℂ] H} {c : ℝ} (hc : 0 ≤ c)
    (h0 : 0 ≤ T) (h1 : T ≤ (c : ℂ) • (1 : H →L[ℂ] H)) : ‖T‖ ≤ c :=
  opNorm_le_of_interval hc
    ((neg_nonpos.mpr (smul_real_nonneg hc nonneg_one)).trans h0) h1

private lemma interval_of_selfAdjoint {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {c : ℝ}
    (hc : ‖T‖ ≤ c) :
    -((c : ℂ) • (1 : H →L[ℂ] H)) ≤ T ∧ T ≤ (c : ℂ) • (1 : H →L[ℂ] H) := by
  have hc0 : 0 ≤ c := (norm_nonneg T).trans hc
  have hsa1 : IsSelfAdjoint ((c : ℂ) • (1 : H →L[ℂ] H)) :=
    smul_real_selfAdjoint c (IsSelfAdjoint.one _)
  have hbd : ∀ x : H, |(inner ℂ (T x) x).re| ≤ c * ‖x‖ ^ 2 := fun x => by
    calc
      |(inner ℂ (T x) x).re| ≤ ‖inner ℂ (T x) x‖ := Complex.abs_re_le_norm _
      _ ≤ ‖T x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
      _ ≤ (c * ‖x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (norm_nonneg x)) (norm_nonneg x)
      _ = c * ‖x‖ ^ 2 := by ring
  have hre1 : ∀ x : H, (inner ℂ (((c : ℂ) • (1 : H →L[ℂ] H)) x) x).re = c * ‖x‖ ^ 2 := fun x => by
    simp only [smul_apply, one_apply_eq_self, inner_smul_left,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    simp [sq, Complex.mul_re]
  constructor
  · rw [le_iff_of_selfAdjoint hsa1.neg hT]
    intro x
    simp only [neg_apply, inner_neg_left, Complex.neg_re, hre1]
    exact (abs_le.mp (hbd x)).1
  · rw [le_iff_of_selfAdjoint hT hsa1]
    intro x
    rw [hre1]
    exact (abs_le.mp (hbd x)).2

private lemma le_one_of_nonneg_of_norm_le_one {T : H →L[ℂ] H} (h0 : 0 ≤ T) (h1 : ‖T‖ ≤ 1) :
    T ≤ 1 := by
  simpa using (interval_of_selfAdjoint (isSelfAdjoint_of_nonneg h0) h1).2

private lemma nonneg_le_one_of_monotone_wot_one {x : ℕ → H →L[ℂ] H}
    (hpos : ∀ n, 0 ≤ x n) (hmono : Monotone x)
    (hwot : ∀ v w : H, Tendsto (fun n => inner ℂ (x n v) w) atTop (𝓝 (inner ℂ v w))) (n : ℕ) :
    x n ≤ 1 := by
  rw [le_iff_of_selfAdjoint (isSelfAdjoint_of_nonneg (hpos n)) (IsSelfAdjoint.one _)]
  intro v
  have hre_mono : Monotone (fun m => (inner ℂ (x m v) v).re) :=
    fun _ _ hmn => re_inner_mono (hmono hmn) v
  have hre_tend : Tendsto (fun m => (inner ℂ (x m v) v).re) atTop (𝓝 (inner ℂ v v).re) :=
    (Complex.continuous_re.tendsto _).comp (hwot v v)
  exact ge_of_tendsto hre_tend (eventually_ge_atTop n |>.mono fun m hnm => hre_mono hnm)

omit [CompleteSpace H] in
private lemma eq_zero_of_nonneg_of_le_zero {T : H →L[ℂ] H} (h0 : 0 ≤ T) (h1 : T ≤ 0) :
    T = 0 := le_antisymm h1 h0

private lemma norm_apply_sq_le_re_inner {T : H →L[ℂ] H} (h0 : 0 ≤ T) (h1 : T ≤ 1) (v : H) :
    ‖T v‖ ^ 2 ≤ (inner ℂ (T v) v).re := by
  have hsa : IsSelfAdjoint T := isSelfAdjoint_of_nonneg h0
  have hnorm : ‖T‖ ≤ 1 := by
    simpa using opNorm_le_of_nonneg_of_le zero_le_one h0 (by simpa using h1)
  -- Generalized Cauchy-Schwarz for positive `T`: `(Re ⟪T v, w⟫)² ≤ Re ⟪T v, v⟫ · Re ⟪T w, w⟫`.
  by_cases hTv : T v = 0
  · rw [hTv, norm_zero]; simp
  let w : H := T v
  have hquad : ∀ t : ℝ, 0 ≤ (inner ℂ (T (v + (t : ℂ) • w)) (v + (t : ℂ) • w)).re :=
    fun t => re_inner_nonneg_of_nonneg h0 _
  have hexp : ∀ t : ℝ,
      (inner ℂ (T (v + (t : ℂ) • w)) (v + (t : ℂ) • w)).re =
        (inner ℂ (T v) v).re + 2 * t * ‖w‖ ^ 2 + t ^ 2 * (inner ℂ (T w) w).re := fun t => by
    have hvw : (inner ℂ (T v) w).re = ‖w‖ ^ 2 := by
      change (inner ℂ w w).re = ‖w‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K]; simp [sq, Complex.mul_re]
    have hwv : (inner ℂ (T w) v).re = ‖w‖ ^ 2 := by
      rw [inner_selfAdjoint_apply T hsa w v, ← inner_conj_symm, Complex.conj_re, hvw]
    have hmul : ∀ z : ℂ, ((t : ℂ) * z).re = t * z.re := fun z => by simp [Complex.mul_re]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, Complex.add_re, hmul, hvw, hwv]
    ring
  have hTw : (inner ℂ (T w) w).re ≤ ‖w‖ ^ 2 := by
    have h := re_inner_mono h1 w
    simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h
  have hspec := hquad (-1)
  rw [hexp (-1)] at hspec
  nlinarith [hnorm]

private lemma isClosed_nonneg_cone : IsClosed {T : H →L[ℂ] H | 0 ≤ T} := by
  have heq : {T : H →L[ℂ] H | 0 ≤ T} =
      {T : H →L[ℂ] H | star T = T} ∩ ⋂ x : H, {T : H →L[ℂ] H | 0 ≤ (inner ℂ (T x) x).re} := by
    ext T
    simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter,
      nonneg_iff_selfAdjoint_and_re, isSelfAdjoint_iff]
  rw [heq]
  refine (isClosed_eq continuous_star continuous_id).inter (isClosed_iInter fun x => ?_)
  have hc : Continuous (fun T : H →L[ℂ] H => (inner ℂ (T x) x).re) :=
    Complex.continuous_re.comp ((continuous_id.clm_apply continuous_const).inner continuous_const)
  exact isClosed_le continuous_const hc

private lemma nonneg_of_tendsto {a : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H}
    (ht : Tendsto a atTop (𝓝 T)) (ha : ∀ n, 0 ≤ a n) : 0 ≤ T :=
  isClosed_nonneg_cone.mem_of_tendsto ht (Eventually.of_forall ha)

private lemma mem_vna_of_tendsto (M : VonNeumannAlgebra H) {a : ℕ → H →L[ℂ] H} {T : H →L[ℂ] H}
    (ht : Tendsto a atTop (𝓝 T)) (ha : ∀ n, a n ∈ M) : T ∈ M := by
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro b hb
  have hcomm : ∀ n, b * a n = a n * b := fun n =>
    ((VonNeumannAlgebra.mem_commutant_iff.mp hb) (a n) (ha n)).symm
  have hl : Tendsto (fun n => b * a n) atTop (𝓝 (b * T)) :=
    (continuous_const.mul continuous_id).tendsto T |>.comp ht
  have hr : Tendsto (fun n => a n * b) atTop (𝓝 (T * b)) :=
    (continuous_id.mul continuous_const).tendsto T |>.comp ht
  exact tendsto_nhds_unique (hl.congr hcomm) hr

/-! ### Elementary Visser polynomial square root and positive-part calculus -/

/-- Coefficients of the Visser polynomial sequence `r_0(t) = 0`,
`r_{m+1}(t) = (1 / 2) * (t + r_m(t)^2)` approximating `1 - √(1 - t)` on `[0, 1]`. -/
private noncomputable def visserCoeff : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m + 1, d =>
      (1 / 2 : ℝ) * ((if d = 1 then 1 else 0) +
        ∑ j ∈ Finset.range (d + 1), visserCoeff m j * visserCoeff m (d - j))

private lemma visserCoeff_eq_zero_of_gt : ∀ m d : ℕ, 2 ^ m < d → visserCoeff m d = 0
  | 0, _, _ => rfl
  | m + 1, d, hd => by
      simp only [visserCoeff]
      have hd1 : d ≠ 1 := by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
      rw [if_neg hd1, zero_add]
      have hsum : ∑ j ∈ Finset.range (d + 1), visserCoeff m j * visserCoeff m (d - j) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : 2 ^ m < j
        · rw [visserCoeff_eq_zero_of_gt m j hj, zero_mul]
        · have hdj : 2 ^ m < d - j := by rw [pow_succ] at hd; omega
          rw [visserCoeff_eq_zero_of_gt m (d - j) hdj, mul_zero]
      rw [hsum, mul_zero]

private lemma visserCoeff_nonneg : ∀ m d : ℕ, 0 ≤ visserCoeff m d
  | 0, _ => le_rfl
  | m + 1, d => by
      simp only [visserCoeff]
      refine mul_nonneg (by norm_num) (add_nonneg (by split_ifs <;> norm_num) ?_)
      exact Finset.sum_nonneg fun j _ =>
        mul_nonneg (visserCoeff_nonneg m j) (visserCoeff_nonneg m (d - j))

private lemma visserCoeff_mono : ∀ m d : ℕ, visserCoeff m d ≤ visserCoeff (m + 1) d
  | 0, d => visserCoeff_nonneg 1 d
  | m + 1, d => by
      simp only [visserCoeff]
      refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by norm_num)
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul (visserCoeff_mono m j) (visserCoeff_mono m (d - j))
        (visserCoeff_nonneg m (d - j)) (visserCoeff_nonneg (m + 1) j)

private noncomputable def visserScalar : ℕ → ℝ
  | 0 => 0
  | m + 1 => (1 / 2 : ℝ) * (1 + visserScalar m ^ 2)

private lemma visserScalar_bounds (m : ℕ) :
    0 ≤ visserScalar m ∧ visserScalar m ≤ 1 ∧ 1 - visserScalar m ≤ 2 / ((m : ℝ) + 2) := by
  induction m with
  | zero => simp [visserScalar]
  | succ m ih =>
      rcases ih with ⟨h0, h1, hrate⟩
      refine ⟨by simp only [visserScalar]; positivity,
        by simp only [visserScalar]; nlinarith [sq_nonneg (1 - visserScalar m)], ?_⟩
      have hid : 1 - visserScalar (m + 1) =
          (1 - visserScalar m) * (1 - (1 / 2 : ℝ) * (1 - visserScalar m)) := by
        simp only [visserScalar]; ring
      let a : ℝ := 1 - visserScalar m
      let b : ℝ := 2 / ((m : ℝ) + 2)
      have ha0 : 0 ≤ a := by dsimp [a]; linarith
      have ha1 : a ≤ 1 := by dsimp [a]; linarith
      have hab : a ≤ b := hrate
      have hb1 : b ≤ 1 := by
        dsimp [b]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hquad : a * (1 - (1 / 2 : ℝ) * a) ≤ b * (1 - (1 / 2 : ℝ) * b) := by
        have hdiff : b * (1 - (1 / 2 : ℝ) * b) - a * (1 - (1 / 2 : ℝ) * a) =
            (b - a) * (1 - (1 / 2 : ℝ) * (a + b)) := by ring
        nlinarith
      have hstep : b * (1 - (1 / 2 : ℝ) * b) ≤ 2 / (((m + 1 : ℕ) : ℝ) + 2) := by
        dsimp [b]
        push_cast
        have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hm3 : (0 : ℝ) < (m : ℝ) + 1 + 2 := by positivity
        rw [show 1 - (1 / 2 : ℝ) * (2 / ((m : ℝ) + 2)) = ((m : ℝ) + 1) / ((m : ℝ) + 2) by
          field_simp; ring]
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hm2 hm2) hm3]
        nlinarith
      rw [hid]
      exact hquad.trans hstep

private lemma sum_visserCoeff (m : ℕ) {N : ℕ} (hN : 2 ^ m < N) :
    ∑ d ∈ Finset.range N, visserCoeff m d = visserScalar m := by
  induction m generalizing N with
  | zero => simp [visserCoeff, visserScalar]
  | succ m ih =>
      have hN1 : 1 < N := by
        have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
        omega
      simp only [visserCoeff]
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hite : ∑ d ∈ Finset.range N, (if d = 1 then (1 : ℝ) else 0) = 1 := by
        simp [Finset.mem_range.mpr hN1]
      have hNm : 2 ^ m < N := lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (Nat.le_succ m)) hN
      have hconv : ∑ d ∈ Finset.range N,
            ∑ j ∈ Finset.range (d + 1), visserCoeff m j * visserCoeff m (d - j) =
          (∑ j ∈ Finset.range (2 ^ m + 1), visserCoeff m j) *
            (∑ k ∈ Finset.range (2 ^ m + 1), visserCoeff m k) := by
        let M : ℕ := 2 ^ m + 1
        let S1 := (Finset.range N).sigma (fun d => Finset.range (d + 1))
        let S2 := Finset.range M ×ˢ Finset.range M
        let T1 := S1.filter (fun q => q.2 < M ∧ q.1 - q.2 < M)
        have h1 : ∑ d ∈ Finset.range N,
              ∑ j ∈ Finset.range (d + 1), visserCoeff m j * visserCoeff m (d - j) =
            ∑ q ∈ T1, visserCoeff m q.2 * visserCoeff m (q.1 - q.2) := by
          have hs : ∑ q ∈ S1, visserCoeff m q.2 * visserCoeff m (q.1 - q.2) =
              ∑ d ∈ Finset.range N,
                ∑ j ∈ Finset.range (d + 1), visserCoeff m j * visserCoeff m (d - j) :=
            Finset.sum_sigma ..
          rw [← hs]
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnq => ?_).symm
          by_contra hne
          apply hnq (Finset.mem_filter.mpr ⟨hq, ?_⟩)
          refine ⟨not_le.mp fun h => hne (by
            rw [visserCoeff_eq_zero_of_gt m q.2 (by dsimp only [M] at h; omega), zero_mul]),
            not_le.mp fun h => hne (by
            rw [visserCoeff_eq_zero_of_gt m (q.1 - q.2) (by dsimp only [M] at h; omega), mul_zero])⟩
        rw [h1, Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_bij' (fun q _ => (q.2, q.1 - q.2)) (fun p _ => ⟨p.1 + p.2, p.1⟩)
          ?_ ?_ ?_ ?_ (fun _ _ => rfl)
        · intro q hq
          rcases Finset.mem_filter.mp hq with ⟨_, h2, h3⟩
          exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h2, Finset.mem_range.mpr h3⟩
        · rintro ⟨j, k⟩ hp
          rcases Finset.mem_product.mp hp with ⟨hj, hk⟩
          have hj' : j < 2 ^ m + 1 := Finset.mem_range.mp hj
          have hk' : k < 2 ^ m + 1 := Finset.mem_range.mp hk
          have hjk : j + k < N := by rw [pow_succ] at hN; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hjk,
            Finset.mem_range.mpr (by dsimp only; omega)⟩, hj', by dsimp only; omega⟩
        · rintro ⟨d, j⟩ hq
          have hjd : j < d + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp
            (Finset.mem_filter.mp hq).1).2
          exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
        · rintro ⟨j, k⟩ _; simp
      rw [hite, hconv, ih (Nat.lt_succ_self (2 ^ m)), ← sq, visserScalar]

private noncomputable def visserEval (m : ℕ) (C : H →L[ℂ] H) : H →L[ℂ] H :=
  ∑ d ∈ Finset.range (2 ^ m + 1), (visserCoeff m d : ℂ) • C ^ d

omit [CompleteSpace H] in
private lemma visserEval_eq_sum (m : ℕ) {N : ℕ} (hN : 2 ^ m < N) (C : H →L[ℂ] H) :
    visserEval m C = ∑ d ∈ Finset.range N, (visserCoeff m d : ℂ) • C ^ d := by
  unfold visserEval
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hd => ?_
  rw [Finset.mem_range] at hd
  rw [visserCoeff_eq_zero_of_gt m d (by omega), Complex.ofReal_zero, zero_smul]

omit [CompleteSpace H] in
private lemma visserEval_zero (C : H →L[ℂ] H) : visserEval 0 C = 0 := by
  simp [visserEval, visserCoeff]

omit [CompleteSpace H] in
private lemma visserEval_succ (m : ℕ) (C : H →L[ℂ] H) :
    visserEval (m + 1) C =
      ((1 / 2 : ℝ) : ℂ) • (C + visserEval m C * visserEval m C) := by
  let N : ℕ := 2 ^ (m + 1) + 1
  let M : ℕ := 2 ^ m + 1
  change ∑ d ∈ Finset.range N, (visserCoeff (m + 1) d : ℂ) • C ^ d = _
  have hterm : ∀ d : ℕ, (visserCoeff (m + 1) d : ℂ) • C ^ d =
      ((1 / 2 : ℝ) : ℂ) • ((if d = 1 then C else 0) +
        ∑ j ∈ Finset.range (d + 1),
          ((visserCoeff m j * visserCoeff m (d - j) : ℝ) : ℂ) • C ^ d) := fun d => by
    simp only [visserCoeff, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum,
      mul_smul, add_smul, Finset.sum_smul]
    congr 2
    split_ifs with hd
    · subst hd; simp
    · simp
  simp_rw [hterm, ← Finset.smul_sum, Finset.sum_add_distrib]
  congr 1
  have hN1 : 1 < N := by
    have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    dsimp [N]; omega
  have hfirst : ∑ d ∈ Finset.range N, (if d = 1 then C else 0) = C := by
    simp [Finset.mem_range.mpr hN1]
  rw [hfirst]
  congr 1
  let S1 := (Finset.range N).sigma (fun d => Finset.range (d + 1))
  let T1 := S1.filter (fun q => q.2 < M ∧ q.1 - q.2 < M)
  have h1 : ∑ d ∈ Finset.range N, ∑ j ∈ Finset.range (d + 1),
        ((visserCoeff m j * visserCoeff m (d - j) : ℝ) : ℂ) • C ^ d =
      ∑ q ∈ T1, ((visserCoeff m q.2 * visserCoeff m (q.1 - q.2) : ℝ) : ℂ) • C ^ q.1 := by
    have hs : ∑ q ∈ S1, ((visserCoeff m q.2 * visserCoeff m (q.1 - q.2) : ℝ) : ℂ) • C ^ q.1 =
        ∑ d ∈ Finset.range N, ∑ j ∈ Finset.range (d + 1),
          ((visserCoeff m j * visserCoeff m (d - j) : ℝ) : ℂ) • C ^ d := Finset.sum_sigma ..
    rw [← hs]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnq => ?_).symm
    by_contra hne
    apply hnq (Finset.mem_filter.mpr ⟨hq, ?_⟩)
    refine ⟨not_le.mp fun h => hne (by
      rw [visserCoeff_eq_zero_of_gt m q.2 (by dsimp only [M] at h; omega), zero_mul,
        Complex.ofReal_zero, zero_smul]),
      not_le.mp fun h => hne (by
      rw [visserCoeff_eq_zero_of_gt m (q.1 - q.2) (by dsimp only [M] at h; omega), mul_zero,
        Complex.ofReal_zero, zero_smul])⟩
  rw [h1]
  unfold visserEval
  change _ = (∑ j ∈ Finset.range M, (visserCoeff m j : ℂ) • C ^ j) *
    (∑ k ∈ Finset.range M, (visserCoeff m k : ℂ) • C ^ k)
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun q _ => (q.2, q.1 - q.2)) (fun p _ => ⟨p.1 + p.2, p.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨_, h2, h3⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h2, Finset.mem_range.mpr h3⟩
  · rintro ⟨j, k⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hj, hk⟩
    have hj' : j < 2 ^ m + 1 := Finset.mem_range.mp hj
    have hk' : k < 2 ^ m + 1 := Finset.mem_range.mp hk
    have hjk : j + k < N := by dsimp only [N]; rw [pow_succ]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hjk,
      Finset.mem_range.mpr (by dsimp only; omega)⟩, hj', by dsimp only; omega⟩
  · rintro ⟨d, j⟩ hq
    have hjd : j < d + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp
      (Finset.mem_filter.mp hq).1).2
    exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
  · rintro ⟨j, k⟩ _; simp
  · rintro ⟨d, j⟩ hq
    have hjd : j < d + 1 := Finset.mem_range.mp (Finset.mem_sigma.mp
      (Finset.mem_filter.mp hq).1).2
    dsimp only
    rw [smul_mul_smul_comm, ← pow_add, show j + (d - j) = d by omega, ← Complex.ofReal_mul]

omit [CompleteSpace H] in
private lemma visserEval_comm (m : ℕ) {A C : H →L[ℂ] H} (h : A * C = C * A) :
    A * visserEval m C = visserEval m C * A := by
  unfold visserEval
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, Commute.pow_right h d]

private lemma visserEval_nonneg (m : ℕ) {C : H →L[ℂ] H} (hC : 0 ≤ C) :
    0 ≤ visserEval m C := by
  unfold visserEval
  exact Finset.sum_nonneg fun d _ =>
    smul_real_nonneg (visserCoeff_nonneg m d) (pow_nonneg_of_nonneg hC d)

private lemma visserEval_le_one (m : ℕ) {C : H →L[ℂ] H} (hC0 : 0 ≤ C) (hC1 : C ≤ 1) :
    visserEval m C ≤ 1 := by
  have hCn : ‖C‖ ≤ 1 := by
    simpa using opNorm_le_of_nonneg_of_le zero_le_one hC0 (by simpa using hC1)
  have hnorm : ‖visserEval m C‖ ≤ visserScalar m := by
    unfold visserEval
    calc
      ‖∑ d ∈ Finset.range (2 ^ m + 1), (visserCoeff m d : ℂ) • C ^ d‖
          ≤ ∑ d ∈ Finset.range (2 ^ m + 1), ‖(visserCoeff m d : ℂ) • C ^ d‖ :=
            norm_sum_le _ _
      _ ≤ ∑ d ∈ Finset.range (2 ^ m + 1), visserCoeff m d := by
            refine Finset.sum_le_sum fun d _ => ?_
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (visserCoeff_nonneg m d)]
            have hpd : ‖C ^ d‖ ≤ 1 :=
              norm_pow_le_one_of_le_one hCn d
            exact mul_le_of_le_one_right (visserCoeff_nonneg m d) hpd
      _ = visserScalar m := sum_visserCoeff m (Nat.lt_succ_self _)
  exact le_one_of_nonneg_of_norm_le_one (visserEval_nonneg m hC0)
    (hnorm.trans (visserScalar_bounds m).2.1)

omit [CompleteSpace H] in
private lemma visserEval_dist_le {m n : ℕ} (hmn : m ≤ n) {C : H →L[ℂ] H} (hCn : ‖C‖ ≤ 1) :
    ‖visserEval n C - visserEval m C‖ ≤ 2 / ((m : ℝ) + 2) := by
  have hcoeff_mono : ∀ d, visserCoeff m d ≤ visserCoeff n d := fun d => by
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (visserCoeff_mono k d)
  let N : ℕ := 2 ^ n + 1
  have hNm : 2 ^ m < N :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hmn) (Nat.lt_succ_self _)
  rw [visserEval_eq_sum n (Nat.lt_succ_self _) C, visserEval_eq_sum m hNm C,
    ← Finset.sum_sub_distrib]
  calc
    ‖∑ d ∈ Finset.range N, ((visserCoeff n d : ℂ) • C ^ d - (visserCoeff m d : ℂ) • C ^ d)‖
        ≤ ∑ d ∈ Finset.range N,
            ‖((visserCoeff n d - visserCoeff m d : ℝ) : ℂ) • C ^ d‖ := by
          refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun d _ => ?_)
          rw [← sub_smul, Complex.ofReal_sub]
    _ ≤ ∑ d ∈ Finset.range N, (visserCoeff n d - visserCoeff m d) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hnn : 0 ≤ visserCoeff n d - visserCoeff m d := sub_nonneg.mpr (hcoeff_mono d)
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hnn]
          exact mul_le_of_le_one_right hnn
            (norm_pow_le_one_of_le_one hCn d)
    _ = visserScalar n - visserScalar m := by
          rw [Finset.sum_sub_distrib, sum_visserCoeff n (Nat.lt_succ_self _),
            sum_visserCoeff m hNm]
    _ ≤ 1 - visserScalar m := by linarith [(visserScalar_bounds n).2.1]
    _ ≤ 2 / ((m : ℝ) + 2) := (visserScalar_bounds m).2.2

private lemma visserSqrt_tendsto {B : H →L[ℂ] H} (hB0 : 0 ≤ B) (hB1 : B ≤ 1) :
    ∃ S : H →L[ℂ] H,
      Tendsto (fun m => (1 : H →L[ℂ] H) - visserEval m (1 - B)) atTop (𝓝 S) ∧
      0 ≤ S ∧ S ≤ 1 ∧ S * S = B ∧
      (∀ A : H →L[ℂ] H, A * B = B * A → A * S = S * A) := by
  let C : H →L[ℂ] H := 1 - B
  have hC0 : 0 ≤ C := sub_nonneg.mpr hB1
  have hC1 : C ≤ 1 := sub_le_self 1 hB0
  have hCn : ‖C‖ ≤ 1 := by
    simpa using opNorm_le_of_nonneg_of_le zero_le_one hC0 (by simpa using hC1)
  have hcauchy : CauchySeq (fun m => visserEval m C) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    refine ⟨M, fun n hn m hm => ?_⟩
    have hMbd : 2 / ((M : ℝ) + 2) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 < (M : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hM
      linarith
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · refine (visserEval_dist_le hmn hCn).trans_lt (lt_of_le_of_lt ?_ hMbd)
      exact div_le_div_of_nonneg_left zero_le_two (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hm 2)
    · rw [norm_sub_rev]
      refine (visserEval_dist_le hnm hCn).trans_lt (lt_of_le_of_lt ?_ hMbd)
      exact div_le_div_of_nonneg_left zero_le_two (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 2)
  obtain ⟨R, hR⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfix : R = ((1 / 2 : ℝ) : ℂ) • (C + R * R) := by
    have hl : Tendsto (fun m => visserEval (m + 1) C) atTop (𝓝 R) :=
      hR.comp (tendsto_add_atTop_nat 1)
    have hr : Tendsto (fun m => ((1 / 2 : ℝ) : ℂ) • (C + visserEval m C * visserEval m C))
        atTop (𝓝 (((1 / 2 : ℝ) : ℂ) • (C + R * R))) :=
      (hR.mul hR |>.const_add C).const_smul ((1 / 2 : ℝ) : ℂ)
    exact tendsto_nhds_unique (hl.congr fun m => visserEval_succ m C) hr
  let S : H →L[ℂ] H := 1 - R
  have hS : Tendsto (fun m => (1 : H →L[ℂ] H) - visserEval m C) atTop (𝓝 S) :=
    tendsto_const_nhds.sub hR
  have hS0 : 0 ≤ S :=
    nonneg_of_tendsto hS fun m => sub_nonneg.mpr (visserEval_le_one m hC0 hC1)
  have hS1 : S ≤ 1 :=
    sub_le_self 1 (nonneg_of_tendsto hR fun m => visserEval_nonneg m hC0)
  have hSsq : S * S = B := by
    have h2R : (2 : ℂ) • R = C + R * R := by
      conv_lhs => rw [hfix]
      rw [smul_smul]
      have : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by push_cast; norm_num
      rw [this, one_smul]
    have hexp : S * S = 1 - (2 : ℂ) • R + R * R := by
      simp only [S, mul_sub, sub_mul, mul_one, one_mul, two_smul]; abel
    rw [hexp, h2R]; simp only [C]; abel
  have hcomm : ∀ A : H →L[ℂ] H, A * B = B * A → A * S = S * A := fun A hAB => by
    have hAC : A * C = C * A := by simp only [C, mul_sub, sub_mul, mul_one, one_mul, hAB]
    have hAR : A * R = R * A := by
      have hl : Tendsto (fun m => A * visserEval m C) atTop (𝓝 (A * R)) :=
        ((continuous_const.mul continuous_id).tendsto R).comp hR
      have hr : Tendsto (fun m => visserEval m C * A) atTop (𝓝 (R * A)) :=
        ((continuous_id.mul continuous_const).tendsto R).comp hR
      exact tendsto_nhds_unique (hl.congr fun m => visserEval_comm m hAC) hr
    simp only [S, mul_sub, sub_mul, mul_one, one_mul, hAR]
  exact ⟨S, hS, hS0, hS1, hSsq, hcomm⟩

private lemma mul_nonneg_of_commute {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A * B = B * A) : 0 ≤ A * B := by
  let M : ℝ := ‖B‖ + 1
  have hMpos : 0 < M := by positivity
  let B' : H →L[ℂ] H := ((M⁻¹ : ℝ) : ℂ) • B
  have hB'0 : 0 ≤ B' := smul_real_nonneg (inv_nonneg.mpr hMpos.le) hB
  have hB'n : ‖B'‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le),
      inv_mul_le_iff₀ hMpos]
    dsimp [M]; linarith
  have hB'1 : B' ≤ 1 := le_one_of_nonneg_of_norm_le_one hB'0 hB'n
  obtain ⟨S, _, hS0, _, hSsq, hScomm⟩ := visserSqrt_tendsto hB'0 hB'1
  have hAS : A * S = S * A := hScomm A (by simp [B', hAB])
  have hSsa : IsSelfAdjoint S := isSelfAdjoint_of_nonneg hS0
  have hAB' : A * B' = star S * A * S := by
    rw [hSsa.star_eq, ← hSsq, ← mul_assoc, hAS]
  have hB_eq : B = (M : ℂ) • B' := by
    simp [B', smul_smul, mul_inv_cancel₀ hMpos.ne']
  rw [hB_eq, mul_smul_comm, hAB']
  exact smul_real_nonneg hMpos.le (conj_nonneg S hA)

private lemma eq_zero_of_nonneg_of_re_inner_zero {T : H →L[ℂ] H} (hT : 0 ≤ T)
    {v : H} (hv : (inner ℂ (T v) v).re = 0) : T v = 0 := by
  let M : ℝ := ‖T‖ + 1
  have hMpos : 0 < M := by positivity
  let T' : H →L[ℂ] H := ((M⁻¹ : ℝ) : ℂ) • T
  have hT'0 : 0 ≤ T' := smul_real_nonneg (inv_nonneg.mpr hMpos.le) hT
  have hT'1 : T' ≤ 1 := le_one_of_nonneg_of_norm_le_one hT'0 (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le),
      inv_mul_le_iff₀ hMpos]
    dsimp [M]; linarith)
  have hsq := norm_apply_sq_le_re_inner hT'0 hT'1 v
  have hre : (inner ℂ (T' v) v).re = 0 := by
    simp only [T', smul_apply, inner_smul_left, Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hv, mul_zero]
  rw [hre] at hsq
  have hT'v : T' v = 0 := by
    have : ‖T' v‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (T' v)]) (norm_nonneg _)
    exact norm_eq_zero.mp this
  have : T v = (M : ℂ) • (T' v) := by
    simp [T', smul_smul, mul_inv_cancel₀ hMpos.ne']
  rw [this, hT'v, smul_zero]

private lemma eq_of_nonneg_sq_eq {S T : H →L[ℂ] H} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hsq : S * S = T * T) (hST : S * T = T * S) : S = T := by
  have hSsa : IsSelfAdjoint S := isSelfAdjoint_of_nonneg hS
  have hTsa : IsSelfAdjoint T := isSelfAdjoint_of_nonneg hT
  refine ContinuousLinearMap.ext fun v => ?_
  let w : H := (S - T) v
  have hsum : (S + T) w = 0 := by
    change ((S + T) * (S - T)) v = 0
    have : (S + T) * (S - T) = S * S - T * T := by
      simp only [add_mul, mul_sub, hST]; abel
    rw [this, hsq, sub_self, zero_apply]
  have h0 : (inner ℂ (S w) w).re + (inner ℂ (T w) w).re = 0 := by
    have := congr_arg (fun z => (inner ℂ z w).re) hsum
    simpa [add_apply, inner_add_left, Complex.add_re] using this
  have hSw : S w = 0 := eq_zero_of_nonneg_of_re_inner_zero hS
    (le_antisymm (by linarith [re_inner_nonneg_of_nonneg hT w]) (re_inner_nonneg_of_nonneg hS w))
  have hTw : T w = 0 := eq_zero_of_nonneg_of_re_inner_zero hT
    (le_antisymm (by linarith [re_inner_nonneg_of_nonneg hS w]) (re_inner_nonneg_of_nonneg hT w))
  have hw2 : inner ℂ w w = 0 := by
    change inner ℂ ((S - T) v) w = 0
    rw [inner_selfAdjoint_apply (S - T) (hSsa.sub hTsa), sub_apply,
      hSw, hTw, sub_self, inner_zero_right]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hw2)

/-- Norm-convergent absolute value `|u| = M · (1 - lim_m r_m(1 - (u/M)²))` for any bounded
operator `u` (applied to self-adjoint `u`, where `M = ‖u‖ + 1`). -/
private noncomputable def opAbs (u : H →L[ℂ] H) : H →L[ℂ] H :=
  let M : ℝ := ‖u‖ + 1
  let w : H →L[ℂ] H := ((M⁻¹ : ℝ) : ℂ) • u
  (M : ℂ) • limUnder atTop (fun m => (1 : H →L[ℂ] H) - visserEval m (1 - w * w))

/-- Positive part `u_+ = (1 / 2) • (|u| + u)` of a self-adjoint operator `u`. -/
private noncomputable def opPosPart (u : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 / 2 : ℝ) : ℂ) • (opAbs u + u)

/-- Negative part `u_- = (1 / 2) • (|u| - u)` of a self-adjoint operator `u`. -/
private noncomputable def opNegPart (u : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 / 2 : ℝ) : ℂ) • (opAbs u - u)

private lemma opAbs_spec {u : H →L[ℂ] H} (hu : IsSelfAdjoint u) :
    0 ≤ opAbs u ∧
    opAbs u * opAbs u = u * u ∧
    u ≤ opAbs u ∧
    -u ≤ opAbs u ∧
    (∀ A : H →L[ℂ] H, A * u = u * A → A * opAbs u = opAbs u * A) ∧
    (∀ Mv : VonNeumannAlgebra H, u ∈ Mv → opAbs u ∈ Mv) := by
  let M : ℝ := ‖u‖ + 1
  have hMpos : 0 < M := by positivity
  let w : H →L[ℂ] H := ((M⁻¹ : ℝ) : ℂ) • u
  have hw_sa : IsSelfAdjoint w := smul_real_selfAdjoint M⁻¹ hu
  have hw_norm : ‖w‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hMpos.le),
      inv_mul_le_iff₀ hMpos]
    dsimp [M]; linarith
  obtain ⟨hw_low, hw_high⟩ := interval_of_selfAdjoint hw_sa hw_norm
  simp only [Complex.ofReal_one, one_smul] at hw_low hw_high
  have hw2_0 : 0 ≤ w * w := sq_nonneg_of_selfAdjoint hw_sa
  have hw2_1 : w * w ≤ 1 :=
    le_one_of_nonneg_of_norm_le_one hw2_0
      ((norm_mul_le w w).trans (mul_le_one₀ hw_norm (norm_nonneg w) hw_norm))
  obtain ⟨S, hS, hS0, _, hSsq, hScomm⟩ := visserSqrt_tendsto hw2_0 hw2_1
  have hlim : opAbs u = (M : ℂ) • S := by
    unfold opAbs
    dsimp only [M, w]
    rw [hS.limUnder_eq]
  -- By induction on `m`, `q_m = 1 - visserEval m (1 - w²)` satisfies `w ≤ q_m` and `-w ≤ q_m`.
  let q : ℕ → H →L[ℂ] H := fun m => 1 - visserEval m (1 - w * w)
  have hq_rec : ∀ m, q (m + 1) = q m - ((1 / 2 : ℝ) : ℂ) • (q m * q m - w * w) := fun m => by
    have h2 : ∀ X : H →L[ℂ] H, ((1 / 2 : ℝ) : ℂ) • ((2 : ℂ) • X) = X := fun X => by
      rw [smul_smul]; norm_num
    dsimp only [q]
    rw [visserEval_succ]
    generalize visserEval m (1 - w * w) = r
    have hsq : (1 - r) * (1 - r) - w * w = (1 - w * w) + r * r - (2 : ℂ) • r := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, two_smul]; abel
    rw [hsq, smul_sub, h2 r]
    abel
  have hq_comm : ∀ m, w * q m = q m * w := fun m => by
    have hc : w * (1 - w * w) = (1 - w * w) * w := by
      simp [mul_sub, sub_mul, mul_assoc]
    simp only [q, mul_sub, sub_mul, mul_one, one_mul, visserEval_comm m hc]
  have hq_le1 : ∀ m, q m ≤ 1 := fun m =>
    sub_le_self 1 (visserEval_nonneg m (sub_nonneg.mpr hw2_1))
  have hq_dom : ∀ m, 0 ≤ q m - w ∧ 0 ≤ q m + w := fun m => by
    induction m with
    | zero =>
        simp only [q, visserEval_zero, sub_zero]
        exact ⟨sub_nonneg.mpr hw_high, by simpa [add_comm] using sub_nonneg.mpr hw_low⟩
    | succ m ih =>
        have hcw := hq_comm m
        have h1 : q (m + 1) - w =
            (q m - w) * (1 - ((1 / 2 : ℝ) : ℂ) • (q m + w)) := by
          rw [hq_rec m]
          simp only [mul_sub, sub_mul, mul_one, mul_add, mul_smul_comm, smul_sub,
            smul_add, hcw]
          abel
        have h2 : q (m + 1) + w =
            (q m + w) * (1 - ((1 / 2 : ℝ) : ℂ) • (q m - w)) := by
          rw [hq_rec m]
          simp only [mul_sub, mul_one, add_mul, mul_smul_comm, smul_sub, smul_add, hcw]
          abel
        have h1h : (1 : H →L[ℂ] H) =
            ((1 / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) + ((1 / 2 : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
          rw [← add_smul]; norm_num
        have hf1 : 0 ≤ (1 : H →L[ℂ] H) - ((1 / 2 : ℝ) : ℂ) • (q m + w) := by
          have heq : (1 : H →L[ℂ] H) - ((1 / 2 : ℝ) : ℂ) • (q m + w) =
              ((1 / 2 : ℝ) : ℂ) • ((1 - q m) + (1 - w)) := by
            simp only [smul_add, smul_sub]; conv_lhs => enter [1]; rw [h1h]
            abel
          rw [heq]
          exact smul_real_nonneg (by norm_num)
            (add_nonneg (sub_nonneg.mpr (hq_le1 m)) (sub_nonneg.mpr hw_high))
        have hf2 : 0 ≤ (1 : H →L[ℂ] H) - ((1 / 2 : ℝ) : ℂ) • (q m - w) := by
          have heq : (1 : H →L[ℂ] H) - ((1 / 2 : ℝ) : ℂ) • (q m - w) =
              ((1 / 2 : ℝ) : ℂ) • ((1 - q m) + (w - (-1))) := by
            simp only [smul_add, smul_sub, sub_neg_eq_add]; conv_lhs => enter [1]; rw [h1h]
            abel
          rw [heq]
          exact smul_real_nonneg (by norm_num)
            (add_nonneg (sub_nonneg.mpr (hq_le1 m)) (sub_nonneg.mpr hw_low))
        have hc1 : (q m - w) * (1 - ((1 / 2 : ℝ) : ℂ) • (q m + w)) =
            (1 - ((1 / 2 : ℝ) : ℂ) • (q m + w)) * (q m - w) := by
          simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
            mul_add, add_mul, smul_add, smul_sub, hcw]
          abel
        have hc2 : (q m + w) * (1 - ((1 / 2 : ℝ) : ℂ) • (q m - w)) =
            (1 - ((1 / 2 : ℝ) : ℂ) • (q m - w)) * (q m + w) := by
          simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
            mul_add, add_mul, smul_add, smul_sub, hcw]
          abel
        exact ⟨h1 ▸ mul_nonneg_of_commute ih.1 hf1 hc1,
          h2 ▸ mul_nonneg_of_commute ih.2 hf2 hc2⟩
  have hSw1 : 0 ≤ S - w := nonneg_of_tendsto (hS.sub tendsto_const_nhds) fun m => (hq_dom m).1
  have hSw2 : 0 ≤ S + w := nonneg_of_tendsto (hS.add tendsto_const_nhds) fun m => (hq_dom m).2
  have hu_eq : u = (M : ℂ) • w := by simp [w, smul_smul, mul_inv_cancel₀ hMpos.ne']
  rw [hlim]
  refine ⟨smul_real_nonneg hMpos.le hS0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_smul_comm, hSsq]; conv_rhs => rw [hu_eq, smul_mul_smul_comm]
  · rw [← sub_nonneg, hu_eq, ← smul_sub]
    exact smul_real_nonneg hMpos.le hSw1
  · rw [← sub_nonneg, sub_neg_eq_add, hu_eq, ← smul_add]
    exact smul_real_nonneg hMpos.le hSw2
  · intro A hAu
    have hAw : A * w = w * A := by simp [w, hAu]
    have hAw2 : A * (w * w) = (w * w) * A := by rw [← mul_assoc, hAw, mul_assoc, hAw, mul_assoc]
    rw [mul_smul_comm, smul_mul_assoc, hScomm A hAw2]
  · intro Mv huM
    have hwM : w ∈ Mv := Subalgebra.smul_mem Mv.toSubalgebra huM _
    have hCM : 1 - w * w ∈ Mv :=
      Mv.sub_mem Mv.one_mem (Mv.mul_mem hwM hwM)
    have hqM : ∀ m, (1 : H →L[ℂ] H) - visserEval m (1 - w * w) ∈ Mv := fun m => by
      refine Mv.sub_mem Mv.one_mem ?_
      unfold visserEval
      exact Mv.sum_mem fun d _ => Subalgebra.smul_mem Mv.toSubalgebra (Mv.pow_mem hCM d) _
    exact Subalgebra.smul_mem Mv.toSubalgebra (mem_vna_of_tendsto Mv hS hqM) _

private lemma opPosPart_nonneg {u : H →L[ℂ] H} (hu : IsSelfAdjoint u) : 0 ≤ opPosPart u := by
  have h := (opAbs_spec hu).2.2.2.1
  unfold opPosPart
  exact smul_real_nonneg (by norm_num) (by simpa [sub_neg_eq_add] using sub_nonneg.mpr h)

private lemma opNegPart_nonneg {u : H →L[ℂ] H} (hu : IsSelfAdjoint u) : 0 ≤ opNegPart u :=
  smul_real_nonneg (by norm_num) (sub_nonneg.mpr (opAbs_spec hu).2.2.1)

omit [CompleteSpace H] in
private lemma opPosPart_sub_opNegPart (u : H →L[ℂ] H) : opPosPart u - opNegPart u = u := by
  have heq : opPosPart u - opNegPart u = ((1 / 2 : ℝ) : ℂ) • u + ((1 / 2 : ℝ) : ℂ) • u := by
    simp only [opPosPart, opNegPart, smul_add, smul_sub]; abel
  rw [heq, ← add_smul]
  have : ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 := by norm_num
  rw [this, one_smul]

private lemma le_opPosPart {u : H →L[ℂ] H} (hu : IsSelfAdjoint u) : u ≤ opPosPart u := by
  have h : opPosPart u - u = opNegPart u := by
    conv_lhs => enter [2]; rw [← opPosPart_sub_opNegPart u]
    abel
  rw [← sub_nonneg, h]
  exact opNegPart_nonneg hu

private lemma opPosPart_mul_opNegPart {u : H →L[ℂ] H} (hu : IsSelfAdjoint u) :
    opPosPart u * opNegPart u = 0 := by
  obtain ⟨_, hsq, _, _, hcomm, _⟩ := opAbs_spec hu
  have hc : u * opAbs u = opAbs u * u := hcomm u rfl
  have h0 : (opAbs u + u) * (opAbs u - u) = 0 := by
    simp only [add_mul, mul_sub, hc, hsq]; abel
  simp only [opPosPart, opNegPart, smul_mul_smul_comm, h0, smul_zero]

private lemma opPosPart_comm {A u : H →L[ℂ] H} (hu : IsSelfAdjoint u) (h : A * u = u * A) :
    A * opPosPart u = opPosPart u * A := by
  simp only [opPosPart, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h,
    (opAbs_spec hu).2.2.2.2.1 A h]

private lemma opNegPart_comm {A u : H →L[ℂ] H} (hu : IsSelfAdjoint u) (h : A * u = u * A) :
    A * opNegPart u = opNegPart u * A := by
  simp only [opNegPart, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, h,
    (opAbs_spec hu).2.2.2.2.1 A h]

private lemma opPosPart_mem (Mv : VonNeumannAlgebra H) {u : H →L[ℂ] H} (hu : IsSelfAdjoint u)
    (huM : u ∈ Mv) : opPosPart u ∈ Mv :=
  Subalgebra.smul_mem Mv.toSubalgebra (Mv.add_mem ((opAbs_spec hu).2.2.2.2.2 Mv huM) huM) _

private lemma opPosPart_eq_self_of_nonneg {u : H →L[ℂ] H} (hu : 0 ≤ u) : opPosPart u = u := by
  have hsa : IsSelfAdjoint u := isSelfAdjoint_of_nonneg hu
  obtain ⟨h0, hsq, _, _, hcomm, _⟩ := opAbs_spec hsa
  have habs : opAbs u = u := eq_of_nonneg_sq_eq h0 hu hsq (hcomm u rfl).symm
  simp only [opPosPart, habs, ← two_smul ℂ u, smul_smul]; norm_num

private lemma opPosPart_eq_zero_of_nonpos {u : H →L[ℂ] H} (hu : u ≤ 0) : opPosPart u = 0 := by
  have hnu : 0 ≤ -u := neg_nonneg.mpr hu
  have hsa : IsSelfAdjoint u := by
    have := isSelfAdjoint_of_nonneg hnu
    simpa using this.neg
  obtain ⟨h0, hsq, _, _, hcomm, _⟩ := opAbs_spec hsa
  have habs : opAbs u = -u := eq_of_nonneg_sq_eq h0 hnu (by simpa using hsq)
    (by simpa using (hcomm u rfl).symm)
  simp [opPosPart, habs]

private lemma map_opPosPart_of_mono {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Φ : (H →L[ℂ] H) → (K →L[ℂ] K))
    (hΦadd : ∀ a b, Φ (a + b) = Φ a + Φ b)
    (hΦsmul : ∀ (c : ℂ) (a), Φ (c • a) = c • Φ a)
    (hΦpos : ∀ a, 0 ≤ a → 0 ≤ Φ a)
    {Mv : VonNeumannAlgebra H}
    (hΦmul : ∀ a ∈ Mv, ∀ b ∈ Mv, Φ (a * b) = Φ a * Φ b)
    {u : H →L[ℂ] H} (hu : IsSelfAdjoint u) (huM : u ∈ Mv) (hΦsa : IsSelfAdjoint (Φ u)) :
    Φ (opPosPart u) = opPosPart (Φ u) := by
  obtain ⟨ha0, hasq, _, _, hacomm, hamem⟩ := opAbs_spec hu
  obtain ⟨hb0, hbsq, _, _, hbcomm, _⟩ := opAbs_spec hΦsa
  have haM : opAbs u ∈ Mv := hamem Mv huM
  have hsq : Φ (opAbs u) * Φ (opAbs u) = opAbs (Φ u) * opAbs (Φ u) := by
    rw [← hΦmul _ haM _ haM, hasq, hΦmul _ huM _ huM, hbsq]
  have hcu : Φ u * Φ (opAbs u) = Φ (opAbs u) * Φ u := by
    rw [← hΦmul _ huM _ haM, ← hΦmul _ haM _ huM, hacomm u rfl]
  have hcab : Φ (opAbs u) * opAbs (Φ u) = opAbs (Φ u) * Φ (opAbs u) :=
    hbcomm (Φ (opAbs u)) hcu.symm
  have habs : Φ (opAbs u) = opAbs (Φ u) := eq_of_nonneg_sq_eq (hΦpos _ ha0) hb0 hsq hcab
  simp only [opPosPart, hΦsmul, hΦadd, habs]

private lemma opPosPart_le_of_nonneg {u w : H →L[ℂ] H} (hu : IsSelfAdjoint u) (hw : 0 ≤ w)
    (huw : u ≤ w) (hcomm : u * w = w * u) : opPosPart u ≤ w := by
  have hwsa : IsSelfAdjoint w := isSelfAdjoint_of_nonneg hw
  have hup0 : 0 ≤ opPosPart u := opPosPart_nonneg hu
  have hupsa : IsSelfAdjoint (opPosPart u) := isSelfAdjoint_of_nonneg hup0
  let z : H →L[ℂ] H := w - opPosPart u
  have hzsa : IsSelfAdjoint z := hwsa.sub hupsa
  let zm : H →L[ℂ] H := opNegPart z
  have hzm0 : 0 ≤ zm := opNegPart_nonneg hzsa
  have hup_w : opPosPart u * w = w * opPosPart u := (opPosPart_comm hu hcomm.symm).symm
  have hup_u : opPosPart u * u = u * opPosPart u := (opPosPart_comm hu rfl).symm
  have hup_z : opPosPart u * z = z * opPosPart u := by
    simp only [z, mul_sub, sub_mul, hup_w]
  have hw_z : w * z = z * w := by
    simp only [z, mul_sub, sub_mul, hup_w]
  have hup_zm : opPosPart u * zm = zm * opPosPart u := opNegPart_comm hzsa hup_z
  have hw_zm : w * zm = zm * w := opNegPart_comm hzsa hw_z
  have hz_zm : z * zm = zm * z := opNegPart_comm hzsa rfl
  have hzm_z : zm * z = -(zm * zm) := by
    have h1 : z = opPosPart z - zm := (opPosPart_sub_opNegPart z).symm
    have h2 : zm * opPosPart z = 0 := by
      have hc : opPosPart z * zm = zm * opPosPart z :=
        (opPosPart_comm hzsa hz_zm.symm).symm
      rw [← hc, opPosPart_mul_opNegPart hzsa]
    calc
      zm * z = zm * (opPosPart z - zm) := congr_arg (zm * ·) h1
      _ = zm * opPosPart z - zm * zm := mul_sub ..
      _ = -(zm * zm) := by rw [h2, zero_sub]
  -- First show `opPosPart u * (zm * zm) = 0`.
  have hup_wu : opPosPart u * (w - u) = opPosPart u * z := by
    have hu_eq : u = opPosPart u - opNegPart u := (opPosPart_sub_opNegPart u).symm
    have hw_sub : w - u = z + opNegPart u := by
      dsimp only [z]
      calc w - u = w - (opPosPart u - opNegPart u) := by rw [← hu_eq]
        _ = w - opPosPart u + opNegPart u := by abel
    rw [hw_sub, mul_add, opPosPart_mul_opNegPart hu, add_zero]
  have hprod1 : 0 ≤ zm * (opPosPart u * (w - u)) := by
    have h1 : 0 ≤ opPosPart u * (w - u) :=
      mul_nonneg_of_commute hup0 (sub_nonneg.mpr huw) (by simp [mul_sub, sub_mul, hup_w, hup_u])
    have hc : zm * (opPosPart u * z) = (opPosPart u * z) * zm := by
      rw [← mul_assoc, ← hup_zm, mul_assoc, ← hz_zm, ← mul_assoc]
    rw [hup_wu] at h1 ⊢
    exact mul_nonneg_of_commute hzm0 h1 hc
  have hprod1_eq : zm * (opPosPart u * (w - u)) = -(opPosPart u * (zm * zm)) := by
    rw [hup_wu, ← mul_assoc, ← hup_zm, mul_assoc, hzm_z, mul_neg]
  rw [hprod1_eq] at hprod1
  have hup_zm2_nn : 0 ≤ opPosPart u * (zm * zm) :=
    mul_nonneg_of_commute hup0 (mul_nonneg_of_commute hzm0 hzm0 rfl)
      (by rw [← mul_assoc, hup_zm, mul_assoc, hup_zm, mul_assoc])
  have hup_zm2 : opPosPart u * (zm * zm) = 0 :=
    le_antisymm (neg_nonneg.mp hprod1) hup_zm2_nn
  -- Multiply `z = w - opPosPart u` by `zm * zm` to force `zm ^ 3 = 0`, hence `zm = 0`.
  have hzm3_eq : -(zm * zm * zm) = (zm * zm) * w := by
    have h1 : (zm * zm) * z = (zm * zm) * w - opPosPart u * (zm * zm) := by
      simp only [z, mul_sub]
      congr 1
      rw [mul_assoc, ← hup_zm, ← mul_assoc, ← hup_zm, mul_assoc]
    rw [hup_zm2, sub_zero, mul_assoc, hzm_z, mul_neg, ← mul_assoc] at h1
    exact h1
  have hzm2_0 : 0 ≤ zm * zm := mul_nonneg_of_commute hzm0 hzm0 rfl
  have hzm3_0 : 0 ≤ zm * zm * zm := mul_nonneg_of_commute hzm2_0 hzm0 rfl
  have hzm3_np : zm * zm * zm ≤ 0 := by
    refine neg_nonneg.mp ?_
    rw [hzm3_eq]
    exact mul_nonneg_of_commute hzm2_0 hw
      (by rw [mul_assoc, ← hw_zm, ← mul_assoc, ← hw_zm, mul_assoc])
  have hzm3 : zm * zm * zm = 0 := le_antisymm hzm3_np hzm3_0
  have hzm4 : (zm * zm) * (zm * zm) = 0 := by rw [← mul_assoc, hzm3, zero_mul]
  have hzm2 : zm * zm = 0 :=
    eq_of_nonneg_sq_eq hzm2_0 le_rfl
      (by simpa using hzm4) (by simp)
  have hzm : zm = 0 :=
    eq_of_nonneg_sq_eq hzm0 le_rfl
      (by simpa using hzm2) (by simp)
  have hz_eq : z = opPosPart z := by
    have := (opPosPart_sub_opNegPart z).symm
    change z = opPosPart z - zm at this
    rwa [hzm, sub_zero] at this
  have h0 : 0 ≤ z := by rw [hz_eq]; exact opPosPart_nonneg hzsa
  exact sub_nonneg.mp h0

private lemma opPosPart_mono_of_commute {u v : H →L[ℂ] H} (hu : IsSelfAdjoint u)
    (hv : IsSelfAdjoint v) (huv : u ≤ v) (hcomm : u * v = v * u) :
    opPosPart u ≤ opPosPart v :=
  opPosPart_le_of_nonneg hu (opPosPart_nonneg hv) (huv.trans (le_opPosPart hv))
    (opPosPart_comm hv hcomm)

/-! ### Double-commutant subalgebras and Vigier monotone strong convergence -/

omit [CompleteSpace H] in
private noncomputable def vnaOfSet (G : Set (H →L[ℂ] H)) (hG : ∀ g ∈ G, star g ∈ G) :
    VonNeumannAlgebra H where
  carrier := Set.centralizer G
  mul_mem' := fun {a b} ha hb g hg => by
    have ha' : g * a = a * g := ha g hg
    have hb' : g * b = b * g := hb g hg
    rw [← mul_assoc, ha', mul_assoc, hb', ← mul_assoc]
  one_mem' := fun g _ => by simp
  add_mem' := fun {a b} ha hb g hg => by
    have ha' : g * a = a * g := ha g hg
    have hb' : g * b = b * g := hb g hg
    rw [mul_add, add_mul, ha', hb']
  zero_mem' := fun g _ => by simp
  algebraMap_mem' := fun c g _ => by simp [Algebra.algebraMap_eq_smul_one]
  star_mem' := fun {a} ha g hg => by
    have h := congr_arg star (ha (star g) (hG g hg))
    simpa [star_mul] using h.symm
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer G

private lemma mem_vnaOfSet_iff {G : Set (H →L[ℂ] H)} {hG : ∀ g ∈ G, star g ∈ G}
    {a : H →L[ℂ] H} : a ∈ vnaOfSet G hG ↔ ∀ g ∈ G, g * a = a * g := Iff.rfl

private noncomputable def doubleCommutant (G : Set (H →L[ℂ] H)) (hG : ∀ g ∈ G, star g ∈ G) :
    VonNeumannAlgebra H :=
  (vnaOfSet G hG).commutant

private lemma subset_doubleCommutant {G : Set (H →L[ℂ] H)} (hG : ∀ g ∈ G, star g ∈ G)
    {g : H →L[ℂ] H} (hg : g ∈ G) : g ∈ doubleCommutant G hG := by
  rw [doubleCommutant, VonNeumannAlgebra.mem_commutant_iff]
  intro b hb
  exact (hb g hg).symm

private lemma doubleCommutant_le {G : Set (H →L[ℂ] H)} (hG : ∀ g ∈ G, star g ∈ G)
    (M : VonNeumannAlgebra H) (hGM : G ⊆ (M : Set (H →L[ℂ] H))) :
    doubleCommutant G hG ≤ M := by
  intro a ha
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro b hb
  have hb' : b ∈ vnaOfSet G hG := fun g hg =>
    (VonNeumannAlgebra.mem_commutant_iff.mp hb) g (hGM hg)
  exact (VonNeumannAlgebra.mem_commutant_iff.mp ha) b hb'

/-- Vigier's theorem: every monotone sequence of positive contractions `0 ≤ a_m ≤ 1` in a von
Neumann algebra `M` converges in the strong operator topology to an operator `e ∈ M` with
`0 ≤ e ≤ 1`. -/
private lemma exists_sot_limit_of_monotone {a : ℕ → H →L[ℂ] H}
    (h0 : ∀ m, 0 ≤ a m) (h1 : ∀ m, a m ≤ 1) (hmono : Monotone a) :
    ∃ e : H →L[ℂ] H,
      (∀ v : H, Tendsto (fun m => a m v) atTop (𝓝 (e v))) ∧
      0 ≤ e ∧ e ≤ 1 ∧
      (∀ m, a m ≤ e) ∧
      (∀ M : VonNeumannAlgebra H, (∀ m, a m ∈ M) → e ∈ M) := by
  have hnorm : ∀ m, ‖a m‖ ≤ 1 := fun m => by
    simpa using opNorm_le_of_nonneg_of_le zero_le_one (h0 m) (by simpa using h1 m)
  have hconv : ∀ v : H, ∃ w : H, Tendsto (fun m => a m v) atTop (𝓝 w) := fun v => by
    let r : ℕ → ℝ := fun m => (inner ℂ (a m v) v).re
    have hr_mono : Monotone r := fun _ _ hmn => re_inner_mono (hmono hmn) v
    have hr_bdd : BddAbove (Set.range r) := ⟨‖v‖ ^ 2, by
      rintro _ ⟨m, rfl⟩
      have h := re_inner_mono (h1 m) v
      simp only [one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
      exact_mod_cast h⟩
    have hr_tend : Tendsto r atTop (𝓝 (⨆ m, r m)) := tendsto_atTop_ciSup hr_mono hr_bdd
    have hr_cau : CauchySeq r := hr_tend.cauchySeq
    rw [Metric.cauchySeq_iff] at hr_cau
    have hv_cau : CauchySeq (fun m => a m v) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hr_cau (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖a m v - a n v‖ ^ 2 < ε ^ 2 := by
        rcases le_total n m with hnm | hmn
        · have hd0 : 0 ≤ a m - a n := sub_nonneg.mpr (hmono hnm)
          have hd1 : a m - a n ≤ 1 := (sub_le_self (a m) (h0 n)).trans (h1 m)
          have hle := norm_apply_sq_le_re_inner hd0 hd1 v
          have hre : (inner ℂ ((a m - a n) v) v).re = r m - r n := by
            simp [r, sub_apply, inner_sub_left, Complex.sub_re]
          have hdist : |r m - r n| < ε ^ 2 := by simpa [Real.dist_eq] using hN m hm n hn
          have hsub : ‖(a m - a n) v‖ = ‖a m v - a n v‖ := rfl
          rw [← hsub]
          exact lt_of_le_of_lt hle (by rw [hre]; exact (le_abs_self _).trans_lt hdist)
        · rw [norm_sub_rev]
          have hd0 : 0 ≤ a n - a m := sub_nonneg.mpr (hmono hmn)
          have hd1 : a n - a m ≤ 1 := (sub_le_self (a n) (h0 m)).trans (h1 n)
          have hle := norm_apply_sq_le_re_inner hd0 hd1 v
          have hre : (inner ℂ ((a n - a m) v) v).re = r n - r m := by
            simp [r, sub_apply, inner_sub_left, Complex.sub_re]
          have hdist : |r n - r m| < ε ^ 2 := by simpa [Real.dist_eq] using hN n hn m hm
          have hsub : ‖(a n - a m) v‖ = ‖a n v - a m v‖ := rfl
          rw [← hsub]
          exact lt_of_le_of_lt hle (by rw [hre]; exact (le_abs_self _).trans_lt hdist)
      nlinarith [norm_nonneg (a m v - a n v)]
    exact cauchySeq_tendsto_of_complete hv_cau
  choose f hf using hconv
  let eLin : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := fun u v => tendsto_nhds_unique
        ((hf (u + v)).congr fun m => map_add (a m) u v) ((hf u).add (hf v))
      map_smul' := fun c v => tendsto_nhds_unique
        ((hf (c • v)).congr fun m => map_smul (a m) c v) ((hf v).const_smul c) }
  have hbd : ∀ v : H, ‖eLin v‖ ≤ (1 : ℝ) * ‖v‖ := fun v =>
    le_of_tendsto ((continuous_norm.tendsto _).comp (hf v))
      (Eventually.of_forall fun m =>
        ((a m).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hnorm m) (norm_nonneg v)))
  let e : H →L[ℂ] H := eLin.mkContinuous 1 hbd
  have he : ∀ v : H, Tendsto (fun m => a m v) atTop (𝓝 (e v)) := hf
  have he_sa : IsSelfAdjoint e := by
    rw [isSelfAdjoint_iff, star_eq_adjoint]
    refine ContinuousLinearMap.ext fun u => ext_inner_right ℂ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have hl : Tendsto (fun m => inner ℂ u (a m v)) atTop (𝓝 (inner ℂ u (e v))) :=
      Filter.Tendsto.inner tendsto_const_nhds (he v)
    have hr : Tendsto (fun m => inner ℂ (a m u) v) atTop (𝓝 (inner ℂ (e u) v)) :=
      Filter.Tendsto.inner (he u) tendsto_const_nhds
    have hreq : Tendsto (fun m => inner ℂ u (a m v)) atTop (𝓝 (inner ℂ (e u) v)) :=
      hr.congr fun m => inner_selfAdjoint_apply (a m) (isSelfAdjoint_of_nonneg (h0 m)) u v
    exact tendsto_nhds_unique hl hreq
  have he_re : ∀ v : H, Tendsto (fun m => (inner ℂ (a m v) v).re) atTop
      (𝓝 (inner ℂ (e v) v).re) := fun v =>
    (Complex.continuous_re.tendsto _).comp (Filter.Tendsto.inner (he v) tendsto_const_nhds)
  have he0 : 0 ≤ e := (nonneg_iff_selfAdjoint_and_re e).mpr ⟨he_sa, fun v =>
    ge_of_tendsto (he_re v) (Eventually.of_forall fun m => re_inner_nonneg_of_nonneg (h0 m) v)⟩
  have he1 : e ≤ 1 := (le_iff_of_selfAdjoint he_sa (IsSelfAdjoint.one _)).mpr fun v =>
    le_of_tendsto (he_re v) (Eventually.of_forall fun m => re_inner_mono (h1 m) v)
  have hle : ∀ m, a m ≤ e := fun m =>
    (le_iff_of_selfAdjoint (isSelfAdjoint_of_nonneg (h0 m)) he_sa).mpr fun v =>
      ge_of_tendsto (he_re v)
        ((eventually_ge_atTop m).mono fun n hmn => re_inner_mono (hmono hmn) v)
  have hmem : ∀ M : VonNeumannAlgebra H, (∀ m, a m ∈ M) → e ∈ M := fun M haM => by
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro b hb
    refine ContinuousLinearMap.ext fun v => ?_
    have hl : Tendsto (fun m => b (a m v)) atTop (𝓝 (b (e v))) :=
      (b.continuous.tendsto (e v)).comp (he v)
    have hr : Tendsto (fun m => a m (b v)) atTop (𝓝 (e (b v))) := he (b v)
    exact tendsto_nhds_unique
      (hl.congr fun m => DFunLike.congr_fun
        ((VonNeumannAlgebra.mem_commutant_iff.mp hb) (a m) (haM m)).symm v) hr
  exact ⟨e, he, he0, he1, hle, hmem⟩

omit [CompleteSpace H] in
private lemma sot_commute {a b : ℕ → H →L[ℂ] H} {e f : H →L[ℂ] H}
    (ha : ∀ v, Tendsto (fun m => a m v) atTop (𝓝 (e v)))
    (hb : ∀ v, Tendsto (fun n => b n v) atTop (𝓝 (f v)))
    (hcomm : ∀ m n, a m * b n = b n * a m) : e * f = f * e := by
  have haf : ∀ m, a m * f = f * a m := fun m =>
    ContinuousLinearMap.ext fun v => tendsto_nhds_unique
      (((a m).continuous.tendsto (f v)).comp (hb v))
      ((hb (a m v)).congr fun n => (DFunLike.congr_fun (hcomm m n) v).symm)
  exact ContinuousLinearMap.ext fun v => tendsto_nhds_unique
    (ha (f v))
    (((f.continuous.tendsto (e v)).comp (ha v)).congr fun m =>
      (DFunLike.congr_fun (haf m) v).symm)

end OperatorCalculus



/-! ### The noncommutative four-step rank-one ladder and uniform `ε`-stable irreducibility -/

private abbrev SeqIdx : Type := ℕ → Bool
private abbrev FiberH : Type := lp (fun _ : ℕ => ℂ) 2
private abbrev TotalH : Type := lp (fun _ : SeqIdx × ℕ => ℂ) 2

private lemma not_countable_seqIdx : ¬ Countable (SeqIdx) := by
  intro hc
  have : Nonempty SeqIdx := ⟨fun _ => false⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat SeqIdx
  let diag : SeqIdx := fun n => !(f n n)
  obtain ⟨n, hn⟩ := hf diag
  have h := congr_fun hn n
  change f n n = !(f n n) at h
  cases f n n <;> simp at h

/-- Rank-one operator `ξ ↦ ⟪u, ξ⟫ • v` on a complex Hilbert space. -/
private noncomputable def rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v : E) : E →L[ℂ] E :=
  (innerSL ℂ u).smulRight v

private lemma rankOne_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u v x : E) : rankOne u v x = inner ℂ u x • v := rfl

private lemma isStarProjection_rankOne {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {u : E} (hu : ‖u‖ = 1) : IsStarProjection (rankOne u u) := by
  have huu : inner ℂ u u = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]; simp
  refine ⟨?_, ?_⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    change rankOne u u (rankOne u u x) = rankOne u u x
    simp only [rankOne_apply, inner_smul_right, huu, mul_one]
  · rw [isSelfAdjoint_iff, star_eq_adjoint]
    refine ContinuousLinearMap.ext fun x => ext_inner_right ℂ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, rankOne_apply, rankOne_apply,
      inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]

private lemma rankOne_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {u : E} (hu : ‖u‖ = 1) : 0 ≤ rankOne u u :=
  nonneg_of_isStarProjection (isStarProjection_rankOne hu)

private noncomputable def stdBasis (k : ℕ) : FiberH :=
  lp.single 2 k (1 : ℂ)

private lemma norm_stdBasis (k : ℕ) : ‖stdBasis k‖ = 1 := by
  simp [stdBasis]

private lemma inner_stdBasis_apply (k : ℕ) (x : FiberH) :
    inner ℂ (stdBasis k) x = x k := by
  simp [stdBasis, lp.inner_single_left]

private lemma inner_stdBasis (j k : ℕ) :
    inner ℂ (stdBasis j) (stdBasis k) = if j = k then 1 else 0 := by
  rw [inner_stdBasis_apply, stdBasis, lp.single_apply, Pi.single_apply]

private noncomputable def plusVec (k : ℕ) : FiberH :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (stdBasis k + stdBasis (k + 1))

private noncomputable def minusVec (k : ℕ) : FiberH :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (stdBasis k - stdBasis (k + 1))

private lemma norm_plusVec (k : ℕ) : ‖plusVec k‖ = 1 := by
  have hne : k ≠ k + 1 := by omega
  have hsq : ‖stdBasis k + stdBasis (k + 1)‖ ^ 2 = 2 := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (x := stdBasis k) (y := stdBasis (k + 1)) (by simp [inner_stdBasis])
    rw [norm_stdBasis, norm_stdBasis] at h
    nlinarith
  have hn : ‖stdBasis k + stdBasis (k + 1)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [plusVec, norm_smul, hn, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)]

private lemma norm_minusVec (k : ℕ) : ‖minusVec k‖ = 1 := by
  have hne : k ≠ k + 1 := by omega
  have hsq : ‖stdBasis k - stdBasis (k + 1)‖ ^ 2 = 2 := by
    rw [sub_eq_add_neg]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (x := stdBasis k) (y := -stdBasis (k + 1)) (by simp [inner_stdBasis])
    rw [norm_stdBasis, norm_neg, norm_stdBasis] at h
    nlinarith
  have hn : ‖stdBasis k - stdBasis (k + 1)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  rw [minusVec, norm_smul, hn, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos)]

private noncomputable def basisProj (k : ℕ) : FiberH →L[ℂ] FiberH :=
  rankOne (stdBasis k) (stdBasis k)

private noncomputable def plusProj (k : ℕ) : FiberH →L[ℂ] FiberH :=
  rankOne (plusVec k) (plusVec k)

private noncomputable def minusProj (k : ℕ) : FiberH →L[ℂ] FiberH :=
  rankOne (minusVec k) (minusVec k)

private noncomputable def prefixProj (k : ℕ) : FiberH →L[ℂ] FiberH :=
  ∑ m ∈ Finset.range k, basisProj m

private lemma prefixProj_zero : prefixProj 0 = 0 := by simp [prefixProj]

private lemma prefixProj_succ (k : ℕ) : prefixProj (k + 1) = prefixProj k + basisProj k := by
  simp [prefixProj, Finset.sum_range_succ]

private lemma plusProj_add_minusProj (k : ℕ) :
    plusProj k + minusProj k = basisProj k + basisProj (k + 1) := by
  ext x
  simp only [add_apply, plusProj, minusProj, basisProj, rankOne_apply,
    plusVec, minusVec, inner_smul_left, inner_add_left, inner_sub_left, Complex.conj_ofReal,
    smul_smul, smul_add, smul_sub]
  have hhalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
    norm_num
  generalize (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = s at hhalf ⊢
  generalize inner ℂ (stdBasis k) x = a
  generalize inner ℂ (stdBasis (k + 1)) x = b
  have h1 : (s * a + s * b) * s = (1 / 2 : ℂ) * a + (1 / 2 : ℂ) * b := by
    calc (s * a + s * b) * s = (a + b) * (s * s) := by ring
      _ = (1 / 2 : ℂ) * a + (1 / 2 : ℂ) * b := by rw [hhalf]; ring
  have h2 : (s * a - s * b) * s = (1 / 2 : ℂ) * a - (1 / 2 : ℂ) * b := by
    calc (s * a - s * b) * s = (a - b) * (s * s) := by ring
      _ = (1 / 2 : ℂ) * a - (1 / 2 : ℂ) * b := by rw [hhalf]; ring
  have heq :
      ((s * a + s * b) * s) • stdBasis k + ((s * a + s * b) * s) • stdBasis (k + 1) +
        (((s * a - s * b) * s) • stdBasis k - ((s * a - s * b) * s) • stdBasis (k + 1)) =
      a • stdBasis k + b • stdBasis (k + 1) := by
    rw [h1, h2]; module
  exact congr_arg (fun w : FiberH => w _) heq

private lemma isStarProjection_prefixProj (k : ℕ) : IsStarProjection (prefixProj k) := by
  induction k with
  | zero => rw [prefixProj_zero]; exact isStarProjection_zero
  | succ k ih =>
      rw [prefixProj_succ]
      have hEk : IsStarProjection (basisProj k) := isStarProjection_rankOne (norm_stdBasis k)
      have horth1 : prefixProj k * basisProj k = 0 := by
        refine ContinuousLinearMap.ext fun x => ?_
        change prefixProj k (basisProj k x) = 0
        simp only [prefixProj, sum_apply, basisProj, rankOne_apply, map_smul, inner_stdBasis]
        have hs : ∑ m ∈ Finset.range k,
            (if m = k then (1 : ℂ) else 0) • stdBasis m = 0 :=
          Finset.sum_eq_zero fun m hm => by
            rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hm)), zero_smul]
        rw [hs, smul_zero]
      have horth2 : basisProj k * prefixProj k = 0 := by
        have := congr_arg star horth1
        simpa [star_mul, ih.2.star_eq, hEk.2.star_eq] using this
      refine ⟨?_, ih.2.add hEk.2⟩
      change (prefixProj k + basisProj k) * (prefixProj k + basisProj k) = _
      rw [add_mul, mul_add, mul_add, ih.1.eq, hEk.1.eq, horth1, horth2, add_zero, zero_add]

private lemma norm_prefixProj_sq (k : ℕ) (x : FiberH) :
    ‖prefixProj k x‖ ^ 2 = ∑ m ∈ Finset.range k, ‖x m‖ ^ 2 := by
  have hp := isStarProjection_prefixProj k
  have h1 : ‖prefixProj k x‖ ^ 2 = (inner ℂ (prefixProj k x) x).re := by
    have : inner ℂ (prefixProj k x) (prefixProj k x) = inner ℂ (prefixProj k x) x := by
      calc inner ℂ (prefixProj k x) (prefixProj k x)
          = inner ℂ x ((prefixProj k * prefixProj k) x) :=
              inner_selfAdjoint_apply _ hp.2 _ _
        _ = inner ℂ x (prefixProj k x) := by rw [hp.1.eq]
        _ = inner ℂ (prefixProj k x) x := (inner_selfAdjoint_apply _ hp.2 _ _).symm
    have hsq : inner ℂ (prefixProj k x) (prefixProj k x) =
        ((‖prefixProj k x‖ ^ 2 : ℝ) : ℂ) := by
      simp [inner_self_eq_norm_sq_to_K]
    rw [hsq] at this
    have hre := congr_arg Complex.re this
    rwa [Complex.ofReal_re] at hre
  rw [h1]
  simp only [prefixProj, sum_apply, basisProj, rankOne_apply, sum_inner,
    inner_smul_left, inner_stdBasis_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  change (starRingEnd ℂ (x m) * x m).re = ‖x m‖ ^ 2
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re]

private lemma prefixProj_le_one (k : ℕ) : prefixProj k ≤ 1 := by
  have hp := isStarProjection_prefixProj k
  have h1p : IsStarProjection (1 - prefixProj k) := isStarProjection_one_sub hp
  exact sub_nonneg.mp (nonneg_of_isStarProjection h1p)

/-- Four-step noncommuting positive ladder `X_n(ω)` on `ℓ²(ℕ, ℂ)` encoding `ω : ℕ → Bool`. -/
private noncomputable def fiberLadder (ω : SeqIdx) (n : ℕ) : FiberH →L[ℂ] FiberH :=
  let k : ℕ := n / 4
  let r : ℕ := n % 4
  if r = 0 then
    prefixProj k + ((1 / 2 : ℝ) : ℂ) • basisProj k
  else if r = 1 then
    prefixProj k + ((3 / 4 : ℝ) : ℂ) • basisProj k
  else if r = 2 then
    prefixProj k + ((3 / 4 : ℝ) : ℂ) • basisProj k + ((1 / 4 : ℝ) : ℂ) • plusProj k
  else
    prefixProj k + ((3 / 4 : ℝ) : ℂ) • basisProj k + ((1 / 4 : ℝ) : ℂ) • plusProj k +
      (if ω k then ((1 / 4 : ℝ) : ℂ) • minusProj k else 0)

private lemma fiberLadder_four_mul (ω : SeqIdx) (k : ℕ) :
    fiberLadder ω (4 * k) = prefixProj k + ((1 / 2 : ℝ) : ℂ) • basisProj k := by
  have hd : 4 * k / 4 = k := by omega
  have hm : 4 * k % 4 = 0 := by omega
  simp [fiberLadder, hd, hm]

private lemma fiberLadder_four_mul_add_one (ω : SeqIdx) (k : ℕ) :
    fiberLadder ω (4 * k + 1) = prefixProj k + ((3 / 4 : ℝ) : ℂ) • basisProj k := by
  have hd : (4 * k + 1) / 4 = k := by omega
  have hm : (4 * k + 1) % 4 = 1 := by omega
  simp [fiberLadder, hd, hm]

private lemma fiberLadder_four_mul_add_two (ω : SeqIdx) (k : ℕ) :
    fiberLadder ω (4 * k + 2) =
      prefixProj k + ((3 / 4 : ℝ) : ℂ) • basisProj k + ((1 / 4 : ℝ) : ℂ) • plusProj k := by
  have hd : (4 * k + 2) / 4 = k := by omega
  have hm : (4 * k + 2) % 4 = 2 := by omega
  simp [fiberLadder, hd, hm]

private lemma fiberLadder_four_mul_add_three (ω : SeqIdx) (k : ℕ) :
    fiberLadder ω (4 * k + 3) =
      prefixProj k + ((3 / 4 : ℝ) : ℂ) • basisProj k + ((1 / 4 : ℝ) : ℂ) • plusProj k +
        (if ω k then ((1 / 4 : ℝ) : ℂ) • minusProj k else 0) := by
  have hd : (4 * k + 3) / 4 = k := by omega
  have hm : (4 * k + 3) % 4 = 3 := by omega
  simp [fiberLadder, hd, hm]

private lemma fiberLadder_step_nonneg (ω : SeqIdx) (n : ℕ) :
    fiberLadder ω n ≤ fiberLadder ω (n + 1) := by
  let k : ℕ := n / 4
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have hEk : 0 ≤ basisProj k := rankOne_nonneg (norm_stdBasis k)
  have hEk1 : 0 ≤ basisProj (k + 1) := rankOne_nonneg (norm_stdBasis (k + 1))
  have hRk : 0 ≤ plusProj k := rankOne_nonneg (norm_plusVec k)
  have hMk : 0 ≤ minusProj k := rankOne_nonneg (norm_minusVec k)
  rw [← sub_nonneg]
  rcases hmod with h0 | h1 | h2 | h3
  · have hn : n = 4 * k := by omega
    rw [hn, fiberLadder_four_mul_add_one, fiberLadder_four_mul]
    have : prefixProj k + ((3 / 4 : ℝ) : ℂ) • basisProj k -
        (prefixProj k + ((1 / 2 : ℝ) : ℂ) • basisProj k) =
        ((1 / 4 : ℝ) : ℂ) • basisProj k := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]; norm_num
    rw [this]; exact smul_real_nonneg (by norm_num) hEk
  · have hn : n = 4 * k + 1 := by omega
    rw [hn, show 4 * k + 1 + 1 = 4 * k + 2 by omega,
      fiberLadder_four_mul_add_two, fiberLadder_four_mul_add_one, add_sub_cancel_left]
    exact smul_real_nonneg (by norm_num) hRk
  · have hn : n = 4 * k + 2 := by omega
    rw [hn, show 4 * k + 2 + 1 = 4 * k + 3 by omega,
      fiberLadder_four_mul_add_three, fiberLadder_four_mul_add_two, add_sub_cancel_left]
    cases ω k
    · simp
    · simp only [↓reduceIte]; exact smul_real_nonneg (by norm_num) hMk
  · have hn : n = 4 * k + 3 := by omega
    rw [hn, show 4 * k + 3 + 1 = 4 * (k + 1) by omega,
      fiberLadder_four_mul, fiberLadder_four_mul_add_three, prefixProj_succ]
    have hpm : ((1 / 4 : ℝ) : ℂ) • plusProj k + ((1 / 4 : ℝ) : ℂ) • minusProj k =
        ((1 / 4 : ℝ) : ℂ) • basisProj k + ((1 / 4 : ℝ) : ℂ) • basisProj (k + 1) := by
      rw [← smul_add, plusProj_add_minusProj, smul_add]
    have hsplitE : basisProj k =
        ((3 / 4 : ℝ) : ℂ) • basisProj k + ((1 / 4 : ℝ) : ℂ) • basisProj k := by
      rw [← add_smul]; norm_num
    have hsplitE1 : ((1 / 2 : ℝ) : ℂ) • basisProj (k + 1) =
        ((1 / 4 : ℝ) : ℂ) • basisProj (k + 1) + ((1 / 4 : ℝ) : ℂ) • basisProj (k + 1) := by
      rw [← add_smul]; norm_num
    cases ω k
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hid : prefixProj k + basisProj k + ((1 / 2 : ℝ) : ℂ) • basisProj (k + 1) -
          (prefixProj k + ((3 / 4 : ℝ) : ℂ) • basisProj k + ((1 / 4 : ℝ) : ℂ) • plusProj k) =
          ((1 / 4 : ℝ) : ℂ) • minusProj k + ((1 / 4 : ℝ) : ℂ) • basisProj (k + 1) := by
        have h1 : ((1 / 4 : ℝ) : ℂ) • basisProj k + ((1 / 4 : ℝ) : ℂ) • basisProj (k + 1) -
            ((1 / 4 : ℝ) : ℂ) • plusProj k = ((1 / 4 : ℝ) : ℂ) • minusProj k := by
          rw [← hpm]; abel
        calc
          _ = (((1 / 4 : ℝ) : ℂ) • basisProj k + ((1 / 4 : ℝ) : ℂ) • basisProj (k + 1) -
                ((1 / 4 : ℝ) : ℂ) • plusProj k) +
              ((1 / 4 : ℝ) : ℂ) • basisProj (k + 1) := by
            conv_lhs => enter [1, 1, 2]; rw [hsplitE]
            conv_lhs => enter [1, 2]; rw [hsplitE1]
            abel
          _ = _ := by rw [h1]
      rw [hid]
      exact add_nonneg (smul_real_nonneg (by norm_num) hMk) (smul_real_nonneg (by norm_num) hEk1)
    · simp only [↓reduceIte]
      have hid : prefixProj k + basisProj k + ((1 / 2 : ℝ) : ℂ) • basisProj (k + 1) -
          (prefixProj k + ((3 / 4 : ℝ) : ℂ) • basisProj k + ((1 / 4 : ℝ) : ℂ) • plusProj k +
            ((1 / 4 : ℝ) : ℂ) • minusProj k) =
          ((1 / 4 : ℝ) : ℂ) • basisProj (k + 1) := by
        rw [show prefixProj k + ((3 / 4 : ℝ) : ℂ) • basisProj k +
              ((1 / 4 : ℝ) : ℂ) • plusProj k + ((1 / 4 : ℝ) : ℂ) • minusProj k =
            prefixProj k + ((3 / 4 : ℝ) : ℂ) • basisProj k +
              (((1 / 4 : ℝ) : ℂ) • plusProj k + ((1 / 4 : ℝ) : ℂ) • minusProj k) by abel,
          hpm]
        conv_lhs => enter [1, 1, 2]; rw [hsplitE]
        conv_lhs => enter [1, 2]; rw [hsplitE1]
        abel
      rw [hid]
      exact smul_real_nonneg (by norm_num) hEk1

private lemma fiberLadder_mono (ω : SeqIdx) : Monotone (fiberLadder ω) :=
  monotone_nat_of_le_succ (fiberLadder_step_nonneg ω)

private lemma fiberLadder_nonneg (ω : SeqIdx) (n : ℕ) : 0 ≤ fiberLadder ω n := by
  refine (?_ : 0 ≤ fiberLadder ω 0).trans (fiberLadder_mono ω (Nat.zero_le n))
  rw [show (0 : ℕ) = 4 * 0 from rfl, fiberLadder_four_mul, prefixProj_zero, zero_add]
  exact smul_real_nonneg (by norm_num) (rankOne_nonneg (norm_stdBasis 0))

private lemma fiberLadder_le_one (ω : SeqIdx) (n : ℕ) : fiberLadder ω n ≤ 1 := by
  have hle : fiberLadder ω n ≤ fiberLadder ω (4 * (n + 1)) :=
    fiberLadder_mono ω (by omega)
  refine hle.trans ?_
  rw [fiberLadder_four_mul]
  have h1 : prefixProj (n + 1) + ((1 / 2 : ℝ) : ℂ) • basisProj (n + 1) ≤
      prefixProj (n + 2) := by
    rw [prefixProj_succ (n + 1), ← sub_nonneg]
    have : prefixProj (n + 1) + basisProj (n + 1) -
        (prefixProj (n + 1) + ((1 / 2 : ℝ) : ℂ) • basisProj (n + 1)) =
        ((1 / 2 : ℝ) : ℂ) • basisProj (n + 1) := by
      have hb2 : basisProj (n + 1) =
          ((1 / 2 : ℝ) : ℂ) • basisProj (n + 1) + ((1 / 2 : ℝ) : ℂ) • basisProj (n + 1) := by
        rw [← add_smul]; norm_num
      conv_lhs => enter [1, 2]; rw [hb2]
      abel
    rw [this]
    exact smul_real_nonneg (by norm_num) (rankOne_nonneg (norm_stdBasis (n + 1)))
  exact h1.trans (prefixProj_le_one (n + 2))

private lemma fiberLadder_norm_le_one (ω : SeqIdx) (n : ℕ) : ‖fiberLadder ω n‖ ≤ 1 := by
  simpa using opNorm_le_of_nonneg_of_le zero_le_one (fiberLadder_nonneg ω n)
    (by simpa using fiberLadder_le_one ω n)

private lemma fiberLadder_recover_basis (ω : SeqIdx) (k : ℕ) :
    basisProj k = (4 : ℂ) • (fiberLadder ω (4 * k + 1) - fiberLadder ω (4 * k)) := by
  rw [fiberLadder_four_mul_add_one, fiberLadder_four_mul, add_sub_add_left_eq_sub,
    ← sub_smul, smul_smul]
  norm_num

private lemma fiberLadder_recover_plus (ω : SeqIdx) (k : ℕ) :
    plusProj k = (4 : ℂ) • (fiberLadder ω (4 * k + 2) - fiberLadder ω (4 * k + 1)) := by
  rw [fiberLadder_four_mul_add_two, fiberLadder_four_mul_add_one, add_sub_cancel_left, smul_smul]
  norm_num

private lemma fiberLadder_recover_prefix (ω : SeqIdx) (k : ℕ) :
    prefixProj k = (3 : ℂ) • fiberLadder ω (4 * k) - (2 : ℂ) • fiberLadder ω (4 * k + 1) := by
  rw [fiberLadder_four_mul, fiberLadder_four_mul_add_one, smul_add, smul_add, smul_smul, smul_smul]
  have hc : (3 : ℂ) * ((1 / 2 : ℝ) : ℂ) = (2 : ℂ) * ((3 / 4 : ℝ) : ℂ) := by push_cast; norm_num
  have hp : (3 : ℂ) • prefixProj k - (2 : ℂ) • prefixProj k = prefixProj k := by
    rw [← sub_smul]; norm_num
  rw [hc, add_sub_add_right_eq_sub, hp]

private lemma fiberLadder_recover_bit (ω : SeqIdx) (k : ℕ) :
    fiberLadder ω (4 * k + 3) - fiberLadder ω (4 * k + 2) =
      if ω k then ((1 / 4 : ℝ) : ℂ) • minusProj k else 0 := by
  rw [fiberLadder_four_mul_add_three, fiberLadder_four_mul_add_two, add_sub_cancel_left]

/-- Minimal-cutoff descent: a projection on `ℓ²(ℕ, ℂ)` that nearly annihilates every basis vector
and nearly commutes with every prefix projection `prefixProj k` must vanish. -/
private lemma proj_eq_zero_of_basis_and_prefix_small {T : FiberH →L[ℂ] FiberH}
    (hT : IsStarProjection T)
    (hbasis : ∀ k : ℕ, ‖T (stdBasis k)‖ ≤ (9 / 50 : ℝ))
    (hpref : ∀ k : ℕ, ‖(1 - T) * prefixProj k * T‖ ≤ (5 / 64 : ℝ)) :
    T = 0 := by
  classical
  by_contra hne
  have hex_unit : ∃ v₀ : FiberH, T v₀ = v₀ ∧ ‖v₀‖ = 1 := by
    have hex : ∃ x : FiberH, T x ≠ 0 := by
      by_contra hall
      exact hne (ContinuousLinearMap.ext fun x => not_ne_iff.mp fun h => hall ⟨x, h⟩)
    obtain ⟨x, hx⟩ := hex
    have hpos : 0 < ‖T x‖ := norm_pos_iff.mpr hx
    refine ⟨((‖T x‖⁻¹ : ℝ) : ℂ) • T x, ?_, ?_⟩
    · rw [map_smul]; exact congr_arg _ (DFunLike.congr_fun hT.1.eq x)
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']
  let Pnat : ℕ → Prop := fun k =>
    ∃ u : FiberH, T u = u ∧ ‖u‖ = 1 ∧ (1 / 2 : ℝ) ≤ ‖prefixProj k u‖ ^ 2
  have hex_k : ∃ k : ℕ, Pnat k := by
    obtain ⟨v₀, hTv₀, hv₀⟩ := hex_unit
    have hsum : HasSum (fun m : ℕ => ‖v₀ m‖ ^ 2) 1 := by
      have h := lp.hasSum_inner (𝕜 := ℂ) v₀ v₀
      have h1 : inner ℂ v₀ v₀ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv₀]; simp
      rw [h1] at h
      have hre : HasSum (fun m : ℕ => (inner ℂ (v₀ m) (v₀ m)).re) 1 := by
        simpa using Complex.reCLM.hasSum h
      have hterm : (fun m : ℕ => (inner ℂ (v₀ m) (v₀ m)).re) = fun m => ‖v₀ m‖ ^ 2 := by
        funext m
        rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rwa [hterm] at hre
    have htend : Tendsto (fun k => ∑ m ∈ Finset.range k, ‖v₀ m‖ ^ 2) atTop (𝓝 (1 : ℝ)) :=
      hsum.tendsto_sum_nat
    obtain ⟨k, hk⟩ := (htend.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
    exact ⟨k, v₀, hTv₀, hv₀, by rwa [norm_prefixProj_sq]⟩
  let k₀ : ℕ := Nat.find hex_k
  obtain ⟨u, hTu, hu1, huk₀⟩ : Pnat k₀ := Nat.find_spec hex_k
  have hk₀_ne : k₀ ≠ 0 := by
    intro h0
    rw [h0, prefixProj_zero, zero_apply, norm_zero] at huk₀
    norm_num at huk₀
  obtain ⟨j, hj⟩ : ∃ j : ℕ, k₀ = j + 1 := ⟨k₀ - 1, by omega⟩
  rw [hj] at huk₀
  let D : FiberH →L[ℂ] FiberH := prefixProj (j + 1)
  have hD : IsStarProjection D := isStarProjection_prefixProj (j + 1)
  have h1D : IsStarProjection (1 - D) :=
    (isStarProjection_one_sub hD)
  have h1D_norm : ‖(1 : FiberH →L[ℂ] FiberH) - D‖ ≤ 1 := by
    simpa using opNorm_le_of_nonneg_of_le zero_le_one
      (nonneg_of_isStarProjection h1D)
      (by rw [Complex.ofReal_one, one_smul]; exact sub_le_self 1 (nonneg_of_isStarProjection hD))
  let w : FiberH := T (D u)
  have hTw : T w = w := by
    change (T * T) (D u) = T (D u); rw [hT.1.eq]
  have hdiff : ‖D u - w‖ ≤ (5 / 64 : ℝ) := by
    have heq : D u - w = ((1 - T) * D * T) u := by
      simp [w, sub_apply, hTu]
    rw [heq]
    exact (((1 - T) * D * T).le_opNorm u).trans (by rw [hu1, mul_one]; exact hpref (j + 1))
  have hDu_lb : (7 / 10 : ℝ) ≤ ‖D u‖ := by
    have : (7 / 10 : ℝ) ^ 2 ≤ ‖D u‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (D u)]
  have hw_lb : (3 / 5 : ℝ) ≤ ‖w‖ := by
    have htri : ‖D u‖ ≤ ‖w‖ + ‖D u - w‖ := by
      simpa using norm_add_le w (D u - w)
    linarith
  have hw_pos : 0 < ‖w‖ := by linarith
  have h1Dw : ‖(1 - D) w‖ ≤ (5 / 64 : ℝ) := by
    have heq : (1 - D) w = (1 - D) (w - D u) := by
      rw [map_sub]
      have h0 : (1 - D) (D u) = 0 := by
        simp only [sub_apply, one_apply_eq_self]
        change D u - (D * D) u = 0; rw [hD.1.eq, sub_self]
      rw [h0, sub_zero]
    rw [heq]
    exact ((1 - D).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) h1D_norm).trans (by rwa [norm_sub_rev]))
  let what : FiberH := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hTwhat : T what = what := by dsimp only [what]; rw [map_smul, hTw]
  have hwhat1 : ‖what‖ = 1 := by
    dsimp only [what]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']
  have hpyth : ‖D what‖ ^ 2 + ‖(1 - D) what‖ ^ 2 = 1 := by
    have horth : inner ℂ (D what) ((1 - D) what) = 0 := by
      rw [inner_selfAdjoint_apply D hD.2]
      have : D ((1 - D) what) = 0 := by
        change (D * (1 - D)) what = 0
        rw [mul_sub, mul_one, hD.1.eq, sub_self, zero_apply]
      rw [this, inner_zero_right]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (x := D what) (y := (1 - D) what) horth
    have hsum : D what + (1 - D) what = what := by
      simp [sub_apply]
    rw [hsum, hwhat1] at h
    linarith
  have h1Dwhat : ‖(1 - D) what‖ ≤ (5 / 64 : ℝ) / (3 / 5 : ℝ) := by
    dsimp only [what]; rw [map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right h1Dw hw_pos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hw_lb)
  have hcoord : ‖what j‖ ≤ (9 / 50 : ℝ) := by
    rw [← inner_stdBasis_apply j what, ← hTwhat, ← inner_selfAdjoint_apply T hT.2]
    exact (norm_inner_le_norm _ _).trans (by rw [hwhat1, mul_one]; exact hbasis j)
  have hDj_sq : (1 / 2 : ℝ) ≤ ‖prefixProj j what‖ ^ 2 := by
    have hstep : ‖D what‖ ^ 2 = ‖prefixProj j what‖ ^ 2 + ‖what j‖ ^ 2 := by
      simp only [D, norm_prefixProj_sq, Finset.sum_range_succ]
    have h1Dsq : ‖(1 - D) what‖ ^ 2 ≤ ((5 / 64 : ℝ) / (3 / 5 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1Dwhat 2
    have hcsq : ‖what j‖ ^ 2 ≤ (9 / 50 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcoord 2
    linarith
  exact Nat.find_min hex_k (by omega : j < k₀) ⟨what, hTwhat, hwhat1, hDj_sq⟩

/-- Uniform `ε`-stable irreducibility of `fiberLadder ω` for `ε ≤ 1 / 64`: every orthogonal
projection commuting with a family of self-adjoint operators within `1 / 64` of `fiberLadder ω`
is trivial (`0` or `1`). -/
private lemma proj_trivial_of_approx_fiberLadder (ω : SeqIdx) {S : ℕ → FiberH →L[ℂ] FiberH}
    (hclose : ∀ n, ‖fiberLadder ω n - S n‖ ≤ (1 / 64 : ℝ))
    {P : FiberH →L[ℂ] FiberH} (hP : IsStarProjection P)
    (hcomm : ∀ n, P * S n = S n * P) :
    P = 0 ∨ P = 1 := by
  let Q : FiberH →L[ℂ] FiberH := 1 - P
  have hQ : IsStarProjection Q :=
    (isStarProjection_one_sub hP)
  have hPQ : P * Q = 0 := by simp [Q, mul_sub, hP.1.eq]
  have hQP : Q * P = 0 := by simp [Q, sub_mul, hP.1.eq]
  have hPnorm : ‖P‖ ≤ 1 := by
    simpa using opNorm_le_of_nonneg_of_le zero_le_one
      (nonneg_of_isStarProjection hP)
      (by
        rw [Complex.ofReal_one, one_smul, show P = 1 - Q by simp [Q]]
        exact sub_le_self 1 (nonneg_of_isStarProjection hQ))
  have hQnorm : ‖Q‖ ≤ 1 := by
    simpa using opNorm_le_of_nonneg_of_le zero_le_one
      (nonneg_of_isStarProjection hQ)
      (by rw [Complex.ofReal_one, one_smul]; exact sub_le_self 1 (nonneg_of_isStarProjection hP))
  have hcross : ∀ (R₁ R₂ : FiberH →L[ℂ] FiberH),
      ‖R₁‖ ≤ 1 → ‖R₂‖ ≤ 1 → R₁ * R₂ = 0 → (∀ n, R₁ * S n = S n * R₁) →
      ∀ n, ‖R₁ * fiberLadder ω n * R₂‖ ≤ (1 / 64 : ℝ) :=
    fun R₁ R₂ h1 h2 h12 hc n => by
      have heq : R₁ * fiberLadder ω n * R₂ = R₁ * (fiberLadder ω n - S n) * R₂ := by
        have h0 : R₁ * S n * R₂ = 0 := by rw [hc n, mul_assoc, h12, mul_zero]
        simp [mul_sub, sub_mul, h0]
      rw [heq]
      calc
        ‖R₁ * (fiberLadder ω n - S n) * R₂‖
            ≤ ‖R₁‖ * ‖fiberLadder ω n - S n‖ * ‖R₂‖ :=
              (norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg R₂))
        _ ≤ 1 * (1 / 64 : ℝ) * 1 := by
              have hmid : ‖R₁‖ * ‖fiberLadder ω n - S n‖ ≤ 1 * (1 / 64 : ℝ) :=
                mul_le_mul h1 (hclose n) (norm_nonneg _) zero_le_one
              exact mul_le_mul hmid h2 (norm_nonneg _) (by norm_num)
        _ = 1 / 64 := by ring
  have hPXQ : ∀ n, ‖P * fiberLadder ω n * Q‖ ≤ 1 / 64 :=
    hcross P Q hPnorm hQnorm hPQ hcomm
  have hQXP : ∀ n, ‖Q * fiberLadder ω n * P‖ ≤ 1 / 64 :=
    hcross Q P hQnorm hPnorm hQP fun n => by simp [Q, sub_mul, mul_sub, hcomm n]
  have hrank1_prod : ∀ u : FiberH, ‖P * rankOne u u * Q‖ ≤ (1 / 8 : ℝ) →
      ‖P u‖ * ‖Q u‖ ≤ (1 / 8 : ℝ) := fun u hbd => by
    by_cases hQu : Q u = 0
    · rw [hQu, norm_zero, mul_zero]; norm_num
    have hQu_pos : 0 < ‖Q u‖ := norm_pos_iff.mpr hQu
    have happ : (P * rankOne u u * Q) (Q u) = (‖Q u‖ ^ 2 : ℂ) • P u := by
      have hQQ : Q (Q u) = Q u := by change (Q * Q) u = Q u; rw [hQ.1.eq]
      have hiu : inner ℂ u (Q u) = (‖Q u‖ ^ 2 : ℂ) := by
        have : inner ℂ (Q u) (Q u) = inner ℂ u (Q u) := by
          rw [inner_selfAdjoint_apply Q hQ.2, hQQ]
        rw [← this, inner_self_eq_norm_sq_to_K]; simp
      change P (rankOne u u (Q (Q u))) = _
      rw [hQQ, rankOne_apply, hiu, map_smul]
    have hn1 : ‖(P * rankOne u u * Q) (Q u)‖ = ‖Q u‖ ^ 2 * ‖P u‖ := by
      rw [happ, norm_smul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hn2 : ‖(P * rankOne u u * Q) (Q u)‖ ≤ (1 / 8 : ℝ) * ‖Q u‖ :=
      ((P * rankOne u u * Q).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
    rw [hn1] at hn2
    nlinarith
  have hpyth_PQ : ∀ u : FiberH, ‖u‖ = 1 → ‖P u‖ ^ 2 + ‖Q u‖ ^ 2 = 1 := fun u hu => by
    have horth : inner ℂ (P u) (Q u) = 0 := by
      rw [inner_selfAdjoint_apply P hP.2]
      change inner ℂ u ((P * Q) u) = 0
      rw [hPQ, zero_apply, inner_zero_right]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ)
      (x := P u) (y := Q u) horth
    have hsum : P u + Q u = u := by simp [Q, sub_apply]
    rw [hsum, hu] at h
    linarith
  -- Step 1: Each basis vector `e_k` has either `‖P e_k‖ ≤ 9/50` or `‖Q e_k‖ ≤ 9/50`.
  have hbasis_dichot : ∀ k : ℕ,
      ‖P (stdBasis k)‖ ≤ (9 / 50 : ℝ) ∨ ‖Q (stdBasis k)‖ ≤ (9 / 50 : ℝ) := fun k => by
    have hPEQ : ‖P * basisProj k * Q‖ ≤ (1 / 8 : ℝ) := by
      rw [fiberLadder_recover_basis ω k]
      have heq : P * ((4 : ℂ) • (fiberLadder ω (4 * k + 1) - fiberLadder ω (4 * k))) * Q =
          (4 : ℂ) • (P * fiberLadder ω (4 * k + 1) * Q - P * fiberLadder ω (4 * k) * Q) := by
        simp [mul_sub, sub_mul]
      rw [heq, norm_smul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
      have hsub := (norm_sub_le _ _).trans (add_le_add (hPXQ (4 * k + 1)) (hPXQ (4 * k)))
      linarith
    have hprod := hrank1_prod (stdBasis k) hPEQ
    have hsq := hpyth_PQ (stdBasis k) (norm_stdBasis k)
    by_contra hboth
    rcases not_or.mp hboth with ⟨h1, h2⟩
    have hlt1 : (9 / 50 : ℝ) < ‖P (stdBasis k)‖ := not_le.mp h1
    have hlt2 : (9 / 50 : ℝ) < ‖Q (stdBasis k)‖ := not_le.mp h2
    rcases le_total ‖P (stdBasis k)‖ ‖Q (stdBasis k)‖ with hle | hle
    · have hbig : (7 / 10 : ℝ) < ‖Q (stdBasis k)‖ := by nlinarith
      nlinarith
    · have hbig : (7 / 10 : ℝ) < ‖P (stdBasis k)‖ := by nlinarith
      nlinarith
  -- Step 2: The overlap projections `plusProj k` prevent switching between `P` and `Q`.
  have hno_switch : ∀ (R₁ R₂ : FiberH →L[ℂ] FiberH),
      (∀ u, ‖u‖ = 1 → ‖R₁ u‖ ^ 2 + ‖R₂ u‖ ^ 2 = 1) →
      (∀ k, ‖R₁ (plusVec k)‖ * ‖R₂ (plusVec k)‖ ≤ (1 / 8 : ℝ)) →
      ∀ k, ‖R₁ (stdBasis k)‖ ≤ (9 / 50 : ℝ) → ¬ (‖R₂ (stdBasis (k + 1))‖ ≤ (9 / 50 : ℝ)) :=
    fun R₁ R₂ hpy hpl k h1 h2 => by
      have hR1_big : (41 / 50 : ℝ) ≤ ‖R₁ (stdBasis (k + 1))‖ := by
        have hsq := hpy (stdBasis (k + 1)) (norm_stdBasis (k + 1))
        nlinarith [norm_nonneg (R₁ (stdBasis (k + 1))), norm_nonneg (R₂ (stdBasis (k + 1)))]
      have hR2_big : (41 / 50 : ℝ) ≤ ‖R₂ (stdBasis k)‖ := by
        have hsq := hpy (stdBasis k) (norm_stdBasis k)
        nlinarith [norm_nonneg (R₁ (stdBasis k)), norm_nonneg (R₂ (stdBasis k))]
      have hsqrt2_le : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
        rw [Real.sqrt_le_iff]; norm_num
      have hinv_ge : (2 / 3 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (Real.sqrt_pos.mpr two_pos)]; norm_num [hsqrt2_le]
      have hlb1 : (32 / 75 : ℝ) ≤ ‖R₁ (plusVec k)‖ := by
        rw [plusVec, map_smul, map_add, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
        have htri : ‖R₁ (stdBasis (k + 1))‖ - ‖R₁ (stdBasis k)‖ ≤
            ‖R₁ (stdBasis k) + R₁ (stdBasis (k + 1))‖ := by
          have := norm_add_le (R₁ (stdBasis k) + R₁ (stdBasis (k + 1))) (-R₁ (stdBasis k))
          rw [norm_neg, add_neg_cancel_comm] at this
          linarith
        have h16 : (16 / 25 : ℝ) ≤ ‖R₁ (stdBasis k) + R₁ (stdBasis (k + 1))‖ := by linarith
        nlinarith
      have hlb2 : (32 / 75 : ℝ) ≤ ‖R₂ (plusVec k)‖ := by
        rw [plusVec, map_smul, map_add, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2))]
        have htri : ‖R₂ (stdBasis k)‖ - ‖R₂ (stdBasis (k + 1))‖ ≤
            ‖R₂ (stdBasis k) + R₂ (stdBasis (k + 1))‖ := by
          have := norm_add_le (R₂ (stdBasis k) + R₂ (stdBasis (k + 1))) (-R₂ (stdBasis (k + 1)))
          rw [norm_neg, add_neg_cancel_right] at this
          linarith
        have h16 : (16 / 25 : ℝ) ≤ ‖R₂ (stdBasis k) + R₂ (stdBasis (k + 1))‖ := by linarith
        nlinarith
      have hprod := hpl k
      nlinarith
  have hplus_prod : ∀ k, ‖P (plusVec k)‖ * ‖Q (plusVec k)‖ ≤ (1 / 8 : ℝ) := fun k => by
    refine hrank1_prod (plusVec k) ?_
    change ‖P * plusProj k * Q‖ ≤ 1 / 8
    rw [fiberLadder_recover_plus ω k]
    have heq : P * ((4 : ℂ) • (fiberLadder ω (4 * k + 2) - fiberLadder ω (4 * k + 1))) * Q =
        (4 : ℂ) • (P * fiberLadder ω (4 * k + 2) * Q - P * fiberLadder ω (4 * k + 1) * Q) := by
      simp [mul_sub, sub_mul]
    rw [heq, norm_smul, show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
    have hsub := (norm_sub_le _ _).trans (add_le_add (hPXQ (4 * k + 2)) (hPXQ (4 * k + 1)))
    linarith
  have hunif : (∀ k, ‖P (stdBasis k)‖ ≤ (9 / 50 : ℝ)) ∨
      (∀ k, ‖Q (stdBasis k)‖ ≤ (9 / 50 : ℝ)) := by
    rcases hbasis_dichot 0 with hP0 | hQ0
    · left
      intro k
      induction k with
      | zero => exact hP0
      | succ k ih =>
          exact (hbasis_dichot (k + 1)).resolve_right
            (hno_switch P Q hpyth_PQ hplus_prod k ih)
    · right
      intro k
      induction k with
      | zero => exact hQ0
      | succ k ih =>
          exact (hbasis_dichot (k + 1)).resolve_left
            (hno_switch Q P (fun u hu => by rw [add_comm]; exact hpyth_PQ u hu)
              (fun m => by rw [mul_comm]; exact hplus_prod m) k ih)
  -- Step 3: Prefix bounds and minimal-cutoff descent force `P = 0` or `Q = 0`.
  have hQDP : ∀ k, ‖(1 - P) * prefixProj k * P‖ ≤ (5 / 64 : ℝ) := fun k => by
    change ‖Q * prefixProj k * P‖ ≤ 5 / 64
    rw [fiberLadder_recover_prefix ω k]
    have heq : Q * ((3 : ℂ) • fiberLadder ω (4 * k) - (2 : ℂ) • fiberLadder ω (4 * k + 1)) * P =
        (3 : ℂ) • (Q * fiberLadder ω (4 * k) * P) -
          (2 : ℂ) • (Q * fiberLadder ω (4 * k + 1) * P) := by
      simp [mul_sub, sub_mul]
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    linarith [hQXP (4 * k), hQXP (4 * k + 1)]
  have hPDQ : ∀ k, ‖(1 - Q) * prefixProj k * Q‖ ≤ (5 / 64 : ℝ) := fun k => by
    have h1Q : 1 - Q = P := by simp [Q]
    rw [h1Q, fiberLadder_recover_prefix ω k]
    have heq : P * ((3 : ℂ) • fiberLadder ω (4 * k) - (2 : ℂ) • fiberLadder ω (4 * k + 1)) * Q =
        (3 : ℂ) • (P * fiberLadder ω (4 * k) * Q) -
          (2 : ℂ) • (P * fiberLadder ω (4 * k + 1) * Q) := by
      simp [mul_sub, sub_mul]
    rw [heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, show ‖(3 : ℂ)‖ = (3 : ℝ) by norm_num,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
    linarith [hPXQ (4 * k), hPXQ (4 * k + 1)]
  rcases hunif with hPs | hQs
  · exact Or.inl (proj_eq_zero_of_basis_and_prefix_small hP hPs hQDP)
  · have hQ0 : Q = 0 := proj_eq_zero_of_basis_and_prefix_small hQ hQs hPDQ
    exact Or.inr (sub_eq_zero.mp hQ0).symm

/-! ### Block-diagonal Type `I_∞` von Neumann algebra on `ℓ²((ℕ → Bool) × ℕ, ℂ)` -/

private noncomputable def fiberIncl (ω : SeqIdx) : FiberH →L[ℂ] TotalH := by
  classical
  refine LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨fun p => if p.1 = ω then u p.2 else 0, by
          refine memℓp_gen ?_
          have hu : Summable (fun m : ℕ => ‖u m‖ ^ (2 : ENNReal).toReal) :=
            (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp u.2
          have hinj : Function.Injective (fun m : ℕ => (ω, m)) := fun _ _ h => (Prod.mk.inj h).2
          refine ((hinj.hasSum_iff ?_).mp (hu.hasSum.congr fun m => by simp)).summable
          rintro ⟨ω', m⟩ hp
          have hne : ω' ≠ ω := fun he => hp ⟨m, Prod.ext he.symm rfl⟩
          simp [hne]⟩
      map_add' := fun u v => by
        refine Subtype.ext (funext fun ⟨ω', m⟩ => ?_)
        change (if ω' = ω then (u + v) m else (0 : ℂ)) =
          (if ω' = ω then u m else (0 : ℂ)) + (if ω' = ω then v m else (0 : ℂ))
        by_cases h : ω' = ω <;> simp [h]
      map_smul' := fun c u => by
        refine Subtype.ext (funext fun ⟨ω', m⟩ => ?_)
        change (if ω' = ω then (c • u) m else (0 : ℂ)) = c • (if ω' = ω then u m else (0 : ℂ))
        by_cases h : ω' = ω <;> simp [h] }
    1 (fun u => by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      have hu : Summable (fun m : ℕ => ‖u m‖ ^ (2 : ENNReal).toReal) :=
        (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp u.2
      have hinj : Function.Injective (fun m : ℕ => (ω, m)) := fun _ _ h => (Prod.mk.inj h).2
      have hts : (∑' p : SeqIdx × ℕ, ‖if p.1 = ω then u p.2 else (0 : ℂ)‖ ^
          (2 : ENNReal).toReal) = ∑' m : ℕ, ‖u m‖ ^ (2 : ENNReal).toReal := by
        refine ((hinj.hasSum_iff ?_).mp (hu.hasSum.congr fun m => by simp)).tsum_eq
        rintro ⟨ω', m⟩ hp
        have hne : ω' ≠ ω := fun he => hp ⟨m, Prod.ext he.symm rfl⟩
        simp [hne]
      exact le_of_eq (by simp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [hts]))

private noncomputable def fiberRestr (ω : SeqIdx) : TotalH →L[ℂ] FiberH :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        ⟨fun m => v (ω, m), by
          refine memℓp_gen ?_
          have hv := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp v.2
          exact hv.comp_injective fun _ _ h => (Prod.mk.inj h).2⟩
      map_add' := fun _ _ => by ext m; rfl
      map_smul' := fun _ _ => by ext m; rfl }
    1 (fun v => by
      rw [one_mul, lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      have hv := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp v.2
      have hinj : Function.Injective (fun m : ℕ => (ω, m)) := fun _ _ h => (Prod.mk.inj h).2
      have hle : (∑' m : ℕ, ‖v (ω, m)‖ ^ (2 : ENNReal).toReal) ≤
          ∑' p : SeqIdx × ℕ, ‖v p‖ ^ (2 : ENNReal).toReal :=
        Summable.tsum_le_tsum_of_inj (fun m => (ω, m)) hinj
          (fun p _ => Real.rpow_nonneg (norm_nonneg _) _) (fun _ => le_rfl)
          (hv.comp_injective hinj) hv
      exact Real.rpow_le_rpow (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
        hle (by norm_num))

private lemma fiberIncl_apply_same (ω : SeqIdx) (u : FiberH) (m : ℕ) :
    (fiberIncl ω u) (ω, m) = u m := by
  classical
  change (if ω = ω then u m else 0) = u m
  simp

private lemma fiberIncl_apply_ne {ω ω' : SeqIdx} (h : ω' ≠ ω) (u : FiberH) (m : ℕ) :
    (fiberIncl ω u) (ω', m) = 0 := by
  classical
  change (if ω' = ω then u m else 0) = 0
  simp [h]

private lemma fiberRestr_apply (ω : SeqIdx) (v : TotalH) (m : ℕ) :
    (fiberRestr ω v) m = v (ω, m) := rfl

private lemma fiberRestr_comp_incl (ω : SeqIdx) :
    (fiberRestr ω).comp (fiberIncl ω) = ContinuousLinearMap.id ℂ FiberH := by
  ext u m
  simp [fiberRestr_apply, fiberIncl_apply_same]

private lemma inner_fiberIncl_left (ω : SeqIdx) (u : FiberH) (v : TotalH) :
    inner ℂ (fiberIncl ω u) v = inner ℂ u (fiberRestr ω v) := by
  have hu := lp.hasSum_inner (𝕜 := ℂ) u (fiberRestr ω v)
  have hv := lp.hasSum_inner (𝕜 := ℂ) (fiberIncl ω u) v
  have hinj : Function.Injective (fun m : ℕ => (ω, m)) := fun _ _ h => (Prod.mk.inj h).2
  have hcomp : HasSum (fun p : SeqIdx × ℕ => inner ℂ ((fiberIncl ω u) p) (v p))
      (inner ℂ u (fiberRestr ω v)) := by
    refine (hinj.hasSum_iff ?_).mp
      (hu.congr fun m => by simp [fiberRestr_apply, fiberIncl_apply_same])
    rintro ⟨ω', m⟩ hp
    have hne : ω' ≠ ω := fun he => hp ⟨m, Prod.ext he.symm rfl⟩
    simp [fiberIncl_apply_ne hne]
  exact hv.unique hcomp

private lemma adjoint_fiberIncl (ω : SeqIdx) : (fiberIncl ω).adjoint = fiberRestr ω :=
  ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun u => by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_fiberIncl_left]

private lemma adjoint_fiberRestr (ω : SeqIdx) : (fiberRestr ω).adjoint = fiberIncl ω := by
  rw [← adjoint_fiberIncl, ContinuousLinearMap.adjoint_adjoint]

private noncomputable def fiberSectorProj (ω : SeqIdx) : TotalH →L[ℂ] TotalH :=
  (fiberIncl ω).comp (fiberRestr ω)

private lemma isSelfAdjoint_fiberSectorProj (ω : SeqIdx) :
    IsSelfAdjoint (fiberSectorProj ω) := by
  rw [isSelfAdjoint_iff, star_eq_adjoint, fiberSectorProj, ContinuousLinearMap.adjoint_comp,
    adjoint_fiberIncl, adjoint_fiberRestr]

private noncomputable def blockDiagVNA : VonNeumannAlgebra TotalH :=
  vnaOfSet (Set.range fiberSectorProj) (by
    rintro _ ⟨ω, rfl⟩
    exact ⟨ω, (isSelfAdjoint_fiberSectorProj ω).star_eq.symm⟩)

private lemma mem_blockDiagVNA_iff {a : TotalH →L[ℂ] TotalH} :
    a ∈ blockDiagVNA ↔ ∀ ω : SeqIdx, fiberSectorProj ω * a = a * fiberSectorProj ω := by
  simp [blockDiagVNA, mem_vnaOfSet_iff]

private noncomputable def blockCoord (ω : SeqIdx) (a : TotalH →L[ℂ] TotalH) :
    FiberH →L[ℂ] FiberH :=
  (fiberRestr ω).comp (a.comp (fiberIncl ω))

private lemma blockCoord_one (ω : SeqIdx) : blockCoord ω 1 = 1 :=
  fiberRestr_comp_incl ω

private lemma blockCoord_add (ω : SeqIdx) (a b : TotalH →L[ℂ] TotalH) :
    blockCoord ω (a + b) = blockCoord ω a + blockCoord ω b := by
  ext u m; simp [blockCoord]

private lemma blockCoord_sub (ω : SeqIdx) (a b : TotalH →L[ℂ] TotalH) :
    blockCoord ω (a - b) = blockCoord ω a - blockCoord ω b := by
  ext u m; simp [blockCoord]

private lemma blockCoord_smul (ω : SeqIdx) (c : ℂ) (a : TotalH →L[ℂ] TotalH) :
    blockCoord ω (c • a) = c • blockCoord ω a := by
  ext u m; simp [blockCoord]

private lemma blockCoord_star (ω : SeqIdx) (a : TotalH →L[ℂ] TotalH) :
    blockCoord ω (star a) = star (blockCoord ω a) := by
  simp only [star_eq_adjoint, blockCoord, ContinuousLinearMap.adjoint_comp,
    adjoint_fiberIncl, adjoint_fiberRestr, ContinuousLinearMap.comp_assoc]

private lemma blockCoord_mul (ω : SeqIdx) {a b : TotalH →L[ℂ] TotalH} (ha : a ∈ blockDiagVNA) :
    blockCoord ω (a * b) = blockCoord ω a * blockCoord ω b := by
  have hcomm := mem_blockDiagVNA_iff.mp ha ω
  change (fiberRestr ω).comp ((a.comp b).comp (fiberIncl ω)) =
    ((fiberRestr ω).comp (a.comp (fiberIncl ω))).comp
      ((fiberRestr ω).comp (b.comp (fiberIncl ω)))
  have h1 : a.comp (fiberSectorProj ω) = (fiberSectorProj ω).comp a := hcomm.symm
  calc
    (fiberRestr ω).comp ((a.comp b).comp (fiberIncl ω))
        = ((fiberRestr ω).comp (fiberIncl ω)).comp
            ((fiberRestr ω).comp ((a.comp b).comp (fiberIncl ω))) := by
          rw [fiberRestr_comp_incl, ContinuousLinearMap.id_comp]
    _ = (fiberRestr ω).comp (((fiberSectorProj ω).comp a).comp (b.comp (fiberIncl ω))) := by
          simp only [fiberSectorProj, ContinuousLinearMap.comp_assoc]
    _ = (fiberRestr ω).comp ((a.comp (fiberSectorProj ω)).comp (b.comp (fiberIncl ω))) := by
          rw [h1]
    _ = _ := by simp only [fiberSectorProj, ContinuousLinearMap.comp_assoc]

private lemma blockCoord_intertwine (ω : SeqIdx) {a : TotalH →L[ℂ] TotalH}
    (ha : a ∈ blockDiagVNA) :
    a.comp (fiberIncl ω) = (fiberIncl ω).comp (blockCoord ω a) := by
  have hcomm : a.comp (fiberSectorProj ω) = (fiberSectorProj ω).comp a :=
    (mem_blockDiagVNA_iff.mp ha ω).symm
  calc
    a.comp (fiberIncl ω) = a.comp ((fiberIncl ω).comp ((fiberRestr ω).comp (fiberIncl ω))) := by
      rw [fiberRestr_comp_incl, ContinuousLinearMap.comp_id]
    _ = (a.comp (fiberSectorProj ω)).comp (fiberIncl ω) := by
      simp only [fiberSectorProj, ContinuousLinearMap.comp_assoc]
    _ = _ := by rw [hcomm]; simp only [fiberSectorProj, blockCoord, ContinuousLinearMap.comp_assoc]

private lemma blockCoord_norm_le (ω : SeqIdx) (a : TotalH →L[ℂ] TotalH) :
    ‖blockCoord ω a‖ ≤ ‖a‖ := by
  have hri : ‖fiberRestr ω‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hii : ‖fiberIncl ω‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
    have h : ‖fiberIncl ω u‖ ^ 2 = ‖u‖ ^ 2 := by
      have := inner_fiberIncl_left ω u (fiberIncl ω u)
      have hr : fiberRestr ω (fiberIncl ω u) = u :=
        DFunLike.congr_fun (fiberRestr_comp_incl ω) u
      rw [hr, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
      exact_mod_cast this
    rw [one_mul]
    nlinarith [norm_nonneg (fiberIncl ω u), norm_nonneg u]
  calc
    ‖blockCoord ω a‖ ≤ ‖fiberRestr ω‖ * (‖a‖ * ‖fiberIncl ω‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ 1 * (‖a‖ * 1) :=
      mul_le_mul hri (mul_le_mul_of_nonneg_left hii (norm_nonneg a)) (by positivity) zero_le_one
    _ = ‖a‖ := by ring

private lemma blockCoord_nonneg (ω : SeqIdx) {a : TotalH →L[ℂ] TotalH} (ha : 0 ≤ a) :
    0 ≤ blockCoord ω a := by
  rw [nonneg_iff_selfAdjoint_and_re]
  refine ⟨by rw [isSelfAdjoint_iff, ← blockCoord_star, (isSelfAdjoint_of_nonneg ha).star_eq],
    fun u => ?_⟩
  change 0 ≤ (inner ℂ (fiberRestr ω (a (fiberIncl ω u))) u).re
  rw [← adjoint_fiberIncl, ContinuousLinearMap.adjoint_inner_left]
  exact re_inner_nonneg_of_nonneg ha (fiberIncl ω u)

/-- Assemble a uniformly bounded family `T : SeqIdx → (FiberH →L[ℂ] FiberH)` into a block-diagonal
operator on `TotalH`. -/
private noncomputable def mkBlockDiag (T : SeqIdx → FiberH →L[ℂ] FiberH)
    (hT : ∀ ω, ‖T ω‖ ≤ 1) : TotalH →L[ℂ] TotalH :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        ⟨fun p => (T p.1 (fiberRestr p.1 v)) p.2, by
          have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
          have h2eq : (2 : ENNReal).toReal = 2 := by norm_num
          refine memℓp_gen ?_
          have hgoal : (fun p : SeqIdx × ℕ =>
              ‖(T p.1 (fiberRestr p.1 v)) p.2‖ ^ (2 : ENNReal).toReal) =
              fun p : SeqIdx × ℕ => ‖(T p.1 (fiberRestr p.1 v)) p.2‖ ^ 2 := by
            funext p; rw [h2eq, Real.rpow_two]
          rw [hgoal]
          have hv : Summable (fun p : SeqIdx × ℕ => ‖v p‖ ^ 2) := by
            simpa [h2eq] using (memℓp_gen_iff h2).mp v.2
          have hrow : ∀ ω : SeqIdx,
              Summable (fun m : ℕ => ‖(T ω (fiberRestr ω v)) m‖ ^ 2) ∧
              (∑' m : ℕ, ‖(T ω (fiberRestr ω v)) m‖ ^ 2) ≤ ∑' m : ℕ, ‖v (ω, m)‖ ^ 2 := fun ω => by
            let u := T ω (fiberRestr ω v)
            have hu : Summable (fun m : ℕ => ‖u m‖ ^ 2) := by
              simpa [h2eq] using (memℓp_gen_iff h2).mp u.2
            refine ⟨hu, ?_⟩
            have hnu : ∑' m : ℕ, ‖u m‖ ^ 2 = ‖u‖ ^ 2 := by
              have := lp.norm_eq_tsum_rpow h2 u
              rw [h2eq] at this
              simp only [Real.rpow_two] at this
              rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ => sq_nonneg _)]
              norm_num
            have hnr : ∑' m : ℕ, ‖v (ω, m)‖ ^ 2 = ‖fiberRestr ω v‖ ^ 2 := by
              have := lp.norm_eq_tsum_rpow h2 (fiberRestr ω v)
              rw [h2eq] at this
              simp only [Real.rpow_two] at this
              rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ => sq_nonneg _)]
              norm_num
              rfl
            rw [hnu, hnr]
            have hle : ‖u‖ ≤ ‖fiberRestr ω v‖ :=
              ((T ω).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hT ω))
            exact pow_le_pow_left₀ (norm_nonneg u) hle 2
          rw [summable_prod_of_nonneg fun _ => sq_nonneg _]
          refine ⟨fun ω => (hrow ω).1, ?_⟩
          have hv_prod := (summable_prod_of_nonneg fun _ => sq_nonneg _).mp hv
          exact Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _)
            (fun ω => (hrow ω).2) hv_prod.2⟩
      map_add' := fun u v => by
        refine Subtype.ext (funext fun ⟨ω, m⟩ => ?_)
        change (T ω (fiberRestr ω (u + v))) m =
          (T ω (fiberRestr ω u)) m + (T ω (fiberRestr ω v)) m
        simp [map_add]
      map_smul' := fun c v => by
        refine Subtype.ext (funext fun ⟨ω, m⟩ => ?_)
        change (T ω (fiberRestr ω (c • v))) m = c * (T ω (fiberRestr ω v)) m
        simp [map_smul] }
    1 (fun v => by
      have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
      have h2eq : (2 : ENNReal).toReal = 2 := by norm_num
      rw [one_mul, lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
      refine Real.rpow_le_rpow (tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) ?_
        (by rw [h2eq]; norm_num)
      have hfl : (fun i : SeqIdx × ℕ =>
          ‖(T i.1 (fiberRestr i.1 v)) i.2‖ ^ (2 : ENNReal).toReal) =
          fun p : SeqIdx × ℕ => ‖(T p.1 (fiberRestr p.1 v)) p.2‖ ^ 2 := by
        funext p; rw [h2eq, Real.rpow_two]
      have hfr : (fun i : SeqIdx × ℕ => ‖v i‖ ^ (2 : ENNReal).toReal) =
          fun p : SeqIdx × ℕ => ‖v p‖ ^ 2 := by
        funext p; rw [h2eq, Real.rpow_two]
      change (∑' i : SeqIdx × ℕ, ‖(T i.1 (fiberRestr i.1 v)) i.2‖ ^ (2 : ENNReal).toReal) ≤
        ∑' i : SeqIdx × ℕ, ‖v i‖ ^ (2 : ENNReal).toReal
      rw [hfl, hfr]
      have hv : Summable (fun p : SeqIdx × ℕ => ‖v p‖ ^ 2) := by
        simpa [h2eq] using (memℓp_gen_iff h2).mp v.2
      have hvp := (summable_prod_of_nonneg fun _ => sq_nonneg _).mp hv
      have hrow_le : ∀ ω : SeqIdx,
          Summable (fun m : ℕ => ‖(T ω (fiberRestr ω v)) m‖ ^ 2) ∧
          (∑' m : ℕ, ‖(T ω (fiberRestr ω v)) m‖ ^ 2) ≤ ∑' m : ℕ, ‖v (ω, m)‖ ^ 2 := fun ω => by
        let u := T ω (fiberRestr ω v)
        have hu : Summable (fun m : ℕ => ‖u m‖ ^ 2) := by
          simpa [h2eq] using (memℓp_gen_iff h2).mp u.2
        refine ⟨hu, ?_⟩
        have h1 := lp.norm_eq_tsum_rpow h2 u
        have h3 := lp.norm_eq_tsum_rpow h2 (fiberRestr ω v)
        rw [h2eq] at h1 h3; simp only [Real.rpow_two] at h1 h3
        have hs1 : ∑' m : ℕ, ‖u m‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ => sq_nonneg _)]
          norm_num
        have hs2 : ∑' m : ℕ, ‖v (ω, m)‖ ^ 2 = ‖fiberRestr ω v‖ ^ 2 := by
          rw [h3, ← Real.rpow_natCast, ← Real.rpow_mul (tsum_nonneg fun _ => sq_nonneg _)]
          norm_num; rfl
        rw [hs1, hs2]
        exact pow_le_pow_left₀ (norm_nonneg u)
          (((T ω).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hT ω))) 2
      have hw : Summable (fun p : SeqIdx × ℕ => ‖(T p.1 (fiberRestr p.1 v)) p.2‖ ^ 2) :=
        (summable_prod_of_nonneg fun _ => sq_nonneg _).mpr ⟨fun ω => (hrow_le ω).1,
          Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _)
            (fun ω => (hrow_le ω).2) hvp.2⟩
      have hwp := (summable_prod_of_nonneg fun _ => sq_nonneg _).mp hw
      rw [Summable.tsum_prod' hw hwp.1, Summable.tsum_prod' hv hvp.1]
      exact Summable.tsum_le_tsum (fun ω => (hrow_le ω).2) hwp.2 hvp.2)

private lemma mkBlockDiag_apply (T : SeqIdx → FiberH →L[ℂ] FiberH) (hT : ∀ ω, ‖T ω‖ ≤ 1)
    (v : TotalH) (ω : SeqIdx) (m : ℕ) :
    (mkBlockDiag T hT v) (ω, m) = (T ω (fiberRestr ω v)) m := rfl

private lemma mkBlockDiag_mem (T : SeqIdx → FiberH →L[ℂ] FiberH) (hT : ∀ ω, ‖T ω‖ ≤ 1) :
    mkBlockDiag T hT ∈ blockDiagVNA := by
  rw [mem_blockDiagVNA_iff]
  intro ω
  ext v ⟨ω', m⟩
  by_cases h : ω' = ω
  · subst h
    have hr : fiberRestr ω' (fiberSectorProj ω' v) = fiberRestr ω' v := by
      ext k; simp [fiberSectorProj, fiberRestr_apply, fiberIncl_apply_same]
    classical
    change (if ω' = ω' then (fiberRestr ω' (mkBlockDiag T hT v)) m else 0) =
      (T ω' (fiberRestr ω' (fiberSectorProj ω' v))) m
    simp [hr, mkBlockDiag_apply, fiberRestr_apply]
  · have hr : fiberRestr ω' (fiberSectorProj ω v) = 0 := by
      ext k; simp [fiberSectorProj, fiberRestr_apply, fiberIncl_apply_ne h]
    classical
    change (if ω' = ω then (fiberRestr ω (mkBlockDiag T hT v)) m else 0) =
      (T ω' (fiberRestr ω' (fiberSectorProj ω v))) m
    simp [h, hr]

private lemma blockCoord_mkBlockDiag (T : SeqIdx → FiberH →L[ℂ] FiberH) (hT : ∀ ω, ‖T ω‖ ≤ 1)
    (ω : SeqIdx) : blockCoord ω (mkBlockDiag T hT) = T ω := by
  ext u m
  have hr : fiberRestr ω (fiberIncl ω u) = u := DFunLike.congr_fun (fiberRestr_comp_incl ω) u
  simp [blockCoord, fiberRestr_apply, mkBlockDiag_apply, hr]

private lemma mkBlockDiag_le {S T : SeqIdx → FiberH →L[ℂ] FiberH}
    (hS : ∀ ω, ‖S ω‖ ≤ 1) (hT : ∀ ω, ‖T ω‖ ≤ 1) (hle : ∀ ω, S ω ≤ T ω) :
    mkBlockDiag S hS ≤ mkBlockDiag T hT := by
  rw [← sub_nonneg, nonneg_iff_selfAdjoint_and_re]
  have hrow_inner : ∀ (u w : TotalH) (ω : SeqIdx),
      HasSum (fun m : ℕ => inner ℂ (((mkBlockDiag T hT - mkBlockDiag S hS) u) (ω, m)) (w (ω, m)))
        (inner ℂ ((T ω - S ω) (fiberRestr ω u)) (fiberRestr ω w)) := fun u w ω => by
    have h := lp.hasSum_inner (𝕜 := ℂ) ((T ω - S ω) (fiberRestr ω u)) (fiberRestr ω w)
    exact h.congr fun m => by simp [mkBlockDiag_apply, fiberRestr_apply]
  have hsum_all : ∀ u w : TotalH,
      HasSum (fun ω : SeqIdx => inner ℂ ((T ω - S ω) (fiberRestr ω u)) (fiberRestr ω w))
        (inner ℂ ((mkBlockDiag T hT - mkBlockDiag S hS) u) w) := fun u w => by
    let D := mkBlockDiag T hT - mkBlockDiag S hS
    have htot := lp.hasSum_inner (𝕜 := ℂ) (D u) w
    have hs : Summable (fun p : SeqIdx × ℕ => inner ℂ ((D u) p) (w p)) := htot.summable
    exact htot.prod_fiberwise (hrow_inner u w)
  refine ⟨?_, fun v => ?_⟩
  · rw [isSelfAdjoint_iff, star_eq_adjoint]
    refine ContinuousLinearMap.ext fun w => ext_inner_right ℂ fun u => ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 := hsum_all w u
    have h2 : HasSum (fun ω : SeqIdx => inner ℂ (fiberRestr ω w) ((T ω - S ω) (fiberRestr ω u)))
        (inner ℂ w ((mkBlockDiag T hT - mkBlockDiag S hS) u)) := by
      have h3 := Complex.conjCLE.toContinuousLinearMap.hasSum (hsum_all u w)
      simpa [inner_conj_symm] using h3
    have hfn : (fun ω : SeqIdx => inner ℂ ((T ω - S ω) (fiberRestr ω w)) (fiberRestr ω u)) =
        fun ω : SeqIdx => inner ℂ (fiberRestr ω w) ((T ω - S ω) (fiberRestr ω u)) := by
      funext ω
      exact inner_selfAdjoint_apply (T ω - S ω) (isSelfAdjoint_of_le (hle ω)) _ _
    have h1' := h1; rw [hfn] at h1'
    exact h2.unique h1'
  · have hre : HasSum (fun ω : SeqIdx =>
        (inner ℂ ((T ω - S ω) (fiberRestr ω v)) (fiberRestr ω v)).re)
        (inner ℂ ((mkBlockDiag T hT - mkBlockDiag S hS) v) v).re :=
      Complex.reCLM.hasSum (hsum_all v v)
    rw [← hre.tsum_eq]
    exact tsum_nonneg fun ω => re_inner_nonneg_of_nonneg (sub_nonneg.mpr (hle ω)) _

private noncomputable def ladderOp (n : ℕ) : TotalH →L[ℂ] TotalH :=
  mkBlockDiag (fun ω => fiberLadder ω n) (fun ω => fiberLadder_norm_le_one ω n)

private lemma ladderOp_mem (n : ℕ) : ladderOp n ∈ blockDiagVNA :=
  mkBlockDiag_mem _ _

private lemma ladderOp_nonneg (n : ℕ) : 0 ≤ ladderOp n := by
  have h0 : mkBlockDiag (fun _ => (0 : FiberH →L[ℂ] FiberH)) (fun _ => by simp) = 0 := by
    ext v ⟨ω, m⟩; simp [mkBlockDiag_apply]
  rw [← h0]
  exact mkBlockDiag_le _ _ fun ω => fiberLadder_nonneg ω n

private lemma ladderOp_le_one (n : ℕ) : ladderOp n ≤ 1 := by
  have h1 : mkBlockDiag (fun _ => (1 : FiberH →L[ℂ] FiberH)) (fun _ => norm_one_clm_le) = 1 := by
    ext v ⟨ω, m⟩; simp [mkBlockDiag_apply, fiberRestr_apply]
  rw [← h1]
  exact mkBlockDiag_le _ _ fun ω => fiberLadder_le_one ω n

private lemma ladderOp_mono : Monotone ladderOp :=
  fun _ _ hmn => mkBlockDiag_le _ _ fun ω => fiberLadder_mono ω hmn

private lemma ladderOp_tendsto_sot (v : TotalH) :
    Tendsto (fun n => ladderOp n v) atTop (𝓝 v) := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have h2eq : (2 : ENNReal).toReal = 2 := by norm_num
  have hv : Summable (fun p : SeqIdx × ℕ => ‖v p‖ ^ 2) := by
    simpa [h2eq] using (memℓp_gen_iff h2).mp v.2
  have hv_prod := (summable_prod_of_nonneg fun _ => sq_nonneg _).mp hv
  have hcol : Summable (fun m : ℕ => ∑' ω : SeqIdx, ‖v (ω, m)‖ ^ 2) := by
    have hswap : Summable (fun q : ℕ × SeqIdx => ‖v (q.2, q.1)‖ ^ 2) :=
      hv.comp_injective fun ⟨_, _⟩ ⟨_, _⟩ h =>
        Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    exact ((summable_prod_of_nonneg fun _ => sq_nonneg _).mp hswap).2
  have htail : Tendsto (fun k : ℕ =>
      (∑' m : ℕ, ∑' ω : SeqIdx, ‖v (ω, m)‖ ^ 2) -
        ∑ m ∈ Finset.range k, ∑' ω : SeqIdx, ‖v (ω, m)‖ ^ 2) atTop (𝓝 0) := by
    let S : ℝ := ∑' m : ℕ, ∑' ω : SeqIdx, ‖v (ω, m)‖ ^ 2
    have hc : Tendsto (fun k : ℕ => ∑ m ∈ Finset.range k, ∑' ω : SeqIdx, ‖v (ω, m)‖ ^ 2)
        atTop (𝓝 S) := hcol.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun k : ℕ => S - ∑ m ∈ Finset.range k, ∑' ω : SeqIdx, ‖v (ω, m)‖ ^ 2)
        atTop (𝓝 (S - S)) := Filter.Tendsto.const_sub S hc
    rwa [sub_self] at hsub
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := (htail.eventually (Metric.ball_mem_nhds 0 (sq_pos_of_pos hε))).exists
  simp only [Real.dist_eq, sub_zero] at hk
  refine ⟨4 * k, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hd0 : 0 ≤ (1 : TotalH →L[ℂ] TotalH) - ladderOp n := sub_nonneg.mpr (ladderOp_le_one n)
  have hd1 : (1 : TotalH →L[ℂ] TotalH) - ladderOp n ≤ 1 := sub_le_self 1 (ladderOp_nonneg n)
  have hsq1 : ‖ladderOp n v - v‖ ^ 2 ≤ (inner ℂ (((1 - ladderOp n) v)) v).re := by
    rw [norm_sub_rev]
    exact norm_apply_sq_le_re_inner hd0 hd1 v
  -- Dominate `1 - ladderOp n ≤ 1 - mkBlockDiag (fun _ => prefixProj k)`.
  have hdom : (1 : TotalH →L[ℂ] TotalH) - ladderOp n ≤
      1 - mkBlockDiag (fun _ => prefixProj k) (fun _ => by
        simpa using opNorm_le_of_nonneg_of_le zero_le_one
          (nonneg_of_isStarProjection (isStarProjection_prefixProj k))
          (by simpa using prefixProj_le_one k)) := by
    refine sub_le_sub_left ?_ 1
    refine (mkBlockDiag_le _ _ fun ω => ?_).trans (ladderOp_mono hn)
    rw [fiberLadder_four_mul]
    exact le_add_of_nonneg_right (smul_real_nonneg (by norm_num) (rankOne_nonneg (norm_stdBasis k)))
  let Pk : TotalH →L[ℂ] TotalH := mkBlockDiag (fun _ => prefixProj k) (fun _ => by
    simpa using opNorm_le_of_nonneg_of_le zero_le_one
      (nonneg_of_isStarProjection (isStarProjection_prefixProj k))
      (by simpa using prefixProj_le_one k))
  have hre_eq : (inner ℂ ((1 - Pk) v) v).re =
      (∑' m : ℕ, ∑' ω : SeqIdx, ‖v (ω, m)‖ ^ 2) -
        ∑ m ∈ Finset.range k, ∑' ω : SeqIdx, ‖v (ω, m)‖ ^ 2 := by
    have hPkv : ∀ ω m, (Pk v) (ω, m) = if m < k then v (ω, m) else 0 := fun ω m => by
      have hpr : (Pk v) (ω, m) = (prefixProj k (fiberRestr ω v)) m := rfl
      rw [hpr]
      have hsum : prefixProj k (fiberRestr ω v) =
          ∑ j ∈ Finset.range k, (v (ω, j)) • stdBasis j := by
        simp only [prefixProj, sum_apply, basisProj, rankOne_apply, inner_stdBasis_apply,
          fiberRestr_apply]
      rw [hsum, lp.coeFn_sum, Finset.sum_apply]
      have hterm : ∀ j, ((v (ω, j)) • stdBasis j) m = if m = j then v (ω, j) else 0 := fun j => by
        simp [stdBasis, lp.single_apply, Pi.single_apply]
      simp_rw [hterm]
      by_cases hm : m < k
      · rw [if_pos hm, Finset.sum_eq_single m
          (fun j _ hjm => if_neg (Ne.symm hjm))
          (fun hc => (hc (Finset.mem_range.mpr hm)).elim), if_pos rfl]
      · rw [if_neg hm]
        exact Finset.sum_eq_zero fun j hj =>
          if_neg (by have := Finset.mem_range.mp hj; omega)
    have hre1 : (inner ℂ v v).re = ∑' m : ℕ, ∑' ω : SeqIdx, ‖v (ω, m)‖ ^ 2 := by
      have h : HasSum (fun p : SeqIdx × ℕ => (inner ℂ (v p) (v p)).re) (inner ℂ v v).re :=
        Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) v v)
      have heq : (∑' p : SeqIdx × ℕ, (inner ℂ (v p) (v p)).re) =
          ∑' p : SeqIdx × ℕ, ‖v p‖ ^ 2 :=
        tsum_congr fun p => by
          rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]
      rw [← h.tsum_eq, heq]
      have hsw : (∑' p : SeqIdx × ℕ, ‖v p‖ ^ 2) = ∑' q : ℕ × SeqIdx, ‖v (q.2, q.1)‖ ^ 2 :=
        (Equiv.prodComm SeqIdx ℕ).tsum_eq (fun q : ℕ × SeqIdx => ‖v (q.2, q.1)‖ ^ 2)
      rw [hsw]
      have hswap : Summable (fun q : ℕ × SeqIdx => ‖v (q.2, q.1)‖ ^ 2) :=
        hv.comp_injective fun ⟨_, _⟩ ⟨_, _⟩ h' => Prod.ext (Prod.mk.inj h').2 (Prod.mk.inj h').1
      exact Summable.tsum_prod' hswap fun m =>
        ((summable_prod_of_nonneg fun _ => sq_nonneg _).mp hswap).1 m
    have hreP : (inner ℂ (Pk v) v).re =
        ∑ m ∈ Finset.range k, ∑' ω : SeqIdx, ‖v (ω, m)‖ ^ 2 := by
      have h : HasSum (fun p : SeqIdx × ℕ => (inner ℂ ((Pk v) p) (v p)).re)
          (inner ℂ (Pk v) v).re :=
        Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) (Pk v) v)
      have hf : ∀ p : SeqIdx × ℕ,
          (inner ℂ ((Pk v) p) (v p)).re = if p.2 < k then ‖v p‖ ^ 2 else 0 := by
        rintro ⟨ω, m⟩
        dsimp only
        rw [hPkv ω m]
        split_ifs
        · rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]
        · simp
      rw [← h.tsum_eq, tsum_congr hf]
      have hsw : (∑' p : SeqIdx × ℕ, if p.2 < k then ‖v p‖ ^ 2 else 0) =
          ∑' q : ℕ × SeqIdx, if q.1 < k then ‖v (q.2, q.1)‖ ^ 2 else 0 :=
        (Equiv.prodComm SeqIdx ℕ).tsum_eq
          (fun q : ℕ × SeqIdx => if q.1 < k then ‖v (q.2, q.1)‖ ^ 2 else 0)
      rw [hsw]
      have hsw0 : Summable (fun q : ℕ × SeqIdx => ‖v (q.2, q.1)‖ ^ 2) :=
        hv.comp_injective fun ⟨_, _⟩ ⟨_, _⟩ h' =>
          Prod.ext (Prod.mk.inj h').2 (Prod.mk.inj h').1
      have hswap : Summable (fun q : ℕ × SeqIdx =>
          if q.1 < k then ‖v (q.2, q.1)‖ ^ 2 else 0) :=
        Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
          (fun _ => by split_ifs; exacts [le_rfl, sq_nonneg _]) hsw0
      rw [Summable.tsum_prod' hswap fun m =>
        ((summable_prod_of_nonneg fun _ => by split_ifs <;> positivity).mp hswap).1 m]
      have hrow : ∀ m : ℕ, (∑' ω : SeqIdx, if m < k then ‖v (ω, m)‖ ^ 2 else 0) =
          if m < k then ∑' ω : SeqIdx, ‖v (ω, m)‖ ^ 2 else 0 := fun m => by
        split_ifs <;> simp
      rw [tsum_congr hrow, tsum_eq_sum fun m hm => if_neg (by rwa [Finset.mem_range] at hm)]
      exact Finset.sum_congr rfl fun m hm => if_pos (Finset.mem_range.mp hm)
    simp only [sub_apply, one_apply_eq_self, inner_sub_left,
      Complex.sub_re, hre1, hreP]
  have hsq_lt : ‖ladderOp n v - v‖ ^ 2 < ε ^ 2 := by
    have h1 := hsq1.trans (re_inner_mono hdom v)
    rw [hre_eq] at h1
    exact lt_of_le_of_lt h1 ((le_abs_self _).trans_lt hk)
  nlinarith [norm_nonneg (ladderOp n v - v)]

private lemma starProjection_comm_of_mapsTo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (V : Submodule ℂ E) [V.HasOrthogonalProjection]
    {b : E →L[ℂ] E} (hb : ∀ x ∈ V, b x ∈ V) (hbs : ∀ x ∈ V, (star b) x ∈ V) :
    b * V.starProjection = V.starProjection * b := by
  have hV : IsStarProjection V.starProjection := isStarProjection_starProj V
  have h1 : ∀ x : E, V.starProjection (b (V.starProjection x)) = b (V.starProjection x) :=
    fun x => Submodule.starProjection_eq_self_iff.mpr
      (hb _ (Submodule.starProjection_apply_mem V x))
  have h2 : ∀ x : E, V.starProjection ((star b) (V.starProjection x)) =
      (star b) (V.starProjection x) :=
    fun x => Submodule.starProjection_eq_self_iff.mpr
      (hbs _ (Submodule.starProjection_apply_mem V x))
  have heq1 : V.starProjection * b * V.starProjection = b * V.starProjection :=
    ContinuousLinearMap.ext h1
  have heq2 : V.starProjection * b * V.starProjection = V.starProjection * b := by
    have h := congr_arg star (ContinuousLinearMap.ext h2 :
      V.starProjection * star b * V.starProjection = star b * V.starProjection)
    simpa [star_mul, hV.2.star_eq, mul_assoc] using h
  rw [← heq1, heq2]

/-! ### Main negative theorems (Disproof of MathOverflow #243711) -/

/-- Quantitative disproof of Weaver's question: there exist a complex Hilbert space `H`, a von
Neumann algebra `M` on `H`, and a monotone sequence `x : ℕ → H →L[ℂ] H` in `M` with `0 ≤ x n ≤ 1`
converging strongly (and hence in the weak operator topology) to `1` such that for every
`ε ≤ 1 / 64`, any von Neumann subalgebra `M₀ ≤ M` admitting a sequence `y` in `M₀` with
`‖x n - y n‖ ≤ ε` for all `n` contains a continuum-indexed family `(ℕ → Bool) → H →L[ℂ] H` of
pairwise orthogonal nonzero self-adjoint projections, and in particular is not countably
decomposable. -/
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
  refine ⟨TotalH, inferInstance, inferInstance, inferInstance, blockDiagVNA, ladderOp,
    ladderOp_mem, ladderOp_nonneg, ladderOp_le_one, ladderOp_mono, ladderOp_tendsto_sot,
    fun v w => Filter.Tendsto.inner (ladderOp_tendsto_sot v) tendsto_const_nhds, ?_⟩
  intro ε hε M₀ hM₀ ⟨y, hyM, hyclose⟩
  -- Symmetrize `y_n` to self-adjoint `s_n = (1 / 2) • (y_n + star y_n) ∈ M₀`.
  let s : ℕ → TotalH →L[ℂ] TotalH := fun n => ((1 / 2 : ℝ) : ℂ) • (y n + star (y n))
  have hs_sa : ∀ n, IsSelfAdjoint (s n) := fun n => by
    rw [isSelfAdjoint_iff]
    simp only [s, star_smul, Complex.star_def, Complex.conj_ofReal, star_add, star_star, add_comm]
  have hs_mem : ∀ n, s n ∈ M₀ := fun n =>
    Subalgebra.smul_mem M₀.toSubalgebra (M₀.add_mem (hyM n) (star_mem (s := M₀) (hyM n))) _
  have hs_close : ∀ n, ‖ladderOp n - s n‖ ≤ (1 / 64 : ℝ) := fun n => by
    have hxsa : star (ladderOp n) = ladderOp n :=
      (isSelfAdjoint_of_nonneg (ladderOp_nonneg n)).star_eq
    have heq : ladderOp n - s n =
        ((1 / 2 : ℝ) : ℂ) • ((ladderOp n - y n) + star (ladderOp n - y n)) := by
      have hh : ladderOp n =
          ((1 / 2 : ℝ) : ℂ) • ladderOp n + ((1 / 2 : ℝ) : ℂ) • ladderOp n := by
        rw [← add_smul]; norm_num
      simp only [s, star_sub, hxsa, smul_add, smul_sub]
      conv_lhs => enter [1]; rw [hh]
      abel
    rw [heq, norm_smul, Complex.norm_real, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
    have hns : ‖star (ladderOp n - y n)‖ = ‖ladderOp n - y n‖ := by
      rw [star_eq_adjoint]; exact ContinuousLinearMap.adjoint.norm_map _
    have h1 : ‖(ladderOp n - y n) + star (ladderOp n - y n)‖ ≤
        ‖ladderOp n - y n‖ + ‖ladderOp n - y n‖ :=
      (norm_add_le _ _).trans_eq (by rw [hns])
    have h2 := (hyclose n).trans hε
    linarith
  -- Form the double commutant `N = {s_n}'' ≤ M₀ ≤ blockDiagVNA`.
  have hGstar : ∀ g ∈ Set.range s, star g ∈ Set.range s := by
    rintro _ ⟨n, rfl⟩; exact ⟨n, (hs_sa n).star_eq.symm⟩
  let N : VonNeumannAlgebra TotalH := doubleCommutant (Set.range s) hGstar
  have hN_le_M₀ : N ≤ M₀ := doubleCommutant_le hGstar M₀ (by rintro _ ⟨n, rfl⟩; exact hs_mem n)
  have hN_le_M : N ≤ blockDiagVNA := hN_le_M₀.trans hM₀
  have hs_in_N : ∀ n, s n ∈ N := fun n => subset_doubleCommutant hGstar ⟨n, rfl⟩
  -- For each `ω : SeqIdx`, define the central-support projection `z ω` onto
  -- `V ω = ⋂_{a ∈ N, blockCoord ω a = 0} ker a`.
  let V : SeqIdx → Submodule ℂ TotalH := fun ω =>
    ⨅ (a : TotalH →L[ℂ] TotalH) (_ : a ∈ N ∧ blockCoord ω a = 0), LinearMap.ker a.toLinearMap
  have hV_closed : ∀ ω, IsClosed (V ω : Set TotalH) := fun ω => by
    have : (V ω : Set TotalH) =
        ⋂ (a : TotalH →L[ℂ] TotalH) (_ : a ∈ N ∧ blockCoord ω a = 0), {ξ | a ξ = 0} := by
      ext ξ; simp [V]
    rw [this]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_eq a.continuous continuous_const
  have hV_mem : ∀ (ω : SeqIdx) (ξ : TotalH),
      ξ ∈ V ω ↔ ∀ a ∈ N, blockCoord ω a = 0 → a ξ = 0 := fun ω ξ => by
    simp [V]
  let z : SeqIdx → TotalH →L[ℂ] TotalH := fun ω =>
    have : CompleteSpace (V ω) := (hV_closed ω).completeSpace_coe
    (V ω).starProjection
  have hz_proj : ∀ ω, IsStarProjection (z ω) := fun ω => by
    have : CompleteSpace (V ω) := (hV_closed ω).completeSpace_coe
    exact isStarProjection_starProj (V ω)
  have hz_in_N : ∀ ω, z ω ∈ N := fun ω => by
    have : CompleteSpace (V ω) := (hV_closed ω).completeSpace_coe
    change z ω ∈ (vnaOfSet (Set.range s) hGstar).commutant
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro b hb
    have hbinv : ∀ c : TotalH →L[ℂ] TotalH, c ∈ vnaOfSet (Set.range s) hGstar →
        ∀ ξ ∈ V ω, c ξ ∈ V ω := fun c hc ξ hξ => by
      rw [hV_mem] at hξ ⊢
      intro a ha ha0
      have hac : c * a = a * c := (VonNeumannAlgebra.mem_commutant_iff.mp ha) c hc
      change (a * c) ξ = 0
      rw [← hac]; change c (a ξ) = 0; rw [hξ a ha ha0, map_zero]
    exact starProjection_comm_of_mapsTo (V ω) (hbinv b hb)
      (hbinv (star b) (StarMemClass.star_mem hb))
  have hz_central : ∀ ω, ∀ c ∈ N, c * z ω = z ω * c := fun ω c hc => by
    have : CompleteSpace (V ω) := (hV_closed ω).completeSpace_coe
    have hcinv : ∀ d ∈ N, ∀ ξ ∈ V ω, d ξ ∈ V ω := fun d hd ξ hξ => by
      rw [hV_mem] at hξ ⊢
      intro a ha ha0
      have had : a * d ∈ N := N.mul_mem ha hd
      have had0 : blockCoord ω (a * d) = 0 := by
        rw [blockCoord_mul ω (hN_le_M ha), ha0, zero_mul]
      exact hξ (a * d) had had0
    exact starProjection_comm_of_mapsTo (V ω) (hcinv c hc) (hcinv (star c) (star_mem hc))
  have hz_coord_self : ∀ ω, blockCoord ω (z ω) = 1 := fun ω => by
    have : CompleteSpace (V ω) := (hV_closed ω).completeSpace_coe
    ext u m
    have hmem : fiberIncl ω u ∈ V ω := by
      rw [hV_mem]
      intro a ha ha0
      have hint := DFunLike.congr_fun (blockCoord_intertwine ω (hN_le_M ha)) u
      simp only [ContinuousLinearMap.comp_apply, ha0, zero_apply,
        map_zero] at hint
      exact hint
    have hfix : z ω (fiberIncl ω u) = fiberIncl ω u :=
      Submodule.starProjection_eq_self_iff.mpr hmem
    simp [blockCoord, hfix, fiberRestr_apply, fiberIncl_apply_same]
  have hz_ne : ∀ ω, z ω ≠ 0 := fun ω h0 => by
    have h1 : blockCoord ω (z ω) = 0 := by simp [h0, blockCoord]
    rw [hz_coord_self ω] at h1
    have h2 := congr_arg (fun T => ‖T (stdBasis 0)‖) h1
    simp [norm_stdBasis] at h2
  have hz_ann : ∀ ω, ∀ a ∈ N, blockCoord ω a = 0 ↔ a * z ω = 0 := fun ω a ha => by
    have : CompleteSpace (V ω) := (hV_closed ω).completeSpace_coe
    refine ⟨fun ha0 => ContinuousLinearMap.ext fun ξ => ?_, fun haz => ?_⟩
    · exact (hV_mem ω (z ω ξ)).mp (Submodule.starProjection_apply_mem (V ω) ξ) a ha ha0
    · have := congr_arg (blockCoord ω) haz
      rw [blockCoord_mul ω (hN_le_M ha), hz_coord_self ω, mul_one] at this
      simpa [blockCoord] using this
  -- Dichotomy on `z ω₂ * z ω₁`: for every pair `(ω₁, ω₂)`, `blockCoord ω₁ (z ω₂) ∈ {0, 1}`.
  have hz_dichot : ∀ ω₁ ω₂, z ω₂ * z ω₁ = 0 ∨ z ω₂ * z ω₁ = z ω₁ := fun ω₁ ω₂ => by
    let P : FiberH →L[ℂ] FiberH := blockCoord ω₁ (z ω₂)
    have hP : IsStarProjection P := by
      refine ⟨?_, ?_⟩
      · change P * P = P
        rw [← blockCoord_mul ω₁ (hN_le_M (hz_in_N ω₂)), (hz_proj ω₂).1.eq]
      · rw [isSelfAdjoint_iff, ← blockCoord_star, (hz_proj ω₂).2.star_eq]
    have hPcomm : ∀ n, P * blockCoord ω₁ (s n) = blockCoord ω₁ (s n) * P := fun n => by
      rw [← blockCoord_mul ω₁ (hN_le_M (hz_in_N ω₂)),
        ← blockCoord_mul ω₁ (hN_le_M (hs_in_N n)), hz_central ω₂ (s n) (hs_in_N n)]
    have hSclose : ∀ n, ‖fiberLadder ω₁ n - blockCoord ω₁ (s n)‖ ≤ (1 / 64 : ℝ) := fun n => by
      have heq : fiberLadder ω₁ n - blockCoord ω₁ (s n) = blockCoord ω₁ (ladderOp n - s n) := by
        rw [blockCoord_sub, ladderOp, blockCoord_mkBlockDiag]
      rw [heq]
      exact (blockCoord_norm_le ω₁ _).trans (hs_close n)
    rcases proj_trivial_of_approx_fiberLadder ω₁ hSclose hP hPcomm with hP0 | hP1
    · exact Or.inl ((hz_ann ω₁ (z ω₂) (hz_in_N ω₂)).mp hP0)
    · right
      have h1z : 1 - z ω₂ ∈ N := N.sub_mem N.one_mem (hz_in_N ω₂)
      have h1z0 : blockCoord ω₁ (1 - z ω₂) = 0 := by
        rw [blockCoord_sub, blockCoord_one]; dsimp only [P] at hP1; rw [hP1, sub_self]
      have hann := (hz_ann ω₁ (1 - z ω₂) h1z).mp h1z0
      rw [sub_mul, one_mul, sub_eq_zero] at hann
      exact hann.symm
  -- Distinct bitstrings yield orthogonal central-support projections.
  have hz_sep : ∀ ω₁ ω₂ (k : ℕ), ω₁ k = false → ω₂ k = true → z ω₁ * z ω₂ = 0 :=
    fun ω₁ ω₂ k hk1 hk2 => by
      by_contra hne0
      have hcomm12 : z ω₂ * z ω₁ = z ω₁ * z ω₂ := hz_central ω₁ (z ω₂) (hz_in_N ω₂)
      have heq1 : z ω₂ * z ω₁ = z ω₁ := (hz_dichot ω₁ ω₂).resolve_left (by rwa [hcomm12])
      have heq2 : z ω₁ * z ω₂ = z ω₂ := (hz_dichot ω₂ ω₁).resolve_left hne0
      have hzeq : z ω₁ = z ω₂ := by rw [← heq1, hcomm12, heq2]
      let d : TotalH →L[ℂ] TotalH := s (4 * k + 3) - s (4 * k + 2)
      have hd_N : d ∈ N := N.sub_mem (hs_in_N _) (hs_in_N _)
      have hd_sa : IsSelfAdjoint d := (hs_sa _).sub (hs_sa _)
      let u : TotalH →L[ℂ] TotalH := d * d - ((1 / 64 : ℝ) : ℂ) • (1 : TotalH →L[ℂ] TotalH)
      have hu_N : u ∈ N :=
        N.sub_mem (N.mul_mem hd_N hd_N) (Subalgebra.smul_mem N.toSubalgebra N.one_mem _)
      have hu_sa : IsSelfAdjoint u :=
        (isSelfAdjoint_of_nonneg (sq_nonneg_of_selfAdjoint hd_sa)).sub
          (smul_real_selfAdjoint _ (IsSelfAdjoint.one _))
      let a : TotalH →L[ℂ] TotalH := opPosPart u
      have ha_N : a ∈ N := opPosPart_mem N hu_sa hu_N
      have hmap : ∀ ω, blockCoord ω a = opPosPart (blockCoord ω u) := fun ω =>
        map_opPosPart_of_mono (blockCoord ω) (blockCoord_add ω) (blockCoord_smul ω)
          (fun _ => blockCoord_nonneg ω) (fun p hp q _ => blockCoord_mul ω (hN_le_M hp))
          hu_sa hu_N (by rw [isSelfAdjoint_iff, ← blockCoord_star, hu_sa.star_eq])
      -- At `ω₁` (`ω₁ k = false`), `‖blockCoord ω₁ d‖ ≤ 1/32`, so `blockCoord ω₁ u ≤ 0` and
      -- `blockCoord ω₁ a = 0`.
      have hd1_norm : ‖blockCoord ω₁ d‖ ≤ (1 / 32 : ℝ) := by
        have hstep0 : fiberLadder ω₁ (4 * k + 3) - fiberLadder ω₁ (4 * k + 2) = 0 := by
          simp [fiberLadder_recover_bit, hk1]
        have hdecomp : blockCoord ω₁ d =
            blockCoord ω₁ (ladderOp (4 * k + 2) - s (4 * k + 2)) -
              blockCoord ω₁ (ladderOp (4 * k + 3) - s (4 * k + 3)) := by
          simp only [d, blockCoord_sub, ladderOp, blockCoord_mkBlockDiag]
          rw [show blockCoord ω₁ (s (4 * k + 3)) - blockCoord ω₁ (s (4 * k + 2)) =
            (fiberLadder ω₁ (4 * k + 2) - blockCoord ω₁ (s (4 * k + 2))) -
              (fiberLadder ω₁ (4 * k + 3) - blockCoord ω₁ (s (4 * k + 3))) +
              (fiberLadder ω₁ (4 * k + 3) - fiberLadder ω₁ (4 * k + 2)) by abel,
            hstep0, add_zero]
        rw [hdecomp]
        refine (norm_sub_le _ _).trans ?_
        linarith [(blockCoord_norm_le ω₁ _).trans (hs_close (4 * k + 2)),
          (blockCoord_norm_le ω₁ _).trans (hs_close (4 * k + 3))]
      have hu1_np : blockCoord ω₁ u ≤ 0 := by
        have hu1_eq : blockCoord ω₁ u =
            blockCoord ω₁ d * blockCoord ω₁ d - ((1 / 64 : ℝ) : ℂ) • 1 := by
          simp only [u, blockCoord_sub, blockCoord_mul ω₁ (hN_le_M hd_N), blockCoord_smul,
            blockCoord_one]
        rw [hu1_eq, sub_nonpos]
        have hd1_sq : ‖blockCoord ω₁ d * blockCoord ω₁ d‖ ≤ (1 / 64 : ℝ) := by
          calc
            ‖blockCoord ω₁ d * blockCoord ω₁ d‖
                ≤ ‖blockCoord ω₁ d‖ * ‖blockCoord ω₁ d‖ := norm_mul_le _ _
            _ ≤ (1 / 32 : ℝ) * (1 / 32 : ℝ) :=
                mul_le_mul hd1_norm hd1_norm (norm_nonneg _) (by norm_num)
            _ ≤ 1 / 64 := by norm_num
        have hd1_sa : IsSelfAdjoint (blockCoord ω₁ d) := by
          rw [isSelfAdjoint_iff, ← blockCoord_star, hd_sa.star_eq]
        exact (interval_of_selfAdjoint
          (isSelfAdjoint_of_nonneg (sq_nonneg_of_selfAdjoint hd1_sa)) hd1_sq).2
      have ha1 : blockCoord ω₁ a = 0 := by
        rw [hmap ω₁]; exact opPosPart_eq_zero_of_nonpos hu1_np
      -- At `ω₂` (`ω₂ k = true`), `‖(blockCoord ω₂ d) (minusVec k)‖ ≥ 7/32`, forcing
      -- `blockCoord ω₂ a ≠ 0`.
      have ha2 : blockCoord ω₂ a ≠ 0 := by
        rw [hmap ω₂]
        intro h0
        have hu2_sa : IsSelfAdjoint (blockCoord ω₂ u) := by
          rw [isSelfAdjoint_iff, ← blockCoord_star, hu_sa.star_eq]
        have hu2_le : blockCoord ω₂ u ≤ 0 := by
          simpa [h0] using le_opPosPart hu2_sa
        have hre_np : (inner ℂ (blockCoord ω₂ u (minusVec k)) (minusVec k)).re ≤ 0 := by
          simpa using re_inner_mono hu2_le (minusVec k)
        have hd2_sa : IsSelfAdjoint (blockCoord ω₂ d) := by
          rw [isSelfAdjoint_iff, ← blockCoord_star, hd_sa.star_eq]
        have hre_val : (inner ℂ (blockCoord ω₂ u (minusVec k)) (minusVec k)).re =
            ‖blockCoord ω₂ d (minusVec k)‖ ^ 2 - (1 / 64 : ℝ) := by
          have hu2_eq : blockCoord ω₂ u =
              blockCoord ω₂ d * blockCoord ω₂ d - ((1 / 64 : ℝ) : ℂ) • 1 := by
            simp only [u, blockCoord_sub, blockCoord_mul ω₂ (hN_le_M hd_N), blockCoord_smul,
              blockCoord_one]
          rw [hu2_eq]
          simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left,
            inner_smul_left, Complex.conj_ofReal, Complex.sub_re]
          have h1 : (inner ℂ ((blockCoord ω₂ d * blockCoord ω₂ d) (minusVec k))
              (minusVec k)).re = ‖blockCoord ω₂ d (minusVec k)‖ ^ 2 := by
            change (inner ℂ (blockCoord ω₂ d (blockCoord ω₂ d (minusVec k))) (minusVec k)).re = _
            rw [inner_selfAdjoint_apply _ hd2_sa, inner_self_eq_norm_sq_to_K]; simp [sq]
          have h2 : (((1 / 64 : ℝ) : ℂ) * inner ℂ (minusVec k) (minusVec k)).re = 1 / 64 := by
            rw [inner_self_eq_norm_sq_to_K, norm_minusVec]; push_cast; norm_num
          rw [h1, h2]
        have hd2_close : ‖((1 / 4 : ℝ) : ℂ) • minusProj k - blockCoord ω₂ d‖ ≤ (1 / 32 : ℝ) := by
          have hstep1 : fiberLadder ω₂ (4 * k + 3) - fiberLadder ω₂ (4 * k + 2) =
              ((1 / 4 : ℝ) : ℂ) • minusProj k := by
            simp [fiberLadder_recover_bit, hk2]
          rw [← hstep1]
          have heq : fiberLadder ω₂ (4 * k + 3) - fiberLadder ω₂ (4 * k + 2) - blockCoord ω₂ d =
              blockCoord ω₂ (ladderOp (4 * k + 3) - s (4 * k + 3)) -
                blockCoord ω₂ (ladderOp (4 * k + 2) - s (4 * k + 2)) := by
            simp only [d, blockCoord_sub, ladderOp, blockCoord_mkBlockDiag]; abel
          rw [heq]
          refine (norm_sub_le _ _).trans ?_
          linarith [(blockCoord_norm_le ω₂ _).trans (hs_close (4 * k + 3)),
            (blockCoord_norm_le ω₂ _).trans (hs_close (4 * k + 2))]
        have hmv : (((1 / 4 : ℝ) : ℂ) • minusProj k) (minusVec k) =
            ((1 / 4 : ℝ) : ℂ) • minusVec k := by
          simp only [smul_apply, minusProj, rankOne_apply,
            inner_self_eq_norm_sq_to_K, norm_minusVec]
          norm_num
        have hdiff : ‖((1 / 4 : ℝ) : ℂ) • minusVec k - blockCoord ω₂ d (minusVec k)‖ ≤
            (1 / 32 : ℝ) := by
          rw [← hmv]
          exact (((1 / 4 : ℝ) : ℂ) • minusProj k - blockCoord ω₂ d).le_opNorm (minusVec k)
            |>.trans (by rw [norm_minusVec, mul_one]; exact hd2_close)
        have hnorm_target : ‖((1 / 4 : ℝ) : ℂ) • minusVec k‖ = (1 / 4 : ℝ) := by
          rw [norm_smul, norm_minusVec, mul_one, Complex.norm_real]; norm_num
        have hlb : (7 / 32 : ℝ) ≤ ‖blockCoord ω₂ d (minusVec k)‖ := by
          have htri := norm_add_le (blockCoord ω₂ d (minusVec k))
            (((1 / 4 : ℝ) : ℂ) • minusVec k - blockCoord ω₂ d (minusVec k))
          rw [add_sub_cancel, hnorm_target] at htri
          linarith
        rw [hre_val] at hre_np
        nlinarith
      have haz1 : a * z ω₁ = 0 := (hz_ann ω₁ a ha_N).mp ha1
      rw [hzeq] at haz1
      exact ha2 ((hz_ann ω₂ a ha_N).mpr haz1)
  have hz_orth : ∀ ω₁ ω₂, ω₁ ≠ ω₂ → z ω₁ * z ω₂ = 0 := fun ω₁ ω₂ hne => by
    have hex : ∃ k, ω₁ k ≠ ω₂ k := not_forall.mp fun h => hne (funext h)
    obtain ⟨k, hk⟩ := hex
    cases h1 : ω₁ k <;> cases h2 : ω₂ k
    · exact (hk (h1.trans h2.symm)).elim
    · exact hz_sep ω₁ ω₂ k h1 h2
    · rw [hz_central ω₂ (z ω₁) (hz_in_N ω₁)]
      exact hz_sep ω₂ ω₁ k h2 h1
    · exact (hk (h1.trans h2.symm)).elim
  have hz_all : ∀ ω, z ω ∈ M₀ ∧ IsStarProjection (z ω) ∧ z ω ≠ 0 :=
    fun ω => ⟨hN_le_M₀ (hz_in_N ω), hz_proj ω, hz_ne ω⟩
  refine ⟨⟨z, hz_all, hz_orth⟩, fun hcd => ?_⟩
  have hS_cnt : (Set.range z).Countable := by
    refine hcd (Set.range z) ?_ ?_
    · rintro _ ⟨ω, rfl⟩; exact hz_all ω
    · rintro _ ⟨ω₁, rfl⟩ _ ⟨ω₂, rfl⟩ hne
      exact hz_orth ω₁ ω₂ fun he => hne (congr_arg z he)
  have hinj : Function.Injective z := fun ω₁ ω₂ heq => by
    by_contra hne
    have h0 := hz_orth ω₁ ω₂ hne
    rw [← heq, (hz_proj ω₁).1.eq] at h0
    exact hz_ne ω₁ h0
  have : Countable (Set.range z) := hS_cnt.to_subtype
  exact not_countable_seqIdx
    (Function.Injective.countable (f := fun ω : SeqIdx => (⟨z ω, ⟨ω, rfl⟩⟩ : Set.range z))
      fun _ _ h => hinj (congr_arg Subtype.val h))

/-- Disproof of Nik Weaver's question (MathOverflow #243711): it is not true that for every von
Neumann algebra `M`, every monotone sequence `(x_n)` of positive elements of `M` increasing in the
weak operator topology (equivalently weak*) to `1`, and every `ε > 0`, there exist a countably
decomposable von Neumann subalgebra `M₀ ≤ M` and a sequence `(y_n)` in `M₀` with `‖x_n - y_n‖ ≤ ε`
for all `n`. -/
theorem mathoverflow_243711 :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (M : VonNeumannAlgebra H) (x : ℕ → H →L[ℂ] H),
      (∀ n, x n ∈ M) → (∀ n, 0 ≤ x n) → Monotone x →
      (∀ v w : H, Tendsto (fun n => inner ℂ (x n v) w) atTop (𝓝 (inner ℂ v w))) →
      ∀ ε : ℝ, 0 < ε →
        ∃ M₀ : VonNeumannAlgebra H, M₀ ≤ M ∧ CountablyDecomposable M₀ ∧
          ∃ y : ℕ → H →L[ℂ] H, (∀ n, y n ∈ M₀) ∧ ∀ n, ‖x n - y n‖ ≤ ε) := by
  intro hall
  obtain ⟨H, hG, hI, hC, M, x, hxM, hx0, _, hxm, _, hxwot, hno⟩ :=
    exists_vonNeumann_monotone_wot_one_not_approx
  obtain ⟨M₀, hM₀, hcd, y, hyM, hyc⟩ :=
    @hall H hG hI hC M x hxM hx0 hxm hxwot (1 / 64 : ℝ) (by norm_num)
  exact (hno (1 / 64 : ℝ) le_rfl M₀ hM₀ ⟨y, hyM, hyc⟩).2 hcd

/-! ### Sharp positive dichotomy: commuting sequences, commutative algebras, and `ε ≥ 1 / 2` -/

section PositiveDichotomy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Piecewise-linear spectral cutoff approximant `1 - (1 - (m + 1) (x - t)_+)_+`. -/
private noncomputable def specApprox (x : H →L[ℂ] H) (t : ℝ) (m : ℕ) : H →L[ℂ] H :=
  1 - opPosPart (1 - (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart (x - (t : ℂ) • 1))

private lemma specApprox_comm {A x : H →L[ℂ] H} (hx : IsSelfAdjoint x) (t : ℝ) (m : ℕ)
    (h : A * x = x * A) : A * specApprox x t m = specApprox x t m * A := by
  let u : H →L[ℂ] H := x - (t : ℂ) • 1
  have husa : IsSelfAdjoint u := hx.sub (smul_real_selfAdjoint t (IsSelfAdjoint.one _))
  have hAu : A * u = u * A := by simp [u, mul_sub, sub_mul, h]
  have hAup : A * opPosPart u = opPosPart u * A := opPosPart_comm husa hAu
  let w : H →L[ℂ] H := 1 - (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u
  have hwsa : IsSelfAdjoint w := (IsSelfAdjoint.one _).sub
    (smul_real_selfAdjoint _ (isSelfAdjoint_of_nonneg (opPosPart_nonneg husa)))
  have hAw : A * w = w * A := by simp [w, mul_sub, sub_mul, hAup]
  have hAwp : A * opPosPart w = opPosPart w * A := opPosPart_comm hwsa hAw
  change A * (1 - opPosPart w) = (1 - opPosPart w) * A
  rw [mul_sub, sub_mul, mul_one, one_mul, hAwp]

private lemma specApprox_properties {x : H →L[ℂ] H} (hx : IsSelfAdjoint x) (t : ℝ) :
    (∀ m, 0 ≤ specApprox x t m) ∧
    (∀ m, specApprox x t m ≤ 1) ∧
    Monotone (specApprox x t) ∧
    (∀ (M : VonNeumannAlgebra H), x ∈ M → ∀ m, specApprox x t m ∈ M) ∧
    (∀ m k, 0 ≤ specApprox x t m * (1 - specApprox x t k) ∧
      specApprox x t m * (1 - specApprox x t k) ≤
        ((((m : ℝ) + 1) / ((k : ℝ) + 1) : ℝ) : ℂ) • 1) := by
  let u : H →L[ℂ] H := x - (t : ℂ) • 1
  have husa : IsSelfAdjoint u := hx.sub (smul_real_selfAdjoint t (IsSelfAdjoint.one _))
  have hup0 : 0 ≤ opPosPart u := opPosPart_nonneg husa
  have hupsa : IsSelfAdjoint (opPosPart u) := isSelfAdjoint_of_nonneg hup0
  let w : ℕ → H →L[ℂ] H := fun m => 1 - (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u
  have hwsa : ∀ m, IsSelfAdjoint (w m) := fun m =>
    (IsSelfAdjoint.one _).sub (smul_real_selfAdjoint _ hupsa)
  have hup_w : ∀ m, opPosPart u * w m = w m * opPosPart u := fun m => by
    simp [w, mul_sub, sub_mul]
  have hr_le1 : ∀ m, opPosPart (w m) ≤ 1 := fun m => by
    have h1 : opPosPart (1 : H →L[ℂ] H) = 1 :=
      opPosPart_eq_self_of_nonneg nonneg_one
    rw [← h1]
    exact opPosPart_mono_of_commute (hwsa m) (IsSelfAdjoint.one _)
      (sub_le_self 1 (smul_real_nonneg (by positivity) hup0)) (by simp)
  have h0 : ∀ m, 0 ≤ specApprox x t m := fun m => sub_nonneg.mpr (hr_le1 m)
  have h1 : ∀ m, specApprox x t m ≤ 1 := fun m =>
    sub_le_self 1 (opPosPart_nonneg (hwsa m))
  have hmono : Monotone (specApprox x t) := fun m n hmn => by
    refine sub_le_sub_left ?_ 1
    have hle : w n ≤ w m := sub_le_sub_left (by
      rw [← sub_nonneg, ← sub_smul, ← Complex.ofReal_sub]
      exact smul_real_nonneg (by
        have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        linarith) hup0) 1
    have hwc : w n * w m = w m * w n := by
      simp only [w, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        smul_sub]
      rw [smul_comm (((n : ℝ) + 1 : ℝ) : ℂ) (((m : ℝ) + 1 : ℝ) : ℂ)]
      abel
    exact opPosPart_mono_of_commute (hwsa n) (hwsa m) hle hwc
  have hmem : ∀ M : VonNeumannAlgebra H, x ∈ M → ∀ m, specApprox x t m ∈ M := fun M hxM m => by
    have huM : u ∈ M := M.sub_mem hxM (Subalgebra.smul_mem M.toSubalgebra M.one_mem _)
    have hwM : w m ∈ M := M.sub_mem M.one_mem
      (Subalgebra.smul_mem M.toSubalgebra (opPosPart_mem M husa huM) _)
    exact M.sub_mem M.one_mem (opPosPart_mem M (hwsa m) hwM)
  have hidem : ∀ m k, 0 ≤ specApprox x t m * (1 - specApprox x t k) ∧
      specApprox x t m * (1 - specApprox x t k) ≤
        ((((m : ℝ) + 1) / ((k : ℝ) + 1) : ℝ) : ℂ) • 1 := fun m k => by
    let rk : H →L[ℂ] H := opPosPart (w k)
    have hrk0 : 0 ≤ rk := opPosPart_nonneg (hwsa k)
    have hrk1 : rk ≤ 1 := hr_le1 k
    have h1sa : 1 - specApprox x t k = rk := by simp [specApprox, rk, w, u]
    rw [h1sa]
    have hwc : w m * w k = w k * w m := by
      simp only [w, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        smul_sub]
      rw [smul_comm (((m : ℝ) + 1 : ℝ) : ℂ) (((k : ℝ) + 1 : ℝ) : ℂ)]
      abel
    have hcomm_mr : specApprox x t m * rk = rk * specApprox x t m := by
      have hpr : opPosPart (w m) * rk = rk * opPosPart (w m) :=
        opPosPart_comm (hwsa k) (opPosPart_comm (hwsa m) hwc.symm).symm
      change (1 - opPosPart (w m)) * rk = rk * (1 - opPosPart (w m))
      rw [sub_mul, mul_sub, one_mul, mul_one, hpr]
    refine ⟨mul_nonneg_of_commute (h0 m) hrk0 hcomm_mr, ?_⟩
    -- `(k + 1) • (rk * u_+) = rk * (1 - rk) ≤ 1`.
    have hrk_up_comm : opPosPart u * rk = rk * opPosPart u :=
      opPosPart_comm (hwsa k) (hup_w k)
    have hrk_id : (((k : ℝ) + 1 : ℝ) : ℂ) • (rk * opPosPart u) = rk * (1 - rk) := by
      have hwk : w k = rk - opNegPart (w k) := (opPosPart_sub_opNegPart (w k)).symm
      have hrk_wk : rk * w k = rk * rk := by
        rw [hwk, mul_sub, opPosPart_mul_opNegPart (hwsa k), sub_zero]
      have hrk_wk2 : rk * w k = rk - (((k : ℝ) + 1 : ℝ) : ℂ) • (rk * opPosPart u) := by
        simp only [w, mul_sub, mul_one, mul_smul_comm]
      rw [mul_sub, mul_one, ← hrk_wk, hrk_wk2]; abel
    have hrk_up_le : rk * opPosPart u ≤ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • 1 := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hprod_le : rk * (1 - rk) ≤ 1 := by
        have : 1 - rk * (1 - rk) = (1 - rk) + rk * rk := by
          simp [mul_sub, mul_one]; abel
        rw [← sub_nonneg, this]
        exact add_nonneg (sub_nonneg.mpr hrk1) (mul_nonneg_of_commute hrk0 hrk0 rfl)
      rw [← hrk_id] at hprod_le
      have hsm := smul_real_nonneg (inv_nonneg.mpr hkpos.le) (sub_nonneg.mpr hprod_le)
      rw [smul_sub, smul_smul] at hsm
      have hinv1 : ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hkpos.ne', Complex.ofReal_one]
      rw [hinv1, one_smul] at hsm
      exact sub_nonneg.mp hsm
    -- `specApprox x t m ≤ (m + 1) • u_+`.
    have ham_le : specApprox x t m ≤ (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u := by
      have hwm : opPosPart (w m) - opNegPart (w m) = 1 - (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u :=
        opPosPart_sub_opNegPart (w m)
      have hdiff : (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u - specApprox x t m = opNegPart (w m) := by
        change (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u - (1 - opPosPart (w m)) = opNegPart (w m)
        have : opPosPart (w m) + (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u - 1 = opNegPart (w m) := by
          rw [show opPosPart (w m) = 1 - (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u + opNegPart (w m) by
            rw [← hwm]; abel]
          abel
        rw [← this]; abel
      rw [← sub_nonneg, hdiff]
      exact opNegPart_nonneg (hwsa m)
    have hmul1 : specApprox x t m * rk ≤ ((((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u) * rk := by
      rw [← sub_nonneg, ← sub_mul]
      exact mul_nonneg_of_commute (sub_nonneg.mpr ham_le) hrk0
        (by simp [sub_mul, mul_sub, hrk_up_comm, hcomm_mr])
    have hmul2 : ((((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u) * rk ≤
        ((((m : ℝ) + 1) / ((k : ℝ) + 1) : ℝ) : ℂ) • 1 := by
      rw [smul_mul_assoc, hrk_up_comm]
      have h := smul_real_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
        (sub_nonneg.mpr hrk_up_le)
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, ← div_eq_mul_inv] at h
      exact sub_nonneg.mp h
    exact hmul1.trans hmul2
  exact ⟨h0, h1, hmono, hmem, hidem⟩

/-- Spectral projection `1_{(t, ∞)}(x)` constructed purely as the strong-operator limit of
`specApprox x t m` as `m → ∞`. -/
private lemma exists_spectralProj {x : H →L[ℂ] H} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℝ) :
    ∃ e : H →L[ℂ] H,
      (∀ v, Tendsto (fun m => specApprox x t m v) atTop (𝓝 (e v))) ∧
      IsStarProjection e ∧
      (∀ M : VonNeumannAlgebra H, x ∈ M → e ∈ M) ∧
      (0 : H →L[ℂ] H) ≤ e * (x - (t : ℂ) • 1) ∧
      (0 : H →L[ℂ] H) ≤ (1 - e) * ((t : ℂ) • 1 - x) := by
  have hxsa : IsSelfAdjoint x := isSelfAdjoint_of_nonneg hx0
  obtain ⟨ha0, ha1, hamono, hamem, haidem⟩ := specApprox_properties hxsa t
  obtain ⟨e, he, he0, _, _, hemem⟩ := exists_sot_limit_of_monotone ha0 ha1 hamono
  have hesa : IsSelfAdjoint e := isSelfAdjoint_of_nonneg he0
  -- Idempotence: `a_m * (1 - e) = 0` for every `m`, then let `m → ∞`.
  have ham_1e : ∀ m, specApprox x t m * (1 - e) = 0 := fun m => by
    refine ContinuousLinearMap.ext fun v => ?_
    have ht : Tendsto (fun k => specApprox x t m ((1 - specApprox x t k) v)) atTop
        (𝓝 (specApprox x t m ((1 - e) v))) :=
      ((specApprox x t m).continuous.tendsto _).comp
        (by simpa [sub_apply] using tendsto_const_nhds.sub (he v))
    have hnorm0 : Tendsto (fun k : ℕ =>
        ‖(specApprox x t m * (1 - specApprox x t k)) v‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun k => ((specApprox x t m * (1 - specApprox x t k)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right
            (opNorm_le_of_nonneg_of_le (by positivity) (haidem m k).1 (haidem m k).2)
            (norm_nonneg v))) ?_
      have hdiv : Tendsto (fun k : ℕ => ((m : ℝ) + 1) / ((k : ℝ) + 1) * ‖v‖) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, mul_assoc] using
          (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((m : ℝ) + 1)).mul_const ‖v‖
      exact hdiv
    exact tendsto_nhds_unique (ht.congr fun _ => rfl)
      (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0)
  have he_idem : IsIdempotentElem e := by
    change e * e = e
    suffices h : e * (1 - e) = 0 by
      rw [mul_sub, mul_one, sub_eq_zero] at h; exact h.symm
    refine ContinuousLinearMap.ext fun v => ?_
    have ht := he ((1 - e) v)
    have h0 : ∀ m, specApprox x t m ((1 - e) v) = 0 := fun m =>
      DFunLike.congr_fun (ham_1e m) v
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun m => (h0 m).symm)
  -- Lower spectral inequality: `0 ≤ e * (x - t • 1)`.
  let u : H →L[ℂ] H := x - (t : ℂ) • 1
  have husa : IsSelfAdjoint u := hxsa.sub (smul_real_selfAdjoint t (IsSelfAdjoint.one _))
  have he_comm_u : u * e = e * u := by
    have hc : ∀ m, u * specApprox x t m = specApprox x t m * u := fun m =>
      specApprox_comm hxsa t m (by simp [u, sub_mul, mul_sub])
    refine ContinuousLinearMap.ext fun v => tendsto_nhds_unique
      ((u.continuous.tendsto (e v)).comp (he v))
      ((he (u v)).congr fun m => (DFunLike.congr_fun (hc m) v).symm)
  have he_um : e * opNegPart u = 0 := by
    have ham_um : ∀ m, specApprox x t m * opNegPart u = 0 := fun m => by
      let wm := (1 : H →L[ℂ] H) - (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u
      have hwmsa : IsSelfAdjoint wm :=
        (IsSelfAdjoint.one _).sub (smul_real_selfAdjoint _
          (isSelfAdjoint_of_nonneg (opPosPart_nonneg husa)))
      have ham_le : specApprox x t m ≤ (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u := by
        have hwm := opPosPart_sub_opNegPart wm
        have : (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u - specApprox x t m = opNegPart wm := by
          change (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u - (1 - opPosPart wm) = opNegPart wm
          have hop : opPosPart wm = wm + opNegPart wm := by
            rw [← sub_eq_iff_eq_add, hwm]
          rw [hop]; simp only [wm]; abel
        rw [← sub_nonneg, this]; exact opNegPart_nonneg hwmsa
      have hum0 : 0 ≤ opNegPart u := opNegPart_nonneg husa
      have hup_um : opPosPart u * opNegPart u = opNegPart u * opPosPart u :=
        opNegPart_comm husa (opPosPart_comm husa rfl).symm
      have ham_umc : specApprox x t m * opNegPart u = opNegPart u * specApprox x t m := by
        refine (specApprox_comm hxsa t m ?_).symm
        have h1 : u * opNegPart u = opNegPart u * u := opNegPart_comm husa rfl
        simp only [u, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul] at h1
        exact (sub_left_inj.mp h1).symm
      have h0 : 0 ≤ specApprox x t m * opNegPart u :=
        mul_nonneg_of_commute (ha0 m) hum0 ham_umc
      have hle : specApprox x t m * opNegPart u ≤
          ((((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart u) * opNegPart u := by
        rw [← sub_nonneg, ← sub_mul]
        exact mul_nonneg_of_commute (sub_nonneg.mpr ham_le) hum0
          (by simp [sub_mul, mul_sub, hup_um, ham_umc])
      rw [smul_mul_assoc, opPosPart_mul_opNegPart husa, smul_zero] at hle
      exact le_antisymm hle h0
    refine ContinuousLinearMap.ext fun v => tendsto_nhds_unique
      (he (opNegPart u v))
      (tendsto_const_nhds.congr fun m => (DFunLike.congr_fun (ham_um m) v).symm)
  have hlow : 0 ≤ e * u := by
    have hu_eq : u = opPosPart u - opNegPart u := (opPosPart_sub_opNegPart u).symm
    rw [hu_eq, mul_sub, he_um, sub_zero]
    exact mul_nonneg_of_commute he0 (opPosPart_nonneg husa) (opPosPart_comm husa he_comm_u.symm)
  -- Upper spectral inequality: `0 ≤ (1 - e) * (t • 1 - x)`.
  have h1e_up : (1 - e) * opPosPart u = 0 := by
    have hrk_up : ∀ k : ℕ, 0 ≤ (1 - specApprox x t k) * opPosPart u ∧
        (1 - specApprox x t k) * opPosPart u ≤ ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) • 1 := fun k => by
      let wk := (1 : H →L[ℂ] H) - (((k : ℝ) + 1 : ℝ) : ℂ) • opPosPart u
      have hwksa : IsSelfAdjoint wk :=
        (IsSelfAdjoint.one _).sub (smul_real_selfAdjoint _
          (isSelfAdjoint_of_nonneg (opPosPart_nonneg husa)))
      let rk := opPosPart wk
      have h1k : 1 - specApprox x t k = rk := by simp [specApprox, rk, wk, u]
      rw [h1k]
      have hrk0 : 0 ≤ rk := opPosPart_nonneg hwksa
      have hrk1 : rk ≤ 1 := sub_nonneg.mp (by simpa [specApprox, rk, wk, u] using ha0 k)
      have hc : opPosPart u * rk = rk * opPosPart u :=
        opPosPart_comm hwksa (by simp [wk, mul_sub, sub_mul])
      refine ⟨mul_nonneg_of_commute hrk0 (opPosPart_nonneg husa) hc.symm, ?_⟩
      have hwk : wk = rk - opNegPart wk := (opPosPart_sub_opNegPart wk).symm
      have hid : (((k : ℝ) + 1 : ℝ) : ℂ) • (rk * opPosPart u) = rk * (1 - rk) := by
        have h1 : rk * wk = rk * rk := by
          rw [hwk, mul_sub, opPosPart_mul_opNegPart hwksa, sub_zero]
        have h2 : rk * wk = rk - (((k : ℝ) + 1 : ℝ) : ℂ) • (rk * opPosPart u) := by
          simp only [wk, mul_sub, mul_one, mul_smul_comm]
        rw [mul_sub, mul_one, ← h1, h2]; abel
      have hle1 : rk * (1 - rk) ≤ 1 := by
        rw [← sub_nonneg, show 1 - rk * (1 - rk) = (1 - rk) + rk * rk by
          simp [mul_sub, mul_one]; abel]
        exact add_nonneg (sub_nonneg.mpr hrk1) (mul_nonneg_of_commute hrk0 hrk0 rfl)
      rw [← hid] at hle1
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hsm := smul_real_nonneg (inv_nonneg.mpr hkpos.le) (sub_nonneg.mpr hle1)
      rw [smul_sub, smul_smul] at hsm
      have hinv1 : ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * (((k : ℝ) + 1 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, inv_mul_cancel₀ hkpos.ne', Complex.ofReal_one]
      rw [hinv1, one_smul] at hsm
      exact sub_nonneg.mp hsm
    refine ContinuousLinearMap.ext fun v => ?_
    have ht : Tendsto (fun k => ((1 - specApprox x t k) * opPosPart u) v) atTop
        (𝓝 (((1 - e) * opPosPart u) v)) := by
      simpa [Module.End.mul_apply, sub_apply] using
        tendsto_const_nhds.sub (he (opPosPart u v))
    have hnorm0 : Tendsto (fun k : ℕ => ‖((1 - specApprox x t k) * opPosPart u) v‖)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun _ => norm_nonneg _)
        (fun k => (((1 - specApprox x t k) * opPosPart u).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right
            (opNorm_le_of_nonneg_of_le (by positivity) (hrk_up k).1 (hrk_up k).2)
            (norm_nonneg v))) ?_
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖v‖
    exact tendsto_nhds_unique ht (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0)
  have hhigh : 0 ≤ (1 - e) * ((t : ℂ) • 1 - x) := by
    have hnu : (t : ℂ) • 1 - x = opNegPart u - opPosPart u := by
      have : x - (t : ℂ) • 1 = opPosPart u - opNegPart u := (opPosPart_sub_opNegPart u).symm
      rw [show (t : ℂ) • 1 - x = -(x - (t : ℂ) • 1) by abel, this]; abel
    rw [hnu, mul_sub, h1e_up, sub_zero]
    have h1e0 : 0 ≤ 1 - e := nonneg_of_isStarProjection (isStarProjection_one_sub ⟨he_idem, hesa⟩)
    exact mul_nonneg_of_commute h1e0 (opNegPart_nonneg husa)
      (opNegPart_comm husa (by simp [sub_mul, mul_sub, he_comm_u]))
  have _ := hx1
  exact ⟨e, he, ⟨he_idem, hesa⟩, fun M hxM => hemem M (hamem M hxM), hlow, hhigh⟩

private lemma specApprox_mono_op {x y : H →L[ℂ] H} (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (hxy : x ≤ y) (hcomm : x * y = y * x) {s t : ℝ} (hst : t ≤ s) (m : ℕ) :
    specApprox x s m ≤ specApprox y t m := by
  let ux : H →L[ℂ] H := x - (s : ℂ) • 1
  let uy : H →L[ℂ] H := y - (t : ℂ) • 1
  have huxsa : IsSelfAdjoint ux := hx.sub (smul_real_selfAdjoint s (IsSelfAdjoint.one _))
  have huysa : IsSelfAdjoint uy := hy.sub (smul_real_selfAdjoint t (IsSelfAdjoint.one _))
  have hule : ux ≤ uy := by
    have : uy - ux = (y - x) + ((s - t : ℝ) : ℂ) • 1 := by
      simp only [ux, uy, Complex.ofReal_sub, sub_smul]; abel
    rw [← sub_nonneg, this]
    exact add_nonneg (sub_nonneg.mpr hxy) (smul_real_nonneg (sub_nonneg.mpr hst) nonneg_one)
  have huc : ux * uy = uy * ux := by
    simp only [ux, uy, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
      smul_sub, hcomm]
    rw [smul_comm (s : ℂ) (t : ℂ)]
    abel
  have hup_le : opPosPart ux ≤ opPosPart uy := opPosPart_mono_of_commute huxsa huysa hule huc
  have hup_c : opPosPart ux * opPosPart uy = opPosPart uy * opPosPart ux :=
    opPosPart_comm huysa (opPosPart_comm huxsa huc.symm).symm
  let wx : H →L[ℂ] H := 1 - (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart ux
  let wy : H →L[ℂ] H := 1 - (((m : ℝ) + 1 : ℝ) : ℂ) • opPosPart uy
  have hwxsa : IsSelfAdjoint wx := (IsSelfAdjoint.one _).sub
    (smul_real_selfAdjoint _ (isSelfAdjoint_of_nonneg (opPosPart_nonneg huxsa)))
  have hwysa : IsSelfAdjoint wy := (IsSelfAdjoint.one _).sub
    (smul_real_selfAdjoint _ (isSelfAdjoint_of_nonneg (opPosPart_nonneg huysa)))
  have hwle : wy ≤ wx := sub_le_sub_left (by
    rw [← sub_nonneg, ← smul_sub]
    exact smul_real_nonneg (by positivity) (sub_nonneg.mpr hup_le)) 1
  have hwc : wy * wx = wx * wy := by
    simp only [wx, wy, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
      smul_sub, hup_c]
    abel
  exact sub_le_sub_left (opPosPart_mono_of_commute hwysa hwxsa hwle hwc) 1

private lemma starProj_mul_of_le {p q : H →L[ℂ] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hle : p ≤ q) (hc : p * q = q * p) :
    p * q = p := by
  have h1q : IsStarProjection (1 - q) :=
    (isStarProjection_one_sub hq)
  have h1q0 : 0 ≤ 1 - q := nonneg_of_isStarProjection h1q
  have hp0 : 0 ≤ p := nonneg_of_isStarProjection hp
  have h0 : 0 ≤ (1 - q) * p :=
    mul_nonneg_of_commute h1q0 hp0 (by simp [sub_mul, mul_sub, hc])
  have htop : (1 - q) * p ≤ (1 - q) * q := by
    rw [← sub_nonneg, ← mul_sub]
    refine mul_nonneg_of_commute h1q0 (sub_nonneg.mpr hle) ?_
    simp only [sub_mul, mul_sub, one_mul, mul_one, hc]
    abel
  have h1qq : (1 - q) * q = 0 := by rw [sub_mul, one_mul, hq.1.eq, sub_self]
  rw [h1qq] at htop
  have heq : (1 - q) * p = 0 := le_antisymm htop h0
  rw [sub_mul, one_mul, sub_eq_zero] at heq
  exact hc.trans heq.symm

private lemma isStarProjection_sub {p q : H →L[ℂ] H} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hle : p ≤ q) (hc : p * q = q * p) :
    IsStarProjection (q - p) := by
  have hpq : p * q = p := starProj_mul_of_le hp hq hle hc
  have hqp : q * p = p := hc.symm.trans hpq
  refine ⟨?_, hq.2.sub hp.2⟩
  change (q - p) * (q - p) = q - p
  rw [mul_sub, sub_mul, sub_mul, hq.1.eq, hp.1.eq, hpq, hqp]
  abel

/-- Sharp positive counterpart to `mathoverflow_243711`: whenever the positive monotone sequence
`(x_n)` in `M` converging in the weak operator topology to `1` is pairwise commuting, then for
every `ε > 0` there exist a commutative, countably decomposable von Neumann subalgebra `M₀ ≤ M`
and a monotone sequence `(y_n)` in `M₀` with `0 ≤ y_n ≤ x_n` and `‖x_n - y_n‖ ≤ ε` for all `n`. -/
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
  have hx1 : ∀ n, x n ≤ 1 := nonneg_le_one_of_monotone_wot_one hpos hmono hwot
  have hxsa : ∀ n, IsSelfAdjoint (x n) := fun n => isSelfAdjoint_of_nonneg (hpos n)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
  let K : ℕ := N₀ + 1
  let N : ℕ := K + 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hNinv : (1 / (N : ℝ)) ≤ ε := by
    rw [div_le_iff₀ hNpos]
    have h1 : 1 < (N₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hN₀
    have h2 : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by dsimp [N, K]; omega : N₀ ≤ N)
    nlinarith
  -- Construct spectral projections `e n j = 1_{((j+1)/N, ∞)}(x n)` for `j : Fin K`.
  let thr : Fin K → ℝ := fun j => ((j.1 + 1 : ℝ) / (N : ℝ))
  choose e he_sot he_proj he_mem he_low he_high using fun (n : ℕ) (j : Fin K) =>
    exists_spectralProj (hpos n) (hx1 n) (thr j)
  have he_in_M : ∀ n j, e n j ∈ M := fun n j => he_mem n j M (hxM n)
  have he_comm : ∀ n₁ j₁ n₂ j₂, e n₁ j₁ * e n₂ j₂ = e n₂ j₂ * e n₁ j₁ :=
    fun n₁ j₁ n₂ j₂ => sot_commute (he_sot n₁ j₁) (he_sot n₂ j₂) fun m₁ m₂ =>
      specApprox_comm (hxsa n₂) (thr j₂) m₂
        (specApprox_comm (hxsa n₁) (thr j₁) m₁ (hcomm n₁ n₂).symm).symm
  have he_sot_le : ∀ {n₁ n₂ : ℕ} {j₁ j₂ : Fin K},
      x n₁ ≤ x n₂ → thr j₂ ≤ thr j₁ → e n₁ j₁ ≤ e n₂ j₂ :=
    fun {n₁ n₂ j₁ j₂} hxle htle => by
      rw [le_iff_of_selfAdjoint (he_proj n₁ j₁).2 (he_proj n₂ j₂).2]
      intro v
      have hl : Tendsto (fun m => (inner ℂ (specApprox (x n₁) (thr j₁) m v) v).re) atTop
          (𝓝 (inner ℂ (e n₁ j₁ v) v).re) :=
        (Complex.continuous_re.tendsto _).comp
          (Filter.Tendsto.inner (he_sot n₁ j₁ v) tendsto_const_nhds)
      have hr : Tendsto (fun m => (inner ℂ (specApprox (x n₂) (thr j₂) m v) v).re) atTop
          (𝓝 (inner ℂ (e n₂ j₂ v) v).re) :=
        (Complex.continuous_re.tendsto _).comp
          (Filter.Tendsto.inner (he_sot n₂ j₂ v) tendsto_const_nhds)
      exact le_of_tendsto_of_tendsto hl hr (Eventually.of_forall fun m =>
        re_inner_mono (specApprox_mono_op (hxsa n₁) (hxsa n₂) hxle (hcomm n₁ n₂) htle m) v)
  have he_mono_n : ∀ j : Fin K, Monotone (fun n => e n j) :=
    fun j _ _ hmn => he_sot_le (hmono hmn) le_rfl
  -- Strong convergence `e n j v → v` as `n → ∞` for every `j : Fin K`.
  have he_tend_one : ∀ (j : Fin K) (v : H), Tendsto (fun n => e n j v) atTop (𝓝 v) :=
    fun j v => by
      let m₀ : ℕ := 2 * N
      have h1e_le : ∀ n, 1 - e n j ≤ (((m₀ : ℝ) + 1 : ℝ) : ℂ) • (1 - x n) := fun n => by
        have ham_le : specApprox (x n) (thr j) m₀ ≤ e n j := by
          obtain ⟨h0, h1, hm, _, _⟩ := specApprox_properties (hxsa n) (thr j)
          obtain ⟨e', he', _, _, hle', _⟩ := exists_sot_limit_of_monotone h0 h1 hm
          have heq : e' = e n j := ContinuousLinearMap.ext fun w =>
            tendsto_nhds_unique (he' w) (he_sot n j w)
          exact heq ▸ hle' m₀
        refine (sub_le_sub_left ham_le 1).trans ?_
        let u := x n - (thr j : ℂ) • 1
        have husa : IsSelfAdjoint u := (hxsa n).sub (smul_real_selfAdjoint _ (IsSelfAdjoint.one _))
        let w := (1 : H →L[ℂ] H) - (((m₀ : ℝ) + 1 : ℝ) : ℂ) • opPosPart u
        have hwsa : IsSelfAdjoint w := (IsSelfAdjoint.one _).sub
          (smul_real_selfAdjoint _ (isSelfAdjoint_of_nonneg (opPosPart_nonneg husa)))
        have h1sa_eq : 1 - specApprox (x n) (thr j) m₀ = opPosPart w := by
          simp [specApprox, w, u]
        rw [h1sa_eq]
        refine opPosPart_le_of_nonneg hwsa
          (smul_real_nonneg (by positivity) (sub_nonneg.mpr (hx1 n))) ?_ ?_
        · have hup : u ≤ opPosPart u := le_opPosPart husa
          have h1 : w ≤ 1 - (((m₀ : ℝ) + 1 : ℝ) : ℂ) • u := sub_le_sub_left (by
            rw [← sub_nonneg, ← smul_sub]
            exact smul_real_nonneg (by positivity) (sub_nonneg.mpr hup)) 1
          refine h1.trans ?_
          have hdiff : (((m₀ : ℝ) + 1 : ℝ) : ℂ) • (1 - x n) - (1 - (((m₀ : ℝ) + 1 : ℝ) : ℂ) • u) =
              ((((m₀ : ℝ) + 1) * (1 - thr j) - 1 : ℝ) : ℂ) • 1 := by
            simp only [u, smul_sub, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one,
              sub_smul, mul_smul, one_smul]
            abel
          rw [← sub_nonneg, hdiff]
          refine smul_real_nonneg ?_ nonneg_one
          have hthr_le : 1 - thr j ≥ 1 / (N : ℝ) := by
            have hjle : (j.1 : ℝ) + 1 ≤ (N : ℝ) - 1 := by
              have : j.1 + 2 ≤ N := by dsimp [N]; omega
              have hr : (j.1 : ℝ) + 2 ≤ (N : ℝ) := by exact_mod_cast this
              linarith
            dsimp [thr]
            rw [ge_iff_le, le_sub_comm]
            have hsub1 : 1 - 1 / (N : ℝ) = ((N : ℝ) - 1) / (N : ℝ) := by
              rw [sub_div, div_self hNpos.ne']
            rw [hsub1, div_le_div_iff_of_pos_right hNpos]
            linarith
          have hm₀ : (m₀ : ℝ) + 1 = 2 * (N : ℝ) + 1 := by dsimp [m₀]; push_cast; ring
          have hprod : ((m₀ : ℝ) + 1) * (1 - thr j) ≥ (2 * (N : ℝ) + 1) * (1 / (N : ℝ)) := by
            rw [hm₀]; exact mul_le_mul_of_nonneg_left hthr_le (by positivity)
          have hgt2 : (2 * (N : ℝ) + 1) * (1 / (N : ℝ)) ≥ 2 := by
            rw [mul_one_div, ge_iff_le, le_div_iff₀ hNpos]; linarith
          linarith
        · have hux : (1 - x n) * u = u * (1 - x n) := by
            simp only [u, sub_mul, mul_sub, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
              smul_sub]
            abel
          have hc : (1 - x n) * opPosPart u = opPosPart u * (1 - x n) :=
            opPosPart_comm husa hux
          have hcw : (1 - x n) * w = w * (1 - x n) := by
            simp only [w, mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
              smul_sub, hc]
            abel
          simp only [mul_smul_comm, smul_mul_assoc, hcw.symm]
      have hre0 : Tendsto (fun n => (inner ℂ ((1 - x n) v) v).re) atTop (𝓝 0) := by
        have h : Tendsto (fun n => (inner ℂ (x n v) v).re) atTop (𝓝 (inner ℂ v v).re) :=
          (Complex.continuous_re.tendsto _).comp (hwot v v)
        have hsub : Tendsto (fun n => (inner ℂ v v).re - (inner ℂ (x n v) v).re) atTop (𝓝 0) := by
          simpa only [sub_self] using
            (tendsto_const_nhds (x := (inner ℂ v v).re)).sub h
        exact hsub.congr fun n => by simp [sub_apply, inner_sub_left, Complex.sub_re]
      have hsq0 : Tendsto (fun n => ‖(1 - e n j) v‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => sq_nonneg _) (fun n => ?_)
          (by simpa using hre0.const_mul ((m₀ : ℝ) + 1))
        have h1ep : IsStarProjection (1 - e n j) :=
          isStarProjection_one_sub (he_proj n j)
        have h1e0 := nonneg_of_isStarProjection h1ep
        have h1e1 : 1 - e n j ≤ 1 :=
          sub_le_self 1 (nonneg_of_isStarProjection (he_proj n j))
        refine (norm_apply_sq_le_re_inner h1e0 h1e1 v).trans ?_
        have hm := re_inner_mono (h1e_le n) v
        simpa [smul_apply, inner_smul_left, Complex.conj_ofReal,
          Complex.mul_re] using hm
      have hn0 : Tendsto (fun n => ‖v - e n j v‖) atTop (𝓝 0) := by
        have h0 := (Real.continuous_sqrt.tendsto 0).comp hsq0
        rw [Real.sqrt_zero] at h0
        exact h0.congr fun n => by simp [Real.sqrt_sq (norm_nonneg _)]
      rw [Metric.tendsto_atTop] at hn0 ⊢
      intro δ hδ
      obtain ⟨n₀, hn₀⟩ := hn0 δ hδ
      refine ⟨n₀, fun n hn => ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      simpa [Real.dist_eq] using hn₀ n hn
  -- Incremental orthogonal projections `d j 0 = e 0 j`, `d j (n + 1) = e (n + 1) j - e n j`.
  let d : Fin K → ℕ → H →L[ℂ] H := fun j n =>
    match n with
    | 0 => e 0 j
    | n + 1 => e (n + 1) j - e n j
  have hd_proj : ∀ j n, IsStarProjection (d j n) := fun j n => by
    cases n with
    | zero => exact he_proj 0 j
    | succ n =>
        exact isStarProjection_sub (he_proj n j) (he_proj (n + 1) j)
          (he_mono_n j (Nat.le_succ n)) (he_comm n j (n + 1) j)
  have hd_mem : ∀ j n, d j n ∈ M := fun j n => by
    cases n with
    | zero => exact he_in_M 0 j
    | succ n => exact M.sub_mem (he_in_M (n + 1) j) (he_in_M n j)
  have hd_comm_e : ∀ j₁ n₁ n₂ j₂, d j₁ n₁ * e n₂ j₂ = e n₂ j₂ * d j₁ n₁ :=
    fun j₁ n₁ n₂ j₂ => by
      cases n₁ with
      | zero => exact he_comm 0 j₁ n₂ j₂
      | succ n₁ => simp [d, sub_mul, mul_sub, he_comm]
  have hd_comm : ∀ j₁ n₁ j₂ n₂, d j₁ n₁ * d j₂ n₂ = d j₂ n₂ * d j₁ n₁ :=
    fun j₁ n₁ j₂ n₂ => by
      cases n₂ with
      | zero => exact hd_comm_e j₁ n₁ 0 j₂
      | succ n₂ => simp [d, mul_sub, sub_mul, hd_comm_e]
  have he_mul_d : ∀ j n m, e n j * d j m = if m ≤ n then d j m else 0 := fun j n m => by
    have hmul_le : ∀ a b, a ≤ b → e a j * e b j = e a j := fun a b hab =>
      starProj_mul_of_le (he_proj a j) (he_proj b j) (he_mono_n j hab) (he_comm a j b j)
    cases m with
    | zero =>
        simp only [Nat.zero_le, ↓reduceIte, d]
        rw [he_comm n j 0 j, hmul_le 0 n (Nat.zero_le n)]
    | succ m =>
        by_cases hmn : m + 1 ≤ n
        · rw [if_pos hmn]; dsimp only [d]
          rw [mul_sub, he_comm n j (m + 1) j, hmul_le (m + 1) n hmn,
            he_comm n j m j, hmul_le m n (by omega)]
        · rw [if_neg hmn]; dsimp only [d]
          rw [mul_sub, hmul_le n (m + 1) (by omega), hmul_le n m (by omega), sub_self]
  have hd_orth : ∀ j {n₁ n₂}, n₁ ≠ n₂ → d j n₁ * d j n₂ = 0 := fun j {n₁ n₂} hne => by
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · rw [hd_comm]; exact this hne.symm (by omega)
    cases n₁ with
    | zero =>
        change e 0 j * d j n₂ = 0
        rw [he_mul_d, if_neg (by omega)]
    | succ n₁ =>
        change (e (n₁ + 1) j - e n₁ j) * d j n₂ = 0
        rw [sub_mul, he_mul_d, if_neg (by omega), he_mul_d, if_neg (by omega), sub_self]
  have hd_sum : ∀ j n, ∑ m ∈ Finset.range (n + 1), d j m = e n j := fun j n => by
    induction n with
    | zero => simp [d]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp [d]
  have hd_sep : ∀ j (v : H), (∀ n, d j n v = 0) → v = 0 := fun j v hv => by
    have he0 : ∀ n, e n j v = 0 := fun n => by
      rw [← hd_sum j n, sum_apply]
      exact Finset.sum_eq_zero fun m _ => hv m
    have h0t : Tendsto (fun n => e n j v) atTop (𝓝 (0 : H)) :=
      (tendsto_const_nhds (x := (0 : H))).congr fun n => (he0 n).symm
    exact tendsto_nhds_unique (he_tend_one j v) h0t
  -- Finite joint product projections `q τ = ∏_{j : Fin K} d j (τ j)` for `τ : Fin K → ℕ`.
  let prodAux : ∀ (r : ℕ), r ≤ K → (Fin K → ℕ) → H →L[ℂ] H := fun r =>
    Nat.rec (fun _ _ => 1)
      (fun r ih hr τ => ih (Nat.le_of_succ_le hr) τ * d ⟨r, hr⟩ (τ ⟨r, hr⟩)) r
  let q : (Fin K → ℕ) → H →L[ℂ] H := prodAux K le_rfl
  have hprod_comm_d : ∀ r (hr : r ≤ K) τ j n,
      prodAux r hr τ * d j n = d j n * prodAux r hr τ := fun r => by
    induction r with
    | zero => intro _ _ _ _; simp [prodAux]
    | succ r ih =>
        intro hr τ j n
        change (prodAux r _ τ * d ⟨r, hr⟩ (τ ⟨r, hr⟩)) * d j n =
          d j n * (prodAux r _ τ * d ⟨r, hr⟩ (τ ⟨r, hr⟩))
        rw [mul_assoc, hd_comm, ← mul_assoc, ih, mul_assoc]
  have hprod_comm_e : ∀ r (hr : r ≤ K) τ n j,
      prodAux r hr τ * e n j = e n j * prodAux r hr τ := fun r => by
    induction r with
    | zero => intro _ _ _ _; simp [prodAux]
    | succ r ih =>
        intro hr τ n j
        change (prodAux r _ τ * d ⟨r, hr⟩ (τ ⟨r, hr⟩)) * e n j =
          e n j * (prodAux r _ τ * d ⟨r, hr⟩ (τ ⟨r, hr⟩))
        rw [mul_assoc, hd_comm_e, ← mul_assoc, ih, mul_assoc]
  have hprod_comm : ∀ r (hr : r ≤ K) τ₁ τ₂,
      prodAux r hr τ₁ * prodAux r hr τ₂ = prodAux r hr τ₂ * prodAux r hr τ₁ := fun r => by
    induction r with
    | zero => intro _ _ _; simp [prodAux]
    | succ r ih =>
        intro hr τ₁ τ₂
        change (prodAux r _ τ₁ * d ⟨r, hr⟩ (τ₁ ⟨r, hr⟩)) *
            (prodAux r _ τ₂ * d ⟨r, hr⟩ (τ₂ ⟨r, hr⟩)) = _
        have h1 := hprod_comm_d r (Nat.le_of_succ_le hr) τ₁ ⟨r, hr⟩ (τ₂ ⟨r, hr⟩)
        have h2 := hprod_comm_d r (Nat.le_of_succ_le hr) τ₂ ⟨r, hr⟩ (τ₁ ⟨r, hr⟩)
        have h3 := ih (Nat.le_of_succ_le hr) τ₁ τ₂
        have h4 := hd_comm ⟨r, hr⟩ (τ₁ ⟨r, hr⟩) ⟨r, hr⟩ (τ₂ ⟨r, hr⟩)
        calc
          prodAux r (Nat.le_of_succ_le hr) τ₁ * d ⟨r, hr⟩ (τ₁ ⟨r, hr⟩) *
              (prodAux r (Nat.le_of_succ_le hr) τ₂ * d ⟨r, hr⟩ (τ₂ ⟨r, hr⟩))
              = prodAux r (Nat.le_of_succ_le hr) τ₁ *
                  (d ⟨r, hr⟩ (τ₁ ⟨r, hr⟩) * prodAux r (Nat.le_of_succ_le hr) τ₂) *
                  d ⟨r, hr⟩ (τ₂ ⟨r, hr⟩) := by simp only [mul_assoc]
          _ = (prodAux r (Nat.le_of_succ_le hr) τ₁ * prodAux r (Nat.le_of_succ_le hr) τ₂) *
                (d ⟨r, hr⟩ (τ₁ ⟨r, hr⟩) * d ⟨r, hr⟩ (τ₂ ⟨r, hr⟩)) := by
                rw [← h2]; simp only [mul_assoc]
          _ = (prodAux r (Nat.le_of_succ_le hr) τ₂ * prodAux r (Nat.le_of_succ_le hr) τ₁) *
                (d ⟨r, hr⟩ (τ₂ ⟨r, hr⟩) * d ⟨r, hr⟩ (τ₁ ⟨r, hr⟩)) := by rw [h3, h4]
          _ = (prodAux r (Nat.le_of_succ_le hr) τ₂ * d ⟨r, hr⟩ (τ₂ ⟨r, hr⟩)) *
                (prodAux r (Nat.le_of_succ_le hr) τ₁ * d ⟨r, hr⟩ (τ₁ ⟨r, hr⟩)) := by
              rw [mul_assoc (prodAux r (Nat.le_of_succ_le hr) τ₂)
                    (prodAux r (Nat.le_of_succ_le hr) τ₁),
                ← mul_assoc (prodAux r (Nat.le_of_succ_le hr) τ₁)
                    (d ⟨r, hr⟩ (τ₂ ⟨r, hr⟩)), h1]
              simp only [mul_assoc]
  have hprod_proj : ∀ r (hr : r ≤ K) τ,
      IsStarProjection (prodAux r hr τ) ∧ prodAux r hr τ ∈ M := fun r => by
    induction r with
    | zero => intro _ _; exact ⟨isStarProjection_one, M.one_mem⟩
    | succ r ih =>
        intro hr τ
        obtain ⟨hp, hm⟩ := ih (Nat.le_of_succ_le hr) τ
        have hd := hd_proj ⟨r, hr⟩ (τ ⟨r, hr⟩)
        have hc := hprod_comm_d r (Nat.le_of_succ_le hr) τ ⟨r, hr⟩ (τ ⟨r, hr⟩)
        refine ⟨⟨?_, ?_⟩, M.mul_mem hm (hd_mem _ _)⟩
        · change (prodAux r _ τ * d _ _) * (prodAux r _ τ * d _ _) = prodAux r _ τ * d _ _
          rw [mul_assoc, ← mul_assoc (d _ _), ← hc, mul_assoc, hd.1.eq, ← mul_assoc, hp.1.eq]
        · rw [isSelfAdjoint_iff]
          change star (prodAux r _ τ * d _ _) = prodAux r _ τ * d _ _
          rw [star_mul, hp.2.star_eq, hd.2.star_eq, hc]
  have hprod_orth : ∀ r (hr : r ≤ K) {τ₁ τ₂ : Fin K → ℕ} (j : Fin K),
      j.1 < r → τ₁ j ≠ τ₂ j → prodAux r hr τ₁ * prodAux r hr τ₂ = 0 := fun r => by
    induction r with
    | zero => intro _ _ _ j hj; exact (Nat.not_lt_zero j.1 hj).elim
    | succ r ih =>
        intro hr τ₁ τ₂ j hj hne
        change (prodAux r (Nat.le_of_succ_le hr) τ₁ * d ⟨r, hr⟩ (τ₁ ⟨r, hr⟩)) *
            (prodAux r (Nat.le_of_succ_le hr) τ₂ * d ⟨r, hr⟩ (τ₂ ⟨r, hr⟩)) = 0
        have h2 := hprod_comm_d r (Nat.le_of_succ_le hr) τ₂ ⟨r, hr⟩ (τ₁ ⟨r, hr⟩)
        have hfact : prodAux r (Nat.le_of_succ_le hr) τ₁ * d ⟨r, hr⟩ (τ₁ ⟨r, hr⟩) *
            (prodAux r (Nat.le_of_succ_le hr) τ₂ * d ⟨r, hr⟩ (τ₂ ⟨r, hr⟩)) =
            (prodAux r (Nat.le_of_succ_le hr) τ₁ * prodAux r (Nat.le_of_succ_le hr) τ₂) *
              (d ⟨r, hr⟩ (τ₁ ⟨r, hr⟩) * d ⟨r, hr⟩ (τ₂ ⟨r, hr⟩)) := by
          calc
            _ = prodAux r (Nat.le_of_succ_le hr) τ₁ *
                (d ⟨r, hr⟩ (τ₁ ⟨r, hr⟩) * prodAux r (Nat.le_of_succ_le hr) τ₂) *
                  d ⟨r, hr⟩ (τ₂ ⟨r, hr⟩) := by simp only [mul_assoc]
            _ = _ := by rw [← h2]; simp only [mul_assoc]
        rw [hfact]
        by_cases hjr : j.1 = r
        · have hjeq : j = ⟨r, hr⟩ := Fin.ext hjr
          rw [← hjeq, hd_orth j hne, mul_zero]
        · rw [ih (Nat.le_of_succ_le hr) j (by omega) hne, zero_mul]
  have hprod_eq_of_agree : ∀ r (hr : r ≤ K) {τ₁ τ₂ : Fin K → ℕ},
      (∀ j : Fin K, j.1 < r → τ₁ j = τ₂ j) → prodAux r hr τ₁ = prodAux r hr τ₂ := fun r => by
    induction r with
    | zero => intro _ _ _ _; rfl
    | succ r ih =>
        intro hr τ₁ τ₂ hag
        change prodAux r _ τ₁ * d ⟨r, hr⟩ (τ₁ ⟨r, hr⟩) =
          prodAux r _ τ₂ * d ⟨r, hr⟩ (τ₂ ⟨r, hr⟩)
        rw [ih (Nat.le_of_succ_le hr) (fun j hj => hag j (by omega)),
          hag ⟨r, hr⟩ (Nat.lt_succ_self r)]
  have hprod_sep : ∀ r (hr : r ≤ K) (v : H),
      (∀ τ : Fin K → ℕ, prodAux r hr τ v = 0) → v = 0 := fun r => by
    induction r with
    | zero => intro _ v hv; simpa [prodAux] using hv (fun _ => 0)
    | succ r ih =>
        intro hr v hv
        refine ih (Nat.le_of_succ_le hr) v fun τ => ?_
        refine hd_sep ⟨r, hr⟩ (prodAux r (Nat.le_of_succ_le hr) τ v) fun m => ?_
        let τ' : Fin K → ℕ := Function.update τ ⟨r, hr⟩ m
        have h1 : prodAux r (Nat.le_of_succ_le hr) τ = prodAux r (Nat.le_of_succ_le hr) τ' :=
          hprod_eq_of_agree r (Nat.le_of_succ_le hr) fun j hj => by
            have hne : j ≠ ⟨r, hr⟩ := fun he => by
              have := congr_arg Fin.val he; dsimp at this; omega
            exact (Function.update_of_ne hne m τ).symm
        have h2 : d ⟨r, hr⟩ m (prodAux r (Nat.le_of_succ_le hr) τ v) =
            prodAux (r + 1) hr τ' v := by
          rw [h1]
          change (d ⟨r, hr⟩ m * prodAux r _ τ') v =
            (prodAux r _ τ' * d ⟨r, hr⟩ (τ' ⟨r, hr⟩)) v
          have hupd : τ' ⟨r, hr⟩ = m := Function.update_self ⟨r, hr⟩ m τ
          rw [hupd, hprod_comm_d]
        rw [h2, hv τ']
  have he_mul_q : ∀ r (hr : r ≤ K) τ n (j : Fin K), j.1 < r →
      e n j * prodAux r hr τ = if τ j ≤ n then prodAux r hr τ else 0 := fun r => by
    induction r with
    | zero => intro _ _ _ j hj; exact (Nat.not_lt_zero j.1 hj).elim
    | succ r ih =>
        intro hr τ n j hj
        change e n j * (prodAux r _ τ * d ⟨r, hr⟩ (τ ⟨r, hr⟩)) =
          if τ j ≤ n then prodAux r _ τ * d ⟨r, hr⟩ (τ ⟨r, hr⟩) else 0
        by_cases hjr : j.1 = r
        · have hjeq : j = ⟨r, hr⟩ := Fin.ext hjr
          rw [← hjeq, ← mul_assoc, ← hprod_comm_e, mul_assoc, he_mul_d]
          split_ifs <;> simp
        · rw [← mul_assoc, ih (Nat.le_of_succ_le hr) τ n j (by omega)]
          split_ifs <;> simp
  -- Define `M₀ = {q τ}'' ≤ M`.
  have hq_proj : ∀ τ, IsStarProjection (q τ) := fun τ => (hprod_proj K le_rfl τ).1
  have hq_mem : ∀ τ, q τ ∈ M := fun τ => (hprod_proj K le_rfl τ).2
  have hq_orth : ∀ {τ₁ τ₂}, τ₁ ≠ τ₂ → q τ₁ * q τ₂ = 0 := fun {τ₁ τ₂} hne => by
    obtain ⟨j, hj⟩ : ∃ j, τ₁ j ≠ τ₂ j := not_forall.mp fun h => hne (funext h)
    exact hprod_orth K le_rfl j j.2 hj
  have hq_sep : ∀ v : H, (∀ τ, q τ v = 0) → v = 0 := hprod_sep K le_rfl
  have hQstar : ∀ g ∈ Set.range q, star g ∈ Set.range q := by
    rintro _ ⟨τ, rfl⟩; exact ⟨τ, (hq_proj τ).2.star_eq.symm⟩
  let M₀ : VonNeumannAlgebra H := doubleCommutant (Set.range q) hQstar
  have hM₀_le : M₀ ≤ M := doubleCommutant_le hQstar M (by rintro _ ⟨τ, rfl⟩; exact hq_mem τ)
  have hq_in_M₀ : ∀ τ, q τ ∈ M₀ := fun τ => subset_doubleCommutant hQstar ⟨τ, rfl⟩
  have hq_comm_M₀ : ∀ τ, ∀ a ∈ M₀, q τ * a = a * q τ := fun τ a ha => by
    have hq_cent : q τ ∈ vnaOfSet (Set.range q) hQstar := by
      rintro _ ⟨τ', rfl⟩; exact hprod_comm K le_rfl τ' τ
    exact (VonNeumannAlgebra.mem_commutant_iff.mp ha) (q τ) hq_cent
  have he_in_M₀ : ∀ n j, e n j ∈ M₀ := fun n j => by
    change e n j ∈ (vnaOfSet (Set.range q) hQstar).commutant
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro b hb
    refine sub_eq_zero.mp
      (ContinuousLinearMap.ext fun v => hq_sep ((b * e n j - e n j * b) v) fun τ => ?_)
    have hbq : q τ * b = b * q τ := hb (q τ) ⟨τ, rfl⟩
    have heq : q τ * e n j = e n j * q τ := hprod_comm_e K le_rfl τ n j
    have hmq : e n j * q τ = if τ j ≤ n then q τ else 0 := he_mul_q K le_rfl τ n j j.2
    change (q τ * (b * e n j - e n j * b)) v = 0
    have h0 : q τ * (b * e n j - e n j * b) = 0 := by
      have h1 : q τ * (b * e n j) = b * (e n j * q τ) := by
        rw [← mul_assoc, hbq, mul_assoc, ← heq]
      have h2 : q τ * (e n j * b) = (e n j * q τ) * b := by
        rw [← mul_assoc, heq]
      rw [mul_sub, h1, h2, hmq]
      split_ifs
      · rw [hbq, sub_self]
      · simp
    rw [h0, zero_apply]
  -- Every `a ∈ M₀` acts as a scalar multiple of `q τ` on each nonzero fiber `ran(q τ)`.
  have hM₀_scalar : ∀ a ∈ M₀, ∀ τ, ∃ c : ℂ, a * q τ = c • q τ := fun a ha τ => by
    by_cases hq0 : q τ = 0
    · exact ⟨0, by simp [hq0]⟩
    have hex : ∃ x : H, q τ x ≠ 0 := by
      by_contra hall
      exact hq0 (ContinuousLinearMap.ext fun x => not_ne_iff.mp fun h => hall ⟨x, h⟩)
    obtain ⟨x, hx⟩ := hex
    have hpos_qx : 0 < ‖q τ x‖ := norm_pos_iff.mpr hx
    let u : H := ((‖q τ x‖⁻¹ : ℝ) : ℂ) • q τ x
    have hqu : q τ u = u := by
      simp only [u, map_smul]; exact congr_arg _ (DFunLike.congr_fun (hq_proj τ).1.eq x)
    have huu : inner ℂ u u = 1 := by
      have hu1 : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos_qx.le),
          inv_mul_cancel₀ hpos_qx.ne']
      rw [inner_self_eq_norm_sq_to_K, hu1]; simp
    refine ⟨inner ℂ u (a u), ContinuousLinearMap.ext fun ξ => ?_⟩
    let w : H := q τ ξ
    have hqw : q τ w = w := by change (q τ * q τ) ξ = q τ ξ; rw [(hq_proj τ).1.eq]
    let B : H →L[ℂ] H := rankOne u w
    have hB_cent : B ∈ vnaOfSet (Set.range q) hQstar := by
      rintro _ ⟨τ', rfl⟩
      ext η
      by_cases hτ : τ' = τ
      · subst hτ
        change q τ' (B η) = B (q τ' η)
        simp only [B, rankOne_apply, map_smul, hqw]
        rw [← inner_selfAdjoint_apply (q τ') (hq_proj τ').2, hqu]
      · have horth : q τ' * q τ = 0 := hq_orth hτ
        have hq'u : q τ' u = 0 := by
          rw [← hqu]; exact DFunLike.congr_fun horth u
        have hq'w : q τ' w = 0 := by
          rw [← hqw]; exact DFunLike.congr_fun horth w
        change q τ' (B η) = B (q τ' η)
        simp only [B, rankOne_apply, map_smul, hq'w, smul_zero]
        rw [← inner_selfAdjoint_apply (q τ') (hq_proj τ').2, hq'u, inner_zero_left, zero_smul]
    have haB : B * a = a * B := (VonNeumannAlgebra.mem_commutant_iff.mp ha) B hB_cent
    have happ : B (a u) = a (B u) := DFunLike.congr_fun haB u
    simp only [B, rankOne_apply, huu, one_smul] at happ
    exact happ.symm
  -- `M₀` is commutative and countably decomposable.
  have hM₀_comm : ∀ a ∈ M₀, ∀ b ∈ M₀, a * b = b * a := fun a ha b hb => by
    refine sub_eq_zero.mp (ContinuousLinearMap.ext fun v => hq_sep ((a * b - b * a) v) fun τ => ?_)
    obtain ⟨ca, hca⟩ := hM₀_scalar a ha τ
    obtain ⟨cb, hcb⟩ := hM₀_scalar b hb τ
    change (q τ * (a * b - b * a)) v = 0
    have h1 : (a * b) * q τ = (ca * cb) • q τ := by
      rw [mul_assoc, hcb, mul_smul_comm, hca, smul_smul, mul_comm cb ca]
    have h2 : (b * a) * q τ = (ca * cb) • q τ := by
      rw [mul_assoc, hca, mul_smul_comm, hcb, smul_smul]
    have hc : q τ * (a * b - b * a) = (a * b - b * a) * q τ := by
      simp only [mul_sub, sub_mul, ← mul_assoc, hq_comm_M₀ τ a ha, hq_comm_M₀ τ b hb]
      simp only [mul_assoc, hq_comm_M₀ τ a ha, hq_comm_M₀ τ b hb]
    rw [hc, sub_mul, h1, h2, sub_self, zero_apply]
  have hM₀_cd : CountablyDecomposable M₀ := by
    classical
    intro S hS hSpw
    have hex_τ : ∀ p : S, ∃ τ : Fin K → ℕ, q τ ≠ 0 ∧ p.1 * q τ = q τ := fun ⟨p, hpS⟩ => by
      obtain ⟨hpM, hpP, hp0⟩ := hS p hpS
      have hex : ∃ τ, p * q τ ≠ 0 := by
        by_contra hall
        refine hp0 (ContinuousLinearMap.ext fun v => hq_sep (p v) fun τ => ?_)
        change (q τ * p) v = 0
        rw [hq_comm_M₀ τ p hpM, not_ne_iff.mp (fun h => hall ⟨τ, h⟩),
          zero_apply]
      obtain ⟨τ, hne⟩ := hex
      have hqne : q τ ≠ 0 := fun h0 => hne (by simp [h0])
      obtain ⟨c, hc⟩ := hM₀_scalar p hpM τ
      have hidem : (p * q τ) * (p * q τ) = p * q τ := by
        rw [mul_assoc, ← mul_assoc (q τ), hq_comm_M₀ τ p hpM, mul_assoc, (hq_proj τ).1.eq,
          ← mul_assoc, hpP.1.eq]
      rw [hc, smul_mul_smul_comm, (hq_proj τ).1.eq] at hidem
      have hcsq : c * c = c := by
        have hsub : (c * c - c) • q τ = 0 := by rw [sub_smul, hidem, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hqne)
      have hc1 : c = 1 := by
        have : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hcsq, sub_self]
        rcases mul_eq_zero.mp this with rfl | hc1
        · rw [zero_smul] at hc; exact (hne hc).elim
        · exact sub_eq_zero.mp hc1
      rw [hc1, one_smul] at hc
      exact ⟨τ, hqne, hc⟩
    choose f hf_ne hf_eq using hex_τ
    have hfinj : Function.Injective f := fun p₁ p₂ hfeq => by
      by_contra hne
      have hp12 : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
      have horth : p₁.1 * p₂.1 = 0 := hSpw p₁.2 p₂.2 hp12
      let τ := f p₁
      have h1 : p₁.1 * q τ = q τ := hf_eq p₁
      have h2 : p₂.1 * q τ = q τ := by dsimp only [τ]; rw [hfeq]; exact hf_eq p₂
      have hp2M : p₂.1 ∈ M₀ := (hS p₂.1 p₂.2).1
      have hq0 : q τ = 0 := calc
        q τ = q τ * q τ := (hq_proj τ).1.eq.symm
        _ = (p₁.1 * q τ) * (p₂.1 * q τ) := by rw [h1, h2]
        _ = p₁.1 * (q τ * p₂.1) * q τ := by simp only [mul_assoc]
        _ = (p₁.1 * p₂.1) * (q τ * q τ) := by rw [hq_comm_M₀ τ p₂.1 hp2M]; simp only [mul_assoc]
        _ = 0 := by rw [horth, zero_mul]
      exact hf_ne p₁ hq0
    have : Countable (Fin K → ℕ) := inferInstance
    exact Set.countable_coe_iff.mp (hfinj.countable)
  -- Step-function approximants `y n = (1 / N) • ∑ j : Fin K, e n j ∈ M₀`.
  let y : ℕ → H →L[ℂ] H := fun n =>
    ((1 / (N : ℝ) : ℝ) : ℂ) • ∑ j : Fin K, e n j
  have hy_mem : ∀ n, y n ∈ M₀ := fun n =>
    Subalgebra.smul_mem M₀.toSubalgebra (M₀.sum_mem fun j _ => he_in_M₀ n j) _
  have hy_pos : ∀ n, 0 ≤ y n := fun n =>
    smul_real_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      nonneg_of_isStarProjection (he_proj n j))
  have hy_mono : Monotone y := fun m n hmn => by
    rw [← sub_nonneg]
    have : y n - y m = ((1 / (N : ℝ) : ℝ) : ℂ) • ∑ j : Fin K, (e n j - e m j) := by
      simp [y, ← smul_sub, Finset.sum_sub_distrib]
    rw [this]
    exact smul_real_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (he_mono_n j hmn))
  -- Spectral-window bound `0 ≤ x n - y n ≤ (1 / N) • 1` for every `n`.
  have hy_err : ∀ n, y n ≤ x n ∧ x n - y n ≤ ((1 / (N : ℝ) : ℝ) : ℂ) • 1 := fun n => by
    let E : ℕ → H →L[ℂ] H := fun r =>
      if h : r = 0 then 1
      else if hr : r ≤ K then e n ⟨r - 1, by omega⟩
      else 0
    have hE0 : E 0 = 1 := by simp [E]
    have hEN : E N = 0 := by
      have h1 : N ≠ 0 := by dsimp [N]; omega
      have h2 : ¬ (N ≤ K) := by dsimp [N]; omega
      simp [E, h2]
    have hEsucc : ∀ j : Fin K, E (j.1 + 1) = e n j := fun j => by
      have h1 : j.1 + 1 ≠ 0 := by omega
      have h2 : j.1 + 1 ≤ K := by omega
      simp [E, h2]
    have hE_proj : ∀ r, IsStarProjection (E r) := fun r => by
      dsimp only [E]
      split_ifs with h1 h2
      · exact isStarProjection_one
      · exact he_proj n _
      · exact isStarProjection_zero
    have hE_comm : ∀ r s, E r * E s = E s * E r := fun r s => by
      dsimp only [E]
      split_ifs <;> simp [he_comm]
    have hE_anti : ∀ r < N, E (r + 1) ≤ E r := fun r hr => by
      by_cases hr0 : r = 0
      · subst hr0; rw [hE0]
        exact sub_nonneg.mp (nonneg_of_isStarProjection (isStarProjection_one_sub (hE_proj 1)))
      · by_cases hrK : r < K
        · have h1 := hEsucc ⟨r - 1, by omega⟩
          rw [show r - 1 + 1 = r by omega] at h1
          rw [h1, hEsucc ⟨r, hrK⟩]
          refine he_sot_le le_rfl ?_
          dsimp [thr]
          refine div_le_div_of_nonneg_right ?_ hNpos.le
          have : (r - 1 : ℕ) + 1 ≤ r + 1 := by omega
          exact_mod_cast this
        · have hrEq : r = K := by dsimp [N] at hr; omega
          subst hrEq; change E N ≤ E K; rw [hEN]
          exact nonneg_of_isStarProjection (hE_proj K)
    let P : ℕ → H →L[ℂ] H := fun r => E r - E (r + 1)
    have hP_sum : ∑ r ∈ Finset.range N, P r = 1 := by
      have htel : ∀ m, ∑ r ∈ Finset.range m, P r = E 0 - E m := fun m => by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; simp only [P]; abel
      rw [htel N, hE0, hEN, sub_zero]
    have hP_abel : ∑ r ∈ Finset.range N, ((r : ℝ) : ℂ) • P r = ∑ j : Fin K, e n j := by
      have hab : ∀ m, ∑ r ∈ Finset.range (m + 1), ((r : ℝ) : ℂ) • P r =
          (∑ s ∈ Finset.range m, E (s + 1)) - ((m : ℝ) : ℂ) • E (m + 1) := fun m => by
        induction m with
        | zero => simp [P]
        | succ m ih =>
            rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
            simp only [P, smul_sub, Nat.cast_add, Nat.cast_one, Complex.ofReal_add,
              Complex.ofReal_one, add_smul, one_smul]
            abel
      change ∑ r ∈ Finset.range (K + 1), ((r : ℝ) : ℂ) • P r = _
      rw [hab K, show E (K + 1) = E N from rfl, hEN, smul_zero, sub_zero,
        ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun j _ => hEsucc j
    have hP_fact : ∀ r < N, P r = E r * (1 - E (r + 1)) := fun r hr => by
      have hm := starProj_mul_of_le (hE_proj (r + 1)) (hE_proj r) (hE_anti r hr)
        (hE_comm (r + 1) r)
      rw [mul_sub, mul_one, hE_comm r (r + 1), hm]
    have hE_comm_x : ∀ r, E r * x n = x n * E r := fun r => by
      dsimp only [E]
      split_ifs with h1 h2
      · simp
      · refine ContinuousLinearMap.ext fun v => tendsto_nhds_unique
          (he_sot n _ (x n v))
          ((((x n).continuous.tendsto _).comp (he_sot n _ v)).congr fun m =>
            DFunLike.congr_fun (specApprox_comm (hxsa n) _ m rfl) v)
      · simp
    have hwin_low : ∀ r < N, (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) • P r ≤ P r * x n := fun r hr => by
      rw [← sub_nonneg, show P r * x n - (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) • P r =
        P r * (x n - (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) • 1) by rw [mul_sub, mul_smul_comm, mul_one],
        hP_fact r hr]
      have h1E0 : 0 ≤ 1 - E (r + 1) :=
        nonneg_of_isStarProjection (isStarProjection_one_sub (hE_proj _))
      have hEr_low : 0 ≤ E r * (x n - (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) • 1) := by
        by_cases hr0 : r = 0
        · subst hr0; simpa [hE0] using hpos n
        · have hrK : r ≤ K := by dsimp [N] at hr; omega
          let j : Fin K := ⟨r - 1, by omega⟩
          have hEj : E r = e n j := by
            have := hEsucc j; rwa [show j.1 + 1 = r by dsimp [j]; omega] at this
          have htj : ((r : ℝ) / (N : ℝ)) = thr j := by
            dsimp [thr, j]; congr 1
            have : (r - 1 : ℕ) + 1 = r := by omega
            exact_mod_cast this.symm
          rw [hEj, htj]; exact he_low n j
      have hcomm1 : (1 - E (r + 1)) * E r = E r * (1 - E (r + 1)) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, hE_comm]
      have hrewrite : E r * (1 - E (r + 1)) * (x n - (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) • 1) =
          (1 - E (r + 1)) * (E r * (x n - (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) • 1)) := by
        rw [← mul_assoc (1 - E (r + 1)), hcomm1]
      rw [hrewrite]
      refine mul_nonneg_of_commute h1E0 hEr_low ?_
      have hc1 : (1 - E (r + 1)) * E r = E r * (1 - E (r + 1)) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, hE_comm]
      have hc2 : (1 - E (r + 1)) * (x n - (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) • 1) =
          (x n - (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) • 1) * (1 - E (r + 1)) := by
        simp only [sub_mul, mul_sub, one_mul, mul_one, mul_smul_comm, smul_mul_assoc,
          smul_sub, hE_comm_x]
        abel
      rw [← mul_assoc, hc1, mul_assoc, hc2, ← mul_assoc]
    have hwin_high : ∀ r < N,
        P r * x n ≤ ((((r : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) • P r := fun r hr => by
      rw [← sub_nonneg, show ((((r : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) • P r - P r * x n =
        P r * (((((r : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) • 1 - x n) by
          rw [mul_sub, mul_smul_comm, mul_one],
        hP_fact r hr, mul_assoc]
      have hEr0 : 0 ≤ E r := nonneg_of_isStarProjection (hE_proj r)
      have h1E_high :
          0 ≤ (1 - E (r + 1)) * (((((r : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) • 1 - x n) := by
        by_cases hrK : r < K
        · rw [hEsucc ⟨r, hrK⟩]; exact he_high n ⟨r, hrK⟩
        · have hrEq : r = K := by dsimp [N] at hr; omega
          subst hrEq
          have hNdiv : (((K : ℝ) + 1) / (N : ℝ)) = 1 := by
            have : (K : ℝ) + 1 = (N : ℝ) := by dsimp [N]; push_cast; ring
            rw [this, div_self hNpos.ne']
          rw [show E (K + 1) = E N from rfl, hEN, hNdiv]
          simpa using sub_nonneg.mpr (hx1 n)
      refine mul_nonneg_of_commute hEr0 h1E_high ?_
      have hc1 : E r * (1 - E (r + 1)) = (1 - E (r + 1)) * E r := by
        rw [mul_sub, sub_mul, mul_one, one_mul, hE_comm]
      have hc2 : E r * (((((r : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) • 1 - x n) =
          (((((r : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) • 1 - x n) * E r := by
        simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, hE_comm_x]
      rw [← mul_assoc, hc1, mul_assoc, hc2, ← mul_assoc]
    have hsum_Px : ∑ r ∈ Finset.range N, P r * x n = x n := by
      rw [← Finset.sum_mul, hP_sum, one_mul]
    have hsum_low : ∑ r ∈ Finset.range N, (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) • P r = y n := by
      have : ∀ r : ℕ, (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) • P r =
          ((1 / (N : ℝ) : ℝ) : ℂ) • (((r : ℝ) : ℂ) • P r) := fun r => by
        rw [smul_smul, ← Complex.ofReal_mul, one_div_mul_eq_div]
      simp_rw [this]; rw [← Finset.smul_sum, hP_abel]
    have hsum_high : ∑ r ∈ Finset.range N, ((((r : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) • P r =
        y n + ((1 / (N : ℝ) : ℝ) : ℂ) • 1 := by
      have : ∀ r : ℕ, ((((r : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) • P r =
          (((r : ℝ) / (N : ℝ) : ℝ) : ℂ) • P r + ((1 / (N : ℝ) : ℝ) : ℂ) • P r := fun r => by
        rw [← add_smul, ← Complex.ofReal_add, add_div]
      simp_rw [this]
      rw [Finset.sum_add_distrib, hsum_low, ← Finset.smul_sum, hP_sum]
    constructor
    · rw [← sub_nonneg, ← hsum_Px, ← hsum_low, ← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun r hr =>
        sub_nonneg.mpr (hwin_low r (Finset.mem_range.mp hr))
    · have hle : x n ≤ y n + ((1 / (N : ℝ) : ℝ) : ℂ) • 1 := by
        rw [← sub_nonneg, ← hsum_Px, ← hsum_high, ← Finset.sum_sub_distrib]
        exact Finset.sum_nonneg fun r hr =>
          sub_nonneg.mpr (hwin_high r (Finset.mem_range.mp hr))
      rwa [sub_le_iff_le_add']
  refine ⟨M₀, hM₀_le, hM₀_comm, hM₀_cd, y, hy_mem, hy_pos, fun n => (hy_err n).1, hy_mono,
    fun n => (opNorm_le_of_nonneg_of_le (by positivity)
      (sub_nonneg.mpr (hy_err n).1) (hy_err n).2).trans hNinv⟩

/-- Corollary: Weaver's question has an unconditional affirmative answer for every commutative
(abelian) von Neumann algebra `M`. -/
theorem exists_countablyDecomposable_approx_of_commutative
    (M : VonNeumannAlgebra H) (hcomm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a)
    (x : ℕ → H →L[ℂ] H) (hxM : ∀ n, x n ∈ M) (hpos : ∀ n, 0 ≤ x n) (hmono : Monotone x)
    (hwot : ∀ v w : H, Tendsto (fun n => inner ℂ (x n v) w) atTop (𝓝 (inner ℂ v w)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M₀ : VonNeumannAlgebra H, M₀ ≤ M ∧ CountablyDecomposable M₀ ∧
      ∃ y : ℕ → H →L[ℂ] H, (∀ n, y n ∈ M₀) ∧ ∀ n, ‖x n - y n‖ ≤ ε := by
  obtain ⟨M₀, hle, _, hcd, y, hyM, _, _, _, hyerr⟩ :=
    exists_countablyDecomposable_approx_of_commute M x hxM hpos hmono
      (fun m n => hcomm _ (hxM m) _ (hxM n)) hwot ε hε
  exact ⟨M₀, hle, hcd, y, hyM, hyerr⟩

/-- Universal scalar threshold `ε ≥ 1 / 2`: for every von Neumann algebra `M` (commutative or not),
every positive monotone sequence `(x_n)` in `M` converging in the weak operator topology to `1`,
and every `ε ≥ 1 / 2`, the scalar von Neumann subalgebra `M₀ ≤ M` and constant sequence
`y_n = (1 / 2) • 1` satisfy `CountablyDecomposable M₀` and `‖x_n - y_n‖ ≤ ε` for all `n`. -/
theorem exists_countablyDecomposable_approx_of_half_le
    (M : VonNeumannAlgebra H) (x : ℕ → H →L[ℂ] H)
    (_hxM : ∀ n, x n ∈ M) (hpos : ∀ n, 0 ≤ x n) (hmono : Monotone x)
    (hwot : ∀ v w : H, Tendsto (fun n => inner ℂ (x n v) w) atTop (𝓝 (inner ℂ v w)))
    (ε : ℝ) (hε : (1 / 2 : ℝ) ≤ ε) :
    ∃ M₀ : VonNeumannAlgebra H, M₀ ≤ M ∧ CountablyDecomposable M₀ ∧
      ∃ y : ℕ → H →L[ℂ] H, (∀ n, y n ∈ M₀) ∧ ∀ n, ‖x n - y n‖ ≤ ε := by
  have hx1 : ∀ n, x n ≤ 1 := nonneg_le_one_of_monotone_wot_one hpos hmono hwot
  let M₀ : VonNeumannAlgebra H := doubleCommutant {(1 : H →L[ℂ] H)} (by simp)
  have hM₀_le : M₀ ≤ M := doubleCommutant_le (by simp) M (by simp)
  have hM₀_cd : CountablyDecomposable M₀ := by
    intro S hS _
    refine Set.Subsingleton.countable fun p₁ hp₁ p₂ hp₂ => ?_
    -- Every nonzero projection in `{1}'' = B(H)'` equals `1`.
    have heq1 : ∀ p ∈ S, p = 1 := fun p hp => by
      obtain ⟨hpM, hpP, hp0⟩ := hS p hp
      have hcomm_all : ∀ B : H →L[ℂ] H, B * p = p * B := fun B =>
        (VonNeumannAlgebra.mem_commutant_iff.mp hpM) B (by simp [mem_vnaOfSet_iff])
      have hex : ∃ u : H, p u ≠ 0 := by
        by_contra hall
        exact hp0 (ContinuousLinearMap.ext fun u => not_ne_iff.mp fun h => hall ⟨u, h⟩)
      obtain ⟨u₀, hu₀⟩ := hex
      have hpos_u : 0 < ‖p u₀‖ := norm_pos_iff.mpr hu₀
      let u : H := ((‖p u₀‖⁻¹ : ℝ) : ℂ) • p u₀
      have hpu : p u = u := by
        simp only [u, map_smul]; exact congr_arg _ (DFunLike.congr_fun hpP.1.eq u₀)
      have huu : inner ℂ u u = 1 := by
        have : ‖u‖ = 1 := by
          dsimp only [u]
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos_u.le),
            inv_mul_cancel₀ hpos_u.ne']
        rw [inner_self_eq_norm_sq_to_K, this]; simp
      refine ContinuousLinearMap.ext fun v => ?_
      have h : rankOne u v (p u) = p (rankOne u v u) :=
        DFunLike.congr_fun (hcomm_all (rankOne u v)) u
      simp only [rankOne_apply, hpu, huu, one_smul] at h
      exact h.symm
    rw [heq1 p₁ hp₁, heq1 p₂ hp₂]
  refine ⟨M₀, hM₀_le, hM₀_cd, fun _ => ((1 / 2 : ℝ) : ℂ) • 1,
    fun _ => Subalgebra.smul_mem M₀.toSubalgebra M₀.one_mem _, fun n => ?_⟩
  refine (opNorm_le_of_interval (by norm_num : (0 : ℝ) ≤ 1 / 2) ?_ ?_).trans hε
  · rw [← sub_nonneg, sub_neg_eq_add, sub_add_cancel]; exact hpos n
  · rw [sub_le_iff_le_add, ← add_smul, show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 by norm_num,
      one_smul]
    exact hx1 n

end PositiveDichotomy

end Mathoverflow243711

set_option linter.hashCommand false in
/--
info: 'Mathoverflow243711.exists_vonNeumann_monotone_wot_one_not_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow243711.exists_vonNeumann_monotone_wot_one_not_approx

set_option linter.hashCommand false in
/--
info: 'Mathoverflow243711.mathoverflow_243711' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow243711.mathoverflow_243711

set_option linter.hashCommand false in
/--
info: 'Mathoverflow243711.exists_countablyDecomposable_approx_of_commute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow243711.exists_countablyDecomposable_approx_of_commute

set_option linter.hashCommand false in
/--
info: 'Mathoverflow243711.exists_countablyDecomposable_approx_of_commutative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow243711.exists_countablyDecomposable_approx_of_commutative

set_option linter.hashCommand false in
/--
info: 'Mathoverflow243711.exists_countablyDecomposable_approx_of_half_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Mathoverflow243711.exists_countablyDecomposable_approx_of_half_le


end
