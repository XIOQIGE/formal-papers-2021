module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianchao Bai, Yuxue Ma, Hao Sun, Miao
   Zhang, "Iteration complexity analysis of a partial LQP-based alternating direction method of
   multipliers", arXiv:2103.16752, https://arxiv.org/abs/2103.16752. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16752.Preliminaries
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Metric Positive Definiteness and Contraction Properties (`arXiv:2103.16752` §3.1)

Algebraic identities for the block metric operators `H = Q M^{-1}` and
`G = Q^\top + Q - M^\top H M - 2N`, symmetric positive definiteness and coercivity of `H`,
and the fundamental descent and contraction inequalities for `ADMM-LQP`.

## Main declarations

- `opH_comp_opM`, `opH_isSymmetric`, `opG_isSymmetric`, `inner_opG_eq`: structural operator
  identities.
- `opH_posDef`, `opH_coercive`: symmetric positive definiteness and coercivity of `H`
  (`Lemma 5`).
- `basic_descent_ineq`: variational descent inequality (`Theorem 1`).
- `contraction_ineq`: Fejér-type contraction inequality (`Theorem 2`).

## Source correspondence

- `main.tex` Section 3.1.
-/

namespace Papers.arxiv_2103_16752

open scoped InnerProductSpace Matrix

public section

private lemma inner_toEuclideanLin_transpose_local {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x (Matrix.toEuclideanLin Mᵀ y) = inner ℝ (Matrix.toEuclideanLin M x) y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (Mᵀ *ᵥ y.ofLp) ⬝ᵥ x.ofLp = y.ofLp ⬝ᵥ (M *ᵥ x.ofLp)
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma inner_toEuclideanLin_transpose_left_local {n d : ℕ} (M : Matrix (Fin n) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (Matrix.toEuclideanLin Mᵀ y) x = inner ℝ y (Matrix.toEuclideanLin M x) := by
  rw [real_inner_comm, inner_toEuclideanLin_transpose_local, real_inner_comm]

private lemma toEuclideanLin_mul_apply_local {n k d : ℕ}
    (M : Matrix (Fin n) (Fin k) ℝ) (N : Matrix (Fin k) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (M * N) x = Matrix.toEuclideanLin M (Matrix.toEuclideanLin N x) := by
  ext i
  change ((M * N) *ᵥ x.ofLp) i = (M *ᵥ (N *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

/-- Factorization `H M = Q`. -/
theorem opH_comp_opM {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) {μ β α τ : ℝ} (hβ : β ≠ 0) (hat : α + τ ≠ 0)
    (w : VarW p n d m) :
    opH A B r μ β α τ (opM B β α τ w) = opQ A B r μ β α w := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i j
    simp [opH_apply_fst, opM_apply_fst]
  · simp only [opH_apply_snd_fst, opM_apply_snd_fst, opM_apply_snd_snd, opQ_apply_snd_fst,
      map_add, map_neg, map_smul, ← toEuclideanLin_mul_apply_local]
    have hc1 : (1 - α * τ / (α + τ)) * β + (α / (α + τ)) * (τ * β) = β := by
      field_simp [hat]
      ring
    have hc2 : (α / (α + τ)) * (α + τ) = α := div_mul_cancel₀ α hat
    calc
      ((1 - α * τ / (α + τ)) * β) • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 -
          (α / (α + τ)) • (-((τ * β) • Matrix.toEuclideanLin (Bᵀ * B) w.2.1) +
            (α + τ) • Matrix.toEuclideanLin Bᵀ w.2.2)
        = (((1 - α * τ / (α + τ)) * β) + (α / (α + τ)) * (τ * β)) •
            Matrix.toEuclideanLin (Bᵀ * B) w.2.1 -
          ((α / (α + τ)) * (α + τ)) • Matrix.toEuclideanLin Bᵀ w.2.2 := by
          module
      _ = β • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 - α • Matrix.toEuclideanLin Bᵀ w.2.2 := by
          rw [hc1, hc2]
  · simp only [opH_apply_snd_snd, opM_apply_snd_fst, opM_apply_snd_snd, opQ_apply_snd_snd]
    have hc1 : -(α / (α + τ)) - (1 / ((α + τ) * β)) * (τ * β) = -1 := by
      field_simp [hat, hβ]
      ring
    have hc2 : (1 / ((α + τ) * β)) * (α + τ) = β⁻¹ := by
      field_simp [hat, hβ]
    calc
      -(α / (α + τ)) • Matrix.toEuclideanLin B w.2.1 +
          (1 / ((α + τ) * β)) • (-((τ * β) • Matrix.toEuclideanLin B w.2.1) + (α + τ) • w.2.2)
        = (-(α / (α + τ)) - (1 / ((α + τ) * β)) * (τ * β)) • Matrix.toEuclideanLin B w.2.1 +
          ((1 / ((α + τ) * β)) * (α + τ)) • w.2.2 := by
          module
      _ = -Matrix.toEuclideanLin B w.2.1 + β⁻¹ • w.2.2 := by
          rw [hc1, hc2, neg_one_smul]

/-- Symmetry of the block operator `H` with respect to the Euclidean inner product
(`Lemma 5`). -/
theorem opH_isSymmetric {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ)
    (u v : VarW p n d m) :
    innerW u (opH A B r μ β α τ v) = innerW (opH A B r μ β α τ u) v := by
  simp only [innerW_def, opH_apply_fst, opQ_apply_fst, opH_apply_snd_fst, opH_apply_snd_snd]
  have h1 :
      (∑ i : Fin p, inner ℝ (u.1 i) (((1 + μ) * r i) • v.1 i -
        β • ∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (v.1 j))) =
      ∑ i : Fin p, inner ℝ (((1 + μ) * r i) • u.1 i -
        β • ∑ j : Fin p, if j =
          i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (u.1 j)) (v.1 i) := by
    simp only [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, conj_trivial,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    simp_rw [inner_sum, sum_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : j = i
    · subst hij
      simp
    · have hji : i ≠ j := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      rw [toEuclideanLin_mul_apply_local,
        inner_toEuclideanLin_transpose_local,
        toEuclideanLin_mul_apply_local,
        inner_toEuclideanLin_transpose_left_local]
  have h2 :
      inner ℝ u.2.1 (((1 - α * τ / (α + τ)) * β) • Matrix.toEuclideanLin (Bᵀ * B) v.2.1 -
        (α / (α + τ)) • Matrix.toEuclideanLin Bᵀ v.2.2) +
      inner ℝ u.2.2 (-(α / (α + τ)) • Matrix.toEuclideanLin B v.2.1 +
        (1 / ((α + τ) * β)) • v.2.2) =
      inner ℝ (((1 - α * τ / (α + τ)) * β) • Matrix.toEuclideanLin (Bᵀ * B) u.2.1 -
        (α / (α + τ)) • Matrix.toEuclideanLin Bᵀ u.2.2) v.2.1 +
      inner ℝ (-(α / (α + τ)) • Matrix.toEuclideanLin B u.2.1 +
        (1 / ((α + τ) * β)) • u.2.2) v.2.2 := by
    simp only [inner_sub_right, inner_sub_left, inner_add_right, inner_add_left,
      inner_smul_right, inner_smul_left, conj_trivial]
    have hBB : inner ℝ u.2.1 (Matrix.toEuclideanLin (Bᵀ * B) v.2.1) =
        inner ℝ (Matrix.toEuclideanLin (Bᵀ * B) u.2.1) v.2.1 := by
      rw [toEuclideanLin_mul_apply_local,
        inner_toEuclideanLin_transpose_local,
        toEuclideanLin_mul_apply_local,
        inner_toEuclideanLin_transpose_left_local]
    have hB1 : inner ℝ u.2.1 (Matrix.toEuclideanLin Bᵀ v.2.2) =
        inner ℝ (Matrix.toEuclideanLin B u.2.1) v.2.2 := by
      rw [inner_toEuclideanLin_transpose_local]
    have hB2 : inner ℝ u.2.2 (Matrix.toEuclideanLin B v.2.1) =
        inner ℝ (Matrix.toEuclideanLin Bᵀ u.2.2) v.2.1 := by
      rw [inner_toEuclideanLin_transpose_left_local]
    rw [hBB, hB1, hB2]
    ring
  linarith

/-- Symmetry of the block operator `G` with respect to the Euclidean inner product. -/
theorem opG_isSymmetric {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) (μ β α τ : ℝ)
    (u v : VarW p n d m) :
    innerW u (opG A B r μ β α τ v) = innerW (opG A B r μ β α τ u) v := by
  simp only [innerW_def, opG_apply_fst, opG_apply_snd_fst, opG_apply_snd_snd]
  have h1 :
      (∑ i : Fin p, inner ℝ (u.1 i) (((1 - μ) * r i) • v.1 i -
        β • ∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (v.1 j))) =
      ∑ i : Fin p, inner ℝ (((1 - μ) * r i) • u.1 i -
        β • ∑ j : Fin p, if j =
          i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (u.1 j)) (v.1 i) := by
    simp only [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left, conj_trivial,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    simp_rw [inner_sum, sum_inner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : j = i
    · subst hij
      simp
    · have hji : i ≠ j := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      rw [toEuclideanLin_mul_apply_local,
        inner_toEuclideanLin_transpose_local,
        toEuclideanLin_mul_apply_local,
        inner_toEuclideanLin_transpose_left_local]
  have h2 :
      inner ℝ u.2.1 (((1 - τ) * β) • Matrix.toEuclideanLin (Bᵀ * B) v.2.1 +
        (τ - 1) • Matrix.toEuclideanLin Bᵀ v.2.2) +
      inner ℝ u.2.2 ((τ - 1) • Matrix.toEuclideanLin B v.2.1 +
        ((2 - α - τ) / β) • v.2.2) =
      inner ℝ (((1 - τ) * β) • Matrix.toEuclideanLin (Bᵀ * B) u.2.1 +
        (τ - 1) • Matrix.toEuclideanLin Bᵀ u.2.2) v.2.1 +
      inner ℝ ((τ - 1) • Matrix.toEuclideanLin B u.2.1 +
        ((2 - α - τ) / β) • u.2.2) v.2.2 := by
    simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, conj_trivial]
    have hBB : inner ℝ u.2.1 (Matrix.toEuclideanLin (Bᵀ * B) v.2.1) =
        inner ℝ (Matrix.toEuclideanLin (Bᵀ * B) u.2.1) v.2.1 := by
      rw [toEuclideanLin_mul_apply_local,
        inner_toEuclideanLin_transpose_local,
        toEuclideanLin_mul_apply_local,
        inner_toEuclideanLin_transpose_left_local]
    have hB1 : inner ℝ u.2.1 (Matrix.toEuclideanLin Bᵀ v.2.2) =
        inner ℝ (Matrix.toEuclideanLin B u.2.1) v.2.2 := by
      rw [inner_toEuclideanLin_transpose_local]
    have hB2 : inner ℝ u.2.2 (Matrix.toEuclideanLin B v.2.1) =
        inner ℝ (Matrix.toEuclideanLin Bᵀ u.2.2) v.2.1 := by
      rw [inner_toEuclideanLin_transpose_left_local]
    rw [hBB, hB1, hB2]
    ring
  linarith

/-- Quadratic form identity `d^\top G d = d^\top (Q^\top + Q - M^\top H M - 2N) d`. -/
theorem inner_opG_eq {p n d : ℕ} {m : Fin p → ℕ}
    (A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ)
    (B : Matrix (Fin n) (Fin d) ℝ)
    (r : Fin p → ℝ) {μ β α τ : ℝ} (hβ : β ≠ 0) (hat : α + τ ≠ 0)
    (w : VarW p n d m) :
    innerW w (opG A B r μ β α τ w) =
      2 * innerW w (opQ A B r μ β α w) -
        innerW (opM B β α τ w) (opH A B r μ β α τ (opM B β α τ w)) -
        2 * innerW w (opN r μ w) := by
  rw [opH_comp_opM A B r hβ hat w]
  simp only [innerW_def, opG_apply_fst, opG_apply_snd_fst, opG_apply_snd_snd,
    opQ_apply_fst, opQ_apply_snd_fst, opQ_apply_snd_snd,
    opM_apply_fst, opM_apply_snd_fst, opM_apply_snd_snd,
    opN_apply_fst, opN_apply_snd_fst, opN_apply_snd_snd,
    inner_zero_right, add_zero]
  have h1 :
      (∑ i : Fin p, inner ℝ (w.1 i) (((1 - μ) * r i) • w.1 i -
        β • ∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (w.1 j))) =
      2 * (∑ i : Fin p, inner ℝ (w.1 i) (((1 + μ) * r i) • w.1 i -
        β • ∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (w.1 j))) -
      (∑ i : Fin p, inner ℝ (w.1 i) (((1 + μ) * r i) • w.1 i -
        β • ∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (w.1 j))) -
      2 * (∑ i : Fin p, inner ℝ (w.1 i) ((μ * r i) • w.1 i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [inner_sub_right, inner_smul_right]
    ring
  have h2 :
      inner ℝ w.2.1 (((1 - τ) * β) • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 +
        (τ - 1) • Matrix.toEuclideanLin Bᵀ w.2.2) +
      inner ℝ w.2.2 ((τ - 1) • Matrix.toEuclideanLin B w.2.1 +
        ((2 - α - τ) / β) • w.2.2) =
      2 * (inner ℝ w.2.1 (β • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 -
          α • Matrix.toEuclideanLin Bᵀ w.2.2) +
        inner ℝ w.2.2 (-Matrix.toEuclideanLin B w.2.1 + β⁻¹ • w.2.2)) -
      (inner ℝ w.2.1 (β • Matrix.toEuclideanLin (Bᵀ * B) w.2.1 -
          α • Matrix.toEuclideanLin Bᵀ w.2.2) +
        inner ℝ (-((τ * β) • Matrix.toEuclideanLin B w.2.1) + (α + τ) • w.2.2)
          (-Matrix.toEuclideanLin B w.2.1 + β⁻¹ • w.2.2)) := by
    simp only [inner_add_right, inner_add_left, inner_sub_right, inner_smul_right, inner_smul_left,
      inner_neg_right, inner_neg_left, conj_trivial]
    have hBB : inner ℝ (Matrix.toEuclideanLin B w.2.1) (Matrix.toEuclideanLin B w.2.1) =
        inner ℝ w.2.1 (Matrix.toEuclideanLin (Bᵀ * B) w.2.1) := by
      rw [toEuclideanLin_mul_apply_local,
        inner_toEuclideanLin_transpose_local]
    have hB : inner ℝ w.2.1 (Matrix.toEuclideanLin Bᵀ w.2.2) =
        inner ℝ w.2.2 (Matrix.toEuclideanLin B w.2.1) := by
      rw [inner_toEuclideanLin_transpose_local,
        real_inner_comm]
    rw [hBB, hB, real_inner_comm (Matrix.toEuclideanLin B w.2.1) w.2.2]
    field_simp [hβ]
    ring
  linarith

private lemma injective_linearMap_coercive {n d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (hT : Function.Injective T) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin d), c * ‖v‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    simp
  · have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
    have hne_sphere : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
      ⟨EuclideanSpace.single (Classical.arbitrary _) 1, by simp⟩
    have hcomp_sphere : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      isCompact_sphere 0 1
    have hcont : Continuous fun v : EuclideanSpace ℝ (Fin d) ↦ ‖T v‖ ^ 2 :=
      (T.continuous_of_finiteDimensional.norm).pow 2
    obtain ⟨v0, hv0_mem, hv0_min⟩ := hcomp_sphere.exists_isMinOn hne_sphere hcont.continuousOn
    have hv0_ne : v0 ≠ 0 := by
      intro h0
      simp [h0] at hv0_mem
    have hc_pos : 0 < ‖T v0‖ ^ 2 := by
      have : T v0 ≠ 0 := fun h0 ↦ hv0_ne (hT (by simpa using h0))
      exact sq_pos_of_pos (norm_pos_iff.mpr this)
    refine ⟨‖T v0‖ ^ 2, hc_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv
      simp
    · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hnorm_ne : ‖v‖ ≠ 0 := ne_of_gt hnorm_pos
      have hu_mem : (‖v‖⁻¹ • v) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hnorm_ne]
      have hmin : ‖T v0‖ ^ 2 ≤ ‖T (‖v‖⁻¹ • v)‖ ^ 2 := hv0_min hu_mem
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        mul_pow, inv_pow] at hmin
      have := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖v‖)
      rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero 2 hnorm_ne), one_mul] at this
      exact this

/-- Coercivity of the metric operator `H` (`Lemma 5`). -/
theorem opH_coercive {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    (hA_inj : ∀ i : Fin p, Function.Injective (Matrix.toEuclideanLin (A i)))
    (hB_inj : Function.Injective (Matrix.toEuclideanLin B))
    {r : Fin p → ℝ} {μ γ β α τ : ℝ}
    (hμ0 : 0 < μ)
    (hγ : ((p : ℝ) - 1) / (1 + μ) < γ)
    (hβ : 0 < β)
    (hr : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hα : α < 1) (hat : 0 < α + τ) :
    ∃ cH : ℝ, 0 < cH ∧ ∀ w : VarW p n d m,
      cH * normSqW w ≤ innerW w (opH A B r μ β α τ w) := by
  have h1mu_pos : 0 < 1 + μ := by linarith
  have hgap_pos : 0 < β * (γ * (1 + μ) - ((p : ℝ) - 1)) := by
    have : (p : ℝ) - 1 < γ * (1 + μ) := (div_lt_iff₀ h1mu_pos).mp hγ
    exact mul_pos hβ (by linarith)
  have hB_coerc := injective_linearMap_coercive (Matrix.toEuclideanLin B) hB_inj
  obtain ⟨cB, hcB_pos, hcB⟩ := hB_coerc
  choose cA hcA_pos hcA using
    fun i ↦ injective_linearMap_coercive (Matrix.toEuclideanLin (A i)) (hA_inj i)
  let cX : ℝ := by
    by_cases hp0 : p = 0
    · exact 1
    · have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hp0)
      exact β * (γ * (1 + μ) - ((p : ℝ) - 1)) * (Finset.univ.inf' Finset.univ_nonempty cA)
  have hcX_pos : 0 < cX := by
    dsimp [cX]
    split_ifs with hp0
    · exact zero_lt_one
    · have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hp0)
      have hmin : 0 < Finset.univ.inf' Finset.univ_nonempty cA :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hcA_pos i
      exact mul_pos hgap_pos hmin
  let c2_u : ℝ := (1 - α) * β / 2
  have hc2_u_pos : 0 < c2_u := by
    have : 0 < 1 - α := sub_pos.mpr hα
    positivity
  let c2_v : ℝ := min (1 / (2 * (α + τ) * β))
    ((1 - α) * β / (4 * (α ^ 2 * β ^ 2 + 1)))
  have hc2_v_pos : 0 < c2_v := by
    have : 0 < 1 - α := sub_pos.mpr hα
    exact lt_min (by positivity) (by positivity)
  let cH : ℝ := min (min cX (c2_u * cB)) c2_v
  have hcH_pos : 0 < cH := lt_min (lt_min hcX_pos (mul_pos hc2_u_pos hcB_pos)) hc2_v_pos
  refine ⟨cH, hcH_pos, fun w ↦ ?_⟩
  have hnorm_w : normSqW w = (∑ i : Fin p, ‖w.1 i‖ ^ 2) + ‖w.2.1‖ ^ 2 + ‖w.2.2‖ ^ 2 :=
    normSqW_eq_sum w
  have hQ1_bound : cX * (∑ i : Fin p, ‖w.1 i‖ ^ 2) ≤
      ∑ i : Fin p, inner ℝ (w.1 i) ((opH A B r μ β α τ w).1 i) := by
    by_cases hp0 : p = 0
    · subst hp0
      simp
    · have : Nonempty (Fin p) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hp0)
      have hγ_pos : 0 < γ := by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hp0)
        have h0 : 0 ≤ ((p : ℝ) - 1) / (1 + μ) := div_nonneg (by linarith) (le_of_lt h1mu_pos)
        linarith
      have hr_gram : ∀ i : Fin p,
          γ * β * ‖Matrix.toEuclideanLin (A i) (w.1 i)‖ ^ 2 ≤ r i * ‖w.1 i‖ ^ 2 := by
        intro i
        have hgram : ‖Matrix.toEuclideanLin (A i) (w.1 i)‖ ^ 2 =
            inner ℝ (w.1 i) (Matrix.toEuclideanLin ((A i)ᵀ * A i) (w.1 i)) := by
          rw [toEuclideanLin_mul_apply_local,
            inner_toEuclideanLin_transpose_local,
            real_inner_self_eq_norm_sq]
        have hop : inner ℝ (w.1 i) (Matrix.toEuclideanLin ((A i)ᵀ * A i) (w.1 i)) ≤
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ * ‖w.1 i‖ ^ 2 := by
          have hcs := real_inner_le_norm (w.1 i) (Matrix.toEuclideanLin ((A i)ᵀ * A i) (w.1 i))
          have hclm : ‖Matrix.toEuclideanLin ((A i)ᵀ * A i) (w.1 i)‖ ≤
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ * ‖w.1 i‖ := by
            rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
            exact (Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)).le_opNorm (w.1 i)
          nlinarith [norm_nonneg (w.1 i)]
        have hri := mul_le_mul_of_nonneg_right (hr i) (sq_nonneg ‖w.1 i‖)
        have hgb : 0 < γ * β := mul_pos hγ_pos hβ
        nlinarith [hgram, hop, hri, hgb]
      let u : Fin p → EuclideanSpace ℝ (Fin n) := fun i ↦ Matrix.toEuclideanLin (A i) (w.1 i)
      have hcross :
          (∑ i : Fin p, ∑ j : Fin p, if j = i then 0 else inner ℝ (u i) (u j)) =
          ‖∑ i : Fin p, u i‖ ^ 2 - ∑ i : Fin p, ‖u i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        have hsplit_i : ∀ i : Fin p,
            inner ℝ (u i) (∑ j : Fin p, u j) =
              ‖u i‖ ^ 2 + ∑ j : Fin p, if j = i then 0 else inner ℝ (u i) (u j) := by
          intro i
          rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            real_inner_self_eq_norm_sq]
          congr 1
          rw [← Finset.sum_subset (Finset.subset_univ _) (fun j _ hj ↦ by
            have hji : j = i := by
              by_contra hne
              exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
            simp [hji])]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [hji]
        simp_rw [hsplit_i, Finset.sum_add_distrib]
        ring
      have hsum_u_sq : ‖∑ i : Fin p, u i‖ ^ 2 ≤ (p : ℝ) * ∑ i : Fin p, ‖u i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        calc
          inner ℝ (∑ i : Fin p, u i) (∑ j : Fin p, u j)
            = ∑ i : Fin p, ∑ j : Fin p, inner ℝ (u i) (u j) := by
                simp_rw [sum_inner, inner_sum]
          _ ≤ ∑ i : Fin p, ∑ j : Fin p, (1 / 2 : ℝ) * (‖u i‖ ^ 2 + ‖u j‖ ^ 2) := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                have hcs := real_inner_le_norm (u i) (u j)
                nlinarith [sq_nonneg (‖u i‖ - ‖u j‖)]
          _ = (p : ℝ) * ∑ i : Fin p, ‖u i‖ ^ 2 := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
      have hQ1_ge_u : β * (γ * (1 + μ) - ((p : ℝ) - 1)) * (∑ i : Fin p, ‖u i‖ ^ 2) ≤
          ∑ i : Fin p, inner ℝ (w.1 i) ((opH A B r μ β α τ w).1 i) := by
        simp only [opH_apply_fst, opQ_apply_fst, inner_sub_right, inner_smul_right,
          real_inner_self_eq_norm_sq, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hdiag_le : β * (γ * (1 + μ)) * (∑ i : Fin p, ‖u i‖ ^ 2) ≤
            ∑ i : Fin p, (1 + μ) * r i * ‖w.1 i‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hri := hr_gram i
          nlinarith
        have hoff_eq :
            (∑ i : Fin p, inner ℝ (w.1 i)
              (∑ j : Fin p, if j = i then 0 else Matrix.toEuclideanLin ((A i)ᵀ * A j) (w.1 j))) =
            ∑ i : Fin p, ∑ j : Fin p, if j = i then 0 else inner ℝ (u i) (u j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · simp
          · dsimp [u]
            rw [toEuclideanLin_mul_apply_local,
              inner_toEuclideanLin_transpose_local]
        have h0_norm : 0 ≤ ‖∑ i : Fin p, u i‖ ^ 2 := sq_nonneg _
        rw [hoff_eq, hcross]
        nlinarith
      have hcX_eq : cX = β * (γ * (1 + μ) - ((p : ℝ) - 1)) *
          (Finset.univ.inf' Finset.univ_nonempty cA) := by
        simp [cX, hp0]
      rw [hcX_eq, mul_assoc, Finset.mul_sum]
      refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (le_of_lt hgap_pos)) hQ1_ge_u
      have hci : Finset.univ.inf' Finset.univ_nonempty cA ≤ cA i :=
        Finset.inf'_le cA (Finset.mem_univ i)
      exact le_trans (mul_le_mul_of_nonneg_right hci (sq_nonneg _)) (hcA i (w.1 i))
  have hH2_bound : c2_u * cB * ‖w.2.1‖ ^ 2 + c2_v * ‖w.2.2‖ ^ 2 ≤
      inner ℝ w.2.1 (opH A B r μ β α τ w).2.1 + inner ℝ w.2.2 (opH A B r μ β α τ w).2.2 := by
    let u2 : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin B w.2.1
    let v2 : EuclideanSpace ℝ (Fin n) := w.2.2
    have hH2_id :
        inner ℝ w.2.1 (opH A B r μ β α τ w).2.1 + inner ℝ w.2.2 (opH A B r μ β α τ w).2.2 =
        (1 - α) * β * ‖u2‖ ^ 2 + (1 / ((α + τ) * β)) * ‖v2 - (α * β) • u2‖ ^ 2 := by
      simp only [opH_apply_snd_fst, opH_apply_snd_snd, inner_sub_right, inner_add_right,
        inner_smul_right]
      have hBB : inner ℝ w.2.1 (Matrix.toEuclideanLin (Bᵀ * B) w.2.1) = ‖u2‖ ^ 2 := by
        dsimp [u2]
        rw [toEuclideanLin_mul_apply_local,
          inner_toEuclideanLin_transpose_local,
          real_inner_self_eq_norm_sq]
      have hB1 : inner ℝ w.2.1 (Matrix.toEuclideanLin Bᵀ w.2.2) = inner ℝ u2 v2 := by
        dsimp [u2, v2]
        rw [inner_toEuclideanLin_transpose_local]
      have hB2 : inner ℝ w.2.2 (Matrix.toEuclideanLin B w.2.1) = inner ℝ u2 v2 := by
        dsimp [u2, v2]
        rw [real_inner_comm]
      have hv_norm : inner ℝ v2 v2 = ‖v2‖ ^ 2 := real_inner_self_eq_norm_sq v2
      have hdiff_sq : ‖v2 - (α * β) • u2‖ ^ 2 =
          ‖v2‖ ^ 2 - 2 * (α * β) * inner ℝ u2 v2 + (α * β) ^ 2 * ‖u2‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, conj_trivial,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v2 u2]
        ring
      rw [hBB, hB1, hB2, hv_norm, hdiff_sq]
      have hat_ne : α + τ ≠ 0 := ne_of_gt hat
      have hβ_ne : β ≠ 0 := ne_of_gt hβ
      field_simp [hat_ne, hβ_ne]
      ring
    have hv2_tri : ‖v2‖ ^ 2 ≤ 2 * ‖v2 - (α * β) • u2‖ ^ 2 + 2 * (α ^ 2 * β ^ 2) * ‖u2‖ ^ 2 := by
      have h1 : ‖v2‖ ≤ ‖v2 - (α * β) • u2‖ + ‖(α * β) • u2‖ := by
        simpa using norm_add_le (v2 - (α * β) • u2) ((α * β) • u2)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have hsq : ‖v2‖ ^ 2 ≤ (‖v2 - (α * β) • u2‖ + |α * β| * ‖u2‖) ^ 2 := by
        nlinarith [norm_nonneg v2, norm_nonneg (v2 -
          (α * β) • u2), abs_nonneg (α * β), norm_nonneg u2]
      have habs_sq : |α * β| ^ 2 = α ^ 2 * β ^ 2 := by
        rw [sq_abs]
        ring
      nlinarith [sq_nonneg (‖v2 - (α * β) • u2‖ - |α * β| * ‖u2‖)]
    have hc2v_1 : c2_v ≤ 1 / (2 * (α + τ) * β) := min_le_left _ _
    have hc2v_2 : c2_v ≤ (1 - α) * β / (4 * (α ^ 2 * β ^ 2 + 1)) := min_le_right _ _
    have hc2v_nonneg : 0 ≤ c2_v := le_of_lt hc2_v_pos
    have h_v_part : c2_v * ‖v2‖ ^ 2 ≤
        (1 / ((α + τ) * β)) * ‖v2 - (α * β) • u2‖ ^ 2 + ((1 - α) * β / 2) * ‖u2‖ ^ 2 := by
      have hterm1 : 2 * c2_v ≤ 1 / ((α + τ) * β) := by
        have hpos : 0 < (α + τ) * β := mul_pos hat hβ
        rw [le_div_iff₀ hpos]
        have := (le_div_iff₀ (by positivity : 0 < 2 * (α + τ) * β)).mp hc2v_1
        linarith
      have hterm2 : 2 * c2_v * (α ^ 2 * β ^ 2) ≤ (1 - α) * β / 2 := by
        have hpos : 0 < 4 * (α ^ 2 * β ^ 2 + 1) := by positivity
        have hmul := (le_div_iff₀ hpos).mp hc2v_2
        have h1a : 0 < 1 - α := sub_pos.mpr hα
        nlinarith [sq_nonneg α, sq_nonneg β]
      have hstep1 : c2_v * ‖v2‖ ^ 2 ≤
          (2 * c2_v) * ‖v2 - (α * β) • u2‖ ^ 2 + (2 * c2_v * (α ^ 2 * β ^ 2)) * ‖u2‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hv2_tri hc2v_nonneg
        linarith only [hmul]
      have hstep2 : (2 * c2_v) * ‖v2 - (α * β) • u2‖ ^ 2 ≤
          (1 / ((α + τ) * β)) * ‖v2 - (α * β) • u2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hterm1 (sq_nonneg _)
      have hstep3 : (2 * c2_v * (α ^ 2 * β ^ 2)) * ‖u2‖ ^ 2 ≤ ((1 - α) * β / 2) * ‖u2‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hterm2 (sq_nonneg _)
      linarith only [hstep1, hstep2, hstep3]
    have hu2_coerc : c2_u * cB * ‖w.2.1‖ ^ 2 ≤ c2_u * ‖u2‖ ^ 2 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hcB w.2.1) (le_of_lt hc2_u_pos)
    have hu2_split : c2_u * ‖u2‖ ^ 2 + ((1 - α) * β / 2) * ‖u2‖ ^ 2 = (1 - α) * β * ‖u2‖ ^ 2 := by
      dsimp [c2_u]
      ring
    rw [hH2_id]
    dsimp [v2] at h_v_part ⊢
    linarith only [hu2_coerc, hu2_split, h_v_part]
  simp only [innerW_def]
  have hcH1 : cH ≤ cX := le_trans (min_le_left _ _) (min_le_left _ _)
  have hcH2 : cH ≤ c2_u * cB := le_trans (min_le_left _ _) (min_le_right _ _)
  have hcH3 : cH ≤ c2_v := min_le_right _ _
  have h1 : cH * (∑ i : Fin p, ‖w.1 i‖ ^ 2) ≤ cX * (∑ i : Fin p, ‖w.1 i‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hcH1 (Finset.sum_nonneg fun i _ ↦ sq_nonneg ‖w.1 i‖)
  have h2 : cH * ‖w.2.1‖ ^ 2 ≤ c2_u * cB * ‖w.2.1‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcH2 (sq_nonneg ‖w.2.1‖)
  have h3 : cH * ‖w.2.2‖ ^ 2 ≤ c2_v * ‖w.2.2‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcH3 (sq_nonneg ‖w.2.2‖)
  rw [hnorm_w]
  linarith only [h1, h2, h3, hQ1_bound, hH2_bound]

/-- Symmetric positive definiteness of `H` (`Lemma 5`). -/
theorem opH_posDef {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    (hA_inj : ∀ i : Fin p, Function.Injective (Matrix.toEuclideanLin (A i)))
    (hB_inj : Function.Injective (Matrix.toEuclideanLin B))
    {r : Fin p → ℝ} {μ γ β α τ : ℝ}
    (hμ0 : 0 < μ)
    (hγ : ((p : ℝ) - 1) / (1 + μ) < γ)
    (hβ : 0 < β)
    (hr : ∀ i : Fin p, γ * β * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((A i)ᵀ * A i)‖ ≤ r i)
    (hα : α < 1) (hat : 0 < α + τ) :
    (∀ u v, innerW u (opH A B r μ β α τ v) = innerW (opH A B r μ β α τ u) v) ∧
      (∀ w : VarW p n d m, w ≠ 0 → 0 < innerW w (opH A B r μ β α τ w)) := by
  refine ⟨opH_isSymmetric A B r μ β α τ, fun w hw ↦ ?_⟩
  obtain ⟨cH, hcH_pos, hcH⟩ := opH_coercive hA_inj hB_inj hμ0 hγ hβ hr hα hat
  have hnorm_pos : 0 < normSqW w :=
    lt_of_le_of_ne (normSqW_nonneg w) (Ne.symm (mt (normSqW_eq_zero_iff w).mp hw))
  exact lt_of_lt_of_le (mul_pos hcH_pos hnorm_pos) (hcH w)

/-- Fundamental variational descent inequality for `ADMM-LQP` (`Theorem 1`). -/
theorem basic_descent_ineq {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ : ℝ} (hμ : 0 < μ)
    {β α τ : ℝ} (hβ : β ≠ 0) (hat : α + τ ≠ 0)
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ)
    (k : ℕ) {w : VarW p n d m} (hw : w ∈ feasibleSet m Y) :
    (1 / 2 : ℝ) *
        (innerW (w - iter.w (k + 1)) (opH A B r μ β α τ (w - iter.w (k + 1))) -
          innerW (w - iter.w k) (opH A B r μ β α τ (w - iter.w k))) +
      (1 / 2 : ℝ) *
        innerW (iter.w k - wTilde A B b β iter.w k)
          (opG A B r μ β α τ (iter.w k - wTilde A B b β iter.w k)) ≤
      thetaObj f g w - thetaObj f g (wTilde A B b β iter.w k) +
        innerW (w - wTilde A B b β iter.w k) (viOp A B b w) := by
  let wk := iter.w k
  let wk1 := iter.w (k + 1)
  let wt := wTilde A B b β iter.w k
  have hpred := prediction_step_vi hr hμ hβ iter k hw
  have hskew := viOp_skew A B b w wt
  have hskew_eq :
      innerW (w - wt) (viOp A B b w) = innerW (w - wt) (viOp A B b wt) := by
    have : innerW (w - wt) (viOp A B b w - viOp A B b wt) =
        innerW (w - wt) (viOp A B b w) - innerW (w - wt) (viOp A B b wt) :=
      innerW_sub_right _ _ _
    linarith
  have hcorr : wk - wk1 = opM B β α τ (wk - wt) := by
    have hc := correction_step_eq iter k
    dsimp [wk, wk1, wt]
    rw [hc]
    abel
  have hQH :
      innerW (w - wt) (opQ A B r μ β α (wk - wt)) =
        innerW (w - wt) (opH A B r μ β α τ (wk - wk1)) := by
    rw [hcorr, opH_comp_opM A B r hβ hat (wk - wt)]
  have h3pt :
      innerW (w - wt) (opH A B r μ β α τ (wk - wk1)) =
        (1 / 2 : ℝ) *
          (innerW (w - wk1) (opH A B r μ β α τ (w - wk1)) -
            innerW (w - wk) (opH A B r μ β α τ (w - wk))) +
        (1 / 2 : ℝ) *
          (innerW (wk - wt) (opH A B r μ β α τ (wk - wt)) -
            innerW (wk1 - wt) (opH A B r μ β α τ (wk1 - wt))) := by
    let H := opH A B r μ β α τ
    have hsym := opH_isSymmetric A B r μ β α τ
    have hid1 :
        innerW (w - wk1) (H (w - wk1)) - innerW (w - wk) (H (w - wk)) =
          2 * innerW (w - wk) (H (wk - wk1)) + innerW (wk - wk1) (H (wk - wk1)) := by
      have hsplit : w - wk1 = (w - wk) + (wk - wk1) := by abel
      rw [hsplit, innerW_add_left, map_add, innerW_add_right, innerW_add_right,
        hsym (wk - wk1) (w - wk), innerW_comm (H (wk - wk1)) (w - wk)]
      ring
    have hid2 :
        innerW (wk - wt) (H (wk - wt)) - innerW (wk1 - wt) (H (wk1 - wt)) =
          2 * innerW (wk - wt) (H (wk - wk1)) - innerW (wk - wk1) (H (wk - wk1)) := by
      have hsplit : wk1 - wt = (wk - wt) - (wk - wk1) := by abel
      have hexp :
          innerW (wk1 - wt) (H (wk1 - wt)) =
            innerW (wk - wt) (H (wk - wt)) - 2 * innerW (wk - wt) (H (wk - wk1)) +
              innerW (wk - wk1) (H (wk - wk1)) := by
        rw [hsplit, innerW_sub_left, map_sub, innerW_sub_right, innerW_sub_right,
          hsym (wk - wk1) (wk - wt), innerW_comm (H (wk - wk1)) (wk - wt)]
        ring
      linarith
    have hid3 :
        innerW (w - wk) (H (wk - wk1)) + innerW (wk - wt) (H (wk - wk1)) =
          innerW (w - wt) (H (wk - wk1)) := by
      rw [← innerW_add_left]
      congr 1
      abel
    linarith
  have hG_part :
      (1 / 2 : ℝ) *
        (innerW (wk - wt) (opH A B r μ β α τ (wk - wt)) -
          innerW (wk1 - wt) (opH A B r μ β α τ (wk1 - wt))) -
        innerW (wk - wt) (opN r μ (wk - wt)) =
      (1 / 2 : ℝ) *
        innerW (wk - wt) (opG A B r μ β α τ (wk - wt)) := by
    let H := opH A B r μ β α τ
    have hsym := opH_isSymmetric A B r μ β α τ
    have hsplit : wk1 - wt = (wk - wt) - (wk - wk1) := by abel
    have hdiff :
        innerW (wk - wt) (H (wk - wt)) - innerW (wk1 - wt) (H (wk1 - wt)) =
          2 * innerW (wk - wt) (H (wk - wk1)) - innerW (wk - wk1) (H (wk - wk1)) := by
      have hexp :
          innerW (wk1 - wt) (H (wk1 - wt)) =
            innerW (wk - wt) (H (wk - wt)) - 2 * innerW (wk - wt) (H (wk - wk1)) +
              innerW (wk - wk1) (H (wk - wk1)) := by
        rw [hsplit, innerW_sub_left, map_sub, innerW_sub_right, innerW_sub_right,
          hsym (wk - wk1) (wk - wt), innerW_comm (H (wk - wk1)) (wk - wt)]
        ring
      linarith
    have hQ_eq : innerW (wk - wt) (H (wk - wk1)) =
        innerW (wk - wt) (opQ A B r μ β α (wk - wt)) := by
      rw [hcorr, opH_comp_opM A B r hβ hat (wk - wt)]
    have hG := inner_opG_eq A B r (μ := μ) hβ hat (wk - wt)
    rw [← hcorr] at hG
    linarith
  have hflip : opQ A B r μ β α (wt - wk) = -opQ A B r μ β α (wk - wt) := by
    rw [show wt - wk = -(wk - wt) by abel, map_neg]
  have hinner_flip :
      innerW (w - wt) (opQ A B r μ β α (wt - wk)) =
        -innerW (w - wt) (opQ A B r μ β α (wk - wt)) := by
    rw [hflip, innerW_neg_right]
  rw [innerW_add_right] at hpred
  dsimp [wk, wk1, wt] at hpred hskew_eq hQH h3pt hG_part hinner_flip ⊢
  linarith

/-- Contraction inequality
`\|\mathbf{w}^{k+1} - \mathbf{w}^*\|_H^2 \le \|\mathbf{w}^k - \mathbf{w}^*\|_H^2 -
  \|\mathbf{w}^k - \tilde{\mathbf{w}}^k\|_G^2`
(`Theorem 2`). -/
theorem contraction_ineq {p n d : ℕ} {m : Fin p → ℕ}
    {A : ∀ i : Fin p, Matrix (Fin n) (Fin (m i)) ℝ}
    {B : Matrix (Fin n) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin n)}
    {f : ∀ i : Fin p, EuclideanSpace ℝ (Fin (m i)) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {r : Fin p → ℝ} (hr : ∀ i : Fin p, 0 < r i)
    {μ : ℝ} (hμ : 0 < μ)
    {β α τ : ℝ} (hβ : β ≠ 0) (hat : α + τ ≠ 0)
    (iter : AdmmLqpIterates A B b f g Y r μ β α τ)
    (k : ℕ) {wStar : VarW p n d m} (hwStar : IsVISol A B b f g Y wStar) :
    innerW (iter.w (k + 1) - wStar) (opH A B r μ β α τ (iter.w (k + 1) - wStar)) ≤
      innerW (iter.w k - wStar) (opH A B r μ β α τ (iter.w k - wStar)) -
        innerW (iter.w k - wTilde A B b β iter.w k)
          (opG A B r μ β α τ (iter.w k - wTilde A B b β iter.w k)) := by
  have hdesc := basic_descent_ineq hr hμ hβ hat iter k hwStar.1
  let wt := wTilde A B b β iter.w k
  have hwt_mem : wt ∈ feasibleSet m Y :=
    ⟨fun i ↦ posOrthant_subset_nonnegOrthant _ (iter.x_succ_pos k i), iter.y_succ_mem k⟩
  have hvi := (isVISol_iff.mp hwStar).2 wt hwt_mem
  have hvi_neg :
      innerW (wt - wStar) (viOp A B b wStar) = -innerW (wStar - wt) (viOp A B b wStar) := by
    rw [show wt - wStar = -(wStar - wt) by abel, innerW_neg_left]
  rw [hvi_neg] at hvi
  have hnorm1 :
      innerW (wStar - iter.w (k + 1)) (opH A B r μ β α τ (wStar - iter.w (k + 1))) =
        innerW (iter.w (k + 1) - wStar) (opH A B r μ β α τ (iter.w (k + 1) - wStar)) := by
    rw [show wStar - iter.w (k + 1) = -(iter.w (k + 1) - wStar) by abel,
      innerW_neg_left, map_neg, innerW_neg_right, neg_neg]
  have hnorm2 :
      innerW (wStar - iter.w k) (opH A B r μ β α τ (wStar - iter.w k)) =
        innerW (iter.w k - wStar) (opH A B r μ β α τ (iter.w k - wStar)) := by
    rw [show wStar - iter.w k = -(iter.w k - wStar) by abel,
      innerW_neg_left, map_neg, innerW_neg_right, neg_neg]
  dsimp [wt] at hvi hdesc ⊢
  linarith

end

end Papers.arxiv_2103_16752
