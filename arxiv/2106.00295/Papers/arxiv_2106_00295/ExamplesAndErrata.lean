module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoran Zhu, "On the Polyhedrality of the
   Chvatal-Gomory Closure", arXiv:2106.00295v1, https://arxiv.org/abs/2106.00295. Original paper
   copyright (c) 2021 Haoran Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Papers.arxiv_2106_00295.Prelim

import Mathlib.NumberTheory.Real.Irrational

/-!
# Hyperbola Examples, Irrational Subspaces, and Counterexamples

Concrete planar and three-dimensional convex sets illustrating the boundary of polyhedrality for
Chvátal–Gomory closures in Lean with standard axioms for `arXiv:2106.00295v1`, together with
counterexample witnesses on genuine Euclidean carriers for omitted boundary hypotheses.

## Main declarations

- `hyperbolaSet1`, `isClosed_hyperbolaSet1`, `convex_hyperbolaSet1`, `recessionCone_hyperbolaSet1`,
  `isRationalPolyhedralCone_recessionCone_hyperbolaSet1`,
  `not_isMotzkinDecomposable_hyperbolaSet1`, `integerHullEuc_hyperbolaSet1`,
  `eps_four_div_mem_cgClosure_hyperbolaSet1`, `half_eight_mem_cgClosure_hyperbolaSet1`,
  `not_isConvexPolyhedron_cgClosure_hyperbolaSet1`, `not_isCGFinitelyGenerated_hyperbolaSet1`.
- `hyperbolaSet2`, `isClosed_hyperbolaSet2`, `convex_hyperbolaSet2`,
  `not_isMotzkinDecomposable_hyperbolaSet2`, `integerHullEuc_hyperbolaSet2`,
  `cgClosure_hyperbolaSet2_eq`, `isCGFinitelyGenerated_hyperbolaSet2`.
- `irrationalLine`, `irrationalLine_inter_intPointsEuc`, `integerHullEuc_irrationalLine`,
  `rawCGClosure_irrationalLine`, `cgClosure_irrationalLine`,
  `isConvexPolyhedron_irrationalLine`, `isConvexPolyhedron_cgClosure_irrationalLine`,
  `not_isRationalPolyhedron_irrationalLine`, `irrationalSlab`,
  `isMotzkinDecomposable_irrationalSlab`, `rawCGClosure_irrationalSlab`,
  `cgClosure_irrationalSlab`, `not_isRationalPolyhedron_cgClosure_irrationalSlab`.
- `K_half`, `w_const`, `w_const_mem_cgCutSet`,
  `not_exists_subseq_conicallyConverges_valid_w_const`.
- `motzkinEmptyCG`, `isMotzkinDecomposable_motzkinEmptyCG`, `cgClosure_motzkinEmptyCG_eq_empty`,
  `isCGFinitelyGenerated_motzkinEmptyCG`, `recessionCone_motzkinEmptyCG_ne`,
  `not_isRationalPolyhedralCone_recessionCone_motzkinEmptyCG`.

## Source correspondence

Corresponds to `CGclosure_arxiv.tex` (`arXiv:2106.00295v1`),
Section 4 Examples 1–2 (lines 615–630) and Example 3 (lines 927–929).

## Formalization Notes

Provides counterexample witnesses on genuine Euclidean carriers for four boundary points noted in
`README.md#formalization-notes` for `arXiv:2106.00295v1`:
1. On `irrationalLine` and `irrationalSlab`, the un-intersected formula `rawCGClosure K` equals
   `Set.univ`, whereas `cgClosure K = K ∩ rawCGClosure K` equals `K` and is not a rational
   polyhedron.
2. On `K_half = {1/2} ⊆ ℝ¹`, the constant CG cut sequence `w_const` has no subsequence conically
   converging to a valid inequality of `K_half` without assuming infinitely many distinct cuts.
3. On `motzkinEmptyCG ⊆ ℝ³`, `cgClosure motzkinEmptyCG = ∅` is finitely generated while
   `Set.recessionCone ℝ (cgClosure motzkinEmptyCG) ≠ Set.recessionCone ℝ motzkinEmptyCG` and
   `Set.recessionCone ℝ motzkinEmptyCG` is not a rational polyhedral cone, showing the implicit
   nonemptiness hypothesis `cgClosure K ≠ ∅` needed in Lemma 14 and Theorem 2 `(1)/(2) → (3)`.
4. In Example 1 (line 621), `WithLp.toLp 2 ![1/2, 8] ∈ cgClosure hyperbolaSet1`, so `x_0 ≥ 1` is
   not valid on `cgClosure hyperbolaSet1`, while `not_isCGFinitelyGenerated_hyperbolaSet1` confirms
   Example 1's conclusion directly via the family `(ε, 4/ε) ∈ cgClosure hyperbolaSet1`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2106_00295

/-! ### Internal Euclidean coordinate and trapezoid helpers -/

private lemma inner_intVec_fin2 (c : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪intVec c, x⟫_ℝ = (c 0 : ℝ) * x.ofLp 0 + (c 1 : ℝ) * x.ofLp 1 := by
  rw [inner_intVec_left, Fin.sum_univ_two]

private lemma inner_intVec_fin3 (c : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    ⟪intVec c, x⟫_ℝ =
      (c 0 : ℝ) * x.ofLp 0 + (c 1 : ℝ) * x.ofLp 1 + (c 2 : ℝ) * x.ofLp 2 := by
  rw [inner_intVec_left, Fin.sum_univ_three]

private lemma int_eq_zero_of_mul_sqrt_two_eq {z₀ z₁ : ℤ}
    (h : (z₀ : ℝ) * Real.sqrt 2 = (z₁ : ℝ)) : z₀ = 0 ∧ z₁ = 0 := by
  have hz₀ : z₀ = 0 := by
    by_contra hne
    have hsqrt : Real.sqrt 2 = (z₁ : ℝ) / (z₀ : ℝ) := by
      rw [eq_div_iff (Int.cast_ne_zero.mpr hne), mul_comm]; exact h
    exact irrational_sqrt_two.ne_rational z₁ z₀ hsqrt
  subst hz₀; simp only [Int.cast_zero, zero_mul] at h
  exact ⟨rfl, Int.cast_eq_zero.mp h.symm⟩

private lemma mem_cgHalfspace_of_add_one_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {c : Fin n → ℤ} {x y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ K)
    (h : ⟪intVec c, x⟫_ℝ + 1 ≤ ⟪intVec c, y⟫_ℝ) : x ∈ cgHalfspace K c := by
  rw [cgHalfspace_def, Set.mem_ofPred_eq]
  have hsup := le_supportFun (c := intVec c) hy
  cases hs : supportFun K (intVec c) with
  | bot => rw [hs] at hsup; exact absurd hsup (EReal.bot_lt_coe _).not_ge
  | coe r =>
    rw [hs, EReal.coe_le_coe_iff] at hsup
    rw [erealFloor_coe, EReal.coe_le_coe_iff]
    linarith [Int.sub_one_lt_floor r]
  | top => simp

private lemma mem_convexHull_octant_cut {S : Set (EuclideanSpace ℝ (Fin 2))} (k : ℕ) (hk : 2 ≤ k)
    (h_bot : intVec ![1, (k : ℤ)] ∈ S ∧ intVec ![(k : ℤ), 1] ∈ S)
    (h_ray : ∀ M : ℕ, k + 1 ≤ M → intVec ![1, (M : ℤ)] ∈ S ∧ intVec ![(M : ℤ), 1] ∈ S)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hsum : (k + 1 : ℝ) ≤ x.ofLp 0 + x.ofLp 1) (hx0 : 1 ≤ x.ofLp 0) (hx1 : 1 ≤ x.ofLp 1) :
    x ∈ convexHull ℝ S := by
  let s : ℝ := x.ofLp 0 + x.ofLp 1
  have hs2_pos : 0 < s - 2 := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    dsimp only [s]; linarith
  let M : ℕ := Nat.ceil s + k + 1
  have hM_ge : k + 1 ≤ M := by omega
  have hMk_pos : 0 < (M : ℝ) - (k : ℝ) := by
    have h1 : (0 : ℝ) ≤ (Nat.ceil s : ℝ) := Nat.cast_nonneg _
    dsimp only [M]; push_cast; linarith
  let θ : ℝ := (x.ofLp 0 - 1) / (s - 2)
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hs2_pos.le
  have hθ1 : 0 ≤ 1 - θ := by rw [sub_nonneg, div_le_one hs2_pos]; dsimp only [s]; linarith
  let lam : ℝ := (s - ((k : ℝ) + 1)) / ((M : ℝ) - (k : ℝ))
  have hlam0 : 0 ≤ lam := div_nonneg (by dsimp only [s]; linarith) hMk_pos.le
  have hlam1 : 0 ≤ 1 - lam := by
    rw [sub_nonneg, div_le_one hMk_pos]; dsimp only [M]; push_cast; linarith [Nat.le_ceil s]
  let b := (1 - θ) • intVec ![1, (k : ℤ)] + θ • intVec ![(k : ℤ), 1]
  let topPt := (1 - θ) • intVec ![1, (M : ℤ)] + θ • intVec ![(M : ℤ), 1]
  have hb_mem : b ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S) (subset_convexHull ℝ S h_bot.1) (subset_convexHull ℝ S h_bot.2)
      hθ1 hθ0 (by ring)
  have htop_mem : topPt ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S) (subset_convexHull ℝ S (h_ray M hM_ge).1)
      (subset_convexHull ℝ S (h_ray M hM_ge).2) hθ1 hθ0 (by ring)
  have hcomb : (1 - lam) • b + lam • topPt = x := by
    have hs2_ne : s - 2 ≠ 0 := hs2_pos.ne'
    have hMk_ne : (M : ℝ) - (k : ℝ) ≠ 0 := hMk_pos.ne'
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        b, topPt, intVec_ofLp, Matrix.cons_val_zero]
      dsimp only [θ, lam]; push_cast; field_simp [hs2_ne, hMk_ne]; dsimp only [s]; ring
    · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        b, topPt, intVec_ofLp, Matrix.cons_val_one, Matrix.cons_val_zero]
      dsimp only [θ, lam]; push_cast; field_simp [hs2_ne, hMk_ne]; dsimp only [s]; ring
  rw [← hcomb]
  exact (convex_convexHull ℝ S) hb_mem htop_mem hlam1 hlam0 (by ring)

private lemma isRationalPolyhedron_octant_cut (k : ℤ) :
    IsRationalPolyhedron
      {x : EuclideanSpace ℝ (Fin 2) |
        (k : ℝ) ≤ x.ofLp 0 + x.ofLp 1 ∧ 1 ≤ x.ofLp 0 ∧ 1 ≤ x.ofLp 1} := by
  rw [isRationalPolyhedron_iff_exists_int_halfspaces]
  refine ⟨3, ![![-1, -1], ![-1, 0], ![0, -1]], ![-k, -1, -1], ?_⟩
  ext x; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hsum, hx0, hx1⟩ i
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, inner_intVec_fin2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_neg, Int.cast_one,
        Int.cast_zero]; linarith)
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [Fin.isValue, inner_intVec_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_neg, Int.cast_one, Int.cast_zero] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 1. Unshifted planar hyperbola epigraph and non-polyhedral CG closure -/

/-- The planar hyperbola epigraph $K_1 = \{x \in \mathbb{R}^2_+ \mid 2 \le x_0 x_1\}$. -/
def hyperbolaSet1 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1 ∧ 2 ≤ x.ofLp 0 * x.ofLp 1}
/-- Definitional unfolding of `hyperbolaSet1`. -/
lemma hyperbolaSet1_def :
    hyperbolaSet1 = {x | 0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1 ∧ 2 ≤ x.ofLp 0 * x.ofLp 1} := rfl
/-- Coordinate membership characterization for `hyperbolaSet1`. -/
@[simp, grind =] lemma mem_hyperbolaSet1_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hyperbolaSet1 ↔ 0 ≤ x.ofLp 0 ∧ 0 ≤ x.ofLp 1 ∧ 2 ≤ x.ofLp 0 * x.ofLp 1 := Iff.rfl

/-- `hyperbolaSet1` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_hyperbolaSet1 : IsClosed hyperbolaSet1 := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  exact (isClosed_le continuous_const hc0).inter
    ((isClosed_le continuous_const hc1).inter (isClosed_le continuous_const (hc0.mul hc1)))

/-- `hyperbolaSet1` is convex. -/
theorem convex_hyperbolaSet1 : Convex ℝ hyperbolaSet1 := by
  rintro x ⟨hx0, hx1, hxmul⟩ y ⟨hy0, hy1, hymul⟩ a b ha hb hab
  simp only [mem_hyperbolaSet1_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by positivity, by positivity, ?_⟩
  have huv_nonneg : 0 ≤ x.ofLp 0 * y.ofLp 1 + x.ofLp 1 * y.ofLp 0 := by positivity
  have huv_prod : 4 ≤ (x.ofLp 0 * y.ofLp 1) * (x.ofLp 1 * y.ofLp 0) := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ (x.ofLp 0 * x.ofLp 1) * (y.ofLp 0 * y.ofLp 1) :=
        mul_le_mul hxmul hymul (by norm_num) (by linarith)
      _ = (x.ofLp 0 * y.ofLp 1) * (x.ofLp 1 * y.ofLp 0) := by ring
  have huv_sum : 4 ≤ x.ofLp 0 * y.ofLp 1 + x.ofLp 1 * y.ofLp 0 := by
    nlinarith [sq_nonneg (x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0)]
  have hid : (a * x.ofLp 0 + b * y.ofLp 0) * (a * x.ofLp 1 + b * y.ofLp 1) - 2 * (a + b) ^ 2 =
      a ^ 2 * (x.ofLp 0 * x.ofLp 1 - 2) + b ^ 2 * (y.ofLp 0 * y.ofLp 1 - 2) +
        a * b * (x.ofLp 0 * y.ofLp 1 + x.ofLp 1 * y.ofLp 0 - 4) := by ring
  have h1 : 0 ≤ a ^ 2 * (x.ofLp 0 * x.ofLp 1 - 2) := mul_nonneg (sq_nonneg a) (by linarith)
  have h2 : 0 ≤ b ^ 2 * (y.ofLp 0 * y.ofLp 1 - 2) := mul_nonneg (sq_nonneg b) (by linarith)
  have h3 : 0 ≤ a * b * (x.ofLp 0 * y.ofLp 1 + x.ofLp 1 * y.ofLp 0 - 4) :=
    mul_nonneg (mul_nonneg ha hb) (by linarith)
  rw [hab, one_pow, mul_one] at hid
  linarith

/-- The recession cone of `hyperbolaSet1` is the nonnegative quadrant $\mathbb{R}^2_+$. -/
theorem recessionCone_hyperbolaSet1 :
    (Set.recessionCone ℝ hyperbolaSet1 : Set (EuclideanSpace ℝ (Fin 2))) =
      {r | 0 ≤ r.ofLp 0 ∧ 0 ≤ r.ofLp 1} := by
  ext r; rw [SetLike.mem_coe, Set.mem_recessionCone]
  constructor
  · intro hr
    have hx₀ : WithLp.toLp 2 ![1, 2] ∈ hyperbolaSet1 := by simp [hyperbolaSet1]
    refine ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hm := (hr _ hx₀ (2 / -r.ofLp 0) (div_nonneg (by norm_num) (by linarith))).1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at hm
      have hval : 2 / -r.ofLp 0 * r.ofLp 0 = -2 := by field_simp [hlt.ne]
      linarith
    · by_contra hlt; push Not at hlt
      have hm := (hr _ hx₀ (3 / -r.ofLp 1) (div_nonneg (by norm_num) (by linarith))).2.1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero] at hm
      have hval : 3 / -r.ofLp 1 * r.ofLp 1 = -3 := by field_simp [hlt.ne]
      linarith
  · rintro ⟨hr0, hr1⟩ x ⟨hx0, hx1, hxmul⟩ t ht
    simp only [mem_hyperbolaSet1_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    have hxp : 0 ≤ x.ofLp 0 * r.ofLp 1 + r.ofLp 0 * x.ofLp 1 := by positivity
    have hrp : 0 ≤ t ^ 2 * (r.ofLp 0 * r.ofLp 1) := by positivity
    nlinarith

/-- The recession cone of `hyperbolaSet1` is a rational polyhedral cone. -/
theorem isRationalPolyhedralCone_recessionCone_hyperbolaSet1 :
    IsRationalPolyhedralCone (Set.recessionCone ℝ hyperbolaSet1) := by
  rw [isRationalPolyhedralCone_iff_exists_int_halfspaces]
  refine ⟨2, ![![-1, 0], ![0, -1]], ?_⟩
  rw [recessionCone_hyperbolaSet1]; ext r
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, inner_intVec_fin2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one, Int.cast_zero]
  constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩

/-- `hyperbolaSet1` is not Motzkin-decomposable. -/
theorem not_isMotzkinDecomposable_hyperbolaSet1 : ¬ IsMotzkinDecomposable hyperbolaSet1 := by
  rintro ⟨C, D, hCcomp, _, hDclosed, hEq⟩
  have hp₀ : WithLp.toLp 2 ![1, 2] ∈ C + (D : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hEq]; simp [hyperbolaSet1]
  obtain ⟨c₀, hc₀, _, _, _⟩ := Set.mem_add.mp hp₀
  have hCne : C.Nonempty := ⟨c₀, hc₀⟩
  have hD_eq : (D : Set (EuclideanSpace ℝ (Fin 2))) = {r | 0 ≤ r.ofLp 0 ∧ 0 ≤ r.ofLp 1} := by
    rw [← recessionCone_compact_add_closedCone hCcomp hCne hDclosed, ← hEq,
      recessionCone_hyperbolaSet1]
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) C :=
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).continuousOn
  obtain ⟨c_min, hc_min, hmin⟩ := hCcomp.exists_isMinOn hCne hcont
  have hc_in_K : c_min ∈ hyperbolaSet1 := by
    rw [hEq]; exact Set.mem_add.mpr ⟨c_min, hc_min, 0, D.zero_mem, add_zero c_min⟩
  let m : ℝ := c_min.ofLp 0
  have hm_pos : 0 < m := by
    rcases eq_or_lt_of_le hc_in_K.1 with hm0 | hm_pos
    · exfalso; have h2 := hc_in_K.2.2; rw [← hm0, zero_mul] at h2; norm_num at h2
    · exact hm_pos
  have hy_in : WithLp.toLp 2 ![m / 2, 4 / m] ∈ C + (D : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hEq, mem_hyperbolaSet1_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by positivity, by positivity, by field_simp [hm_pos.ne']; norm_num⟩
  obtain ⟨c, hc, d, hd, hcd⟩ := Set.mem_add.mp hy_in
  have hc_ge : m ≤ c.ofLp 0 := hmin hc
  have hd_ge : 0 ≤ d.ofLp 0 := (show d ∈ {r : EuclideanSpace ℝ (Fin 2) |
      0 ≤ r.ofLp 0 ∧ 0 ≤ r.ofLp 1} from hD_eq ▸ hd).1
  have hy0 : c.ofLp 0 + d.ofLp 0 = m / 2 := by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) hcd
  linarith

/-- The integer hull of `hyperbolaSet1` is
$\{x \in \mathbb{R}^2 \mid 3 \le x_0 + x_1,\ 1 \le x_0,\ 1 \le x_1\}$. -/
theorem integerHullEuc_hyperbolaSet1 :
    integerHullEuc hyperbolaSet1 =
      {x | 3 ≤ x.ofLp 0 + x.ofLp 1 ∧ 1 ≤ x.ofLp 0 ∧ 1 ≤ x.ofLp 1} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (isRationalPolyhedron_octant_cut 3).convex
    rintro _ ⟨hxK, z, rfl⟩
    simp only [mem_hyperbolaSet1_iff, intVec_ofLp] at hxK
    have hz0 : 0 ≤ z 0 := by exact_mod_cast hxK.1
    have hz1 : 0 ≤ z 1 := by exact_mod_cast hxK.2.1
    have hzmul : 2 ≤ z 0 * z 1 := by exact_mod_cast hxK.2.2
    have hz0_ge1 : 1 ≤ z 0 := by
      by_contra h; have h0 : z 0 = 0 := by omega
      rw [h0, zero_mul] at hzmul; omega
    have hz1_ge1 : 1 ≤ z 1 := by
      by_contra h; have h0 : z 1 = 0 := by omega
      rw [h0, mul_zero] at hzmul; omega
    have hzsum : 3 ≤ z 0 + z 1 := by
      by_contra h
      have h1 : z 0 = 1 := by omega
      have h2 : z 1 = 1 := by omega
      rw [h1, h2] at hzmul; omega
    simp only [Set.mem_ofPred_eq, intVec_ofLp]
    exact ⟨by exact_mod_cast hzsum, by exact_mod_cast hz0_ge1, by exact_mod_cast hz1_ge1⟩
  · intro x ⟨hsum, hx0, hx1⟩
    refine mem_convexHull_octant_cut 2 (le_refl 2) ⟨?_, ?_⟩ (fun M hM ↦ ⟨?_, ?_⟩)
      (by norm_num; exact hsum) hx0 hx1
    · exact ⟨by simp [hyperbolaSet1], intVec_mem_intPointsEuc _⟩
    · exact ⟨by simp [hyperbolaSet1], intVec_mem_intPointsEuc _⟩
    · refine ⟨?_, intVec_mem_intPointsEuc _⟩
      simp only [mem_hyperbolaSet1_iff, intVec_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_one, Int.cast_natCast, zero_le_one, Nat.cast_nonneg, one_mul, true_and]
      exact_mod_cast (by omega : 2 ≤ M)
    · refine ⟨?_, intVec_mem_intPointsEuc _⟩
      simp only [mem_hyperbolaSet1_iff, intVec_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_one, Int.cast_natCast, zero_le_one, Nat.cast_nonneg, mul_one, true_and]
      exact_mod_cast (by omega : 2 ≤ M)

/-- The integer hull of `hyperbolaSet1` is a rational polyhedron. -/
theorem isRationalPolyhedron_integerHullEuc_hyperbolaSet1 :
    IsRationalPolyhedron (integerHullEuc hyperbolaSet1) := by
  rw [integerHullEuc_hyperbolaSet1]; simpa using isRationalPolyhedron_octant_cut 3

private lemma supportFun_hyperbolaSet1_eq_zero_of_coord0_zero {c₁ : ℤ} (hc₁ : c₁ ≤ 0) :
    supportFun hyperbolaSet1 (intVec ![0, c₁]) = 0 := by
  have hle : supportFun hyperbolaSet1 (intVec ![0, c₁]) ≤ 0 := by
    rw [supportFun_le_iff]; intro x hx; rw [inner_intVec_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul, zero_add,
      EReal.coe_nonpos]
    exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hc₁) hx.2.1
  apply le_antisymm hle
  cases hs : supportFun hyperbolaSet1 (intVec ![0, c₁]) with
  | bot =>
    have hm := le_supportFun (c := intVec ![0, c₁])
      (show WithLp.toLp 2 ![1, 2] ∈ hyperbolaSet1 by simp [hyperbolaSet1])
    rw [hs] at hm; exact absurd hm (EReal.bot_lt_coe _).not_ge
  | coe r =>
    rw [EReal.coe_nonneg]; by_contra hr_neg; push Not at hr_neg
    rcases eq_or_lt_of_le hc₁ with rfl | hc₁_neg
    · have hm := le_supportFun (c := intVec ![0, 0])
        (show WithLp.toLp 2 ![1, 2] ∈ hyperbolaSet1 by simp [hyperbolaSet1])
      rw [hs, inner_intVec_fin2] at hm
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul, add_zero,
        EReal.coe_zero, EReal.coe_nonneg] at hm
      linarith
    · have hc₁R : (c₁ : ℝ) < 0 := Int.cast_lt_zero.mpr hc₁_neg
      let s : ℝ := (-2 * (c₁ : ℝ)) / (-r)
      have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
      have hp : WithLp.toLp 2 ![2 * s, 1 / s] ∈ hyperbolaSet1 := by
        rw [mem_hyperbolaSet1_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by positivity, by positivity, by field_simp [hs_pos.ne']; linarith⟩
      have hm := le_supportFun (c := intVec ![0, c₁]) hp
      rw [hs, EReal.coe_le_coe_iff, inner_intVec_fin2] at hm
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul, zero_add] at hm
      have hval : (c₁ : ℝ) * (1 / s) = r / 2 := by dsimp only [s]; field_simp [hc₁R.ne, hr_neg.ne]
      linarith
  | top => rw [hs] at hle; exact absurd hle (by simp)

private lemma supportFun_hyperbolaSet1_eq_zero_of_coord1_zero {c₀ : ℤ} (hc₀ : c₀ ≤ 0) :
    supportFun hyperbolaSet1 (intVec ![c₀, 0]) = 0 := by
  have hle : supportFun hyperbolaSet1 (intVec ![c₀, 0]) ≤ 0 := by
    rw [supportFun_le_iff]; intro x hx; rw [inner_intVec_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul, add_zero,
      EReal.coe_nonpos]
    exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hc₀) hx.1
  apply le_antisymm hle
  cases hs : supportFun hyperbolaSet1 (intVec ![c₀, 0]) with
  | bot =>
    have hm := le_supportFun (c := intVec ![c₀, 0])
      (show WithLp.toLp 2 ![1, 2] ∈ hyperbolaSet1 by simp [hyperbolaSet1])
    rw [hs] at hm; exact absurd hm (EReal.bot_lt_coe _).not_ge
  | coe r =>
    rw [EReal.coe_nonneg]; by_contra hr_neg; push Not at hr_neg
    rcases eq_or_lt_of_le hc₀ with rfl | hc₀_neg
    · have hm := le_supportFun (c := intVec ![0, 0])
        (show WithLp.toLp 2 ![1, 2] ∈ hyperbolaSet1 by simp [hyperbolaSet1])
      rw [hs, inner_intVec_fin2] at hm
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul, add_zero,
        EReal.coe_zero, EReal.coe_nonneg] at hm
      linarith
    · have hc₀R : (c₀ : ℝ) < 0 := Int.cast_lt_zero.mpr hc₀_neg
      let s : ℝ := (-2 * (c₀ : ℝ)) / (-r)
      have hs_pos : 0 < s := div_pos (by linarith) (by linarith)
      have hp : WithLp.toLp 2 ![1 / s, 2 * s] ∈ hyperbolaSet1 := by
        rw [mem_hyperbolaSet1_iff]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by positivity, by positivity, by field_simp [hs_pos.ne']; linarith⟩
      have hm := le_supportFun (c := intVec ![c₀, 0]) hp
      rw [hs, EReal.coe_le_coe_iff, inner_intVec_fin2] at hm
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul, add_zero] at hm
      have hval : (c₀ : ℝ) * (1 / s) = r / 2 := by dsimp only [s]; field_simp [hc₀R.ne, hr_neg.ne]
      linarith
  | top => rw [hs] at hle; exact absurd hle (by simp)

/-- Every point $(\varepsilon, 4 / \varepsilon)$ with $0 < \varepsilon$ belongs to
`cgClosure hyperbolaSet1`. -/
theorem eps_four_div_mem_cgClosure_hyperbolaSet1 {ε : ℝ} (hε0 : 0 < ε) :
    WithLp.toLp 2 ![ε, 4 / ε] ∈ cgClosure hyperbolaSet1 := by
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ε, 4 / ε]
  have hpK : p ∈ hyperbolaSet1 := by
    rw [mem_hyperbolaSet1_iff]; simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨hε0.le, by positivity, by field_simp [hε0.ne']; norm_num⟩
  refine ⟨hpK, Set.mem_iInter.mpr fun c ↦ ?_⟩
  by_cases hc0_pos : 0 < c 0
  · have hc0_ge1 : (1 : ℝ) ≤ (c 0 : ℝ) := by exact_mod_cast (by omega : 1 ≤ c 0)
    let t : ℝ := max 1 (|⟪intVec c, p⟫_ℝ + 1 - 2 * (c 1 : ℝ)| + 1)
    have ht1 : 1 ≤ t := le_max_left _ _
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 2]
    have hyK : y ∈ hyperbolaSet1 := by
      rw [mem_hyperbolaSet1_iff]; simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨by linarith, by norm_num, by linarith⟩
    refine mem_cgHalfspace_of_add_one_le hyK ?_
    rw [inner_intVec_fin2 c y]
    simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht_ge : ⟪intVec c, p⟫_ℝ + 1 - 2 * (c 1 : ℝ) ≤ t :=
      (le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
    nlinarith
  · by_cases hc1_pos : 0 < c 1
    · have hc1_ge1 : (1 : ℝ) ≤ (c 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ c 1)
      let t : ℝ := max 1 (|⟪intVec c, p⟫_ℝ + 1 - 2 * (c 0 : ℝ)| + 1)
      have ht1 : 1 ≤ t := le_max_left _ _
      let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, t]
      have hyK : y ∈ hyperbolaSet1 := by
        rw [mem_hyperbolaSet1_iff]; simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨by norm_num, by linarith, by linarith⟩
      refine mem_cgHalfspace_of_add_one_le hyK ?_
      rw [inner_intVec_fin2 c y]
      simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
      have ht_ge : ⟪intVec c, p⟫_ℝ + 1 - 2 * (c 0 : ℝ) ≤ t :=
        (le_abs_self _).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
      nlinarith
    · push Not at hc0_pos hc1_pos
      rcases eq_or_lt_of_le hc0_pos with hc0_zero | hc0_neg
      · have hc_eq : c = ![0, c 1] := by ext i; fin_cases i <;> simp [hc0_zero]
        rw [hc_eq, cgHalfspace_def, Set.mem_ofPred_eq,
          supportFun_hyperbolaSet1_eq_zero_of_coord0_zero hc1_pos,
          show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, erealFloor_coe, Int.floor_zero,
          Int.cast_zero, EReal.coe_le_coe_iff, inner_intVec_fin2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul, zero_add]
        exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hc1_pos) (by positivity)
      · rcases eq_or_lt_of_le hc1_pos with hc1_zero | hc1_neg
        · have hc_eq : c = ![c 0, 0] := by ext i; fin_cases i <;> simp [hc1_zero]
          rw [hc_eq, cgHalfspace_def, Set.mem_ofPred_eq,
            supportFun_hyperbolaSet1_eq_zero_of_coord1_zero hc0_pos,
            show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, erealFloor_coe, Int.floor_zero,
            Int.cast_zero, EReal.coe_le_coe_iff, inner_intVec_fin2]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, zero_mul, add_zero]
          exact mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr hc0_pos) hε0.le
        · let a : ℝ := -(c 0 : ℝ)
          let b : ℝ := -(c 1 : ℝ)
          have ha1 : 1 ≤ a := by dsimp only [a]; exact_mod_cast (by omega : 1 ≤ -c 0)
          have hb1 : 1 ≤ b := by dsimp only [b]; exact_mod_cast (by omega : 1 ≤ -c 1)
          have ha_pos : 0 < a := by linarith
          let S : ℝ := Real.sqrt (2 * a * b)
          have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
          have hS_sq : S ^ 2 = 2 * a * b := Real.sq_sqrt (by positivity)
          have hab1 : 1 ≤ a * b := by nlinarith
          have hS_ge : 7 / 5 ≤ S := by nlinarith
          have hS_pos : 0 < S := by linarith
          let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![S / a, 2 * a / S]
          have hyK : y ∈ hyperbolaSet1 := by
            rw [mem_hyperbolaSet1_iff]; simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact ⟨by positivity, by positivity, by field_simp [ha_pos.ne', hS_pos.ne']; linarith⟩
          refine mem_cgHalfspace_of_add_one_le hyK ?_
          rw [inner_intVec_fin2, inner_intVec_fin2]
          simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hc0_eq : (c 0 : ℝ) = -a := by dsimp only [a]; ring
          have hc1_eq : (c 1 : ℝ) = -b := by dsimp only [b]; ring
          rw [hc0_eq, hc1_eq]
          have hy_val : (-a) * (S / a) + (-b) * (2 * a / S) = -2 * S := by
            calc (-a) * (S / a) + (-b) * (2 * a / S)
                = -S - (2 * a * b) / S := by field_simp [ha_pos.ne', hS_pos.ne']; ring
              _ = -S - S ^ 2 / S := by rw [← hS_sq]
              _ = -2 * S := by field_simp [hS_pos.ne']; ring
          rw [hy_val]
          have h_amgm : 16 * a * b ≤ (a * ε + b * (4 / ε)) ^ 2 := by
            have hdiff : (a * ε + b * (4 / ε)) ^ 2 - 16 * a * b = (a * ε - b * (4 / ε)) ^ 2 := by
              field_simp [hε0.ne']; ring
            nlinarith [sq_nonneg (a * ε - b * (4 / ε))]
          have h8S : (2 * S + 1) ^ 2 ≤ 8 * S ^ 2 := by nlinarith
          have hsq_le : (2 * S + 1) ^ 2 ≤ (a * ε + b * (4 / ε)) ^ 2 := by nlinarith
          have hpos_rhs : 0 ≤ a * ε + b * (4 / ε) := by positivity
          nlinarith

/-- The fractional-coordinate point $(1/2, 8)$ belongs to `cgClosure hyperbolaSet1`, showing that
$x_0 \ge 1$ is not valid on `cgClosure hyperbolaSet1`. -/
theorem half_eight_mem_cgClosure_hyperbolaSet1 :
    WithLp.toLp 2 ![1 / 2, 8] ∈ cgClosure hyperbolaSet1 := by
  convert eps_four_div_mem_cgClosure_hyperbolaSet1 (ε := 1 / 2) (by norm_num) using 1
  ext i; fin_cases i <;> norm_num

/-- The Chvátal–Gomory closure of `hyperbolaSet1` is not a convex polyhedron. -/
theorem not_isConvexPolyhedron_cgClosure_hyperbolaSet1 :
    ¬ TauCeti.IsConvexPolyhedron (cgClosure hyperbolaSet1) := by
  intro hpoly
  obtain ⟨k, u, w, hEq⟩ := isConvexPolyhedron_euc_iff.mp hpoly
  have hu1_nonpos (i : Fin k) : (u i).ofLp 1 ≤ 0 := by
    by_contra hpos; push Not at hpos
    let m : ℕ := max 2 (Nat.ceil ((w i - (u i).ofLp 0 + 1) / (u i).ofLp 1))
    have hm2 : 2 ≤ m := le_max_left _ _
    have hm_mem : intVec ![1, (m : ℤ)] ∈ cgClosure hyperbolaSet1 := by
      apply integerHullEuc_subset_cgClosure convex_hyperbolaSet1
      apply subset_convexHull ℝ (hyperbolaSet1 ∩ intPointsEuc 2)
      refine ⟨?_, intVec_mem_intPointsEuc _⟩
      simp only [mem_hyperbolaSet1_iff, intVec_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_one, Int.cast_natCast, zero_le_one, Nat.cast_nonneg, one_mul, true_and]
      exact_mod_cast hm2
    rw [hEq, Set.mem_ofPred_eq] at hm_mem
    have hi := hm_mem i
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hi
    simp only [intVec_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
      Int.cast_natCast, RCLike.inner_apply, conj_trivial] at hi
    have hm_ge : (w i - (u i).ofLp 0 + 1) / (u i).ofLp 1 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith [(div_le_iff₀ hpos).mp hm_ge]
  have hw_nonneg (i : Fin k) (h0 : (u i).ofLp 1 = 0) : 0 ≤ w i := by
    by_contra hw_neg; push Not at hw_neg
    rcases le_or_gt 0 ((u i).ofLp 0) with hu0_ge | hu0_neg
    · have hp := eps_four_div_mem_cgClosure_hyperbolaSet1 (ε := 1 / 2) (by norm_num)
      rw [hEq, Set.mem_ofPred_eq] at hp
      have hi := hp i
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hi
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, RCLike.inner_apply, conj_trivial,
        mul_zero, add_zero] at hi
      nlinarith
    · let ε : ℝ := (w i / 2) / (u i).ofLp 0
      have hε0 : 0 < ε := div_pos_of_neg_of_neg (by linarith) hu0_neg
      have hp := eps_four_div_mem_cgClosure_hyperbolaSet1 hε0
      rw [hEq, Set.mem_ofPred_eq] at hp
      have hi := hp i
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hi
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, RCLike.inner_apply, conj_trivial,
        mul_zero, add_zero] at hi
      have hmul : ε * (u i).ofLp 0 = w i / 2 := div_mul_cancel₀ (w i / 2) hu0_neg.ne
      linarith
  let bound (i : Fin k) : ℝ := if (u i).ofLp 1 < 0 then |w i| / -(u i).ofLp 1 else 0
  have hbound_nonneg (i : Fin k) : 0 ≤ bound i := by
    dsimp only [bound]; split_ifs with hlt
    · exact div_nonneg (abs_nonneg _) (by linarith)
    · exact le_refl 0
  let M : ℝ := 1 + ∑ i : Fin k, bound i
  have hz_mem : WithLp.toLp 2 ![0, M] ∈ cgClosure hyperbolaSet1 := by
    rw [hEq, Set.mem_ofPred_eq]; intro i
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial,
      zero_mul, zero_add]
    rcases eq_or_lt_of_le (hu1_nonpos i) with h0 | hlt
    · rw [h0, mul_zero]; exact hw_nonneg i h0
    · have hM_ge : bound i ≤ M := by
        have hs := Finset.single_le_sum (fun j _ ↦ hbound_nonneg j) (Finset.mem_univ i)
        dsimp only [M]; linarith
      have hb_eq : bound i = |w i| / -(u i).ofLp 1 := by simp [bound, hlt]
      rw [hb_eq, div_le_iff₀ (by linarith : 0 < -(u i).ofLp 1)] at hM_ge
      linarith [neg_le_abs (w i)]
  have h2 := (cgClosure_subset hyperbolaSet1 hz_mem).2.2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul] at h2
  norm_num at h2

/-- The Chvátal–Gomory closure of `hyperbolaSet1` is not finitely generated. -/
theorem not_isCGFinitelyGenerated_hyperbolaSet1 : ¬ IsCGFinitelyGenerated hyperbolaSet1 :=
  fun h ↦ not_isConvexPolyhedron_cgClosure_hyperbolaSet1 h.isRationalPolyhedron.isConvexPolyhedron

/-! ### 2. Shifted planar hyperbola epigraph with finitely generated CG closure -/

/-- The shifted planar hyperbola epigraph
$K_2 = \{x \in \mathbb{R}^2 \mid \tfrac{1}{5} < x_0,\ \tfrac{1}{5} < x_1,\
2 \le (x_0 - \tfrac{1}{5})(x_1 - \tfrac{1}{5})\}$. -/
def hyperbolaSet2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (1 / 5 : ℝ) < x.ofLp 0 ∧ (1 / 5 : ℝ) < x.ofLp 1 ∧
    2 ≤ (x.ofLp 0 - 1 / 5) * (x.ofLp 1 - 1 / 5)}
/-- Definitional unfolding of `hyperbolaSet2`. -/
lemma hyperbolaSet2_def :
    hyperbolaSet2 =
      {x | (1 / 5 : ℝ) < x.ofLp 0 ∧ (1 / 5 : ℝ) < x.ofLp 1 ∧
        2 ≤ (x.ofLp 0 - 1 / 5) * (x.ofLp 1 - 1 / 5)} := rfl
/-- Coordinate membership characterization for `hyperbolaSet2`. -/
@[simp, grind =] lemma mem_hyperbolaSet2_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hyperbolaSet2 ↔
      (1 / 5 : ℝ) < x.ofLp 0 ∧ (1 / 5 : ℝ) < x.ofLp 1 ∧
        2 ≤ (x.ofLp 0 - 1 / 5) * (x.ofLp 1 - 1 / 5) := Iff.rfl

private def shiftFifth : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 5, 1 / 5]

private lemma mem_hyperbolaSet2_iff_sub_mem_hyperbolaSet1 {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ hyperbolaSet2 ↔ x - shiftFifth ∈ hyperbolaSet1 := by
  simp only [mem_hyperbolaSet2_iff, mem_hyperbolaSet1_iff, shiftFifth, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h0, h1, hmul⟩; exact ⟨by linarith, by linarith, hmul⟩
  · rintro ⟨h0, h1, hmul⟩
    have h0' : 0 < x.ofLp 0 - 1 / 5 := by
      rcases eq_or_lt_of_le h0 with heq | hlt
      · exfalso; rw [← heq, zero_mul] at hmul; norm_num at hmul
      · exact hlt
    have h1' : 0 < x.ofLp 1 - 1 / 5 := by
      rcases eq_or_lt_of_le h1 with heq | hlt
      · exfalso; rw [← heq, mul_zero] at hmul; norm_num at hmul
      · exact hlt
    exact ⟨by linarith, by linarith, hmul⟩

/-- `hyperbolaSet2` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_hyperbolaSet2 : IsClosed hyperbolaSet2 := by
  have hpre : hyperbolaSet2 = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x - shiftFifth) ⁻¹'
      hyperbolaSet1 := by ext x; exact mem_hyperbolaSet2_iff_sub_mem_hyperbolaSet1
  rw [hpre]
  exact isClosed_hyperbolaSet1.preimage (continuous_id.sub continuous_const)

/-- `hyperbolaSet2` is convex. -/
theorem convex_hyperbolaSet2 : Convex ℝ hyperbolaSet2 := by
  intro x hx y hy a b ha hb hab
  rw [mem_hyperbolaSet2_iff_sub_mem_hyperbolaSet1] at hx hy ⊢
  have hlin : a • x + b • y - shiftFifth = a • (x - shiftFifth) + b • (y - shiftFifth) := by
    calc a • x + b • y - shiftFifth
        = a • x + b • y - (a + b) • shiftFifth := by rw [hab, one_smul]
      _ = a • (x - shiftFifth) + b • (y - shiftFifth) := by
        rw [add_smul, smul_sub, smul_sub]; abel
  rw [hlin]; exact convex_hyperbolaSet1 hx hy ha hb hab

/-- `hyperbolaSet2` is not Motzkin-decomposable. -/
theorem not_isMotzkinDecomposable_hyperbolaSet2 : ¬ IsMotzkinDecomposable hyperbolaSet2 := by
  rintro ⟨C, D, hCcomp, hCconv, hDclosed, hEq⟩
  apply not_isMotzkinDecomposable_hyperbolaSet1
  refine ⟨({-shiftFifth} : Set (EuclideanSpace ℝ (Fin 2))) + C, D,
    isCompact_singleton.add hCcomp, (convex_singleton _).add hCconv, hDclosed, ?_⟩
  ext x
  constructor
  · intro hx
    have hx2 : x + shiftFifth ∈ C + (D : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← hEq, mem_hyperbolaSet2_iff_sub_mem_hyperbolaSet1, add_sub_cancel_right]; exact hx
    obtain ⟨c, hc, d, hd, hcd⟩ := Set.mem_add.mp hx2
    refine Set.mem_add.mpr ⟨-shiftFifth + c,
      Set.mem_add.mpr ⟨-shiftFifth, rfl, c, hc, rfl⟩, d, hd, ?_⟩
    calc -shiftFifth + c + d = (c + d) - shiftFifth := by abel
      _ = x + shiftFifth - shiftFifth := by rw [hcd]
      _ = x := add_sub_cancel_right x shiftFifth
  · intro hx
    obtain ⟨c', hc', d, hd, rfl⟩ := Set.mem_add.mp hx
    obtain ⟨_, rfl, c, hc, rfl⟩ := Set.mem_add.mp hc'
    have hmem : c + d ∈ hyperbolaSet2 := by rw [hEq]; exact Set.mem_add.mpr ⟨c, hc, d, hd, rfl⟩
    rw [mem_hyperbolaSet2_iff_sub_mem_hyperbolaSet1] at hmem
    convert hmem using 1; abel

/-- The integer hull of `hyperbolaSet2` is
$\{x \in \mathbb{R}^2 \mid 4 \le x_0 + x_1,\ 1 \le x_0,\ 1 \le x_1\}$. -/
theorem integerHullEuc_hyperbolaSet2 :
    integerHullEuc hyperbolaSet2 =
      {x | 4 ≤ x.ofLp 0 + x.ofLp 1 ∧ 1 ≤ x.ofLp 0 ∧ 1 ≤ x.ofLp 1} := by
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ (isRationalPolyhedron_octant_cut 4).convex
    rintro _ ⟨hxK, z, rfl⟩
    simp only [mem_hyperbolaSet2_iff, intVec_ofLp] at hxK
    have hz0_ge1 : 1 ≤ z 0 := by
      by_contra h
      have hz0_le : (z 0 : ℝ) ≤ 0 := by exact_mod_cast (by omega : z 0 ≤ 0)
      linarith [hxK.1]
    have hz1_ge1 : 1 ≤ z 1 := by
      by_contra h
      have hz1_le : (z 1 : ℝ) ≤ 0 := by exact_mod_cast (by omega : z 1 ≤ 0)
      linarith [hxK.2.1]
    have hz50 : 50 ≤ (5 * z 0 - 1) * (5 * z 1 - 1) := by
      exact_mod_cast (by nlinarith [hxK.2.2] : (50 : ℝ) ≤ (5 * (z 0 : ℝ) - 1) * (5 * (z 1 : ℝ) - 1))
    have hzsum : 4 ≤ z 0 + z 1 := by
      by_contra h
      have hcases : (z 0 = 1 ∧ z 1 = 1) ∨ (z 0 = 1 ∧ z 1 = 2) ∨ (z 0 = 2 ∧ z 1 = 1) := by omega
      rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> (rw [h0, h1] at hz50; omega)
    simp only [Set.mem_ofPred_eq, intVec_ofLp]
    exact ⟨by exact_mod_cast hzsum, by exact_mod_cast hz0_ge1, by exact_mod_cast hz1_ge1⟩
  · intro x ⟨hsum, hx0, hx1⟩
    refine mem_convexHull_octant_cut 3 (by omega) ⟨?_, ?_⟩ (fun M hM ↦ ⟨?_, ?_⟩)
      (by norm_num; exact hsum) hx0 hx1
    · exact ⟨by simp [hyperbolaSet2]; norm_num, intVec_mem_intPointsEuc _⟩
    · exact ⟨by simp [hyperbolaSet2]; norm_num, intVec_mem_intPointsEuc _⟩
    · refine ⟨?_, intVec_mem_intPointsEuc _⟩
      have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      simp only [mem_hyperbolaSet2_iff, intVec_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_one, Int.cast_natCast]
      exact ⟨by norm_num, by linarith, by nlinarith⟩
    · refine ⟨?_, intVec_mem_intPointsEuc _⟩
      have hM4 : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      simp only [mem_hyperbolaSet2_iff, intVec_ofLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Int.cast_one, Int.cast_natCast]
      exact ⟨by linarith, by norm_num, by nlinarith⟩

/-- The integer hull of `hyperbolaSet2` is a rational polyhedron. -/
theorem isRationalPolyhedron_integerHullEuc_hyperbolaSet2 :
    IsRationalPolyhedron (integerHullEuc hyperbolaSet2) := by
  rw [integerHullEuc_hyperbolaSet2]; simpa using isRationalPolyhedron_octant_cut 4

private lemma erealFloor_eq_of_bounds {z : EReal} {m : ℤ} {u : ℝ}
    (hlow : ((m : ℝ) : EReal) ≤ z) (hupp : z ≤ (u : EReal)) (hfloor : ⌊u⌋ = m) :
    erealFloor z = ((m : ℝ) : EReal) := by
  have h1 : ((m : ℝ) : EReal) ≤ erealFloor z := by
    simpa [erealFloor_coe] using erealFloor_mono hlow
  have h2 : erealFloor z ≤ ((m : ℝ) : EReal) := by
    simpa [erealFloor_coe, hfloor] using erealFloor_mono hupp
  exact le_antisymm h2 h1

private lemma cgHalfspace_hyperbolaSet2_neg_e0 :
    cgHalfspace hyperbolaSet2 ![-1, 0] = {x | 1 ≤ x.ofLp 0} := by
  have hp : intVec ![1, 3] ∈ hyperbolaSet2 := by simp [hyperbolaSet2]; norm_num
  have hfl : erealFloor (supportFun hyperbolaSet2 (intVec ![-1, 0])) =
      (((-1 : ℤ) : ℝ) : EReal) := by
    refine erealFloor_eq_of_bounds (m := -1) (u := -1 / 5) ?_ ?_
      (Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩)
    · simpa [inner_intVec_fin2] using le_supportFun (c := intVec ![-1, 0]) hp
    · rw [supportFun_le_iff]; intro x hx; rw [inner_intVec_fin2, EReal.coe_le_coe_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one,
        Int.cast_zero, zero_mul, add_zero]
      linarith [hx.1]
  ext x; rw [cgHalfspace_def, Set.mem_ofPred_eq, hfl, EReal.coe_le_coe_iff, inner_intVec_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    zero_mul, add_zero, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

private lemma cgHalfspace_hyperbolaSet2_neg_e1 :
    cgHalfspace hyperbolaSet2 ![0, -1] = {x | 1 ≤ x.ofLp 1} := by
  have hp : intVec ![3, 1] ∈ hyperbolaSet2 := by simp [hyperbolaSet2]; norm_num
  have hfl : erealFloor (supportFun hyperbolaSet2 (intVec ![0, -1])) =
      (((-1 : ℤ) : ℝ) : EReal) := by
    refine erealFloor_eq_of_bounds (m := -1) (u := -1 / 5) ?_ ?_
      (Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩)
    · simpa [inner_intVec_fin2] using le_supportFun (c := intVec ![0, -1]) hp
    · rw [supportFun_le_iff]; intro x hx; rw [inner_intVec_fin2, EReal.coe_le_coe_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one,
        Int.cast_zero, zero_mul, zero_add]
      linarith [hx.2.1]
  ext x; rw [cgHalfspace_def, Set.mem_ofPred_eq, hfl, EReal.coe_le_coe_iff, inner_intVec_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    zero_mul, zero_add, Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

private lemma cgHalfspace_hyperbolaSet2_neg_ones :
    cgHalfspace hyperbolaSet2 ![-1, -1] = {x | 4 ≤ x.ofLp 0 + x.ofLp 1} := by
  have hp : intVec ![1, 3] ∈ hyperbolaSet2 := by simp [hyperbolaSet2]; norm_num
  have hfl : erealFloor (supportFun hyperbolaSet2 (intVec ![-1, -1])) =
      (((-4 : ℤ) : ℝ) : EReal) := by
    refine erealFloor_eq_of_bounds (m := -4) (u := -16 / 5) ?_ ?_
      (Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩)
    · have hm := le_supportFun (c := intVec ![-1, -1]) hp
      rw [inner_intVec_fin2] at hm; norm_num at hm ⊢; exact hm
    · rw [supportFun_le_iff]; intro x hx; rw [inner_intVec_fin2, EReal.coe_le_coe_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg, Int.cast_one]
      nlinarith [sq_nonneg ((x.ofLp 0 - 1 / 5) - (x.ofLp 1 - 1 / 5)), hx.1, hx.2.1, hx.2.2]
  ext x; rw [cgHalfspace_def, Set.mem_ofPred_eq, hfl, EReal.coe_le_coe_iff, inner_intVec_fin2]
  simp only [Int.cast_neg, Int.cast_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
    Set.mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- The Chvátal–Gomory closure of `hyperbolaSet2` equals
$\{x \in \mathbb{R}^2 \mid 4 \le x_0 + x_1,\ 1 \le x_0,\ 1 \le x_1\}$. -/
theorem cgClosure_hyperbolaSet2_eq :
    cgClosure hyperbolaSet2 =
      {x | 4 ≤ x.ofLp 0 + x.ofLp 1 ∧ 1 ≤ x.ofLp 0 ∧ 1 ≤ x.ofLp 1} := by
  apply Set.Subset.antisymm
  · intro x hx
    have h0 : x ∈ cgHalfspace hyperbolaSet2 ![-1, 0] := Set.mem_iInter.mp hx.2 ![-1, 0]
    have h1 : x ∈ cgHalfspace hyperbolaSet2 ![0, -1] := Set.mem_iInter.mp hx.2 ![0, -1]
    have h11 : x ∈ cgHalfspace hyperbolaSet2 ![-1, -1] := Set.mem_iInter.mp hx.2 ![-1, -1]
    rw [cgHalfspace_hyperbolaSet2_neg_e0] at h0
    rw [cgHalfspace_hyperbolaSet2_neg_e1] at h1
    rw [cgHalfspace_hyperbolaSet2_neg_ones] at h11
    exact ⟨h11, h0, h1⟩
  · rw [← integerHullEuc_hyperbolaSet2]
    exact integerHullEuc_subset_cgClosure convex_hyperbolaSet2

/-- The Chvátal–Gomory closure of `hyperbolaSet2` coincides with its integer hull. -/
theorem cgClosure_hyperbolaSet2_eq_integerHullEuc :
    cgClosure hyperbolaSet2 = integerHullEuc hyperbolaSet2 := by
  rw [cgClosure_hyperbolaSet2_eq, integerHullEuc_hyperbolaSet2]

/-- The Chvátal–Gomory closure of `hyperbolaSet2` is finitely generated. -/
theorem isCGFinitelyGenerated_hyperbolaSet2 : IsCGFinitelyGenerated hyperbolaSet2 := by
  classical
  refine ⟨{![-1, 0], ![0, -1], ![-1, -1]}, ?_⟩
  rw [cgClosure_hyperbolaSet2_eq]; ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, forall_eq_or_imp, forall_eq,
    cgHalfspace_hyperbolaSet2_neg_e0, cgHalfspace_hyperbolaSet2_neg_e1,
    cgHalfspace_hyperbolaSet2_neg_ones, Set.mem_ofPred_eq]
  tauto

/-! ### 3. Irrational line, irrational slab, and `rawCGClosure` vs `cgClosure` -/

/-- The irrational-slope planar line
$K = \{x \in \mathbb{R}^2 \mid \sqrt{2}\, x_0 - x_1 = 0\}$. -/
def irrationalLine : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | Real.sqrt 2 * x.ofLp 0 - x.ofLp 1 = 0}

/-- Definitional unfolding of `irrationalLine`. -/
lemma irrationalLine_def :
    irrationalLine = {x | Real.sqrt 2 * x.ofLp 0 - x.ofLp 1 = 0} := rfl

/-- Coordinate membership characterization for `irrationalLine`. -/
@[simp, grind =] lemma mem_irrationalLine_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ irrationalLine ↔ Real.sqrt 2 * x.ofLp 0 - x.ofLp 1 = 0 := Iff.rfl

/-- `irrationalLine` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_irrationalLine : IsClosed irrationalLine := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  exact isClosed_eq ((continuous_const.mul hc0).sub hc1) continuous_const

/-- `irrationalLine` is convex. -/
theorem convex_irrationalLine : Convex ℝ irrationalLine := by
  intro x hx y hy a b _ _ _
  simp only [mem_irrationalLine_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  calc Real.sqrt 2 * (a * x.ofLp 0 + b * y.ofLp 0) - (a * x.ofLp 1 + b * y.ofLp 1)
      = a * (Real.sqrt 2 * x.ofLp 0 - x.ofLp 1) + b * (Real.sqrt 2 * y.ofLp 0 - y.ofLp 1) := by
        ring
    _ = 0 := by rw [hx, hy]; ring

/-- The only integer lattice point on `irrationalLine` is `0`. -/
theorem irrationalLine_inter_intPointsEuc : irrationalLine ∩ intPointsEuc 2 = {0} := by
  ext x; simp only [Set.mem_inter_iff, mem_irrationalLine_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, z, rfl⟩
    simp only [intVec_ofLp] at hx
    obtain ⟨hz0, hz1⟩ := int_eq_zero_of_mul_sqrt_two_eq (z₀ := z 0) (z₁ := z 1) (by linarith)
    have hz : z = 0 := by ext i; fin_cases i <;> assumption
    rw [hz, intVec_zero]
  · rintro rfl; exact ⟨by simp, ⟨0, intVec_zero⟩⟩

/-- The integer hull of `irrationalLine` is `{0}`. -/
theorem integerHullEuc_irrationalLine : integerHullEuc irrationalLine = {0} := by
  rw [integerHullEuc_def, irrationalLine_inter_intPointsEuc, convexHull_singleton]

/-- The integer hull of `irrationalLine` is a rational polyhedron. -/
theorem isRationalPolyhedron_integerHullEuc_irrationalLine :
    IsRationalPolyhedron (integerHullEuc irrationalLine) := by
  rw [integerHullEuc_irrationalLine, isRationalPolyhedron_iff_exists_int_halfspaces]
  refine ⟨4, ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]], 0, ?_⟩
  ext x; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Pi.zero_apply, Int.cast_zero]
  constructor
  · rintro rfl; intro i; simp
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Fin.isValue, inner_intVec_fin2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_one, Int.cast_zero, Int.cast_neg] at h0 h1 h2 h3
    ext i; fin_cases i <;> simp <;> linarith

/-- The interior of `irrationalLine` is empty. -/
theorem interior_irrationalLine : interior irrationalLine = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let δ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, ε / 2]
  have hnorm : ‖δ‖ = ε / 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [δ, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq (by linarith)
  have hy_mem : x + δ ∈ irrationalLine := by
    apply hball; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]; linarith
  have hx_mem : x ∈ irrationalLine := interior_subset hx
  rw [mem_irrationalLine_iff] at hx_mem hy_mem
  simp only [δ, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero] at hy_mem
  linarith

/-- `irrationalLine` contains no integer lattice points in its interior. -/
theorem interior_irrationalLine_inter_intPointsEuc :
    interior irrationalLine ∩ intPointsEuc 2 = ∅ := by
  rw [interior_irrationalLine, Set.empty_inter]

private lemma supportFun_irrationalLine_eq_top_of_ne_zero {c : Fin 2 → ℤ} (hc : c ≠ 0) :
    supportFun irrationalLine (intVec c) = ⊤ := by
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, Real.sqrt 2]
  have hv_mem (t : ℝ) : t • v ∈ irrationalLine := by
    rw [mem_irrationalLine_iff]
    simp only [v, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  let s : ℝ := (c 0 : ℝ) + (c 1 : ℝ) * Real.sqrt 2
  have hs_ne : s ≠ 0 := by
    intro hs0
    have hmul : (c 1 : ℝ) * Real.sqrt 2 = ((-c 0 : ℤ) : ℝ) := by
      push_cast; dsimp only [s] at hs0; linarith
    obtain ⟨hc1, hnc0⟩ := int_eq_zero_of_mul_sqrt_two_eq hmul
    have hc0 : c 0 = 0 := neg_eq_zero.mp hnc0
    exact hc (by ext i; fin_cases i <;> assumption)
  cases hsup : supportFun irrationalLine (intVec c) with
  | bot =>
    have hm := le_supportFun (c := intVec c) (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ irrationalLine
      by simp)
    rw [hsup] at hm; exact absurd hm (EReal.bot_lt_coe _).not_ge
  | coe r =>
    exfalso
    have hm := le_supportFun (c := intVec c) (hv_mem ((r + 1) / s))
    rw [hsup, EReal.coe_le_coe_iff, inner_intVec_fin2] at hm
    simp only [v, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
    have hval : (c 0 : ℝ) * ((r + 1) / s * 1) + (c 1 : ℝ) * ((r + 1) / s * Real.sqrt 2) = r + 1 :=
      calc (c 0 : ℝ) * ((r + 1) / s * 1) + (c 1 : ℝ) * ((r + 1) / s * Real.sqrt 2)
          = ((r + 1) / s) * s := by dsimp only [s]; ring
        _ = r + 1 := div_mul_cancel₀ (r + 1) hs_ne
    linarith
  | top => rfl

/-- The un-intersected CG intersection `rawCGClosure irrationalLine` equals the entire plane
`Set.univ`. -/
theorem rawCGClosure_irrationalLine : rawCGClosure irrationalLine = Set.univ := by
  ext x; simp only [rawCGClosure_def, Set.mem_iInter, Set.mem_univ, iff_true]
  intro c
  by_cases hc : c = 0
  · subst hc
    have h0 : irrationalLine.Nonempty := ⟨0, by simp⟩
    rw [cgHalfspace_def, Set.mem_ofPred_eq, intVec_zero, supportFun_zero_of_nonempty h0,
      show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, erealFloor_coe, Int.floor_zero,
      Int.cast_zero, inner_zero_left]
  · rw [cgHalfspace_def, Set.mem_ofPred_eq, supportFun_irrationalLine_eq_top_of_ne_zero hc,
      erealFloor_top]
    exact le_top

/-- `rawCGClosure irrationalLine` strictly differs from `irrationalLine`. -/
theorem rawCGClosure_irrationalLine_ne : rawCGClosure irrationalLine ≠ irrationalLine := by
  intro h
  have hp : WithLp.toLp 2 ![0, 1] ∈ rawCGClosure irrationalLine := by
    rw [rawCGClosure_irrationalLine]; trivial
  rw [h, mem_irrationalLine_iff] at hp; simp at hp

/-- The Chvátal–Gomory closure of `irrationalLine` equals `irrationalLine`. -/
theorem cgClosure_irrationalLine : cgClosure irrationalLine = irrationalLine := by
  rw [cgClosure_def, rawCGClosure_irrationalLine, Set.inter_univ]

/-- `irrationalLine` is a convex polyhedron in $\mathbb{R}^2$. -/
theorem isConvexPolyhedron_irrationalLine : TauCeti.IsConvexPolyhedron irrationalLine := by
  rw [isConvexPolyhedron_euc_iff]
  refine ⟨2, ![WithLp.toLp 2 ![Real.sqrt 2, -1], WithLp.toLp 2 ![-Real.sqrt 2, 1]], 0, ?_⟩
  ext x; simp only [mem_irrationalLine_iff, Set.mem_ofPred_eq, Pi.zero_apply]
  constructor
  · intro hx i; fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial, Matrix.cons_val_one]
      linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.inner_apply,
        Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      linarith
  · intro h
    have h0 := h 0; have h1 := h 1
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at h0 h1
    linarith

/-- The Chvátal–Gomory closure of `irrationalLine` is a convex polyhedron. -/
theorem isConvexPolyhedron_cgClosure_irrationalLine :
    TauCeti.IsConvexPolyhedron (cgClosure irrationalLine) := by
  rw [cgClosure_irrationalLine]; exact isConvexPolyhedron_irrationalLine

/-- `irrationalLine` is not a rational polyhedron. -/
theorem not_isRationalPolyhedron_irrationalLine : ¬ IsRationalPolyhedron irrationalLine := by
  intro hP
  obtain ⟨_, R, _, _, hR_int, _, hrec⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron_euc hP ⟨0, by simp⟩
  have hR_zero : (R : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {0} := by
    intro r hr
    have hr_rec : r ∈ (Set.recessionCone ℝ irrationalLine : Set _) :=
      hrec.symm ▸ PointedCone.subset_hull hr
    have hr_line : r ∈ irrationalLine := by
      simpa using Set.mem_recessionCone.mp hr_rec 0 (by simp) 1 zero_le_one
    have hr_inter : r ∈ irrationalLine ∩ intPointsEuc 2 := ⟨hr_line, hR_int hr⟩
    rwa [irrationalLine_inter_intPointsEuc] at hr_inter
  have hhull_bot : PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) = ⊥ :=
    le_bot_iff.mp (Submodule.span_le.mpr hR_zero)
  have hv_rec : WithLp.toLp 2 ![1, Real.sqrt 2] ∈
      (Set.recessionCone ℝ irrationalLine : Set _) := by
    rw [SetLike.mem_coe, Set.mem_recessionCone]; intro x hx t _
    rw [mem_irrationalLine_iff] at hx ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linarith
  rw [hrec, hhull_bot] at hv_rec
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hv_rec
  simp at h0

/-- The Chvátal–Gomory closure of `irrationalLine` is not a rational polyhedron. -/
theorem not_isRationalPolyhedron_cgClosure_irrationalLine :
    ¬ IsRationalPolyhedron (cgClosure irrationalLine) := by
  rw [cgClosure_irrationalLine]; exact not_isRationalPolyhedron_irrationalLine

/-- Full-dimensional Motzkin-decomposable irrational slab
$\{x \in \mathbb{R}^2 \mid -2 \le \sqrt{2}\, x_0 - x_1 \le 2\}$. -/
def irrationalSlab : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -2 ≤ Real.sqrt 2 * x.ofLp 0 - x.ofLp 1 ∧ Real.sqrt 2 * x.ofLp 0 - x.ofLp 1 ≤ 2}
/-- Definitional unfolding of `irrationalSlab`. -/
lemma irrationalSlab_def :
    irrationalSlab =
      {x | -2 ≤ Real.sqrt 2 * x.ofLp 0 - x.ofLp 1 ∧ Real.sqrt 2 * x.ofLp 0 - x.ofLp 1 ≤ 2} := rfl
/-- Coordinate membership characterization for `irrationalSlab`. -/
@[simp, grind =] lemma mem_irrationalSlab_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ irrationalSlab ↔
      -2 ≤ Real.sqrt 2 * x.ofLp 0 - x.ofLp 1 ∧ Real.sqrt 2 * x.ofLp 0 - x.ofLp 1 ≤ 2 := Iff.rfl

/-- `irrationalSlab` is Motzkin-decomposable. -/
theorem isMotzkinDecomposable_irrationalSlab : IsMotzkinDecomposable irrationalSlab := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) e₁
  let C : Set (EuclideanSpace ℝ (Fin 2)) := L '' Set.Icc (-2 : ℝ) 2
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, Real.sqrt 2]
  let D : PointedCone ℝ (EuclideanSpace ℝ (Fin 2)) :=
    PointedCone.hull ℝ ({v, -v} : Set (EuclideanSpace ℝ (Fin 2)))
  have hD_closed : IsClosed (D : Set (EuclideanSpace ℝ (Fin 2))) :=
    IsPolyhedralCone.isClosed (Submodule.fg_span ({v, -v} : Set _).toFinite)
  have hD_span (s : ℝ) : s • v ∈ D := by
    rcases le_or_gt 0 s with hs | hs
    · exact D.smul_mem hs (PointedCone.subset_hull (Or.inl rfl))
    · simpa [neg_smul, smul_neg] using
        D.smul_mem (by linarith : 0 ≤ -s) (PointedCone.subset_hull (Or.inr rfl))
  have hD_sub : (D : Set (EuclideanSpace ℝ (Fin 2))) ⊆ irrationalLine := by
    intro d hd
    change d ∈ PointedCone.hull ℝ ({v, -v} : Set (EuclideanSpace ℝ (Fin 2))) at hd
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ ?_) (fun a x _ hx ↦ ?_) hd
    · rintro _ (rfl | rfl) <;> simp [irrationalLine, v]
    · rw [mem_irrationalLine_iff] at hx hy ⊢; simp only [PiLp.add_apply]; linarith
    · rw [mem_irrationalLine_iff] at hx ⊢
      change Real.sqrt 2 * (a.1 * x.ofLp 0) - a.1 * x.ofLp 1 = 0
      calc Real.sqrt 2 * (a.1 * x.ofLp 0) - a.1 * x.ofLp 1
          = a.1 * (Real.sqrt 2 * x.ofLp 0 - x.ofLp 1) := by ring
        _ = 0 := by rw [hx, mul_zero]
  refine ⟨C, D, isCompact_Icc.image L.continuous, (convex_Icc (-2) 2).linear_image L.toLinearMap,
    hD_closed, ?_⟩
  ext x
  constructor
  · intro hx
    rw [mem_irrationalSlab_iff] at hx
    let t : ℝ := x.ofLp 1 - Real.sqrt 2 * x.ofLp 0
    have ht : t ∈ Set.Icc (-2 : ℝ) 2 := ⟨by dsimp only [t]; linarith, by dsimp only [t]; linarith⟩
    refine Set.mem_add.mpr ⟨L t, ⟨t, ht, rfl⟩, x.ofLp 0 • v, hD_span (x.ofLp 0), ?_⟩
    ext i; fin_cases i
    · simp [L, e₁, v, t, ContinuousLinearMap.smulRight_apply]
    · simp only [Fin.mk_one, Fin.isValue, L, e₁, v, t, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]; ring
  · intro hx
    obtain ⟨_, ⟨t, ht, rfl⟩, d, hd, rfl⟩ := Set.mem_add.mp hx
    rcases Set.mem_Icc.mp ht with ⟨ht1, ht2⟩
    have hd_line : Real.sqrt 2 * d.ofLp 0 - d.ofLp 1 = 0 := hD_sub hd
    rw [mem_irrationalSlab_iff]
    simp only [L, e₁, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_add, mul_one]
    exact ⟨by linarith, by linarith⟩

/-- The origin belongs to `interior irrationalSlab ∩ intPointsEuc 2`. -/
theorem zero_mem_interior_irrationalSlab_inter_intPointsEuc :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior irrationalSlab ∩ intPointsEuc 2 := by
  refine ⟨?_, ⟨0, intVec_zero⟩⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.sqrt 2 * x.ofLp 0 - x.ofLp 1
  have hf_cont : Continuous f :=
    (continuous_const.mul ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _))).sub
      ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))
  rw [mem_interior]
  refine ⟨f ⁻¹' Set.Ioo (-2 : ℝ) 2, fun x hx ↦ ⟨hx.1.le, hx.2.le⟩, isOpen_Ioo.preimage hf_cont, ?_⟩
  simp [f]

/-- The recession cone of `irrationalSlab` equals `irrationalLine`. -/
theorem recessionCone_irrationalSlab :
    (Set.recessionCone ℝ irrationalSlab : Set (EuclideanSpace ℝ (Fin 2))) = irrationalLine := by
  ext r; rw [SetLike.mem_coe, Set.mem_recessionCone, mem_irrationalLine_iff]
  constructor
  · intro hr
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ irrationalSlab := by simp
    by_contra hne
    let s : ℝ := Real.sqrt 2 * r.ofLp 0 - r.ofLp 1
    have hs_ne : s ≠ 0 := hne
    have hs_pos : 0 < |s| := abs_pos.mpr hs_ne
    have hm := hr 0 h0 (3 / |s|) (by positivity)
    rw [zero_add, mem_irrationalSlab_iff] at hm
    simp only [PiLp.smul_apply, smul_eq_mul] at hm
    have hprod : Real.sqrt 2 * (3 / |s| * r.ofLp 0) - 3 / |s| * r.ofLp 1 = (3 / |s|) * s := by
      dsimp only [s]; ring
    rw [hprod] at hm
    rcases lt_or_gt_of_ne hs_ne with hs_neg | hs_gt
    · have habs : |s| = -s := abs_of_neg hs_neg
      rw [habs] at hm
      have hval : 3 / -s * s = -3 := by field_simp [hs_ne]
      linarith [hm.1]
    · have habs : |s| = s := abs_of_pos hs_gt
      rw [habs] at hm
      have hval : 3 / s * s = 3 := div_mul_cancel₀ 3 hs_ne
      linarith [hm.2]
  · intro hr x hx t _
    rw [mem_irrationalSlab_iff] at hx ⊢
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hlin : Real.sqrt 2 * (x.ofLp 0 + t * r.ofLp 0) - (x.ofLp 1 + t * r.ofLp 1) =
        (Real.sqrt 2 * x.ofLp 0 - x.ofLp 1) + t * (Real.sqrt 2 * r.ofLp 0 - r.ofLp 1) := by ring
    rw [hlin, hr, mul_zero, add_zero]; exact hx

/-- The recession cone of `irrationalSlab` is not a rational polyhedral cone. -/
theorem not_isRationalPolyhedralCone_recessionCone_irrationalSlab :
    ¬ IsRationalPolyhedralCone (Set.recessionCone ℝ irrationalSlab) := by
  rw [isRationalPolyhedralCone_iff_int_generators]
  rintro ⟨R, hR_int, hR_eq⟩
  have hR_zero : (R : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {0} := by
    intro r hr
    have hr_rec : r ∈ (Set.recessionCone ℝ irrationalSlab : Set _) :=
      hR_eq ▸ PointedCone.subset_hull hr
    rw [recessionCone_irrationalSlab] at hr_rec
    have hr_inter : r ∈ irrationalLine ∩ intPointsEuc 2 := ⟨hr_rec, hR_int hr⟩
    rwa [irrationalLine_inter_intPointsEuc] at hr_inter
  have hhull_bot : PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin 2))) = ⊥ :=
    le_bot_iff.mp (Submodule.span_le.mpr hR_zero)
  have hv_mem : WithLp.toLp 2 ![1, Real.sqrt 2] ∈
      (Set.recessionCone ℝ irrationalSlab : Set _) := by
    rw [recessionCone_irrationalSlab, mem_irrationalLine_iff]; simp
  rw [← hR_eq, hhull_bot] at hv_mem
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hv_mem
  simp at h0

/-- The un-intersected CG intersection `rawCGClosure irrationalSlab` equals `Set.univ`. -/
theorem rawCGClosure_irrationalSlab : rawCGClosure irrationalSlab = Set.univ := by
  have hsub : irrationalLine ⊆ irrationalSlab := by
    intro x hx; rw [mem_irrationalLine_iff] at hx; rw [mem_irrationalSlab_iff, hx]; norm_num
  ext x; simp only [rawCGClosure_def, Set.mem_iInter, Set.mem_univ, iff_true]
  intro c
  by_cases hc : c = 0
  · subst hc
    have h0 : irrationalSlab.Nonempty := ⟨0, by simp⟩
    rw [cgHalfspace_def, Set.mem_ofPred_eq, intVec_zero, supportFun_zero_of_nonempty h0,
      show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, erealFloor_coe, Int.floor_zero,
      Int.cast_zero, inner_zero_left]
  · have htop : supportFun irrationalSlab (intVec c) = ⊤ :=
      top_le_iff.mp (supportFun_irrationalLine_eq_top_of_ne_zero hc ▸
        supportFun_mono hsub (intVec c))
    rw [cgHalfspace_def, Set.mem_ofPred_eq, htop, erealFloor_top]; exact le_top

/-- `rawCGClosure irrationalSlab` is a rational polyhedron (`Set.univ`). -/
theorem isRationalPolyhedron_rawCGClosure_irrationalSlab :
    IsRationalPolyhedron (rawCGClosure irrationalSlab) := by
  rw [rawCGClosure_irrationalSlab]; exact IsRationalPolyhedron.univ

/-- The Chvátal–Gomory closure of `irrationalSlab` equals `irrationalSlab`. -/
theorem cgClosure_irrationalSlab : cgClosure irrationalSlab = irrationalSlab := by
  rw [cgClosure_def, rawCGClosure_irrationalSlab, Set.inter_univ]

/-- The Chvátal–Gomory closure of `irrationalSlab` is not a rational polyhedron. -/
theorem not_isRationalPolyhedron_cgClosure_irrationalSlab :
    ¬ IsRationalPolyhedron (cgClosure irrationalSlab) := by
  rw [cgClosure_irrationalSlab]; intro hP
  obtain ⟨_, R, _, _, hR_int, _, hrec⟩ :=
    exists_finset_conv_add_cone_of_isRationalPolyhedron_euc hP ⟨0, by simp⟩
  exact not_isRationalPolyhedralCone_recessionCone_irrationalSlab
    ⟨R, hR_int.trans (intPointsEuc_subset_ratPointsEuc 2), SetLike.ext' hrec.symm⟩

/-! ### 4. Constant CG cut sequence without conically convergent valid limit -/

/-- One-dimensional compact singleton convex set $K = \{1/2\} \subseteq \mathbb{R}^1$. -/
def K_half : Set (EuclideanSpace ℝ (Fin 1)) := {WithLp.toLp 2 ![1 / 2]}
/-- Definitional unfolding of `K_half`. -/
lemma K_half_def : K_half = {WithLp.toLp 2 ![1 / 2]} := rfl
/-- Membership characterization for `K_half`. -/
@[simp, grind =] lemma mem_K_half_iff {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ K_half ↔ x = WithLp.toLp 2 ![1 / 2] := Iff.rfl
/-- `K_half` is compact. -/
theorem isCompact_K_half : IsCompact K_half := isCompact_singleton
/-- `K_half` is closed. -/
theorem isClosed_K_half : IsClosed K_half := isClosed_singleton
/-- `K_half` is convex. -/
theorem convex_K_half : Convex ℝ K_half := convex_singleton _
/-- `K_half` is nonempty. -/
theorem nonempty_K_half : K_half.Nonempty := Set.singleton_nonempty _

/-- Constant sequence of lifted Chvátal–Gomory cuts `(1, 0)` corresponding to $1 \cdot x \le 0$. -/
def w_const : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ liftCut (intVec ![1]) 0
/-- Definitional unfolding of `w_const`. -/
lemma w_const_def : w_const = fun _ ↦ liftCut (intVec ![1]) 0 := rfl
/-- Evaluation of `w_const` at any index `i`. -/
@[simp, grind =] lemma w_const_apply (i : ℕ) : w_const i = liftCut (intVec ![1]) 0 := rfl

/-- Every term of `w_const` belongs to `cgCutSet K_half`. -/
theorem w_const_mem_cgCutSet (i : ℕ) : w_const i ∈ cgCutSet K_half := by
  right; refine ⟨![1], 1 / 2, ?_, ?_⟩
  · rw [supportFun_def, K_half, Set.image_singleton, sSup_singleton, inner_intVec_left]; simp
  · have hf : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    rw [w_const_apply, hf, Int.cast_zero]

/-- No subsequence of `w_const` conically converges to a lifted valid inequality of `K_half`,
showing that conical convergence to a valid inequality requires infinitely many distinct cuts. -/
theorem not_exists_subseq_conicallyConverges_valid_w_const :
    ¬ ∃ (φ : ℕ → ℕ) (r_star : EuclideanSpace ℝ (Fin 1)) (r0_star : ℝ),
        StrictMono φ ∧
        ConicallyConverges (w_const ∘ φ) (liftCut r_star r0_star) ∧
        IsValidInequality K_half r_star r0_star := by
  rintro ⟨φ, r_star, r0_star, _, hconv, hvalid⟩
  have hw_ne : liftCut (intVec ![1]) 0 ≠ (0 : EuclideanSpace ℝ (Fin 2)) := by
    intro h0
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) (congrArg cutNormal h0)
    simp at h1
  have hself : ConicallyConverges (w_const ∘ φ) (liftCut (intVec ![1]) 0) :=
    ⟨hw_ne, fun _ ↦ 1, fun _ ↦ zero_lt_one, by simp [w_const]⟩
  obtain ⟨t, ht_pos, h_eq⟩ := conicallyConverges_unique_ray hconv hself
  rw [← liftCut_smul, mul_zero] at h_eq
  have hr_eq : r_star = t • intVec ![1] := by simpa using congrArg cutNormal h_eq
  have hr0_eq : r0_star = 0 := by simpa using congrArg cutBound h_eq
  have hineq := hvalid (WithLp.toLp 2 ![1 / 2]) rfl
  rw [hr_eq, hr0_eq, real_inner_smul_left, inner_intVec_left] at hineq
  simp only [Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero, Int.cast_one, one_mul] at hineq
  linarith

/-! ### 5. Three-dimensional Motzkin-decomposable set with empty CG closure -/

/-- Three-dimensional Motzkin-decomposable set
$[0, 1] \times [0, 1] \times [1/4, 3/4] + \mathrm{cone}\{(1, \sqrt{2}, 0)\}$ whose Chvátal–Gomory
closure is empty while its recession cone is an irrational ray. -/
def motzkinEmptyCG : Set (EuclideanSpace ℝ (Fin 3)) :=
  {c | c.ofLp 0 ∈ Set.Icc 0 1 ∧ c.ofLp 1 ∈ Set.Icc 0 1 ∧
    c.ofLp 2 ∈ Set.Icc (1 / 4) (3 / 4)} +
  (PointedCone.hull ℝ {WithLp.toLp 2 ![1, Real.sqrt 2, 0]} :
    Set (EuclideanSpace ℝ (Fin 3)))
/-- Definitional unfolding of `motzkinEmptyCG`. -/
lemma motzkinEmptyCG_def :
    motzkinEmptyCG =
      {c | c.ofLp 0 ∈ Set.Icc 0 1 ∧ c.ofLp 1 ∈ Set.Icc 0 1 ∧
        c.ofLp 2 ∈ Set.Icc (1 / 4) (3 / 4)} +
      (PointedCone.hull ℝ {WithLp.toLp 2 ![1, Real.sqrt 2, 0]} :
        Set (EuclideanSpace ℝ (Fin 3))) := rfl

private def motzkinEmptyBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {c | c.ofLp 0 ∈ Set.Icc 0 1 ∧ c.ofLp 1 ∈ Set.Icc 0 1 ∧
    c.ofLp 2 ∈ Set.Icc (1 / 4) (3 / 4)}

private def motzkinEmptyRay : PointedCone ℝ (EuclideanSpace ℝ (Fin 3)) :=
  PointedCone.hull ℝ {WithLp.toLp 2 ![1, Real.sqrt 2, 0]}

private lemma isCompact_motzkinEmptyBox : IsCompact motzkinEmptyBox := by
  have hc0 : Continuous (fun c : EuclideanSpace ℝ (Fin 3) ↦ c.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hc1 : Continuous (fun c : EuclideanSpace ℝ (Fin 3) ↦ c.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hc2 : Continuous (fun c : EuclideanSpace ℝ (Fin 3) ↦ c.ofLp 2) :=
    (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
  have hclosed : IsClosed motzkinEmptyBox :=
    (isClosed_Icc.preimage hc0).inter
      ((isClosed_Icc.preimage hc1).inter (isClosed_Icc.preimage hc2))
  have hbdd : Bornology.IsBounded motzkinEmptyBox := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨3, fun c hc ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    have h0 : ‖c.ofLp 0‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hc.1.1, hc.1.2]
    have h1 : ‖c.ofLp 1‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hc.2.1.1, hc.2.1.2]
    have h2 : ‖c.ofLp 2‖ ^ 2 ≤ 1 := by rw [Real.norm_eq_abs, sq_abs]; nlinarith [hc.2.2.1, hc.2.2.2]
    calc Real.sqrt (‖c.ofLp 0‖ ^ 2 + ‖c.ofLp 1‖ ^ 2 + ‖c.ofLp 2‖ ^ 2)
        ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 3 := Real.sqrt_sq (by norm_num)
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma convex_motzkinEmptyBox : Convex ℝ motzkinEmptyBox := by
  intro x hx y hy a b ha hb hab
  simp only [motzkinEmptyBox, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hx hy ⊢
  exact ⟨⟨by nlinarith [hx.1.1, hy.1.1], by nlinarith [hx.1.2, hy.1.2]⟩,
    ⟨by nlinarith [hx.2.1.1, hy.2.1.1], by nlinarith [hx.2.1.2, hy.2.1.2]⟩,
    ⟨by nlinarith [hx.2.2.1, hy.2.2.1], by nlinarith [hx.2.2.2, hy.2.2.2]⟩⟩

private lemma isClosed_motzkinEmptyRay :
    IsClosed (motzkinEmptyRay : Set (EuclideanSpace ℝ (Fin 3))) :=
  IsPolyhedralCone.isClosed (Submodule.fg_span (Set.finite_singleton _))

/-- `motzkinEmptyCG` is Motzkin-decomposable. -/
theorem isMotzkinDecomposable_motzkinEmptyCG : IsMotzkinDecomposable motzkinEmptyCG :=
  ⟨motzkinEmptyBox, motzkinEmptyRay, isCompact_motzkinEmptyBox, convex_motzkinEmptyBox,
    isClosed_motzkinEmptyRay, rfl⟩
/-- `motzkinEmptyCG` is closed. -/
theorem isClosed_motzkinEmptyCG : IsClosed motzkinEmptyCG :=
  isMotzkinDecomposable_motzkinEmptyCG.isClosed
/-- `motzkinEmptyCG` is convex. -/
theorem convex_motzkinEmptyCG : Convex ℝ motzkinEmptyCG :=
  isMotzkinDecomposable_motzkinEmptyCG.convex

/-- The point $(1/2, 1/2, 1/2)$ lies in the interior of `motzkinEmptyCG`. -/
theorem half_mem_interior_motzkinEmptyCG :
    WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2] ∈ interior motzkinEmptyCG := by
  have hc0 : Continuous (fun c : EuclideanSpace ℝ (Fin 3) ↦ c.ofLp 0) :=
    (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
  have hc1 : Continuous (fun c : EuclideanSpace ℝ (Fin 3) ↦ c.ofLp 1) :=
    (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  have hc2 : Continuous (fun c : EuclideanSpace ℝ (Fin 3) ↦ c.ofLp 2) :=
    (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
  let U : Set (EuclideanSpace ℝ (Fin 3)) :=
    {c | c.ofLp 0 ∈ Set.Ioo 0 1 ∧ c.ofLp 1 ∈ Set.Ioo 0 1 ∧ c.ofLp 2 ∈ Set.Ioo (1 / 4) (3 / 4)}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage hc0).inter ((isOpen_Ioo.preimage hc1).inter (isOpen_Ioo.preimage hc2))
  have hU_sub : U ⊆ motzkinEmptyCG := fun c hc ↦
    Set.mem_add.mpr ⟨c, ⟨⟨hc.1.1.le, hc.1.2.le⟩, ⟨hc.2.1.1.le, hc.2.1.2.le⟩,
      ⟨hc.2.2.1.le, hc.2.2.2.le⟩⟩, 0, motzkinEmptyRay.zero_mem, add_zero c⟩
  rw [mem_interior]
  refine ⟨U, hU_sub, hU_open, ?_⟩
  simp only [U, Set.mem_ofPred_eq, Set.mem_Ioo, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- `motzkinEmptyCG` has nonempty interior. -/
theorem interior_motzkinEmptyCG_nonempty : (interior motzkinEmptyCG).Nonempty :=
  ⟨WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2], half_mem_interior_motzkinEmptyCG⟩

private lemma coord2_mem_Icc_of_mem_motzkinEmptyCG {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ motzkinEmptyCG) : x.ofLp 2 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨c, hc, d, hd, rfl⟩ := Set.mem_add.mp hx
  change d ∈ (ℝ ∙₊ WithLp.toLp 2 ![1, Real.sqrt 2, 0]) at hd
  obtain ⟨t, _, rfl⟩ := PointedCone.mem_hull_singleton.mp hd
  simpa using hc.2.2

private lemma cgHalfspace_pos_inter_neg_motzkinEmptyCG :
    cgHalfspace motzkinEmptyCG ![0, 0, 1] ∩ cgHalfspace motzkinEmptyCG ![0, 0, -1] = ∅ := by
  have hsup_pos : supportFun motzkinEmptyCG (intVec ![0, 0, 1]) ≤ ((3 / 4 : ℝ) : EReal) := by
    rw [supportFun_le_iff]; intro x hx; rw [inner_intVec_fin3, EReal.coe_le_coe_iff]
    simpa using (coord2_mem_Icc_of_mem_motzkinEmptyCG hx).2
  have hsup_neg : supportFun motzkinEmptyCG (intVec ![0, 0, -1]) ≤ ((-1 / 4 : ℝ) : EReal) := by
    rw [supportFun_le_iff]; intro x hx; rw [inner_intVec_fin3, EReal.coe_le_coe_iff]
    have hx2 := (coord2_mem_Icc_of_mem_motzkinEmptyCG hx).1
    simp only [Fin.isValue, Matrix.cons_val_zero, Int.cast_zero, zero_mul, Matrix.cons_val_one,
      add_zero, Matrix.cons_val, Int.cast_neg, Int.cast_one, zero_add]
    linarith
  have hfl_pos : erealFloor (supportFun motzkinEmptyCG (intVec ![0, 0, 1])) ≤ (0 : EReal) := by
    have hf : ⌊(3 / 4 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    simpa [erealFloor_coe, hf] using erealFloor_mono hsup_pos
  have hfl_neg :
      erealFloor (supportFun motzkinEmptyCG (intVec ![0, 0, -1])) ≤ ((-1 : ℝ) : EReal) := by
    have hf : ⌊(-1 / 4 : ℝ)⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    simpa [erealFloor_coe, hf] using erealFloor_mono hsup_neg
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hx_pos, hx_neg⟩
  rw [cgHalfspace_def, Set.mem_ofPred_eq] at hx_pos hx_neg
  have h1 : (⟪intVec ![0, 0, 1], x⟫_ℝ : EReal) ≤ ((0 : ℝ) : EReal) := hx_pos.trans hfl_pos
  have h2 : (⟪intVec ![0, 0, -1], x⟫_ℝ : EReal) ≤ ((-1 : ℝ) : EReal) := hx_neg.trans hfl_neg
  rw [EReal.coe_le_coe_iff, inner_intVec_fin3] at h1 h2
  simp only [Fin.isValue, Matrix.cons_val_zero, Int.cast_zero, zero_mul, Matrix.cons_val_one,
    add_zero, Matrix.cons_val, Int.cast_one, one_mul, zero_add] at h1
  simp only [Fin.isValue, Matrix.cons_val_zero, Int.cast_zero, zero_mul, Matrix.cons_val_one,
    add_zero, Matrix.cons_val, Int.cast_neg, Int.cast_one, zero_add] at h2
  linarith

/-- The Chvátal–Gomory closure of `motzkinEmptyCG` is empty. -/
theorem cgClosure_motzkinEmptyCG_eq_empty : cgClosure motzkinEmptyCG = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; intro x hx
  have hmem : x ∈ cgHalfspace motzkinEmptyCG ![0, 0, 1] ∩
      cgHalfspace motzkinEmptyCG ![0, 0, -1] :=
    ⟨Set.mem_iInter.mp hx.2 ![0, 0, 1], Set.mem_iInter.mp hx.2 ![0, 0, -1]⟩
  rwa [cgHalfspace_pos_inter_neg_motzkinEmptyCG] at hmem

/-- The Chvátal–Gomory closure of `motzkinEmptyCG` is finitely generated. -/
theorem isCGFinitelyGenerated_motzkinEmptyCG : IsCGFinitelyGenerated motzkinEmptyCG := by
  classical
  refine ⟨{![0, 0, 1], ![0, 0, -1]}, ?_⟩
  rw [cgClosure_motzkinEmptyCG_eq_empty, Eq.comm]; ext x
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter, forall_eq_or_imp, forall_eq,
    Set.mem_empty_iff_false, iff_false]
  intro hx
  have hmem : x ∈ cgHalfspace motzkinEmptyCG ![0, 0, 1] ∩
      cgHalfspace motzkinEmptyCG ![0, 0, -1] := hx
  rwa [cgHalfspace_pos_inter_neg_motzkinEmptyCG] at hmem

/-- The Chvátal–Gomory closure of `motzkinEmptyCG` is a rational polyhedron (`∅`). -/
theorem isRationalPolyhedron_cgClosure_motzkinEmptyCG :
    IsRationalPolyhedron (cgClosure motzkinEmptyCG) := by
  rw [cgClosure_motzkinEmptyCG_eq_empty]; exact IsRationalPolyhedron.empty

private lemma recessionCone_motzkinEmptyCG_eq :
    Set.recessionCone ℝ motzkinEmptyCG = motzkinEmptyRay := by
  have hbox_ne : motzkinEmptyBox.Nonempty := by
    refine ⟨WithLp.toLp 2 ![1 / 2, 1 / 2, 1 / 2], ?_⟩
    simp only [motzkinEmptyBox, Set.mem_ofPred_eq, Set.mem_Icc, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact SetLike.ext'
    (recessionCone_compact_add_closedCone isCompact_motzkinEmptyBox hbox_ne
      isClosed_motzkinEmptyRay)

/-- Because `cgClosure motzkinEmptyCG = ∅`, the recession cones of `cgClosure motzkinEmptyCG` and
`motzkinEmptyCG` are distinct. -/
theorem recessionCone_motzkinEmptyCG_ne :
    Set.recessionCone ℝ (cgClosure motzkinEmptyCG) ≠ Set.recessionCone ℝ motzkinEmptyCG := by
  intro hEq
  have he2_in : WithLp.toLp 2 ![0, 0, 1] ∈ Set.recessionCone ℝ (cgClosure motzkinEmptyCG) := by
    rw [cgClosure_motzkinEmptyCG_eq_empty, Set.mem_recessionCone]
    intro _ hx; exact False.elim hx
  rw [hEq, recessionCone_motzkinEmptyCG_eq] at he2_in
  change WithLp.toLp 2 ![0, 0, 1] ∈ (ℝ ∙₊ WithLp.toLp 2 ![1, Real.sqrt 2, 0]) at he2_in
  obtain ⟨t, _, ht⟩ := PointedCone.mem_hull_singleton.mp he2_in
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) ht
  simp at h2

/-- The recession cone of `motzkinEmptyCG` is not a rational polyhedral cone, even though
`motzkinEmptyCG` is Motzkin-decomposable and `cgClosure motzkinEmptyCG` is finitely generated. -/
theorem not_isRationalPolyhedralCone_recessionCone_motzkinEmptyCG :
    ¬ IsRationalPolyhedralCone (Set.recessionCone ℝ motzkinEmptyCG) := by
  rw [recessionCone_motzkinEmptyCG_eq, isRationalPolyhedralCone_iff_int_generators]
  rintro ⟨R, hR_int, hR_eq⟩
  have hR_zero : (R : Set (EuclideanSpace ℝ (Fin 3))) ⊆ {0} := by
    intro r hr
    obtain ⟨z, rfl⟩ := hR_int hr
    have hz_ray : intVec z ∈ motzkinEmptyRay := hR_eq ▸ PointedCone.subset_hull hr
    change intVec z ∈ (ℝ ∙₊ WithLp.toLp 2 ![1, Real.sqrt 2, 0]) at hz_ray
    obtain ⟨t, _, ht⟩ := PointedCone.mem_hull_singleton.mp hz_ray
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) ht
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) ht
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) ht
    simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul, intVec_ofLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero] at h0 h1 h2
    have hmul : (z 0 : ℝ) * Real.sqrt 2 = (z 1 : ℝ) := by rw [← h0, h1]
    obtain ⟨hz0, hz1⟩ := int_eq_zero_of_mul_sqrt_two_eq hmul
    have hz2 : z 2 = 0 := Int.cast_eq_zero.mp h2.symm
    have hz_eq : z = 0 := by ext i; fin_cases i <;> assumption
    simp [hz_eq]
  have hhull_bot : PointedCone.hull ℝ (R : Set (EuclideanSpace ℝ (Fin 3))) = ⊥ :=
    le_bot_iff.mp (Submodule.span_le.mpr hR_zero)
  have hv_mem : WithLp.toLp 2 ![1, Real.sqrt 2, 0] ∈ motzkinEmptyRay :=
    PointedCone.subset_hull rfl
  rw [← hR_eq, hhull_bot] at hv_mem
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hv_mem
  simp at h0

end Papers.arxiv_2106_00295
