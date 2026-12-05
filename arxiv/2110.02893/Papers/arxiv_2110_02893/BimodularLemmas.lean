module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Henk, Stefan Kuhlmann, Robert
   Weismantel, "On Lattice Width of Lattice-Free Polyhedra and Height of Hilbert Bases",
   arXiv:2110.02893, https://arxiv.org/abs/2110.02893, DOI: https://doi.org/10.1137/21m145416x.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.IntegerProgramming.NormalizedHilbertHeight
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2110_02893.Defs

import PaperLib.Optimization.IntegerProgramming.IntegerHull.Meyer
import PaperLib.Optimization.IntegerProgramming.IntegerHull.MinkowskiWeyl
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Bimodular Cone Lemmas and Integer-Hull Structure

Formalization of Lemmas 3.2, 3.3 (`\label{bimodlemma2}`, repaired for
distinct rays alongside an equal-ray counterexample), and 3.4
from Section 3.2 of Henk–Kuhlmann–Weismantel (`arXiv:2110.02893`, *SIAM J. Discrete Math.* 2022)
under standard Lean axioms.

## Main declarations

- `norm_mulVec_pos_of_mem_normalizedRayGens`, `norm_mulVec_le_maxFullColMinor`,
  `mem_primitiveRayGens_of_mem_normalizedRayGens_of_intVecGcd_eq_one`,
  `mem_convexHull_insert_zero_of_isTrivialHilbertElem`, `exists_extremePoint_of_injective_le`:
  reusable support lemmas for normalized ray norms, trivial Hilbert elements, and extreme points.
- `hilbert_coeff_le_inv_gcd_sub_inv_norm`: Lemma 3.2, bounding conic
  coefficients of normalized extreme-ray generators in a nontrivial Hilbert basis element.
- `isTrivialHilbertElem_of_maxFullColMinor_eq_one`, `coneSatisfiesSHC_of_maxFullColMinor_eq_one`:
  immediate `Δ = 1` corollaries showing all Hilbert basis elements are trivial and `SHC` holds.
- `intVecGcd_eq_one_of_pos_coeff_maxFullColMinor_le_three`: immediate `Δ ∈ {2, 3}` corollary
  showing positively weighted normalized generators are primitive.
- `two_ray_coeff_ge_inv_norm`: repaired Lemma 3.3 for distinct rays
  `u₁ ≠ u₂`.
- `lemma3_3_equal_rays_counterexample`: explicit `2 × 2` bimodular witness showing
  Lemma 3.3 fails when `u₁ = u₂`.
- `integerHull_eq_vadd_of_extremePoints_eq_singleton`: Lemma 3.4,
  showing a shifted cone whose integer hull has a unique vertex `z` equals `z +ᵥ C`.
-/

public section

namespace Papers.arxiv_2110_02893

open scoped Matrix Pointwise

/-! ### Helper lemmas for normalized generators, trivial elements, and extreme points -/

section Helpers

private lemma mulVec_intCast_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (v : Fin n → ℤ) (i : Fin m) :
    ((A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (v j : ℝ)) i = ((A *ᵥ v) i : ℝ) := by
  simp [Matrix.mulVec, dotProduct]

private lemma mulVecLin_injective_of_rank {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) :
    Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVecLin :=
  (Matrix.rank_eq_card_iff_mulVec_injective (A.map (Int.cast : ℤ → ℝ))).mp
    (hr.trans (Fintype.card_fin n).symm)

private lemma isExtreme_argmin_set {n : ℕ} (Q : Set (Fin n → ℝ)) (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    {m : ℝ} (hm : ∀ y ∈ Q, m ≤ φ y) :
    IsExtreme ℝ Q {y ∈ Q | φ y = m} := by
  refine ⟨Set.sep_subset _ _, fun y₁ hy₁ y₂ hy₂ y hyF hopen ↦ ?_⟩
  rcases hopen with ⟨a, b_coef, ha, hb, hab, rfl⟩
  have h1 : m ≤ φ y₁ := hm y₁ hy₁
  have h2 : m ≤ φ y₂ := hm y₂ hy₂
  have hlin : φ (a • y₁ + b_coef • y₂) = a * φ y₁ + b_coef * φ y₂ := by
    simp [map_add, map_smul, smul_eq_mul]
  have hcalc : a * φ y₁ + b_coef * φ y₂ = m := hlin ▸ hyF.2
  have h1_eq : φ y₁ = m := by
    by_contra hne
    have hlt : m < φ y₁ := lt_of_le_of_ne h1 (Ne.symm hne)
    have ha_lt : a * m < a * φ y₁ := mul_lt_mul_of_pos_left hlt ha
    have hb_le : b_coef * m ≤ b_coef * φ y₂ := mul_le_mul_of_nonneg_left h2 hb.le
    linarith [show a * m + b_coef * m = m by rw [← add_mul, hab, one_mul]]
  exact ⟨hy₁, h1_eq⟩

/-- Under full column rank, every normalized extreme-ray generator has strictly positive
`ℓ^∞` image norm `‖A_R *ᵥ u_R‖`. -/
lemma norm_mulVec_pos_of_mem_normalizedRayGens {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n) {u : Fin n → ℤ}
    (hu : u ∈ A.normalizedRayGens) :
    0 < ‖(A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (u j : ℝ)‖ := by
  rw [norm_pos_iff]
  intro h0
  have hinj := mulVecLin_injective_of_rank hr
  have huR0 : (fun j ↦ (u j : ℝ)) = 0 := hinj (by simpa [Matrix.mulVecLin_apply] using h0)
  exact Matrix.ne_zero_of_mem_normalizedRayGens hu
    (funext fun j ↦ Int.cast_injective (α := ℝ) (by simpa using congrFun huR0 j))

/-- For any normalized extreme-ray generator `u`, `‖A_R *ᵥ u_R‖ ≤ A.maxFullColMinor`. -/
lemma norm_mulVec_le_maxFullColMinor {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {u : Fin n → ℤ} (hu : u ∈ A.normalizedRayGens) :
    ‖(A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (u j : ℝ)‖ ≤ (A.maxFullColMinor : ℝ) := by
  refine (pi_norm_le_iff_of_nonneg (Int.cast_nonneg (Matrix.maxFullColMinor_nonneg A))).mpr ?_
  intro k
  obtain ⟨hk_nn, hk_le, _, _⟩ := Matrix.mulVec_mem_normalizedRayGens_bounds hu k
  rw [mulVec_intCast_apply, Real.norm_eq_abs, abs_of_nonneg (Int.cast_nonneg hk_nn)]
  exact Int.cast_le.mpr hk_le

/-- A normalized extreme-ray generator with coordinate gcd `1` is primitive. -/
lemma mem_primitiveRayGens_of_mem_normalizedRayGens_of_intVecGcd_eq_one {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {u : Fin n → ℤ} (hu : u ∈ A.normalizedRayGens)
    (hgcd : Matrix.intVecGcd u = 1) : u ∈ A.primitiveRayGens := by
  rw [Matrix.mem_primitiveRayGens_iff]
  refine ⟨Matrix.isPrimitiveIntVec_iff.mpr hgcd, ?_⟩
  obtain ⟨r, hr, rfl⟩ := Matrix.mem_normalizedRayGens_iff.mp hu
  have hs_pos : (0 : ℝ) < (A.rayScaleFactor r : ℝ) :=
    Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr)
  have hcast : (fun j ↦ (((A.rayScaleFactor r : ℤ) • r) j : ℝ)) =
      (A.rayScaleFactor r : ℝ) • fun j ↦ (r j : ℝ) := by
    ext j; simp
  rw [hcast]
  exact (PointedCone.isExtremalRayGen_smul_iff hs_pos).mpr
    (Matrix.mem_primitiveRayGens_iff.mp hr).2

/-- Every trivial Hilbert basis element lies in `convexHull ℝ (insert 0 A.normalizedRayGensReal)`.
-/
lemma mem_convexHull_insert_zero_of_isTrivialHilbertElem {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ} {h : Fin n → ℝ}
    (hh : h ∈ Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin n)))
    (htriv : IsTrivialHilbertElem A h) :
    h ∈ convexHull ℝ (insert (0 : Fin n → ℝ) A.normalizedRayGensReal) := by
  obtain ⟨hh_ne, _, hh_lat, hh_irr⟩ :=
    Optimization.isHilbertBasisElem_iff.mp (Optimization.mem_coneHilbertBasis_iff.mp hh)
  obtain ⟨h_int, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hh_lat
  have hh_int_ne : h_int ≠ 0 := fun h0 ↦ hh_ne (by ext j; simp [h0])
  obtain ⟨r, hr_prim, c, hc_pos, hcr⟩ :=
    Matrix.exists_mem_primitiveRayGens_smul_eq (isTrivialHilbertElem_def A _ ▸ htriv)
  set g : ℕ := Matrix.intVecGcd h_int
  have hg_pos : 0 < g := Matrix.intVecGcd_pos_iff.mpr hh_int_ne
  obtain ⟨hh_prim, hg_smul⟩ := Matrix.div_intVecGcd_isPrimitiveIntVec hh_int_ne
  let h_prim : Fin n → ℤ := fun j ↦ h_int j / (Matrix.intVecGcd h_int : ℤ)
  have hcast_eq : (fun j ↦ (h_prim j : ℝ)) = (c / (g : ℝ)) • fun j ↦ (r j : ℝ) := by
    ext j
    have hj := congrFun hcr j
    have hg_j : (h_int j : ℝ) = (g : ℝ) * (h_prim j : ℝ) := by
      have h1 := congrFun hg_smul j
      simp only [Pi.smul_apply, smul_eq_mul] at h1
      exact_mod_cast h1.symm
    simp only [Pi.intCastAddMonoidHom_apply] at hj
    rw [hg_j] at hj
    simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    field_simp [hgR]
    linarith
  obtain ⟨_, hr_eq⟩ := Matrix.IsPrimitiveIntVec.eq_of_real_smul hh_prim
    (Matrix.mem_primitiveRayGens_iff.mp hr_prim).1
    (div_pos hc_pos (Nat.cast_pos.mpr hg_pos)) hcast_eq
  have hh_eq_r : Pi.intCastAddMonoidHom (Fin n) h_int = fun j ↦ (r j : ℝ) := by
    by_cases hg1 : g = 1
    · ext j
      have h1 := congrFun hg_smul j
      have h2 := congrFun hr_eq j
      simp only [g, hg1, Nat.cast_one, one_smul] at h1 h2
      simp only [Pi.intCastAddMonoidHom_apply]
      exact congrArg (Int.cast : ℤ → ℝ) (h1.symm.trans h2)
    · exfalso
      have hg2 : 2 ≤ g := by omega
      let rR : Fin n → ℝ := fun j ↦ (r j : ℝ)
      let rem : Fin n → ℝ := ((g - 1 : ℕ) : ℝ) • rR
      have hrR_C : rR ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
        rw [Matrix.nonnegCone_def]; exact (Matrix.mem_primitiveRayGens_iff.mp hr_prim).2.mem
      have hrem_C : rem ∈ (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
        rw [Matrix.nonnegCone_def]
        exact (A.map (Int.cast : ℤ → ℝ)).nonnegPointedCone.smul_mem (Nat.cast_nonneg _)
          (Matrix.mem_primitiveRayGens_iff.mp hr_prim).2.mem
      have hrR_lat : rR ∈ Optimization.intLatticeReal (Fin n) :=
        Optimization.mem_intLatticeReal_iff.mpr ⟨r, rfl⟩
      have hrem_lat : rem ∈ Optimization.intLatticeReal (Fin n) := by
        refine Optimization.mem_intLatticeReal_iff.mpr ⟨((g - 1 : ℕ) : ℤ) • r, ?_⟩
        ext j; simp [rem, rR]
      have hsplit : Pi.intCastAddMonoidHom (Fin n) h_int = rR + rem := by
        ext j
        have h1 := congrFun hg_smul j
        have h2 := congrFun hr_eq j
        simp only [Pi.smul_apply, smul_eq_mul] at h1
        have h3 : (h_int j : ℝ) = (g : ℝ) * (r j : ℝ) := by
          rw [← h2]; exact_mod_cast h1.symm
        simp only [Pi.intCastAddMonoidHom_apply, Pi.add_apply, rem, rR, Pi.smul_apply,
          smul_eq_mul, Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
        linarith
      rcases hh_irr rR rem hrR_C hrR_lat hrem_C hrem_lat hsplit with hr0 | hrem0
      · exact (Matrix.mem_primitiveRayGens_iff.mp hr_prim).2.ne_zero hr0
      · have hne_g : ((g - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact (Matrix.mem_primitiveRayGens_iff.mp hr_prim).2.ne_zero
          ((smul_eq_zero.mp hrem0).resolve_left hne_g)
  let s : ℕ := A.rayScaleFactor r
  have hs_pos : 0 < s := Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr_prim
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs_pos
  let u : Fin n → ℤ := (s : ℤ) • r
  have hu_mem : (fun j ↦ (u j : ℝ)) ∈ convexHull ℝ
      (insert (0 : Fin n → ℝ) A.normalizedRayGensReal) :=
    subset_convexHull ℝ _ (Set.mem_insert_of_mem 0
      (Matrix.mem_normalizedRayGensReal_iff.mpr ⟨u,
        Matrix.mem_normalizedRayGens_iff.mpr ⟨r, hr_prim, rfl⟩, rfl⟩))
  have h0_mem : (0 : Fin n → ℝ) ∈ convexHull ℝ
      (insert (0 : Fin n → ℝ) A.normalizedRayGensReal) :=
    subset_convexHull ℝ _ (Set.mem_insert _ _)
  have hcomb : Pi.intCastAddMonoidHom (Fin n) h_int =
      (1 - (s : ℝ)⁻¹) • (0 : Fin n → ℝ) + (s : ℝ)⁻¹ • (fun j ↦ (u j : ℝ)) := by
    rw [hh_eq_r, smul_zero, zero_add]
    ext j
    simp only [u, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have hsR : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
    field_simp [hsR]
  rw [hcomb]
  refine (convex_convexHull ℝ _) h0_mem hu_mem ?_ (inv_nonneg.mpr (Nat.cast_nonneg s)) (by ring)
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hs_ge1)

/-- Any nonempty closed set `Q ⊆ (Fin n → ℝ)` bounded above along an injective linear map
`T : (Fin n → ℝ) →ₗ[ℝ] (ι → ℝ)` (`[Finite ι]`) possesses at least one extreme point. -/
lemma exists_extremePoint_of_injective_le {n : ℕ} {ι : Type*} [Finite ι]
    {Q : Set (Fin n → ℝ)} (hclosed : IsClosed Q)
    {T : (Fin n → ℝ) →ₗ[ℝ] (ι → ℝ)} (hinj : Function.Injective T)
    {b : ι → ℝ} (hle : ∀ y ∈ Q, T y ≤ b) {y₀ : Fin n → ℝ} (hy₀ : y₀ ∈ Q) :
    (Set.extremePoints ℝ Q).Nonempty := by
  let _ := Fintype.ofFinite ι
  let ψ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ i : ι, (-T y i)
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]; ring
      map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
  let g : (Fin n → ℝ) → ℝ := fun y ↦ (∑ i : ι, b i) + ψ y
  have hg_eq : ∀ y : Fin n → ℝ, g y = ∑ i : ι, (b i - T y i) := fun y ↦ by
    simp [g, ψ, sub_eq_add_neg, Finset.sum_add_distrib]
  have hψ_cont : Continuous ψ := (LinearMap.toContinuousLinearMap ψ).continuous
  have hg_cont : Continuous g := continuous_const.add hψ_cont
  have hg_nn : ∀ y ∈ Q, 0 ≤ g y := fun y hy ↦ by
    rw [hg_eq]; exact Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hle y hy i)
  let S : Set (Fin n → ℝ) := {y ∈ Q | g y ≤ g y₀}
  have hS_closed : IsClosed S := hclosed.inter (isClosed_le hg_cont continuous_const)
  have hker : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  obtain ⟨K, _, hK⟩ := LinearMap.exists_antilipschitzWith T hker
  have hS_bdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨(K : ℝ) * (‖b‖ + g y₀), fun y hy ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hTy_norm : ‖T y‖ ≤ ‖b‖ + g y₀ := by
      refine (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg b) (hg_nn y₀ hy₀))).mpr fun i ↦ ?_
      have hi_nn : 0 ≤ b i - T y i := sub_nonneg.mpr (hle y hy.1 i)
      have hi_le : b i - T y i ≤ g y := by
        rw [hg_eq]
        exact Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr (hle y hy.1 j)) (Finset.mem_univ i)
      have hbi : |b i| ≤ ‖b‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm b i
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [neg_abs_le (b i), le_abs_self (b i), hy.2]
    have hdist := hK.le_mul_dist y 0
    simp only [dist_zero_right, map_zero] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left hTy_norm K.2)
  have hS_comp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  obtain ⟨y_min, hy_min_S, hy_min⟩ :=
    hS_comp.exists_isMinOn ⟨y₀, hy₀, le_rfl⟩ hg_cont.continuousOn
  have hg_min_all : ∀ y ∈ Q, g y_min ≤ g y := fun y hy ↦ by
    by_cases hyS : y ∈ S
    · exact hy_min hyS
    · have hgt : g y₀ < g y := lt_of_not_ge fun hle_y ↦ hyS ⟨hy, hle_y⟩
      exact hy_min_S.2.trans hgt.le
  let F : Set (Fin n → ℝ) := {y ∈ Q | ψ y = ψ y_min}
  have hF_sub_S : F ⊆ S := fun y ⟨hyQ, hy_eq⟩ ↦
    ⟨hyQ, by simpa [g, hy_eq] using hy_min_S.2⟩
  have hF_closed : IsClosed F := hclosed.inter (isClosed_eq hψ_cont continuous_const)
  have hF_comp : IsCompact F := hS_comp.of_isClosed_subset hF_closed hF_sub_S
  have hF_ext : IsExtreme ℝ Q F :=
    isExtreme_argmin_set Q ψ fun y hy ↦ by have := hg_min_all y hy; dsimp [g] at this; linarith
  obtain ⟨z, hzF⟩ := hF_comp.extremePoints_nonempty ⟨y_min, hy_min_S.1, rfl⟩
  exact ⟨z, hF_ext.extremePoints_subset_extremePoints hzF⟩

end Helpers

/-! ### Lemma 3.2 and immediate corollaries -/

section Lemma32

/-- **Lemma 3.2** (`\label{bimodlemma1}`, L836–870): in any non-negative conic representation
`h = ∑ i, w i • u i` of a nontrivial Hilbert basis element `h` by normalized extreme-ray
generators `u i ∈ A.normalizedRayGens`, every coefficient satisfies
`w i ≤ (gcd(u i))⁻¹ - ‖A_R *ᵥ u i_R‖⁻¹ ≤ (gcd(u i))⁻¹ - Δ(A)⁻¹`. -/
theorem hilbert_coeff_le_inv_gcd_sub_inv_norm {m n t : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    {h : Fin n → ℝ}
    (hh : IsNontrivialHilbertElem A (intLattice n) h)
    {u : Fin t → Fin n → ℤ}
    (hu : ∀ i : Fin t, u i ∈ A.normalizedRayGens)
    {w : Fin t → ℝ}
    (hw : ∀ i : Fin t, 0 ≤ w i)
    (hsum : ∑ i : Fin t, w i • (fun j ↦ (u i j : ℝ)) = h)
    (i : Fin t) :
    0 < ‖(A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (u i j : ℝ)‖ ∧
      w i ≤ (Matrix.intVecGcd (u i) : ℝ)⁻¹ -
        ‖(A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (u i j : ℝ)‖⁻¹ ∧
      w i ≤ (Matrix.intVecGcd (u i) : ℝ)⁻¹ - (A.maxFullColMinor : ℝ)⁻¹ := by
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let v_i : Fin n → ℝ := fun j ↦ (u i j : ℝ)
  have hN_pos : 0 < ‖A_R *ᵥ v_i‖ := norm_mulVec_pos_of_mem_normalizedRayGens hr (hu i)
  have hsecond : w i ≤ (Matrix.intVecGcd (u i) : ℝ)⁻¹ - ‖A_R *ᵥ v_i‖⁻¹ := by
    obtain ⟨hh_hb, hh_not_triv⟩ := (isNontrivialHilbertElem_def A (intLattice n) h).mp hh
    obtain ⟨_, _, hh_lat, hh_irr⟩ := Optimization.isHilbertBasisElem_iff.mp hh_hb
    obtain ⟨h_int, rfl⟩ := mem_intLattice_iff.mp hh_lat
    have hu_ne : u i ≠ 0 := Matrix.ne_zero_of_mem_normalizedRayGens (hu i)
    let g : ℕ := Matrix.intVecGcd (u i)
    have hg_pos : 0 < g := Matrix.intVecGcd_pos_iff.mpr hu_ne
    have hgR_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    obtain ⟨hu_tilde_prim, hg_smul⟩ := Matrix.div_intVecGcd_isPrimitiveIntVec hu_ne
    let u_tilde : Fin n → ℤ := fun j ↦ u i j / (g : ℤ)
    let u_tilde_R : Fin n → ℝ := fun j ↦ (u_tilde j : ℝ)
    have hv_eq_smul : v_i = (g : ℝ) • u_tilde_R := by
      ext j
      have hj := congrFun hg_smul j
      simp only [Pi.smul_apply, smul_eq_mul] at hj
      simp only [v_i, Pi.smul_apply, smul_eq_mul, u_tilde_R, u_tilde]
      exact_mod_cast hj.symm
    have hAu_tilde_nn : ∀ k : Fin m, 0 ≤ (A *ᵥ u_tilde) k := fun k ↦ by
      have hk := (Matrix.mulVec_mem_normalizedRayGens_bounds (hu i) k).1
      rw [← hg_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at hk
      exact nonneg_of_mul_nonneg_right hk (Nat.cast_pos.mpr hg_pos)
    have hex_k : ∃ k₀ : Fin m, (A *ᵥ h_int) k₀ < (A *ᵥ u_tilde) k₀ := by
      by_contra! hall
      have hu_tilde_C : u_tilde_R ∈ A_R.nonnegCone := by
        rw [Matrix.mem_nonnegCone_iff]
        intro k
        rw [mulVec_intCast_apply]
        exact Int.cast_nonneg (hAu_tilde_nn k)
      have hsub_C : Pi.intCastAddMonoidHom (Fin n) h_int - u_tilde_R ∈ A_R.nonnegCone := by
        rw [Matrix.mem_nonnegCone_iff]
        intro k
        change 0 ≤ (A_R *ᵥ (Pi.intCastAddMonoidHom (Fin n) h_int - u_tilde_R)) k
        have hcast_h : (A_R *ᵥ Pi.intCastAddMonoidHom (Fin n) h_int) k = ((A *ᵥ h_int) k : ℝ) :=
          mulVec_intCast_apply A h_int k
        rw [Matrix.mulVec_sub, Pi.sub_apply, sub_nonneg, hcast_h, mulVec_intCast_apply]
        exact Int.cast_le.mpr (hall k)
      have hu_tilde_lat : u_tilde_R ∈ intLattice n := by
        rw [intLattice_def]
        exact Optimization.mem_intLatticeReal_iff.mpr ⟨u_tilde, rfl⟩
      have hsub_lat : Pi.intCastAddMonoidHom (Fin n) h_int - u_tilde_R ∈ intLattice n :=
        (intLattice n).sub_mem hh_lat hu_tilde_lat
      rcases hh_irr u_tilde_R (Pi.intCastAddMonoidHom (Fin n) h_int - u_tilde_R)
          hu_tilde_C hu_tilde_lat hsub_C hsub_lat (add_sub_cancel _ _).symm with h0 | hsub0
      · exact hu_tilde_prim.ne_zero (funext fun j ↦ Int.cast_injective (α := ℝ)
          (by simpa [u_tilde_R, u_tilde] using congrFun h0 j))
      · have hh_eq : Pi.intCastAddMonoidHom (Fin n) h_int = u_tilde_R :=
          sub_eq_zero.mp hsub0
        obtain ⟨r, hr_prim, hr_eq⟩ := Matrix.mem_normalizedRayGens_iff.mp (hu i)
        have hs_pos : (0 : ℝ) < (A.rayScaleFactor r : ℝ) :=
          Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr_prim)
        have hv_ext : A_R.nonnegPointedCone.IsExtremalRayGen v_i := by
          have hv_cast : v_i = (A.rayScaleFactor r : ℝ) • fun j ↦ (r j : ℝ) := by
            ext j
            have hj := congrFun hr_eq j
            simp only [v_i, Pi.smul_apply, smul_eq_mul] at hj ⊢
            exact_mod_cast hj.symm
          rw [hv_cast]
          exact (PointedCone.isExtremalRayGen_smul_iff hs_pos).mpr
            (Matrix.mem_primitiveRayGens_iff.mp hr_prim).2
        have hu_tilde_ext : A_R.nonnegPointedCone.IsExtremalRayGen u_tilde_R :=
          (PointedCone.isExtremalRayGen_smul_iff hgR_pos).mp (hv_eq_smul ▸ hv_ext)
        exact hh_not_triv (hh_eq ▸ (isTrivialHilbertElem_def A u_tilde_R).mpr hu_tilde_ext)
    obtain ⟨k₀, hk₀⟩ := hex_k
    have hAh_ge : (g : ℝ) * w i * ((A *ᵥ u_tilde) k₀ : ℝ) ≤ ((A *ᵥ h_int) k₀ : ℝ) := by
      have hsum_k : (A_R *ᵥ Pi.intCastAddMonoidHom (Fin n) h_int) k₀ =
          ∑ j : Fin t, w j * (A_R *ᵥ fun c ↦ (u j c : ℝ)) k₀ := by
        rw [← hsum, Matrix.mulVec_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin t)),
          0 ≤ w j * (A_R *ᵥ fun c ↦ (u j c : ℝ)) k₀ := fun j _ ↦ by
        refine mul_nonneg (hw j) ?_
        rw [mulVec_intCast_apply]
        exact Int.cast_nonneg (Matrix.mulVec_mem_normalizedRayGens_bounds (hu j) k₀).1
      have hsingle := Finset.single_le_sum hterm_nn (Finset.mem_univ i)
      have hvi_k : (A_R *ᵥ fun c ↦ (u i c : ℝ)) k₀ = (g : ℝ) * ((A *ᵥ u_tilde) k₀ : ℝ) := by
        change (A_R *ᵥ v_i) k₀ = _
        rw [hv_eq_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec_intCast_apply]
      have hcast_h : (A_R *ᵥ Pi.intCastAddMonoidHom (Fin n) h_int) k₀ = ((A *ᵥ h_int) k₀ : ℝ) :=
        mulVec_intCast_apply A h_int k₀
      rw [← hsum_k, hcast_h, hvi_k] at hsingle
      linarith
    have hlt_R : ((A *ᵥ h_int) k₀ : ℝ) ≤ ((A *ᵥ u_tilde) k₀ : ℝ) - 1 := by
      exact_mod_cast (by omega : (A *ᵥ h_int) k₀ ≤ (A *ᵥ u_tilde) k₀ - 1)
    have ha_pos : (0 : ℝ) < ((A *ᵥ u_tilde) k₀ : ℝ) := by
      have ha_nn : (0 : ℝ) ≤ ((A *ᵥ u_tilde) k₀ : ℝ) := Int.cast_nonneg (hAu_tilde_nn k₀)
      by_contra hle0
      have ha0 : ((A *ᵥ u_tilde) k₀ : ℝ) = 0 := le_antisymm (not_lt.mp hle0) ha_nn
      rw [ha0] at hAh_ge hlt_R
      linarith
    let N_tilde : ℝ := ‖A_R *ᵥ u_tilde_R‖
    have hN_eq : ‖A_R *ᵥ v_i‖ = (g : ℝ) * N_tilde := by
      rw [hv_eq_smul, Matrix.mulVec_smul, norm_smul, Real.norm_of_nonneg hgR_pos.le]
    have ha_le_Ntilde : ((A *ᵥ u_tilde) k₀ : ℝ) ≤ N_tilde := by
      have h1 := norm_le_pi_norm (A_R *ᵥ u_tilde_R) k₀
      rw [mulVec_intCast_apply, Real.norm_eq_abs, abs_of_nonneg ha_pos.le] at h1
      exact h1
    have hcoeff_nn : 0 ≤ 1 - (g : ℝ) * w i := by
      by_contra hneg
      have hgt1 : 1 < (g : ℝ) * w i := by linarith
      nlinarith
    have hstep1 : 1 ≤ (1 - (g : ℝ) * w i) * N_tilde := by
      have h1 : 1 ≤ (1 - (g : ℝ) * w i) * ((A *ᵥ u_tilde) k₀ : ℝ) := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left ha_le_Ntilde hcoeff_nn)
    have hstep2 : 1 ≤ ((g : ℝ)⁻¹ - w i) * ‖A_R *ᵥ v_i‖ := by
      rw [hN_eq]
      have hgR_ne : (g : ℝ) ≠ 0 := hgR_pos.ne'
      have heq : ((g : ℝ)⁻¹ - w i) * ((g : ℝ) * N_tilde) = (1 - (g : ℝ) * w i) * N_tilde := by
        field_simp [hgR_ne]
      linarith
    have hinv_le : ‖A_R *ᵥ v_i‖⁻¹ ≤ (g : ℝ)⁻¹ - w i := (inv_le_iff_one_le_mul₀ hN_pos).mpr hstep2
    linarith
  refine ⟨hN_pos, hsecond, ?_⟩
  have hN_le : ‖A_R *ᵥ v_i‖ ≤ (A.maxFullColMinor : ℝ) := norm_mulVec_le_maxFullColMinor (hu i)
  have hinv := inv_anti₀ hN_pos hN_le
  linarith

/-- **Immediate `Δ = 1` corollary of Lemma 3.2** (L871): if `A` has full column rank and
`A.maxFullColMinor = 1`, then every Hilbert basis element of `(C(A), ℤ^n)` is trivial. -/
theorem isTrivialHilbertElem_of_maxFullColMinor_eq_one {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hmax : A.maxFullColMinor = 1)
    {h : Fin n → ℝ}
    (hh : h ∈ Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin n))) :
    IsTrivialHilbertElem A h := by
  by_contra hnot
  have hnontriv : IsNontrivialHilbertElem A (intLattice n) h := by
    rw [isNontrivialHilbertElem_def, intLattice_def]
    exact ⟨Optimization.mem_coneHilbertBasis_iff.mp hh, hnot⟩
  have hh_hull : h ∈ PointedCone.hull ℝ A.normalizedRayGensReal := by
    rw [Matrix.hull_normalizedRayGensReal_eq (mulVecLin_injective_of_rank hr)]
    exact Matrix.mem_nonnegPointedCone_iff.mpr (Matrix.mem_nonnegCone_iff.mp
      (Optimization.isHilbertBasisElem_iff.mp (Optimization.mem_coneHilbertBasis_iff.mp hh)).2.1)
  obtain ⟨t, r, w, hr_mem, hw_nn, hsum_r, _⟩ :=
    Optimization.exists_nonneg_comb_eq_genHeight A.normalizedRayGensReal_finite hh_hull
  choose u hu_mem hu_eq using fun i ↦ Matrix.mem_normalizedRayGensReal_iff.mp (hr_mem i)
  have hsum_u : ∑ i : Fin t, w i • (fun j ↦ (u i j : ℝ)) = h := by
    simpa [hu_eq] using hsum_r
  have hex_pos : ∃ i : Fin t, 0 < w i := by
    by_contra! hall
    have hw0 : ∀ i : Fin t, w i = 0 := fun i ↦ le_antisymm (hall i) (hw_nn i)
    have hh0 : h = 0 := by rw [← hsum_u]; simp [hw0]
    exact (Optimization.isHilbertBasisElem_iff.mp
      (Optimization.mem_coneHilbertBasis_iff.mp hh)).1 hh0
  obtain ⟨i, hwi_pos⟩ := hex_pos
  have hle := (hilbert_coeff_le_inv_gcd_sub_inv_norm hr hnontriv hu_mem hw_nn hsum_u i).2.2
  have hg_ge1 : (1 : ℝ) ≤ (Matrix.intVecGcd (u i) : ℝ) :=
    Nat.one_le_cast.mpr (Matrix.intVecGcd_pos_iff.mpr
      (Matrix.ne_zero_of_mem_normalizedRayGens (hu_mem i)))
  have hg_inv_le : (Matrix.intVecGcd (u i) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg_ge1
  rw [hmax, Int.cast_one, inv_one] at hle
  linarith

/-- **Unimodular `SHC` corollary** (L253 & L871): if `A` has full column rank and
`A.maxFullColMinor = 1`, then `Optimization.ConeSatisfiesSHC A` holds. -/
theorem coneSatisfiesSHC_of_maxFullColMinor_eq_one {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hmax : A.maxFullColMinor = 1) :
    Optimization.ConeSatisfiesSHC A := by
  rw [Optimization.coneSatisfiesSHC_iff]
  intro h hh
  exact mem_convexHull_insert_zero_of_isTrivialHilbertElem hh
    (isTrivialHilbertElem_of_maxFullColMinor_eq_one hr hmax hh)

/-- **Immediate `Δ ∈ {2, 3}` corollary of Lemma 3.2** (L871): when `A.maxFullColMinor ∈ {2, 3}`,
every normalized extreme-ray generator appearing with strictly positive coefficient in a
nontrivial Hilbert basis element has coordinate gcd `1` (and is therefore primitive). -/
theorem intVecGcd_eq_one_of_pos_coeff_maxFullColMinor_le_three {m n t : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (hmax : A.maxFullColMinor = 2 ∨ A.maxFullColMinor = 3)
    {h : Fin n → ℝ}
    (hh : IsNontrivialHilbertElem A (intLattice n) h)
    {u : Fin t → Fin n → ℤ}
    (hu : ∀ i : Fin t, u i ∈ A.normalizedRayGens)
    {w : Fin t → ℝ}
    (hw : ∀ i : Fin t, 0 ≤ w i)
    (hsum : ∑ i : Fin t, w i • (fun j ↦ (u i j : ℝ)) = h)
    {i : Fin t}
    (hwi : 0 < w i) :
    Matrix.intVecGcd (u i) = 1 ∧ u i ∈ A.primitiveRayGens := by
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let v_i : Fin n → ℝ := fun j ↦ (u i j : ℝ)
  obtain ⟨hN_pos, hle_norm, _⟩ := hilbert_coeff_le_inv_gcd_sub_inv_norm hr hh hu hw hsum i
  have hm_ne : Nonempty (Fin m) := by
    by_contra hemp
    have h0 : A_R *ᵥ v_i = 0 := funext fun k ↦ (hemp ⟨k⟩).elim
    rw [h0, norm_zero] at hN_pos
    exact lt_irrefl 0 hN_pos
  obtain ⟨k_max, _, hk_max⟩ :=
    Finset.univ.exists_max_image (fun k : Fin m ↦ (A *ᵥ u i) k) Finset.univ_nonempty
  have hnorm_eq : ‖A_R *ᵥ v_i‖ = ((A *ᵥ u i) k_max : ℝ) := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (Int.cast_nonneg
        (Matrix.mulVec_mem_normalizedRayGens_bounds (hu i) k_max).1)).mpr fun k ↦ ?_
      rw [mulVec_intCast_apply, Real.norm_eq_abs,
        abs_of_nonneg (Int.cast_nonneg (Matrix.mulVec_mem_normalizedRayGens_bounds (hu i) k).1)]
      exact Int.cast_le.mpr (hk_max k (Finset.mem_univ k))
    · have h1 := norm_le_pi_norm (A_R *ᵥ v_i) k_max
      rw [mulVec_intCast_apply, Real.norm_eq_abs,
        abs_of_nonneg (Int.cast_nonneg
          (Matrix.mulVec_mem_normalizedRayGens_bounds (hu i) k_max).1)] at h1
      exact h1
  let M_i : ℕ := ((A *ᵥ u i) k_max).natAbs
  have hM_cast : ((A *ᵥ u i) k_max : ℝ) = (M_i : ℝ) := by
    have hnn := (Matrix.mulVec_mem_normalizedRayGens_bounds (hu i) k_max).1
    have hZ : (M_i : ℤ) = (A *ᵥ u i) k_max := Int.natAbs_of_nonneg hnn
    exact_mod_cast hZ.symm
  have hM_pos : 0 < M_i := by
    have hpos : (0 : ℝ) < (M_i : ℝ) := by linarith [hN_pos, hnorm_eq, hM_cast]
    exact Nat.cast_pos.mp hpos
  have hM_le3 : M_i ≤ 3 := by
    have hle := (Matrix.mulVec_mem_normalizedRayGens_bounds (hu i) k_max).2.1
    have habs : (M_i : ℤ) = (A *ᵥ u i) k_max :=
      Int.natAbs_of_nonneg (Matrix.mulVec_mem_normalizedRayGens_bounds (hu i) k_max).1
    omega
  have hdvd : Matrix.intVecGcd (u i) ∣ M_i := by
    have hd := Matrix.intVecGcd_dvd_mulVec_apply A (u i) k_max
    exact Int.ofNat_dvd_left.mp hd
  have hgcd_cases : Matrix.intVecGcd (u i) = 1 ∨ Matrix.intVecGcd (u i) = M_i := by
    have hle_M : Matrix.intVecGcd (u i) ≤ M_i := Nat.le_of_dvd hM_pos hdvd
    have hg_pos : 0 < Matrix.intVecGcd (u i) :=
      Matrix.intVecGcd_pos_iff.mpr (Matrix.ne_zero_of_mem_normalizedRayGens (hu i))
    by_cases h1 : Matrix.intVecGcd (u i) = 1
    · exact Or.inl h1
    · right
      rcases (by omega : M_i = 2 ∨ M_i = 3) with h2 | h3
      · omega
      · rw [h3] at hdvd hle_M
        rcases (by omega : Matrix.intVecGcd (u i) = 2 ∨ Matrix.intVecGcd (u i) = 3) with g2 | g3
        · exfalso; rw [g2] at hdvd; omega
        · omega
  rcases hgcd_cases with hgcd1 | hgcdM
  · exact ⟨hgcd1, mem_primitiveRayGens_of_mem_normalizedRayGens_of_intVecGcd_eq_one (hu i) hgcd1⟩
  · exfalso
    rw [hnorm_eq, hM_cast, ← hgcdM, sub_self] at hle_norm
    linarith

end Lemma32

/-! ### Lemma 3.3 (repaired) and equal-ray counterexample -/

section Lemma33

private lemma first_two_ray_coeff_ge_inv_norm {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    {h : Fin n → ℝ}
    (hh : h ∈ Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin n)))
    {u₁ u₂ : Fin n → ℤ}
    (hu₁ : u₁ ∈ A.normalizedRayGens)
    (hu₂ : u₂ ∈ A.normalizedRayGens)
    (hu_ne : u₁ ≠ u₂)
    {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁)
    (_hw₂ : 0 < w₂)
    (hsum : h = w₁ • (fun j ↦ (u₁ j : ℝ)) + w₂ • (fun j ↦ (u₂ j : ℝ))) :
    (‖(A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (u₁ j : ℝ)‖)⁻¹ ≤ w₁ ∧
      (A.maxFullColMinor : ℝ)⁻¹ ≤ w₁ := by
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let u₁_R : Fin n → ℝ := fun j ↦ (u₁ j : ℝ)
  let u₂_R : Fin n → ℝ := fun j ↦ (u₂ j : ℝ)
  have hN₁_pos : 0 < ‖A_R *ᵥ u₁_R‖ := norm_mulVec_pos_of_mem_normalizedRayGens hr hu₁
  have hfirst : ‖A_R *ᵥ u₁_R‖⁻¹ ≤ w₁ := by
    by_contra hlt
    push Not at hlt
    have hwN : w₁ * ‖A_R *ᵥ u₁_R‖ < 1 := by
      have h1 := mul_lt_mul_of_pos_right hlt hN₁_pos
      rwa [inv_mul_cancel₀ hN₁_pos.ne'] at h1
    obtain ⟨_, _, hh_lat, _⟩ :=
      Optimization.isHilbertBasisElem_iff.mp (Optimization.mem_coneHilbertBasis_iff.mp hh)
    obtain ⟨h_int, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hh_lat
    have hzero_imp : ∀ k : Fin m, (A_R *ᵥ u₂_R) k = 0 → (A_R *ᵥ u₁_R) k = 0 := fun k hk2 ↦ by
      have hhk : ((A *ᵥ h_int) k : ℝ) = w₁ * (A_R *ᵥ u₁_R) k := by
        have h1 := congrFun (congrArg (A_R *ᵥ ·) hsum) k
        have hcast : (A_R *ᵥ Pi.intCastAddMonoidHom (Fin n) h_int) k = ((A *ᵥ h_int) k : ℝ) :=
          mulVec_intCast_apply A h_int k
        rw [hcast, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply,
          Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hk2, mul_zero, add_zero] at h1
        exact h1
      have hu₁k_nn : 0 ≤ (A_R *ᵥ u₁_R) k := by
        rw [mulVec_intCast_apply]
        exact Int.cast_nonneg (Matrix.mulVec_mem_normalizedRayGens_bounds hu₁ k).1
      have hu₁k_le : (A_R *ᵥ u₁_R) k ≤ ‖A_R *ᵥ u₁_R‖ := by
        have h1 := norm_le_pi_norm (A_R *ᵥ u₁_R) k
        rwa [Real.norm_eq_abs, abs_of_nonneg hu₁k_nn] at h1
      have hprod_nn : 0 ≤ w₁ * (A_R *ᵥ u₁_R) k := mul_nonneg hw₁.le hu₁k_nn
      have hprod_lt1 : w₁ * (A_R *ᵥ u₁_R) k < 1 :=
        (mul_le_mul_of_nonneg_left hu₁k_le hw₁.le).trans_lt hwN
      have hint_nn : 0 ≤ (A *ᵥ h_int) k := Int.cast_nonneg_iff.mp (hhk ▸ hprod_nn)
      have hint_lt1 : (A *ᵥ h_int) k < 1 := by exact_mod_cast (hhk ▸ hprod_lt1)
      have hint0 : (A *ᵥ h_int) k = 0 := by omega
      rw [hint0, Int.cast_zero] at hhk
      exact (mul_eq_zero.mp hhk.symm).resolve_left hw₁.ne'
    let t : ℝ := 1 + ∑ k : Fin m, (A_R *ᵥ u₁_R) k / (A_R *ᵥ u₂_R) k
    have ht_ge1 : 1 ≤ t := by
      have hsum_nn : 0 ≤ ∑ k : Fin m, (A_R *ᵥ u₁_R) k / (A_R *ᵥ u₂_R) k := by
        refine Finset.sum_nonneg fun k _ ↦ div_nonneg ?_ ?_
        · rw [mulVec_intCast_apply]
          exact Int.cast_nonneg (Matrix.mulVec_mem_normalizedRayGens_bounds hu₁ k).1
        · rw [mulVec_intCast_apply]
          exact Int.cast_nonneg (Matrix.mulVec_mem_normalizedRayGens_bounds hu₂ k).1
      linarith
    have hdiff_C : t • u₂_R - u₁_R ∈ A_R.nonnegPointedCone := by
      rw [Matrix.mem_nonnegPointedCone_iff]
      intro k
      change 0 ≤ (A_R *ᵥ (t • u₂_R - u₁_R)) k
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        sub_nonneg]
      have hu₂k_nn : 0 ≤ (A_R *ᵥ u₂_R) k := by
        rw [mulVec_intCast_apply]
        exact Int.cast_nonneg (Matrix.mulVec_mem_normalizedRayGens_bounds hu₂ k).1
      rcases hu₂k_nn.eq_or_lt with hk0 | hk_pos
      · rw [← hk0, hzero_imp k hk0.symm, mul_zero]
      · let q : Fin m → ℝ := fun j ↦ (A_R *ᵥ u₁_R) j / (A_R *ᵥ u₂_R) j
        have hle_sum : q k ≤ ∑ j : Fin m, q j := by
          refine Finset.single_le_sum (fun j _ ↦ div_nonneg ?_ ?_) (Finset.mem_univ k)
          · rw [mulVec_intCast_apply]
            exact Int.cast_nonneg (Matrix.mulVec_mem_normalizedRayGens_bounds hu₁ j).1
          · rw [mulVec_intCast_apply]
            exact Int.cast_nonneg (Matrix.mulVec_mem_normalizedRayGens_bounds hu₂ j).1
        have hdiv_le : q k ≤ t := by dsimp only [t]; linarith
        exact (div_le_iff₀ hk_pos).mp hdiv_le
    obtain ⟨r₂, hr₂_prim, hr₂_eq⟩ := Matrix.mem_normalizedRayGens_iff.mp hu₂
    have hs₂_pos : (0 : ℝ) < (A.rayScaleFactor r₂ : ℝ) :=
      Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr₂_prim)
    have hu₂_ext : A_R.nonnegPointedCone.IsExtremalRayGen u₂_R := by
      have hu₂_cast : u₂_R = (A.rayScaleFactor r₂ : ℝ) • fun j ↦ (r₂ j : ℝ) := by
        ext j
        have hj := congrFun hr₂_eq j
        simp only [u₂_R, Pi.smul_apply, smul_eq_mul] at hj ⊢
        exact_mod_cast hj.symm
      rw [hu₂_cast]
      exact (PointedCone.isExtremalRayGen_smul_iff hs₂_pos).mpr
        (Matrix.mem_primitiveRayGens_iff.mp hr₂_prim).2
    have hu₁_C : u₁_R ∈ A_R.nonnegPointedCone := by
      rw [Matrix.mem_nonnegPointedCone_iff]
      intro k; rw [mulVec_intCast_apply]
      exact Int.cast_nonneg (Matrix.mulVec_mem_normalizedRayGens_bounds hu₁ k).1
    have hcomb_hull : (1 : ℝ) • u₁_R + (t • u₂_R - u₁_R) ∈ PointedCone.hull ℝ {u₂_R} := by
      refine PointedCone.mem_hull_singleton.mpr ⟨t, by linarith, ?_⟩
      module
    obtain ⟨s, hs_nn, hsu₂⟩ := PointedCone.mem_hull_singleton.mp
      ((PointedCone.isExtremalRayGen_iff.mp hu₂_ext).2.2 hu₁_C hdiff_C zero_lt_one hcomb_hull)
    have hs_pos : 0 < s := by
      rcases hs_nn.eq_or_lt with rfl | hsp
      · exfalso
        rw [zero_smul] at hsu₂
        exact Matrix.ne_zero_of_mem_normalizedRayGens hu₁
          (funext fun j ↦ Int.cast_injective (α := ℝ) (by simpa [u₁_R] using congrFun hsu₂.symm j))
      · exact hsp
    obtain ⟨r₁, hr₁_prim, hr₁_eq⟩ := Matrix.mem_normalizedRayGens_iff.mp hu₁
    have hs₁_pos : (0 : ℝ) < (A.rayScaleFactor r₁ : ℝ) :=
      Nat.cast_pos.mpr (Matrix.rayScaleFactor_pos_of_mem_primitiveRayGens hr₁_prim)
    have hr_cast : (fun j ↦ (r₁ j : ℝ)) =
        ((s * (A.rayScaleFactor r₂ : ℝ)) / (A.rayScaleFactor r₁ : ℝ)) • fun j ↦ (r₂ j : ℝ) := by
      ext j
      have hj := congrFun hsu₂ j
      have h1 := congrFun hr₁_eq j
      have h2 := congrFun hr₂_eq j
      simp only [u₁_R, u₂_R, Pi.smul_apply, smul_eq_mul] at hj h1 h2 ⊢
      have h1R : (u₁ j : ℝ) = (A.rayScaleFactor r₁ : ℝ) * (r₁ j : ℝ) := by exact_mod_cast h1.symm
      have h2R : (u₂ j : ℝ) = (A.rayScaleFactor r₂ : ℝ) * (r₂ j : ℝ) := by exact_mod_cast h2.symm
      rw [h1R, h2R] at hj
      have hs₁_ne : (A.rayScaleFactor r₁ : ℝ) ≠ 0 := hs₁_pos.ne'
      field_simp [hs₁_ne]
      linarith
    obtain ⟨_, hr_eq⟩ := Matrix.IsPrimitiveIntVec.eq_of_real_smul
      (Matrix.mem_primitiveRayGens_iff.mp hr₁_prim).1
      (Matrix.mem_primitiveRayGens_iff.mp hr₂_prim).1
      (div_pos (mul_pos hs_pos hs₂_pos) hs₁_pos) hr_cast
    exact hu_ne (hr₁_eq.symm.trans (hr_eq ▸ hr₂_eq))
  refine ⟨hfirst, ?_⟩
  exact (inv_anti₀ hN₁_pos (norm_mulVec_le_maxFullColMinor hu₁)).trans hfirst

/-- **Lemma 3.3** (`\label{bimodlemma2}`, L873–886, repaired with `u₁ ≠ u₂`): if a Hilbert basis
element `h` of `(C(A), ℤ^n)` is a strictly positive combination `h = w₁ • u₁ + w₂ • u₂` of two
**distinct** normalized extreme-ray generators `u₁ ≠ u₂`, then `w_i ≥ ‖A_R *ᵥ u_i‖⁻¹ ≥ Δ(A)⁻¹`
for `i ∈ {1, 2}`. -/
theorem two_ray_coeff_ge_inv_norm {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    {h : Fin n → ℝ}
    (hh : h ∈ Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone
      (Optimization.intLatticeReal (Fin n)))
    {u₁ u₂ : Fin n → ℤ}
    (hu₁ : u₁ ∈ A.normalizedRayGens)
    (hu₂ : u₂ ∈ A.normalizedRayGens)
    (hu_ne : u₁ ≠ u₂)
    {w₁ w₂ : ℝ}
    (hw₁ : 0 < w₁)
    (hw₂ : 0 < w₂)
    (hsum : h = w₁ • (fun j ↦ (u₁ j : ℝ)) + w₂ • (fun j ↦ (u₂ j : ℝ))) :
    ((‖(A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (u₁ j : ℝ)‖)⁻¹ ≤ w₁ ∧
      (A.maxFullColMinor : ℝ)⁻¹ ≤ w₁) ∧
    ((‖(A.map (Int.cast : ℤ → ℝ)) *ᵥ fun j ↦ (u₂ j : ℝ)‖)⁻¹ ≤ w₂ ∧
      (A.maxFullColMinor : ℝ)⁻¹ ≤ w₂) :=
  ⟨first_two_ray_coeff_ge_inv_norm hr hh hu₁ hu₂ hu_ne hw₁ hw₂ hsum,
    first_two_ray_coeff_ge_inv_norm hr hh hu₂ hu₁ hu_ne.symm hw₂ hw₁
      (hsum.trans (add_comm _ _))⟩

/-- **Compiled-source counterexample for Lemma 3.3 when `u₁ = u₂`**:
For `A = Matrix.of ![![2, 0], ![0, 1]]`, `u = ![0, 2] ∈ A.normalizedRayGens`, and Hilbert basis
element `h = ![0, 1]`, we have `h_R = (1 / 4) • u_R + (1 / 4) • u_R` with `1 / 4 > 0`, while
`‖A_R *ᵥ u_R‖⁻¹ = Δ(A)⁻¹ = 1 / 2 > 1 / 4`. -/
theorem lemma3_3_equal_rays_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![2, 0], ![0, 1]]
    let u : Fin 2 → ℤ := ![0, 2]
    let h : Fin 2 → ℤ := ![0, 1]
    let u_R : Fin 2 → ℝ := fun j ↦ (u j : ℝ)
    let h_R : Fin 2 → ℝ := fun j ↦ (h j : ℝ)
    let w₁ : ℝ := 1 / 4
    let w₂ : ℝ := 1 / 4
    (A.map (Int.cast : ℤ → ℝ)).rank = 2 ∧
      A.maxFullColMinor = 2 ∧
      h_R ∈ Optimization.coneHilbertBasis (A.map (Int.cast : ℤ → ℝ)).nonnegCone
        (Optimization.intLatticeReal (Fin 2)) ∧
      u ∈ A.normalizedRayGens ∧
      h_R = w₁ • u_R + w₂ • u_R ∧
      0 < w₁ ∧
      0 < w₂ ∧
      w₁ < ‖(A.map (Int.cast : ℤ → ℝ)) *ᵥ u_R‖⁻¹ ∧
      w₁ < (A.maxFullColMinor : ℝ)⁻¹ := by
  intro A u h u_R h_R w₁ w₂
  let A_R : Matrix (Fin 2) (Fin 2) ℝ := A.map (Int.cast : ℤ → ℝ)
  have hA00 : A 0 0 = 2 := rfl
  have hA01 : A 0 1 = 0 := rfl
  have hA10 : A 1 0 = 0 := rfl
  have hA11 : A 1 1 = 1 := rfl
  have hdetA : A.det = 2 := by
    rw [Matrix.det_fin_two, hA00, hA11, hA01, hA10]; norm_num
  have hdetA_R : A_R.det = 2 := by
    rw [show A_R = (Int.castRingHom ℝ).mapMatrix A from rfl, ← RingHom.map_det, hdetA]
    norm_num
  have hrank : A_R.rank = 2 :=
    (Matrix.rank_eq_card_iff_mulVec_injective A_R).mpr
      (Matrix.mulVec_injective_of_det_ne_zero (by rw [hdetA_R]; norm_num))
  have hmax : A.maxFullColMinor = 2 := by
    apply le_antisymm
    · obtain ⟨e, he⟩ := A.exists_abs_det_eq_maxFullColMinor ⟨Function.Embedding.refl (Fin 2)⟩
      rw [← he, Matrix.det_fin_two]
      simp only [Matrix.submatrix_apply, id_eq]
      generalize e 0 = a; generalize e 1 = b
      fin_cases a <;> fin_cases b <;> norm_num [hA00, hA01, hA10, hA11]
    · have h1 := A.abs_det_submatrix_le_maxFullColMinor (Function.Embedding.refl (Fin 2))
      have hsub : A.submatrix (Function.Embedding.refl (Fin 2)) id = A := rfl
      rw [hsub, hdetA] at h1
      simpa using h1
  have hmul_vec : ∀ x : Fin 2 → ℤ, A *ᵥ x = ![2 * x 0, x 1] := fun x ↦ by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, hA10, hA11]
  have hmul_vec_R : ∀ x : Fin 2 → ℝ, A_R *ᵥ x = ![2 * x 0, x 1] := fun x ↦ by
    ext i; fin_cases i <;>
      simp [A_R, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, hA10, hA11]
  have hh_hb : h_R ∈ Optimization.coneHilbertBasis A_R.nonnegCone
      (Optimization.intLatticeReal (Fin 2)) := by
    rw [Optimization.mem_coneHilbertBasis_iff, Optimization.isHilbertBasisElem_iff]
    refine ⟨fun h0 ↦ by have := congrFun h0 1; norm_num [h_R, h] at this, ?_,
      Optimization.mem_intLatticeReal_iff.mpr ⟨h, rfl⟩, fun z₁ z₂ hz₁ hz₁L hz₂ hz₂L hsum ↦ ?_⟩
    · rw [Matrix.mem_nonnegCone_iff, hmul_vec_R]
      intro i; fin_cases i <;> norm_num [h_R, h]
    · obtain ⟨w₁_z, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hz₁L
      obtain ⟨w₂_z, rfl⟩ := Optimization.mem_intLatticeReal_iff.mp hz₂L
      rw [Matrix.mem_nonnegCone_iff] at hz₁ hz₂
      have hw₁_0 : 0 ≤ w₁_z 0 := by
        have h0 : 0 ≤ (A_R *ᵥ fun j ↦ (w₁_z j : ℝ)) 0 := hz₁ 0
        rw [mulVec_intCast_apply, hmul_vec] at h0; norm_num at h0; exact h0
      have hw₁_1 : 0 ≤ w₁_z 1 := by
        have h0 : 0 ≤ (A_R *ᵥ fun j ↦ (w₁_z j : ℝ)) 1 := hz₁ 1
        rw [mulVec_intCast_apply, hmul_vec] at h0; norm_num at h0; exact h0
      have hw₂_0 : 0 ≤ w₂_z 0 := by
        have h0 : 0 ≤ (A_R *ᵥ fun j ↦ (w₂_z j : ℝ)) 0 := hz₂ 0
        rw [mulVec_intCast_apply, hmul_vec] at h0; norm_num at h0; exact h0
      have hw₂_1 : 0 ≤ w₂_z 1 := by
        have h0 : 0 ≤ (A_R *ᵥ fun j ↦ (w₂_z j : ℝ)) 1 := hz₂ 1
        rw [mulVec_intCast_apply, hmul_vec] at h0; norm_num at h0; exact h0
      have hs0 : w₁_z 0 + w₂_z 0 = 0 := Int.cast_injective (α := ℝ) <| by
        simpa [h_R, h] using (congrFun hsum 0).symm
      have hs1 : w₁_z 1 + w₂_z 1 = 1 := Int.cast_injective (α := ℝ) <| by
        simpa [h_R, h] using (congrFun hsum 1).symm
      rcases (by omega : w₁_z 1 = 0 ∨ w₂_z 1 = 0) with h1_0 | h2_0
      · left; ext j; fin_cases j
        · simp only [Pi.intCastAddMonoidHom_apply, Pi.zero_apply, Int.cast_eq_zero]
          change w₁_z 0 = 0; omega
        · simp only [Pi.intCastAddMonoidHom_apply, Pi.zero_apply, Int.cast_eq_zero]
          exact h1_0
      · right; ext j; fin_cases j
        · simp only [Pi.intCastAddMonoidHom_apply, Pi.zero_apply, Int.cast_eq_zero]
          change w₂_z 0 = 0; omega
        · simp only [Pi.intCastAddMonoidHom_apply, Pi.zero_apply, Int.cast_eq_zero]
          exact h2_0
  have hu_norm_gen : u ∈ A.normalizedRayGens := by
    let r : Fin 2 → ℤ := ![0, 1]
    have hr_prim : r ∈ A.primitiveRayGens := by
      rw [Matrix.mem_primitiveRayGens_iff]
      refine ⟨Matrix.isPrimitiveIntVec_iff.mpr ?_, ?_⟩
      · have hd1 : (Matrix.intVecGcd r : ℤ) ∣ 1 := by simpa [r] using Matrix.intVecGcd_dvd r 1
        exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hd1)
      · rw [PointedCone.isExtremalRayGen_iff]
        refine ⟨fun h0 ↦ by have := congrFun h0 1; norm_num [r] at this, ?_, ?_⟩
        · rw [Submodule.span_singleton_le_iff_mem, Matrix.mem_nonnegPointedCone_iff, hmul_vec_R]
          intro i; fin_cases i <;> norm_num [r]
        · intro x y a hx hy ha hxy
          obtain ⟨t, ht_nn, htx⟩ := PointedCone.mem_hull_singleton.mp hxy
          have hx0_nn : 0 ≤ x 0 := by
            have := (Matrix.mem_nonnegPointedCone_iff.mp hx) 0
            rw [hmul_vec_R] at this; norm_num at this; linarith
          have hy0_nn : 0 ≤ y 0 := by
            have := (Matrix.mem_nonnegPointedCone_iff.mp hy) 0
            rw [hmul_vec_R] at this; norm_num at this; linarith
          have hx1_nn : 0 ≤ x 1 := by
            have := (Matrix.mem_nonnegPointedCone_iff.mp hx) 1
            rw [hmul_vec_R] at this; norm_num at this; exact this
          have hsum0 : a * x 0 + y 0 = 0 := by
            have := congrFun htx 0; simp [r] at this; linarith
          have hx0 : x 0 = 0 := by nlinarith
          refine PointedCone.mem_hull_singleton.mpr ⟨x 1, hx1_nn, ?_⟩
          ext j; fin_cases j <;> simp [r, hx0]
    have hscale : A.rayScaleFactor r = 2 := by
      obtain ⟨_, e, he_zero, he_eq⟩ := Matrix.exists_active_submatrix_eq_rayScaleFactor hr_prim
      let i₀ : Fin (Fintype.card (Fin 2) - 1) := ⟨0, by decide⟩
      let u_inst : Unique (Fin (Fintype.card (Fin 2) - 1)) :=
        ⟨⟨i₀⟩, fun a ↦ Fin.ext (by have := a.isLt; simp at this; omega)⟩
      have he0 : e i₀ = 0 := by
        have h0 := congrFun he_zero i₀
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply,
          Fin.sum_univ_two, r] at h0
        have he2 : e i₀ = 0 ∨ e i₀ = 1 := by
          have := (e i₀).isLt; rcases Nat.lt_succ_iff_lt_or_eq.mp this with h | h
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext h
        rcases he2 with he | he
        · exact he
        · exfalso; rw [he, hA10, hA11] at h0; norm_num at h0
      have hgcd_eq : (A.submatrix e id).minorGcd = 2 := by
        refine Int.dvd_antisymm (Matrix.minorGcd_nonneg _) (by norm_num) ?_ ?_
        · have hd := Matrix.minorGcd_dvd (A.submatrix e id) e
          rw [@Matrix.det_unique _ _ _ u_inst _ _] at hd
          change (A.submatrix e id).minorGcd ∣ A (e default) (e default) at hd
          have hdef : (default : Fin (Fintype.card (Fin 2) - 1)) = i₀ := rfl
          rwa [hdef, he0, hA00] at hd
        · rw [Matrix.dvd_minorGcd_iff]; intro c
          rw [@Matrix.det_unique _ _ _ u_inst _ _]
          change (2 : ℤ) ∣ A (e default) (c default)
          have hdef : (default : Fin (Fintype.card (Fin 2) - 1)) = i₀ := rfl
          rw [hdef, he0]
          have hc2 : c i₀ = 0 ∨ c i₀ = 1 := by
            have := (c i₀).isLt; rcases Nat.lt_succ_iff_lt_or_eq.mp this with h | h
            · left; exact Fin.ext (by omega)
            · right; exact Fin.ext h
          rcases hc2 with hc | hc
          · rw [hc, hA00]
          · rw [hc, hA01]; exact dvd_zero 2
      rw [← he_eq, hgcd_eq]
      rfl
    refine Matrix.mem_normalizedRayGens_iff.mpr ⟨r, hr_prim, ?_⟩
    rw [hscale]
    ext j; fin_cases j <;> simp [r, u]
  have hnorm_u : ‖A_R *ᵥ u_R‖ = 2 := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
      rw [hmul_vec_R]; fin_cases i <;> norm_num [u_R, u]
    · have h1 := norm_le_pi_norm (A_R *ᵥ u_R) 1
      have hval : (A_R *ᵥ u_R) 1 = 2 := by rw [hmul_vec_R]; norm_num [u_R, u]
      rw [hval, Real.norm_of_nonneg (by norm_num)] at h1
      exact h1
  refine ⟨hrank, hmax, hh_hb, hu_norm_gen, ?_, by norm_num [w₁], by norm_num [w₂], ?_, ?_⟩
  · ext j; fin_cases j <;> norm_num [h_R, h, u_R, u, w₁, w₂]
  · rw [hnorm_u]; norm_num [w₁]
  · rw [hmax]; norm_num [w₁]

end Lemma33

/-! ### Lemma 3.4: Integer hull of a shifted cone with a single vertex -/

section Lemma34

/-- **Lemma 3.4** (`\label{bimodstrukturklemma}`, L888–905): let `C = C(A)` be a full-column-rank
cone, `v ∈ ℚ^n`, and `z ∈ v +ᵥ C` the unique extreme point of `integerHull (v +ᵥ C)`. Then
`integerHull (v +ᵥ C) = z +ᵥ C`. -/
theorem integerHull_eq_vadd_of_extremePoints_eq_singleton {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℤ}
    (hr : (A.map (Int.cast : ℤ → ℝ)).rank = n)
    (v : Fin n → ℚ)
    {z : Fin n → ℝ}
    (hz_ext : Set.extremePoints ℝ
      (integerHull ((fun j ↦ (v j : ℝ)) +ᵥ
        (A.map (Int.cast : ℤ → ℝ)).nonnegCone)) = {z}) :
    integerHull ((fun j ↦ (v j : ℝ)) +ᵥ
      (A.map (Int.cast : ℤ → ℝ)).nonnegCone) =
      z +ᵥ (A.map (Int.cast : ℤ → ℝ)).nonnegCone := by
  let A_R : Matrix (Fin m) (Fin n) ℝ := A.map (Int.cast : ℤ → ℝ)
  let C : Set (Fin n → ℝ) := A_R.nonnegCone
  let vR : Fin n → ℝ := fun j ↦ (v j : ℝ)
  let P : Set (Fin n → ℝ) := vR +ᵥ C
  let Q : Set (Fin n → ℝ) := integerHull P
  have hP_eq_half : P = (-A_R).halfspacePolyhedron ((-A_R) *ᵥ vR) := by
    ext x
    simp only [P, Set.mem_vadd_set, Matrix.mem_halfspacePolyhedron_iff, C,
      Matrix.mem_nonnegCone_iff, Matrix.neg_mulVec, Pi.le_def, neg_le_neg_iff]
    refine ⟨?_, fun hx ↦ ⟨x - vR, fun i ↦ ?_, add_sub_cancel vR x⟩⟩
    · rintro ⟨c, hc, rfl⟩ i
      rw [vadd_eq_add, Matrix.mulVec_add, Pi.add_apply]
      have hci : 0 ≤ (A_R *ᵥ c) i := hc i
      linarith
    · change 0 ≤ (A_R *ᵥ (x - vR)) i
      rw [Matrix.mulVec_sub, Pi.sub_apply, sub_nonneg]
      exact hx i
  have hP_rat : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) P := by
    let A_Q : Matrix (Fin m) (Fin n) ℚ := (-A).map (Int.cast : ℤ → ℚ)
    let b_Q : Fin m → ℚ := A_Q *ᵥ v
    have hmapA : A_Q.map (Rat.cast : ℚ → ℝ) = -A_R := by
      ext i j; simp [A_Q, A_R]
    have hmapb : (fun i ↦ (b_Q i : ℝ)) = (-A_R) *ᵥ vR := by
      ext i; simp [b_Q, A_Q, A_R, vR, Matrix.mulVec, dotProduct]
    rw [hP_eq_half]
    convert isRationalPolyhedron_rat_halfspacePolyhedron A_Q b_Q using 2
    · exact hmapA.symm
    · exact hmapb.symm
  have hP_conv : Convex ℝ P := by
    rw [hP_eq_half]; exact (-A_R).convex_halfspacePolyhedron _
  have h0_C : (0 : Fin n → ℝ) ∈ C := by
    dsimp only [C]; rw [Matrix.nonnegCone_def]; exact A_R.nonnegPointedCone.zero_mem
  have hP_ne : P.Nonempty := ⟨vR, ⟨0, h0_C, add_zero vR⟩⟩
  have hrec_P : (Set.recessionCone ℝ P : Set (Fin n → ℝ)) = C := by
    rw [hP_eq_half, Matrix.recessionCone_halfspacePolyhedron (hP_eq_half ▸ hP_ne)]
    ext x; simp [C, Matrix.nonnegCone_eq_halfspacePolyhedron_neg]
  have hz_in_Q : z ∈ Q := by
    have hz_mem_ext : z ∈ Set.extremePoints ℝ Q := hz_ext ▸ Set.mem_singleton z
    exact hz_mem_ext.1
  have hP_int_ne : (P ∩ intPoints (Fin n)).Nonempty :=
    integerHull_nonempty_iff.mp ⟨z, hz_in_Q⟩
  have hQ_rat : TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n)) Q :=
    isRationalPolyhedron_integerHull hP_rat
  have hQ_closed : IsClosed Q := by
    obtain ⟨k, M, b, hQ_eq⟩ := isRationalPolyhedron_iff_exists_int_matrix.mp hQ_rat
    rw [hQ_eq]
    exact (M.map (Int.cast : ℤ → ℝ)).isClosed_halfspacePolyhedron _
  have hrec_Q : (Set.recessionCone ℝ Q : Set (Fin n → ℝ)) = C := by
    rw [recessionCone_integerHull hP_rat hP_int_ne, hrec_P]
  apply Set.Subset.antisymm
  · intro x hx
    by_contra hx_not
    have hxz_not_C : x - z ∉ C := fun hmem ↦ hx_not ⟨x - z, hmem, add_sub_cancel z x⟩
    dsimp only [C] at hxz_not_C
    rw [Matrix.mem_nonnegCone_iff, Pi.le_def] at hxz_not_C
    push Not at hxz_not_C
    obtain ⟨i₀, hi₀⟩ := hxz_not_C
    have hi₀_lt : (A_R *ᵥ x) i₀ < (A_R *ᵥ z) i₀ := by
      have hsub : (A_R *ᵥ x) i₀ - (A_R *ᵥ z) i₀ < 0 := by
        simpa [Matrix.mulVec_sub] using hi₀
      linarith
    obtain ⟨V, R, hV_ne, _, _, hQ_decomp, hR_rec⟩ :=
      exists_finset_conv_add_cone_of_isRationalPolyhedron hQ_rat ⟨z, hz_in_Q⟩
    have hR_eq_C : (PointedCone.hull ℝ (R : Set (Fin n → ℝ)) : Set (Fin n → ℝ)) = C :=
      hR_rec.symm.trans hrec_Q
    let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i₀ ∘ₗ A_R.mulVecLin
    have hφ_cont : Continuous φ := (LinearMap.toContinuousLinearMap φ).continuous
    have hV_comp : IsCompact (convexHull ℝ (V : Set (Fin n → ℝ))) :=
      V.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨p₀, hp₀_V, hp₀_min⟩ :=
      hV_comp.exists_isMinOn hV_ne.to_set.convexHull hφ_cont.continuousOn
    have hp₀_Q : p₀ ∈ Q := by
      rw [hQ_decomp]
      exact ⟨p₀, hp₀_V, 0, (PointedCone.hull ℝ (R : Set (Fin n → ℝ))).zero_mem, add_zero p₀⟩
    let m_min : ℝ := φ p₀
    have hm_min_le : ∀ y ∈ Q, m_min ≤ φ y := fun y hy ↦ by
      rw [hQ_decomp] at hy
      obtain ⟨p, hp, c, hc, rfl⟩ := hy
      have hc_C : c ∈ C := hR_eq_C ▸ hc
      have hc_nn : 0 ≤ (A_R *ᵥ c) i₀ := Matrix.mem_nonnegCone_iff.mp hc_C i₀
      have hp_ge : m_min ≤ (A_R *ᵥ p) i₀ := hp₀_min hp
      change m_min ≤ (A_R *ᵥ (p + c)) i₀
      rw [Matrix.mulVec_add, Pi.add_apply]
      linarith
    let Q₀ : Set (Fin n → ℝ) := {y ∈ Q | φ y = m_min}
    have hQ₀_closed : IsClosed Q₀ := hQ_closed.inter (isClosed_eq hφ_cont continuous_const)
    have hQQ₀_ext : IsExtreme ℝ Q Q₀ := isExtreme_argmin_set Q φ hm_min_le
    have hneg_inj : Function.Injective (-A_R).mulVecLin := fun y₁ y₂ h12 ↦ by
      apply mulVecLin_injective_of_rank hr
      simp only [Matrix.mulVecLin_apply, Matrix.neg_mulVec, neg_inj] at h12 ⊢
      exact h12
    have hQ₀_le : ∀ y ∈ Q₀, (-A_R).mulVecLin y ≤ (-A_R) *ᵥ vR := fun y hy ↦ by
      have hy_half : y ∈ (-A_R).halfspacePolyhedron ((-A_R) *ᵥ vR) :=
        hP_eq_half ▸ integerHull_subset_of_convex hP_conv hy.1
      exact hy_half
    obtain ⟨w, hw_Q₀⟩ := exists_extremePoint_of_injective_le hQ₀_closed hneg_inj hQ₀_le
      (y₀ := p₀) ⟨hp₀_Q, rfl⟩
    have hw_Q : w ∈ Set.extremePoints ℝ Q := hQQ₀_ext.extremePoints_subset_extremePoints hw_Q₀
    have hw_eq_z : w = z := Set.mem_singleton_iff.mp (hz_ext ▸ hw_Q)
    have hz_Q₀ : z ∈ Q₀ := hw_eq_z ▸ hw_Q₀.1
    have hle_x : m_min ≤ (A_R *ᵥ x) i₀ := hm_min_le x hx
    have hz_eq : (A_R *ᵥ z) i₀ = m_min := hz_Q₀.2
    linarith
  · rintro _ ⟨c, hc, rfl⟩
    have hc' : c ∈ (Set.recessionCone ℝ Q : Set (Fin n → ℝ)) := hrec_Q.symm ▸ hc
    have hmem : z + (1 : ℝ) • c ∈ Q :=
      (Set.mem_recessionCone.mp (SetLike.mem_coe.mp hc')) z hz_in_Q (1 : ℝ) zero_le_one
    simpa [vadd_eq_add, one_smul] using hmem

end Lemma34

end Papers.arxiv_2110_02893
