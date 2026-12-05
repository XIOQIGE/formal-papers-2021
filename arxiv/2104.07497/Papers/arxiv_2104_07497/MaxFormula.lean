module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Debnath, Debdas Ghosh, Radko
   Mesiar, Ram Surat Chauhan, "Generalized-Hukuhara Subgradient and its Application in
   Optimization Problem with Interval-valued Functions", arXiv:2104.07497 (v1),
   https://arxiv.org/abs/2104.07497. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2104_07497.DirectionalDeriv

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Directional-Derivative Maximum Formula Over Operator `gH`-Subdifferentials

This module formalizes Theorem 3.3 (``, Section 3, lines 782--802) of Debnath, Ghosh,
Mesiar, and Chauhan (`arXiv:2104.07497v1`) under standard Lean axioms:

* Two-dimensional counterexample `exists_ghDirDeriv_ne_max_ghSubdiffVec` showing that for
  `F(x₁, x₂) = [0, |x₁ - x₂|]` on `ℝ²`, `ghSubdiffVec F univ 0 = {0}` whereas
  `ghDirDeriv F 0 (1, 0) = [0, 1]`.
* Moreau--Rockafellar directional-derivative maximum formulas `isGreatest_eval_ghSubdiffLin_univ`
  (on any real seminormed space) and `isGreatest_eval_ghSubdiffLin` (on any linear subspace
  `Y : Submodule ℝ (EuclideanSpace ℝ (Fin n))`) over operator subdifferentials `ghSubdiffLin`.

## Main declarations

* `Papers.arxiv_2104_07497.exists_ghDirDeriv_ne_max_ghSubdiffVec`,
  `Papers.arxiv_2104_07497.isGHContinuousLinearIVF_unordered_strongDual`,
  `Papers.arxiv_2104_07497.isGreatest_eval_ghSubdiffLin_univ`,
  `Papers.arxiv_2104_07497.isGreatest_eval_ghSubdiffLin`.

## Source correspondence

* Theorem 3.3 (``): `exists_ghDirDeriv_ne_max_ghSubdiffVec`,
  `isGHContinuousLinearIVF_unordered_strongDual`, `isGreatest_eval_ghSubdiffLin_univ`,
  `isGreatest_eval_ghSubdiffLin`.

## Formalization Notes

* Theorem 3.3 (``): the directional-derivative maximum formula fails over
  coordinate-tuple subgradients `ghSubdiffVec` in `ℝ²` (`exists_ghDirDeriv_ne_max_ghSubdiffVec`)
  and holds over continuous linear interval-valued subgradients `ghSubdiffLin`
  (`isGreatest_eval_ghSubdiffLin_univ`, `isGreatest_eval_ghSubdiffLin`).
-/

@[expose] public section

open Set Filter Topology NonemptyInterval
open scoped Pointwise

namespace Papers.arxiv_2104_07497

/-! ### Directional-Derivative Maximum Formula and Vector-Subgradient Counterexample -/

/-- Two-dimensional counterexample showing that the directional-derivative maximum formula fails
when restricted to vector `gH`-subgradients `ghSubdiffVec`: for
`F(x) = [0, |x 0 - x 1|]` on `EuclideanSpace ℝ (Fin 2)`, `F` is convex and `gH`-continuous on
`univ`, `ghSubdiffVec F univ 0 = {0}` (nonempty), and `ghDirDeriv F 0 (single 0 1) = [0, 1]`, yet
`intervalDot (single 0 1) G = 0 ≠ [0, 1]` for every `G ∈ ghSubdiffVec F univ 0`. -/
theorem exists_ghDirDeriv_ne_max_ghSubdiffVec :
    let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
      fun x ↦ ⟨(0, |x 0 - x 1|), abs_nonneg _⟩
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    IsConvexIVF univ F ∧
      IsGHContinuousOn univ F ∧
      ghSubdiffVec F univ 0 = {0} ∧
      HasGHDirDerivAt F ⟨(0, 1), zero_le_one⟩ 0 e₀ ∧
      ghDirDeriv F 0 e₀ = ⟨(0, 1), zero_le_one⟩ ∧
      ∀ G ∈ ghSubdiffVec F univ 0, intervalDot e₀ G ≠ ghDirDeriv F 0 e₀ := by
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
    fun x ↦ ⟨(0, |x 0 - x 1|), abs_nonneg _⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hconv : IsConvexIVF univ F := by
    let φ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 2)).toLinearMap - (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
    have hsnd : ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0 - x 1|) :=
      (convexOn_univ_norm (E := ℝ)).comp_linearMap φ
    exact isConvexIVF_iff_endpoints.mpr ⟨convexOn_const 0 convex_univ, hsnd⟩
  have hcont : IsGHContinuousOn univ F := hconv.isGHContinuousOn_of_isOpen isOpen_univ
  have hF0 : F 0 = 0 := by ext <;> simp [F]
  have h0_mem : (0 : Fin 2 → NonemptyInterval ℝ) ∈ ghSubdiffVec F univ 0 := by
    refine ⟨mem_univ 0, fun x _ ↦ ?_⟩
    rw [intervalDot_zero_right, hF0, markovSub_zero, compLe_def]
    exact ⟨le_rfl, abs_nonneg _⟩
  have hsub_zero : ghSubdiffVec F univ 0 = {0} := by
    refine Subset.antisymm (fun G hG ↦ ?_) (singleton_subset_iff.mpr h0_mem)
    rw [mem_singleton_iff]
    let v : EuclideanSpace ℝ (Fin 2) := e₀ + e₁
    have hv0 : v 0 = 1 := by simp [v, e₀, e₁]
    have hv1 : v 1 = 1 := by simp [v, e₀, e₁]
    have hFv : F v = 0 := by ext <;> simp [F, hv0, hv1]
    have hFnv : F (-v) = 0 := by ext <;> simp [F, hv0, hv1]
    have hdot_v : intervalDot v G = G 0 + G 1 := by
      rw [intervalDot_def, Fin.sum_univ_two, hv0, hv1, one_smul, one_smul]
    have h1 := hG.2 v (mem_univ _)
    rw [sub_zero, hdot_v, hFv, hF0, markovSub_self] at h1
    have h2 := hG.2 (-v) (mem_univ _)
    rw [sub_zero, intervalDot_neg_left, hdot_v, hFnv, hF0, markovSub_self] at h2
    have h2' : compLe 0 (G 0 + G 1) := by
      have h0neg : (0 : NonemptyInterval ℝ) = -0 := by simp
      rw [h0neg, compLe_neg_iff] at h2
      exact h2
    have hsum0 : G 0 + G 1 = 0 := compLe_antisymm h1 h2'
    have hsum_fst : (G 0).fst + (G 1).fst = 0 :=
      congrArg (fun q : NonemptyInterval ℝ ↦ q.fst) hsum0
    have hsum_snd : (G 0).snd + (G 1).snd = 0 :=
      congrArg (fun q : NonemptyInterval ℝ ↦ q.snd) hsum0
    have hG0_eq : (G 0).fst = (G 0).snd := by
      linarith [(G 0).fst_le_snd, (G 1).fst_le_snd]
    have hG1_eq : (G 1).fst = (G 1).snd := by
      linarith [(G 0).fst_le_snd, (G 1).fst_le_snd]
    have he₀_pos := hG.2 e₀ (mem_univ _)
    rw [sub_zero, intervalDot_single_left, one_smul, hF0, markovSub_zero, compLe_def] at he₀_pos
    have hc_le : (G 0).fst ≤ 0 := he₀_pos.1
    have he₀_neg := hG.2 (-e₀) (mem_univ _)
    rw [sub_zero, intervalDot_neg_left, intervalDot_single_left, one_smul, hF0, markovSub_zero,
      compLe_def] at he₀_neg
    have hc_ge : 0 ≤ (G 0).snd := by
      have hfst_neg : (-G 0).fst ≤ 0 := he₀_neg.1
      change -(G 0).snd ≤ 0 at hfst_neg
      linarith
    have hG0_zero : G 0 = 0 := by
      ext <;> simp only [toProd_zero, Prod.fst_zero, Prod.snd_zero] <;> linarith
    have hG1_zero : G 1 = 0 := by
      ext <;> simp only [toProd_zero, Prod.fst_zero, Prod.snd_zero] <;> linarith
    funext i; fin_cases i
    · exact hG0_zero
    · exact hG1_zero
  have hd : HasGHDirDerivAt F ⟨(0, 1), zero_le_one⟩ 0 e₀ := by
    rw [hasGHDirDerivAt_def]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hval : |(0 + t • e₀) 0 - (0 + t • e₀) 1| = t := by
      simp [e₀, abs_of_pos ht]
    rw [hF0, markovSub_zero]
    dsimp only [F]
    rw [smul_of_nonneg (inv_nonneg.mpr ht.le)]
    ext
    · simp
    · change 1 = t⁻¹ * |(0 + t • e₀) 0 - (0 + t • e₀) 1|
      rw [hval, inv_mul_cancel₀ ht.ne']
  have hgh_eq : ghDirDeriv F 0 e₀ = ⟨(0, 1), zero_le_one⟩ := hd.ghDirDeriv_eq
  refine ⟨hconv, hcont, hsub_zero, hd, hgh_eq, fun G hG heq ↦ ?_⟩
  change G ∈ ghSubdiffVec F univ 0 at hG
  change intervalDot e₀ G = ghDirDeriv F 0 e₀ at heq
  rw [hsub_zero, mem_singleton_iff] at hG
  rw [hG, intervalDot_zero_right, hgh_eq] at heq
  have hsnd := congrArg (fun q : NonemptyInterval ℝ ↦ q.snd) heq
  change (0 : ℝ) = 1 at hsnd
  norm_num at hsnd

private lemma smul_unordered_real (c a b : ℝ) :
    c • unordered a b = unordered (c * a) (c * b) := by
  rcases le_total 0 c with hc | hc
  · rw [smul_of_nonneg hc]
    ext
    · change c * min a b = min (c * a) (c * b)
      exact mul_min_of_nonneg a b hc
    · change c * max a b = max (c * a) (c * b)
      exact mul_max_of_nonneg a b hc
  · rw [smul_of_nonpos hc]
    ext
    · change c * max a b = min (c * a) (c * b)
      rcases le_total a b with h | h
      · rw [max_eq_right h, min_eq_right (mul_le_mul_of_nonpos_left h hc)]
      · rw [max_eq_left h, min_eq_left (mul_le_mul_of_nonpos_left h hc)]
    · change c * min a b = max (c * a) (c * b)
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_left (mul_le_mul_of_nonpos_left h hc)]
      · rw [min_eq_right h, max_eq_right (mul_le_mul_of_nonpos_left h hc)]

/-- For any two continuous linear functionals `ℓ₁, ℓ₂ : StrongDual ℝ E` on a real seminormed space,
`v ↦ unordered (ℓ₁ v) (ℓ₂ v)` is a `gH`-continuous linear interval-valued function. -/
theorem isGHContinuousLinearIVF_unordered_strongDual {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (ℓ₁ ℓ₂ : StrongDual ℝ E) :
    IsGHContinuousLinearIVF (fun v : E ↦ unordered (ℓ₁ v) (ℓ₂ v)) := by
  refine ⟨⟨fun v c ↦ ?_, fun x y ↦ ?_⟩,
    NonemptyInterval.continuous_unordered.comp (ℓ₁.continuous.prodMk ℓ₂.continuous)⟩
  · dsimp only
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_unordered_real]
  · dsimp only
    have hmin_add_max : ∀ u w : ℝ, min u w + max u w = u + w := fun u w ↦ by
      rcases le_total u w with h | h <;> simp [h, add_comm]
    have hsum : (unordered (ℓ₁ x) (ℓ₂ x) + unordered (ℓ₁ y) (ℓ₂ y)).fst +
        (unordered (ℓ₁ x) (ℓ₂ x) + unordered (ℓ₁ y) (ℓ₂ y)).snd =
        (unordered (ℓ₁ (x + y)) (ℓ₂ (x + y))).fst +
        (unordered (ℓ₁ (x + y)) (ℓ₂ (x + y))).snd := by
      change (min (ℓ₁ x) (ℓ₂ x) + min (ℓ₁ y) (ℓ₂ y)) +
          (max (ℓ₁ x) (ℓ₂ x) + max (ℓ₁ y) (ℓ₂ y)) =
          min (ℓ₁ (x + y)) (ℓ₂ (x + y)) + max (ℓ₁ (x + y)) (ℓ₂ (x + y))
      rw [show (min (ℓ₁ x) (ℓ₂ x) + min (ℓ₁ y) (ℓ₂ y)) +
            (max (ℓ₁ x) (ℓ₂ x) + max (ℓ₁ y) (ℓ₂ y)) =
            (min (ℓ₁ x) (ℓ₂ x) + max (ℓ₁ x) (ℓ₂ x)) +
            (min (ℓ₁ y) (ℓ₂ y) + max (ℓ₁ y) (ℓ₂ y)) by ring,
        hmin_add_max, hmin_add_max, hmin_add_max, map_add, map_add]
      ring
    by_cases h1 : compLe (unordered (ℓ₁ x) (ℓ₂ x) + unordered (ℓ₁ y) (ℓ₂ y))
        (unordered (ℓ₁ (x + y)) (ℓ₂ (x + y)))
    · refine .inl ?_
      rcases (compLe_def _ _).mp h1 with ⟨ha, hb⟩
      ext <;> linarith
    · by_cases h2 : compLe (unordered (ℓ₁ (x + y)) (ℓ₂ (x + y)))
          (unordered (ℓ₁ x) (ℓ₂ x) + unordered (ℓ₁ y) (ℓ₂ y))
      · refine .inl ?_
        rcases (compLe_def _ _).mp h2 with ⟨ha, hb⟩
        ext <;> linarith
      · exact .inr ⟨h1, h2⟩

/-- Global Moreau--Rockafellar directional-derivative maximum formula on any real seminormed space
`E`: if `F : E → NonemptyInterval ℝ` is convex and `gH`-continuous on `Set.univ`, then at every
`x₀ : E` and in every direction `h : E`, `ghSubdiffLin F univ x₀` is nonempty,
`HasGHDirDerivAt F (ghDirDeriv F x₀ h) x₀ h` holds, and `ghDirDeriv F x₀ h` is the greatest element
under `compLe` of `{L h | L ∈ ghSubdiffLin F univ x₀}`. -/
theorem isGreatest_eval_ghSubdiffLin_univ {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → NonemptyInterval ℝ} (hF : IsConvexIVF univ F) (hcont : IsGHContinuousOn univ F)
    (x₀ h : E) :
    (ghSubdiffLin F univ x₀).Nonempty ∧
      HasGHDirDerivAt F (ghDirDeriv F x₀ h) x₀ h ∧
      (∃ L ∈ ghSubdiffLin F univ x₀, L h = ghDirDeriv F x₀ h) ∧
      (∀ L ∈ ghSubdiffLin F univ x₀, compLe (L h) (ghDirDeriv F x₀ h)) := by
  rcases isConvexIVF_iff_endpoints.mp hF with ⟨hf₁, hf₂⟩
  rcases isGHContinuousOn_iff_endpoints.mp hcont with ⟨hc₁, hc₂⟩
  have hca₁ : ContinuousAt (fun x ↦ (F x).fst) x₀ := (continuousOn_univ.mp hc₁).continuousAt
  have hca₂ : ContinuousAt (fun x ↦ (F x).snd) x₀ := (continuousOn_univ.mp hc₂).continuousAt
  have hx₀_int : x₀ ∈ interior (univ : Set E) := by simp
  have hd_u := hasGHDirDerivAt_of_mem_interior hF hx₀_int h
  rw [TauCeti.rightDirDerivOn_univ, TauCeti.rightDirDerivOn_univ] at hd_u
  have hgh_eq : ghDirDeriv F x₀ h =
      unordered (TauCeti.rightDirDeriv (fun x ↦ (F x).fst) x₀ h)
        (TauCeti.rightDirDeriv (fun x ↦ (F x).snd) x₀ h) := hd_u.ghDirDeriv_eq
  have hd : HasGHDirDerivAt F (ghDirDeriv F x₀ h) x₀ h := hgh_eq ▸ hd_u
  obtain ⟨ℓ₁, hℓ₁, hℓ₁h⟩ := (TauCeti.isGreatest_eval_subdifferential_coe hf₁ hca₁ h).1
  obtain ⟨ℓ₂, hℓ₂, hℓ₂h⟩ := (TauCeti.isGreatest_eval_subdifferential_coe hf₂ hca₂ h).1
  rw [TauCeti.mem_subdifferential_coe_iff] at hℓ₁ hℓ₂
  let L₀ : E → NonemptyInterval ℝ := fun v ↦ unordered (ℓ₁ v) (ℓ₂ v)
  have hL₀_mem : L₀ ∈ ghSubdiffLin F univ x₀ := by
    refine ⟨isGHContinuousLinearIVF_unordered_strongDual ℓ₁ ℓ₂, mem_univ x₀, fun x _ ↦ ?_⟩
    have hb₁ : ℓ₁ (x - x₀) ≤ (F x).fst - (F x₀).fst := by
      have h1 := hℓ₁ x
      change (F x₀).fst + ℓ₁ (x - x₀) ≤ (F x).fst at h1
      linarith
    have hb₂ : ℓ₂ (x - x₀) ≤ (F x).snd - (F x₀).snd := by
      have h2 := hℓ₂ x
      change (F x₀).snd + ℓ₂ (x - x₀) ≤ (F x).snd at h2
      linarith
    rw [compLe_def, fst_markovSub, snd_markovSub]
    exact ⟨min_le_min hb₁ hb₂, max_le_max hb₁ hb₂⟩
  have hL₀_eval : L₀ h = ghDirDeriv F x₀ h := by
    dsimp only at hℓ₁h hℓ₂h
    dsimp only [L₀]; rw [hℓ₁h, hℓ₂h, hgh_eq]
  have hub : ∀ L ∈ ghSubdiffLin F univ x₀, compLe (L h) (ghDirDeriv F x₀ h) := by
    intro L hL
    refine compLe_of_tendsto tendsto_const_nhds hd ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hdom := hL.2.2 (x₀ + t • h) (mem_univ _)
    rw [add_sub_cancel_left, hL.1.1.map_smul t h] at hdom
    have hscale := compLe_smul_of_nonneg (inv_nonneg.mpr ht.le) hdom
    rwa [← mul_smul_real, inv_mul_cancel₀ ht.ne', one_smul] at hscale
  exact ⟨⟨L₀, hL₀_mem⟩, hd, ⟨L₀, hL₀_mem, hL₀_eval⟩, hub⟩

private lemma isGHContinuousLinearIVF_comp_clm {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {L : E₂ → NonemptyInterval ℝ} (hL : IsGHContinuousLinearIVF L) (T : E₁ →L[ℝ] E₂) :
    IsGHContinuousLinearIVF (fun v : E₁ ↦ L (T v)) := by
  refine ⟨⟨fun v c ↦ by dsimp only; rw [map_smul, hL.1.1], fun x y ↦ ?_⟩, hL.2.comp T.continuous⟩
  dsimp only; rw [map_add]; exact hL.1.2 (T x) (T y)

/-- Directional-derivative maximum formula on any linear subspace
`Y : Submodule ℝ (EuclideanSpace ℝ (Fin n))`: if `F` is convex on `(Y : Set _)`, then `F` is
automatically `gH`-continuous on `(Y : Set _)`, and for every `x₀ ∈ Y` and `h ∈ Y`,
`ghSubdiffLin F (Y : Set _) x₀` is nonempty, `HasGHDirDerivAt F (ghDirDeriv F x₀ h) x₀ h` holds,
and `ghDirDeriv F x₀ h` is the greatest element under `compLe` of
`{L h | L ∈ ghSubdiffLin F (Y : Set _) x₀}`. -/
theorem isGreatest_eval_ghSubdiffLin {n : ℕ}
    (Y : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    (hF : IsConvexIVF (Y : Set (EuclideanSpace ℝ (Fin n))) F)
    {x₀ h : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Y) (hh : h ∈ Y) :
    IsGHContinuousOn (Y : Set (EuclideanSpace ℝ (Fin n))) F ∧
      (ghSubdiffLin F (Y : Set (EuclideanSpace ℝ (Fin n))) x₀).Nonempty ∧
      HasGHDirDerivAt F (ghDirDeriv F x₀ h) x₀ h ∧
      (∃ L ∈ ghSubdiffLin F (Y : Set (EuclideanSpace ℝ (Fin n))) x₀, L h = ghDirDeriv F x₀ h) ∧
      (∀ L ∈ ghSubdiffLin F (Y : Set (EuclideanSpace ℝ (Fin n))) x₀,
        compLe (L h) (ghDirDeriv F x₀ h)) := by
  let FY : Y → NonemptyInterval ℝ := fun y ↦ F y
  have hFY_conv : IsConvexIVF univ FY :=
    ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ hF.2 y₁.2 y₂.2 ha hb hab⟩
  have hFY_cont : IsGHContinuousOn univ FY :=
    hFY_conv.isGHContinuousOn_of_isOpen isOpen_univ
  have hF_cont : IsGHContinuousOn (Y : Set (EuclideanSpace ℝ (Fin n))) F :=
    isGHContinuousOn_iff_continuousOn.mpr
      (continuousOn_iff_continuous_domRestrict.mpr
        (continuousOn_univ.mp (isGHContinuousOn_iff_continuousOn.mp hFY_cont)))
  rcases isGreatest_eval_ghSubdiffLin_univ hFY_conv hFY_cont ⟨x₀, hx₀⟩ ⟨h, hh⟩ with
    ⟨_, hdY, ⟨LY, hLY, hLYh⟩, _⟩
  have hgh_eq : ghDirDeriv FY ⟨x₀, hx₀⟩ ⟨h, hh⟩ = ghDirDeriv F x₀ h := rfl
  have hd : HasGHDirDerivAt F (ghDirDeriv F x₀ h) x₀ h := hgh_eq ▸ hdY
  let L₀ : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ :=
    fun v ↦ LY (Y.orthogonalProjectionOnto v)
  have hL₀_mem : L₀ ∈ ghSubdiffLin F (Y : Set (EuclideanSpace ℝ (Fin n))) x₀ := by
    refine ⟨isGHContinuousLinearIVF_comp_clm hLY.1 Y.orthogonalProjectionOnto, hx₀,
      fun x hx ↦ ?_⟩
    have hproj : Y.orthogonalProjectionOnto (x - x₀) = (⟨x, hx⟩ - ⟨x₀, hx₀⟩ : Y) := by
      have hsub : (x - x₀ : EuclideanSpace ℝ (Fin n)) = ((⟨x, hx⟩ - ⟨x₀, hx₀⟩ : Y) : _) := rfl
      rw [hsub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    dsimp only [L₀]
    rw [hproj]
    exact hLY.2.2 ⟨x, hx⟩ (mem_univ _)
  have hL₀_eval : L₀ h = ghDirDeriv F x₀ h := by
    dsimp only [L₀]
    have hproj : Y.orthogonalProjectionOnto h = (⟨h, hh⟩ : Y) :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨h, hh⟩
    rw [hproj, hLYh, hgh_eq]
  have hub : ∀ L ∈ ghSubdiffLin F (Y : Set (EuclideanSpace ℝ (Fin n))) x₀,
      compLe (L h) (ghDirDeriv F x₀ h) := by
    intro L hL
    refine compLe_of_tendsto tendsto_const_nhds hd ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hxt : x₀ + t • h ∈ Y := Y.add_mem hx₀ (Y.smul_mem t hh)
    have hdom := hL.2.2 (x₀ + t • h) hxt
    rw [add_sub_cancel_left, hL.1.1.map_smul t h] at hdom
    have hscale := compLe_smul_of_nonneg (inv_nonneg.mpr ht.le) hdom
    rwa [← mul_smul_real, inv_mul_cancel₀ ht.ne', one_smul] at hscale
  exact ⟨hF_cont, ⟨L₀, hL₀_mem⟩, hd, ⟨L₀, hL₀_mem, hL₀_eval⟩, hub⟩


end Papers.arxiv_2104_07497
