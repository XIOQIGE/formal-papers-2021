/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osamu Hatori, "The Mazur–Ulam property for
   uniform algebras", arXiv:2107.01515, https://arxiv.org/abs/2107.01515, DOI:
   https://doi.org/10.4064/sm210703-11-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01515.RealSpaces
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Compactification.StoneCech
public import TauCeti.MeasureTheory.Function.Lp.LinftyAlgebra

import PaperLib.Topology.ContinuousMap.ExtremePoints

/-!
# Real Banach Space Examples and `C(X, \mathbb{R})` Isometric Identifications

This module formalizes Hatori's `Example \ref{er}` (`main.tex:953-959`), including the refutation of
literal condition `(r)` and its sharp Choquet-restricted repair, as well as the `C(X, \mathbb{R})`
isometric identifications for `\ell^\infty(\Gamma, \mathbb{R})` (`Example \ref{examp2.4}`,
`main.tex:1074-1077`) and `L^\infty(\mu, \mathbb{R})` (`Example \ref{examp2.5}`,
`main.tex:1083-1086`).

## Main declarations

* `Papers.arxiv_2107_01515.hatoriExampleSubspace`,
  `Papers.arxiv_2107_01515.isClosed_hatoriExampleSubspace`,
  `Papers.arxiv_2107_01515.separatesPoints_hatoriExampleSubspace`,
  `Papers.arxiv_2107_01515.hatoriExampleSubspace_iso_Icc`,
  `Papers.arxiv_2107_01515.choquetBoundary_hatoriExampleSubspace`,
  `Papers.arxiv_2107_01515.hatoriExampleSubspace_not_satisfiesConditionR`,
  `Papers.arxiv_2107_01515.hatoriExampleSubspace_satisfiesChoquetConditionR`:
  Hatori's subspace on `(0, 2]`, its isometric identification with `C([1, 2], \mathbb{R})`,
  Choquet boundary `[1, 2]`, refutation of literal condition `(r)` at `y = 1`, and proof of
  the repaired Choquet-restricted condition.
* `Papers.arxiv_2107_01515.bcfStoneCechEquiv`,
  `Papers.arxiv_2107_01515.lpInftyEquivBCF`,
  `Papers.arxiv_2107_01515.ellInfty_equiv_continuous`:
  isometric `C(X, \mathbb{R})` identification for `\ell^\infty(\Gamma, \mathbb{R})` via
  Stone–Čech compactification.
* `Papers.arxiv_2107_01515.lpInfty_real_equiv_continuous`:
  real-linear isometric `C(X, \mathbb{R})` identification for `L^\infty(\mu, \mathbb{R})` via
  Gelfand duality.

## Formalization notes

* `Example \ref{er}` (`main.tex:953-959`) claims literal condition `(r)` for
  `hatoriExampleSubspace`, which fails at `y = 1` (`hatoriExampleSubspace_not_satisfiesConditionR`).
  The repaired property `SatisfiesChoquetConditionR` holds for `hatoriExampleSubspace`
  (`hatoriExampleSubspace_satisfiesChoquetConditionR`) and suffices for
  `subspace_realMSet_eq_faceAt`.
-/

public section

open Set Metric Topology
open scoped ZeroAtInfty ENNReal

namespace Papers.arxiv_2107_01515

section ExampleER

/-- Hatori's example subspace (`Example \ref{er}`, `main.tex:955-958`):
`E = {f ∈ C₀((0, 2], ℝ) | ∃ a, ∀ t ≤ 1, f t = a * t}`. -/
def hatoriExampleSubspace : Submodule ℝ C₀(Set.Ioc (0 : ℝ) 2, ℝ) where
  carrier := {f | ∃ a : ℝ, ∀ t : Set.Ioc (0 : ℝ) 2, (t : ℝ) ≤ 1 → f t = a * (t : ℝ)}
  zero_mem' := ⟨0, fun t _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, fun t ht ↦ ?_⟩
    change f t + g t = (a + b) * (t : ℝ)
    rw [ha t ht, hb t ht, add_mul]
  smul_mem' := by
    rintro c f ⟨a, ha⟩
    refine ⟨c * a, fun t ht ↦ ?_⟩
    change c * f t = (c * a) * (t : ℝ)
    rw [ha t ht, mul_assoc]

theorem hatoriExampleSubspace_def :
    (hatoriExampleSubspace : Set C₀(Set.Ioc (0 : ℝ) 2, ℝ)) =
      {f | ∃ a : ℝ, ∀ t : Set.Ioc (0 : ℝ) 2, (t : ℝ) ≤ 1 → f t = a * (t : ℝ)} := by
  rfl

@[simp, grind =]
theorem mem_hatoriExampleSubspace_iff {f : C₀(Set.Ioc (0 : ℝ) 2, ℝ)} :
    f ∈ hatoriExampleSubspace ↔
      ∃ a : ℝ, ∀ t : Set.Ioc (0 : ℝ) 2, (t : ℝ) ≤ 1 → f t = a * (t : ℝ) :=
  Iff.rfl

private noncomputable def hatoriOne : Set.Ioc (0 : ℝ) 2 := ⟨1, by norm_num⟩

/-- `hatoriExampleSubspace` is closed in `C₀((0, 2], ℝ)`. -/
theorem isClosed_hatoriExampleSubspace :
    IsClosed (hatoriExampleSubspace : Set C₀(Set.Ioc (0 : ℝ) 2, ℝ)) := by
  have heq : (hatoriExampleSubspace : Set C₀(Set.Ioc (0 : ℝ) 2, ℝ)) =
      ⋂ t : {t : Set.Ioc (0 : ℝ) 2 // (t : ℝ) ≤ 1},
        {f : C₀(Set.Ioc (0 : ℝ) 2, ℝ) | f t.1 = f hatoriOne * (t.1 : ℝ)} := by
    ext f
    simp only [SetLike.mem_coe, mem_hatoriExampleSubspace_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha⟩ t
      have ha_eq : f hatoriOne = a := by simpa [hatoriOne] using ha hatoriOne le_rfl
      rw [ha_eq]
      exact ha t.1 t.2
    · intro hf
      exact ⟨f hatoriOne, fun t ht ↦ hf ⟨t, ht⟩⟩
  rw [heq]
  have heval (x : Set.Ioc (0 : ℝ) 2) :
      Continuous (fun f : C₀(Set.Ioc (0 : ℝ) 2, ℝ) ↦ f x) := by
    simpa only [← ZeroAtInftyContinuousMap.evalCLM_apply ℝ x] using
      (ZeroAtInftyContinuousMap.evalCLM ℝ x).continuous
  refine isClosed_iInter fun t ↦ isClosed_eq (heval t.1) ((heval hatoriOne).mul continuous_const)

/-- Helper: extending `g : C([1, 2], ℝ)` linearly to `(0, 1]` yields an element of
`hatoriExampleSubspace`. -/
private noncomputable def hatoriExtend (g : C(Set.Icc (1 : ℝ) 2, ℝ)) :
    C₀(Set.Ioc (0 : ℝ) 2, ℝ) where
  toFun t :=
    min (t : ℝ) 1 *
      g ⟨max (t : ℝ) 1, ⟨le_max_right _ _, max_le (mem_Ioc.mp t.2).2 (by norm_num)⟩⟩
  continuous_toFun := by
    refine Continuous.mul (continuous_subtype_val.min continuous_const) ?_
    refine g.continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.max continuous_const
  zero_at_infty' := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.Eventually, Filter.mem_cocompact]
    let M : ℝ := |g ⟨1, by norm_num⟩| + 1
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min (1 / 2) (ε / (2 * M))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    let K : Set (Set.Ioc (0 : ℝ) 2) := Subtype.val ⁻¹' Set.Icc δ 2
    have hK_comp : IsCompact K := by
      have heq : K = (fun x : Set.Icc δ 2 ↦
          (⟨x.1, ⟨lt_of_lt_of_le hδ_pos (mem_Icc.mp x.2).1, (mem_Icc.mp x.2).2⟩⟩ :
            Set.Ioc (0 : ℝ) 2)) '' Set.univ := by
        ext t
        simp only [K, mem_preimage, mem_image, mem_univ, true_and, Subtype.exists]
        constructor
        · intro ht
          exact ⟨t.1, ht, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact hx
      rw [heq]
      refine isCompact_univ.image ?_
      exact Continuous.subtype_mk continuous_subtype_val _
    refine ⟨K, hK_comp, fun t htK ↦ ?_⟩
    have ht_lt : (t : ℝ) < δ := by
      by_contra hge
      push Not at hge
      exact htK ⟨hge, (mem_Ioc.mp t.2).2⟩
    have ht_le1 : (t : ℝ) ≤ 1 := by linarith [min_le_left (1 / 2) (ε / (2 * M))]
    have ht_gt0 : 0 < (t : ℝ) := (mem_Ioc.mp t.2).1
    change dist (min (t : ℝ) 1 *
      g ⟨max (t : ℝ) 1, ⟨le_max_right _ _, max_le (mem_Ioc.mp t.2).2 (by norm_num)⟩⟩) 0 < ε
    have hm : (⟨max (t : ℝ) 1, ⟨le_max_right _ _, max_le (mem_Ioc.mp t.2).2 (by norm_num)⟩⟩ :
        Set.Icc (1 : ℝ) 2) = ⟨1, by norm_num⟩ := Subtype.ext (max_eq_right ht_le1)
    rw [Real.dist_eq, sub_zero, min_eq_left ht_le1, hm, abs_mul, abs_of_pos ht_gt0]
    have ht_lt2 : (t : ℝ) < ε / (2 * M) := lt_of_lt_of_le ht_lt (min_le_right _ _)
    calc
      (t : ℝ) * |g ⟨1, by norm_num⟩| < (ε / (2 * M)) * M := by
        refine mul_lt_mul' ht_lt2.le (by linarith : |g ⟨1, by norm_num⟩| < M)
          (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hM_pos.ne']
      _ < ε := half_lt_self hε

private lemma hatoriExtend_apply_of_le_one (g : C(Set.Icc (1 : ℝ) 2, ℝ))
    {t : Set.Ioc (0 : ℝ) 2} (ht : (t : ℝ) ≤ 1) :
    hatoriExtend g t = g ⟨1, by norm_num⟩ * (t : ℝ) := by
  change min (t : ℝ) 1 * g ⟨max (t : ℝ) 1, _⟩ = g ⟨1, by norm_num⟩ * (t : ℝ)
  rw [min_eq_left ht]
  have hm : (⟨max (t : ℝ) 1, ⟨le_max_right _ _, max_le (mem_Ioc.mp t.2).2 (by norm_num)⟩⟩ :
      Set.Icc (1 : ℝ) 2) = ⟨1, by norm_num⟩ := Subtype.ext (max_eq_right ht)
  rw [hm, mul_comm]

private lemma hatoriExtend_apply_of_one_le (g : C(Set.Icc (1 : ℝ) 2, ℝ))
    {t : Set.Ioc (0 : ℝ) 2} (ht : 1 ≤ (t : ℝ)) :
    hatoriExtend g t = g ⟨(t : ℝ), ⟨ht, (mem_Ioc.mp t.2).2⟩⟩ := by
  change min (t : ℝ) 1 * g ⟨max (t : ℝ) 1, _⟩ = g ⟨(t : ℝ), ⟨ht, (mem_Ioc.mp t.2).2⟩⟩
  rw [min_eq_right ht, one_mul]
  congr 1
  exact Subtype.ext (max_eq_left ht)

private lemma abs_coe_le_norm (f : hatoriExampleSubspace) (z : Set.Ioc (0 : ℝ) 2) :
    |f.1 z| ≤ ‖f‖ := by
  simpa [Real.norm_eq_abs] using (f.1.toBCF.norm_coe_le_norm z).trans_eq f.1.norm_toBCF_eq_norm

/-- Linear isometric equivalence between `hatoriExampleSubspace` and `C([1, 2], ℝ)`. -/
noncomputable def hatoriExampleSubspace_iso_Icc :
    hatoriExampleSubspace ≃ₗᵢ[ℝ] C(Set.Icc (1 : ℝ) 2, ℝ) where
  toFun f :=
    { toFun := fun x ↦
        f.1 ⟨x.1, mem_Ioc.mpr ⟨lt_of_lt_of_le zero_lt_one (mem_Icc.mp x.2).1, (mem_Icc.mp x.2).2⟩⟩
      continuous_toFun :=
        (map_continuous f.1).comp (Continuous.subtype_mk continuous_subtype_val _) }
  invFun g := ⟨hatoriExtend g, g ⟨1, by norm_num⟩, fun t ht ↦
    hatoriExtend_apply_of_le_one g ht⟩
  left_inv f := by
    ext t
    obtain ⟨a, ha⟩ := f.2
    have ha1 : f.1 hatoriOne = a := by simpa [hatoriOne] using ha hatoriOne le_rfl
    rcases le_or_gt (t : ℝ) 1 with ht1 | ht1
    · change hatoriExtend _ t = f.1 t
      rw [hatoriExtend_apply_of_le_one _ ht1]
      change f.1 hatoriOne * (t : ℝ) = f.1 t
      rw [ha1, ha t ht1]
    · change hatoriExtend _ t = f.1 t
      rw [hatoriExtend_apply_of_one_le _ ht1.le]
      rfl
  right_inv g := by
    ext x
    change hatoriExtend g
      ⟨x.1, ⟨lt_of_lt_of_le zero_lt_one (mem_Icc.mp x.2).1, (mem_Icc.mp x.2).2⟩⟩ = g x
    rw [hatoriExtend_apply_of_one_le g (mem_Icc.mp x.2).1]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let g : C(Set.Icc (1 : ℝ) 2, ℝ) :=
      { toFun := fun x ↦
          f.1 ⟨x.1, ⟨lt_of_lt_of_le zero_lt_one (mem_Icc.mp x.2).1, (mem_Icc.mp x.2).2⟩⟩
        continuous_toFun :=
          (map_continuous f.1).comp (Continuous.subtype_mk continuous_subtype_val _) }
    change ‖g‖ = ‖f‖
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro x
      simpa [g, Real.norm_eq_abs] using abs_coe_le_norm f
        ⟨x.1, ⟨lt_of_lt_of_le zero_lt_one (mem_Icc.mp x.2).1, (mem_Icc.mp x.2).2⟩⟩
    · change ‖f.1‖ ≤ ‖g‖
      rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
        BoundedContinuousFunction.norm_le (norm_nonneg g)]
      intro t
      rw [ZeroAtInftyContinuousMap.toBCF_apply, Real.norm_eq_abs]
      obtain ⟨a, ha⟩ := f.2
      have ha1 : a = g ⟨1, by norm_num⟩ := by
        have h := ha hatoriOne le_rfl
        simpa [g, hatoriOne] using h.symm
      rcases le_or_gt (t : ℝ) 1 with ht1 | ht1
      · rw [ha t ht1, ha1, abs_mul, abs_of_pos (mem_Ioc.mp t.2).1]
        have hg1 : |g ⟨1, by norm_num⟩| ≤ ‖g‖ := by
          simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨1, by norm_num⟩
        calc
          |g ⟨1, by norm_num⟩| * (t : ℝ) ≤ ‖g‖ * 1 :=
            mul_le_mul hg1 ht1 (mem_Ioc.mp t.2).1.le (norm_nonneg g)
          _ = ‖g‖ := mul_one ‖g‖
      · have hg_val : f.1 t = g ⟨t.1, ⟨ht1.le, (mem_Ioc.mp t.2).2⟩⟩ := rfl
        rw [hg_val]
        simpa [Real.norm_eq_abs] using g.norm_coe_le_norm ⟨t.1, ⟨ht1.le, (mem_Ioc.mp t.2).2⟩⟩

@[simp]
theorem hatoriExampleSubspace_iso_Icc_apply (f : hatoriExampleSubspace)
    (x : Set.Icc (1 : ℝ) 2) :
    hatoriExampleSubspace_iso_Icc f x =
      f.1 ⟨x.1, ⟨lt_of_lt_of_le zero_lt_one (mem_Icc.mp x.2).1, (mem_Icc.mp x.2).2⟩⟩ := by
  rfl

@[simp]
theorem hatoriExampleSubspace_iso_Icc_symm_apply (g : C(Set.Icc (1 : ℝ) 2, ℝ))
    (t : Set.Ioc (0 : ℝ) 2) :
    (hatoriExampleSubspace_iso_Icc.symm g).1 t =
      if ht : (t : ℝ) ≤ 1 then g ⟨1, by norm_num⟩ * (t : ℝ)
      else g ⟨(t : ℝ), ⟨le_of_not_ge ht, (mem_Ioc.mp t.2).2⟩⟩ := by
  change hatoriExtend g t = _
  split_ifs with ht
  · exact hatoriExtend_apply_of_le_one g ht
  · exact hatoriExtend_apply_of_one_le g (le_of_not_ge ht)

/-- `hatoriExampleSubspace` is nontrivial. -/
theorem nontrivial_hatoriExampleSubspace : Nontrivial hatoriExampleSubspace := by
  have : Nontrivial C(Set.Icc (1 : ℝ) 2, ℝ) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (DFunLike.congr_fun h ⟨1, by norm_num⟩)⟩⟩
  exact hatoriExampleSubspace_iso_Icc.toLinearEquiv.toEquiv.nontrivial

/-- `hatoriExampleSubspace` separates points of `(0, 2]`. -/
theorem separatesPoints_hatoriExampleSubspace :
    subspaceSeparatesPoints hatoriExampleSubspace := by
  rw [subspaceSeparatesPoints_iff]
  intro t₁ t₂ hne
  have hval_ne : (t₁ : ℝ) ≠ (t₂ : ℝ) := fun h ↦ hne (Subtype.ext h)
  let e1 : hatoriExampleSubspace := hatoriExampleSubspace_iso_Icc.symm 1
  let g1 : C(Set.Icc (1 : ℝ) 2, ℝ) :=
    { toFun := fun x ↦ 1 - (x : ℝ)
      continuous_toFun := continuous_const.sub continuous_subtype_val }
  let e2 : hatoriExampleSubspace := hatoriExampleSubspace_iso_Icc.symm g1
  by_cases h1 : (t₁ : ℝ) ≤ 1 ∧ (t₂ : ℝ) ≤ 1
  · refine ⟨e1.1, e1.2, ?_⟩
    have ht₁ : e1.1 t₁ = (t₁ : ℝ) := by
      change (hatoriExampleSubspace_iso_Icc.symm 1).1 t₁ = (t₁ : ℝ)
      rw [hatoriExampleSubspace_iso_Icc_symm_apply]
      simp [h1.1]
    have ht₂ : e1.1 t₂ = (t₂ : ℝ) := by
      change (hatoriExampleSubspace_iso_Icc.symm 1).1 t₂ = (t₂ : ℝ)
      rw [hatoriExampleSubspace_iso_Icc_symm_apply]
      simp [h1.2]
    rw [ht₁, ht₂]
    exact hval_ne
  · refine ⟨e2.1, e2.2, ?_⟩
    have he2 : ∀ t : Set.Ioc (0 : ℝ) 2, e2.1 t = if (t : ℝ) ≤ 1 then 0 else 1 - (t : ℝ) := by
      intro t
      change (hatoriExampleSubspace_iso_Icc.symm g1).1 t = _
      rw [hatoriExampleSubspace_iso_Icc_symm_apply]
      split_ifs with ht <;> simp [g1]
    rw [he2 t₁, he2 t₂]
    rcases le_or_gt (t₁ : ℝ) 1 with ht1 | ht1 <;> rcases le_or_gt (t₂ : ℝ) 1 with ht2 | ht2
    · exact absurd ⟨ht1, ht2⟩ h1
    · simp only [ht1, ↓reduceIte, not_le.mpr ht2]
      linarith
    · simp only [not_le.mpr ht1, ↓reduceIte, ht2]
      linarith
    · simp only [not_le.mpr ht1, ↓reduceIte, not_le.mpr ht2]
      intro heq
      exact hval_ne (by linarith)

/-- The Choquet boundary of `hatoriExampleSubspace` is `[1, 2]` (`main.tex:958`). -/
theorem choquetBoundary_hatoriExampleSubspace :
    choquetBoundarySubspace hatoriExampleSubspace =
      {t : Set.Ioc (0 : ℝ) 2 | (t : ℝ) ∈ Set.Icc 1 2} := by
  have : Nonempty (Set.Icc (1 : ℝ) 2) := ⟨⟨1, by norm_num⟩⟩
  let e := hatoriExampleSubspace_iso_Icc
  ext t
  rw [mem_choquetBoundarySubspace_iff, mem_ofPred_eq]
  constructor
  · intro ht
    have ht' : e.dualReal.symm (subspaceEvalDual hatoriExampleSubspace t) ∈
        Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ C(Set.Icc (1 : ℝ) 2, ℝ)) 1) :=
      e.dualReal.symm.mem_extremePoints_closedBall_iff.mpr ht
    rw [ContinuousMap.mem_extremePoints_dual_closedBall_one_iff] at ht'
    obtain ⟨x, ζ, hζ, hfun⟩ := ht'
    have h1 := DFunLike.congr_fun hfun (1 : C(Set.Icc (1 : ℝ) 2, ℝ))
    rw [LinearIsometryEquiv.dualReal_symm_apply, _root_.smul_apply,
      ContinuousMap.evalCLM_apply, smul_eq_mul] at h1
    have hval1 : (1 : C(Set.Icc (1 : ℝ) 2, ℝ)) x = 1 := rfl
    have hval_e : (e.symm 1).1 t = min (t : ℝ) 1 := by
      change hatoriExtend 1 t = min (t : ℝ) 1
      change min (t : ℝ) 1 * (1 : C(Set.Icc (1 : ℝ) 2, ℝ)) _ = min (t : ℝ) 1
      rw [ContinuousMap.one_apply, mul_one]
    have heq_t : min (t : ℝ) 1 = ζ := by
      simpa [subspaceEvalDual_apply, hval1, hval_e] using h1
    have hζ_cases : ζ = 1 ∨ ζ = -1 := by
      simpa [Real.norm_eq_abs] using (abs_eq zero_le_one).mp hζ
    have hζ_pos : 0 < ζ := by
      rw [← heq_t]
      exact lt_min (mem_Ioc.mp t.2).1 zero_lt_one
    have hζ1 : ζ = 1 := by
      rcases hζ_cases with rfl | rfl
      · rfl
      · linarith
    have ht1 : 1 ≤ (t : ℝ) := by
      have : min (t : ℝ) 1 = 1 := heq_t.trans hζ1
      exact min_eq_right_iff.mp this
    exact ⟨ht1, (mem_Ioc.mp t.2).2⟩
  · intro ht
    let x : Set.Icc (1 : ℝ) 2 := ⟨t.1, ht⟩
    have hx_ext : (1 : ℝ) • ContinuousMap.evalCLM ℝ x ∈
        Set.extremePoints ℝ (closedBall (0 : StrongDual ℝ C(Set.Icc (1 : ℝ) 2, ℝ)) 1) :=
      ContinuousMap.mem_extremePoints_dual_closedBall_one_iff.mpr
        ⟨x, 1, by simp, rfl⟩
    rw [one_smul] at hx_ext
    have he_eq : e.dualReal (ContinuousMap.evalCLM ℝ x) =
        subspaceEvalDual hatoriExampleSubspace t := by
      ext f
      rw [LinearIsometryEquiv.dualReal_apply, ContinuousMap.evalCLM_apply,
        subspaceEvalDual_apply]
      rfl
    rw [← he_eq]
    exact e.dualReal.mem_extremePoints_closedBall_iff.mpr hx_ext

/-- **Refutation of `Example \ref{er}` literal claim** (`main.tex:958`): `hatoriExampleSubspace`
does NOT satisfy literal condition `(r)` (tested at `y = 1`, `V = (1/2, 3/2)`, `ε = 1/4`). -/
theorem hatoriExampleSubspace_not_satisfiesConditionR :
    ¬ SatisfiesConditionR hatoriExampleSubspace := by
  intro hR
  rw [satisfiesConditionR_iff] at hR
  let y : Set.Ioc (0 : ℝ) 2 := hatoriOne
  have hy : y ∈ choquetBoundarySubspace hatoriExampleSubspace := by
    rw [choquetBoundary_hatoriExampleSubspace]
    exact ⟨le_rfl, by norm_num [y, hatoriOne]⟩
  let V : Set (Set.Ioc (0 : ℝ) 2) := {t | (1 / 2 : ℝ) < (t : ℝ) ∧ (t : ℝ) < 3 / 2}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const continuous_subtype_val).inter
      (isOpen_lt continuous_subtype_val continuous_const)
  have hyV : y ∈ V := ⟨by norm_num [y, hatoriOne], by norm_num [y, hatoriOne]⟩
  obtain ⟨u, huE, huy, -, huV⟩ := hR y hy V (hV_open.mem_nhds hyV) (1 / 4) (by norm_num)
  obtain ⟨a, ha⟩ := mem_hatoriExampleSubspace_iff.mp huE
  have ha1 : a = 1 := by
    have h := ha y (by norm_num [y, hatoriOne])
    rw [huy] at h
    simpa [y, hatoriOne] using h.symm
  let z : Set.Ioc (0 : ℝ) 2 := ⟨1 / 2, by norm_num⟩
  have hz_notV : z ∉ V := fun hz ↦ by
    have : (1 / 2 : ℝ) < 1 / 2 := hz.1
    linarith
  have huz_val : u z = 1 / 2 := by
    have h := ha z (by norm_num [z])
    rw [ha1] at h
    simpa [z] using h
  have huz_le : u z ≤ 1 / 4 := huV z hz_notV
  linarith

/-- **Sharp repair of `Example \ref{er}`**: `hatoriExampleSubspace` satisfies the
Choquet-restricted condition `SatisfiesChoquetConditionR`. -/
theorem hatoriExampleSubspace_satisfiesChoquetConditionR :
    SatisfiesChoquetConditionR hatoriExampleSubspace := by
  rw [satisfiesChoquetConditionR_iff]
  intro y hy V hV ε hε
  rw [choquetBoundary_hatoriExampleSubspace] at hy
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hV
  let g : C(Set.Icc (1 : ℝ) 2, ℝ) :=
    { toFun := fun x ↦ max 0 (1 - |(x : ℝ) - (y : ℝ)| / δ)
      continuous_toFun := continuous_const.max
        (continuous_const.sub (((continuous_subtype_val.sub continuous_const).abs).div_const δ)) }
  let uE := hatoriExampleSubspace_iso_Icc.symm g
  refine ⟨uE.1, uE.2, ?_, ?_, ?_⟩
  · change (hatoriExampleSubspace_iso_Icc.symm g).1 y = 1
    rw [hatoriExampleSubspace_iso_Icc_symm_apply]
    split_ifs with hy1
    · have hy_eq : (y : ℝ) = 1 := le_antisymm hy1 (mem_Icc.mp hy).1
      rw [hy_eq, mul_one]
      simp [g, hy_eq]
    · simp [g]
  · intro z
    change 0 ≤ (hatoriExampleSubspace_iso_Icc.symm g).1 z ∧
      (hatoriExampleSubspace_iso_Icc.symm g).1 z ≤ 1
    rw [hatoriExampleSubspace_iso_Icc_symm_apply]
    have hg01 : ∀ x : Set.Icc (1 : ℝ) 2, 0 ≤ g x ∧ g x ≤ 1 := fun x ↦ by
      refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
      have hdiv : 0 ≤ |(x : ℝ) - (y : ℝ)| / δ := by positivity
      linarith
    split_ifs with hz1
    · obtain ⟨hg0, hg1⟩ := hg01 ⟨1, by norm_num⟩
      refine ⟨mul_nonneg hg0 (mem_Ioc.mp z.2).1.le, ?_⟩
      exact (mul_le_mul hg1 hz1 (mem_Ioc.mp z.2).1.le zero_le_one).trans_eq (one_mul 1)
    · exact hg01 ⟨z.1, ⟨le_of_not_ge hz1, (mem_Ioc.mp z.2).2⟩⟩
  · intro z ⟨hz_choq, hzV⟩
    rw [choquetBoundary_hatoriExampleSubspace] at hz_choq
    change (hatoriExampleSubspace_iso_Icc.symm g).1 z ≤ ε
    rw [hatoriExampleSubspace_iso_Icc_symm_apply]
    have hnot_ball : z ∉ ball y δ := fun h ↦ hzV (hball h)
    rw [mem_ball, not_lt, Subtype.dist_eq, Real.dist_eq] at hnot_ball
    have hdiv_ge : 1 ≤ |(z : ℝ) - (y : ℝ)| / δ := (one_le_div hδ_pos).mpr hnot_ball
    have hg_zero : ∀ hx : 1 ≤ (z : ℝ),
        g ⟨(z : ℝ), ⟨hx, (mem_Ioc.mp z.2).2⟩⟩ = 0 := fun hx ↦ by
      dsimp only [g]
      exact max_eq_left (by linarith)
    split_ifs with hz1
    · have hz_eq : (z : ℝ) = 1 := le_antisymm hz1 (mem_Icc.mp hz_choq).1
      have h1 : g ⟨1, by norm_num⟩ = 0 := by
        have := hg_zero (mem_Icc.mp hz_choq).1
        simpa [hz_eq] using this
      rw [h1, zero_mul]
      exact hε.le
    · rw [hg_zero (le_of_not_ge hz1)]
      exact hε.le

end ExampleER

section FunctionSpaceEquivs

open BoundedContinuousFunction

private noncomputable def bcfToCompact {Γ : Type*} [TopologicalSpace Γ] (f : Γ →ᵇ ℝ) :
    Γ → Set.Icc (-‖f‖) ‖f‖ :=
  fun x ↦ ⟨f x, abs_le.mp (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)⟩

private lemma continuous_bcfToCompact {Γ : Type*} [TopologicalSpace Γ] (f : Γ →ᵇ ℝ) :
    Continuous (bcfToCompact f) :=
  Continuous.subtype_mk (map_continuous f) _

private noncomputable def bcfStoneCechFun {Γ : Type*} [TopologicalSpace Γ] (f : Γ →ᵇ ℝ) :
    C(StoneCech Γ, ℝ) where
  toFun z := (stoneCechExtend (continuous_bcfToCompact f) z).1
  continuous_toFun :=
    continuous_subtype_val.comp (continuous_stoneCechExtend (continuous_bcfToCompact f))

private lemma bcfStoneCechFun_unit {Γ : Type*} [TopologicalSpace Γ] (f : Γ →ᵇ ℝ) (x : Γ) :
    bcfStoneCechFun f (stoneCechUnit x) = f x := by
  change (stoneCechExtend (continuous_bcfToCompact f) (stoneCechUnit x)).1 = f x
  rw [stoneCechExtend_stoneCechUnit]
  rfl

/-- Any `BoundedContinuousFunction Γ ℝ` isometrically extends to `C(StoneCech Γ, ℝ)` via
`stoneCechExtend` on the compact range `Icc (-‖f‖) ‖f‖`. -/
noncomputable def bcfStoneCechEquiv (Γ : Type*) [TopologicalSpace Γ] :
    (Γ →ᵇ ℝ) ≃ₗᵢ[ℝ] C(StoneCech Γ, ℝ) where
  toFun f := bcfStoneCechFun f
  invFun g :=
    { toFun := fun x ↦ g (stoneCechUnit x)
      continuous_toFun := (map_continuous g).comp continuous_stoneCechUnit
      map_bounded' := ⟨2 * ‖g‖, fun x y ↦ by
        calc
          dist (g (stoneCechUnit x)) (g (stoneCechUnit y))
              ≤ dist (g (stoneCechUnit x)) 0 + dist 0 (g (stoneCechUnit y)) := dist_triangle _ _ _
          _ = ‖g (stoneCechUnit x)‖ + ‖g (stoneCechUnit y)‖ := by
            rw [dist_zero_right, dist_zero_left]
          _ ≤ ‖g‖ + ‖g‖ := add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _)
          _ = 2 * ‖g‖ := by ring⟩ }
  left_inv f := by
    ext x
    exact bcfStoneCechFun_unit f x
  right_inv g := by
    apply DFunLike.coe_injective
    refine stoneCech_hom_ext (map_continuous (bcfStoneCechFun _)) (map_continuous g) ?_
    ext x
    exact bcfStoneCechFun_unit _ x
  map_add' f₁ f₂ := by
    apply DFunLike.coe_injective
    refine stoneCech_hom_ext (map_continuous (bcfStoneCechFun (f₁ + f₂)))
      ((map_continuous (bcfStoneCechFun f₁)).add (map_continuous (bcfStoneCechFun f₂))) ?_
    ext x
    change bcfStoneCechFun (f₁ + f₂) (stoneCechUnit x) =
      bcfStoneCechFun f₁ (stoneCechUnit x) + bcfStoneCechFun f₂ (stoneCechUnit x)
    rw [bcfStoneCechFun_unit, bcfStoneCechFun_unit, bcfStoneCechFun_unit]
    rfl
  map_smul' c f := by
    apply DFunLike.coe_injective
    refine stoneCech_hom_ext (map_continuous (bcfStoneCechFun (c • f)))
      (continuous_const.mul (map_continuous (bcfStoneCechFun f))) ?_
    ext x
    change bcfStoneCechFun (c • f) (stoneCechUnit x) =
      c * bcfStoneCechFun f (stoneCechUnit x)
    rw [bcfStoneCechFun_unit, bcfStoneCechFun_unit]
    rfl
  norm_map' f := by
    change ‖bcfStoneCechFun f‖ = ‖f‖
    refine le_antisymm ?_ ?_
    · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
      intro z
      have hz := mem_Icc.mp (stoneCechExtend (continuous_bcfToCompact f) z).2
      change ‖(stoneCechExtend (continuous_bcfToCompact f) z).1‖ ≤ ‖f‖
      rw [Real.norm_eq_abs, abs_le]
      exact hz
    · rw [BoundedContinuousFunction.norm_le (norm_nonneg (bcfStoneCechFun f))]
      intro x
      rw [← bcfStoneCechFun_unit f x]
      exact (bcfStoneCechFun f).norm_coe_le_norm (stoneCechUnit x)

@[simp]
theorem bcfStoneCechEquiv_apply (Γ : Type*) [TopologicalSpace Γ] (f : Γ →ᵇ ℝ) (x : Γ) :
    bcfStoneCechEquiv Γ f (stoneCechUnit x) = f x := by
  exact bcfStoneCechFun_unit f x

@[simp]
theorem bcfStoneCechEquiv_symm_apply (Γ : Type*) [TopologicalSpace Γ]
    (g : C(StoneCech Γ, ℝ)) (x : Γ) :
    (bcfStoneCechEquiv Γ).symm g x = g (stoneCechUnit x) := by
  rfl

/-- Isometric equivalence between `lp (fun _ : Γ ↦ ℝ) ∞` and `BoundedContinuousFunction Γ ℝ`
when `Γ` carries the discrete topology. -/
noncomputable def lpInftyEquivBCF (Γ : Type*) [TopologicalSpace Γ] [DiscreteTopology Γ] :
    lp (fun _ : Γ ↦ ℝ) ∞ ≃ₗᵢ[ℝ] (Γ →ᵇ ℝ) where
  toFun f :=
    { toFun := f
      continuous_toFun := continuous_of_discreteTopology
      map_bounded' := ⟨2 * ‖f‖, fun x y ↦ by
        calc
          dist (f x) (f y) ≤ dist (f x) 0 + dist 0 (f y) := dist_triangle _ _ _
          _ = ‖f x‖ + ‖f y‖ := by rw [dist_zero_right, dist_zero_left]
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (lp.norm_apply_le_norm (by simp) f x)
              (lp.norm_apply_le_norm (by simp) f y)
          _ = 2 * ‖f‖ := by ring⟩ }
  invFun g :=
    ⟨(g : Γ → ℝ), memℓp_infty_iff.mpr ⟨‖g‖, fun _ ⟨x, hx⟩ ↦ hx ▸ g.norm_coe_le_norm x⟩⟩
  left_inv f := by ext x; rfl
  right_inv g := by ext x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    let g : Γ →ᵇ ℝ :=
      { toFun := f
        continuous_toFun := continuous_of_discreteTopology
        map_bounded' := ⟨2 * ‖f‖, fun x y ↦ by
          calc
            dist (f x) (f y) ≤ dist (f x) 0 + dist 0 (f y) := dist_triangle _ _ _
            _ = ‖f x‖ + ‖f y‖ := by rw [dist_zero_right, dist_zero_left]
            _ ≤ ‖f‖ + ‖f‖ := add_le_add (lp.norm_apply_le_norm (by simp) f x)
                (lp.norm_apply_le_norm (by simp) f y)
            _ = 2 * ‖f‖ := by ring⟩ }
    change ‖g‖ = ‖f‖
    refine le_antisymm ?_ ?_
    · rw [BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro x
      exact lp.norm_apply_le_norm (by simp) f x
    · rw [lp.norm_eq_ciSup]
      by_cases hΓ : Nonempty Γ
      · exact ciSup_le fun x ↦ g.norm_coe_le_norm x
      · rw [not_nonempty_iff] at hΓ
        simp

@[simp]
theorem lpInftyEquivBCF_apply (Γ : Type*) [TopologicalSpace Γ] [DiscreteTopology Γ]
    (f : lp (fun _ : Γ ↦ ℝ) ∞) (x : Γ) :
    lpInftyEquivBCF Γ f x = f x := by
  rfl

@[simp]
theorem lpInftyEquivBCF_symm_apply (Γ : Type*) [TopologicalSpace Γ] [DiscreteTopology Γ]
    (g : Γ →ᵇ ℝ) (x : Γ) :
    (lpInftyEquivBCF Γ).symm g x = g x := by
  rfl

/-- **Isometric identification for `Example \ref{examp2.4}`** (`main.tex:1074-1076`):
for any discrete space `Γ`, `ℓ^∞(Γ, ℝ)` is isometrically isomorphic to `C(StoneCech Γ, ℝ)`. -/
noncomputable def ellInfty_equiv_continuous (Γ : Type*) [TopologicalSpace Γ]
    [DiscreteTopology Γ] :
    lp (fun _ : Γ ↦ ℝ) ∞ ≃ₗᵢ[ℝ] C(StoneCech Γ, ℝ) :=
  (lpInftyEquivBCF Γ).trans (bcfStoneCechEquiv Γ)

@[simp]
theorem ellInfty_equiv_continuous_apply (Γ : Type*) [TopologicalSpace Γ] [DiscreteTopology Γ]
    (f : lp (fun _ : Γ ↦ ℝ) ∞) (x : Γ) :
    ellInfty_equiv_continuous Γ f (stoneCechUnit x) = f x := by
  simp [ellInfty_equiv_continuous]

@[simp]
theorem ellInfty_equiv_continuous_symm_apply (Γ : Type*) [TopologicalSpace Γ]
    [DiscreteTopology Γ] (g : C(StoneCech Γ, ℝ)) (x : Γ) :
    (ellInfty_equiv_continuous Γ).symm g x = g (stoneCechUnit x) := by
  rfl

/-- **Isometric identification for `Example \ref{examp2.5}`** (`main.tex:1083-1085`):
for any measure space `(α, μ)`, `L^∞(μ, ℝ)` is real-linearly isometrically isomorphic to
`C(WeakDual.characterSpace ℂ (L^∞(μ, ℂ)), ℝ)`. -/
noncomputable def lpInfty_real_equiv_continuous {α : Type*} {m : MeasurableSpace α}
    (μ : MeasureTheory.Measure α) :
    MeasureTheory.Lp ℝ ∞ μ ≃ₗᵢ[ℝ]
      C(WeakDual.characterSpace ℂ (MeasureTheory.Lp ℂ ∞ μ), ℝ) :=
  let toComplex : MeasureTheory.Lp ℝ ∞ μ →L[ℝ] MeasureTheory.Lp ℂ ∞ μ :=
    Complex.ofRealCLM.compLpL ∞ μ
  let toReal : MeasureTheory.Lp ℂ ∞ μ →L[ℝ] MeasureTheory.Lp ℝ ∞ μ :=
    Complex.reCLM.compLpL ∞ μ
  let gelf := gelfandStarTransform (MeasureTheory.Lp ℂ ∞ μ)
  { toFun := fun f ↦
      { toFun := fun φ ↦ (gelf (toComplex f) φ).re
        continuous_toFun := Complex.continuous_re.comp (map_continuous (gelf (toComplex f))) }
    invFun := fun h ↦
      let hC : C(WeakDual.characterSpace ℂ (MeasureTheory.Lp ℂ ∞ μ), ℂ) :=
        { toFun := fun φ ↦ (h φ : ℂ)
          continuous_toFun := Complex.continuous_ofReal.comp (map_continuous h) }
      toReal (gelf.symm hC)
    left_inv := fun f ↦ by
      have hf_sa : IsSelfAdjoint (toComplex f) := by
        rw [IsSelfAdjoint]
        ext
        filter_upwards [MeasureTheory.Lp.coeFn_star (toComplex f),
          Complex.ofRealCLM.coeFn_compLpL f] with x hx1 hx2
        dsimp only [toComplex] at hx1 ⊢
        rw [hx1]
        dsimp only [Pi.star_apply]
        rw [hx2]
        simp
      have hg_sa : IsSelfAdjoint (gelf (toComplex f)) := hf_sa.map gelf
      have hg_eq : ({ toFun := fun φ ↦ ((gelf (toComplex f) φ).re : ℂ)
                      continuous_toFun := Complex.continuous_ofReal.comp
                        (Complex.continuous_re.comp (map_continuous (gelf (toComplex f)))) } :
          C(WeakDual.characterSpace ℂ (MeasureTheory.Lp ℂ ∞ μ), ℂ)) = gelf (toComplex f) := by
        ext φ
        have hstar : star (gelf (toComplex f) φ) = gelf (toComplex f) φ :=
          congrArg (fun g : C(_, ℂ) ↦ g φ) hg_sa.star_eq
        have him : (gelf (toComplex f) φ).im = 0 :=
          Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar)
        exact Complex.ext rfl him.symm
      dsimp only [ContinuousMap.coe_mk]
      rw [hg_eq, gelf.symm_apply_apply]
      ext
      filter_upwards [Complex.reCLM.coeFn_compLpL (toComplex f),
        Complex.ofRealCLM.coeFn_compLpL f] with x hx1 hx2
      dsimp only [toComplex, toReal] at hx1 ⊢; rw [hx1, hx2]; simp
    right_inv := fun h ↦ by
      let hC : C(WeakDual.characterSpace ℂ (MeasureTheory.Lp ℂ ∞ μ), ℂ) :=
        { toFun := fun φ ↦ (h φ : ℂ)
          continuous_toFun := Complex.continuous_ofReal.comp (map_continuous h) }
      have hhC_sa : IsSelfAdjoint hC := by
        rw [IsSelfAdjoint]
        ext φ
        simp [hC]
      have ha_sa : IsSelfAdjoint (gelf.symm hC) := hhC_sa.map gelf.symm
      have hstar_ae : (⇑(gelf.symm hC) : α → ℂ) =ᵐ[μ] star (⇑(gelf.symm hC)) := by
        have h1 := MeasureTheory.Lp.coeFn_star (gelf.symm hC)
        rw [ha_sa.star_eq] at h1
        exact h1
      have ha_eq : toComplex (toReal (gelf.symm hC)) = gelf.symm hC := by
        ext
        filter_upwards [Complex.ofRealCLM.coeFn_compLpL (toReal (gelf.symm hC)),
          Complex.reCLM.coeFn_compLpL (gelf.symm hC), hstar_ae] with x hx1 hx2 hstar
        have him : (gelf.symm hC x).im = 0 :=
          Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar.symm)
        have h1 : toComplex (toReal (gelf.symm hC)) x = ((toReal (gelf.symm hC) x : ℝ) : ℂ) :=
          hx1
        have h2 : toReal (gelf.symm hC) x = (gelf.symm hC x).re := hx2
        rw [h1, h2]
        exact Complex.ext rfl him.symm
      ext φ
      change (gelf (toComplex (toReal (gelf.symm hC))) φ).re = h φ
      rw [ha_eq, gelf.apply_symm_apply]
      rfl
    map_add' := fun f₁ f₂ ↦ by
      ext φ
      simp [toComplex, map_add]
    map_smul' := fun c f ↦ by
      ext φ
      change (gelf (toComplex (c • f)) φ).re = c * (gelf (toComplex f) φ).re
      rw [map_smul, ← algebraMap_smul ℂ c (toComplex f), map_smul, algebraMap_smul]
      simp
    norm_map' := fun f ↦ by
      have hf_sa : IsSelfAdjoint (toComplex f) := by
        rw [IsSelfAdjoint]
        ext
        filter_upwards [MeasureTheory.Lp.coeFn_star (toComplex f),
          Complex.ofRealCLM.coeFn_compLpL f] with x hx1 hx2
        dsimp only [toComplex] at hx1 ⊢
        rw [hx1]
        dsimp only [Pi.star_apply]
        rw [hx2]
        simp
      have hg_sa : IsSelfAdjoint (gelf (toComplex f)) := hf_sa.map gelf
      let hR : C(WeakDual.characterSpace ℂ (MeasureTheory.Lp ℂ ∞ μ), ℝ) :=
        { toFun := fun φ ↦ (gelf (toComplex f) φ).re
          continuous_toFun := Complex.continuous_re.comp (map_continuous (gelf (toComplex f))) }
      change ‖hR‖ = ‖f‖
      have h1 : ‖hR‖ = ‖gelf (toComplex f)‖ := by
        refine le_antisymm ?_ ?_
        · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
          intro φ
          have him : (gelf (toComplex f) φ).im = 0 := by
            have hstar : star (gelf (toComplex f) φ) = gelf (toComplex f) φ :=
              congrArg (fun g : C(_, ℂ) ↦ g φ) hg_sa.star_eq
            exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar)
          have hnorm_eq : ‖hR φ‖ = ‖gelf (toComplex f) φ‖ := by
            change ‖(gelf (toComplex f) φ).re‖ = ‖gelf (toComplex f) φ‖
            rw [← Complex.norm_real]
            congr 1
            exact Complex.ext rfl him.symm
          rw [hnorm_eq]
          exact (gelf (toComplex f)).norm_coe_le_norm φ
        · rw [ContinuousMap.norm_le _ (norm_nonneg _)]
          intro φ
          have him : (gelf (toComplex f) φ).im = 0 := by
            have hstar : star (gelf (toComplex f) φ) = gelf (toComplex f) φ :=
              congrArg (fun g : C(_, ℂ) ↦ g φ) hg_sa.star_eq
            exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar)
          have hnorm_eq : ‖gelf (toComplex f) φ‖ = ‖hR φ‖ := by
            change ‖gelf (toComplex f) φ‖ = ‖(gelf (toComplex f) φ).re‖
            rw [← Complex.norm_real]
            congr 1
            exact Complex.ext rfl him
          rw [hnorm_eq]
          exact hR.norm_coe_le_norm φ
      have h2 : ‖gelf (toComplex f)‖ = ‖toComplex f‖ :=
        (gelfandTransform_isometry (MeasureTheory.Lp ℂ ∞ μ)).norm_map_of_map_zero
          (map_zero _) (toComplex f)
      have h3 : ‖toComplex f‖ = ‖f‖ := by
        rw [MeasureTheory.Lp.norm_def, MeasureTheory.Lp.norm_def]
        congr 1
        refine MeasureTheory.eLpNorm_congr_norm_ae
          (MeasureTheory.Lp.aestronglyMeasurable _)
          (MeasureTheory.Lp.aestronglyMeasurable _) ?_
        filter_upwards [Complex.ofRealCLM.coeFn_compLpL f] with x hx
        dsimp only [toComplex] at *; rw [hx]; simp
      rw [h1, h2, h3] }

end FunctionSpaceEquivs

end Papers.arxiv_2107_01515
