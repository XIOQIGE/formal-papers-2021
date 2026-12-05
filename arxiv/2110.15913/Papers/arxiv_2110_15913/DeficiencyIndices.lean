module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.UnboundedOperator.Sectorial
public import Papers.arxiv_2110_15913.WeylLimitCircle

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Limit-Point Wronskian Vanishing and Deficiency Indices of $T_{\min}$

This module formalizes vanishing of endpoint Wronskians in the limit-point case, the deficiency
indices of minimal singular Sturm–Liouville operators, and the self-adjointness criterion
`T_min = T_max` in the doubly limit-point case under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.15913».wronskianRight_eq_zero_of_isLimitPointAtRight`,
  `Papers.«arxiv-2110.15913».wronskianLeft_eq_zero_of_isLimitPointAtLeft`: vanishing of boundary
  Wronskian brackets at a limit-point endpoint.
* `Papers.«arxiv-2110.15913».finrank_deficiencyPlus_slMinOp`,
  `Papers.«arxiv-2110.15913».finrank_deficiencyMinus_slMinOp`,
  `Papers.«arxiv-2110.15913».deficiencyIndexPlus_slMinOp`,
  `Papers.«arxiv-2110.15913».deficiencyIndexMinus_slMinOp`,
  `Papers.«arxiv-2110.15913».hasDeficiencyIndices_slMinOp`: deficiency indices of `T_min`.
* `Papers.«arxiv-2110.15913».isSelfAdjoint_slMinOp_iff`,
  `Papers.«arxiv-2110.15913».isSelfAdjoint_slMaxOp_iff`,
  `Papers.«arxiv-2110.15913».slMinOp_eq_slMaxOp_iff_limitPoint`: self-adjointness iff both
  endpoints are limit-point.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Section 2 (lines 561–581,
  Theorem 2.7 `\label{t2.7}`).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped Cardinal ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Limit-Point Wronskian Vanishing and Deficiency Indices of `T_min` -/

section DeficiencyIndices

variable {a b : EReal} {p q r : ℝ → ℝ}

private lemma memLp_restrict_right (h : Hypothesis2_1 a b p q r) {c : ℝ}
    (hc : c ∈ openInterval a b) {f : ℝ → ℂ} (hf : MemLp f 2 (slMeasure a b r)) :
    MemLp f 2 (slMeasure c b r) := by
  have hsub : openInterval (c : EReal) b ⊆ openInterval a b := fun _ hx ↦ ⟨hc.1.trans hx.1, hx.2⟩
  obtain ⟨hm, hi⟩ := (memLp_slMeasure_iff_integrableOn h).mp hf
  rw [memLp_slMeasure_iff_integrableOn (h.mono hc.2 hc.1.le le_rfl)]
  exact ⟨hm.mono_set hsub, hi.mono_set hsub⟩

private lemma slMaxOp_restrict_right (h : Hypothesis2_1 a b p q r) {c : ℝ}
    (hc : c ∈ openInterval a b) (f : (slMaxOp h).domain) :
    let h_cb := h.mono hc.2 hc.1.le le_rfl
    ∃ (f_cb : (slMaxOp h_cb).domain),
      ∀ x ∈ openInterval c b, slMaxRep0 h_cb f_cb x = slMaxRep0 h f x ∧
        slMaxRep1 h_cb f_cb x = slMaxRep1 h f x := by
  intro h_cb
  have hf_mem := memLp_restrict_right h hc ((Lp.memLp (f : SLHilbert a b r)).ae_eq
    (slMaxRep0_ae_eq h f).symm)
  have hTf_mem := memLp_restrict_right h hc (Lp.memLp (slMaxOp h f))
  let f_lp : SLHilbert c b r := hf_mem.toLp (slMaxRep0 h f)
  let Tf_lp : SLHilbert c b r := hTf_mem.toLp (slMaxOp h f : ℝ → ℂ)
  have hsol : IsSLQuasiSol c b p q r (slMaxRep0 h f) (slMaxRep1 h f) Tf_lp :=
    ((isSLQuasiSol_slMaxRep h f).mono hc.1.le le_rfl).congr_rhs h_cb hTf_mem.coeFn_toLp.symm
  have hae : slMaxRep0 h f =ᵐ[slMeasure c b r] f_lp := hf_mem.coeFn_toLp.symm
  let f_cb : (slMaxOp h_cb).domain := ⟨f_lp, (mem_slMaxOp_domain_iff h_cb f_lp).mpr
    ⟨slMaxRep0 h f, slMaxRep1 h f, Tf_lp, hsol, hae⟩⟩
  obtain ⟨h0, h1, _⟩ := eqOn_slMaxRep_of_isSLQuasiSol (g := f_cb) h_cb hsol hae
  exact ⟨f_cb, fun x hx ↦ ⟨(h0 hx).symm, (h1 hx).symm⟩⟩

private lemma slMaxOp_restrict_eq (h : Hypothesis2_1 a b p q r) {z : ℂ} {g : SLHilbert a b r}
    (hg : g ∈ (slMinOp h).deficiencySubspace z) : g ∈ (slMaxOp h).domain :=
  adjoint_slMinOp h ▸ (slMinOp h).deficiencySubspace_le_adjoint_domain z hg

private lemma slMaxOp_deficiency_apply (h : Hypothesis2_1 a b p q r) {z : ℂ} {g : SLHilbert a b r}
    (hg : g ∈ (slMinOp h).deficiencySubspace z) :
    slMaxOp h ⟨g, slMaxOp_restrict_eq h hg⟩ = z • g := by
  obtain ⟨h1, hTg⟩ := (LinearPMap.mem_deficiencySubspace_iff _ z g).mp hg
  exact ((LinearPMap.ext_iff.mp (adjoint_slMinOp h)).2 (x := g) (hf := h1)
    (hg := slMaxOp_restrict_eq h hg)).symm.trans hTg

private lemma mem_deficiencySubspace_slMinOp_iff (h : Hypothesis2_1 a b p q r) (z : ℂ)
    (g : SLHilbert a b r) :
    g ∈ (slMinOp h).deficiencySubspace z ↔
      ∃ g₀ g₁ : ℝ → ℂ, IsSLQuasiSol a b p q r g₀ g₁ (fun t ↦ z * g₀ t) ∧
        g₀ =ᵐ[slMeasure a b r] g := by
  rw [LinearPMap.mem_deficiencySubspace_iff]; constructor
  · rintro ⟨hg, hTg⟩
    have hmax : g ∈ (slMaxOp h).domain := adjoint_slMinOp h ▸ hg
    exact (mem_deficiencySubspace_slMaxOp_iff h z g).mp ⟨hmax,
      ((LinearPMap.ext_iff.mp (adjoint_slMinOp h)).2 (x := g) (hf := hg) (hg := hmax)).symm.trans
        hTg⟩
  · intro hsol; obtain ⟨hmax, hTg⟩ := (mem_deficiencySubspace_slMaxOp_iff h z g).mpr hsol
    have hadj : g ∈ (slMinOp h)†.domain := (adjoint_slMinOp h).symm ▸ hmax
    exact ⟨hadj, ((LinearPMap.ext_iff.mp (adjoint_slMinOp h)).2
      (x := g) (hf := hadj) (hg := hmax)).trans hTg⟩

private def deficiencySub (h : Hypothesis2_1 a b p q r) (z : ℂ) :
    Submodule ℂ (slSolSpace h z) where
  carrier := {u | ∃ g : (slMinOp h).deficiencySubspace z,
    ∀ x : openInterval a b, u.1 x = slMaxRep0 h ⟨g.1, slMaxOp_restrict_eq h g.2⟩ x.1}
  zero_mem' := ⟨0, fun x ↦ ((isSLQuasiSol_slMaxRep h (0 : (slMaxOp h).domain)).1.eqOn_of_ae_eq h
    (IsQuasiDiffPair.zero a b p) ((slMaxRep0_ae_eq h (0 : (slMaxOp h).domain)).trans
      (Lp.coeFn_zero ℂ 2 (slMeasure a b r)))).1 x.2 |>.symm⟩
  add_mem' := by
    rintro u v ⟨f, hfu⟩ ⟨g, hgv⟩; refine ⟨f + g, fun x ↦ ?_⟩
    have hadd := (slMaxRep_add h ⟨f.1, slMaxOp_restrict_eq h f.2⟩
      ⟨g.1, slMaxOp_restrict_eq h g.2⟩).1 x.2
    simp only [Pi.add_apply, Submodule.coe_add, hfu x, hgv x]; exact hadd.symm
  smul_mem' := by
    rintro c₀ u ⟨g, hgu⟩; refine ⟨c₀ • g, fun x ↦ ?_⟩
    have hsm := (slMaxRep_smul h c₀ ⟨g.1, slMaxOp_restrict_eq h g.2⟩).1 x.2
    simp only [Pi.smul_apply, smul_eq_mul, Submodule.coe_smul, hgu x]; exact hsm.symm

private def deficiencySub_equiv (h : Hypothesis2_1 a b p q r) (z : ℂ) :
    (slMinOp h).deficiencySubspace z ≃ₗ[ℂ] deficiencySub h z := by
  let gm : (slMinOp h).deficiencySubspace z → (slMaxOp h).domain :=
    fun g ↦ ⟨g.1, slMaxOp_restrict_eq h g.2⟩
  let toSol : (slMinOp h).deficiencySubspace z → deficiencySub h z := fun g ↦
    let hsol : IsSLQuasiSol a b p q r (slMaxRep0 h (gm g)) (slMaxRep1 h (gm g))
        (fun t ↦ z * slMaxRep0 h (gm g) t) := by
      refine (isSLQuasiSol_slMaxRep h (gm g)).congr_rhs h ?_
      filter_upwards [Lp.coeFn_smul z g.1, slMaxRep0_ae_eq h (gm g)] with t htz ht0
      rw [slMaxOp_deficiency_apply h g.2, htz]; simp only [Pi.smul_apply, smul_eq_mul, ht0]; rfl
    ⟨⟨fun x ↦ slMaxRep0 h (gm g) x.1, slMaxRep0 h (gm g), slMaxRep1 h (gm g), hsol, fun _ ↦ rfl⟩,
      ⟨g, fun _ ↦ rfl⟩⟩
  let L : (slMinOp h).deficiencySubspace z →ₗ[ℂ] deficiencySub h z :=
    { toFun := toSol
      map_add' := fun f g ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦
        (slMaxRep_add h (gm f) (gm g)).1 x.2
      map_smul' := fun c₀ g ↦ Subtype.ext <| Subtype.ext <| funext fun x ↦
        (slMaxRep_smul h c₀ (gm g)).1 x.2 }
  exact LinearEquiv.ofBijective L ⟨fun f g hfg ↦ by
    have hpt : ∀ x ∈ openInterval a b, slMaxRep0 h (gm f) x = slMaxRep0 h (gm g) x := fun x hx ↦
      congrArg (fun w : deficiencySub h z ↦ w.1.1 ⟨x, hx⟩) hfg
    have hae0 : slMaxRep0 h (gm f) =ᵐ[slMeasure a b r] slMaxRep0 h (gm g) := by
      rw [ae_slMeasure_eq h]; exact (ae_restrict_mem (MeasurableSet.openInterval a b)).mono hpt
    exact Subtype.ext (Lp.ext ((slMaxRep0_ae_eq h (gm f)).symm.trans
      (hae0.trans (slMaxRep0_ae_eq h (gm g))))),
    fun ⟨_, g, hgu⟩ ↦ ⟨g, Subtype.ext <| Subtype.ext <| funext fun x ↦ (hgu x).symm⟩⟩

private lemma deficiencySub_finrank_eq (h : Hypothesis2_1 a b p q r) (z : ℂ) :
    Module.finrank ℂ ((slMinOp h).deficiencySubspace z) = Module.finrank ℂ (deficiencySub h z) :=
  (deficiencySub_equiv h z).finrank_eq

private lemma deficiencySub_rank_eq (h : Hypothesis2_1 a b p q r) (z : ℂ) :
    Module.rank ℂ ((slMinOp h).deficiencySubspace z) =
      (Module.finrank ℂ (deficiencySub h z) : Cardinal) := by
  have _ : Module.Finite ℂ ((slMinOp h).deficiencySubspace z) :=
    LinearEquiv.finiteDimensional (deficiencySub_equiv h z).symm
  rw [← Module.finrank_eq_rank ℂ, deficiencySub_finrank_eq]

private lemma mem_deficiencySub_iff (h : Hypothesis2_1 a b p q r) (z : ℂ) (u : slSolSpace h z) :
    u ∈ deficiencySub h z ↔ ∃ g₀ g₁ : ℝ → ℂ,
      IsSLQuasiSol a b p q r g₀ g₁ (fun t ↦ z * g₀ t) ∧
        (∀ x : openInterval a b, u.1 x = g₀ x.1) ∧
        MemL2NearLeft a b r g₀ ∧ MemL2NearRight a b r g₀ := by
  constructor
  · rintro ⟨g, hgu⟩; let gm : (slMaxOp h).domain := ⟨g.1, slMaxOp_restrict_eq h g.2⟩
    have hsol : IsSLQuasiSol a b p q r (slMaxRep0 h gm) (slMaxRep1 h gm)
        (fun t ↦ z * slMaxRep0 h gm t) := by
      refine (isSLQuasiSol_slMaxRep h gm).congr_rhs h ?_
      filter_upwards [Lp.coeFn_smul z g.1, slMaxRep0_ae_eq h gm] with t htz ht0
      rw [slMaxOp_deficiency_apply h g.2, htz]; simp only [Pi.smul_apply, smul_eq_mul, ht0]; rfl
    obtain ⟨hL, hR⟩ := (memLp_slMeasure_iff_memL2NearLeft_and_memL2NearRight h hsol.1.1).mp
      ((Lp.memLp g.1).ae_eq (slMaxRep0_ae_eq h gm).symm)
    exact ⟨slMaxRep0 h gm, slMaxRep1 h gm, hsol, hgu, hL, hR⟩
  · rintro ⟨g₀, g₁, hsol, hug, hL, hR⟩
    have hm := (memLp_slMeasure_iff_memL2NearLeft_and_memL2NearRight h hsol.1.1).mpr ⟨hL, hR⟩
    let g_lp : SLHilbert a b r := hm.toLp g₀
    have hg_mem : g_lp ∈ (slMinOp h).deficiencySubspace z :=
      (mem_deficiencySubspace_slMinOp_iff h z g_lp).mpr ⟨g₀, g₁, hsol, hm.coeFn_toLp.symm⟩
    refine ⟨⟨g_lp, hg_mem⟩, fun x ↦ ?_⟩
    let gm : (slMaxOp h).domain := ⟨g_lp, slMaxOp_restrict_eq h hg_mem⟩
    exact (hug x).trans ((hsol.1.eqOn_of_ae_eq h (isSLQuasiSol_slMaxRep h gm).1
      (hm.coeFn_toLp.symm.trans (slMaxRep0_ae_eq h gm).symm)).1 x.2)

private lemma deficiencySub_eq_top_of_isQuasiRegular (h : Hypothesis2_1 a b p q r)
    (hQR : IsQuasiRegular a b p q r) (z : ℂ) : deficiencySub h z = ⊤ := by
  rw [eq_top_iff]; intro u _; rcases u.2 with ⟨g₀, g₁, hsol, hug⟩
  exact (mem_deficiencySub_iff h z u).mpr
    ⟨g₀, g₁, hsol, hug, hQR.1 z g₀ g₁ hsol, hQR.2 z g₀ g₁ hsol⟩

private lemma finrank_deficiencySub_of_oneLC (h : Hypothesis2_1 a b p q r) {z : ℂ}
    {u₀ u₁ : ℝ → ℂ} (hu : IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t))
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (hux₀ : u₀ x₀ ≠ 0)
    (hu_mem : (⟨fun x ↦ u₀ x.1, u₀, u₁, hu, fun _ ↦ rfl⟩ : slSolSpace h z) ∈
      deficiencySub h z)
    (huniq : ∀ v : deficiencySub h z, ∃ k : ℂ,
      ∀ x : openInterval a b, v.1.1 x = k * u₀ x.1) :
    Module.finrank ℂ (deficiencySub h z) = 1 := by
  let u : slSolSpace h z := ⟨fun x ↦ u₀ x.1, u₀, u₁, hu, fun _ ↦ rfl⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ hux₀ <| by
    simpa [u] using congrArg (fun w : slSolSpace h z ↦ w.1 ⟨x₀, hx₀⟩) h0
  classical
  exact (@finrank_eq_one_iff' ℂ (deficiencySub h z) _ _ _ _ (Module.Free.of_divisionRing _ _)).mpr
    ⟨⟨u, hu_mem⟩, Subtype.coe_ne_coe.mp hu_ne, fun v ↦
      let ⟨k, hk⟩ := huniq v
      ⟨k, Subtype.ext <| Subtype.ext <| funext fun x ↦ (hk x).symm⟩⟩

private lemma finrank_deficiencySub_of_limitCircleLeft_limitPointRight
    (h : Hypothesis2_1 a b p q r) (hLC : IsLimitCircleAtLeft a b p q r)
    (hLP : IsLimitPointAtRight a b p q r) {z : ℂ} (hz : z.im ≠ 0) :
    Module.finrank ℂ (deficiencySub h z) = 1 := by
  obtain ⟨u₀, u₁, hu, ⟨x₀, hx₀, hux₀⟩, huR⟩ := exists_memL2NearRight_of_im_ne_zero h hz
  refine finrank_deficiencySub_of_oneLC h hu hx₀ hux₀
    ((mem_deficiencySub_iff h z _).mpr ⟨u₀, u₁, hu, fun _ ↦ rfl, hLC z u₀ u₁ hu, huR⟩)
    fun ⟨v, hv⟩ ↦ ?_
  obtain ⟨v₀, v₁, hv_sol, hvv, _, hvR⟩ := (mem_deficiencySub_iff h z v).mp hv
  obtain ⟨k, hk⟩ := eqOn_smul_of_isLimitPointAtRight h hLP hz hu hv_sol huR hvR ⟨x₀, hx₀, hux₀⟩
  exact ⟨k, fun x ↦ (hvv x).trans (hk x.2)⟩

private lemma finrank_deficiencySub_of_limitPointLeft_limitCircleRight
    (h : Hypothesis2_1 a b p q r) (hLP : IsLimitPointAtLeft a b p q r)
    (hLC : IsLimitCircleAtRight a b p q r) {z : ℂ} (hz : z.im ≠ 0) :
    Module.finrank ℂ (deficiencySub h z) = 1 := by
  obtain ⟨u₀, u₁, hu, ⟨x₀, hx₀, hux₀⟩, huL⟩ := exists_memL2NearLeft_of_im_ne_zero h hz
  refine finrank_deficiencySub_of_oneLC h hu hx₀ hux₀
    ((mem_deficiencySub_iff h z _).mpr ⟨u₀, u₁, hu, fun _ ↦ rfl, huL, hLC z u₀ u₁ hu⟩)
    fun ⟨v, hv⟩ ↦ ?_
  obtain ⟨v₀, v₁, hv_sol, hvv, hvL, _⟩ := (mem_deficiencySub_iff h z v).mp hv
  obtain ⟨k, hk⟩ := eqOn_smul_of_isLimitPointAtLeft h hLP hz hu hv_sol huL hvL ⟨x₀, hx₀, hux₀⟩
  exact ⟨k, fun x ↦ (hvv x).trans (hk x.2)⟩

private lemma wronskianConjRight_eq_zero_of_cutoff_right (h : Hypothesis2_1 a b p q r)
    {d : ℝ} (hd : d ∈ openInterval a b) {f g : (slMaxOp h).domain}
    (hf : ∀ x ∈ openInterval d b, slMaxRep0 h f x = 0 ∧ slMaxRep1 h f x = 0) :
    wronskianConjRight h f g = 0 := by
  have := leftFilter_neBot h.lt
  refine tendsto_nhds_unique (tendsto_wronskianConjRight h f g) (tendsto_const_nhds.congr' ?_)
  filter_upwards [openInterval_mem_leftFilter hd.2] with x hx
  obtain ⟨h0, h1⟩ := hf x hx; simp [slWronskian_apply, h0, h1]

private lemma wronskianConjLeft_eq_zero_of_cutoff_left (h : Hypothesis2_1 a b p q r)
    {d : ℝ} (hd : d ∈ openInterval a b) {f g : (slMaxOp h).domain}
    (hf : ∀ x ∈ openInterval a d, slMaxRep0 h f x = 0 ∧ slMaxRep1 h f x = 0) :
    wronskianConjLeft h f g = 0 := by
  have := rightFilter_neBot h.lt
  refine tendsto_nhds_unique (tendsto_wronskianConjLeft h f g) (tendsto_const_nhds.congr' ?_)
  filter_upwards [openInterval_mem_rightFilter hd.1] with x hx
  obtain ⟨h0, h1⟩ := hf x hx; simp [slWronskian_apply, h0, h1]

private lemma wronskianConjLeft_map_add (h : Hypothesis2_1 a b p q r)
    (η u v : (slMaxOp h).domain) :
    wronskianConjLeft h η (u + v) = wronskianConjLeft h η u + wronskianConjLeft h η v := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt; have := rightFilter_neBot h.lt
  refine tendsto_nhds_unique (tendsto_wronskianConjLeft h η (u + v))
    (((tendsto_wronskianConjLeft h η u).add (tendsto_wronskianConjLeft h η v)).congr' ?_)
  filter_upwards [openInterval_mem_rightFilter hc.1] with t ht
  have htab : t ∈ openInterval a b := ⟨ht.1, ht.2.trans hc.2⟩
  simp only [slWronskian_apply, (slMaxRep_add h u v).1 htab, (slMaxRep_add h u v).2 htab]; ring

private lemma wronskianConjLeft_map_smul (h : Hypothesis2_1 a b p q r) (η : (slMaxOp h).domain)
    (k : ℂ) (u : (slMaxOp h).domain) :
    wronskianConjLeft h η (k • u) = k * wronskianConjLeft h η u := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt; have := rightFilter_neBot h.lt
  refine tendsto_nhds_unique (tendsto_wronskianConjLeft h η (k • u))
    (((tendsto_wronskianConjLeft h η u).const_mul k).congr' ?_)
  filter_upwards [openInterval_mem_rightFilter hc.1] with t ht
  have htab : t ∈ openInterval a b := ⟨ht.1, ht.2.trans hc.2⟩
  simp only [slWronskian_apply, (slMaxRep_smul h k u).1 htab, (slMaxRep_smul h k u).2 htab]; ring

private lemma wronskianConjRight_eq_zero_of_isLimitPointAtRight_aux {c : ℝ}
    (h_cb : Hypothesis2_1 c b p q r) (hLC_cb : IsLimitCircleAtLeft c b p q r)
    (hLP_cb : IsLimitPointAtRight c b p q r) {c₁ c₂ : ℝ} (hc₁_cb : c₁ ∈ openInterval c b)
    (hc₂_cb : c₂ ∈ openInterval c₁ b) :
    ∀ u : (slMaxOp h_cb).domain,
      (∀ v : (slMaxOp h_cb).domain, wronskianConjLeft h_cb u v = 0) →
      (u : SLHilbert c b r) ∈ (slMinOp h_cb).domain := by
  have hc₂_cb' : c₂ ∈ openInterval c b := ⟨hc₁_cb.1.trans hc₂_cb.1, hc₂_cb.2⟩
  have h12 : c₁ < c₂ := EReal.coe_lt_coe_iff.mp hc₂_cb.1
  have hn_p : Module.finrank ℂ ((slMinOp h_cb).deficiencyPlus) = 1 := by
    rw [LinearPMap.deficiencyPlus_def, deficiencySub_finrank_eq]
    exact finrank_deficiencySub_of_limitCircleLeft_limitPointRight h_cb hLC_cb hLP_cb (by simp)
  have hn_m : Module.finrank ℂ ((slMinOp h_cb).deficiencyMinus) = 1 := by
    rw [LinearPMap.deficiencyMinus_def, deficiencySub_finrank_eq]
    exact finrank_deficiencySub_of_limitCircleLeft_limitPointRight h_cb hLC_cb hLP_cb (by simp)
  have _ := Module.finite_of_finrank_eq_succ hn_p
  have _ := Module.finite_of_finrank_eq_succ hn_m
  let K_min : Submodule ℂ (slMaxOp h_cb).domain :=
    (slMinOp h_cb).domain.comap (slMaxOp h_cb).domain.subtype
  have hdom_sup : (slMaxOp h_cb).domain =
      (slMinOp h_cb).domain ⊔ (slMinOp h_cb).deficiencyPlus ⊔ (slMinOp h_cb).deficiencyMinus := by
    rw [← adjoint_slMinOp h_cb]
    exact LinearPMap.adjoint_domain_eq_sup_deficiency (dense_slMinOp_domain h_cb)
      (slMinOp_isFormalAdjoint h_cb) (isClosable_slPreminOp h_cb).closure_isClosed
  let Φ : ((slMinOp h_cb).deficiencyPlus × (slMinOp h_cb).deficiencyMinus) →ₗ[ℂ]
      ((slMaxOp h_cb).domain ⧸ K_min) :=
    { toFun := fun p ↦ Submodule.Quotient.mk ⟨(p.1 : SLHilbert c b r) + p.2,
        hdom_sup ▸ Submodule.add_mem_sup (Submodule.mem_sup_right p.1.2) p.2.2⟩
      map_add' := fun _ _ ↦ congrArg Submodule.Quotient.mk <| Subtype.ext <| by
        change (_ + _) + (_ + _) = (_ + _) + (_ + _); abel
      map_smul' := fun _ _ ↦ congrArg Submodule.Quotient.mk <| Subtype.ext <| by
        change _ • _ + _ • _ = _ • (_ + _); simp only [RingHom.id_apply, smul_add] }
  have hsurj_Φ : Function.Surjective Φ := fun q ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective K_min q
    have hx_sup : (x : SLHilbert c b r) ∈ (slMinOp h_cb).domain ⊔
        (slMinOp h_cb).deficiencyPlus ⊔ (slMinOp h_cb).deficiencyMinus := by
      rw [← hdom_sup]; exact x.2
    obtain ⟨y, hy, zm, hzm, hxyz⟩ := Submodule.mem_sup.mp hx_sup
    obtain ⟨z₀, hz₀, zp, hzp, hyz⟩ := Submodule.mem_sup.mp hy
    refine ⟨(⟨zp, hzp⟩, ⟨zm, hzm⟩), (Submodule.Quotient.eq K_min).mpr ?_⟩
    rw [Submodule.mem_comap]; change (zp + zm) - (x : SLHilbert c b r) ∈ (slMinOp h_cb).domain
    rw [← hxyz, ← hyz, show (zp + zm) - (z₀ + zp + zm) = -z₀ by abel]; exact neg_mem hz₀
  have _ : Module.Finite ℂ ((slMaxOp h_cb).domain ⧸ K_min) :=
    Module.Finite.of_surjective Φ hsurj_Φ
  have hq_le : Module.finrank ℂ ((slMaxOp h_cb).domain ⧸ K_min) ≤ 2 :=
    (LinearMap.finrank_le_finrank_of_surjective hsurj_Φ).trans_eq
      (by rw [Module.finrank_prod, hn_p, hn_m])
  let θ := slHomSol h_cb 0 c₁ 1 0; let θ' := slHomQuasiDeriv h_cb 0 c₁ 1 0
  let φ := slHomSol h_cb 0 c₁ 0 1; let φ' := slHomQuasiDeriv h_cb 0 c₁ 0 1
  have hθ := (isSLQuasiSol_slHomSol h_cb 0 hc₁_cb 1 0).congr_rhs h_cb
    (Eventually.of_forall fun _ ↦ zero_mul _)
  have hφ := (isSLQuasiSol_slHomSol h_cb 0 hc₁_cb 0 1).congr_rhs h_cb
    (Eventually.of_forall fun _ ↦ zero_mul _)
  have hθ_l2 : MemLp θ 2 (slMeasure c c₁ r) := (memL2NearLeft_iff_memLp h_cb hθ.1.1 hc₁_cb).mp
    (hLC_cb 0 θ θ' (isSLQuasiSol_slHomSol h_cb 0 hc₁_cb 1 0))
  have hφ_l2 : MemLp φ 2 (slMeasure c c₁ r) := (memL2NearLeft_iff_memLp h_cb hφ.1.1 hc₁_cb).mp
    (hLC_cb 0 φ φ' (isSLQuasiSol_slHomSol h_cb 0 hc₁_cb 0 1))
  obtain ⟨η₁, hη₁L, hη₁R⟩ := exists_slMaxOp_patch h_cb hc₁_cb hc₂_cb' h12
    hθ hθ_l2 MemLp.zero (IsSLQuasiSol.zero c b p q r) MemLp.zero MemLp.zero
  obtain ⟨η₂, hη₂L, hη₂R⟩ := exists_slMaxOp_patch h_cb hc₁_cb hc₂_cb' h12
    hφ hφ_l2 MemLp.zero (IsSLQuasiSol.zero c b p q r) MemLp.zero MemLp.zero
  let Ψ : (slMaxOp h_cb).domain →ₗ[ℂ] ℂ × ℂ :=
    { toFun := fun u ↦ (wronskianConjLeft h_cb η₁ u, wronskianConjLeft h_cb η₂ u)
      map_add' := fun u v ↦ Prod.ext (wronskianConjLeft_map_add h_cb η₁ u v)
        (wronskianConjLeft_map_add h_cb η₂ u v)
      map_smul' := fun k u ↦ Prod.ext (wronskianConjLeft_map_smul h_cb η₁ k u)
        (wronskianConjLeft_map_smul h_cb η₂ k u) }
  have hK_le : K_min ≤ LinearMap.ker Ψ := fun u hu ↦ by
    have hvan : ∀ η : (slMaxOp h_cb).domain,
        (∀ x ∈ openInterval c₂ b, slMaxRep0 h_cb η x = 0 ∧ slMaxRep1 h_cb η x = 0) →
        wronskianConjLeft h_cb η u = 0 := fun η hηR ↦ by
      have hR0 := wronskianConjRight_eq_zero_of_cutoff_right h_cb hc₂_cb' hηR (g := u)
      have hη_adj : (η : SLHilbert c b r) ∈ (slMinOp h_cb)†.domain :=
        (adjoint_slMinOp h_cb).symm ▸ η.2
      have hpair := LinearPMap.adjoint_isFormalAdjoint (dense_slMinOp_domain h_cb)
        ⟨η.1, hη_adj⟩ ⟨u.1, hu⟩
      change ⟪(slMinOp h_cb)† ⟨η.1, hη_adj⟩, (u : SLHilbert c b r)⟫_ℂ =
        ⟪(η : SLHilbert c b r), slMinOp h_cb ⟨u.1, hu⟩⟫_ℂ at hpair
      rw [(LinearPMap.ext_iff.mp (adjoint_slMinOp h_cb)).2 (x := η.1) (hf := hη_adj) (hg := η.2),
        ((slMinOp_le_slMaxOp h_cb).2 (x := ⟨u.1, hu⟩) (y := u) rfl)] at hpair
      have hgr := slMaxOp_green_formula h_cb η u
      rw [hpair, sub_self, hR0, zero_sub, eq_comm, neg_eq_zero] at hgr; exact hgr
    exact LinearMap.mem_ker.mpr <| Prod.ext
      (hvan η₁ fun x hx ↦ hη₁R x ⟨hc₂_cb'.1.trans hx.1, hx.2⟩ (EReal.coe_lt_coe_iff.mp hx.1).le)
      (hvan η₂ fun x hx ↦ hη₂R x ⟨hc₂_cb'.1.trans hx.1, hx.2⟩ (EReal.coe_lt_coe_iff.mp hx.1).le)
  have hΨ_surj : Function.Surjective Ψ := by
    obtain ⟨w₁, hw₁L, _⟩ := exists_slMaxOp_patch h_cb hc₁_cb hc₂_cb' h12
      hφ hφ_l2 MemLp.zero (IsSLQuasiSol.zero c b p q r) MemLp.zero MemLp.zero
    obtain ⟨w₂, hw₂L, _⟩ := exists_slMaxOp_patch h_cb hc₁_cb hc₂_cb' h12
      hθ hθ_l2 MemLp.zero (IsSLQuasiSol.zero c b p q r) MemLp.zero MemLp.zero
    have hreal (α₀ α₁ : ℂ) (h0 : α₀.im = 0) (h1 : α₁.im = 0) (t) (ht : t ∈ openInterval c b) :
        conj (slHomSol h_cb 0 c₁ α₀ α₁ t) = slHomSol h_cb 0 c₁ α₀ α₁ t ∧
        conj (slHomQuasiDeriv h_cb 0 c₁ α₀ α₁ t) = slHomQuasiDeriv h_cb 0 c₁ α₀ α₁ t :=
      ⟨Complex.conj_eq_iff_im.mpr (im_slHomSol_eq_zero h_cb rfl hc₁_cb h0 h1 ht).1,
       Complex.conj_eq_iff_im.mpr (im_slHomSol_eq_zero h_cb rfl hc₁_cb h0 h1 ht).2⟩
    have hlim (η w : (slMaxOp h_cb).domain) (L : ℂ)
        (hL : ∀ t ∈ openInterval c b, t ≤ c₁ →
          slWronskian (fun s ↦ conj (slMaxRep0 h_cb η s)) (fun s ↦ conj (slMaxRep1 h_cb η s))
            (slMaxRep0 h_cb w) (slMaxRep1 h_cb w) t = L) : wronskianConjLeft h_cb η w = L := by
      have := rightFilter_neBot h_cb.lt
      refine tendsto_nhds_unique (tendsto_wronskianConjLeft h_cb η w)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [openInterval_mem_rightFilter hc₁_cb.1] with t ht
      exact (hL t ⟨ht.1, ht.2.trans hc₁_cb.2⟩ (EReal.coe_lt_coe_iff.mp ht.2).le).symm
    have hW11 : wronskianConjLeft h_cb η₁ w₁ = 1 := hlim η₁ w₁ 1 fun t ht htc ↦ by
      have hr := hreal 1 0 (by simp) (by simp) t ht
      rw [slWronskian_apply, (hη₁L t ht htc).1, (hη₁L t ht htc).2, (hw₁L t ht htc).1,
        (hw₁L t ht htc).2]
      dsimp only [θ, θ', φ, φ'] at *; rw [hr.1, hr.2, ← slWronskian_apply]
      exact wronskian_slHomSol_basis h_cb 0 hc₁_cb ht
    have hW21 : wronskianConjLeft h_cb η₂ w₁ = 0 := hlim η₂ w₁ 0 fun t ht htc ↦ by
      have hr := hreal 0 1 (by simp) (by simp) t ht
      rw [slWronskian_apply, (hη₂L t ht htc).1, (hη₂L t ht htc).2,
        (hw₁L t ht htc).1, (hw₁L t ht htc).2]
      dsimp only [φ, φ'] at *; rw [hr.1, hr.2]; ring
    have hW12 : wronskianConjLeft h_cb η₁ w₂ = 0 := hlim η₁ w₂ 0 fun t ht htc ↦ by
      have hr := hreal 1 0 (by simp) (by simp) t ht
      rw [slWronskian_apply, (hη₁L t ht htc).1, (hη₁L t ht htc).2,
        (hw₂L t ht htc).1, (hw₂L t ht htc).2]
      dsimp only [θ, θ'] at *; rw [hr.1, hr.2]; ring
    have hW22 : wronskianConjLeft h_cb η₂ w₂ = -1 := hlim η₂ w₂ (-1) fun t ht htc ↦ by
      have hr := hreal 0 1 (by simp) (by simp) t ht
      rw [slWronskian_apply, (hη₂L t ht htc).1, (hη₂L t ht htc).2, (hw₂L t ht htc).1,
        (hw₂L t ht htc).2]
      dsimp only [θ, θ', φ, φ'] at *; rw [hr.1, hr.2, ← slWronskian_apply, slWronskian_swap,
        wronskian_slHomSol_basis h_cb 0 hc₁_cb ht]
    intro ⟨α, β⟩; refine ⟨α • w₁ - β • w₂, ?_⟩; rw [map_sub, map_smul, map_smul]
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, hW11, hW21, hW12, hW22, Prod.smul_mk,
      Prod.mk_sub_mk, smul_eq_mul, mul_one, mul_zero, mul_neg, sub_zero, zero_sub, neg_neg]
  have hker_eq : LinearMap.ker Ψ = K_min := by
    let Q := (slMaxOp h_cb).domain ⧸ K_min
    have hfin_ker : Module.finrank ℂ ((slMaxOp h_cb).domain ⧸ LinearMap.ker Ψ) = 2 := by
      rw [(LinearMap.quotKerEquivOfSurjective Ψ hΨ_surj).finrank_eq]; simp
    let π := Submodule.factor hK_le; have hπ_surj := Submodule.factor_surjective hK_le
    have hfin_Q : Module.finrank ℂ Q = 2 :=
      le_antisymm hq_le (hfin_ker ▸ LinearMap.finrank_le_finrank_of_surjective hπ_surj)
    have hker_π : LinearMap.ker π = ⊥ := Submodule.finrank_eq_zero.mp <| by
      have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.ker π)
      have heq_rn : Module.finrank ℂ (Q ⧸ LinearMap.ker π) = 2 := by
        rw [(π.quotKerEquivOfSurjective hπ_surj).finrank_eq, hfin_ker]
      change Module.finrank ℂ (Q ⧸ LinearMap.ker π) + Module.finrank ℂ (LinearMap.ker π) =
        Module.finrank ℂ Q at hrn
      rw [heq_rn, hfin_Q] at hrn; omega
    ext u; refine ⟨fun hu ↦ ?_, fun hu ↦ hK_le hu⟩
    have hmem_k : Submodule.Quotient.mk u ∈ LinearMap.ker π := LinearMap.mem_ker.mpr <| by
      change Submodule.Quotient.mk u = 0; rwa [Submodule.Quotient.mk_eq_zero]
    rw [hker_π, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at hmem_k; exact hmem_k
  intro u hu
  have hvan : ∀ η : (slMaxOp h_cb).domain, wronskianConjLeft h_cb η u = 0 := fun η ↦ by
    have := rightFilter_neBot h_cb.lt
    have hsw := tendsto_nhds_unique (tendsto_wronskianConjLeft h_cb η u)
      ((Complex.continuous_conj.continuousAt.tendsto.comp
        (tendsto_wronskianConjLeft h_cb u η).neg).congr' <| by
        filter_upwards [openInterval_mem_rightFilter hc₁_cb.1] with t _
        simp only [Function.comp_apply, slWronskian_apply, map_neg, map_sub, map_mul,
          Complex.conj_conj]; ring)
    rw [hsw, hu η, neg_zero, _root_.map_zero]
  have hu_k : u ∈ K_min := hker_eq ▸ LinearMap.mem_ker.mpr (Prod.ext (hvan η₁) (hvan η₂))
  exact hu_k

/-- Vanishing of `W(conj f, g)(b) = 0` for all `f, g ∈ dom(T_max)` in the limit-point case at
`b`. -/
theorem wronskianConjRight_eq_zero_of_isLimitPointAtRight (h : Hypothesis2_1 a b p q r)
    (hLP : IsLimitPointAtRight a b p q r) (f g : (slMaxOp h).domain) :
    wronskianConjRight h f g = 0 := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  obtain ⟨c₁, hc₁_cb⟩ := nonempty_openInterval hc.2
  obtain ⟨c₂, hc₂_c₁b⟩ := nonempty_openInterval hc₁_cb.2
  have hc₁ : c₁ ∈ openInterval a b := ⟨hc.1.trans hc₁_cb.1, hc₁_cb.2⟩
  have hc₂ : c₂ ∈ openInterval a b := ⟨hc₁.1.trans hc₂_c₁b.1, hc₂_c₁b.2⟩
  have hc₂_cb : c₂ ∈ openInterval c b := ⟨hc₁_cb.1.trans hc₂_c₁b.1, hc₂_c₁b.2⟩
  have h12 : c₁ < c₂ := EReal.coe_lt_coe_iff.mp hc₂_c₁b.1
  let h_cb := h.mono hc.2 hc.1.le le_rfl
  have h_min := wronskianConjRight_eq_zero_of_isLimitPointAtRight_aux h_cb
    (isLimitCircleAtLeft_interior h hc) ((isLimitPointAtRight_subinterval_iff h hc).mpr hLP)
    hc₁_cb hc₂_c₁b
  obtain ⟨f_cut, hfL, hfR⟩ := exists_slMaxOp_cutoff_left h f hc₁ hc₂ h12
  obtain ⟨g_cut, hgL, hgR⟩ := exists_slMaxOp_cutoff_left h g hc₁ hc₂ h12
  obtain ⟨f_cb, hf_cb⟩ := slMaxOp_restrict_right h hc f_cut
  obtain ⟨g_cb, hg_cb⟩ := slMaxOp_restrict_right h hc g_cut
  have hvan_cb : ∀ (u_cut : (slMaxOp h).domain) (u_cb : (slMaxOp h_cb).domain),
      (∀ x ∈ openInterval a b, x ≤ c₁ → slMaxRep0 h u_cut x = 0 ∧ slMaxRep1 h u_cut x = 0) →
      (∀ x ∈ openInterval c b, slMaxRep0 h_cb u_cb x = slMaxRep0 h u_cut x ∧
        slMaxRep1 h_cb u_cb x = slMaxRep1 h u_cut x) →
      ∀ v_cb : (slMaxOp h_cb).domain, wronskianConjLeft h_cb u_cb v_cb = 0 :=
    fun u_cut u_cb huL hu_cb v_cb ↦
      wronskianConjLeft_eq_zero_of_cutoff_left h_cb hc₁_cb fun x hx ↦
        have h1 := hu_cb x ⟨hx.1, hx.2.trans hc₁_cb.2⟩
        have h2 := huL x ⟨hc.1.trans hx.1, hx.2.trans hc₁.2⟩ (EReal.coe_lt_coe_iff.mp hx.2).le
        ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  have hf_min := h_min f_cb (hvan_cb f_cut f_cb hfL hf_cb)
  have hg_min := h_min g_cb (hvan_cb g_cut g_cb hgL hg_cb)
  have hR0 : wronskianConjRight h_cb f_cb g_cb = 0 := by
    have hgr := slMaxOp_green_formula h_cb f_cb g_cb
    rw [((slMinOp_le_slMaxOp h_cb).2 (x := ⟨f_cb.1, hf_min⟩) (y := f_cb) rfl).symm,
      ((slMinOp_le_slMaxOp h_cb).2 (x := ⟨g_cb.1, hg_min⟩) (y := g_cb) rfl).symm,
      (slMinOp_isFormalAdjoint h_cb) ⟨f_cb.1, hf_min⟩ ⟨g_cb.1, hg_min⟩, sub_self,
      hvan_cb f_cut f_cb hfL hf_cb g_cb, sub_zero] at hgr
    exact hgr.symm
  have := leftFilter_neBot h.lt; have := leftFilter_neBot h_cb.lt
  refine tendsto_nhds_unique (tendsto_wronskianConjRight h f g)
    (hR0 ▸ (tendsto_wronskianConjRight h_cb f_cb g_cb).congr' ?_)
  filter_upwards [openInterval_mem_leftFilter hc₂.2] with x hx
  have hx_cb : x ∈ openInterval c b := ⟨hc₂_cb.1.trans hx.1, hx.2⟩
  have hx_ab : x ∈ openInterval a b := ⟨hc₂.1.trans hx.1, hx.2⟩
  have hdx : c₂ ≤ x := (EReal.coe_lt_coe_iff.mp hx.1).le
  simp only [slWronskian_apply, (hf_cb x hx_cb).1, (hf_cb x hx_cb).2, (hg_cb x hx_cb).1,
    (hg_cb x hx_cb).2, (hfR x hx_ab hdx).1, (hfR x hx_ab hdx).2, (hgR x hx_ab hdx).1,
    (hgR x hx_ab hdx).2]

/-- Vanishing of `W(f, g)(b) = 0` for all `f, g ∈ dom(T_max)` in the limit-point case at `b`. -/
theorem wronskianRight_eq_zero_of_isLimitPointAtRight (h : Hypothesis2_1 a b p q r)
    (hLP : IsLimitPointAtRight a b p q r) (f g : (slMaxOp h).domain) :
    wronskianRight h f g = 0 := by
  have := leftFilter_neBot h.lt; obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  have hten :
      Tendsto (slWronskian (slMaxRep0 h f) (slMaxRep1 h f) (slMaxRep0 h g) (slMaxRep1 h g))
        (leftFilter b) (𝓝 (wronskianConjRight h (slMaxConj h f) g)) := by
    refine (tendsto_wronskianConjRight h (slMaxConj h f) g).congr' ?_
    filter_upwards [openInterval_mem_leftFilter hc.2] with x hx
    have hx_ab : x ∈ openInterval a b := ⟨hc.1.trans hx.1, hx.2⟩
    have hc_f := slMaxRep_conj h f
    simp only [slWronskian_apply, hc_f.1 hx_ab, hc_f.2.1 hx_ab, Complex.conj_conj]
  rw [tendsto_nhds_unique (tendsto_wronskianRight h f g) hten]
  exact wronskianConjRight_eq_zero_of_isLimitPointAtRight h hLP (slMaxConj h f) g

private lemma slMaxOp_reflect (h : Hypothesis2_1 a b p q r) (f : (slMaxOp h).domain) :
    ∃ f_ref : (slMaxOp h.reflect).domain,
      ∀ x ∈ openInterval (-b) (-a),
        slMaxRep0 h.reflect f_ref x = slMaxRep0 h f (-x) ∧
        slMaxRep1 h.reflect f_ref x = -slMaxRep1 h f (-x) := by
  let U := reflectHilbert a b r
  let f_lp : SLHilbert (-b) (-a) (fun x ↦ r (-x)) := U f
  let Tf_lp : SLHilbert (-b) (-a) (fun x ↦ r (-x)) := U (slMaxOp h f)
  have hae_f : (fun x ↦ slMaxRep0 h f (-x)) =ᵐ[slMeasure (-b) (-a) (fun x ↦ r (-x))] f_lp :=
    ((measurePreserving_neg_slMeasure a b r).quasiMeasurePreserving.ae_eq_comp
      (slMaxRep0_ae_eq h f)).trans (coeFn_reflectHilbert a b r f).symm
  have hae_Tf : (fun x ↦ (slMaxOp h f : SLHilbert a b r) (-x)) =ᵐ[
      slMeasure (-b) (-a) (fun x ↦ r (-x))] Tf_lp :=
    (coeFn_reflectHilbert a b r (slMaxOp h f)).symm
  have hsol : IsSLQuasiSol (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x))
      (fun x ↦ slMaxRep0 h f (-x)) (fun x ↦ -slMaxRep1 h f (-x)) Tf_lp :=
    (isSLQuasiSol_reflect h (isSLQuasiSol_slMaxRep h f)).congr_rhs h.reflect hae_Tf
  let f_ref : (slMaxOp h.reflect).domain := ⟨f_lp, (mem_slMaxOp_domain_iff h.reflect f_lp).mpr
    ⟨fun x ↦ slMaxRep0 h f (-x), fun x ↦ -slMaxRep1 h f (-x), Tf_lp, hsol, hae_f⟩⟩
  obtain ⟨h0, h1, _⟩ := eqOn_slMaxRep_of_isSLQuasiSol (g := f_ref) h.reflect hsol hae_f
  exact ⟨f_ref, fun x hx ↦ ⟨(h0 hx).symm, (h1 hx).symm⟩⟩

private lemma tendsto_neg_rightFilter_leftFilter (a : EReal) :
    Tendsto Neg.neg (rightFilter a) (leftFilter (-a)) := by
  induction a using EReal.rec with
  | bot =>
    rw [rightFilter_bot, EReal.neg_bot, leftFilter_top]; exact Filter.tendsto_neg_atBot_atTop
  | coe a₀ =>
    rw [rightFilter_coe, ← EReal.coe_neg, leftFilter_coe]
    exact continuous_neg.continuousWithinAt.tendsto_nhdsWithin fun _ hx ↦ neg_lt_neg hx
  | top =>
    have hempty : Set.Ioi (⊤ : EReal) = ∅ := by ext z; simp
    simp only [rightFilter_def, hempty, nhdsWithin_empty, Filter.comap_bot, tendsto_bot]

/-- Vanishing of `W(conj f, g)(a) = 0` for all `f, g ∈ dom(T_max)` in the limit-point case at
`a`. -/
theorem wronskianConjLeft_eq_zero_of_isLimitPointAtLeft (h : Hypothesis2_1 a b p q r)
    (hLP : IsLimitPointAtLeft a b p q r) (f g : (slMaxOp h).domain) :
    wronskianConjLeft h f g = 0 := by
  obtain ⟨f_ref, hf_ref⟩ := slMaxOp_reflect h f
  obtain ⟨g_ref, hg_ref⟩ := slMaxOp_reflect h g
  have hR0 := wronskianConjRight_eq_zero_of_isLimitPointAtRight h.reflect
    ((isLimitPointAtLeft_iff_reflect h).mp hLP) f_ref g_ref
  have := rightFilter_neBot h.lt; obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  have hten : Tendsto (slWronskian (fun t ↦ conj (slMaxRep0 h f t))
      (fun t ↦ conj (slMaxRep1 h f t)) (slMaxRep0 h g) (slMaxRep1 h g))
      (rightFilter a) (𝓝 (-wronskianConjRight h.reflect f_ref g_ref)) := by
    refine ((tendsto_wronskianConjRight h.reflect f_ref g_ref).comp
      (tendsto_neg_rightFilter_leftFilter a)).neg.congr' ?_
    filter_upwards [openInterval_mem_rightFilter hc.1] with t ht
    have hnt : -t ∈ openInterval (-b) (-a) :=
      neg_mem_openInterval_reflect.mpr ⟨ht.1, ht.2.trans hc.2⟩
    simp only [Function.comp_apply, slWronskian_apply, (hf_ref (-t) hnt).1, (hf_ref (-t) hnt).2,
      (hg_ref (-t) hnt).1, (hg_ref (-t) hnt).2, neg_neg, _root_.map_neg]; ring
  rw [tendsto_nhds_unique (tendsto_wronskianConjLeft h f g) hten, hR0, neg_zero]

/-- Vanishing of `W(f, g)(a) = 0` for all `f, g ∈ dom(T_max)` in the limit-point case at `a`. -/
theorem wronskianLeft_eq_zero_of_isLimitPointAtLeft (h : Hypothesis2_1 a b p q r)
    (hLP : IsLimitPointAtLeft a b p q r) (f g : (slMaxOp h).domain) :
    wronskianLeft h f g = 0 := by
  have := rightFilter_neBot h.lt; obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  have hten :
      Tendsto (slWronskian (slMaxRep0 h f) (slMaxRep1 h f) (slMaxRep0 h g) (slMaxRep1 h g))
        (rightFilter a) (𝓝 (wronskianConjLeft h (slMaxConj h f) g)) := by
    refine (tendsto_wronskianConjLeft h (slMaxConj h f) g).congr' ?_
    filter_upwards [openInterval_mem_rightFilter hc.1] with x hx
    have hx_ab : x ∈ openInterval a b := ⟨hx.1, hx.2.trans hc.2⟩
    have hc_f := slMaxRep_conj h f
    simp only [slWronskian_apply, hc_f.1 hx_ab, hc_f.2.1 hx_ab, Complex.conj_conj]
  rw [tendsto_nhds_unique (tendsto_wronskianLeft h f g) hten]
  exact wronskianConjLeft_eq_zero_of_isLimitPointAtLeft h hLP (slMaxConj h f) g

private lemma deficiencySub_eq_bot_of_limitPoint (h : Hypothesis2_1 a b p q r)
    (hLPa : IsLimitPointAtLeft a b p q r) (hLPb : IsLimitPointAtRight a b p q r)
    {z : ℂ} (hz : z.im ≠ 0) : deficiencySub h z = ⊥ := by
  rw [Submodule.eq_bot_iff]; rintro u ⟨g, hgu⟩
  let gm : (slMaxOp h).domain := ⟨g.1, slMaxOp_restrict_eq h g.2⟩
  have hgr := slMaxOp_green_formula h gm gm
  rw [wronskianConjLeft_eq_zero_of_isLimitPointAtLeft h hLPa gm gm,
    wronskianConjRight_eq_zero_of_isLimitPointAtRight h hLPb gm gm, sub_self,
    slMaxOp_deficiency_apply h g.2, inner_smul_left, inner_smul_right, ← sub_mul,
    mul_eq_zero] at hgr
  have hdiff : conj z - z ≠ 0 := fun heq ↦ hz (Complex.conj_eq_iff_im.mp (sub_eq_zero.mp heq))
  have hg0 : (g : SLHilbert a b r) = 0 := inner_self_eq_zero.mp (hgr.resolve_left hdiff)
  exact Subtype.ext <| funext fun x ↦ (hgu x).trans <|
    ((isSLQuasiSol_slMaxRep h gm).1.eqOn_of_ae_eq h (IsQuasiDiffPair.zero a b p)
      ((slMaxRep0_ae_eq h gm).trans (hg0 ▸ Lp.coeFn_zero ℂ 2 (slMeasure a b r)))).1 x.2

private lemma finrank_deficiencySub_cases (h : Hypothesis2_1 a b p q r) {z : ℂ}
    (hz : z.im = 1 ∨ z.im = -1) :
    (IsQuasiRegular a b p q r → Module.finrank ℂ (deficiencySub h z) = 2) ∧
    ((IsLimitCircleAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r) ∨
      (IsLimitPointAtLeft a b p q r ∧ IsLimitCircleAtRight a b p q r) →
      Module.finrank ℂ (deficiencySub h z) = 1) ∧
    (IsLimitPointAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r →
      Module.finrank ℂ (deficiencySub h z) = 0) := by
  have hzne : z.im ≠ 0 := by rcases hz with h1 | h1 <;> rw [h1] <;> norm_num
  refine ⟨fun hQR ↦ ?_, ?_, fun ⟨hLa, hLb⟩ ↦ ?_⟩
  · rw [deficiencySub_eq_top_of_isQuasiRegular h hQR z, finrank_top, finrank_slSolSpace]
  · rintro (⟨hLC, hLP⟩ | ⟨hLP, hLC⟩)
    · exact finrank_deficiencySub_of_limitCircleLeft_limitPointRight h hLC hLP hzne
    · exact finrank_deficiencySub_of_limitPointLeft_limitCircleRight h hLP hLC hzne
  · rw [deficiencySub_eq_bot_of_limitPoint h hLa hLb hzne, finrank_bot]

/-- Positive deficiency dimension `dim_ℂ N_i(T_min)` in all three limit-circle/limit-point
cases. -/
theorem finrank_deficiencyPlus_slMinOp (h : Hypothesis2_1 a b p q r) :
    (IsQuasiRegular a b p q r → Module.finrank ℂ ((slMinOp h).deficiencyPlus) = 2) ∧
    ((IsLimitCircleAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r) ∨
      (IsLimitPointAtLeft a b p q r ∧ IsLimitCircleAtRight a b p q r) →
      Module.finrank ℂ ((slMinOp h).deficiencyPlus) = 1) ∧
    (IsLimitPointAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r →
      Module.finrank ℂ ((slMinOp h).deficiencyPlus) = 0) := by
  rw [LinearPMap.deficiencyPlus_def, deficiencySub_finrank_eq]
  exact finrank_deficiencySub_cases h (Or.inl Complex.I_im)

/-- Negative deficiency dimension `dim_ℂ N_{-i}(T_min)` in all three limit-circle/limit-point
cases. -/
theorem finrank_deficiencyMinus_slMinOp (h : Hypothesis2_1 a b p q r) :
    (IsQuasiRegular a b p q r → Module.finrank ℂ ((slMinOp h).deficiencyMinus) = 2) ∧
    ((IsLimitCircleAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r) ∨
      (IsLimitPointAtLeft a b p q r ∧ IsLimitCircleAtRight a b p q r) →
      Module.finrank ℂ ((slMinOp h).deficiencyMinus) = 1) ∧
    (IsLimitPointAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r →
      Module.finrank ℂ ((slMinOp h).deficiencyMinus) = 0) := by
  rw [LinearPMap.deficiencyMinus_def, deficiencySub_finrank_eq]
  exact finrank_deficiencySub_cases h (Or.inr (by simp))

/-- Cardinal positive deficiency index `n_+(T_min)` in all three limit-circle/limit-point
cases. -/
theorem deficiencyIndexPlus_slMinOp (h : Hypothesis2_1 a b p q r) :
    (IsQuasiRegular a b p q r → (slMinOp h).deficiencyIndexPlus = 2) ∧
    ((IsLimitCircleAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r) ∨
      (IsLimitPointAtLeft a b p q r ∧ IsLimitCircleAtRight a b p q r) →
      (slMinOp h).deficiencyIndexPlus = 1) ∧
    (IsLimitPointAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r →
      (slMinOp h).deficiencyIndexPlus = 0) := by
  rw [LinearPMap.deficiencyIndexPlus_def, LinearPMap.deficiencyPlus_def, deficiencySub_rank_eq]
  have hfin := finrank_deficiencyPlus_slMinOp h
  rw [LinearPMap.deficiencyPlus_def, deficiencySub_finrank_eq] at hfin
  exact ⟨fun hQR ↦ by rw [hfin.1 hQR]; norm_cast, fun h1 ↦ by rw [hfin.2.1 h1]; norm_cast,
    fun h0 ↦ by rw [hfin.2.2 h0]; norm_cast⟩

/-- Cardinal negative deficiency index `n_-(T_min)` in all three limit-circle/limit-point
cases. -/
theorem deficiencyIndexMinus_slMinOp (h : Hypothesis2_1 a b p q r) :
    (IsQuasiRegular a b p q r → (slMinOp h).deficiencyIndexMinus = 2) ∧
    ((IsLimitCircleAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r) ∨
      (IsLimitPointAtLeft a b p q r ∧ IsLimitCircleAtRight a b p q r) →
      (slMinOp h).deficiencyIndexMinus = 1) ∧
    (IsLimitPointAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r →
      (slMinOp h).deficiencyIndexMinus = 0) := by
  rw [LinearPMap.deficiencyIndexMinus_def, LinearPMap.deficiencyMinus_def, deficiencySub_rank_eq]
  have hfin := finrank_deficiencyMinus_slMinOp h
  rw [LinearPMap.deficiencyMinus_def, deficiencySub_finrank_eq] at hfin
  exact ⟨fun hQR ↦ by rw [hfin.1 hQR]; norm_cast, fun h1 ↦ by rw [hfin.2.1 h1]; norm_cast,
    fun h0 ↦ by rw [hfin.2.2 h0]; norm_cast⟩

/-- Paired deficiency indices `HasDeficiencyIndices (slMinOp h) n n` in each endpoint case. -/
theorem hasDeficiencyIndices_slMinOp (h : Hypothesis2_1 a b p q r) :
    (IsQuasiRegular a b p q r → (slMinOp h).HasDeficiencyIndices 2 2) ∧
    ((IsLimitCircleAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r) ∨
      (IsLimitPointAtLeft a b p q r ∧ IsLimitCircleAtRight a b p q r) →
      (slMinOp h).HasDeficiencyIndices 1 1) ∧
    (IsLimitPointAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r →
      (slMinOp h).HasDeficiencyIndices 0 0) := by
  have hp := deficiencyIndexPlus_slMinOp h; have hm := deficiencyIndexMinus_slMinOp h
  simp only [LinearPMap.deficiencyIndexPlus_def, LinearPMap.deficiencyPlus_def,
    LinearPMap.deficiencyIndexMinus_def, LinearPMap.deficiencyMinus_def] at hp hm
  simp only [LinearPMap.hasDeficiencyIndices_iff]
  exact ⟨fun hQR ↦ ⟨hp.1 hQR, hm.1 hQR⟩, fun h1 ↦ ⟨hp.2.1 h1, hm.2.1 h1⟩,
    fun h0 ↦ ⟨hp.2.2 h0, hm.2.2 h0⟩⟩

/-- Self-adjointness of `T_min` holds iff `τ` is in the limit-point case at both `a` and `b`. -/
theorem isSelfAdjoint_slMinOp_iff (h : Hypothesis2_1 a b p q r) :
    IsSelfAdjoint (slMinOp h) ↔
      IsLimitPointAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r := by
  rw [LinearPMap.isSelfAdjoint_iff_deficiencyIndex_eq_zero (dense_slMinOp_domain h)
    (slMinOp_isFormalAdjoint h) (isClosable_slPreminOp h).closure_isClosed]
  refine ⟨fun ⟨hp0, _⟩ ↦ ?_,
    fun hLP ↦ ⟨(deficiencyIndexPlus_slMinOp h).2.2 hLP, (deficiencyIndexMinus_slMinOp h).2.2 hLP⟩⟩
  by_cases hLa : IsLimitCircleAtLeft a b p q r <;> by_cases hLb : IsLimitCircleAtRight a b p q r
  · have := (deficiencyIndexPlus_slMinOp h).1 ⟨hLa, hLb⟩; rw [hp0] at this; norm_num at this
  · have := (deficiencyIndexPlus_slMinOp h).2.1 (Or.inl ⟨hLa, hLb⟩)
    rw [hp0] at this; norm_num at this
  · have := (deficiencyIndexPlus_slMinOp h).2.1 (Or.inr ⟨hLa, hLb⟩)
    rw [hp0] at this; norm_num at this
  · exact ⟨hLa, hLb⟩

/-- Self-adjointness of `T_max` holds iff `τ` is in the limit-point case at both `a` and `b`. -/
theorem isSelfAdjoint_slMaxOp_iff (h : Hypothesis2_1 a b p q r) :
    IsSelfAdjoint (slMaxOp h) ↔
      IsLimitPointAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r := by
  rw [← isSelfAdjoint_slMinOp_iff h]
  refine ⟨fun hmax ↦ ?_, fun hmin ↦ ?_⟩
  · have heq := LinearPMap.isSelfAdjoint_def.mp hmax
    rw [adjoint_slMaxOp h] at heq; rwa [← heq] at hmax
  · have heq := LinearPMap.isSelfAdjoint_def.mp hmin
    rw [adjoint_slMinOp h] at heq; rwa [← heq] at hmin

/-- Equality `T_min = T_max` holds iff `τ` is in the limit-point case at both `a` and `b`. -/
theorem slMinOp_eq_slMaxOp_iff_limitPoint (h : Hypothesis2_1 a b p q r) :
    slMinOp h = slMaxOp h ↔ IsLimitPointAtLeft a b p q r ∧ IsLimitPointAtRight a b p q r := by
  rw [← isSelfAdjoint_slMinOp_iff h, LinearPMap.isSelfAdjoint_def, adjoint_slMinOp h, eq_comm]

end DeficiencyIndices


end Papers.arxiv_2110_15913

end
