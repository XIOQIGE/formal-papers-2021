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

public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import Papers.arxiv_2110_15913.SturmLiouville

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Maximal, Preminimal, and Minimal Sturm–Liouville Operators and Green's Formula

This module constructs the maximal operator `T_max`, preminimal operator `dotT_min`, and minimal
operator `T_min` associated with a singular three-coefficient Sturm–Liouville expression `τ` under
`Hypothesis2_1` in `L²((a, b); r dx)` under standard Lean axioms, proving boundary Wronskian
limits, Green's formula on `dom(T_max)`, equivalence of `dom(dotT_min)` with compact support in
`(a, b)`, formal adjointness `(dotT_min) ⊆ (T_max)†`, and the compactly supported Carathéodory
test-function theorem used to establish density and `(dotT_min)† = T_max`.

## Main declarations

* `Papers.«arxiv-2110.15913».slMaxOp`, `Papers.«arxiv-2110.15913».slMaxRep0`,
  `Papers.«arxiv-2110.15913».slMaxRep1`,
  `Papers.«arxiv-2110.15913».slMaxOp_apply_eq_of_isSLQuasiSol`,
  `Papers.«arxiv-2110.15913».mem_deficiencySubspace_slMaxOp_iff`: maximal Sturm–Liouville operator
  `T_max` and its canonical continuous representatives.
* `Papers.«arxiv-2110.15913».wronskianLeft`, `Papers.«arxiv-2110.15913».wronskianRight`,
  `Papers.«arxiv-2110.15913».wronskianConjLeft`, `Papers.«arxiv-2110.15913».wronskianConjRight`,
  `Papers.«arxiv-2110.15913».slMaxOp_green_formula`: boundary Wronskian limits and global
  Green's formula on `dom(T_max)`.
* `Papers.«arxiv-2110.15913».slPreminOp`,
  `Papers.«arxiv-2110.15913».mem_slPreminOp_domain_iff_isCompact_closure`,
  `Papers.«arxiv-2110.15913».slMinOp`,
  `Papers.«arxiv-2110.15913».slPreminOp_isFormalAdjoint_slMaxOp`,
  `Papers.«arxiv-2110.15913».slPreminOp_isFormalAdjoint`: preminimal operator `dotT_min`, compact-
  support characterization, minimal operator `T_min`, and formal adjointness.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Section 2 (lines 507–530,
  `\label{2.2}`, `\label{2.3}`, `(527)`): `slMaxOp`, `slPreminOp`,
  `mem_slPreminOp_domain_iff_isCompact_closure`, `slMinOp`, `slMaxOp_green_formula`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Maximal Sturm–Liouville Operator `T_max` -/

section MaximalOperator

variable {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)

/-- Predicate asserting that `g : SLHilbert a b r` lies in `dom(T_max)`: there exist continuous
representatives `(g₀, g₁)` and a square-integrable `Tg` satisfying `IsSLQuasiSol` with
`g₀ =ᵐ[slMeasure a b r] g`. -/
@[expose] def InSLMaxDom (a b : EReal) (p q r : ℝ → ℝ) (g : SLHilbert a b r) : Prop :=
  ∃ (g₀ g₁ : ℝ → ℂ) (Tg : SLHilbert a b r),
    IsSLQuasiSol a b p q r g₀ g₁ Tg ∧ g₀ =ᵐ[slMeasure a b r] g

/-- Definitional unfolding of `InSLMaxDom`. -/
theorem inSLMaxDom_def (a b : EReal) (p q r : ℝ → ℝ) (g : SLHilbert a b r) :
    InSLMaxDom a b p q r g ↔ ∃ (g₀ g₁ : ℝ → ℂ) (Tg : SLHilbert a b r),
      IsSLQuasiSol a b p q r g₀ g₁ Tg ∧ g₀ =ᵐ[slMeasure a b r] g := Iff.rfl

/-- Submodule `dom(T_max) ⊆ SLHilbert a b r`. -/
@[expose] def slMaxDomain : Submodule ℂ (SLHilbert a b r) where
  carrier := {g | InSLMaxDom a b p q r g}
  zero_mem' := by
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, 0, ?_, (Lp.coeFn_zero ℂ 2 (slMeasure a b r)).symm⟩
    exact (IsSLQuasiSol.zero a b p q r).congr_rhs h
      (Lp.coeFn_zero ℂ 2 (slMeasure a b r)).symm
  add_mem' := by
    rintro f g ⟨f₀, f₁, Tf, hf_sol, hf_ae⟩ ⟨g₀, g₁, Tg, hg_sol, hg_ae⟩
    refine ⟨fun t ↦ f₀ t + g₀ t, fun t ↦ f₁ t + g₁ t, Tf + Tg, ?_, ?_⟩
    · exact (hf_sol.add h hg_sol).congr_rhs h (Lp.coeFn_add Tf Tg).symm
    · exact (hf_ae.add hg_ae).trans (Lp.coeFn_add f g).symm
  smul_mem' := by
    rintro c₀ g ⟨g₀, g₁, Tg, hg_sol, hg_ae⟩
    refine ⟨fun t ↦ c₀ * g₀ t, fun t ↦ c₀ * g₁ t, c₀ • Tg, ?_, ?_⟩
    · have hsm : (fun t ↦ c₀ * (Tg : ℝ → ℂ) t) =ᵐ[slMeasure a b r]
          ((c₀ • Tg : SLHilbert a b r) : ℝ → ℂ) := by
        filter_upwards [Lp.coeFn_smul c₀ Tg] with t ht
        simp only [Pi.smul_apply, smul_eq_mul, ht]
      exact (hg_sol.smul c₀).congr_rhs h hsm
    · filter_upwards [hg_ae, Lp.coeFn_smul c₀ g] with t ht1 ht2
      simp only [Pi.smul_apply, smul_eq_mul, ht1, ht2]

/-- Membership in `slMaxDomain h` coincides with `InSLMaxDom a b p q r`. -/
@[simp, grind =]
theorem mem_slMaxDomain_iff (g : SLHilbert a b r) :
    g ∈ slMaxDomain h ↔ InSLMaxDom a b p q r g := Iff.rfl

private lemma existsUnique_Tg_of_inSLMaxDom {g : SLHilbert a b r} (hg : g ∈ slMaxDomain h) :
    ∃! Tg : SLHilbert a b r, ∃ g₀ g₁ : ℝ → ℂ,
      IsSLQuasiSol a b p q r g₀ g₁ Tg ∧ g₀ =ᵐ[slMeasure a b r] g := by
  rcases hg with ⟨g₀, g₁, Tg, hsol, hae⟩
  refine ⟨Tg, ⟨g₀, g₁, hsol, hae⟩, ?_⟩
  rintro Tg' ⟨g₀', g₁', hsol', hae'⟩
  obtain ⟨_, _, hTg_ae⟩ := hsol.eqOn_and_ae_eq_of_ae_eq h hsol' (hae.trans hae'.symm)
  exact Lp.ext hTg_ae.symm

/-- The maximal Sturm–Liouville operator `T_max` in `L²((a, b); r dx)`. -/
def slMaxOp : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r where
  domain := slMaxDomain h
  toFun :=
    { toFun := fun g ↦ Classical.choose (existsUnique_Tg_of_inSLMaxDom h g.2).exists
      map_add' := fun f g ↦ by
        have hfg := Classical.choose_spec (existsUnique_Tg_of_inSLMaxDom h (f + g).2).exists
        have hf := Classical.choose_spec (existsUnique_Tg_of_inSLMaxDom h f.2).exists
        have hg := Classical.choose_spec (existsUnique_Tg_of_inSLMaxDom h g.2).exists
        rcases hf with ⟨f₀, f₁, hf_sol, hf_ae⟩
        rcases hg with ⟨g₀, g₁, hg_sol, hg_ae⟩
        have hsum_sol := (hf_sol.add h hg_sol).congr_rhs h
          (Lp.coeFn_add (Classical.choose (existsUnique_Tg_of_inSLMaxDom h f.2).exists)
            (Classical.choose (existsUnique_Tg_of_inSLMaxDom h g.2).exists)).symm
        have hsum_ae : (fun t ↦ f₀ t + g₀ t) =ᵐ[slMeasure a b r] (f + g : SLHilbert a b r) :=
          (hf_ae.add hg_ae).trans (Lp.coeFn_add (f : SLHilbert a b r) (g : SLHilbert a b r)).symm
        exact ((existsUnique_Tg_of_inSLMaxDom h (f + g).2).unique hfg
          ⟨fun t ↦ f₀ t + g₀ t, fun t ↦ f₁ t + g₁ t, hsum_sol, hsum_ae⟩)
      map_smul' := fun c₀ g ↦ by
        have hcg := Classical.choose_spec (existsUnique_Tg_of_inSLMaxDom h (c₀ • g).2).exists
        have hg := Classical.choose_spec (existsUnique_Tg_of_inSLMaxDom h g.2).exists
        rcases hg with ⟨g₀, g₁, hg_sol, hg_ae⟩
        let Tg := Classical.choose (existsUnique_Tg_of_inSLMaxDom h g.2).exists
        have hsm_sol : IsSLQuasiSol a b p q r (fun t ↦ c₀ * g₀ t) (fun t ↦ c₀ * g₁ t)
            ((c₀ • Tg : SLHilbert a b r)) := by
          refine (hg_sol.smul c₀).congr_rhs h ?_
          filter_upwards [Lp.coeFn_smul c₀ Tg] with t ht
          simp only [Pi.smul_apply, smul_eq_mul, ht, Tg]
        have hsm_ae : (fun t ↦ c₀ * g₀ t) =ᵐ[slMeasure a b r]
            ((c₀ • g : (slMaxDomain h)) : SLHilbert a b r) := by
          rw [SetLike.val_smul]
          filter_upwards [hg_ae, Lp.coeFn_smul c₀ (g : SLHilbert a b r)] with t ht1 ht2
          simp only [Pi.smul_apply, smul_eq_mul, ht1, ht2]
        simpa only [RingHom.id_apply] using ((existsUnique_Tg_of_inSLMaxDom h (c₀ • g).2).unique hcg
          ⟨fun t ↦ c₀ * g₀ t, fun t ↦ c₀ * g₁ t, hsm_sol, hsm_ae⟩) }

/-- Membership in `(slMaxOp h).domain` coincides with `InSLMaxDom a b p q r`. -/
@[simp, grind =]
theorem mem_slMaxOp_domain_iff (g : SLHilbert a b r) :
    g ∈ (slMaxOp h).domain ↔ InSLMaxDom a b p q r g := Iff.rfl

/-- Characterization of `(slMaxOp h) g = Tf` from any quasi-derivative representative. -/
theorem slMaxOp_apply_eq_of_isSLQuasiSol {g : (slMaxOp h).domain} {g₀ g₁ : ℝ → ℂ}
    {Tf : SLHilbert a b r} (hsol : IsSLQuasiSol a b p q r g₀ g₁ Tf)
    (hae : g₀ =ᵐ[slMeasure a b r] (g : SLHilbert a b r)) :
    slMaxOp h g = Tf :=
  (existsUnique_Tg_of_inSLMaxDom h g.2).unique
    (Classical.choose_spec (existsUnique_Tg_of_inSLMaxDom h g.2).exists)
    ⟨g₀, g₁, hsol, hae⟩

private lemma exists_unique_rep_pair_of_mem_slMaxDom {g : SLHilbert a b r}
    (hg : g ∈ (slMaxOp h).domain) :
    ∃ (g₀ g₁ : ℝ → ℂ), IsSLQuasiSol a b p q r g₀ g₁ (slMaxOp h ⟨g, hg⟩) ∧
      g₀ =ᵐ[slMeasure a b r] g := by
  have hspec := Classical.choose_spec (existsUnique_Tg_of_inSLMaxDom h hg).exists
  rcases hspec with ⟨g₀, g₁, hsol, hae⟩
  exact ⟨g₀, g₁, hsol, hae⟩

/-- Canonical continuous representative `g₀` on `openInterval a b` for `g ∈ dom(T_max)`. -/
def slMaxRep0 (g : (slMaxOp h).domain) : ℝ → ℂ :=
  Classical.choose (exists_unique_rep_pair_of_mem_slMaxDom h g.2)

/-- Canonical continuous quasi-derivative `g₁ = p g₀'` on `openInterval a b` for
`g ∈ dom(T_max)`. -/
def slMaxRep1 (g : (slMaxOp h).domain) : ℝ → ℂ :=
  Classical.choose (Classical.choose_spec (exists_unique_rep_pair_of_mem_slMaxDom h g.2))

/-- The canonical representatives `(slMaxRep0 h g, slMaxRep1 h g)` satisfy the Carathéodory
Sturm–Liouville system with right-hand side `slMaxOp h g`. -/
theorem isSLQuasiSol_slMaxRep (g : (slMaxOp h).domain) :
    IsSLQuasiSol a b p q r (slMaxRep0 h g) (slMaxRep1 h g) (slMaxOp h g) :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_unique_rep_pair_of_mem_slMaxDom h g.2))).1

/-- The canonical continuous representative `slMaxRep0 h g` agrees almost everywhere with `g`
with respect to `slMeasure a b r`. -/
theorem slMaxRep0_ae_eq (g : (slMaxOp h).domain) :
    slMaxRep0 h g =ᵐ[slMeasure a b r] (g : SLHilbert a b r) :=
  (Classical.choose_spec (Classical.choose_spec
    (exists_unique_rep_pair_of_mem_slMaxDom h g.2))).2

/-- Any Carathéodory quasi-derivative pair `(g₀, g₁)` representing `g ∈ dom(T_max)` agrees
pointwise on `openInterval a b` with `(slMaxRep0 h g, slMaxRep1 h g)`. -/
theorem eqOn_slMaxRep_of_isSLQuasiSol {g : (slMaxOp h).domain} {g₀ g₁ : ℝ → ℂ}
    {Tf : SLHilbert a b r} (hsol : IsSLQuasiSol a b p q r g₀ g₁ Tf)
    (hae : g₀ =ᵐ[slMeasure a b r] (g : SLHilbert a b r)) :
    EqOn g₀ (slMaxRep0 h g) (openInterval a b) ∧
      EqOn g₁ (slMaxRep1 h g) (openInterval a b) ∧ Tf = slMaxOp h g := by
  have hTf := (slMaxOp_apply_eq_of_isSLQuasiSol h hsol hae).symm
  obtain ⟨h0, h1, _⟩ := hsol.eqOn_and_ae_eq_of_ae_eq h (isSLQuasiSol_slMaxRep h g)
    (hae.trans (slMaxRep0_ae_eq h g).symm)
  exact ⟨h0, h1, hTf⟩

/-- Pointwise additivity on `openInterval a b` of the canonical maximal-domain representatives
`slMaxRep0` and `slMaxRep1`. -/
theorem slMaxRep_add (f g : (slMaxOp h).domain) :
    EqOn (slMaxRep0 h (f + g)) (fun t ↦ slMaxRep0 h f t + slMaxRep0 h g t) (openInterval a b) ∧
      EqOn (slMaxRep1 h (f + g)) (fun t ↦ slMaxRep1 h f t + slMaxRep1 h g t)
        (openInterval a b) := by
  have hsol := ((isSLQuasiSol_slMaxRep h f).add h (isSLQuasiSol_slMaxRep h g)).congr_rhs h
    (Lp.coeFn_add (slMaxOp h f) (slMaxOp h g)).symm
  have hae : (fun t ↦ slMaxRep0 h f t + slMaxRep0 h g t) =ᵐ[slMeasure a b r]
      ((f + g : (slMaxOp h).domain) : SLHilbert a b r) :=
    ((slMaxRep0_ae_eq h f).add (slMaxRep0_ae_eq h g)).trans
      (Lp.coeFn_add (f : SLHilbert a b r) (g : SLHilbert a b r)).symm
  exact (isSLQuasiSol_slMaxRep h (f + g)).1.eqOn_of_ae_eq h hsol.1
    ((slMaxRep0_ae_eq h (f + g)).trans hae.symm)

/-- Pointwise scalar-multiplication compatibility on `openInterval a b` of `slMaxRep0` and
`slMaxRep1`. -/
theorem slMaxRep_smul (c₀ : ℂ) (g : (slMaxOp h).domain) :
    EqOn (slMaxRep0 h (c₀ • g)) (fun t ↦ c₀ * slMaxRep0 h g t) (openInterval a b) ∧
      EqOn (slMaxRep1 h (c₀ • g)) (fun t ↦ c₀ * slMaxRep1 h g t) (openInterval a b) := by
  have hae : (fun t ↦ c₀ * slMaxRep0 h g t) =ᵐ[slMeasure a b r]
      ((c₀ • g : (slMaxOp h).domain) : SLHilbert a b r) := by
    rw [SetLike.val_smul]
    filter_upwards [slMaxRep0_ae_eq h g, Lp.coeFn_smul c₀ (g : SLHilbert a b r)] with t ht1 ht2
    simp only [Pi.smul_apply, smul_eq_mul, ht1, ht2]
  have hpair : IsQuasiDiffPair a b p (fun t ↦ c₀ * slMaxRep0 h g t)
      (fun t ↦ c₀ * slMaxRep1 h g t) := (isSLQuasiSol_slMaxRep h g).1.smul c₀
  exact (isSLQuasiSol_slMaxRep h (c₀ • g)).1.eqOn_of_ae_eq h hpair
    ((slMaxRep0_ae_eq h (c₀ • g)).trans hae.symm)

/-- Membership in `ker(T_max - z I)`: `g ∈ dom(T_max)` and `T_max g = z • g` iff `g` admits a
Carathéodory quasi-derivative representative solving `(τ - z) u = 0` on `openInterval a b`. -/
theorem mem_deficiencySubspace_slMaxOp_iff (z : ℂ) (g : SLHilbert a b r) :
    (∃ hg : g ∈ (slMaxOp h).domain, slMaxOp h ⟨g, hg⟩ = z • g) ↔
      ∃ g₀ g₁ : ℝ → ℂ, IsSLQuasiSol a b p q r g₀ g₁ (fun t ↦ z * g₀ t) ∧
        g₀ =ᵐ[slMeasure a b r] g := by
  constructor
  · rintro ⟨hg, hTg⟩
    refine ⟨slMaxRep0 h ⟨g, hg⟩, slMaxRep1 h ⟨g, hg⟩, ?_, slMaxRep0_ae_eq h ⟨g, hg⟩⟩
    refine (isSLQuasiSol_slMaxRep h ⟨g, hg⟩).congr_rhs h ?_
    filter_upwards [Lp.coeFn_smul z g, slMaxRep0_ae_eq h ⟨g, hg⟩] with t htz ht0
    rw [hTg]
    simp only [Pi.smul_apply, smul_eq_mul, ht0, htz]
  · rintro ⟨g₀, g₁, hsol, hae⟩
    have hsol' : IsSLQuasiSol a b p q r g₀ g₁ ((z • g : SLHilbert a b r)) := by
      refine hsol.congr_rhs h ?_
      filter_upwards [hae, Lp.coeFn_smul z g] with t ht1 ht2
      simp only [Pi.smul_apply, smul_eq_mul, ht1, ht2]
    have hg_dom : g ∈ (slMaxOp h).domain := ⟨g₀, g₁, z • g, hsol', hae⟩
    exact ⟨hg_dom, slMaxOp_apply_eq_of_isSLQuasiSol h hsol' hae⟩

end MaximalOperator

/-! ### 2. Boundary Wronskian Limits and Global Green's Formula -/

section GreenFormula

variable {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)

/-- Pointwise inner-product/Lagrange identity: for `f, g ∈ dom(T_max)` and `c, d ∈ (a, b)`,
`∫_{c}^{d} (conj (T_max f) g - conj f (T_max g)) r = W(conj f, g)(d) - W(conj f, g)(c)`. -/
theorem slMaxOp_integral_Icc_sub (f g : (slMaxOp h).domain) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    slWronskian (fun t ↦ conj (slMaxRep0 h f t)) (fun t ↦ conj (slMaxRep1 h f t))
        (slMaxRep0 h g) (slMaxRep1 h g) d -
      slWronskian (fun t ↦ conj (slMaxRep0 h f t)) (fun t ↦ conj (slMaxRep1 h f t))
        (slMaxRep0 h g) (slMaxRep1 h g) c =
      ∫ t in c..d, (r t : ℂ) *
        (conj ((slMaxOp h f : SLHilbert a b r) t) * (g : SLHilbert a b r) t -
          conj ((f : SLHilbert a b r) t) * (slMaxOp h g : SLHilbert a b r) t) := by
  have h1 := slWronskian_conj_sub_eq_integral h (isSLQuasiSol_slMaxRep h f)
    (isSLQuasiSol_slMaxRep h g) hc hd
  refine h1.trans (intervalIntegral.integral_congr_ae_restrict ?_)
  have hsub : Set.uIoc c d ⊆ openInterval a b := by
    rcases le_total c d with hle | hge
    · rw [uIoc_of_le hle]; exact Ioc_subset_Icc_self.trans (Icc_subset_openInterval hc hd)
    · rw [uIoc_of_ge hge]; exact Ioc_subset_Icc_self.trans (Icc_subset_openInterval hd hc)
  have hf0 := ae_restrict_of_ae_restrict_of_subset hsub ((ae_slMeasure_eq h) ▸ slMaxRep0_ae_eq h f)
  have hg0 := ae_restrict_of_ae_restrict_of_subset hsub ((ae_slMeasure_eq h) ▸ slMaxRep0_ae_eq h g)
  filter_upwards [hf0, hg0] with t hft hgt
  simp only [hft, hgt]

private lemma integrable_slMax_lagrange_integrand (f g : (slMaxOp h).domain) :
    IntegrableOn (fun t : ℝ ↦ (r t : ℂ) *
      (conj ((slMaxOp h f : SLHilbert a b r) t) * (g : SLHilbert a b r) t -
        conj ((f : SLHilbert a b r) t) * (slMaxOp h g : SLHilbert a b r) t))
      (openInterval a b) volume := by
  have hint_sl : Integrable (fun t : ℝ ↦
      conj ((slMaxOp h f : SLHilbert a b r) t) * (g : SLHilbert a b r) t -
        conj ((f : SLHilbert a b r) t) * (slMaxOp h g : SLHilbert a b r) t)
      (slMeasure a b r) := by
    have h1 : Integrable (fun t ↦ inner ℂ ((slMaxOp h f : SLHilbert a b r) t)
        ((g : SLHilbert a b r) t)) (slMeasure a b r) :=
      L2.integrable_inner (slMaxOp h f) (g : SLHilbert a b r)
    have h2 : Integrable (fun t ↦ inner ℂ ((f : SLHilbert a b r) t)
        ((slMaxOp h g : SLHilbert a b r) t)) (slMeasure a b r) :=
      L2.integrable_inner (f : SLHilbert a b r) (slMaxOp h g)
    exact (h1.sub h2).congr (Eventually.of_forall fun t ↦ by
      simp only [Pi.sub_apply, RCLike.inner_apply]; ring)
  have hrm : AEMeasurable (fun x ↦ ENNReal.ofReal (r x)) (volume.restrict (openInterval a b)) :=
    h.aestronglyMeasurable_r.aemeasurable.ennreal_ofReal
  have hlt_top : ∀ᵐ x ∂volume.restrict (openInterval a b), ENNReal.ofReal (r x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hint_smul : Integrable (fun t ↦ (ENNReal.ofReal (r t)).toReal •
      (conj ((slMaxOp h f : SLHilbert a b r) t) * (g : SLHilbert a b r) t -
        conj ((f : SLHilbert a b r) t) * (slMaxOp h g : SLHilbert a b r) t))
      (volume.restrict (openInterval a b)) :=
    (integrable_withDensity_iff_integrable_smul₀' hrm hlt_top).mp hint_sl
  refine hint_smul.congr ?_
  filter_upwards [h.ae_r_pos] with t hrt
  simp only [ENNReal.toReal_ofReal hrt.le, Complex.real_smul]

private lemma inner_slMaxOp_eq_integral (f g : (slMaxOp h).domain) :
    ⟪slMaxOp h f, (g : SLHilbert a b r)⟫_ℂ - ⟪(f : SLHilbert a b r), slMaxOp h g⟫_ℂ =
      ∫ t in openInterval a b, (r t : ℂ) *
        (conj ((slMaxOp h f : SLHilbert a b r) t) * (g : SLHilbert a b r) t -
          conj ((f : SLHilbert a b r) t) * (slMaxOp h g : SLHilbert a b r) t) := by
  have hi_sl : ⟪slMaxOp h f, (g : SLHilbert a b r)⟫_ℂ - ⟪(f : SLHilbert a b r), slMaxOp h g⟫_ℂ =
      ∫ t, (conj ((slMaxOp h f : SLHilbert a b r) t) * (g : SLHilbert a b r) t -
        conj ((f : SLHilbert a b r) t) * (slMaxOp h g : SLHilbert a b r) t)
      ∂(slMeasure a b r) := by
    have h1 := L2.inner_def (𝕜 := ℂ) (slMaxOp h f) (g : SLHilbert a b r)
    have h2 := L2.inner_def (𝕜 := ℂ) (f : SLHilbert a b r) (slMaxOp h g)
    have hi1 : Integrable (fun t ↦ inner ℂ ((slMaxOp h f : SLHilbert a b r) t)
        ((g : SLHilbert a b r) t)) (slMeasure a b r) :=
      L2.integrable_inner _ _
    have hi2 : Integrable (fun t ↦ inner ℂ ((f : SLHilbert a b r) t)
        ((slMaxOp h g : SLHilbert a b r) t)) (slMeasure a b r) :=
      L2.integrable_inner _ _
    rw [h1, h2, ← integral_sub hi1 hi2]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [RCLike.inner_apply]; ring
  refine hi_sl.trans ((integral_withDensity_eq_integral_toReal_smul₀
    h.aestronglyMeasurable_r.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) _).trans ?_)
  refine integral_congr_ae ?_
  filter_upwards [h.ae_r_pos] with t hrt
  simp [ENNReal.toReal_ofReal hrt.le]

private lemma ae_tendsto_Ioo_of_rightFilter (a : EReal) (c : ℝ) :
    ∀ᵐ t ∂volume.restrict (openInterval a c),
      ∀ᶠ d in rightFilter a, t ∈ Set.Ioo d c := by
  refine (ae_restrict_mem (MeasurableSet.openInterval a c)).mono fun t ht ↦ ?_
  have h1 : (t : EReal) < c := ht.2
  have h2 : a < (t : EReal) := ht.1
  have hmem : openInterval a t ∈ rightFilter a := openInterval_mem_rightFilter h2
  filter_upwards [hmem] with d hd
  exact ⟨EReal.coe_lt_coe_iff.mp hd.2, EReal.coe_lt_coe_iff.mp h1⟩

private lemma ae_tendsto_Ioc_of_leftFilter (b : EReal) (c : ℝ) :
    ∀ᵐ t ∂volume.restrict (openInterval c b),
      ∀ᶠ d in leftFilter b, t ∈ Set.Ioc c d := by
  refine (ae_restrict_mem (MeasurableSet.openInterval c b)).mono fun t ht ↦ ?_
  have h1 : (c : EReal) < t := ht.1
  have h2 : (t : EReal) < b := ht.2
  have hmem : openInterval t b ∈ leftFilter b := openInterval_mem_leftFilter h2
  filter_upwards [hmem] with d hd
  exact ⟨EReal.coe_lt_coe_iff.mp h1, (EReal.coe_lt_coe_iff.mp hd.1).le⟩

private lemma aecover_Ioc_leftFilter (b : EReal) (c : ℝ) :
    AECover (volume.restrict (openInterval c b)) (leftFilter b) (fun d ↦ Set.Ioc c d) where
  ae_eventually_mem := ae_tendsto_Ioc_of_leftFilter b c
  measurableSet _ := measurableSet_Ioc

private lemma aecover_Ioo_rightFilter (a : EReal) (c : ℝ) :
    AECover (volume.restrict (openInterval a c)) (rightFilter a) (fun d ↦ Set.Ioo d c) where
  ae_eventually_mem := ae_tendsto_Ioo_of_rightFilter a c
  measurableSet _ := measurableSet_Ioo

private lemma isCountablyGenerated_rightFilter (a : EReal) :
    (rightFilter a).IsCountablyGenerated := by
  induction a using EReal.rec with
  | bot => rw [rightFilter_bot]; infer_instance
  | coe a₀ => rw [rightFilter_coe]; infer_instance
  | top =>
    have hempty : Set.Ioi (⊤ : EReal) = ∅ := by ext z; simp
    simp only [rightFilter_def, hempty, nhdsWithin_empty, Filter.comap_bot]
    infer_instance

private lemma isCountablyGenerated_leftFilter (b : EReal) :
    (leftFilter b).IsCountablyGenerated := by
  induction b using EReal.rec with
  | bot =>
    have hempty : Set.Iio (⊥ : EReal) = ∅ := by ext z; simp
    simp only [leftFilter_def, hempty, nhdsWithin_empty, Filter.comap_bot]
    infer_instance
  | coe b₀ => rw [leftFilter_coe]; infer_instance
  | top => rw [leftFilter_top]; infer_instance

private lemma intervalIntegral_tendsto_openInterval_left {b : EReal} {c : ℝ} (hcb : (c : EReal) < b)
    {F : ℝ → ℂ} (hF : IntegrableOn F (openInterval c b) volume) :
    Tendsto (fun d ↦ ∫ t in c..d, F t) (leftFilter b) (𝓝 (∫ t in openInterval c b, F t)) := by
  have := isCountablyGenerated_leftFilter b
  have hcov := (aecover_Ioc_leftFilter b c).integral_tendsto_of_countably_generated hF
  have hev : ∀ᶠ d in leftFilter b,
      (∫ t in Set.Ioc c d, F t ∂volume.restrict (openInterval c b)) = ∫ t in c..d, F t := by
    filter_upwards [openInterval_mem_leftFilter hcb] with d hd
    have hcd : c ≤ d := (EReal.coe_lt_coe_iff.mp hd.1).le
    have hsub : Set.Ioc c d ⊆ openInterval c b := fun t ht ↦
      ⟨EReal.coe_lt_coe_iff.mpr ht.1, (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hd.2⟩
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left hsub,
      intervalIntegral.integral_of_le hcd]
  exact hcov.congr' hev

private lemma intervalIntegral_tendsto_openInterval_right {a : EReal} {c : ℝ} (hac : a < c)
    {F : ℝ → ℂ} (hF : IntegrableOn F (openInterval a c) volume) :
    Tendsto (fun d ↦ ∫ t in d..c, F t) (rightFilter a) (𝓝 (∫ t in openInterval a c, F t)) := by
  have := isCountablyGenerated_rightFilter a
  have hcov := (aecover_Ioo_rightFilter a c).integral_tendsto_of_countably_generated hF
  have hev : ∀ᶠ d in rightFilter a,
      (∫ t in Set.Ioo d c, F t ∂volume.restrict (openInterval a c)) = ∫ t in d..c, F t := by
    filter_upwards [openInterval_mem_rightFilter hac] with d hd
    have hdc : d ≤ c := (EReal.coe_lt_coe_iff.mp hd.2).le
    have hsub : Set.Ioo d c ⊆ openInterval a c := fun t ht ↦
      ⟨hd.1.trans (EReal.coe_lt_coe_iff.mpr ht.1), EReal.coe_lt_coe_iff.mpr ht.2⟩
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hdc]
  exact hcov.congr' hev

/-- Existence of the right-endpoint Wronskian limit `W(conj f, g)(b)` for `f, g ∈ dom(T_max)`. -/
theorem tendsto_slWronskian_conj_leftFilter (f g : (slMaxOp h).domain) :
    ∃ L : ℂ, Tendsto (slWronskian (fun t ↦ conj (slMaxRep0 h f t))
        (fun t ↦ conj (slMaxRep1 h f t)) (slMaxRep0 h g) (slMaxRep1 h g))
      (leftFilter b) (𝓝 L) := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  let F : ℝ → ℂ := fun t ↦ (r t : ℂ) *
    (conj ((slMaxOp h f : SLHilbert a b r) t) * (g : SLHilbert a b r) t -
      conj ((f : SLHilbert a b r) t) * (slMaxOp h g : SLHilbert a b r) t)
  have hsub_cb : openInterval c b ⊆ openInterval a b :=
    fun _ ⟨hx1, hx2⟩ ↦ ⟨hc.1.trans hx1, hx2⟩
  have hF_cb : IntegrableOn F (openInterval c b) volume :=
    (integrable_slMax_lagrange_integrand h f g).mono_set hsub_cb
  have hlim := intervalIntegral_tendsto_openInterval_left hc.2 hF_cb
  let Wc := slWronskian (fun t ↦ conj (slMaxRep0 h f t))
    (fun t ↦ conj (slMaxRep1 h f t)) (slMaxRep0 h g) (slMaxRep1 h g) c
  refine ⟨Wc + ∫ t in openInterval c b, F t, ?_⟩
  refine (tendsto_const_nhds.add hlim).congr' ?_
  filter_upwards [openInterval_mem_leftFilter hc.2] with d hd
  have hd_ab : d ∈ openInterval a b := hsub_cb hd
  rw [← slMaxOp_integral_Icc_sub h f g hc hd_ab]
  dsimp only [Wc]
  ring

/-- Existence of the left-endpoint Wronskian limit `W(conj f, g)(a)` for `f, g ∈ dom(T_max)`. -/
theorem tendsto_slWronskian_conj_rightFilter (f g : (slMaxOp h).domain) :
    ∃ L : ℂ, Tendsto (slWronskian (fun t ↦ conj (slMaxRep0 h f t))
        (fun t ↦ conj (slMaxRep1 h f t)) (slMaxRep0 h g) (slMaxRep1 h g))
      (rightFilter a) (𝓝 L) := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  let F : ℝ → ℂ := fun t ↦ (r t : ℂ) *
    (conj ((slMaxOp h f : SLHilbert a b r) t) * (g : SLHilbert a b r) t -
      conj ((f : SLHilbert a b r) t) * (slMaxOp h g : SLHilbert a b r) t)
  have hsub_ac : openInterval a c ⊆ openInterval a b :=
    fun _ ⟨hx1, hx2⟩ ↦ ⟨hx1, hx2.trans hc.2⟩
  have hF_ac : IntegrableOn F (openInterval a c) volume :=
    (integrable_slMax_lagrange_integrand h f g).mono_set hsub_ac
  have hlim := intervalIntegral_tendsto_openInterval_right hc.1 hF_ac
  let Wc := slWronskian (fun t ↦ conj (slMaxRep0 h f t))
    (fun t ↦ conj (slMaxRep1 h f t)) (slMaxRep0 h g) (slMaxRep1 h g) c
  refine ⟨Wc - ∫ t in openInterval a c, F t, ?_⟩
  refine (tendsto_const_nhds.sub hlim).congr' ?_
  filter_upwards [openInterval_mem_rightFilter hc.1] with d hd
  have hd_ab : d ∈ openInterval a b := hsub_ac hd
  rw [← slMaxOp_integral_Icc_sub h f g hd_ab hc]
  dsimp only [Wc]
  ring

/-- Left-endpoint Wronskian limit `W(conj f, g)(a)` for `f, g ∈ dom(T_max)`. -/
def wronskianConjLeft (f g : (slMaxOp h).domain) : ℂ :=
  limUnder (rightFilter a)
    (slWronskian (fun t ↦ conj (slMaxRep0 h f t)) (fun t ↦ conj (slMaxRep1 h f t))
      (slMaxRep0 h g) (slMaxRep1 h g))

/-- Right-endpoint Wronskian limit `W(conj f, g)(b)` for `f, g ∈ dom(T_max)`. -/
def wronskianConjRight (f g : (slMaxOp h).domain) : ℂ :=
  limUnder (leftFilter b)
    (slWronskian (fun t ↦ conj (slMaxRep0 h f t)) (fun t ↦ conj (slMaxRep1 h f t))
      (slMaxRep0 h g) (slMaxRep1 h g))

/-- Convergence of `W(conj f, g)(x)` to `wronskianConjLeft h f g` along `rightFilter a`. -/
theorem tendsto_wronskianConjLeft (f g : (slMaxOp h).domain) :
    Tendsto (slWronskian (fun t ↦ conj (slMaxRep0 h f t)) (fun t ↦ conj (slMaxRep1 h f t))
        (slMaxRep0 h g) (slMaxRep1 h g))
      (rightFilter a) (𝓝 (wronskianConjLeft h f g)) :=
  tendsto_nhds_limUnder (tendsto_slWronskian_conj_rightFilter h f g)

/-- Convergence of `W(conj f, g)(x)` to `wronskianConjRight h f g` along `leftFilter b`. -/
theorem tendsto_wronskianConjRight (f g : (slMaxOp h).domain) :
    Tendsto (slWronskian (fun t ↦ conj (slMaxRep0 h f t)) (fun t ↦ conj (slMaxRep1 h f t))
        (slMaxRep0 h g) (slMaxRep1 h g))
      (leftFilter b) (𝓝 (wronskianConjRight h f g)) :=
  tendsto_nhds_limUnder (tendsto_slWronskian_conj_leftFilter h f g)

private lemma mem_slMaxDomain_conj {f : SLHilbert a b r} (hf : f ∈ (slMaxOp h).domain) :
    conjLp f ∈ (slMaxOp h).domain := by
  let hf_dom : (slMaxOp h).domain := ⟨f, hf⟩
  have hsol := (isSLQuasiSol_slMaxRep h hf_dom).conj
  refine ⟨fun t ↦ conj (slMaxRep0 h hf_dom t), fun t ↦ conj (slMaxRep1 h hf_dom t),
    conjLp (slMaxOp h hf_dom), ?_, ?_⟩
  · refine hsol.congr_rhs h ?_
    filter_upwards [coeFn_conjLp (slMaxOp h hf_dom)] with t ht
    exact ht.symm
  · filter_upwards [slMaxRep0_ae_eq h hf_dom, coeFn_conjLp f] with t ht1 ht2
    rw [ht1, ht2]

/-- Conjugation involution on `(slMaxOp h).domain`. -/
def slMaxConj (f : (slMaxOp h).domain) : (slMaxOp h).domain :=
  ⟨conjLp (f : SLHilbert a b r), mem_slMaxDomain_conj h f.2⟩

/-- Pointwise complex conjugation of canonical representatives and `slMaxOp` under `slMaxConj`. -/
theorem slMaxRep_conj (f : (slMaxOp h).domain) :
    EqOn (slMaxRep0 h (slMaxConj h f)) (fun t ↦ conj (slMaxRep0 h f t)) (openInterval a b) ∧
      EqOn (slMaxRep1 h (slMaxConj h f)) (fun t ↦ conj (slMaxRep1 h f t)) (openInterval a b) ∧
      slMaxOp h (slMaxConj h f) = conjLp (slMaxOp h f) := by
  have hsol : IsSLQuasiSol a b p q r (fun t ↦ conj (slMaxRep0 h f t))
      (fun t ↦ conj (slMaxRep1 h f t)) (conjLp (slMaxOp h f)) := by
    refine (isSLQuasiSol_slMaxRep h f).conj.congr_rhs h ?_
    filter_upwards [coeFn_conjLp (slMaxOp h f)] with t ht
    exact ht.symm
  have hae : (fun t ↦ conj (slMaxRep0 h f t)) =ᵐ[slMeasure a b r]
      ((slMaxConj h f : (slMaxOp h).domain) : SLHilbert a b r) := by
    filter_upwards [slMaxRep0_ae_eq h f, coeFn_conjLp (f : SLHilbert a b r)] with t ht1 ht2
    simpa only [slMaxConj] using ht1.symm ▸ ht2.symm
  obtain ⟨h0, h1, hT⟩ := eqOn_slMaxRep_of_isSLQuasiSol h hsol hae
  exact ⟨fun x hx ↦ (h0 hx).symm, fun x hx ↦ (h1 hx).symm, hT.symm⟩

/-- Left-endpoint Wronskian limit `W(f, g)(a)` for `f, g ∈ dom(T_max)`. -/
def wronskianLeft (f g : (slMaxOp h).domain) : ℂ :=
  wronskianConjLeft h (slMaxConj h f) g

/-- Right-endpoint Wronskian limit `W(f, g)(b)` for `f, g ∈ dom(T_max)`. -/
def wronskianRight (f g : (slMaxOp h).domain) : ℂ :=
  wronskianConjRight h (slMaxConj h f) g

/-- Convergence of `W(f, g)(x)` to `wronskianLeft h f g` along `rightFilter a`. -/
theorem tendsto_wronskianLeft (f g : (slMaxOp h).domain) :
    Tendsto (slWronskian (slMaxRep0 h f) (slMaxRep1 h f) (slMaxRep0 h g) (slMaxRep1 h g))
      (rightFilter a) (𝓝 (wronskianLeft h f g)) := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  have hten := tendsto_wronskianConjLeft h (slMaxConj h f) g
  obtain ⟨h0, h1, _⟩ := slMaxRep_conj h f
  refine hten.congr' ?_
  filter_upwards [openInterval_mem_rightFilter hc.1] with x hx
  have hx_ab : x ∈ openInterval a b := ⟨hx.1, hx.2.trans hc.2⟩
  simp only [slWronskian_apply, h0 hx_ab, h1 hx_ab, Complex.conj_conj]

/-- Convergence of `W(f, g)(x)` to `wronskianRight h f g` along `leftFilter b`. -/
theorem tendsto_wronskianRight (f g : (slMaxOp h).domain) :
    Tendsto (slWronskian (slMaxRep0 h f) (slMaxRep1 h f) (slMaxRep0 h g) (slMaxRep1 h g))
      (leftFilter b) (𝓝 (wronskianRight h f g)) := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  have hten := tendsto_wronskianConjRight h (slMaxConj h f) g
  obtain ⟨h0, h1, _⟩ := slMaxRep_conj h f
  refine hten.congr' ?_
  filter_upwards [openInterval_mem_leftFilter hc.2] with x hx
  have hx_ab : x ∈ openInterval a b := ⟨hc.1.trans hx.1, hx.2⟩
  simp only [slWronskian_apply, h0 hx_ab, h1 hx_ab, Complex.conj_conj]

/-- Relation `W(conj f, g)(a) = W(slMaxConj f, g)(a)` at the left endpoint. -/
theorem wronskianConjLeft_eq (f g : (slMaxOp h).domain) :
    wronskianConjLeft h f g = wronskianLeft h (slMaxConj h f) g := by
  have := rightFilter_neBot h.lt
  refine tendsto_nhds_unique (tendsto_wronskianConjLeft h f g) ?_
  have hten := tendsto_wronskianLeft h (slMaxConj h f) g
  obtain ⟨h0, h1, _⟩ := slMaxRep_conj h f
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  refine hten.congr' ?_
  filter_upwards [openInterval_mem_rightFilter hc.1] with x hx
  have hx_ab : x ∈ openInterval a b := ⟨hx.1, hx.2.trans hc.2⟩
  simp only [slWronskian_apply, h0 hx_ab, h1 hx_ab]

/-- Relation `W(conj f, g)(b) = W(slMaxConj f, g)(b)` at the right endpoint. -/
theorem wronskianConjRight_eq (f g : (slMaxOp h).domain) :
    wronskianConjRight h f g = wronskianRight h (slMaxConj h f) g := by
  have := leftFilter_neBot h.lt
  refine tendsto_nhds_unique (tendsto_wronskianConjRight h f g) ?_
  have hten := tendsto_wronskianRight h (slMaxConj h f) g
  obtain ⟨h0, h1, _⟩ := slMaxRep_conj h f
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  refine hten.congr' ?_
  filter_upwards [openInterval_mem_leftFilter hc.2] with x hx
  have hx_ab : x ∈ openInterval a b := ⟨hc.1.trans hx.1, hx.2⟩
  simp only [slWronskian_apply, h0 hx_ab, h1 hx_ab]

/-- Global Green's formula on `dom(T_max)`: for all `f, g ∈ dom(T_max)`,
`⟪T_max f, g⟫_{L²} - ⟪f, T_max g⟫_{L²} = W(conj f, g)(b) - W(conj f, g)(a)`. -/
theorem slMaxOp_green_formula (f g : (slMaxOp h).domain) :
    ⟪slMaxOp h f, (g : SLHilbert a b r)⟫_ℂ - ⟪(f : SLHilbert a b r), slMaxOp h g⟫_ℂ =
      wronskianConjRight h f g - wronskianConjLeft h f g := by
  rw [inner_slMaxOp_eq_integral h f g]
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  let F : ℝ → ℂ := fun t ↦ (r t : ℂ) *
    (conj ((slMaxOp h f : SLHilbert a b r) t) * (g : SLHilbert a b r) t -
      conj ((f : SLHilbert a b r) t) * (slMaxOp h g : SLHilbert a b r) t)
  let W : ℝ → ℂ := slWronskian (fun t ↦ conj (slMaxRep0 h f t))
    (fun t ↦ conj (slMaxRep1 h f t)) (slMaxRep0 h g) (slMaxRep1 h g)
  have hF_int := integrable_slMax_lagrange_integrand h f g
  have hsub_ac : openInterval a c ⊆ openInterval a b :=
    fun _ ⟨hx1, hx2⟩ ↦ ⟨hx1, hx2.trans hc.2⟩
  have hsub_cb : openInterval c b ⊆ openInterval a b :=
    fun _ ⟨hx1, hx2⟩ ↦ ⟨hc.1.trans hx1, hx2⟩
  have hpart : openInterval a b = openInterval a c ∪ (openInterval c b ∪ {c}) := by
    ext x
    simp only [mem_openInterval_iff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases lt_trichotomy x c with hlt | rfl | hgt
      · exact Or.inl ⟨hx1, EReal.coe_lt_coe_iff.mpr hlt⟩
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨EReal.coe_lt_coe_iff.mpr hgt, hx2⟩)
    · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ | rfl)
      · exact ⟨hx1, hx2.trans hc.2⟩
      · exact ⟨hc.1.trans hx1, hx2⟩
      · exact hc
  have hdisj1 : Disjoint (openInterval a c) (openInterval c b ∪ {c}) := by
    rw [Set.disjoint_left]
    rintro x ⟨_, hxc⟩ (⟨hcx, _⟩ | rfl)
    · linarith [EReal.coe_lt_coe_iff.mp hxc, EReal.coe_lt_coe_iff.mp hcx]
    · exact absurd (EReal.coe_lt_coe_iff.mp hxc) (lt_irrefl x)
  have hdisj2 : Disjoint (openInterval c b) {c} :=
    Set.disjoint_singleton_right.mpr fun hc_mem ↦ lt_irrefl c (EReal.coe_lt_coe_iff.mp hc_mem.1)
  have hsplit : (∫ t in openInterval a b, F t) =
      (∫ t in openInterval a c, F t) + ∫ t in openInterval c b, F t := by
    have hFc : IntegrableOn F {c} volume := integrableOn_singleton (hx := by simp)
    rw [hpart, setIntegral_union hdisj1
      ((MeasurableSet.openInterval c b).union (MeasurableSet.singleton c))
      (hF_int.mono_set hsub_ac) ((hF_int.mono_set hsub_cb).union hFc)]
    congr 1
    rw [setIntegral_union hdisj2 (MeasurableSet.singleton c) (hF_int.mono_set hsub_cb) hFc,
      integral_singleton]
    simp [measureReal_def, F]
  have hR_eq : wronskianConjRight h f g = W c + ∫ t in openInterval c b, F t := by
    have := leftFilter_neBot h.lt
    have h1 := tendsto_wronskianConjRight h f g
    have h2 := intervalIntegral_tendsto_openInterval_left hc.2 (hF_int.mono_set hsub_cb)
    have h3 : Tendsto W (leftFilter b) (𝓝 (W c + ∫ t in openInterval c b, F t)) := by
      refine (tendsto_const_nhds.add h2).congr' ?_
      filter_upwards [openInterval_mem_leftFilter hc.2] with d hd
      rw [← slMaxOp_integral_Icc_sub h f g hc (hsub_cb hd)]
      ring
    exact tendsto_nhds_unique h1 h3
  have hL_eq : wronskianConjLeft h f g = W c - ∫ t in openInterval a c, F t := by
    have := rightFilter_neBot h.lt
    have h1 := tendsto_wronskianConjLeft h f g
    have h2 := intervalIntegral_tendsto_openInterval_right hc.1 (hF_int.mono_set hsub_ac)
    have h3 : Tendsto W (rightFilter a) (𝓝 (W c - ∫ t in openInterval a c, F t)) := by
      refine (tendsto_const_nhds.sub h2).congr' ?_
      filter_upwards [openInterval_mem_rightFilter hc.1] with d hd
      rw [← slMaxOp_integral_Icc_sub h f g (hsub_ac hd) hc]
      ring
    exact tendsto_nhds_unique h1 h3
  rw [hsplit, hR_eq, hL_eq]
  ring

/-- Bilinear Green's formula expressing `W(f, g)(b) - W(f, g)(a)` via `slMaxConj`. -/
theorem wronskianRight_sub_wronskianLeft (f g : (slMaxOp h).domain) :
    ⟪slMaxOp h (slMaxConj h f), (g : SLHilbert a b r)⟫_ℂ -
        ⟪(slMaxConj h f : SLHilbert a b r), slMaxOp h g⟫_ℂ =
      wronskianRight h f g - wronskianLeft h f g := by
  simpa only [wronskianLeft, wronskianRight] using slMaxOp_green_formula h (slMaxConj h f) g

end GreenFormula

/-! ### 3. Preminimal Operator `dotT_min`, Minimal Operator `T_min`, and Adjoint Identity -/

section PreminimalMinimal

variable {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)

/-- Compactly supported maximal-domain submodule: `g ∈ dom(dotT_min)` iff `g ∈ dom(T_max)` and
its continuous representative `g₀` vanishes outside some compact `[c, d] ⊆ openInterval a b`. -/
@[expose] def slPreminDomain : Submodule ℂ (SLHilbert a b r) where
  carrier := {g | ∃ hg : g ∈ (slMaxOp h).domain,
    ∃ c d : ℝ, c ∈ openInterval a b ∧ d ∈ openInterval a b ∧ c ≤ d ∧
      ∀ x ∈ openInterval a b, x ∉ Set.Icc c d → slMaxRep0 h ⟨g, hg⟩ x = 0}
  zero_mem' := by
    obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
    refine ⟨(slMaxOp h).domain.zero_mem, c, c, hc, hc, le_rfl, fun x hx _ ↦ ?_⟩
    have h0 := slMaxRep0_ae_eq h (0 : (slMaxOp h).domain)
    have heq := (isSLQuasiSol_slMaxRep h (0 : (slMaxOp h).domain)).1.eqOn_of_ae_eq h
      (IsQuasiDiffPair.zero a b p) (h0.trans (Lp.coeFn_zero ℂ 2 (slMeasure a b r)))
    exact heq.1 hx
  add_mem' := by
    rintro f g ⟨hf, c₁, d₁, hc₁, hd₁, hle₁, hsupp₁⟩ ⟨hg, c₂, d₂, hc₂, hd₂, hle₂, hsupp₂⟩
    have hc : min c₁ c₂ ∈ openInterval a b := by
      rcases min_cases c₁ c₂ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
    have hd : max d₁ d₂ ∈ openInterval a b := by
      rcases max_cases d₁ d₂ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
    refine ⟨(slMaxOp h).domain.add_mem hf hg, min c₁ c₂, max d₁ d₂, hc, hd,
      (min_le_left _ _).trans (hle₁.trans (le_max_left _ _)), fun x hx hxnot ↦ ?_⟩
    have hnot1 : x ∉ Set.Icc c₁ d₁ := fun hx1 ↦
      hxnot ⟨(min_le_left _ _).trans hx1.1, hx1.2.trans (le_max_left _ _)⟩
    have hnot2 : x ∉ Set.Icc c₂ d₂ := fun hx2 ↦
      hxnot ⟨(min_le_right _ _).trans hx2.1, hx2.2.trans (le_max_right _ _)⟩
    change slMaxRep0 h (⟨f, hf⟩ + ⟨g, hg⟩) x = 0
    rw [(slMaxRep_add h ⟨f, hf⟩ ⟨g, hg⟩).1 hx]
    dsimp only
    rw [hsupp₁ x hx hnot1, hsupp₂ x hx hnot2, add_zero]
  smul_mem' := by
    rintro c₀ g ⟨hg, c, d, hc, hd, hle, hsupp⟩
    refine ⟨(slMaxOp h).domain.smul_mem c₀ hg, c, d, hc, hd, hle, fun x hx hxnot ↦ ?_⟩
    change slMaxRep0 h (c₀ • ⟨g, hg⟩) x = 0
    rw [(slMaxRep_smul h c₀ ⟨g, hg⟩).1 hx]
    dsimp only
    rw [hsupp x hx hxnot, mul_zero]

/-- Submodule inclusion `dom(dotT_min) ≤ dom(T_max)`. -/
theorem slPreminDomain_le_slMaxDomain : slPreminDomain h ≤ (slMaxOp h).domain :=
  fun _ ⟨hg, _⟩ ↦ hg

/-- The preminimal Sturm–Liouville operator `dotT_min = T_max|_{dom(dotT_min)}`. -/
@[expose] def slPreminOp : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r where
  domain := slPreminDomain h
  toFun := (slMaxOp h).toFun.comp (Submodule.inclusion (slPreminDomain_le_slMaxDomain h))

/-- Action of `slPreminOp h` agrees with `slMaxOp h` on `(slPreminOp h).domain`. -/
theorem slPreminOp_apply_eq (g : (slPreminOp h).domain) :
    slPreminOp h g = slMaxOp h ⟨(g : SLHilbert a b r), slPreminDomain_le_slMaxDomain h g.2⟩ := rfl

/-- Operator restriction inequality `dotT_min ≤ T_max`. -/
theorem slPreminOp_le_slMaxOp : slPreminOp h ≤ slMaxOp h :=
  ⟨slPreminDomain_le_slMaxDomain h, fun _ _ hxy ↦ congrArg (slMaxOp h) (Subtype.ext hxy)⟩

/-- Equivalence between membership in `dom(dotT_min)` and the compact-support formulation on
`openInterval a b`: `g ∈ dom(dotT_min)` if and only if `g` admits a Carathéodory quasi-derivative
representative `g₀` whose relative support closure in `ℝ` is a compact subset of
`openInterval a b`. -/
theorem mem_slPreminOp_domain_iff_isCompact_closure (g : SLHilbert a b r) :
    g ∈ (slPreminOp h).domain ↔
      ∃ (g₀ g₁ : ℝ → ℂ) (Tg : SLHilbert a b r),
        IsSLQuasiSol a b p q r g₀ g₁ Tg ∧
        g₀ =ᵐ[slMeasure a b r] g ∧
        IsCompact (closure {x ∈ openInterval a b | g₀ x ≠ 0}) ∧
        closure {x ∈ openInterval a b | g₀ x ≠ 0} ⊆ openInterval a b := by
  constructor
  · intro hg_pre
    let ⟨hg, c, d, hc, hd, _, hsupp⟩ := hg_pre
    let g_max : (slMaxOp h).domain := ⟨g, hg⟩
    have hsub_Icc : closure {x ∈ openInterval a b | slMaxRep0 h g_max x ≠ 0} ⊆ Set.Icc c d := by
      refine closure_minimal ?_ isClosed_Icc
      intro x hx
      by_contra hnot
      exact hx.2 (hsupp x hx.1 hnot)
    exact ⟨slMaxRep0 h g_max, slMaxRep1 h g_max, slMaxOp h g_max,
      isSLQuasiSol_slMaxRep h g_max, slMaxRep0_ae_eq h g_max,
      IsCompact.of_isClosed_subset isCompact_Icc isClosed_closure hsub_Icc,
      hsub_Icc.trans (Icc_subset_openInterval hc hd)⟩
  · rintro ⟨g₀, g₁, Tg, hsol, hae, hK_comp, hK_sub⟩
    have hg : g ∈ (slMaxOp h).domain := ⟨g₀, g₁, Tg, hsol, hae⟩
    obtain ⟨h0, _, _⟩ := eqOn_slMaxRep_of_isSLQuasiSol (g := ⟨g, hg⟩) h hsol hae
    let K : Set ℝ := closure {x ∈ openInterval a b | g₀ x ≠ 0}
    rcases K.eq_empty_or_nonempty with hKe | hKne
    · obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
      refine ⟨hg, c, c, hc, hc, le_rfl, fun x hx _ ↦ ?_⟩
      have hg0 : g₀ x = 0 := by
        by_contra hne
        have hxK : x ∈ K := subset_closure ⟨hx, hne⟩
        rw [hKe] at hxK
        exact hxK
      exact (h0 hx).symm.trans hg0
    · let c : ℝ := sInf K
      let d : ℝ := sSup K
      have hc : c ∈ openInterval a b := hK_sub (hK_comp.sInf_mem hKne)
      have hd : d ∈ openInterval a b := hK_sub (hK_comp.sSup_mem hKne)
      obtain ⟨x₀, hx₀⟩ := hKne
      have hcd : c ≤ d := (csInf_le hK_comp.bddBelow hx₀).trans (le_csSup hK_comp.bddAbove hx₀)
      refine ⟨hg, c, d, hc, hd, hcd, fun x hx hnot ↦ ?_⟩
      have hg0 : g₀ x = 0 := by
        by_contra hne
        have hxK : x ∈ K := subset_closure ⟨hx, hne⟩
        exact hnot ⟨csInf_le hK_comp.bddBelow hxK, le_csSup hK_comp.bddAbove hxK⟩
      exact (h0 hx).symm.trans hg0

/-- The minimal Sturm–Liouville operator `T_min = closure(dotT_min)`. -/
@[expose] def slMinOp : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r :=
  (slPreminOp h).closure

/-- Definitional unfolding of `slMinOp`. -/
theorem slMinOp_def : slMinOp h = (slPreminOp h).closure := rfl

/-- Operator inclusion `dotT_min ≤ T_min`. -/
theorem slPreminOp_le_slMinOp : slPreminOp h ≤ slMinOp h :=
  (slPreminOp h).le_closure

private lemma slMaxRep_eq_zero_on_of_outside_Icc {g : (slMaxOp h).domain} {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b)
    (hsupp : ∀ x ∈ openInterval a b, x ∉ Set.Icc c d → slMaxRep0 h g x = 0) :
    (∀ x ∈ openInterval a c, slMaxRep0 h g x = 0 ∧ slMaxRep1 h g x = 0) ∧
      (∀ x ∈ openInterval d b, slMaxRep0 h g x = 0 ∧ slMaxRep1 h g x = 0) := by
  have hsol := isSLQuasiSol_slMaxRep h g
  constructor
  · have hae : (slMaxRep0 h g) =ᵐ[slMeasure a c r] fun _ ↦ (0 : ℂ) := by
      have hsub : openInterval a c ⊆ openInterval a b :=
        fun _ ⟨ht1, ht2⟩ ↦ ⟨ht1, ht2.trans hc.2⟩
      rw [ae_slMeasure_eq (h.mono hc.1 le_rfl hc.2.le)]
      filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a c)] with t ht
      exact hsupp t (hsub ht) fun hmem ↦ by
        linarith [hmem.1, EReal.coe_lt_coe_iff.mp ht.2]
    have h01 := (hsol.1.mono le_rfl hc.2.le).eqOn_of_ae_eq
      (h.mono hc.1 le_rfl hc.2.le) (IsQuasiDiffPair.zero a c p) hae
    exact fun x hx ↦ ⟨h01.1 hx, h01.2 hx⟩
  · have hae : (slMaxRep0 h g) =ᵐ[slMeasure d b r] fun _ ↦ (0 : ℂ) := by
      have hsub : openInterval d b ⊆ openInterval a b :=
        fun _ ⟨ht1, ht2⟩ ↦ ⟨hd.1.trans ht1, ht2⟩
      rw [ae_slMeasure_eq (h.mono hd.2 hd.1.le le_rfl)]
      filter_upwards [ae_restrict_mem (MeasurableSet.openInterval d b)] with t ht
      exact hsupp t (hsub ht) fun hmem ↦ by
        linarith [hmem.2, EReal.coe_lt_coe_iff.mp ht.1]
    have h01 := (hsol.1.mono hd.1.le le_rfl).eqOn_of_ae_eq
      (h.mono hd.2 hd.1.le le_rfl) (IsQuasiDiffPair.zero d b p) hae
    exact fun x hx ↦ ⟨h01.1 hx, h01.2 hx⟩

/-- Both endpoint Wronskian limits vanish whenever `g ∈ dom(dotT_min)`. -/
theorem wronskianConj_eq_zero_of_mem_slPreminDomain {f g : (slMaxOp h).domain}
    (hg : (g : SLHilbert a b r) ∈ (slPreminOp h).domain) :
    wronskianConjLeft h f g = 0 ∧ wronskianConjRight h f g = 0 := by
  let ⟨_, c, d, hc, hd, _, hsupp⟩ := hg
  obtain ⟨hL_zero, hR_zero⟩ := slMaxRep_eq_zero_on_of_outside_Icc h hc hd hsupp
  have := rightFilter_neBot h.lt
  have := leftFilter_neBot h.lt
  constructor
  · refine tendsto_nhds_unique (tendsto_wronskianConjLeft h f g) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [openInterval_mem_rightFilter hc.1] with t ht
    obtain ⟨ht0, ht1⟩ := hL_zero t ht
    simp [slWronskian_apply, ht0, ht1]
  · refine tendsto_nhds_unique (tendsto_wronskianConjRight h f g) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [openInterval_mem_leftFilter hd.2] with t ht
    obtain ⟨ht0, ht1⟩ := hR_zero t ht
    simp [slWronskian_apply, ht0, ht1]

/-- `slPreminOp h` and `slMaxOp h` are formal adjoints (`⟪dotT_min g, f⟫ = ⟪g, T_max f⟫`). -/
theorem slPreminOp_isFormalAdjoint_slMaxOp :
    (slPreminOp h).IsFormalAdjoint (slMaxOp h) := by
  intro g f
  let g_max : (slMaxOp h).domain := ⟨(g : SLHilbert a b r), slPreminDomain_le_slMaxDomain h g.2⟩
  obtain ⟨hL, hR⟩ := wronskianConj_eq_zero_of_mem_slPreminDomain h (f := f) (g := g_max) g.2
  have hgreen := slMaxOp_green_formula h f g_max
  rw [hL, hR, sub_self] at hgreen
  have h_eq : ⟪slMaxOp h f, (g_max : SLHilbert a b r)⟫_ℂ =
      ⟪(f : SLHilbert a b r), slMaxOp h g_max⟫_ℂ := sub_eq_zero.mp hgreen
  have hconj := congrArg conj h_eq
  rw [inner_conj_symm, inner_conj_symm] at hconj
  exact hconj.symm

/-- `slPreminOp h` is symmetric (`(slPreminOp h).IsFormalAdjoint (slPreminOp h)`). -/
theorem slPreminOp_isFormalAdjoint :
    (slPreminOp h).IsFormalAdjoint (slPreminOp h) :=
  (slPreminOp_isFormalAdjoint_slMaxOp h).mono le_rfl (slPreminOp_le_slMaxOp h)

/-! #### Compact-support Carathéodory test functions and `L²` indicator helpers -/

private lemma locallyIntegrableOn_indicator_Icc {c d : ℝ}
    {f : ℝ → ℂ} (hf : IntegrableOn (fun t ↦ (r t : ℂ) * f t) (Set.Icc c d) volume) :
    LocallyIntegrableOn (fun t ↦ (r t : ℂ) * (if t ∈ Set.Icc c d then f t else 0))
      (openInterval a b) volume := by
  intro _ _
  refine ⟨Set.univ, Filter.univ_mem, ?_⟩
  have heq : (fun t ↦ (r t : ℂ) * (if t ∈ Set.Icc c d then f t else 0)) =
      (Set.Icc c d).indicator (fun t ↦ (r t : ℂ) * f t) := by
    ext t; by_cases ht : t ∈ Set.Icc c d <;> simp [ht]
  rw [IntegrableOn, Measure.restrict_univ, heq]
  exact hf.integrable_indicator measurableSet_Icc

/-- Square-integrability with respect to `slMeasure a b r` of a function continuous on a compact
subinterval `[c, d] ⊆ openInterval a b` and extended by zero outside `[c, d]`. -/
theorem memLp_indicator_Icc_of_continuousOn (h : Hypothesis2_1 a b p q r) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) {w : ℝ → ℂ}
    (hw : ContinuousOn w (Set.Icc c d)) :
    MemLp ((Set.Icc c d).indicator w) 2 (slMeasure a b r) := by
  have hsub_ab : Set.Icc c d ⊆ openInterval a b := Icc_subset_openInterval hc hd
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hm_vol : AEStronglyMeasurable ((Set.Icc c d).indicator w)
      (volume.restrict (openInterval a b)) := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Icc,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hsub_ab]
    exact hw.aestronglyMeasurable measurableSet_Icc
  have hm_sl : AEStronglyMeasurable ((Set.Icc c d).indicator w) (slMeasure a b r) := by
    rw [slMeasure_def]
    exact hm_vol.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hm_sl]
  have hri := h.integrableOn_r_Icc hc hd
  have hsq_dom : Integrable ((Set.Icc c d).indicator (fun t ↦ r t * (max M 0) ^ 2))
      (volume.restrict (openInterval a b)) := by
    rw [integrable_indicator_iff measurableSet_Icc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_left hsub_ab]
    exact hri.mul_const _
  have hsq_vol : Integrable (fun t ↦ r t * ‖(Set.Icc c d).indicator w t‖ ^ 2)
      (volume.restrict (openInterval a b)) := by
    refine hsq_dom.mono' (h.aestronglyMeasurable_r.mul (hm_vol.norm.pow 2)) ?_
    filter_upwards [h.ae_r_pos] with t hrt
    by_cases htm : t ∈ Set.Icc c d
    · simp only [htm, Set.indicator_of_mem, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hrt.le, abs_sq]
      have hle := (hM t htm).trans (le_max_left M 0)
      exact mul_le_mul_of_nonneg_left
        (sq_le_sq' (by linarith [norm_nonneg (w t), le_max_right M 0]) hle) hrt.le
    · simp [htm]
  have hrm : AEMeasurable (fun x ↦ ENNReal.ofReal (r x)) (volume.restrict (openInterval a b)) :=
    h.aestronglyMeasurable_r.aemeasurable.ennreal_ofReal
  have hlt_top : ∀ᵐ x ∂volume.restrict (openInterval a b), ENNReal.ofReal (r x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [slMeasure_def, integrable_withDensity_iff_integrable_smul₀' hrm hlt_top]
  refine hsq_vol.congr ?_
  filter_upwards [h.ae_r_pos] with t hrt
  simp [ENNReal.toReal_ofReal hrt.le, smul_eq_mul]

private lemma intervalIntegral_fst' {F : ℝ → ℂ × ℂ} {c d : ℝ}
    (hF : IntervalIntegrable F volume c d) :
    (∫ s in c..d, F s).1 = ∫ s in c..d, (F s).1 := by
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, Prod.smul_fst]
  congr 1
  exact ((ContinuousLinearMap.fst ℝ ℂ ℂ).integral_comp_comm (intervalIntegrable_iff.mp hF)).symm

private lemma intervalIntegral_snd' {F : ℝ → ℂ × ℂ} {c d : ℝ}
    (hF : IntervalIntegrable F volume c d) :
    (∫ s in c..d, F s).2 = ∫ s in c..d, (F s).2 := by
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, Prod.smul_snd]
  congr 1
  exact ((ContinuousLinearMap.snd ℝ ℂ ℂ).integral_comp_comm (intervalIntegrable_iff.mp hF)).symm

private lemma slInhomSol_indicator_vanish_of_orth {c d : ℝ} (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) (hcd : c ≤ d) {f : ℝ → ℂ}
    (hf_int : IntegrableOn (fun t ↦ (r t : ℂ) * f t) (Set.Icc c d) volume)
    (h_orth : ∀ v₀ v₁ : ℝ → ℂ, IsSLQuasiSol a b p q r v₀ v₁ (fun _ ↦ 0) →
      (∫ t in c..d, (r t : ℂ) * v₀ t * f t) = 0) :
    let fext : ℝ → ℂ := fun t ↦ if t ∈ Set.Icc c d then f t else 0
    slInhomSol h fext c 0 0 c = 0 ∧
      slInhomQuasiDeriv h fext c 0 0 c = 0 ∧
      slInhomSol h fext c 0 0 d = 0 ∧
      slInhomQuasiDeriv h fext c 0 0 d = 0 ∧
      ∀ t ∈ openInterval a b, t ∉ Set.Icc c d → slInhomSol h fext c 0 0 t = 0 := by
  intro fext
  have hfext_loc : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * fext t) (openInterval a b) volume :=
    locallyIntegrableOn_indicator_Icc hf_int
  let g₀ := slInhomSol h fext c 0 0
  let g₁ := slInhomQuasiDeriv h fext c 0 0
  have hg_sol : IsSLQuasiSol a b p q r g₀ g₁ fext := isSLQuasiSol_slInhomSol h hfext_loc hc 0 0
  have hg_c0 : g₀ c = 0 := slInhomSol_initial h hfext_loc hc 0 0
  have hg_c1 : g₁ c = 0 := slInhomQuasiDeriv_initial h hfext_loc hc 0 0
  have hg_d_eq : g₀ d = 0 ∧ g₁ d = 0 := by
    let u₁ := slHomSol h 0 c 1 0
    let u₁' := slHomQuasiDeriv h 0 c 1 0
    let u₂ := slHomSol h 0 c 0 1
    let u₂' := slHomQuasiDeriv h 0 c 0 1
    have hu₁ := isSLQuasiSol_slHomSol h 0 hc 1 0
    have hu₂ := isSLQuasiSol_slHomSol h 0 hc 0 1
    have hu₁0 : IsSLQuasiSol a b p q r u₁ u₁' (fun _ ↦ 0) :=
      hu₁.congr_rhs h (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hu₂0 : IsSLQuasiSol a b p q r u₂ u₂' (fun _ ↦ 0) :=
      hu₂.congr_rhs h (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    have hvop := variation_of_parameters h hu₁ hu₂
      (fun t ht ↦ wronskian_slHomSol_basis h 0 hc ht) hfext_loc
      (hg_sol.congr_rhs h (Eventually.of_forall fun _ ↦ by dsimp only; ring)) hc hd
    have hw1 : slWronskian u₁ u₁' g₀ g₁ c = 0 := by simp [slWronskian_apply, hg_c0, hg_c1]
    have hw2 : slWronskian u₂ u₂' g₀ g₁ c = 0 := by simp [slWronskian_apply, hg_c0, hg_c1]
    have hint1 : (∫ t in c..d, (r t : ℂ) * u₁ t * fext t) = 0 := by
      have hcongr : Set.EqOn (fun t ↦ (r t : ℂ) * u₁ t * fext t)
          (fun t ↦ (r t : ℂ) * u₁ t * f t) (Set.uIcc c d) := fun t ht ↦ by
        rw [uIcc_of_le hcd] at ht
        dsimp only [fext]; split_ifs with h_mem
        · rfl
        · exact absurd ht h_mem
      rw [intervalIntegral.integral_congr hcongr]
      exact h_orth u₁ u₁' hu₁0
    have hint2 : (∫ t in c..d, (r t : ℂ) * u₂ t * fext t) = 0 := by
      have hcongr : Set.EqOn (fun t ↦ (r t : ℂ) * u₂ t * fext t)
          (fun t ↦ (r t : ℂ) * u₂ t * f t) (Set.uIcc c d) := fun t ht ↦ by
        rw [uIcc_of_le hcd] at ht
        dsimp only [fext]; split_ifs with h_mem
        · rfl
        · exact absurd ht h_mem
      rw [intervalIntegral.integral_congr hcongr]
      exact h_orth u₂ u₂' hu₂0
    have hgi_cd : IntegrableOn (fun t ↦ (r t : ℂ) * fext t) (Set.uIcc c d) volume :=
      hfext_loc.integrableOn_compact_subset (uIcc_of_le hcd ▸ Icc_subset_openInterval hc hd)
        isCompact_uIcc
    have hi_w : ∀ {w : ℝ → ℂ}, ContinuousOn w (openInterval a b) →
        IntervalIntegrable (fun t ↦ (r t : ℂ) * w t * fext t) volume c d := fun {w} hw ↦ by
      rw [intervalIntegrable_iff]
      obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn
        (hw.mono (uIcc_of_le hcd ▸ Icc_subset_openInterval hc hd))
      refine ((hgi_cd.mono_set uIoc_subset_uIcc).norm.mul_const (max M 0)).mono'
        ((((hw.mono (uIoc_subset_uIcc.trans (uIcc_of_le hcd ▸
          Icc_subset_openInterval hc hd))).aestronglyMeasurable measurableSet_uIoc).mul
          (hgi_cd.mono_set uIoc_subset_uIcc).aestronglyMeasurable).congr
          (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)) ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      have hw_le := (hM t (uIoc_subset_uIcc ht)).trans (le_max_left M 0)
      calc ‖(r t : ℂ) * w t * fext t‖ = ‖(r t : ℂ) * fext t‖ * ‖w t‖ := by
            rw [norm_mul, norm_mul, norm_mul]; ring
        _ ≤ ‖(r t : ℂ) * fext t‖ * max M 0 :=
            mul_le_mul_of_nonneg_left hw_le (norm_nonneg _)
    have hi1 := hi_w hu₁.1.1
    have hi2 := hi_w hu₂.1.1
    have h0_eq : (∫ t in c..d, (r t : ℂ) * (u₁ d * u₂ t - u₂ d * u₁ t) * fext t) = 0 := by
      have hc1 : (fun t ↦ (r t : ℂ) * (u₁ d * u₂ t - u₂ d * u₁ t) * fext t) =
          fun t ↦ u₁ d * ((r t : ℂ) * u₂ t * fext t) -
            u₂ d * ((r t : ℂ) * u₁ t * fext t) := funext fun _ ↦ by ring
      rw [hc1, intervalIntegral.integral_sub (hi2.const_mul _) (hi1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hint1, hint2, mul_zero, mul_zero, sub_self]
    have h1_eq : (∫ t in c..d, (r t : ℂ) * (u₁' d * u₂ t - u₂' d * u₁ t) * fext t) = 0 := by
      have hc1 : (fun t ↦ (r t : ℂ) * (u₁' d * u₂ t - u₂' d * u₁ t) * fext t) =
          fun t ↦ u₁' d * ((r t : ℂ) * u₂ t * fext t) -
            u₂' d * ((r t : ℂ) * u₁ t * fext t) := funext fun _ ↦ by ring
      rw [hc1, intervalIntegral.integral_sub (hi2.const_mul _) (hi1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hint1, hint2, mul_zero, mul_zero, sub_self]
    constructor
    · rw [hvop.1, hw1, hw2, h0_eq]; ring
    · rw [hvop.2, hw1, hw2, h1_eq]; ring
  have hsl0_zero : ∀ u, slVecField p q r 0 (fun _ ↦ 0) u ((0 : ℂ), (0 : ℂ)) = 0 := fun u ↦ by
    apply Prod.ext
    · change ((p u)⁻¹ : ℂ) * 0 = 0; ring
    · change ((q u : ℂ) - 0 * (r u : ℂ)) * 0 - (r u : ℂ) * 0 = 0; ring
  have hsl0_snd : ∀ u (y : ℂ × ℂ),
      (slVecField p q r 0 (fun _ ↦ 0) u y).2 = (q u : ℂ) * y.1 := fun u y ↦ by
    change ((q u : ℂ) - 0 * (r u : ℂ)) * y.1 - (r u : ℂ) * 0 = (q u : ℂ) * y.1; ring
  have hg_left : ∀ t ∈ openInterval a c, g₀ t = 0 := by
    intro t ht
    have ht_ab : t ∈ openInterval a b := ⟨ht.1, ht.2.trans hc.2⟩
    have htc : t ≤ c := (EReal.coe_lt_coe_iff.mp ht.2).le
    have hf0 : ODE.IsCaratheodoryLipschitzOn (slVecField p q r 0 (fun _ ↦ 0)) t c
        (slLipBound p q r 0) :=
      isCaratheodoryLipschitzOn_slVecField_of_mem h 0
        (by simpa only [mul_zero] using locallyIntegrableOn_const (0 : ℂ)) ht_ab hc htc
    have hzero_back := hf0.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := ((0 : ℂ), (0 : ℂ)))
      (continuousOn_const : ContinuousOn (fun _ ↦ ((0 : ℂ), (0 : ℂ))) (Set.Icc t c))
      (fun _ _ ↦ by simp [hsl0_zero]) ⟨le_rfl, htc⟩
    have hcomp_int := hf0.integrableOn_comp
      ((hg_sol.1.1.prodMk hg_sol.1.2.1).mono (Icc_subset_openInterval ht_ab hc))
    have hg_back := hf0.eqOn_backwardSol_of_eq_sub_intervalIntegral (p_b := ((0 : ℂ), (0 : ℂ)))
      ((hg_sol.1.1.prodMk hg_sol.1.2.1).mono (Icc_subset_openInterval ht_ab hc))
      (fun s hs ↦ by
        have hs_ab := Icc_subset_openInterval ht_ab hc hs
        have h1 := (hg_sol.1.2.2 s c hs_ab hc hs.2).2
        have h2 := (hg_sol.2.2 s c hs_ab hc hs.2).2
        have hzero_fext : (∫ u in s..c, ((q u : ℂ) * g₀ u - (r u : ℂ) * fext u)) =
            ∫ u in s..c, ((q u : ℂ) * g₀ u) := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton c)] with u hne hu
          rw [uIoc_of_le hs.2] at hu
          have hlt : u < c := lt_of_le_of_ne hu.2 hne
          dsimp only [fext]
          split_ifs with hm
          · linarith [hm.1, hlt]
          · simp
        rw [hzero_fext] at h2
        have hfi := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
          (hcomp_int.mono_set (Icc_subset_Icc hs.1 le_rfl))
        apply Prod.ext
        · change g₀ s = 0 - _
          rw [intervalIntegral_fst' hfi]
          have h1' : g₀ c - g₀ s = ∫ u in s..c, ((p u)⁻¹ : ℂ) * g₁ u := h1
          rw [hg_c0, zero_sub] at h1'
          have hcongr : (∫ u in s..c, (slVecField p q r 0 (fun _ ↦ 0) u (g₀ u, g₁ u)).1) =
              ∫ u in s..c, ((p u)⁻¹ : ℂ) * g₁ u := rfl
          rw [hcongr, ← h1']
          ring
        · change g₁ s = 0 - _
          rw [intervalIntegral_snd' hfi]
          have h2' : g₁ c - g₁ s = ∫ u in s..c, (q u : ℂ) * g₀ u := h2
          rw [hg_c1, zero_sub] at h2'
          have hcongr : (∫ u in s..c, (slVecField p q r 0 (fun _ ↦ 0) u (g₀ u, g₁ u)).2) =
              ∫ u in s..c, (q u : ℂ) * g₀ u :=
            intervalIntegral.integral_congr fun u _ ↦ hsl0_snd u _
          rw [hcongr, ← h2']
          ring)
      ⟨le_rfl, htc⟩
    exact congrArg Prod.fst (hg_back.trans hzero_back.symm)
  have hg_right : ∀ t ∈ openInterval d b, g₀ t = 0 := by
    intro t ht
    have ht_ab : t ∈ openInterval a b := ⟨hd.1.trans ht.1, ht.2⟩
    have hdt : d ≤ t := (EReal.coe_lt_coe_iff.mp ht.1).le
    have hf0 : ODE.IsCaratheodoryLipschitzOn (slVecField p q r 0 (fun _ ↦ 0)) d t
        (slLipBound p q r 0) :=
      isCaratheodoryLipschitzOn_slVecField_of_mem h 0
        (by simpa only [mul_zero] using locallyIntegrableOn_const (0 : ℂ)) hd ht_ab hdt
    have hzero_fwd := hf0.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := ((0 : ℂ), (0 : ℂ)))
      (continuousOn_const : ContinuousOn (fun _ ↦ ((0 : ℂ), (0 : ℂ))) (Set.Icc d t))
      (fun _ _ ↦ by simp [hsl0_zero]) ⟨hdt, le_rfl⟩
    have hcomp_int := hf0.integrableOn_comp
      ((hg_sol.1.1.prodMk hg_sol.1.2.1).mono (Icc_subset_openInterval hd ht_ab))
    have hg_fwd := hf0.eqOn_forwardSol_of_eq_add_intervalIntegral (x₀ := ((0 : ℂ), (0 : ℂ)))
      ((hg_sol.1.1.prodMk hg_sol.1.2.1).mono (Icc_subset_openInterval hd ht_ab))
      (fun s hs ↦ by
        have hs_ab := Icc_subset_openInterval hd ht_ab hs
        have h1 := (hg_sol.1.2.2 d s hd hs_ab hs.1).2
        have h2 := (hg_sol.2.2 d s hd hs_ab hs.1).2
        have hzero_fext : (∫ u in d..s, ((q u : ℂ) * g₀ u - (r u : ℂ) * fext u)) =
            ∫ u in d..s, ((q u : ℂ) * g₀ u) := by
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
          rw [uIoc_of_le hs.1] at hu
          dsimp only [fext]
          split_ifs with hm
          · linarith [hm.2, hu.1]
          · simp
        rw [hzero_fext] at h2
        have hfi := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          (hcomp_int.mono_set (Icc_subset_Icc le_rfl hs.2))
        apply Prod.ext
        · change g₀ s = 0 + _
          rw [hg_d_eq.1, sub_zero] at h1
          rw [zero_add, intervalIntegral_fst' hfi]
          exact h1
        · change g₁ s = 0 + _
          rw [hg_d_eq.2, sub_zero] at h2
          rw [zero_add, intervalIntegral_snd' hfi]
          exact h2.trans (intervalIntegral.integral_congr fun u _ ↦ (hsl0_snd u _).symm))
      ⟨hdt, le_rfl⟩
    exact congrArg Prod.fst (hg_fwd.trans hzero_fwd.symm)
  refine ⟨hg_c0, hg_c1, hg_d_eq.1, hg_d_eq.2, fun t ht hnot ↦ ?_⟩
  rcases not_and_or.mp hnot with hlt | hgt
  · exact hg_left t ⟨ht.1, EReal.coe_lt_coe_iff.mpr (lt_of_not_ge hlt)⟩
  · exact hg_right t ⟨EReal.coe_lt_coe_iff.mpr (lt_of_not_ge hgt), ht.2⟩

/-- Construction of a preminimal-domain test function supported in `[c, d] ⊆ openInterval a b`:
whenever `f` is `r`-orthogonally paired on `[c, d]` against `ker(τ)`, the inhomogeneous solution
of `τ g = 1_{[c,d]} f` with `g(c) = g^{[1]}(c) = 0` also vanishes at `d` and outside `[c, d]`,
hence defines an element of `dom(dotT_min)`. -/
theorem local_slInhomSol_compact_support {c d : ℝ} (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) (hcd : c ≤ d) {f : ℝ → ℂ}
    (hf_int : IntegrableOn (fun t ↦ (r t : ℂ) * f t) (Set.Icc c d) volume)
    (hf_l2 : MemLp (fun t ↦ if t ∈ Set.Icc c d then f t else 0) 2 (slMeasure a b r))
    (h_orth : ∀ v₀ v₁ : ℝ → ℂ, IsSLQuasiSol a b p q r v₀ v₁ (fun _ ↦ 0) →
      (∫ t in c..d, (r t : ℂ) * v₀ t * f t) = 0) :
    ∃ g : (slPreminOp h).domain,
      (∀ t ∈ openInterval a b, t ∉ Set.Icc c d → slMaxRep0 h ⟨(g : SLHilbert a b r),
        slPreminDomain_le_slMaxDomain h g.2⟩ t = 0) ∧
      (slMaxRep0 h ⟨(g : SLHilbert a b r), slPreminDomain_le_slMaxDomain h g.2⟩ c = 0) ∧
      (slMaxRep1 h ⟨(g : SLHilbert a b r), slPreminDomain_le_slMaxDomain h g.2⟩ c = 0) ∧
      (slMaxRep0 h ⟨(g : SLHilbert a b r), slPreminDomain_le_slMaxDomain h g.2⟩ d = 0) ∧
      (slMaxRep1 h ⟨(g : SLHilbert a b r), slPreminDomain_le_slMaxDomain h g.2⟩ d = 0) ∧
      (∀ t ∈ openInterval a b,
        slMaxRep0 h ⟨(g : SLHilbert a b r), slPreminDomain_le_slMaxDomain h g.2⟩ t =
          slInhomSol h (fun s ↦ if s ∈ Set.Icc c d then f s else 0) c 0 0 t) ∧
      ((slPreminOp h g : SLHilbert a b r) =ᵐ[slMeasure a b r]
        fun t ↦ if t ∈ Set.Icc c d then f t else 0) := by
  let fext : ℝ → ℂ := fun t ↦ if t ∈ Set.Icc c d then f t else 0
  have hfext_loc : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * fext t) (openInterval a b) volume :=
    locallyIntegrableOn_indicator_Icc hf_int
  let g₀ := slInhomSol h fext c 0 0
  let g₁ := slInhomQuasiDeriv h fext c 0 0
  have hg_sol : IsSLQuasiSol a b p q r g₀ g₁ fext := isSLQuasiSol_slInhomSol h hfext_loc hc 0 0
  obtain ⟨hg_c0, hg_c1, hg_d0, hg_d1, hg₀_out⟩ :=
    slInhomSol_indicator_vanish_of_orth h hc hd hcd hf_int h_orth
  have hg₀_mem : MemLp g₀ 2 (slMeasure a b r) := by
    have hmem_ind := memLp_indicator_Icc_of_continuousOn h hc hd
      (hg_sol.1.1.mono (Icc_subset_openInterval hc hd))
    refine hmem_ind.ae_eq ?_
    rw [ae_slMeasure_eq h]
    filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a b)] with t ht
    by_cases htm : t ∈ Set.Icc c d
    · simp [htm]
    · simp only [htm, not_false_eq_true, Set.indicator_of_notMem]
      exact (hg₀_out t ht htm).symm
  let g_lp : SLHilbert a b r := hg₀_mem.toLp g₀
  let Tf_lp : SLHilbert a b r := hf_l2.toLp fext
  have hg_sol_lp : IsSLQuasiSol a b p q r g₀ g₁ Tf_lp :=
    hg_sol.congr_rhs h hf_l2.coeFn_toLp.symm
  have hg_ae : g₀ =ᵐ[slMeasure a b r] g_lp := hg₀_mem.coeFn_toLp.symm
  have hg_max_mem : g_lp ∈ (slMaxOp h).domain := ⟨g₀, g₁, Tf_lp, hg_sol_lp, hg_ae⟩
  let g_max : (slMaxOp h).domain := ⟨g_lp, hg_max_mem⟩
  obtain ⟨hrep0, hrep1, hTf_eq⟩ :=
    eqOn_slMaxRep_of_isSLQuasiSol (g := g_max) h hg_sol_lp hg_ae
  have hrep_out : ∀ t ∈ openInterval a b, t ∉ Set.Icc c d → slMaxRep0 h g_max t = 0 :=
    fun t ht hnot ↦ (hrep0 ht).symm.trans (hg₀_out t ht hnot)
  have hg_pre_mem : g_lp ∈ (slPreminOp h).domain :=
    ⟨hg_max_mem, c, d, hc, hd, hcd, hrep_out⟩
  refine ⟨⟨g_lp, hg_pre_mem⟩, hrep_out, (hrep0 hc).symm.trans hg_c0,
    (hrep1 hc).symm.trans hg_c1, (hrep0 hd).symm.trans hg_d0,
    (hrep1 hd).symm.trans hg_d1, fun t ht ↦ (hrep0 ht).symm, ?_⟩
  change (slMaxOp h g_max : SLHilbert a b r) =ᵐ[slMeasure a b r] fext
  rw [← hTf_eq]
  exact hf_l2.coeFn_toLp

/-- Integrability of `r(t) f(t)` on `[c, d] ⊆ openInterval a b` for `f ∈ L²((a, b); r dx)`. -/
theorem integrableOn_r_mul_of_memLp_Icc (h : Hypothesis2_1 a b p q r) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (slMeasure a b r)) :
    IntegrableOn (fun t ↦ (r t : ℂ) * f t) (Set.Icc c d) volume :=
  (locallyIntegrableOn_r_mul_of_memLp h hf).integrableOn_compact_subset
    (Icc_subset_openInterval hc hd) isCompact_Icc

/-- Restriction of a square-integrable function in `L²((a, b); r dx)` to `[c, d]` remains in
`L²((a, b); r dx)`. -/
theorem memLp_indicator_Icc_of_memLp {c d : ℝ} {f : ℝ → ℂ}
    (hf : MemLp f 2 (slMeasure a b r)) :
    MemLp (fun t ↦ if t ∈ Set.Icc c d then f t else 0) 2 (slMeasure a b r) := by
  have heq : (fun t ↦ if t ∈ Set.Icc c d then f t else 0) = (Set.Icc c d).indicator f := by
    ext t; by_cases ht : t ∈ Set.Icc c d <;> simp [ht]
  rw [heq]
  exact MemLp.indicator measurableSet_Icc.nullMeasurableSet hf

/-- Inner-product evaluation in `SLHilbert a b r` against an `L²` function supported in `[c, d]`. -/
theorem inner_slHilbert_eq_integral_Icc (h : Hypothesis2_1 a b p q r) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c ≤ d) (y : SLHilbert a b r)
    {w : ℝ → ℂ} (hw_mem : MemLp ((Set.Icc c d).indicator w) 2 (slMeasure a b r)) :
    ⟪y, hw_mem.toLp ((Set.Icc c d).indicator w)⟫_ℂ =
      ∫ t in c..d, (r t : ℂ) * conj ((y : ℝ → ℂ) t) * w t := by
  have h1 := L2.inner_def (𝕜 := ℂ) y (hw_mem.toLp ((Set.Icc c d).indicator w))
  have hae_w : (hw_mem.toLp ((Set.Icc c d).indicator w) : ℝ → ℂ) =ᵐ[slMeasure a b r]
      (Set.Icc c d).indicator w := hw_mem.coeFn_toLp
  have hrm : AEMeasurable (fun x ↦ ENNReal.ofReal (r x)) (volume.restrict (openInterval a b)) :=
    h.aestronglyMeasurable_r.aemeasurable.ennreal_ofReal
  have hlt_top : ∀ᵐ x ∂volume.restrict (openInterval a b), ENNReal.ofReal (r x) < ⊤ :=
    Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  refine h1.trans ((integral_withDensity_eq_integral_toReal_smul₀ hrm hlt_top _).trans ?_)
  have hcongr1 : (fun t ↦ (ENNReal.ofReal (r t)).toReal •
      inner ℂ ((y : ℝ → ℂ) t) ((hw_mem.toLp ((Set.Icc c d).indicator w) : ℝ → ℂ) t)) =ᵐ[
      volume.restrict (openInterval a b)]
      (Set.Icc c d).indicator (fun t ↦ (r t : ℂ) * conj ((y : ℝ → ℂ) t) * w t) := by
    filter_upwards [(ae_slMeasure_eq h) ▸ hae_w, h.ae_r_pos] with t hwt hrt
    rw [ENNReal.toReal_ofReal hrt.le, Complex.real_smul, hwt, RCLike.inner_apply]
    by_cases htm : t ∈ Set.Icc c d
    · simp only [htm, Set.indicator_of_mem]; ring
    · simp [htm]
  rw [integral_congr_ae hcongr1, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_openInterval hc hd)]
  have hzero_c : (∫ t in {c}, (r t : ℂ) * conj ((y : ℝ → ℂ) t) * w t) = 0 := by
    rw [integral_singleton]; simp [measureReal_def]
  have hIcc_eq : Set.Icc c d = Set.Ioc c d ∪ {c} := by
    ext t
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ht1, ht2⟩
      rcases lt_or_eq_of_le ht1 with hlt | rfl
      · exact Or.inl ⟨hlt, ht2⟩
      · exact Or.inr rfl
    · rintro (⟨ht1, ht2⟩ | rfl)
      · exact ⟨ht1.le, ht2⟩
      · exact ⟨le_rfl, hcd⟩
  have hdisj : Disjoint (Set.Ioc c d) {c} :=
    Set.disjoint_singleton_right.mpr fun hc_mem ↦ lt_irrefl c hc_mem.1
  have hint_prod : IntegrableOn (fun t ↦ (r t : ℂ) * conj ((y : ℝ → ℂ) t) * w t)
      (Set.Icc c d) volume := by
    have hprod_sl : Integrable (fun t ↦ inner ℂ ((y : ℝ → ℂ) t)
        ((hw_mem.toLp ((Set.Icc c d).indicator w) : ℝ → ℂ) t)) (slMeasure a b r) :=
      L2.integrable_inner y _
    have hprod_smul := (integrable_withDensity_iff_integrable_smul₀' hrm hlt_top).mp hprod_sl
    have h1 : Integrable ((Set.Icc c d).indicator
        (fun t ↦ (r t : ℂ) * conj ((y : ℝ → ℂ) t) * w t))
        (volume.restrict (openInterval a b)) := hprod_smul.congr hcongr1
    rw [integrable_indicator_iff measurableSet_Icc, IntegrableOn,
      Measure.restrict_restrict measurableSet_Icc,
      inter_eq_self_of_subset_left (Icc_subset_openInterval hc hd)] at h1
    exact h1
  rw [hIcc_eq, setIntegral_union hdisj (MeasurableSet.singleton c)
    (hint_prod.mono_set Ioc_subset_Icc_self) (integrableOn_singleton (hx := by simp)),
    hzero_c, add_zero, ← intervalIntegral.integral_of_le hcd]

end PreminimalMinimal

end Papers.arxiv_2110_15913
