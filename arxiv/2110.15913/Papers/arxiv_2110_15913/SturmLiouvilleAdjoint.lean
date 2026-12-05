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

public import Papers.arxiv_2110_15913.SturmLiouvilleOp

import TauCeti.Analysis.InnerProductSpace.LinearPMap.SelfAdjoint

/-!
# Density of `dom(dotT_min)`, Adjoint Identity `(dotT_min)† = T_max`, and Essential Self-Adjointness

This module establishes the density of `dom(dotT_min)` in `L²((a, b); r dx)`, closedness of
`T_max`, closability of `dotT_min`, the adjoint identities `(dotT_min)† = T_max`,
`(T_min)† = T_max`, and `(T_max)† = T_min`, and the essential self-adjointness criterion for
singular three-coefficient Sturm–Liouville operators under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.15913».dense_slPreminOp_domain`,
  `Papers.«arxiv-2110.15913».adjoint_slPreminOp`,
  `Papers.«arxiv-2110.15913».isClosed_slMaxOp`,
  `Papers.«arxiv-2110.15913».isClosable_slPreminOp`: density of `dom(dotT_min)`,
  `(dotT_min)† = T_max`, closedness of `T_max`, and closability of `dotT_min`.
* `Papers.«arxiv-2110.15913».adjoint_slMinOp`,
  `Papers.«arxiv-2110.15913».dense_slMinOp_domain`,
  `Papers.«arxiv-2110.15913».slMinOp_isFormalAdjoint`,
  `Papers.«arxiv-2110.15913».slMinOp_le_slMaxOp`,
  `Papers.«arxiv-2110.15913».adjoint_slMaxOp`: minimal-maximal operator duality `(T_min)† = T_max`
  and `(T_max)† = T_min`.
* `Papers.«arxiv-2110.15913».isEssentiallySelfAdjoint_slPreminOp_iff`,
  `Papers.«arxiv-2110.15913».slMinOp_eq_slMaxOp_of_isEssentiallySelfAdjoint`: essential
  self-adjointness criterion and `T_min = T_max`.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Section 2 (lines 522–530,
  `(528)`–`(529)`): `dense_slPreminOp_domain`, `adjoint_slPreminOp`, `adjoint_slMinOp`,
  `adjoint_slMaxOp`, `isEssentiallySelfAdjoint_slPreminOp_iff`,
  `slMinOp_eq_slMaxOp_of_isEssentiallySelfAdjoint`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

section AdjointAndEssentialSelfAdjointness

variable {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)

private lemma inner_toLp_indicator_Icc_eq (h : Hypothesis2_1 a b p q r) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c ≤ d) {w : ℝ → ℂ}
    (hw_mem : MemLp ((Set.Icc c d).indicator w) 2 (slMeasure a b r)) (y : SLHilbert a b r) :
    ⟪hw_mem.toLp ((Set.Icc c d).indicator w), y⟫_ℂ =
      ∫ t in c..d, (r t : ℂ) * conj (w t) * (y : ℝ → ℂ) t := by
  have h1 : ⟪hw_mem.toLp ((Set.Icc c d).indicator w), y⟫_ℂ =
      conj ⟪y, hw_mem.toLp ((Set.Icc c d).indicator w)⟫_ℂ :=
    (inner_conj_symm _ _).symm
  rw [h1, inner_slHilbert_eq_integral_Icc h hc hd hcd y hw_mem,
    intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

private lemma intervalIntegrable_r_mul_cont_mul_of_integrableOn {c d : ℝ} (hcd : c ≤ d)
    {w f : ℝ → ℂ} (hw : ContinuousOn w (Set.Icc c d))
    (hf : IntegrableOn (fun t ↦ (r t : ℂ) * f t) (Set.Icc c d) volume) :
    IntervalIntegrable (fun t ↦ (r t : ℂ) * w t * f t) volume c d := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hcd]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  refine (hf.norm.mul_const (max M 0)).mono'
    (((hw.aestronglyMeasurable measurableSet_Icc).mul hf.aestronglyMeasurable).congr
      (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  calc ‖(r t : ℂ) * w t * f t‖ = ‖(r t : ℂ) * f t‖ * ‖w t‖ := by
        rw [norm_mul, norm_mul, norm_mul]; ring
    _ ≤ ‖(r t : ℂ) * f t‖ * max M 0 :=
        mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg _)

private lemma eqOn_Ioo_of_ae_eq {c d : ℝ} {f₁ f₂ : ℝ → ℂ}
    (hf₁ : ContinuousOn f₁ (Set.Ioo c d)) (hf₂ : ContinuousOn f₂ (Set.Ioo c d))
    (hae : f₁ =ᵐ[volume.restrict (Set.Ioo c d)] f₂) :
    Set.EqOn f₁ f₂ (Set.Ioo c d) := by
  intro x hx
  by_contra hne
  let U : Set ℝ := {y ∈ Set.Ioo c d | f₁ y ≠ f₂ y}
  have hset : U = Set.Ioo c d ∩ (fun y ↦ f₁ y - f₂ y) ⁻¹' {(0 : ℂ)}ᶜ := by
    ext y; simp [U, sub_eq_zero]
  have hopen : IsOpen U := by
    rw [hset]
    exact (hf₁.sub hf₂).isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
  have hpos : volume U ≠ 0 := hopen.measure_ne_zero volume ⟨x, hx, hne⟩
  have hzero : volume U = 0 := by
    have hsub : U ⊆ Set.Ioo c d := fun _ hy ↦ hy.1
    have h1 : (volume.restrict (Set.Ioo c d)) U = 0 :=
      measure_mono_null (fun _ (hy : _ ∈ U) ↦ hy.2) (ae_iff.mp hae)
    rwa [Measure.restrict_apply' measurableSet_Ioo, inter_eq_self_of_subset_left hsub] at h1
  exact hpos hzero

private lemma openInterval_eq_iUnion_rat_Ioo (a b : EReal) :
    openInterval a b =
      ⋃ p : {p : ℚ × ℚ | (p.1 : ℝ) ∈ openInterval a b ∧ (p.2 : ℝ) ∈ openInterval a b ∧
        (p.1 : ℝ) < (p.2 : ℝ)}, Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) := by
  ext x
  constructor
  · intro hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_openInterval a b) x hx
    obtain ⟨q₁, hq₁l, hq₁r⟩ := exists_rat_btwn (show x - ε / 2 < x by linarith)
    obtain ⟨q₂, hq₂l, hq₂r⟩ := exists_rat_btwn (show x < x + ε / 2 by linarith)
    have hq₁_mem : (q₁ : ℝ) ∈ openInterval a b := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    have hq₂_mem : (q₂ : ℝ) ∈ openInterval a b := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
    exact mem_iUnion.mpr ⟨⟨(q₁, q₂), hq₁_mem, hq₂_mem, hq₁r.trans hq₂l⟩, hq₁r, hq₂l⟩
  · intro hx
    rw [mem_iUnion] at hx
    rcases hx with ⟨⟨⟨q₁, q₂⟩, hq₁, hq₂, _⟩, hx⟩
    exact Icc_subset_openInterval hq₁ hq₂ (Ioo_subset_Icc_self hx)

private lemma eqOn_slSolSpace_of_ae_orthogonal {c d : ℝ} (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) (hcd : c < d) {W₀ : ℝ → ℂ}
    (hW_cont : ContinuousOn W₀ (openInterval a b))
    (hW_orth : ∀ f : ℝ → ℂ, IntegrableOn (fun t ↦ (r t : ℂ) * f t) (Set.Icc c d) volume →
      MemLp (fun t ↦ if t ∈ Set.Icc c d then f t else 0) 2 (slMeasure a b r) →
      (∀ v₀ v₁ : ℝ → ℂ, IsSLQuasiSol a b p q r v₀ v₁ (fun _ ↦ 0) →
        (∫ t in c..d, (r t : ℂ) * v₀ t * f t) = 0) →
      (∫ t in c..d, (r t : ℂ) * W₀ t * f t) = 0) :
    ∃ α₀ α₁ : ℂ, Set.EqOn W₀ (slHomSol h 0 c α₀ α₁) (Set.Icc c d) := by
  let u₁ := slHomSol h 0 c 1 0
  let u₂ := slHomSol h 0 c 0 1
  have hu₁ := isSLQuasiSol_slHomSol h 0 hc 1 0
  have hu₂ := isSLQuasiSol_slHomSol h 0 hc 0 1
  have hW_mem : MemLp ((Set.Icc c d).indicator (fun t ↦ conj (W₀ t))) 2 (slMeasure a b r) :=
    memLp_indicator_Icc_of_continuousOn h hc hd (Complex.continuous_conj.comp_continuousOn
      (hW_cont.mono (Icc_subset_openInterval hc hd)))
  have hcu₁_mem : MemLp ((Set.Icc c d).indicator (fun t ↦ conj (u₁ t))) 2 (slMeasure a b r) :=
    memLp_indicator_Icc_of_continuousOn h hc hd (Complex.continuous_conj.comp_continuousOn
      (hu₁.1.1.mono (Icc_subset_openInterval hc hd)))
  have hcu₂_mem : MemLp ((Set.Icc c d).indicator (fun t ↦ conj (u₂ t))) 2 (slMeasure a b r) :=
    memLp_indicator_Icc_of_continuousOn h hc hd (Complex.continuous_conj.comp_continuousOn
      (hu₂.1.1.mono (Icc_subset_openInterval hc hd)))
  let W_lp : SLHilbert a b r := hW_mem.toLp ((Set.Icc c d).indicator (fun t ↦ conj (W₀ t)))
  let e₁_lp : SLHilbert a b r := hcu₁_mem.toLp ((Set.Icc c d).indicator (fun t ↦ conj (u₁ t)))
  let e₂_lp : SLHilbert a b r := hcu₂_mem.toLp ((Set.Icc c d).indicator (fun t ↦ conj (u₂ t)))
  let S : Submodule ℂ (SLHilbert a b r) :=
    Submodule.span ℂ ({e₁_lp, e₂_lp} : Set (SLHilbert a b r))
  have : FiniteDimensional ℂ S := Module.Finite.span_of_finite ℂ (by simp)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let proj : SLHilbert a b r := S.starProjection W_lp
  have hproj_mem : proj ∈ S := by
    dsimp only [proj]
    rw [Submodule.starProjection_apply]
    exact Subtype.coe_prop _
  let rem : SLHilbert a b r := W_lp - proj
  have hrem_orth : rem ∈ Sᗮ := S.sub_starProjection_mem_orthogonal W_lp
  have hrem_l2 : MemLp (fun t ↦ if t ∈ Set.Icc c d then (rem : ℝ → ℂ) t else 0) 2
      (slMeasure a b r) :=
    memLp_indicator_Icc_of_memLp (Lp.memLp rem)
  have hrem_int : IntegrableOn (fun t ↦ (r t : ℂ) * (rem : ℝ → ℂ) t) (Set.Icc c d) volume :=
    integrableOn_r_mul_of_memLp_Icc h hc hd (Lp.memLp rem)
  have h_orth_rem : ∀ v₀ v₁ : ℝ → ℂ, IsSLQuasiSol a b p q r v₀ v₁ (fun _ ↦ 0) →
      (∫ t in c..d, (r t : ℂ) * v₀ t * (rem : ℝ → ℂ) t) = 0 := by
    intro v₀ v₁ hv
    have hv0 : IsSLQuasiSol a b p q r v₀ v₁ (fun t ↦ 0 * v₀ t) :=
      hv.congr_rhs h (Eventually.of_forall fun _ ↦ (zero_mul _).symm)
    obtain ⟨h0_v, _⟩ := eqOn_slHomSol_of_isSLQuasiSol h 0 hc hv0 rfl rfl
    have hv_lin : EqOn v₀ (fun t ↦ v₀ c * u₁ t + v₁ c * u₂ t) (openInterval a b) := fun t ht ↦ by
      have hlin := (slHomSol_linear h 0 (v₀ c) (v₁ c) hc 1 0 0 1).1 ht
      simp only [mul_one, mul_zero, add_zero, zero_add] at hlin
      exact (h0_v ht).trans hlin.symm
    have hrem_e1 : (∫ t in c..d, (r t : ℂ) * u₁ t * (rem : ℝ → ℂ) t) = 0 := by
      have h0 := (Submodule.mem_orthogonal S rem).mp hrem_orth e₁_lp
        (Submodule.subset_span (by simp))
      have hi := inner_toLp_indicator_Icc_eq h hc hd hcd.le hcu₁_mem rem
      simp only [Complex.conj_conj] at hi
      exact hi.symm.trans h0
    have hrem_e2 : (∫ t in c..d, (r t : ℂ) * u₂ t * (rem : ℝ → ℂ) t) = 0 := by
      have h0 := (Submodule.mem_orthogonal S rem).mp hrem_orth e₂_lp
        (Submodule.subset_span (by simp))
      have hi := inner_toLp_indicator_Icc_eq h hc hd hcd.le hcu₂_mem rem
      simp only [Complex.conj_conj] at hi
      exact hi.symm.trans h0
    have hi_u1 := intervalIntegrable_r_mul_cont_mul_of_integrableOn hcd.le
      (hu₁.1.1.mono (Icc_subset_openInterval hc hd)) hrem_int
    have hi_u2 := intervalIntegrable_r_mul_cont_mul_of_integrableOn hcd.le
      (hu₂.1.1.mono (Icc_subset_openInterval hc hd)) hrem_int
    have hcongr : Set.EqOn (fun t ↦ (r t : ℂ) * v₀ t * (rem : ℝ → ℂ) t)
        (fun t ↦ v₀ c * ((r t : ℂ) * u₁ t * (rem : ℝ → ℂ) t) +
          v₁ c * ((r t : ℂ) * u₂ t * (rem : ℝ → ℂ) t)) (Set.uIcc c d) := fun t ht ↦ by
      dsimp only
      rw [uIcc_of_le hcd.le] at ht
      rw [hv_lin (Icc_subset_openInterval hc hd ht)]
      ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add (hi_u1.const_mul _) (hi_u2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hrem_e1, hrem_e2, mul_zero, mul_zero, add_zero]
  have hW_rem : (∫ t in c..d, (r t : ℂ) * W₀ t * (rem : ℝ → ℂ) t) = 0 :=
    hW_orth (rem : ℝ → ℂ) hrem_int hrem_l2 h_orth_rem
  have hnorm_rem : ⟪rem, rem⟫_ℂ = 0 := by
    have hproj_orth : ⟪proj, rem⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal S rem).mp hrem_orth proj hproj_mem
    have hW_inner : ⟪W_lp, rem⟫_ℂ = ∫ t in c..d, (r t : ℂ) * W₀ t * (rem : ℝ → ℂ) t := by
      simpa only [Complex.conj_conj] using inner_toLp_indicator_Icc_eq h hc hd hcd.le hW_mem rem
    calc ⟪rem, rem⟫_ℂ = ⟪W_lp - proj, rem⟫_ℂ := rfl
      _ = ⟪W_lp, rem⟫_ℂ - ⟪proj, rem⟫_ℂ := inner_sub_left _ _ _
      _ = 0 := by rw [hW_inner, hW_rem, hproj_orth, sub_zero]
  have hrem_zero : rem = 0 := inner_self_eq_zero.mp hnorm_rem
  have hW_in_S : W_lp ∈ S := by
    have heq : W_lp = proj := sub_eq_zero.mp hrem_zero
    rw [heq]; exact hproj_mem
  rw [Submodule.mem_span_pair] at hW_in_S
  obtain ⟨k₁, k₂, hk⟩ := hW_in_S
  refine ⟨conj k₁, conj k₂, ?_⟩
  have hae_eq : (Set.Icc c d).indicator (fun t ↦ conj (W₀ t)) =ᵐ[volume.restrict (openInterval a b)]
      fun t ↦ k₁ * (Set.Icc c d).indicator (fun s ↦ conj (u₁ s)) t +
        k₂ * (Set.Icc c d).indicator (fun s ↦ conj (u₂ s)) t := by
    rw [← ae_slMeasure_eq h]
    filter_upwards [hW_mem.coeFn_toLp, hcu₁_mem.coeFn_toLp, hcu₂_mem.coeFn_toLp,
      Lp.coeFn_add (k₁ • e₁_lp) (k₂ • e₂_lp), Lp.coeFn_smul k₁ e₁_lp,
      Lp.coeFn_smul k₂ e₂_lp] with t ht1 ht2 ht3 ht4 ht5 ht6
    have hW_val := congrArg (fun x : SLHilbert a b r ↦ (x : ℝ → ℂ) t) hk
    rw [← hW_val, ht4, Pi.add_apply, ht5, ht6, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, ht2, ht3] at ht1
    exact ht1.symm
  have hsub_oo : Set.Ioo c d ⊆ openInterval a b :=
    Ioo_subset_Icc_self.trans (Icc_subset_openInterval hc hd)
  have hae_oo : W₀ =ᵐ[volume.restrict (Set.Ioo c d)]
      fun t ↦ conj k₁ * u₁ t + conj k₂ * u₂ t := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_oo hae_eq,
      ae_restrict_mem measurableSet_Ioo] with t ht htoo
    have htm : t ∈ Set.Icc c d := Ioo_subset_Icc_self htoo
    simp only [htm, Set.indicator_of_mem] at ht
    simpa only [Complex.conj_conj, map_add, map_mul] using congrArg conj ht
  have hae_Ioo : Set.EqOn W₀ (fun t ↦ conj k₁ * u₁ t + conj k₂ * u₂ t) (Set.Ioo c d) :=
    eqOn_Ioo_of_ae_eq (hW_cont.mono hsub_oo)
      ((continuousOn_const.mul (hu₁.1.1.mono hsub_oo)).add
        (continuousOn_const.mul (hu₂.1.1.mono hsub_oo))) hae_oo
  have hsub_cc : Set.Icc c d ⊆ openInterval a b := Icc_subset_openInterval hc hd
  have hlin : Set.EqOn (fun t ↦ conj k₁ * u₁ t + conj k₂ * u₂ t)
      (slHomSol h 0 c (conj k₁) (conj k₂)) (Set.Icc c d) := fun t ht ↦ by
    have h1 := (slHomSol_linear h 0 (conj k₁) (conj k₂) hc 1 0 0 1).1 (hsub_cc ht)
    simpa only [u₁, u₂, mul_one, mul_zero, add_zero, zero_add] using h1
  have h_clos : Set.EqOn W₀ (fun t ↦ conj k₁ * u₁ t + conj k₂ * u₂ t) (Set.Icc c d) :=
    hae_Ioo.of_subset_closure (hW_cont.mono hsub_cc)
      ((continuousOn_const.mul (hu₁.1.1.mono hsub_cc)).add
        (continuousOn_const.mul (hu₂.1.1.mono hsub_cc)))
      Ioo_subset_Icc_self (closure_Ioo hcd.ne ▸ Subset.rfl)
  exact fun t ht ↦ (h_clos ht).trans (hlin ht)

/-- Density of `dom(dotT_min)` in `L²((a, b); r dx)`. -/
theorem dense_slPreminOp_domain : Dense ((slPreminOp h).domain : Set (SLHilbert a b r)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  have hy_orth : ∀ g : (slPreminOp h).domain, ⟪y, (g : SLHilbert a b r)⟫_ℂ = 0 := fun g ↦ by
    rw [← inner_conj_symm, (Submodule.mem_orthogonal _ y).mp hy (g : SLHilbert a b r) g.2,
      map_zero]
  obtain ⟨x₀, hx₀⟩ := nonempty_openInterval h.lt
  have hy_loc : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * (y : ℝ → ℂ) t)
      (openInterval a b) volume :=
    locallyIntegrableOn_r_mul_of_memLp h (Lp.memLp y)
  let Y₀ := slInhomSol h (y : ℝ → ℂ) x₀ 0 0
  let Y₁ := slInhomQuasiDeriv h (y : ℝ → ℂ) x₀ 0 0
  have hY_sol : IsSLQuasiSol a b p q r Y₀ Y₁ (y : ℝ → ℂ) :=
    isSLQuasiSol_slInhomSol h hy_loc hx₀ 0 0
  have hcY_Icc : ∀ c d : ℝ, c ∈ openInterval a b → d ∈ openInterval a b → c < d →
      ∃ α₀ α₁ : ℂ, Set.EqOn (fun t ↦ conj (Y₀ t)) (slHomSol h 0 c α₀ α₁) (Set.Icc c d) := by
    intro c d hc hd hcd
    refine eqOn_slSolSpace_of_ae_orthogonal h hc hd hcd
      (Complex.continuous_conj.comp_continuousOn hY_sol.1.1) fun f hf_int hf_l2 h_orth ↦ ?_
    obtain ⟨g, hg_out, hgc0, hgc1, hgd0, hgd1, _, hT_ae⟩ :=
      local_slInhomSol_compact_support h hc hd hcd.le hf_int hf_l2 h_orth
    let g_max : (slMaxOp h).domain :=
      ⟨(g : SLHilbert a b r), slPreminDomain_le_slMaxDomain h g.2⟩
    change ∀ t ∈ openInterval a b, t ∉ Set.Icc c d → slMaxRep0 h g_max t = 0 at hg_out
    change slMaxRep0 h g_max c = 0 at hgc0
    change slMaxRep1 h g_max c = 0 at hgc1
    change slMaxRep0 h g_max d = 0 at hgd0
    change slMaxRep1 h g_max d = 0 at hgd1
    rw [slPreminOp_apply_eq] at hT_ae
    change (slMaxOp h g_max : SLHilbert a b r) =ᵐ[slMeasure a b r] _ at hT_ae
    have hlag := slWronskian_conj_sub_eq_integral h hY_sol (isSLQuasiSol_slMaxRep h g_max) hc hd
    have hWc : slWronskian (fun t ↦ conj (Y₀ t)) (fun t ↦ conj (Y₁ t))
        (slMaxRep0 h g_max) (slMaxRep1 h g_max) c = 0 := by
      simp [slWronskian_apply, hgc0, hgc1]
    have hWd : slWronskian (fun t ↦ conj (Y₀ t)) (fun t ↦ conj (Y₁ t))
        (slMaxRep0 h g_max) (slMaxRep1 h g_max) d = 0 := by
      simp [slWronskian_apply, hgd0, hgd1]
    rw [hWc, hWd, sub_zero] at hlag
    have hg_mem_ind : MemLp ((Set.Icc c d).indicator (slMaxRep0 h g_max)) 2 (slMeasure a b r) :=
      memLp_indicator_Icc_of_continuousOn h hc hd
        ((isSLQuasiSol_slMaxRep h g_max).1.1.mono (Icc_subset_openInterval hc hd))
    have hg_ind_eq : (g : SLHilbert a b r) =
        hg_mem_ind.toLp ((Set.Icc c d).indicator (slMaxRep0 h g_max)) := by
      rw [Lp.ext_iff]
      filter_upwards [slMaxRep0_ae_eq h g_max, hg_mem_ind.coeFn_toLp,
        (ae_slMeasure_eq h) ▸ ae_restrict_mem (MeasurableSet.openInterval a b)] with t ht1 ht2 ht_ab
      change (g_max : SLHilbert a b r) t = _
      rw [ht2, ← ht1]
      by_cases htm : t ∈ Set.Icc c d
      · simp [htm]
      · simp [htm, hg_out t ht_ab htm]
    have h_yg : (∫ t in c..d, (r t : ℂ) * conj ((y : ℝ → ℂ) t) * slMaxRep0 h g_max t) = 0 := by
      have hi := inner_slHilbert_eq_integral_Icc h hc hd hcd.le y hg_mem_ind
      rw [← hg_ind_eq] at hi
      rw [← hi]
      exact hy_orth g
    have hsub_uIoc : Set.uIoc c d ⊆ openInterval a b :=
      uIoc_subset_uIcc.trans (uIcc_of_le hcd.le ▸ Icc_subset_openInterval hc hd)
    have hlag' : (∫ t in c..d, (r t : ℂ) * (conj ((y : ℝ → ℂ) t) * slMaxRep0 h g_max t -
        conj (Y₀ t) * f t)) = 0 := by
      have hcongr_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc c d →
          (r t : ℂ) * (conj ((y : ℝ → ℂ) t) * slMaxRep0 h g_max t -
            conj (Y₀ t) * (slMaxOp h g_max : ℝ → ℂ) t) =
          (r t : ℂ) * (conj ((y : ℝ → ℂ) t) * slMaxRep0 h g_max t -
            conj (Y₀ t) * f t) := by
        have h1 := ae_restrict_of_ae_restrict_of_subset hsub_uIoc ((ae_slMeasure_eq h) ▸ hT_ae)
        rw [ae_restrict_iff' measurableSet_uIoc] at h1
        filter_upwards [h1] with t ht htu
        have htm : t ∈ Set.Icc c d := Ioc_subset_Icc_self (uIoc_of_le hcd.le ▸ htu)
        have htf : (slMaxOp h g_max : ℝ → ℂ) t = f t := by simpa [htm] using ht htu
        rw [htf]
      exact (intervalIntegral.integral_congr_ae hcongr_ae).symm.trans hlag.symm
    have hy_int : IntegrableOn (fun t ↦ (r t : ℂ) * conj ((y : ℝ → ℂ) t)) (Set.Icc c d) volume := by
      refine (integrableOn_r_mul_of_memLp_Icc h hc hd (Lp.memLp (conjLp y))).congr_fun_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_openInterval hc hd)
        ((ae_slMeasure_eq h) ▸ coeFn_conjLp y)] with t ht
      rw [ht]
    have hi_yg : IntervalIntegrable
        (fun t ↦ (r t : ℂ) * conj ((y : ℝ → ℂ) t) * slMaxRep0 h g_max t) volume c d :=
      (intervalIntegrable_r_mul_cont_mul_of_integrableOn hcd.le
        ((isSLQuasiSol_slMaxRep h g_max).1.1.mono (Icc_subset_openInterval hc hd)) hy_int).congr
        fun _ _ ↦ by ring
    have hi_Yf := intervalIntegrable_r_mul_cont_mul_of_integrableOn (w := fun t ↦ conj (Y₀ t))
      hcd.le (Complex.continuous_conj.comp_continuousOn
        (hY_sol.1.1.mono (Icc_subset_openInterval hc hd))) hf_int
    have hsplit : (∫ t in c..d, (r t : ℂ) * (conj ((y : ℝ → ℂ) t) * slMaxRep0 h g_max t -
        conj (Y₀ t) * f t)) =
        (∫ t in c..d, (r t : ℂ) * conj ((y : ℝ → ℂ) t) * slMaxRep0 h g_max t) -
          (∫ t in c..d, (r t : ℂ) * conj (Y₀ t) * f t) := by
      have hcongr : (fun t ↦ (r t : ℂ) * (conj ((y : ℝ → ℂ) t) * slMaxRep0 h g_max t -
          conj (Y₀ t) * f t)) =
          fun t ↦ (r t : ℂ) * conj ((y : ℝ → ℂ) t) * slMaxRep0 h g_max t -
            (r t : ℂ) * conj (Y₀ t) * f t := funext fun _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_sub hi_yg hi_Yf]
    rw [hsplit, h_yg, zero_sub, neg_eq_zero] at hlag'
    exact hlag'
  have hy_ae_zero : ∀ᵐ t ∂volume.restrict (openInterval a b), (y : ℝ → ℂ) t = 0 := by
    have hIoo_zero : ∀ c d : ℚ, (c : ℝ) ∈ openInterval a b → (d : ℝ) ∈ openInterval a b →
        (c : ℝ) < (d : ℝ) → ∀ᵐ t ∂volume.restrict (Set.Ioo (c : ℝ) (d : ℝ)),
          (y : ℝ → ℂ) t = 0 := by
      intro c d hc hd hcd
      let cr : ℝ := c
      let dr : ℝ := d
      obtain ⟨α₀, α₁, heq⟩ := hcY_Icc cr dr hc hd hcd
      have hY_hom : Set.EqOn Y₀ (slHomSol h 0 cr (conj α₀) (conj α₁)) (Set.Ioo cr dr) := by
        intro t ht
        have h1 := heq (Ioo_subset_Icc_self ht)
        have h2 := (conj_slHomSol h 0 hc α₀ α₁).1
          (Icc_subset_openInterval hc hd (Ioo_subset_Icc_self ht))
        have h3 := congrArg conj h1
        rw [Complex.conj_conj] at h3
        rw [h3]
        simpa only [map_zero] using h2
      have hc_lt_d : (cr : EReal) < (dr : EReal) := EReal.coe_lt_coe_iff.mpr hcd
      have hc_le_b : (dr : EReal) ≤ b := hd.2.le
      have h_cd : Hypothesis2_1 (cr : EReal) (dr : EReal) p q r :=
        h.mono hc_lt_d hc.1.le hc_le_b
      have hY_cd : IsSLQuasiSol (cr : EReal) (dr : EReal) p q r Y₀ Y₁ (y : ℝ → ℂ) :=
        hY_sol.mono hc.1.le hc_le_b
      have hH_cd : IsSLQuasiSol (cr : EReal) (dr : EReal) p q r
          (slHomSol h 0 cr (conj α₀) (conj α₁)) (slHomQuasiDeriv h 0 cr (conj α₀) (conj α₁))
          (fun _ ↦ 0) :=
        ((isSLQuasiSol_slHomSol h 0 hc (conj α₀) (conj α₁)).mono hc.1.le hc_le_b).congr_rhs
          h_cd (Eventually.of_forall fun _ ↦ by dsimp only; ring)
      have hae_cd : Y₀ =ᵐ[slMeasure (cr : EReal) (dr : EReal) r]
          slHomSol h 0 cr (conj α₀) (conj α₁) := by
        rw [ae_slMeasure_eq h_cd]
        filter_upwards [ae_restrict_mem (MeasurableSet.openInterval (cr : EReal) (dr : EReal))]
          with t ht
        rw [openInterval_coe_coe] at ht
        exact hY_hom ht
      obtain ⟨_, _, h_rhs⟩ := hY_cd.eqOn_and_ae_eq_of_ae_eq h_cd hH_cd hae_cd
      rw [ae_slMeasure_eq h_cd, openInterval_coe_coe] at h_rhs
      exact h_rhs
    rw [openInterval_eq_iUnion_rat_Ioo a b, ae_restrict_iUnion_iff]
    rintro ⟨⟨q₁, q₂⟩, hq₁, hq₂, hlt⟩
    exact hIoo_zero q₁ q₂ hq₁ hq₂ hlt
  rw [Lp.ext_iff]
  have hy_sl : (y : ℝ → ℂ) =ᵐ[slMeasure a b r] fun _ ↦ (0 : ℂ) := by
    rwa [ae_slMeasure_eq h]
  exact hy_sl.trans (Lp.coeFn_zero ℂ 2 (slMeasure a b r)).symm

private lemma exists_slHomSol_shift_of_adjoint_pair {y₀ y₁ : SLHilbert a b r}
    (hpair : ∀ g : (slPreminOp h).domain,
      ⟪y₁, (g : SLHilbert a b r)⟫_ℂ = ⟪y₀, slPreminOp h g⟫_ℂ)
    {Y₀ Y₁ : ℝ → ℂ} (hY_sol : IsSLQuasiSol a b p q r Y₀ Y₁ (y₁ : ℝ → ℂ))
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c < d) :
    ∃ α₀ α₁ : ℂ, ∀ᵐ t ∂volume.restrict (Set.Ioo c d),
      (y₀ : ℝ → ℂ) t = Y₀ t + slHomSol h 0 c α₀ α₁ t := by
  let u₁ := slHomSol h 0 c 1 0
  let u₂ := slHomSol h 0 c 0 1
  have hu₁ := isSLQuasiSol_slHomSol h 0 hc 1 0
  have hu₂ := isSLQuasiSol_slHomSol h 0 hc 0 1
  have hy₀_mem : MemLp ((Set.Icc c d).indicator (y₀ : ℝ → ℂ)) 2 (slMeasure a b r) :=
    MemLp.indicator measurableSet_Icc.nullMeasurableSet (Lp.memLp y₀)
  have hY_mem : MemLp ((Set.Icc c d).indicator Y₀) 2 (slMeasure a b r) :=
    memLp_indicator_Icc_of_continuousOn h hc hd (hY_sol.1.1.mono (Icc_subset_openInterval hc hd))
  let y₀_lp : SLHilbert a b r := hy₀_mem.toLp ((Set.Icc c d).indicator (y₀ : ℝ → ℂ))
  let Y_lp : SLHilbert a b r := hY_mem.toLp ((Set.Icc c d).indicator Y₀)
  let W_lp : SLHilbert a b r := y₀_lp - Y_lp
  have hcu₁_mem : MemLp ((Set.Icc c d).indicator (fun t ↦ conj (u₁ t))) 2 (slMeasure a b r) :=
    memLp_indicator_Icc_of_continuousOn h hc hd (Complex.continuous_conj.comp_continuousOn
      (hu₁.1.1.mono (Icc_subset_openInterval hc hd)))
  have hcu₂_mem : MemLp ((Set.Icc c d).indicator (fun t ↦ conj (u₂ t))) 2 (slMeasure a b r) :=
    memLp_indicator_Icc_of_continuousOn h hc hd (Complex.continuous_conj.comp_continuousOn
      (hu₂.1.1.mono (Icc_subset_openInterval hc hd)))
  let e₁_lp : SLHilbert a b r := hcu₁_mem.toLp ((Set.Icc c d).indicator (fun t ↦ conj (u₁ t)))
  let e₂_lp : SLHilbert a b r := hcu₂_mem.toLp ((Set.Icc c d).indicator (fun t ↦ conj (u₂ t)))
  let S : Submodule ℂ (SLHilbert a b r) :=
    Submodule.span ℂ ({e₁_lp, e₂_lp} : Set (SLHilbert a b r))
  have : FiniteDimensional ℂ S := Module.Finite.span_of_finite ℂ (by simp)
  have : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  let proj : SLHilbert a b r := S.starProjection W_lp
  have hproj_mem : proj ∈ S := by
    dsimp only [proj]
    rw [Submodule.starProjection_apply]
    exact Subtype.coe_prop _
  let rem : SLHilbert a b r := W_lp - proj
  have hrem_orth : rem ∈ Sᗮ := S.sub_starProjection_mem_orthogonal W_lp
  have hrem_l2 : MemLp (fun t ↦ if t ∈ Set.Icc c d then (rem : ℝ → ℂ) t else 0) 2
      (slMeasure a b r) :=
    memLp_indicator_Icc_of_memLp (Lp.memLp rem)
  have hrem_int : IntegrableOn (fun t ↦ (r t : ℂ) * (rem : ℝ → ℂ) t) (Set.Icc c d) volume :=
    integrableOn_r_mul_of_memLp_Icc h hc hd (Lp.memLp rem)
  have h_orth_rem : ∀ v₀ v₁ : ℝ → ℂ, IsSLQuasiSol a b p q r v₀ v₁ (fun _ ↦ 0) →
      (∫ t in c..d, (r t : ℂ) * v₀ t * (rem : ℝ → ℂ) t) = 0 := by
    intro v₀ v₁ hv
    have hv0 : IsSLQuasiSol a b p q r v₀ v₁ (fun t ↦ 0 * v₀ t) :=
      hv.congr_rhs h (Eventually.of_forall fun _ ↦ (zero_mul _).symm)
    obtain ⟨h0_v, _⟩ := eqOn_slHomSol_of_isSLQuasiSol h 0 hc hv0 rfl rfl
    have hv_lin : EqOn v₀ (fun t ↦ v₀ c * u₁ t + v₁ c * u₂ t) (openInterval a b) := fun t ht ↦ by
      have hlin := (slHomSol_linear h 0 (v₀ c) (v₁ c) hc 1 0 0 1).1 ht
      simp only [mul_one, mul_zero, add_zero, zero_add] at hlin
      exact (h0_v ht).trans hlin.symm
    have hrem_e1 : (∫ t in c..d, (r t : ℂ) * u₁ t * (rem : ℝ → ℂ) t) = 0 := by
      have h0 := (Submodule.mem_orthogonal S rem).mp hrem_orth e₁_lp
        (Submodule.subset_span (by simp))
      have hi := inner_toLp_indicator_Icc_eq h hc hd hcd.le hcu₁_mem rem
      simp only [Complex.conj_conj] at hi
      exact hi.symm.trans h0
    have hrem_e2 : (∫ t in c..d, (r t : ℂ) * u₂ t * (rem : ℝ → ℂ) t) = 0 := by
      have h0 := (Submodule.mem_orthogonal S rem).mp hrem_orth e₂_lp
        (Submodule.subset_span (by simp))
      have hi := inner_toLp_indicator_Icc_eq h hc hd hcd.le hcu₂_mem rem
      simp only [Complex.conj_conj] at hi
      exact hi.symm.trans h0
    have hi_u1 := intervalIntegrable_r_mul_cont_mul_of_integrableOn hcd.le
      (hu₁.1.1.mono (Icc_subset_openInterval hc hd)) hrem_int
    have hi_u2 := intervalIntegrable_r_mul_cont_mul_of_integrableOn hcd.le
      (hu₂.1.1.mono (Icc_subset_openInterval hc hd)) hrem_int
    have hcongr : Set.EqOn (fun t ↦ (r t : ℂ) * v₀ t * (rem : ℝ → ℂ) t)
        (fun t ↦ v₀ c * ((r t : ℂ) * u₁ t * (rem : ℝ → ℂ) t) +
          v₁ c * ((r t : ℂ) * u₂ t * (rem : ℝ → ℂ) t)) (Set.uIcc c d) := fun t ht ↦ by
      dsimp only
      rw [uIcc_of_le hcd.le] at ht
      rw [hv_lin (Icc_subset_openInterval hc hd ht)]
      ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add (hi_u1.const_mul _) (hi_u2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hrem_e1, hrem_e2, mul_zero, mul_zero, add_zero]
  obtain ⟨g, hg_out, hgc0, hgc1, hgd0, hgd1, _, hT_ae⟩ :=
    local_slInhomSol_compact_support h hc hd hcd.le hrem_int hrem_l2 h_orth_rem
  let g_max : (slMaxOp h).domain :=
    ⟨(g : SLHilbert a b r), slPreminDomain_le_slMaxDomain h g.2⟩
  change ∀ t ∈ openInterval a b, t ∉ Set.Icc c d → slMaxRep0 h g_max t = 0 at hg_out
  change slMaxRep0 h g_max c = 0 at hgc0
  change slMaxRep1 h g_max c = 0 at hgc1
  change slMaxRep0 h g_max d = 0 at hgd0
  change slMaxRep1 h g_max d = 0 at hgd1
  rw [slPreminOp_apply_eq] at hT_ae
  change (slMaxOp h g_max : SLHilbert a b r) =ᵐ[slMeasure a b r] _ at hT_ae
  have hlag := slWronskian_conj_sub_eq_integral h hY_sol (isSLQuasiSol_slMaxRep h g_max) hc hd
  have hWc : slWronskian (fun t ↦ conj (Y₀ t)) (fun t ↦ conj (Y₁ t))
      (slMaxRep0 h g_max) (slMaxRep1 h g_max) c = 0 := by
    simp [slWronskian_apply, hgc0, hgc1]
  have hWd : slWronskian (fun t ↦ conj (Y₀ t)) (fun t ↦ conj (Y₁ t))
      (slMaxRep0 h g_max) (slMaxRep1 h g_max) d = 0 := by
    simp [slWronskian_apply, hgd0, hgd1]
  rw [hWc, hWd, sub_zero] at hlag
  have hg_mem_ind : MemLp ((Set.Icc c d).indicator (slMaxRep0 h g_max)) 2 (slMeasure a b r) :=
    memLp_indicator_Icc_of_continuousOn h hc hd
      ((isSLQuasiSol_slMaxRep h g_max).1.1.mono (Icc_subset_openInterval hc hd))
  have hg_ind_eq : (g : SLHilbert a b r) =
      hg_mem_ind.toLp ((Set.Icc c d).indicator (slMaxRep0 h g_max)) := by
    rw [Lp.ext_iff]
    filter_upwards [slMaxRep0_ae_eq h g_max, hg_mem_ind.coeFn_toLp,
      (ae_slMeasure_eq h) ▸ ae_restrict_mem (MeasurableSet.openInterval a b)] with t ht1 ht2 ht_ab
    change (g_max : SLHilbert a b r) t = _
    rw [ht2, ← ht1]
    by_cases htm : t ∈ Set.Icc c d
    · simp [htm]
    · simp [htm, hg_out t ht_ab htm]
  have h_y1g : ⟪y₁, (g : SLHilbert a b r)⟫_ℂ =
      ∫ t in c..d, (r t : ℂ) * conj ((y₁ : ℝ → ℂ) t) * slMaxRep0 h g_max t := by
    rw [hg_ind_eq]
    exact inner_slHilbert_eq_integral_Icc h hc hd hcd.le y₁ hg_mem_ind
  have h_Yrem : ⟪Y_lp, rem⟫_ℂ = ∫ t in c..d, (r t : ℂ) * conj (Y₀ t) * (rem : ℝ → ℂ) t :=
    inner_toLp_indicator_Icc_eq h hc hd hcd.le hY_mem rem
  have h_y0rem : ⟪y₀_lp, rem⟫_ℂ = ⟪y₀, slPreminOp h g⟫_ℂ := by
    have hrem_ind : MemLp ((Set.Icc c d).indicator (rem : ℝ → ℂ)) 2 (slMeasure a b r) :=
      MemLp.indicator measurableSet_Icc.nullMeasurableSet (Lp.memLp rem)
    have hTg_eq : slPreminOp h g = hrem_ind.toLp ((Set.Icc c d).indicator (rem : ℝ → ℂ)) := by
      rw [slPreminOp_apply_eq]
      change slMaxOp h g_max = _
      rw [Lp.ext_iff]
      filter_upwards [hT_ae, hrem_ind.coeFn_toLp] with t ht1 ht2
      rw [ht1, ht2]
      by_cases htm : t ∈ Set.Icc c d
      · simp [htm]
      · simp [htm]
    rw [hTg_eq, inner_slHilbert_eq_integral_Icc h hc hd hcd.le y₀ hrem_ind,
      inner_toLp_indicator_Icc_eq h hc hd hcd.le hy₀_mem rem]
  have h_Wrem : ⟪W_lp, rem⟫_ℂ = 0 := by
    have hsub_uIoc : Set.uIoc c d ⊆ openInterval a b :=
      uIoc_subset_uIcc.trans (uIcc_of_le hcd.le ▸ Icc_subset_openInterval hc hd)
    have hlag' : (∫ t in c..d, (r t : ℂ) * (conj ((y₁ : ℝ → ℂ) t) * slMaxRep0 h g_max t -
        conj (Y₀ t) * (rem : ℝ → ℂ) t)) = 0 := by
      have hcongr_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc c d →
          (r t : ℂ) * (conj ((y₁ : ℝ → ℂ) t) * slMaxRep0 h g_max t -
            conj (Y₀ t) * (slMaxOp h g_max : ℝ → ℂ) t) =
          (r t : ℂ) * (conj ((y₁ : ℝ → ℂ) t) * slMaxRep0 h g_max t -
            conj (Y₀ t) * (rem : ℝ → ℂ) t) := by
        have h1 := ae_restrict_of_ae_restrict_of_subset hsub_uIoc ((ae_slMeasure_eq h) ▸ hT_ae)
        rw [ae_restrict_iff' measurableSet_uIoc] at h1
        filter_upwards [h1] with t ht htu
        have htm : t ∈ Set.Icc c d := Ioc_subset_Icc_self (uIoc_of_le hcd.le ▸ htu)
        have htr : (slMaxOp h g_max : ℝ → ℂ) t = (rem : ℝ → ℂ) t := by simpa [htm] using ht htu
        rw [htr]
      exact (intervalIntegral.integral_congr_ae hcongr_ae).symm.trans hlag.symm
    have hy1_conj := integrableOn_r_mul_of_memLp_Icc h hc hd (Lp.memLp (conjLp y₁))
    have hy1_int : IntegrableOn (fun t ↦ (r t : ℂ) * conj ((y₁ : ℝ → ℂ) t))
        (Set.Icc c d) volume := by
      refine hy1_conj.congr_fun_ae ?_
      have h1 := ae_restrict_of_ae_restrict_of_subset (Icc_subset_openInterval hc hd)
        ((ae_slMeasure_eq h) ▸ coeFn_conjLp y₁)
      filter_upwards [h1] with t ht
      rw [ht]
    have hi1 := intervalIntegrable_r_mul_cont_mul_of_integrableOn hcd.le
      ((isSLQuasiSol_slMaxRep h g_max).1.1.mono (Icc_subset_openInterval hc hd)) hy1_int
    have hi1' : IntervalIntegrable
        (fun t ↦ (r t : ℂ) * conj ((y₁ : ℝ → ℂ) t) * slMaxRep0 h g_max t) volume c d :=
      hi1.congr fun _ _ ↦ by ring
    have hi2 := intervalIntegrable_r_mul_cont_mul_of_integrableOn (w := fun t ↦ conj (Y₀ t))
      hcd.le (Complex.continuous_conj.comp_continuousOn
        (hY_sol.1.1.mono (Icc_subset_openInterval hc hd))) hrem_int
    have hcongr : (fun t ↦ (r t : ℂ) * (conj ((y₁ : ℝ → ℂ) t) * slMaxRep0 h g_max t -
        conj (Y₀ t) * (rem : ℝ → ℂ) t)) =
        fun t ↦ (r t : ℂ) * conj ((y₁ : ℝ → ℂ) t) * slMaxRep0 h g_max t -
          (r t : ℂ) * conj (Y₀ t) * (rem : ℝ → ℂ) t := funext fun _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_sub hi1' hi2] at hlag'
    change ⟪y₀_lp - Y_lp, rem⟫_ℂ = 0
    rw [inner_sub_left, h_y0rem, h_Yrem, ← hpair g, h_y1g, hlag']
  have hnorm_rem : ⟪rem, rem⟫_ℂ = 0 := by
    have hproj_orth : ⟪proj, rem⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal S rem).mp hrem_orth proj hproj_mem
    calc ⟪rem, rem⟫_ℂ = ⟪W_lp - proj, rem⟫_ℂ := rfl
      _ = ⟪W_lp, rem⟫_ℂ - ⟪proj, rem⟫_ℂ := inner_sub_left _ _ _
      _ = 0 := by rw [h_Wrem, hproj_orth, sub_zero]
  have hrem_zero : rem = 0 := inner_self_eq_zero.mp hnorm_rem
  have hW_in_S : W_lp ∈ S := by
    have heq : W_lp = proj := sub_eq_zero.mp hrem_zero
    rw [heq]; exact hproj_mem
  rw [Submodule.mem_span_pair] at hW_in_S
  obtain ⟨k₁, k₂, hk⟩ := hW_in_S
  refine ⟨k₁, k₂, ?_⟩
  have hsub_oo : Set.Ioo c d ⊆ openInterval a b :=
    Ioo_subset_Icc_self.trans (Icc_subset_openInterval hc hd)
  have hae_sl : ∀ᵐ t ∂slMeasure a b r, t ∈ Set.Icc c d →
      (y₀ : ℝ → ℂ) t = Y₀ t + (k₁ * conj (u₁ t) + k₂ * conj (u₂ t)) := by
    filter_upwards [hy₀_mem.coeFn_toLp, hY_mem.coeFn_toLp, hcu₁_mem.coeFn_toLp,
      hcu₂_mem.coeFn_toLp, Lp.coeFn_sub y₀_lp Y_lp, Lp.coeFn_add (k₁ • e₁_lp) (k₂ • e₂_lp),
      Lp.coeFn_smul k₁ e₁_lp, Lp.coeFn_smul k₂ e₂_lp]
      with t ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 htm
    have hW_val := congrArg (fun x : SLHilbert a b r ↦ (x : ℝ → ℂ) t) hk
    dsimp only [W_lp] at hW_val
    have hsub : ((y₀_lp - Y_lp : SLHilbert a b r) : ℝ → ℂ) t =
        (y₀_lp : ℝ → ℂ) t - (Y_lp : ℝ → ℂ) t :=
      ht5.trans (Pi.sub_apply _ _ _)
    have hadd : ((k₁ • e₁_lp + k₂ • e₂_lp : SLHilbert a b r) : ℝ → ℂ) t =
        k₁ * (e₁_lp : ℝ → ℂ) t + k₂ * (e₂_lp : ℝ → ℂ) t := by
      rw [ht6, Pi.add_apply, ht7, ht8, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [← hW_val, hadd, ht1, ht2, ht3, ht4] at hsub
    simp only [htm, Set.indicator_of_mem] at hsub
    exact (eq_add_of_sub_eq hsub.symm).trans (add_comm _ _)
  rw [ae_slMeasure_eq h] at hae_sl
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_oo hae_sl,
    ae_restrict_mem measurableSet_Ioo] with t ht htoo
  have h1_eq := ht (Ioo_subset_Icc_self htoo)
  have ht_ab := hsub_oo htoo
  have hu1_real : conj (u₁ t) = u₁ t := by
    have h1c := (conj_slHomSol h 0 hc 1 0).1 ht_ab
    simpa only [u₁, map_one, map_zero] using h1c
  have hu2_real : conj (u₂ t) = u₂ t := by
    have h2c := (conj_slHomSol h 0 hc 0 1).1 ht_ab
    simpa only [u₂, map_one, map_zero] using h2c
  have hlin := (slHomSol_linear h 0 k₁ k₂ hc 1 0 0 1).1 ht_ab
  rw [h1_eq, hu1_real, hu2_real]
  congr 1
  simpa only [u₁, u₂, mul_one, mul_zero, add_zero, zero_add] using hlin

private lemma ae_eq_global_shift_of_local_shifts {y₀ : SLHilbert a b r} {Y₀ : ℝ → ℂ}
    (h_local : ∀ c d : ℝ, c ∈ openInterval a b → d ∈ openInterval a b → c < d →
      ∃ α₀ α₁ : ℂ, ∀ᵐ t ∂volume.restrict (Set.Ioo c d),
        (y₀ : ℝ → ℂ) t = Y₀ t + slHomSol h 0 c α₀ α₁ t)
    {c₀ d₀ : ℝ} (hc₀ : c₀ ∈ openInterval a b) (hd₀ : d₀ ∈ openInterval a b) (hc₀d₀ : c₀ < d₀)
    {α₀ α₁ : ℂ}
    (h_ref : ∀ᵐ t ∂volume.restrict (Set.Ioo c₀ d₀),
      (y₀ : ℝ → ℂ) t = Y₀ t + slHomSol h 0 c₀ α₀ α₁ t) :
    (fun t ↦ Y₀ t + slHomSol h 0 c₀ α₀ α₁ t) =ᵐ[slMeasure a b r] (y₀ : ℝ → ℂ) := by
  rw [ae_slMeasure_eq h]
  have hIoo_eq : ∀ c d : ℚ, (c : ℝ) ∈ openInterval a b → (d : ℝ) ∈ openInterval a b →
      (c : ℝ) < (d : ℝ) → ∀ᵐ t ∂volume.restrict (Set.Ioo (c : ℝ) (d : ℝ)),
        Y₀ t + slHomSol h 0 c₀ α₀ α₁ t = (y₀ : ℝ → ℂ) t := by
    intro c d hc hd hcd
    let c' := min (c : ℝ) c₀
    let d' := max (d : ℝ) d₀
    have hc' : c' ∈ openInterval a b := by
      rcases le_total (c : ℝ) c₀ with hle | hge
      · simpa only [c', min_eq_left hle] using hc
      · simpa only [c', min_eq_right hge] using hc₀
    have hd' : d' ∈ openInterval a b := by
      rcases le_total (d : ℝ) d₀ with hle | hge
      · simpa only [d', max_eq_right hle] using hd₀
      · simpa only [d', max_eq_left hge] using hd
    have hc'd' : c' < d' := lt_of_le_of_lt (min_le_right _ _) (hc₀d₀.trans_le (le_max_right _ _))
    obtain ⟨β₀, β₁, h_cd'⟩ := h_local c' d' hc' hd' hc'd'
    have hIoo_sub_ref : Set.Ioo c₀ d₀ ⊆ Set.Ioo c' d' := fun t ht ↦
      ⟨(min_le_right _ _).trans_lt ht.1, ht.2.trans_le (le_max_right _ _)⟩
    have hIoo_sub_cd : Set.Ioo (c : ℝ) (d : ℝ) ⊆ Set.Ioo c' d' := fun t ht ↦
      ⟨(min_le_left _ _).trans_lt ht.1, ht.2.trans_le (le_max_left _ _)⟩
    have h_eq_oo : (slHomSol h 0 c₀ α₀ α₁) =ᵐ[volume.restrict (Set.Ioo c₀ d₀)]
        slHomSol h 0 c' β₀ β₁ := by
      filter_upwards [h_ref, ae_restrict_of_ae_restrict_of_subset hIoo_sub_ref h_cd']
        with t ht1 ht2
      exact add_left_cancel (ht1.symm.trans ht2)
    have h_eq_hom : EqOn (slHomSol h 0 c₀ α₀ α₁) (slHomSol h 0 c' β₀ β₁)
        (openInterval a b) := by
      have hsub_ref_ab : Set.Ioo c₀ d₀ ⊆ openInterval a b :=
        Ioo_subset_Icc_self.trans (Icc_subset_openInterval hc₀ hd₀)
      have h_cont_diff : EqOn (slHomSol h 0 c₀ α₀ α₁) (slHomSol h 0 c' β₀ β₁)
          (Set.Ioo c₀ d₀) :=
        eqOn_Ioo_of_ae_eq ((isSLQuasiSol_slHomSol h 0 hc₀ α₀ α₁).1.1.mono hsub_ref_ab)
          ((isSLQuasiSol_slHomSol h 0 hc' β₀ β₁).1.1.mono hsub_ref_ab) h_eq_oo
      obtain ⟨m, hm1, hm2⟩ := exists_rat_btwn hc₀d₀
      have hm_oo : (m : ℝ) ∈ Set.Ioo c₀ d₀ := ⟨hm1, hm2⟩
      have hm_ab : (m : ℝ) ∈ openInterval a b := hsub_ref_ab hm_oo
      have h_c0_lt_d0 : (c₀ : EReal) < (d₀ : EReal) := EReal.coe_lt_coe_iff.mpr hc₀d₀
      have h_c0_le_b : (d₀ : EReal) ≤ b := hd₀.2.le
      have h_cd_sub : Hypothesis2_1 (c₀ : EReal) (d₀ : EReal) p q r :=
        h.mono h_c0_lt_d0 hc₀.1.le h_c0_le_b
      have h1_sub : IsSLQuasiSol (c₀ : EReal) (d₀ : EReal) p q r
          (slHomSol h 0 c₀ α₀ α₁) (slHomQuasiDeriv h 0 c₀ α₀ α₁) (fun _ ↦ 0) :=
        ((isSLQuasiSol_slHomSol h 0 hc₀ α₀ α₁).mono hc₀.1.le h_c0_le_b).congr_rhs
          h_cd_sub (Eventually.of_forall fun _ ↦ zero_mul _)
      have h2_sub : IsSLQuasiSol (c₀ : EReal) (d₀ : EReal) p q r
          (slHomSol h 0 c' β₀ β₁) (slHomQuasiDeriv h 0 c' β₀ β₁) (fun _ ↦ 0) :=
        ((isSLQuasiSol_slHomSol h 0 hc' β₀ β₁).mono hc₀.1.le h_c0_le_b).congr_rhs
          h_cd_sub (Eventually.of_forall fun _ ↦ zero_mul _)
      have hae_m : slHomSol h 0 c₀ α₀ α₁ =ᵐ[slMeasure (c₀ : EReal) (d₀ : EReal) r]
          slHomSol h 0 c' β₀ β₁ := by
        rw [ae_slMeasure_eq h_cd_sub]
        filter_upwards [ae_restrict_mem (MeasurableSet.openInterval (c₀ : EReal) (d₀ : EReal))]
          with t ht
        rw [openInterval_coe_coe] at ht
        exact h_cont_diff ht
      have hm_eq1 := (h1_sub.eqOn_and_ae_eq_of_ae_eq h_cd_sub h2_sub hae_m).2.1
        (by rw [openInterval_coe_coe]; exact hm_oo)
      have hm_eq0 : slHomSol h 0 c₀ α₀ α₁ (m : ℝ) = slHomSol h 0 c' β₀ β₁ (m : ℝ) :=
        h_cont_diff hm_oo
      have h_sol1 := eqOn_slHomSol_of_isSLQuasiSol h 0 hm_ab
        (isSLQuasiSol_slHomSol h 0 hc₀ α₀ α₁) rfl rfl
      have h_sol2 := eqOn_slHomSol_of_isSLQuasiSol h 0 hm_ab
        (isSLQuasiSol_slHomSol h 0 hc' β₀ β₁) hm_eq0.symm hm_eq1.symm
      exact fun t ht ↦ (h_sol1.1 ht).trans (h_sol2.1 ht).symm
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hIoo_sub_cd h_cd',
      ae_restrict_mem measurableSet_Ioo] with t ht htoo
    rw [ht, h_eq_hom (Ioo_subset_Icc_self.trans (Icc_subset_openInterval hc hd) htoo)]
  change ∀ᵐ t ∂volume.restrict (openInterval a b), Y₀ t + slHomSol h 0 c₀ α₀ α₁ t = (y₀ : ℝ → ℂ) t
  rw [openInterval_eq_iUnion_rat_Ioo a b, ae_restrict_iUnion_iff]
  rintro ⟨⟨q₁, q₂⟩, hq₁, hq₂, hlt⟩
  exact hIoo_eq q₁ q₂ hq₁ hq₂ hlt

/-- Adjoint identity `(dotT_min)† = T_max`. -/
theorem adjoint_slPreminOp : (slPreminOp h)† = slMaxOp h := by
  have hd := dense_slPreminOp_domain h
  refine le_antisymm ?_ ((slPreminOp_isFormalAdjoint_slMaxOp h).le_adjoint hd)
  suffices hsub : ∀ y₀ (hy₀ : y₀ ∈ ((slPreminOp h)†).domain),
      ∃ hy₀_max : y₀ ∈ (slMaxOp h).domain,
        (slPreminOp h)† ⟨y₀, hy₀⟩ = slMaxOp h ⟨y₀, hy₀_max⟩ from
    ⟨fun y₀ hy₀ ↦ let ⟨hmax, _⟩ := hsub y₀ hy₀; hmax, fun x y hxy ↦ by
      obtain ⟨hx_max, hx_eq⟩ := hsub x.1 x.2
      exact hx_eq.trans (congrArg (slMaxOp h) (Subtype.ext hxy))⟩
  intro y₀ hy₀
  let y₁ : SLHilbert a b r := (slPreminOp h)† ⟨y₀, hy₀⟩
  have hpair : ∀ g : (slPreminOp h).domain,
      ⟪y₁, (g : SLHilbert a b r)⟫_ℂ = ⟪y₀, slPreminOp h g⟫_ℂ := fun g ↦
    LinearPMap.adjoint_isFormalAdjoint hd ⟨y₀, hy₀⟩ g
  obtain ⟨x₀, hx₀⟩ := nonempty_openInterval h.lt
  have hy₁_loc : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * (y₁ : ℝ → ℂ) t)
      (openInterval a b) volume :=
    locallyIntegrableOn_r_mul_of_memLp h (Lp.memLp y₁)
  let Y₀ := slInhomSol h (y₁ : ℝ → ℂ) x₀ 0 0
  let Y₁ := slInhomQuasiDeriv h (y₁ : ℝ → ℂ) x₀ 0 0
  have hY_sol : IsSLQuasiSol a b p q r Y₀ Y₁ (y₁ : ℝ → ℂ) :=
    isSLQuasiSol_slInhomSol h hy₁_loc hx₀ 0 0
  obtain ⟨c₀, hc₀⟩ := nonempty_openInterval h.lt
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp (isOpen_openInterval a b) c₀ hc₀
  let d₀ := c₀ + ε₀ / 2
  have hd₀ : d₀ ∈ openInterval a b := hball₀ (by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε₀)]
    linarith)
  have hc₀d₀ : c₀ < d₀ := lt_add_of_pos_right c₀ (half_pos hε₀)
  obtain ⟨α₀, α₁, h_ref⟩ :=
    exists_slHomSol_shift_of_adjoint_pair h hpair hY_sol hc₀ hd₀ hc₀d₀
  let V₀ := fun t ↦ Y₀ t + slHomSol h 0 c₀ α₀ α₁ t
  let V₁ := fun t ↦ Y₁ t + slHomQuasiDeriv h 0 c₀ α₀ α₁ t
  have hV_sol : IsSLQuasiSol a b p q r V₀ V₁ (y₁ : ℝ → ℂ) := by
    have hH0 : IsSLQuasiSol a b p q r (slHomSol h 0 c₀ α₀ α₁)
        (slHomQuasiDeriv h 0 c₀ α₀ α₁) (fun _ ↦ 0) :=
      (isSLQuasiSol_slHomSol h 0 hc₀ α₀ α₁).congr_rhs h
        (Eventually.of_forall fun _ ↦ zero_mul _)
    exact (hY_sol.add h hH0).congr_rhs h (Eventually.of_forall fun _ ↦ add_zero _)
  have hy₀_ae_V₀ : V₀ =ᵐ[slMeasure a b r] (y₀ : ℝ → ℂ) :=
    ae_eq_global_shift_of_local_shifts h
      (fun _ _ hc hd hcd ↦ exists_slHomSol_shift_of_adjoint_pair h hpair hY_sol hc hd hcd)
      hc₀ hd₀ hc₀d₀ h_ref
  have hy₀_max : y₀ ∈ (slMaxOp h).domain :=
    (mem_slMaxOp_domain_iff h y₀).mpr ⟨V₀, V₁, y₁, hV_sol, hy₀_ae_V₀⟩
  exact ⟨hy₀_max,
    (slMaxOp_apply_eq_of_isSLQuasiSol h (g := ⟨y₀, hy₀_max⟩) hV_sol hy₀_ae_V₀).symm⟩

/-- Closedness of the maximal Sturm–Liouville operator `T_max`. -/
theorem isClosed_slMaxOp : (slMaxOp h).IsClosed := by
  rw [← adjoint_slPreminOp h]
  exact LinearPMap.adjoint_isClosed (dense_slPreminOp_domain h)

/-- Closability of the preminimal Sturm–Liouville operator `dotT_min`. -/
theorem isClosable_slPreminOp : (slPreminOp h).IsClosable :=
  (slPreminOp_isFormalAdjoint h).isClosable (dense_slPreminOp_domain h)

/-- Adjoint identity `(T_min)† = T_max`. -/
theorem adjoint_slMinOp : (slMinOp h)† = slMaxOp h := by
  rw [slMinOp_def, (isClosable_slPreminOp h).adjoint_closure (dense_slPreminOp_domain h),
    adjoint_slPreminOp h]

/-- Density of `dom(T_min)` in `L²((a, b); r dx)`. -/
theorem dense_slMinOp_domain : Dense ((slMinOp h).domain : Set (SLHilbert a b r)) :=
  LinearPMap.dense_closure_domain (dense_slPreminOp_domain h)

/-- Symmetry of the minimal Sturm–Liouville operator `T_min`. -/
theorem slMinOp_isFormalAdjoint : (slMinOp h).IsFormalAdjoint (slMinOp h) :=
  (slPreminOp_isFormalAdjoint h).closure

/-- Operator inclusion `T_min ≤ T_max`. -/
theorem slMinOp_le_slMaxOp : slMinOp h ≤ slMaxOp h := by
  have h1 := (slMinOp_isFormalAdjoint h).le_adjoint (dense_slMinOp_domain h)
  rwa [adjoint_slMinOp h] at h1

/-- Adjoint identity `(T_max)† = T_min`. -/
theorem adjoint_slMaxOp : (slMaxOp h)† = slMinOp h := by
  rw [← adjoint_slPreminOp h,
    (isClosable_slPreminOp h).adjoint_adjoint (dense_slPreminOp_domain h), slMinOp_def]

/-- Essential self-adjointness criterion: `dotT_min` is essentially self-adjoint if and only if
`T_max` is symmetric (`(slMaxOp h).IsFormalAdjoint (slMaxOp h)`). -/
theorem isEssentiallySelfAdjoint_slPreminOp_iff :
    (slPreminOp h).IsEssentiallySelfAdjoint ↔
      (slMaxOp h).IsFormalAdjoint (slMaxOp h) := by
  have hd := dense_slPreminOp_domain h
  rw [LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hd
    (slPreminOp_isFormalAdjoint h), adjoint_slPreminOp h]
  constructor
  · intro hsa
    exact hsa.isFormalAdjoint
  · intro hsym
    have hle : slMaxOp h ≤ (slMaxOp h)† :=
      hsym.le_adjoint (hd.mono (slPreminDomain_le_slMaxDomain h))
    have hge : (slMaxOp h)† ≤ slMaxOp h := by
      rw [adjoint_slMaxOp h]
      exact slMinOp_le_slMaxOp h
    rw [LinearPMap.isSelfAdjoint_def]
    exact le_antisymm hge hle

/-- Equality `T_min = T_max` whenever `dotT_min` is essentially self-adjoint. -/
theorem slMinOp_eq_slMaxOp_of_isEssentiallySelfAdjoint
    (hesa : (slPreminOp h).IsEssentiallySelfAdjoint) :
    slMinOp h = slMaxOp h := by
  have hd := dense_slPreminOp_domain h
  have hsa : IsSelfAdjoint (slMaxOp h) := by
    rw [← adjoint_slPreminOp h]
    exact (LinearPMap.isEssentiallySelfAdjoint_iff_isSelfAdjoint_adjoint hd
      (slPreminOp_isFormalAdjoint h)).mp hesa
  rw [← adjoint_slMaxOp h, LinearPMap.isSelfAdjoint_def.mp hsa]

end AdjointAndEssentialSelfAdjointness

end Papers.arxiv_2110_15913
