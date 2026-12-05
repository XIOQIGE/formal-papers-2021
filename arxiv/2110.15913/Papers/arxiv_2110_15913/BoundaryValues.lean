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

public import Papers.arxiv_2110_15913.DeficiencyIndices

/-!
# Boundary Frames, Generalized Boundary Values, and Minimal Domains

This module formalizes endpoint symplectic boundary frames, constructive existence of real
boundary frames in both the two-limit-circle and one-limit-circle regimes, generalized boundary
values, the endpoint Plücker identities, Naimark surjectivity, and the generalized boundary-value
characterizations of `dom(T_min)` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.15913».IsSLLeftBoundaryFrame`,
  `Papers.«arxiv-2110.15913».IsRealSLLeftBoundaryFrame`,
  `Papers.«arxiv-2110.15913».IsSLBoundaryFrame`,
  `Papers.«arxiv-2110.15913».IsRealSLBoundaryFrame`,
  `Papers.«arxiv-2110.15913».exists_realSLBoundaryFrame`,
  `Papers.«arxiv-2110.15913».exists_realSLLeftBoundaryFrame`: endpoint boundary frames, limit-
  circle implications, and constructive existence of real frames.
* `Papers.«arxiv-2110.15913».bcVal1Left`, `Papers.«arxiv-2110.15913».bcVal2Left`,
  `Papers.«arxiv-2110.15913».bcVal1Right`, `Papers.«arxiv-2110.15913».bcVal2Right`,
  `Papers.«arxiv-2110.15913».wronskianConjLeft_eq_bcVal_of_leftFrame`,
  `Papers.«arxiv-2110.15913».wronskianConjLeft_eq_bcVal`,
  `Papers.«arxiv-2110.15913».wronskianConjRight_eq_bcVal`,
  `Papers.«arxiv-2110.15913».surjective_bcVal_four`,
  `Papers.«arxiv-2110.15913».surjective_bcVal_two_left`: generalized boundary values, Plücker
  identities, and Naimark surjectivity onto `ℂ⁴` and `ℂ²`.
* `Papers.«arxiv-2110.15913».mem_slMinOp_domain_iff_bcVal_eq_zero`,
  `Papers.«arxiv-2110.15913».mem_slMinOp_domain_iff_oneLC_bcVal_eq_zero`: boundary-value
  characterizations of `dom(T_min)` in the two-LC and left-LC / right-LP cases.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Section 2 (lines 588–634,
  `(591)`, `\label{2.10}`, `\label{2.17}`) and Section 4 (lines 966–971).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. Wronskian Limit Algebra and Boundary Frames -/

section BoundaryFrames

variable {a b : EReal} {p q r : ℝ → ℝ}

private lemma coe_slMaxConj (h : Hypothesis2_1 a b p q r) (f : (slMaxOp h).domain) :
    ((slMaxConj h f : (slMaxOp h).domain) : SLHilbert a b r) = conjLp (f : SLHilbert a b r) := by
  refine Lp.ext ?_
  have h0 := (slMaxRep_conj h f).1
  have hae : (fun t ↦ conj (slMaxRep0 h f t)) =ᵐ[slMeasure a b r]
      ((slMaxConj h f : (slMaxOp h).domain) : SLHilbert a b r) := by
    have hsub : (fun t ↦ conj (slMaxRep0 h f t)) =ᵐ[slMeasure a b r]
        slMaxRep0 h (slMaxConj h f) := by
      rw [ae_slMeasure_eq h]
      exact (ae_restrict_mem (MeasurableSet.openInterval a b)).mono fun t ht ↦ (h0 ht).symm
    exact hsub.trans (slMaxRep0_ae_eq h (slMaxConj h f))
  have hae_r : (fun t ↦ conj (slMaxRep0 h f t)) =ᵐ[slMeasure a b r]
      (conjLp (f : SLHilbert a b r) : ℝ → ℂ) := by
    filter_upwards [slMaxRep0_ae_eq h f, coeFn_conjLp (f : SLHilbert a b r)] with t ht1 ht2
    rw [ht1, ht2]
  exact hae.symm.trans hae_r

private lemma slMaxConj_slMaxConj (h : Hypothesis2_1 a b p q r) (f : (slMaxOp h).domain) :
    slMaxConj h (slMaxConj h f) = f :=
  Subtype.ext <| by rw [coe_slMaxConj, coe_slMaxConj, conjLp_conjLp]

private lemma slMaxConj_add (h : Hypothesis2_1 a b p q r) (f g : (slMaxOp h).domain) :
    slMaxConj h (f + g) = slMaxConj h f + slMaxConj h g := by
  refine Subtype.ext ?_
  change ((slMaxConj h (f + g) : (slMaxOp h).domain) : SLHilbert a b r) =
    (slMaxConj h f : SLHilbert a b r) + (slMaxConj h g : SLHilbert a b r)
  rw [coe_slMaxConj, coe_slMaxConj, coe_slMaxConj]; refine Lp.ext ?_
  filter_upwards [coeFn_conjLp ((f + g : (slMaxOp h).domain) : SLHilbert a b r),
    coeFn_conjLp (f : SLHilbert a b r), coeFn_conjLp (g : SLHilbert a b r),
    Lp.coeFn_add (f : SLHilbert a b r) (g : SLHilbert a b r),
    Lp.coeFn_add (conjLp (f : SLHilbert a b r)) (conjLp (g : SLHilbert a b r))]
    with t h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3]
  change conj (((f : SLHilbert a b r) + (g : SLHilbert a b r)) t) = _
  rw [h4, Pi.add_apply, map_add]

private lemma slMaxConj_smul (h : Hypothesis2_1 a b p q r) (c : ℂ) (g : (slMaxOp h).domain) :
    slMaxConj h (c • g) = conj c • slMaxConj h g := by
  refine Subtype.ext ?_
  change ((slMaxConj h (c • g) : (slMaxOp h).domain) : SLHilbert a b r) =
    conj c • (slMaxConj h g : SLHilbert a b r)
  rw [coe_slMaxConj, coe_slMaxConj]; refine Lp.ext ?_
  filter_upwards [coeFn_conjLp ((c • g : (slMaxOp h).domain) : SLHilbert a b r),
    coeFn_conjLp (g : SLHilbert a b r), Lp.coeFn_smul c (g : SLHilbert a b r),
    Lp.coeFn_smul (conj c) (conjLp (g : SLHilbert a b r))] with t h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, smul_eq_mul, h2]
  change conj ((c • (g : SLHilbert a b r)) t) = _
  rw [h3, Pi.smul_apply, smul_eq_mul, map_mul]

private lemma wronskianLeft_eq_of {h : Hypothesis2_1 a b p q r} {v g : (slMaxOp h).domain}
    {L : ℂ} {F : ℝ → ℂ} (hF : Tendsto F (rightFilter a) (𝓝 L))
    (heq : ∀ᶠ t in rightFilter a,
      slWronskian (slMaxRep0 h v) (slMaxRep1 h v) (slMaxRep0 h g) (slMaxRep1 h g) t = F t) :
    wronskianLeft h v g = L :=
  have := rightFilter_neBot h.lt
  tendsto_nhds_unique (tendsto_wronskianLeft h v g) (hF.congr' (heq.mono fun _ ht ↦ ht.symm))

private lemma wronskianRight_eq_of {h : Hypothesis2_1 a b p q r} {v g : (slMaxOp h).domain}
    {L : ℂ} {F : ℝ → ℂ} (hF : Tendsto F (leftFilter b) (𝓝 L))
    (heq : ∀ᶠ t in leftFilter b,
      slWronskian (slMaxRep0 h v) (slMaxRep1 h v) (slMaxRep0 h g) (slMaxRep1 h g) t = F t) :
    wronskianRight h v g = L :=
  have := leftFilter_neBot h.lt
  tendsto_nhds_unique (tendsto_wronskianRight h v g) (hF.congr' (heq.mono fun _ ht ↦ ht.symm))

private lemma wronskianLeft_add (h : Hypothesis2_1 a b p q r) (v f g : (slMaxOp h).domain) :
    wronskianLeft h v (f + g) = wronskianLeft h v f + wronskianLeft h v g := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  refine wronskianLeft_eq_of ((tendsto_wronskianLeft h v f).add (tendsto_wronskianLeft h v g)) ?_
  filter_upwards [openInterval_mem_rightFilter hc.1] with t ht
  have htab : t ∈ openInterval a b := ⟨ht.1, ht.2.trans hc.2⟩
  simp only [slWronskian_apply, (slMaxRep_add h f g).1 htab, (slMaxRep_add h f g).2 htab]; ring

private lemma wronskianLeft_smul (h : Hypothesis2_1 a b p q r) (v : (slMaxOp h).domain)
    (k : ℂ) (g : (slMaxOp h).domain) : wronskianLeft h v (k • g) = k * wronskianLeft h v g := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  refine wronskianLeft_eq_of ((tendsto_wronskianLeft h v g).const_mul k) ?_
  filter_upwards [openInterval_mem_rightFilter hc.1] with t ht
  have htab : t ∈ openInterval a b := ⟨ht.1, ht.2.trans hc.2⟩
  simp only [slWronskian_apply, (slMaxRep_smul h k g).1 htab, (slMaxRep_smul h k g).2 htab]; ring

private lemma wronskianRight_add (h : Hypothesis2_1 a b p q r) (v f g : (slMaxOp h).domain) :
    wronskianRight h v (f + g) = wronskianRight h v f + wronskianRight h v g := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  refine wronskianRight_eq_of ((tendsto_wronskianRight h v f).add (tendsto_wronskianRight h v g)) ?_
  filter_upwards [openInterval_mem_leftFilter hc.2] with t ht
  have htab : t ∈ openInterval a b := ⟨hc.1.trans ht.1, ht.2⟩
  simp only [slWronskian_apply, (slMaxRep_add h f g).1 htab, (slMaxRep_add h f g).2 htab]; ring

private lemma wronskianRight_smul (h : Hypothesis2_1 a b p q r) (v : (slMaxOp h).domain)
    (k : ℂ) (g : (slMaxOp h).domain) :
    wronskianRight h v (k • g) = k * wronskianRight h v g := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  refine wronskianRight_eq_of ((tendsto_wronskianRight h v g).const_mul k) ?_
  filter_upwards [openInterval_mem_leftFilter hc.2] with t ht
  have htab : t ∈ openInterval a b := ⟨hc.1.trans ht.1, ht.2⟩
  simp only [slWronskian_apply, (slMaxRep_smul h k g).1 htab, (slMaxRep_smul h k g).2 htab]; ring

private lemma wronskianLeft_swap (h : Hypothesis2_1 a b p q r) (f g : (slMaxOp h).domain) :
    wronskianLeft h g f = -wronskianLeft h f g :=
  wronskianLeft_eq_of (tendsto_wronskianLeft h f g).neg
    (Eventually.of_forall fun t ↦ slWronskian_swap _ _ _ _ t)

private lemma wronskianRight_swap (h : Hypothesis2_1 a b p q r) (f g : (slMaxOp h).domain) :
    wronskianRight h g f = -wronskianRight h f g :=
  wronskianRight_eq_of (tendsto_wronskianRight h f g).neg
    (Eventually.of_forall fun t ↦ slWronskian_swap _ _ _ _ t)

private lemma wronskianLeft_conj (h : Hypothesis2_1 a b p q r) (f g : (slMaxOp h).domain) :
    wronskianLeft h (slMaxConj h f) (slMaxConj h g) = conj (wronskianLeft h f g) := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  refine wronskianLeft_eq_of
    (Complex.continuous_conj.continuousAt.tendsto.comp (tendsto_wronskianLeft h f g)) ?_
  filter_upwards [openInterval_mem_rightFilter hc.1] with t ht
  have htab : t ∈ openInterval a b := ⟨ht.1, ht.2.trans hc.2⟩
  have hf := slMaxRep_conj h f; have hg := slMaxRep_conj h g
  simp only [Function.comp_apply, slWronskian_apply, hf.1 htab, hf.2.1 htab, hg.1 htab,
    hg.2.1 htab, map_sub, map_mul]

private lemma wronskianRight_conj (h : Hypothesis2_1 a b p q r) (f g : (slMaxOp h).domain) :
    wronskianRight h (slMaxConj h f) (slMaxConj h g) = conj (wronskianRight h f g) := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  refine wronskianRight_eq_of
    (Complex.continuous_conj.continuousAt.tendsto.comp (tendsto_wronskianRight h f g)) ?_
  filter_upwards [openInterval_mem_leftFilter hc.2] with t ht
  have htab : t ∈ openInterval a b := ⟨hc.1.trans ht.1, ht.2⟩
  have hf := slMaxRep_conj h f; have hg := slMaxRep_conj h g
  simp only [Function.comp_apply, slWronskian_apply, hf.1 htab, hf.2.1 htab, hg.1 htab,
    hg.2.1 htab, map_sub, map_mul]

private lemma wronskianLeft_plucker (h : Hypothesis2_1 a b p q r) (u v f g : (slMaxOp h).domain) :
    wronskianLeft h u v * wronskianLeft h f g =
      wronskianLeft h u f * wronskianLeft h v g -
        wronskianLeft h u g * wronskianLeft h v f := by
  have := rightFilter_neBot h.lt
  exact tendsto_nhds_unique ((tendsto_wronskianLeft h u v).mul (tendsto_wronskianLeft h f g))
    ((((tendsto_wronskianLeft h u f).mul (tendsto_wronskianLeft h v g)).sub
      ((tendsto_wronskianLeft h u g).mul (tendsto_wronskianLeft h v f))).congr'
      (Eventually.of_forall fun t ↦ (slWronskian_plucker _ _ _ _ _ _ _ _ t).symm))

private lemma wronskianRight_plucker (h : Hypothesis2_1 a b p q r) (u v f g : (slMaxOp h).domain) :
    wronskianRight h u v * wronskianRight h f g =
      wronskianRight h u f * wronskianRight h v g -
        wronskianRight h u g * wronskianRight h v f := by
  have := leftFilter_neBot h.lt
  exact tendsto_nhds_unique ((tendsto_wronskianRight h u v).mul (tendsto_wronskianRight h f g))
    ((((tendsto_wronskianRight h u f).mul (tendsto_wronskianRight h v g)).sub
      ((tendsto_wronskianRight h u g).mul (tendsto_wronskianRight h v f))).congr'
      (Eventually.of_forall fun t ↦ (slWronskian_plucker _ _ _ _ _ _ _ _ t).symm))

private lemma wronskianLeft_self_zero (h : Hypothesis2_1 a b p q r) (v : (slMaxOp h).domain) :
    wronskianLeft h v v = 0 :=
  wronskianLeft_eq_of tendsto_const_nhds (Eventually.of_forall fun t ↦ slWronskian_self _ _ t)

private lemma wronskianRight_self_zero (h : Hypothesis2_1 a b p q r) (v : (slMaxOp h).domain) :
    wronskianRight h v v = 0 :=
  wronskianRight_eq_of tendsto_const_nhds (Eventually.of_forall fun t ↦ slWronskian_self _ _ t)

private lemma abstract_plucker {α : Type*} (conjOp : α → α) (W : α → α → ℂ)
    (hswap : ∀ x y, W y x = -W x y) (hconj : ∀ x y, W (conjOp x) (conjOp y) = conj (W x y))
    (hinvol : ∀ x, conjOp (conjOp x) = x)
    (hpl : ∀ x y z w, W x y * W z w = W x z * W y w - W x w * W y z)
    {v₁ v₂ : α} (h12 : W (conjOp v₁) v₂ = 1) (h11 : W (conjOp v₁) v₁ = 0)
    (h22 : W (conjOp v₂) v₂ = 0) (f g : α) :
    W (conjOp f) g = conj (-W v₂ f) * W v₁ g - conj (W v₁ f) * (-W v₂ g) := by
  have h21_conj : W v₁ (conjOp v₂) = 1 := by
    have h := hconj (conjOp v₁) v₂; rwa [hinvol v₁, h12, map_one] at h
  have h2c : W v₂ (conjOp v₂) = 0 := by
    have h := hconj (conjOp v₂) v₂; rwa [hinvol v₂, h22, map_zero] at h
  have hmod : conj (W v₁ v₂) * W v₁ v₂ = 1 := by
    have hp := hpl (conjOp v₁) v₂ v₁ (conjOp v₂)
    rw [h12, h21_conj, one_mul, h11, h2c, zero_mul, zero_sub, hconj v₁ v₂, hswap v₁ v₂] at hp
    linear_combination -hp
  have hvg : W v₁ g = W (conjOp v₁) g * W v₁ v₂ := by
    have hp := hpl (conjOp v₁) v₁ v₂ g; rw [h11, zero_mul, h12, one_mul] at hp
    linear_combination -hp
  have hvf : conj (W v₂ f) = conj (W v₁ v₂) * W v₂ (conjOp f) := by
    have hp := hpl v₂ (conjOp v₂) (conjOp v₁) (conjOp f)
    rw [h2c, zero_mul, hswap (conjOp v₁) v₂, h12, hconj v₂ f, hconj v₂ v₁,
      hswap v₁ v₂, map_neg] at hp
    linear_combination hp
  have hm := hpl (conjOp v₁) v₂ (conjOp f) g; rw [h12, one_mul, hconj v₁ f] at hm
  calc W (conjOp f) g = conj (W v₁ f) * W v₂ g - W (conjOp v₁) g * W v₂ (conjOp f) := hm
    _ = conj (W v₁ f) * W v₂ g -
          (conj (W v₁ v₂) * W v₁ v₂) * (W (conjOp v₁) g * W v₂ (conjOp f)) := by
        rw [hmod, one_mul]
    _ = conj (-W v₂ f) * W v₁ g - conj (W v₁ f) * (-W v₂ g) := by rw [map_neg, hvf, hvg]; ring

/-- Predicate asserting that `(v₁, v₂)` forms a left-endpoint symplectic boundary frame. -/
@[expose] def IsSLLeftBoundaryFrame (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) : Prop :=
  wronskianConjLeft h v₁ v₂ = 1 ∧ wronskianConjLeft h v₁ v₁ = 0 ∧ wronskianConjLeft h v₂ v₂ = 0
/-- Definitional unfolding of `IsSLLeftBoundaryFrame`. -/
theorem isSLLeftBoundaryFrame_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) :
    IsSLLeftBoundaryFrame h v₁ v₂ = (wronskianConjLeft h v₁ v₂ = 1 ∧
      wronskianConjLeft h v₁ v₁ = 0 ∧ wronskianConjLeft h v₂ v₂ = 0) := rfl
@[simp, grind =] theorem isSLLeftBoundaryFrame_iff (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) : IsSLLeftBoundaryFrame h v₁ v₂ ↔ wronskianConjLeft h v₁ v₂ = 1 ∧
      wronskianConjLeft h v₁ v₁ = 0 ∧ wronskianConjLeft h v₂ v₂ = 0 := Iff.rfl

/-- Predicate asserting that `(v₁, v₂)` is a conjugation-invariant left-endpoint frame. -/
@[expose] def IsRealSLLeftBoundaryFrame (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) : Prop :=
  IsSLLeftBoundaryFrame h v₁ v₂ ∧ slMaxConj h v₁ = v₁ ∧ slMaxConj h v₂ = v₂
/-- Definitional unfolding of `IsRealSLLeftBoundaryFrame`. -/
theorem isRealSLLeftBoundaryFrame_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) :
    IsRealSLLeftBoundaryFrame h v₁ v₂ =
      (IsSLLeftBoundaryFrame h v₁ v₂ ∧ slMaxConj h v₁ = v₁ ∧ slMaxConj h v₂ = v₂) := rfl
@[simp, grind =] theorem isRealSLLeftBoundaryFrame_iff (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) : IsRealSLLeftBoundaryFrame h v₁ v₂ ↔
      IsSLLeftBoundaryFrame h v₁ v₂ ∧ slMaxConj h v₁ = v₁ ∧ slMaxConj h v₂ = v₂ := Iff.rfl

/-- Predicate asserting that `(v₁, v₂)` forms a two-endpoint boundary frame on `dom(T_max)`. -/
@[expose] def IsSLBoundaryFrame (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) : Prop :=
  wronskianConjLeft h v₁ v₂ = 1 ∧ wronskianConjRight h v₁ v₂ = 1 ∧
    wronskianConjLeft h v₁ v₁ = 0 ∧ wronskianConjRight h v₁ v₁ = 0 ∧
    wronskianConjLeft h v₂ v₂ = 0 ∧ wronskianConjRight h v₂ v₂ = 0
/-- Definitional unfolding of `IsSLBoundaryFrame`. -/
theorem isSLBoundaryFrame_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) :
    IsSLBoundaryFrame h v₁ v₂ =
      (wronskianConjLeft h v₁ v₂ = 1 ∧ wronskianConjRight h v₁ v₂ = 1 ∧
        wronskianConjLeft h v₁ v₁ = 0 ∧ wronskianConjRight h v₁ v₁ = 0 ∧
        wronskianConjLeft h v₂ v₂ = 0 ∧ wronskianConjRight h v₂ v₂ = 0) := rfl
@[simp, grind =] theorem isSLBoundaryFrame_iff (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) : IsSLBoundaryFrame h v₁ v₂ ↔
      wronskianConjLeft h v₁ v₂ = 1 ∧ wronskianConjRight h v₁ v₂ = 1 ∧
        wronskianConjLeft h v₁ v₁ = 0 ∧ wronskianConjRight h v₁ v₁ = 0 ∧
        wronskianConjLeft h v₂ v₂ = 0 ∧ wronskianConjRight h v₂ v₂ = 0 := Iff.rfl

/-- Every two-endpoint boundary frame restricts to a left-endpoint boundary frame. -/
theorem IsSLBoundaryFrame.toLeft {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLBoundaryFrame h v₁ v₂) : IsSLLeftBoundaryFrame h v₁ v₂ :=
  ⟨hv.1, hv.2.2.1, hv.2.2.2.2.1⟩

/-- Predicate asserting that `(v₁, v₂)` is a conjugation-invariant two-endpoint boundary frame. -/
@[expose] def IsRealSLBoundaryFrame (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) : Prop :=
  IsSLBoundaryFrame h v₁ v₂ ∧ slMaxConj h v₁ = v₁ ∧ slMaxConj h v₂ = v₂
/-- Definitional unfolding of `IsRealSLBoundaryFrame`. -/
theorem isRealSLBoundaryFrame_def (h : Hypothesis2_1 a b p q r) (v₁ v₂ : (slMaxOp h).domain) :
    IsRealSLBoundaryFrame h v₁ v₂ =
      (IsSLBoundaryFrame h v₁ v₂ ∧ slMaxConj h v₁ = v₁ ∧ slMaxConj h v₂ = v₂) := rfl
@[simp, grind =] theorem isRealSLBoundaryFrame_iff (h : Hypothesis2_1 a b p q r)
    (v₁ v₂ : (slMaxOp h).domain) : IsRealSLBoundaryFrame h v₁ v₂ ↔
      IsSLBoundaryFrame h v₁ v₂ ∧ slMaxConj h v₁ = v₁ ∧ slMaxConj h v₂ = v₂ := Iff.rfl

/-- Every real two-endpoint boundary frame restricts to a real left-endpoint boundary frame. -/
theorem IsRealSLBoundaryFrame.toLeft {h : Hypothesis2_1 a b p q r} {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsRealSLBoundaryFrame h v₁ v₂) : IsRealSLLeftBoundaryFrame h v₁ v₂ := ⟨hv.1.toLeft, hv.2⟩

/-- Existence of a left boundary frame implies the limit-circle case at `a`. -/
theorem isLimitCircleAtLeft_of_isSLLeftBoundaryFrame {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLLeftBoundaryFrame h v₁ v₂) :
    IsLimitCircleAtLeft a b p q r := by
  by_contra hnot
  have h0 := wronskianConjLeft_eq_zero_of_isLimitPointAtLeft h
    ((isLimitPointAtLeft_iff a b p q r).mpr hnot) v₁ v₂
  rw [hv.1] at h0; exact one_ne_zero h0

/-- Existence of a two-endpoint boundary frame implies quasi-regularity on `(a, b)`. -/
theorem isQuasiRegular_of_isSLBoundaryFrame {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) :
    IsQuasiRegular a b p q r := by
  refine (isQuasiRegular_iff a b p q r).mpr
    ⟨isLimitCircleAtLeft_of_isSLLeftBoundaryFrame hv.toLeft, ?_⟩
  by_contra hnot
  have h0 := wronskianConjRight_eq_zero_of_isLimitPointAtRight h
    ((isLimitPointAtRight_iff a b p q r).mpr hnot) v₁ v₂
  rw [hv.2.1] at h0; exact one_ne_zero h0

/-- Constructive existence of a real two-endpoint boundary frame `(v₁, v₂)` from real solutions of
`(τ - lam) u = 0` with `W(v₁, v₂) = 1` in the quasi-regular case. -/
theorem exists_realSLBoundaryFrame (h : Hypothesis2_1 a b p q r)
    (hQR : IsQuasiRegular a b p q r) (lam : ℝ) :
    ∃ v₁ v₂ : (slMaxOp h).domain, IsRealSLBoundaryFrame h v₁ v₂ ∧
      slMaxOp h v₁ = (lam : ℂ) • (v₁ : SLHilbert a b r) ∧
      slMaxOp h v₂ = (lam : ℂ) • (v₂ : SLHilbert a b r) := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  have mkSol (α₀ α₁ : ℂ) (hα₀ : α₀.im = 0) (hα₁ : α₁.im = 0) :
      ∃ v : (slMaxOp h).domain, slMaxConj h v = v ∧
        slMaxOp h v = (lam : ℂ) • (v : SLHilbert a b r) ∧
        EqOn (slHomSol h lam c α₀ α₁) (slMaxRep0 h v) (openInterval a b) ∧
        EqOn (slHomQuasiDeriv h lam c α₀ α₁) (slMaxRep1 h v) (openInterval a b) := by
    let u₀ := slHomSol h lam c α₀ α₁; let u₁ := slHomQuasiDeriv h lam c α₀ α₁
    have hu := isSLQuasiSol_slHomSol h lam hc α₀ α₁
    have hqr := (isQuasiRegular_iff a b p q r).mp hQR
    have hu_lp := (memLp_slMeasure_iff_memL2NearLeft_and_memL2NearRight h hu.1.1).mpr
      ⟨hqr.1 lam u₀ u₁ hu, hqr.2 lam u₀ u₁ hu⟩
    let v_lp : SLHilbert a b r := hu_lp.toLp u₀
    obtain ⟨hv, hTv⟩ := (mem_deficiencySubspace_slMaxOp_iff h lam v_lp).mpr
      ⟨u₀, u₁, hu, hu_lp.coeFn_toLp.symm⟩
    let v : (slMaxOp h).domain := ⟨v_lp, hv⟩
    have hsol' : IsSLQuasiSol a b p q r u₀ u₁ (((lam : ℂ) • v_lp : SLHilbert a b r)) := by
      refine hu.congr_rhs h ?_
      filter_upwards [hu_lp.coeFn_toLp, Lp.coeFn_smul (lam : ℂ) v_lp] with t ht1 ht2
      rw [ht2, Pi.smul_apply, smul_eq_mul, ht1]
    obtain ⟨h0, h1, _⟩ := eqOn_slMaxRep_of_isSLQuasiSol (g := v) (Tf := (lam : ℂ) • v_lp)
      h hsol' hu_lp.coeFn_toLp.symm
    have hconj : slMaxConj h v = v := by
      refine Subtype.ext (Lp.ext ?_)
      change ((slMaxConj h v : (slMaxOp h).domain) : SLHilbert a b r) =ᵐ[slMeasure a b r] v_lp
      rw [coe_slMaxConj]
      have hae_ab : (fun t ↦ conj (u₀ t)) =ᵐ[slMeasure a b r] u₀ := by
        rw [ae_slMeasure_eq h]
        refine (ae_restrict_mem (MeasurableSet.openInterval a b)).mono fun t ht ↦
          Complex.conj_eq_iff_im.mpr
            (im_slHomSol_eq_zero h (Complex.ofReal_im lam) hc hα₀ hα₁ ht).1
      filter_upwards [coeFn_conjLp v_lp, hu_lp.coeFn_toLp, hae_ab] with t ht1 ht2 ht3
      rw [ht1, ht2, ht3]
    exact ⟨v, hconj, hTv, h0, h1⟩
  obtain ⟨v₁, hv₁_r, hv₁_op, hv₁_0, hv₁_1⟩ := mkSol 1 0 (by simp) (by simp)
  obtain ⟨v₂, hv₂_r, hv₂_op, hv₂_0, hv₂_1⟩ := mkSol 0 1 (by simp) (by simp)
  have hW_on : ∀ t ∈ openInterval a b,
      slWronskian (slMaxRep0 h v₁) (slMaxRep1 h v₁) (slMaxRep0 h v₂) (slMaxRep1 h v₂) t = 1 :=
    fun t ht ↦ by
      simp only [slWronskian_apply, ← hv₁_0 ht, ← hv₁_1 ht, ← hv₂_0 ht, ← hv₂_1 ht]
      exact wronskian_slHomSol_basis h lam hc ht
  have hW_L : wronskianLeft h v₁ v₂ = 1 := wronskianLeft_eq_of tendsto_const_nhds <| by
    filter_upwards [openInterval_mem_rightFilter hc.1] with t ht
    exact hW_on t ⟨ht.1, ht.2.trans hc.2⟩
  have hW_R : wronskianRight h v₁ v₂ = 1 := wronskianRight_eq_of tendsto_const_nhds <| by
    filter_upwards [openInterval_mem_leftFilter hc.2] with t ht
    exact hW_on t ⟨hc.1.trans ht.1, ht.2⟩
  refine ⟨v₁, v₂, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hv₁_r, hv₂_r⟩, hv₁_op, hv₂_op⟩
  · rwa [wronskianConjLeft_eq, hv₁_r]
  · rwa [wronskianConjRight_eq, hv₁_r]
  · rw [wronskianConjLeft_eq, hv₁_r]; exact wronskianLeft_self_zero h v₁
  · rw [wronskianConjRight_eq, hv₁_r]; exact wronskianRight_self_zero h v₁
  · rw [wronskianConjLeft_eq, hv₂_r]; exact wronskianLeft_self_zero h v₂
  · rw [wronskianConjRight_eq, hv₂_r]; exact wronskianRight_self_zero h v₂

/-- Constructive existence of a conjugation-invariant left-endpoint boundary frame `(v₁, v₂)` in
the limit-circle case at `a`, obtained by cutting off real solutions of `(τ - lam) u = 0` with
`W(v₁, v₂) = 1` near `b`. -/
theorem exists_realSLLeftBoundaryFrame (h : Hypothesis2_1 a b p q r)
    (hLC : IsLimitCircleAtLeft a b p q r) (lam : ℝ) :
    ∃ v₁ v₂ : (slMaxOp h).domain, IsRealSLLeftBoundaryFrame h v₁ v₂ := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt; obtain ⟨d, hd_cb⟩ := nonempty_openInterval hc.2
  have hd : d ∈ openInterval a b := ⟨hc.1.trans hd_cb.1, hd_cb.2⟩
  have hcd : c < d := EReal.coe_lt_coe_iff.mp hd_cb.1
  have mkLeftSol (α₀ α₁ : ℂ) (hα₀ : α₀.im = 0) (hα₁ : α₁.im = 0) :
      ∃ v : (slMaxOp h).domain, slMaxConj h v = v ∧ (∀ x ∈ openInterval a b, x ≤ c →
        slMaxRep0 h v x = slHomSol h lam c α₀ α₁ x ∧
          slMaxRep1 h v x = slHomQuasiDeriv h lam c α₀ α₁ x) := by
    let u₀ := slHomSol h lam c α₀ α₁; let u₁ := slHomQuasiDeriv h lam c α₀ α₁
    have hu := isSLQuasiSol_slHomSol h lam hc α₀ α₁
    have hu_l2 : MemLp u₀ 2 (slMeasure a c r) :=
      (memL2NearLeft_iff_memLp h hu.1.1 hc).mp (hLC lam u₀ u₁ hu)
    obtain ⟨w, hwL, _⟩ := exists_slMaxOp_patch h hc hd hcd hu hu_l2 (hu_l2.const_smul (lam : ℂ))
      (IsSLQuasiSol.zero a b p q r) MemLp.zero MemLp.zero
    let v : (slMaxOp h).domain := ((2 : ℂ)⁻¹) • (w + slMaxConj h w)
    have hconj : slMaxConj h v = v := by
      dsimp only [v]
      rw [slMaxConj_smul, slMaxConj_add, slMaxConj_slMaxConj, add_comm (slMaxConj h w) w,
        show conj ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ by rw [map_inv₀, map_ofNat]]
    refine ⟨v, hconj, fun x hx hxc ↦ ?_⟩
    have him := im_slHomSol_eq_zero h (Complex.ofReal_im lam) hc hα₀ hα₁ hx
    have hw_rep := hwL x hx hxc; have hc_rep := slMaxRep_conj h w
    have hadd := slMaxRep_add h w (slMaxConj h w)
    have hsm := slMaxRep_smul h ((2 : ℂ)⁻¹) (w + slMaxConj h w)
    refine ⟨?_, ?_⟩
    · change slMaxRep0 h ((2 : ℂ)⁻¹ • (w + slMaxConj h w)) x = u₀ x
      rw [hsm.1 hx]; dsimp only; rw [hadd.1 hx]; dsimp only; rw [hc_rep.1 hx]; dsimp only
      rw [hw_rep.1, Complex.conj_eq_iff_im.mpr him.1]; ring
    · change slMaxRep1 h ((2 : ℂ)⁻¹ • (w + slMaxConj h w)) x = u₁ x
      rw [hsm.2 hx]; dsimp only; rw [hadd.2 hx]; dsimp only; rw [hc_rep.2.1 hx]; dsimp only
      rw [hw_rep.2, Complex.conj_eq_iff_im.mpr him.2]; ring
  obtain ⟨v₁, hv₁_r, hv₁_L⟩ := mkLeftSol 1 0 (by simp) (by simp)
  obtain ⟨v₂, hv₂_r, hv₂_L⟩ := mkLeftSol 0 1 (by simp) (by simp)
  have hW_L : wronskianLeft h v₁ v₂ = 1 := by
    refine wronskianLeft_eq_of tendsto_const_nhds ?_
    filter_upwards [openInterval_mem_rightFilter hc.1] with t ht
    have htab : t ∈ openInterval a b := ⟨ht.1, ht.2.trans hc.2⟩
    have htc := (EReal.coe_lt_coe_iff.mp ht.2).le
    rw [slWronskian_apply, (hv₁_L t htab htc).1, (hv₁_L t htab htc).2,
      (hv₂_L t htab htc).1, (hv₂_L t htab htc).2, ← slWronskian_apply]
    exact wronskian_slHomSol_basis h lam hc htab
  refine ⟨v₁, v₂, ⟨⟨?_, ?_, ?_⟩, hv₁_r, hv₂_r⟩⟩
  · rwa [wronskianConjLeft_eq, hv₁_r]
  · rw [wronskianConjLeft_eq, hv₁_r]; exact wronskianLeft_self_zero h v₁
  · rw [wronskianConjLeft_eq, hv₂_r]; exact wronskianLeft_self_zero h v₂

end BoundaryFrames

/-! ### 2. Generalized Boundary Values, Plücker Identities, and Surjectivity -/

section GeneralizedBoundaryValues

variable {a b : EReal} {p q r : ℝ → ℝ}

/-- First generalized boundary value at the left endpoint `a`: `-W(v₂, g)(a)`. -/
@[expose] def bcVal1Left (h : Hypothesis2_1 a b p q r) (v₂ g : (slMaxOp h).domain) : ℂ :=
  -wronskianLeft h v₂ g
/-- Definitional unfolding of `bcVal1Left`. -/
theorem bcVal1Left_def (h : Hypothesis2_1 a b p q r) (v₂ g : (slMaxOp h).domain) :
    bcVal1Left h v₂ g = -wronskianLeft h v₂ g := rfl

/-- First generalized boundary value at the right endpoint `b`: `-W(v₂, g)(b)`. -/
@[expose] def bcVal1Right (h : Hypothesis2_1 a b p q r) (v₂ g : (slMaxOp h).domain) : ℂ :=
  -wronskianRight h v₂ g
/-- Definitional unfolding of `bcVal1Right`. -/
theorem bcVal1Right_def (h : Hypothesis2_1 a b p q r) (v₂ g : (slMaxOp h).domain) :
    bcVal1Right h v₂ g = -wronskianRight h v₂ g := rfl

/-- Second generalized boundary value at the left endpoint `a`: `W(v₁, g)(a)`. -/
@[expose] def bcVal2Left (h : Hypothesis2_1 a b p q r) (v₁ g : (slMaxOp h).domain) : ℂ :=
  wronskianLeft h v₁ g
/-- Definitional unfolding of `bcVal2Left`. -/
theorem bcVal2Left_def (h : Hypothesis2_1 a b p q r) (v₁ g : (slMaxOp h).domain) :
    bcVal2Left h v₁ g = wronskianLeft h v₁ g := rfl

/-- Second generalized boundary value at the right endpoint `b`: `W(v₁, g)(b)`. -/
@[expose] def bcVal2Right (h : Hypothesis2_1 a b p q r) (v₁ g : (slMaxOp h).domain) : ℂ :=
  wronskianRight h v₁ g
/-- Definitional unfolding of `bcVal2Right`. -/
theorem bcVal2Right_def (h : Hypothesis2_1 a b p q r) (v₁ g : (slMaxOp h).domain) :
    bcVal2Right h v₁ g = wronskianRight h v₁ g := rfl

@[simp] theorem bcVal1Left_add (h : Hypothesis2_1 a b p q r) (v₂ f g : (slMaxOp h).domain) :
    bcVal1Left h v₂ (f + g) = bcVal1Left h v₂ f + bcVal1Left h v₂ g := by
  simp only [bcVal1Left_def, wronskianLeft_add, neg_add]
@[simp] theorem bcVal1Left_smul (h : Hypothesis2_1 a b p q r) (v₂ : (slMaxOp h).domain)
    (c : ℂ) (g : (slMaxOp h).domain) : bcVal1Left h v₂ (c • g) = c * bcVal1Left h v₂ g := by
  simp only [bcVal1Left_def, wronskianLeft_smul, mul_neg]
@[simp] theorem bcVal1Left_zero (h : Hypothesis2_1 a b p q r) (v₂ : (slMaxOp h).domain) :
    bcVal1Left h v₂ 0 = 0 := by
  rw [← zero_smul ℂ (0 : (slMaxOp h).domain), bcVal1Left_smul, zero_mul]
@[simp] theorem bcVal1Left_neg (h : Hypothesis2_1 a b p q r) (v₂ g : (slMaxOp h).domain) :
    bcVal1Left h v₂ (-g) = -bcVal1Left h v₂ g := by
  rw [← neg_one_smul ℂ g, bcVal1Left_smul, neg_one_mul]
@[simp] theorem bcVal1Left_sub (h : Hypothesis2_1 a b p q r) (v₂ f g : (slMaxOp h).domain) :
    bcVal1Left h v₂ (f - g) = bcVal1Left h v₂ f - bcVal1Left h v₂ g := by
  rw [sub_eq_add_neg, bcVal1Left_add, bcVal1Left_neg, sub_eq_add_neg]

@[simp] theorem bcVal1Right_add (h : Hypothesis2_1 a b p q r) (v₂ f g : (slMaxOp h).domain) :
    bcVal1Right h v₂ (f + g) = bcVal1Right h v₂ f + bcVal1Right h v₂ g := by
  simp only [bcVal1Right_def, wronskianRight_add, neg_add]
@[simp] theorem bcVal1Right_smul (h : Hypothesis2_1 a b p q r) (v₂ : (slMaxOp h).domain)
    (c : ℂ) (g : (slMaxOp h).domain) : bcVal1Right h v₂ (c • g) = c * bcVal1Right h v₂ g := by
  simp only [bcVal1Right_def, wronskianRight_smul, mul_neg]
@[simp] theorem bcVal1Right_zero (h : Hypothesis2_1 a b p q r) (v₂ : (slMaxOp h).domain) :
    bcVal1Right h v₂ 0 = 0 := by
  rw [← zero_smul ℂ (0 : (slMaxOp h).domain), bcVal1Right_smul, zero_mul]
@[simp] theorem bcVal1Right_neg (h : Hypothesis2_1 a b p q r) (v₂ g : (slMaxOp h).domain) :
    bcVal1Right h v₂ (-g) = -bcVal1Right h v₂ g := by
  rw [← neg_one_smul ℂ g, bcVal1Right_smul, neg_one_mul]
@[simp] theorem bcVal1Right_sub (h : Hypothesis2_1 a b p q r) (v₂ f g : (slMaxOp h).domain) :
    bcVal1Right h v₂ (f - g) = bcVal1Right h v₂ f - bcVal1Right h v₂ g := by
  rw [sub_eq_add_neg, bcVal1Right_add, bcVal1Right_neg, sub_eq_add_neg]

@[simp] theorem bcVal2Left_add (h : Hypothesis2_1 a b p q r) (v₁ f g : (slMaxOp h).domain) :
    bcVal2Left h v₁ (f + g) = bcVal2Left h v₁ f + bcVal2Left h v₁ g := wronskianLeft_add h v₁ f g
@[simp] theorem bcVal2Left_smul (h : Hypothesis2_1 a b p q r) (v₁ : (slMaxOp h).domain)
    (c : ℂ) (g : (slMaxOp h).domain) : bcVal2Left h v₁ (c • g) = c * bcVal2Left h v₁ g :=
  wronskianLeft_smul h v₁ c g
@[simp] theorem bcVal2Left_zero (h : Hypothesis2_1 a b p q r) (v₁ : (slMaxOp h).domain) :
    bcVal2Left h v₁ 0 = 0 := by
  rw [← zero_smul ℂ (0 : (slMaxOp h).domain), bcVal2Left_smul, zero_mul]
@[simp] theorem bcVal2Left_neg (h : Hypothesis2_1 a b p q r) (v₁ g : (slMaxOp h).domain) :
    bcVal2Left h v₁ (-g) = -bcVal2Left h v₁ g := by
  rw [← neg_one_smul ℂ g, bcVal2Left_smul, neg_one_mul]
@[simp] theorem bcVal2Left_sub (h : Hypothesis2_1 a b p q r) (v₁ f g : (slMaxOp h).domain) :
    bcVal2Left h v₁ (f - g) = bcVal2Left h v₁ f - bcVal2Left h v₁ g := by
  rw [sub_eq_add_neg, bcVal2Left_add, bcVal2Left_neg, sub_eq_add_neg]

@[simp] theorem bcVal2Right_add (h : Hypothesis2_1 a b p q r) (v₁ f g : (slMaxOp h).domain) :
    bcVal2Right h v₁ (f + g) = bcVal2Right h v₁ f + bcVal2Right h v₁ g :=
  wronskianRight_add h v₁ f g
@[simp] theorem bcVal2Right_smul (h : Hypothesis2_1 a b p q r) (v₁ : (slMaxOp h).domain)
    (c : ℂ) (g : (slMaxOp h).domain) : bcVal2Right h v₁ (c • g) = c * bcVal2Right h v₁ g :=
  wronskianRight_smul h v₁ c g
@[simp] theorem bcVal2Right_zero (h : Hypothesis2_1 a b p q r) (v₁ : (slMaxOp h).domain) :
    bcVal2Right h v₁ 0 = 0 := by
  rw [← zero_smul ℂ (0 : (slMaxOp h).domain), bcVal2Right_smul, zero_mul]
@[simp] theorem bcVal2Right_neg (h : Hypothesis2_1 a b p q r) (v₁ g : (slMaxOp h).domain) :
    bcVal2Right h v₁ (-g) = -bcVal2Right h v₁ g := by
  rw [← neg_one_smul ℂ g, bcVal2Right_smul, neg_one_mul]
@[simp] theorem bcVal2Right_sub (h : Hypothesis2_1 a b p q r) (v₁ f g : (slMaxOp h).domain) :
    bcVal2Right h v₁ (f - g) = bcVal2Right h v₁ f - bcVal2Right h v₁ g := by
  rw [sub_eq_add_neg, bcVal2Right_add, bcVal2Right_neg, sub_eq_add_neg]

/-- Conjugation equivariance of `bcVal1Left` when `v₂` is real. -/
theorem bcVal1Left_slMaxConj {h : Hypothesis2_1 a b p q r} {v₂ : (slMaxOp h).domain}
    (hv₂ : slMaxConj h v₂ = v₂) (g : (slMaxOp h).domain) :
    bcVal1Left h v₂ (slMaxConj h g) = conj (bcVal1Left h v₂ g) := by
  rw [bcVal1Left_def, bcVal1Left_def, map_neg, ← wronskianLeft_conj, hv₂]

/-- Conjugation equivariance of `bcVal1Right` when `v₂` is real. -/
theorem bcVal1Right_slMaxConj {h : Hypothesis2_1 a b p q r} {v₂ : (slMaxOp h).domain}
    (hv₂ : slMaxConj h v₂ = v₂) (g : (slMaxOp h).domain) :
    bcVal1Right h v₂ (slMaxConj h g) = conj (bcVal1Right h v₂ g) := by
  rw [bcVal1Right_def, bcVal1Right_def, map_neg, ← wronskianRight_conj, hv₂]

/-- Conjugation equivariance of `bcVal2Left` when `v₁` is real. -/
theorem bcVal2Left_slMaxConj {h : Hypothesis2_1 a b p q r} {v₁ : (slMaxOp h).domain}
    (hv₁ : slMaxConj h v₁ = v₁) (g : (slMaxOp h).domain) :
    bcVal2Left h v₁ (slMaxConj h g) = conj (bcVal2Left h v₁ g) := by
  rw [bcVal2Left_def, bcVal2Left_def, ← wronskianLeft_conj, hv₁]

/-- Conjugation equivariance of `bcVal2Right` when `v₁` is real. -/
theorem bcVal2Right_slMaxConj {h : Hypothesis2_1 a b p q r} {v₁ : (slMaxOp h).domain}
    (hv₁ : slMaxConj h v₁ = v₁) (g : (slMaxOp h).domain) :
    bcVal2Right h v₁ (slMaxConj h g) = conj (bcVal2Right h v₁ g) := by
  rw [bcVal2Right_def, bcVal2Right_def, ← wronskianRight_conj, hv₁]

/-- Plücker identity expressing `W(conj f, g)(a)` via generalized boundary values for any left
boundary frame. -/
theorem wronskianConjLeft_eq_bcVal_of_leftFrame {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLLeftBoundaryFrame h v₁ v₂) (f g : (slMaxOp h).domain) :
    wronskianConjLeft h f g = conj (bcVal1Left h v₂ f) * bcVal2Left h v₁ g -
      conj (bcVal2Left h v₁ f) * bcVal1Left h v₂ g := by
  rw [wronskianConjLeft_eq, bcVal1Left_def, bcVal2Left_def]
  exact abstract_plucker (slMaxConj h) (wronskianLeft h) (wronskianLeft_swap h)
    (wronskianLeft_conj h) (slMaxConj_slMaxConj h) (wronskianLeft_plucker h)
    ((wronskianConjLeft_eq h v₁ v₂).symm.trans hv.1)
    ((wronskianConjLeft_eq h v₁ v₁).symm.trans hv.2.1)
    ((wronskianConjLeft_eq h v₂ v₂).symm.trans hv.2.2) f g

/-- Plücker identity expressing `W(conj f, g)(a)` via generalized boundary values. -/
theorem wronskianConjLeft_eq_bcVal {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) (f g : (slMaxOp h).domain) :
    wronskianConjLeft h f g = conj (bcVal1Left h v₂ f) * bcVal2Left h v₁ g -
      conj (bcVal2Left h v₁ f) * bcVal1Left h v₂ g :=
  wronskianConjLeft_eq_bcVal_of_leftFrame hv.toLeft f g

/-- Plücker identity expressing `W(conj f, g)(b)` via generalized boundary values. -/
theorem wronskianConjRight_eq_bcVal {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) (f g : (slMaxOp h).domain) :
    wronskianConjRight h f g = conj (bcVal1Right h v₂ f) * bcVal2Right h v₁ g -
      conj (bcVal2Right h v₁ f) * bcVal1Right h v₂ g := by
  rw [wronskianConjRight_eq, bcVal1Right_def, bcVal2Right_def]
  exact abstract_plucker (slMaxConj h) (wronskianRight h) (wronskianRight_swap h)
    (wronskianRight_conj h) (slMaxConj_slMaxConj h) (wronskianRight_plucker h)
    ((wronskianConjRight_eq h v₁ v₂).symm.trans hv.2.1)
    ((wronskianConjRight_eq h v₁ v₁).symm.trans hv.2.2.2.1)
    ((wronskianConjRight_eq h v₂ v₂).symm.trans hv.2.2.2.2.2) f g

private lemma bcVal_on_conj_frame_left {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLLeftBoundaryFrame h v₁ v₂) :
    bcVal1Left h v₂ (slMaxConj h v₁) = 1 ∧ bcVal1Left h v₂ (slMaxConj h v₂) = 0 ∧
      bcVal2Left h v₁ (slMaxConj h v₁) = 0 ∧ bcVal2Left h v₁ (slMaxConj h v₂) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bcVal1Left_def, wronskianLeft_swap, neg_neg, ← wronskianConjLeft_eq]; exact hv.1
  · rw [bcVal1Left_def, wronskianLeft_swap, neg_neg, ← wronskianConjLeft_eq]; exact hv.2.2
  · rw [bcVal2Left_def, wronskianLeft_swap, ← wronskianConjLeft_eq, hv.2.1, neg_zero]
  · rw [bcVal2Left_def]
    have hc := wronskianLeft_conj h (slMaxConj h v₁) v₂
    rwa [slMaxConj_slMaxConj, ← wronskianConjLeft_eq, hv.1, map_one] at hc

private lemma bcVal_on_conj_frame_right {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) :
    bcVal1Right h v₂ (slMaxConj h v₁) = 1 ∧ bcVal1Right h v₂ (slMaxConj h v₂) = 0 ∧
      bcVal2Right h v₁ (slMaxConj h v₁) = 0 ∧ bcVal2Right h v₁ (slMaxConj h v₂) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bcVal1Right_def, wronskianRight_swap, neg_neg, ← wronskianConjRight_eq]; exact hv.2.1
  · rw [bcVal1Right_def, wronskianRight_swap, neg_neg, ← wronskianConjRight_eq]
    exact hv.2.2.2.2.2
  · rw [bcVal2Right_def, wronskianRight_swap, ← wronskianConjRight_eq, hv.2.2.2.1, neg_zero]
  · rw [bcVal2Right_def]
    have hc := wronskianRight_conj h (slMaxConj h v₁) v₂
    rwa [slMaxConj_slMaxConj, ← wronskianConjRight_eq, hv.2.1, map_one] at hc

private lemma memLp_subinterval_left' (h : Hypothesis2_1 a b p q r) {c : ℝ}
    (hc : c ∈ openInterval a b) {f : ℝ → ℂ} (hf : MemLp f 2 (slMeasure a b r)) :
    MemLp f 2 (slMeasure a c r) := by
  have hsub : openInterval a (c : EReal) ⊆ openInterval a b := fun _ hx ↦ ⟨hx.1, hx.2.trans hc.2⟩
  obtain ⟨hm, hi⟩ := (memLp_slMeasure_iff_integrableOn h).mp hf
  rw [memLp_slMeasure_iff_integrableOn (h.mono hc.1 le_rfl hc.2.le)]
  exact ⟨hm.mono_set hsub, hi.mono_set hsub⟩

private lemma memLp_subinterval_right' (h : Hypothesis2_1 a b p q r) {d : ℝ}
    (hd : d ∈ openInterval a b) {f : ℝ → ℂ} (hf : MemLp f 2 (slMeasure a b r)) :
    MemLp f 2 (slMeasure d b r) := by
  have hsub : openInterval (d : EReal) b ⊆ openInterval a b := fun _ hx ↦ ⟨hd.1.trans hx.1, hx.2⟩
  obtain ⟨hm, hi⟩ := (memLp_slMeasure_iff_integrableOn h).mp hf
  rw [memLp_slMeasure_iff_integrableOn (h.mono hd.2 hd.1.le le_rfl)]
  exact ⟨hm.mono_set hsub, hi.mono_set hsub⟩

private lemma wronskianLeft_eq_of_eqOn {h : Hypothesis2_1 a b p q r} {v g f : (slMaxOp h).domain}
    {c : ℝ} (hc : c ∈ openInterval a b) (heq : ∀ x ∈ openInterval a b, x ≤ c →
      slMaxRep0 h g x = slMaxRep0 h f x ∧ slMaxRep1 h g x = slMaxRep1 h f x) :
    wronskianLeft h v g = wronskianLeft h v f := by
  refine wronskianLeft_eq_of (tendsto_wronskianLeft h v f) ?_
  filter_upwards [openInterval_mem_rightFilter hc.1] with x hx
  have hxf := heq x ⟨hx.1, hx.2.trans hc.2⟩ (EReal.coe_lt_coe_iff.mp hx.2).le
  simp only [slWronskian_apply, hxf.1, hxf.2]

private lemma wronskianRight_eq_of_eqOn {h : Hypothesis2_1 a b p q r} {v g f : (slMaxOp h).domain}
    {d : ℝ} (hd : d ∈ openInterval a b) (heq : ∀ x ∈ openInterval a b, d ≤ x →
      slMaxRep0 h g x = slMaxRep0 h f x ∧ slMaxRep1 h g x = slMaxRep1 h f x) :
    wronskianRight h v g = wronskianRight h v f := by
  refine wronskianRight_eq_of (tendsto_wronskianRight h v f) ?_
  filter_upwards [openInterval_mem_leftFilter hd.2] with x hx
  have hxf := heq x ⟨hd.1.trans hx.1, hx.2⟩ (EReal.coe_lt_coe_iff.mp hx.1).le
  simp only [slWronskian_apply, hxf.1, hxf.2]

/-- Naimark surjectivity of the four generalized boundary values onto `ℂ × ℂ × ℂ × ℂ`. -/
theorem surjective_bcVal_four {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) (α₁ α₂ β₁ β₂ : ℂ) :
    ∃ g : (slMaxOp h).domain,
      bcVal1Left h v₂ g = α₁ ∧ bcVal2Left h v₁ g = α₂ ∧
        bcVal1Right h v₂ g = β₁ ∧ bcVal2Right h v₁ g = β₂ := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  obtain ⟨d, hd_cb⟩ := nonempty_openInterval hc.2
  have hd : d ∈ openInterval a b := ⟨hc.1.trans hd_cb.1, hd_cb.2⟩
  let fL : (slMaxOp h).domain := α₁ • slMaxConj h v₁ + α₂ • slMaxConj h v₂
  let fR : (slMaxOp h).domain := β₁ • slMaxConj h v₁ + β₂ • slMaxConj h v₂
  obtain ⟨g, hgL, hgR⟩ := exists_slMaxOp_patch h hc hd (EReal.coe_lt_coe_iff.mp hd_cb.1)
    (isSLQuasiSol_slMaxRep h fL)
    (memLp_subinterval_left' h hc ((Lp.memLp (fL : SLHilbert a b r)).ae_eq
      (slMaxRep0_ae_eq h fL).symm))
    (memLp_subinterval_left' h hc (Lp.memLp (slMaxOp h fL))) (isSLQuasiSol_slMaxRep h fR)
    (memLp_subinterval_right' h hd ((Lp.memLp (fR : SLHilbert a b r)).ae_eq
      (slMaxRep0_ae_eq h fR).symm))
    (memLp_subinterval_right' h hd (Lp.memLp (slMaxOp h fR)))
  obtain ⟨hL11, hL12, hL21, hL22⟩ := bcVal_on_conj_frame_left hv.toLeft
  obtain ⟨hR11, hR12, hR21, hR22⟩ := bcVal_on_conj_frame_right hv
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [bcVal1Left_def, wronskianLeft_eq_of_eqOn hc hgL]; change bcVal1Left h v₂ fL = α₁
    simp only [fL, bcVal1Left_add, bcVal1Left_smul, hL11, hL12, mul_one, mul_zero, add_zero]
  · rw [bcVal2Left_def, wronskianLeft_eq_of_eqOn hc hgL]; change bcVal2Left h v₁ fL = α₂
    simp only [fL, bcVal2Left_add, bcVal2Left_smul, hL21, hL22, mul_zero, mul_one, zero_add]
  · rw [bcVal1Right_def, wronskianRight_eq_of_eqOn hd hgR]; change bcVal1Right h v₂ fR = β₁
    simp only [fR, bcVal1Right_add, bcVal1Right_smul, hR11, hR12, mul_one, mul_zero, add_zero]
  · rw [bcVal2Right_def, wronskianRight_eq_of_eqOn hd hgR]; change bcVal2Right h v₁ fR = β₂
    simp only [fR, bcVal2Right_add, bcVal2Right_smul, hR21, hR22, mul_zero, mul_one, zero_add]

/-- Left-endpoint surjectivity onto `ℂ × ℂ` for any left boundary frame. -/
theorem surjective_bcVal_two_left {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLLeftBoundaryFrame h v₁ v₂) (α₁ α₂ : ℂ) :
    ∃ g : (slMaxOp h).domain, bcVal1Left h v₂ g = α₁ ∧ bcVal2Left h v₁ g = α₂ := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt; obtain ⟨d, hd_cb⟩ := nonempty_openInterval hc.2
  let fL : (slMaxOp h).domain := α₁ • slMaxConj h v₁ + α₂ • slMaxConj h v₂
  obtain ⟨g, hgL, _⟩ := exists_slMaxOp_cutoff_right h fL hc ⟨hc.1.trans hd_cb.1, hd_cb.2⟩
    (EReal.coe_lt_coe_iff.mp hd_cb.1)
  obtain ⟨h11, h12, h21, h22⟩ := bcVal_on_conj_frame_left hv
  refine ⟨g, ?_, ?_⟩
  · rw [bcVal1Left_def, wronskianLeft_eq_of_eqOn hc hgL]; change bcVal1Left h v₂ fL = α₁
    simp only [fL, bcVal1Left_add, bcVal1Left_smul, h11, h12, mul_one, mul_zero, add_zero]
  · rw [bcVal2Left_def, wronskianLeft_eq_of_eqOn hc hgL]; change bcVal2Left h v₁ fL = α₂
    simp only [fL, bcVal2Left_add, bcVal2Left_smul, h21, h22, mul_zero, mul_one, zero_add]

end GeneralizedBoundaryValues

/-! ### 3. Boundary-Value Characterizations of `dom(T_min)` -/

section MinimalDomainCharacterization

variable {a b : EReal} {p q r : ℝ → ℝ}

private lemma mem_slMinOp_domain_iff_wronskian {h : Hypothesis2_1 a b p q r}
    (g : (slMaxOp h).domain) :
    (g : SLHilbert a b r) ∈ (slMinOp h).domain ↔
      ∀ f : (slMaxOp h).domain, wronskianConjRight h f g - wronskianConjLeft h f g = 0 := by
  have hd_max : Dense ((slMaxOp h).domain : Set (SLHilbert a b r)) :=
    (dense_slMinOp_domain h).mono (slMinOp_le_slMaxOp h).1
  constructor
  · intro hg_min f
    have hg_adj : (g : SLHilbert a b r) ∈ (slMaxOp h)†.domain := (adjoint_slMaxOp h).symm ▸ hg_min
    have hpair := LinearPMap.adjoint_isFormalAdjoint hd_max ⟨g.1, hg_adj⟩ f
    rw [(LinearPMap.ext_iff.mp (adjoint_slMaxOp h)).2 (x := g.1) (hf := hg_adj) (hg := hg_min),
      (slMinOp_le_slMaxOp h).2 (x := ⟨g.1, hg_min⟩) (y := g) rfl] at hpair
    have hconj := congrArg conj hpair; rw [inner_conj_symm, inner_conj_symm] at hconj
    rw [← slMaxOp_green_formula h f g, ← hconj, sub_self]
  · intro horth
    refine (adjoint_slMaxOp h) ▸
      LinearPMap.mem_adjoint_domain_of_exists (g : SLHilbert a b r) ⟨slMaxOp h g, fun f ↦ ?_⟩
    have hgr := slMaxOp_green_formula h f g; rw [horth f, sub_eq_zero] at hgr
    have hconj := congrArg conj hgr; rwa [inner_conj_symm, inner_conj_symm, eq_comm] at hconj

/-- Generalized boundary-value characterization of `dom(T_min)` in the two-limit-circle case
for elements already in `dom(T_max)`. -/
theorem mem_slMinOp_domain_iff_bcVal_eq_zero_of_mem {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) (g : (slMaxOp h).domain) :
    (g : SLHilbert a b r) ∈ (slMinOp h).domain ↔
      bcVal1Left h v₂ g = 0 ∧ bcVal2Left h v₁ g = 0 ∧
        bcVal1Right h v₂ g = 0 ∧ bcVal2Right h v₁ g = 0 := by
  rw [mem_slMinOp_domain_iff_wronskian g]
  constructor
  · intro h_van
    have test (α₁ α₂ β₁ β₂ : ℂ) :
        conj β₁ * bcVal2Right h v₁ g - conj β₂ * bcVal1Right h v₂ g -
          (conj α₁ * bcVal2Left h v₁ g - conj α₂ * bcVal1Left h v₂ g) = 0 := by
      obtain ⟨f, hf1, hf2, hf3, hf4⟩ := surjective_bcVal_four hv α₁ α₂ β₁ β₂
      have h0 := h_van f
      rwa [wronskianConjLeft_eq_bcVal hv f g, wronskianConjRight_eq_bcVal hv f g,
        hf1, hf2, hf3, hf4] at h0
    refine ⟨by simpa using test 0 1 0 0, ?_, ?_, by simpa using test 0 0 1 0⟩
    · have ht := test 1 0 0 0; simpa using ht
    · have ht := test 0 0 0 1; simpa using ht
  · rintro ⟨hL1, hL2, hR1, hR2⟩ f
    rw [wronskianConjRight_eq_bcVal hv f g, wronskianConjLeft_eq_bcVal hv f g,
      hL1, hL2, hR1, hR2]; ring

/-- Generalized boundary-value characterization of `dom(T_min)` in the two-limit-circle case. -/
theorem mem_slMinOp_domain_iff_bcVal_eq_zero {h : Hypothesis2_1 a b p q r}
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂) (g : SLHilbert a b r) :
    g ∈ (slMinOp h).domain ↔
      ∃ hg : g ∈ (slMaxOp h).domain,
        bcVal1Left h v₂ ⟨g, hg⟩ = 0 ∧ bcVal2Left h v₁ ⟨g, hg⟩ = 0 ∧
          bcVal1Right h v₂ ⟨g, hg⟩ = 0 ∧ bcVal2Right h v₁ ⟨g, hg⟩ = 0 :=
  ⟨fun hg_min ↦ ⟨(slMinOp_le_slMaxOp h).1 hg_min,
    (mem_slMinOp_domain_iff_bcVal_eq_zero_of_mem hv _).mp hg_min⟩,
  fun ⟨hg, hbc⟩ ↦ (mem_slMinOp_domain_iff_bcVal_eq_zero_of_mem hv ⟨g, hg⟩).mpr hbc⟩

/-- Boundary-value characterization of `dom(T_min)` in the left-LC / right-LP case for
elements of `dom(T_max)`. -/
theorem mem_slMinOp_domain_iff_oneLC_bcVal_eq_zero_of_mem {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLLeftBoundaryFrame h v₁ v₂) (g : (slMaxOp h).domain) :
    (g : SLHilbert a b r) ∈ (slMinOp h).domain ↔
      bcVal1Left h v₂ g = 0 ∧ bcVal2Left h v₁ g = 0 := by
  rw [mem_slMinOp_domain_iff_wronskian g]
  constructor
  · intro h_van
    have test (α₁ α₂ : ℂ) :
        -(conj α₁ * bcVal2Left h v₁ g - conj α₂ * bcVal1Left h v₂ g) = 0 := by
      obtain ⟨f, hf1, hf2⟩ := surjective_bcVal_two_left hv α₁ α₂; have h0 := h_van f
      rwa [wronskianConjRight_eq_zero_of_isLimitPointAtRight h hLP f g, zero_sub,
        wronskianConjLeft_eq_bcVal_of_leftFrame hv f g, hf1, hf2] at h0
    refine ⟨by simpa using test 0 1, ?_⟩; have ht := test 1 0; simpa using ht
  · rintro ⟨hL1, hL2⟩ f
    rw [wronskianConjRight_eq_zero_of_isLimitPointAtRight h hLP f g,
      wronskianConjLeft_eq_bcVal_of_leftFrame hv f g, hL1, hL2]; ring

/-- Boundary-value characterization of `dom(T_min)` in the left-LC / right-LP case. -/
theorem mem_slMinOp_domain_iff_oneLC_bcVal_eq_zero {h : Hypothesis2_1 a b p q r}
    (hLP : IsLimitPointAtRight a b p q r) {v₁ v₂ : (slMaxOp h).domain}
    (hv : IsSLLeftBoundaryFrame h v₁ v₂) (g : SLHilbert a b r) :
    g ∈ (slMinOp h).domain ↔
      ∃ hg : g ∈ (slMaxOp h).domain,
        bcVal1Left h v₂ ⟨g, hg⟩ = 0 ∧ bcVal2Left h v₁ ⟨g, hg⟩ = 0 :=
  ⟨fun hg_min ↦ ⟨(slMinOp_le_slMaxOp h).1 hg_min,
    (mem_slMinOp_domain_iff_oneLC_bcVal_eq_zero_of_mem hLP hv _).mp hg_min⟩,
  fun ⟨hg, hbc⟩ ↦ (mem_slMinOp_domain_iff_oneLC_bcVal_eq_zero_of_mem hLP hv ⟨g, hg⟩).mpr hbc⟩

end MinimalDomainCharacterization

end Papers.arxiv_2110_15913

end
