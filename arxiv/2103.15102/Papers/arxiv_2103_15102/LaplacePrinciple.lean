module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kupper, José Miguel Zapata, "Weakly
   maxitive set functions and their possibility distributions", arXiv:2103.15102,
   https://arxiv.org/abs/2103.15102. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Order.Nachbin
public import Papers.arxiv_2103_15102.MaxitiveBounds

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# A Laplace Principle for Maxitive Integrals

This module formalizes Section 5 of Michael Kupper and José Miguel Zapata, *Weakly maxitive set
functions and their possibility distributions* (`arXiv:2103.15102`), under standard Lean axioms
(Remark 5.7 is formalized in `Papers/arxiv_2103_15102/PreorderedGroups.lean`).

## Main declarations and source correspondence (`main.tex`, lines 608–779)

- Separation inclusion: `exists_basis_closure_upperClosure_subset`.
- Minimal rate representation: `minimalRate_eq_iSup_isIncContBdd`,
  `neg_minimalRate_eq_iInf_closure_nhds`, `minimalRate_characterization`.
- Properness (`main.tex:677–678`): `iInf_eq_zero_of_satisfiesMLDP`,
  `exists_ne_top_of_satisfiesMLDP`, `iInf_eq_zero_of_satisfiesMLP`,
  `exists_ne_top_of_satisfiesMLP`.
- Increasing lsc envelopes (`main.tex:680–684`): `incLscEnvelope_le`, `monotone_incLscEnvelope`,
  `lowerSemicontinuous_incLscEnvelope`, `le_incLscEnvelope_of_isIncLsc`,
  `le_incLscEnvelope_of_monotone_lowerSemicontinuous`, `rateIncLscEnvelope_coe`,
  `rateIncLscEnvelope_le`, `monotone_rateIncLscEnvelope`,
  `lowerSemicontinuous_rateIncLscEnvelope`,
  `le_rateIncLscEnvelope_of_monotone_lowerSemicontinuous`, `rateIncLscEnvelope_eq_self`.
- Uniqueness: `rateIncLscEnvelope_le_minimalRate_of_upper`,
  `minimalRate_le_rateIncLscEnvelope_of_lower`, `eq_minimalRate_of_satisfiesMLDP`.
- Equivalence of mLP and mLDP (`main.tex:721–779`):
  `satisfiesMLP_iff_satisfiesMLDP_of_normallyOrdered`,
  `eq_minimalRate_of_satisfiesMLP_of_normallyOrdered`,
  `satisfiesMLP_iff_satisfiesMLDP_of_compactSublevel`,
  `eq_minimalRate_of_satisfiesMLP_of_compactSublevel`, `satisfiesMLP_iff_satisfiesMLDP`.

## Formalization Notes

None in Section 5.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2103_15102

section SeparationInclusion

variable {E : Type*} [TopologicalSpace E] [Preorder E]

/-- Lemma 5.2: under `HasBasisUpperLower` and `HasMonotoneSeparation`,
for any open upper set `O` and `x ∈ O`, there exists a basic open neighborhood `V ∈ U` of `x` with
`closure (upperClosure V) ⊆ O`. -/
theorem exists_basis_closure_upperClosure_subset {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hsep : HasMonotoneSeparation E) {O : Set E} (hO : IsOpenUpper O) {x : E} (hxO : x ∈ O) :
    ∃ V ∈ U, x ∈ V ∧ closure (upperClosure V : Set E) ⊆ O := by
  have hOc : IsClosedLower Oᶜ := isOpenUpper_iff_compl_isClosedLower.mp hO
  have hxOc : x ∉ Oᶜ := notMem_compl_iff.mpr hxO
  obtain ⟨f, hf_cont, hf_mono, _, hf_zero, hf_x⟩ := hsep.sep_closedLower hOc hxOc
  have hopen : IsOpen {z : E | (1 / 2 : ℝ) < f z} := isOpen_Ioi.preimage hf_cont
  have hxmem : x ∈ {z : E | (1 / 2 : ℝ) < f z} := by
    change (1 / 2 : ℝ) < f x
    rw [hf_x]
    norm_num
  rcases hU.isBasis.mem_nhds_iff.mp (hopen.mem_nhds hxmem) with ⟨V, hVU, hxV, hVsub⟩
  have hup_sub : (upperClosure V : Set E) ⊆ {z : E | (1 / 2 : ℝ) ≤ f z} := by
    intro y hy
    rcases mem_upperClosure.mp hy with ⟨v, hvV, hvy⟩
    exact le_of_lt (lt_of_lt_of_le (hVsub hvV) (hf_mono hvy))
  have hclosed : IsClosed {z : E | (1 / 2 : ℝ) ≤ f z} := isClosed_Ici.preimage hf_cont
  have hcl_sub : closure (upperClosure V : Set E) ⊆ {z : E | (1 / 2 : ℝ) ≤ f z} :=
    hclosed.closure_subset_iff.mpr hup_sub
  refine ⟨V, hVU, hxV, hcl_sub.trans fun z hz ↦ by_contra fun hzO ↦ ?_⟩
  have hfz : f z = 0 := hf_zero z (mem_compl hzO)
  change (1 / 2 : ℝ) ≤ f z at hz
  linarith

end SeparationInclusion

section RateRepresentation

variable {E : Type*} [TopologicalSpace E] [Preorder E]

omit [TopologicalSpace E] [Preorder E] in
private lemma ereal_coe_sub_le_of_le {a : ℝ} {b c : EReal} (h : (a : EReal) - c ≤ b) :
    (a : EReal) - b ≤ c := by
  cases b with
  | top => simp
  | bot => cases c <;> simp_all [sub_eq_add_neg]
  | coe r =>
    cases c with
    | top => simp
    | bot => simp [sub_eq_add_neg] at h
    | coe s =>
      simp only [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at h ⊢
      linarith

/-- Lemma 5.3 (second neighborhood formula): under
`HasBasisUpperLower` and `HasMonotoneSeparation`,
$-I_{\min}(x) = \inf_{V \in \mathcal{U}_x} J_{\mathrm{cl}({\uparrow}V)}$. -/
theorem neg_minimalRate_eq_iInf_closure_nhds (J : Concentration E) {U : Set (Set E)}
    (hU : HasBasisUpperLower U) (hsep : HasMonotoneSeparation E) (x : E) :
    -((minimalRate J x : ℝ≥0∞) : EReal) =
      ⨅ (V ∈ U) (_ : x ∈ V), J (closure (upperClosure V : Set E)) := by
  rw [neg_minimalRate_eq_iInf_nhds J hU x]
  apply le_antisymm
  · refine le_iInf fun V ↦ le_iInf fun hVU ↦ le_iInf fun hxV ↦ ?_
    have hV_open : IsOpenUpper (upperClosure V : Set E) :=
      hU.isOpenUpper_upperClosure (hU.isBasis.isOpen hVU)
    have hV_cl : IsClosedUpper (closure (upperClosure V : Set E)) :=
      isClosedUpper_iff.mpr ⟨isClosed_closure, hU.isUpperSet_closure (isUpperSet_upperClosure V)⟩
    exact (iInf_le_of_le V (iInf_le_of_le hVU (iInf_le _ hxV))).trans
      (J.mono hV_open.isOpenOrClosedUpper hV_cl.isOpenOrClosedUpper subset_closure)
  · refine le_iInf fun W ↦ le_iInf fun hWU ↦ le_iInf fun hxW ↦ ?_
    have hW_open : IsOpenUpper (upperClosure W : Set E) :=
      hU.isOpenUpper_upperClosure (hU.isBasis.isOpen hWU)
    obtain ⟨V, hVU, hxV, hclV⟩ :=
      exists_basis_closure_upperClosure_subset hU hsep hW_open (subset_upperClosure hxW)
    have hV_cl : IsClosedUpper (closure (upperClosure V : Set E)) :=
      isClosedUpper_iff.mpr ⟨isClosed_closure, hU.isUpperSet_closure (isUpperSet_upperClosure V)⟩
    exact (iInf_le_of_le V (iInf_le_of_le hVU (iInf_le _ hxV))).trans
      (J.mono hV_cl.isOpenOrClosedUpper hW_open.isOpenOrClosedUpper hclV)

/-- Lemma 5.3 (bounded continuous representation): under
`HasBasisUpperLower` and `HasMonotoneSeparation`,
$I_{\min}(x) = \sup_{f \in C_b^\uparrow} \{f(x) - \phi_J(f)\}$. -/
theorem minimalRate_eq_iSup_isIncContBdd (J : Concentration E) {U : Set (Set E)}
    (hU : HasBasisUpperLower U) (hsep : HasMonotoneSeparation E) (x : E) :
    ((minimalRate J x : ℝ≥0∞) : EReal) =
      ⨆ (f : E → ℝ) (_ : IsIncContBdd f),
        (f x : EReal) - maxitiveIntegral J (fun z ↦ (f z : EReal)) := by
  set S : EReal :=
    ⨆ (f : E → ℝ) (_ : IsIncContBdd f),
      (f x : EReal) - maxitiveIntegral J (fun z ↦ (f z : EReal))
  apply le_antisymm
  · suffices h : -S ≤ -((minimalRate J x : ℝ≥0∞) : EReal) from EReal.neg_le_neg_iff.mp h
    rw [neg_minimalRate_eq_iInf_nhds J hU x]
    refine le_iInf fun V ↦ le_iInf fun hVU ↦ le_iInf fun hxV ↦ ?_
    set A : Set E := (upperClosure V : Set E)
    have hA_open : IsOpenUpper A := hU.isOpenUpper_upperClosure (hU.isBasis.isOpen hVU)
    have hAc : IsClosedLower Aᶜ := isOpenUpper_iff_compl_isClosedLower.mp hA_open
    have hxAc : x ∉ Aᶜ := notMem_compl_iff.mpr (subset_upperClosure hxV)
    obtain ⟨g, hg_cont, hg_mono, hg_Icc, hg_zero, hg_x⟩ := hsep.sep_closedLower hAc hxAc
    rw [concentration_eq_iInf_maxitiveIntegral_constNegIndicator J hA_open.isOpenOrClosedUpper]
    refine le_iInf fun r ↦ le_iInf fun hr ↦ ?_
    set f : E → ℝ := fun z ↦ r * (1 - g z)
    have hf_cb : IsIncContBdd f := by
      rw [isIncContBdd_iff]
      refine ⟨fun y z hyz ↦ ?_, continuous_const.mul (continuous_const.sub hg_cont), r, 0,
        fun z ↦ ?_⟩
      · exact mul_le_mul_of_nonpos_left (sub_le_sub_left (hg_mono hyz) 1) (le_of_lt hr)
      · rcases hg_Icc z with ⟨hg0, hg1⟩
        exact ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg (le_of_lt hr) (sub_nonneg.mpr hg1)⟩
    have hfx : f x = 0 := by simp [f, hg_x]
    have hle : (fun z ↦ (f z : EReal)) ≤ constNegIndicator r A := fun z ↦ by
      by_cases hz : z ∈ A
      · rw [constNegIndicator_of_mem r hz]
        exact EReal.coe_le_coe_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hr) (sub_nonneg.mpr (hg_Icc z).2))
      · rw [constNegIndicator_of_notMem r hz]
        simp [f, hg_zero z (mem_compl hz)]
    have hphi : maxitiveIntegral J (fun z ↦ (f z : EReal)) ≤
        maxitiveIntegral J (constNegIndicator r A) :=
      maxitiveIntegral_mono J hf_cb.isIncLscBddAbove.isIncLsc.isIncLscOrUsc
        (hA_open.isIncLsc_constNegIndicator (le_of_lt hr)).isIncLscOrUsc hle
    have hS : -maxitiveIntegral J (constNegIndicator r A) ≤ S := by
      calc -maxitiveIntegral J (constNegIndicator r A)
          ≤ -maxitiveIntegral J (fun z ↦ (f z : EReal)) := EReal.neg_le_neg_iff.mpr hphi
        _ = (f x : EReal) - maxitiveIntegral J (fun z ↦ (f z : EReal)) := by
            rw [hfx, EReal.coe_zero, zero_sub]
        _ ≤ S := le_iSup_of_le f (le_iSup (fun _ : IsIncContBdd f ↦
            (f x : EReal) - maxitiveIntegral J (fun z ↦ (f z : EReal))) hf_cb)
    exact EReal.neg_le_of_neg_le hS
  · refine iSup_le fun f ↦ iSup_le fun hf ↦ ?_
    exact le_minimalRate_of_isIncLsc J hf.isIncLscBddAbove.isIncLsc x

/-- Lemma 5.3: under `HasBasisUpperLower` and
`HasMonotoneSeparation`, for any concentration `J` and `x : E`,
$I_{\min}(x) = \sup_{f \in C_b^\uparrow} \{f(x) - \phi_J(f)\}$ and
$-I_{\min}(x) = \inf_{V \in \mathcal{U}_x} J_{{\uparrow}V}
= \inf_{V \in \mathcal{U}_x} J_{\mathrm{cl}({\uparrow}V)}$. -/
theorem minimalRate_characterization (J : Concentration E) {U : Set (Set E)}
    (hU : HasBasisUpperLower U) (hsep : HasMonotoneSeparation E) (x : E) :
    (((minimalRate J x : ℝ≥0∞) : EReal) =
      ⨆ (f : E → ℝ) (_ : IsIncContBdd f),
        (f x : EReal) - maxitiveIntegral J (fun z ↦ (f z : EReal))) ∧
    (-((minimalRate J x : ℝ≥0∞) : EReal) =
      ⨅ (V ∈ U) (_ : x ∈ V), J (upperClosure V : Set E)) ∧
    (-((minimalRate J x : ℝ≥0∞) : EReal) =
      ⨅ (V ∈ U) (_ : x ∈ V), J (closure (upperClosure V : Set E))) :=
  ⟨minimalRate_eq_iSup_isIncContBdd J hU hsep x, neg_minimalRate_eq_iInf_nhds J hU x,
    neg_minimalRate_eq_iInf_closure_nhds J hU hsep x⟩

end RateRepresentation

section Properness

variable {E : Type*} [TopologicalSpace E] [Preorder E]

/-- Under the monotone large deviation principle, $\inf_{x \in E} I(x) = 0$. -/
theorem iInf_eq_zero_of_satisfiesMLDP {J : Concentration E} {I : E → ℝ≥0∞}
    (hMLDP : SatisfiesMLDP J I) : (⨅ x : E, I x) = 0 := by
  have hub := (satisfiesMLDP_iff.mp hMLDP).2 isClosedUpper_univ
  rw [J.apply_univ] at hub
  have hle : ((⨅ x ∈ (Set.univ : Set E), I x : ℝ≥0∞) : EReal) ≤ 0 := by
    simpa using EReal.neg_le_neg_iff.mpr hub
  rw [← EReal.coe_ennreal_zero, EReal.coe_ennreal_le_coe_ennreal_iff] at hle
  simpa using le_antisymm hle bot_le

/-- Any rate function satisfying the mLDP for a concentration `J` is proper, i.e., takes a finite
value at some point (`main.tex:677–678`). -/
theorem exists_ne_top_of_satisfiesMLDP {J : Concentration E} {I : E → ℝ≥0∞}
    (hMLDP : SatisfiesMLDP J I) : ∃ x : E, I x ≠ ⊤ := by
  by_contra htop
  push Not at htop
  have hinf := iInf_eq_zero_of_satisfiesMLDP hMLDP
  rw [iInf_eq_top.mpr htop] at hinf
  exact ENNReal.top_ne_zero hinf

/-- Under the monotone Laplace principle, $\inf_{x \in E} I(x) = 0$. -/
theorem iInf_eq_zero_of_satisfiesMLP {J : Concentration E} {I : E → ℝ≥0∞}
    (hMLP : SatisfiesMLP J I) : (⨅ x : E, I x) = 0 := by
  have h0 := (satisfiesMLP_iff.mp hMLP) (isIncContBdd_const (0 : ℝ))
  rw [maxitiveIntegral_const J 0, EReal.coe_zero] at h0
  by_contra hne
  have hpos : (0 : ℝ≥0∞) < ⨅ x : E, I x := pos_iff_ne_zero.mpr hne
  obtain ⟨c, hc0, hc_inf⟩ := exists_between hpos
  have hsup : (⨆ x : E, (0 : EReal) - (I x : EReal)) ≤ -((c : ℝ≥0∞) : EReal) := by
    refine iSup_le fun x ↦ ?_
    rw [zero_sub, EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact le_trans (le_of_lt hc_inf) (iInf_le I x)
  rw [← h0] at hsup
  have hc_le : ((c : ℝ≥0∞) : EReal) ≤ 0 := by simpa using EReal.le_neg_of_le_neg hsup
  rw [← EReal.coe_ennreal_zero, EReal.coe_ennreal_le_coe_ennreal_iff] at hc_le
  exact not_lt_of_ge hc_le hc0

/-- Any rate function satisfying the mLP for a concentration `J` is proper, i.e., takes a finite
value at some point (`main.tex:677–678`). -/
theorem exists_ne_top_of_satisfiesMLP {J : Concentration E} {I : E → ℝ≥0∞}
    (hMLP : SatisfiesMLP J I) : ∃ x : E, I x ≠ ⊤ := by
  by_contra htop
  push Not at htop
  have hinf := iInf_eq_zero_of_satisfiesMLP hMLP
  rw [iInf_eq_top.mpr htop] at hinf
  exact ENNReal.top_ne_zero hinf

end Properness

section Envelopes

variable {E : Type*} [TopologicalSpace E] [Preorder E]

/-- Pointwise upper bound $f^\uparrow \le f$ (`main.tex:684`). -/
theorem incLscEnvelope_le (f : E → EReal) (x : E) : incLscEnvelope f x ≤ f x := by
  rw [incLscEnvelope_def]
  exact iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hgf ↦ hgf x

/-- The envelope $f^\uparrow$ is increasing (`main.tex:684`). -/
theorem monotone_incLscEnvelope (f : E → EReal) : Monotone (incLscEnvelope f) := by
  intro x y hxy
  rw [incLscEnvelope_def, incLscEnvelope_def]
  exact iSup_le fun g ↦ iSup_le fun hg ↦ iSup_le fun hgf ↦
    le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le hgf ((isIncLsc_iff.mp hg).1 hxy)))

/-- The envelope $f^\uparrow$ is lower semicontinuous (`main.tex:684`). -/
theorem lowerSemicontinuous_incLscEnvelope (f : E → EReal) :
    LowerSemicontinuous (incLscEnvelope f) := by
  have heq : incLscEnvelope f =
      fun x ↦ ⨆ p : {h : E → EReal // IsIncLsc h ∧ h ≤ f}, p.1 x := by
    ext x
    rw [incLscEnvelope_def]
    refine le_antisymm
      (iSup_le fun h ↦ iSup_le fun hh ↦ iSup_le fun hhf ↦
        le_iSup (fun p : {h : E → EReal // IsIncLsc h ∧ h ≤ f} ↦ p.1 x) ⟨h, hh, hhf⟩)
      (iSup_le fun p ↦ le_iSup_of_le p.1 (le_iSup_of_le p.2.1
        (le_iSup (fun _ : p.1 ≤ f ↦ p.1 x) p.2.2)))
  rw [heq]
  exact lowerSemicontinuous_iSup fun p ↦ (isIncLsc_iff.mp p.2.1).2.1

/-- Any $g \in L^\uparrow$ with $g \le f$ satisfies $g \le f^\uparrow$. -/
theorem le_incLscEnvelope_of_isIncLsc {f g : E → EReal} (hg : IsIncLsc g) (hgf : g ≤ f) (x : E) :
    g x ≤ incLscEnvelope f x := by
  rw [incLscEnvelope_def]
  exact le_iSup_of_le g (le_iSup_of_le hg (le_iSup (fun _ : g ≤ f ↦ g x) hgf))

/-- Maximality of $f^\uparrow$ among all increasing lower semicontinuous functions
$g : E \to [-\infty, \infty]$ with $g \le f$, including those taking $+\infty$
(`main.tex:684`). -/
theorem le_incLscEnvelope_of_monotone_lowerSemicontinuous {f g : E → EReal}
    (hg_mono : Monotone g) (hg_lsc : LowerSemicontinuous g) (hgf : g ≤ f) (x : E) :
    g x ≤ incLscEnvelope f x := by
  have htrunc : ∀ N : ℕ, min (g x) (N : EReal) ≤ incLscEnvelope f x := fun N ↦ by
    have hgN : IsIncLsc (fun y ↦ min (g y) (N : EReal)) :=
      isIncLsc_iff.mpr ⟨fun _ _ hab ↦ min_le_min (hg_mono hab) le_rfl,
        hg_lsc.inf lowerSemicontinuous_const,
        fun _ ↦ ne_of_lt (lt_of_le_of_lt inf_le_right (EReal.coe_lt_top N))⟩
    exact le_incLscEnvelope_of_isIncLsc hgN (fun y ↦ min_le_of_left_le (hgf y)) x
  have hsup : g x = ⨆ N : ℕ, min (g x) (N : EReal) := by
    apply le_antisymm
    · cases hgx : g x with
      | bot => exact bot_le
      | coe r =>
        obtain ⟨N, hN⟩ := exists_nat_ge r
        exact (le_min le_rfl (EReal.coe_le_coe_iff.mpr hN)).trans
          (le_iSup (fun n : ℕ ↦ min (r : EReal) (n : EReal)) N)
      | top =>
        have htop : (⊤ : EReal) ≤ ⨆ N : ℕ, (N : EReal) := by
          cases hS : (⨆ N : ℕ, (N : EReal)) with
          | top => exact le_rfl
          | bot =>
            have h0 := le_iSup (fun N : ℕ ↦ (N : EReal)) 0
            rw [hS] at h0; exact absurd h0 (not_le.mpr (EReal.bot_lt_coe _))
          | coe r =>
            obtain ⟨N, hN⟩ := exists_nat_gt r
            have h0 : ((N : ℝ) : EReal) ≤ (r : EReal) := by
              have h1 := le_iSup (fun n : ℕ ↦ (n : EReal)) N
              rw [hS] at h1; simpa using h1
            rw [EReal.coe_le_coe_iff] at h0; linarith
        simpa using htop
    · exact iSup_le fun N ↦ min_le_left _ _
  rw [hsup]; exact iSup_le htrunc

private lemma zero_le_incLscEnvelope_coe (I : E → ℝ≥0∞) (x : E) :
    0 ≤ incLscEnvelope (fun y ↦ (I y : EReal)) x :=
  le_incLscEnvelope_of_isIncLsc (isIncLsc_const 0) (fun y ↦ EReal.coe_ennreal_nonneg (I y)) x

/-- Coercion of `rateIncLscEnvelope I x` to `EReal` equals `incLscEnvelope (I ·) x`. -/
lemma rateIncLscEnvelope_coe (I : E → ℝ≥0∞) (x : E) :
    ((rateIncLscEnvelope I x : ℝ≥0∞) : EReal) = incLscEnvelope (fun y ↦ (I y : EReal)) x := by
  rw [rateIncLscEnvelope_def]
  exact EReal.coe_toENNReal (zero_le_incLscEnvelope_coe I x)

/-- Pointwise upper bound $I^\uparrow \le I$. -/
theorem rateIncLscEnvelope_le (I : E → ℝ≥0∞) (x : E) : rateIncLscEnvelope I x ≤ I x := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, rateIncLscEnvelope_coe]
  exact incLscEnvelope_le (fun y ↦ (I y : EReal)) x

/-- The rate-function envelope $I^\uparrow$ is increasing. -/
theorem monotone_rateIncLscEnvelope (I : E → ℝ≥0∞) : Monotone (rateIncLscEnvelope I) := by
  intro x y hxy
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, rateIncLscEnvelope_coe, rateIncLscEnvelope_coe]
  exact monotone_incLscEnvelope (fun z ↦ (I z : EReal)) hxy

/-- The rate-function envelope $I^\uparrow$ is lower semicontinuous. -/
theorem lowerSemicontinuous_rateIncLscEnvelope (I : E → ℝ≥0∞) :
    LowerSemicontinuous (rateIncLscEnvelope I) := by
  refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun c ↦ ?_
  change IsOpen {x : E | c < rateIncLscEnvelope I x}
  have hset : {x : E | c < rateIncLscEnvelope I x} =
      {x : E | (c : EReal) < incLscEnvelope (fun y ↦ (I y : EReal)) x} := by
    ext x; change c < rateIncLscEnvelope I x ↔
      (c : EReal) < incLscEnvelope (fun y ↦ (I y : EReal)) x
    rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, rateIncLscEnvelope_coe]
  rw [hset]
  exact (lowerSemicontinuous_incLscEnvelope (fun y ↦ (I y : EReal))).isOpen_preimage (c : EReal)

/-- Maximality of $I^\uparrow$ among all increasing lower semicontinuous rate functions
$G : E \to [0, \infty]$ satisfying $G \le I$. -/
theorem le_rateIncLscEnvelope_of_monotone_lowerSemicontinuous {I G : E → ℝ≥0∞}
    (hG_mono : Monotone G) (hG_lsc : LowerSemicontinuous G) (hGI : G ≤ I) (x : E) :
    G x ≤ rateIncLscEnvelope I x := by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, rateIncLscEnvelope_coe]
  have hmono' : Monotone (fun y ↦ (G y : EReal)) := fun _ _ hab ↦
    EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hG_mono hab)
  have hlsc' : LowerSemicontinuous (fun y ↦ (G y : EReal)) := by
    refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun y ↦ ?_
    change IsOpen {z : E | y < (G z : EReal)}
    cases y with
    | top =>
      rw [show {z : E | (⊤ : EReal) < (G z : EReal)} = ∅ by ext z; simp]; exact isOpen_empty
    | bot =>
      rw [show {z : E | (⊥ : EReal) < (G z : EReal)} = Set.univ by ext z; simp]; exact isOpen_univ
    | coe r =>
      by_cases hr : r < 0
      · have hset : {z : E | (r : EReal) < (G z : EReal)} = Set.univ := by
          ext z; change (r : EReal) < (G z : EReal) ↔ True
          exact iff_true_intro
            (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hr) (EReal.coe_ennreal_nonneg (G z)))
        rw [hset]; exact isOpen_univ
      · push Not at hr
        have hset : {z : E | (r : EReal) < (G z : EReal)} = {z : E | ENNReal.ofReal r < G z} := by
          ext z; change (r : EReal) < (G z : EReal) ↔ ENNReal.ofReal r < G z
          have hr_eq : (r : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
          rw [hr_eq, EReal.coe_ennreal_lt_coe_ennreal_iff]
        rw [hset]; exact hG_lsc.isOpen_preimage (ENNReal.ofReal r)
  exact le_incLscEnvelope_of_monotone_lowerSemicontinuous hmono' hlsc'
    (fun y ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hGI y)) x

/-- If $I : E \to [0, \infty]$ is already increasing and lower semicontinuous, then
$I^\uparrow = I$ (`main.tex:716`). -/
theorem rateIncLscEnvelope_eq_self {I : E → ℝ≥0∞} (hI_mono : Monotone I)
    (hI_lsc : LowerSemicontinuous I) : rateIncLscEnvelope I = I :=
  funext fun x ↦ le_antisymm (rateIncLscEnvelope_le I x)
    (le_rateIncLscEnvelope_of_monotone_lowerSemicontinuous hI_mono hI_lsc le_rfl x)

end Envelopes

section UniquenessRate

variable {E : Type*} [TopologicalSpace E] [Preorder E]

/-- Proposition 5.5(i): under `HasBasisUpperLower` and
`HasMonotoneSeparation`, if $J_C \le -\inf_{x \in C} I(x)$ for all $C \in \mathcal{C}^\uparrow$,
then $I^\uparrow \le I_{\min}$. -/
theorem rateIncLscEnvelope_le_minimalRate_of_upper {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hsep : HasMonotoneSeparation E) (J : Concentration E) (I : E → ℝ≥0∞)
    (hupper : ∀ ⦃C : Set E⦄, IsClosedUpper C → J C ≤ -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal)) :
    rateIncLscEnvelope I ≤ minimalRate J := by
  intro x
  by_contra hlt
  push Not at hlt
  obtain ⟨c, hc_min, hc_env⟩ := exists_between hlt
  set O : Set E := {y : E | c < rateIncLscEnvelope I y}
  have hO : IsOpenUpper O := by
    rw [isOpenUpper_iff]
    refine ⟨(lowerSemicontinuous_rateIncLscEnvelope I).isOpen_preimage c, fun a b hab ha ↦ ?_⟩
    exact lt_of_lt_of_le ha (monotone_rateIncLscEnvelope I hab)
  obtain ⟨V, hVU, hxV, hclV⟩ := exists_basis_closure_upperClosure_subset hU hsep hO hc_env
  set C : Set E := closure (upperClosure V : Set E)
  have hC : IsClosedUpper C :=
    isClosedUpper_iff.mpr ⟨isClosed_closure, hU.isUpperSet_closure (isUpperSet_upperClosure V)⟩
  have hc_inf : c ≤ ⨅ y ∈ C, I y := by
    refine le_iInf fun y ↦ le_iInf fun hyC ↦ ?_
    exact (le_of_lt (hclV hyC)).trans (rateIncLscEnvelope_le I y)
  have hJC : J C ≤ -((c : ℝ≥0∞) : EReal) :=
    (hupper hC).trans (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hc_inf))
  have hmin : -((minimalRate J x : ℝ≥0∞) : EReal) ≤ -((c : ℝ≥0∞) : EReal) := by
    rw [neg_minimalRate_eq_iInf_closure_nhds J hU hsep x]
    exact (iInf_le_of_le V (iInf_le_of_le hVU (iInf_le _ hxV))).trans hJC
  have hmin' : c ≤ minimalRate J x := by
    rw [← EReal.coe_ennreal_le_coe_ennreal_iff]
    exact EReal.neg_le_neg_iff.mp hmin
  exact not_lt_of_ge hmin' hc_min

/-- Proposition 5.5(ii): if $-\inf_{x \in O} I(x) \le J_O$ for all
$O \in \mathcal{O}^\uparrow$, then $I_{\min} \le I^\uparrow$. -/
theorem minimalRate_le_rateIncLscEnvelope_of_lower (J : Concentration E) (I : E → ℝ≥0∞)
    (hlower : ∀ ⦃O : Set E⦄, IsOpenUpper O → -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤ J O) :
    minimalRate J ≤ rateIncLscEnvelope I := fun x ↦
  le_rateIncLscEnvelope_of_monotone_lowerSemicontinuous (minimalRate_monotone J)
    (minimalRate_lowerSemicontinuous J) (minimalRate_le_of_LDPL J hlower) x

/-- Proposition 5.5 (uniqueness): under `HasBasisUpperLower` and
`HasMonotoneSeparation`, if `J` satisfies the mLDP with an increasing lower semicontinuous rate
function `I`, then $I = I_{\min}$. -/
theorem eq_minimalRate_of_satisfiesMLDP {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hsep : HasMonotoneSeparation E) {J : Concentration E} {I : E → ℝ≥0∞}
    (hMLDP : SatisfiesMLDP J I) (hI_mono : Monotone I) (hI_lsc : LowerSemicontinuous I) :
    I = minimalRate J := by
  have hparts := satisfiesMLDP_iff.mp hMLDP
  have h1 := rateIncLscEnvelope_le_minimalRate_of_upper hU hsep J I hparts.2
  have h2 := minimalRate_le_rateIncLscEnvelope_of_lower J I hparts.1
  rw [rateIncLscEnvelope_eq_self hI_mono hI_lsc] at h1 h2
  exact le_antisymm h1 h2

end UniquenessRate

section EquivalenceMLPAndMLDP

variable {E : Type*} [TopologicalSpace E] [Preorder E]

omit [Preorder E] in
private lemma continuous_finset_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → E → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun z ↦ s.inf' hs (fun i ↦ f i z)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfa := hf a (Finset.mem_cons_self a s)
    have hfs := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    have heq : (fun z ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha)
        (fun i ↦ f i z)) = fun z ↦ min (f a z) (s.inf' hs (fun i ↦ f i z)) := by
      ext z; exact Finset.inf'_cons hs (fun i ↦ f i z)
    rw [heq]; exact hfa.min hfs

omit [Preorder E] in
private lemma isClosed_sublevel_of_lowerSemicontinuous {I : E → ℝ≥0∞}
    (hI_lsc : LowerSemicontinuous I) (α : ℝ) :
    IsClosed {x : E | (I x : EReal) ≤ (α : EReal)} := by
  by_cases hα : α < 0
  · have hset : {x : E | (I x : EReal) ≤ (α : EReal)} = ∅ := by
      ext x; change (I x : EReal) ≤ (α : EReal) ↔ False
      exact iff_false_intro (not_le.mpr
        (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hα) (EReal.coe_ennreal_nonneg (I x))))
    rw [hset]; exact isClosed_empty
  · push Not at hα
    have hset : {x : E | (I x : EReal) ≤ (α : EReal)} = {x : E | ENNReal.ofReal α < I x}ᶜ := by
      ext x; change (I x : EReal) ≤ (α : EReal) ↔ ¬ ENNReal.ofReal α < I x
      have hα_eq : (α : EReal) = ((ENNReal.ofReal α : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hα]
      rw [hα_eq, EReal.coe_ennreal_le_coe_ennreal_iff, not_lt]
    rw [hset]; exact (hI_lsc.isOpen_preimage (ENNReal.ofReal α)).isClosed_compl

private lemma concentration_le_neg_of_test_fn {J : Concentration E} {I : E → ℝ≥0∞}
    (hMLP : SatisfiesMLP J I) {A : Set E} (hA : IsClosedUpper A) {α : ℝ}
    {h : E → ℝ} (hh : IsIncContBdd h) (hA0 : ∀ z ∈ A, h z = 0)
    (h_nonpos : ∀ z, h z ≤ 0) (hF0 : ∀ x, (I x : EReal) ≤ (α : EReal) → h x ≤ -α) :
    J A ≤ -(α : EReal) := by
  obtain ⟨a, _, hab⟩ := (isIncContBdd_iff.mp hh).2.2
  set r : ℝ := min a (-1)
  have hr : r < 0 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hle : constNegIndicator r A ≤ fun z ↦ (h z : EReal) := fun z ↦ by
    dsimp only
    by_cases hz : z ∈ A
    · rw [constNegIndicator_of_mem r hz, hA0 z hz, EReal.coe_zero]
    · rw [constNegIndicator_of_notMem r hz, EReal.coe_le_coe_iff]
      exact le_trans (min_le_left _ _) (hab z).1
  have hJ_le : J A ≤ maxitiveIntegral J (fun z ↦ (h z : EReal)) := by
    rw [concentration_eq_iInf_maxitiveIntegral_constNegIndicator J hA.isOpenOrClosedUpper]
    exact (iInf_le_of_le r (iInf_le _ hr)).trans (maxitiveIntegral_mono J
      (hA.isIncUsc_constNegIndicator (le_of_lt hr)).isIncLscOrUsc
      hh.isIncLscBddAbove.isIncLsc.isIncLscOrUsc hle)
  rw [(satisfiesMLP_iff.mp hMLP) hh] at hJ_le
  refine hJ_le.trans (iSup_le fun x ↦ ?_)
  by_cases hx : (I x : EReal) ≤ (α : EReal)
  · have hhx : (h x : EReal) ≤ -(α : EReal) := by
      rw [← EReal.coe_neg]; exact EReal.coe_le_coe_iff.mpr (hF0 x hx)
    have hIx : -((I x : ℝ≥0∞) : EReal) ≤ 0 :=
      EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg (I x))
    calc (h x : EReal) - ((I x : ℝ≥0∞) : EReal)
        = (h x : EReal) + (-((I x : ℝ≥0∞) : EReal)) := sub_eq_add_neg _ _
      _ ≤ -(α : EReal) + 0 := add_le_add hhx hIx
      _ = -(α : EReal) := add_zero _
  · have hhx : (h x : EReal) ≤ 0 := by
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff]; exact h_nonpos x
    calc (h x : EReal) - ((I x : ℝ≥0∞) : EReal)
        = (h x : EReal) + (-((I x : ℝ≥0∞) : EReal)) := sub_eq_add_neg _ _
      _ ≤ 0 + -(α : EReal) :=
          add_le_add hhx (EReal.neg_le_neg_iff.mpr (le_of_lt (lt_of_not_ge hx)))
      _ = -(α : EReal) := zero_add _

private lemma concentration_upper_of_mlp_aux {J : Concentration E} {I : E → ℝ≥0∞}
    (hMLP : SatisfiesMLP J I) (hI_mono : Monotone I) (hI_lsc : LowerSemicontinuous I)
    (hsep : HasMonotoneSeparation E)
    (hcond : Order.IsNormallyOrderedSpace E ∨
      ∀ α : ℝ, ∃ K : Set E, IsCompact K ∧
        {x : E | (I x : EReal) ≤ (α : EReal)} = (lowerClosure K : Set E))
    {A : Set E} (hA : IsClosedUpper A) :
    J A ≤ -((⨅ x ∈ A, I x : ℝ≥0∞) : EReal) := by
  by_cases hzero : (⨅ x ∈ A, I x) = 0
  · rw [hzero, EReal.coe_ennreal_zero, neg_zero]; exact J.le_zero hA.isOpenOrClosedUpper
  have halpha_bound : ∀ α : ℝ, 0 < α → ENNReal.ofReal α < ⨅ x ∈ A, I x →
      J A ≤ -(α : EReal) := by
    intro α hα hα_lt
    set F₀ : Set E := {x : E | (I x : EReal) ≤ (α : EReal)}
    have hF₀_lower : IsLowerSet F₀ := fun a b hab hb ↦
      le_trans (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hI_mono hab)) hb
    have hF₀_closed : IsClosed F₀ := isClosed_sublevel_of_lowerSemicontinuous hI_lsc α
    have hdisj : Disjoint F₀ A := by
      rw [disjoint_left]
      intro x hxF hxA
      change (I x : EReal) ≤ (α : EReal) at hxF
      have hle : ENNReal.ofReal α < I x := lt_of_lt_of_le hα_lt (iInf_le_of_le x (iInf_le _ hxA))
      have hα_eq : (α : EReal) = ((ENNReal.ofReal α : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (le_of_lt hα)]
      exact not_lt_of_ge hxF (by rwa [hα_eq, EReal.coe_ennreal_lt_coe_ennreal_iff])
    set m : ℕ := Nat.ceil α + 1
    have hm_pos : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hm_ge : α ≤ (m : ℝ) := (Nat.le_ceil α).trans (by exact_mod_cast Nat.le_succ (Nat.ceil α))
    rcases hcond with hnorm | hcomp
    · obtain ⟨g, hg_cont, hg_mono, hg_Icc, hg_zero, hg_one⟩ :=
        Order.IsNormallyOrderedSpace.exists_continuous_monotone_Icc
          hF₀_closed hF₀_lower (isClosedUpper_iff.mp hA).1 (isClosedUpper_iff.mp hA).2 hdisj
      set h : E → ℝ := fun z ↦ (m : ℝ) * (g z - 1)
      have hh : IsIncContBdd h := by
        rw [isIncContBdd_iff]
        refine ⟨fun _ _ hab ↦ mul_le_mul_of_nonneg_left (sub_le_sub_right (hg_mono hab) 1) hm_pos,
          continuous_const.mul (hg_cont.sub continuous_const), -(m : ℝ), 0, fun z ↦ ?_⟩
        rcases hg_Icc z with ⟨hg0, hg1⟩; exact ⟨by nlinarith, by nlinarith⟩
      refine concentration_le_neg_of_test_fn hMLP hA hh (fun z hzA ↦ by simp [h, hg_one z hzA])
        (fun z ↦ mul_nonpos_of_nonneg_of_nonpos hm_pos (sub_nonpos.mpr (hg_Icc z).2)) ?_
      intro x hxF; simp only [h, hg_zero x hxF]; linarith
    · obtain ⟨K, hK, hF₀K⟩ := hcomp α
      have hx₀ : ∃ x₀ : E, x₀ ∈ F₀ := by
        have h0 := (satisfiesMLP_iff.mp hMLP) (isIncContBdd_const (0 : ℝ))
        rw [maxitiveIntegral_const J 0] at h0
        have hlt0 : -(α : EReal) < ⨆ x : E, ((0 : ℝ) : EReal) - (I x : EReal) := by
          rw [← h0, ← EReal.coe_neg, EReal.coe_lt_coe_iff]; linarith
        rcases lt_iSup_iff.mp hlt0 with ⟨x₀, hx₀'⟩
        rw [EReal.coe_zero, zero_sub] at hx₀'
        exact ⟨x₀, le_of_lt (EReal.neg_lt_neg_iff.mp hx₀')⟩
      rcases hx₀ with ⟨x₀, hx₀F⟩
      have hx₀' : x₀ ∈ (lowerClosure K : Set E) := by
        change x₀ ∈ {x : E | (I x : EReal) ≤ (α : EReal)} at hx₀F; rwa [← hF₀K]
      rcases mem_lowerClosure.mp hx₀' with ⟨k₀, hk₀K, _⟩
      have hsub_disj : ∀ y ∈ K, y ∉ A := fun y hyK hyA ↦ by
        have hyF : y ∈ F₀ := by
          change y ∈ {x : E | (I x : EReal) ≤ (α : EReal)}
          rw [hF₀K]; exact subset_lowerClosure hyK
        exact disjoint_left.mp hdisj hyF hyA
      have hex : ∀ y : K, ∃ f : E → ℝ, Continuous f ∧ Monotone f ∧
          (∀ z, f z ∈ Set.Icc (-1 : ℝ) 0) ∧ f y = -1 ∧ ∀ z ∈ A, f z = 0 := by
        rintro ⟨y, hyK⟩
        obtain ⟨g, hg_cont, hg_mono, hg_Icc, hg_y, hg_A⟩ :=
          hsep.sep_closedUpper hA (hsub_disj y hyK)
        refine ⟨fun z ↦ g z - 1, hg_cont.sub continuous_const,
          fun _ _ hab ↦ sub_le_sub_right (hg_mono hab) 1, fun z ↦ ?_,
          by simp [hg_y], fun z hzA ↦ by simp [hg_A z hzA]⟩
        rcases hg_Icc z with ⟨hg0, hg1⟩; exact ⟨by linarith, by linarith⟩
      choose f hf_cont hf_mono hf_Icc hfy hfA using hex
      let V : K → Set E := fun y ↦ {z : E | f y z < -(1 / 2 : ℝ)}
      have hcover : K ⊆ ⋃ y : K, V y := fun y hyK ↦ mem_iUnion.mpr ⟨⟨y, hyK⟩, by
        change f ⟨y, hyK⟩ y < -(1 / 2 : ℝ); rw [hfy ⟨y, hyK⟩]; norm_num⟩
      rcases hK.elim_finite_subcover V (fun y ↦ isOpen_Iio.preimage (hf_cont y)) hcover with
        ⟨t, ht_cover⟩
      have ht_ne : t.Nonempty :=
        let ⟨y, hyt, _⟩ := mem_iUnion₂.mp (ht_cover hk₀K); ⟨y, hyt⟩
      let g : K → E → ℝ := fun y z ↦ (2 * (m : ℝ)) * f y z
      set h : E → ℝ := fun z ↦ t.inf' ht_ne (fun y ↦ g y z)
      have hh : IsIncContBdd h := by
        rw [isIncContBdd_iff]
        refine ⟨fun a b hab ↦ Finset.le_inf' ht_ne _ fun y hy ↦ ?_,
          continuous_finset_inf' ht_ne g (fun y _ ↦ continuous_const.mul (hf_cont y)),
          -(2 * (m : ℝ)), 0, fun z ↦ ⟨Finset.le_inf' ht_ne _ fun y _ ↦ ?_, ?_⟩⟩
        · exact (Finset.inf'_le (fun w ↦ g w a) hy).trans
            (mul_le_mul_of_nonneg_left (hf_mono y hab) (by positivity))
        · have h1 := (hf_Icc y z).1; dsimp only [g]; nlinarith
        · rcases ht_ne with ⟨y₀, hy₀⟩
          exact (Finset.inf'_le (fun w ↦ g w z) hy₀).trans
            (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hf_Icc y₀ z).2)
      refine concentration_le_neg_of_test_fn hMLP hA hh ?_ ?_ ?_
      · intro z hzA
        apply le_antisymm
        · rcases ht_ne with ⟨y₀, hy₀⟩
          exact (Finset.inf'_le (fun w ↦ g w z) hy₀).trans (by simp [g, hfA y₀ z hzA])
        · exact Finset.le_inf' ht_ne _ fun y _ ↦ by simp [g, hfA y z hzA]
      · intro z; rcases ht_ne with ⟨y₀, hy₀⟩
        exact (Finset.inf'_le (fun w ↦ g w z) hy₀).trans
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hf_Icc y₀ z).2)
      · intro x hxF
        have hxF' : x ∈ (lowerClosure K : Set E) := by
          change x ∈ {z : E | (I z : EReal) ≤ (α : EReal)} at hxF; rwa [← hF₀K]
        rcases mem_lowerClosure.mp hxF' with ⟨k, hkK, hxk⟩
        rcases mem_iUnion₂.mp (ht_cover hkK) with ⟨y, hyt, hky⟩
        have hfx : f y x ≤ -(1 / 2 : ℝ) := le_trans (hf_mono y hxk) (le_of_lt hky)
        have hgx : g y x ≤ -(m : ℝ) := by dsimp only [g]; nlinarith
        exact (Finset.inf'_le (fun w ↦ g w x) hyt).trans (hgx.trans (by linarith))
  have hbound_real : ∀ c : ℝ, (c : EReal) < ((⨅ x ∈ A, I x : ℝ≥0∞) : EReal) →
      (c : EReal) ≤ -J A := fun c hc ↦ by
    by_cases hc0 : c ≤ 0
    · exact (EReal.coe_le_coe_iff.mpr hc0).trans
        (by simpa using EReal.neg_le_neg_iff.mpr (J.le_zero hA.isOpenOrClosedUpper))
    · push Not at hc0
      have hlt_enn : ENNReal.ofReal c < ⨅ x ∈ A, I x := by
        rwa [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
          max_eq_left (le_of_lt hc0)]
      exact EReal.le_neg_of_le_neg (halpha_bound c hc0 hlt_enn)
  refine EReal.le_neg_of_le_neg ?_
  cases hinf : ⨅ x ∈ A, I x with
  | top =>
    rw [EReal.coe_ennreal_top, top_le_iff]
    by_contra hnt
    cases hJ : -J A with
    | top => exact hnt hJ
    | bot =>
      have := hbound_real 0 (by rw [hinf, EReal.coe_ennreal_top]; exact EReal.coe_lt_top _)
      rw [hJ] at this; exact absurd this (not_le.mpr (EReal.bot_lt_coe _))
    | coe s =>
      have := hbound_real (s + 1) (by rw [hinf, EReal.coe_ennreal_top]; exact EReal.coe_lt_top _)
      rw [hJ, EReal.coe_le_coe_iff] at this; linarith
  | coe r =>
    rw [EReal.coe_nnreal_eq_coe_real]
    cases hJ : -J A with
    | top => exact le_top
    | bot =>
      have := hbound_real (-1) (by
        rw [hinf, EReal.coe_nnreal_eq_coe_real, EReal.coe_lt_coe_iff]; linarith [r.coe_nonneg])
      rw [hJ] at this; exact absurd this (not_le.mpr (EReal.bot_lt_coe _))
    | coe s =>
      rw [EReal.coe_le_coe_iff]; by_contra hlt; push Not at hlt
      have := hbound_real (((s : ℝ) + (r : ℝ)) / 2) (by
        rw [hinf, EReal.coe_nnreal_eq_coe_real, EReal.coe_lt_coe_iff]; linarith)
      rw [hJ, EReal.coe_le_coe_iff] at this; linarith

private lemma minimalRate_le_of_satisfiesMLP {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hsep : HasMonotoneSeparation E) {J : Concentration E} {I : E → ℝ≥0∞}
    (hMLP : SatisfiesMLP J I) : minimalRate J ≤ I := fun x ↦ by
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, minimalRate_eq_iSup_isIncContBdd J hU hsep x]
  refine iSup_le fun f ↦ iSup_le fun hf ↦ ereal_coe_sub_le_of_le ?_
  rw [(satisfiesMLP_iff.mp hMLP) hf]
  exact le_iSup (fun y : E ↦ (f y : EReal) - (I y : EReal)) x

private lemma satisfiesMLP_iff_satisfiesMLDP_aux {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hsep : HasMonotoneSeparation E) (J : Concentration E) {I : E → ℝ≥0∞}
    (hI_mono : Monotone I) (hI_lsc : LowerSemicontinuous I)
    (hcond : Order.IsNormallyOrderedSpace E ∨
      ∀ α : ℝ, ∃ K : Set E, IsCompact K ∧
        {x : E | (I x : EReal) ≤ (α : EReal)} = (lowerClosure K : Set E)) :
    SatisfiesMLP J I ↔ SatisfiesMLDP J I := by
  refine ⟨fun hMLP ↦ ?_, fun hMLDP ↦ ?_⟩
  · have hupper : ∀ ⦃C : Set E⦄, IsClosedUpper C → J C ≤ -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal) :=
      fun C hC ↦ concentration_upper_of_mlp_aux hMLP hI_mono hI_lsc hsep hcond hC
    have h1 := rateIncLscEnvelope_le_minimalRate_of_upper hU hsep J I hupper
    rw [rateIncLscEnvelope_eq_self hI_mono hI_lsc] at h1
    have hIeq : I = minimalRate J := le_antisymm h1 (minimalRate_le_of_satisfiesMLP hU hsep hMLP)
    refine satisfiesMLDP_iff.mpr ⟨fun O hO ↦ ?_, hupper⟩
    rw [hIeq]; exact minimalRate_satisfies_LDPL J hO
  · rw [satisfiesMLP_iff]; intro f hf
    have hparts := satisfiesMLDP_iff.mp hMLDP
    exact le_antisymm
      ((mVaradhan_upper_iff J I).mp hparts.2 hf.isIncUscBddAbove.isIncUsc)
      ((mVaradhan_lower_iff J I).mp hparts.1 hf.isIncLscBddAbove.isIncLsc)

/-- Theorem 5.6 (normally ordered case, `main.tex:721–732`): under `HasBasisUpperLower`,
`HasMonotoneSeparation`, and `Order.IsNormallyOrderedSpace E`, for an increasing lower
semicontinuous rate function `I`, `J` satisfies the mLP with rate `I` if and only if `J` satisfies
the mLDP with rate `I`. -/
theorem satisfiesMLP_iff_satisfiesMLDP_of_normallyOrdered {U : Set (Set E)}
    (hU : HasBasisUpperLower U) (hsep : HasMonotoneSeparation E) [Order.IsNormallyOrderedSpace E]
    (J : Concentration E) {I : E → ℝ≥0∞} (hI_mono : Monotone I)
    (hI_lsc : LowerSemicontinuous I) :
    SatisfiesMLP J I ↔ SatisfiesMLDP J I :=
  satisfiesMLP_iff_satisfiesMLDP_aux hU hsep J hI_mono hI_lsc (Or.inl inferInstance)

/-- Under the assumptions of Theorem 5.6 (normally ordered case), `SatisfiesMLP J I` forces
$I = I_{\min}$. -/
theorem eq_minimalRate_of_satisfiesMLP_of_normallyOrdered {U : Set (Set E)}
    (hU : HasBasisUpperLower U) (hsep : HasMonotoneSeparation E) [Order.IsNormallyOrderedSpace E]
    {J : Concentration E} {I : E → ℝ≥0∞} (hMLP : SatisfiesMLP J I) (hI_mono : Monotone I)
    (hI_lsc : LowerSemicontinuous I) :
    I = minimalRate J :=
  eq_minimalRate_of_satisfiesMLDP hU hsep
    ((satisfiesMLP_iff_satisfiesMLDP_of_normallyOrdered hU hsep J hI_mono hI_lsc).mp hMLP)
    hI_mono hI_lsc

/-- Theorem 5.6 (compactly generated sublevel sets case, `main.tex:721–732`): under
`HasBasisUpperLower` and `HasMonotoneSeparation`, if `I` is increasing, lower semicontinuous, and
its sublevel sets `{I ≤ α}` are downwards compactly generated for all `α : ℝ`, then `J` satisfies
the mLP with rate `I` if and only if `J` satisfies the mLDP with rate `I`. -/
theorem satisfiesMLP_iff_satisfiesMLDP_of_compactSublevel {U : Set (Set E)}
    (hU : HasBasisUpperLower U) (hsep : HasMonotoneSeparation E)
    (J : Concentration E) {I : E → ℝ≥0∞} (hI_mono : Monotone I)
    (hI_lsc : LowerSemicontinuous I)
    (hcomp : ∀ α : ℝ, ∃ K : Set E, IsCompact K ∧
      {x : E | (I x : EReal) ≤ (α : EReal)} = (lowerClosure K : Set E)) :
    SatisfiesMLP J I ↔ SatisfiesMLDP J I :=
  satisfiesMLP_iff_satisfiesMLDP_aux hU hsep J hI_mono hI_lsc (Or.inr hcomp)

/-- Under the assumptions of Theorem 5.6 (compactly generated sublevel sets case),
`SatisfiesMLP J I` forces $I = I_{\min}$. -/
theorem eq_minimalRate_of_satisfiesMLP_of_compactSublevel {U : Set (Set E)}
    (hU : HasBasisUpperLower U) (hsep : HasMonotoneSeparation E)
    {J : Concentration E} {I : E → ℝ≥0∞} (hMLP : SatisfiesMLP J I) (hI_mono : Monotone I)
    (hI_lsc : LowerSemicontinuous I)
    (hcomp : ∀ α : ℝ, ∃ K : Set E, IsCompact K ∧
      {x : E | (I x : EReal) ≤ (α : EReal)} = (lowerClosure K : Set E)) :
    I = minimalRate J :=
  eq_minimalRate_of_satisfiesMLDP hU hsep
    ((satisfiesMLP_iff_satisfiesMLDP_of_compactSublevel hU hsep J hI_mono hI_lsc hcomp).mp hMLP)
    hI_mono hI_lsc

/-- Theorem 5.6 (`main.tex:721–732`): under `HasBasisUpperLower` and `HasMonotoneSeparation`, for
an increasing lower semicontinuous rate function `I : E → [0, ∞]`, if either `E` is normally
ordered or `I` has downwards compactly generated sublevel sets, then `J` satisfies the mLP with
rate `I` if and only if `J` satisfies the mLDP with rate `I`, and in that case $I = I_{\min}$. -/
theorem satisfiesMLP_iff_satisfiesMLDP {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hsep : HasMonotoneSeparation E) (J : Concentration E) {I : E → ℝ≥0∞}
    (hI_mono : Monotone I) (hI_lsc : LowerSemicontinuous I)
    (hcond : Order.IsNormallyOrderedSpace E ∨
      ∀ α : ℝ, ∃ K : Set E, IsCompact K ∧
        {x : E | (I x : EReal) ≤ (α : EReal)} = (lowerClosure K : Set E)) :
    (SatisfiesMLP J I ↔ SatisfiesMLDP J I) ∧ (SatisfiesMLP J I → I = minimalRate J) := by
  rcases hcond with hnorm | hcomp
  · let _ := hnorm
    exact ⟨satisfiesMLP_iff_satisfiesMLDP_of_normallyOrdered hU hsep J hI_mono hI_lsc,
      fun hMLP ↦ eq_minimalRate_of_satisfiesMLP_of_normallyOrdered hU hsep hMLP hI_mono hI_lsc⟩
  · exact ⟨satisfiesMLP_iff_satisfiesMLDP_of_compactSublevel hU hsep J hI_mono hI_lsc hcomp,
      fun hMLP ↦
        eq_minimalRate_of_satisfiesMLP_of_compactSublevel hU hsep hMLP hI_mono hI_lsc hcomp⟩

end EquivalenceMLPAndMLDP

end Papers.arxiv_2103_15102
