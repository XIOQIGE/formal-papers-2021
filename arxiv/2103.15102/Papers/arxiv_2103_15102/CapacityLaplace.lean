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

public import Papers.arxiv_2103_15102.LaplacePrinciple
public import Papers.arxiv_2103_15102.SampleMeans

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Basic

/-!
# Upper Previsions, Capacity Laplace Principle, and Coercive Sublevels on $\mathbb{R}$

This module formalizes the remaining Section 7.1 and Remark 5.8 items from Michael Kupper and
José Miguel Zapata, *Weakly maxitive set functions and their possibility distributions*
(`arXiv:2103.15102v3`), under standard Lean axioms:

- **Example 7.1** (`main.tex:971–975`): `upperPrevision` and
  `isSublinearExpectationOnBorel_upperPrevision`, showing that the supremum of Borel expectations
  over any nonempty set $\mathcal{P}$ of probability measures defines a sublinear expectation on
  $\overline{B}(E)$.
- **Corollary 7.4** (`\label{muLDP}`, `main.tex:1057–1069`):
  `tendsto_log_exp_of_liminf_limsup_capacity`, `liminf_limsup_capacity_of_tendsto_log_exp`, and
  `capacity_ldp_iff_lp`, establishing the equivalence between the classical-limit monotone large
  deviation principle for capacities and the limit Laplace principle for sublinear expectations.
- **Remark 5.8** (`main.tex:853`): `exists_compact_lowerClosure_sublevel_real_of_coercive`,
  proving that every increasing, lower semicontinuous, coercive rate function $I : \mathbb{R} \to
  [0, \infty]$ has downwards compactly generated sublevel sets.
- **Joint non-vacuity witness**: `joint_nonvacuity_capacity_ldp_iff_lp`, exhibiting a non-trivial
  sequence of two-measure upper previsions on $\mathbb{R}$ satisfying all hypotheses and both
  sides of Corollary 7.4.
-/

public section

namespace Papers.arxiv_2103_15102

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

section UpperPrevision

private lemma ereal_biSup_add_coe {ι : Type*} {p : ι → Prop} (g : ι → EReal) (c : ℝ) :
    (⨆ (i : ι) (_ : p i), (g i + (c : EReal))) =
      (⨆ (i : ι) (_ : p i), g i) + (c : EReal) := by
  apply le_antisymm
  · exact iSup₂_le fun i hi ↦ add_le_add (le_biSup g hi) le_rfl
  · set S : EReal := ⨆ (i : ι) (_ : p i), (g i + (c : EReal))
    cases hS : S with
    | top => exact le_top
    | bot =>
      have hbot : (⨆ (i : ι) (_ : p i), g i) = ⊥ := by
        rw [iSup_eq_bot]; intro i
        rw [iSup_eq_bot]; intro hi
        have hle : g i + (c : EReal) ≤ ⊥ := hS ▸ le_biSup (fun j ↦ g j + (c : EReal)) hi
        cases hgi : g i with
        | bot => rfl
        | top =>
          rw [hgi, EReal.top_add_coe] at hle
          simp at hle
        | coe r =>
          rw [hgi, ← EReal.coe_add] at hle
          exact absurd hle (not_le.mpr (EReal.bot_lt_coe _))
      rw [hbot, EReal.bot_add]
    | coe r =>
      have hle : (⨆ (i : ι) (_ : p i), g i) ≤ ((r - c : ℝ) : EReal) := by
        refine iSup₂_le fun i hi ↦ ?_
        have h1 : g i + (c : EReal) ≤ (r : EReal) :=
          hS ▸ le_biSup (fun j ↦ g j + (c : EReal)) hi
        cases hgi : g i with
        | bot => exact bot_le
        | top =>
          rw [hgi, EReal.top_add_coe] at h1
          exact absurd h1 (not_le.mpr (EReal.coe_lt_top r))
        | coe s =>
          rw [hgi, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
          exact EReal.coe_le_coe_iff.mpr (by linarith)
      exact (add_le_add hle le_rfl).trans_eq (by rw [← EReal.coe_add, sub_add_cancel])

private lemma ereal_biSup_mul_of_pos {ι : Type*} {p : ι → Prop} (g : ι → EReal)
    {lam : ℝ} (hlam : 0 < lam) :
    (⨆ (i : ι) (_ : p i), ((lam : EReal) * g i)) =
      (lam : EReal) * (⨆ (i : ι) (_ : p i), g i) := by
  have hlam_pos : (0 : EReal) < (lam : EReal) := EReal.coe_pos.mpr hlam
  apply le_antisymm
  · exact iSup₂_le fun i hi ↦ mul_le_mul_of_nonneg_left (le_biSup g hi) hlam_pos.le
  · set S : EReal := ⨆ (i : ι) (_ : p i), ((lam : EReal) * g i)
    cases hS : S with
    | top => exact le_top
    | bot =>
      have hbot : (⨆ (i : ι) (_ : p i), g i) = ⊥ := by
        rw [iSup_eq_bot]; intro i
        rw [iSup_eq_bot]; intro hi
        have hle : (lam : EReal) * g i ≤ ⊥ := hS ▸ le_biSup (fun j ↦ (lam : EReal) * g j) hi
        cases hgi : g i with
        | bot => rfl
        | top =>
          rw [hgi, EReal.mul_top_of_pos hlam_pos] at hle
          simp at hle
        | coe r =>
          rw [hgi, ← EReal.coe_mul] at hle
          exact absurd hle (not_le.mpr (EReal.bot_lt_coe _))
      rw [hbot, EReal.mul_bot_of_pos hlam_pos]
    | coe r =>
      have hle : (⨆ (i : ι) (_ : p i), g i) ≤ ((lam⁻¹ * r : ℝ) : EReal) := by
        refine iSup₂_le fun i hi ↦ ?_
        have h1 : (lam : EReal) * g i ≤ (r : EReal) :=
          hS ▸ le_biSup (fun j ↦ (lam : EReal) * g j) hi
        cases hgi : g i with
        | bot => exact bot_le
        | top =>
          rw [hgi, EReal.mul_top_of_pos hlam_pos] at h1
          exact absurd h1 (not_le.mpr (EReal.coe_lt_top r))
        | coe s =>
          rw [hgi, ← EReal.coe_mul, EReal.coe_le_coe_iff] at h1
          exact EReal.coe_le_coe_iff.mpr (by
            have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlam.le)
            rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at h2)
      exact (mul_le_mul_of_nonneg_left hle hlam_pos.le).trans_eq
        (by rw [← EReal.coe_mul]; congr 1; field_simp [hlam.ne'])

/-- Example 7.1 (`main.tex:971–975`): the upper prevision
$\mathcal{E}(f) := \sup_{\mathbb{P} \in \mathcal{P}} \mathbb{E}_{\mathbb{P}}[f(X)]$
generated by a set $\mathcal{P}$ of measures and a measurable map $X : \Omega \to E$. -/
noncomputable def upperPrevision {Ω E : Type*} [MeasurableSpace Ω]
    (Pset : Set (Measure Ω)) (X : Ω → E) (f : E → EReal) : EReal :=
  ⨆ P ∈ Pset, borelERealExpectation P X f

/-- Definitional unfolding of `upperPrevision`. -/
theorem upperPrevision_def {Ω E : Type*} [MeasurableSpace Ω]
    (Pset : Set (Measure Ω)) (X : Ω → E) (f : E → EReal) :
    upperPrevision Pset X f = ⨆ P ∈ Pset, borelERealExpectation P X f := by
  unfold upperPrevision; rfl

/-- Example 7.1 (`main.tex:971–975`): for any nonempty set $\mathcal{P}$ of probability measures
and any measurable map $X : \Omega \to E$, `upperPrevision Pset X` is a sublinear expectation on
$\overline{B}(E)$. -/
theorem isSublinearExpectationOnBorel_upperPrevision {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {Pset : Set (Measure Ω)} (hPset : Pset.Nonempty)
    (hprob : ∀ P ∈ Pset, IsProbabilityMeasure P) {X : Ω → E} (hX : Measurable X) :
    IsSublinearExpectationOnBorel (upperPrevision Pset X) where
  ne_top f hf := by
    rw [upperPrevision_def]
    rcases isBorelBddAbove_iff.mp hf with ⟨_, _, M, hM⟩
    have hM_bdd : IsBorelBddAbove (fun _ : E ↦ (M : EReal)) :=
      isBorelBddAbove_iff.mpr ⟨measurable_const, fun _ ↦ EReal.coe_ne_top M, M, fun _ ↦ le_rfl⟩
    have hle : (⨆ P ∈ Pset, borelERealExpectation P X f) ≤ (M : EReal) := by
      refine iSup₂_le fun P hP ↦ ?_
      have : IsProbabilityMeasure P := hprob P hP
      have hsub := isSublinearExpectationOnBorel_borelERealExpectation P hX
      exact (hsub.mono hf hM_bdd hM).trans_eq (hsub.apply_const M)
    exact ne_of_lt (lt_of_le_of_lt hle (EReal.coe_lt_top M))
  mono f g hf hg hfg := by
    rw [upperPrevision_def, upperPrevision_def]
    refine iSup₂_mono fun P hP ↦ ?_
    have : IsProbabilityMeasure P := hprob P hP
    exact (isSublinearExpectationOnBorel_borelERealExpectation P hX).mono hf hg hfg
  add_le f g hf hg := by
    rw [upperPrevision_def, upperPrevision_def, upperPrevision_def]
    refine iSup₂_le fun P hP ↦ ?_
    have : IsProbabilityMeasure P := hprob P hP
    exact ((isSublinearExpectationOnBorel_borelERealExpectation P hX).add_le hf hg).trans
      (add_le_add (le_biSup (fun Q ↦ borelERealExpectation Q X f) hP)
        (le_biSup (fun Q ↦ borelERealExpectation Q X g) hP))
  map_add_const f hf c := by
    rw [upperPrevision_def, upperPrevision_def, ← ereal_biSup_add_coe]
    refine iSup_congr fun P ↦ iSup_congr fun hP ↦ ?_
    have : IsProbabilityMeasure P := hprob P hP
    exact (isSublinearExpectationOnBorel_borelERealExpectation P hX).map_add_const hf c
  map_smul_nonneg f hf lam hlam := by
    rw [upperPrevision_def, upperPrevision_def]
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · rcases hPset with ⟨P₀, hP₀⟩
      rw [EReal.coe_zero, zero_mul]
      apply le_antisymm
      · refine iSup₂_le fun P hP ↦ ?_
        have : IsProbabilityMeasure P := hprob P hP
        have h0 := (isSublinearExpectationOnBorel_borelERealExpectation P hX).map_smul_nonneg
          hf (le_refl (0 : ℝ))
        simpa using h0.le
      · have : IsProbabilityMeasure P₀ := hprob P₀ hP₀
        have h0 := (isSublinearExpectationOnBorel_borelERealExpectation P₀ hX).map_smul_nonneg
          hf (le_refl (0 : ℝ))
        have h0_le : (0 : EReal) ≤
            borelERealExpectation P₀ X fun x ↦ (0 : EReal) * f x := by
          simpa using h0.symm.le
        exact h0_le.trans
          (le_biSup (fun Q ↦ borelERealExpectation Q X fun x ↦ (0 : EReal) * f x) hP₀)
    · rw [← ereal_biSup_mul_of_pos _ hlam_pos]
      refine iSup_congr fun P ↦ iSup_congr fun hP ↦ ?_
      have : IsProbabilityMeasure P := hprob P hP
      exact (isSublinearExpectationOnBorel_borelERealExpectation P hX).map_smul_nonneg hf
        hlam_pos.le

end UpperPrevision

section CapacityLaplace

private lemma inv_natCast_ereal_nonneg' (n : ℕ) :
    (0 : EReal) ≤ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) :=
  EReal.coe_nonneg.mpr (by positivity)

private lemma ereal_le_of_forall_sub_pos_add_le' {c : ℝ} {a S : EReal}
    (h : ∀ ε : ℝ, 0 < ε → ((c - ε : ℝ) : EReal) + a ≤ S) :
    (c : EReal) + a ≤ S := by
  cases a with
  | bot => simp
  | top =>
    have h1 := h 1 zero_lt_one
    rw [EReal.coe_add_top, top_le_iff] at h1
    rw [h1]
    exact le_top
  | coe r =>
    cases S with
    | top => exact le_top
    | bot =>
      have h1 := h 1 zero_lt_one
      rw [← EReal.coe_add] at h1
      exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
    | coe s =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      by_contra hlt; push Not at hlt
      have h1 := h ((c + r - s) / 2) (by linarith)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      linarith

private lemma ereal_le_of_forall_pos_add_le' {a b : EReal}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + (ε : EReal)) : a ≤ b := by
  cases b with
  | top => exact le_top
  | bot =>
    have h1 := h 1 zero_lt_one
    rwa [EReal.bot_add] at h1
  | coe r =>
    cases a with
    | bot => exact bot_le
    | top =>
      have h1 := h 1 zero_lt_one
      rw [← EReal.coe_add, top_le_iff] at h1
      exact absurd h1 (EReal.coe_ne_top _)
    | coe s =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt; push Not at hlt
      have h1 := h ((s - r) / 2) (by linarith)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      linarith

private lemma ereal_coe_add_liminf_le (c : ℝ) (u : ℕ → EReal) :
    (c : EReal) + liminf u atTop ≤ liminf (fun n : ℕ ↦ (c : EReal) + u n) atTop := by
  by_contra hlt; push Not at hlt
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  have h1 : ∀ᶠ n in atTop, b - (c : EReal) < u n := by
    have hlt_u : b - (c : EReal) < liminf u atTop := by
      cases b with
      | top => exact absurd hb2 (not_lt_of_ge le_top)
      | bot => exact absurd hb1 (not_lt_of_ge bot_le)
      | coe r =>
        cases hlu : liminf u atTop with
        | top =>
          rw [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add]
          exact EReal.coe_lt_top _
        | bot =>
          rw [hlu, EReal.add_bot] at hb2
          exact absurd hb2 (not_lt_of_ge bot_le)
        | coe s =>
          rw [hlu, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hb2
          rw [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff]
          linarith
    exact eventually_lt_of_lt_liminf hlt_u
  have h2 : ∀ᶠ n in atTop, b ≤ (c : EReal) + u n := h1.mono fun n hn ↦ by
    cases b with
    | top => exact absurd hb2 (not_lt_of_ge le_top)
    | bot => exact bot_le
    | coe r =>
      cases hun : u n with
      | top => rw [EReal.coe_add_top]; exact le_top
      | bot =>
        rw [hun, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add] at hn
        exact absurd hn (not_lt_of_ge bot_le)
      | coe s =>
        rw [hun, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hn
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  exact not_lt_of_ge (le_liminf_of_le (by isBoundedDefault) h2) hb1

private lemma ereal_liminf_add_coe_le (u : ℕ → EReal) (c : ℝ) :
    liminf (fun n : ℕ ↦ u n + (c : EReal)) atTop ≤ liminf u atTop + (c : EReal) := by
  by_contra hlt; push Not at hlt
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  have h1 : ∀ᶠ n in atTop, b < u n + (c : EReal) := eventually_lt_of_lt_liminf hb2
  have h2 : ∀ᶠ n in atTop, b - (c : EReal) ≤ u n := h1.mono fun n hn ↦ by
    cases b with
    | top => exact absurd hb2 (not_lt_of_ge le_top)
    | bot =>
      rw [sub_eq_add_neg, EReal.bot_add]; exact bot_le
    | coe r =>
      cases hun : u n with
      | top => exact le_top
      | bot =>
        rw [hun, EReal.bot_add] at hn
        exact absurd hn (not_lt_of_ge bot_le)
      | coe s =>
        rw [hun, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hn
        rw [sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  have hle : b - (c : EReal) ≤ liminf u atTop := le_liminf_of_le (by isBoundedDefault) h2
  have hb_le : b ≤ liminf u atTop + (c : EReal) := by
    cases b with
    | top => exact absurd hb2 (not_lt_of_ge le_top)
    | bot => exact bot_le
    | coe r =>
      cases hlu : liminf u atTop with
      | top => rw [EReal.top_add_coe]; exact le_top
      | bot =>
        rw [hlu, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add] at hle
        exact absurd hle (not_le.mpr (EReal.bot_lt_coe _))
      | coe s =>
        rw [hlu, sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
        rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  exact not_lt_of_ge hb_le hb1

private lemma ereal_liminf_sup_const_le (u : ℕ → EReal) (c : EReal) :
    liminf (fun n : ℕ ↦ u n ⊔ c) atTop ≤ liminf u atTop ⊔ c := by
  by_contra hlt; push Not at hlt
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  have h1 : ∀ᶠ n in atTop, b < u n ⊔ c := eventually_lt_of_lt_liminf hb2
  have hcb : c < b := lt_of_le_of_lt le_sup_right hb1
  have h2 : ∀ᶠ n in atTop, b ≤ u n := h1.mono fun n hn ↦ by
    rcases lt_sup_iff.mp hn with hu | hc
    · exact hu.le
    · exact absurd hc (not_lt_of_ge hcb.le)
  have hle : b ≤ liminf u atTop := le_liminf_of_le (by isBoundedDefault) h2
  exact not_lt_of_ge (hle.trans le_sup_left) hb1

private lemma isBorelBddAbove_exp_of_isIncContBdd {E : Type*} [TopologicalSpace E] [Preorder E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (n : ℕ) {f : E → ℝ} (hf : IsIncContBdd f) :
    IsBorelBddAbove (fun x ↦ (EReal.exp (((n + 1 : ℕ) : EReal) * (f x : EReal)) : EReal)) := by
  rcases isIncContBdd_iff.mp hf with ⟨_, hcont, _, b, hab⟩
  have hm : Measurable (fun x : E ↦
      (EReal.exp (((n + 1 : ℕ) : EReal) * (f x : EReal)) : EReal)) :=
    continuous_coe_ennreal_ereal.measurable.comp
      (EReal.measurable_exp.comp ((continuous_coe_real_ereal.comp hcont).measurable.const_mul _))
  let M : ℝ := Real.exp (((n + 1 : ℕ) : ℝ) * b)
  have hbdd : ∀ x : E,
      (EReal.exp (((n + 1 : ℕ) : EReal) * (f x : EReal)) : EReal) ≤ (M : EReal) := fun x ↦ by
    have hmul : (((n + 1 : ℕ) : EReal) * (f x : EReal)) =
        ((((n + 1 : ℕ) : ℝ) * f x : ℝ) : EReal) := by
      rw [← EReal.coe_natCast, ← EReal.coe_mul]
    rw [hmul, EReal.exp_coe, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_nonneg _),
      EReal.coe_le_coe_iff]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hab x).2 (by positivity))
  exact isBorelBddAbove_iff.mpr
    ⟨hm, fun x ↦ ne_of_lt ((hbdd x).trans_lt (EReal.coe_lt_top M)), M, hbdd⟩

private lemma isBorelBddAbove_indicator_const {E : Type*} [MeasurableSpace E]
    {A : Set E} (hA : MeasurableSet A) (c : ℝ) (hc : 0 ≤ c) :
    IsBorelBddAbove (fun x ↦ by classical exact if x ∈ A then (c : EReal) else 0) := by
  classical
  have hm : Measurable (fun x : E ↦ if x ∈ A then (c : EReal) else 0) :=
    (show (fun x : E ↦ if x ∈ A then (c : EReal) else 0) = A.indicator (fun _ ↦ (c : EReal)) from
      funext fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]) ▸ measurable_const.indicator hA
  have hbdd : ∀ x : E, (if x ∈ A then (c : EReal) else 0) ≤ (c : EReal) := fun x ↦ by
    by_cases hx : x ∈ A <;> simp [hx, EReal.coe_nonneg.mpr hc]
  exact isBorelBddAbove_iff.mpr
    ⟨hm, fun x ↦ ne_of_lt ((hbdd x).trans_lt (EReal.coe_lt_top c)), c, hbdd⟩

/-- Corollary 7.4 (forward direction, `main.tex:1057–1069`):
if a sequence of sublinear expectations $(\mathcal{E}_n)$ has capacities $(\mu_n)$ satisfying
the `liminf` lower bound on $\mathcal{O}^\uparrow$ and the `limsup` upper bound on
$\mathcal{C}^\uparrow$ with rate function $I$, then $\frac{1}{n} \log \mathcal{E}_n(\exp(nf))$
converges to $\sup_{x \in E}\{f(x) - I(x)\}$ for every $f \in C_b^\uparrow$. -/
theorem tendsto_log_exp_of_liminf_limsup_capacity {E : Type*} [TopologicalSpace E] [Preorder E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {I : E → ℝ≥0∞}
    (hlower : ∀ ⦃O : Set E⦄, IsOpenUpper O →
      -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤
        liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (sublinearCapacity (ℰ n) O)) atTop)
    (hupper : ∀ ⦃C : Set E⦄, IsClosedUpper C →
      limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (sublinearCapacity (ℰ n) C)) atTop ≤
        -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal))
    {f : E → ℝ} (hf : IsIncContBdd f) :
    Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (ℰ n (fun x ↦ EReal.exp (((n + 1 : ℕ) : EReal) * (f x : EReal)))).toENNReal)
      atTop (𝓝 (⨆ x : E, (f x : EReal) - (I x : EReal))) := by
  let u : ℕ → EReal := fun n ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
    ENNReal.log (ℰ n (fun x ↦ EReal.exp (((n + 1 : ℕ) : EReal) * (f x : EReal)))).toENNReal
  let L : EReal := ⨆ x : E, (f x : EReal) - (I x : EReal)
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · refine iSup_le fun x ↦ ?_
    rw [sub_eq_add_neg]
    refine ereal_le_of_forall_sub_pos_add_le' fun ε hε ↦ ?_
    set O : Set E := {y : E | f x - ε < f y}
    have hO : IsOpenUpper O := by
      rcases isIncContBdd_iff.mp hf with ⟨hmono, hcont, _⟩
      exact isOpenUpper_iff.mpr ⟨isOpen_Ioi.preimage hcont,
        fun y z hyz hy ↦ lt_of_lt_of_le hy (hmono hyz)⟩
    have hxO : x ∈ O := by change f x - ε < f x; linarith
    have hOm : MeasurableSet O := (isOpenUpper_iff.mp hO).1.measurableSet
    have hpt : ∀ n : ℕ,
        ((f x - ε : ℝ) : EReal) + ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (sublinearCapacity (ℰ n) O) ≤ u n := fun n ↦ by
      let α : ℝ := Real.exp (((n + 1 : ℕ) : ℝ) * (f x - ε))
      have hα : 0 < α := Real.exp_pos _
      have hle_fun : (fun y : E ↦ (α : EReal) *
            (by classical exact if y ∈ O then (1 : EReal) else 0)) ≤
          fun y : E ↦ (EReal.exp (((n + 1 : ℕ) : EReal) * (f y : EReal)) : EReal) := fun y ↦ by
        classical
        by_cases hy : y ∈ O
        · simp only [hy, ↓reduceIte, mul_one]
          have hmul : (((n + 1 : ℕ) : EReal) * (f y : EReal)) =
              ((((n + 1 : ℕ) : ℝ) * f y : ℝ) : EReal) := by
            rw [← EReal.coe_natCast, ← EReal.coe_mul]
          rw [hmul, EReal.exp_coe, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_nonneg _),
            EReal.coe_le_coe_iff]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hy) (by positivity))
        · simp only [hy, ↓reduceIte, mul_zero]
          exact EReal.coe_ennreal_nonneg _
      have h1_bdd : IsBorelBddAbove (fun y : E ↦
          by classical exact if y ∈ O then (1 : EReal) else 0) := by
        simpa [EReal.coe_one] using isBorelBddAbove_indicator_const hOm 1 zero_le_one
      have hα_bdd : IsBorelBddAbove (fun y : E ↦ (α : EReal) *
          (by classical exact if y ∈ O then (1 : EReal) else 0)) := by
        have hEq : (fun y : E ↦ (α : EReal) *
              (by classical exact if y ∈ O then (1 : EReal) else 0)) =
            (fun y : E ↦ by classical exact if y ∈ O then (α : EReal) else 0) :=
          funext fun y ↦ by classical by_cases hy : y ∈ O <;> simp [hy]
        rw [hEq]; exact isBorelBddAbove_indicator_const hOm α hα.le
      have hE_le : (α : EReal) * ℰ n (fun y ↦
            by classical exact if y ∈ O then (1 : EReal) else 0) ≤
          ℰ n (fun y ↦ (EReal.exp (((n + 1 : ℕ) : EReal) * (f y : EReal)) : EReal)) := by
        rw [← (hℰ n).map_smul_nonneg h1_bdd hα.le]
        exact (hℰ n).mono hα_bdd (isBorelBddAbove_exp_of_isIncContBdd n hf) hle_fun
      have hto : ENNReal.ofReal α * sublinearCapacity (ℰ n) O ≤
          (ℰ n (fun y ↦ (EReal.exp (((n +
            1 : ℕ) : EReal) * (f y : EReal)) : EReal))).toENNReal := by
        rw [sublinearCapacity_def]
        calc ENNReal.ofReal α *
              (ℰ n (fun y ↦ by classical exact if y ∈ O then (1 : EReal) else 0)).toENNReal
            = ((α : EReal) *
                ℰ n (fun y ↦ by classical exact if y ∈ O then (1 : EReal) else 0)).toENNReal := by
              rw [EReal.toENNReal_mul (EReal.coe_nonneg.mpr hα.le),
                EReal.toENNReal_of_ne_top (EReal.coe_ne_top α), EReal.toReal_coe]
          _ ≤ _ := EReal.toENNReal_le_toENNReal hE_le
      have hlog := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hto)
        (inv_natCast_ereal_nonneg' n)
      rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos hα, Real.log_exp,
        EReal.left_distrib_of_nonneg_of_ne_top (inv_natCast_ereal_nonneg' n) (EReal.coe_ne_top _),
        ← EReal.coe_mul] at hlog
      have hcancel : (((n + 1 : ℕ) : ℝ)⁻¹) * (((n + 1 : ℕ) : ℝ) * (f x - ε)) = f x - ε := by
        have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hn]
      rwa [hcancel] at hlog
    have hinf_le : -((I x : ℝ≥0∞) : EReal) ≤ -((⨅ y ∈ O, I y : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (iInf_le_of_le x (iInf_le _ hxO)))
    calc ((f x - ε : ℝ) : EReal) + (-((I x : ℝ≥0∞) : EReal))
        ≤ ((f x - ε : ℝ) : EReal) + (-((⨅ y ∈ O, I y : ℝ≥0∞) : EReal)) :=
          add_le_add_right hinf_le _
      _ ≤ ((f x - ε : ℝ) : EReal) +
            liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log (sublinearCapacity (ℰ n) O)) atTop :=
          add_le_add_right (hlower hO) _
      _ ≤ liminf (fun n : ℕ ↦ ((f x - ε : ℝ) : EReal) +
            ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log (sublinearCapacity (ℰ n) O)) atTop :=
          ereal_coe_add_liminf_le _ _
      _ ≤ liminf u atTop :=
          liminf_le_liminf (Eventually.of_forall hpt) (by isBoundedDefault) (by isBoundedDefault)
  · have hJ_upper : ∀ ⦃C : Set E⦄, IsClosedUpper C →
        asympCapacityConcentration ℰ hℰ C ≤ -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal) := fun C hC ↦ by
      rw [asympCapacityConcentration_apply, asympLogRate_def]
      exact hupper hC
    rw [← maxitiveIntegral_asympCapacityConcentration_eq_limsup_exp ℰ hℰ
      hf.isIncLscBddAbove hf.isIncUscBddAbove]
    exact (mVaradhan_upper_iff (asympCapacityConcentration ℰ hℰ) I).mp hJ_upper
      hf.isIncUscBddAbove.isIncUsc

/-- Corollary 7.4 (converse direction, `main.tex:1057–1069`):
under Assumptions 3.1 and 5.1, for an increasing lower semicontinuous rate function $I$ such that
either $E$ is normally ordered or $I$ has compactly generated sublevel sets, the limit Laplace
principle for $(\mathcal{E}_n)$ implies both the `liminf` lower bound on $\mathcal{O}^\uparrow$
and the `limsup` upper bound on $\mathcal{C}^\uparrow$ for the capacities $(\mu_n)$. -/
theorem liminf_limsup_capacity_of_tendsto_log_exp {E : Type*} [TopologicalSpace E] [Preorder E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {I : E → ℝ≥0∞} {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hsep : HasMonotoneSeparation E) (hI_mono : Monotone I) (hI_lsc : LowerSemicontinuous I)
    (hcond : Order.IsNormallyOrderedSpace E ∨
      ∀ α : ℝ, ∃ K : Set E, IsCompact K ∧
        {x : E | (I x : EReal) ≤ (α : EReal)} = (lowerClosure K : Set E))
    (hLP : ∀ ⦃f : E → ℝ⦄, IsIncContBdd f →
      Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (ℰ n (fun x ↦ EReal.exp (((n + 1 : ℕ) : EReal) * (f x : EReal)))).toENNReal)
        atTop (𝓝 (⨆ x : E, (f x : EReal) - (I x : EReal)))) :
    (∀ ⦃O : Set E⦄, IsOpenUpper O →
      -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤
        liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (sublinearCapacity (ℰ n) O)) atTop) ∧
    (∀ ⦃C : Set E⦄, IsClosedUpper C →
      limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (sublinearCapacity (ℰ n) C)) atTop ≤
        -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal)) := by
  have hMLP : SatisfiesMLP (asympCapacityConcentration ℰ hℰ) I := by
    rw [satisfiesMLP_iff]; intro f hf
    rw [maxitiveIntegral_asympCapacityConcentration_eq_limsup_exp ℰ hℰ
      hf.isIncLscBddAbove hf.isIncUscBddAbove]
    exact (hLP hf).limsup_eq
  have hMLDP : SatisfiesMLDP (asympCapacityConcentration ℰ hℰ) I :=
    (satisfiesMLP_iff_satisfiesMLDP hU hsep (asympCapacityConcentration ℰ hℰ)
      hI_mono hI_lsc hcond).1.mp hMLP
  refine ⟨fun O hO ↦ ?_, fun C hC ↦ ?_⟩
  · set L_O : EReal := liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (sublinearCapacity (ℰ n) O)) atTop
    have hOm : MeasurableSet O := (isOpenUpper_iff.mp hO).1.measurableSet
    have hpoint : ∀ x ∈ O, -((I x : ℝ≥0∞) : EReal) ≤ L_O := fun x hxO ↦ by
      have hm_bound : ∀ m : ℕ, -((I x : ℝ≥0∞) : EReal) ≤ L_O ⊔ ((-(m : ℝ) : ℝ) : EReal) :=
        fun m ↦ by
          have hOc : IsClosedLower Oᶜ := isOpenUpper_iff_compl_isClosedLower.mp hO
          have hxOc : x ∉ Oᶜ := notMem_compl_iff.mpr hxO
          obtain ⟨g, hg_cont, hg_mono, hg_Icc, hg_zero, hg_x⟩ := hsep.sep_closedLower hOc hxOc
          let f : E → ℝ := fun z ↦ (m : ℝ) * (g z - 1)
          have hf : IsIncContBdd f := by
            rw [isIncContBdd_iff]
            refine ⟨fun y z hyz ↦ mul_le_mul_of_nonneg_left
                (sub_le_sub_right (hg_mono hyz) 1) (Nat.cast_nonneg m),
              continuous_const.mul (hg_cont.sub continuous_const), -(m : ℝ), 0, fun z ↦ ?_⟩
            rcases hg_Icc z with ⟨hg0, hg1⟩
            exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) m],
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) (sub_nonpos.mpr hg1)⟩
          have hfx : f x = 0 := by simp [f, hg_x]
          have hstep : ∀ n : ℕ,
              ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
                ENNReal.log (ℰ n (fun z ↦
                  EReal.exp (((n + 1 : ℕ) : EReal) * (f z : EReal)))).toENNReal ≤
              ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ((Real.log 2 : ℝ) : EReal) +
                (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
                  ENNReal.log (sublinearCapacity (ℰ n) O) ⊔ ((-(m : ℝ) : ℝ) : EReal)) := fun n ↦ by
            let β : ℝ := Real.exp (-(((n + 1 : ℕ) : ℝ) * (m : ℝ)))
            have hβ : 0 < β := Real.exp_pos _
            have hpt : (fun z : E ↦ (EReal.exp (((n + 1 : ℕ) : EReal) * (f z : EReal)) : EReal)) ≤
                fun z : E ↦ (by classical exact if z ∈ O then (1 : EReal) else 0) + (β : EReal) :=
              fun z ↦ by
                classical
                dsimp only
                have hmul : (((n + 1 : ℕ) : EReal) * (f z : EReal)) =
                    ((((n + 1 : ℕ) : ℝ) * f z : ℝ) : EReal) := by
                  rw [← EReal.coe_natCast, ← EReal.coe_mul]
                rw [hmul, EReal.exp_coe, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_nonneg _)]
                by_cases hz : z ∈ O
                · simp only [hz, ↓reduceIte]
                  have hfz : f z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
                    (sub_nonpos.mpr (hg_Icc z).2)
                  have hexp1 : Real.exp (((n + 1 : ℕ) : ℝ) * f z) ≤ 1 :=
                    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by positivity) hfz)
                  rw [← EReal.coe_one, ← EReal.coe_add, EReal.coe_le_coe_iff]
                  linarith
                · simp only [hz, ↓reduceIte, zero_add]
                  have hfz : f z = -(m : ℝ) := by
                    simp [f, hg_zero z (mem_compl hz)]
                  rw [hfz, mul_neg]
            have h1_bdd : IsBorelBddAbove (fun z : E ↦
                by classical exact if z ∈ O then (1 : EReal) else 0) := by
              simpa [EReal.coe_one] using isBorelBddAbove_indicator_const hOm 1 zero_le_one
            have hrhs_bdd : IsBorelBddAbove (fun z : E ↦
                (by classical exact if z ∈ O then (1 : EReal) else 0) + (β : EReal)) := by
              rcases isBorelBddAbove_iff.mp h1_bdd with ⟨hm1, hnt1, M1, hM1⟩
              exact isBorelBddAbove_iff.mpr ⟨hm1.add measurable_const,
                fun z ↦ EReal.add_ne_top (hnt1 z) (EReal.coe_ne_top β),
                M1 + β, fun z ↦ (add_le_add (hM1 z) le_rfl).trans_eq (EReal.coe_add M1 β).symm⟩
            have hE_le : ℰ n (fun z ↦ EReal.exp (((n + 1 : ℕ) : EReal) * (f z : EReal))) ≤
                ℰ n (fun z ↦ by classical exact if z ∈ O then (1 : EReal) else 0) + (β : EReal) :=
              ((hℰ n).mono (isBorelBddAbove_exp_of_isIncContBdd n hf) hrhs_bdd hpt).trans_eq
                ((hℰ n).map_add_const h1_bdd β)
            have h0_le : (0 : EReal) ≤
                ℰ n (fun z ↦ by classical exact if z ∈ O then (1 : EReal) else 0) := by
              refine (hℰ n).apply_zero.symm.trans_le ((hℰ n).mono (isBorelBddAbove_iff.mpr
                  ⟨measurable_const, fun _ ↦ EReal.coe_ne_top 0, 0,
                    fun _ ↦ le_rfl⟩) h1_bdd fun z ↦ by
                classical by_cases hz : z ∈ O <;> simp [hz])
            have hto : (ℰ n (fun z ↦
                  EReal.exp (((n + 1 : ℕ) : EReal) * (f z : EReal)))).toENNReal ≤
                (2 : ℝ≥0∞) * max (sublinearCapacity (ℰ n) O) (ENNReal.ofReal β) := by
              have hto1 := EReal.toENNReal_le_toENNReal hE_le
              rw [EReal.toENNReal_add h0_le (EReal.coe_nonneg.mpr hβ.le),
                EReal.toENNReal_of_ne_top (EReal.coe_ne_top β), EReal.toReal_coe,
                ← sublinearCapacity_def] at hto1
              refine hto1.trans ?_
              rw [two_mul]
              exact add_le_add (le_max_left _ _) (le_max_right _ _)
            have hlog := mul_le_mul_of_nonneg_left (ENNReal.log_monotone hto)
              (inv_natCast_ereal_nonneg' n)
            have hlog2 : ENNReal.log (2 : ℝ≥0∞) = ((Real.log 2 : ℝ) : EReal) := by
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
                ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 2)]
            rw [ENNReal.log_mul_add, hlog2,
              EReal.left_distrib_of_nonneg_of_ne_top (inv_natCast_ereal_nonneg' n)
                (EReal.coe_ne_top _),
              ENNReal.log_monotone.map_max] at hlog
            have hmul_max : ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
                (ENNReal.log (sublinearCapacity (ℰ n) O) ⊔ ENNReal.log (ENNReal.ofReal β)) =
                ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sublinearCapacity (ℰ n) O) ⊔
                  ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal β) :=
              Monotone.map_max fun _ _ h ↦
                mul_le_mul_of_nonneg_left h (inv_natCast_ereal_nonneg' n)
            have hβ_log : ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal β) =
                ((-(m : ℝ) : ℝ) : EReal) := by
              rw [ENNReal.log_ofReal_of_pos hβ, Real.log_exp, ← EReal.coe_mul]
              congr 1
              have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [hn]
            rwa [hmul_max, hβ_log] at hlog
          have hlim_rhs : liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
                ENNReal.log (ℰ n (fun z ↦
                  EReal.exp (((n + 1 : ℕ) : EReal) * (f z : EReal)))).toENNReal) atTop ≤
              L_O ⊔ ((-(m : ℝ) : ℝ) : EReal) := by
            refine ereal_le_of_forall_pos_add_le' fun ε hε ↦ ?_
            have hlog2_tendsto : Tendsto
                (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹) * Real.log 2) atTop (𝓝 0) := by
              simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log 2)
            have hev : ∀ᶠ n in atTop, (((n + 1 : ℕ) : ℝ)⁻¹) * Real.log 2 ≤ ε :=
              hlog2_tendsto.eventually (Iic_mem_nhds hε)
            have hev_le : ∀ᶠ n in atTop,
                ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
                  ENNReal.log (ℰ n (fun z ↦
                    EReal.exp (((n + 1 : ℕ) : EReal) * (f z : EReal)))).toENNReal ≤
                (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
                  ENNReal.log (sublinearCapacity (ℰ n) O) ⊔ ((-(m : ℝ) : ℝ) : EReal)) +
                  (ε : EReal) := hev.mono fun n hn ↦ by
              refine (hstep n).trans ?_
              rw [add_comm _ (ε : EReal), ← EReal.coe_mul]
              exact add_le_add (EReal.coe_le_coe_iff.mpr hn) le_rfl
            calc liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
                    ENNReal.log (ℰ n (fun z ↦
                      EReal.exp (((n + 1 : ℕ) : EReal) * (f z : EReal)))).toENNReal) atTop
                ≤ liminf (fun n : ℕ ↦
                    (((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
                      ENNReal.log (sublinearCapacity (ℰ n) O) ⊔ ((-(m : ℝ) : ℝ) : EReal)) +
                      (ε : EReal)) atTop :=
                  liminf_le_liminf hev_le (by isBoundedDefault) (by isBoundedDefault)
              _ ≤ liminf (fun n : ℕ ↦
                    ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
                      ENNReal.log (sublinearCapacity (ℰ n) O) ⊔ ((-(m : ℝ) : ℝ) : EReal)) atTop +
                    (ε : EReal) :=
                  ereal_liminf_add_coe_le _ ε
              _ ≤ (L_O ⊔ ((-(m : ℝ) : ℝ) : EReal)) + (ε : EReal) :=
                  add_le_add (ereal_liminf_sup_const_le _ _) le_rfl
          have hlim_lhs : -((I x : ℝ≥0∞) : EReal) ≤
              liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
                ENNReal.log (ℰ n (fun z ↦
                  EReal.exp (((n + 1 : ℕ) : EReal) * (f z : EReal)))).toENNReal) atTop := by
            rw [(hLP hf).liminf_eq]
            calc -((I x : ℝ≥0∞) : EReal)
                = (f x : EReal) - (I x : EReal) := by rw [hfx, EReal.coe_zero, zero_sub]
              _ ≤ ⨆ y : E, (f y : EReal) - (I y : EReal) :=
                  le_iSup (fun y : E ↦ (f y : EReal) - (I y : EReal)) x
          exact hlim_lhs.trans hlim_rhs
      cases hIx : I x with
      | top => simp
      | coe r =>
        obtain ⟨m, hm⟩ := exists_nat_gt (r : ℝ)
        have h1 := hm_bound m
        rw [hIx, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg] at h1
        rcases le_max_iff.mp h1 with hL | hm'
        · rwa [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_neg]
        · rw [EReal.coe_le_coe_iff] at hm'; linarith
    have hneg_iInf : -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤ L_O := by
      have hL_le : L_O ≤ 0 := by
        refine (liminf_le_liminf (Eventually.of_forall fun n ↦
            mul_nonpos_of_nonneg_of_nonpos (inv_natCast_ereal_nonneg' n)
              ((ENNReal.log_monotone (sublinearCapacity_le_one (ℰ n) (hℰ n) hOm)).trans_eq
                ENNReal.log_one))
          (by isBoundedDefault) (by isBoundedDefault)).trans_eq (liminf_const 0)
      have h0L : 0 ≤ -L_O := EReal.neg_nonneg.mpr hL_le
      refine EReal.neg_le_of_neg_le ?_
      rw [← EReal.coe_toENNReal h0L, EReal.coe_ennreal_le_coe_ennreal_iff]
      refine le_iInf fun x ↦ le_iInf fun hxO ↦ ?_
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff, EReal.coe_toENNReal h0L]
      exact EReal.neg_le_of_neg_le (hpoint x hxO)
    exact hneg_iInf
  · have hC_bound := (satisfiesMLDP_iff.mp hMLDP).2 hC
    rwa [asympCapacityConcentration_apply, asympLogRate_def] at hC_bound

/-- Corollary 7.4 (`\label{muLDP}`, `main.tex:1057–1069`): equivalence between the
classical-limit monotone large deviation principle for capacities and the limit Laplace principle
for sublinear expectations. -/
theorem capacity_ldp_iff_lp {E : Type*} [TopologicalSpace E] [Preorder E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (ℰ : ℕ → (E → EReal) → EReal) (hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n))
    {I : E → ℝ≥0∞} {U : Set (Set E)} (hU : HasBasisUpperLower U)
    (hsep : HasMonotoneSeparation E) (hI_mono : Monotone I) (hI_lsc : LowerSemicontinuous I)
    (hcond : Order.IsNormallyOrderedSpace E ∨
      ∀ α : ℝ, ∃ K : Set E, IsCompact K ∧
        {x : E | (I x : EReal) ≤ (α : EReal)} = (lowerClosure K : Set E)) :
    ((∀ ⦃O : Set E⦄, IsOpenUpper O →
        -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤
          liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (sublinearCapacity (ℰ n) O)) atTop) ∧
      (∀ ⦃C : Set E⦄, IsClosedUpper C →
        limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (sublinearCapacity (ℰ n) C)) atTop ≤
          -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal))) ↔
    (∀ ⦃f : E → ℝ⦄, IsIncContBdd f →
      Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (ℰ n (fun x ↦ EReal.exp (((n + 1 : ℕ) : EReal) * (f x : EReal)))).toENNReal)
        atTop (𝓝 (⨆ x : E, (f x : EReal) - (I x : EReal)))) :=
  ⟨fun ⟨hlower, hupper⟩ _ hf ↦
      tendsto_log_exp_of_liminf_limsup_capacity ℰ hℰ hlower hupper hf,
    fun hLP ↦
      liminf_limsup_capacity_of_tendsto_log_exp ℰ hℰ hU hsep hI_mono hI_lsc hcond hLP⟩

end CapacityLaplace

section Remark58Real

/-- Sharp positive result for Remark 5.8 (`main.tex:853`) on $E = \mathbb{R}$: every increasing,
lower semicontinuous, coercive rate function $I : \mathbb{R} \to [0, \infty]$ has downwards
compactly generated sublevel sets $\{I \le \alpha\} = {\downarrow}K$ for every $\alpha \in
\mathbb{R}$. -/
theorem exists_compact_lowerClosure_sublevel_real_of_coercive {I : ℝ → ℝ≥0∞}
    (hI_mono : Monotone I) (hI_lsc : LowerSemicontinuous I)
    (hcoerc : ∀ α : ℝ, ∃ b : ℝ, (α : EReal) < (I b : EReal)) :
    ∀ α : ℝ, ∃ K : Set ℝ, IsCompact K ∧
      {x : ℝ | (I x : EReal) ≤ (α : EReal)} = (lowerClosure K : Set ℝ) := by
  intro α
  set S : Set ℝ := {x : ℝ | (I x : EReal) ≤ (α : EReal)}
  by_cases hS : S.Nonempty
  · obtain ⟨b, hb⟩ := hcoerc α
    have hS_bdd : BddAbove S := ⟨b, fun x hx ↦ by
      by_contra hlt; push Not at hlt
      have h1 : (I b : EReal) ≤ (I x : EReal) :=
        EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hI_mono hlt.le)
      exact not_lt_of_ge (h1.trans hx) hb⟩
    have hS_closed : IsClosed S := by
      by_cases hα : α < 0
      · exfalso
        rcases hS with ⟨x, hx⟩
        exact not_lt_of_ge ((EReal.coe_ennreal_nonneg (I x)).trans hx)
          (EReal.coe_lt_coe_iff.mpr hα)
      · push Not at hα
        have hEq : S = {x : ℝ | I x ≤ ENNReal.ofReal α} := by
          ext x
          change (I x : EReal) ≤ (α : EReal) ↔ I x ≤ ENNReal.ofReal α
          rw [show (α : EReal) = ((ENNReal.ofReal α : ℝ≥0∞) : EReal) by
            rw [EReal.coe_ennreal_ofReal, max_eq_left hα],
            EReal.coe_ennreal_le_coe_ennreal_iff]
        rw [hEq]
        exact hI_lsc.isClosed_preimage (ENNReal.ofReal α)
    set s : ℝ := sSup S
    have hs : s ∈ S := hS_closed.csSup_mem hS hS_bdd
    refine ⟨{s}, isCompact_singleton, Set.ext fun x ↦ ?_⟩
    constructor
    · intro hx
      exact mem_lowerClosure.mpr ⟨s, mem_singleton s, le_csSup hS_bdd hx⟩
    · intro hx
      rcases mem_lowerClosure.mp hx with ⟨y, hy, hxy⟩
      rw [mem_singleton_iff.mp hy] at hxy
      exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hI_mono hxy)).trans hs
  · rw [Set.not_nonempty_iff_eq_empty] at hS
    exact ⟨∅, isCompact_empty, by simp [hS]⟩

end Remark58Real

section JointNonVacuity

private lemma hasBasisUpperLower_real :
    HasBasisUpperLower {s : Set ℝ | IsOpen s} where
  isBasis := TopologicalSpace.isTopologicalBasis_opens
  upper_compat x y hxy Ux hUx hxUx := by
    refine ⟨(fun z : ℝ ↦ z - (y - x)) ⁻¹' Ux,
      IsOpen.preimage (f := fun z : ℝ ↦ z - (y - x)) (continuous_id.sub continuous_const) hUx,
      by simpa using hxUx, fun z hz ↦ ?_⟩
    exact mem_upperClosure.mpr ⟨z - (y - x), hz, by linarith⟩
  lower_compat x y hxy Uy hUy hyUy := by
    refine ⟨(fun z : ℝ ↦ z + (y - x)) ⁻¹' Uy,
      IsOpen.preimage (f := fun z : ℝ ↦ z + (y - x)) (continuous_id.add continuous_const) hUy,
      by simpa using hyUy, fun z hz ↦ ?_⟩
    exact mem_lowerClosure.mpr ⟨z + (y - x), hz, by linarith⟩

private lemma hasMonotoneSeparation_real : HasMonotoneSeparation ℝ where
  sep_closedUpper A hA x hxA := by
    rcases isClosedUpper_iff.mp hA with ⟨hA_cl, hA_up⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA_cl.isOpen_compl x hxA
    let f : ℝ → ℝ := fun z ↦ max 0 (min 1 ((z - x) / δ))
    have hf_cont : Continuous f :=
      continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const δ))
    have hf_mono : Monotone f := fun y z hyz ↦
      max_le_max le_rfl (min_le_min le_rfl
        (div_le_div_of_nonneg_right (sub_le_sub_right hyz x) hδ.le))
    refine ⟨f, hf_cont, hf_mono,
      fun z ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      by simp [f], fun z hzA ↦ ?_⟩
    have hzx : x + δ ≤ z := by
      by_contra hlt; push Not at hlt
      by_cases hxz : x ≤ z
      · have hmem : z ∈ Metric.ball x δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxz)]; linarith
        exact hball hmem hzA
      · exact hxA (hA_up (le_of_not_ge hxz) hzA)
    have hge : 1 ≤ (z - x) / δ := by rw [one_le_div hδ]; linarith
    simp [f, min_eq_left hge]
  sep_closedLower A hA x hxA := by
    rcases isClosedLower_iff.mp hA with ⟨hA_cl, hA_lo⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hA_cl.isOpen_compl x hxA
    let f : ℝ → ℝ := fun z ↦ max 0 (min 1 ((z - (x - δ)) / δ))
    have hf_cont : Continuous f :=
      continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const δ))
    have hf_mono : Monotone f := fun y z hyz ↦
      max_le_max le_rfl (min_le_min le_rfl
        (div_le_div_of_nonneg_right (sub_le_sub_right hyz _) hδ.le))
    refine ⟨f, hf_cont, hf_mono,
      fun z ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
      fun z hzA ↦ ?_, by simp [f, div_self hδ.ne']⟩
    have hzx : z ≤ x - δ := by
      by_contra hlt; push Not at hlt
      by_cases hzx' : z ≤ x
      · have hmem : z ∈ Metric.ball x δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hzx')]; linarith
        exact hball hmem hzA
      · exact hxA (hA_lo (le_of_not_ge hzx') hzA)
    have hle : (z - (x - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    simp [f, min_eq_right (hle.trans zero_le_one), max_eq_left hle]

/-- Joint non-vacuity witness for Corollary 7.4 (`capacity_ldp_iff_lp`) and Remark 5.8
(`exists_compact_lowerClosure_sublevel_real_of_coercive`): on $\mathbb{R}$ with the standard order,
a non-trivial sequence of two-measure upper previsions satisfies all hypotheses and both
equivalent conclusions of Corollary 7.4 with a strictly non-constant, coercive, lower
semicontinuous rate function $I : \mathbb{R} \to [0, \infty]$ taking values $0$, $1$, and $\infty$.
-/
theorem joint_nonvacuity_capacity_ldp_iff_lp :
    ∃ (ℰ : ℕ → (ℝ → EReal) → EReal) (I : ℝ → ℝ≥0∞) (U : Set (Set ℝ)),
      (∀ n, IsSublinearExpectationOnBorel (ℰ n)) ∧
      HasBasisUpperLower U ∧ HasMonotoneSeparation ℝ ∧ Monotone I ∧ LowerSemicontinuous I ∧
      (∀ α : ℝ, ∃ K : Set ℝ, IsCompact K ∧
        {x : ℝ | (I x : EReal) ≤ (α : EReal)} = (lowerClosure K : Set ℝ)) ∧
      (I 0 = 0 ∧ 0 < I 1 ∧ I 1 ≠ ⊤ ∧ I 2 = ⊤) ∧
      ((∀ ⦃O : Set ℝ⦄, IsOpenUpper O →
          -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤
            liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
              ENNReal.log (sublinearCapacity (ℰ n) O)) atTop) ∧
        (∀ ⦃C : Set ℝ⦄, IsClosedUpper C →
          limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (sublinearCapacity (ℰ n) C)) atTop ≤
            -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal))) ∧
      (∀ ⦃f : ℝ → ℝ⦄, IsIncContBdd f →
        Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (ℰ n (fun x ↦ EReal.exp (((n + 1 : ℕ) : EReal) * (f x : EReal)))).toENNReal)
          atTop (𝓝 (⨆ x : ℝ, (f x : EReal) - (I x : EReal)))) := by
  let p : ℕ → ℝ := fun n ↦ Real.exp (-((n + 1 : ℕ) : ℝ))
  have hp_pos : ∀ n, 0 < p n := fun n ↦ Real.exp_pos _
  have hp_lt_one : ∀ n, p n < 1 := fun n ↦ Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  let Q : ℕ → Measure ℝ := fun n ↦
    ENNReal.ofReal (1 - p n) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (p n) • Measure.dirac (1 : ℝ)
  have hQ_prob : ∀ n, IsProbabilityMeasure (Q n) := fun n ↦ ⟨by
    simp only [Q, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hp_lt_one n).le) (hp_pos n).le, sub_add_cancel,
      ENNReal.ofReal_one]⟩
  let Pset : ℕ → Set (Measure ℝ) := fun n ↦ {Measure.dirac (0 : ℝ), Q n}
  let ℰ : ℕ → (ℝ → EReal) → EReal := fun n ↦ upperPrevision (Pset n) id
  have hℰ : ∀ n, IsSublinearExpectationOnBorel (ℰ n) := fun n ↦
    isSublinearExpectationOnBorel_upperPrevision ⟨Measure.dirac 0, Or.inl rfl⟩
      (fun P hP ↦ by
        dsimp only [Pset] at hP
        rcases hP with rfl | hP'
        · infer_instance
        · rw [mem_singleton_iff.mp hP']; exact hQ_prob n)
      measurable_id
  let I : ℝ → ℝ≥0∞ := fun x ↦ if x ≤ 0 then 0 else if x ≤ 1 then 1 else ⊤
  have hI_mono : Monotone I := fun x y hxy ↦ by
    dsimp only [I]
    split_ifs <;> first | exact le_rfl | exact zero_le | exact le_top | linarith
  have hI_lsc : LowerSemicontinuous I := by
    refine lowerSemicontinuous_iff_isOpen_preimage.mpr fun c ↦ ?_
    change IsOpen {x : ℝ | c < I x}
    by_cases hc1 : 1 ≤ c
    · by_cases hct : c = ⊤
      · subst hct
        have hEq : {x : ℝ | (⊤ : ℝ≥0∞) < I x} = ∅ := by ext x; simp
        rw [hEq]; exact isOpen_empty
      · have hEq : {x : ℝ | c < I x} = Set.Ioi (1 : ℝ) := by
          ext x; dsimp only [I, mem_ofPred_eq, mem_Ioi]
          by_cases hx0 : x ≤ 0
          · simp [hx0, not_lt_of_ge zero_le, show ¬(1 < x) by linarith]
          · by_cases hx1 : x ≤ 1
            · simp [hx0, hx1, not_lt_of_ge hc1, not_lt_of_ge hx1]
            · simp [hx0, hx1, lt_top_iff_ne_top.mpr hct, lt_of_not_ge hx1]
        rw [hEq]; exact isOpen_Ioi
    · push Not at hc1
      have hEq : {x : ℝ | c < I x} = Set.Ioi (0 : ℝ) := by
        ext x; dsimp only [I, mem_ofPred_eq, mem_Ioi]
        by_cases hx0 : x ≤ 0
        · simp [hx0, not_lt_of_ge zero_le, not_lt_of_ge hx0]
        · by_cases hx1 : x ≤ 1
          · simp [hx0, hx1, hc1, lt_of_not_ge hx0]
          · simp [hx0, hx1, lt_of_lt_of_le hc1 le_top, lt_of_not_ge hx0]
      rw [hEq]; exact isOpen_Ioi
  have hI_comp : ∀ α : ℝ, ∃ K : Set ℝ, IsCompact K ∧
      {x : ℝ | (I x : EReal) ≤ (α : EReal)} = (lowerClosure K : Set ℝ) :=
    exists_compact_lowerClosure_sublevel_real_of_coercive hI_mono hI_lsc fun α ↦
      ⟨2, by
        have hI2 : I 2 = ⊤ := by simp [I]
        rw [hI2, EReal.coe_ennreal_top]; exact EReal.coe_lt_top α⟩
  have hcap : ∀ (n : ℕ) {A : Set ℝ}, MeasurableSet A →
      sublinearCapacity (ℰ n) A = max (Measure.dirac (0 : ℝ) A) (Q n A) := fun n A hA ↦ by
    have h1 : ∀ P : Measure ℝ,
        borelERealExpectation P id (fun x ↦ by classical exact if x ∈ A then (1 : EReal) else 0) =
          ((P A : ℝ≥0∞) : EReal) := fun P ↦ by
      have h := sublinearCapacity_borelERealExpectation P measurable_id hA
      rw [sublinearCapacity_def] at h
      have hnn : 0 ≤ borelERealExpectation P id
          (fun x ↦ by classical exact if x ∈ A then (1 : EReal) else 0) := by
        rw [borelERealExpectation_nonneg P id fun x ↦ by
          classical by_cases hx : x ∈ A <;> simp [hx]]
        exact EReal.coe_ennreal_nonneg _
      rw [← EReal.coe_toENNReal hnn, h]
      rfl
    rw [sublinearCapacity_def]
    dsimp only [ℰ]
    rw [upperPrevision_def]
    have hsup : (⨆ P ∈ Pset n, borelERealExpectation P id
          (fun x ↦ by classical exact if x ∈ A then (1 : EReal) else 0)) =
        (((max (Measure.dirac (0 : ℝ) A) (Q n A) : ℝ≥0∞) : EReal)) := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun P hP ↦ ?_
        dsimp only [Pset] at hP
        rcases hP with rfl | hP'
        · rw [h1]; exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_max_left _ _)
        · rw [mem_singleton_iff.mp hP', h1]
          exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_max_right _ _)
      · rcases le_total (Measure.dirac (0 : ℝ) A) (Q n A) with hle | hle
        · rw [max_eq_right hle, ← h1 (Q n)]
          exact le_biSup (fun P ↦ borelERealExpectation P id
            (fun x ↦ by classical exact if x ∈ A then (1 : EReal) else 0))
            (show Q n ∈ Pset n from mem_insert_of_mem _ (mem_singleton _))
        · rw [max_eq_left hle, ← h1 (Measure.dirac (0 : ℝ))]
          exact le_biSup (fun P ↦ borelERealExpectation P id
            (fun x ↦ by classical exact if x ∈ A then (1 : EReal) else 0))
            (show Measure.dirac (0 : ℝ) ∈ Pset n from mem_insert _ _)
    rw [hsup, EReal.toENNReal_coe]
  have hrate_eq : ∀ {A : Set ℝ}, MeasurableSet A → IsUpperSet A →
      ∀ n : ℕ, ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (sublinearCapacity (ℰ n) A) =
        -((⨅ x ∈ A, I x : ℝ≥0∞) : EReal) := fun {A} hAm hAup n ↦ by
    rw [hcap n hAm]
    by_cases h0 : (0 : ℝ) ∈ A
    · have h1 : (1 : ℝ) ∈ A := hAup (by norm_num : (0 : ℝ) ≤ 1) h0
      have hdir0 : Measure.dirac (0 : ℝ) A = 1 := by
        rw [Measure.dirac_apply' _ hAm, indicator_of_mem h0, Pi.one_apply]
      have hQn : Q n A = 1 := by
        simp only [Q, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ hAm, indicator_of_mem h0, indicator_of_mem h1, Pi.one_apply,
          mul_one]
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hp_lt_one n).le) (hp_pos n).le, sub_add_cancel,
          ENNReal.ofReal_one]
      have hinf : (⨅ x ∈ A, I x) = 0 := le_antisymm
        ((iInf_le_of_le (0 : ℝ) (iInf_le (fun _ ↦ I (0 : ℝ)) h0)).trans (by simp [I])) zero_le
      rw [hdir0, hQn, max_self, ENNReal.log_one, mul_zero, hinf, EReal.coe_ennreal_zero, neg_zero]
    · by_cases h1 : (1 : ℝ) ∈ A
      · have hdir0 : Measure.dirac (0 : ℝ) A = 0 := by
          rw [Measure.dirac_apply' _ hAm, indicator_of_notMem h0]
        have hQn : Q n A = ENNReal.ofReal (p n) := by
          simp only [Q, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Measure.dirac_apply' _ hAm, indicator_of_notMem h0, indicator_of_mem h1,
            Pi.one_apply, mul_zero, mul_one, zero_add]
        have hinf : (⨅ x ∈ A, I x) = 1 := by
          refine le_antisymm
            ((iInf_le_of_le (1 : ℝ) (iInf_le (fun _ ↦ I (1 : ℝ)) h1)).trans
              (by simp [I, show ¬((1 : ℝ) ≤ 0) by norm_num])) ?_
          refine le_iInf fun x ↦ le_iInf fun hx ↦ ?_
          have hx0 : ¬(x ≤ 0) := fun hle ↦ h0 (hAup hle hx)
          dsimp only [I]; split_ifs <;> simp_all
        rw [hdir0, hQn, max_eq_right zero_le, ENNReal.log_ofReal_of_pos (hp_pos n)]
        dsimp only [p]
        rw [Real.log_exp, ← EReal.coe_mul, hinf, EReal.coe_ennreal_one, ← EReal.coe_one,
          ← EReal.coe_neg]
        congr 1
        have hn : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [mul_neg, inv_mul_cancel₀ hn]
      · have hdir0 : Measure.dirac (0 : ℝ) A = 0 := by
          rw [Measure.dirac_apply' _ hAm, indicator_of_notMem h0]
        have hQn : Q n A = 0 := by
          simp only [Q, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul, Measure.dirac_apply' _ hAm, indicator_of_notMem h0, indicator_of_notMem h1,
            mul_zero, add_zero]
        have hinf : (⨅ x ∈ A, I x) = ⊤ := by
          rw [iInf_eq_top]; intro x
          rw [iInf_eq_top]; intro hx
          have hx0 : ¬(x ≤ 0) := fun hle ↦ h0 (hAup hle hx)
          have hx1 : ¬(x ≤ 1) := fun hle ↦ h1 (hAup hle hx)
          simp [I, hx0, hx1]
        rw [hdir0, hQn, max_self, ENNReal.log_zero,
          EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)), hinf, EReal.coe_ennreal_top,
          EReal.neg_top]
  have hLDP :
      (∀ ⦃O : Set ℝ⦄, IsOpenUpper O →
        -((⨅ x ∈ O, I x : ℝ≥0∞) : EReal) ≤
          liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
            ENNReal.log (sublinearCapacity (ℰ n) O)) atTop) ∧
      (∀ ⦃C : Set ℝ⦄, IsClosedUpper C →
        limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (sublinearCapacity (ℰ n) C)) atTop ≤
          -((⨅ x ∈ C, I x : ℝ≥0∞) : EReal)) :=
    ⟨fun O hO ↦ by
        simp only [hrate_eq (isOpenUpper_iff.mp hO).1.measurableSet (isOpenUpper_iff.mp hO).2,
          liminf_const, le_rfl],
      fun C hC ↦ by
        simp only [hrate_eq (isClosedUpper_iff.mp hC).1.measurableSet (isClosedUpper_iff.mp hC).2,
          limsup_const, le_rfl]⟩
  have hLP := (capacity_ldp_iff_lp ℰ hℰ hasBasisUpperLower_real hasMonotoneSeparation_real
    hI_mono hI_lsc (Or.inr hI_comp)).mp hLDP
  exact ⟨ℰ, I, {s : Set ℝ | IsOpen s}, hℰ, hasBasisUpperLower_real, hasMonotoneSeparation_real,
    hI_mono, hI_lsc, hI_comp,
    ⟨by simp [I], by simp [I, show ¬((1 : ℝ) ≤ 0) by norm_num],
      by simp [I, show ¬((1 : ℝ) ≤ 0) by norm_num], by simp [I]⟩,
    hLDP, hLP⟩

end JointNonVacuity

end Papers.arxiv_2103_15102
