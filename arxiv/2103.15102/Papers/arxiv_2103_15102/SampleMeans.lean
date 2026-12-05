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

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2103_15102.AsymptoticCapacities
public import Papers.arxiv_2103_15102.ConvexRate
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Analysis.Convex.Gauge
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Sample Means of i.i.d. Sequences: Subadditivity, Limit Existence, and Convexity

Formalization of the first part of Section 7.2 (`subsec:iid`, `main.tex:1007–1060`) of Kupper and
Zapata, *Weakly maxitive set functions and their possibility distributions* (`arXiv:2103.15102`),
under standard Lean axioms:

- `borelERealExpectation`: Borel expectation $\mathbb{E}_{\mathbb{P}}[f(X)]$ on $\overline{B}(E)$
  and verification that it forms a sublinear expectation with capacity
  $A \mapsto \mathbb{P}(X \in A)$.
- `sampleMeanConcentration` and `maxitiveIntegral_sampleMeanConcentration_eq`.
- Direct proofs of Petit's Propositions 12.5 and 12.2 using disjoint-block independence,
  shifted-block
  identical distribution, convexity, and the Minkowski gauge of convex open neighborhoods.
- Lemma 7.5: convexity of the minimal rate function $I_{\min}$ for
  sample means of an i.i.d. sequence in a locally convex Hausdorff topological real vector space.
-/

public section

namespace Papers.arxiv_2103_15102

open Filter Set Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise

section BorelExpectation

private lemma measurable_ereal_neg_toENNReal :
    Measurable (fun z : EReal ↦ (-z).toENNReal) :=
  measurable_ereal_toENNReal.comp measurable_neg

private lemma ereal_coe_toENNReal (r : ℝ) :
    ((r : ℝ) : EReal).toENNReal = ENNReal.ofReal r := by
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top r), EReal.toReal_coe]

private lemma ofReal_eq_ofReal_max (x : ℝ) :
    ENNReal.ofReal x = ENNReal.ofReal (max x 0) := by
  by_cases hx : 0 ≤ x
  · rw [max_eq_left hx]
  · have hx' : x ≤ 0 := (not_le.mp hx).le
    rw [max_eq_right hx', ENNReal.ofReal_of_nonpos hx', ENNReal.ofReal_zero]

private lemma ereal_sub_ennreal_le_self (a b : ℝ≥0∞) :
    ((a : EReal) - (b : EReal)) ≤ (a : EReal) := by
  rw [sub_eq_add_neg]
  exact add_le_of_nonpos_right
    (by simpa using EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_nonneg b))

private lemma ereal_sub_ennreal_add_le {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ≥0∞}
    (ha₁ : a₁ ≠ ⊤) (ha₂ : a₂ ≠ ⊤) (ha₃ : a₃ ≠ ⊤)
    (heq : a₁ + b₂ + b₃ = a₂ + a₃ + b₁) :
    ((a₁ : EReal) - (b₁ : EReal)) ≤
      ((a₂ : EReal) - (b₂ : EReal)) + ((a₃ : EReal) - (b₃ : EReal)) := by
  by_cases hb₂ : b₂ = ⊤
  · have hb₁ : b₁ = ⊤ := by
      have htop : a₂ + a₃ + b₁ = ⊤ := by rw [← heq, hb₂]; simp
      simpa [ha₂, ha₃] using htop
    have h2 : (a₂ : EReal) - (b₂ : EReal) = ⊥ := by simp [hb₂, EReal.sub_top]
    rw [hb₁, EReal.coe_ennreal_top, EReal.sub_top, h2, EReal.bot_add]
  by_cases hb₃ : b₃ = ⊤
  · have hb₁ : b₁ = ⊤ := by
      have htop : a₂ + a₃ + b₁ = ⊤ := by rw [← heq, hb₃]; simp
      simpa [ha₂, ha₃] using htop
    have h3 : (a₃ : EReal) - (b₃ : EReal) = ⊥ := by simp [hb₃, EReal.sub_top]
    rw [hb₁, EReal.coe_ennreal_top, EReal.sub_top, h3, EReal.add_bot]
  by_cases hb₁ : b₁ = ⊤
  · rw [hb₁, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
  have hr : a₁.toReal + b₂.toReal + b₃.toReal = a₂.toReal + a₃.toReal + b₁.toReal := by
    have h1 : (a₁ + b₂ + b₃).toReal = (a₂ + a₃ + b₁).toReal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha₁, hb₂⟩) hb₃,
      ENNReal.toReal_add ha₁ hb₂,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha₂, ha₃⟩) hb₁,
      ENNReal.toReal_add ha₂ ha₃] at h1
    exact h1
  rw [← EReal.coe_ennreal_toReal ha₁, ← EReal.coe_ennreal_toReal hb₁,
    ← EReal.coe_ennreal_toReal ha₂, ← EReal.coe_ennreal_toReal hb₂,
    ← EReal.coe_ennreal_toReal ha₃, ← EReal.coe_ennreal_toReal hb₃,
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

private lemma ereal_sub_ennreal_add_const_eq {a₁ a₂ b₁ b₂ : ℝ≥0∞}
    (ha₁ : a₁ ≠ ⊤) (ha₂ : a₂ ≠ ⊤) (c : ℝ)
    (heq : a₁ + b₂ + ENNReal.ofReal (-c) = a₂ + b₁ + ENNReal.ofReal c) :
    ((a₁ : EReal) - (b₁ : EReal)) = ((a₂ : EReal) - (b₂ : EReal)) + (c : EReal) := by
  by_cases hb₂ : b₂ = ⊤
  · have hb₁ : b₁ = ⊤ := by
      have htop : a₂ + b₁ + ENNReal.ofReal c = ⊤ := by rw [← heq, hb₂]; simp
      simpa [ha₂] using htop
    rw [hb₁, hb₂, EReal.coe_ennreal_top, EReal.sub_top, EReal.sub_top, EReal.bot_add]
  by_cases hb₁ : b₁ = ⊤
  · have htop : a₁ + b₂ + ENNReal.ofReal (-c) = ⊤ := by rw [heq, hb₁]; simp
    have hbot : False := by simp [ENNReal.add_eq_top, ha₁, hb₂] at htop
    exact hbot.elim
  have hr : a₁.toReal + b₂.toReal + (ENNReal.ofReal (-c)).toReal =
      a₂.toReal + b₁.toReal + (ENNReal.ofReal c).toReal := by
    have h1 : (a₁ + b₂ + ENNReal.ofReal (-c)).toReal =
        (a₂ + b₁ + ENNReal.ofReal c).toReal := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha₁, hb₂⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add ha₁ hb₂,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha₂, hb₁⟩) ENNReal.ofReal_ne_top,
      ENNReal.toReal_add ha₂ hb₁] at h1
    exact h1
  have hcm : (ENNReal.ofReal c).toReal - (ENNReal.ofReal (-c)).toReal = c := by
    by_cases hc : 0 ≤ c
    · rw [ENNReal.toReal_ofReal hc, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hc),
        ENNReal.toReal_zero, sub_zero]
    · have hc' : c < 0 := not_le.mp hc
      rw [ENNReal.ofReal_of_nonpos hc'.le, ENNReal.toReal_zero,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hc'.le), zero_sub, neg_neg]
  rw [← EReal.coe_ennreal_toReal ha₁, ← EReal.coe_ennreal_toReal hb₁,
    ← EReal.coe_ennreal_toReal ha₂, ← EReal.coe_ennreal_toReal hb₂,
    ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  linarith

private lemma point_add_toENNReal_id (a b : EReal) (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    (a + b).toENNReal + (-a).toENNReal + (-b).toENNReal =
      a.toENNReal + b.toENNReal + (-(a + b)).toENNReal := by
  cases a with
  | top => exact absurd rfl ha
  | bot =>
    have hab : (⊥ : EReal) + b = ⊥ := EReal.bot_add b
    simp [hab]
  | coe r =>
    cases b with
    | top => exact absurd rfl hb
    | bot =>
      have hab : (r : EReal) + ⊥ = ⊥ := EReal.add_bot (r : EReal)
      simp [hab]
    | coe s =>
      rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_neg,
        ereal_coe_toENNReal, ereal_coe_toENNReal, ereal_coe_toENNReal,
        ereal_coe_toENNReal, ereal_coe_toENNReal, ereal_coe_toENNReal,
        ofReal_eq_ofReal_max (r + s), ofReal_eq_ofReal_max (-r), ofReal_eq_ofReal_max (-s),
        ofReal_eq_ofReal_max r, ofReal_eq_ofReal_max s, ofReal_eq_ofReal_max (-(r + s)),
        ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
        ← ENNReal.ofReal_add (by positivity) (le_max_right _ _),
        ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
        ← ENNReal.ofReal_add (by positivity) (le_max_right _ _)]
      congr 1
      have h_id : ∀ t : ℝ, max t 0 - max (-t) 0 = t := fun t ↦ by
        rcases le_total t 0 with ht | ht <;> simp [ht]
      linarith [h_id (r + s), h_id r, h_id s]

private lemma point_add_coe_toENNReal_id (a : EReal) (ha : a ≠ ⊤) (c : ℝ) :
    (a + (c : EReal)).toENNReal + (-a).toENNReal + ENNReal.ofReal (-c) =
      a.toENNReal + (-(a + (c : EReal))).toENNReal + ENNReal.ofReal c := by
  cases a with
  | top => exact absurd rfl ha
  | bot => simp [EReal.bot_add]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_neg,
      ereal_coe_toENNReal, ereal_coe_toENNReal, ereal_coe_toENNReal, ereal_coe_toENNReal,
      ofReal_eq_ofReal_max (r + c), ofReal_eq_ofReal_max (-r), ofReal_eq_ofReal_max (-c),
      ofReal_eq_ofReal_max r, ofReal_eq_ofReal_max (-(r + c)), ofReal_eq_ofReal_max c,
      ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
      ← ENNReal.ofReal_add (by positivity) (le_max_right _ _),
      ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
      ← ENNReal.ofReal_add (by positivity) (le_max_right _ _)]
    congr 1
    have h_id : ∀ t : ℝ, max t 0 - max (-t) 0 = t := fun t ↦ by
      rcases le_total t 0 with ht | ht <;> simp [ht]
    linarith [h_id (r + c), h_id r, h_id c]

/-- The extended-real expectation
$\mathbb{E}_{\mathbb{P}}[f(X)] := \int f(X)^+\,d\mathbb{P} - \int f(X)^-\,d\mathbb{P}$
of a Borel function $f : E \to [-\infty, \infty]$ under a measure $\mathbb{P}$. On $\overline{B}(E)$
(bounded above), the positive part is finite, making the difference well-defined in
$[-\infty, \infty)$. -/
noncomputable def borelERealExpectation {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → E) (f : E → EReal) : EReal :=
  ((∫⁻ ω, (f (X ω)).toENNReal ∂P : ℝ≥0∞) : EReal) -
    ((∫⁻ ω, (-f (X ω)).toENNReal ∂P : ℝ≥0∞) : EReal)

theorem borelERealExpectation_def {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → E) (f : E → EReal) :
    borelERealExpectation P X f =
      ((∫⁻ ω, (f (X ω)).toENNReal ∂P : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, (-f (X ω)).toENNReal ∂P : ℝ≥0∞) : EReal) := by
  unfold borelERealExpectation; rfl

private lemma lintegral_toENNReal_ne_top_of_bddAbove {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} {f : E → EReal}
    (hf : ∃ M : ℝ, ∀ x, f x ≤ (M : EReal)) :
    ∫⁻ ω, (f (X ω)).toENNReal ∂P ≠ ⊤ := by
  rcases hf with ⟨M, hM⟩
  have hle : ∫⁻ ω, (f (X ω)).toENNReal ∂P ≤ ENNReal.ofReal (max M 0) * P Set.univ := by
    calc ∫⁻ ω, (f (X ω)).toENNReal ∂P
        ≤ ∫⁻ _, ENNReal.ofReal (max M 0) ∂P := lintegral_mono fun ω ↦ by
          refine (EReal.toENNReal_le_toENNReal ((hM (X ω)).trans
            (EReal.coe_le_coe_iff.mpr (le_max_left M 0)))).trans_eq ?_
          rw [ereal_coe_toENNReal]
      _ = ENNReal.ofReal (max M 0) * P Set.univ := lintegral_const _
  exact ne_of_lt (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top P _)))

/-- The Borel expectation `borelERealExpectation P X` is a sublinear expectation on
$\overline{B}(E)$ (`main.tex:1011`). -/
theorem isSublinearExpectationOnBorel_borelERealExpectation {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → E} (hX : Measurable X) :
    IsSublinearExpectationOnBorel (borelERealExpectation P X) where
  ne_top f hf := by
    rcases isBorelBddAbove_iff.mp hf with ⟨_, _, M, hM⟩
    rw [borelERealExpectation_def]
    have hp := lintegral_toENNReal_ne_top_of_bddAbove (P := P) (X := X) ⟨M, hM⟩
    refine ne_of_lt (lt_of_le_of_lt (ereal_sub_ennreal_le_self _ _) ?_)
    exact lt_top_iff_ne_top.mpr (mt EReal.coe_ennreal_eq_top_iff.mp hp)
  mono f g hf hg hle := by
    rw [borelERealExpectation_def, borelERealExpectation_def]
    have hp_pos : ∫⁻ ω, (f (X ω)).toENNReal ∂P ≤ ∫⁻ ω, (g (X ω)).toENNReal ∂P :=
      lintegral_mono fun ω ↦ EReal.toENNReal_le_toENNReal (hle (X ω))
    have hn_neg : ∫⁻ ω, (-g (X ω)).toENNReal ∂P ≤ ∫⁻ ω, (-f (X ω)).toENNReal ∂P :=
      lintegral_mono fun ω ↦ EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.mpr (hle (X ω)))
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hp_pos)
      (EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hn_neg))
  add_le f g hf hg := by
    rw [borelERealExpectation_def, borelERealExpectation_def, borelERealExpectation_def]
    rcases isBorelBddAbove_iff.mp hf with ⟨hf_m, hf_nt, Mf, hMf⟩
    rcases isBorelBddAbove_iff.mp hg with ⟨hg_m, hg_nt, Mg, hMg⟩
    have hfg_m : Measurable (fun ω ↦ f (X ω) + g (X ω)) := (hf_m.comp hX).add (hg_m.comp hX)
    have hp_fg : ∫⁻ ω, (f (X ω) + g (X ω)).toENNReal ∂P ≠ ⊤ :=
      lintegral_toENNReal_ne_top_of_bddAbove (P := P) (X := X)
        ⟨Mf + Mg, fun x ↦ (add_le_add (hMf x) (hMg x)).trans_eq (EReal.coe_add Mf Mg).symm⟩
    have hp_f : ∫⁻ ω, (f (X ω)).toENNReal ∂P ≠ ⊤ :=
      lintegral_toENNReal_ne_top_of_bddAbove (P := P) (X := X) ⟨Mf, hMf⟩
    have hp_g : ∫⁻ ω, (g (X ω)).toENNReal ∂P ≠ ⊤ :=
      lintegral_toENNReal_ne_top_of_bddAbove (P := P) (X := X) ⟨Mg, hMg⟩
    have hL1 := lintegral_add_left (measurable_ereal_toENNReal.comp hfg_m)
      (fun ω ↦ (-f (X ω)).toENNReal) (μ := P)
    have hL2 := lintegral_add_left ((measurable_ereal_toENNReal.comp hfg_m).add
      (measurable_ereal_neg_toENNReal.comp (hf_m.comp hX)))
      (fun ω ↦ (-g (X ω)).toENNReal) (μ := P)
    have hR1 := lintegral_add_left (measurable_ereal_toENNReal.comp (hf_m.comp hX))
      (fun ω ↦ (g (X ω)).toENNReal) (μ := P)
    have hR2 := lintegral_add_left ((measurable_ereal_toENNReal.comp (hf_m.comp hX)).add
      (measurable_ereal_toENNReal.comp (hg_m.comp hX)))
      (fun ω ↦ (-(f (X ω) + g (X ω))).toENNReal) (μ := P)
    dsimp only [Function.comp_def, Pi.add_apply] at hL1 hL2 hR1 hR2
    have hint : ∫⁻ ω, (f (X ω) + g (X ω)).toENNReal ∂P + ∫⁻ ω, (-f (X ω)).toENNReal ∂P +
        ∫⁻ ω, (-g (X ω)).toENNReal ∂P =
        ∫⁻ ω, (f (X ω)).toENNReal ∂P + ∫⁻ ω, (g (X ω)).toENNReal ∂P +
          ∫⁻ ω, (-(f (X ω) + g (X ω))).toENNReal ∂P := by
      rw [← hL1, ← hL2, ← hR1, ← hR2]
      exact lintegral_congr fun ω ↦ point_add_toENNReal_id _ _ (hf_nt (X ω)) (hg_nt (X ω))
    exact ereal_sub_ennreal_add_le hp_fg hp_f hp_g hint
  map_add_const f hf c := by
    rw [borelERealExpectation_def, borelERealExpectation_def]
    rcases isBorelBddAbove_iff.mp hf with ⟨hf_m, hf_nt, Mf, hMf⟩
    have hfc_m : Measurable (fun ω ↦ f (X ω) + (c : EReal)) := (hf_m.comp hX).add measurable_const
    have hp_fc : ∫⁻ ω, (f (X ω) + (c : EReal)).toENNReal ∂P ≠ ⊤ :=
      lintegral_toENNReal_ne_top_of_bddAbove (P := P) (X := X) (f := fun x ↦ f x + (c : EReal))
        ⟨Mf + c, fun x ↦ (add_le_add (hMf x) le_rfl).trans_eq (EReal.coe_add Mf c).symm⟩
    have hp_f : ∫⁻ ω, (f (X ω)).toENNReal ∂P ≠ ⊤ :=
      lintegral_toENNReal_ne_top_of_bddAbove (P := P) (X := X) ⟨Mf, hMf⟩
    have hcm : ∫⁻ _ : Ω, ENNReal.ofReal (-c) ∂P = ENNReal.ofReal (-c) := by
      rw [lintegral_const, measure_univ, mul_one]
    have hcp : ∫⁻ _ : Ω, ENNReal.ofReal c ∂P = ENNReal.ofReal c := by
      rw [lintegral_const, measure_univ, mul_one]
    have hL1 := lintegral_add_left (measurable_ereal_toENNReal.comp hfc_m)
      (fun ω ↦ (-f (X ω)).toENNReal) (μ := P)
    have hL2 := lintegral_add_left ((measurable_ereal_toENNReal.comp hfc_m).add
      (measurable_ereal_neg_toENNReal.comp (hf_m.comp hX)))
      (fun _ : Ω ↦ ENNReal.ofReal (-c)) (μ := P)
    have hR1 := lintegral_add_left (measurable_ereal_toENNReal.comp (hf_m.comp hX))
      (fun ω ↦ (-(f (X ω) + (c : EReal))).toENNReal) (μ := P)
    have hR2 := lintegral_add_left ((measurable_ereal_toENNReal.comp (hf_m.comp hX)).add
      (measurable_ereal_neg_toENNReal.comp hfc_m))
      (fun _ : Ω ↦ ENNReal.ofReal c) (μ := P)
    dsimp only [Function.comp_def, Pi.add_apply] at hL1 hL2 hR1 hR2
    have hint : ∫⁻ ω, (f (X ω) + (c : EReal)).toENNReal ∂P +
        ∫⁻ ω, (-f (X ω)).toENNReal ∂P + ENNReal.ofReal (-c) =
        ∫⁻ ω, (f (X ω)).toENNReal ∂P + ∫⁻ ω, (-(f (X ω) + (c : EReal))).toENNReal ∂P +
          ENNReal.ofReal c := by
      conv_lhs => rw [← hcm]
      conv_rhs => rw [← hcp]
      rw [← hL1, ← hL2, ← hR1, ← hR2]
      exact lintegral_congr fun ω ↦ point_add_coe_toENNReal_id _ (hf_nt (X ω)) c
    exact ereal_sub_ennreal_add_const_eq hp_fc hp_f c hint
  map_smul_nonneg f hf lam hlam := by
    rw [borelERealExpectation_def, borelERealExpectation_def]
    rcases isBorelBddAbove_iff.mp hf with ⟨hf_m, _, Mf, hMf⟩
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · simp
    have hlam_nn : (0 : EReal) ≤ (lam : EReal) := EReal.coe_nonneg.mpr hlam
    have hlam_en : ((lam : ℝ) : EReal).toENNReal = ENNReal.ofReal lam := ereal_coe_toENNReal lam
    have hp_pos : ∫⁻ ω, ((lam : EReal) * f (X ω)).toENNReal ∂P =
        ENNReal.ofReal lam * ∫⁻ ω, (f (X ω)).toENNReal ∂P := by
      have hm := lintegral_const_mul (ENNReal.ofReal lam)
        (measurable_ereal_toENNReal.comp (hf_m.comp hX)) (μ := P)
      dsimp only [Function.comp_def] at hm
      rw [← hm]
      exact lintegral_congr fun ω ↦ by rw [EReal.toENNReal_mul hlam_nn, hlam_en]
    have hn_neg : ∫⁻ ω, (-((lam : EReal) * f (X ω))).toENNReal ∂P =
        ENNReal.ofReal lam * ∫⁻ ω, (-f (X ω)).toENNReal ∂P := by
      have hm := lintegral_const_mul (ENNReal.ofReal lam)
        (measurable_ereal_neg_toENNReal.comp (hf_m.comp hX)) (μ := P)
      dsimp only [Function.comp_def] at hm
      rw [← hm]
      refine lintegral_congr fun ω ↦ ?_
      have hmul_neg : -((lam : EReal) * f (X ω)) = (lam : EReal) * (-f (X ω)) := by
        cases f (X ω) with
        | bot => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hlam_pos),
            EReal.mul_top_of_pos (EReal.coe_pos.mpr hlam_pos)]
        | top => simp [EReal.mul_bot_of_pos (EReal.coe_pos.mpr hlam_pos),
            EReal.mul_top_of_pos (EReal.coe_pos.mpr hlam_pos)]
        | coe r => rw [← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_mul]; ring_nf
      rw [hmul_neg, EReal.toENNReal_mul hlam_nn, hlam_en]
    rw [hp_pos, hn_neg]
    have hp_f : ∫⁻ ω, (f (X ω)).toENNReal ∂P ≠ ⊤ :=
      lintegral_toENNReal_ne_top_of_bddAbove (P := P) (X := X) ⟨Mf, hMf⟩
    set p : ℝ≥0∞ := ∫⁻ ω, (f (X ω)).toENNReal ∂P
    set n : ℝ≥0∞ := ∫⁻ ω, (-f (X ω)).toENNReal ∂P
    by_cases hn_top : n = ⊤
    · have hmul_top : ENNReal.ofReal lam * n = ⊤ := by
        rw [hn_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam_pos).ne']
      rw [hmul_top, hn_top, EReal.coe_ennreal_top, EReal.sub_top, EReal.sub_top,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr hlam_pos)]
    have hmul_p : ENNReal.ofReal lam * p ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp_f
    have hmul_n : ENNReal.ofReal lam * n ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn_top
    rw [← EReal.coe_ennreal_toReal hmul_p, ← EReal.coe_ennreal_toReal hmul_n,
      ← EReal.coe_ennreal_toReal hp_f, ← EReal.coe_ennreal_toReal hn_top,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam,
      ← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    ring

/-- The capacity associated to `borelERealExpectation P X` is the law
$A \mapsto \mathbb{P}(X \in A)$. -/
@[simp]
theorem sublinearCapacity_borelERealExpectation {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] (P : Measure Ω) {X : Ω → E} (hX : Measurable X)
    {A : Set E} (hA : MeasurableSet A) :
    sublinearCapacity (borelERealExpectation P X) A = P (X ⁻¹' A) := by
  classical
  rw [sublinearCapacity_def, borelERealExpectation_def]
  have h1 : (fun ω ↦ (if X ω ∈ A then (1 : EReal) else 0).toENNReal) =
      (X ⁻¹' A).indicator 1 := by
    ext ω; by_cases hω : X ω ∈ A
    · simp [hω, ← EReal.coe_one]
    · simp [hω]
  have h2 : (fun ω ↦ (-(if X ω ∈ A then (1 : EReal) else 0)).toENNReal) = fun _ ↦ 0 := by
    ext ω
    by_cases hω : X ω ∈ A
    · simp [hω, ← EReal.coe_one, ← EReal.coe_neg]
    · simp [hω]
  simp only [h1, h2, lintegral_zero, EReal.coe_ennreal_zero, sub_zero, EReal.toENNReal_coe]
  simp only [lintegral_indicator (hX hA), Pi.one_apply, setLIntegral_one]

/-- For a nonnegative function $g : E \to [0, \infty]$,
`borelERealExpectation P X g = ∫⁻ ω, (g (X ω)).toENNReal ∂P`. -/
theorem borelERealExpectation_nonneg {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → E) {g : E → EReal} (hg : ∀ x, 0 ≤ g x) :
    borelERealExpectation P X g = ((∫⁻ ω, (g (X ω)).toENNReal ∂P : ℝ≥0∞) : EReal) := by
  rw [borelERealExpectation_def]
  have h0 : (fun ω ↦ (-g (X ω)).toENNReal) = fun _ ↦ 0 := funext fun ω ↦ by
    rw [EReal.toENNReal_eq_zero_iff]
    simpa using EReal.neg_le_neg_iff.mpr (hg (X ω))
  simp [h0]

end BorelExpectation

section SampleMeanSetup

/-- The $n$-th sample mean $X_{n+1} = \frac{1}{n+1} \sum_{i=0}^{n} \xi_i$ of a sequence of
$E$-valued random variables (0-indexed so index `n : ℕ` corresponds to sample size `n + 1`). -/
noncomputable def sampleMean {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) : E :=
  (((n + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (n + 1), ξ i ω

theorem sampleMean_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    sampleMean ξ n ω = (((n + 1 : ℕ) : ℝ)⁻¹) • ∑ i ∈ Finset.range (n + 1), ξ i ω := by
  unfold sampleMean; rfl

/-- The block sample mean $\frac{1}{m} \sum_{i = a}^{a + m - 1} \xi_i$. -/
noncomputable def sampleMeanBlock {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ξ : ℕ → Ω → E) (a m : ℕ) (ω : Ω) : E :=
  ((m : ℝ)⁻¹) • ∑ i ∈ Finset.Ico a (a + m), ξ i ω

theorem sampleMeanBlock_def {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ξ : ℕ → Ω → E) (a m : ℕ) (ω : Ω) :
    sampleMeanBlock ξ a m ω = ((m : ℝ)⁻¹) • ∑ i ∈ Finset.Ico a (a + m), ξ i ω := by
  unfold sampleMeanBlock; rfl

lemma sampleMean_eq_sampleMeanBlock {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    sampleMean ξ n ω = sampleMeanBlock ξ 0 (n + 1) ω := by
  rw [sampleMean_def, sampleMeanBlock_def, Nat.zero_add, Finset.range_eq_Ico]

lemma measurable_sampleMean {Ω E : Type*} [MeasurableSpace Ω] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    {ξ : ℕ → Ω → E} (hξ : ∀ i, Measurable (ξ i)) (n : ℕ) :
    Measurable (sampleMean ξ n) := by
  unfold sampleMean
  exact (continuous_const_smul (((n + 1 : ℕ) : ℝ)⁻¹)).measurable.comp
    (Finset.measurable_sum _ fun i _ ↦ hξ i)

lemma measurable_sampleMeanBlock {Ω E : Type*} [MeasurableSpace Ω] [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    {ξ : ℕ → Ω → E} (hξ : ∀ i, Measurable (ξ i)) (a m : ℕ) :
    Measurable (sampleMeanBlock ξ a m) := by
  unfold sampleMeanBlock
  exact (continuous_const_smul ((m : ℝ)⁻¹)).measurable.comp
    (Finset.measurable_sum _ fun i _ ↦ hξ i)

lemma measurable_sampleMeanBlock_blockSigma {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (ξ : ℕ → Ω → E) (a m : ℕ) :
    Measurable[TauCeti.Probability.blockSigma ξ (Finset.Ico a (a + m) : Set ℕ)]
      (sampleMeanBlock ξ a m) := by
  unfold sampleMeanBlock
  refine (continuous_const_smul ((m : ℝ)⁻¹)).measurable.comp ?_
  exact Finset.measurable_sum (Finset.Ico a (a + m)) fun i hi ↦
    TauCeti.Probability.measurable_blockSigma_of_mem (Finset.mem_coe.mpr hi)

/-- Asymptotic concentration $J_A := \limsup_{n \to \infty} \frac{1}{n} \log \mathbb{P}(X_n \in A)$
associated to the sample means of $(\xi_i)$ (`main.tex:1011`). -/
noncomputable def sampleMeanConcentration {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → E) (hξ : ∀ i, Measurable (ξ i)) :
    Concentration E :=
  asympCapacityConcentration (fun n ↦ borelERealExpectation P (sampleMean ξ n))
    (fun n ↦ isSublinearExpectationOnBorel_borelERealExpectation P (measurable_sampleMean hξ n))

theorem sampleMeanConcentration_apply {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → E) (hξ : ∀ i, Measurable (ξ i))
    {A : Set E} (hA : MeasurableSet A) :
    sampleMeanConcentration P ξ hξ A =
      limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (sampleMean ξ n ⁻¹' A))) atTop := by
  unfold sampleMeanConcentration
  rw [asympCapacityConcentration_apply, asympLogRate_def]
  congr 2; ext n; congr 2
  exact sublinearCapacity_borelERealExpectation P (measurable_sampleMean hξ n) hA

theorem isWeaklyMaxitive_sampleMeanConcentration {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → E) (hξ : ∀ i, Measurable (ξ i)) :
    IsWeaklyMaxitive (sampleMeanConcentration P ξ hξ) := by
  unfold sampleMeanConcentration
  exact isWeaklyMaxitive_asympCapacityConcentration _ _

/-- Equation `\eqref{eq:repCramer}` (`main.tex:1013–1015`): for all
$f \in \overline{L}^\uparrow \cap \overline{U}^\uparrow$, the maxitive integral w.r.t.
`sampleMeanConcentration` equals
$\limsup_{n \to \infty} \frac{1}{n} \log \mathbb{E}[\exp(nf(X_n))]$. -/
theorem maxitiveIntegral_sampleMeanConcentration_eq {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (P : Measure Ω) [IsProbabilityMeasure P] (ξ : ℕ → Ω → E) (hξ : ∀ i, Measurable (ξ i))
    {f : E → EReal} (hfL : IsIncLscBddAbove f) (hfU : IsIncUscBddAbove f) :
    maxitiveIntegral (sampleMeanConcentration P ξ hξ) f =
      limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ ω, EReal.exp (((n + 1 : ℕ) : EReal) * f (sampleMean ξ n ω)) ∂P))
        atTop := by
  unfold sampleMeanConcentration
  rw [maxitiveIntegral_asympCapacityConcentration_eq_limsup_exp _ _ hfL hfU]
  congr 2; ext n; congr 2
  rw [borelERealExpectation_nonneg P (sampleMean ξ n) (fun _ ↦ EReal.coe_ennreal_nonneg _),
    EReal.toENNReal_coe]
  congr 1; ext ω; rw [EReal.toENNReal_coe]

end SampleMeanSetup

section BlockIndependenceAndIdentDistrib

private lemma iIndep_blockSigma_of_pairwise_disjoint {Ω ι κ : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] [MeasurableSpace Ω] {P : Measure Ω} {Z : ∀ i, Ω → β i}
    (hZ : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    (S : κ → Set ι) (hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b)) :
    iIndep (fun a ↦ TauCeti.Probability.blockSigma Z (S a)) P := by
  classical
  have hprob : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  rw [iIndep_iff]
  intro F A hA
  induction F using Finset.induction with
  | empty => simp
  | insert a F haF ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert haF,
      ← ih (fun b hb ↦ hA b (Finset.mem_insert_of_mem hb))]
    have hdisj' : Disjoint (S a) (⋃ b ∈ F, S b) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦ hdisj (fun hab ↦ haF (hab ▸ hb))
    have hind : Indep (TauCeti.Probability.blockSigma Z (S a))
        (TauCeti.Probability.blockSigma Z (⋃ b ∈ F, S b)) P :=
      TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZ_meas hdisj'
    have hAF : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ b ∈ F, S b)] (⋂ b ∈ F, A b) :=
      Finset.measurableSet_biInter F fun b hb ↦
        TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hb) _
          (hA b (Finset.mem_insert_of_mem hb))
    exact (Indep_iff _ _ P).mp hind (A a) (⋂ b ∈ F, A b) (hA a (Finset.mem_insert_self _ _)) hAF

lemma iIndepFun_of_measurable_blockSigma {Ω ι κ : Type*} {β : ι → Type*} {α : κ → Type*}
    [∀ i, MeasurableSpace (β i)] [∀ k, MeasurableSpace (α k)] [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ∀ i, Ω → β i} (hZ : iIndepFun Z P) (hZ_meas : ∀ i, Measurable (Z i))
    (S : κ → Set ι) (hdisj : Pairwise fun a b ↦ Disjoint (S a) (S b))
    (U : ∀ k, Ω → α k) (hU : ∀ k, Measurable[TauCeti.Probability.blockSigma Z (S k)] (U k)) :
    iIndepFun U P := by
  rw [iIndepFun_iff_iIndep]
  exact iIndep_of_iIndep_of_le (iIndep_blockSigma_of_pairwise_disjoint hZ hZ_meas S hdisj)
    fun k ↦ (hU k).comap_le

lemma identDistrib_sampleMeanBlock {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommMonoid E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    {P : Measure Ω} {ξ : ℕ → Ω → E} (h_indep : iIndepFun ξ P) (h_meas : ∀ i, Measurable (ξ i))
    (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (a m : ℕ) :
    IdentDistrib (sampleMeanBlock ξ a m) (sampleMeanBlock ξ 0 m) P P := by
  let Φ : (Fin m → E) → E := fun v ↦ ((m : ℝ)⁻¹) • ∑ j : Fin m, v j
  have hΦ : Measurable Φ := (continuous_const_smul ((m : ℝ)⁻¹)).measurable.comp
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j)
  let B : ℕ → Ω → Fin m → E := fun c ω j ↦ ξ (c + j) ω
  have h_eq : ∀ c ω, sampleMeanBlock ξ c m ω = Φ (B c ω) := fun c ω ↦ by
    rw [sampleMeanBlock_def]; congr 1
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
  have hB : ∀ c, P.map (B c) = Measure.pi (fun _ : Fin m ↦ P.map (ξ 0)) := fun c ↦ by
    have hind_c : iIndepFun (fun (j : Fin m) ω ↦ ξ (c + j) ω) P :=
      h_indep.precomp (g := fun j : Fin m ↦ c + j) fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)
    rw [hind_c.map_fun_eq_pi_map (fun j : Fin m ↦ (h_meas (c + j)).aemeasurable)]
    congr 1; funext j; exact (h_ident (c + j)).map_eq
  have hid_B : IdentDistrib (B a) (B 0) P P := {
    aemeasurable_fst := (Measurable.of_eval (fun j : Fin m ↦ h_meas (a + j))).aemeasurable
    aemeasurable_snd := (Measurable.of_eval (fun j : Fin m ↦ h_meas (0 + j))).aemeasurable
    map_eq := (hB a).trans (hB 0).symm
  }
  simpa only [show ∀ c, sampleMeanBlock ξ c m = Φ ∘ B c from fun c ↦ funext (h_eq c)] using
    hid_B.comp hΦ

end BlockIndependenceAndIdentDistrib

section Lemma7_4

private lemma sum_range_mul_blocks {Ω E : Type*} [AddCommMonoid E]
    (ξ : ℕ → Ω → E) (q m : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range (q * m), ξ i ω =
      ∑ j ∈ Finset.range q, ∑ i ∈ Finset.Ico (j * m) (j * m + m), ξ i ω := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, Finset.sum_range_add, ih,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]

private lemma sampleMean_mul_add_eq_avg_blocks {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ξ : ℕ → Ω → E) (q m r : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hr : 1 ≤ r) (ω : Ω) :
    sampleMean ξ (q * m + r - 1) ω =
      (((q * m : ℕ) : ℝ) / ((q * m + r : ℕ) : ℝ)) •
        (((q : ℝ)⁻¹) • ∑ j ∈ Finset.range q, sampleMeanBlock ξ (j * m) m ω) +
      ((r : ℝ) / ((q * m + r : ℕ) : ℝ)) • sampleMeanBlock ξ (q * m) r ω := by
  have hsum_split : ∑ i ∈ Finset.range (q * m + r), ξ i ω =
      (∑ j ∈ Finset.range q, ∑ i ∈ Finset.Ico (j * m) (j * m + m), ξ i ω) +
        ∑ i ∈ Finset.Ico (q * m) (q * m + r), ξ i ω := by
    rw [Finset.sum_range_add, sum_range_mul_blocks ξ q m ω,
      Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hq_pos : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr_pos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htot_pos : ((q * m + r : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : q * m + r - 1 + 1 = q * m + r := by omega
  rw [sampleMean_def, hsub, hsum_split, smul_add]
  congr 1
  · simp only [sampleMeanBlock_def, ← Finset.smul_sum, smul_smul]
    congr 1; push_cast; field_simp [hq_pos, hm_pos, htot_pos]
  · simp only [sampleMeanBlock_def, smul_smul]
    congr 1; push_cast; field_simp [hr_pos, htot_pos]

private lemma sampleMean_mul_eq_avg_blocks {Ω E : Type*} [AddCommMonoid E] [Module ℝ E]
    (ξ : ℕ → Ω → E) (q m : ℕ) (hq : 1 ≤ q) (hm : 1 ≤ m) (ω : Ω) :
    sampleMean ξ (q * m - 1) ω =
      ((q : ℝ)⁻¹) • ∑ j ∈ Finset.range q, sampleMeanBlock ξ (j * m) m ω := by
  have hq_pos : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqm : 1 ≤ q * m := Nat.mul_pos hq hm
  have hsub : q * m - 1 + 1 = q * m := Nat.sub_add_cancel hqm
  rw [sampleMean_def, hsub, sum_range_mul_blocks ξ q m ω]
  simp only [sampleMeanBlock_def, ← Finset.smul_sum, smul_smul]
  congr 1; push_cast; field_simp [hq_pos, hm_pos]

private lemma convex_avg_finset_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Set E} (hA : Convex ℝ A) {q : ℕ} (hq : 1 ≤ q) {x : ℕ → E}
    (hx : ∀ j ∈ Finset.range q, x j ∈ A) :
    ((q : ℝ)⁻¹) • ∑ j ∈ Finset.range q, x j ∈ A := by
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.smul_sum]
  exact hA.sum_mem (fun _ _ ↦ by positivity)
    (by simp [Finset.sum_const, nsmul_eq_mul, hq_ne]) hx

private lemma disjoint_Ico_mul_blocks (k m : ℕ) :
    Pairwise fun a b : Fin k ↦
      Disjoint (Finset.Ico (a.1 * m) (a.1 * m + m) : Set ℕ)
        (Finset.Ico (b.1 * m) (b.1 * m + m) : Set ℕ) := fun a b hab ↦ by
  dsimp only
  rw [Finset.disjoint_coe]
  refine Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
  simp only [Finset.mem_Ico] at hxa hxb
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · have hle : a.1 * m + m ≤ b.1 * m := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right m (show a.1 + 1 ≤ b.1 from hlt)
    omega
  · have hle : b.1 * m + m ≤ a.1 * m := by
      simpa [Nat.succ_mul] using Nat.mul_le_mul_right m (show b.1 + 1 ≤ a.1 from hgt)
    omega

private lemma pow_le_prob_sampleMean_of_convex {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    {P : Measure Ω} {ξ : ℕ → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, Measurable (ξ i)) (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {A : Set E} (hA_conv : Convex ℝ A) (hA_meas : MeasurableSet A) (k m : ℕ) :
    (P (sampleMean ξ m ⁻¹' A)) ^ (k + 1) ≤
      P (sampleMean ξ ((k + 1) * (m + 1) - 1) ⁻¹' A) := by
  let S : Fin (k + 1) → Set ℕ := fun j ↦
    (Finset.Ico (j.1 * (m + 1)) (j.1 * (m + 1) + (m + 1)) : Set ℕ)
  let U : Fin (k + 1) → Ω → E := fun j ↦ sampleMeanBlock ξ (j.1 * (m + 1)) (m + 1)
  have hindU : iIndepFun U P :=
    iIndepFun_of_measurable_blockSigma h_indep h_meas S (disjoint_Ico_mul_blocks (k + 1) (m + 1)) U
      fun j ↦ measurable_sampleMeanBlock_blockSigma ξ (j.1 * (m + 1)) (m + 1)
  have hsub : (⋂ j ∈ (Finset.univ : Finset (Fin (k + 1))), U j ⁻¹' A) ⊆
      sampleMean ξ ((k + 1) * (m + 1) - 1) ⁻¹' A := fun ω hω ↦ by
    rw [mem_preimage, sampleMean_mul_eq_avg_blocks ξ (k + 1) (m + 1) (Nat.succ_pos _)
      (Nat.succ_pos _) ω]
    refine convex_avg_finset_mem hA_conv (Nat.succ_pos _) fun j hj ↦ ?_
    exact Set.mem_iInter₂.mp hω ⟨j, Finset.mem_range.mp hj⟩ (Finset.mem_univ _)
  have hmeas_int := hindU.measure_inter_preimage_eq_mul Finset.univ (sets := fun _ ↦ A)
    (fun _ _ ↦ hA_meas)
  have hprob_eq : ∀ j : Fin (k + 1), P (U j ⁻¹' A) = P (sampleMean ξ m ⁻¹' A) := fun j ↦ by
    change P (sampleMeanBlock ξ (j.1 * (m + 1)) (m + 1) ⁻¹' A) = P (sampleMean ξ m ⁻¹' A)
    rw [show sampleMean ξ m = sampleMeanBlock ξ 0 (m + 1) from
      funext (sampleMean_eq_sampleMeanBlock ξ m)]
    have hid := identDistrib_sampleMeanBlock h_indep h_meas h_ident (j.1 * (m + 1)) (m + 1)
    exact hid.measure_mem_eq hA_meas
  calc (P (sampleMean ξ m ⁻¹' A)) ^ (k + 1)
      = ∏ _j : Fin (k + 1), P (sampleMean ξ m ⁻¹' A) := by simp
    _ = ∏ j : Fin (k + 1), P (U j ⁻¹' A) := Finset.prod_congr rfl fun j _ ↦ (hprob_eq j).symm
    _ = P (⋂ j ∈ (Finset.univ : Finset (Fin (k + 1))), U j ⁻¹' A) := hmeas_int.symm
    _ ≤ P (sampleMean ξ ((k + 1) * (m + 1) - 1) ⁻¹' A) := measure_mono hsub

private lemma measurableSet_of_isOpenOrClosedUpper {E : Type*} [TopologicalSpace E] [Preorder E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {A : Set E} (hA : IsOpenOrClosedUpper A) :
    MeasurableSet A :=
  (isOpenOrClosedUpper_iff.mp hA).elim (fun hO ↦ (isOpenUpper_iff.mp hO).1.measurableSet)
    (fun hC ↦ (isClosedUpper_iff.mp hC).1.measurableSet)

/-- **Lemma 7.4 / Petit Proposition 12.5**:
for every convex set $A \in \mathcal{OC}^\uparrow$,
$$J_A = \sup_{n \in \mathbb{N}} \frac{1}{n} \log \mathbb{P}(X_n \in A).$$ -/
theorem sampleMeanConcentration_eq_iSup_of_convex {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, Measurable (ξ i)) (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {A : Set E} (hA_conv : Convex ℝ A) (hA : IsOpenOrClosedUpper A) :
    sampleMeanConcentration P ξ h_meas A =
      ⨆ n : ℕ, ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (sampleMean ξ n ⁻¹' A)) := by
  have hAm := measurableSet_of_isOpenOrClosedUpper hA
  rw [sampleMeanConcentration_apply P ξ h_meas hAm]
  refine le_antisymm (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦
    le_iSup (fun m : ℕ ↦ ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P (sampleMean ξ m ⁻¹' A))) n)) ?_
  refine iSup_le fun m ↦ ?_
  let idx : ℕ → ℕ := fun k ↦ (k + 1) * (m + 1) - 1
  have h_sub_ge : ∀ k : ℕ, ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P (sampleMean ξ m ⁻¹' A)) ≤
      ((((idx k + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (sampleMean ξ (idx k) ⁻¹' A)) := fun k ↦ by
    have hmul_pos : 1 ≤ (k + 1) * (m + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos m)
    have hidx : idx k + 1 = (k + 1) * (m + 1) := Nat.sub_add_cancel hmul_pos
    have hlog := mul_le_mul_of_nonneg_left
      (ENNReal.log_monotone (pow_le_prob_sampleMean_of_convex h_indep h_meas h_ident
        hA_conv hAm k m))
      (EReal.coe_nonneg.mpr (by positivity : (0 : ℝ) ≤ ((idx k + 1 : ℕ) : ℝ)⁻¹))
    rw [ENNReal.log_pow] at hlog
    refine le_trans ?_ hlog
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    cases hlog_val : ENNReal.log (P (sampleMean ξ m ⁻¹' A)) with
    | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]; exact bot_le
    | top =>
      rw [EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_top_of_pos (by positivity : (0 : EReal) < ((k + 1 : ℕ) : EReal)),
        EReal.mul_top_of_pos (EReal.coe_pos.mpr (by positivity))]
    | coe r =>
      have hcast : ((k + 1 : ℕ) : EReal) = (((k + 1 : ℕ) : ℝ) : EReal) :=
        EReal.coe_natCast.symm
      rw [← mul_assoc, hcast, hidx, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
        EReal.coe_le_coe_iff]
      push_cast; field_simp [hk_ne, hm_ne]
      exact le_rfl
  have h_tend : Tendsto idx atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by
      dsimp [idx]
      have h1 : N + 1 ≤ (k + 1) * (m + 1) :=
        (Nat.succ_le_succ hk).trans (Nat.le_mul_of_pos_right (k + 1) (by omega : 0 < m + 1))
      omega⟩
  refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [frequently_atTop]
  intro N
  obtain ⟨k, hk⟩ := eventually_atTop.mp (h_tend.eventually (eventually_ge_atTop N))
  exact ⟨idx k, hk k le_rfl, h_sub_ge k⟩

private lemma convex_setOf_gauge_sub_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC_conv : Convex ℝ C) (hC_abs : Absorbent ℝ C) (x₀ : E) (r : ℝ) :
    Convex ℝ {x : E | gauge C (x - x₀) < r} := by
  by_cases hr : r ≤ 0
  · have h_eq : {x : E | gauge C (x - x₀) < r} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x hx ↦ not_le.mpr (lt_of_lt_of_le hx hr) (gauge_nonneg _)
    rw [h_eq]; exact convex_empty
  intro u hu v hv a b ha hb hab
  rw [mem_ofPred_eq] at hu hv ⊢
  have hsub : (a • u + b • v) - x₀ = a • (u - x₀) + b • (v - x₀) := by
    calc (a • u + b • v) - x₀
        = (a • u + b • v) - (a + b) • x₀ := by rw [hab, one_smul]
      _ = a • (u - x₀) + b • (v - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
  calc gauge C ((a • u + b • v) - x₀)
      = gauge C (a • (u - x₀) + b • (v - x₀)) := by rw [hsub]
    _ ≤ gauge C (a • (u - x₀)) + gauge C (b • (v - x₀)) := gauge_add_le hC_conv hC_abs _ _
    _ = a * gauge C (u - x₀) + b * gauge C (v - x₀) := by
        rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]
    _ < a * r + b * r := by
        rcases ha.eq_or_lt with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; simpa using hv
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu ha_pos)
            (mul_le_mul_of_nonneg_left hv.le hb)
    _ = r := by rw [← add_mul, hab, one_mul]

private lemma prob_rem_add_blocks_le_convex_open {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    {P : Measure Ω} {ξ : ℕ → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, Measurable (ξ i)) (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {C : Set E} (hC_conv : Convex ℝ C) (hC_open : IsOpen C) (h0C : (0 : E) ∈ C)
    (x₀ : E) (m k M q r : ℕ) (hq : (k + 2) * (M + 1) + 1 ≤ q) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    P (sampleMean ξ m ⁻¹' {x : E | gauge C (x - x₀) < 1 - ((k + 2 : ℕ) : ℝ)⁻¹}) ^ q *
      P (sampleMeanBlock ξ 0 r ⁻¹' {y : E | gauge C (y - x₀) < ((M + 1 : ℕ) : ℝ)}) ≤
      P (sampleMean ξ (q * (m + 1) + r - 1) ⁻¹' {x : E | gauge C (x - x₀) < 1}) := by
  have hC_abs : Absorbent ℝ C := absorbent_nhds_zero (hC_open.mem_nhds h0C)
  have hg_cont : Continuous (fun x : E ↦ gauge C (x - x₀)) :=
    (continuous_gauge hC_conv (hC_open.mem_nhds h0C)).comp (continuous_id.sub continuous_const)
  let O_k : Set E := {x : E | gauge C (x - x₀) < 1 - ((k + 2 : ℕ) : ℝ)⁻¹}
  let B_M : Set E := {y : E | gauge C (y - x₀) < ((M + 1 : ℕ) : ℝ)}
  let O_1 : Set E := {x : E | gauge C (x - x₀) < 1}
  have hOk_m : MeasurableSet O_k := (isOpen_Iio.preimage hg_cont).measurableSet
  have hBM_m : MeasurableSet B_M := (isOpen_Iio.preimage hg_cont).measurableSet
  have hOk_conv : Convex ℝ O_k := convex_setOf_gauge_sub_lt hC_conv hC_abs x₀ _
  let S : Fin (q + 1) → Set ℕ := fun j ↦
    if hj : j.1 < q then (Finset.Ico (j.1 * (m + 1)) (j.1 * (m + 1) + (m + 1)) : Set ℕ)
    else (Finset.Ico (q * (m + 1)) (q * (m + 1) + r) : Set ℕ)
  have hdisj : Pairwise fun a b : Fin (q + 1) ↦ Disjoint (S a) (S b) := fun a b hab ↦ by
    dsimp only [S]
    by_cases ha : a.1 < q <;> by_cases hb : b.1 < q
    · simp only [ha, hb, ↓reduceDIte, Finset.disjoint_coe]
      refine Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
      simp only [Finset.mem_Ico] at hxa hxb
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · have hle : a.1 * (m + 1) + (m + 1) ≤ b.1 * (m + 1) := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right (m + 1) (show a.1 + 1 ≤ b.1 from hlt)
        omega
      · have hle : b.1 * (m + 1) + (m + 1) ≤ a.1 * (m + 1) := by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right (m + 1) (show b.1 + 1 ≤ a.1 from hgt)
        omega
    · simp only [ha, hb, ↓reduceDIte, Finset.disjoint_coe]
      refine Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
      simp only [Finset.mem_Ico] at hxa hxb
      have hle : a.1 * (m + 1) + (m + 1) ≤ q * (m + 1) := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (m + 1) (show a.1 + 1 ≤ q from ha)
      omega
    · simp only [ha, hb, ↓reduceDIte, Finset.disjoint_coe]
      refine Finset.disjoint_left.mpr fun x hxa hxb ↦ ?_
      simp only [Finset.mem_Ico] at hxa hxb
      have hle : b.1 * (m + 1) + (m + 1) ≤ q * (m + 1) := by
        simpa [Nat.succ_mul] using Nat.mul_le_mul_right (m + 1) (show b.1 + 1 ≤ q from hb)
      omega
    · exact absurd (Fin.ext (by omega : a.1 = b.1)) hab
  let U : Fin (q + 1) → Ω → E := fun j ↦
    if j.1 < q then sampleMeanBlock ξ (j.1 * (m + 1)) (m + 1)
    else sampleMeanBlock ξ (q * (m + 1)) r
  have hU_meas : ∀ j : Fin (q + 1),
      Measurable[TauCeti.Probability.blockSigma ξ (S j)] (U j) := fun j ↦ by
    by_cases hj : j.1 < q
    · have hSj : S j = (Finset.Ico (j.1 * (m + 1)) (j.1 * (m + 1) + (m + 1)) : Set ℕ) := by
        dsimp only [S]; simp [hj]
      have hUj : U j = sampleMeanBlock ξ (j.1 * (m + 1)) (m + 1) := by dsimp only [U]; simp [hj]
      rw [hSj, hUj]
      exact measurable_sampleMeanBlock_blockSigma ξ (j.1 * (m + 1)) (m + 1)
    · have hSj : S j = (Finset.Ico (q * (m + 1)) (q * (m + 1) + r) : Set ℕ) := by
        dsimp only [S]; simp [hj]
      have hUj : U j = sampleMeanBlock ξ (q * (m + 1)) r := by dsimp only [U]; simp [hj]
      rw [hSj, hUj]
      exact measurable_sampleMeanBlock_blockSigma ξ (q * (m + 1)) r
  have hindU : iIndepFun U P := iIndepFun_of_measurable_blockSigma h_indep h_meas S hdisj U hU_meas
  let sets : Fin (q + 1) → Set E := fun j ↦ if j.1 < q then O_k else B_M
  have hsets_m : ∀ j ∈ (Finset.univ : Finset (Fin (q + 1))), MeasurableSet (sets j) := fun j _ ↦ by
    dsimp only [sets]; split_ifs <;> [exact hOk_m; exact hBM_m]
  have hsub : (⋂ j ∈ (Finset.univ : Finset (Fin (q + 1))), U j ⁻¹' sets j) ⊆
      sampleMean ξ (q * (m + 1) + r - 1) ⁻¹' O_1 := fun ω hω ↦ by
    have hW_mem : ((q : ℝ)⁻¹) • ∑ j ∈ Finset.range q, sampleMeanBlock ξ (j * (m + 1)) (m + 1) ω ∈
        O_k := by
      refine convex_avg_finset_mem hOk_conv (by omega) fun j hj ↦ ?_
      have hj' : j < q := Finset.mem_range.mp hj
      have hm_ev := Set.mem_iInter₂.mp hω ⟨j, Nat.lt_succ_of_lt hj'⟩ (Finset.mem_univ _)
      simpa [U, sets, hj'] using hm_ev
    have hY_mem : sampleMeanBlock ξ (q * (m + 1)) r ω ∈ B_M := by
      have hm_ev := Set.mem_iInter₂.mp hω ⟨q, Nat.lt_succ_self q⟩ (Finset.mem_univ _)
      simpa [U, sets] using hm_ev
    rw [mem_preimage, mem_ofPred_eq, sampleMean_mul_add_eq_avg_blocks ξ q (m + 1) r
      (by omega) (Nat.succ_pos m) hr1 ω]
    let W := ((q : ℝ)⁻¹) • ∑ j ∈ Finset.range q, sampleMeanBlock ξ (j * (m + 1)) (m + 1) ω
    let Y := sampleMeanBlock ξ (q * (m + 1)) r ω
    let α : ℝ := ((q * (m + 1) : ℕ) : ℝ) / ((q * (m + 1) + r : ℕ) : ℝ)
    let β : ℝ := (r : ℝ) / ((q * (m + 1) + r : ℕ) : ℝ)
    have hq_pos : 0 < q := by omega
    have hα_pos : 0 ≤ α := by positivity
    have hβ_pos : 0 ≤ β := by positivity
    have hαβ : α + β = 1 := by
      dsimp only [α, β]
      have htot : (q : ℝ) * ((m : ℝ) + 1) + (r : ℝ) ≠ 0 := by positivity
      push_cast; rw [← add_div, div_self htot]
    have hdiff : (α • W + β • Y) - x₀ = α • (W - x₀) + β • (Y - x₀) := by
      calc (α • W + β • Y) - x₀
          = (α • W + β • Y) - (α + β) • x₀ := by rw [hαβ, one_smul]
        _ = α • (W - x₀) + β • (Y - x₀) := by rw [add_smul, smul_sub, smul_sub]; abel
    have hW_lt : gauge C (W - x₀) < 1 - ((k + 2 : ℕ) : ℝ)⁻¹ := hW_mem
    have hY_lt : gauge C (Y - x₀) < ((M + 1 : ℕ) : ℝ) := hY_mem
    have htot_pos : (0 : ℝ) < ((q * (m + 1) + r : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    have hα_strict : 0 < α := by
      dsimp only [α]
      have hnum : (0 : ℝ) < ((q * (m + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by positivity)
      exact div_pos hnum htot_pos
    have h_alg : α * (1 - ((k + 2 : ℕ) : ℝ)⁻¹) + β * ((M + 1 : ℕ) : ℝ) ≤ 1 := by
      have hk_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hq_real : (((k + 2) * (M + 1) : ℕ) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (by omega : (k + 2) * (M + 1) ≤ q)
      have hrm_real : (r : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ m + 1)
      have hm1_nn : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
      have hM1_nn : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by positivity
      have h_cross : (r : ℝ) * ((M + 1 : ℕ) : ℝ) ≤
          ((q * (m + 1) : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)⁻¹ := by
        calc (r : ℝ) * ((M + 1 : ℕ) : ℝ)
            ≤ ((m + 1 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hrm_real hM1_nn
          _ = (((k + 2) * (M + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)⁻¹ := by
              push_cast; field_simp [hk_pos.ne']
          _ ≤ (q : ℝ) * ((m + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq_real hm1_nn) (by positivity)
          _ = ((q * (m + 1) : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)⁻¹ := by push_cast; rfl
      have h_rM1 : (r : ℝ) * (((M + 1 : ℕ) : ℝ) - 1) ≤ (r : ℝ) * ((M + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg r)
      have hsub_le : α * (1 - ((k + 2 : ℕ) : ℝ)⁻¹) + β * ((M + 1 : ℕ) : ℝ) - (α + β) ≤ 0 := by
        dsimp only [α, β]
        rw [show ((q * (m + 1) : ℕ) : ℝ) / ((q * (m + 1) + r : ℕ) : ℝ) *
            (1 - ((k + 2 : ℕ) : ℝ)⁻¹) +
            (r : ℝ) / ((q * (m + 1) + r : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) -
            (((q * (m + 1) : ℕ) : ℝ) / ((q * (m + 1) + r : ℕ) : ℝ) +
            (r : ℝ) / ((q * (m + 1) + r : ℕ) : ℝ)) =
            ((r : ℝ) * (((M + 1 : ℕ) : ℝ) - 1) -
              ((q * (m + 1) : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)⁻¹) /
              ((q * (m + 1) + r : ℕ) : ℝ) by ring]
        exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h_rM1.trans h_cross)) htot_pos.le
      linarith [hαβ, hsub_le]
    calc gauge C ((α • W + β • Y) - x₀)
        = gauge C (α • (W - x₀) + β • (Y - x₀)) := by rw [hdiff]
      _ ≤ gauge C (α • (W - x₀)) + gauge C (β • (Y - x₀)) := gauge_add_le hC_conv hC_abs _ _
      _ = α * gauge C (W - x₀) + β * gauge C (Y - x₀) := by
          rw [gauge_smul_of_nonneg hα_pos, gauge_smul_of_nonneg hβ_pos, smul_eq_mul, smul_eq_mul]
      _ < α * (1 - ((k + 2 : ℕ) : ℝ)⁻¹) + β * ((M + 1 : ℕ) : ℝ) :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hW_lt hα_strict)
            (mul_le_mul_of_nonneg_left hY_lt.le hβ_pos)
      _ ≤ 1 := h_alg
  have hmeas_int := hindU.measure_inter_preimage_eq_mul Finset.univ hsets_m
  have hprob_eq : ∀ j : Fin (q + 1), P (U j ⁻¹' sets j) =
      if j.1 < q then P (sampleMean ξ m ⁻¹' O_k)
      else P (sampleMeanBlock ξ 0 r ⁻¹' B_M) := fun j ↦ by
    by_cases hj : j.1 < q
    · simp only [U, sets, hj, ↓reduceIte]
      rw [show sampleMean ξ m = sampleMeanBlock ξ 0 (m + 1) from
        funext (sampleMean_eq_sampleMeanBlock ξ m)]
      have hid := identDistrib_sampleMeanBlock h_indep h_meas h_ident (j.1 * (m + 1)) (m + 1)
      exact hid.measure_mem_eq hOk_m
    · simp only [U, sets, hj, ↓reduceIte]
      exact (identDistrib_sampleMeanBlock h_indep h_meas h_ident (q * (m + 1)) r).measure_mem_eq
        hBM_m
  have hprod : ∏ j : Fin (q + 1), P (U j ⁻¹' sets j) =
      P (sampleMean ξ m ⁻¹' O_k) ^ q * P (sampleMeanBlock ξ 0 r ⁻¹' B_M) := by
    rw [Fin.prod_univ_castSucc]
    have hhead : (∏ i : Fin q, P (U i.castSucc ⁻¹' sets i.castSucc)) =
        P (sampleMean ξ m ⁻¹' O_k) ^ q := by
      have heq : ∀ i : Fin q, P (U i.castSucc ⁻¹' sets i.castSucc) = P (sampleMean ξ m ⁻¹' O_k) :=
        fun i ↦ by rw [hprob_eq i.castSucc, Fin.val_castSucc]; simp [i.isLt]
      simp [heq]
    have hlast : P (U (Fin.last q) ⁻¹' sets (Fin.last q)) =
        P (sampleMeanBlock ξ 0 r ⁻¹' B_M) := by
      rw [hprob_eq (Fin.last q), Fin.val_last]; simp
    rw [hhead, hlast]
  calc P (sampleMean ξ m ⁻¹' O_k) ^ q * P (sampleMeanBlock ξ 0 r ⁻¹' B_M)
      = ∏ j : Fin (q + 1), P (U j ⁻¹' sets j) := hprod.symm
    _ = P (⋂ j ∈ (Finset.univ : Finset (Fin (q + 1))), U j ⁻¹' sets j) := hmeas_int.symm
    _ ≤ P (sampleMean ξ (q * (m + 1) + r - 1) ⁻¹' O_1) := measure_mono hsub

private lemma liminf_convex_open_block_ge {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    {P : Measure Ω} {ξ : ℕ → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, Measurable (ξ i)) (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {O : Set E} (hO_conv : Convex ℝ O) (hO_open : IsOpen O) (m : ℕ) :
    ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (sampleMean ξ m ⁻¹' O)) ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (sampleMean ξ n ⁻¹' O))) atTop := by
  have : IsProbabilityMeasure P := h_indep.isProbabilityMeasure
  by_cases hpm : P (sampleMean ξ m ⁻¹' O) = 0
  · rw [hpm, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
    exact bot_le
  have hOne : O.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hpm
  rcases hOne with ⟨x₀, hx₀⟩
  let C : Set E := (fun z : E ↦ x₀ + z) ⁻¹' O
  have hC_open : IsOpen C := hO_open.preimage (continuous_const.add continuous_id)
  have h0C : (0 : E) ∈ C := by simpa [C] using hx₀
  have hC_conv : Convex ℝ C := hO_conv.affine_preimage (AffineMap.const ℝ E x₀ + AffineMap.id ℝ E)
  have hO_eq : O = {x : E | gauge C (x - x₀) < 1} := by
    have hgauge := setOfPred_gauge_lt_one_eq_self_of_isOpen hC_conv h0C hC_open
    ext x
    have hx : x ∈ O ↔ x - x₀ ∈ C := by simp [C, add_sub_cancel]
    rw [hx]
    exact (Set.ext_iff.mp hgauge (x - x₀)).symm
  let O_sub : ℕ → Set E := fun k ↦ {x : E | gauge C (x - x₀) < 1 - ((k + 2 : ℕ) : ℝ)⁻¹}
  have hO_mono : Monotone O_sub := fun k₁ k₂ hk x hx ↦ by
    rw [mem_ofPred_eq] at hx ⊢
    have hle : ((k₂ + 2 : ℕ) : ℝ)⁻¹ ≤ ((k₁ + 2 : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 2)
    linarith
  have hO_union : (⋃ k : ℕ, O_sub k) = O := by
    rw [hO_eq]; ext x; dsimp only [O_sub]; simp only [mem_iUnion, mem_ofPred_eq]
    refine ⟨fun ⟨k, hk⟩ ↦ lt_trans hk (sub_lt_self _ (by positivity)), fun hx ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
    refine ⟨k, ?_⟩
    have h1 : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ 1 / ((k : ℝ) + 1) := by
      rw [one_div]; exact inv_anti₀ (by positivity) (by push_cast; linarith)
    linarith
  let B_ball : ℕ → Set E := fun M ↦ {y : E | gauge C (y - x₀) < ((M + 1 : ℕ) : ℝ)}
  have hB_mono : Monotone B_ball := fun M₁ M₂ hM y hy ↦ by
    rw [mem_ofPred_eq] at hy ⊢
    exact hy.trans_le (by exact_mod_cast Nat.add_le_add_right hM 1)
  have hB_union : (⋃ M : ℕ, B_ball M) = Set.univ := by
    ext y; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨M, hM⟩ := exists_nat_gt (gauge C (y - x₀))
    exact ⟨M, hM.trans (by push_cast; linarith)⟩
  have hM_exists : ∃ M : ℕ, ∀ r ∈ Finset.Ico 1 (m + 1),
      0 < P (sampleMeanBlock ξ 0 r ⁻¹' B_ball M) := by
    have h_each : ∀ r : ℕ, ∃ M₀ : ℕ, ∀ M ≥ M₀, 0 < P (sampleMeanBlock ξ 0 r ⁻¹' B_ball M) := by
      intro r
      have h_tend : Tendsto (fun M ↦ P (sampleMeanBlock ξ 0 r ⁻¹' B_ball M)) atTop (𝓝 1) := by
        have ht := tendsto_measure_iUnion_atTop (μ := P)
          (s := fun M ↦ sampleMeanBlock ξ 0 r ⁻¹' B_ball M)
          (fun M₁ M₂ hM ↦ preimage_mono (hB_mono hM))
        have huniv : (⋃ M : ℕ, sampleMeanBlock ξ 0 r ⁻¹' B_ball M) = Set.univ := by
          rw [← preimage_iUnion, hB_union, preimage_univ]
        simpa only [huniv, measure_univ, Function.comp_def] using ht
      obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (h_tend.eventually (Ioi_mem_nhds zero_lt_one))
      exact ⟨M₀, hM₀⟩
    choose fM hfM using h_each
    refine ⟨(Finset.Ico 1 (m + 1)).sup fM, fun r hr ↦
      hfM r _ (Finset.le_sup hr)⟩
  rcases hM_exists with ⟨M, hM_pos⟩
  let c_rem : ℝ≥0∞ := if hne : (Finset.Ico 1 (m + 1)).Nonempty
    then (Finset.Ico 1 (m + 1)).inf' hne (fun r ↦ P (sampleMeanBlock ξ 0 r ⁻¹' B_ball M))
    else 1
  have hc_pos : 0 < c_rem := by
    dsimp only [c_rem]; split_ifs with hne
    · rw [Finset.lt_inf'_iff]; exact fun r hr ↦ hM_pos r hr
    · exact zero_lt_one
  have hc_le_one : c_rem ≤ 1 := by
    dsimp only [c_rem]; split_ifs with hne
    · obtain ⟨r₀, hr₀⟩ := hne
      exact (Finset.inf'_le _ hr₀).trans prob_le_one
    · exact le_rfl
  have hc_ne_top : c_rem ≠ ⊤ := ne_of_lt (hc_le_one.trans_lt ENNReal.one_lt_top)
  have hc_log_coe : ENNReal.log c_rem = (Real.log c_rem.toReal : EReal) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hc_ne_top]
    exact ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos hc_pos.ne' hc_ne_top)
  have h_tend_O : Tendsto (fun k ↦ P (sampleMean ξ m ⁻¹' O_sub k)) atTop
      (𝓝 (P (sampleMean ξ m ⁻¹' O))) := by
    have ht := tendsto_measure_iUnion_atTop (μ := P)
      (s := fun k ↦ sampleMean ξ m ⁻¹' O_sub k)
      (fun k₁ k₂ hk ↦ preimage_mono (hO_mono hk))
    have hpre : (⋃ k : ℕ, sampleMean ξ m ⁻¹' O_sub k) = sampleMean ξ m ⁻¹' O := by
      rw [← preimage_iUnion, hO_union]
    simpa only [hpre, Function.comp_def] using ht
  have hk_bound : ∀ k : ℕ, 0 < P (sampleMean ξ m ⁻¹' O_sub k) →
      ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (sampleMean ξ m ⁻¹' O_sub k)) ≤
        liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P (sampleMean ξ n ⁻¹' O))) atTop := fun k hpk_pos ↦ by
    let p_k := P (sampleMean ξ m ⁻¹' O_sub k)
    have hpk_le : p_k ≤ 1 := prob_le_one
    have hpk_nt : p_k ≠ ⊤ := ne_of_lt (hpk_le.trans_lt ENNReal.one_lt_top)
    have hpk_log_coe : ENNReal.log p_k = (Real.log p_k.toReal : EReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hpk_nt]
      exact ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos hpk_pos.ne' hpk_nt)
    let Q := (k + 2) * (M + 1) + 1
    let lb : ℕ → EReal := fun n ↦
      (((((n + 1 : ℕ) / (m + 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * Real.log p_k.toReal +
        ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log c_rem.toReal : ℝ) : EReal)
    have h_ev : ∀ᶠ n in atTop, lb n ≤
        ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (sampleMean ξ n ⁻¹' O)) := by
      refine eventually_atTop.mpr ⟨Q * (m + 1), fun n hn ↦ ?_⟩
      let q := (n + 1) / (m + 1)
      let r := (n + 1) % (m + 1)
      have hqr : q * (m + 1) + r = n + 1 := by
        rw [Nat.mul_comm q (m + 1)]; exact Nat.div_add_mod (n + 1) (m + 1)
      have hq_ge : Q ≤ q := by
        dsimp only [q]
        exact (Nat.le_div_iff_mul_le (by omega : 0 < m + 1)).mpr (by omega)
      have hr_lt : r < m + 1 := Nat.mod_lt (n + 1) (Nat.succ_pos m)
      have h_prob_ge : p_k ^ q * c_rem ≤ P (sampleMean ξ n ⁻¹' O) := by
        rw [hO_eq]
        by_cases hr0 : r = 0
        · have hqm_eq : n = q * (m + 1) - 1 := by omega
          have hpow := pow_le_prob_sampleMean_of_convex h_indep h_meas h_ident hO_conv
            hO_open.measurableSet (q - 1) m
          have hsub_q : q - 1 + 1 = q := by omega
          rw [hsub_q, ← hqm_eq] at hpow
          have hsub_Ok : O_sub k ⊆ {x : E | gauge C (x - x₀) < 1} := fun x hx ↦
            lt_of_lt_of_le (show gauge C (x - x₀) < 1 - ((k + 2 : ℕ) : ℝ)⁻¹ from hx) (by
              have : (0 : ℝ) ≤ ((k + 2 : ℕ) : ℝ)⁻¹ := by positivity
              linarith)
          calc p_k ^ q * c_rem
              ≤ p_k ^ q * 1 := mul_le_mul_of_nonneg_left hc_le_one zero_le
            _ = p_k ^ q := mul_one _
            _ ≤ P (sampleMean ξ m ⁻¹' O) ^ q := by
                gcongr; exact measure_mono (preimage_mono (hsub_Ok.trans_eq hO_eq.symm))
            _ ≤ P (sampleMean ξ n ⁻¹' {x : E | gauge C (x - x₀) < 1}) := by
                simpa [hO_eq] using hpow
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          have hn_eq : n = q * (m + 1) + r - 1 := by omega
          have h_rem_ge : c_rem ≤ P (sampleMeanBlock ξ 0 r ⁻¹' B_ball M) := by
            have hmem : r ∈ Finset.Ico 1 (m + 1) := Finset.mem_Ico.mpr ⟨hr1, hr_lt⟩
            dsimp only [c_rem]; split_ifs with hne'
            · exact Finset.inf'_le _ hmem
            · exact absurd ⟨r, hmem⟩ hne'
          have h_cov :=
            prob_rem_add_blocks_le_convex_open h_indep h_meas h_ident hC_conv hC_open h0C
              x₀ m k M q r hq_ge hr1 (Nat.lt_succ_iff.mp hr_lt)
          rw [← hn_eq] at h_cov
          exact (mul_le_mul_of_nonneg_left h_rem_ge zero_le).trans h_cov
      have hlog_ge := mul_le_mul_of_nonneg_left (ENNReal.log_monotone h_prob_ge)
        (EReal.coe_nonneg.mpr (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹))
      rw [ENNReal.log_mul_add, ENNReal.log_pow, hpk_log_coe, hc_log_coe] at hlog_ge
      refine le_trans ?_ hlog_ge
      have h_eq_lb : lb n = ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ((q : EReal) * (Real.log p_k.toReal : EReal) + (Real.log c_rem.toReal : EReal)) := by
        have hqn : (q : EReal) = ((q : ℝ) : EReal) := EReal.coe_natCast.symm
        rw [hqn, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
        dsimp only [lb, q]; ring
      exact h_eq_lb.le
    have h_q_tend : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) / (m + 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 (((m + 1 : ℕ) : ℝ)⁻¹)) := by
      have hlo : ∀ n : ℕ, (((m + 1 : ℕ) : ℝ)⁻¹) - ((n + 1 : ℕ) : ℝ)⁻¹ ≤
          (((n + 1 : ℕ) / (m + 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := fun n ↦ by
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hdiv_mod : (((n + 1) / (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) +
            (((n + 1) % (m + 1) : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_add_mod' (n + 1) (m + 1)
        have hmod_le : (((n + 1) % (m + 1) : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mod_lt (n + 1) (Nat.succ_pos m)).le
        have hdiff : (((m + 1 : ℕ) : ℝ)⁻¹) -
            (((n + 1 : ℕ) / (m + 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) =
            (((n + 1) % (m + 1) : ℕ) : ℝ) / (((m + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
          field_simp [hm1.ne', hn1.ne']; linarith
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', hdiff]
        exact div_le_div_of_nonneg_right hmod_le (by positivity) |>.trans_eq (by
          field_simp [hm1.ne', hn1.ne'])
      have hhi : ∀ n : ℕ, (((n + 1 : ℕ) / (m + 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
          ((m + 1 : ℕ) : ℝ)⁻¹ := fun n ↦ by
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hqm : (((n + 1) / (m + 1) : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self (n + 1) (m + 1)
        rw [div_le_iff₀ hn1, inv_mul_eq_div, le_div_iff₀ hm1]
        exact hqm
      have h_inv_0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa only [one_div, Nat.cast_add, Nat.cast_one] using
          tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have h_lo_tend : Tendsto (fun n : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹ - ((n + 1 : ℕ) : ℝ)⁻¹)
          atTop (𝓝 ((m + 1 : ℕ) : ℝ)⁻¹) := by
        simpa using tendsto_const_nhds.sub h_inv_0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_lo_tend tendsto_const_nhds hlo hhi
    have h_inv_0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div, Nat.cast_add, Nat.cast_one] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h_lb_real : Tendsto (fun n : ℕ ↦
        (((n + 1 : ℕ) / (m + 1) : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) * Real.log p_k.toReal +
        ((n + 1 : ℕ) : ℝ)⁻¹ * Real.log c_rem.toReal) atTop
        (𝓝 (((m + 1 : ℕ) : ℝ)⁻¹ * Real.log p_k.toReal)) := by
      simpa using (h_q_tend.mul_const _).add (h_inv_0.mul_const _)
    have h_lb_ereal : Tendsto lb atTop
        (𝓝 (((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log p_k)) := by
      have heq : ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log p_k =
          ((((m + 1 : ℕ) : ℝ)⁻¹ * Real.log p_k.toReal : ℝ) : EReal) := by
        rw [hpk_log_coe, ← EReal.coe_mul]
      rw [heq]
      exact continuous_coe_real_ereal.continuousAt.tendsto.comp h_lb_real
    exact h_lb_ereal.liminf_eq ▸ liminf_le_liminf h_ev
  have hp_pos_real : 0 < (P (sampleMean ξ m ⁻¹' O)).toReal :=
    ENNReal.toReal_pos hpm (ne_of_lt (prob_le_one.trans_lt ENNReal.one_lt_top))
  have hp_nt : P (sampleMean ξ m ⁻¹' O) ≠ ⊤ :=
    ne_of_lt (prob_le_one.trans_lt ENNReal.one_lt_top)
  have h_tend_toReal : Tendsto (fun k ↦ (P (sampleMean ξ m ⁻¹' O_sub k)).toReal) atTop
      (𝓝 (P (sampleMean ξ m ⁻¹' O)).toReal) :=
    (ENNReal.tendsto_toReal hp_nt).comp h_tend_O
  have h_tend_ereal : Tendsto (fun k ↦ ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P (sampleMean ξ m ⁻¹' O_sub k))) atTop
      (𝓝 (((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (sampleMean ξ m ⁻¹' O)))) := by
    have h_ev_pos : ∀ᶠ k in atTop, 0 < P (sampleMean ξ m ⁻¹' O_sub k) :=
      h_tend_O.eventually (Ioi_mem_nhds (pos_iff_ne_zero.mpr hpm))
    have h_log_tend : Tendsto (fun k ↦ ((m + 1 : ℕ) : ℝ)⁻¹ *
        Real.log (P (sampleMean ξ m ⁻¹' O_sub k)).toReal) atTop
        (𝓝 (((m + 1 : ℕ) : ℝ)⁻¹ * Real.log (P (sampleMean ξ m ⁻¹' O)).toReal)) :=
      tendsto_const_nhds.mul ((Real.continuousAt_log hp_pos_real.ne').tendsto.comp h_tend_toReal)
    have h_eq : (fun k ↦ ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (sampleMean ξ m ⁻¹' O_sub k))) =ᶠ[atTop]
        (fun k ↦ ((((m + 1 : ℕ) : ℝ)⁻¹ *
          Real.log (P (sampleMean ξ m ⁻¹' O_sub k)).toReal : ℝ) : EReal)) := by
      refine h_ev_pos.mono fun k hk ↦ ?_
      have hnt : P (sampleMean ξ m ⁻¹' O_sub k) ≠ ⊤ :=
        ne_of_lt (prob_le_one.trans_lt ENNReal.one_lt_top)
      have hlog : ENNReal.log (P (sampleMean ξ m ⁻¹' O_sub k)) =
          (Real.log (P (sampleMean ξ m ⁻¹' O_sub k)).toReal : EReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hnt]
        exact ENNReal.log_ofReal_of_pos (ENNReal.toReal_pos hk.ne' hnt)
      dsimp only; rw [hlog, ← EReal.coe_mul]
    have h_lim_eq : (((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (sampleMean ξ m ⁻¹' O))) =
        ((((m + 1 : ℕ) : ℝ)⁻¹ * Real.log (P (sampleMean ξ m ⁻¹' O)).toReal : ℝ) : EReal) := by
      have hlog : ENNReal.log (P (sampleMean ξ m ⁻¹' O)) =
          (Real.log (P (sampleMean ξ m ⁻¹' O)).toReal : EReal) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal hp_nt]
        exact ENNReal.log_ofReal_of_pos hp_pos_real
      rw [hlog, ← EReal.coe_mul]
    rw [h_lim_eq]
    exact (continuous_coe_real_ereal.continuousAt.tendsto.comp h_log_tend).congr' h_eq.symm
  have h_ev_le : ∀ᶠ k in atTop,
      ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (sampleMean ξ m ⁻¹' O_sub k)) ≤
        liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P (sampleMean ξ n ⁻¹' O))) atTop :=
    (h_tend_O.eventually (Ioi_mem_nhds (pos_iff_ne_zero.mpr hpm))).mono hk_bound
  exact le_of_tendsto h_tend_ereal h_ev_le

/-- **Lemma 7.4 / Petit Proposition 12.2**:
for every convex open upper set $O \in \mathcal{O}^\uparrow$, the limit
$\lim_{n \to \infty} \frac{1}{n} \log \mathbb{P}(X_n \in O)$ exists and equals both $J_O$ and
$\sup_{n \in \mathbb{N}} \frac{1}{n} \log \mathbb{P}(X_n \in O)$. -/
theorem tendsto_sampleMeanConcentration_of_convex_isOpenUpper {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [Preorder E] [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, Measurable (ξ i)) (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {O : Set E} (hO_conv : Convex ℝ O) (hO : IsOpenUpper O) :
    Tendsto (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (sampleMean ξ n ⁻¹' O))) atTop
      (𝓝 (sampleMeanConcentration P ξ h_meas O)) ∧
      sampleMeanConcentration P ξ h_meas O =
        ⨆ n : ℕ, ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
          ENNReal.log (P (sampleMean ξ n ⁻¹' O)) := by
  have hsup := sampleMeanConcentration_eq_iSup_of_convex h_indep h_meas h_ident hO_conv
    hO.isOpenOrClosedUpper
  have hOm := measurableSet_of_isOpenOrClosedUpper hO.isOpenOrClosedUpper
  have hlimsup : limsup (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
      ENNReal.log (P (sampleMean ξ n ⁻¹' O))) atTop ≤ sampleMeanConcentration P ξ h_meas O :=
    (sampleMeanConcentration_apply P ξ h_meas hOm).ge
  have hliminf : sampleMeanConcentration P ξ h_meas O ≤
      liminf (fun n : ℕ ↦ ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) *
        ENNReal.log (P (sampleMean ξ n ⁻¹' O))) atTop := by
    rw [hsup]
    exact iSup_le fun m ↦ liminf_convex_open_block_ge h_indep h_meas h_ident hO_conv
      (isOpenUpper_iff.mp hO).1 m
  exact ⟨tendsto_of_le_liminf_of_limsup_le hliminf hlimsup, hsup⟩

end Lemma7_4

section Lemma7_5

private lemma isOpenUpper_upperClosure_cone {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [Preorder E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {U : Set E} (hU : IsOpen U) :
    IsOpenUpper (upperClosure U : Set E) :=
  isOpenUpper_upperClosure_of_isOpen hle hU

private lemma convex_upperClosure_cone {E : Type*} [AddCommGroup E] [Module ℝ E] [Preorder E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {U : Set E} (hU : Convex ℝ U) :
    Convex ℝ (upperClosure U : Set E) := by
  have heq : (upperClosure U : Set E) = U + (E_plus : Set E) := by
    ext y
    simp only [SetLike.mem_coe, mem_upperClosure, hle, Set.mem_add]
    refine ⟨fun ⟨u, hu, hyu⟩ ↦ ⟨u, hu, y - u, hyu, add_sub_cancel u y⟩, ?_⟩
    rintro ⟨u, hu, p, hp, rfl⟩
    exact ⟨u, hu, by simpa [add_sub_cancel_left] using hp⟩
  rw [heq]
  exact hU.add E_plus.convex

private lemma midpoint_sampleMeanConcentration_le {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, Measurable (ξ i)) (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {U V : Set E} (hU : U ∈ convexOpenBasis E) (hV : V ∈ convexOpenBasis E) :
    ((1 / 2 : ℝ) : EReal) * sampleMeanConcentration P ξ h_meas (upperClosure U : Set E) +
      ((1 / 2 : ℝ) : EReal) * sampleMeanConcentration P ξ h_meas (upperClosure V : Set E) ≤
      sampleMeanConcentration P ξ h_meas
        (((1 / 2 : ℝ) • (upperClosure U : Set E)) + ((1 / 2 : ℝ) • (upperClosure V : Set E))) := by
  rcases (mem_convexOpenBasis_iff E).mp hU with ⟨hU_open, hU_conv⟩
  rcases (mem_convexOpenBasis_iff E).mp hV with ⟨hV_open, hV_conv⟩
  let A : Set E := (upperClosure U : Set E)
  let B : Set E := (upperClosure V : Set E)
  let W : Set E := ((1 / 2 : ℝ) • A) + ((1 / 2 : ℝ) • B)
  have hA_ou : IsOpenUpper A := isOpenUpper_upperClosure_cone E_plus hle hU_open
  have hB_ou : IsOpenUpper B := isOpenUpper_upperClosure_cone E_plus hle hV_open
  have hW_ou : IsOpenUpper W := isOpenUpper_half_add_half E_plus hle hA_ou hB_ou
  have hA_conv : Convex ℝ A := convex_upperClosure_cone E_plus hle hU_conv
  have hB_conv : Convex ℝ B := convex_upperClosure_cone E_plus hle hV_conv
  have hW_conv : Convex ℝ W := (hA_conv.smul _).add (hB_conv.smul _)
  have hAm : MeasurableSet A := (isOpenUpper_iff.mp hA_ou).1.measurableSet
  have hBm : MeasurableSet B := (isOpenUpper_iff.mp hB_ou).1.measurableSet
  have hWm : MeasurableSet W := (isOpenUpper_iff.mp hW_ou).1.measurableSet
  have h_prod_le : ∀ n : ℕ, P (sampleMean ξ n ⁻¹' A) * P (sampleMean ξ n ⁻¹' B) ≤
      P (sampleMean ξ (2 * (n + 1) - 1) ⁻¹' W) := fun n ↦ by
    let Y1 := sampleMeanBlock ξ 0 (n + 1)
    let Y2 := sampleMeanBlock ξ (n + 1) (n + 1)
    have hdisj : Disjoint (Finset.Ico 0 (n + 1) : Set ℕ)
        (Finset.Ico (n + 1) (n + 1 + (n + 1)) : Set ℕ) := by
      rw [Finset.disjoint_coe]
      exact Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Finset.mem_Ico] at h1 h2; omega
    let S2 : Bool → Set ℕ := fun b ↦
      if b then (Finset.Ico 0 (n + 1) : Set ℕ)
      else (Finset.Ico (n + 1) (n + 1 + (n + 1)) : Set ℕ)
    let U2 : Bool → Ω → E := fun b ↦ if b then Y1 else Y2
    have hdisj2 : Pairwise fun a b : Bool ↦ Disjoint (S2 a) (S2 b) := fun a b hab ↦ by
      cases a <;> cases b <;>
        first | exact absurd rfl hab | exact hdisj | exact hdisj.symm
    have hU2 : ∀ b : Bool,
        Measurable[TauCeti.Probability.blockSigma ξ (S2 b)] (U2 b) := fun b ↦ by
      cases b
      · exact measurable_sampleMeanBlock_blockSigma ξ (n + 1) (n + 1)
      · have hS : S2 true = (Finset.Ico 0 (0 + (n + 1)) : Set ℕ) := by dsimp [S2]; simp
        rw [hS]; exact measurable_sampleMeanBlock_blockSigma ξ 0 (n + 1)
    have hindY : Y1 ⟂ᵢ[P] Y2 :=
      (iIndepFun_of_measurable_blockSigma h_indep h_meas S2 hdisj2 U2 hU2).indepFun
        (by decide : true ≠ false)
    have hid2 : IdentDistrib Y2 (sampleMean ξ n) P P := by
      rw [show sampleMean ξ n = sampleMeanBlock ξ 0 (n + 1) from
        funext (sampleMean_eq_sampleMeanBlock ξ n)]
      exact identDistrib_sampleMeanBlock h_indep h_meas h_ident (n + 1) (n + 1)
    have hsub : (Y1 ⁻¹' A ∩ Y2 ⁻¹' B) ⊆ sampleMean ξ (2 * (n + 1) - 1) ⁻¹' W := fun ω hω ↦ by
      rw [mem_preimage]
      have h_avg : sampleMean ξ (2 * (n + 1) - 1) ω =
          (1 / 2 : ℝ) • Y1 ω + (1 / 2 : ℝ) • Y2 ω := by
        have hsum_blk : ∑ i ∈ Finset.Ico 0 (n + 1 + (n + 1)), ξ i ω =
            ∑ i ∈ Finset.Ico 0 (n + 1), ξ i ω +
              ∑ i ∈ Finset.Ico (n + 1) (n + 1 + (n + 1)), ξ i ω :=
          (Finset.sum_Ico_consecutive (fun i ↦ ξ i ω) (Nat.zero_le (n + 1))
            (Nat.le_add_right (n + 1) (n + 1))).symm
        have hsub1 : 2 * (n + 1) - 1 + 1 = 2 * (n + 1) := by omega
        rw [sampleMean_def, hsub1, Finset.range_eq_Ico, show 2 * (n + 1) = n + 1 + (n + 1) by omega,
          hsum_blk, smul_add]
        dsimp only [Y1, Y2]; simp only [sampleMeanBlock_def, Nat.zero_add, smul_smul]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hcoeff : (((n + 1 + (n + 1) : ℕ) : ℝ)⁻¹) =
            (1 / 2 : ℝ) * (((n + 1 : ℕ) : ℝ)⁻¹) := by
          push_cast; field_simp [hn1]; ring
        rw [hcoeff]
      rw [h_avg]
      exact Set.add_mem_add (Set.smul_mem_smul_set hω.1) (Set.smul_mem_smul_set hω.2)
    have h_eq1 : P (Y1 ⁻¹' A) = P (sampleMean ξ n ⁻¹' A) := by
      rw [show Y1 = sampleMean ξ n from funext fun ω ↦ (sampleMean_eq_sampleMeanBlock ξ n ω).symm]
    have heq_int : P (Y1 ⁻¹' A ∩ Y2 ⁻¹' B) =
        P (sampleMean ξ n ⁻¹' A) * P (sampleMean ξ n ⁻¹' B) := by
      rw [hindY.measure_inter_preimage_eq_mul A B hAm hBm, h_eq1, hid2.measure_mem_eq hBm]
    rw [← heq_int]
    exact measure_mono hsub
  obtain ⟨htendA, _⟩ := tendsto_sampleMeanConcentration_of_convex_isOpenUpper h_indep h_meas h_ident
    hA_conv hA_ou
  obtain ⟨htendB, _⟩ := tendsto_sampleMeanConcentration_of_convex_isOpenUpper h_indep h_meas h_ident
    hB_conv hB_ou
  obtain ⟨htendW, _⟩ := tendsto_sampleMeanConcentration_of_convex_isOpenUpper h_indep h_meas h_ident
    hW_conv hW_ou
  let uA : ℕ → EReal := fun n ↦
    ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (sampleMean ξ n ⁻¹' A))
  let uB : ℕ → EReal := fun n ↦
    ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (sampleMean ξ n ⁻¹' B))
  let uW : ℕ → EReal := fun n ↦
    ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P (sampleMean ξ n ⁻¹' W))
  have h_step : ∀ n : ℕ, ((1 / 2 : ℝ) : EReal) * uA n + ((1 / 2 : ℝ) : EReal) * uB n ≤
      uW (2 * (n + 1) - 1) := fun n ↦ by
    have hsub1 : 2 * (n + 1) - 1 + 1 = 2 * (n + 1) := by omega
    have hlog := mul_le_mul_of_nonneg_left (ENNReal.log_monotone (h_prod_le n))
      (EReal.coe_nonneg.mpr (by positivity : (0 : ℝ) ≤ (((2 * (n + 1) - 1 + 1 : ℕ) : ℝ)⁻¹)))
    rw [ENNReal.log_mul_add] at hlog
    refine le_trans ?_ hlog
    have h2n_eq : ((((2 * (n + 1) - 1 + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) =
        ((1 / 2 : ℝ) : EReal) * ((((n + 1 : ℕ) : ℝ)⁻¹ : ℝ) : EReal) := by
      rw [← EReal.coe_mul, EReal.coe_eq_coe_iff, hsub1]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hn1]
    dsimp only [uA, uB]
    cases hLA : ENNReal.log (P (sampleMean ξ n ⁻¹' A)) with
    | bot =>
      rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
        EReal.bot_add, EReal.bot_add,
        EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
    | top =>
      exfalso
      have h1 : P (sampleMean ξ n ⁻¹' A) ≤ 1 := prob_le_one
      have hle := ENNReal.log_monotone h1
      rw [hLA, ENNReal.log_one] at hle
      exact absurd hle (not_le.mpr (EReal.coe_lt_top 0))
    | coe rA =>
      cases hLB : ENNReal.log (P (sampleMean ξ n ⁻¹' B)) with
      | bot =>
        rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
          EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity)),
          EReal.add_bot, EReal.add_bot,
          EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by positivity))]
      | top =>
        exfalso
        have h1 : P (sampleMean ξ n ⁻¹' B) ≤ 1 := prob_le_one
        have hle := ENNReal.log_monotone h1
        rw [hLB, ENNReal.log_one] at hle
        exact absurd hle (not_le.mpr (EReal.coe_lt_top 0))
      | coe rB =>
        rw [h2n_eq, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_mul,
          ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul,
          EReal.coe_le_coe_iff]
        ring_nf; exact le_rfl
  have h_even_tend : Tendsto (fun n : ℕ ↦ 2 * (n + 1) - 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by omega⟩
  have htend_W_sub : Tendsto (fun n : ℕ ↦ uW (2 * (n + 1) - 1)) atTop
      (𝓝 (sampleMeanConcentration P ξ h_meas W)) := htendW.comp h_even_tend
  have hJA_le : sampleMeanConcentration P ξ h_meas A ≤ 0 :=
    (sampleMeanConcentration P ξ h_meas).le_zero hA_ou.isOpenOrClosedUpper
  have hJB_le : sampleMeanConcentration P ξ h_meas B ≤ 0 :=
    (sampleMeanConcentration P ξ h_meas).le_zero hB_ou.isOpenOrClosedUpper
  have h_half_nt : ((1 / 2 : ℝ) : EReal) ≠ ⊤ := EReal.coe_ne_top _
  have h_half_nb : ((1 / 2 : ℝ) : EReal) ≠ ⊥ := EReal.coe_ne_bot _
  have h_half_nz : ((1 / 2 : ℝ) : EReal) ≠ 0 := by
    simpa only [ne_eq, EReal.coe_eq_zero] using (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have htend_LHS : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) : EReal) * uA n +
      ((1 / 2 : ℝ) : EReal) * uB n) atTop
      (𝓝 (((1 / 2 : ℝ) : EReal) * sampleMeanConcentration P ξ h_meas A +
        ((1 / 2 : ℝ) : EReal) * sampleMeanConcentration P ξ h_meas B)) := by
    have hmulA : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) : EReal) * uA n) atTop
        (𝓝 (((1 / 2 : ℝ) : EReal) * sampleMeanConcentration P ξ h_meas A)) :=
      (EReal.continuousAt_mul (p := (((1 / 2 : ℝ) : EReal), _))
        (Or.inl h_half_nz) (Or.inl h_half_nz) (Or.inl h_half_nb) (Or.inl h_half_nt)).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds htendA)
    have hmulB : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) : EReal) * uB n) atTop
        (𝓝 (((1 / 2 : ℝ) : EReal) * sampleMeanConcentration P ξ h_meas B)) :=
      (EReal.continuousAt_mul (p := (((1 / 2 : ℝ) : EReal), _))
        (Or.inl h_half_nz) (Or.inl h_half_nz) (Or.inl h_half_nb) (Or.inl h_half_nt)).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds htendB)
    have hneA : ((1 / 2 : ℝ) : EReal) * sampleMeanConcentration P ξ h_meas A ≠ ⊤ :=
      ne_of_lt ((mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (by positivity))
        hJA_le).trans_lt (EReal.coe_lt_top 0))
    have hneB : ((1 / 2 : ℝ) : EReal) * sampleMeanConcentration P ξ h_meas B ≠ ⊤ :=
      ne_of_lt ((mul_nonpos_of_nonneg_of_nonpos (EReal.coe_nonneg.mpr (by positivity))
        hJB_le).trans_lt (EReal.coe_lt_top 0))
    exact (EReal.continuousAt_add (Or.inl hneA) (Or.inr hneB)).tendsto.comp
      (hmulA.prodMk_nhds hmulB)
  exact le_of_tendsto_of_tendsto htend_LHS htend_W_sub (Eventually.of_forall h_step)

/-- **Lemma 7.5 (`\label{lem:convexCram}`, `main.tex:1033–1060`)**: the epigraph of the minimal
rate function $I_{\min}$ for the sample mean concentration of an i.i.d. sequence is convex in
$E \times \mathbb{R}$. -/
theorem convex_epigraph_minimalRate_sampleMean {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, Measurable (ξ i)) (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) :
    Convex ℝ {p : E × ℝ |
      ((minimalRate (sampleMeanConcentration P ξ h_meas) p.1 : ℝ≥0∞) : EReal) ≤ (p.2 : EReal)} :=
  convex_epigraph_minimalRate E_plus hle (sampleMeanConcentration P ξ h_meas)
    (hasBasisUpperLower_convexOpenBasis E hle)
    (fun _ _ hU hV ↦ midpoint_sampleMeanConcentration_le E_plus hle h_indep h_meas h_ident hU hV)

/-- **Lemma 7.5**: convexity inequality in $[0, \infty]$ for the minimal
rate function of the sample mean concentration. -/
theorem minimalRate_sampleMean_convex_ineq {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, Measurable (ξ i)) (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    {x y : E} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    minimalRate (sampleMeanConcentration P ξ h_meas) (a • x + b • y) ≤
      ENNReal.ofReal a * minimalRate (sampleMeanConcentration P ξ h_meas) x +
        ENNReal.ofReal b * minimalRate (sampleMeanConcentration P ξ h_meas) y :=
  minimalRate_convex_ineq E_plus hle (sampleMeanConcentration P ξ h_meas)
    (hasBasisUpperLower_convexOpenBasis E hle)
    (fun _ _ hU hV ↦ midpoint_sampleMeanConcentration_le E_plus hle h_indep h_meas h_ident hU hV)
    ha hb hab

/-- **Lemma 7.5**: real-valued convexity of $I_{\min}$ on its effective
domain $\{x \mid I_{\min}(x) < \infty\}$. -/
theorem convexOn_minimalRate_sampleMean_toReal {Ω E : Type*} [MeasurableSpace Ω]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [Preorder E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableAdd₂ E]
    (E_plus : ConvexCone ℝ E) (hle : ∀ x y : E, x ≤ y ↔ y - x ∈ (E_plus : Set E))
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → E} (h_indep : iIndepFun ξ P)
    (h_meas : ∀ i, Measurable (ξ i)) (h_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) :
    ConvexOn ℝ {x : E | minimalRate (sampleMeanConcentration P ξ h_meas) x ≠ ⊤}
      (fun x ↦ (minimalRate (sampleMeanConcentration P ξ h_meas) x).toReal) :=
  convexOn_minimalRate_toReal E_plus hle (sampleMeanConcentration P ξ h_meas)
    (hasBasisUpperLower_convexOpenBasis E hle)
    (fun _ _ hU hV ↦ midpoint_sampleMeanConcentration_le E_plus hle h_indep h_meas h_ident hU hV)

end Lemma7_5

end Papers.arxiv_2103_15102
