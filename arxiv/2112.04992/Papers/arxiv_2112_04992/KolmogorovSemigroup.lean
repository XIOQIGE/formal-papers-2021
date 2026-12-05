module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_04992.ConfigBpClosure
public import Papers.arxiv_2112_04992.KolmogorovEvolutionRegularity
public import Papers.arxiv_2112_04992.TransitionKernel
public import TauCeti.Analysis.Semigroups.Basic
public import TauCeti.Analysis.Semigroups.Resolvent.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Banach Subspace $\mathcal{C}$ and Markov Contraction Semigroup

Formalization of Remark 3.3, and the Markov contraction semigroup
on $\mathcal{C}$ of Jasińska–Kozitsky (`arXiv:2112.04992v1`, lines 1541–1566):

- **Countable generator family & separable Banach space $\mathcal{C}$**: `kolmogorovObsGen`,
  `kolmogorovObsSpan₀` ($\mathcal{C}_0$),
  `kolmogorovObsSpanRat`, and `kolmogorovBanachSpace` ($\mathcal{C} = \overline{\mathcal{C}_0}$
  in `BoundedBorelMap`), with completeness, separability, Proposition 2.10
  separation/$bp$-closure/Borel-generation results for $\mathcal{C}_0$, and erratum counterexamples
  refuting countability of the real span $\mathcal{C}_0$ and continuity
  $\mathcal{C}_0 \subseteq C_{\mathrm{b}}(\widehat{\Gamma})$.
- **Markov contraction semigroup on $\mathcal{C}$**: `markovBorelOp` ($P_t$ on `BoundedBorelMap`),
  `markovObsSemigroup` ($S_{\mathrm{obs}}(t) = P_t|_{\mathcal{C}}$), and exact operator norm
  $\|S_{\mathrm{obs}}(t)\| = 1$ via `(1 - (1 - F^\theta)^N)`.

## Formalization Notes

- Remark 3.3 calls $\mathcal{C}_0$ (the $\mathbb{R}$-linear span of
  $\{F^{\theta_s} : s \in \mathbb{Q}_+, \theta \in \Theta\}$) countable and treats elements as
  continuous; only the generating family and its $\mathbb{Q}$-span are countable
  (`not_countable_kolmogorovObsSpan₀`), and elements need not be continuous
  (`not_subset_continuous_kolmogorovObsSpan₀_real`).
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction NNReal Topology

/-! ### Test subspace `𝒞₀` and separable Banach space `𝒞` -/

section BanachSubspace

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)

/-- Countable generating set $\{F^{\theta_s} : s \in \mathbb{Q}_+, \theta \in \Theta\}$ inside
`BoundedBorelMap (MarkedConfig V σ) ℝ`. -/
def kolmogorovObsGen : Set (BoundedBorelMap (MarkedConfig V σ) ℝ) :=
  {F | ∃ (θ : TestPotentialIdx) (s : ℚ≥0), 0 < s ∧
    F = shiftedEvolvedObs V σ hm χ θ (s : ℝ≥0) 0}

/-- Definitional unfolding of `kolmogorovObsGen`. -/
theorem kolmogorovObsGen_def :
    kolmogorovObsGen V σ hm χ =
      {F | ∃ (θ : TestPotentialIdx) (s : ℚ≥0), 0 < s ∧
        F = shiftedEvolvedObs V σ hm χ θ (s : ℝ≥0) 0} := by rfl

/-- Membership characterization for `kolmogorovObsGen`. -/
@[simp] theorem mem_kolmogorovObsGen_iff {F : BoundedBorelMap (MarkedConfig V σ) ℝ} :
    F ∈ kolmogorovObsGen V σ hm χ ↔
      ∃ (θ : TestPotentialIdx) (s : ℚ≥0), 0 < s ∧
        F = shiftedEvolvedObs V σ hm χ θ (s : ℝ≥0) 0 := by rfl

/-- The generating family `kolmogorovObsGen V σ hm χ` is countable. -/
theorem countable_kolmogorovObsGen : (kolmogorovObsGen V σ hm χ).Countable := by
  have : Countable ℚ≥0 := NNRat.coe_injective.countable
  have hsub : kolmogorovObsGen V σ hm χ ⊆ Set.range fun p : TestPotentialIdx × ℚ≥0 ↦
      shiftedEvolvedObs V σ hm χ p.1 (p.2 : ℝ≥0) 0 := by
    rintro F ⟨θ, s, _, rfl⟩; exact ⟨(θ, s), rfl⟩
  exact (Set.countable_range _).mono hsub

/-- Real linear span $\mathcal{C}_0$ of $\{F^{\theta_s} : s \in \mathbb{Q}_+, \theta \in \Theta\}$
inside `BoundedBorelMap (MarkedConfig V σ) ℝ`. -/
def kolmogorovObsSpan₀ : Submodule ℝ (BoundedBorelMap (MarkedConfig V σ) ℝ) :=
  Submodule.span ℝ (kolmogorovObsGen V σ hm χ)

/-- Definitional unfolding of `kolmogorovObsSpan₀`. -/
theorem kolmogorovObsSpan₀_def :
    kolmogorovObsSpan₀ V σ hm χ = Submodule.span ℝ (kolmogorovObsGen V σ hm χ) := by rfl

private noncomputable def ratSpanComb
    (l : List (ℚ × TestPotentialIdx × {q : ℚ≥0 // 0 < q})) :
    BoundedBorelMap (MarkedConfig V σ) ℝ :=
  (l.map fun p ↦ (p.1 : ℝ) • shiftedEvolvedObs V σ hm χ p.2.1 (p.2.2.1 : ℝ≥0) 0).sum

private lemma ratSpanComb_mem (l : List (ℚ × TestPotentialIdx × {q : ℚ≥0 // 0 < q})) :
    ratSpanComb V σ hm χ l ∈ kolmogorovObsSpan₀ V σ hm χ := by
  induction l with
  | nil => simp [ratSpanComb]
  | cons a t ih =>
    simp only [ratSpanComb, List.map_cons, List.sum_cons]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_)) ih
    exact ⟨a.2.1, a.2.2.1, a.2.2.2, rfl⟩

private lemma ratSpanComb_append (l₁ l₂ : List (ℚ × TestPotentialIdx × {q : ℚ≥0 // 0 < q})) :
    ratSpanComb V σ hm χ (l₁ ++ l₂) = ratSpanComb V σ hm χ l₁ + ratSpanComb V σ hm χ l₂ := by
  simp [ratSpanComb]

private lemma ratSpanComb_smul (q : ℚ) (l : List (ℚ × TestPotentialIdx × {q : ℚ≥0 // 0 < q})) :
    ratSpanComb V σ hm χ (l.map fun p ↦ (q * p.1, p.2)) = (q : ℝ) • ratSpanComb V σ hm χ l := by
  induction l with
  | nil => simp [ratSpanComb]
  | cons a t ih =>
    simp only [ratSpanComb, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, smul_add, Rat.cast_mul, mul_smul]

/-- Countable `ℚ`-linear span of `kolmogorovObsGen` inside `BoundedBorelMap`. -/
def kolmogorovObsSpanRat : Submodule ℚ (BoundedBorelMap (MarkedConfig V σ) ℝ) :=
  Submodule.span ℚ (kolmogorovObsGen V σ hm χ)

/-- Definitional unfolding of `kolmogorovObsSpanRat`. -/
theorem kolmogorovObsSpanRat_def :
    kolmogorovObsSpanRat V σ hm χ = Submodule.span ℚ (kolmogorovObsGen V σ hm χ) := by rfl

private lemma mem_kolmogorovObsSpanRat_iff_exists_ratSpanComb
    {F : BoundedBorelMap (MarkedConfig V σ) ℝ} :
    F ∈ kolmogorovObsSpanRat V σ hm χ ↔
      ∃ l : List (ℚ × TestPotentialIdx × {q : ℚ≥0 // 0 < q}), ratSpanComb V σ hm χ l = F := by
  constructor
  · intro hF
    induction hF using Submodule.span_induction with
    | mem x hx =>
      rcases (mem_kolmogorovObsGen_iff V σ hm χ).mp hx with ⟨θ, s, hs, rfl⟩
      exact ⟨[(1, θ, ⟨s, hs⟩)], by simp [ratSpanComb]⟩
    | zero => exact ⟨[], by simp [ratSpanComb]⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨l₁, rfl⟩; rcases ihy with ⟨l₂, rfl⟩
      exact ⟨l₁ ++ l₂, ratSpanComb_append V σ hm χ l₁ l₂⟩
    | smul c x _ ihx =>
      rcases ihx with ⟨l, rfl⟩
      refine ⟨l.map fun p ↦ (c * p.1, p.2), ?_⟩
      rw [ratSpanComb_smul, ← smul_one_smul ℝ c (ratSpanComb V σ hm χ l), Rat.smul_def, mul_one]
  · rintro ⟨l, rfl⟩
    induction l with
    | nil => simp [ratSpanComb]
    | cons a t ih =>
      simp only [ratSpanComb, List.map_cons, List.sum_cons]
      refine Submodule.add_mem _ ?_ ih
      have hrat : (a.1 : ℝ) • shiftedEvolvedObs V σ hm χ a.2.1 (a.2.2.1 : ℝ≥0) 0 =
          a.1 • shiftedEvolvedObs V σ hm χ a.2.1 (a.2.2.1 : ℝ≥0) 0 := by
        rw [← smul_one_smul ℝ a.1 (shiftedEvolvedObs V σ hm χ a.2.1 (a.2.2.1 : ℝ≥0) 0),
          Rat.smul_def, mul_one]
      rw [hrat]
      exact Submodule.smul_mem _ a.1 (Submodule.subset_span ⟨a.2.1, a.2.2.1, a.2.2.2, rfl⟩)

/-- The `ℚ`-linear span `kolmogorovObsSpanRat V σ hm χ` is countable (corrected Remark 3.3
`\label{i1rk}`). -/
theorem countable_kolmogorovObsSpanRat :
    (kolmogorovObsSpanRat V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)).Countable := by
  have : Countable ℚ≥0 := NNRat.coe_injective.countable
  have hsub : (kolmogorovObsSpanRat V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) ⊆
      Set.range (ratSpanComb V σ hm χ) := fun F hF ↦
    (mem_kolmogorovObsSpanRat_iff_exists_ratSpanComb V σ hm χ).mp hF
  exact (Set.countable_range _).mono hsub

/-- Erratum to Remark 3.3: the real linear span $\mathcal{C}_0$ is NOT
countable because scalar multiples $c \cdot F^{\theta_1}(\varnothing) = c$ realize all of
$\mathbb{R}$. -/
theorem not_countable_kolmogorovObsSpan₀ :
    ¬ (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)).Countable := by
  intro hc
  have _ : Countable (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) :=
    hc.to_subtype
  let θ : TestPotentialIdx := TestPotentialIdx.single (1, 1, 1)
  let F₀ : BoundedBorelMap (MarkedConfig V σ) ℝ := shiftedEvolvedObs V σ hm χ θ (1 : ℚ≥0) 0
  have hF₀ : F₀ ∈ kolmogorovObsSpan₀ V σ hm χ :=
    Submodule.subset_span ⟨θ, 1, zero_lt_one, rfl⟩
  let φ : ℝ → (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) :=
    fun c ↦ ⟨c • F₀, Submodule.smul_mem _ c hF₀⟩
  have hinj : Injective φ := fun c₁ c₂ h ↦ by
    have hval := DFunLike.congr_fun (congrArg Subtype.val h) ∅
    have hev : F₀ ∅ = 1 := by
      rw [show F₀ = shiftedEvolvedObs V σ hm χ θ (1 : ℚ≥0) 0 from rfl,
        shiftedEvolvedObs_apply_zero, markedSum_empty, neg_zero, Real.exp_zero]
    simpa [φ, hev] using hval
  have hR : Countable ℝ := hinj.countable
  exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hR)

/-- Erratum counterexample to `\label{i0}` / Remark 3.3: $\mathcal{C}_0$ is not contained in
$C_{\mathrm{b}}(\widehat{\Gamma})$ when `m ≡ 1` on `ℝ`. -/
theorem not_subset_continuous_kolmogorovObsSpan₀_real :
    ∃ F ∈ kolmogorovObsSpan₀ (canonicalSpatialTestFamily ℝ) canonicalAgeExponentSeq
      isDepartureRate_const_one (volume : Measure ℝ), ¬ Continuous F := by
  obtain ⟨θ, hnot⟩ := not_continuous_shiftedEvolvedObs_real
  exact ⟨shiftedEvolvedObs (canonicalSpatialTestFamily ℝ) canonicalAgeExponentSeq
    isDepartureRate_const_one (volume : Measure ℝ) θ 1 0,
    Submodule.subset_span ⟨θ, 1, zero_lt_one, by rw [NNRat.cast_one]⟩, hnot⟩

/-- The Banach space $\mathcal{C} = \overline{\mathcal{C}_0} \subseteq B_b(\widehat{\Gamma})$. -/
def kolmogorovBanachSpace : Submodule ℝ (BoundedBorelMap (MarkedConfig V σ) ℝ) :=
  (kolmogorovObsSpan₀ V σ hm χ).topologicalClosure

/-- Definitional unfolding of `kolmogorovBanachSpace`. -/
theorem kolmogorovBanachSpace_def :
    kolmogorovBanachSpace V σ hm χ = (kolmogorovObsSpan₀ V σ hm χ).topologicalClosure := by rfl

/-- `kolmogorovBanachSpace V σ hm χ` is closed in `BoundedBorelMap`. -/
theorem isClosed_kolmogorovBanachSpace :
    IsClosed (kolmogorovBanachSpace V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) :=
  (kolmogorovObsSpan₀ V σ hm χ).isClosed_topologicalClosure

/-- Inclusion $\mathcal{C}_0 \subseteq \mathcal{C}$. -/
theorem kolmogorovObsSpan₀_le_kolmogorovBanachSpace :
    kolmogorovObsSpan₀ V σ hm χ ≤ kolmogorovBanachSpace V σ hm χ :=
  Submodule.le_topologicalClosure _

/-- `↥(kolmogorovBanachSpace V σ hm χ)` is a Banach space (`CompleteSpace`). -/
instance instCompleteSpaceKolmogorovBanachSpace :
    CompleteSpace ↥(kolmogorovBanachSpace V σ hm χ) :=
  (isClosed_kolmogorovBanachSpace V σ hm χ).completeSpace_coe

/-- Continuous linear inclusion `↥𝒞 →L[ℝ] BoundedBorelMap (MarkedConfig V σ) ℝ`. -/
def kolmogorovBanachSubtypeL :
    ↥(kolmogorovBanachSpace V σ hm χ) →L[ℝ] BoundedBorelMap (MarkedConfig V σ) ℝ :=
  (kolmogorovBanachSpace V σ hm χ).subtypeL

@[simp] theorem kolmogorovBanachSubtypeL_apply
    (F : ↥(kolmogorovBanachSpace V σ hm χ)) :
    kolmogorovBanachSubtypeL V σ hm χ F = (F : BoundedBorelMap (MarkedConfig V σ) ℝ) := by rfl

private lemma exists_ratSpanComb_dist_lt {G : BoundedBorelMap (MarkedConfig V σ) ℝ}
    (hG : G ∈ kolmogorovObsSpan₀ V σ hm χ) :
    ∀ {ε : ℝ}, 0 < ε → ∃ l : List (ℚ × TestPotentialIdx × {q : ℚ≥0 // 0 < q}),
      dist G (ratSpanComb V σ hm χ l) < ε := by
  induction hG using Submodule.span_induction with
  | mem x hx =>
    intro ε hε
    rcases (mem_kolmogorovObsGen_iff V σ hm χ).mp hx with ⟨θ, s, hs, rfl⟩
    exact ⟨[(1, θ, ⟨s, hs⟩)], by simp [ratSpanComb, hε]⟩
  | zero =>
    intro ε hε
    exact ⟨[], by simp [ratSpanComb, hε]⟩
  | add x y _ _ ihx ihy =>
    intro ε hε
    obtain ⟨l₁, hl₁⟩ := ihx (half_pos hε)
    obtain ⟨l₂, hl₂⟩ := ihy (half_pos hε)
    refine ⟨l₁ ++ l₂, ?_⟩
    rw [ratSpanComb_append, dist_eq_norm, show x + y - (ratSpanComb V σ hm χ l₁ +
      ratSpanComb V σ hm χ l₂) = (x - ratSpanComb V σ hm χ l₁) +
      (y - ratSpanComb V σ hm χ l₂) by abel]
    exact (norm_add_le _ _).trans_lt (by simpa [dist_eq_norm] using add_lt_add hl₁ hl₂)
  | smul c x _ ihx =>
    intro ε hε
    let δ : ℝ := (ε / 2) / (‖x‖ + 1)
    have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show c - δ < c + δ by linarith)
    have hcq : |c - (q : ℝ)| < δ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
    have hx1 : (‖x‖ < ‖x‖ + 1) := by linarith
    have hq_norm : ‖(c - (q : ℝ)) • x‖ < ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |c - (q : ℝ)| * ‖x‖ ≤ δ * ‖x‖ := mul_le_mul_of_nonneg_right hcq.le (norm_nonneg x)
        _ < δ * (‖x‖ + 1) := mul_lt_mul_of_pos_left hx1 hδ
        _ = ε / 2 := by dsimp [δ]; field_simp [(show 0 < ‖x‖ + 1 by positivity).ne']
    let η : ℝ := (ε / 2) / (|(q : ℝ)| + 1)
    have hη : 0 < η := div_pos (half_pos hε) (by positivity)
    obtain ⟨l, hl⟩ := ihx hη
    refine ⟨l.map fun p ↦ (q * p.1, p.2), ?_⟩
    rw [ratSpanComb_smul, dist_eq_norm, show c • x - (q : ℝ) • ratSpanComb V σ hm χ l =
      (c - (q : ℝ)) • x + (q : ℝ) • (x - ratSpanComb V σ hm χ l) by rw [sub_smul, smul_sub]; abel]
    have hq2' : ‖(q : ℝ) • (x - ratSpanComb V σ hm χ l)‖ < ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs]
      rw [dist_eq_norm] at hl
      calc |(q : ℝ)| * ‖x - ratSpanComb V σ hm χ l‖
          ≤ |(q : ℝ)| * η := mul_le_mul_of_nonneg_left hl.le (abs_nonneg _)
        _ < (|(q : ℝ)| + 1) * η := mul_lt_mul_of_pos_right (by linarith) hη
        _ = ε / 2 := by dsimp [η]; field_simp [(show 0 < |(q : ℝ)| + 1 by positivity).ne']
    exact (norm_add_le _ _).trans_lt (by linarith)

private lemma separableSpace_kolmogorovBanachSpace :
    TopologicalSpace.SeparableSpace ↥(kolmogorovBanachSpace V σ hm χ) := by
  have : Countable ℚ≥0 := NNRat.coe_injective.countable
  let D : Set ↥(kolmogorovBanachSpace V σ hm χ) :=
    Set.range fun l : List (ℚ × TestPotentialIdx × {q : ℚ≥0 // 0 < q}) ↦
      ⟨ratSpanComb V σ hm χ l,
        kolmogorovObsSpan₀_le_kolmogorovBanachSpace V σ hm χ (ratSpanComb_mem V σ hm χ l)⟩
  refine ⟨⟨D, Set.countable_range _, fun F ↦ ?_⟩⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hF_cl : (F : BoundedBorelMap (MarkedConfig V σ) ℝ) ∈
      closure (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) := by
    rw [← Submodule.topologicalClosure_coe]; exact F.property
  obtain ⟨G, hG_mem, hG_dist⟩ := Metric.mem_closure_iff.mp hF_cl (ε / 2) (half_pos hε)
  obtain ⟨l, hl⟩ := exists_ratSpanComb_dist_lt V σ hm χ hG_mem (half_pos hε)
  refine ⟨⟨ratSpanComb V σ hm χ l,
    kolmogorovObsSpan₀_le_kolmogorovBanachSpace V σ hm χ (ratSpanComb_mem V σ hm χ l)⟩,
    Set.mem_range_self l, ?_⟩
  rw [Subtype.dist_eq]
  refine (dist_triangle (F : BoundedBorelMap (MarkedConfig V σ) ℝ) G
    (ratSpanComb V σ hm χ l)).trans_lt ?_
  change dist (F : BoundedBorelMap (MarkedConfig V σ) ℝ) G +
    dist G (ratSpanComb V σ hm χ l) < ε
  linarith [hG_dist, hl]

/-- `↥(kolmogorovBanachSpace V σ hm χ)` is separable. -/
instance instSeparableSpaceKolmogorovBanachSpace :
    TopologicalSpace.SeparableSpace ↥(kolmogorovBanachSpace V σ hm χ) :=
  separableSpace_kolmogorovBanachSpace V σ hm χ

section SubspaceMembership

variable [IsFiniteMeasureOnCompacts χ]

/-- For every `s : ℝ≥0`, `shiftedEvolvedObs V σ hm χ θ s 0 ∈ kolmogorovBanachSpace V σ hm χ`. -/
theorem shiftedEvolvedObs_zero_mem_kolmogorovBanachSpace (θ : TestPotentialIdx) (s : ℝ≥0) :
    shiftedEvolvedObs V σ hm χ θ s 0 ∈ kolmogorovBanachSpace V σ hm χ := by
  rw [kolmogorovBanachSpace_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hspec⟩ := Metric.continuous_iff.mp
    (continuous_evolvedPotentialObs_norm V σ hm χ θ) s ε hε
  obtain ⟨q, hsq, hq_lt⟩ := exists_rat_btwn (show (s : ℝ) < (s : ℝ) + δ by linarith)
  let q_nn : ℚ≥0 := ⟨q, Rat.cast_nonneg.mp (s.coe_nonneg.trans hsq.le)⟩
  have hq_pos : 0 < q_nn := by
    change (0 : ℚ) < q; exact_mod_cast s.coe_nonneg.trans_lt hsq
  have hdist : dist (q_nn : ℝ≥0) s < δ := by
    rw [NNReal.dist_eq]
    have hq_coe : ((q_nn : ℝ≥0) : ℝ) = (q : ℝ) := rfl
    rw [hq_coe, abs_of_nonneg (sub_nonneg.mpr hsq.le)]
    linarith
  refine ⟨shiftedEvolvedObs V σ hm χ θ (q_nn : ℝ≥0) 0,
    Submodule.subset_span ⟨θ, q_nn, hq_pos, rfl⟩, ?_⟩
  rw [dist_comm]
  exact hspec (q_nn : ℝ≥0) hdist

/-- Every `configObsBorel V σ θ` lies in `kolmogorovBanachSpace V σ hm χ`. -/
theorem configObsBorel_mem_kolmogorovBanachSpace (θ : TestPotentialIdx) :
    configObsBorel V σ θ ∈ kolmogorovBanachSpace V σ hm χ := by
  have h0 : shiftedEvolvedObs V σ hm χ θ 0 0 = configObsBorel V σ θ := by
    rw [shiftedEvolvedObs_zero, evolvedObs_zero]
  rw [← h0]
  exact shiftedEvolvedObs_zero_mem_kolmogorovBanachSpace V σ hm χ θ 0

/-- For all `s t : ℝ≥0`, `shiftedEvolvedObs V σ hm χ θ s t` belongs to `kolmogorovBanachSpace`. -/
theorem shiftedEvolvedObs_mem_kolmogorovBanachSpace (θ : TestPotentialIdx) (s t : ℝ≥0) :
    shiftedEvolvedObs V σ hm χ θ s t ∈ kolmogorovBanachSpace V σ hm χ := by
  have heq : shiftedEvolvedObs V σ hm χ θ s t =
      Real.exp (arrivalExponent V σ m χ θ (t + s) - arrivalExponent V σ m χ θ s) •
        shiftedEvolvedObs V σ hm χ θ (t + s) 0 := by
    ext γ
    simp only [BoundedBorelMap.smul_apply, smul_eq_mul, shiftedEvolvedObs_apply, zero_add,
      evolvedObs_apply, evolvedObsFun_def, ← Real.exp_add]
    congr 1; ring
  rw [heq]
  exact Submodule.smul_mem _ _
    (shiftedEvolvedObs_zero_mem_kolmogorovBanachSpace V σ hm χ θ (t + s))

/-- For every `t : ℝ≥0`, `evolvedObs V σ hm χ θ t` belongs to `kolmogorovBanachSpace`. -/
theorem evolvedObs_mem_kolmogorovBanachSpace (θ : TestPotentialIdx) (t : ℝ≥0) :
    evolvedObs V σ hm χ θ t ∈ kolmogorovBanachSpace V σ hm χ := by
  simpa only [shiftedEvolvedObs_zero] using
    shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ 0 t

/-- For all `s t : ℝ≥0`, `kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s t` lies in
`kolmogorovBanachSpace`. -/
theorem kolmogorovOpShiftedEvolvedObsBorel_mem_kolmogorovBanachSpace
    (θ : TestPotentialIdx) (s t : ℝ≥0) :
    kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s t ∈ kolmogorovBanachSpace V σ hm χ := by
  have hd : Filter.Tendsto (slope (fun u : ℝ ↦
        shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal u)) (t : ℝ))
      (𝓝[>] (t : ℝ)) (𝓝 (kolmogorovOpShiftedEvolvedObsBorel V σ hm χ θ s t)) :=
    ((hasDerivWithinAt_iff_tendsto_slope).mp
      (hasDerivWithinAt_shiftedEvolvedObs_norm V σ hm χ θ s t)).mono_left
      (nhdsWithin_mono (t : ℝ) fun u (hu : (t : ℝ) < u) ↦
        ⟨t.coe_nonneg.trans hu.le, hu.ne'⟩)
  have hmem : ∀ᶠ r in 𝓝[>] (t : ℝ),
      slope (fun u : ℝ ↦ shiftedEvolvedObs V σ hm χ θ s (Real.toNNReal u)) (t : ℝ) r ∈
        (kolmogorovBanachSpace V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) :=
    eventually_mem_nhdsWithin.mono fun r (hr : (t : ℝ) < r) ↦ by
      rw [slope_def_module, Real.toNNReal_coe]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s _)
        (shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ s _))
  exact (isClosed_kolmogorovBanachSpace V σ hm χ).mem_of_tendsto hd hmem

private lemma tendsto_shiftedEvolvedObs_inv_nat_zero (θ : TestPotentialIdx) :
    (∀ n : ℕ, (0 : ℚ≥0) < (1 : ℚ≥0) / ((n : ℚ≥0) + 1)) ∧
    Filter.Tendsto (fun n : ℕ ↦
      shiftedEvolvedObs V σ hm χ θ (((1 : ℚ≥0) / ((n : ℚ≥0) + 1) : ℚ≥0) : ℝ≥0) 0)
      Filter.atTop (𝓝 (configObsBorel V σ θ)) := by
  let q : ℕ → ℚ≥0 := fun n ↦ (1 : ℚ≥0) / ((n : ℚ≥0) + 1)
  have hq_pos : ∀ n : ℕ, 0 < q n := fun n ↦ div_pos one_pos (by positivity)
  have hq_tend : Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ≥0)) Filter.atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe, NNReal.coe_zero]
    rw [show (fun n : ℕ ↦ ((q n : ℝ≥0) : ℝ)) = fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ by
      ext n; simp [q]]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
  have hc := (continuous_evolvedPotentialObs_norm V σ hm χ θ).tendsto 0
  rw [shiftedEvolvedObs_zero, evolvedObs_zero] at hc
  exact ⟨hq_pos, hc.comp hq_tend⟩

/-- Prop 2.10(iii) on $\mathcal{C}_0$ (Remark 3.3 `\label{i1rk}`): $\mathcal{C}_0$ separates all
Borel probability measures on $\widehat{\Gamma}$. -/
theorem isSeparating_kolmogorovObsSpan₀ (μ₁ μ₂ : ProbabilityMeasure (MarkedConfig V σ))
    (h : ∀ F ∈ kolmogorovObsSpan₀ V σ hm χ,
      ∫ γ, F γ ∂(μ₁ : Measure (MarkedConfig V σ)) =
        ∫ γ, F γ ∂(μ₂ : Measure (MarkedConfig V σ))) :
    μ₁ = μ₂ := by
  refine ProbabilityMeasure.isSeparating_iff.mp (isSeparating_configObsFamily V σ) fun f hf ↦ ?_
  rcases (mem_configObsFamily_iff V σ).mp hf with ⟨θ, rfl⟩
  let q : ℕ → ℚ≥0 := fun n ↦ (1 : ℚ≥0) / ((n : ℚ≥0) + 1)
  obtain ⟨hq_pos, hobs_tend⟩ := tendsto_shiftedEvolvedObs_inv_nat_zero V σ hm χ θ
  have hpt : ∀ γ, Filter.Tendsto
      (fun n : ℕ ↦ shiftedEvolvedObs V σ hm χ θ (q n : ℝ≥0) 0 γ) Filter.atTop
      (𝓝 (configObsBCF V σ θ γ)) := fun γ ↦ by
    have h1 := ((BoundedBorelMap.evalCLM γ).continuous.tendsto (configObsBorel V σ θ)).comp
      hobs_tend
    simpa only [q, Function.comp_def, BoundedBorelMap.evalCLM_apply, configObsBorel_apply,
      configObsBCF_apply] using h1
  have hint : ∀ (μ : ProbabilityMeasure (MarkedConfig V σ)), Filter.Tendsto
      (fun n : ℕ ↦ ∫ γ, shiftedEvolvedObs V σ hm χ θ (q n : ℝ≥0) 0 γ ∂(μ : Measure _))
      Filter.atTop (𝓝 (∫ γ, configObsBCF V σ θ γ ∂(μ : Measure _))) := fun μ ↦
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (shiftedEvolvedObs V σ hm χ θ (q n : ℝ≥0) 0).measurable.aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ Filter.Eventually.of_forall fun γ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (shiftedEvolvedObs_pos V σ hm χ θ _ _ γ)]
        exact shiftedEvolvedObs_le_one V σ hm χ θ _ _ γ)
      (Filter.Eventually.of_forall hpt)
  have heq_n : ∀ n : ℕ,
      ∫ γ, shiftedEvolvedObs V σ hm χ θ (q n : ℝ≥0) 0 γ
          ∂(μ₁ : Measure (MarkedConfig V σ)) =
        ∫ γ, shiftedEvolvedObs V σ hm χ θ (q n : ℝ≥0) 0 γ
          ∂(μ₂ : Measure (MarkedConfig V σ)) := fun n ↦
    h _ (Submodule.subset_span ((mem_kolmogorovObsGen_iff V σ hm χ).mpr
      ⟨θ, q n, hq_pos n, rfl⟩))
  exact tendsto_nhds_unique (hint μ₁) ((hint μ₂).congr fun n ↦ (heq_n n).symm)

/-- Prop 2.10(ii) on $\mathcal{C}_0$ (Remark 3.3 `\label{i1rk}`): `bpClosure 𝒞₀ = Set.univ`. -/
theorem bpClosure_kolmogorovObsSpan₀_eq_univ :
    bpClosure (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) =
      Set.univ := by
  have hgen_sub : BoundedBorelMap.ofBoundedContinuousFunction '' configObsFamily V σ ⊆
      bpClosure (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) := by
    rintro f ⟨g, hg, rfl⟩
    rcases (mem_configObsFamily_iff V σ).mp hg with ⟨θ, rfl⟩
    let q : ℕ → ℚ≥0 := fun n ↦ (1 : ℚ≥0) / ((n : ℚ≥0) + 1)
    obtain ⟨hq_pos, hobs_tend⟩ := tendsto_shiftedEvolvedObs_inv_nat_zero V σ hm χ θ
    refine (isBpClosed_iff.mp (isBpClosed_bpClosure _))
      (fun n ↦ shiftedEvolvedObs V σ hm χ θ (q n : ℝ≥0) 0)
      (BoundedBorelMap.ofBoundedContinuousFunction (configObsBCF V σ θ))
      (fun n ↦ subset_bpClosure _ (Submodule.subset_span
        ((mem_kolmogorovObsGen_iff V σ hm χ).mpr ⟨θ, q n, hq_pos n, rfl⟩)))
      ⟨1, fun n ↦ (BoundedBorelMap.norm_le zero_le_one).mpr fun γ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (shiftedEvolvedObs_pos V σ hm χ θ _ _ γ)]
        exact shiftedEvolvedObs_le_one V σ hm χ θ _ _ γ⟩
      (fun γ ↦ by
        have h1 := ((BoundedBorelMap.evalCLM γ).continuous.tendsto (configObsBorel V σ θ)).comp
          hobs_tend
        simpa only [q, Function.comp_def, BoundedBorelMap.evalCLM_apply,
          BoundedBorelMap.ofBoundedContinuousFunction_apply, configObsBorel_apply,
          configObsBCF_apply] using h1)
  have hspan_sub :
      (Submodule.span ℝ (BoundedBorelMap.ofBoundedContinuousFunction '' configObsFamily V σ) :
        Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) ⊆
        bpClosure (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact hgen_sub hx
    | zero => exact subset_bpClosure _ (Submodule.zero_mem _)
    | add x y _ _ ihx ihy =>
      let M := bpClosure (kolmogorovObsSpan₀ V σ hm χ :
        Set (BoundedBorelMap (MarkedConfig V σ) ℝ))
      have hleft : ∀ a ∈ kolmogorovObsSpan₀ V σ hm χ, ∀ b ∈ M, a + b ∈ M := fun a ha b hb ↦ by
        refine bpClosure_minimal (T := {b | a + b ∈ M})
          (fun b hb0 ↦ subset_bpClosure _ (Submodule.add_mem _ ha hb0)) ?_ hb
        rw [isBpClosed_iff]
        intro u v hu ⟨C, hC⟩ hpt
        exact (isBpClosed_iff.mp (isBpClosed_bpClosure _)) (fun n ↦ a + u n) (a + v) hu
          ⟨‖a‖ + C, fun n ↦ by linarith [norm_add_le a (u n), hC n]⟩ fun γ ↦ by
            simpa using tendsto_const_nhds.add (hpt γ)
      refine bpClosure_minimal (T := {a | a + y ∈ M})
        (fun a ha0 ↦ hleft a ha0 y ihy) ?_ ihx
      rw [isBpClosed_iff]
      intro u v hu ⟨C, hC⟩ hpt
      exact (isBpClosed_iff.mp (isBpClosed_bpClosure _)) (fun n ↦ u n + y) (v + y) hu
        ⟨C + ‖y‖, fun n ↦ by linarith [norm_add_le (u n) y, hC n]⟩ fun γ ↦ by
          simpa using (hpt γ).add tendsto_const_nhds
    | smul c x _ ihx =>
      refine bpClosure_minimal
        (T := {a | c • a ∈ bpClosure (kolmogorovObsSpan₀ V σ hm χ :
          Set (BoundedBorelMap (MarkedConfig V σ) ℝ))})
        (fun a ha0 ↦ subset_bpClosure _ (Submodule.smul_mem _ c ha0)) ?_ ihx
      rw [isBpClosed_iff]
      intro u v hu ⟨C, hC⟩ hpt
      exact (isBpClosed_iff.mp (isBpClosed_bpClosure _)) (fun n ↦ c • u n) (c • v) hu
        ⟨|c| * C, fun n ↦ by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hC n) (abs_nonneg _)⟩
        fun γ ↦ by simpa using (hpt γ).const_mul c
  exact Set.eq_univ_iff_forall.mpr fun f ↦
    bpClosure_minimal hspan_sub (isBpClosed_bpClosure _)
      ((bpClosure_span_configObsFamily_eq_univ V σ).symm ▸ Set.mem_univ f)

/-- Prop 2.10(i) on $\mathcal{C}_0$ (Remark 3.3 `\label{i1rk}`): $\sigma(\mathcal{C}_0) =
\mathcal{B}(\widehat{\Gamma})$. -/
theorem borel_eq_biSup_comap_kolmogorovObsSpan₀ :
    borel (MarkedConfig V σ) =
      ⨆ F ∈ (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)),
        MeasurableSpace.comap (F : MarkedConfig V σ → ℝ) inferInstance := by
  refine le_antisymm ?_ ?_
  · rw [borel_eq_biSup_comap_configObsFamily V σ]
    refine iSup₂_le fun f hf ↦ ?_
    rcases (mem_configObsFamily_iff V σ).mp hf with ⟨θ, rfl⟩
    let q : ℕ → ℚ≥0 := fun n ↦ (1 : ℚ≥0) / ((n : ℚ≥0) + 1)
    obtain ⟨hq_pos, hobs_tend⟩ := tendsto_shiftedEvolvedObs_inv_nat_zero V σ hm χ θ
    have hmeas_n : ∀ n : ℕ, @Measurable (MarkedConfig V σ) ℝ
        (⨆ F ∈ (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)),
          MeasurableSpace.comap (F : MarkedConfig V σ → ℝ) Real.measurableSpace)
        Real.measurableSpace (fun γ ↦ (shiftedEvolvedObs V σ hm χ θ (q n : ℝ≥0) 0) γ) := by
      intro n
      have hFn_mem : shiftedEvolvedObs V σ hm χ θ (q n : ℝ≥0) 0 ∈
          (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) :=
        SetLike.mem_coe.mpr (Submodule.subset_span ((mem_kolmogorovObsGen_iff V σ hm χ).mpr
          ⟨θ, q n, hq_pos n, rfl⟩))
      exact (@measurable_iff_comap_le _ _ _ Real.measurableSpace _).mpr
        (le_biSup (fun F : BoundedBorelMap (MarkedConfig V σ) ℝ ↦
          MeasurableSpace.comap (F : MarkedConfig V σ → ℝ) Real.measurableSpace) hFn_mem)
    have hmeas_lim : @Measurable (MarkedConfig V σ) ℝ
        (⨆ F ∈ (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)),
          MeasurableSpace.comap (F : MarkedConfig V σ → ℝ) Real.measurableSpace)
        Real.measurableSpace (fun γ ↦ (configObsBCF V σ θ) γ) :=
      @measurable_of_tendsto_metrizable _ _
        (⨆ F ∈ (kolmogorovObsSpan₀ V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)),
          MeasurableSpace.comap (F : MarkedConfig V σ → ℝ) Real.measurableSpace)
        _ _ _ _ _ _ hmeas_n
        (tendsto_pi_nhds.mpr fun γ ↦ by
          have h1 := ((BoundedBorelMap.evalCLM γ).continuous.tendsto
            (configObsBorel V σ θ)).comp hobs_tend
          simpa only [q, Function.comp_def, BoundedBorelMap.evalCLM_apply,
            configObsBorel_apply, configObsBCF_apply] using h1)
    exact (@measurable_iff_comap_le _ _ _ Real.measurableSpace _).mp hmeas_lim
  · refine iSup₂_le fun F _ ↦ measurable_iff_comap_le.mp ?_
    rw [← BorelSpace.measurable_eq]
    exact F.measurable

end SubspaceMembership

end BanachSubspace

/-! ### Markov contraction semigroup on `𝒞` and `‖S(t)‖ = 1` -/

section MarkovSemigroup

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X] (V : SpatialTestFamily X) (σ : AgeExponentSeq)
  {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]

private lemma measurable_markovBorelFun (t : ℝ≥0) (F : BoundedBorelMap (MarkedConfig V σ) ℝ) :
    Measurable fun γ : MarkedConfig V σ ↦ ∫ γ', F γ' ∂(transitionKernel V σ hm χ (t, γ)) := by
  have hk : Measurable fun γ ↦ transitionKernel V σ hm χ (t, γ) :=
    (transitionKernel V σ hm χ).measurable.comp (measurable_const.prodMk measurable_id)
  let κ : Kernel (MarkedConfig V σ) (MarkedConfig V σ) :=
    ⟨fun γ ↦ transitionKernel V σ hm χ (t, γ), hk⟩
  exact (F.measurable.stronglyMeasurable.integral_kernel (κ := κ)).measurable

private lemma abs_integral_markovBorel_le (t : ℝ≥0)
    (F : BoundedBorelMap (MarkedConfig V σ) ℝ) (γ : MarkedConfig V σ) :
    ‖∫ γ', F γ' ∂(transitionKernel V σ hm χ (t, γ))‖ ≤ ‖F‖ := by
  rw [Real.norm_eq_abs]
  refine (abs_integral_le_integral_abs).trans ?_
  have hint : Integrable (fun γ' : MarkedConfig V σ ↦ |F γ'|)
      (transitionKernel V σ hm χ (t, γ)) := (F.integrable _).abs
  exact (integral_mono hint (integrable_const ‖F‖) fun γ' ↦ by
    simpa [Real.norm_eq_abs] using F.norm_coe_le_norm γ').trans_eq (by simp)

/-- Markov transition operator $P_t : B_b(\widehat{\Gamma}) \to_{\mathrm{L}} B_b(\widehat{\Gamma})$
defined by $(P_t F)(\hat{\gamma}) = \int F(\hat{\gamma}')\, p_t^{\hat{\gamma}}(d\hat{\gamma}')$. -/
def markovBorelOp (t : ℝ≥0) :
    BoundedBorelMap (MarkedConfig V σ) ℝ →L[ℝ] BoundedBorelMap (MarkedConfig V σ) ℝ :=
  LinearMap.mkContinuous
    { toFun := fun F ↦ BoundedBorelMap.ofFunction
        (fun γ ↦ ∫ γ', F γ' ∂(transitionKernel V σ hm χ (t, γ)))
        (measurable_markovBorelFun V σ hm χ t F)
        ⟨‖F‖, norm_nonneg F, abs_integral_markovBorel_le V σ hm χ t F⟩
      map_add' := fun F₁ F₂ ↦ by
        ext γ
        simp only [BoundedBorelMap.add_apply, BoundedBorelMap.ofFunction_apply]
        exact integral_add (F₁.integrable (transitionKernel V σ hm χ (t, γ)))
          (F₂.integrable (transitionKernel V σ hm χ (t, γ)))
      map_smul' := fun c F ↦ by
        ext γ
        simp only [RingHom.id_apply, BoundedBorelMap.smul_apply, smul_eq_mul,
          BoundedBorelMap.ofFunction_apply]
        simpa using integral_smul c (F : MarkedConfig V σ → ℝ)
          (μ := transitionKernel V σ hm χ (t, γ)) }
    1 fun F ↦ by
      rw [one_mul]
      refine (BoundedBorelMap.norm_le (norm_nonneg F)).mpr fun γ ↦ ?_
      change ‖BoundedBorelMap.ofFunction
        (fun γ ↦ ∫ γ', F γ' ∂(transitionKernel V σ hm χ (t, γ)))
        (measurable_markovBorelFun V σ hm χ t F)
        ⟨‖F‖, norm_nonneg F, abs_integral_markovBorel_le V σ hm χ t F⟩ γ‖ ≤ ‖F‖
      rw [BoundedBorelMap.ofFunction_apply]
      exact abs_integral_markovBorel_le V σ hm χ t F γ

@[simp] theorem markovBorelOp_apply (t : ℝ≥0) (F : BoundedBorelMap (MarkedConfig V σ) ℝ)
    (γ : MarkedConfig V σ) :
    markovBorelOp V σ hm χ t F γ = ∫ γ', F γ' ∂(transitionKernel V σ hm χ (t, γ)) := by
  dsimp only [markovBorelOp]
  rw [LinearMap.mkContinuous_apply]
  exact BoundedBorelMap.ofFunction_apply _ _ _ _

theorem norm_markovBorelOp_le (t : ℝ≥0) : ‖markovBorelOp V σ hm χ t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp] theorem markovBorelOp_zero :
    markovBorelOp V σ hm χ 0 = ContinuousLinearMap.id ℝ _ := by
  ext F γ; simp [transitionKernel_zero, integral_dirac]

theorem markovBorelOp_add (t s : ℝ≥0) (F : BoundedBorelMap (MarkedConfig V σ) ℝ) :
    markovBorelOp V σ hm χ (t + s) F =
      markovBorelOp V σ hm χ t (markovBorelOp V σ hm χ s F) := by
  ext γ
  rw [markovBorelOp_apply, markovBorelOp_apply, add_comm t s,
    ← transitionKernel_comp V σ hm χ s t γ]
  have hk : Measurable fun γ' ↦ transitionKernel V σ hm χ (s, γ') :=
    (transitionKernel V σ hm χ).measurable.comp (measurable_const.prodMk measurable_id)
  have : IsProbabilityMeasure
      ((transitionKernel V σ hm χ (t, γ)).bind fun γ' ↦ transitionKernel V σ hm χ (s, γ')) :=
    isProbabilityMeasure_bind hk.aemeasurable (Filter.Eventually.of_forall fun _ ↦ inferInstance)
  rw [Measure.integral_bind hk.aemeasurable (F.integrable _)]
  simp only [markovBorelOp_apply]

/-- Exact Markov action on shifted evolved observables: $P_t(F^{\theta_s}) = F_t^{\theta_s}$. -/
theorem markovBorelOp_shiftedEvolvedObs_zero (θ : TestPotentialIdx) (s t : ℝ≥0) :
    markovBorelOp V σ hm χ t (shiftedEvolvedObs V σ hm χ θ s 0) =
      shiftedEvolvedObs V σ hm χ θ s t := by
  ext γ
  rw [markovBorelOp_apply]
  have hfn : (fun γ' : MarkedConfig V σ ↦ shiftedEvolvedObs V σ hm χ θ s 0 γ') =
      fun γ' ↦ Real.exp (-markedSum γ' (evolvedPotential V.toSpatialTestSeq σ m θ s)) :=
    funext (shiftedEvolvedObs_apply_zero V σ hm χ θ s)
  rw [hfn, integral_exp_neg_evolvedPotential_transitionKernel V σ hm χ θ t s γ,
    shiftedEvolvedObs_eval V σ hm χ θ s t γ]
  congr 2
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hflow := evolvedTheta_flow V.toSpatialTestSeq σ m θ s (Real.toNNReal u) x 0
  rw [zero_add, survivalFactor_at_zero] at hflow
  rw [add_comm (Real.toNNReal u) s]
  exact hflow.symm

/-- Markov invariance $P_t(\mathcal{C}) \subseteq \mathcal{C}$. -/
theorem markovBorelOp_mem_kolmogorovBanachSpace (t : ℝ≥0)
    {F : BoundedBorelMap (MarkedConfig V σ) ℝ} (hF : F ∈ kolmogorovBanachSpace V σ hm χ) :
    markovBorelOp V σ hm χ t F ∈ kolmogorovBanachSpace V σ hm χ := by
  have hgen : (kolmogorovObsGen V σ hm χ) ⊆
      {G | markovBorelOp V σ hm χ t G ∈ kolmogorovBanachSpace V σ hm χ} := by
    rintro _ ⟨θ, s, _, rfl⟩
    change markovBorelOp V σ hm χ t (shiftedEvolvedObs V σ hm χ θ (s : ℝ≥0) 0) ∈
      kolmogorovBanachSpace V σ hm χ
    rw [markovBorelOp_shiftedEvolvedObs_zero]
    exact shiftedEvolvedObs_mem_kolmogorovBanachSpace V σ hm χ θ (s : ℝ≥0) t
  have hsub : kolmogorovObsSpan₀ V σ hm χ ≤
      (kolmogorovBanachSpace V σ hm χ).comap (markovBorelOp V σ hm χ t).toLinearMap :=
    Submodule.span_le.mpr hgen
  have hclosed : IsClosed (((kolmogorovBanachSpace V σ hm χ).comap
      (markovBorelOp V σ hm χ t).toLinearMap) : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) := by
    change IsClosed ((markovBorelOp V σ hm χ t) ⁻¹'
      (kolmogorovBanachSpace V σ hm χ : Set (BoundedBorelMap (MarkedConfig V σ) ℝ)))
    exact (isClosed_kolmogorovBanachSpace V σ hm χ).preimage (markovBorelOp V σ hm χ t).continuous
  exact Submodule.topologicalClosure_minimal (kolmogorovObsSpan₀ V σ hm χ) hsub hclosed hF

/-- Restriction of the Markov operator $P_t$ as a `ContractionSemigroup` on the Banach space
$\mathcal{C}$ (`S_obs`). -/
def markovObsSemigroup :
    TauCeti.Semigroups.ContractionSemigroup ↥(kolmogorovBanachSpace V σ hm χ) where
  toFun t := (markovBorelOp V σ hm χ t).restrict
    (fun F hF ↦ markovBorelOp_mem_kolmogorovBanachSpace V σ hm χ t hF)
  map_zero' := by ext ⟨F, hF⟩ γ; simp
  map_add' s t := by ext ⟨F, hF⟩ γ; exact congrArg (· γ) (markovBorelOp_add V σ hm χ s t F)
  continuousAt_zero' := by
    rintro ⟨F, hF⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hF_cl : F ∈ closure (kolmogorovObsSpan₀ V σ hm χ :
        Set (BoundedBorelMap (MarkedConfig V σ) ℝ)) := by
      rw [← Submodule.topologicalClosure_coe]; exact hF
    obtain ⟨G, hG_mem, hGF⟩ := Metric.mem_closure_iff.mp hF_cl (ε / 3) (by positivity)
    have hG_tend : Filter.Tendsto (fun t : ℝ≥0 ↦ markovBorelOp V σ hm χ t G) (𝓝 0) (𝓝 G) := by
      clear hF_cl hGF F hF
      induction hG_mem using Submodule.span_induction with
      | mem x hx =>
        rcases (mem_kolmogorovObsGen_iff V σ hm χ).mp hx with ⟨θ, s, _, rfl⟩
        simpa [markovBorelOp_shiftedEvolvedObs_zero] using
          tendsto_shiftedEvolvedObs_nhds V σ hm χ θ (s : ℝ≥0)
      | zero => simp
      | add x y _ _ ihx ihy =>
        simpa [ContinuousLinearMap.map_add] using ihx.add ihy
      | smul c x _ ihx =>
        simpa [ContinuousLinearMap.map_smul] using tendsto_const_nhds.smul ihx
    have hG_ev : ∀ᶠ t : ℝ≥0 in 𝓝 0, dist (markovBorelOp V σ hm χ t G) G < ε / 3 :=
      (Metric.tendsto_nhds.mp hG_tend) (ε / 3) (by positivity)
    filter_upwards [hG_ev] with t ht
    rw [Subtype.dist_eq]
    have h0 : ((((markovBorelOp V σ hm χ 0).restrict
          (fun x hx ↦ markovBorelOp_mem_kolmogorovBanachSpace V σ hm χ 0 hx)) ⟨F, hF⟩ :
          ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ) = F := by
      change markovBorelOp V σ hm χ 0 F = F
      simp
    have ht_eq : ((((markovBorelOp V σ hm χ t).restrict
          (fun x hx ↦ markovBorelOp_mem_kolmogorovBanachSpace V σ hm χ t hx)) ⟨F, hF⟩ :
          ↥(kolmogorovBanachSpace V σ hm χ)) : BoundedBorelMap (MarkedConfig V σ) ℝ) =
        markovBorelOp V σ hm χ t F := rfl
    rw [h0, ht_eq]
    have hcontr : dist (markovBorelOp V σ hm χ t F) (markovBorelOp V σ hm χ t G) ≤ dist F G := by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.map_sub]
      calc ‖markovBorelOp V σ hm χ t (F - G)‖
          ≤ ‖markovBorelOp V σ hm χ t‖ * ‖F - G‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖F - G‖ :=
            mul_le_mul_of_nonneg_right (norm_markovBorelOp_le V σ hm χ t) (norm_nonneg _)
        _ = ‖F - G‖ := one_mul _
    calc dist (markovBorelOp V σ hm χ t F) F
        ≤ dist (markovBorelOp V σ hm χ t F) (markovBorelOp V σ hm χ t G) +
            dist (markovBorelOp V σ hm χ t G) G + dist G F :=
          dist_triangle4 _ _ _ _
      _ < dist F G + ε / 3 + dist F G := by
          rw [dist_comm G F]; linarith [hcontr, ht]
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring
  contracting t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ⟨F, hF⟩ ↦ ?_
    rw [one_mul]
    exact (ContinuousLinearMap.le_opNorm (markovBorelOp V σ hm χ t) F).trans
      ((mul_le_of_le_one_left (norm_nonneg F) (norm_markovBorelOp_le V σ hm χ t)))

@[simp] theorem markovObsSemigroup_apply (t : ℝ≥0) (F : ↥(kolmogorovBanachSpace V σ hm χ)) :
    (markovObsSemigroup V σ hm χ t F : BoundedBorelMap (MarkedConfig V σ) ℝ) =
      markovBorelOp V σ hm χ t (F : BoundedBorelMap (MarkedConfig V σ) ℝ) := by rfl

private def thetaPow (θ : TestPotentialIdx) : ℕ → TestPotentialIdx
  | 0 => θ
  | n + 1 => (thetaPow θ n).star θ

omit [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma configObs_thetaPow (θ : TestPotentialIdx) (n : ℕ) (γ : MarkedConfig V σ) :
    configObs V σ (thetaPow θ n) γ = (configObs V σ θ γ) ^ (n + 1) := by
  induction n with
  | zero => simp [thetaPow]
  | succ n ih => rw [thetaPow, configObs_star, ih, ← pow_succ]

private lemma sum_binom_alt_eq (p : ℝ) (N : ℕ) :
    ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (N.choose (j + 1) : ℝ) * p ^ (j + 1) =
      1 - (1 - p) ^ N := by
  have hbin := add_pow (-p) (1 : ℝ) N
  rw [Finset.sum_range_succ'] at hbin
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_pow, mul_one,
    tsub_zero] at hbin
  have hbin' : (1 - p) ^ N =
      (∑ j ∈ Finset.range N, (-p) ^ (j + 1) * (1 : ℝ) ^ (N - (j + 1)) *
        (N.choose (j + 1) : ℝ)) + 1 := by
    simpa [sub_eq_add_neg, add_comm] using hbin
  have hrew : (∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * (N.choose (j + 1) : ℝ) * p ^ (j + 1)) =
      -∑ j ∈ Finset.range N, (-p) ^ (j + 1) * (1 : ℝ) ^ (N - (j + 1)) *
        (N.choose (j + 1) : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow, one_pow, mul_one, pow_succ']
    ring
  rw [hrew]; linarith

/-- Exact contraction-semigroup operator norm $\|S_{\mathrm{obs}}(t)\| = 1$ for all $t \ge 0$
(matching Theorem 3.8 `\label{i1tm}`). -/
theorem norm_markovObsSemigroup_eq_one (t : ℝ≥0) :
    ‖markovObsSemigroup V σ hm χ t‖ = 1 := by
  refine le_antisymm ((markovObsSemigroup V σ hm χ).contracting t) ?_
  let θ₀ : TestPotentialIdx := TestPotentialIdx.single (1, 1, 1)
  let hN : ℕ → ↥(kolmogorovBanachSpace V σ hm χ) := fun N ↦
    ∑ j ∈ Finset.range N, ((-1 : ℝ) ^ j * (N.choose (j + 1) : ℝ)) •
      ⟨configObsBorel V σ (thetaPow θ₀ j),
        configObsBorel_mem_kolmogorovBanachSpace V σ hm χ (thetaPow θ₀ j)⟩
  have hhN_eval : ∀ N : ℕ, ∀ γ : MarkedConfig V σ,
      (hN N : BoundedBorelMap (MarkedConfig V σ) ℝ) γ = 1 - (1 - configObs V σ θ₀ γ) ^ N := by
    intro N γ
    dsimp only [hN]
    rw [Submodule.coe_sum, ← BoundedBorelMap.evalCLM_apply γ, map_sum]
    simp_rw [BoundedBorelMap.evalCLM_apply, SetLike.val_smul, BoundedBorelMap.smul_apply,
      smul_eq_mul, configObsBorel_apply, configObs_thetaPow]
    exact sum_binom_alt_eq _ N
  have hhN_norm : ∀ N : ℕ, 1 ≤ N → ‖hN N‖ = 1 := fun N hN1 ↦ by
    refine le_antisymm ?_ ?_
    · change ‖(hN N : BoundedBorelMap (MarkedConfig V σ) ℝ)‖ ≤ 1
      refine (BoundedBorelMap.norm_le zero_le_one).mpr fun γ ↦ ?_
      rw [Real.norm_eq_abs, hhN_eval]
      have hp0 : 0 < configObs V σ θ₀ γ := configObs_pos V σ θ₀ γ
      have hp1 : configObs V σ θ₀ γ ≤ 1 := configObs_le_one V σ θ₀ γ
      have hpow0 : 0 ≤ (1 - configObs V σ θ₀ γ) ^ N := pow_nonneg (by linarith) N
      have hpow1 : (1 - configObs V σ θ₀ γ) ^ N ≤ 1 :=
        pow_le_one₀ (by linarith) (by linarith)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h1 : |(hN N : BoundedBorelMap (MarkedConfig V σ) ℝ) ∅| = 1 := by
        rw [hhN_eval, configObs_empty, sub_self, zero_pow (by omega), sub_zero, abs_one]
      rw [← h1]
      exact (BoundedBorelMap.norm_coe_le_norm (hN N : BoundedBorelMap (MarkedConfig V σ) ℝ) ∅)
  have htend_eval : Filter.Tendsto (fun N : ℕ ↦
      (markovObsSemigroup V σ hm χ t (hN N) : BoundedBorelMap (MarkedConfig V σ) ℝ) ∅)
      Filter.atTop (𝓝 1) := by
    have hpt : ∀ γ : MarkedConfig V σ, Filter.Tendsto
        (fun N : ℕ ↦ (hN N : BoundedBorelMap (MarkedConfig V σ) ℝ) γ) Filter.atTop (𝓝 1) := by
      intro γ
      simp_rw [hhN_eval]
      have hlt : 1 - configObs V σ θ₀ γ < 1 := by linarith [configObs_pos V σ θ₀ γ]
      have hnn : 0 ≤ 1 - configObs V σ θ₀ γ := by linarith [configObs_le_one V σ θ₀ γ]
      simpa using tendsto_const_nhds.sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one hnn hlt)
    have hint := tendsto_integral_of_dominated_convergence
      (μ := transitionKernel V σ hm χ (t, ∅)) (fun _ ↦ (1 : ℝ))
      (fun N ↦ (hN N : BoundedBorelMap (MarkedConfig V σ) ℝ).measurable.aestronglyMeasurable)
      (integrable_const 1)
      (fun N ↦ Filter.Eventually.of_forall fun γ ↦ by
        rcases eq_or_ne N 0 with rfl | hN0
        · simp [hN]
        · exact (BoundedBorelMap.norm_coe_le_norm _ γ).trans
            (hhN_norm N (Nat.pos_of_ne_zero hN0)).le)
      (Filter.Eventually.of_forall hpt)
    simpa [markovObsSemigroup_apply, markovBorelOp_apply] using hint
  have hle_N : ∀ N : ℕ, 1 ≤ N →
      |(markovObsSemigroup V σ hm χ t (hN N) : BoundedBorelMap (MarkedConfig V σ) ℝ) ∅| ≤
        ‖markovObsSemigroup V σ hm χ t‖ := fun N hN1 ↦ by
    calc |(markovObsSemigroup V σ hm χ t (hN N) : BoundedBorelMap (MarkedConfig V σ) ℝ) ∅|
        = ‖(markovObsSemigroup V σ hm χ t (hN N) : BoundedBorelMap (MarkedConfig V σ) ℝ) ∅‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖(markovObsSemigroup V σ hm χ t (hN N) : BoundedBorelMap (MarkedConfig V σ) ℝ)‖ :=
          BoundedBorelMap.norm_coe_le_norm _ ∅
      _ = ‖markovObsSemigroup V σ hm χ t (hN N)‖ := Submodule.norm_coe _
      _ ≤ ‖markovObsSemigroup V σ hm χ t‖ * ‖hN N‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖markovObsSemigroup V σ hm χ t‖ := by rw [hhN_norm N hN1, mul_one]
  exact le_of_tendsto (htend_eval.abs.trans_eq (by simp))
    (Filter.eventually_atTop.mpr ⟨1, hle_N⟩)

end MarkovSemigroup

end

end Papers.arxiv_2112_04992
