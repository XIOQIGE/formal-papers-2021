module
/- Source paper attribution (adapted work):
   Adapted from: Hsin-Lun Li, "Mixed Deffuant Dynamics", arXiv:2112.02956v1,
   https://arxiv.org/abs/2112.02956v1. Copyright (c) 2021 Hsin-Lun Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: formalized in Lean 4; no endorsement by the original author is implied.
-/
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Mixed Deffuant Dynamics: Graphs, Deterministic Steps, Lyapunov Drop, and Product Process

Foundational objects, deterministic step inequalities, Lyapunov functional, stochastic process
interface, natural filtration, supermartingale property, and canonical Kolmogorov product
probability space for mixed Deffuant opinion dynamics on finite agent sets in real normed spaces.

## Main declarations

- **Graphs, diameter, and convex hull**: `opinionGraph`, `profileGraph`, `IsDeltaTrivial`,
  `maxOpinionDiam`, `maxOpinionDiam_eq_diam_range`, `mem_convexHull_range_iff_exists_stochastic`.
- **Deterministic mixed and classical updates**: `mixedDeffuantStep`, `deffuantStep`,
  `mixedDeffuantStep_const_eq_deffuantStep`, `convexHull_range_mixedDeffuantStep_subset`,
  `IsDeltaTrivial.mixedDeffuantStep`, `maxOpinionDiam_mixedDeffuantStep_le`.
- **Pairwise norm drop and Lyapunov functional**: `norm_sub_mixedDeffuantStep_eq`,
  `norm_mixedDeffuantStep_sub_add_le`, `norm_mixedDeffuantStep_sub_add_le_sub_two_mul`,
  `exists_unselected_social_edge_violates_lemma_inq`, `lyapunovZ`,
  `lyapunovZ_mixedDeffuantStep_le`, `two_mul_sub_le_lyapunovZ_sub`,
  `mul_le_lyapunovZ_sub_of_mem_closedBall`.
- **Stochastic process, filtration, supermartingale, and Kolmogorov model**: `SocialSelection`,
  `socialEdgeStepMeasure`, `inv_choose_two_le_socialEdgeStepMeasure_real_of_adj`,
  `mixedDeffuantTrajectory`, `IsMixedDeffuantProcess`, `mixedDeffuantFiltration`,
  `indep_mixedDeffuantFiltration_sel`, `supermartingale_lyapunovZ`, `MixedDeffuantSample`,
  `mixedDeffuantMeasure`, `canonicalInitOpinion`, `canonicalEdgeSel`.

## Source correspondence

- `main.tex`, lines 73–106 (Section 1): social graph `G(t)`, opinion
  graph `\mathscr{G}(t)`, profile `G(t) \cap \mathscr{G}(t)`, classical and mixed Deffuant update
  equations, `δ`-triviality, and stochastic convex-hull representation.
- `main.tex`, lines 108–140 (Section 2, Lemma 1 and
  equation (1)) and lines 148–153, 207: pairwise norm inequalities for the selected edge,
  Lyapunov functional `Z_c(t)`, closed-ball decrement bound, uniform edge-selection lower bound
  `1 / \binom{|V|}{2}`, and supermartingale structure of `Z_c(t)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Sym2

namespace Papers.arxiv_2112_02956

universe u v

/-! ### 1. Graphs, δ-triviality, opinion diameter, and convex hull -/

section GraphsAndDiam

variable {V E : Type*}

section Seminormed

variable [SeminormedAddCommGroup E]

/-- Opinion graph on `V` at threshold `ε` and configuration `x : V → E`, joining distinct agents
`i ≠ j` with `‖x i - x j‖ ≤ ε`. -/
def opinionGraph (ε : ℝ) (x : V → E) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ‖x i - x j‖ ≤ ε
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Explicit definition of `opinionGraph`. -/
theorem opinionGraph_def (ε : ℝ) (x : V → E) :
    opinionGraph ε x =
      { Adj := fun i j ↦ i ≠ j ∧ ‖x i - x j‖ ≤ ε
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

@[simp, grind =]
theorem opinionGraph_adj {ε : ℝ} {x : V → E} {i j : V} :
    (opinionGraph ε x).Adj i j ↔ i ≠ j ∧ ‖x i - x j‖ ≤ ε := by rfl

/-- Increasing the confidence threshold `ε` enlarges the opinion graph. -/
theorem opinionGraph_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) (x : V → E) :
    opinionGraph ε₁ x ≤ opinionGraph ε₂ x := fun _ _ h ↦ ⟨h.1, h.2.trans hε⟩

/-- Profile graph `G ⊓ opinionGraph ε x` combining social graph `G` and opinion graph at `ε`. -/
def profileGraph (G : SimpleGraph V) (ε : ℝ) (x : V → E) : SimpleGraph V :=
  G ⊓ opinionGraph ε x

/-- Explicit definition of `profileGraph` as `G ⊓ opinionGraph ε x`. -/
theorem profileGraph_def (G : SimpleGraph V) (ε : ℝ) (x : V → E) :
    profileGraph G ε x = G ⊓ opinionGraph ε x := by rfl

@[simp, grind =]
theorem profileGraph_adj {G : SimpleGraph V} {ε : ℝ} {x : V → E} {i j : V} :
    (profileGraph G ε x).Adj i j ↔ G.Adj i j ∧ ‖x i - x j‖ ≤ ε :=
  ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, G.ne_of_adj h.1, h.2⟩⟩

/-- Every edge of `profileGraph G ε x` is a social edge of `G`. -/
theorem profileGraph_le_left (G : SimpleGraph V) (ε : ℝ) (x : V → E) :
    profileGraph G ε x ≤ G := inf_le_left

/-- Every edge of `profileGraph G ε x` is an opinion edge of `opinionGraph ε x`. -/
theorem profileGraph_le_right (G : SimpleGraph V) (ε : ℝ) (x : V → E) :
    profileGraph G ε x ≤ opinionGraph ε x := inf_le_right

/-- An opinion configuration `x : V → E` is `δ`-trivial if `∀ i j, ‖x i - x j‖ ≤ δ`. -/
def IsDeltaTrivial (δ : ℝ) (x : V → E) : Prop := ∀ i j : V, ‖x i - x j‖ ≤ δ

/-- Explicit definition of `IsDeltaTrivial`. -/
theorem isDeltaTrivial_def (δ : ℝ) (x : V → E) :
    IsDeltaTrivial δ x = ∀ i j : V, ‖x i - x j‖ ≤ δ := by rfl

@[simp, grind =]
theorem isDeltaTrivial_iff {δ : ℝ} {x : V → E} :
    IsDeltaTrivial δ x ↔ ∀ i j : V, ‖x i - x j‖ ≤ δ := by rfl

/-- `IsDeltaTrivial` is monotone in `δ`. -/
theorem IsDeltaTrivial.mono {δ₁ δ₂ : ℝ} {x : V → E} (h : IsDeltaTrivial δ₁ x) (hδ : δ₁ ≤ δ₂) :
    IsDeltaTrivial δ₂ x := fun i j ↦ (h i j).trans hδ

/-- When `x` is `ε`-trivial, `opinionGraph ε x = ⊤`. -/
theorem opinionGraph_eq_top_of_isDeltaTrivial {ε : ℝ} {x : V → E} (h : IsDeltaTrivial ε x) :
    opinionGraph ε x = ⊤ := by ext i j; simp [isDeltaTrivial_iff.mp h i j]

/-- When `x` is `ε`-trivial, `profileGraph G ε x = G`. -/
theorem profileGraph_eq_of_isDeltaTrivial (G : SimpleGraph V) {ε : ℝ} {x : V → E}
    (h : IsDeltaTrivial ε x) : profileGraph G ε x = G := by
  rw [profileGraph_def, opinionGraph_eq_top_of_isDeltaTrivial h, inf_top_eq]

/-- Maximum pairwise opinion distance `max_{i, j ∈ V} ‖x i - x j‖` on finite `V` (`0` if empty). -/
noncomputable def maxOpinionDiam [Fintype V] (x : V → E) : ℝ :=
  if h : (Finset.univ : Finset (V × V)).Nonempty then
    (Finset.univ : Finset (V × V)).sup' h (fun p ↦ ‖x p.1 - x p.2‖)
  else 0

/-- Explicit definition of `maxOpinionDiam`. -/
theorem maxOpinionDiam_def [Fintype V] (x : V → E) :
    maxOpinionDiam x =
      if h : (Finset.univ : Finset (V × V)).Nonempty then
        (Finset.univ : Finset (V × V)).sup' h (fun p ↦ ‖x p.1 - x p.2‖)
      else 0 := by rfl

@[simp]
theorem maxOpinionDiam_of_isEmpty [Fintype V] [IsEmpty V] (x : V → E) :
    maxOpinionDiam x = 0 := by simp [maxOpinionDiam]

/-- `maxOpinionDiam x` is always nonnegative. -/
theorem maxOpinionDiam_nonneg [Fintype V] (x : V → E) : 0 ≤ maxOpinionDiam x := by
  rw [maxOpinionDiam_def]
  split_ifs with h
  · obtain ⟨⟨i, _⟩, _⟩ := h
    simpa using Finset.le_sup' (fun p : V × V ↦ ‖x p.1 - x p.2‖) (Finset.mem_univ (i, i))
  · exact le_rfl

/-- Every pairwise opinion distance `‖x i - x j‖` is bounded above by `maxOpinionDiam x`. -/
theorem norm_sub_le_maxOpinionDiam [Fintype V] (x : V → E) (i j : V) :
    ‖x i - x j‖ ≤ maxOpinionDiam x := by
  rw [maxOpinionDiam_def]
  split_ifs with hne
  · exact Finset.le_sup' (fun p : V × V ↦ ‖x p.1 - x p.2‖) (Finset.mem_univ (i, j))
  · exact False.elim (hne ⟨(i, j), Finset.mem_univ _⟩)

/-- For `0 ≤ δ`, `maxOpinionDiam x ≤ δ` holds if and only if `x` is `δ`-trivial. -/
theorem maxOpinionDiam_le_iff [Fintype V] {x : V → E} {δ : ℝ} (hδ : 0 ≤ δ) :
    maxOpinionDiam x ≤ δ ↔ IsDeltaTrivial δ x := by
  refine ⟨fun h i j ↦ (norm_sub_le_maxOpinionDiam x i j).trans h, fun h ↦ ?_⟩
  rw [maxOpinionDiam_def]; split_ifs with hne
  · exact Finset.sup'_le hne _ fun p _ ↦ h p.1 p.2
  · exact hδ

/-- On any finite agent set `V`, `maxOpinionDiam x` equals `Metric.diam (Set.range x)`. -/
theorem maxOpinionDiam_eq_diam_range [Fintype V] (x : V → E) :
    maxOpinionDiam x = Metric.diam (Set.range x) := by
  apply le_antisymm
  · rw [maxOpinionDiam_le_iff Metric.diam_nonneg, isDeltaTrivial_iff]
    intro i j; rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem (Set.finite_range x).isBounded
      (Set.mem_range_self i) (Set.mem_range_self j)
  · refine Metric.diam_le_of_forall_dist_le (maxOpinionDiam_nonneg x) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; rw [dist_eq_norm]; exact norm_sub_le_maxOpinionDiam x i j

/-- `maxOpinionDiam` is continuous on `V → E`. -/
@[fun_prop]
theorem continuous_maxOpinionDiam [Fintype V] :
    Continuous (fun x : V → E ↦ maxOpinionDiam x) := by
  classical
  have hfun : (fun x : V → E ↦ maxOpinionDiam x) =
      if h : (Finset.univ : Finset (V × V)).Nonempty then
        fun x ↦ (Finset.univ : Finset (V × V)).sup' h (fun p ↦ ‖x p.1 - x p.2‖)
      else fun _ ↦ 0 := by ext x; rw [maxOpinionDiam_def]; split_ifs <;> rfl
  rw [hfun]; split_ifs with h
  · exact Continuous.finset_sup'_apply h fun p _ ↦
      ((continuous_apply p.1).sub (continuous_apply p.2)).norm
  · exact continuous_const

end Seminormed

/-- Stochastic-weight characterization of `convexHull ℝ (Set.range x)` on finite `V`. -/
theorem mem_convexHull_range_iff_exists_stochastic [AddCommGroup E] [Module ℝ E] [Fintype V]
    {x : V → E} {v : E} :
    v ∈ convexHull ℝ (Set.range x) ↔
      ∃ w : V → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • x i = v := by
  classical
  refine ⟨fun hv ↦ ?_, ?_⟩
  · suffices hvS : v ∈ {u : E | ∃ w : V → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • x i = u} by
      exact hvS
    refine convexHull_min ?_ ?_ hv
    · rintro _ ⟨i₀, rfl⟩
      refine ⟨fun i ↦ if i = i₀ then 1 else 0, fun i ↦ ?_, by simp, by simp⟩
      dsimp only; split_ifs <;> norm_num
    · rintro u₁ ⟨w₁, hw₁0, hw₁1, rfl⟩ u₂ ⟨w₂, hw₂0, hw₂1, rfl⟩ a b ha hb hab
      refine ⟨fun i ↦ a * w₁ i + b * w₂ i,
        fun i ↦ add_nonneg (mul_nonneg ha (hw₁0 i)) (mul_nonneg hb (hw₂0 i)), ?_, ?_⟩
      · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, hab]
      · simp_rw [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  · rintro ⟨w, hw0, hw1, rfl⟩
    exact mem_convexHull_of_exists_fintype w x hw0 hw1 (fun i ↦ Set.mem_range_self i) rfl

end GraphsAndDiam

/-! ### 2. Deterministic update step, classical reduction, and convexity/triviality invariance -/

section DeterministicStep

variable {V E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def pairUpdate (ε μ : ℝ) (x : V → E) (i j k : V) : E :=
  @ite _ (i ≠ j ∧ ‖x i - x j‖ ≤ ε) (Classical.propDecidable _)
    (@ite _ (k = i) (Classical.propDecidable _) (x i + μ • (x j - x i))
      (@ite _ (k = j) (Classical.propDecidable _) (x j + μ • (x i - x j)) (x k)))
    (x k)

private lemma pairUpdate_swap (ε μ : ℝ) (x : V → E) (i j : V) :
    pairUpdate ε μ x i j = pairUpdate ε μ x j i := by
  classical
  ext k
  have hcond : (i ≠ j ∧ ‖x i - x j‖ ≤ ε) ↔ (j ≠ i ∧ ‖x j - x i‖ ≤ ε) := by
    rw [ne_comm, norm_sub_rev]
  by_cases h : i ≠ j ∧ ‖x i - x j‖ ≤ ε
  · have h' : j ≠ i ∧ ‖x j - x i‖ ≤ ε := hcond.mp h
    by_cases hki : k = i
    · subst hki; simp [pairUpdate, h, h']
    · by_cases hkj : k = j
      · subst hkj; simp [pairUpdate, h, h']
      · simp [pairUpdate, h, h', hki, hkj]
  · have h' : ¬(j ≠ i ∧ ‖x j - x i‖ ≤ ε) := fun hc ↦ h (hcond.mpr hc)
    simp [pairUpdate, h, h']

/-- One-step deterministic mixed Deffuant update at threshold `ε`, rate `μ`, configuration `x`,
and optional unordered pair `sel : Option (Sym2 V)`. -/
noncomputable def mixedDeffuantStep (ε μ : ℝ) (x : V → E) (sel : Option (Sym2 V)) : V → E :=
  match sel with
  | Option.none => x
  | Option.some e => Sym2.lift ⟨pairUpdate ε μ x, pairUpdate_swap ε μ x⟩ e

/-- Pointwise evaluation formula defining `mixedDeffuantStep` on `Option.some s(i, j)`. -/
theorem mixedDeffuantStep_def (ε μ : ℝ) (x : V → E) (i j k : V) :
    mixedDeffuantStep ε μ x (Option.some s(i, j)) k =
      @ite _ (i ≠ j ∧ ‖x i - x j‖ ≤ ε) (Classical.propDecidable _)
        (@ite _ (k = i) (Classical.propDecidable _) (x i + μ • (x j - x i))
          (@ite _ (k = j) (Classical.propDecidable _) (x j + μ • (x i - x j)) (x k)))
        (x k) := by rfl

@[simp, grind =]
theorem mixedDeffuantStep_none (ε μ : ℝ) (x : V → E) :
    mixedDeffuantStep ε μ x Option.none = x := by rfl

@[simp, grind =]
theorem mixedDeffuantStep_some_diag (ε μ : ℝ) (x : V → E) (i : V) :
    mixedDeffuantStep ε μ x (Option.some s(i, i)) = x := by
  classical
  ext k; rw [mixedDeffuantStep_def]; simp

/-- Symmetry of `mixedDeffuantStep` under swapping vertices in `s(i, j)`. -/
theorem mixedDeffuantStep_some_swap (ε μ : ℝ) (x : V → E) (i j : V) :
    mixedDeffuantStep ε μ x (Option.some s(i, j)) =
      mixedDeffuantStep ε μ x (Option.some s(j, i)) := by rw [Sym2.eq_swap]

@[simp]
theorem mixedDeffuantStep_some_left_of_le {ε : ℝ} (μ : ℝ) {x : V → E} {i j : V}
    (hne : i ≠ j) (hle : ‖x i - x j‖ ≤ ε) :
    mixedDeffuantStep ε μ x (Option.some s(i, j)) i = x i + μ • (x j - x i) := by
  classical
  rw [mixedDeffuantStep_def]; simp [hne, hle]

@[simp]
theorem mixedDeffuantStep_some_right_of_le {ε : ℝ} (μ : ℝ) {x : V → E} {i j : V}
    (hne : i ≠ j) (hle : ‖x i - x j‖ ≤ ε) :
    mixedDeffuantStep ε μ x (Option.some s(i, j)) j = x j + μ • (x i - x j) := by
  classical
  rw [mixedDeffuantStep_def]; simp [hne, hne.symm, hle]

@[simp]
theorem mixedDeffuantStep_some_of_gt {ε : ℝ} (μ : ℝ) {x : V → E} {i j : V}
    (hgt : ε < ‖x i - x j‖) :
    mixedDeffuantStep ε μ x (Option.some s(i, j)) = x := by
  classical
  ext k; rw [mixedDeffuantStep_def]; simp [not_le_of_gt hgt]

@[simp]
theorem mixedDeffuantStep_some_other (ε μ : ℝ) (x : V → E) {i j k : V}
    (hki : k ≠ i) (hkj : k ≠ j) :
    mixedDeffuantStep ε μ x (Option.some s(i, j)) k = x k := by
  classical
  rw [mixedDeffuantStep_def]; split_ifs <;> simp_all

@[simp]
theorem mixedDeffuantStep_zero (ε : ℝ) (x : V → E) (sel : Option (Sym2 V)) :
    mixedDeffuantStep ε 0 x sel = x := by
  classical
  cases sel with
  | none => rfl
  | some e =>
    induction e using Sym2.ind with
    | _ i j =>
      ext k; rw [mixedDeffuantStep_def]
      split_ifs with h1 hki hkj
      · subst hki; simp
      · subst hkj; simp
      · rfl
      · rfl

/-- When `μ = 0`, `mixedDeffuantStep` leaves every opinion configuration unchanged. -/
theorem mixedDeffuantStep_eq_self_of_zero {ε μ : ℝ} (hμ : μ = 0) (x : V → E)
    (sel : Option (Sym2 V)) : mixedDeffuantStep ε μ x sel = x := by
  subst hμ; exact mixedDeffuantStep_zero ε x sel

/-- Classical constant-`(G, μ)` Deffuant update step on social graph `G`. -/
noncomputable def deffuantStep (G : SimpleGraph V) (ε μ : ℝ) (x : V → E)
    (sel : Option (Sym2 V)) : V → E :=
  match sel with
  | Option.none => x
  | Option.some e =>
      @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _)
        (mixedDeffuantStep ε μ x (Option.some e)) x

/-- Explicit definition of `deffuantStep`. -/
theorem deffuantStep_def (G : SimpleGraph V) (ε μ : ℝ) (x : V → E) (sel : Option (Sym2 V)) :
    deffuantStep G ε μ x sel =
      match sel with
      | Option.none => x
      | Option.some e =>
          @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _)
            (mixedDeffuantStep ε μ x (Option.some e)) x := by rfl

@[simp, grind =]
theorem deffuantStep_none (G : SimpleGraph V) (ε μ : ℝ) (x : V → E) :
    deffuantStep G ε μ x Option.none = x := by rfl

@[simp]
theorem deffuantStep_some_of_mem_edgeSet {G : SimpleGraph V} (ε μ : ℝ) (x : V → E) {e : Sym2 V}
    (he : e ∈ G.edgeSet) :
    deffuantStep G ε μ x (Option.some e) = mixedDeffuantStep ε μ x (Option.some e) := by
  classical
  rw [deffuantStep_def]; simp [he]

@[simp]
theorem deffuantStep_some_of_notMem_edgeSet {G : SimpleGraph V} (ε μ : ℝ) (x : V → E) {e : Sym2 V}
    (he : e ∉ G.edgeSet) :
    deffuantStep G ε μ x (Option.some e) = x := by
  classical
  rw [deffuantStep_def]; simp [he]

/-- Left-endpoint update of `deffuantStep` along an active profile edge `(i, j)`. -/
theorem deffuantStep_some_left_of_adj {G : SimpleGraph V} {ε : ℝ} (μ : ℝ) {x : V → E} {i j : V}
    (hadj : (profileGraph G ε x).Adj i j) :
    deffuantStep G ε μ x (Option.some s(i, j)) i = x i + μ • (x j - x i) := by
  rw [profileGraph_adj] at hadj
  rw [deffuantStep_some_of_mem_edgeSet ε μ x (G.mem_edgeSet.mpr hadj.1)]
  exact mixedDeffuantStep_some_left_of_le μ (G.ne_of_adj hadj.1) hadj.2

/-- Right-endpoint update of `deffuantStep` along an active profile edge `(i, j)`. -/
theorem deffuantStep_some_right_of_adj {G : SimpleGraph V} {ε : ℝ} (μ : ℝ) {x : V → E} {i j : V}
    (hadj : (profileGraph G ε x).Adj i j) :
    deffuantStep G ε μ x (Option.some s(i, j)) j = x j + μ • (x i - x j) := by
  rw [profileGraph_adj] at hadj
  rw [deffuantStep_some_of_mem_edgeSet ε μ x (G.mem_edgeSet.mpr hadj.1)]
  exact mixedDeffuantStep_some_right_of_le μ (G.ne_of_adj hadj.1) hadj.2

/-- When `μ` is constant in time and `sel` is drawn from `G.edgeSet` (or `none`), the mixed step
reduces to `deffuantStep G ε μ`. -/
theorem mixedDeffuantStep_const_eq_deffuantStep (G : SimpleGraph V) (ε μ : ℝ) (t : ℕ)
    (x : V → E) {sel : Option (Sym2 V)} (hsel : ∀ e, sel = Option.some e → e ∈ G.edgeSet) :
    mixedDeffuantStep ε ((fun _ : ℕ ↦ μ) t) x sel = deffuantStep G ε μ x sel := by
  cases sel with
  | none => simp
  | some e => exact (deffuantStep_some_of_mem_edgeSet ε μ x (hsel e rfl)).symm

/-- For `μ ∈ [0, 1]`, every updated opinion remains inside `convexHull ℝ (Set.range x)`. -/
theorem mixedDeffuantStep_apply_mem_convexHull (ε : ℝ) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (x : V → E) (sel : Option (Sym2 V)) (k : V) :
    mixedDeffuantStep ε μ x sel k ∈ convexHull ℝ (Set.range x) := by
  classical
  have hmem (u : V) : x u ∈ convexHull ℝ (Set.range x) :=
    subset_convexHull ℝ (Set.range x) (Set.mem_range_self u)
  have hconv {u v : V} : x u + μ • (x v - x u) ∈ convexHull ℝ (Set.range x) := by
    have heq : x u + μ • (x v - x u) = (1 - μ) • x u + μ • x v := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [heq]
    exact (convex_convexHull ℝ (Set.range x)) (hmem u) (hmem v)
      (sub_nonneg.mpr hμ.2) hμ.1 (sub_add_cancel 1 μ)
  cases sel with
  | none => exact hmem k
  | some e =>
    induction e using Sym2.ind with
    | _ i j =>
      rw [mixedDeffuantStep_def]
      split_ifs <;> first | exact hconv | exact hmem k

/-- For `μ ∈ [0, 1]`, the convex hull of opinions is nonincreasing under `mixedDeffuantStep`. -/
theorem convexHull_range_mixedDeffuantStep_subset (ε : ℝ) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (x : V → E) (sel : Option (Sym2 V)) :
    convexHull ℝ (Set.range (mixedDeffuantStep ε μ x sel)) ⊆ convexHull ℝ (Set.range x) := by
  refine convexHull_min ?_ (convex_convexHull ℝ (Set.range x))
  rintro _ ⟨k, rfl⟩; exact mixedDeffuantStep_apply_mem_convexHull ε hμ x sel k

/-- Specialization of `convexHull_range_mixedDeffuantStep_subset` to `μ ∈ [0, 1 / 2]`. -/
theorem convexHull_range_mixedDeffuantStep_subset_of_mem_Icc_half (ε : ℝ) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) (1 / 2)) (x : V → E) (sel : Option (Sym2 V)) :
    convexHull ℝ (Set.range (mixedDeffuantStep ε μ x sel)) ⊆ convexHull ℝ (Set.range x) :=
  convexHull_range_mixedDeffuantStep_subset ε
    ⟨hμ.1, hμ.2.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩ x sel

/-- For `μ ∈ [0, 1]`, `mixedDeffuantStep` preserves `δ`-triviality for every `δ : ℝ`. -/
theorem IsDeltaTrivial.mixedDeffuantStep {δ : ℝ} (ε : ℝ) {μ : ℝ} {x : V → E}
    (h : IsDeltaTrivial δ x) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (sel : Option (Sym2 V)) :
    IsDeltaTrivial δ (Papers.arxiv_2112_02956.mixedDeffuantStep ε μ x sel) := by
  rw [isDeltaTrivial_iff] at h ⊢
  intro u v
  have hball_right (j : V) : convexHull ℝ (Set.range x) ⊆ Metric.closedBall (x j) δ := by
    refine convexHull_min ?_ (convex_closedBall (x j) δ)
    rintro _ ⟨i, rfl⟩; rw [Metric.mem_closedBall, dist_eq_norm]; exact h i j
  have hu := mixedDeffuantStep_apply_mem_convexHull ε hμ x sel u
  have hv := mixedDeffuantStep_apply_mem_convexHull ε hμ x sel v
  have hball_left :
      convexHull ℝ (Set.range x) ⊆
        Metric.closedBall (Papers.arxiv_2112_02956.mixedDeffuantStep ε μ x sel u) δ := by
    refine convexHull_min ?_
      (convex_closedBall (Papers.arxiv_2112_02956.mixedDeffuantStep ε μ x sel u) δ)
    rintro _ ⟨j, rfl⟩; rw [Metric.mem_closedBall, dist_comm]; exact hball_right j hu
  have hmem := hball_left hv
  rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hmem

/-- For `μ ∈ [0, 1]`, `maxOpinionDiam` is nonincreasing under `mixedDeffuantStep`. -/
theorem maxOpinionDiam_mixedDeffuantStep_le [Fintype V] (ε : ℝ) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (x : V → E) (sel : Option (Sym2 V)) :
    maxOpinionDiam (mixedDeffuantStep ε μ x sel) ≤ maxOpinionDiam x := by
  rw [maxOpinionDiam_le_iff (maxOpinionDiam_nonneg x)]
  exact IsDeltaTrivial.mixedDeffuantStep ε
    ((maxOpinionDiam_le_iff (maxOpinionDiam_nonneg x)).mp le_rfl) hμ sel

end DeterministicStep

/-! ### 3. Selected-edge norm inequalities, unselected-edge counterexample, and Lyapunov drop -/

section LyapunovAndInequalities

variable {V E : Type*}

section LyapunovDef

variable [SeminormedAddCommGroup E]

/-- Lyapunov functional `Z_c(x) = ∑ i : V, ‖x i - c‖` anchored at `c : E`. -/
noncomputable def lyapunovZ [Fintype V] (c : E) (x : V → E) : ℝ :=
  ∑ i : V, ‖x i - c‖

/-- Explicit definition of `lyapunovZ`. -/
theorem lyapunovZ_def [Fintype V] (c : E) (x : V → E) :
    lyapunovZ c x = ∑ i : V, ‖x i - c‖ := by rfl

/-- `lyapunovZ c x` is always nonnegative. -/
theorem lyapunovZ_nonneg [Fintype V] (c : E) (x : V → E) : 0 ≤ lyapunovZ c x := by
  rw [lyapunovZ_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- `lyapunovZ c` is continuous on `V → E`. -/
@[fun_prop]
theorem continuous_lyapunovZ [Fintype V] (c : E) :
    Continuous (lyapunovZ c : (V → E) → ℝ) := by
  classical
  have heq : (lyapunovZ c : (V → E) → ℝ) = fun x ↦ ∑ i ∈ (Finset.univ : Finset V), ‖x i - c‖ := by
    ext x; exact lyapunovZ_def c x
  rw [heq]
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (((continuous_apply i).sub continuous_const).norm).add ih

end LyapunovDef

section NormDrop

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- When `s(i, j)` (`i ≠ j`) is selected, agents `i` and `j` experience equal displacement norms. -/
theorem norm_sub_mixedDeffuantStep_eq (ε μ : ℝ) (x : V → E) {i j : V} (hne : i ≠ j) :
    ‖x i - mixedDeffuantStep ε μ x (Option.some s(i, j)) i‖ =
      ‖x j - mixedDeffuantStep ε μ x (Option.some s(i, j)) j‖ := by
  by_cases hle : ‖x i - x j‖ ≤ ε
  · rw [mixedDeffuantStep_some_left_of_le μ hne hle, mixedDeffuantStep_some_right_of_le μ hne hle,
      sub_add_cancel_left, sub_add_cancel_left, norm_neg, norm_neg, norm_smul, norm_smul,
      norm_sub_rev]
  · push Not at hle; rw [mixedDeffuantStep_some_of_gt μ hle, sub_self, sub_self]

/-- When `s(i, j)` (`i ≠ j`) is selected with `‖x i - x j‖ ≤ ε` and `0 ≤ μ`,
`‖x i - x' i‖ = μ * ‖x i - x j‖`. -/
theorem norm_sub_mixedDeffuantStep_of_le {ε μ : ℝ} {x : V → E} {i j : V}
    (hne : i ≠ j) (hμ : 0 ≤ μ) (hle : ‖x i - x j‖ ≤ ε) :
    ‖x i - mixedDeffuantStep ε μ x (Option.some s(i, j)) i‖ = μ * ‖x i - x j‖ := by
  rw [mixedDeffuantStep_some_left_of_le μ hne hle, sub_add_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg hμ, norm_sub_rev]

/-- Pairwise norm contraction for the selected pair `s(i, j)` (`i ≠ j`) when `μ ∈ [0, 1 / 2]`. -/
theorem norm_mixedDeffuantStep_sub_add_le (ε : ℝ) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) (1 / 2))
    (x : V → E) {i j : V} (hne : i ≠ j) (c : E) :
    ‖mixedDeffuantStep ε μ x (Option.some s(i, j)) i - c‖ +
        ‖mixedDeffuantStep ε μ x (Option.some s(i, j)) j - c‖ ≤
      ‖x i - c‖ + ‖x j - c‖ := by
  by_cases hle : ‖x i - x j‖ ≤ ε
  · rw [mixedDeffuantStep_some_left_of_le μ hne hle, mixedDeffuantStep_some_right_of_le μ hne hle]
    have h1m : 0 ≤ 1 - μ := by linarith [hμ.2]
    have hi_eq : x i + μ • (x j - x i) - c = (1 - μ) • (x i - c) + μ • (x j - c) := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    have hj_eq : x j + μ • (x i - x j) - c = (1 - μ) • (x j - c) + μ • (x i - c) := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    have hi : ‖x i + μ • (x j - x i) - c‖ ≤ (1 - μ) * ‖x i - c‖ + μ * ‖x j - c‖ := by
      rw [hi_eq]; exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1m, Real.norm_of_nonneg hμ.1])
    have hj : ‖x j + μ • (x i - x j) - c‖ ≤ (1 - μ) * ‖x j - c‖ + μ * ‖x i - c‖ := by
      rw [hj_eq]; exact (norm_add_le _ _).trans (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1m, Real.norm_of_nonneg hμ.1])
    linarith
  · push Not at hle; rw [mixedDeffuantStep_some_of_gt μ hle]

/-- Quantitative pairwise norm drop for the selected pair `s(i, j)` (`i ≠ j`) when
`μ ∈ [0, 1 / 2]` relative to `midpoint ℝ (x i) (x j)` and any anchor `c : E`. -/
theorem norm_mixedDeffuantStep_sub_add_le_sub_two_mul (ε : ℝ) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) (1 / 2)) (x : V → E) {i j : V} (hne : i ≠ j) (c : E) :
    ‖mixedDeffuantStep ε μ x (Option.some s(i, j)) i - c‖ +
        ‖mixedDeffuantStep ε μ x (Option.some s(i, j)) j - c‖ ≤
      ‖x i - c‖ + ‖x j - c‖ -
        2 * ‖x i - mixedDeffuantStep ε μ x (Option.some s(i, j)) i‖ +
        2 * ‖midpoint ℝ (x i) (x j) - c‖ := by
  set x' := mixedDeffuantStep ε μ x (Option.some s(i, j))
  set m := midpoint ℝ (x i) (x j)
  by_cases hle : ‖x i - x j‖ ≤ ε
  · have hhalf : 0 ≤ (1 / 2 : ℝ) - μ := sub_nonneg.mpr hμ.2
    have hdisp : ‖x i - x' i‖ = μ * ‖x i - x j‖ :=
      norm_sub_mixedDeffuantStep_of_le hne hμ.1 hle
    have hxi_m : x' i - m = ((1 / 2 : ℝ) - μ) • (x i - x j) := by
      have hsub : x' i - m = (x i - m) + μ • (x j - x i) := by
        dsimp [x']; rw [mixedDeffuantStep_some_left_of_le μ hne hle]; abel
      rw [hsub, left_sub_midpoint, invOf_eq_inv, ← one_div]
      simp only [sub_smul, smul_sub]; abel
    have hxj_m : x' j - m = ((1 / 2 : ℝ) - μ) • (x j - x i) := by
      have hsub : x' j - m = (x j - m) + μ • (x i - x j) := by
        dsimp [x']; rw [mixedDeffuantStep_some_right_of_le μ hne hle]; abel
      rw [hsub, right_sub_midpoint, invOf_eq_inv, ← one_div]
      simp only [sub_smul, smul_sub]; abel
    have hni : ‖x' i - m‖ = ((1 / 2 : ℝ) - μ) * ‖x i - x j‖ := by
      rw [hxi_m, norm_smul, Real.norm_of_nonneg hhalf]
    have hnj : ‖x' j - m‖ = ((1 / 2 : ℝ) - μ) * ‖x i - x j‖ := by
      rw [hxj_m, norm_smul, Real.norm_of_nonneg hhalf, norm_sub_rev]
    have hti : ‖x' i - c‖ ≤ ‖x' i - m‖ + ‖m - c‖ := by
      calc ‖x' i - c‖ = ‖(x' i - m) + (m - c)‖ := by abel_nf
        _ ≤ ‖x' i - m‖ + ‖m - c‖ := norm_add_le _ _
    have htj : ‖x' j - c‖ ≤ ‖x' j - m‖ + ‖m - c‖ := by
      calc ‖x' j - c‖ = ‖(x' j - m) + (m - c)‖ := by abel_nf
        _ ≤ ‖x' j - m‖ + ‖m - c‖ := norm_add_le _ _
    have htri : ‖x i - x j‖ ≤ ‖x i - c‖ + ‖x j - c‖ := by
      calc ‖x i - x j‖ = ‖(x i - c) + (c - x j)‖ := by abel_nf
        _ ≤ ‖x i - c‖ + ‖c - x j‖ := norm_add_le _ _
        _ = ‖x i - c‖ + ‖x j - c‖ := by rw [norm_sub_rev c (x j)]
    linarith
  · push Not at hle
    dsimp [x']
    rw [mixedDeffuantStep_some_of_gt μ hle, sub_self, norm_zero]
    linarith [norm_nonneg (m - c)]

/-- Counterexample on `V = Fin 3` and `E = EuclideanSpace ℝ (Fin 1)` with connected social graph
`G = ⊤`, `ε = 2 > 0`, `μ = 1 / 2 ∈ [0, 1 / 2]`, and opinions in `[0, 1]` showing that when social
edge `s(0, 2)` is selected, the unselected social edge `s(0, 1)` strictly violates both pairwise
norm inequalities at `c = 0`. -/
theorem exists_unselected_social_edge_violates_lemma_inq :
    ∃ (G : SimpleGraph (Fin 3)) (ε μ : ℝ) (x₀ : Fin 3 → EuclideanSpace ℝ (Fin 1))
      (c : EuclideanSpace ℝ (Fin 1)) (i j k : Fin 3),
      G.Connected ∧ 0 < ε ∧ μ ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      s(i, k) ∈ G.edgeSet ∧ s(i, j) ∈ G.edgeSet ∧ s(i, j) ≠ s(i, k) ∧
      let x₁ := mixedDeffuantStep ε μ x₀ (Option.some s(i, k))
      ‖x₀ i - c‖ + ‖x₀ j - c‖ < ‖x₁ i - c‖ + ‖x₁ j - c‖ ∧
      ‖x₀ i - c‖ + ‖x₀ j - c‖ - 2 * ‖x₀ i - x₁ i‖ + 2 * ‖midpoint ℝ (x₀ i) (x₀ j) - c‖ <
        ‖x₁ i - c‖ + ‖x₁ j - c‖ := by
  let e1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let x₀ : Fin 3 → EuclideanSpace ℝ (Fin 1) := fun v ↦ if v = 2 then e1 else 0
  refine ⟨⊤, 2, 1 / 2, x₀, 0, 0, 1, 2, SimpleGraph.connected_top, by norm_num,
    ⟨by norm_num, le_rfl⟩, by simp, by simp, ?_, ?_⟩
  · intro h
    have hmem : (1 : Fin 3) ∈ (s((0 : Fin 3), 2) : Sym2 (Fin 3)) :=
      h ▸ Sym2.mem_mk_right 0 1
    simp at hmem
  · dsimp only
    have h0 : x₀ 0 = 0 := by simp [x₀]
    have h1 : x₀ 1 = 0 := by simp [x₀]
    have h2 : x₀ 2 = e1 := by simp [x₀]
    have he1_norm : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
    have hdist02 : ‖x₀ 0 - x₀ 2‖ ≤ 2 := by
      rw [h0, h2, zero_sub, norm_neg, he1_norm]; norm_num
    set x₁ := mixedDeffuantStep 2 (1 / 2) x₀ (Option.some s(0, 2))
    have hx₁0 : x₁ 0 = (1 / 2 : ℝ) • e1 := by
      have hstep := mixedDeffuantStep_some_left_of_le (1 / 2) (by decide : (0 : Fin 3) ≠ 2) hdist02
      simpa [x₁, h0, h2] using hstep
    have hx₁1 : x₁ 1 = 0 := by simp [x₁, h1]
    have hx₁0_norm : ‖x₁ 0‖ = 1 / 2 := by
      rw [hx₁0, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), he1_norm, mul_one]
    rw [h0, h1, hx₁1, midpoint_self]
    simp only [sub_zero, norm_zero, add_zero, zero_sub, norm_neg, hx₁0_norm]
    constructor <;> norm_num

private lemma lyapunovZ_sub_some [Fintype V] (c : E) (ε μ : ℝ) (x : V → E) {i j : V}
    (hne : i ≠ j) :
    lyapunovZ c x - lyapunovZ c (mixedDeffuantStep ε μ x (Option.some s(i, j))) =
      (‖x i - c‖ + ‖x j - c‖) -
        (‖mixedDeffuantStep ε μ x (Option.some s(i, j)) i - c‖ +
          ‖mixedDeffuantStep ε μ x (Option.some s(i, j)) j - c‖) := by
  classical
  have hsum (y : V → E) :
      lyapunovZ c y = ‖y i - c‖ + ‖y j - c‖ +
        ∑ k ∈ (Finset.univ.erase i).erase j, ‖y k - c‖ := by
    rw [lyapunovZ_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩), add_assoc]
  have hrest :
      ∑ k ∈ (Finset.univ.erase i).erase j,
          ‖mixedDeffuantStep ε μ x (Option.some s(i, j)) k - c‖ =
        ∑ k ∈ (Finset.univ.erase i).erase j, ‖x k - c‖ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [mixedDeffuantStep_some_other ε μ x hki hkj]
  rw [hsum x, hsum (mixedDeffuantStep ε μ x (Option.some s(i, j))), hrest]; ring

/-- Global monotonicity of `lyapunovZ c` for `μ ∈ [0, 1 / 2]`. -/
theorem lyapunovZ_mixedDeffuantStep_le [Fintype V] (ε : ℝ) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) (1 / 2)) (c : E) (x : V → E) (sel : Option (Sym2 V)) :
    lyapunovZ c (mixedDeffuantStep ε μ x sel) ≤ lyapunovZ c x := by
  cases sel with
  | none => simp
  | some e =>
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hne : i = j
      · subst hne; rw [mixedDeffuantStep_some_diag]
      · linarith [lyapunovZ_sub_some c ε μ x hne, norm_mixedDeffuantStep_sub_add_le ε hμ x hne c]

/-- Quantitative global drop of `lyapunovZ c` when `s(i, j)` (`i ≠ j`) is selected with
`μ ∈ [0, 1 / 2]`. -/
theorem two_mul_sub_le_lyapunovZ_sub [Fintype V] (ε : ℝ) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (0 : ℝ) (1 / 2)) (c : E) (x : V → E) {i j : V} (hne : i ≠ j) :
    2 * (‖x i - mixedDeffuantStep ε μ x (Option.some s(i, j)) i‖ -
        ‖midpoint ℝ (x i) (x j) - c‖) ≤
      lyapunovZ c x - lyapunovZ c (mixedDeffuantStep ε μ x (Option.some s(i, j))) := by
  linarith [lyapunovZ_sub_some c ε μ x hne,
    norm_mixedDeffuantStep_sub_add_le_sub_two_mul ε hμ x hne c]

/-- Strict closed-ball Lyapunov decrement: when `s(i, j)` (`i ≠ j`) is selected with
`μ ∈ [0, 1 / 2]`, `0 < μ_min ≤ μ`, `δ < ‖x i - x j‖ ≤ ε`, and
`c ∈ Metric.closedBall (midpoint ℝ (x i) (x j)) (μ_min * δ / 2)`, `lyapunovZ c` drops by strictly
more than `μ_min * δ`. -/
theorem mul_lt_lyapunovZ_sub_of_mem_closedBall [Fintype V] {ε μ μ_min δ : ℝ} {c : E} {x : V → E}
    {i j : V} (hne : i ≠ j) (hμ : μ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hμ_pos : 0 < μ_min)
    (hμ_min : μ_min ≤ μ) (hδ_lt : δ < ‖x i - x j‖) (hle : ‖x i - x j‖ ≤ ε)
    (hc : c ∈ Metric.closedBall (midpoint ℝ (x i) (x j)) (μ_min * δ / 2)) :
    μ_min * δ < lyapunovZ c x - lyapunovZ c (mixedDeffuantStep ε μ x (Option.some s(i, j))) := by
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hc
  have hrad_nonneg : 0 ≤ μ_min * δ / 2 := (norm_nonneg _).trans hc
  have hδ_nonneg : 0 ≤ δ := by nlinarith
  have hμ_gt : 0 < μ := hμ_pos.trans_le hμ_min
  have hdisp := norm_sub_mixedDeffuantStep_of_le hne hμ.1 hle
  have hprod_lt : μ_min * δ < μ * ‖x i - x j‖ :=
    (mul_le_mul_of_nonneg_right hμ_min hδ_nonneg).trans_lt (mul_lt_mul_of_pos_left hδ_lt hμ_gt)
  linarith [two_mul_sub_le_lyapunovZ_sub ε hμ c x hne]

/-- Non-strict closed-ball Lyapunov decrement `μ_min * δ ≤ lyapunovZ c x - lyapunovZ c x'`. -/
theorem mul_le_lyapunovZ_sub_of_mem_closedBall [Fintype V] {ε μ μ_min δ : ℝ} {c : E} {x : V → E}
    {i j : V} (hne : i ≠ j) (hμ : μ ∈ Set.Icc (0 : ℝ) (1 / 2)) (hμ_pos : 0 < μ_min)
    (hμ_min : μ_min ≤ μ) (hδ_lt : δ < ‖x i - x j‖) (hle : ‖x i - x j‖ ≤ ε)
    (hc : c ∈ Metric.closedBall (midpoint ℝ (x i) (x j)) (μ_min * δ / 2)) :
    μ_min * δ ≤ lyapunovZ c x - lyapunovZ c (mixedDeffuantStep ε μ x (Option.some s(i, j))) :=
  (mul_lt_lyapunovZ_sub_of_mem_closedBall hne hμ hμ_pos hμ_min hδ_lt hle hc).le

end NormDrop

end LyapunovAndInequalities

/-! ### 4. Stochastic mixed Deffuant process, filtration, supermartingale, and product space -/

/-- Single-step social-edge selection outcome on vertex set `V`, wrapping `Option (Sym2 V)` and
equipped with the discrete measurable space `⊤`. -/
@[ext]
structure SocialSelection (V : Type*) where
  /-- Underlying optional unordered pair of vertices. -/
  edge : Option (Sym2 V)

namespace SocialSelection

variable {V : Type*}

/-- Empty-edge selection outcome (`Option.none`). -/
def none : SocialSelection V := ⟨Option.none⟩
/-- Selection of unordered vertex pair `e : Sym2 V` (`Option.some e`). -/
def some (e : Sym2 V) : SocialSelection V := ⟨Option.some e⟩

@[simp, grind =] theorem edge_none : (none : SocialSelection V).edge = Option.none := by rfl
@[simp, grind =] theorem edge_some (e : Sym2 V) : (some e).edge = Option.some e := by rfl
@[simp] theorem some_inj {e₁ e₂ : Sym2 V} : some e₁ = some e₂ ↔ e₁ = e₂ := by
  simp [SocialSelection.ext_iff]
@[simp] theorem some_ne_none (e : Sym2 V) : some e ≠ none := by simp [SocialSelection.ext_iff]
@[simp] theorem none_ne_some (e : Sym2 V) : none ≠ some e := by simp [SocialSelection.ext_iff]

/-- Canonical equivalence between `SocialSelection V` and `Option (Sym2 V)`. -/
def equivOptionSym2 (V : Type*) : SocialSelection V ≃ Option (Sym2 V) where
  toFun s := s.edge
  invFun o := ⟨o⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivOptionSym2_apply (s : SocialSelection V) : equivOptionSym2 V s = s.edge := by rfl
@[simp, grind =]
theorem equivOptionSym2_symm_apply (o : Option (Sym2 V)) :
    (equivOptionSym2 V).symm o = ⟨o⟩ := by rfl

/-- Discrete `⊤` measurable space on `SocialSelection V`. -/
instance instMeasurableSpace (V : Type*) : MeasurableSpace (SocialSelection V) := ⊤
/-- Every subset of `SocialSelection V` is measurable. -/
instance instDiscreteMeasurableSpace (V : Type*) :
    DiscreteMeasurableSpace (SocialSelection V) := ⟨fun _ ↦ trivial⟩
/-- `SocialSelection V` is finite whenever `V` is finite. -/
instance instFinite (V : Type*) [Finite V] : Finite (SocialSelection V) :=
  Finite.of_equiv (Option (Sym2 V)) (equivOptionSym2 V).symm
/-- Noncomputable `Fintype` instance on `SocialSelection V` from `[Fintype V]`. -/
noncomputable instance instFintype (V : Type*) [Fintype V] : Fintype (SocialSelection V) := by
  classical
  exact Fintype.ofEquiv (Option (Sym2 V)) (equivOptionSym2 V).symm

end SocialSelection

section StepMeasure

/-- Uniform single-step social edge distribution on `G : SimpleGraph V`: chooses uniformly from
`SocialSelection.some '' G.edgeSet` when nonempty, else `Measure.dirac SocialSelection.none`. -/
noncomputable def socialEdgeStepMeasure {V : Type*} (G : SimpleGraph V) :
    Measure (SocialSelection V) :=
  @ite _ G.edgeSet.Nonempty (Classical.propDecidable _)
    (uniformOn (SocialSelection.some '' G.edgeSet))
    (Measure.dirac SocialSelection.none)

/-- Explicit definition of `socialEdgeStepMeasure`. -/
theorem socialEdgeStepMeasure_def {V : Type*} (G : SimpleGraph V) :
    socialEdgeStepMeasure G =
      @ite _ G.edgeSet.Nonempty (Classical.propDecidable _)
        (uniformOn (SocialSelection.some '' G.edgeSet))
        (Measure.dirac SocialSelection.none) := by rfl

/-- When `G.edgeSet.Nonempty`, `socialEdgeStepMeasure G` is uniform on
`SocialSelection.some '' G.edgeSet`. -/
theorem socialEdgeStepMeasure_of_edgeSet_nonempty {V : Type*} {G : SimpleGraph V}
    (h : G.edgeSet.Nonempty) :
    socialEdgeStepMeasure G = uniformOn (SocialSelection.some '' G.edgeSet) := by
  classical
  rw [socialEdgeStepMeasure_def]; simp [h]

/-- When `G.edgeSet = ∅`, `socialEdgeStepMeasure G` is `Measure.dirac SocialSelection.none`. -/
theorem socialEdgeStepMeasure_of_edgeSet_eq_empty {V : Type*} {G : SimpleGraph V}
    (h : G.edgeSet = ∅) :
    socialEdgeStepMeasure G = Measure.dirac SocialSelection.none := by
  classical
  rw [socialEdgeStepMeasure_def]; simp [h]

/-- `socialEdgeStepMeasure G` is a probability measure whenever `V` is finite. -/
instance instIsProbabilityMeasureSocialEdgeStepMeasure {V : Type*} [Finite V]
    (G : SimpleGraph V) : IsProbabilityMeasure (socialEdgeStepMeasure G) := by
  by_cases h : G.edgeSet.Nonempty
  · rw [socialEdgeStepMeasure_of_edgeSet_nonempty h]
    exact isProbabilityMeasure_uniformOn (Set.toFinite _) (h.image _)
  · rw [Set.not_nonempty_iff_eq_empty] at h
    rw [socialEdgeStepMeasure_of_edgeSet_eq_empty h]; infer_instance

/-- When `G.edgeSet = ∅`, `socialEdgeStepMeasure G` assigns mass `1` to `{SocialSelection.none}`. -/
theorem socialEdgeStepMeasure_singleton_none_of_edgeSet_eq_empty {V : Type*} {G : SimpleGraph V}
    (h : G.edgeSet = ∅) :
    socialEdgeStepMeasure G {SocialSelection.none} = 1 := by
  rw [socialEdgeStepMeasure_of_edgeSet_eq_empty h,
    Measure.dirac_apply' _ MeasurableSet.of_discrete,
    Set.indicator_of_mem (Set.mem_singleton _) _]
  rfl

/-- Real-valued mass `(socialEdgeStepMeasure G).real {SocialSelection.none} = 1` when
`G.edgeSet = ∅`. -/
theorem socialEdgeStepMeasure_real_singleton_none_of_edgeSet_eq_empty {V : Type*}
    {G : SimpleGraph V} (h : G.edgeSet = ∅) :
    (socialEdgeStepMeasure G).real {SocialSelection.none} = 1 := by
  rw [Measure.real, socialEdgeStepMeasure_singleton_none_of_edgeSet_eq_empty h, ENNReal.toReal_one]

/-- Exact singleton mass `(G.edgeSet.ncard : ℝ≥0∞)⁻¹` of selecting `s(i, j)` when `G.Adj i j`. -/
theorem socialEdgeStepMeasure_singleton_some_of_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    {i j : V} (hadj : G.Adj i j) :
    socialEdgeStepMeasure G {SocialSelection.some s(i, j)} = (G.edgeSet.ncard : ℝ≥0∞)⁻¹ := by
  classical
  cases nonempty_fintype V
  have hmem : s(i, j) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
  rw [socialEdgeStepMeasure_of_edgeSet_nonempty ⟨s(i, j), hmem⟩]
  let S : Finset (SocialSelection V) := G.edgeFinset.image SocialSelection.some
  have hS : (S : Set (SocialSelection V)) = SocialSelection.some '' G.edgeSet := by simp [S]
  have hinj : Function.Injective (SocialSelection.some : Sym2 V → SocialSelection V) :=
    fun _ _ h ↦ SocialSelection.some_inj.mp h
  have hcardS : S.card = G.edgeSet.ncard := by
    rw [Finset.card_image_of_injective _ hinj, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
  have hinter : S ∩ ({SocialSelection.some s(i, j)} : Finset (SocialSelection V)) =
      {SocialSelection.some s(i, j)} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_singleton, and_iff_right_iff_imp]
    rintro rfl; exact Finset.mem_image_of_mem _ (SimpleGraph.mem_edgeFinset.mpr hmem)
  rw [← hS, ← Finset.coe_singleton, uniformOn_apply_finset, hinter, Finset.card_singleton,
    Nat.cast_one, hcardS, one_div]

/-- Exact real-valued singleton probability `(G.edgeSet.ncard : ℝ)⁻¹` of selecting `s(i, j)` when
`G.Adj i j`. -/
theorem socialEdgeStepMeasure_real_singleton_some_of_adj {V : Type*} [Finite V]
    {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) :
    (socialEdgeStepMeasure G).real {SocialSelection.some s(i, j)} = (G.edgeSet.ncard : ℝ)⁻¹ := by
  rw [Measure.real, socialEdgeStepMeasure_singleton_some_of_adj hadj, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Lower bound `((Fintype.card V).choose 2 : ℝ≥0∞)⁻¹ ≤ socialEdgeStepMeasure G {some s(i, j)}`
for every social edge `G.Adj i j`. -/
theorem inv_choose_two_le_socialEdgeStepMeasure_of_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) :
    ((Fintype.card V).choose 2 : ℝ≥0∞)⁻¹ ≤
      socialEdgeStepMeasure G {SocialSelection.some s(i, j)} := by
  classical
  rw [socialEdgeStepMeasure_singleton_some_of_adj hadj, ENNReal.inv_le_inv, Nat.cast_le,
    ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  exact SimpleGraph.card_edgeFinset_le_card_choose_two

/-- Real-valued lower bound
`((Fintype.card V).choose 2 : ℝ)⁻¹ ≤ (socialEdgeStepMeasure G).real {some s(i, j)}` for `G.Adj i j`.
-/
theorem inv_choose_two_le_socialEdgeStepMeasure_real_of_adj {V : Type*} [Fintype V]
    {G : SimpleGraph V} {i j : V} (hadj : G.Adj i j) :
    ((Fintype.card V).choose 2 : ℝ)⁻¹ ≤
      (socialEdgeStepMeasure G).real {SocialSelection.some s(i, j)} := by
  classical
  rw [socialEdgeStepMeasure_real_singleton_some_of_adj hadj]
  have hmem : s(i, j) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
  have hpos : 0 < (G.edgeSet.ncard : ℝ) :=
    Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite G.edgeSet)).mpr ⟨s(i, j), hmem⟩)
  have hle : (G.edgeSet.ncard : ℝ) ≤ ((Fintype.card V).choose 2 : ℝ) := by
    exact_mod_cast (by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
      exact SimpleGraph.card_edgeFinset_le_card_choose_two)
  exact inv_anti₀ hpos hle

/-- Under `socialEdgeStepMeasure G`, every selected edge almost surely belongs to `G.edgeSet`. -/
theorem ae_edge_mem_edgeSet_socialEdgeStepMeasure {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∀ᵐ s ∂socialEdgeStepMeasure G, ∀ e, s.edge = Option.some e → e ∈ G.edgeSet := by
  rw [ae_iff]
  by_cases h : G.edgeSet.Nonempty
  · rw [socialEdgeStepMeasure_of_edgeSet_nonempty h,
      uniformOn_eq_zero_iff (Set.toFinite (SocialSelection.some '' G.edgeSet))]
    ext s
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
      iff_false]
    rintro ⟨⟨e, he, rfl⟩, hnot⟩
    exact hnot fun e' he' ↦ by cases he'; exact he
  · rw [Set.not_nonempty_iff_eq_empty] at h
    rw [socialEdgeStepMeasure_of_edgeSet_eq_empty h,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp

end StepMeasure

section TrajectoryAndProcess

section PathwiseTrajectory

variable {Ω V E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete-time mixed Deffuant trajectory driven by initial configuration `x₀ : Ω → V → E`,
convergence rates `μ : ℕ → ℝ`, threshold `ε : ℝ`, and selections `sel : ℕ → Ω → SocialSelection V`.
-/
noncomputable def mixedDeffuantTrajectory
    (ε : ℝ) (μ : ℕ → ℝ) (x₀ : Ω → V → E) (sel : ℕ → Ω → SocialSelection V) : ℕ → Ω → V → E
  | 0 => x₀
  | t + 1 => fun ω ↦
      mixedDeffuantStep ε (μ t) (mixedDeffuantTrajectory ε μ x₀ sel t ω) (sel t ω).edge

@[simp, grind =]
theorem mixedDeffuantTrajectory_zero (ε : ℝ) (μ : ℕ → ℝ) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) : mixedDeffuantTrajectory ε μ x₀ sel 0 = x₀ := by rfl

@[simp, grind =]
theorem mixedDeffuantTrajectory_succ (ε : ℝ) (μ : ℕ → ℝ) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) (t : ℕ) (ω : Ω) :
    mixedDeffuantTrajectory ε μ x₀ sel (t + 1) ω =
      mixedDeffuantStep ε (μ t) (mixedDeffuantTrajectory ε μ x₀ sel t ω) (sel t ω).edge := by rfl

/-- Pathwise monotonicity of `lyapunovZ c` along `mixedDeffuantTrajectory` when `μ t ∈ [0, 1 / 2]`.
-/
theorem antitone_lyapunovZ_mixedDeffuantTrajectory [Fintype V] (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (c : E) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) (ω : Ω) :
    Antitone (fun t ↦ lyapunovZ c (mixedDeffuantTrajectory ε μ x₀ sel t ω)) :=
  antitone_nat_of_succ_le fun t ↦ lyapunovZ_mixedDeffuantStep_le ε (hμ t) c _ _

/-- Pathwise monotonicity of `maxOpinionDiam` along `mixedDeffuantTrajectory` when `μ t ∈ [0, 1]`.
-/
theorem antitone_maxOpinionDiam_mixedDeffuantTrajectory [Fintype V] (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) 1) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) (ω : Ω) :
    Antitone (fun t ↦ maxOpinionDiam (mixedDeffuantTrajectory ε μ x₀ sel t ω)) :=
  antitone_nat_of_succ_le fun t ↦ maxOpinionDiam_mixedDeffuantStep_le ε (hμ t) _ _

/-- Pathwise convex-hull inclusion along `mixedDeffuantTrajectory` when `μ t ∈ [0, 1]`. -/
theorem convexHull_range_mixedDeffuantTrajectory_subset (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) 1) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) (t : ℕ) (ω : Ω) :
    convexHull ℝ (Set.range (mixedDeffuantTrajectory ε μ x₀ sel t ω)) ⊆
      convexHull ℝ (Set.range (x₀ ω)) := by
  induction t with
  | zero => exact Set.Subset.rfl
  | succ k ih => exact (convexHull_range_mixedDeffuantStep_subset ε (hμ k) _ _).trans ih

/-- Every agent's opinion at time `t` lies in `convexHull ℝ (Set.range (x₀ ω))` when
`∀ t, μ t ∈ [0, 1]`. -/
theorem mixedDeffuantTrajectory_apply_mem_convexHull (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) 1) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) (t : ℕ) (ω : Ω) (i : V) :
    mixedDeffuantTrajectory ε μ x₀ sel t ω i ∈ convexHull ℝ (Set.range (x₀ ω)) :=
  convexHull_range_mixedDeffuantTrajectory_subset ε hμ x₀ sel t ω
    (subset_convexHull ℝ _ (Set.mem_range_self i))

/-- Pathwise preservation of `δ`-triviality from time `s` to `t ≥ s` when `∀ k, μ k ∈ [0, 1]`. -/
theorem isDeltaTrivial_mixedDeffuantTrajectory_of_le {δ : ℝ} (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ k, μ k ∈ Set.Icc (0 : ℝ) 1) {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} {s t : ℕ} {ω : Ω} (hst : s ≤ t)
    (hs : IsDeltaTrivial δ (mixedDeffuantTrajectory ε μ x₀ sel s ω)) :
    IsDeltaTrivial δ (mixedDeffuantTrajectory ε μ x₀ sel t ω) := by
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ k _ ih => exact IsDeltaTrivial.mixedDeffuantStep ε ih (hμ k) _

/-- Pathwise preservation of initial `δ`-triviality for all `t : ℕ`. -/
theorem isDeltaTrivial_mixedDeffuantTrajectory {δ : ℝ} (ε : ℝ) {μ : ℕ → ℝ}
    (hμ : ∀ k, μ k ∈ Set.Icc (0 : ℝ) 1) {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} {ω : Ω} (hx₀ : IsDeltaTrivial δ (x₀ ω)) (t : ℕ) :
    IsDeltaTrivial δ (mixedDeffuantTrajectory ε μ x₀ sel t ω) :=
  isDeltaTrivial_mixedDeffuantTrajectory_of_le ε hμ (Nat.zero_le t) hx₀

end PathwiseTrajectory

/-- Coordinate fiber indexed by `Unit ⊕ ℕ` for a mixed Deffuant process: `V → E` at `Sum.inl ()`
and `SocialSelection V` at `Sum.inr t`. -/
abbrev MixedDeffuantCoord (V E : Type u) : Unit ⊕ ℕ → Type u
  | Sum.inl _ => V → E
  | Sum.inr _ => SocialSelection V

/-- Coordinatewise measurable space on `MixedDeffuantCoord V E idx`. -/
instance instMeasurableSpaceMixedDeffuantCoord (V E : Type u) [MeasurableSpace E] :
    ∀ idx : Unit ⊕ ℕ, MeasurableSpace (MixedDeffuantCoord V E idx)
  | Sum.inl _ => inferInstance
  | Sum.inr _ => inferInstance

/-- Dependent joint family `(x₀, sel 0, sel 1, ...)` indexed by `Unit ⊕ ℕ`. -/
def mixedDeffuantInput {Ω : Type v} {V E : Type u} (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) : ∀ idx : Unit ⊕ ℕ, Ω → MixedDeffuantCoord V E idx
  | Sum.inl _ => x₀
  | Sum.inr t => sel t

@[simp, grind =]
theorem mixedDeffuantInput_inl {Ω : Type v} {V E : Type u} (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) (u : Unit) :
    mixedDeffuantInput x₀ sel (Sum.inl u) = x₀ := by rfl

@[simp, grind =]
theorem mixedDeffuantInput_inr {Ω : Type v} {V E : Type u} (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) (t : ℕ) :
    mixedDeffuantInput x₀ sel (Sum.inr t) = sel t := by rfl

/-- Probabilistic specification of a mixed Deffuant process on `(Ω, P)` with social graph sequence
`G : ℕ → SimpleGraph V`: `x₀` and `sel t` are measurable, `(x₀, sel 0, sel 1, ...)` are mutually
independent under `P`, and each `sel t` has marginal law `socialEdgeStepMeasure (G t)`. -/
def IsMixedDeffuantProcess {Ω : Type v} {V E : Type u} [MeasurableSpace Ω] [MeasurableSpace E]
    (G : ℕ → SimpleGraph V) (P : Measure Ω) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) : Prop :=
  Measurable x₀ ∧ (∀ t, Measurable (sel t)) ∧
    iIndepFun (mixedDeffuantInput x₀ sel) P ∧
    ∀ t, HasLaw (sel t) (socialEdgeStepMeasure (G t)) P

/-- Explicit definition of `IsMixedDeffuantProcess`. -/
theorem isMixedDeffuantProcess_def {Ω : Type v} {V E : Type u}
    [MeasurableSpace Ω] [MeasurableSpace E]
    (G : ℕ → SimpleGraph V) (P : Measure Ω) (x₀ : Ω → V → E)
    (sel : ℕ → Ω → SocialSelection V) :
    IsMixedDeffuantProcess G P x₀ sel =
      (Measurable x₀ ∧ (∀ t, Measurable (sel t)) ∧
        iIndepFun (mixedDeffuantInput x₀ sel) P ∧
        ∀ t, HasLaw (sel t) (socialEdgeStepMeasure (G t)) P) := by rfl

/-- Equivalence characterization of `IsMixedDeffuantProcess`. -/
theorem isMixedDeffuantProcess_iff {Ω : Type v} {V E : Type u}
    [MeasurableSpace Ω] [MeasurableSpace E]
    {G : ℕ → SimpleGraph V} {P : Measure Ω} {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} :
    IsMixedDeffuantProcess G P x₀ sel ↔
      Measurable x₀ ∧ (∀ t, Measurable (sel t)) ∧
        iIndepFun (mixedDeffuantInput x₀ sel) P ∧
        ∀ t, HasLaw (sel t) (socialEdgeStepMeasure (G t)) P := by rfl

private lemma measurable_pi_of {α ι : Type*} {β : ι → Type*} {mα : MeasurableSpace α}
    [∀ i, MeasurableSpace (β i)] {f : α → ∀ i, β i}
    (hf : ∀ i, Measurable[mα] (fun a ↦ f a i)) : Measurable[mα] f :=
  (@measurable_pi_iff α ι β mα _ f).mpr hf

namespace IsMixedDeffuantProcess

variable {Ω : Type v} {V E : Type u} [MeasurableSpace Ω] [MeasurableSpace E]
  {G : ℕ → SimpleGraph V} {P : Measure Ω} {x₀ : Ω → V → E}
  {sel : ℕ → Ω → SocialSelection V}

/-- Measurability of the initial opinion configuration `x₀`. -/
theorem measurable_x₀ (h : IsMixedDeffuantProcess G P x₀ sel) : Measurable x₀ :=
  (isMixedDeffuantProcess_iff.mp h).1

/-- Measurability of the edge selection `sel t` at every time `t`. -/
theorem measurable_sel (h : IsMixedDeffuantProcess G P x₀ sel) (t : ℕ) :
    Measurable (sel t) := (isMixedDeffuantProcess_iff.mp h).2.1 t

/-- Joint mutual independence of `x₀` and all step selections `sel 0, sel 1, ...`. -/
theorem iIndepFun_input (h : IsMixedDeffuantProcess G P x₀ sel) :
    iIndepFun (mixedDeffuantInput x₀ sel) P := (isMixedDeffuantProcess_iff.mp h).2.2.1

/-- Mutual independence of the sequence of edge selections `sel`. -/
theorem iIndepFun_sel (h : IsMixedDeffuantProcess G P x₀ sel) :
    iIndepFun sel P := by
  simpa using iIndepFun.precomp (g := Sum.inr) Sum.inr_injective h.iIndepFun_input

/-- Independence of `x₀` and a single step selection `sel t`. -/
theorem indepFun_x₀_sel_at (h : IsMixedDeffuantProcess G P x₀ sel) (t : ℕ) :
    IndepFun x₀ (sel t) P :=
  h.iIndepFun_input.indepFun (i := Sum.inl ()) (j := Sum.inr t) Sum.inl_ne_inr

/-- Independence of `x₀` and the full selection trajectory `fun ω t ↦ sel t ω`. -/
theorem indepFun_x₀_sel (h : IsMixedDeffuantProcess G P x₀ sel) :
    IndepFun x₀ (fun ω t ↦ sel t ω) P := by
  let Z := mixedDeffuantInput x₀ sel
  have hZ_meas : ∀ idx, Measurable (Z idx) :=
    Sum.rec (fun _ ↦ h.measurable_x₀) h.measurable_sel
  have hdisj : Disjoint ({Sum.inl ()} : Set (Unit ⊕ ℕ)) (Set.range Sum.inr) := by simp
  have hind := indep_iSup_of_disjoint (fun idx ↦ (hZ_meas idx).comap_le)
    h.iIndepFun_input.iIndep hdisj
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le hind
    (le_iSup₂_of_le (Sum.inl ()) (Set.mem_singleton _) le_rfl) ?_
  refine Measurable.comap_le (measurable_pi_of fun t ↦ ?_)
  exact Measurable.of_comap_le (le_iSup₂_of_le (Sum.inr t) (Set.mem_range_self t) le_rfl)

/-- Marginal law `HasLaw (sel t) (socialEdgeStepMeasure (G t)) P` at time `t`. -/
theorem hasLaw_sel (h : IsMixedDeffuantProcess G P x₀ sel) (t : ℕ) :
    HasLaw (sel t) (socialEdgeStepMeasure (G t)) P := (isMixedDeffuantProcess_iff.mp h).2.2.2 t

/-- When `V` is finite, any measure `P` carrying an `IsMixedDeffuantProcess` is a probability
measure. -/
theorem isProbabilityMeasure [Finite V] (h : IsMixedDeffuantProcess G P x₀ sel) :
    IsProbabilityMeasure P := by
  refine ⟨?_⟩
  have hmap := congrArg (fun μ : Measure (SocialSelection V) ↦ μ Set.univ) (h.hasLaw_sel 0).map_eq
  have h1 : socialEdgeStepMeasure (G 0) Set.univ = 1 := measure_univ
  rw [Measure.map_apply (h.measurable_sel 0) MeasurableSet.univ, Set.preimage_univ, h1] at hmap
  exact hmap

/-- Almost surely at time `t`, any edge selected by `sel t` belongs to `(G t).edgeSet`. -/
theorem ae_edge_mem_edgeSet [Finite V] (h : IsMixedDeffuantProcess G P x₀ sel) (t : ℕ) :
    ∀ᵐ ω ∂P, ∀ e, (sel t ω).edge = Option.some e → e ∈ (G t).edgeSet := by
  have hae := ae_edge_mem_edgeSet_socialEdgeStepMeasure (G t)
  rw [← (h.hasLaw_sel t).map_eq] at hae
  exact ae_of_ae_map (h.measurable_sel t).aemeasurable hae

end IsMixedDeffuantProcess

/-! ### Filtration, adaptedness, independence, and supermartingale property -/

section FiltrationDefs

variable {Ω : Type v} {V E : Type u} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Natural discrete-time filtration generated by `x₀` and the prefix `(sel 0, ..., sel (n-1))`
up to time `n`. -/
def mixedDeffuantFiltration {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t)) :
    Filtration ℕ ‹MeasurableSpace Ω› where
  seq n := MeasurableSpace.comap (fun ω ↦ (x₀ ω, fun k : Fin n ↦ sel k ω)) inferInstance
  mono' m n hmn := by
    let proj : Ω → (V → E) × (Fin n → SocialSelection V) :=
      fun ω ↦ (x₀ ω, fun j : Fin n ↦ sel j ω)
    have hcomap : Measurable[MeasurableSpace.comap proj inferInstance] proj :=
      Measurable.of_comap_le le_rfl
    exact Measurable.comap_le <|
      (measurable_fst.comp hcomap).prodMk
        (measurable_pi_of fun k : Fin m ↦
          ((measurable_pi_apply (Fin.castLE hmn k)).comp measurable_snd).comp hcomap)
  le' n := (hx₀.prodMk (measurable_pi_of fun k : Fin n ↦ hsel k)).comap_le

@[simp]
theorem mixedDeffuantFiltration_apply {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t)) (n : ℕ) :
    mixedDeffuantFiltration hx₀ hsel n =
      MeasurableSpace.comap (fun ω ↦ (x₀ ω, fun k : Fin n ↦ sel k ω)) inferInstance := by
  simp [mixedDeffuantFiltration]

/-- `x₀` is measurable with respect to `mixedDeffuantFiltration hx₀ hsel n` for every `n`. -/
theorem measurable_x₀_mixedDeffuantFiltration {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t)) (n : ℕ) :
    Measurable[mixedDeffuantFiltration hx₀ hsel n] x₀ := by
  let proj : Ω → (V → E) × (Fin n → SocialSelection V) :=
    fun ω ↦ (x₀ ω, fun j : Fin n ↦ sel j ω)
  have hcomap : Measurable[MeasurableSpace.comap proj inferInstance] proj :=
    Measurable.of_comap_le le_rfl
  rw [mixedDeffuantFiltration_apply]; exact measurable_fst.comp hcomap

/-- For `k < n`, `sel k` is measurable with respect to `mixedDeffuantFiltration hx₀ hsel n`. -/
theorem measurable_sel_mixedDeffuantFiltration {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t)) {k n : ℕ} (hkn : k < n) :
    Measurable[mixedDeffuantFiltration hx₀ hsel n] (sel k) := by
  let proj : Ω → (V → E) × (Fin n → SocialSelection V) :=
    fun ω ↦ (x₀ ω, fun j : Fin n ↦ sel j ω)
  let idx : Fin n := ⟨k, hkn⟩
  have hcomap : Measurable[MeasurableSpace.comap proj inferInstance] proj :=
    Measurable.of_comap_le le_rfl
  rw [mixedDeffuantFiltration_apply]
  exact ((measurable_pi_apply idx).comp measurable_snd).comp hcomap

/-- Under `IsMixedDeffuantProcess G P x₀ sel`, the past filtration at time `t` and
`MeasurableSpace.comap (sel t) inferInstance` are independent. -/
theorem indep_mixedDeffuantFiltration_sel {G : ℕ → SimpleGraph V} {P : Measure Ω}
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hproc : IsMixedDeffuantProcess G P x₀ sel) (t : ℕ) :
    Indep (mixedDeffuantFiltration hproc.measurable_x₀ hproc.measurable_sel t)
      (MeasurableSpace.comap (sel t) inferInstance) P := by
  let Z := mixedDeffuantInput x₀ sel
  have hZ_meas : ∀ idx, Measurable (Z idx) :=
    Sum.rec (fun _ ↦ hproc.measurable_x₀) hproc.measurable_sel
  let S : Set (Unit ⊕ ℕ) := {Sum.inl ()} ∪ Set.range (fun k : Fin t ↦ Sum.inr (k : ℕ))
  let T : Set (Unit ⊕ ℕ) := {Sum.inr t}
  have hST : Disjoint S T := by
    rw [Set.disjoint_singleton_right]
    rintro (h | ⟨k, hk⟩)
    · simp at h
    · exact absurd (Sum.inr.inj hk) (ne_of_lt k.isLt)
  have hind := indep_iSup_of_disjoint (fun idx ↦ (hZ_meas idx).comap_le)
    hproc.iIndepFun_input.iIndep hST
  refine indep_of_indep_of_le hind ?_ ?_
  · rw [mixedDeffuantFiltration_apply]
    refine Measurable.comap_le (Measurable.prodMk ?_ (measurable_pi_of fun k : Fin t ↦ ?_))
    · exact Measurable.of_comap_le (le_iSup₂_of_le (Sum.inl ()) (Set.mem_union_left _ rfl) le_rfl)
    · exact Measurable.of_comap_le
        (le_iSup₂_of_le (Sum.inr (k : ℕ)) (Set.mem_union_right _ ⟨k, rfl⟩) le_rfl)
  · exact le_iSup₂_of_le (Sum.inr t) (Set.mem_singleton _) le_rfl

end FiltrationDefs

section AdaptedAndSupermartingale

variable {Ω : Type v} {V E : Type u} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

private lemma measurable_mixedDeffuantStep_fixed (ε μ : ℝ) (sel : Option (Sym2 V)) :
    Measurable (fun x : V → E ↦ mixedDeffuantStep ε μ x sel) := by
  classical
  cases sel with
  | none => exact measurable_id
  | some e =>
    induction e using Sym2.ind with
    | _ i j =>
      by_cases hne : i = j
      · subst hne; simp only [mixedDeffuantStep_some_diag]; exact measurable_id
      · rw [measurable_pi_iff]; intro k
        have hset : MeasurableSet {x : V → E | ‖x i - x j‖ ≤ ε} :=
          (measurable_norm.comp ((measurable_pi_apply i).sub (measurable_pi_apply j)))
            measurableSet_Iic
        have hupd : Measurable (fun x : V → E ↦
            if k = i then x i + μ • (x j - x i)
            else if k = j then x j + μ • (x i - x j) else x k) := by
          split_ifs
          · exact (measurable_pi_apply i).add
              (((measurable_pi_apply j).sub (measurable_pi_apply i)).const_smul μ)
          · exact (measurable_pi_apply j).add
              (((measurable_pi_apply i).sub (measurable_pi_apply j)).const_smul μ)
          · exact measurable_pi_apply k
        have heq : (fun x : V → E ↦ mixedDeffuantStep ε μ x (Option.some s(i, j)) k) =
            fun x ↦ if x ∈ {y : V → E | ‖y i - y j‖ ≤ ε} then
              (if k = i then x i + μ • (x j - x i)
               else if k = j then x j + μ • (x i - x j) else x k) else x k := by
          ext x
          by_cases hle : ‖x i - x j‖ ≤ ε
          · by_cases hki : k = i
            · subst hki; simp [hne, hle]
            · by_cases hkj : k = j
              · subst hkj; simp [hne, hle, hki]
              · simp [hle, hki, hkj]
          · simp [hle, lt_of_not_ge hle]
        rw [heq]; exact Measurable.ite hset hupd (measurable_pi_apply k)

private lemma measurable_uncurry_socialSelection [Finite V] {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {F : α → SocialSelection V → β}
    (hF : ∀ s : SocialSelection V, Measurable (fun a ↦ F a s)) :
    Measurable (fun p : α × SocialSelection V ↦ F p.1 p.2) := by
  intro U hU
  have hpre : (fun p : α × SocialSelection V ↦ F p.1 p.2) ⁻¹' U =
      ⋃ s : SocialSelection V, ((fun a ↦ F a s) ⁻¹' U) ×ˢ ({s} : Set (SocialSelection V)) := by
    ext ⟨a, s⟩; simp
  rw [hpre]; exact MeasurableSet.iUnion fun s ↦ (hF s hU).prod MeasurableSet.of_discrete

/-- `mixedDeffuantTrajectory ε μ x₀ sel t` is measurable with respect to
`mixedDeffuantFiltration hx₀ hsel t` at every time `t : ℕ`. -/
theorem measurable_mixedDeffuantTrajectory [Finite V] (ε : ℝ) (μ : ℕ → ℝ)
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t)) (t : ℕ) :
    Measurable[mixedDeffuantFiltration hx₀ hsel t] (mixedDeffuantTrajectory ε μ x₀ sel t) := by
  induction t with
  | zero => exact measurable_x₀_mixedDeffuantFiltration hx₀ hsel 0
  | succ k ih =>
    have hXk := ih.mono ((mixedDeffuantFiltration hx₀ hsel).mono (Nat.le_succ k)) le_rfl
    have hselk := measurable_sel_mixedDeffuantFiltration hx₀ hsel (Nat.lt_succ_self k)
    have hstep : Measurable
        (fun p : (V → E) × SocialSelection V ↦ mixedDeffuantStep ε (μ k) p.1 p.2.edge) :=
      measurable_uncurry_socialSelection fun s ↦ measurable_mixedDeffuantStep_fixed ε (μ k) s.edge
    exact hstep.comp (hXk.prodMk hselk)

/-- `mixedDeffuantTrajectory ε μ x₀ sel` is strongly adapted to `mixedDeffuantFiltration hx₀ hsel`.
-/
theorem stronglyAdapted_mixedDeffuantTrajectory [Finite V] (ε : ℝ) (μ : ℕ → ℝ)
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t)) :
    StronglyAdapted (mixedDeffuantFiltration hx₀ hsel) (mixedDeffuantTrajectory ε μ x₀ sel) :=
  fun t ↦ (measurable_mixedDeffuantTrajectory ε μ hx₀ hsel t).stronglyMeasurable

/-- The Lyapunov process `fun t ω ↦ lyapunovZ c (mixedDeffuantTrajectory ε μ x₀ sel t ω)` is
strongly adapted to `mixedDeffuantFiltration hx₀ hsel`. -/
theorem stronglyAdapted_lyapunovZ_mixedDeffuantTrajectory [Fintype V] (ε : ℝ) (μ : ℕ → ℝ) (c : E)
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t)) :
    StronglyAdapted (mixedDeffuantFiltration hx₀ hsel)
      (fun t ω ↦ lyapunovZ c (mixedDeffuantTrajectory ε μ x₀ sel t ω)) := by
  classical
  intro t
  have hXt := measurable_mixedDeffuantTrajectory ε μ hx₀ hsel t
  have hsubc : Measurable (fun v : E ↦ ‖v - c‖) := (continuous_sub_right c).norm.measurable
  simp_rw [lyapunovZ_def]
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simpa using stronglyMeasurable_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact ((hsubc.comp ((measurable_pi_apply i).comp hXt)).stronglyMeasurable).add ih

/-- Integrability of `lyapunovZ c` along `mixedDeffuantTrajectory` at every time `t : ℕ` whenever
each initial coordinate norm `ω ↦ ‖x₀ ω i‖` is integrable on a finite-measure space. -/
theorem integrable_lyapunovZ_mixedDeffuantTrajectory [Fintype V] {P : Measure Ω} [IsFiniteMeasure P]
    (ε : ℝ) {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (c : E)
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t))
    (hint : ∀ i : V, Integrable (fun ω ↦ ‖x₀ ω i‖) P) (t : ℕ) :
    Integrable (fun ω ↦ lyapunovZ c (mixedDeffuantTrajectory ε μ x₀ sel t ω)) P := by
  classical
  have hadp := stronglyAdapted_lyapunovZ_mixedDeffuantTrajectory ε μ c hx₀ hsel
  have hsubc : Measurable (fun v : E ↦ ‖v - c‖) := (continuous_sub_right c).norm.measurable
  have hint_term (i : V) : Integrable (fun ω ↦ ‖x₀ ω i - c‖) P := by
    have hmeas_i : AEStronglyMeasurable (fun ω ↦ ‖x₀ ω i - c‖) P :=
      (hsubc.comp ((measurable_pi_apply i).comp hx₀)).stronglyMeasurable.aestronglyMeasurable
    exact ((hint i).add (integrable_const ‖c‖)).mono' hmeas_i
      (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_sub_le (x₀ ω i) c)
  have hint0 : Integrable (fun ω ↦ lyapunovZ c (x₀ ω)) P := by
    simp_rw [lyapunovZ_def]
    induction (Finset.univ : Finset V) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (hint_term i).add ih
  have hmeas_t : AEStronglyMeasurable
      (fun ω ↦ lyapunovZ c (mixedDeffuantTrajectory ε μ x₀ sel t ω)) P :=
    ((hadp t).mono ((mixedDeffuantFiltration hx₀ hsel).le t)).aestronglyMeasurable
  exact hint0.mono' hmeas_t (ae_of_all P fun ω ↦ by
    rw [Real.norm_of_nonneg (lyapunovZ_nonneg c _)]
    exact antitone_lyapunovZ_mixedDeffuantTrajectory ε hμ c x₀ sel ω (Nat.zero_le t))

/-- The Lyapunov process `t ↦ lyapunovZ c (mixedDeffuantTrajectory ε μ x₀ sel t ω)` is a
supermartingale with respect to `mixedDeffuantFiltration hx₀ hsel` whenever
`∀ t, μ t ∈ [0, 1 / 2]` and all initial opinion norms `ω ↦ ‖x₀ ω i‖` are integrable. -/
theorem supermartingale_lyapunovZ [Fintype V] {P : Measure Ω} [IsFiniteMeasure P]
    (ε : ℝ) {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (c : E)
    {x₀ : Ω → V → E} {sel : ℕ → Ω → SocialSelection V}
    (hx₀ : Measurable x₀) (hsel : ∀ t, Measurable (sel t))
    (hint : ∀ i : V, Integrable (fun ω ↦ ‖x₀ ω i‖) P) :
    Supermartingale
      (fun t ω ↦ lyapunovZ c (mixedDeffuantTrajectory ε μ x₀ sel t ω))
      (mixedDeffuantFiltration hx₀ hsel) P := by
  let ℱ := mixedDeffuantFiltration hx₀ hsel
  have hadp := stronglyAdapted_lyapunovZ_mixedDeffuantTrajectory ε μ c hx₀ hsel
  have hintZ := integrable_lyapunovZ_mixedDeffuantTrajectory ε hμ c hx₀ hsel hint
  refine supermartingale_nat hadp hintZ fun t ↦ ?_
  have hstep :
      (fun ω ↦ lyapunovZ c (mixedDeffuantTrajectory ε μ x₀ sel (t + 1) ω)) ≤ᵐ[P]
        fun ω ↦ lyapunovZ c (mixedDeffuantTrajectory ε μ x₀ sel t ω) :=
    ae_of_all P fun ω ↦ lyapunovZ_mixedDeffuantStep_le ε (hμ t) c _ _
  have hmono := condExp_mono (m := ℱ t) (hintZ (t + 1)) (hintZ t) hstep
  have hself := condExp_of_stronglyMeasurable (ℱ.le t) (hadp t) (hintZ t)
  rwa [hself] at hmono

/-- Specialization of `supermartingale_lyapunovZ` to any `IsMixedDeffuantProcess`. -/
theorem IsMixedDeffuantProcess.supermartingale_lyapunovZ [Fintype V]
    {G : ℕ → SimpleGraph V} {P : Measure Ω} {x₀ : Ω → V → E}
    {sel : ℕ → Ω → SocialSelection V} (hproc : IsMixedDeffuantProcess G P x₀ sel)
    (ε : ℝ) {μ : ℕ → ℝ} (hμ : ∀ t, μ t ∈ Set.Icc (0 : ℝ) (1 / 2)) (c : E)
    (hint : ∀ i : V, Integrable (fun ω ↦ ‖x₀ ω i‖) P) :
    Supermartingale
      (fun t ω ↦ lyapunovZ c (mixedDeffuantTrajectory ε μ x₀ sel t ω))
      (mixedDeffuantFiltration hproc.measurable_x₀ hproc.measurable_sel) P := by
  let hP : IsProbabilityMeasure P := hproc.isProbabilityMeasure
  exact Papers.arxiv_2112_02956.supermartingale_lyapunovZ ε hμ c
    hproc.measurable_x₀ hproc.measurable_sel hint

end AdaptedAndSupermartingale

end TrajectoryAndProcess

/-! ### Canonical Kolmogorov product probability space -/

section CanonicalProductSpace

/-- Sample space for the canonical Kolmogorov realization of a mixed Deffuant process on vertex set
`V` and opinion space `E`, indexed by `Unit ⊕ ℕ`. -/
abbrev MixedDeffuantSample (V E : Type u) : Type u :=
  ∀ idx : Unit ⊕ ℕ, MixedDeffuantCoord V E idx

/-- Canonical initial opinion random variable on `MixedDeffuantSample V E`. -/
def canonicalInitOpinion {V E : Type u} (ω : MixedDeffuantSample V E) : V → E := ω (Sum.inl ())

/-- Explicit definition of `canonicalInitOpinion`. -/
theorem canonicalInitOpinion_def {V E : Type u} (ω : MixedDeffuantSample V E) :
    canonicalInitOpinion ω = ω (Sum.inl ()) := by rfl

/-- Canonical step-`t` social edge selection random variable on `MixedDeffuantSample V E`. -/
def canonicalEdgeSel {V E : Type u} (t : ℕ) (ω : MixedDeffuantSample V E) : SocialSelection V :=
  ω (Sum.inr t)

/-- Explicit definition of `canonicalEdgeSel`. -/
theorem canonicalEdgeSel_def {V E : Type u} (t : ℕ) (ω : MixedDeffuantSample V E) :
    canonicalEdgeSel t ω = ω (Sum.inr t) := by rfl

section MeasurableProduct

variable {V E : Type u} [MeasurableSpace E]

/-- Coordinatewise marginal laws on `MixedDeffuantCoord V E`: `Measure.infinitePi ν` at
`Sum.inl ()` and `socialEdgeStepMeasure (G t)` at `Sum.inr t`. -/
noncomputable def mixedDeffuantCoordMeasure (G : ℕ → SimpleGraph V) (ν : V → Measure E) :
    ∀ idx : Unit ⊕ ℕ, Measure (MixedDeffuantCoord V E idx)
  | Sum.inl _ => Measure.infinitePi ν
  | Sum.inr t => socialEdgeStepMeasure (G t)

/-- Canonical product probability measure on `MixedDeffuantSample V E` with independent initial
agent laws `ν : V → Measure E` and uniform step edge laws `socialEdgeStepMeasure (G t)`. -/
noncomputable def mixedDeffuantMeasure (G : ℕ → SimpleGraph V) (ν : V → Measure E) :
    Measure (MixedDeffuantSample V E) :=
  Measure.infinitePi (mixedDeffuantCoordMeasure G ν)

/-- Explicit definition of `mixedDeffuantMeasure`. -/
theorem mixedDeffuantMeasure_def (G : ℕ → SimpleGraph V) (ν : V → Measure E) :
    mixedDeffuantMeasure G ν = Measure.infinitePi (mixedDeffuantCoordMeasure G ν) := by rfl

/-- `canonicalInitOpinion` is measurable on `MixedDeffuantSample V E`. -/
@[fun_prop]
theorem measurable_canonicalInitOpinion :
    Measurable (canonicalInitOpinion (V := V) (E := E)) := measurable_pi_apply (Sum.inl ())

/-- `canonicalEdgeSel t` is measurable on `MixedDeffuantSample V E` for every `t : ℕ`. -/
@[fun_prop]
theorem measurable_canonicalEdgeSel (t : ℕ) :
    Measurable (canonicalEdgeSel (V := V) (E := E) t) := measurable_pi_apply (Sum.inr t)

section FiniteProduct

variable [Finite V] (G : ℕ → SimpleGraph V) (ν : V → Measure E) [∀ i, IsProbabilityMeasure (ν i)]

/-- Each factor of `mixedDeffuantCoordMeasure G ν` is a probability measure. -/
instance instIsProbabilityMeasureMixedDeffuantCoordMeasure :
    ∀ idx : Unit ⊕ ℕ, IsProbabilityMeasure (mixedDeffuantCoordMeasure G ν idx)
  | Sum.inl _ => by unfold mixedDeffuantCoordMeasure; infer_instance
  | Sum.inr _ => by unfold mixedDeffuantCoordMeasure; infer_instance

/-- When `V` is finite and every `ν i` is a probability measure, `mixedDeffuantMeasure G ν` is a
probability measure. -/
instance instIsProbabilityMeasureMixedDeffuantMeasure :
    IsProbabilityMeasure (mixedDeffuantMeasure G ν) := by
  rw [mixedDeffuantMeasure_def]; infer_instance

/-- `(MixedDeffuantSample V E, mixedDeffuantMeasure G ν)` satisfies `IsMixedDeffuantProcess`. -/
theorem isMixedDeffuantProcess_mixedDeffuantMeasure :
    IsMixedDeffuantProcess G (mixedDeffuantMeasure G ν)
      canonicalInitOpinion canonicalEdgeSel := by
  refine ⟨measurable_canonicalInitOpinion, measurable_canonicalEdgeSel, ?_, fun t ↦ ?_⟩
  · have hEq : mixedDeffuantInput (canonicalInitOpinion (V := V) (E := E))
        (canonicalEdgeSel (V := V) (E := E)) = fun idx (ω : MixedDeffuantSample V E) ↦ ω idx := by
      ext idx ω; cases idx with | inl u => cases u; rfl | inr t => rfl
    rw [hEq, mixedDeffuantMeasure_def]
    exact iIndepFun_infinitePi (P := mixedDeffuantCoordMeasure G ν) (fun _ ↦ measurable_id)
  · rw [mixedDeffuantMeasure_def]
    exact (measurePreserving_eval_infinitePi (mixedDeffuantCoordMeasure G ν) (Sum.inr t)).hasLaw

/-- Under `mixedDeffuantMeasure G ν`, `canonicalInitOpinion` has law `Measure.infinitePi ν`. -/
theorem hasLaw_canonicalInitOpinion :
    HasLaw canonicalInitOpinion (Measure.infinitePi ν) (mixedDeffuantMeasure G ν) := by
  rw [mixedDeffuantMeasure_def]
  exact (measurePreserving_eval_infinitePi (mixedDeffuantCoordMeasure G ν) (Sum.inl ())).hasLaw

/-- Each agent's initial opinion `ω ↦ canonicalInitOpinion ω i` has marginal law `ν i` under
`mixedDeffuantMeasure G ν`. -/
theorem hasLaw_canonicalInitOpinion_apply (i : V) :
    HasLaw (fun ω ↦ canonicalInitOpinion ω i) (ν i) (mixedDeffuantMeasure G ν) :=
  ((measurePreserving_eval_infinitePi ν i).hasLaw).comp (hasLaw_canonicalInitOpinion G ν)

/-- The initial agent opinions `i ↦ (ω ↦ canonicalInitOpinion ω i)` are mutually independent under
`mixedDeffuantMeasure G ν`. -/
theorem iIndepFun_canonicalInitOpinion :
    iIndepFun (fun i (ω : MixedDeffuantSample V E) ↦ canonicalInitOpinion ω i)
      (mixedDeffuantMeasure G ν) := by
  have hm : Measurable (fun (ω : MixedDeffuantSample V E) (i : V) ↦ canonicalInitOpinion ω i) :=
    measurable_canonicalInitOpinion
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ hm.aemeasurable]
  have hinit : (mixedDeffuantMeasure G ν).map
      (fun (ω : MixedDeffuantSample V E) (i : V) ↦ canonicalInitOpinion ω i) =
      Measure.infinitePi ν := (hasLaw_canonicalInitOpinion G ν).map_eq
  rw [hinit]; congr 1; ext i : 1
  exact (hasLaw_canonicalInitOpinion_apply G ν i).map_eq.symm

end FiniteProduct

end MeasurableProduct

end CanonicalProductSpace

end Papers.arxiv_2112_02956
