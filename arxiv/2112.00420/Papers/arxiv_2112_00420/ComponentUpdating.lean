module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijian He, Shifeng Huo, and Tianhui Yang,
   "An adaptive mixture-population Monte Carlo method for likelihood-free inference",
   arXiv:2112.00420 (v1), https://arxiv.org/abs/2112.00420v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00420.MixtureEM

/-!
# Adaptive Component Updating, Stopping Rules, and Mixture Perturbation Bounds

Formalization of Section 3.2 (`\label{sec:adding}`, lines 458–555) and the objective-stability
analysis (line 634) of Zhijian He, Shifeng Huo, and Tianhui Yang, *An adaptive mixture-population
Monte Carlo method for likelihood-free inference* (`arXiv:2112.00420v1`), covering:

1. **Stopping rules and smoothed objective**: fixed-window stopping (`t > t_w`), moving-average
   smoothed objective $\tilde L_t$, adaptive-window stopping ($|\tilde L_t - \tilde L_{t-1}| <
   \varepsilon_0$), global stopping (`TMax ≤ T ∨ DMax ≤ D ∨ ΔL < εTot`), constant and bounded
   preservation, and convergence / eventual triggering whenever $L_t \to L^*$.
2. **Initializing a $(D + 1)$-component mixture**: weight scaling `((1 - αAdd) * α, αAdd)` and
   component extension, simplex and strict-positivity preservation, exact mixture and Gaussian
   mixture density decompositions, boundedness of the initial cross-entropy drop
   (`≥ log (1 - αAdd)`) and corresponding KL increase (`≤ -log (1 - αAdd)`), and the concavity
   lower bound `(1 - αAdd) * L(α, q) + αAdd * ∫ π log qAdd ≤ L(α', q')`.
3. **Pruning small-weight components**: weight renormalization after dropping index $r$,
   single-component non-collapse (`D = 1` with `αMin ≤ 1`), argmin denominator bounds
   (`α r ≤ (D + 2)⁻¹ ≤ 1 / 2` and `1 / 2 ≤ 1 - α r`), simplex and positivity preservation, and
   the quantitative $L^1$ perturbation bound `∫ |q_pruned - q| ≤ 2 * α r` (`< 2 * αMin` when
   `α r < αMin`), specialized to multivariate Gaussian mixtures.

## Main declarations

- **Stopping rules & smoothed objective**: `Papers.arxiv_2112_00420.fixedWindowStop`,
  `Papers.arxiv_2112_00420.fixedWindowStop_iff`, `Papers.arxiv_2112_00420.smoothedObjective`,
  `smoothedObjective_of_le`, `smoothedObjective_of_lt`,
  `Papers.arxiv_2112_00420.adaptiveWindowStop`, `Papers.arxiv_2112_00420.adaptiveWindowStop_iff`,
  `Papers.arxiv_2112_00420.globalAdaptiveStop`, `Papers.arxiv_2112_00420.globalAdaptiveStop_iff`,
  `smoothedObjective_const`, `smoothedObjective_bounds`,
  `Papers.arxiv_2112_00420.tendsto_smoothedObjective_of_tendsto`,
  `Papers.arxiv_2112_00420.eventually_adaptiveWindowStop_of_tendsto`.
- **Adding a mixture component**: `Papers.arxiv_2112_00420.addComponentWeights`,
  `addComponentWeights_castSucc`, `addComponentWeights_last`,
  `addMixtureComponent`, `addMixtureComponent_castSucc`,
  `addMixtureComponent_last`, `isProbDist_addComponentWeights`,
  `addComponentWeights_pos`, `mixtureDensity_addComponent_eq`,
  `Papers.arxiv_2112_00420.mixtureDensity_addComponent_eq_binaryMixtureDensity`,
  `Papers.arxiv_2112_00420.gaussianMixtureDensity_addComponent_eq`,
  `Papers.arxiv_2112_00420.gaussianMixtureDensity_addComponent_eq_binaryMixtureDensity`,
  `Papers.arxiv_2112_00420.mixtureCrossEntropy_addComponent_ge_sub_drop`,
  `Papers.arxiv_2112_00420.densityKLDiv_addComponent_le_add_drop`,
  `Papers.arxiv_2112_00420.mixtureCrossEntropy_addComponent_ge_convex_comb`.
- **Pruning a mixture component**: `Papers.arxiv_2112_00420.removeComponentWeights`,
  `removeComponentWeights_apply`, `removeMixtureComponent`,
  `Papers.arxiv_2112_00420.removeMixtureComponent_apply`,
  `Papers.arxiv_2112_00420.not_exists_lt_of_isProbDist_fin_one`,
  `Papers.arxiv_2112_00420.min_weight_le_inv_card`, `Papers.arxiv_2112_00420.min_weight_le_half`,
  `half_le_one_sub_min_weight`, `one_sub_min_weight_pos`,
  `Papers.arxiv_2112_00420.isProbDist_removeComponentWeights`,
  `Papers.arxiv_2112_00420.removeComponentWeights_pos`,
  `Papers.arxiv_2112_00420.mixtureDensity_eq_binaryMixtureDensity_removeComponent`,
  `Papers.arxiv_2112_00420.mixtureDensity_removeComponent_sub_eq`,
  `Papers.arxiv_2112_00420.l1_dist_removeComponent_le_two_mul`,
  `Papers.arxiv_2112_00420.l1_dist_removeComponent_lt_two_mul`,
  `Papers.arxiv_2112_00420.l1_dist_removeComponent_gaussian_le_two_mul`,
  `Papers.arxiv_2112_00420.l1_dist_removeComponent_gaussian_lt_two_mul`.

## Source correspondence

`MPMC-IL-arXiv.tex`, Section 3.2 (`\label{sec:adding}`,
lines 458–555) and Section 4 (line 634), `arXiv:2112.00420v1`:
- Stopping rules `\label{eq:fixedwindow}`, `\label{eq:adaptwindow}` (lines 466–477) and global
  stopping rule (line 517): `fixedWindowStop`, `smoothedObjective`, `adaptiveWindowStop`,
  `globalAdaptiveStop`, `smoothedObjective_const`, `smoothedObjective_bounds`,
  `tendsto_smoothedObjective_of_tendsto`, `eventually_adaptiveWindowStop_of_tendsto`.
- Component initialization `\label{eq:pmc:init}` (lines 487–498, 551, 634): `addComponentWeights`,
  `addMixtureComponent`, `isProbDist_addComponentWeights`, `addComponentWeights_pos`,
  `mixtureDensity_addComponent_eq`, `gaussianMixtureDensity_addComponent_eq`,
  `mixtureCrossEntropy_addComponent_ge_sub_drop`, `densityKLDiv_addComponent_le_add_drop`,
  `mixtureCrossEntropy_addComponent_ge_convex_comb`.
- Component pruning `\label{alg:2:remove cond}` (Algorithm 2 lines 4–7, lines 516, 539–542):
  `removeComponentWeights`, `removeMixtureComponent`, `not_exists_lt_of_isProbDist_fin_one`,
  `min_weight_le_inv_card`, `min_weight_le_half`, `half_le_one_sub_min_weight`,
  `one_sub_min_weight_pos`, `isProbDist_removeComponentWeights`, `removeComponentWeights_pos`,
  `l1_dist_removeComponent_le_two_mul`, `l1_dist_removeComponent_lt_two_mul`,
  `l1_dist_removeComponent_gaussian_le_two_mul`, `l1_dist_removeComponent_gaussian_lt_two_mul`.

-/

@[expose] public section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators Topology

namespace Papers.arxiv_2112_00420

/-! ### 1. Inner Stopping Rules, Smoothed Objective, and Global Stopping Rule -/

section StoppingRules

/-- Fixed-window inner stopping predicate: trigger component updating after `t > t_w` iterations. -/
def fixedWindowStop (t t_w : ℕ) : Prop :=
  t_w < t

lemma fixedWindowStop_def (t t_w : ℕ) : fixedWindowStop t t_w = (t_w < t) := rfl

/-- Characterization of `ProbabilityTheory.fixedWindowStop`. -/
@[simp, grind =]
lemma fixedWindowStop_iff (t t_w : ℕ) : fixedWindowStop t t_w ↔ t_w < t := Iff.rfl

/-- Moving-average smoothed objective $\tilde L_t = s^{-1} \sum_{l=0}^{s-1} L_{t-l}$ for
$t \ge s$, and $\tilde L_t = L_t$ for $t < s$. -/
noncomputable def smoothedObjective (s : ℕ) (L : ℕ → ℝ) (t : ℕ) : ℝ :=
  if s ≤ t then (s : ℝ)⁻¹ * ∑ l ∈ Finset.range s, L (t - l) else L t

lemma smoothedObjective_def (s : ℕ) (L : ℕ → ℝ) (t : ℕ) :
    smoothedObjective s L t =
      if s ≤ t then (s : ℝ)⁻¹ * ∑ l ∈ Finset.range s, L (t - l) else L t := rfl

/-- Unfolding of `ProbabilityTheory.smoothedObjective` when `s ≤ t`. -/
lemma smoothedObjective_of_le {s : ℕ} {L : ℕ → ℝ} {t : ℕ} (hst : s ≤ t) :
    smoothedObjective s L t = (s : ℝ)⁻¹ * ∑ l ∈ Finset.range s, L (t - l) := by
  rw [smoothedObjective_def, ite_eq_left_iff]
  intro h
  exact absurd hst h

/-- Unfolding of `ProbabilityTheory.smoothedObjective` when `t < s`. -/
lemma smoothedObjective_of_lt {s : ℕ} {L : ℕ → ℝ} {t : ℕ} (hts : t < s) :
    smoothedObjective s L t = L t := by
  rw [smoothedObjective_def, ite_eq_right_iff]
  intro h
  exact absurd h (not_le_of_gt hts)

/-- Adaptive-window inner stopping predicate: trigger component updating when consecutive smoothed
objective values differ by strictly less than `ε₀`. -/
def adaptiveWindowStop (s : ℕ) (ε₀ : ℝ) (L : ℕ → ℝ) (t : ℕ) : Prop :=
  |smoothedObjective s L t - smoothedObjective s L (t - 1)| < ε₀

lemma adaptiveWindowStop_def (s : ℕ) (ε₀ : ℝ) (L : ℕ → ℝ) (t : ℕ) :
    adaptiveWindowStop s ε₀ L t =
      (|smoothedObjective s L t - smoothedObjective s L (t - 1)| < ε₀) := rfl

/-- Characterization of `ProbabilityTheory.adaptiveWindowStop`. -/
@[simp, grind =]
lemma adaptiveWindowStop_iff (s : ℕ) (ε₀ : ℝ) (L : ℕ → ℝ) (t : ℕ) :
    adaptiveWindowStop s ε₀ L t ↔
      |smoothedObjective s L t - smoothedObjective s L (t - 1)| < ε₀ := Iff.rfl

/-- Global stopping predicate for the adaptive component-updating loop: stop when the total
iteration budget `TMax` is reached, the component count cap `DMax` is reached, or the objective
increment `ΔL` falls strictly below `εTot`. -/
def globalAdaptiveStop (T TMax D DMax : ℕ) (ΔL εTot : ℝ) : Prop :=
  TMax ≤ T ∨ DMax ≤ D ∨ ΔL < εTot

lemma globalAdaptiveStop_def (T TMax D DMax : ℕ) (ΔL εTot : ℝ) :
    globalAdaptiveStop T TMax D DMax ΔL εTot = (TMax ≤ T ∨ DMax ≤ D ∨ ΔL < εTot) := rfl

/-- Characterization of `ProbabilityTheory.globalAdaptiveStop`. -/
@[simp, grind =]
lemma globalAdaptiveStop_iff (T TMax D DMax : ℕ) (ΔL εTot : ℝ) :
    globalAdaptiveStop T TMax D DMax ΔL εTot ↔ TMax ≤ T ∨ DMax ≤ D ∨ ΔL < εTot := Iff.rfl

/-- For any positive window length `s`, `ProbabilityTheory.smoothedObjective` preserves constant
sequences. -/
theorem smoothedObjective_const {s : ℕ} (hs : 0 < s) (c : ℝ) (t : ℕ) :
    smoothedObjective s (fun _ ↦ c) t = c := by
  rcases le_or_gt s t with hst | hts
  · rw [smoothedObjective_of_le hst, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hs.ne')]
  · exact smoothedObjective_of_lt hts

/-- For any positive window length `s`, if `L k ∈ [a, b]` for all `k ≤ t`, then
`smoothedObjective s L t ∈ [a, b]`. -/
theorem smoothedObjective_bounds {s : ℕ} (hs : 0 < s) {L : ℕ → ℝ} {t : ℕ} {a b : ℝ}
    (hL : ∀ k ≤ t, a ≤ L k ∧ L k ≤ b) :
    a ≤ smoothedObjective s L t ∧ smoothedObjective s L t ≤ b := by
  rcases le_or_gt s t with hst | hts
  · rw [smoothedObjective_of_le hst]
    have hspos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hsum_lo : (s : ℝ) * a ≤ ∑ l ∈ Finset.range s, L (t - l) := by
      calc
        (s : ℝ) * a = ∑ _ ∈ Finset.range s, a := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ l ∈ Finset.range s, L (t - l) :=
          Finset.sum_le_sum fun l _ ↦ (hL (t - l) (Nat.sub_le t l)).1
    have hsum_hi : ∑ l ∈ Finset.range s, L (t - l) ≤ (s : ℝ) * b := by
      calc
        ∑ l ∈ Finset.range s, L (t - l) ≤ ∑ _ ∈ Finset.range s, b :=
          Finset.sum_le_sum fun l _ ↦ (hL (t - l) (Nat.sub_le t l)).2
        _ = (s : ℝ) * b := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine ⟨?_, ?_⟩
    · calc
        a = (s : ℝ)⁻¹ * ((s : ℝ) * a) := (inv_mul_cancel_left₀ hspos.ne' a).symm
        _ ≤ (s : ℝ)⁻¹ * ∑ l ∈ Finset.range s, L (t - l) :=
          mul_le_mul_of_nonneg_left hsum_lo (inv_nonneg.mpr hspos.le)
    · calc
        (s : ℝ)⁻¹ * ∑ l ∈ Finset.range s, L (t - l) ≤ (s : ℝ)⁻¹ * ((s : ℝ) * b) :=
          mul_le_mul_of_nonneg_left hsum_hi (inv_nonneg.mpr hspos.le)
        _ = b := inv_mul_cancel_left₀ hspos.ne' b
  · rw [smoothedObjective_of_lt hts]
    exact hL t le_rfl

private lemma tendsto_sub_const_atTop (l : ℕ) :
    Tendsto (fun t : ℕ ↦ t - l) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b + l, fun _ ht ↦ Nat.le_sub_of_add_le ht⟩

/-- For any positive window length `s`, if `L t` converges to `LStar`, then
`smoothedObjective s L t` also converges to `LStar`. -/
theorem tendsto_smoothedObjective_of_tendsto {s : ℕ} (hs : 0 < s) {L : ℕ → ℝ} {LStar : ℝ}
    (hL : Tendsto L atTop (𝓝 LStar)) :
    Tendsto (smoothedObjective s L) atTop (𝓝 LStar) := by
  have hsne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hterm : ∀ l ∈ Finset.range s, Tendsto (fun t : ℕ ↦ L (t - l)) atTop (𝓝 LStar) :=
    fun l _ ↦ hL.comp (tendsto_sub_const_atTop l)
  have hsum : Tendsto (fun t : ℕ ↦ ∑ l ∈ Finset.range s, L (t - l)) atTop
      (𝓝 (∑ _ ∈ Finset.range s, LStar)) :=
    tendsto_finsetSum (Finset.range s) hterm
  have havg : Tendsto (fun t : ℕ ↦ (s : ℝ)⁻¹ * ∑ l ∈ Finset.range s, L (t - l)) atTop
      (𝓝 ((s : ℝ)⁻¹ * ∑ _ ∈ Finset.range s, LStar)) :=
    tendsto_const_nhds.mul hsum
  have hlim : (s : ℝ)⁻¹ * ∑ _ ∈ Finset.range s, LStar = LStar := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hsne]
  rw [hlim] at havg
  refine havg.congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact (smoothedObjective_of_le ht).symm

/-- For any positive window length `s` and tolerance `ε₀ > 0`, if `L t` converges to `LStar`,
then the adaptive-window stopping rule holds eventually along `atTop`. -/
theorem eventually_adaptiveWindowStop_of_tendsto {s : ℕ} (hs : 0 < s) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {L : ℕ → ℝ} {LStar : ℝ} (hL : Tendsto L atTop (𝓝 LStar)) :
    ∀ᶠ t in atTop, adaptiveWindowStop s ε₀ L t := by
  have hS : Tendsto (smoothedObjective s L) atTop (𝓝 LStar) :=
    tendsto_smoothedObjective_of_tendsto hs hL
  have hS_prev : Tendsto (fun t : ℕ ↦ smoothedObjective s L (t - 1)) atTop (𝓝 LStar) :=
    hS.comp (tendsto_sub_const_atTop 1)
  have hdiff : Tendsto (fun t : ℕ ↦ |smoothedObjective s L t - smoothedObjective s L (t - 1)|)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℕ ↦ smoothedObjective s L t - smoothedObjective s L (t - 1))
        atTop (𝓝 (LStar - LStar)) := hS.sub hS_prev
    rw [sub_self] at h0
    simpa only [abs_zero] using h0.abs
  filter_upwards [hdiff.eventually (Iio_mem_nhds hε₀)] with t ht
  exact (adaptiveWindowStop_iff s ε₀ L t).mpr ht

end StoppingRules

/-! ### 2. Initializing a $(D + 1)$-Component Mixture and Objective Stability -/

section AddComponent

/-- Extended mixing weights `((1 - αAdd) * α, αAdd)` on `Fin (D + 1)` when adding a new mixture
component with weight `αAdd`. -/
noncomputable def addComponentWeights {D : ℕ} (α : Fin D → ℝ) (αAdd : ℝ) : Fin (D + 1) → ℝ :=
  Fin.snoc (fun d ↦ (1 - αAdd) * α d) αAdd

lemma addComponentWeights_def {D : ℕ} (α : Fin D → ℝ) (αAdd : ℝ) :
    addComponentWeights α αAdd = Fin.snoc (fun d ↦ (1 - αAdd) * α d) αAdd := rfl

/-- Evaluating `ProbabilityTheory.addComponentWeights` at an existing index `d.castSucc`. -/
@[simp, grind =]
lemma addComponentWeights_castSucc {D : ℕ} (α : Fin D → ℝ) (αAdd : ℝ) (d : Fin D) :
    addComponentWeights α αAdd d.castSucc = (1 - αAdd) * α d := by
  simp [addComponentWeights_def]

/-- Evaluating `ProbabilityTheory.addComponentWeights` at the newly added index `Fin.last D`. -/
@[simp, grind =]
lemma addComponentWeights_last {D : ℕ} (α : Fin D → ℝ) (αAdd : ℝ) :
    addComponentWeights α αAdd (Fin.last D) = αAdd := by
  simp [addComponentWeights_def]

/-- Extending a `D`-component parameter or density family `η` by a new component `ηAdd`. -/
def addMixtureComponent {ι : Type*} {D : ℕ} (η : Fin D → ι) (ηAdd : ι) : Fin (D + 1) → ι :=
  Fin.snoc η ηAdd

lemma addMixtureComponent_def {ι : Type*} {D : ℕ} (η : Fin D → ι) (ηAdd : ι) :
    addMixtureComponent η ηAdd = Fin.snoc η ηAdd := rfl

/-- Evaluating `ProbabilityTheory.addMixtureComponent` at an existing index `d.castSucc`. -/
@[simp, grind =]
lemma addMixtureComponent_castSucc {ι : Type*} {D : ℕ} (η : Fin D → ι) (ηAdd : ι) (d : Fin D) :
    addMixtureComponent η ηAdd d.castSucc = η d := by
  simp [addMixtureComponent_def]

/-- Evaluating `ProbabilityTheory.addMixtureComponent` at the newly added index `Fin.last D`. -/
@[simp, grind =]
lemma addMixtureComponent_last {ι : Type*} {D : ℕ} (η : Fin D → ι) (ηAdd : ι) :
    addMixtureComponent η ηAdd (Fin.last D) = ηAdd := by
  simp [addMixtureComponent_def]

/-- Adding a component with weight `αAdd ∈ [0, 1]` preserves `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_addComponentWeights {D : ℕ} {α : Fin D → ℝ} {αAdd : ℝ} (hα : IsProbDist α)
    (hαAdd₀ : 0 ≤ αAdd) (hαAdd₁ : αAdd ≤ 1) : IsProbDist (addComponentWeights α αAdd) := by
  rw [isProbDist_iff]
  constructor
  · intro k
    refine Fin.lastCases ?_ (fun d ↦ ?_) k
    · rw [addComponentWeights_last]
      exact hαAdd₀
    · rw [addComponentWeights_castSucc]
      exact mul_nonneg (sub_nonneg.mpr hαAdd₁) (hα.nonneg d)
  · rw [Fin.sum_univ_castSucc, addComponentWeights_last]
    simp_rw [addComponentWeights_castSucc, ← Finset.mul_sum, hα.sum_eq_one, mul_one,
      sub_add_cancel]

/-- Adding a component with weight `αAdd ∈ (0, 1)` preserves strict positivity of weights. -/
theorem addComponentWeights_pos {D : ℕ} {α : Fin D → ℝ} {αAdd : ℝ} (hα : ∀ d, 0 < α d)
    (hαAdd₀ : 0 < αAdd) (hαAdd₁ : αAdd < 1) (k : Fin (D + 1)) :
    0 < addComponentWeights α αAdd k := by
  refine Fin.lastCases ?_ (fun d ↦ ?_) k
  · rw [addComponentWeights_last]
    exact hαAdd₀
  · rw [addComponentWeights_castSucc]
    exact mul_pos (sub_pos.mpr hαAdd₁) (hα d)

/-- Exact density decomposition for adding a new mixture component:
$q_{(\tilde{\alpha}, \tilde{q})}(\theta) = (1 - \alpha_{\mathrm{add}}) q_{(\alpha, q)}(\theta) +
\alpha_{\mathrm{add}} q_{\mathrm{add}}(\theta)$. -/
theorem mixtureDensity_addComponent_eq {Θ : Type*} {D : ℕ} (α : Fin D → ℝ) (αAdd : ℝ)
    (q : Fin D → Θ → ℝ) (qAdd : Θ → ℝ) (θ : Θ) :
    mixtureDensity (addComponentWeights α αAdd) (addMixtureComponent q qAdd) θ =
      (1 - αAdd) * mixtureDensity α q θ + αAdd * qAdd θ := by
  simp_rw [mixtureDensity_apply]
  rw [Fin.sum_univ_castSucc, addComponentWeights_last, addMixtureComponent_last]
  congr 1
  simp_rw [addComponentWeights_castSucc, addMixtureComponent_castSucc, mul_assoc, ← Finset.mul_sum]

/-- Binary-mixture characterization of adding a new mixture component. -/
theorem mixtureDensity_addComponent_eq_binaryMixtureDensity {Θ : Type*} {D : ℕ} (α : Fin D → ℝ)
    (αAdd : ℝ) (q : Fin D → Θ → ℝ) (qAdd : Θ → ℝ) (θ : Θ) :
    mixtureDensity (addComponentWeights α αAdd) (addMixtureComponent q qAdd) θ =
      binaryMixtureDensity αAdd qAdd (mixtureDensity α q) θ := by
  rw [mixtureDensity_addComponent_eq, binaryMixtureDensity_apply, add_comm]

/-- Specialization of component initialization to multivariate Gaussian mixtures. -/
theorem gaussianMixtureDensity_addComponent_eq {p D : ℕ} (α : Fin D → ℝ) (αAdd : ℝ)
    (η : Fin D → GaussianComponent p) (ηAdd : GaussianComponent p)
    (θ : EuclideanSpace ℝ (Fin p)) :
    gaussianMixtureDensity (addComponentWeights α αAdd) (addMixtureComponent η ηAdd) θ =
      (1 - αAdd) * gaussianMixtureDensity α η θ + αAdd * ηAdd.density θ := by
  have hcomp :
      (fun d : Fin (D + 1) ↦ (addMixtureComponent η ηAdd d).density) =
        addMixtureComponent (fun d ↦ (η d).density) ηAdd.density := by
    ext d θ'
    refine Fin.lastCases ?_ (fun j ↦ ?_) d
    · rw [addMixtureComponent_last, addMixtureComponent_last]
    · rw [addMixtureComponent_castSucc, addMixtureComponent_castSucc]
  rw [gaussianMixtureDensity_apply, hcomp, mixtureDensity_addComponent_eq,
    ← gaussianMixtureDensity_apply]

/-- Binary-mixture characterization of adding a new multivariate Gaussian component. -/
theorem gaussianMixtureDensity_addComponent_eq_binaryMixtureDensity {p D : ℕ} (α : Fin D → ℝ)
    (αAdd : ℝ) (η : Fin D → GaussianComponent p) (ηAdd : GaussianComponent p)
    (θ : EuclideanSpace ℝ (Fin p)) :
    gaussianMixtureDensity (addComponentWeights α αAdd) (addMixtureComponent η ηAdd) θ =
      binaryMixtureDensity αAdd ηAdd.density (gaussianMixtureDensity α η) θ := by
  rw [gaussianMixtureDensity_addComponent_eq, binaryMixtureDensity_apply, add_comm]

/-- Objective-stability lower bound when initializing a new component: adding a nonnegative
component density with weight `αAdd ∈ [0, 1)` drops `ProbabilityTheory.mixtureCrossEntropy` by
at most `-Real.log (1 - αAdd)`. -/
theorem mixtureCrossEntropy_addComponent_ge_sub_drop {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {π : Θ → ℝ} {D : ℕ} {α : Fin D → ℝ} {αAdd : ℝ} {q : Fin D → Θ → ℝ}
    {qAdd : Θ → ℝ} (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hπ_one : ∫ θ, π θ ∂ν = 1)
    (hα : IsProbDist α) (hq : ∀ d θ, 0 < q d θ) (hqAdd : ∀ θ, 0 ≤ qAdd θ)
    (hαAdd₀ : 0 ≤ αAdd) (hαAdd₁ : αAdd < 1)
    (hint_q : Integrable (fun θ ↦ π θ * Real.log (mixtureDensity α q θ)) ν)
    (hint_new : Integrable (fun θ ↦
      π θ * Real.log (mixtureDensity (addComponentWeights α αAdd)
        (addMixtureComponent q qAdd) θ)) ν) :
    mixtureCrossEntropy ν π α q + Real.log (1 - αAdd) ≤
      mixtureCrossEntropy ν π (addComponentWeights α αAdd) (addMixtureComponent q qAdd) := by
  have hπ_int : Integrable π ν := integrable_of_integral_eq_one hπ_one
  have h1α : 0 < 1 - αAdd := sub_pos.mpr hαAdd₁
  have hpt : ∀ θ : Θ,
      π θ * Real.log (mixtureDensity α q θ) + π θ * Real.log (1 - αAdd) ≤
        π θ * Real.log (mixtureDensity (addComponentWeights α αAdd)
          (addMixtureComponent q qAdd) θ) := fun θ ↦ by
    have hM_pos : 0 < mixtureDensity α q θ := mixtureDensity_pos hα fun d ↦ hq d θ
    have hlog_le :
        Real.log (mixtureDensity α q θ) + Real.log (1 - αAdd) ≤
          Real.log (mixtureDensity (addComponentWeights α αAdd)
            (addMixtureComponent q qAdd) θ) := by
      rw [add_comm, ← Real.log_mul h1α.ne' hM_pos.ne', mixtureDensity_addComponent_eq]
      exact Real.log_le_log (mul_pos h1α hM_pos)
        (le_add_of_nonneg_right (mul_nonneg hαAdd₀ (hqAdd θ)))
    calc
      π θ * Real.log (mixtureDensity α q θ) + π θ * Real.log (1 - αAdd)
        = π θ * (Real.log (mixtureDensity α q θ) + Real.log (1 - αAdd)) := by ring
      _ ≤ π θ * Real.log (mixtureDensity (addComponentWeights α αAdd)
            (addMixtureComponent q qAdd) θ) :=
          mul_le_mul_of_nonneg_left hlog_le (hπ_nonneg θ)
  have hint_lhs : Integrable (fun θ ↦
      π θ * Real.log (mixtureDensity α q θ) + π θ * Real.log (1 - αAdd)) ν :=
    hint_q.add (hπ_int.mul_const (Real.log (1 - αAdd)))
  have hmono := integral_mono hint_lhs hint_new hpt
  rw [integral_add hint_q (hπ_int.mul_const (Real.log (1 - αAdd))),
    integral_mul_const, hπ_one, one_mul] at hmono
  simpa only [mixtureCrossEntropy_def] using hmono

/-- Dual KL divergence bound when initializing a new component:
`densityKLDiv ν π q_new ≤ densityKLDiv ν π q_old - Real.log (1 - αAdd)`. -/
theorem densityKLDiv_addComponent_le_add_drop {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {π : Θ → ℝ} {D : ℕ} {α : Fin D → ℝ} {αAdd : ℝ} {q : Fin D → Θ → ℝ}
    {qAdd : Θ → ℝ} (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hπ_one : ∫ θ, π θ ∂ν = 1)
    (hα : IsProbDist α) (hq : ∀ d θ, 0 < q d θ) (hqAdd : ∀ θ, 0 ≤ qAdd θ)
    (hαAdd₀ : 0 ≤ αAdd) (hαAdd₁ : αAdd < 1)
    (hint_π : Integrable (fun θ ↦ π θ * Real.log (π θ)) ν)
    (hint_q : Integrable (fun θ ↦ π θ * Real.log (mixtureDensity α q θ)) ν)
    (hint_new : Integrable (fun θ ↦
      π θ * Real.log (mixtureDensity (addComponentWeights α αAdd)
        (addMixtureComponent q qAdd) θ)) ν) :
    InformationTheory.densityKLDiv ν π
        (mixtureDensity (addComponentWeights α αAdd) (addMixtureComponent q qAdd)) ≤
      InformationTheory.densityKLDiv ν π (mixtureDensity α q) - Real.log (1 - αAdd) := by
  have hq_old_pos : ∀ θ, π θ = 0 ∨ 0 < mixtureDensity α q θ := fun θ ↦
    Or.inr (mixtureDensity_pos hα fun d ↦ hq d θ)
  have hq_new_pos : ∀ θ, π θ = 0 ∨
      0 < mixtureDensity (addComponentWeights α αAdd) (addMixtureComponent q qAdd) θ := fun θ ↦ by
    refine Or.inr ?_
    rw [mixtureDensity_addComponent_eq]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr hαAdd₁) (mixtureDensity_pos hα fun d ↦ hq d θ))
      (mul_nonneg hαAdd₀ (hqAdd θ))
  rw [densityKLDiv_mixtureDensity_eq_sub_mixtureCrossEntropy hπ_nonneg hq_new_pos hint_π hint_new,
    densityKLDiv_mixtureDensity_eq_sub_mixtureCrossEntropy hπ_nonneg hq_old_pos hint_π hint_q]
  have hce := mixtureCrossEntropy_addComponent_ge_sub_drop hπ_nonneg hπ_one hα hq hqAdd hαAdd₀
    hαAdd₁ hint_q hint_new
  linarith

/-- Concavity lower bound for `ProbabilityTheory.mixtureCrossEntropy` when adding a strictly
positive component density `qAdd` with weight `αAdd ∈ [0, 1]`. -/
theorem mixtureCrossEntropy_addComponent_ge_convex_comb {Θ : Type*} [MeasurableSpace Θ]
    {ν : Measure Θ} {π : Θ → ℝ} {D : ℕ} {α : Fin D → ℝ} {αAdd : ℝ} {q : Fin D → Θ → ℝ}
    {qAdd : Θ → ℝ} (hπ_nonneg : ∀ θ, 0 ≤ π θ) (hα : IsProbDist α) (hq : ∀ d θ, 0 < q d θ)
    (hqAdd : ∀ θ, 0 < qAdd θ) (hαAdd₀ : 0 ≤ αAdd) (hαAdd₁ : αAdd ≤ 1)
    (hint_q : Integrable (fun θ ↦ π θ * Real.log (mixtureDensity α q θ)) ν)
    (hint_qAdd : Integrable (fun θ ↦ π θ * Real.log (qAdd θ)) ν)
    (hint_new : Integrable (fun θ ↦
      π θ * Real.log (mixtureDensity (addComponentWeights α αAdd)
        (addMixtureComponent q qAdd) θ)) ν) :
    (1 - αAdd) * mixtureCrossEntropy ν π α q + αAdd * (∫ θ, π θ * Real.log (qAdd θ) ∂ν) ≤
      mixtureCrossEntropy ν π (addComponentWeights α αAdd) (addMixtureComponent q qAdd) := by
  have hpt : ∀ θ : Θ,
      (1 - αAdd) * (π θ * Real.log (mixtureDensity α q θ)) +
          αAdd * (π θ * Real.log (qAdd θ)) ≤
        π θ * Real.log (mixtureDensity (addComponentWeights α αAdd)
          (addMixtureComponent q qAdd) θ) := fun θ ↦ by
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2
      (mem_Ioi.mpr (mixtureDensity_pos hα fun d ↦ hq d θ))
      (mem_Ioi.mpr (hqAdd θ))
      (sub_nonneg.mpr hαAdd₁) hαAdd₀ (by ring)
    simp only [smul_eq_mul] at hlog
    rw [← mixtureDensity_addComponent_eq] at hlog
    calc
      (1 - αAdd) * (π θ * Real.log (mixtureDensity α q θ)) +
          αAdd * (π θ * Real.log (qAdd θ))
        = π θ * ((1 - αAdd) * Real.log (mixtureDensity α q θ) + αAdd * Real.log (qAdd θ)) := by
          ring
      _ ≤ π θ * Real.log (mixtureDensity (addComponentWeights α αAdd)
            (addMixtureComponent q qAdd) θ) :=
          mul_le_mul_of_nonneg_left hlog (hπ_nonneg θ)
  have hint_lhs : Integrable (fun θ ↦
      (1 - αAdd) * (π θ * Real.log (mixtureDensity α q θ)) +
        αAdd * (π θ * Real.log (qAdd θ))) ν :=
    (hint_q.const_mul (1 - αAdd)).add (hint_qAdd.const_mul αAdd)
  have hmono := integral_mono hint_lhs hint_new hpt
  rw [integral_add (hint_q.const_mul (1 - αAdd)) (hint_qAdd.const_mul αAdd),
    integral_const_mul, integral_const_mul] at hmono
  simpa only [mixtureCrossEntropy_def] using hmono

end AddComponent

/-! ### 3. Pruning Small-Weight Mixture Components and $L^1$ Perturbation Bounds -/

section RemoveComponent

/-- Renormalized mixing weights on `Fin D` obtained by dropping component `r : Fin (D + 1)` and
dividing the remaining weights by `1 - α r`. -/
noncomputable def removeComponentWeights {D : ℕ} (α : Fin (D + 1) → ℝ)
    (r : Fin (D + 1)) : Fin D → ℝ :=
  fun j ↦ α (r.succAbove j) / (1 - α r)

lemma removeComponentWeights_def {D : ℕ} (α : Fin (D + 1) → ℝ) (r : Fin (D + 1)) :
    removeComponentWeights α r = fun j ↦ α (r.succAbove j) / (1 - α r) := rfl

/-- Coordinate evaluation of `ProbabilityTheory.removeComponentWeights`. -/
@[simp, grind =]
lemma removeComponentWeights_apply {D : ℕ} (α : Fin (D + 1) → ℝ) (r : Fin (D + 1)) (j : Fin D) :
    removeComponentWeights α r j = α (r.succAbove j) / (1 - α r) := rfl

/-- Dropping component `r : Fin (D + 1)` from a `(D + 1)`-component family `η`. -/
def removeMixtureComponent {ι : Type*} {D : ℕ} (η : Fin (D + 1) → ι)
    (r : Fin (D + 1)) : Fin D → ι :=
  fun j ↦ η (r.succAbove j)

lemma removeMixtureComponent_def {ι : Type*} {D : ℕ} (η : Fin (D + 1) → ι)
    (r : Fin (D + 1)) :
    removeMixtureComponent η r = fun j ↦ η (r.succAbove j) := rfl

/-- Coordinate evaluation of `ProbabilityTheory.removeMixtureComponent`. -/
@[simp, grind =]
lemma removeMixtureComponent_apply {ι : Type*} {D : ℕ} (η : Fin (D + 1) → ι)
    (r : Fin (D + 1)) (j : Fin D) :
    removeMixtureComponent η r j = η (r.succAbove j) := rfl

/-- Single-component non-collapse: if `D = 1` and `αMin ≤ 1`, no coordinate of a probability
distribution `α : Fin 1 → ℝ` is strictly below `αMin`. -/
theorem not_exists_lt_of_isProbDist_fin_one {α : Fin 1 → ℝ} (hα : IsProbDist α) {αMin : ℝ}
    (hαMin : αMin ≤ 1) : ¬ ∃ i : Fin 1, α i < αMin := by
  rintro ⟨i, hi⟩
  have hsum : α 0 = 1 := by simpa only [Fin.sum_univ_one] using hα.sum_eq_one
  rw [Fin.fin_one_eq_zero i] at hi
  linarith

/-- For a probability distribution on `Fin (D + 2)`, any minimizing coordinate `r` satisfies
`α r ≤ (D + 2)⁻¹`. -/
theorem min_weight_le_inv_card {D : ℕ} {α : Fin (D + 2) → ℝ} (hα : IsProbDist α)
    {r : Fin (D + 2)} (hr : ∀ i, α r ≤ α i) : α r ≤ ((D + 2 : ℕ) : ℝ)⁻¹ := by
  have hcard_pos : (0 : ℝ) < (D + 2 : ℕ) := by positivity
  have hsum : ((D + 2 : ℕ) : ℝ) * α r ≤ 1 := by
    calc
      ((D + 2 : ℕ) : ℝ) * α r = ∑ _ : Fin (D + 2), α r := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin (D + 2), α i := Finset.sum_le_sum fun i _ ↦ hr i
      _ = 1 := hα.sum_eq_one
  exact (le_inv_mul_iff₀ hcard_pos).mpr hsum |>.trans_eq (mul_one _)

/-- For a probability distribution on `Fin (D + 2)`, any minimizing coordinate `r` satisfies
`α r ≤ 1 / 2`. -/
theorem min_weight_le_half {D : ℕ} {α : Fin (D + 2) → ℝ} (hα : IsProbDist α)
    {r : Fin (D + 2)} (hr : ∀ i, α r ≤ α i) : α r ≤ 1 / 2 := by
  have hle : (2 : ℝ) ≤ ((D + 2 : ℕ) : ℝ) := by
    norm_cast
    exact Nat.le_add_left 2 D
  have hinv : ((D + 2 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) hle
  exact (min_weight_le_inv_card hα hr).trans hinv

/-- For a probability distribution on `Fin (D + 2)` with minimizing coordinate `r`, the
renormalization denominator `1 - α r` is at least `1 / 2`. -/
theorem half_le_one_sub_min_weight {D : ℕ} {α : Fin (D + 2) → ℝ} (hα : IsProbDist α)
    {r : Fin (D + 2)} (hr : ∀ i, α r ≤ α i) : 1 / 2 ≤ 1 - α r := by
  linarith [min_weight_le_half hα hr]

/-- For a probability distribution on `Fin (D + 2)` with minimizing coordinate `r`, the
renormalization denominator `1 - α r` is strictly positive. -/
theorem one_sub_min_weight_pos {D : ℕ} {α : Fin (D + 2) → ℝ} (hα : IsProbDist α)
    {r : Fin (D + 2)} (hr : ∀ i, α r ≤ α i) : 0 < 1 - α r := by
  linarith [half_le_one_sub_min_weight hα hr]

/-- Pruning a component `r` with `α r < 1` preserves `ProbabilityTheory.IsProbDist`. -/
theorem isProbDist_removeComponentWeights {D : ℕ} {α : Fin (D + 1) → ℝ} (hα : IsProbDist α)
    {r : Fin (D + 1)} (hr : α r < 1) : IsProbDist (removeComponentWeights α r) := by
  have hden : 0 < 1 - α r := sub_pos.mpr hr
  rw [isProbDist_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [removeComponentWeights_apply]
    exact div_nonneg (hα.nonneg _) hden.le
  · simp_rw [removeComponentWeights_apply]
    rw [← Finset.sum_div]
    have hsplit : α r + ∑ j : Fin D, α (r.succAbove j) = 1 := by
      rw [← Fin.sum_univ_succAbove α r]
      exact hα.sum_eq_one
    have hnum : ∑ j : Fin D, α (r.succAbove j) = 1 - α r := by linarith
    rw [hnum, div_self hden.ne']

/-- Pruning a component `r` with `α r < 1` preserves strict positivity of mixing weights. -/
theorem removeComponentWeights_pos {D : ℕ} {α : Fin (D + 1) → ℝ} (hα_pos : ∀ i, 0 < α i)
    {r : Fin (D + 1)} (hr : α r < 1) (j : Fin D) : 0 < removeComponentWeights α r j := by
  rw [removeComponentWeights_apply]
  exact div_pos (hα_pos _) (sub_pos.mpr hr)

/-- Exact convex decomposition of the full mixture density in terms of the pruned component `q r`
and the renormalized pruned mixture:
$q_{(\alpha, q)}(\theta) =
\alpha_r q_r(\theta) + (1 - \alpha_r) q_{(\tilde{\alpha}, \tilde{q})}(\theta)$. -/
theorem mixtureDensity_eq_binaryMixtureDensity_removeComponent {Θ : Type*} {D : ℕ}
    (α : Fin (D + 1) → ℝ) {r : Fin (D + 1)} (hr : α r ≠ 1) (q : Fin (D + 1) → Θ → ℝ)
    (θ : Θ) :
    mixtureDensity α q θ =
      binaryMixtureDensity (α r) (q r)
        (mixtureDensity (removeComponentWeights α r) (removeMixtureComponent q r)) θ := by
  have hden : 1 - α r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  rw [mixtureDensity_apply, binaryMixtureDensity_apply, mixtureDensity_apply]
  rw [Fin.sum_univ_succAbove (fun i ↦ α i * q i θ) r]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [removeComponentWeights_apply, removeMixtureComponent_apply]
  field_simp [hden]

/-- Pointwise perturbation identity for component pruning:
$q_{(\tilde{\alpha}, \tilde{q})}(\theta) - q_{(\alpha, q)}(\theta) =
\alpha_r (q_{(\tilde{\alpha}, \tilde{q})}(\theta) - q_r(\theta))$. -/
theorem mixtureDensity_removeComponent_sub_eq {Θ : Type*} {D : ℕ} (α : Fin (D + 1) → ℝ)
    {r : Fin (D + 1)} (hr : α r ≠ 1) (q : Fin (D + 1) → Θ → ℝ) (θ : Θ) :
    mixtureDensity (removeComponentWeights α r) (removeMixtureComponent q r) θ -
        mixtureDensity α q θ =
      α r * (mixtureDensity (removeComponentWeights α r) (removeMixtureComponent q r) θ -
        q r θ) := by
  rw [mixtureDensity_eq_binaryMixtureDensity_removeComponent α hr q θ, binaryMixtureDensity_apply]
  ring

/-- Quantitative $L^1$ perturbation bound for pruning component `r` with `α r < 1`:
$\int_\Theta |q_{\mathrm{pruned}}(\theta) - q(\theta)|\,\mathrm{d}\nu(\theta) \le 2 \alpha_r$. -/
theorem l1_dist_removeComponent_le_two_mul {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    {D : ℕ} {α : Fin (D + 1) → ℝ} (hα : IsProbDist α) {r : Fin (D + 1)} (hr : α r < 1)
    {q : Fin (D + 1) → Θ → ℝ} (hq_nonneg : ∀ i θ, 0 ≤ q i θ)
    (hq_int : ∀ i, Integrable (q i) ν) (hq_one : ∀ i, ∫ θ, q i θ ∂ν = 1) :
    ∫ θ, |mixtureDensity (removeComponentWeights α r) (removeMixtureComponent q r) θ -
        mixtureDensity α q θ| ∂ν ≤
      2 * α r := by
  let α' := removeComponentWeights α r
  let q' := removeMixtureComponent q r
  have hα' : IsProbDist α' := isProbDist_removeComponentWeights hα hr
  have hq'_int : ∀ j, Integrable (q' j) ν := fun j ↦ by
    simpa only [q', removeMixtureComponent_apply] using hq_int (r.succAbove j)
  have hq'_one : ∀ j, ∫ θ, q' j θ ∂ν = 1 := fun j ↦ by
    simpa only [q', removeMixtureComponent_apply] using hq_one (r.succAbove j)
  have hq'_nonneg : ∀ j θ, 0 ≤ q' j θ := fun j θ ↦ by
    simpa only [q', removeMixtureComponent_apply] using hq_nonneg (r.succAbove j) θ
  have hint_old : Integrable (mixtureDensity α q) ν := integrable_mixtureDensity α hq_int
  have hint_new : Integrable (mixtureDensity α' q') ν := integrable_mixtureDensity α' hq'_int
  have hint_lhs : Integrable (fun θ ↦ |mixtureDensity α' q' θ - mixtureDensity α q θ|) ν :=
    (hint_new.sub hint_old).abs
  have hint_rhs : Integrable (fun θ ↦ α r * (mixtureDensity α' q' θ + q r θ)) ν :=
    (hint_new.add (hq_int r)).const_mul (α r)
  have hpt : ∀ θ : Θ,
      |mixtureDensity α' q' θ - mixtureDensity α q θ| ≤
        α r * (mixtureDensity α' q' θ + q r θ) := fun θ ↦ by
    rw [mixtureDensity_removeComponent_sub_eq α hr.ne q θ, abs_mul, abs_of_nonneg (hα.nonneg r)]
    refine mul_le_mul_of_nonneg_left ?_ (hα.nonneg r)
    have hnew_nn : 0 ≤ mixtureDensity α' q' θ :=
      mixtureDensity_nonneg hα'.nonneg fun j ↦ hq'_nonneg j θ
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg hnew_nn, abs_of_nonneg (hq_nonneg r θ)])
  have hmono := integral_mono hint_lhs hint_rhs hpt
  have hint_sum : ∫ θ, α r * (mixtureDensity α' q' θ + q r θ) ∂ν = 2 * α r := by
    rw [integral_const_mul, integral_add hint_new (hq_int r),
      integral_mixtureDensity_eq_one hα' hq'_int hq'_one, hq_one r]
    ring
  exact hmono.trans_eq hint_sum

/-- Strict $L^1$ perturbation bound when the pruned weight satisfies `α r < αMin`:
$\int_\Theta |q_{\mathrm{pruned}}(\theta) - q(\theta)|\,\mathrm{d}\nu(\theta) < 2 \alpha_{\min}$. -/
theorem l1_dist_removeComponent_lt_two_mul {Θ : Type*} [MeasurableSpace Θ] {ν : Measure Θ}
    {D : ℕ} {α : Fin (D + 1) → ℝ} (hα : IsProbDist α) {r : Fin (D + 1)} (hr : α r < 1)
    {αMin : ℝ} (hαr : α r < αMin) {q : Fin (D + 1) → Θ → ℝ}
    (hq_nonneg : ∀ i θ, 0 ≤ q i θ) (hq_int : ∀ i, Integrable (q i) ν)
    (hq_one : ∀ i, ∫ θ, q i θ ∂ν = 1) :
    ∫ θ, |mixtureDensity (removeComponentWeights α r) (removeMixtureComponent q r) θ -
        mixtureDensity α q θ| ∂ν <
      2 * αMin :=
  (l1_dist_removeComponent_le_two_mul hα hr hq_nonneg hq_int hq_one).trans_lt (by linarith)

/-- Quantitative $L^1$ perturbation bound for pruning a multivariate Gaussian mixture component. -/
theorem l1_dist_removeComponent_gaussian_le_two_mul {p D : ℕ} {α : Fin (D + 1) → ℝ}
    (hα : IsProbDist α) {r : Fin (D + 1)} (hr : α r < 1)
    {η : Fin (D + 1) → GaussianComponent p} (hη : ∀ i, (η i).cov.PosDef) :
    ∫ θ, |gaussianMixtureDensity (removeComponentWeights α r)
        (removeMixtureComponent η r) θ - gaussianMixtureDensity α η θ| ∂volume ≤
      2 * α r := by
  have hcomp :
      (fun j : Fin D ↦ (removeMixtureComponent η r j).density) =
        removeMixtureComponent (fun i ↦ (η i).density) r := by
    ext j θ
    rw [removeMixtureComponent_apply, removeMixtureComponent_apply]
  simp_rw [gaussianMixtureDensity_apply, hcomp]
  exact l1_dist_removeComponent_le_two_mul hα hr
    (fun i θ ↦ (η i).density_nonneg θ)
    (fun i ↦ (η i).integrable_density (hη i))
    (fun i ↦ (η i).integral_density_eq_one (hη i))

/-- Strict $L^1$ perturbation bound for pruning a multivariate Gaussian mixture component with
`α r < αMin`. -/
theorem l1_dist_removeComponent_gaussian_lt_two_mul {p D : ℕ} {α : Fin (D + 1) → ℝ}
    (hα : IsProbDist α) {r : Fin (D + 1)} (hr : α r < 1) {αMin : ℝ} (hαr : α r < αMin)
    {η : Fin (D + 1) → GaussianComponent p} (hη : ∀ i, (η i).cov.PosDef) :
    ∫ θ, |gaussianMixtureDensity (removeComponentWeights α r)
        (removeMixtureComponent η r) θ - gaussianMixtureDensity α η θ| ∂volume <
      2 * αMin :=
  (l1_dist_removeComponent_gaussian_le_two_mul hα hr hη).trans_lt (by linarith)

end RemoveComponent

end Papers.arxiv_2112_00420
