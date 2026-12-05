module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olof Zetterqvist, Rebecka Jörnsten, Johan
   Jonasson, "Robust Neural Network Classification via Double Regularization", arXiv:2112.08102
   (v1), https://arxiv.org/abs/2112.08102. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_08102.Defs

/-!
# Collapsed DRFit Loss Variational Equivalence and Algorithm 1 Invariants

This module proves the finite-sample variational equivalence between the full observation-weighted
DRFit optimization problem and the collapsed log-sum-exp objective, together with nonnegativity and
class-mean normalization invariants for the Algorithm 1 observation-weight update operator.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2112_08102.drfitOptimalWeights_nonneg`,
  `Papers.arxiv_2112_08102.drfitOptimalWeights_pos`,
  `Papers.arxiv_2112_08102.isClassWeightConstraint_drfitOptimalWeights`:
  nonnegativity, strict positivity, and feasibility of the closed-form Gibbs–Boltzmann weights.
- `Papers.arxiv_2112_08102.drfitFullObjective_drfitOptimalWeights`:
  exact evaluation of the full DRFit objective at the optimal weights in terms of
  `drfitCollapsedLoss` and the class-size constant offset.
- `Papers.arxiv_2112_08102.drfitFullObjective_sub_drfitOptimalWeights_eq_sum_klFun`,
  `Papers.arxiv_2112_08102.drfitFullObjective_ge_drfitOptimalWeights`,
  `Papers.arxiv_2112_08102.drfitFullObjective_eq_drfitOptimalWeights_iff`:
  exact Kullback–Leibler variational gap identity, global optimality of `drfitOptimalWeights` at
  fixed parameters, and uniqueness of the optimal weight vector.
- `Papers.arxiv_2112_08102.isMinOn_drfitFullObjective_iff`,
  `Papers.arxiv_2112_08102.isMinOn_drfitFullObjective_iff_of_constraint`:
  joint global minimization equivalence between the constrained `(θ, ω)` problem and the
  collapsed `θ` problem.
- `Papers.arxiv_2112_08102.classSupport_id_fin2_nonempty`,
  `Papers.arxiv_2112_08102.exists_isMinOn_drfitFullObjective_fin2`,
  `Papers.arxiv_2112_08102.not_isClassWeightConstraint_zero_fin2`:
  non-vacuity and separation witnesses on `Fin 2`.
- `Papers.arxiv_2112_08102.drfitAlgoWeightUpdate_nonneg`,
  `Papers.arxiv_2112_08102.sum_drfitAlgoWeightUpdate_batchClass`,
  `Papers.arxiv_2112_08102.mean_drfitAlgoWeightUpdate_batchClass`:
  nonnegativity and per-class batch-mean normalization invariants for `drfitAlgoWeightUpdate`.

## Source correspondence

- Section 3, Proposition 1 (`\label{prop:new_loss}`,
  `main.tex:202-220`): global variational equivalence between the
  constrained DRFit problem and the collapsed loss.
- Section 5, Algorithm 1 (`\label{algorithm:cost_weights}`,
  `main.tex:603-627`): clipping and per-class normalization of the
  weight update step.
-/

public section

namespace Papers.arxiv_2112_08102

section PropositionOne

variable {ι κ Θ : Type*} [Fintype ι] [DecidableEq κ]

/-- The optimal observation weights are nonnegative whenever all class multipliers `ρ k` are
nonnegative. -/
theorem drfitOptimalWeights_nonneg (y : ι → κ) {ρ : κ → ℝ} (hρ : ∀ k, 0 ≤ ρ k)
    (L : ι → Θ → ℝ) (α : ℝ) (θ : Θ) (i : ι) :
    0 ≤ drfitOptimalWeights y ρ L α θ i := by
  rw [drfitOptimalWeights_apply]
  refine mul_nonneg (mul_nonneg (hρ (y i)) (Nat.cast_nonneg _)) ?_
  exact Finset.softmax_nonneg _ _ _

/-- Every optimal observation weight is strictly positive when all class multipliers `ρ k` are
strictly positive. -/
theorem drfitOptimalWeights_pos (y : ι → κ) {ρ : κ → ℝ} (hρ : ∀ k, 0 < ρ k)
    (L : ι → Θ → ℝ) (α : ℝ) (θ : Θ) (i : ι) :
    0 < drfitOptimalWeights y ρ L α θ i := by
  rw [drfitOptimalWeights_apply]
  have hne : (classSupport y (y i)).Nonempty :=
    ⟨i, (mem_classSupport_iff y (y i) i).mpr rfl⟩
  have hcard : 0 < ((classSupport y (y i)).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  exact mul_pos (mul_pos (hρ (y i)) hcard) (Finset.softmax_pos hne _ i)

/-- The optimal observation weights satisfy the nonnegativity and per-class sum constraints
whenever all class multipliers `ρ k` are nonnegative. -/
theorem isClassWeightConstraint_drfitOptimalWeights (y : ι → κ) {ρ : κ → ℝ}
    (hρ : ∀ k, 0 ≤ ρ k) (L : ι → Θ → ℝ) (α : ℝ) (θ : Θ) :
    IsClassWeightConstraint y ρ (drfitOptimalWeights y ρ L α θ) := by
  rw [isClassWeightConstraint_iff]
  refine ⟨fun i ↦ drfitOptimalWeights_nonneg y hρ L α θ i, fun k ↦ ?_⟩
  rcases Finset.eq_empty_or_nonempty (classSupport y k) with hEmpty | hne
  · simp [hEmpty]
  · have hterm :
        ∀ i ∈ classSupport y k,
          drfitOptimalWeights y ρ L α θ i =
            (ρ k * ((classSupport y k).card : ℝ)) *
              (classSupport y k).softmax (fun j ↦ -(L j θ / α)) i := by
      intro i hi
      rw [drfitOptimalWeights_apply, (mem_classSupport_iff y k i).mp hi]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_softmax hne, mul_one]

private lemma sum_classSupport_drfitFull_optimal
    {y : ι → κ} {ρ : κ → ℝ} (L : ι → Θ → ℝ) {α : ℝ} (θ : Θ)
    (hα : 0 < α) (hρ : ∀ k, 0 < ρ k) {k : κ} (hk : (classSupport y k).Nonempty) :
    ∑ i ∈ classSupport y k,
        (drfitOptimalWeights y ρ L α θ i * L i θ +
          α * (drfitOptimalWeights y ρ L α θ i *
            Real.log (drfitOptimalWeights y ρ L α θ i) -
            drfitOptimalWeights y ρ L α θ i)) =
      -α * (ρ k * ((classSupport y k).card : ℝ)) *
          (classSupport y k).logSumExp (fun j ↦ -(L j θ / α)) +
        α * (ρ k * ((classSupport y k).card : ℝ) *
            Real.log (ρ k * ((classSupport y k).card : ℝ)) -
          ρ k * ((classSupport y k).card : ℝ)) := by
  set C : Finset ι := classSupport y k
  set f : ι → ℝ := fun j ↦ -(L j θ / α)
  set n : ℝ := ρ k * (C.card : ℝ)
  have hn : 0 < n := mul_pos (hρ k) (Nat.cast_pos.mpr hk.card_pos)
  have hterm :
      ∀ i ∈ C,
        drfitOptimalWeights y ρ L α θ i * L i θ +
            α * (drfitOptimalWeights y ρ L α θ i *
              Real.log (drfitOptimalWeights y ρ L α θ i) -
              drfitOptimalWeights y ρ L α θ i) =
          C.softmax f i * (-α * n * C.logSumExp f + α * (n * Real.log n - n)) := by
    intro i hi
    have hyi : y i = k := (mem_classSupport_iff y k i).mp hi
    have hωi : drfitOptimalWeights y ρ L α θ i = n * C.softmax f i := by
      rw [drfitOptimalWeights_apply, hyi]
    have hs_pos : 0 < C.softmax f i := Finset.softmax_pos hk f i
    have hlog_ω :
        Real.log (drfitOptimalWeights y ρ L α θ i) = Real.log n + (f i - C.logSumExp f) := by
      rw [hωi, Real.log_mul hn.ne' hs_pos.ne', Finset.log_softmax hk f i]
    have hL : L i θ = -α * f i := by
      simp only [f]
      rw [mul_neg, neg_mul, neg_neg, mul_div_cancel₀ _ hα.ne']
    rw [hlog_ω, hωi, hL]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_softmax hk f, one_mul]

private lemma sum_univ_eq_sum_classSupport [Fintype κ] (y : ι → κ) (g : ι → ℝ) :
    ∑ i : ι, g i = ∑ k : κ, ∑ i ∈ classSupport y k, g i := by
  simpa only [classSupport_def] using (Finset.sum_fiberwise (Finset.univ : Finset ι) y g).symm

private lemma sum_univ_eq_sum_image_classSupport (y : ι → κ) (g : ι → ℝ) :
    ∑ i : ι, g i = ∑ k ∈ Finset.univ.image y, ∑ i ∈ classSupport y k, g i := by
  simpa only [classSupport_def] using
    (Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem y (Finset.mem_univ i)) g).symm

/-- Exact evaluation of `drfitFullObjective` at `drfitOptimalWeights`: the full objective equals
the collapsed log-sum-exp loss plus the `α`-scaled class-size constant. -/
theorem drfitFullObjective_drfitOptimalWeights [Fintype κ] [NormedAddCommGroup Θ]
    {y : ι → κ} {ρ : κ → ℝ} (L : ι → Θ → ℝ) {α : ℝ} (lam : ℝ) (θ : Θ)
    (hα : 0 < α) (hρ : ∀ k, 0 < ρ k) (hne : ∀ k, (classSupport y k).Nonempty) :
    drfitFullObjective L α lam θ (drfitOptimalWeights y ρ L α θ) =
      drfitCollapsedLoss y ρ L α lam θ +
        α * ∑ k : κ,
          (ρ k * ((classSupport y k).card : ℝ) *
              Real.log (ρ k * ((classSupport y k).card : ℝ)) -
            ρ k * ((classSupport y k).card : ℝ)) := by
  rw [drfitFullObjective_def, drfitCollapsedLoss_def, sum_univ_eq_sum_classSupport y]
  have hk_eq :
      ∑ k : κ, ∑ i ∈ classSupport y k,
          (drfitOptimalWeights y ρ L α θ i * L i θ +
            α * (drfitOptimalWeights y ρ L α θ i *
              Real.log (drfitOptimalWeights y ρ L α θ i) -
              drfitOptimalWeights y ρ L α θ i)) =
        ∑ k : κ,
          (-α * (ρ k * ((classSupport y k).card : ℝ)) *
              (classSupport y k).logSumExp (fun j ↦ -(L j θ / α)) +
            α * (ρ k * ((classSupport y k).card : ℝ) *
                Real.log (ρ k * ((classSupport y k).card : ℝ)) -
              ρ k * ((classSupport y k).card : ℝ))) :=
    Finset.sum_congr rfl fun k _ ↦ sum_classSupport_drfitFull_optimal L θ hα hρ (hne k)
  rw [hk_eq, Finset.sum_add_distrib]
  have hsum1 :
      ∑ k : κ,
          (-α * (ρ k * ((classSupport y k).card : ℝ)) *
            (classSupport y k).logSumExp (fun j ↦ -(L j θ / α))) =
        -α * ∑ k : κ,
          (ρ k * ((classSupport y k).card : ℝ)) *
            (classSupport y k).logSumExp (fun j ↦ -(L j θ / α)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hsum1, ← Finset.mul_sum]
  ring

private lemma isSimplexWeightOn_scaledWeights
    {y : ι → κ} {ρ : κ → ℝ} {ω : ι → ℝ}
    (hρ : ∀ k, 0 < ρ k) (hω : IsClassWeightConstraint y ρ ω)
    {k : κ} (hk : (classSupport y k).Nonempty) :
    (classSupport y k).IsSimplexWeightOn
      (fun i ↦ ω i / (ρ (y i) * ((classSupport y (y i)).card : ℝ))) := by
  rw [Finset.isSimplexWeightOn_iff]
  rw [isClassWeightConstraint_iff] at hω
  refine ⟨fun i _ ↦ div_nonneg (hω.1 i)
    (mul_nonneg (hρ (y i)).le (Nat.cast_nonneg _)), ?_⟩
  set C : Finset ι := classSupport y k
  set n : ℝ := ρ k * (C.card : ℝ)
  have hn : 0 < n := mul_pos (hρ k) (Nat.cast_pos.mpr hk.card_pos)
  have hterm :
      ∀ i ∈ C, ω i / (ρ (y i) * ((classSupport y (y i)).card : ℝ)) = ω i / n := by
    intro i hi
    rw [(mem_classSupport_iff y k i).mp hi]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hω.2 k, div_self hn.ne']

private lemma sum_classSupport_drfitFull_sub_optimal
    {y : ι → κ} {ρ : κ → ℝ} (L : ι → Θ → ℝ) {α : ℝ} (θ : Θ) {ω : ι → ℝ}
    (hα : 0 < α) (hρ : ∀ k, 0 < ρ k) (hω : IsClassWeightConstraint y ρ ω)
    {k : κ} (hk : (classSupport y k).Nonempty) :
    (∑ i ∈ classSupport y k, (ω i * L i θ + α * (ω i * Real.log (ω i) - ω i))) -
        (∑ i ∈ classSupport y k,
          (drfitOptimalWeights y ρ L α θ i * L i θ +
            α * (drfitOptimalWeights y ρ L α θ i *
              Real.log (drfitOptimalWeights y ρ L α θ i) -
              drfitOptimalWeights y ρ L α θ i))) =
      α * ∑ i ∈ classSupport y k,
        drfitOptimalWeights y ρ L α θ i *
          InformationTheory.klFun (ω i / drfitOptimalWeights y ρ L α θ i) := by
  set C : Finset ι := classSupport y k
  set f : ι → ℝ := fun j ↦ -(L j θ / α)
  set n : ℝ := ρ k * (C.card : ℝ)
  set p : ι → ℝ := fun i ↦ ω i / (ρ (y i) * ((classSupport y (y i)).card : ℝ))
  have hn : 0 < n := mul_pos (hρ k) (Nat.cast_pos.mpr hk.card_pos)
  have hp : C.IsSimplexWeightOn p := isSimplexWeightOn_scaledWeights hρ hω hk
  have hterm :
      ∀ i ∈ C,
        ω i * L i θ + α * (ω i * Real.log (ω i) - ω i) =
          -α * n * (p i * f i - p i * Real.log (p i)) +
            α * (n * Real.log n - n) * p i := by
    intro i hi
    have hyi : y i = k := (mem_classSupport_iff y k i).mp hi
    have hpi : p i = ω i / n := by
      simp only [p, hyi]
      rfl
    have hωi : ω i = n * p i := by rw [hpi, mul_div_cancel₀ _ hn.ne']
    have hlog_mul : p i * Real.log (n * p i) = p i * Real.log n + p i * Real.log (p i) := by
      by_cases hp0 : p i = 0
      · simp [hp0]
      · rw [Real.log_mul hn.ne' hp0]
        ring
    have hL : L i θ = -α * f i := by
      simp only [f]
      rw [mul_neg, neg_mul, neg_neg, mul_div_cancel₀ _ hα.ne']
    calc
      ω i * L i θ + α * (ω i * Real.log (ω i) - ω i)
        = (n * p i) * (-α * f i) +
            α * (n * (p i * Real.log (n * p i)) - n * p i) := by
          rw [hωi, hL]
          ring
      _ = (n * p i) * (-α * f i) +
            α * (n * (p i * Real.log n + p i * Real.log (p i)) - n * p i) := by
          rw [hlog_mul]
      _ = -α * n * (p i * f i - p i * Real.log (p i)) +
            α * (n * Real.log n - n) * p i := by ring
  have hω_sum :
      ∑ i ∈ C, (ω i * L i θ + α * (ω i * Real.log (ω i) - ω i)) =
        -α * n * (∑ i ∈ C, p i * f i - ∑ i ∈ C, p i * Real.log (p i)) +
          α * (n * Real.log n - n) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hp.2, mul_one]
  rw [hω_sum, sum_classSupport_drfitFull_optimal L θ hα hρ hk]
  have hdiff :
      (-α * n * (∑ i ∈ C, p i * f i - ∑ i ∈ C, p i * Real.log (p i)) +
          α * (n * Real.log n - n)) -
        (-α * n * C.logSumExp f + α * (n * Real.log n - n)) =
        α * n * (C.logSumExp f - (∑ i ∈ C, p i * f i - ∑ i ∈ C, p i * Real.log (p i))) := by
    ring
  rw [hdiff, Finset.logSumExp_sub_sum_mul_sub_entropy_eq_sum_klFun hp f, mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hyi : y i = k := (mem_classSupport_iff y k i).mp hi
  have hωopt : drfitOptimalWeights y ρ L α θ i = n * C.softmax f i := by
    rw [drfitOptimalWeights_apply, hyi]
  have hpi : p i = ω i / n := by
    simp only [p, hyi]
    rfl
  rw [← mul_assoc, ← hωopt, hpi, div_div, ← hωopt]

/-- Exact Kullback–Leibler variational gap identity on the constrained observation-weight set:
for every feasible weight vector `ω`, the excess full objective over `drfitOptimalWeights` equals
`α` times the `drfitOptimalWeights`-weighted sum of `InformationTheory.klFun`. -/
theorem drfitFullObjective_sub_drfitOptimalWeights_eq_sum_klFun
    [NormedAddCommGroup Θ]
    {y : ι → κ} {ρ : κ → ℝ} (L : ι → Θ → ℝ) {α : ℝ} (lam : ℝ) (θ : Θ) {ω : ι → ℝ}
    (hα : 0 < α) (hρ : ∀ k, 0 < ρ k) (hne : ∀ k, (classSupport y k).Nonempty)
    (hω : IsClassWeightConstraint y ρ ω) :
    drfitFullObjective L α lam θ ω -
        drfitFullObjective L α lam θ (drfitOptimalWeights y ρ L α θ) =
      α * ∑ i : ι,
        drfitOptimalWeights y ρ L α θ i *
          InformationTheory.klFun (ω i / drfitOptimalWeights y ρ L α θ i) := by
  rw [drfitFullObjective_def, drfitFullObjective_def]
  have hridge :
      (∑ i : ι, (ω i * L i θ + α * (ω i * Real.log (ω i) - ω i)) +
          lam * (1 / 2 : ℝ) * ‖θ‖ ^ 2) -
        (∑ i : ι, (drfitOptimalWeights y ρ L α θ i * L i θ +
          α * (drfitOptimalWeights y ρ L α θ i *
            Real.log (drfitOptimalWeights y ρ L α θ i) -
            drfitOptimalWeights y ρ L α θ i)) + lam * (1 / 2 : ℝ) * ‖θ‖ ^ 2) =
        ∑ i : ι, (ω i * L i θ + α * (ω i * Real.log (ω i) - ω i)) -
          ∑ i : ι, (drfitOptimalWeights y ρ L α θ i * L i θ +
            α * (drfitOptimalWeights y ρ L α θ i *
              Real.log (drfitOptimalWeights y ρ L α θ i) -
              drfitOptimalWeights y ρ L α θ i)) := by ring
  rw [hridge, sum_univ_eq_sum_image_classSupport y, sum_univ_eq_sum_image_classSupport y,
    sum_univ_eq_sum_image_classSupport y, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦
    sum_classSupport_drfitFull_sub_optimal L θ hα hρ hω (hne k)

/-- For fixed parameters `θ`, `drfitOptimalWeights` minimizes `drfitFullObjective` over all
observation weights satisfying the class-sum and nonnegativity constraints. -/
theorem drfitFullObjective_ge_drfitOptimalWeights [NormedAddCommGroup Θ]
    {y : ι → κ} {ρ : κ → ℝ} (L : ι → Θ → ℝ) {α : ℝ} (lam : ℝ) (θ : Θ) {ω : ι → ℝ}
    (hα : 0 < α) (hρ : ∀ k, 0 < ρ k) (hne : ∀ k, (classSupport y k).Nonempty)
    (hω : IsClassWeightConstraint y ρ ω) :
    drfitFullObjective L α lam θ (drfitOptimalWeights y ρ L α θ) ≤
      drfitFullObjective L α lam θ ω := by
  refine sub_nonneg.mp ?_
  rw [drfitFullObjective_sub_drfitOptimalWeights_eq_sum_klFun L lam θ hα hρ hne hω]
  refine mul_nonneg hα.le (Finset.sum_nonneg fun i _ ↦ ?_)
  have hω_nonneg : 0 ≤ ω i := (isClassWeightConstraint_iff y ρ ω).mp hω |>.1 i
  have hopt_nonneg : 0 ≤ drfitOptimalWeights y ρ L α θ i :=
    drfitOptimalWeights_nonneg y (fun k ↦ (hρ k).le) L α θ i
  exact mul_nonneg hopt_nonneg
    (InformationTheory.klFun_nonneg (div_nonneg hω_nonneg hopt_nonneg))

/-- For fixed parameters `θ`, equality in the constrained DRFit weight lower bound holds if and
only if `ω` equals `drfitOptimalWeights`. -/
theorem drfitFullObjective_eq_drfitOptimalWeights_iff [NormedAddCommGroup Θ]
    {y : ι → κ} {ρ : κ → ℝ} (L : ι → Θ → ℝ) {α : ℝ} (lam : ℝ) (θ : Θ) {ω : ι → ℝ}
    (hα : 0 < α) (hρ : ∀ k, 0 < ρ k) (hne : ∀ k, (classSupport y k).Nonempty)
    (hω : IsClassWeightConstraint y ρ ω) :
    drfitFullObjective L α lam θ ω =
        drfitFullObjective L α lam θ (drfitOptimalWeights y ρ L α θ) ↔
      ω = drfitOptimalWeights y ρ L α θ := by
  have hterm_nonneg :
      ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ drfitOptimalWeights y ρ L α θ i *
          InformationTheory.klFun (ω i / drfitOptimalWeights y ρ L α θ i) := by
    intro i _
    have hω_nonneg : 0 ≤ ω i := (isClassWeightConstraint_iff y ρ ω).mp hω |>.1 i
    have hopt_pos : 0 < drfitOptimalWeights y ρ L α θ i :=
      drfitOptimalWeights_pos y hρ L α θ i
    exact mul_nonneg hopt_pos.le
      (InformationTheory.klFun_nonneg (div_nonneg hω_nonneg hopt_pos.le))
  rw [← sub_eq_zero, drfitFullObjective_sub_drfitOptimalWeights_eq_sum_klFun L lam θ hα hρ hne hω,
    mul_eq_zero, or_iff_right hα.ne',
    Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg]
  constructor
  · intro h
    ext i
    have hi := h i (Finset.mem_univ i)
    have hopt_pos : 0 < drfitOptimalWeights y ρ L α θ i :=
      drfitOptimalWeights_pos y hρ L α θ i
    have hω_nonneg : 0 ≤ ω i := (isClassWeightConstraint_iff y ρ ω).mp hω |>.1 i
    rw [mul_eq_zero, or_iff_right hopt_pos.ne',
      InformationTheory.klFun_eq_zero_iff (div_nonneg hω_nonneg hopt_pos.le),
      div_eq_one_iff_eq hopt_pos.ne'] at hi
    exact hi
  · rintro rfl i _
    have hopt_pos : 0 < drfitOptimalWeights y ρ L α θ i :=
      drfitOptimalWeights_pos y hρ L α θ i
    rw [div_self hopt_pos.ne', InformationTheory.klFun_one, mul_zero]

/-- Joint global minimization equivalence for DRFit: a feasible pair `(θ₀, ω₀)` minimizes the full
objective over the class-weight constraint set if and only if `θ₀` minimizes `drfitCollapsedLoss`
globally on `Set.univ` and `ω₀ = drfitOptimalWeights y ρ L α θ₀`. -/
theorem isMinOn_drfitFullObjective_iff [Fintype κ] [NormedAddCommGroup Θ]
    {y : ι → κ} {ρ : κ → ℝ} (L : ι → Θ → ℝ) {α : ℝ} (lam : ℝ) (θ₀ : Θ) (ω₀ : ι → ℝ)
    (hα : 0 < α) (hρ : ∀ k, 0 < ρ k) (hne : ∀ k, (classSupport y k).Nonempty) :
    (IsClassWeightConstraint y ρ ω₀ ∧
      IsMinOn (fun p : Θ × (ι → ℝ) ↦ drfitFullObjective L α lam p.1 p.2)
        {p | IsClassWeightConstraint y ρ p.2} (θ₀, ω₀)) ↔
      IsMinOn (drfitCollapsedLoss y ρ L α lam) Set.univ θ₀ ∧
        ω₀ = drfitOptimalWeights y ρ L α θ₀ := by
  set c : ℝ :=
    α * ∑ k : κ,
      (ρ k * ((classSupport y k).card : ℝ) *
          Real.log (ρ k * ((classSupport y k).card : ℝ)) -
        ρ k * ((classSupport y k).card : ℝ))
  have hval (θ : Θ) :
      drfitFullObjective L α lam θ (drfitOptimalWeights y ρ L α θ) =
        drfitCollapsedLoss y ρ L α lam θ + c :=
    drfitFullObjective_drfitOptimalWeights L lam θ hα hρ hne
  have hfeas (θ : Θ) : IsClassWeightConstraint y ρ (drfitOptimalWeights y ρ L α θ) :=
    isClassWeightConstraint_drfitOptimalWeights y (fun k ↦ (hρ k).le) L α θ
  constructor
  · rintro ⟨hω₀, hmin⟩
    rw [isMinOn_iff] at hmin
    have hle_opt :
        drfitFullObjective L α lam θ₀ ω₀ ≤
          drfitFullObjective L α lam θ₀ (drfitOptimalWeights y ρ L α θ₀) :=
      hmin (θ₀, drfitOptimalWeights y ρ L α θ₀) (hfeas θ₀)
    have hge_opt :
        drfitFullObjective L α lam θ₀ (drfitOptimalWeights y ρ L α θ₀) ≤
          drfitFullObjective L α lam θ₀ ω₀ :=
      drfitFullObjective_ge_drfitOptimalWeights L lam θ₀ hα hρ hne hω₀
    have heq_opt :
        drfitFullObjective L α lam θ₀ ω₀ =
          drfitFullObjective L α lam θ₀ (drfitOptimalWeights y ρ L α θ₀) :=
      le_antisymm hle_opt hge_opt
    have hω₀_eq : ω₀ = drfitOptimalWeights y ρ L α θ₀ :=
      (drfitFullObjective_eq_drfitOptimalWeights_iff L lam θ₀ hα hρ hne hω₀).mp heq_opt
    refine ⟨?_, hω₀_eq⟩
    rw [isMinOn_iff]
    intro θ _
    have hle_θ :
        drfitFullObjective L α lam θ₀ ω₀ ≤
          drfitFullObjective L α lam θ (drfitOptimalWeights y ρ L α θ) :=
      hmin (θ, drfitOptimalWeights y ρ L α θ) (hfeas θ)
    rw [heq_opt, hval θ₀, hval θ] at hle_θ
    linarith
  · rintro ⟨hθ₀, rfl⟩
    refine ⟨hfeas θ₀, ?_⟩
    rw [isMinOn_iff] at hθ₀ ⊢
    rintro ⟨θ, ω⟩ hω
    have hcollapsed : drfitCollapsedLoss y ρ L α lam θ₀ ≤ drfitCollapsedLoss y ρ L α lam θ :=
      hθ₀ θ (Set.mem_univ θ)
    have hopt_le :
        drfitFullObjective L α lam θ₀ (drfitOptimalWeights y ρ L α θ₀) ≤
          drfitFullObjective L α lam θ (drfitOptimalWeights y ρ L α θ) := by
      rw [hval θ₀, hval θ]
      linarith
    exact hopt_le.trans (drfitFullObjective_ge_drfitOptimalWeights L lam θ hα hρ hne hω)

/-- Variant of `isMinOn_drfitFullObjective_iff` for a weight vector `ω₀` already assumed to
satisfy `IsClassWeightConstraint y ρ ω₀`. -/
theorem isMinOn_drfitFullObjective_iff_of_constraint [Fintype κ] [NormedAddCommGroup Θ]
    {y : ι → κ} {ρ : κ → ℝ} (L : ι → Θ → ℝ) {α : ℝ} (lam : ℝ) (θ₀ : Θ) {ω₀ : ι → ℝ}
    (hα : 0 < α) (hρ : ∀ k, 0 < ρ k) (hne : ∀ k, (classSupport y k).Nonempty)
    (hω₀ : IsClassWeightConstraint y ρ ω₀) :
    IsMinOn (fun p : Θ × (ι → ℝ) ↦ drfitFullObjective L α lam p.1 p.2)
        {p | IsClassWeightConstraint y ρ p.2} (θ₀, ω₀) ↔
      IsMinOn (drfitCollapsedLoss y ρ L α lam) Set.univ θ₀ ∧
        ω₀ = drfitOptimalWeights y ρ L α θ₀ := by
  rw [← isMinOn_drfitFullObjective_iff L lam θ₀ ω₀ hα hρ hne, and_iff_right hω₀]

end PropositionOne

section Witnesses

/-- On `κ = Fin 2`, `ι = Fin 2`, and `y = id`, every class support is nonempty. -/
theorem classSupport_id_fin2_nonempty (k : Fin 2) :
    (classSupport (id : Fin 2 → Fin 2) k).Nonempty :=
  ⟨k, (mem_classSupport_iff id k k).mpr rfl⟩

/-- Joint satisfiability witness on `κ = Fin 2`, `ι = Fin 2`, `y = id`, and `Θ = ℝ`: all
standing hypotheses hold and `(0, drfitOptimalWeights id 1 0 1 0)` is a feasible global
minimizer of both the full and collapsed DRFit objectives. -/
theorem exists_isMinOn_drfitFullObjective_fin2 :
    let y : Fin 2 → Fin 2 := id
    let ρ : Fin 2 → ℝ := fun _ ↦ 1
    let L : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
    ∃ θ₀ : ℝ, ∃ ω₀ : Fin 2 → ℝ,
      (∀ k : Fin 2, (classSupport y k).Nonempty) ∧
      IsClassWeightConstraint y ρ ω₀ ∧
      IsMinOn (fun p : ℝ × (Fin 2 → ℝ) ↦ drfitFullObjective L 1 1 p.1 p.2)
        {p | IsClassWeightConstraint y ρ p.2} (θ₀, ω₀) ∧
      IsMinOn (drfitCollapsedLoss y ρ L 1 1) Set.univ θ₀ ∧
      ω₀ = drfitOptimalWeights y ρ L 1 θ₀ := by
  let y : Fin 2 → Fin 2 := id
  let ρ : Fin 2 → ℝ := fun _ ↦ 1
  let L : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
  have hα : (0 : ℝ) < 1 := one_pos
  have hρ : ∀ k : Fin 2, 0 < ρ k := fun _ ↦ one_pos
  have hne : ∀ k : Fin 2, (classSupport y k).Nonempty := classSupport_id_fin2_nonempty
  have hθ₀ : IsMinOn (drfitCollapsedLoss y ρ L 1 1) Set.univ (0 : ℝ) := by
    rw [isMinOn_iff]
    intro θ _
    rw [drfitCollapsedLoss_def, drfitCollapsedLoss_def]
    have hsq : (0 : ℝ) ≤ ‖θ‖ ^ 2 := sq_nonneg ‖θ‖
    have hnorm0 : ‖(0 : ℝ)‖ ^ 2 = 0 := by simp
    rw [hnorm0]
    linarith
  obtain ⟨hfeas, hmin⟩ :=
    (isMinOn_drfitFullObjective_iff L 1 (0 : ℝ) (drfitOptimalWeights y ρ L 1 0)
      hα hρ hne).mpr ⟨hθ₀, rfl⟩
  exact ⟨0, drfitOptimalWeights y ρ L 1 0, hne, hfeas, hmin, hθ₀, rfl⟩

/-- Non-tautology separation witness on `Fin 2`: the zero weight vector violates
`IsClassWeightConstraint` when `y = id` and `ρ = 1`. -/
theorem not_isClassWeightConstraint_zero_fin2 :
    ¬ IsClassWeightConstraint (id : Fin 2 → Fin 2) (fun _ ↦ (1 : ℝ)) 0 := by
  rw [isClassWeightConstraint_iff]
  rintro ⟨_, hsum⟩
  have hsum0 := hsum 0
  have hpos : (0 : ℝ) < ((classSupport (id : Fin 2 → Fin 2) 0).card : ℝ) :=
    Nat.cast_pos.mpr (classSupport_id_fin2_nonempty 0).card_pos
  simp only [Pi.zero_apply, Finset.sum_const_zero, one_mul] at hsum0
  linarith

end Witnesses

section AlgoWeightUpdateInvariants

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- Every updated observation weight produced by `drfitAlgoWeightUpdate` is nonnegative whenever
all incoming weights `ω i` and class multipliers `ρ k` are nonnegative. -/
theorem drfitAlgoWeightUpdate_nonneg (S : Finset ι) (y : ι → κ) {ρ : κ → ℝ}
    (losses gradG : ι → ℝ) (α β : ℝ) {ω : ι → ℝ}
    (hω : ∀ i, 0 ≤ ω i) (hρ : ∀ k, 0 ≤ ρ k) (i : ι) :
    0 ≤ drfitAlgoWeightUpdate S y ρ losses gradG α β ω i := by
  rw [drfitAlgoWeightUpdate_def]
  by_cases hi : i ∈ S
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
    dsimp only
    set clipped : ι → ℝ := fun j ↦ max 0 (ω j - β * (losses j + α * gradG j))
    set batchClass : Finset ι := S.filter fun j ↦ y j = y i
    set meanW : ℝ := (∑ j ∈ batchClass, clipped j) / (batchClass.card : ℝ)
    change 0 ≤ if meanW = 0 then ρ (y i) else (ρ (y i) / meanW) * clipped i
    by_cases hmean : meanW = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmean h]
      exact hρ (y i)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmean]
      have hclip : ∀ j, 0 ≤ clipped j := fun j ↦ le_max_left 0 _
      have hmean_nonneg : 0 ≤ meanW :=
        div_nonneg (Finset.sum_nonneg fun j _ ↦ hclip j) (Nat.cast_nonneg _)
      exact mul_nonneg (div_nonneg (hρ (y i)) hmean_nonneg) (hclip i)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
    exact hω i

/-- For every class `k` present in a batch `S`, the sum of updated weights over the batch slice
`S.filter (fun j ↦ y j = k)` equals `ρ k` times the slice cardinality. -/
theorem sum_drfitAlgoWeightUpdate_batchClass (S : Finset ι) (y : ι → κ) (ρ : κ → ℝ)
    (losses gradG : ι → ℝ) (α β : ℝ) (ω : ι → ℝ)
    {k : κ} (hk : (S.filter fun j ↦ y j = k).Nonempty) :
    ∑ i ∈ S.filter (fun j ↦ y j = k),
        drfitAlgoWeightUpdate S y ρ losses gradG α β ω i =
      ρ k * ((S.filter (fun j ↦ y j = k)).card : ℝ) := by
  set Bk : Finset ι := S.filter fun j ↦ y j = k
  set clipped : ι → ℝ := fun j ↦ max 0 (ω j - β * (losses j + α * gradG j))
  set meanBk : ℝ := (∑ j ∈ Bk, clipped j) / (Bk.card : ℝ)
  have hcard_ne : (Bk.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.card_pos.ne'
  by_cases hmean : meanBk = 0
  · have hterm :
        ∀ i ∈ Bk, drfitAlgoWeightUpdate S y ρ losses gradG α β ω i = ρ k := by
      intro i hi
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have hyi : y i = k := (Finset.mem_filter.mp hi).2
      rw [drfitAlgoWeightUpdate_def, ite_eq_left_iff.mpr fun h ↦ absurd hiS h]
      dsimp only
      rw [hyi]
      change (if meanBk = 0 then ρ k else (ρ k / meanBk) * clipped i) = ρ k
      exact ite_eq_left_iff.mpr fun h ↦ absurd hmean h
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_comm]
  · have hterm :
        ∀ i ∈ Bk,
          drfitAlgoWeightUpdate S y ρ losses gradG α β ω i = (ρ k / meanBk) * clipped i := by
      intro i hi
      have hiS : i ∈ S := (Finset.mem_filter.mp hi).1
      have hyi : y i = k := (Finset.mem_filter.mp hi).2
      rw [drfitAlgoWeightUpdate_def, ite_eq_left_iff.mpr fun h ↦ absurd hiS h]
      dsimp only
      rw [hyi]
      change (if meanBk = 0 then ρ k else (ρ k / meanBk) * clipped i) =
        (ρ k / meanBk) * clipped i
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hmean
    have hsum_clip : ∑ j ∈ Bk, clipped j = meanBk * (Bk.card : ℝ) := by
      simp only [meanBk]
      rw [div_mul_cancel₀ _ hcard_ne]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_clip, ← mul_assoc,
      div_mul_cancel₀ _ hmean]

/-- For every class `k` present in a batch `S`, the average of the updated weights over
`S.filter (fun j ↦ y j = k)` equals `ρ k`. -/
theorem mean_drfitAlgoWeightUpdate_batchClass (S : Finset ι) (y : ι → κ) (ρ : κ → ℝ)
    (losses gradG : ι → ℝ) (α β : ℝ) (ω : ι → ℝ)
    {k : κ} (hk : (S.filter fun j ↦ y j = k).Nonempty) :
    (∑ i ∈ S.filter (fun j ↦ y j = k),
        drfitAlgoWeightUpdate S y ρ losses gradG α β ω i) /
      ((S.filter (fun j ↦ y j = k)).card : ℝ) = ρ k := by
  have hcard_ne : ((S.filter (fun j ↦ y j = k)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hk.card_pos.ne'
  rw [sum_drfitAlgoWeightUpdate_batchClass S y ρ losses gradG α β ω hk,
    mul_div_cancel_right₀ _ hcard_ne]

end AlgoWeightUpdateInvariants

end Papers.arxiv_2112_08102
