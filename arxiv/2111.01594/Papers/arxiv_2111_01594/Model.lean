module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Allmeier, Nicolas Gast, "Mean
   Field and Refined Mean Field Approximations for Heterogeneous Systems: It Works!",
   arXiv:2111.01594 (v1), https://arxiv.org/abs/2111.01594. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.InteractingParticleSystem.JumpGenerator
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Papers.arxiv_2111_01594.StateSpace

/-!
# Heterogeneous Population Interaction Model, CTMC Semigroup, Drift, and Moment Tensors

Formalization of the heterogeneous population model from Section 3,
Section 4.1, Section 4.2,
Section 6.1, Appendix B.1, and
Appendix B.2 of Allmeier and Gast (`arXiv:2111.01594v1`).

## Main declarations

* `Papers.arxiv_2111_01594.HeterogeneousPopulation`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.IsRateBounded`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.ofPairwise`: $n$-object heterogeneous
  population model with interactions up to order $d_{\max}$ and its pairwise specialization.
* `Papers.arxiv_2111_01594.HeterogeneousPopulation.configRate`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.transitionProb`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.ctmcExpect`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.expectedState`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.objectStateProb`: continuous-time Markov chain
  transition kernel, stochastic matrix semigroup, expectation semigroup, and marginal state
  probabilities $\mathbb{P}(S_k^{(n)}(t) = s) = \mathbb{E}[X_{(k,s)}^{(n)}(t)]$.
* `Papers.arxiv_2111_01594.HeterogeneousPopulation.drift`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.covTensor`,
  `Papers.arxiv_2111_01594.HeterogeneousPopulation.thirdMomentTensor`: drift vector field
  $f^{(n)}$, second-moment covariance rate tensor $Q^{(n)}$, and third-moment tensor $R^{(n)}$.

## Formalization Notes

* Equations `\eqref{eq:drift}` (`draft.tex:469–470`) and `\eqref{eq:drift_apx}`
  (`draft.tex:1067–1068`) print swapped partner-state subscripts in the pairwise ($d = 2$) sum;
  `HeterogeneousPopulation.drift` is defined directly from the transition channels so that
  $\sum_{\mathbf{x}'} K_{\mathbf{x}, \mathbf{x}'}(\mathbf{x}' - \mathbf{x}) = f^{(n)}(\mathbf{x})$
  holds identically on $\mathcal{X}^{(n)}$. See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_01594

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Matrix Topology

/-! ### 1. Heterogeneous Population Interaction Model and CTMC Semigroup -/

/-- An $n$-object heterogeneous population model on state space `S` with simultaneous interactions
of up to `dMax` distinct objects (Section 3.1). -/
@[ext]
structure HeterogeneousPopulation (n : ℕ) (S : Type*) (dMax : ℕ) where
  /-- Transition rate parameter
  $r^{(n)}_{k_1, \dots, k_d, (s_1, \dots, s_d) \to (s_1', \dots, s_d')}$ for $d$-object
  interactions (Section 3.1). -/
  rate : (d : ℕ) → (Fin d → Fin n) → (Fin d → S) → (Fin d → S) → ℝ
  /-- All transition rate parameters are nonnegative. -/
  rate_nonneg : ∀ d κ s s', 0 ≤ rate d κ s s'
  /-- Zero-object ($d = 0$) interactions vanish. -/
  rate_zero_arity : ∀ κ s s', rate 0 κ s s' = 0
  /-- Interactions involving more than `dMax` objects vanish ($d \le d_{\max}$, Section 3.1). -/
  rate_gt_dMax : ∀ ⦃d : ℕ⦄, dMax < d → ∀ κ s s', rate d κ s s' = 0
  /-- Interacting object tuples consist of pairwise distinct objects (Section 3.1). -/
  rate_of_not_injective : ∀ ⦃d : ℕ⦄ ⦃κ : Fin d → Fin n⦄, ¬ Function.Injective κ →
    ∀ s s', rate d κ s s' = 0
  /-- Self-transitions $\mathbf{s}' = \mathbf{s}$ have zero rate (Section 3.1). -/
  rate_diag_zero : ∀ d κ s, rate d κ s s = 0
  /-- Permutation invariance
  $r_{\mathbf{k}, \mathbf{s} \to \mathbf{s}'} =
  r_{\mathbf{k} \circ \sigma, \mathbf{s} \circ \sigma \to \mathbf{s}' \circ \sigma}$
  (Section 3.1). -/
  rate_perm : ∀ ⦃d : ℕ⦄ (σ : Equiv.Perm (Fin d)) (κ : Fin d → Fin n) (s s' : Fin d → S),
    rate d (κ ∘ σ) (s ∘ σ) (s' ∘ σ) = rate d κ s s'

namespace HeterogeneousPopulation

variable {n : ℕ} {S : Type*} {dMax : ℕ}

/-- Uniform rate bound $r^{(n)}_{k_1, \dots, k_d, \mathbf{s} \to \mathbf{s}'} \le \bar{r}$
(`\label{eq:bound:r}`, Section 4.2). -/
def IsRateBounded (M : HeterogeneousPopulation n S dMax) (rBar : ℝ) : Prop :=
  ∀ d κ s s', M.rate d κ s s' ≤ rBar

/-- Definitional expansion of `IsRateBounded`. -/
theorem isRateBounded_def (M : HeterogeneousPopulation n S dMax) (rBar : ℝ) :
    M.IsRateBounded rBar = (∀ d κ s s', M.rate d κ s s' ≤ rBar) := rfl

@[simp, grind =] theorem isRateBounded_iff {M : HeterogeneousPopulation n S dMax} {rBar : ℝ} :
    M.IsRateBounded rBar ↔ ∀ d κ s s', M.rate d κ s s' ≤ rBar := Iff.rfl

/-- Arity-dispatched rate function assembling unilateral rates `r₁` (`d = 1`) and pairwise rates
`r₂` (`d = 2`) with zero rates for all other arities (Section 3.1). -/
def pairwiseRate (r₁ : Fin n → S → S → ℝ)
    (r₂ : Fin n → Fin n → S → S → S → S → ℝ) :
    (d : ℕ) → (Fin d → Fin n) → (Fin d → S) → (Fin d → S) → ℝ
  | 0 => fun _ _ _ ↦ 0
  | 1 => fun κ s s' ↦ r₁ (κ 0) (s 0) (s' 0)
  | 2 => fun κ s s' ↦ r₂ (κ 0) (κ 1) (s 0) (s 1) (s' 0) (s' 1)
  | _ + 3 => fun _ _ _ ↦ 0

/-- Constructor for a pairwise heterogeneous population model ($d_{\max} = 2$) from unilateral
transition rates $r_1(k, s, s')$ and pairwise interaction rates
$r_2(k_1, k_2, s_1, s_2, s_1', s_2')$ (Section 3.1 & Section 3.2). -/
def ofPairwise
    (r₁ : Fin n → S → S → ℝ)
    (r₂ : Fin n → Fin n → S → S → S → S → ℝ)
    (hr₁_nonneg : ∀ k s s', 0 ≤ r₁ k s s')
    (hr₁_diag : ∀ k s, r₁ k s s = 0)
    (hr₂_nonneg : ∀ k₁ k₂ s₁ s₂ s₁' s₂', 0 ≤ r₂ k₁ k₂ s₁ s₂ s₁' s₂')
    (hr₂_diag_obj : ∀ k s₁ s₂ s₁' s₂', r₂ k k s₁ s₂ s₁' s₂' = 0)
    (hr₂_diag_state : ∀ k₁ k₂ s₁ s₂, r₂ k₁ k₂ s₁ s₂ s₁ s₂ = 0)
    (hr₂_symm : ∀ k₁ k₂ s₁ s₂ s₁' s₂',
      r₂ k₂ k₁ s₂ s₁ s₂' s₁' = r₂ k₁ k₂ s₁ s₂ s₁' s₂') :
    HeterogeneousPopulation n S 2 where
  rate := pairwiseRate r₁ r₂
  rate_nonneg
    | 0, _, _, _ => le_rfl
    | 1, κ, s, s' => hr₁_nonneg (κ 0) (s 0) (s' 0)
    | 2, κ, s, s' => hr₂_nonneg (κ 0) (κ 1) (s 0) (s 1) (s' 0) (s' 1)
    | _ + 3, _, _, _ => le_rfl
  rate_zero_arity _ _ _ := rfl
  rate_gt_dMax
    | _ + 3, _, _, _, _ => rfl
  rate_of_not_injective
    | 0, _, _, _, _ => rfl
    | 1, _, hκ, _, _ => absurd (fun i j _ ↦ Subsingleton.elim i j) hκ
    | 2, κ, hκ, s, s' => by
        have heq : κ 0 = κ 1 := by
          by_contra hne
          apply hκ
          intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · exact absurd hij hne
          · exact absurd hij.symm hne
          · rfl
        dsimp [pairwiseRate]
        rw [heq]
        exact hr₂_diag_obj (κ 1) (s 0) (s 1) (s' 0) (s' 1)
    | _ + 3, _, _, _, _ => rfl
  rate_diag_zero
    | 0, _, _ => rfl
    | 1, κ, s => hr₁_diag (κ 0) (s 0)
    | 2, κ, s => hr₂_diag_state (κ 0) (κ 1) (s 0) (s 1)
    | _ + 3, _, _ => rfl
  rate_perm := by
    intro d σ κ s s'
    match d with
    | 0 => rfl
    | 1 =>
      have h0 : σ 0 = 0 := Subsingleton.elim _ _
      dsimp [pairwiseRate]
      rw [h0]
    | 2 =>
      have h0_cases : σ 0 = 0 ∨ σ 0 = 1 := by
        generalize σ 0 = x; fin_cases x <;> simp
      have h1_cases : σ 1 = 0 ∨ σ 1 = 1 := by
        generalize σ 1 = x; fin_cases x <;> simp
      have hne01 : σ 0 ≠ σ 1 := fun h ↦ by simpa using σ.injective h
      rcases h0_cases with h0 | h0 <;> rcases h1_cases with h1 | h1
      · exact absurd (h0.trans h1.symm) hne01
      · dsimp [pairwiseRate]
        rw [h0, h1]
      · dsimp [pairwiseRate]
        rw [h0, h1]
        exact hr₂_symm (κ 0) (κ 1) (s 0) (s 1) (s' 0) (s' 1)
      · exact absurd (h0.trans h1.symm) hne01
    | _ + 3 => rfl

/-- Unilateral rate evaluation for `ofPairwise`. -/
@[simp] theorem ofPairwise_rate_one
    (r₁ : Fin n → S → S → ℝ) (r₂ : Fin n → Fin n → S → S → S → S → ℝ)
    (hr₁_nonneg : ∀ k s s', 0 ≤ r₁ k s s')
    (hr₁_diag : ∀ k s, r₁ k s s = 0)
    (hr₂_nonneg : ∀ k₁ k₂ s₁ s₂ s₁' s₂', 0 ≤ r₂ k₁ k₂ s₁ s₂ s₁' s₂')
    (hr₂_diag_obj : ∀ k s₁ s₂ s₁' s₂', r₂ k k s₁ s₂ s₁' s₂' = 0)
    (hr₂_diag_state : ∀ k₁ k₂ s₁ s₂, r₂ k₁ k₂ s₁ s₂ s₁ s₂ = 0)
    (hr₂_symm : ∀ k₁ k₂ s₁ s₂ s₁' s₂',
      r₂ k₂ k₁ s₂ s₁ s₂' s₁' = r₂ k₁ k₂ s₁ s₂ s₁' s₂')
    (κ : Fin 1 → Fin n) (s s' : Fin 1 → S) :
    (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state hr₂_symm).rate
      1 κ s s' = r₁ (κ 0) (s 0) (s' 0) := rfl

/-- Pairwise rate evaluation for `ofPairwise`. -/
@[simp] theorem ofPairwise_rate_two
    (r₁ : Fin n → S → S → ℝ) (r₂ : Fin n → Fin n → S → S → S → S → ℝ)
    (hr₁_nonneg : ∀ k s s', 0 ≤ r₁ k s s')
    (hr₁_diag : ∀ k s, r₁ k s s = 0)
    (hr₂_nonneg : ∀ k₁ k₂ s₁ s₂ s₁' s₂', 0 ≤ r₂ k₁ k₂ s₁ s₂ s₁' s₂')
    (hr₂_diag_obj : ∀ k s₁ s₂ s₁' s₂', r₂ k k s₁ s₂ s₁' s₂' = 0)
    (hr₂_diag_state : ∀ k₁ k₂ s₁ s₂, r₂ k₁ k₂ s₁ s₂ s₁ s₂ = 0)
    (hr₂_symm : ∀ k₁ k₂ s₁ s₂ s₁' s₂',
      r₂ k₂ k₁ s₂ s₁ s₂' s₁' = r₂ k₁ k₂ s₁ s₂ s₁' s₂')
    (κ : Fin 2 → Fin n) (s s' : Fin 2 → S) :
    (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state hr₂_symm).rate
      2 κ s s' = r₂ (κ 0) (κ 1) (s 0) (s 1) (s' 0) (s' 1) := rfl

/-- `ofPairwise` satisfies `IsRateBounded rBar` whenever `r₁ ≤ rBar`, `r₂ ≤ rBar`, and
`0 ≤ rBar`. -/
theorem isRateBounded_ofPairwise
    {r₁ : Fin n → S → S → ℝ} {r₂ : Fin n → Fin n → S → S → S → S → ℝ}
    (hr₁_nonneg : ∀ k s s', 0 ≤ r₁ k s s')
    (hr₁_diag : ∀ k s, r₁ k s s = 0)
    (hr₂_nonneg : ∀ k₁ k₂ s₁ s₂ s₁' s₂', 0 ≤ r₂ k₁ k₂ s₁ s₂ s₁' s₂')
    (hr₂_diag_obj : ∀ k s₁ s₂ s₁' s₂', r₂ k k s₁ s₂ s₁' s₂' = 0)
    (hr₂_diag_state : ∀ k₁ k₂ s₁ s₂, r₂ k₁ k₂ s₁ s₂ s₁ s₂ = 0)
    (hr₂_symm : ∀ k₁ k₂ s₁ s₂ s₁' s₂',
      r₂ k₂ k₁ s₂ s₁ s₂' s₁' = r₂ k₁ k₂ s₁ s₂ s₁' s₂')
    {rBar : ℝ} (hrBar : 0 ≤ rBar)
    (hb₁ : ∀ k s s', r₁ k s s' ≤ rBar)
    (hb₂ : ∀ k₁ k₂ s₁ s₂ s₁' s₂', r₂ k₁ k₂ s₁ s₂ s₁' s₂' ≤ rBar) :
    (ofPairwise r₁ r₂ hr₁_nonneg hr₁_diag hr₂_nonneg hr₂_diag_obj hr₂_diag_state
      hr₂_symm).IsRateBounded rBar := by
  intro d κ s s'
  match d with
  | 0 => exact hrBar
  | 1 => exact hb₁ (κ 0) (s 0) (s' 0)
  | 2 => exact hb₂ (κ 0) (κ 1) (s 0) (s 1) (s' 0) (s' 1)
  | _ + 3 => exact hrBar

/-- Transition flux
$\frac{1}{d n^{d-1}} r^{(n)}_{\kappa, s \to s'} \prod_{a=1}^d x_{(\kappa_a, s_a)}$
of an interaction channel $(\kappa, s, s')$ at state vector $x$. -/
def channelFlux (M : HeterogeneousPopulation n S dMax) {d : ℕ}
    (κ : Fin d → Fin n) (s s' : Fin d → S) (x : Fin n × S → ℝ) : ℝ :=
  (1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * ∏ a : Fin d, x (κ a, s a)

/-- Definitional expansion of `channelFlux`. -/
theorem channelFlux_def (M : HeterogeneousPopulation n S dMax) {d : ℕ}
    (κ : Fin d → Fin n) (s s' : Fin d → S) (x : Fin n × S → ℝ) :
    M.channelFlux κ s s' x =
      (1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s' * ∏ a : Fin d, x (κ a, s a) := rfl

/-- Permutation invariance of `channelFlux`. -/
theorem channelFlux_perm (M : HeterogeneousPopulation n S dMax) {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (κ : Fin d → Fin n) (s s' : Fin d → S) (x : Fin n × S → ℝ) :
    M.channelFlux (κ ∘ σ) (s ∘ σ) (s' ∘ σ) x = M.channelFlux κ s s' x := by
  rw [channelFlux_def, channelFlux_def, M.rate_perm σ κ s s']
  congr 1
  exact Equiv.prod_comp σ fun a ↦ x (κ a, s a)

/-- Nonnegativity of `channelFlux` on nonnegative vectors $x$. -/
theorem channelFlux_nonneg (M : HeterogeneousPopulation n S dMax) {d : ℕ}
    (κ : Fin d → Fin n) (s s' : Fin d → S) {x : Fin n × S → ℝ} (hx : ∀ p, 0 ≤ x p) :
    0 ≤ M.channelFlux κ s s' x := by
  rw [channelFlux_def]
  exact mul_nonneg (mul_nonneg (by positivity) (M.rate_nonneg d κ s s'))
    (Finset.prod_nonneg fun a _ ↦ hx (κ a, s a))

/-- Evaluation of `channelFlux` on a binary state `binaryState cfg`. -/
theorem channelFlux_binaryState [DecidableEq S] (M : HeterogeneousPopulation n S dMax) {d : ℕ}
    (κ : Fin d → Fin n) (s s' : Fin d → S) (cfg : Fin n → S) :
    M.channelFlux κ s s' (binaryState cfg) =
      if ∀ a, cfg (κ a) = s a then
        (1 / ((d : ℝ) * (n : ℝ) ^ (d - 1))) * M.rate d κ s s'
      else 0 := by
  rw [channelFlux_def]
  split_ifs with h
  · have hprod : (∏ a : Fin d, binaryState cfg (κ a, s a)) = 1 :=
      Finset.prod_eq_one fun a _ ↦ by simp [h a]
    rw [hprod, mul_one]
  · push Not at h
    rcases h with ⟨a₀, ha₀⟩
    have hprod : (∏ a : Fin d, binaryState cfg (κ a, s a)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
    rw [hprod, mul_zero]

/-- Off-diagonal configuration transition rate kernel $K^{(n)}_{\mathrm{cfg}, \mathrm{cfg}'}$ of the
finite-state continuous-time Markov chain $\mathbf{S}^{(n)}(t)$ (Section 3.1 & Section 6.1). -/
def configRate [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg cfg' : Fin n → S) : ℝ :=
  if cfg = cfg' then 0
  else ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
    if updateTuple cfg κ s' = cfg' then M.channelFlux κ s s' (binaryState cfg) else 0

/-- Definitional expansion of `configRate`. -/
theorem configRate_def [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg cfg' : Fin n → S) :
    M.configRate cfg cfg' =
      if cfg = cfg' then 0
      else ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        if updateTuple cfg κ s' = cfg' then M.channelFlux κ s s' (binaryState cfg) else 0 := rfl

@[simp, grind =] theorem configRate_diag [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg : Fin n → S) :
    M.configRate cfg cfg = 0 := by simp [configRate]

/-- Pointwise nonnegativity of `configRate`. -/
theorem configRate_nonneg [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg cfg' : Fin n → S) :
    0 ≤ M.configRate cfg cfg' := by
  rw [configRate_def]
  split_ifs
  · exact le_rfl
  · refine Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun κ _ ↦
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ ?_
    split_ifs
    · exact M.channelFlux_nonneg κ s s' (binaryState_nonneg cfg)
    · exact le_rfl

/-- `M.configRate` has nonnegative off-diagonal entries (`ProbabilityTheory.HasNonnegOffDiag`). -/
theorem hasNonnegOffDiag_configRate [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) :
    HasNonnegOffDiag M.configRate :=
  hasNonnegOffDiag_of_nonneg M.configRate_nonneg

/-- `jumpRateMatrix M.configRate` is a conservative Markov generator
(`Matrix.IsMarkovGenerator`). -/
theorem isMarkovGenerator_jumpRateMatrix_configRate [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) :
    (jumpRateMatrix M.configRate).IsMarkovGenerator :=
  (Matrix.isMarkovGenerator_jumpRateMatrix_iff M.configRate).mpr M.hasNonnegOffDiag_configRate

/-- Master channel expansion for `jumpGenerator M.configRate` acting on any observable of the
binary state `G ∘ binaryState` (Section 3.2 & Section 6.1). -/
theorem jumpGenerator_comp_binaryState [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (G : (Fin n × S → ℝ) → ℝ) (cfg : Fin n → S) :
    jumpGenerator M.configRate (fun c ↦ G (binaryState c)) cfg =
      ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' (binaryState cfg) *
          (G (binaryState cfg + channelDisp κ s s') - G (binaryState cfg)) := by
  rw [jumpGenerator_apply]
  have hcfg : ∀ cfg' : Fin n → S,
      M.configRate cfg cfg' * (G (binaryState cfg') - G (binaryState cfg)) =
        ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
          if updateTuple cfg κ s' = cfg' then
            M.channelFlux κ s s' (binaryState cfg) *
              (G (binaryState cfg') - G (binaryState cfg))
          else 0 := fun cfg' ↦ by
    by_cases h : cfg = cfg'
    · subst h; simp
    · rw [configRate_def]
      simp only [h, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun κ _ ↦
        Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
      split_ifs <;> ring
  simp_rw [hcfg]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hκ : Function.Injective κ
  · by_cases hs : ∀ a, cfg (κ a) = s a
    · rw [binaryState_updateTuple cfg hκ hs s']
    · rw [M.channelFlux_binaryState]
      simp [hs]
  · have hr0 : M.rate d κ s s' = 0 := M.rate_of_not_injective hκ s s'
    simp [channelFlux, hr0]

/-- Continuous-time Markov chain transition probability matrix
$P_t(\mathrm{cfg}_0, \mathrm{cfg}') = (\exp(t Q))_{\mathrm{cfg}_0, \mathrm{cfg}'}$ (Section 3.1). -/
def transitionProb [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (cfg' : Fin n → S) : ℝ :=
  NormedSpace.exp (t • jumpRateMatrix M.configRate) cfg₀ cfg'

/-- Definitional expansion of `transitionProb`. -/
theorem transitionProb_def [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (cfg' : Fin n → S) :
    M.transitionProb cfg₀ t cfg' = NormedSpace.exp (t • jumpRateMatrix M.configRate) cfg₀ cfg' :=
  rfl

/-- Nonnegativity of `transitionProb` for $t \ge 0$. -/
theorem transitionProb_nonneg [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t)
    (cfg' : Fin n → S) :
    0 ≤ M.transitionProb cfg₀ t cfg' :=
  (Matrix.isStochasticMatrix_exp_smul M.isMarkovGenerator_jumpRateMatrix_configRate ht).nonneg
    cfg₀ cfg'

/-- Row normalization $\sum_{\mathrm{cfg}'} P_t(\mathrm{cfg}_0, \mathrm{cfg}') = 1$ for
$t \ge 0$. -/
theorem sum_transitionProb_eq_one [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t) :
    ∑ cfg' : Fin n → S, M.transitionProb cfg₀ t cfg' = 1 :=
  (Matrix.isStochasticMatrix_exp_smul M.isMarkovGenerator_jumpRateMatrix_configRate ht).row_sum
    cfg₀

/-- Conditional expectation
$\mathbb{E}[g(\mathbf{S}^{(n)}(t)) \mid \mathbf{S}^{(n)}(0) = \mathrm{cfg}_0]$ under the
continuous-time Markov chain semigroup `ProbabilityTheory.jumpSemigroup`. -/
def ctmcExpect [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ)
    (g : (Fin n → S) → ℝ) : ℝ :=
  jumpSemigroup M.configRate t g cfg₀

/-- Definitional expansion of `ctmcExpect`. -/
theorem ctmcExpect_def [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ)
    (g : (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t g = jumpSemigroup M.configRate t g cfg₀ := rfl

@[simp] theorem ctmcExpect_zero [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (g : (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ 0 g = g cfg₀ := by
  simp [ctmcExpect]

@[simp] theorem ctmcExpect_const [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (c : ℝ) :
    M.ctmcExpect cfg₀ t (fun _ ↦ c) = c := by
  simp [ctmcExpect]

theorem ctmcExpect_add [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ)
    (f g : (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t (f + g) = M.ctmcExpect cfg₀ t f + M.ctmcExpect cfg₀ t g := by
  simp [ctmcExpect, map_add]

theorem ctmcExpect_sub [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ)
    (f g : (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t (f - g) = M.ctmcExpect cfg₀ t f - M.ctmcExpect cfg₀ t g := by
  simp [ctmcExpect, map_sub]

theorem ctmcExpect_smul [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (c : ℝ)
    (g : (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t (c • g) = c * M.ctmcExpect cfg₀ t g := by
  simp [ctmcExpect, map_smul]

theorem abs_ctmcExpect_le [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) {t C : ℝ} (ht : 0 ≤ t)
    {g : (Fin n → S) → ℝ} (hg : ∀ c, |g c| ≤ C) :
    |M.ctmcExpect cfg₀ t g| ≤ C :=
  abs_jumpSemigroup_le M.hasNonnegOffDiag_configRate ht hg cfg₀

theorem continuous_ctmcExpect [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (g : (Fin n → S) → ℝ) :
    Continuous (fun t ↦ M.ctmcExpect cfg₀ t g) :=
  continuous_jumpSemigroup_eval M.configRate g cfg₀

/-- `ctmcExpect` agrees with summing against the matrix exponential `transitionProb`. -/
theorem ctmcExpect_eq_sum_transitionProb [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ)
    (g : (Fin n → S) → ℝ) :
    M.ctmcExpect cfg₀ t g = ∑ cfg' : Fin n → S, M.transitionProb cfg₀ t cfg' * g cfg' := by
  have h := congrFun (Matrix.exp_smul_jumpRateMatrix_mulVec M.configRate t g) cfg₀
  simpa [ctmcExpect, transitionProb, Matrix.mulVec, dotProduct] using h.symm

/-- Expected binary state vector $\mathbb{E}[\mathbf{X}^{(n)}(t)]$ starting from initial
configuration `cfg₀` (Section 4.2). -/
def expectedState [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) : Fin n × S → ℝ :=
  fun p ↦ M.ctmcExpect cfg₀ t (fun cfg ↦ binaryState cfg p)

/-- Definitional expansion of `expectedState`. -/
theorem expectedState_def [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) :
    M.expectedState cfg₀ t = fun p ↦ M.ctmcExpect cfg₀ t (fun cfg ↦ binaryState cfg p) := rfl

@[simp, grind =] theorem expectedState_apply [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (p : Fin n × S) :
    M.expectedState cfg₀ t p = M.ctmcExpect cfg₀ t (fun cfg ↦ binaryState cfg p) := rfl

/-- Marginal probability $\mathbb{P}(S_k^{(n)}(t) = s \mid \mathbf{S}^{(n)}(0) = \mathrm{cfg}_0)$
computed by summing the transition probability distribution over
$\{\mathrm{cfg}' \mid \mathrm{cfg}'_k = s\}$ (Section 4.2). -/
def objectStateProb [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (k : Fin n) (s : S) : ℝ :=
  ∑ cfg' : Fin n → S, if cfg' k = s then M.transitionProb cfg₀ t cfg' else 0

/-- Definitional expansion of `objectStateProb`. -/
theorem objectStateProb_def [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (k : Fin n) (s : S) :
    M.objectStateProb cfg₀ t k s =
      ∑ cfg' : Fin n → S, if cfg' k = s then M.transitionProb cfg₀ t cfg' else 0 := rfl

/-- Fundamental identity $\mathbb{P}(S_k^{(n)}(t) = s) = \mathbb{E}[X_{(k, s)}^{(n)}(t)]$
(first equality in Equation `\ref{eq:MF_theorem}`). -/
theorem objectStateProb_eq_expectedState [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) (t : ℝ) (k : Fin n) (s : S) :
    M.objectStateProb cfg₀ t k s = M.expectedState cfg₀ t (k, s) := by
  rw [expectedState_apply, ctmcExpect_eq_sum_transitionProb, objectStateProb_def]
  refine Finset.sum_congr rfl fun cfg' _ ↦ ?_
  rw [binaryState_apply]; split_ifs <;> ring

/-- Nonnegativity $0 \le \mathbb{P}(S_k^{(n)}(t) = s)$ for $t \ge 0$. -/
theorem objectStateProb_nonneg [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin n) (s : S) :
    0 ≤ M.objectStateProb cfg₀ t k s := by
  rw [objectStateProb_def]
  refine Finset.sum_nonneg fun cfg' _ ↦ ?_
  split_ifs
  · exact M.transitionProb_nonneg cfg₀ ht cfg'
  · exact le_rfl

/-- Probability normalization $\sum_{s \in \mathcal{S}} \mathbb{P}(S_k^{(n)}(t) = s) = 1$ for
$t \ge 0$. -/
theorem sum_objectStateProb_eq_one [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg₀ : Fin n → S) {t : ℝ} (ht : 0 ≤ t) (k : Fin n) :
    ∑ s : S, M.objectStateProb cfg₀ t k s = 1 := by
  simp_rw [objectStateProb_def]
  rw [Finset.sum_comm]
  have hcfg : ∀ cfg' : Fin n → S,
      (∑ s : S, if cfg' k = s then M.transitionProb cfg₀ t cfg' else 0) =
        M.transitionProb cfg₀ t cfg' := fun cfg' ↦ by simp
  simp_rw [hcfg]
  exact M.sum_transitionProb_eq_one cfg₀ ht

/-! ### 2. Drift Vector Field and Moment Rate Tensors $Q^{(n)}$ and $R^{(n)}$ -/

/-- Polynomial drift vector field $f^{(n)} : \mathbb{R}^{n \times |\mathcal{S}|} \to
\mathbb{R}^{n \times |\mathcal{S}|}$ of the heterogeneous population model
(Section 4.1 `\label{eq:drift}` and Appendix B.1 `\label{eq:drift_apx}`). -/
def drift [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) : Fin n × S → ℝ :=
  fun i ↦ ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
    M.channelFlux κ s s' x * channelDisp κ s s' i

/-- Definitional expansion of `drift`. -/
theorem drift_def [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) :
    M.drift x = fun i ↦
      ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' x * channelDisp κ s s' i := rfl

@[simp, grind =] theorem drift_apply [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (i : Fin n × S) :
    M.drift x i = ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
      M.channelFlux κ s s' x * channelDisp κ s s' i := rfl

/-- Exact generator-drift identity
$\sum_{\mathbf{x}' \in \mathcal{X}^{(n)}} K_{\mathbf{x}, \mathbf{x}'}(x'_i - x_i) =
f^{(n)}_i(\mathbf{x})$ on binary states $\mathbf{x} = \mathrm{binaryState}(\mathrm{cfg})$
(Section 4.1 & Section 6.3, line 945). -/
theorem jumpGenerator_coord_eq_drift [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg : Fin n → S) (i : Fin n × S) :
    jumpGenerator M.configRate (fun c ↦ binaryState c i) cfg = M.drift (binaryState cfg) i := by
  simpa [drift_apply] using M.jumpGenerator_comp_binaryState (fun y ↦ y i) cfg

/-- Probability-mass conservation $\sum_{s \in \mathcal{S}} f^{(n)}_{(k, s)}(x) = 0$ for every
object $k$ and every $x \in \mathbb{R}^{n \times |\mathcal{S}|}$ (Section 4.1). -/
theorem sum_drift_state_eq_zero [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (k : Fin n) :
    ∑ s₀ : S, M.drift x (k, s₀) = 0 := by
  simp_rw [drift_apply]
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun κ _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun s' _ ↦ ?_
  rw [← Finset.mul_sum, sum_channelDisp_state, mul_zero]

/-- Inward-pointing boundary property: whenever $x \ge 0$ coordinatewise and $x_{(k, s_0)} = 0$,
$f^{(n)}_{(k, s_0)}(x) \ge 0$ (ensuring forward invariance of `simplexHull n S`, Section 4.1). -/
theorem drift_nonneg_of_coord_eq_zero [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) {x : Fin n × S → ℝ} (hx : ∀ p, 0 ≤ x p)
    {k : Fin n} {s₀ : S} (hx0 : x (k, s₀) = 0) :
    0 ≤ M.drift x (k, s₀) := by
  rw [drift_apply]
  refine Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun κ _ ↦
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ ?_
  by_cases hκ : Function.Injective κ
  · by_cases hk : ∃ a, κ a = k
    · rcases hk with ⟨a₀, ha₀⟩
      have hdisp : channelDisp κ s s' (k, s₀) =
          basisVec (κ a₀) (s' a₀) (k, s₀) - basisVec (κ a₀) (s a₀) (k, s₀) := by
        rw [channelDisp_apply]
        refine Finset.sum_eq_single a₀ (fun a _ ha ↦ ?_) (by simp)
        have hne : k ≠ κ a := fun h ↦ ha (hκ (ha₀.trans h)).symm
        simp [Prod.ext_iff, hne]
      by_cases hs₀ : s a₀ = s₀
      · have hflux0 : M.channelFlux κ s s' x = 0 := by
          rw [channelFlux_def]
          have hp0 : (∏ a : Fin d, x (κ a, s a)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ a₀) (by rw [ha₀, hs₀, hx0])
          rw [hp0, mul_zero]
        rw [hflux0, zero_mul]
      · have hdisp_nn : 0 ≤ channelDisp κ s s' (k, s₀) := by
          rw [hdisp, ha₀, basisVec_apply, basisVec_apply]
          have hne : (k, s₀) ≠ (k, s a₀) := fun h ↦ hs₀ (Prod.mk.inj h).2.symm
          simp only [hne, ↓reduceIte, sub_zero]
          split_ifs <;> norm_num
        exact mul_nonneg (M.channelFlux_nonneg κ s s' hx) hdisp_nn
    · push Not at hk
      rw [channelDisp_eq_zero_of_notMem_range s s' (fun ⟨a, ha⟩ ↦ hk a ha), mul_zero]
  · simp [channelFlux, M.rate_of_not_injective hκ s s']

/-- Second-moment covariance rate tensor $Q^{(n)}_{i, j}(x)$ extending
$\sum_{\mathbf{x}' \in \mathcal{X}^{(n)}} K_{\mathbf{x}, \mathbf{x}'}(x'_i - x_i)(x'_j - x_j)$
polynomially to $\mathbb{R}^{n \times |\mathcal{S}|}$ (Appendix B.2 & Appendix E.2). -/
def covTensor [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (i j : Fin n × S) : ℝ :=
  ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
    M.channelFlux κ s s' x * channelDisp κ s s' i * channelDisp κ s s' j

/-- Definitional expansion of `covTensor`. -/
theorem covTensor_def [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (i j : Fin n × S) :
    M.covTensor x i j =
      ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' x * channelDisp κ s s' i * channelDisp κ s s' j := rfl

/-- Symmetry $Q_{i, j}(x) = Q_{j, i}(x)$ of the covariance rate tensor. -/
theorem covTensor_symm [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (i j : Fin n × S) :
    M.covTensor x i j = M.covTensor x j i := by
  simp only [covTensor_def]
  refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun κ _ ↦
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Exact generator representation of `covTensor` on binary states (Appendix B.2, line 1093):
$\sum_{\mathrm{cfg}'} K_{\mathrm{cfg}, \mathrm{cfg}'}(X'_i - X_i)(X'_j - X_j) = Q_{i, j}(X)$. -/
theorem sum_configRate_mul_sq_eq_covTensor [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg : Fin n → S) (i j : Fin n × S) :
    (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
      ((binaryState cfg' i - binaryState cfg i) * (binaryState cfg' j - binaryState cfg j))) =
      M.covTensor (binaryState cfg) i j := by
  let x := binaryState cfg
  let G : (Fin n × S → ℝ) → ℝ := fun y ↦ (y i - x i) * (y j - x j)
  have hgen := M.jumpGenerator_comp_binaryState G cfg
  rw [jumpGenerator_apply] at hgen
  simp only [x, G, sub_self, mul_zero, sub_zero] at hgen
  simpa [covTensor_def, mul_assoc] using hgen

/-- Third-moment rate tensor $R^{(n)}_{i, j, u}(x)$ extending
$\sum_{\mathbf{x}' \in \mathcal{X}^{(n)}}
K_{\mathbf{x}, \mathbf{x}'}(x'_i - x_i)(x'_j - x_j)(x'_u - x_u)$
polynomially to $\mathbb{R}^{n \times |\mathcal{S}|}$ (Appendix E.2, Lemma E.2). -/
def thirdMomentTensor [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (i j u : Fin n × S) : ℝ :=
  ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
    M.channelFlux κ s s' x * channelDisp κ s s' i * channelDisp κ s s' j * channelDisp κ s s' u

/-- Definitional expansion of `thirdMomentTensor`. -/
theorem thirdMomentTensor_def [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (x : Fin n × S → ℝ) (i j u : Fin n × S) :
    M.thirdMomentTensor x i j u =
      ∑ d ∈ Finset.Icc 1 dMax, ∑ κ : Fin d → Fin n, ∑ s : Fin d → S, ∑ s' : Fin d → S,
        M.channelFlux κ s s' x * channelDisp κ s s' i * channelDisp κ s s' j *
          channelDisp κ s s' u := rfl

/-- Exact generator representation of `thirdMomentTensor` on binary states (Appendix E.2):
$\sum_{\mathrm{cfg}'} K_{\mathrm{cfg}, \mathrm{cfg}'}(X'_i - X_i)(X'_j - X_j)(X'_u - X_u) =
R_{i, j, u}(X)$. -/
theorem sum_configRate_mul_cube_eq_thirdMomentTensor [Fintype S] [DecidableEq S]
    (M : HeterogeneousPopulation n S dMax) (cfg : Fin n → S) (i j u : Fin n × S) :
    (∑ cfg' : Fin n → S, M.configRate cfg cfg' *
      ((binaryState cfg' i - binaryState cfg i) * (binaryState cfg' j - binaryState cfg j) *
        (binaryState cfg' u - binaryState cfg u))) =
      M.thirdMomentTensor (binaryState cfg) i j u := by
  let x := binaryState cfg
  let G : (Fin n × S → ℝ) → ℝ := fun y ↦ (y i - x i) * (y j - x j) * (y u - x u)
  have hgen := M.jumpGenerator_comp_binaryState G cfg
  rw [jumpGenerator_apply] at hgen
  simp only [x, G, sub_self, mul_zero, sub_zero] at hgen
  simpa [thirdMomentTensor_def, mul_assoc] using hgen

end HeterogeneousPopulation

end Papers.arxiv_2111_01594
