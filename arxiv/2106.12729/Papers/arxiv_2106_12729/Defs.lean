module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "Finite-Sample Analysis of Off-Policy TD-Learning via
   Generalized Bellman Operators", arXiv:2106.12729 (v1), https://arxiv.org/abs/2106.12729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import PaperLib.Probability.MarkovChain.Unichain
public import PaperLib.Probability.MarkovChain.WeightedLp
public import Mathlib.Analysis.Matrix.Normed

/-!
# Core Definitions for Generalized Off-Policy TD-Learning

Canonical MDP, policy, generalized importance sampling ratio, operator, algorithm, Markov mixing,
and substochastic-matrix definitions for `arXiv:2106.12729v1` (*Finite-Sample Analysis of
Off-Policy TD-Learning via Generalized Bellman Operators*), formulated on shared `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2106_12729.IsRewardFunction`,
  `Papers.arxiv_2106_12729.IsImportanceRatios`,
  `Papers.arxiv_2106_12729.ratioMax`, `Papers.arxiv_2106_12729.ratioMin`,
  `Papers.arxiv_2106_12729.dVec`, `Papers.arxiv_2106_12729.dMat`,
  `Papers.arxiv_2106_12729.dMax`, `Papers.arxiv_2106_12729.dMin`,
  `Papers.arxiv_2106_12729.fSum`: reward and ratio predicates, extrema, diagonal scaling
  $D_c, D_\rho$, and the geometric-sum factor $f(x) = \sum_{i=0}^{n-1} x^i$.
* `Papers.arxiv_2106_12729.inducedPolicy`, `Papers.arxiv_2106_12729.stateActionMatrix`,
  `Papers.arxiv_2106_12729.IsBehaviorErgodic`,
  `Papers.arxiv_2106_12729.behaviorStateStationary`,
  `Papers.arxiv_2106_12729.stateActionStationary`, `Papers.arxiv_2106_12729.kMatSA`,
  `Papers.arxiv_2106_12729.kSAMin`, `Papers.arxiv_2106_12729.omegaModulus`: induced
  policies, behavior Markov chains, stationary distributions $\kappa_S, \kappa_{SA}$, and
  contraction modulus $\omega$.
* `Papers.arxiv_2106_12729.bellmanTargetOp`, `Papers.arxiv_2106_12729.policyQBellmanOp`,
  `Papers.arxiv_2106_12729.valueFunction`,
  `Papers.arxiv_2106_12729.bellmanTargetFixedPoint`,
  `Papers.arxiv_2106_12729.traceOp`, `Papers.arxiv_2106_12729.genBellmanOp`,
  `Papers.arxiv_2106_12729.asyncGenBellmanOp`, `Papers.arxiv_2106_12729.saUpdateOp`,
  `Papers.arxiv_2106_12729.offPolicyTDAlg`: target and generalized Bellman operators
  $\mathcal{H}_\rho, \mathcal{T}_c, \mathcal{B}_{c,\rho}, \tilde{\mathcal{B}}_{c,\rho}$,
  fixed points $Q^\pi, Q^{\pi,\rho}$, and Algorithm 1 iterates.
* `Papers.arxiv_2106_12729.IsSubstochasticWithModulus`,
  `Papers.arxiv_2106_12729.stateMixingTime`, `Papers.arxiv_2106_12729.tauMix`,
  `Papers.arxiv_2106_12729.vanillaISC`, `Papers.arxiv_2106_12729.qPiLambdaC`,
  `Papers.arxiv_2106_12729.tbLambdaC`, `Papers.arxiv_2106_12729.retraceLambdaC`,
  `Papers.arxiv_2106_12729.qTraceC`: substochastic modulus predicate, mixing times, and
  ratio families for Vanilla IS, $Q^\pi(\lambda)$, $\mathrm{TB}(\lambda)$,
  $\mathrm{Retrace}(\lambda)$, and $Q$-trace.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.12729v1`):
* Section 1.3: `IsRewardFunction`, `valueFunction`,
  `policyQBellmanOp`.
* Section 2.1:
  `IsImportanceRatios`, `ratioMax`, `offPolicyTDAlg`, `IsBehaviorErgodic`,
  `behaviorStateStationary`, `stateActionStationary`, `kSAMin`, `vanillaISC`, `qPiLambdaC`,
  `tbLambdaC`, `retraceLambdaC`, `qTraceC`.
* Section 2.2: `traceOp`, `bellmanTargetOp`,
  `genBellmanOp`, `asyncGenBellmanOp`.
* Section 2.3–2.5: `dVec`, `dMat`,
  `dMax`, `dMin`, `fSum`, `omegaModulus`, `inducedPolicy`, `stateActionMatrix`,
  `IsSubstochasticWithModulus`, `stateMixingTime`, `tauMix`.
* Appendix A.6: `saUpdateOp`.

## Formalization Notes

None in this definitions module. See `README.md#formalization-notes` for paper-level
statement notes.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix NNReal ENNReal Matrix.Norms.Operator
open Finset Matrix ProbabilityTheory

/-! ### 1. Rewards, generalized importance ratios, scaling matrices, and $f(x)$ -/

section RatiosAndScaling

variable {S A : Type*}

/-- A reward function $\mathcal{R} : S \times A \to [0, 1]$ takes values in the unit interval. -/
def IsRewardFunction (R : S → A → ℝ) : Prop :=
  ∀ s : S, ∀ a : A, R s a ∈ Set.Icc (0 : ℝ) 1

lemma isRewardFunction_def (R : S → A → ℝ) :
    IsRewardFunction R = ∀ s : S, ∀ a : A, R s a ∈ Set.Icc (0 : ℝ) 1 := by rfl

@[simp, grind =]
lemma isRewardFunction_iff {R : S → A → ℝ} :
    IsRewardFunction R ↔ ∀ s : S, ∀ a : A, 0 ≤ R s a ∧ R s a ≤ 1 := by
  simp only [isRewardFunction_def, Set.mem_Icc]

lemma IsRewardFunction.nonneg {R : S → A → ℝ} (hR : IsRewardFunction R) (s : S) (a : A) :
    0 ≤ R s a :=
  (isRewardFunction_iff.mp hR s a).1

lemma IsRewardFunction.le_one {R : S → A → ℝ} (hR : IsRewardFunction R) (s : S) (a : A) :
    R s a ≤ 1 :=
  (isRewardFunction_iff.mp hR s a).2

/-- A pair of generalized importance sampling ratio functions
$c, \rho : S \times A \to \mathbb{R}_+$ is entrywise nonnegative. -/
def IsImportanceRatios (c ρ : S → A → ℝ) : Prop :=
  (∀ s : S, ∀ a : A, 0 ≤ c s a) ∧ ∀ s : S, ∀ a : A, 0 ≤ ρ s a

lemma isImportanceRatios_def (c ρ : S → A → ℝ) :
    IsImportanceRatios c ρ =
      ((∀ s : S, ∀ a : A, 0 ≤ c s a) ∧ ∀ s : S, ∀ a : A, 0 ≤ ρ s a) := by
  rfl

@[simp, grind =]
lemma isImportanceRatios_iff {c ρ : S → A → ℝ} :
    IsImportanceRatios c ρ ↔ (∀ s : S, ∀ a : A, 0 ≤ c s a) ∧ ∀ s : S, ∀ a : A, 0 ≤ ρ s a := by
  rw [isImportanceRatios_def]

lemma IsImportanceRatios.c_nonneg {c ρ : S → A → ℝ} (h : IsImportanceRatios c ρ)
    (s : S) (a : A) : 0 ≤ c s a :=
  h.1 s a

lemma IsImportanceRatios.rho_nonneg {c ρ : S → A → ℝ} (h : IsImportanceRatios c ρ)
    (s : S) (a : A) : 0 ≤ ρ s a :=
  h.2 s a

section FiniteExtrema

variable [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- Maximum of a state-action ratio function $w : S \times A \to \mathbb{R}$. -/
noncomputable def ratioMax (w : S → A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : S × A ↦ w p.1 p.2)

lemma ratioMax_def (w : S → A → ℝ) :
    ratioMax w = Finset.univ.sup' Finset.univ_nonempty (fun p : S × A ↦ w p.1 p.2) := by rfl

lemma le_ratioMax (w : S → A → ℝ) (s : S) (a : A) : w s a ≤ ratioMax w :=
  Finset.le_sup' (fun p : S × A ↦ w p.1 p.2) (Finset.mem_univ (s, a))

lemma ratioMax_le_iff {w : S → A → ℝ} {b : ℝ} :
    ratioMax w ≤ b ↔ ∀ s : S, ∀ a : A, w s a ≤ b := by
  rw [ratioMax_def, Finset.sup'_le_iff]
  exact ⟨fun h s a ↦ h (s, a) (Finset.mem_univ (s, a)), fun h p _ ↦ h p.1 p.2⟩

lemma ratioMax_nonneg {w : S → A → ℝ} (hw : ∀ s a, 0 ≤ w s a) : 0 ≤ ratioMax w :=
  let s := Classical.arbitrary S
  let a := Classical.arbitrary A
  (hw s a).trans (le_ratioMax w s a)

/-- Minimum of a state-action ratio function $w : S \times A \to \mathbb{R}$. -/
noncomputable def ratioMin (w : S → A → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : S × A ↦ w p.1 p.2)

lemma ratioMin_def (w : S → A → ℝ) :
    ratioMin w = Finset.univ.inf' Finset.univ_nonempty (fun p : S × A ↦ w p.1 p.2) := by rfl

lemma ratioMin_le (w : S → A → ℝ) (s : S) (a : A) : ratioMin w ≤ w s a :=
  Finset.inf'_le (fun p : S × A ↦ w p.1 p.2) (Finset.mem_univ (s, a))

lemma le_ratioMin_iff {w : S → A → ℝ} {b : ℝ} :
    b ≤ ratioMin w ↔ ∀ s : S, ∀ a : A, b ≤ w s a := by
  rw [ratioMin_def, Finset.le_inf'_iff]
  exact ⟨fun h s a ↦ h (s, a) (Finset.mem_univ (s, a)), fun h p _ ↦ h p.1 p.2⟩

end FiniteExtrema

/-- Statewise $\pi_b$-averaged generalized ratio
$D_w(s) = \sum_{a \in \mathcal{A}} \pi_b(a \mid s) w(s, a)$. -/
def dVec [Fintype A] (πb : Matrix S A ℝ) (w : S → A → ℝ) (s : S) : ℝ :=
  ∑ a : A, πb s a * w s a

lemma dVec_def [Fintype A] (πb : Matrix S A ℝ) (w : S → A → ℝ) :
    dVec πb w = fun s ↦ ∑ a : A, πb s a * w s a := by rfl

@[simp, grind =]
lemma dVec_apply [Fintype A] (πb : Matrix S A ℝ) (w : S → A → ℝ) (s : S) :
    dVec πb w s = ∑ a : A, πb s a * w s a := by rfl

lemma dVec_nonneg [Fintype A] {πb : Matrix S A ℝ} (hπb : ∀ s a, 0 ≤ πb s a)
    {w : S → A → ℝ} (hw : ∀ s a, 0 ≤ w s a) (s : S) : 0 ≤ dVec πb w s :=
  Finset.sum_nonneg fun a _ ↦ mul_nonneg (hπb s a) (hw s a)

lemma dVec_mono [Fintype A] {πb : Matrix S A ℝ} (hπb : ∀ s a, 0 ≤ πb s a)
    {w₁ w₂ : S → A → ℝ} (h : ∀ s a, w₁ s a ≤ w₂ s a) (s : S) :
    dVec πb w₁ s ≤ dVec πb w₂ s :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h s a) (hπb s a)

/-- Diagonal matrix $D_w \in \mathbb{R}^{(S \times A) \times (S \times A)}$ with entries
$D_w((s,a),(s,a)) = D_w(s) = \sum_{a' \in \mathcal{A}} \pi_b(a' \mid s) w(s, a')$. -/
def dMat [Fintype A] [DecidableEq S] [DecidableEq A] (πb : Matrix S A ℝ) (w : S → A → ℝ) :
    Matrix (S × A) (S × A) ℝ :=
  Matrix.diagonal (fun sa : S × A ↦ dVec πb w sa.1)

lemma dMat_def [Fintype A] [DecidableEq S] [DecidableEq A] (πb : Matrix S A ℝ) (w : S → A → ℝ) :
    dMat πb w = Matrix.diagonal (fun sa : S × A ↦ dVec πb w sa.1) := by rfl

@[simp, grind =]
lemma dMat_apply [Fintype A] [DecidableEq S] [DecidableEq A] (πb : Matrix S A ℝ) (w : S → A → ℝ)
    (u v : S × A) : dMat πb w u v = if u = v then dVec πb w u.1 else 0 := by
  rw [dMat_def, Matrix.diagonal_apply]

/-- Maximal statewise expected ratio $D_{w,\max} = \max_{s \in \mathcal{S}} D_w(s)$. -/
noncomputable def dMax [Fintype S] [Fintype A] [Nonempty S] (πb : Matrix S A ℝ)
    (w : S → A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ dVec πb w s)

lemma dMax_def [Fintype S] [Fintype A] [Nonempty S] (πb : Matrix S A ℝ) (w : S → A → ℝ) :
    dMax πb w = Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ dVec πb w s) := by rfl

lemma dVec_le_dMax [Fintype S] [Fintype A] [Nonempty S] (πb : Matrix S A ℝ) (w : S → A → ℝ)
    (s : S) : dVec πb w s ≤ dMax πb w :=
  Finset.le_sup' (fun s : S ↦ dVec πb w s) (Finset.mem_univ s)

lemma dMax_le_iff [Fintype S] [Fintype A] [Nonempty S] {πb : Matrix S A ℝ} {w : S → A → ℝ}
    {b : ℝ} : dMax πb w ≤ b ↔ ∀ s : S, dVec πb w s ≤ b := by
  rw [dMax_def, Finset.sup'_le_iff]
  exact ⟨fun h s ↦ h s (Finset.mem_univ s), fun h s _ ↦ h s⟩

lemma dMax_nonneg [Fintype S] [Fintype A] [Nonempty S] {πb : Matrix S A ℝ}
    (hπb : ∀ s a, 0 ≤ πb s a) {w : S → A → ℝ} (hw : ∀ s a, 0 ≤ w s a) :
    0 ≤ dMax πb w :=
  let s := Classical.arbitrary S
  (dVec_nonneg hπb hw s).trans (dVec_le_dMax πb w s)

lemma dMax_le_ratioMax [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (w : S → A → ℝ) : dMax πb w ≤ ratioMax w := by
  rw [dMax_le_iff]
  intro s
  calc dVec πb w s = ∑ a : A, πb s a * w s a := dVec_apply πb w s
    _ ≤ ∑ a : A, πb s a * ratioMax w := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (le_ratioMax w s a) (hπb.nonneg s a)
    _ = ratioMax w := by rw [← Finset.sum_mul, hπb.row_sum s, one_mul]

/-- Minimal statewise expected ratio $D_{w,\min} = \min_{s \in \mathcal{S}} D_w(s)$. -/
noncomputable def dMin [Fintype S] [Fintype A] [Nonempty S] (πb : Matrix S A ℝ)
    (w : S → A → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ dVec πb w s)

lemma dMin_def [Fintype S] [Fintype A] [Nonempty S] (πb : Matrix S A ℝ) (w : S → A → ℝ) :
    dMin πb w = Finset.univ.inf' Finset.univ_nonempty (fun s : S ↦ dVec πb w s) := by rfl

lemma dMin_le_dVec [Fintype S] [Fintype A] [Nonempty S] (πb : Matrix S A ℝ) (w : S → A → ℝ)
    (s : S) : dMin πb w ≤ dVec πb w s :=
  Finset.inf'_le (fun s : S ↦ dVec πb w s) (Finset.mem_univ s)

lemma le_dMin_iff [Fintype S] [Fintype A] [Nonempty S] {πb : Matrix S A ℝ} {w : S → A → ℝ}
    {b : ℝ} : b ≤ dMin πb w ↔ ∀ s : S, b ≤ dVec πb w s := by
  rw [dMin_def, Finset.le_inf'_iff]
  exact ⟨fun h s ↦ h s (Finset.mem_univ s), fun h s _ ↦ h s⟩

lemma dMin_nonneg [Fintype S] [Fintype A] [Nonempty S] {πb : Matrix S A ℝ}
    (hπb : ∀ s a, 0 ≤ πb s a) {w : S → A → ℝ} (hw : ∀ s a, 0 ≤ w s a) :
    0 ≤ dMin πb w :=
  le_dMin_iff.mpr fun s ↦ dVec_nonneg hπb hw s

lemma dMin_le_dMax [Fintype S] [Fintype A] [Nonempty S] (πb : Matrix S A ℝ) (w : S → A → ℝ) :
    dMin πb w ≤ dMax πb w :=
  let s := Classical.arbitrary S
  (dMin_le_dVec πb w s).trans (dVec_le_dMax πb w s)

lemma dMin_mono [Fintype S] [Fintype A] [Nonempty S] {πb : Matrix S A ℝ}
    (hπb : ∀ s a, 0 ≤ πb s a) {w₁ w₂ : S → A → ℝ} (h : ∀ s a, w₁ s a ≤ w₂ s a) :
    dMin πb w₁ ≤ dMin πb w₂ :=
  le_dMin_iff.mpr fun s ↦ (dMin_le_dVec πb w₁ s).trans (dVec_mono hπb h s)

/-- Partial geometric sum $f(x) = \sum_{i=0}^{n-1} x^i$, agreeing with $n$ at $x = 1$ and
$(1 - x^n)/(1 - x)$ for $x \neq 1$. -/
def fSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, x ^ i

lemma fSum_def (n : ℕ) (x : ℝ) : fSum n x = ∑ i ∈ Finset.range n, x ^ i := by rfl

@[simp, grind =]
lemma fSum_zero (x : ℝ) : fSum 0 x = 0 := by simp [fSum_def]

@[simp, grind =]
lemma fSum_one (n : ℕ) : fSum n 1 = n := by simp [fSum_def]

lemma fSum_succ (n : ℕ) (x : ℝ) : fSum (n + 1) x = fSum n x + x ^ n := by
  simp [fSum_def, Finset.sum_range_succ]

lemma fSum_eq_div (n : ℕ) {x : ℝ} (hx : x ≠ 1) : fSum n x = (1 - x ^ n) / (1 - x) := by
  rw [fSum_def, geom_sum_eq hx]
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h2 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  field_simp [h1, h2]
  ring

lemma fSum_eq_ite (n : ℕ) (x : ℝ) :
    fSum n x = if x = 1 then (n : ℝ) else (1 - x ^ n) / (1 - x) := by
  split_ifs with hx
  · subst hx; exact fSum_one n
  · exact fSum_eq_div n hx

lemma fSum_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ fSum n x :=
  Finset.sum_nonneg fun _ _ ↦ pow_nonneg hx _

lemma fSum_pos {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) : 0 < fSum n x := by
  rcases n with _ | m
  · omega
  · rw [fSum_def, Finset.sum_range_succ']
    simp only [pow_zero]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.range m) ↦ pow_nonneg hx (i + 1)]

lemma fSum_mono (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : fSum n x ≤ fSum n y :=
  Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hx hxy i

end RatiosAndScaling

/-! ### 2. Induced policies, behavior Markov chain, and stationary distributions -/

section BehaviorMarkovChain

variable {S A : Type*}

/-- Induced policy $\pi_w(a \mid s) = \pi_b(a \mid s) w(s, a) / D_w(s)$, defaulting cleanly to
$\pi_b(a \mid s)$ when $D_w(s) = 0$ so that row stochasticity always holds. -/
noncomputable def inducedPolicy [Fintype A] (πb : Matrix S A ℝ) (w : S → A → ℝ) :
    Matrix S A ℝ :=
  Matrix.of fun s a ↦ by
    classical exact if dVec πb w s = 0 then πb s a else πb s a * w s a / dVec πb w s

lemma inducedPolicy_def [Fintype A] (πb : Matrix S A ℝ) (w : S → A → ℝ) :
    inducedPolicy πb w = Matrix.of fun s a ↦ by
      classical
      exact if dVec πb w s = 0 then πb s a else πb s a * w s a / dVec πb w s := by
  rfl

@[simp, grind =]
lemma inducedPolicy_apply [Fintype A] (πb : Matrix S A ℝ) (w : S → A → ℝ) (s : S) (a : A) :
    inducedPolicy πb w s a =
      if dVec πb w s = 0 then πb s a else πb s a * w s a / dVec πb w s := by
  classical rw [inducedPolicy_def, Matrix.of_apply]

lemma inducedPolicy_mul_dVec [Fintype A] {πb : Matrix S A ℝ} (hπb : ∀ s a, 0 ≤ πb s a)
    {w : S → A → ℝ} (hw : ∀ s a, 0 ≤ w s a) (s : S) (a : A) :
    inducedPolicy πb w s a * dVec πb w s = πb s a * w s a := by
  rw [inducedPolicy_apply]
  split_ifs with h0
  · rw [h0, mul_zero]
    have hsum0 : ∑ a' : A, πb s a' * w s a' = 0 := h0
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦
      mul_nonneg (hπb s a') (hw s a')).mp hsum0
    exact (hall a (Finset.mem_univ a)).symm
  · exact div_mul_cancel₀ _ h0

theorem isStochasticMatrix_inducedPolicy [Fintype A] {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) {w : S → A → ℝ} (hw : ∀ s a, 0 ≤ w s a) :
    IsStochasticMatrix (inducedPolicy πb w) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ ?_, fun s ↦ ?_⟩
  · rw [inducedPolicy_apply]
    split_ifs with h0
    · exact hπb.nonneg s a
    · exact div_nonneg (mul_nonneg (hπb.nonneg s a) (hw s a)) (dVec_nonneg hπb.nonneg hw s)
  · simp_rw [inducedPolicy_apply]
    split_ifs with h0
    · exact hπb.row_sum s
    · rw [← Finset.sum_div]
      exact div_self h0

/-- Joint state-action transition matrix
$P_\pi((s,a), (s',a')) = P_a(s,s') \pi(a' \mid s')$. -/
def stateActionMatrix (P : S → A → S → ℝ) (π : Matrix S A ℝ) : Matrix (S × A) (S × A) ℝ :=
  Matrix.of fun sa sa' ↦ P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2

lemma stateActionMatrix_def (P : S → A → S → ℝ) (π : Matrix S A ℝ) :
    stateActionMatrix P π = Matrix.of fun sa sa' ↦ P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2 := by rfl

@[simp, grind =]
lemma stateActionMatrix_apply (P : S → A → S → ℝ) (π : Matrix S A ℝ) (sa sa' : S × A) :
    stateActionMatrix P π sa sa' = P sa.1 sa.2 sa'.1 * π sa'.1 sa'.2 := by rfl

theorem isStochasticMatrix_stateActionMatrix [Fintype S] [Fintype A] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {π : Matrix S A ℝ} (hπ : IsStochasticMatrix π) :
    IsStochasticMatrix (stateActionMatrix P π) := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun sa sa' ↦ mul_nonneg (hP.nonneg sa.1 sa.2 sa'.1) (hπ.nonneg sa'.1 sa'.2),
    fun sa ↦ ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [stateActionMatrix_apply, ← Finset.mul_sum, hπ.row_sum, mul_one]
  exact hP.sum_eq_one sa.1 sa.2

/-- Behavior policy ergodicity (Assumption 1): $\pi_b(a \mid s) > 0$ for all $(s, a)$, and the
induced state transition matrix $P_{\pi_b}$ is irreducible and aperiodic. -/
def IsBehaviorErgodic [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ)
    (πb : Matrix S A ℝ) : Prop :=
  (∀ s : S, ∀ a : A, 0 < πb s a) ∧
    (mdpPolicyTransitionMatrix P πb).IsIrreducible ∧
    (mdpPolicyTransitionMatrix P πb).IsAperiodic

lemma isBehaviorErgodic_def [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ)
    (πb : Matrix S A ℝ) :
    IsBehaviorErgodic P πb =
      ((∀ s : S, ∀ a : A, 0 < πb s a) ∧
        (mdpPolicyTransitionMatrix P πb).IsIrreducible ∧
        (mdpPolicyTransitionMatrix P πb).IsAperiodic) := by
  rfl

@[simp, grind =]
lemma isBehaviorErgodic_iff [Fintype S] [DecidableEq S] [Fintype A] {P : S → A → S → ℝ}
    {πb : Matrix S A ℝ} :
    IsBehaviorErgodic P πb ↔
      (∀ s : S, ∀ a : A, 0 < πb s a) ∧
        (mdpPolicyTransitionMatrix P πb).IsIrreducible ∧
        (mdpPolicyTransitionMatrix P πb).IsAperiodic := by
  rw [isBehaviorErgodic_def]

lemma IsBehaviorErgodic.pi_pos [Fintype S] [DecidableEq S] [Fintype A] {P : S → A → S → ℝ}
    {πb : Matrix S A ℝ} (h : IsBehaviorErgodic P πb) (s : S) (a : A) : 0 < πb s a :=
  h.1 s a

lemma IsBehaviorErgodic.isIrreducible [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {πb : Matrix S A ℝ} (h : IsBehaviorErgodic P πb) :
    (mdpPolicyTransitionMatrix P πb).IsIrreducible :=
  h.2.1

lemma IsBehaviorErgodic.isAperiodic [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {πb : Matrix S A ℝ} (h : IsBehaviorErgodic P πb) :
    (mdpPolicyTransitionMatrix P πb).IsAperiodic :=
  h.2.2

lemma IsBehaviorErgodic.isPrimitive [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {πb : Matrix S A ℝ} (h : IsBehaviorErgodic P πb) :
    (mdpPolicyTransitionMatrix P πb).IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mpr ⟨h.isIrreducible, h.isAperiodic⟩

lemma IsBehaviorErgodic.isUnichain [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S]
    {P : S → A → S → ℝ} {πb : Matrix S A ℝ} (h : IsBehaviorErgodic P πb)
    (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb) :
    (mdpPolicyTransitionMatrix P πb).IsUnichain :=
  h.isIrreducible.isUnichain (isStochasticMatrix_mdpPolicyTransitionMatrix hP hπb)

section StationaryAndModulus

variable [Fintype S] [DecidableEq S] [Fintype A]

/-- Unique stationary distribution $\kappa_S \in \Delta^{|\mathcal{S}|}$ of the behavior state
Markov chain (guarded to `0` if `mdpPolicyTransitionMatrix P πb` is not unichain). -/
noncomputable def behaviorStateStationary (P : S → A → S → ℝ) (πb : Matrix S A ℝ) : S → ℝ := by
  classical
  exact if h : (mdpPolicyTransitionMatrix P πb).IsUnichain then h.stationary else 0

lemma behaviorStateStationary_def (P : S → A → S → ℝ) (πb : Matrix S A ℝ) :
    behaviorStateStationary P πb =
      by classical
         exact if h : (mdpPolicyTransitionMatrix P πb).IsUnichain then h.stationary else 0 := by
  rfl

lemma behaviorStateStationary_eq_of_isUnichain {P : S → A → S → ℝ} {πb : Matrix S A ℝ}
    (h : (mdpPolicyTransitionMatrix P πb).IsUnichain) :
    behaviorStateStationary P πb = h.stationary := by
  classical
  rw [behaviorStateStationary_def]
  split_ifs
  rfl

theorem isProbDist_behaviorStateStationary [Nonempty S] {P : S → A → S → ℝ}
    {πb : Matrix S A ℝ} (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) :
    IsProbDist (behaviorStateStationary P πb) := by
  have hu := hErg.isUnichain hP hπb
  rw [behaviorStateStationary_eq_of_isUnichain hu]
  exact hu.isProbDist_stationary

theorem isStationaryMeasure_behaviorStateStationary [Nonempty S] {P : S → A → S → ℝ}
    {πb : Matrix S A ℝ} (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) :
    IsStationaryMeasure (mdpPolicyTransitionMatrix P πb) (behaviorStateStationary P πb) := by
  have hu := hErg.isUnichain hP hπb
  rw [behaviorStateStationary_eq_of_isUnichain hu]
  exact hu.isStationaryMeasure_stationary

theorem behaviorStateStationary_pos [Nonempty S] {P : S → A → S → ℝ} {πb : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) (s : S) :
    0 < behaviorStateStationary P πb s := by
  have hu := hErg.isUnichain hP hπb
  rw [behaviorStateStationary_eq_of_isUnichain hu, hu.stationary_pos_iff_mem_uniqueClosedClass]
  rw [hErg.isIrreducible.uniqueClosedClass_eq_univ hu]
  exact Set.mem_univ s

theorem eq_behaviorStateStationary_of_isStationaryMeasure [Nonempty S] {P : S → A → S → ℝ}
    {πb : Matrix S A ℝ} (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) {κ : S → ℝ} (hκp : IsProbDist κ)
    (hκs : IsStationaryMeasure (mdpPolicyTransitionMatrix P πb) κ) :
    κ = behaviorStateStationary P πb := by
  have hu := hErg.isUnichain hP hπb
  rw [behaviorStateStationary_eq_of_isUnichain hu]
  exact hu.eq_stationary hκp hκs

/-- Joint state-action stationary distribution $\kappa_{SA}(s, a) = \kappa_S(s)\pi_b(a \mid s)$
of the behavior chain $\{(S_k, A_k)\}$. -/
noncomputable def stateActionStationary (P : S → A → S → ℝ) (πb : Matrix S A ℝ) :
    S × A → ℝ :=
  fun sa ↦ behaviorStateStationary P πb sa.1 * πb sa.1 sa.2

lemma stateActionStationary_def (P : S → A → S → ℝ) (πb : Matrix S A ℝ) :
    stateActionStationary P πb =
      fun sa ↦ behaviorStateStationary P πb sa.1 * πb sa.1 sa.2 := by rfl

@[simp, grind =]
lemma stateActionStationary_apply (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (sa : S × A) :
    stateActionStationary P πb sa = behaviorStateStationary P πb sa.1 * πb sa.1 sa.2 := by rfl

theorem isProbDist_stateActionStationary [Nonempty S] {P : S → A → S → ℝ}
    {πb : Matrix S A ℝ} (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) :
    IsProbDist (stateActionStationary P πb) := by
  have hS := isProbDist_behaviorStateStationary hP hπb hErg
  rw [isProbDist_iff]
  refine ⟨fun sa ↦ mul_nonneg (hS.nonneg sa.1) (hπb.nonneg sa.1 sa.2), ?_⟩
  rw [Fintype.sum_prod_type]
  simp_rw [stateActionStationary_apply, ← Finset.mul_sum, hπb.row_sum, mul_one]
  exact hS.sum_eq_one

theorem isStationaryMeasure_stateActionStationary [Nonempty S] {P : S → A → S → ℝ}
    {πb : Matrix S A ℝ} (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) :
    IsStationaryMeasure (stateActionMatrix P πb) (stateActionStationary P πb) := by
  have hS := isStationaryMeasure_behaviorStateStationary hP hπb hErg
  rw [isStationaryMeasure_iff] at hS ⊢
  ext sa'
  rw [Matrix.vecMul, dotProduct, Fintype.sum_prod_type]
  simp_rw [stateActionStationary_apply, stateActionMatrix_apply, ← mul_assoc]
  calc ∑ x : S, ∑ y : A,
        behaviorStateStationary P πb x * πb x y * P x y sa'.1 * πb sa'.1 sa'.2
      = (∑ x : S, behaviorStateStationary P πb x *
          ∑ y : A, P x y sa'.1 * πb x y) * πb sa'.1 sa'.2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        ring
    _ = behaviorStateStationary P πb sa'.1 * πb sa'.1 sa'.2 := by
        have hrow := congrFun hS sa'.1
        simp only [Matrix.vecMul, dotProduct, mdpPolicyTransitionMatrix_apply] at hrow
        rw [hrow]

theorem stateActionStationary_pos [Nonempty S] {P : S → A → S → ℝ} {πb : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) (sa : S × A) :
    0 < stateActionStationary P πb sa :=
  mul_pos (behaviorStateStationary_pos hP hπb hErg sa.1) (hErg.pi_pos sa.1 sa.2)

/-- Diagonal stationary matrix $\mathcal{K}_{SA} = \mathrm{diag}(\kappa_{SA})$. -/
noncomputable def kMatSA [DecidableEq A] (P : S → A → S → ℝ) (πb : Matrix S A ℝ) :
    Matrix (S × A) (S × A) ℝ :=
  Matrix.diagonal (stateActionStationary P πb)

lemma kMatSA_def [DecidableEq A] (P : S → A → S → ℝ) (πb : Matrix S A ℝ) :
    kMatSA P πb = Matrix.diagonal (stateActionStationary P πb) := by rfl

@[simp, grind =]
lemma kMatSA_apply [DecidableEq A] (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (u v : S × A) :
    kMatSA P πb u v = if u = v then stateActionStationary P πb u else 0 := by
  rw [kMatSA_def, Matrix.diagonal_apply]

/-- Minimal entry $\mathcal{K}_{SA,\min} = \min_{s,a} \kappa_{SA}(s, a)$. -/
noncomputable def kSAMin [Nonempty S] [Nonempty A] (P : S → A → S → ℝ)
    (πb : Matrix S A ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (stateActionStationary P πb)

lemma kSAMin_def [Nonempty S] [Nonempty A] (P : S → A → S → ℝ) (πb : Matrix S A ℝ) :
    kSAMin P πb = Finset.univ.inf' Finset.univ_nonempty (stateActionStationary P πb) := by rfl

lemma kSAMin_le [Nonempty S] [Nonempty A] (P : S → A → S → ℝ) (πb : Matrix S A ℝ)
    (sa : S × A) : kSAMin P πb ≤ stateActionStationary P πb sa :=
  Finset.inf'_le (stateActionStationary P πb) (Finset.mem_univ sa)

lemma kSAMin_pos [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} {πb : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) : 0 < kSAMin P πb :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun sa _ ↦
    stateActionStationary_pos hP hπb hErg sa

lemma kSAMin_le_inv_card [Nonempty S] [Nonempty A] {P : S → A → S → ℝ} {πb : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) :
    kSAMin P πb ≤ (Fintype.card (S × A) : ℝ)⁻¹ := by
  have hprob := isProbDist_stateActionStationary hP hπb hErg
  have hsum : (Fintype.card (S × A) : ℝ) * kSAMin P πb ≤ 1 := by
    calc (Fintype.card (S × A) : ℝ) * kSAMin P πb
        = ∑ _sa : S × A, kSAMin P πb := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ sa : S × A, stateActionStationary P πb sa :=
          Finset.sum_le_sum fun sa _ ↦ kSAMin_le P πb sa
      _ = 1 := hprob.sum_eq_one
  have hcard : (0 : ℝ) < Fintype.card (S × A) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← one_div]
  exact (le_div_iff₀ hcard).mpr (by linarith)

/-- Minimal entry $\mathcal{K}_{S,\min} = \min_{s} \kappa_S(s)$. -/
noncomputable def kSMin [Nonempty S] (P : S → A → S → ℝ) (πb : Matrix S A ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (behaviorStateStationary P πb)

lemma kSMin_def [Nonempty S] (P : S → A → S → ℝ) (πb : Matrix S A ℝ) :
    kSMin P πb =
      Finset.univ.inf' Finset.univ_nonempty (behaviorStateStationary P πb) := by rfl

lemma kSMin_pos [Nonempty S] {P : S → A → S → ℝ} {πb : Matrix S A ℝ}
    (hP : IsMDPTransitionKernel P) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) : 0 < kSMin P πb :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦
    behaviorStateStationary_pos hP hπb hErg s

/-- Substochastic modulus
$\omega = \mathcal{K}_{SA,\min} f(\gamma D_{c,\min}) (1 - \gamma D_{\rho,\max})$
from Theorem 1 and Proposition 3. -/
noncomputable def omegaModulus [Nonempty S] [Nonempty A] (P : S → A → S → ℝ)
    (πb : Matrix S A ℝ) (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) : ℝ :=
  kSAMin P πb * fSum n (γ * dMin πb c) * (1 - γ * dMax πb ρ)

lemma omegaModulus_def [Nonempty S] [Nonempty A] (P : S → A → S → ℝ) (πb : Matrix S A ℝ)
    (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) :
    omegaModulus P πb c ρ γ n =
      kSAMin P πb * fSum n (γ * dMin πb c) * (1 - γ * dMax πb ρ) := by rfl

end StationaryAndModulus

end BehaviorMarkovChain

/-! ### 3. Bellman operators, value functions, and Algorithm 1 -/

section BellmanAndAlgorithm

variable {S A : Type*}

/-- Matrix $M_{\pi,\rho}((s,a),(s',a')) = P_a(s,s') \pi_b(a'\mid s') \rho(s',a')$ appearing in
$\mathcal{H}_\rho$. -/
def targetKernelMatrix (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (w : S → A → ℝ) :
    Matrix (S × A) (S × A) ℝ :=
  Matrix.of fun sa sa' ↦ P sa.1 sa.2 sa'.1 * πb sa'.1 sa'.2 * w sa'.1 sa'.2

lemma targetKernelMatrix_def (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (w : S → A → ℝ) :
    targetKernelMatrix P πb w =
      Matrix.of fun sa sa' ↦ P sa.1 sa.2 sa'.1 * πb sa'.1 sa'.2 * w sa'.1 sa'.2 := by rfl

@[simp, grind =]
lemma targetKernelMatrix_apply (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (w : S → A → ℝ)
    (sa sa' : S × A) :
    targetKernelMatrix P πb w sa sa' =
      P sa.1 sa.2 sa'.1 * πb sa'.1 sa'.2 * w sa'.1 sa'.2 := by rfl

lemma targetKernelMatrix_eq_stateAction_mul_dMat [Fintype S] [Fintype A] [DecidableEq S]
    [DecidableEq A] {P : S → A → S → ℝ} {πb : Matrix S A ℝ} (hπb : ∀ s a, 0 ≤ πb s a)
    {w : S → A → ℝ} (hw : ∀ s a, 0 ≤ w s a) :
    targetKernelMatrix P πb w = stateActionMatrix P (inducedPolicy πb w) * dMat πb w := by
  ext sa sa'
  rw [targetKernelMatrix_apply, Matrix.mul_apply]
  have hterm : ∀ x : S × A,
      stateActionMatrix P (inducedPolicy πb w) sa x * dMat πb w x sa' =
        if x = sa' then stateActionMatrix P (inducedPolicy πb w) sa sa' * dVec πb w sa'.1
        else 0 := by
    intro x
    rw [dMat_apply]
    split_ifs with h
    · subst h; rfl
    · ring
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    stateActionMatrix_apply, mul_assoc, inducedPolicy_mul_dVec hπb hw]

/-- Off-policy target Bellman operator
$[\mathcal{H}_\rho(Q)](s,a) = \mathcal{R}(s,a) + \gamma \sum_{s', a'} P_a(s,s')
\pi_b(a'\mid s') \rho(s',a') Q(s',a')$. -/
def bellmanTargetOp [Fintype S] [Fintype A] (P : S → A → S → ℝ) (R : S → A → ℝ)
    (πb : Matrix S A ℝ) (ρ : S → A → ℝ) (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  R sa.1 sa.2 + γ * (targetKernelMatrix P πb ρ *ᵥ Q) sa

lemma bellmanTargetOp_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (R : S → A → ℝ)
    (πb : Matrix S A ℝ) (ρ : S → A → ℝ) (γ : ℝ) (Q : S × A → ℝ) :
    bellmanTargetOp P R πb ρ γ Q =
      fun sa ↦ R sa.1 sa.2 + γ * (targetKernelMatrix P πb ρ *ᵥ Q) sa := by rfl

@[simp, grind =]
lemma bellmanTargetOp_apply [Fintype S] [Fintype A] (P : S → A → S → ℝ) (R : S → A → ℝ)
    (πb : Matrix S A ℝ) (ρ : S → A → ℝ) (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    bellmanTargetOp P R πb ρ γ Q sa =
      R sa.1 sa.2 +
        γ * ∑ s' : S, P sa.1 sa.2 s' * ∑ a' : A, πb s' a' * ρ s' a' * Q (s', a') := by
  rw [bellmanTargetOp_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [targetKernelMatrix_apply]
  ring

/-- Regular on-policy $Q$-Bellman operator
$[\mathcal{H}_\pi(Q)](s,a) = \mathcal{R}(s,a) + \gamma \sum_{s', a'} P_a(s,s')
\pi(a'\mid s') Q(s',a')$. -/
def policyQBellmanOp [Fintype S] [Fintype A] (P : S → A → S → ℝ) (R : S → A → ℝ)
    (π : Matrix S A ℝ) (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  R sa.1 sa.2 + γ * (stateActionMatrix P π *ᵥ Q) sa

lemma policyQBellmanOp_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (R : S → A → ℝ)
    (π : Matrix S A ℝ) (γ : ℝ) (Q : S × A → ℝ) :
    policyQBellmanOp P R π γ Q =
      fun sa ↦ R sa.1 sa.2 + γ * (stateActionMatrix P π *ᵥ Q) sa := by rfl

@[simp, grind =]
lemma policyQBellmanOp_apply [Fintype S] [Fintype A] (P : S → A → S → ℝ) (R : S → A → ℝ)
    (π : Matrix S A ℝ) (γ : ℝ) (Q : S × A → ℝ) (sa : S × A) :
    policyQBellmanOp P R π γ Q sa =
      R sa.1 sa.2 + γ * ∑ s' : S, P sa.1 sa.2 s' * ∑ a' : A, π s' a' * Q (s', a') := by
  rw [policyQBellmanOp_def]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  congr 2
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [stateActionMatrix_apply]
  ring

/-- State-action value function
$Q^\pi(s,a) = \sum_{k=0}^\infty \gamma^k (P_\pi^k R)(s,a)$, agreeing with
$\mathbb{E}_\pi[\sum_{k=0}^\infty \gamma^k \mathcal{R}(S_k, A_k) \mid S_0=s, A_0=a]$. -/
noncomputable def valueFunction [Fintype S] [Fintype A] (P : S → A → S → ℝ) (R : S → A → ℝ)
    (π : Matrix S A ℝ) (γ : ℝ) (sa : S × A) : ℝ :=
  ∑' k : ℕ, γ ^ k *
    ((fun v ↦ stateActionMatrix P π *ᵥ v)^[k] (fun p : S × A ↦ R p.1 p.2)) sa

lemma valueFunction_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (R : S → A → ℝ)
    (π : Matrix S A ℝ) (γ : ℝ) :
    valueFunction P R π γ = fun sa ↦
      ∑' k : ℕ, γ ^ k *
        ((fun v ↦ stateActionMatrix P π *ᵥ v)^[k] (fun p : S × A ↦ R p.1 p.2)) sa := by
  rfl

/-- Fixed-point series $Q^{\pi,\rho} = \sum_{k=0}^\infty \gamma^k M_{\pi,\rho}^k R$ of the
target Bellman operator $\mathcal{H}_\rho$. -/
noncomputable def bellmanTargetFixedPoint [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (R : S → A → ℝ) (πb : Matrix S A ℝ) (ρ : S → A → ℝ) (γ : ℝ) (sa : S × A) : ℝ :=
  ∑' k : ℕ, γ ^ k *
    ((fun v ↦ targetKernelMatrix P πb ρ *ᵥ v)^[k] (fun p : S × A ↦ R p.1 p.2)) sa

lemma bellmanTargetFixedPoint_def [Fintype S] [Fintype A] (P : S → A → S → ℝ)
    (R : S → A → ℝ) (πb : Matrix S A ℝ) (ρ : S → A → ℝ) (γ : ℝ) :
    bellmanTargetFixedPoint P R πb ρ γ = fun sa ↦
      ∑' k : ℕ, γ ^ k *
        ((fun v ↦ targetKernelMatrix P πb ρ *ᵥ v)^[k] (fun p : S × A ↦ R p.1 p.2)) sa := by
  rfl

/-- Multi-step trace operator
$[\mathcal{T}_c(Q)](s,a) = \sum_{i=0}^{n-1} \gamma^i (M_{\pi_b, c}^i Q)(s,a)
= \sum_{i=0}^{n-1} \gamma^i \mathbb{E}_{\pi_b}[\prod_{j=1}^i c(S_j,A_j) Q(S_i,A_i)
\mid S_0=s, A_0=a]$. -/
def traceOp [Fintype S] [Fintype A] (P : S → A → S → ℝ) (πb : Matrix S A ℝ)
    (c : S → A → ℝ) (γ : ℝ) (n : ℕ) (Q : S × A → ℝ) (sa : S × A) : ℝ :=
  ∑ i ∈ Finset.range n, γ ^ i * ((fun v ↦ targetKernelMatrix P πb c *ᵥ v)^[i] Q) sa

lemma traceOp_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (πb : Matrix S A ℝ)
    (c : S → A → ℝ) (γ : ℝ) (n : ℕ) (Q : S × A → ℝ) :
    traceOp P πb c γ n Q = fun sa ↦
      ∑ i ∈ Finset.range n, γ ^ i *
        ((fun v ↦ targetKernelMatrix P πb c *ᵥ v)^[i] Q) sa := by
  rfl

@[simp, grind =]
lemma traceOp_zero [Fintype S] [Fintype A] (P : S → A → S → ℝ) (πb : Matrix S A ℝ)
    (c : S → A → ℝ) (γ : ℝ) (n : ℕ) :
    traceOp P πb c γ n 0 = 0 := by
  ext sa
  have hzero (i : ℕ) : ((fun v ↦ targetKernelMatrix P πb c *ᵥ v)^[i] (0 : S × A → ℝ)) = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, Matrix.mulVec_zero]
  simp [traceOp_def, hzero]

/-- Generalized Bellman operator
$\mathcal{B}_{c,\rho}(Q) = \mathcal{T}_c(\mathcal{H}_\rho(Q) - Q) + Q$. -/
def genBellmanOp [Fintype S] [Fintype A] (P : S → A → S → ℝ) (R : S → A → ℝ)
    (πb : Matrix S A ℝ) (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (Q : S × A → ℝ) :
    S × A → ℝ :=
  traceOp P πb c γ n (bellmanTargetOp P R πb ρ γ Q - Q) + Q

lemma genBellmanOp_def [Fintype S] [Fintype A] (P : S → A → S → ℝ) (R : S → A → ℝ)
    (πb : Matrix S A ℝ) (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (Q : S × A → ℝ) :
    genBellmanOp P R πb c ρ γ n Q =
      traceOp P πb c γ n (bellmanTargetOp P R πb ρ γ Q - Q) + Q := by rfl

@[simp, grind =]
lemma genBellmanOp_apply [Fintype S] [Fintype A] (P : S → A → S → ℝ) (R : S → A → ℝ)
    (πb : Matrix S A ℝ) (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (Q : S × A → ℝ) (sa : S × A) :
    genBellmanOp P R πb c ρ γ n Q sa =
      traceOp P πb c γ n (bellmanTargetOp P R πb ρ γ Q - Q) sa + Q sa := by rfl

/-- Asynchronous generalized Bellman operator
$\tilde{\mathcal{B}}_{c,\rho}(Q) = \mathcal{K}_{SA}\mathcal{B}_{c,\rho}(Q) +
(I - \mathcal{K}_{SA}) Q = \mathcal{K}_{SA}\mathcal{T}_c(\mathcal{H}_\rho(Q) - Q) + Q$. -/
noncomputable def asyncGenBellmanOp [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) (πb : Matrix S A ℝ) (c ρ : S → A → ℝ) (γ : ℝ)
    (n : ℕ) (Q : S × A → ℝ) : S × A → ℝ :=
  fun sa ↦ stateActionStationary P πb sa *
    traceOp P πb c γ n (bellmanTargetOp P R πb ρ γ Q - Q) sa + Q sa

lemma asyncGenBellmanOp_def [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) (πb : Matrix S A ℝ) (c ρ : S → A → ℝ) (γ : ℝ)
    (n : ℕ) (Q : S × A → ℝ) :
    asyncGenBellmanOp P R πb c ρ γ n Q = fun sa ↦
      stateActionStationary P πb sa *
        traceOp P πb c γ n (bellmanTargetOp P R πb ρ γ Q - Q) sa + Q sa := by rfl

@[simp, grind =]
lemma asyncGenBellmanOp_apply [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (R : S → A → ℝ) (πb : Matrix S A ℝ) (c ρ : S → A → ℝ) (γ : ℝ)
    (n : ℕ) (Q : S × A → ℝ) (sa : S × A) :
    asyncGenBellmanOp P R πb c ρ γ n Q sa =
      stateActionStationary P πb sa *
        traceOp P πb c γ n (bellmanTargetOp P R πb ρ γ Q - Q) sa + Q sa := by rfl

/-- Temporal difference
$\Delta(s, a, s', a', Q) = \mathcal{R}(s,a) + \gamma \rho(s',a') Q(s',a') - Q(s,a)$. -/
def tdError (R : S → A → ℝ) (ρ : S → A → ℝ) (γ : ℝ) (sa sa' : S × A) (Q : S × A → ℝ) : ℝ :=
  R sa.1 sa.2 + γ * ρ sa'.1 sa'.2 * Q sa' - Q sa

lemma tdError_def (R : S → A → ℝ) (ρ : S → A → ℝ) (γ : ℝ) (sa sa' : S × A)
    (Q : S × A → ℝ) :
    tdError R ρ γ sa sa' Q = R sa.1 sa.2 + γ * ρ sa'.1 sa'.2 * Q sa' - Q sa := by rfl

/-- Sample-based stochastic approximation operator $F(Q, y)$ on windows
$y \in (\mathcal{S} \times \mathcal{A})^{n+1}$ (Appendix A.6). -/
noncomputable def saUpdateOp (R : S → A → ℝ) (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ)
    (Q : S × A → ℝ) (y : Fin (n + 1) → S × A) (sa : S × A) : ℝ :=
  (by classical exact if y 0 = sa then (1 : ℝ) else 0) *
    ∑ i : Fin n, γ ^ i.1 *
      (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
      tdError R ρ γ (y i.castSucc) (y i.succ) Q + Q sa

lemma saUpdateOp_def (R : S → A → ℝ) (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ)
    (Q : S × A → ℝ) (y : Fin (n + 1) → S × A) :
    saUpdateOp R c ρ γ n Q y = fun sa ↦
      (by classical exact if y 0 = sa then (1 : ℝ) else 0) *
        ∑ i : Fin n, γ ^ i.1 *
          (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
          tdError R ρ γ (y i.castSucc) (y i.succ) Q + Q sa := by rfl

@[simp, grind =]
lemma saUpdateOp_apply (R : S → A → ℝ) (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ)
    (Q : S × A → ℝ) (y : Fin (n + 1) → S × A) (sa : S × A) :
    saUpdateOp R c ρ γ n Q y sa =
      (by classical exact if y 0 = sa then (1 : ℝ) else 0) *
        ∑ i : Fin n, γ ^ i.1 *
          (∏ j : Fin i.1, c (y ⟨j.1 + 1, by omega⟩).1 (y ⟨j.1 + 1, by omega⟩).2) *
          tdError R ρ γ (y i.castSucc) (y i.succ) Q + Q sa := by rfl

/-- Generic multi-step off-policy TD-learning iterates $\{Q_k\}_{k \ge 0}$ generated by
Algorithm 1 along a state-action trajectory $\{(S_k, A_k)\}$. -/
noncomputable def offPolicyTDAlg (R : S → A → ℝ) (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ)
    (α : ℕ → ℝ) (Q₀ : S × A → ℝ) (traj : ℕ → S × A) : ℕ → S × A → ℝ
  | 0 => Q₀
  | k + 1 => fun sa ↦
      let Qk := offPolicyTDAlg R c ρ γ n α Q₀ traj k
      let y : Fin (n + 1) → S × A := fun i ↦ traj (k + i.1)
      Qk sa + α k * (saUpdateOp R c ρ γ n Qk y sa - Qk sa)

@[simp, grind =]
lemma offPolicyTDAlg_zero (R c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (α : ℕ → ℝ)
    (Q₀ : S × A → ℝ) (traj : ℕ → S × A) :
    offPolicyTDAlg R c ρ γ n α Q₀ traj 0 = Q₀ := by rfl

lemma offPolicyTDAlg_succ (R c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (α : ℕ → ℝ)
    (Q₀ : S × A → ℝ) (traj : ℕ → S × A) (k : ℕ) :
    offPolicyTDAlg R c ρ γ n α Q₀ traj (k + 1) =
      offPolicyTDAlg R c ρ γ n α Q₀ traj k +
        α k • (saUpdateOp R c ρ γ n (offPolicyTDAlg R c ρ γ n α Q₀ traj k)
          (fun i : Fin (n + 1) ↦ traj (k + i.1)) -
          offPolicyTDAlg R c ρ γ n α Q₀ traj k) := by
  ext sa
  simp [offPolicyTDAlg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

end BellmanAndAlgorithm

/-! ### 4. Substochastic matrices with modulus, mixing times, and algorithm variants -/

section SubstochasticMixingAndVariants

variable {d S A : Type*}

/-- A real square matrix $M \in \mathbb{R}^{d \times d}$ is substochastic with modulus
$\beta \in [0, 1]$ iff $M_{ij} \ge 0$ for all $i, j$ and $\sum_j M_{ij} \le 1 - \beta$ for all
$i$. -/
def IsSubstochasticWithModulus [Fintype d] (M : Matrix d d ℝ) (β : ℝ) : Prop :=
  β ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ i j : d, 0 ≤ M i j) ∧ ∀ i : d, ∑ j : d, M i j ≤ 1 - β

lemma isSubstochasticWithModulus_def [Fintype d] (M : Matrix d d ℝ) (β : ℝ) :
    IsSubstochasticWithModulus M β =
      (β ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ i j : d, 0 ≤ M i j) ∧ ∀ i : d, ∑ j : d, M i j ≤ 1 - β) := by
  rfl

@[simp, grind =]
lemma isSubstochasticWithModulus_iff [Fintype d] {M : Matrix d d ℝ} {β : ℝ} :
    IsSubstochasticWithModulus M β ↔
      0 ≤ β ∧ β ≤ 1 ∧ (∀ i j : d, 0 ≤ M i j) ∧ ∀ i : d, ∑ j : d, M i j ≤ 1 - β := by
  simp only [isSubstochasticWithModulus_def, Set.mem_Icc, and_assoc]

lemma IsSubstochasticWithModulus.beta_nonneg [Fintype d] {M : Matrix d d ℝ} {β : ℝ}
    (h : IsSubstochasticWithModulus M β) : 0 ≤ β := h.1.1

lemma IsSubstochasticWithModulus.beta_le_one [Fintype d] {M : Matrix d d ℝ} {β : ℝ}
    (h : IsSubstochasticWithModulus M β) : β ≤ 1 := h.1.2

lemma IsSubstochasticWithModulus.nonneg [Fintype d] {M : Matrix d d ℝ} {β : ℝ}
    (h : IsSubstochasticWithModulus M β) (i j : d) : 0 ≤ M i j := h.2.1 i j

lemma IsSubstochasticWithModulus.row_sum_le [Fintype d] {M : Matrix d d ℝ} {β : ℝ}
    (h : IsSubstochasticWithModulus M β) (i : d) : ∑ j : d, M i j ≤ 1 - β := h.2.2 i

lemma IsSubstochasticWithModulus.isRowSubstochastic [Fintype d] {M : Matrix d d ℝ} {β : ℝ}
    (h : IsSubstochasticWithModulus M β) : Matrix.IsRowSubstochastic M :=
  Matrix.isRowSubstochastic_iff.mpr
    ⟨h.nonneg, fun i ↦ (h.row_sum_le i).trans (sub_le_self 1 h.beta_nonneg)⟩

/-- State mixing time
$t_\delta(\mathcal{MC}_S) =
\min \{k \ge 0 : \max_s \|P^k(s,\cdot) - \kappa_S(\cdot)\|_{\mathrm{TV}} \le \delta\}$. -/
noncomputable def stateMixingTime [Fintype S] [DecidableEq S] [Fintype A]
    (P : S → A → S → ℝ) (πb : Matrix S A ℝ) (δ : ℝ) : ℕ :=
  (mdpPolicyTransitionMatrix P πb).mixingTime (behaviorStateStationary P πb) δ

lemma stateMixingTime_def [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ)
    (πb : Matrix S A ℝ) (δ : ℝ) :
    stateMixingTime P πb δ =
      (mdpPolicyTransitionMatrix P πb).mixingTime (behaviorStateStationary P πb) δ := by rfl

/-- Shifted $n$-step mixing horizon $\tau_{\delta, n} = t_\delta(\mathcal{MC}_S) + n + 1$. -/
noncomputable def tauMix [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ)
    (πb : Matrix S A ℝ) (δ : ℝ) (n : ℕ) : ℕ :=
  stateMixingTime P πb δ + n + 1

lemma tauMix_def [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ)
    (πb : Matrix S A ℝ) (δ : ℝ) (n : ℕ) :
    tauMix P πb δ n = stateMixingTime P πb δ + n + 1 := by rfl

lemma one_le_tauMix [Fintype S] [DecidableEq S] [Fintype A] (P : S → A → S → ℝ)
    (πb : Matrix S A ℝ) (δ : ℝ) (n : ℕ) : 1 ≤ tauMix P πb δ n := by
  rw [tauMix_def]; omega

/-- Standard importance sampling ratio
$c(s,a) = \rho(s,a) = \pi(a \mid s) / \pi_b(a \mid s)$ (Vanilla IS, and $\rho$ in
$Q^\pi(\lambda)$, $\mathrm{TB}(\lambda)$, $\mathrm{Retrace}(\lambda)$). -/
noncomputable def vanillaISC (π πb : Matrix S A ℝ) (s : S) (a : A) : ℝ :=
  π s a / πb s a

lemma vanillaISC_def (π πb : Matrix S A ℝ) :
    vanillaISC π πb = fun s a ↦ π s a / πb s a := by rfl

@[simp, grind =]
lemma vanillaISC_apply (π πb : Matrix S A ℝ) (s : S) (a : A) :
    vanillaISC π πb s a = π s a / πb s a := by rfl

/-- Constant trace parameter $c(s,a) = \lambda$ for $Q^\pi(\lambda)$. -/
def qPiLambdaC (lam : ℝ) (_ : S) (_ : A) : ℝ := lam

lemma qPiLambdaC_def (lam : ℝ) : qPiLambdaC (S := S) (A := A) lam = fun _ _ ↦ lam := by rfl

@[simp, grind =]
lemma qPiLambdaC_apply (lam : ℝ) (s : S) (a : A) : qPiLambdaC lam s a = lam := by rfl

/-- Tree-Backup trace ratio $c(s,a) = \lambda \pi(a \mid s)$ for $\mathrm{TB}(\lambda)$. -/
def tbLambdaC (lam : ℝ) (π : Matrix S A ℝ) (s : S) (a : A) : ℝ := lam * π s a

lemma tbLambdaC_def (lam : ℝ) (π : Matrix S A ℝ) :
    tbLambdaC lam π = fun s a ↦ lam * π s a := by rfl

@[simp, grind =]
lemma tbLambdaC_apply (lam : ℝ) (π : Matrix S A ℝ) (s : S) (a : A) :
    tbLambdaC lam π s a = lam * π s a := by rfl

/-- Retrace$(\lambda)$ trace ratio $c(s,a) = \lambda \min(1, \pi(a \mid s) / \pi_b(a \mid s))$. -/
noncomputable def retraceLambdaC (lam : ℝ) (π πb : Matrix S A ℝ) (s : S) (a : A) : ℝ :=
  lam * min 1 (π s a / πb s a)

lemma retraceLambdaC_def (lam : ℝ) (π πb : Matrix S A ℝ) :
    retraceLambdaC lam π πb = fun s a ↦ lam * min 1 (π s a / πb s a) := by rfl

@[simp, grind =]
lemma retraceLambdaC_apply (lam : ℝ) (π πb : Matrix S A ℝ) (s : S) (a : A) :
    retraceLambdaC lam π πb s a = lam * min 1 (π s a / πb s a) := by rfl

/-- Truncated importance sampling ratio $\min(\bar{c}, \pi(a \mid s) / \pi_b(a \mid s))$ for
$Q$-trace. -/
noncomputable def qTraceC (cbar : ℝ) (π πb : Matrix S A ℝ) (s : S) (a : A) : ℝ :=
  min cbar (π s a / πb s a)

lemma qTraceC_def (cbar : ℝ) (π πb : Matrix S A ℝ) :
    qTraceC cbar π πb = fun s a ↦ min cbar (π s a / πb s a) := by rfl

@[simp, grind =]
lemma qTraceC_apply (cbar : ℝ) (π πb : Matrix S A ℝ) (s : S) (a : A) :
    qTraceC cbar π πb s a = min cbar (π s a / πb s a) := by rfl

end SubstochasticMixingAndVariants

end Papers.arxiv_2106_12729
