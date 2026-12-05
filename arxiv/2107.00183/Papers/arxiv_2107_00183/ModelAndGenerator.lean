module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan-Qi Ma, Quan-Lin Li, Yi-Han Liu, Yan-Xia
   Chang, "Stochastic Performance Modeling for Practical Byzantine Fault Tolerance Consensus in
   Blockchain", arXiv:2107.00183 (v1), https://arxiv.org/abs/2107.00183. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Queueing.HypoexponentialMoments

/-!
# Stochastic PBFT Consensus Model and Level-Independent QBD Generator

Formalization of Sections 2 and 3 (through Equation `(1)`) of Fan-Qi Ma, Quan-Lin Li, Yi-Han Liu,
and Yan-Xia Chang, *Stochastic Performance Modeling for Practical Byzantine Fault Tolerance
Consensus in Blockchain* (`arXiv:2107.00183v1`), modeling an $N = 3f + 1$ PBFT blockchain network
with Poisson package arrivals of rate $\lambda > 0$ and node consensus verification rate $\mu > 0$
as a level-independent quasi-birth-and-death (QBD) process on
$\Omega = \{(0,0)\} \cup \bigcup_{k=1}^\infty \{(k,0), \dots, (k,2f)\}$.

## Main declarations

* `Papers.arxiv_2107_00183.pbftNodeCount`, `Papers.arxiv_2107_00183.pbftQuorumCount`,
  `Papers.arxiv_2107_00183.pbftMajorNodeProb`, `Papers.arxiv_2107_00183.pbftServiceRates`,
  `Papers.arxiv_2107_00183.pbftTrafficIntensity`: PBFT network parameters $N = 3f + 1$, quorum
  $2f + 1$, uniform major-node probability $1 / N$, phase-dependent verification rates
  $\mu_m = (N - m)\mu$, and traffic intensity $\rho = (\lambda/\mu)\sum_{k=0}^{2f}(N - k)^{-1}$.
* `Papers.arxiv_2107_00183.pbftThreeStageMeasure`,
  `Papers.arxiv_2107_00183.integral_id_pbftThreeStageMeasure`,
  `Papers.arxiv_2107_00183.integral_sq_pbftThreeStageMeasure`,
  `Papers.arxiv_2107_00183.integral_id_pbftThreeStageMeasure_const`: Remark 1 generalized
  Erlang distribution of order 3 for heterogeneous *prepare*, *commit*, and *reply* rates
  $(\mu_1, \mu_2, \mu_3)$.
* `Papers.arxiv_2107_00183.PBFTState`, `Papers.arxiv_2107_00183.pbftLevel`,
  `Papers.arxiv_2107_00183.pbftBlockB1`, `Papers.arxiv_2107_00183.pbftBlockB0`,
  `Papers.arxiv_2107_00183.pbftBlockB2`, `Papers.arxiv_2107_00183.pbftBlockA0`,
  `Papers.arxiv_2107_00183.pbftBlockA1`, `Papers.arxiv_2107_00183.pbftBlockA2`,
  `Papers.arxiv_2107_00183.pbftGenerator`: QBD state space, level decomposition, block matrices
  $B_1, B_0, B_2, A_0, A_1, A_2$ of Equation `(1)`, block-row conservativity, and full generator
  $Q$.

## Source correspondence

All references below are to `LiQL-PBFT-2021-0701.tex`
(`arXiv:2107.00183v1`):
* Section 2 (lines 227–299, Figure 1): `pbftNodeCount`, `pbftQuorumCount`, `pbftMajorNodeProb`,
  `pbftServiceRates`, `pbftTrafficIntensity`.
* Section 2, Remark 1 (lines 301–310): `pbftThreeStageMeasure`,
  `integral_id_pbftThreeStageMeasure`, `integral_sq_pbftThreeStageMeasure`,
  `integral_id_pbftThreeStageMeasure_const`.
* Section 3, Figure 2 & Equation `(1)` (``, lines 321–407): `PBFTState`,
  `pbftLevel`, `pbftBlockB1`, `pbftBlockB0`, `pbftBlockB2`, `pbftBlockA0`, `pbftBlockA1`,
  `pbftBlockA2`, `pbftGenerator`, and block-row conservativity lemmas.

## Formalization Notes

In Section 3 (line 347), the prose writes $\mathrm{Level}\ 0 = \{(0,0), \dots, (0,2f)\}$, whereas
Figure 2, Equation `(1)` ($B_1 = -\lambda$ is $1 \times 1$, $B_0$ is $1 \times (2f+1)$, $B_2$ is
$(2f+1) \times 1$), and Theorem 2 ($\pi_0 = (\pi_{0,0})$ is $1$-dimensional) restrict Level $0$ to
the single idle state $(0,0)$. `PBFTState` and `pbftLevel` formalize the true state space
$\Omega = \{(0,0)\} \cup \bigcup_{k=1}^\infty \{(k,0), \dots, (k,2f)\}$.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2107_00183

/-! ### Section 2: PBFT Network Parameters and Consensus Verification Rates -/

/-- Total number of nodes $N = 3f + 1$ in a PBFT blockchain network tolerating at most $f$
Byzantine faulty nodes. -/
def pbftNodeCount (f : ℕ) : ℕ := 3 * f + 1

/-- Definitional evaluation of `pbftNodeCount`. -/
@[simp, grind =] lemma pbftNodeCount_apply (f : ℕ) : pbftNodeCount f = 3 * f + 1 := rfl

/-- Quorum size $2f + 1$ required to advance through the *prepare*, *commit*, and *reply* stages
of PBFT consensus. -/
def pbftQuorumCount (f : ℕ) : ℕ := 2 * f + 1

/-- Definitional evaluation of `pbftQuorumCount`. -/
@[simp, grind =] lemma pbftQuorumCount_apply (f : ℕ) : pbftQuorumCount f = 2 * f + 1 := rfl

/-- Uniform probability $1 / N = 1 / (3f + 1)$ that any given node is selected as the major
(primary) node for a consensus round. -/
noncomputable def pbftMajorNodeProb (f : ℕ) : ℝ := 1 / (pbftNodeCount f : ℝ)

/-- Definitional evaluation of `pbftMajorNodeProb`. -/
@[simp, grind =] lemma pbftMajorNodeProb_apply (f : ℕ) :
    pbftMajorNodeProb f = 1 / (pbftNodeCount f : ℝ) := rfl

/-- Positivity of the major-node selection probability $1 / (3f + 1) > 0$. -/
lemma pbftMajorNodeProb_pos (f : ℕ) : 0 < pbftMajorNodeProb f := by
  rw [pbftMajorNodeProb_apply, pbftNodeCount_apply]
  positivity

/-- Effective consensus verification transition rate $(N - m)\mu$ when $m \in \{0, \dots, 2f\}$
nodes have already verified the active transaction package and each node completes the
three-stage verification at rate $\mu$. -/
noncomputable def pbftServiceRates (f : ℕ) (μ : ℝ) (m : Fin (2 * f + 1)) : ℝ :=
  ((pbftNodeCount f - m.val : ℕ) : ℝ) * μ

/-- Definitional evaluation of `pbftServiceRates`. -/
@[simp, grind =] lemma pbftServiceRates_apply (f : ℕ) (μ : ℝ) (m : Fin (2 * f + 1)) :
    pbftServiceRates f μ m = ((pbftNodeCount f - m.val : ℕ) : ℝ) * μ := rfl

/-- When $\mu > 0$, every phase transition rate $(N - m)\mu$ for $0 \le m \le 2f$ is strictly
positive because $N - m \ge f + 1 \ge 1$. -/
lemma pbftServiceRates_pos {μ : ℝ} (hμ : 0 < μ) (f : ℕ) (m : Fin (2 * f + 1)) :
    0 < pbftServiceRates f μ m := by
  rw [pbftServiceRates_apply, pbftNodeCount_apply]
  have hcast : (0 : ℝ) < ((3 * f + 1 - m.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  exact mul_pos hcast hμ

/-- Traffic intensity $\rho = \frac{\lambda}{\mu} \sum_{k=0}^{2f} \frac{1}{N - k}$ governing
the stability of the PBFT consensus queueing model. -/
noncomputable def pbftTrafficIntensity (f : ℕ) (lam μ : ℝ) : ℝ :=
  (lam / μ) * ∑ k ∈ Finset.range (2 * f + 1), 1 / ((pbftNodeCount f - k : ℕ) : ℝ)

/-- Definitional evaluation of `pbftTrafficIntensity`. -/
@[simp, grind =] lemma pbftTrafficIntensity_apply (f : ℕ) (lam μ : ℝ) :
    pbftTrafficIntensity f lam μ =
      (lam / μ) * ∑ k ∈ Finset.range (2 * f + 1), 1 / ((pbftNodeCount f - k : ℕ) : ℝ) := rfl

/-- Exact equality between `pbftTrafficIntensity f lam μ` and the general hypoexponential queue
utilization `ProbabilityTheory.hypoQueueUtilization lam (pbftServiceRates f μ)`. -/
theorem pbftTrafficIntensity_eq_hypoQueueUtilization (f : ℕ) (lam μ : ℝ) :
    pbftTrafficIntensity f lam μ =
      ProbabilityTheory.hypoQueueUtilization lam (pbftServiceRates f μ) := by
  rw [pbftTrafficIntensity_apply, ProbabilityTheory.hypoQueueUtilization_apply,
    ← Fin.sum_univ_eq_sum_range]
  simp only [pbftServiceRates_apply, one_div, mul_inv, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [div_eq_mul_inv]
  ring

/-- Equivalence between the canonical underloaded predicate
`ProbabilityTheory.IsHypoQueueUnderloaded lam (pbftServiceRates f μ)` and the paper's stability
criterion $\rho < 1$ for positive $\lambda$ and $\mu$. -/
theorem isHypoQueueUnderloaded_pbftServiceRates_iff {f : ℕ} {lam μ : ℝ}
    (hlam : 0 < lam) (hμ : 0 < μ) :
    ProbabilityTheory.IsHypoQueueUnderloaded lam (pbftServiceRates f μ) ↔
      pbftTrafficIntensity f lam μ < 1 := by
  rw [pbftTrafficIntensity_eq_hypoQueueUtilization f lam μ]
  exact ⟨fun h ↦ h.utilization_lt_one,
    fun hρ ↦ ⟨hlam, fun m ↦ pbftServiceRates_pos hμ f m, hρ⟩⟩

/-! ### Section 2, Remark 1: Order-3 Generalized Erlang Stage Duration -/

/-- Distribution of the total three-stage (*prepare*, *commit*, *reply*) consensus duration for a
single node when the three stages have independent exponential rates
$\mu_{\mathrm{stages}} = (\mu_1, \mu_2, \mu_3)$: a generalized Erlang (hypoexponential)
distribution of order 3 (`TauCeti.Probability.hypoexponentialMeasure`). -/
noncomputable def pbftThreeStageMeasure (μStages : Fin 3 → ℝ) : Measure ℝ :=
  TauCeti.Probability.hypoexponentialMeasure μStages

/-- Mean three-stage consensus duration $\mathbb{E}[T_{\mathrm{stage}}] = \mu_1^{-1} +
\mu_2^{-1} + \mu_3^{-1}$ under independent exponential stage rates $(\mu_1, \mu_2, \mu_3)$. -/
theorem integral_id_pbftThreeStageMeasure {μStages : Fin 3 → ℝ} (hμ : ∀ j, 0 < μStages j) :
    ∫ x, x ∂(pbftThreeStageMeasure μStages) =
      (μStages 0)⁻¹ + (μStages 1)⁻¹ + (μStages 2)⁻¹ := by
  rw [pbftThreeStageMeasure, ← ProbabilityTheory.hypoServiceFirstMoment_eq_integral hμ,
    ProbabilityTheory.hypoServiceFirstMoment_apply, Fin.sum_univ_three]

/-- Second raw moment $\mathbb{E}[T_{\mathrm{stage}}^2] = (\mu_1^{-1} + \mu_2^{-1} +
\mu_3^{-1})^2 + (\mu_1^{-2} + \mu_2^{-2} + \mu_3^{-2})$ of the order-3 generalized Erlang
consensus stage duration. -/
theorem integral_sq_pbftThreeStageMeasure {μStages : Fin 3 → ℝ} (hμ : ∀ j, 0 < μStages j) :
    ∫ x, x ^ 2 ∂(pbftThreeStageMeasure μStages) =
      ((μStages 0)⁻¹ + (μStages 1)⁻¹ + (μStages 2)⁻¹) ^ 2 +
        ((μStages 0)⁻¹ ^ 2 + (μStages 1)⁻¹ ^ 2 + (μStages 2)⁻¹ ^ 2) := by
  rw [pbftThreeStageMeasure, ← ProbabilityTheory.hypoServiceSecondMoment_eq_integral_sq hμ,
    ProbabilityTheory.hypoServiceSecondMoment_apply, Fin.sum_univ_three, Fin.sum_univ_three]

/-- Specialization of `integral_id_pbftThreeStageMeasure` to equal stage rates $(\mu, \mu, \mu)$:
an Erlang-3 distribution with mean $3 / \mu$. -/
theorem integral_id_pbftThreeStageMeasure_const {μ : ℝ} (hμ : 0 < μ) :
    ∫ x, x ∂(pbftThreeStageMeasure (fun _ : Fin 3 ↦ μ)) = 3 / μ := by
  rw [integral_id_pbftThreeStageMeasure (fun _ ↦ hμ)]
  ring

/-! ### Section 3: State Space and Level-Independent QBD Infinitesimal Generator -/

/-- State space $\Omega = \{(0,0)\} \cup \bigcup_{k=1}^\infty \{(k,0), \dots, (k,2f)\}$ of the
two-dimensional continuous-time Markov process $\{(K(t), M(t)) : t \ge 0\}$, represented via
`ProbabilityTheory.HypoQueueInfState (2 * f + 1)` where `none` is the idle state $(0, 0)$ and
`some (n, m)` is $(n + 1, m)$ with $n + 1 \ge 1$ packages and $m \in \{0, \dots, 2f\}$ verified
nodes. -/
abbrev PBFTState (f : ℕ) : Type := ProbabilityTheory.HypoQueueInfState (2 * f + 1)

/-- Level partition of `PBFTState f`: Level $0 = \{(0,0)\}$ consists of the single idle state
`none`, and Level $k = \{(k,0), \dots, (k,2f)\}$ for $k = n + 1 \ge 1$ has $2f + 1$ phase
states. -/
def pbftLevel (f : ℕ) : ℕ → Set (PBFTState f)
  | 0 => {none}
  | n + 1 => Set.range fun m : Fin (2 * f + 1) ↦ some (n, m)

/-- Boundary block $B_1 = (-\lambda)$ of size $1 \times 1$ in Equation `(1)`. -/
def pbftBlockB1 (lam : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ -lam

/-- Definitional equation for `pbftBlockB1`. -/
lemma pbftBlockB1_def (lam : ℝ) : pbftBlockB1 lam = fun _ _ ↦ -lam := rfl

/-- Boundary upward block $B_0 = \lambda(1, 0, \dots, 0)$ of size $1 \times (2f + 1)$ in
Equation `(1)`. -/
def pbftBlockB0 (f : ℕ) (lam : ℝ) : Matrix (Fin 1) (Fin (2 * f + 1)) ℝ :=
  fun _ m ↦ if m = 0 then lam else 0

/-- Definitional equation for `pbftBlockB0`. -/
lemma pbftBlockB0_def (f : ℕ) (lam : ℝ) :
    pbftBlockB0 f lam = fun _ m ↦ if m = 0 then lam else 0 := rfl

/-- Boundary downward block $B_2 = (N - 2f)\mu(0, \dots, 0, 1)^\top$ of size $(2f + 1) \times 1$
in Equation `(1)`. -/
noncomputable def pbftBlockB2 (f : ℕ) (μ : ℝ) : Matrix (Fin (2 * f + 1)) (Fin 1) ℝ :=
  fun m _ ↦ if m = Fin.last (2 * f) then ((pbftNodeCount f - 2 * f : ℕ) : ℝ) * μ else 0

/-- Definitional equation for `pbftBlockB2`. -/
lemma pbftBlockB2_def (f : ℕ) (μ : ℝ) :
    pbftBlockB2 f μ =
      fun m _ ↦ if m = Fin.last (2 * f) then ((pbftNodeCount f - 2 * f : ℕ) : ℝ) * μ else 0 := rfl

/-- Repeating upward arrival block $A_0 = \lambda I_{2f+1}$ of size $(2f + 1) \times (2f + 1)$ in
Equation `(1)`. -/
def pbftBlockA0 (f : ℕ) (lam : ℝ) : Matrix (Fin (2 * f + 1)) (Fin (2 * f + 1)) ℝ :=
  ProbabilityTheory.hypoQBDUpward (2 * f + 1) lam

/-- Definitional equation for `pbftBlockA0`. -/
lemma pbftBlockA0_def (f : ℕ) (lam : ℝ) :
    pbftBlockA0 f lam = ProbabilityTheory.hypoQBDUpward (2 * f + 1) lam := rfl

/-- Repeating intra-level phase-transition block $A_1$ of size $(2f + 1) \times (2f + 1)$ in
Equation `(1)`. -/
noncomputable def pbftBlockA1 (f : ℕ) (lam μ : ℝ) :
    Matrix (Fin (2 * f + 1)) (Fin (2 * f + 1)) ℝ :=
  ProbabilityTheory.hypoQBDIntra lam (pbftServiceRates f μ)

/-- Definitional equation for `pbftBlockA1`. -/
lemma pbftBlockA1_def (f : ℕ) (lam μ : ℝ) :
    pbftBlockA1 f lam μ = ProbabilityTheory.hypoQBDIntra lam (pbftServiceRates f μ) := rfl

/-- Repeating downward block-completion block $A_2$ of size $(2f + 1) \times (2f + 1)$ in
Equation `(1)`. -/
noncomputable def pbftBlockA2 (f : ℕ) (μ : ℝ) : Matrix (Fin (2 * f + 1)) (Fin (2 * f + 1)) ℝ :=
  ProbabilityTheory.hypoQBDDownward (2 * f + 1) (pbftServiceRates f μ)

/-- Definitional equation for `pbftBlockA2`. -/
lemma pbftBlockA2_def (f : ℕ) (μ : ℝ) :
    pbftBlockA2 f μ = ProbabilityTheory.hypoQBDDownward (2 * f + 1) (pbftServiceRates f μ) := rfl

/-- Diagonal entries of `pbftBlockA1` equal $-(N - m)\mu - \lambda$, matching Equation `(1)`. -/
lemma pbftBlockA1_diag (f : ℕ) (lam μ : ℝ) (m : Fin (2 * f + 1)) :
    pbftBlockA1 f lam μ m m = -(((pbftNodeCount f - m.val : ℕ) : ℝ) * μ) - lam := by
  simp only [pbftBlockA1, ProbabilityTheory.hypoQBDIntra_apply,
    ProbabilityTheory.hypoPhaseMatrix_apply, ↓reduceIte, pbftServiceRates_apply]
  ring

/-- Superdiagonal entries $(m, m + 1)$ of `pbftBlockA1` equal $(N - m)\mu$, matching
Equation `(1)`. -/
lemma pbftBlockA1_superdiag (f : ℕ) (lam μ : ℝ) (m : Fin (2 * f)) :
    pbftBlockA1 f lam μ m.castSucc m.succ = ((pbftNodeCount f - m.val : ℕ) : ℝ) * μ := by
  simp only [pbftBlockA1, ProbabilityTheory.hypoQBDIntra_apply,
    ProbabilityTheory.hypoPhaseMatrix_apply, pbftServiceRates_apply, Fin.val_castSucc,
    Fin.val_succ, m.castSucc_lt_succ.ne, ↓reduceIte, neg_neg]

/-- Bottom-left entry $(2f, 0)$ of `pbftBlockA2` equals $(N - 2f)\mu$, matching Equation `(1)`. -/
lemma pbftBlockA2_bottom_left (f : ℕ) (μ : ℝ) :
    pbftBlockA2 f μ (Fin.last (2 * f)) 0 = ((pbftNodeCount f - 2 * f : ℕ) : ℝ) * μ := by
  simp [pbftBlockA2, ProbabilityTheory.hypoQBDDownward_apply, pbftServiceRates_apply]

/-- Boundary Level-0 row sum $B_1 \mathbf{1}_1 + B_0 \mathbf{1}_{2f+1} = 0$. -/
theorem pbftBlockB1_add_B0_row_sum (f : ℕ) (lam : ℝ) :
    (pbftBlockB1 lam 0 0) + ∑ m : Fin (2 * f + 1), pbftBlockB0 f lam 0 m = 0 := by
  simp only [pbftBlockB1, pbftBlockB0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Repeating Level-$k$ ($k \ge 2$) row sum $((A_2 + A_1 + A_0)\mathbf{1}_{2f+1})_m = 0$ for every
phase $m \in \{0, \dots, 2f\}$. -/
theorem pbftBlockA2_add_A1_add_A0_row_sum (f : ℕ) (lam μ : ℝ) (m : Fin (2 * f + 1)) :
    ∑ j : Fin (2 * f + 1),
      (pbftBlockA2 f μ m j + pbftBlockA1 f lam μ m j + pbftBlockA0 f lam m j) = 0 := by
  simp only [Finset.sum_add_distrib, pbftBlockA2, pbftBlockA1, pbftBlockA0,
    ProbabilityTheory.hypoQBDDownward_apply, ProbabilityTheory.hypoQBDIntra_apply,
    ProbabilityTheory.hypoPhaseMatrix_apply, ProbabilityTheory.hypoQBDUpward_apply,
    pbftServiceRates_apply]
  have hA0 : ∑ j : Fin (2 * f + 1), (if m = j then lam else 0) = lam := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hdiag : ∑ j : Fin (2 * f + 1),
      -(if m = j then lam + ((pbftNodeCount f - j.val : ℕ) : ℝ) * μ else 0) =
      -(lam + ((pbftNodeCount f - m.val : ℕ) : ℝ) * μ) := by
    rw [Fintype.sum_eq_single m]
    · simp
    · intro j hj; simp [hj.symm]
  have hsplit : ∀ j : Fin (2 * f + 1),
      -(if m = j then lam + ((pbftNodeCount f - j.val : ℕ) : ℝ) * μ
        else if m.val + 1 = j.val then -(((pbftNodeCount f - m.val : ℕ) : ℝ) * μ) else 0) =
      -(if m = j then lam + ((pbftNodeCount f - j.val : ℕ) : ℝ) * μ else 0) +
        if m.val + 1 = j.val then ((pbftNodeCount f - m.val : ℕ) : ℝ) * μ else 0 := fun j ↦ by
    split_ifs with h1 h2
    · subst h1; omega
    · ring
    · ring
    · ring
  rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib]
  rw [hA0, hdiag]
  by_cases hlast : m.val + 1 = 2 * f + 1
  · have hA2 : ∑ j : Fin (2 * f + 1),
        (if m.val + 1 = 2 * f + 1 ∧ j = 0 then ((pbftNodeCount f - m.val : ℕ) : ℝ) * μ else 0) =
        ((pbftNodeCount f - m.val : ℕ) : ℝ) * μ := by
      rw [Fintype.sum_eq_single 0]
      · simp [show m.val = 2 * f by omega]
      · intro j hj; simp [hj]
    have hsup : ∑ j : Fin (2 * f + 1),
        (if m.val + 1 = j.val then ((pbftNodeCount f - m.val : ℕ) : ℝ) * μ else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ by omega
    rw [hA2, hsup]
    ring
  · have hA2 : ∑ j : Fin (2 * f + 1),
        (if m.val + 1 = 2 * f + 1 ∧ j = 0 then
          ((pbftNodeCount f - m.val : ℕ) : ℝ) * μ else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ by omega
    let mnext : Fin (2 * f + 1) := ⟨m.val + 1, by omega⟩
    have hsup : ∑ j : Fin (2 * f + 1),
        (if m.val + 1 = j.val then ((pbftNodeCount f - m.val : ℕ) : ℝ) * μ else 0) =
        ((pbftNodeCount f - m.val : ℕ) : ℝ) * μ := by
      rw [Fintype.sum_eq_single mnext]
      · simp [mnext]
      · intro j hj
        exact ite_eq_right fun heq ↦ absurd (Fin.ext (by dsimp [mnext]; omega)) hj
    rw [hA2, hsup]
    ring

/-- Boundary Level-1 row sum $(B_2 \mathbf{1}_1 + (A_1 + A_0)\mathbf{1}_{2f+1})_m = 0$ for every
phase $m \in \{0, \dots, 2f\}$. -/
theorem pbftBlockB2_add_A1_add_A0_row_sum (f : ℕ) (lam μ : ℝ) (m : Fin (2 * f + 1)) :
    pbftBlockB2 f μ m 0 +
      ∑ j : Fin (2 * f + 1), (pbftBlockA1 f lam μ m j + pbftBlockA0 f lam m j) = 0 := by
  have hcol : ∀ j : Fin (2 * f + 1),
      pbftBlockA2 f μ m j = if j = 0 then pbftBlockB2 f μ m 0 else 0 := fun j ↦ by
    simp only [pbftBlockA2, pbftBlockB2, ProbabilityTheory.hypoQBDDownward_apply,
      pbftServiceRates_apply]
    by_cases hj : j = 0
    · subst hj
      by_cases hm : m = Fin.last (2 * f)
      · subst hm; simp
      · have hne : m.val ≠ 2 * f := fun h ↦ hm (Fin.ext h)
        simp [hm, hne]
    · simp [hj]
  have hsumA2 : ∑ j : Fin (2 * f + 1), pbftBlockA2 f μ m j = pbftBlockB2 f μ m 0 := by
    simp_rw [hcol]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hfull := pbftBlockA2_add_A1_add_A0_row_sum f lam μ m
  simp only [Finset.sum_add_distrib] at hfull ⊢
  linarith

/-- Full infinite infinitesimal generator $Q$ of the PBFT QBD Markov process
$\{(K(t), M(t)) : t \ge 0\}$ (Equation `(1)` and Figure 2), realized on
`ProbabilityTheory.hypoInfGen`. -/
noncomputable def pbftGenerator (f : ℕ) (lam μ : ℝ) : PBFTState f → PBFTState f → ℝ :=
  ProbabilityTheory.hypoInfGen lam (pbftServiceRates f μ)

/-- Definitional evaluation of `pbftGenerator`. -/
@[simp, grind =] lemma pbftGenerator_apply (f : ℕ) (lam μ : ℝ) (x y : PBFTState f) :
    pbftGenerator f lam μ x y = ProbabilityTheory.hypoInfGen lam (pbftServiceRates f μ) x y := rfl

end Papers.arxiv_2107_00183
