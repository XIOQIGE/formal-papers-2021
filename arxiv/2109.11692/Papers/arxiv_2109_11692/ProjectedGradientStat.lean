module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Alfano, Patrick Rebeschini,
   "Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning",
   arXiv:2109.11692 (v1), https://arxiv.org/abs/2109.11692. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11692.Alg2UnbiasedMoment
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Hilbert-Space SPGD Convergence and Proposition 19 Statistical Bound

Formalizes Hilbert-space stochastic projected gradient descent via `Optimization.metricProj`
and Proposition 19 (Section `\ref{app:stat}`) of Alfano and Rebeschini (2021), *Dimension-Free Rates
for Natural Policy Gradient in Multi-Agent Reinforcement Learning* (`arXiv:2109.11692v1`) under
standard Lean axioms, building on and re-exporting `Alg2Rollout` and `Alg2UnbiasedMoment`.

## Main declarations

- `Papers.arxiv_2109_11692.spgdStep`, `spgdStep_def`, `spgdStep_mem`, `spgdRunPMF`,
  `spgdRunPMF_zero`, `spgdRunPMF_succ`, `spgdIterates`, `spgdIterates_zero`,
  `spgdIterates_succ_of_lt`, `spgdIterates_mem`, `spgdAvg`, `spgdAvg_def`, `spgdAvg_mem`,
  `metricProj_closedBall_restrictCoords_compl`, `spgdAvg_restrictCoords_compl_eq_zero`:
  Hilbert-space SPGD updates, sequential i.i.d. trajectory distribution, iterates, ergodic
  average, and inactive-coordinate preservation on closed Euclidean balls.
- `Papers.arxiv_2109_11692.spgd_convergence_closedBall`: convex SPGD convergence rate on
  `Metric.closedBall (0 : H) W`.
- `Papers.arxiv_2109_11692.spgd_localizedLoss_stat_bound`: Proposition 19
  (Section `\ref{app:stat}`) excess-loss and norm bound for Algorithm 2 SPGD on `localizedLoss`.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Appendix F (Section `\ref{app:stat}`, Proposition 19).

## Formalization Notes

In `Algorithm 2` (`\label{alg:sampler}`, `MARL_NPG.tex` lines 881–899), lines 893 and 896
accumulate rewards only over $h' > h$, write "with termination probability $\gamma$", and drop the
agent subscript $k$ on $r_k$. In `Proposition 19` (Section `\ref{app:stat}`, `MARL_NPG.tex` lines
874–876), the proof states a pointwise bound $\|v_t\| \le \rho$ on stochastic gradients with
unbounded geometric rollout length; `spgd_localizedLoss_stat_bound` proves the Proposition 19
convergence rate rigorously from the second-moment bound `tsum_alg2StochGrad_norm_sq_le`
($\mathbb{E}[\|v_t\|^2] \le \rho^2$); see `Alg2UnbiasedMoment.lean` and
`README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### Hilbert-Space SPGD via `Optimization.metricProj` and Proposition 19 -/

section SPGDConvergence

/-- One projected stochastic gradient descent step on the closed ball `Metric.closedBall (0 : H) W`
in a complete real inner product space `H`, using `Optimization.metricProj`. -/
def spgdStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (W α : ℝ) (x g : H) : H :=
  Optimization.metricProj (Metric.closedBall (0 : H) W) (x - α • g)

/-- Definitional unfolding of `spgdStep`. -/
lemma spgdStep_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (W α : ℝ) (x g : H) :
    spgdStep W α x g = Optimization.metricProj (Metric.closedBall (0 : H) W) (x - α • g) := by rfl

/-- `spgdStep` outputs a point in `Metric.closedBall (0 : H) W` whenever `0 ≤ W`. -/
lemma spgdStep_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {W : ℝ} (hW : 0 ≤ W) (α : ℝ) (x g : H) :
    spgdStep W α x g ∈ Metric.closedBall (0 : H) W :=
  Optimization.metricProj_mem ⟨0, Metric.mem_closedBall_self hW⟩ Metric.isClosed_closedBall
    (convex_closedBall 0 W) (x - α • g)

/-- I.i.d. product distribution of `N` draws from `μ : PMF Z`, built sequentially via `Fin.snoc`. -/
def spgdRunPMF {Z : Type*} (μ : PMF Z) : (N : ℕ) → PMF (Fin N → Z)
  | 0 => PMF.pure Fin.elim0
  | N + 1 => (spgdRunPMF μ N).bind fun zs ↦ μ.map fun z ↦ Fin.snoc zs z

/-- Base case `N = 0` for `spgdRunPMF`. -/
@[simp, grind =]
lemma spgdRunPMF_zero {Z : Type*} (μ : PMF Z) :
    spgdRunPMF μ 0 = PMF.pure Fin.elim0 := by rfl

/-- Recursive step for `spgdRunPMF`. -/
@[simp, grind =]
lemma spgdRunPMF_succ {Z : Type*} (μ : PMF Z) (N : ℕ) :
    spgdRunPMF μ (N + 1) = (spgdRunPMF μ N).bind fun zs ↦ μ.map fun z ↦ Fin.snoc zs z := by rfl

/-- Sequence of iterates produced by `N` steps of SPGD starting from `x₀ = 0`, indexed by
`t : ℕ` on sample sequence `zs : Fin N → Z`. -/
def spgdIterates {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (W α : ℝ) (v : H → Z → H) {N : ℕ} (zs : Fin N → Z) : ℕ → H
  | 0 => 0
  | t + 1 =>
    if ht : t < N then
      spgdStep W α (spgdIterates W α v zs t) (v (spgdIterates W α v zs t) (zs ⟨t, ht⟩))
    else spgdIterates W α v zs t

/-- Base case `t = 0` for `spgdIterates`. -/
@[simp, grind =]
lemma spgdIterates_zero {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (W α : ℝ) (v : H → Z → H) {N : ℕ} (zs : Fin N → Z) :
    spgdIterates W α v zs 0 = 0 := by rfl

/-- Recursive step for `spgdIterates` at `t < N`. -/
lemma spgdIterates_succ_of_lt {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (W α : ℝ) (v : H → Z → H) {N t : ℕ} (zs : Fin N → Z) (ht : t < N) :
    spgdIterates W α v zs (t + 1) =
      spgdStep W α (spgdIterates W α v zs t) (v (spgdIterates W α v zs t) (zs ⟨t, ht⟩)) := by
  rw [spgdIterates, dite_eq_left ht]

/-- Every iterate `spgdIterates W α v zs t` lies in `Metric.closedBall (0 : H) W` for `0 ≤ W`. -/
lemma spgdIterates_mem {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {W : ℝ} (hW : 0 ≤ W) (α : ℝ) (v : H → Z → H) {N : ℕ} (zs : Fin N → Z)
    (t : ℕ) : spgdIterates W α v zs t ∈ Metric.closedBall (0 : H) W := by
  induction t with
  | zero => exact Metric.mem_closedBall_self hW
  | succ t ih =>
    by_cases ht : t < N
    · rw [spgdIterates_succ_of_lt _ _ _ _ ht]; exact spgdStep_mem hW _ _ _
    · rw [spgdIterates, dite_eq_right ht]; exact ih

/-- Ergodic average $\bar{x}_N = \frac{1}{N} \sum_{t=0}^{N-1} x_t$ of the first `N` SPGD
iterates. -/
def spgdAvg {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (W α : ℝ) (v : H → Z → H) {N : ℕ} (zs : Fin N → Z) : H :=
  ((1 : ℝ) / N) • ∑ t : Fin N, spgdIterates W α v zs t.1

/-- Definitional unfolding of `spgdAvg`. -/
lemma spgdAvg_def {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (W α : ℝ) (v : H → Z → H) {N : ℕ} (zs : Fin N → Z) :
    spgdAvg W α v zs = ((1 : ℝ) / N) • ∑ t : Fin N, spgdIterates W α v zs t.1 := by rfl

/-- `spgdAvg` lies in `Metric.closedBall (0 : H) W` whenever `0 ≤ W` and `0 < N`. -/
lemma spgdAvg_mem {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {W : ℝ} (hW : 0 ≤ W) (α : ℝ) (v : H → Z → H) {N : ℕ} (hN : 0 < N) (zs : Fin N → Z) :
    spgdAvg W α v zs ∈ Metric.closedBall (0 : H) W := by
  rw [spgdAvg, Finset.smul_sum]
  refine (convex_closedBall (0 : H) W).sum_mem (fun _ _ ↦ by positivity) ?_
    (fun t _ ↦ spgdIterates_mem hW α v zs t.1)
  simp [hN.ne']

private lemma spgdIterates_snoc_le {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (W α : ℝ) (v : H → Z → H) {m : ℕ} (zs : Fin m → Z) (z : Z) :
    ∀ t : ℕ, t ≤ m → spgdIterates W α v (Fin.snoc zs z) t = spgdIterates W α v zs t := by
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have htm : t < m := ht
    have ht1 : t < m + 1 := Nat.lt_succ_of_lt htm
    rw [spgdIterates_succ_of_lt _ _ _ _ ht1, spgdIterates_succ_of_lt _ _ _ _ htm, ih htm.le,
      show (⟨t, ht1⟩ : Fin (m + 1)) = (⟨t, htm⟩ : Fin m).castSucc from rfl,
      Fin.snoc_castSucc (α := fun _ ↦ Z) z zs ⟨t, htm⟩]

private lemma spgdIterates_snoc_succ {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (W α : ℝ) (v : H → Z → H) {m : ℕ} (zs : Fin m → Z) (z : Z) :
    spgdIterates W α v (Fin.snoc zs z) (m + 1) =
      spgdStep W α (spgdIterates W α v zs m) (v (spgdIterates W α v zs m) z) := by
  rw [spgdIterates_succ_of_lt _ _ _ _ (Nat.lt_succ_self m),
    spgdIterates_snoc_le W α v zs z m le_rfl,
    show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m from rfl,
    Fin.snoc_last (α := fun _ ↦ Z) z zs]

private lemma spgdRunPMF_succ_apply_snoc {Z : Type*} (μ : PMF Z) (N : ℕ)
    (zs : Fin N → Z) (z : Z) :
    spgdRunPMF μ (N + 1) (Fin.snoc (α := fun _ ↦ Z) zs z) = spgdRunPMF μ N zs * μ z := by
  classical
  rw [spgdRunPMF_succ, PMF.bind_apply, tsum_eq_single zs]
  · rw [PMF.map_apply, tsum_eq_single z]
    · simp
    · intro z' hz'; split_ifs with h'
      · exact absurd (Fin.snoc_inj.mp h').2.symm hz'
      · rfl
  · intro zs' hzs'
    have hzero : (μ.map fun z' ↦ Fin.snoc (α := fun _ ↦ Z) zs' z')
        (Fin.snoc (α := fun _ ↦ Z) zs z) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]
      intro z'; split_ifs with h'
      · exact absurd (Fin.snoc_inj.mp h').1.symm hzs'
      · rfl
    rw [hzero, mul_zero]

private def snocEquiv (Z : Type*) (N : ℕ) : (Fin N → Z) × Z ≃ (Fin (N + 1) → Z) where
  toFun p := Fin.snoc (α := fun _ ↦ Z) p.1 p.2
  invFun q := (Fin.init q, q (Fin.last N))
  left_inv p := Prod.ext (Fin.init_snoc (α := fun _ ↦ Z) p.2 p.1)
    (Fin.snoc_last (α := fun _ ↦ Z) p.2 p.1)
  right_inv q := Fin.snoc_init_self q

@[simp]
private lemma snocEquiv_apply {Z : Type*} {N : ℕ} (p : (Fin N → Z) × Z) :
    snocEquiv Z N p = Fin.snoc (α := fun _ ↦ Z) p.1 p.2 := rfl

private lemma spgdRunPMF_succ_tsum {Z : Type*} (μ : PMF Z) (N : ℕ)
    (φ : (Fin (N + 1) → Z) → ℝ)
    (hφ_snoc : ∀ zs : Fin N → Z, Summable fun z : Z ↦
      (μ z).toReal * |φ (Fin.snoc (α := fun _ ↦ Z) zs z)|)
    (hφ_zs : Summable fun zs : Fin N → Z ↦
      (spgdRunPMF μ N zs).toReal *
        ∑' z : Z, (μ z).toReal * |φ (Fin.snoc (α := fun _ ↦ Z) zs z)|) :
    Summable (fun ws : Fin (N + 1) → Z ↦ (spgdRunPMF μ (N + 1) ws).toReal * φ ws) ∧
      (∑' ws : Fin (N + 1) → Z, (spgdRunPMF μ (N + 1) ws).toReal * φ ws) =
        ∑' zs : Fin N → Z, (spgdRunPMF μ N zs).toReal *
          ∑' z : Z, (μ z).toReal * φ (Fin.snoc (α := fun _ ↦ Z) zs z) := by
  have hprod_abs : Summable fun p : (Fin N → Z) × Z ↦
      (spgdRunPMF μ N p.1).toReal * ((μ p.2).toReal * |φ (snocEquiv Z N p)|) := by
    rw [summable_prod_of_nonneg fun p ↦
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
    refine ⟨fun zs ↦ by simpa only [snocEquiv_apply] using (hφ_snoc zs).mul_left _,
      by simpa only [snocEquiv_apply, tsum_mul_left] using hφ_zs⟩
  have hprod : Summable fun p : (Fin N → Z) × Z ↦
      (spgdRunPMF μ (N + 1) (snocEquiv Z N p)).toReal * φ (snocEquiv Z N p) := by
    refine Summable.of_norm (hprod_abs.congr fun ⟨zs, z⟩ ↦ ?_)
    rw [snocEquiv_apply, Real.norm_eq_abs, spgdRunPMF_succ_apply_snoc, ENNReal.toReal_mul,
      abs_mul, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), mul_assoc]
  have hws : Summable fun ws : Fin (N + 1) → Z ↦ (spgdRunPMF μ (N + 1) ws).toReal * φ ws :=
    ((snocEquiv Z N).summable_iff (f := fun ws ↦
      (spgdRunPMF μ (N + 1) ws).toReal * φ ws)).mp hprod
  refine ⟨hws, ?_⟩
  rw [← (snocEquiv Z N).tsum_eq (fun ws ↦ (spgdRunPMF μ (N + 1) ws).toReal * φ ws),
    hprod.tsum_prod]
  refine tsum_congr fun zs ↦ ?_
  rw [show (fun z : Z ↦ (spgdRunPMF μ (N + 1) (snocEquiv Z N (zs, z))).toReal *
      φ (snocEquiv Z N (zs, z))) = fun z ↦ (spgdRunPMF μ N zs).toReal *
      ((μ z).toReal * φ (Fin.snoc (α := fun _ ↦ Z) zs z)) from funext fun z ↦ by
    rw [snocEquiv_apply, spgdRunPMF_succ_apply_snoc, ENNReal.toReal_mul, mul_assoc],
    tsum_mul_left]

/-- Convex stochastic projected gradient descent convergence on `Metric.closedBall (0 : H) W`
in any real Hilbert space `H` (Appendix F, lines 871–875, proved under standard Lean axioms):
if $\mathbb{E}[v(x, z) \mid x] = \nabla f(x)$, $\mathbb{E}[\|v(x, z)\|^2] \le \rho^2$ on the
ball of radius $W > 0$, $f$ is convex and bounded on `Metric.closedBall (0 : H) W`, $x^\star \in
\mathrm{closedBall}(0, W)$, and $\alpha = W / (\rho \sqrt{N})$, then
$$\mathbb{E}\!\left[f\!\left(\frac{1}{N}\sum_{t=0}^{N-1} x_t\right)\right] - f(x^\star)
\le \frac{W \rho}{\sqrt{N}}.$$ -/
theorem spgd_convergence_closedBall {H Z : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (μ : PMF Z) (f : H → ℝ) (grad_f : H → H) (v : H → Z → H)
    {W ρ : ℝ} (hW : 0 < W) (hρ : 0 < ρ) {N : ℕ} (hN : 0 < N)
    (hf_conv : ConvexOn ℝ (Metric.closedBall (0 : H) W) f)
    (hf_subgrad : ∀ x ∈ Metric.closedBall (0 : H) W, ∀ y ∈ Metric.closedBall (0 : H) W,
      f x + inner ℝ (grad_f x) (y - x) ≤ f y)
    (hf_bdd : ∃ M_f : ℝ, ∀ x ∈ Metric.closedBall (0 : H) W, |f x| ≤ M_f)
    (hv_unbiased : ∀ x ∈ Metric.closedBall (0 : H) W, ∑' z : Z, (μ z).toReal • v x z = grad_f x)
    (hv_unif_bdd : ∀ x ∈ Metric.closedBall (0 : H) W,
      Summable (fun z : Z ↦ (μ z).toReal • v x z) ∧
      Summable (fun z : Z ↦ (μ z).toReal * ‖v x z‖ ^ 2) ∧
      ∑' z : Z, (μ z).toReal * ‖v x z‖ ^ 2 ≤ ρ ^ 2)
    {x_star : H} (hx_star : x_star ∈ Metric.closedBall (0 : H) W) :
    let α := W / (ρ * Real.sqrt N)
    (∑' zs : Fin N → Z, (spgdRunPMF μ N zs).toReal * f (spgdAvg W α v zs)) - f x_star ≤
      W * ρ / Real.sqrt N := by
  intro α
  rcases hf_bdd with ⟨M_f, hM_f⟩
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hx_star_norm : ‖x_star‖ ≤ W := mem_closedBall_zero_iff.mp hx_star
  let Φ : (m : ℕ) → (Fin m → Z) → ℝ := fun m zs ↦
    ‖spgdIterates W α v zs m - x_star‖ ^ 2 +
      2 * α * ∑ t : Fin m, (f (spgdIterates W α v zs t.1) - f x_star)
  have hΦ_bdd (m : ℕ) : ∃ B_m : ℝ, 0 ≤ B_m ∧ ∀ zs : Fin m → Z, |Φ m zs| ≤ B_m := by
    refine ⟨(2 * W) ^ 2 + 2 * α * ((m : ℝ) * (2 * |M_f|)), by positivity, fun zs ↦ ?_⟩
    have hnorm : ‖spgdIterates W α v zs m - x_star‖ ≤ 2 * W := (norm_sub_le _ _).trans
      ((add_le_add (mem_closedBall_zero_iff.mp (spgdIterates_mem hW.le α v zs m))
        hx_star_norm).trans_eq (by ring))
    have hsum_f : |∑ t : Fin m, (f (spgdIterates W α v zs t.1) - f x_star)| ≤
        (m : ℝ) * (2 * |M_f|) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun t _ ↦ (abs_sub _ _).trans ((add_le_add ((hM_f _ (spgdIterates_mem
          hW.le α v zs t.1)).trans (le_abs_self M_f)) ((hM_f x_star hx_star).trans
          (le_abs_self M_f))).trans_eq (two_mul _).symm)).trans_eq <| by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      |Φ m zs| ≤ ‖spgdIterates W α v zs m - x_star‖ ^ 2 +
          2 * α * |∑ t : Fin m, (f (spgdIterates W α v zs t.1) - f x_star)| := by
        refine (abs_add_le _ _).trans (add_le_add (le_of_eq (abs_of_nonneg (sq_nonneg _))) ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ _ := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
        (mul_le_mul_of_nonneg_left hsum_f (by positivity))
  have hstep_exp (x : H) (hx : x ∈ Metric.closedBall (0 : H) W) :
      Summable (fun z : Z ↦ (μ z).toReal * ‖spgdStep W α x (v x z) - x_star‖ ^ 2) ∧
        (∑' z : Z, (μ z).toReal * ‖spgdStep W α x (v x z) - x_star‖ ^ 2) +
          2 * α * (f x - f x_star) ≤ ‖x - x_star‖ ^ 2 + α ^ 2 * ρ ^ 2 := by
    obtain ⟨hv_smul, hv_sq, hv_rho⟩ := hv_unif_bdd x hx
    have hproj_step (z : Z) :
        ‖spgdStep W α x (v x z) - x_star‖ ^ 2 ≤
          ‖x - x_star‖ ^ 2 - 2 * α * inner ℝ (v x z) (x - x_star) + α ^ 2 * ‖v x z‖ ^ 2 := by
      have hlip := (Optimization.lipschitzWith_one_metricProj
        (Metric.closedBall (0 : H) W)).dist_le_mul (x - α • v x z) x_star
      rw [Optimization.metricProj_eq_self hx_star, NNReal.coe_one, one_mul, dist_eq_norm,
        dist_eq_norm, show x - α • v x z - x_star = (x - x_star) - α • v x z by abel] at hlip
      calc
        ‖spgdStep W α x (v x z) - x_star‖ ^ 2 ≤ ‖(x - x_star) - α • v x z‖ ^ 2 := by
          rw [spgdStep_def]; exact pow_le_pow_left₀ (norm_nonneg _) hlip 2
        _ = ‖x - x_star‖ ^ 2 - 2 * α * inner ℝ (v x z) (x - x_star) + α ^ 2 * ‖v x z‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - x_star) (v x z),
            norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]; ring
    have hs_lhs : Summable fun z : Z ↦ (μ z).toReal * ‖spgdStep W α x (v x z) - x_star‖ ^ 2 :=
      Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
        (fun z ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans ((add_le_add (mem_closedBall_zero_iff.mp
            (spgdStep_mem hW.le α x (v x z))) hx_star_norm).trans_eq (by ring))) 2)
          ENNReal.toReal_nonneg)
        ((hasSum_pmf_toReal μ).summable.mul_right ((2 * W) ^ 2))
    have hs_inner : Summable fun z : Z ↦ (μ z).toReal * inner ℝ (v x z) (x - x_star) :=
      ((innerSL ℝ (x - x_star)).hasSum hv_smul.hasSum).summable.congr fun z ↦ by
        rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (x - x_star)]
    have h_inner_tsum : (∑' z : Z, (μ z).toReal * inner ℝ (v x z) (x - x_star)) =
        inner ℝ (grad_f x) (x - x_star) := by
      have hlin := ((innerSL ℝ (x - x_star)).hasSum hv_smul.hasSum).tsum_eq
      rw [hv_unbiased x hx, innerSL_apply_apply, real_inner_comm (grad_f x) (x - x_star)] at hlin
      rw [← hlin]
      exact tsum_congr fun z ↦ by
        rw [innerSL_apply_apply, real_inner_smul_right, real_inner_comm (x - x_star)]
    have hsubgrad : f x - f x_star ≤ inner ℝ (grad_f x) (x - x_star) := by
      have hsg := hf_subgrad x hx x_star hx_star
      rw [show x_star - x = -(x - x_star) by abel, inner_neg_right] at hsg
      linarith
    have hrhs_sum : Summable fun z : Z ↦
        (μ z).toReal * ‖x - x_star‖ ^ 2 - 2 * α * ((μ z).toReal * inner ℝ (v x z) (x - x_star)) +
          α ^ 2 * ((μ z).toReal * ‖v x z‖ ^ 2) :=
      (((hasSum_pmf_toReal μ).summable.mul_right (‖x - x_star‖ ^ 2)).sub
        (hs_inner.mul_left (2 * α))).add (hv_sq.mul_left (α ^ 2))
    have hts_le := hs_lhs.tsum_le_tsum (fun z ↦ (mul_le_mul_of_nonneg_left (hproj_step z)
      ENNReal.toReal_nonneg).trans_eq (by ring)) hrhs_sum
    rw [(((hasSum_pmf_toReal μ).summable.mul_right _).sub
      (hs_inner.mul_left (2 * α))).tsum_add (hv_sq.mul_left (α ^ 2)),
      ((hasSum_pmf_toReal μ).summable.mul_right _).tsum_sub (hs_inner.mul_left (2 * α)),
      tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul, tsum_mul_left, h_inner_tsum,
      tsum_mul_left] at hts_le
    exact ⟨hs_lhs, by nlinarith [mul_le_mul_of_nonneg_left hv_rho (sq_nonneg α)]⟩
  have htele (m : ℕ) :
      Summable (fun zs : Fin m → Z ↦ (spgdRunPMF μ m zs).toReal * Φ m zs) ∧
        (∑' zs : Fin m → Z, (spgdRunPMF μ m zs).toReal * Φ m zs) ≤
          ‖x_star‖ ^ 2 + (m : ℝ) * α ^ 2 * ρ ^ 2 := by
    induction m with
    | zero =>
      have h0 : (fun zs : Fin 0 → Z ↦ (spgdRunPMF μ 0 zs).toReal * Φ 0 zs) =
          fun _ ↦ ‖x_star‖ ^ 2 := funext fun zs ↦ by
        rw [Subsingleton.elim zs Fin.elim0, spgdRunPMF_zero, PMF.pure_apply_self,
          ENNReal.toReal_one, one_mul]; simp [Φ]
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      rw [h0, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul]
      simp
    | succ m ih =>
      rcases ih with ⟨ih_sum, ih_le⟩
      rcases hΦ_bdd (m + 1) with ⟨B_m1, _, hB_m1⟩
      have hsnoc_sum (zs : Fin m → Z) :
          Summable fun z : Z ↦ (μ z).toReal * |Φ (m + 1) (Fin.snoc (α := fun _ ↦ Z) zs z)| :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))
          (fun z ↦ mul_le_mul_of_nonneg_left (hB_m1 _) ENNReal.toReal_nonneg)
          ((hasSum_pmf_toReal μ).summable.mul_right B_m1)
      have hzs_abs_sum : Summable fun zs : Fin m → Z ↦
          (spgdRunPMF μ m zs).toReal *
            ∑' z : Z, (μ z).toReal * |Φ (m + 1) (Fin.snoc (α := fun _ ↦ Z) zs z)| :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg fun _ ↦
          mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)))
          (fun zs ↦ mul_le_mul_of_nonneg_left (((hsnoc_sum zs).tsum_le_tsum (fun z ↦
            mul_le_mul_of_nonneg_left (hB_m1 _) ENNReal.toReal_nonneg)
            ((hasSum_pmf_toReal μ).summable.mul_right B_m1)).trans_eq <| by
            rw [tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]) ENNReal.toReal_nonneg)
          ((hasSum_pmf_toReal (spgdRunPMF μ m)).summable.mul_right B_m1)
      obtain ⟨hm1_sum, hm1_eq⟩ := spgdRunPMF_succ_tsum μ m (Φ (m + 1)) hsnoc_sum hzs_abs_sum
      refine ⟨hm1_sum, ?_⟩; rw [hm1_eq]
      have hinner_le (zs : Fin m → Z) :
          (∑' z : Z, (μ z).toReal * Φ (m + 1) (Fin.snoc (α := fun _ ↦ Z) zs z)) ≤
            Φ m zs + α ^ 2 * ρ ^ 2 := by
        let x := spgdIterates W α v zs m
        let C_zs : ℝ := 2 * α * ∑ t : Fin m, (f (spgdIterates W α v zs t.1) - f x_star)
        have hΦ_snoc (z : Z) : Φ (m + 1) (Fin.snoc (α := fun _ ↦ Z) zs z) =
            ‖spgdStep W α x (v x z) - x_star‖ ^ 2 + (C_zs + 2 * α * (f x - f x_star)) := by
          dsimp [Φ, C_zs, x]; rw [spgdIterates_snoc_succ, Fin.sum_univ_castSucc]
          rw [Finset.sum_congr rfl fun t _ ↦ by
              rw [Fin.val_castSucc, spgdIterates_snoc_le W α v zs z t.1 t.2.le],
            Fin.val_last, spgdIterates_snoc_le W α v zs z m le_rfl]; ring
        obtain ⟨hs_step, hstep_le⟩ := hstep_exp x (spgdIterates_mem hW.le α v zs m)
        rw [show (∑' z : Z, (μ z).toReal * Φ (m + 1) (Fin.snoc (α := fun _ ↦ Z) zs z)) =
            (∑' z : Z, (μ z).toReal * ‖spgdStep W α x (v x z) - x_star‖ ^ 2) +
              (C_zs + 2 * α * (f x - f x_star)) from by
          rw [show (fun z : Z ↦ (μ z).toReal * Φ (m + 1) (Fin.snoc (α := fun _ ↦ Z) zs z)) =
              fun z ↦ (μ z).toReal * ‖spgdStep W α x (v x z) - x_star‖ ^ 2 +
                (μ z).toReal * (C_zs + 2 * α * (f x - f x_star)) from
              funext fun z ↦ by rw [hΦ_snoc, mul_add],
            hs_step.tsum_add ((hasSum_pmf_toReal μ).summable.mul_right _),
            tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]]
        have hΦm : Φ m zs = ‖x - x_star‖ ^ 2 + C_zs := rfl
        linarith
      have hlhs_sum : Summable fun zs : Fin m → Z ↦
          (spgdRunPMF μ m zs).toReal *
            ∑' z : Z, (μ z).toReal * Φ (m + 1) (Fin.snoc (α := fun _ ↦ Z) zs z) := by
        refine Summable.of_norm_bounded hzs_abs_sum fun zs ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hsnorm : Summable fun z : Z ↦
            ‖(μ z).toReal * Φ (m + 1) (Fin.snoc (α := fun _ ↦ Z) zs z)‖ :=
          (hsnoc_sum zs).congr fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact (norm_tsum_le_tsum_norm hsnorm).trans_eq (tsum_congr fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg])
      have hc := (hasSum_pmf_toReal (spgdRunPMF μ m)).summable.mul_right (α ^ 2 * ρ ^ 2)
      have hts := hlhs_sum.tsum_le_tsum
        (fun zs ↦ mul_le_mul_of_nonneg_left (hinner_le zs) ENNReal.toReal_nonneg)
        ((ih_sum.add hc).congr fun zs ↦ by ring)
      rw [show (∑' zs : Fin m → Z, (spgdRunPMF μ m zs).toReal * (Φ m zs + α ^ 2 * ρ ^ 2)) =
          (∑' zs : Fin m → Z, (spgdRunPMF μ m zs).toReal * Φ m zs) + α ^ 2 * ρ ^ 2 from by
        rw [show (fun zs : Fin m → Z ↦ (spgdRunPMF μ m zs).toReal * (Φ m zs + α ^ 2 * ρ ^ 2)) =
            fun zs ↦ (spgdRunPMF μ m zs).toReal * Φ m zs +
              (spgdRunPMF μ m zs).toReal * (α ^ 2 * ρ ^ 2) from funext fun zs ↦ by ring,
          ih_sum.tsum_add hc, tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul]] at hts
      calc
        _ ≤ (∑' zs : Fin m → Z, (spgdRunPMF μ m zs).toReal * Φ m zs) + α ^ 2 * ρ ^ 2 := hts
        _ ≤ ‖x_star‖ ^ 2 + (m : ℝ) * α ^ 2 * ρ ^ 2 + α ^ 2 * ρ ^ 2 := add_le_add ih_le le_rfl
        _ = ‖x_star‖ ^ 2 + ((m + 1 : ℕ) : ℝ) * α ^ 2 * ρ ^ 2 := by
          rw [Nat.cast_add, Nat.cast_one]; ring
  obtain ⟨hΦN_sum, hΦN_le⟩ := htele N
  have havg_sum : Summable fun zs : Fin N → Z ↦
      (spgdRunPMF μ N zs).toReal * (f (spgdAvg W α v zs) - f x_star) :=
    Summable.of_norm_bounded ((hasSum_pmf_toReal (spgdRunPMF μ N)).summable.mul_right (2 * |M_f|))
      fun zs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ((add_le_add ((hM_f _ (spgdAvg_mem
          hW.le α v hN zs)).trans (le_abs_self M_f)) ((hM_f x_star hx_star).trans
          (le_abs_self M_f))).trans_eq (two_mul _).symm)) ENNReal.toReal_nonneg
  have hpt_jensen (zs : Fin N → Z) :
      2 * α * (N : ℝ) * (f (spgdAvg W α v zs) - f x_star) ≤ Φ N zs := by
    have hj := hf_conv.map_sum_le (t := Finset.univ) (w := fun _ : Fin N ↦ (1 : ℝ) / N)
      (p := fun t : Fin N ↦ spgdIterates W α v zs t.1) (fun _ _ ↦ by positivity)
      (by simp [hN.ne']) (fun t _ ↦ spgdIterates_mem hW.le α v zs t.1)
    have hj' : f (spgdAvg W α v zs) ≤
        ((1 : ℝ) / N) * ∑ t : Fin N, f (spgdIterates W α v zs t.1) := by
      simpa only [spgdAvg, Finset.smul_sum, smul_eq_mul, ← Finset.mul_sum] using hj
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hNj : (N : ℝ) * f (spgdAvg W α v zs) ≤ ∑ t : Fin N, f (spgdIterates W α v zs t.1) := by
      have h1 := mul_le_mul_of_nonneg_left hj' hN_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hN_pos.ne', one_mul] at h1
    have hsum_f : (N : ℝ) * (f (spgdAvg W α v zs) - f x_star) ≤
        ∑ t : Fin N, (f (spgdIterates W α v zs t.1) - f x_star) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; linarith
    have hmul := mul_le_mul_of_nonneg_left hsum_f (by positivity : 0 ≤ 2 * α)
    have hsq0 : 0 ≤ ‖spgdIterates W α v zs N - x_star‖ ^ 2 := sq_nonneg _
    dsimp [Φ]; linarith
  have hcomb : 2 * α * (N : ℝ) *
      ((∑' zs : Fin N → Z, (spgdRunPMF μ N zs).toReal * f (spgdAvg W α v zs)) - f x_star) ≤
      W ^ 2 + (N : ℝ) * α ^ 2 * ρ ^ 2 := by
    have hc := (hasSum_pmf_toReal (spgdRunPMF μ N)).summable.mul_right (f x_star)
    have hf_sum : Summable fun zs : Fin N → Z ↦ (spgdRunPMF μ N zs).toReal * f (spgdAvg W α v zs) :=
      (havg_sum.add hc).congr fun zs ↦ by ring
    rw [← show (∑' zs : Fin N → Z,
        (spgdRunPMF μ N zs).toReal * (f (spgdAvg W α v zs) - f x_star)) =
        (∑' zs : Fin N → Z, (spgdRunPMF μ N zs).toReal * f (spgdAvg W α v zs)) - f x_star by
      rw [show (fun zs : Fin N → Z ↦
          (spgdRunPMF μ N zs).toReal * (f (spgdAvg W α v zs) - f x_star)) = fun zs ↦
          (spgdRunPMF μ N zs).toReal * f (spgdAvg W α v zs) - (spgdRunPMF μ N zs).toReal * f x_star
          from funext fun zs ↦ by ring,
        hf_sum.tsum_sub hc, tsum_mul_right, tsum_pmf_toReal_eq_one, one_mul], ← tsum_mul_left]
    have hle1 := (havg_sum.mul_left (2 * α * (N : ℝ))).tsum_le_tsum
      (fun zs ↦ (mul_le_mul_of_nonneg_left (hpt_jensen zs) ENNReal.toReal_nonneg).trans_eq'
        (by ring)) hΦN_sum
    have hWx : ‖x_star‖ ^ 2 ≤ W ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx_star_norm 2
    linarith
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * α * (N : ℝ))
  calc
    2 * α * (N : ℝ) *
        ((∑' zs : Fin N → Z, (spgdRunPMF μ N zs).toReal * f (spgdAvg W α v zs)) - f x_star)
      ≤ W ^ 2 + (N : ℝ) * α ^ 2 * ρ ^ 2 := hcomb
    _ = 2 * α * (N : ℝ) * (W * ρ / Real.sqrt N) := by
      have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
      dsimp [α]; field_simp [hρ.ne', hsqrt_pos.ne', hN_pos.ne']; rw [Real.sq_sqrt hN_pos.le]; ring

/-- **Proposition 19 (Section `\ref{app:stat}`)** — Solving the localized NPG regression problem
$\min_{\|w\|_2 \le W} \widetilde{L}^r_k(w, \theta^{(t)}, d^{(t)})$ using `N` steps of Algorithm 2
SPGD with step size $\alpha = W / (8 B (B W + \frac{1}{1 - \gamma}) \sqrt{N})$ achieves
expected excess loss at most $\frac{8 B W (B W + \frac{1}{1 - \gamma})}{\sqrt{N}}$ and
output iterate norm at most `W`. -/
theorem spgd_localizedLoss_stat_bound
    {K : Type*} [Fintype K] [DecidableEq K]
    {S : K → Type*} [∀ k, Fintype (S k)]
    {A : K → Type*} [∀ k, Fintype (A k)] {d : ℕ}
    (G : SimpleGraph K) (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (π : ∀ k, GlobalState S → PMF (A k)) (rad : ℕ)
    (ν : PMF (GlobalState S × GlobalAction A))
    (μ_ref : PMF (GlobalState S)) (ν_ref : PMF (GlobalState S × GlobalAction A))
    (gradLogLocal : ∀ k, GlobalState S → A k → EuclideanSpace ℝ (Fin d))
    (k : K) {B W : ℝ} (hB : 0 < B) (hW : 0 < W) {N : ℕ} (hN : 0 < N)
    (hr : ∀ s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (hg : ∀ s a_k, ‖gradLogLocal k s a_k‖ ≤ B)
    {w_star : EuclideanSpace ℝ (Fin d)} (hw_star : ‖w_star‖ ≤ W) :
    let ρ := 8 * B * (B * W + 1 / (1 - γ))
    let α := W / (ρ * Real.sqrt N)
    let μ := localizedAlg2SamplerPMF G P hγ₀ hγ₁ π rad ν μ_ref ν_ref k
    let v := alg2StochGrad r_rew gradLogLocal k
    let L := localizedLoss (localizedAdvantage G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref)
      gradLogLocal (stateActionVisitation P hγ₀ hγ₁ π ν) k
    (∑' zs : Fin N → Alg2Sample S A,
        (spgdRunPMF μ N zs).toReal * L (spgdAvg W α v zs)) - L w_star ≤
      8 * B * W * (B * W + 1 / (1 - γ)) / Real.sqrt N ∧
      ∀ zs : Fin N → Alg2Sample S A, ‖spgdAvg W α v zs‖ ≤ W := by
  intro ρ α μ v L
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let A_tilde := localizedAdvantage G P r_rew hγ₀ hγ₁ π rad μ_ref ν_ref
  let dist_sa := stateActionVisitation P hγ₀ hγ₁ π ν
  have hL_subgrad (x y : EuclideanSpace ℝ (Fin d)) :
      L x + inner ℝ (gradient L x) (y - x) ≤ L y := by
    have hgrad : inner ℝ (gradient L x) (y - x) =
        ∑ s : GlobalState S, ∑ a : GlobalAction A, dist_sa (s, a) *
          (2 * (inner ℝ (gradLogLocal k s (a k)) x - A_tilde k s a) *
            inner ℝ (gradLogLocal k s (a k)) (y - x)) := by
      dsimp [L]; rw [gradient_localizedLoss_eq, sum_inner]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [sum_inner]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [real_inner_smul_left, real_inner_smul_left, mul_assoc]
    have hdiff : L y - L x - inner ℝ (gradient L x) (y - x) =
        ∑ s : GlobalState S, ∑ a : GlobalAction A,
          dist_sa (s, a) * (inner ℝ (gradLogLocal k s (a k)) (y - x)) ^ 2 := by
      dsimp [L]
      rw [hgrad, localizedLoss_def, localizedLoss_def, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [inner_sub_right]; ring
    have hnn : 0 ≤ ∑ s : GlobalState S, ∑ a : GlobalAction A,
        dist_sa (s, a) * (inner ℝ (gradLogLocal k s (a k)) (y - x)) ^ 2 :=
      Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦
        mul_nonneg (stateActionVisitation_nonneg P hγ₀ hγ₁ π ν (s, a)) (sq_nonneg _)
    linarith
  have hL_conv : ConvexOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) W) L := by
    rw [convexOn_iff_forall_pos]
    refine ⟨convex_closedBall 0 W, fun x _ y _ a b ha hb hab ↦ ?_⟩
    let z := a • x + b • y
    have hvec : a • (x - z) + b • (y - z) = 0 := by
      dsimp [z]; rw [smul_sub, smul_sub]
      calc
        a • x - a • (a • x + b • y) + (b • y - b • (a • x + b • y))
          = (a • x + b • y) - (a + b) • (a • x + b • y) := by rw [add_smul]; abel
        _ = 0 := by rw [hab, one_smul, sub_self]
    have hcomb : a * inner ℝ (gradient L z) (x - z) + b * inner ℝ (gradient L z) (y - z) = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hvec,
        inner_zero_right]
    have hlin : (a + b) * L z ≤ a * L x + b * L y := by
      linarith [mul_le_mul_of_nonneg_left (hL_subgrad z x) ha.le,
        mul_le_mul_of_nonneg_left (hL_subgrad z y) hb.le]
    rwa [hab, one_mul] at hlin
  have hL_bdd : ∃ M_f : ℝ,
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) W, |L x| ≤ M_f := by
    let M_A := ∑ s : GlobalState S, ∑ a : GlobalAction A, |A_tilde k s a|
    refine ⟨∑ s : GlobalState S, ∑ a : GlobalAction A, (M_A + B * W) ^ 2, fun x hx ↦ ?_⟩
    have hxW : ‖x‖ ≤ W := mem_closedBall_zero_iff.mp hx
    dsimp [L]; rw [localizedLoss_def]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_))
    rw [abs_mul, abs_of_nonneg (stateActionVisitation_nonneg P hγ₀ hγ₁ π ν (s, a)),
      abs_of_nonneg (sq_nonneg _)]
    have hdis : dist_sa (s, a) ≤ 1 :=
      (Finset.single_le_sum (f := dist_sa)
        (fun sa _ ↦ stateActionVisitation_nonneg P hγ₀ hγ₁ π ν sa)
        (Finset.mem_univ (s, a))).trans_eq (sum_stateActionVisitation_eq_one P hγ₀ hγ₁ π ν)
    have hA_le : |A_tilde k s a| ≤ M_A :=
      (Finset.single_le_sum (f := fun a' ↦ |A_tilde k s a'|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ a)).trans (Finset.single_le_sum
        (f := fun s' ↦ ∑ a' : GlobalAction A, |A_tilde k s' a'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s))
    have hin_le : |inner ℝ (gradLogLocal k s (a k)) x| ≤ B * W :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (hg s (a k)) hxW (norm_nonneg _) hB.le)
    have hsq_le : (A_tilde k s a - inner ℝ (gradLogLocal k s (a k)) x) ^ 2 ≤ (M_A + B * W) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hA_le hin_le)) 2
    exact (mul_le_mul hdis hsq_le (sq_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hv_unbiased (x : EuclideanSpace ℝ (Fin d))
      (_hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) W) :
      ∑' z : Alg2Sample S A, (μ z).toReal • v x z = gradient L x :=
    tsum_alg2StochGrad_eq_gradient_localizedLoss G P r_rew hγ₀ hγ₁ π rad ν μ_ref ν_ref
      gradLogLocal k x
  have hv_unif_bdd (x : EuclideanSpace ℝ (Fin d))
      (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) W) :
      Summable (fun z : Alg2Sample S A ↦ (μ z).toReal • v x z) ∧
      Summable (fun z : Alg2Sample S A ↦ (μ z).toReal * ‖v x z‖ ^ 2) ∧
      ∑' z : Alg2Sample S A, (μ z).toReal * ‖v x z‖ ^ 2 ≤ ρ ^ 2 := by
    have hxW : ‖x‖ ≤ W := mem_closedBall_zero_iff.mp hx
    have hbr := fun sa ↦ summable_alg2StochGrad_branch_smul_and_norm G P r_rew hγ₀ hγ₁ π rad ν
      μ_ref ν_ref gradLogLocal k x sa
    have hsm_sum : Summable fun z : Alg2Sample S A ↦ (μ z).toReal • v x z :=
      (tsum_fintype_prod (fun sa ↦ (hbr sa).2.1) (fun sa ↦ (hbr sa).2.2)).1
    have hsq_sum := (summable_alg2StochGrad_norm_sq G P r_rew hγ₀ hγ₁ π rad ν μ_ref ν_ref
      gradLogLocal k hr hg x).2.2.2.1
    have h2m0 := tsum_alg2StochGrad_norm_sq_le G P r_rew hγ₀ hγ₁ π rad ν μ_ref ν_ref
      gradLogLocal k hB.le hr hg x
    have hle_rho : 8 * B * (B * ‖x‖ + 1 / (1 - γ)) ≤ ρ := by dsimp [ρ]; gcongr
    exact ⟨hsm_sum, hsq_sum, h2m0.trans (pow_le_pow_left₀ (by positivity) hle_rho 2)⟩
  have hconv := spgd_convergence_closedBall μ L (gradient L) v hW hρ hN hL_conv
    (fun x _ y _ ↦ hL_subgrad x y) hL_bdd hv_unbiased hv_unif_bdd
    (mem_closedBall_zero_iff.mpr hw_star)
  refine ⟨?_, fun zs ↦ mem_closedBall_zero_iff.mp (spgdAvg_mem hW.le α v hN zs)⟩
  dsimp [ρ, α, μ, v, L] at hconv ⊢
  exact hconv.trans_eq (by ring)

/-- Applying `restrictCoords Iᶜ` to a vector already supported in `I` yields `0`. -/
lemma restrictCoords_compl_restrictCoords_eq_zero {d : ℕ} (I : Finset (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) :
    restrictCoords Iᶜ (restrictCoords I v) = 0 := by
  ext i
  by_cases hi : i ∈ I <;> simp [hi]

/-- Metric projection onto `Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) W` preserves
vanishing coordinates on `Iᶜ`. -/
lemma metricProj_closedBall_restrictCoords_compl {d : ℕ} (I : Finset (Fin d)) {W : ℝ} (hW : 0 ≤ W)
    (y : EuclideanSpace ℝ (Fin d)) (hy : restrictCoords Iᶜ y = 0) :
    restrictCoords Iᶜ (Optimization.metricProj (Metric.closedBall 0 W) y) = 0 := by
  set C := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) W
  set z := Optimization.metricProj C y
  have hne : C.Nonempty := ⟨0, Metric.mem_closedBall_self hW⟩
  have hz_mem : z ∈ C :=
    Optimization.metricProj_mem hne Metric.isClosed_closedBall (convex_closedBall 0 W) y
  let y' : EuclideanSpace ℝ (Fin d) := restrictCoords I z
  have hy'_mem : y' ∈ C := mem_closedBall_zero_iff.mpr
    ((norm_restrictCoords_le I z).trans (mem_closedBall_zero_iff.mp hz_mem))
  have hvar := Optimization.inner_sub_metricProj_le_zero hne Metric.isClosed_closedBall
    (convex_closedBall 0 W) y hy'_mem
  change inner ℝ (y - z) (y' - z) ≤ 0 at hvar
  have hy'z : y' - z = -restrictCoords Iᶜ z := by
    ext i; by_cases hi : i ∈ I <;> simp [y', hi]
  have hyz_compl : restrictCoords Iᶜ (y - z) = -restrictCoords Iᶜ z := by
    ext i
    by_cases hi : i ∈ Iᶜ
    · have hy0 : y.ofLp i = 0 := by
        simpa [hi] using congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp i) hy
      simp [hi, hy0]
    · simp [hi]
  have hnorm_sq : ‖restrictCoords Iᶜ z‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    calc inner ℝ (restrictCoords Iᶜ z) (restrictCoords Iᶜ z)
        = -inner ℝ (-restrictCoords Iᶜ z) (restrictCoords Iᶜ z) := by rw [inner_neg_left, neg_neg]
      _ = -inner ℝ (restrictCoords Iᶜ (y - z)) (restrictCoords Iᶜ z) := by rw [hyz_compl]
      _ = -inner ℝ (y - z) (restrictCoords Iᶜ z) := by rw [← inner_restrictCoords_right]
      _ = inner ℝ (y - z) (-restrictCoords Iᶜ z) := by rw [inner_neg_right]
      _ = inner ℝ (y - z) (y' - z) := by rw [hy'z]
      _ ≤ 0 := hvar
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_sq (sq_nonneg _)))

/-- `spgdAvg` preserves vanishing coordinates on `Iᶜ` whenever every stochastic gradient sample
vector vanishes on `Iᶜ`. -/
lemma spgdAvg_restrictCoords_compl_eq_zero {d N : ℕ} (I : Finset (Fin d)) {W : ℝ} (hW : 0 ≤ W)
    (α : ℝ) {Z : Type*} (v : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (hv : ∀ x z, restrictCoords Iᶜ (v x z) = 0) (zs : Fin N → Z) :
    restrictCoords Iᶜ (spgdAvg W α v zs) = 0 := by
  have hcoord : ∀ {u : EuclideanSpace ℝ (Fin d)}, restrictCoords Iᶜ u = 0 → ∀ i ∈ Iᶜ,
      u.ofLp i = 0 := fun hu i hi ↦ by
    simpa [hi] using congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w.ofLp i) hu
  have hit : ∀ t : ℕ, t ≤ N → restrictCoords Iᶜ (spgdIterates W α v zs t) = 0 := fun t ht ↦ by
    induction t with
    | zero => simp [spgdIterates_zero]
    | succ t ih =>
      have htN : t < N := ht
      rw [spgdIterates_succ_of_lt _ _ _ _ htN, spgdStep_def]
      refine metricProj_closedBall_restrictCoords_compl I hW _ ?_
      ext i; by_cases hi : i ∈ Iᶜ
      · simp [hi, hcoord (ih htN.le) i hi, hcoord (hv _ _) i hi]
      · simp [hi]
  rw [spgdAvg_def]
  ext i; by_cases hi : i ∈ Iᶜ
  · have hsum : (∑ t : Fin N, spgdIterates W α v zs t.1).ofLp i = 0 :=
      Finset.sum_induction (fun t : Fin N ↦ spgdIterates W α v zs t.1)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i = 0)
        (fun a b ha hb ↦ by rw [PiLp.add_apply, ha, hb, add_zero]) (by simp)
        (fun t _ ↦ hcoord (hit t.1 t.2.le) i hi)
    simp [hi, hsum]
  · simp [hi]

end SPGDConvergence

end Papers.arxiv_2109_11692
