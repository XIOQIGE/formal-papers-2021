module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: González, M., Martín-Chávez, P., del
   Puerto, I, "Diffusion approximation of controlled branching processes using limit theorems
   for random step processes", arXiv:2112.09887, https://arxiv.org/abs/2112.09887, DOI:
   https://doi.org/10.1080/15326349.2022.2066131. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerBranching
public import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerBranchingMartingale
public import PaperLib.Probability.SkorokhodSpace.Convergence
public import PaperLib.Probability.StochasticDifferentialEquation.OsgoodModulus
public import Papers.arxiv_2112_09887.ExponentialMartingale

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Diffusion Approximation: Theorems 3.1, 3.2, A.2, and Lemma A.1

This module completes Section 3 and the Appendix of González, Martín-Chávez,
and del Puerto (`arXiv:2112.09887`, *Stochastic Models* 39(1), 2023, 232–248) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Path transformations $\Psi^{(n+1)}, \Psi : D([0, \infty), \mathbb{R}) \to
   D([0, \infty), \mathbb{R})$ and Lemma A.1**:
   - `psiSeq`, `psiLimit`, their Borel measurability, closedness of continuous paths in
     `ProbabilityTheory.SkorokhodSpace ℝ`, and locally uniform convergence along continuous paths.
   - `extendedContinuousMapping`: 1-to-1 recall of Lemma A.1 (Kallenberg, Theorem 3.27).
2. **Theorem A.2 (`\label{teo:exist}`, Ikeda–Watanabe Feller branching SDE)**:
   - `fellerBranchingSDE_existsUnique`: strong existence and Yamada–Watanabe pathwise uniqueness
     of `ProbabilityTheory.IsFellerBranchingSDE` for $a > 0$, $b, c \in \mathbb{R}$, and arbitrary
     initial state $x \in \mathbb{R}$.
   - `fellerBranchingSDE_ae_nonneg_and_generator`: for $c \ge 0$ and $x \ge 0$, almost-sure
     nonnegativity and martingale-problem generator identity for $f \in C_c^\infty(\mathbb{R})$.
   - `not_fellerBranchingSDE_ae_nonneg_of_neg_drift`: sharpness witness showing that $c \ge 0$ is
     necessary for almost-sure nonnegativity (see `README.md` `## Formalization Notes`).
3. **Genuine Itô-process SDE bijection (`\label{sde2}` $\leftrightarrow$ `\label{sde3}`)**:
   - `IsCriticalCBP.isFellerBranchingSDE_martingale_iff`: $\mathcal{M}$ solves the zero-drift SDE
     `\label{sde2}` as an `IsL2ItoProcess` if and only if $\mathcal{P}(t) = \mathcal{M}(t) +
     \alpha t$ solves the constant-drift Feller branching SDE `\label{sde3}`/`\label{sde1}`.
   - `IsCriticalCBP.existsUnique_martingaleSDE` and `IsCriticalCBP.eq_map_psiLimit_martingaleSDE`
     (eq. `\label{eq:igual}`): strong existence, pathwise uniqueness, and equality in law
     $\{\mathcal{M}(t) + \alpha t\}_{t \ge 0} \stackrel{\mathcal{D}}{=} \{W(t)\}_{t \ge 0}$.
4. **Main diffusion approximation theorems (Theorem 3.2 `\label{teo:previo}` and Theorem 3.1
   `\label{teor:main}`)**:
   - `IsCriticalCBP.theorem_3_2` and `IsCriticalCBP.theorem_3_2_exists`:
     $\mathcal{M}_{n+1} \xrightarrow{\mathcal{D}} \mathcal{M}$ in `SkorokhodSpace ℝ`, where
     $\mathcal{M}$ is the pathwise unique strong solution of SDE with
     $\mathcal{M}(0) = 0$.
   - `IsCriticalCBP.theorem_3_1` and `IsCriticalCBP.theorem_3_1_exists`:
     $W_{n+1} \xrightarrow{\mathcal{D}} W$ in `SkorokhodSpace ℝ`, where $W$ is the pathwise
     unique nonnegative diffusion solving SDE with $W(0) = 0$ and generator
     $T f(x) = \alpha f'(x) + \frac{1}{2} x \sigma^2 m^{-1} f''(x)$ on $C_c^\infty(\mathbb{R})$.

## Main declarations

* `Papers.arxiv_2112_09887.extendedContinuousMapping`: Lemma A.1.
* `Papers.arxiv_2112_09887.fellerBranchingSDE_existsUnique`,
  `Papers.arxiv_2112_09887.fellerBranchingSDE_ae_nonneg_and_generator`,
  `not_fellerBranchingSDE_ae_nonneg_of_neg_drift`: Theorem A.2 and sharpness witness for $c < 0$.
* `Papers.arxiv_2112_09887.IsCriticalCBP.isFellerBranchingSDE_martingale_iff`,
  `Papers.arxiv_2112_09887.IsCriticalCBP.existsUnique_martingaleSDE`: SDE
  $\leftrightarrow$ equivalence and strong well-posedness.
* `Papers.arxiv_2112_09887.IsCriticalCBP.theorem_3_2`,
  `Papers.arxiv_2112_09887.IsCriticalCBP.theorem_3_2_exists`: Theorem 3.2.
* `Papers.arxiv_2112_09887.IsCriticalCBP.theorem_3_1`,
  `Papers.arxiv_2112_09887.IsCriticalCBP.theorem_3_1_exists`: Theorem 3.1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.09887`):
* Section 3, Theorem 3.1, SDE, Proof of Theorem 3.1:
  `psiSeq`, `psiLimit`, `IsCriticalCBP.fellerGenerator`,
  `IsCriticalCBP.tendstoInDistribution_rescaledStepProcess_of_martingaleStepProcess`,
  `IsCriticalCBP.theorem_3_1`, `IsCriticalCBP.theorem_3_1_exists`.
* Section 3, Theorem 3.2, eqs.,,: `IsCriticalCBP.isFellerBranchingSDE_martingale_iff`,
  `IsCriticalCBP.existsUnique_martingaleSDE`, `IsCriticalCBP.eq_map_psiLimit_martingaleSDE`,
  `IsCriticalCBP.theorem_3_2`, `IsCriticalCBP.theorem_3_2_exists`.
* Appendix, Theorem A.2, Lemma A.1:
  `fellerBranchingSDE_existsUnique`, `fellerBranchingSDE_ae_nonneg_and_generator`,
  `not_fellerBranchingSDE_ae_nonneg_of_neg_drift`, `extendedContinuousMapping`.

## Formalization notes

In Theorem A.2 (`\label{teo:exist}`, `main.tex:538-547`), the nonnegativity assertion
"$x \ge 0 \implies X(t)^{(x)} \ge 0$ a.s." requires $c \ge 0$ (which is omitted before the final
sentence of Theorem A.2; for $c < 0$, $X_t = c t$ solves the SDE with $b = 0, X_0 = 0$ and goes
negative). This is witnessed by `not_fellerBranchingSDE_ae_nonneg_of_neg_drift` and documented in
`Papers/arxiv_2112_09887/README.md`.
-/

public section

namespace Papers.arxiv_2112_09887

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Path transformations $\Psi^{(n+1)}$ and $\Psi$ on $D([0, \infty), \mathbb{R})$
and Lemma A.1 -/

section PathTransformations

/-- Rescaled step-grid drift-addition transformation $\Psi^{(n+1)} : D([0, \infty), \mathbb{R}) \to
D([0, \infty), \mathbb{R})$ defined by
$(\Psi^{(n+1)}(f))(t) = f(\lfloor (n+1)t \rfloor / (n+1)) +
(\lfloor (n+1)t \rfloor / (n+1))\alpha$. -/
noncomputable def psiSeq (α : ℝ) (n : ℕ) (f : ProbabilityTheory.SkorokhodSpace ℝ) :
    ProbabilityTheory.SkorokhodSpace ℝ where
  toFun t :=
    let q : ℝ := (⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1)
    f (Real.toNNReal q) + q * α
  isCadlag' := by
    let g : ℕ → ℝ := fun K ↦
      f (Real.toNNReal ((K : ℝ) / ((n : ℝ) + 1))) + ((K : ℝ) / ((n : ℝ) + 1)) * α
    exact ProbabilityTheory.isCadlag_floor_mul g (by positivity)

/-- Pointwise evaluation of `psiSeq α n`. -/
@[simp, grind =]
lemma psiSeq_apply (α : ℝ) (n : ℕ) (f : ProbabilityTheory.SkorokhodSpace ℝ) (t : ℝ≥0) :
    psiSeq α n f t =
      f (Real.toNNReal ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1))) +
        ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1)) * α := by
  rfl

/-- Limiting linear-drift transformation $\Psi : D([0, \infty), \mathbb{R}) \to
D([0, \infty), \mathbb{R})$ defined by $(\Psi(f))(t) = f(t) + \alpha t$. -/
noncomputable def psiLimit (α : ℝ) (f : ProbabilityTheory.SkorokhodSpace ℝ) :
    ProbabilityTheory.SkorokhodSpace ℝ where
  toFun t := f t + α * (t : ℝ)
  isCadlag' := f.isCadlag.add (continuous_const.mul NNReal.continuous_coe).isCadlag

/-- Pointwise evaluation of `psiLimit α`. -/
@[simp, grind =]
lemma psiLimit_apply (α : ℝ) (f : ProbabilityTheory.SkorokhodSpace ℝ) (t : ℝ≥0) :
    psiLimit α f t = f t + α * (t : ℝ) := by
  rfl

/-- Borel measurability of `psiSeq α n` on `ProbabilityTheory.SkorokhodSpace ℝ`. -/
theorem measurable_psiSeq (α : ℝ) (n : ℕ) : Measurable (psiSeq α n) := by
  rw [measurable_iff_comap_le]
  conv_lhs =>
    change MeasurableSpace.comap (psiSeq α n) inferInstance
    rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
      SkorokhodSpace.cylindricalMeasurableSpace_def]
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact (SkorokhodSpace.measurable_eval _).add_const _

/-- Borel measurability of `psiLimit α` on `ProbabilityTheory.SkorokhodSpace ℝ`. -/
theorem measurable_psiLimit (α : ℝ) : Measurable (psiLimit α) := by
  rw [measurable_iff_comap_le]
  conv_lhs =>
    change MeasurableSpace.comap (psiLimit α) inferInstance
    rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalMeasurableSpace,
      SkorokhodSpace.cylindricalMeasurableSpace_def]
  rw [MeasurableSpace.comap_iSup, iSup_le_iff]
  intro t
  rw [MeasurableSpace.comap_comp, ← measurable_iff_comap_le]
  exact (SkorokhodSpace.measurable_eval t).add_const _

/-- Closedness of the subspace of continuous paths $\{f \in D([0, \infty), \mathbb{R}) \mid
\mathrm{Continuous}\ f\}$ in the Skorokhod $J_1$ topology. -/
theorem isClosed_setOf_continuous_skorokhod :
    IsClosed {f : ProbabilityTheory.SkorokhodSpace ℝ | Continuous f} := by
  refine isSeqClosed_iff_isClosed.mp fun u f hu hlim ↦ ?_
  rw [Set.mem_ofPred_eq, Metric.continuous_iff]
  intro t₀ ε hε
  let T : ℝ≥0 := t₀ + 1
  let η : ℝ := min (1 / 2) (ε / 3)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  rcases ((SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt.mp hlim) T η hη).exists with
    ⟨N, γ, hγ⟩
  have hγ_td : SkorokhodSpace.timeDistortion γ T ≤ η :=
    (le_max_left _ _).trans hγ.le
  have hγ_dist : SkorokhodSpace.distSupAt f (u N) γ T < ε / 3 :=
    ((le_max_right _ _).trans_lt hγ).trans_le (min_le_right _ _)
  have hγT : t₀ < γ T := by
    have htd : |(γ T : ℝ) - (T : ℝ)| ≤ 1 / 2 :=
      (SkorokhodSpace.abs_coe_sub_le_timeDistortion γ le_rfl).trans
        (hγ_td.trans (min_le_left _ _))
    have h1 : -(1 / 2 : ℝ) ≤ (γ T : ℝ) - (T : ℝ) := (abs_le.mp htd).1
    change -(1 / 2 : ℝ) ≤ (γ T : ℝ) - ((t₀ : ℝ) + 1) at h1
    have hgt : (t₀ : ℝ) < (γ T : ℝ) := by linarith
    exact NNReal.coe_lt_coe.mp hgt
  let s₀ : ℝ≥0 := γ.symm t₀
  have hs₀_le : s₀ ≤ T := (γ.le_iff_le).mp (by simp [s₀, hγT.le])
  have huc : ContinuousAt (fun y : ℝ≥0 ↦ u N (γ.symm y)) t₀ :=
    ((hu N).continuousAt).comp γ.symm.continuous.continuousAt
  rcases Metric.continuousAt_iff.mp huc (ε / 3) (by positivity) with ⟨δ₁, hδ₁, hδ₁_bound⟩
  let δ : ℝ := min δ₁ ((γ T : ℝ) - (t₀ : ℝ))
  have hδ : 0 < δ := lt_min hδ₁ (sub_pos.mpr (NNReal.coe_lt_coe.mpr hγT))
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hy_lt_γT : y < γ T := by
    rw [← NNReal.coe_lt_coe]
    rw [NNReal.dist_eq] at hy
    have hlt2 : dist y t₀ < (γ T : ℝ) - (t₀ : ℝ) := hy.trans_le (min_le_right _ _)
    rw [NNReal.dist_eq] at hlt2
    linarith [(abs_lt.mp hlt2).2]
  have hsy_le : γ.symm y ≤ T := (γ.le_iff_le).mp (by simpa using hy_lt_γT.le)
  have h1 : dist (f y) (u N (γ.symm y)) < ε / 3 := by
    have hfy : f (γ (γ.symm y)) = f y := by simp
    rw [← hfy]
    exact (SkorokhodSpace.dist_le_distSupAt f (u N) γ hsy_le).trans_lt hγ_dist
  have h2 : dist (u N (γ.symm y)) (u N s₀) < ε / 3 :=
    hδ₁_bound (hy.trans_le (min_le_left _ _))
  have h3 : dist (u N s₀) (f t₀) < ε / 3 := by
    have hft₀ : f (γ s₀) = f t₀ := by simp [s₀]
    rw [← hft₀, dist_comm]
    exact (SkorokhodSpace.dist_le_distSupAt f (u N) γ hs₀_le).trans_lt hγ_dist
  linarith [dist_triangle (f y) (u N (γ.symm y)) (u N s₀),
    dist_triangle (f y) (u N s₀) (f t₀)]

/-- Borel measurability of $\{f \in D([0, \infty), \mathbb{R}) \mid \mathrm{Continuous}\ f\}$ in
`ProbabilityTheory.SkorokhodSpace ℝ`. -/
theorem measurableSet_setOf_continuous_skorokhod :
    MeasurableSet {f : ProbabilityTheory.SkorokhodSpace ℝ | Continuous f} :=
  isClosed_setOf_continuous_skorokhod.measurableSet

/-- Locally uniform continuity along sequences at continuous paths: if
$f \in D([0, \infty), \mathbb{R})$ is continuous and $f_n \to f$ locally uniformly on
$\mathbb{R}_{\ge 0}$, then $\Psi^{(n+1)}(f_n) \to \Psi(f)$ locally uniformly on
$\mathbb{R}_{\ge 0}$. -/
theorem tendstoLocallyUniformly_psiSeq_of_continuous (α : ℝ)
    {f : ProbabilityTheory.SkorokhodSpace ℝ} (hf : Continuous f)
    {fn : ℕ → ProbabilityTheory.SkorokhodSpace ℝ}
    (hfn : TendstoLocallyUniformly (fun n t ↦ fn n t) f atTop) :
    TendstoLocallyUniformly (fun n t ↦ psiSeq α n (fn n) t) (psiLimit α f) atTop := by
  rw [SkorokhodSpace.tendstoLocallyUniformly_iff_forall_Iic] at hfn ⊢
  intro T ε hε
  have huc : UniformContinuousOn f (Icc (0 : ℝ≥0) (T + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / 3) (by positivity) with ⟨δ, hδ, hδ_bound⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_one_div_lt hδ
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt
    (show 0 < ε / (3 * (|α| + 1)) by positivity)
  filter_upwards [hfn (T + 1) (ε / 3) (by positivity),
    eventually_ge_atTop (max N₁ N₂)] with n hfn_unif hn t ht
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  let q : ℝ := (⌊N * (t : ℝ)⌋₊ : ℝ) / N
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have hq_le_t : q ≤ (t : ℝ) := by
    dsimp only [q]
    rw [div_le_iff₀ hN, mul_comm]
    exact Nat.floor_le (mul_nonneg (show (0 : ℝ) ≤ (t : ℝ) from t.2) hN.le)
  have ht_sub_q : (t : ℝ) - q ≤ 1 / N := by
    have hlt : N * (t : ℝ) < (⌊N * (t : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one (N * (t : ℝ))
    dsimp only [q]
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hN, mul_comm]
    linarith
  have hN₁_le : (N₁ : ℝ) + 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.add_le_add_right (le_trans (le_max_left N₁ N₂) hn) 1
  have hN₂_le : (N₂ : ℝ) + 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.add_le_add_right (le_trans (le_max_right N₁ N₂) hn) 1
  have h1N_lt_δ : 1 / N < δ :=
    (one_div_le_one_div_of_le (by positivity) hN₁_le).trans_lt hN₁
  have h1N_lt_α : 1 / N < ε / (3 * (|α| + 1)) :=
    (one_div_le_one_div_of_le (by positivity) hN₂_le).trans_lt hN₂
  let tq : ℝ≥0 := Real.toNNReal q
  have htq_coe : (tq : ℝ) = q := Real.coe_toNNReal q hq_nn
  have htq_le : tq ≤ T + 1 := by
    rw [← NNReal.coe_le_coe, htq_coe]
    exact hq_le_t.trans (NNReal.coe_le_coe.mpr (ht.trans le_self_add))
  have hdist_tq : dist tq t < δ := by
    rw [NNReal.dist_eq, htq_coe, abs_of_nonpos (sub_nonpos.mpr hq_le_t), neg_sub]
    exact ht_sub_q.trans_lt h1N_lt_δ
  have h_term1 : dist (fn n tq) (f tq) < ε / 3 := hfn_unif tq htq_le
  have h_term2 : dist (f tq) (f t) < ε / 3 :=
    hδ_bound tq ⟨zero_le, htq_le⟩ t ⟨zero_le, ht.trans le_self_add⟩ hdist_tq
  have h_term3 : |q * α - α * (t : ℝ)| < ε / 3 := by
    have heq : q * α - α * (t : ℝ) = (-α) * ((t : ℝ) - q) := by ring
    rw [heq, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hq_le_t)]
    calc |α| * ((t : ℝ) - q)
        ≤ (|α| + 1) * (1 / N) :=
          mul_le_mul (by linarith) ht_sub_q (sub_nonneg.mpr hq_le_t) (by positivity)
      _ < (|α| + 1) * (ε / (3 * (|α| + 1))) :=
          mul_lt_mul_of_pos_left h1N_lt_α (by positivity)
      _ = ε / 3 := by field_simp [show |α| + 1 ≠ 0 by positivity]
  rw [psiSeq_apply, psiLimit_apply, Real.dist_eq] at *
  dsimp only [N, q, tq] at h_term1 h_term2 h_term3
  have htri : |fn n (Real.toNNReal ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1))) +
      ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1)) * α - (f t + α * (t : ℝ))| ≤
      |fn n (Real.toNNReal ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1))) -
        f (Real.toNNReal ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1)))| +
      |f (Real.toNNReal ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1))) - f t| +
      |((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1)) * α - α * (t : ℝ)| := by
    have hsplit : fn n (Real.toNNReal ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1))) +
        ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1)) * α - (f t + α * (t : ℝ)) =
        (fn n (Real.toNNReal ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1))) -
          f (Real.toNNReal ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1)))) +
        (f (Real.toNNReal ((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1))) - f t) +
        (((⌊((n : ℝ) + 1) * (t : ℝ)⌋₊ : ℝ) / ((n : ℝ) + 1)) * α - α * (t : ℝ)) := by ring
    rw [hsplit]
    exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
  linarith

/-- **Lemma A.1 (`\label{lema:cmt}`, extended continuous mapping theorem, Kallenberg
Theorem 3.27)**: let $S$ and $T$ be metric spaces, let $X_n \xrightarrow{\mathcal{D}} X$ in $S$,
and let $h, h_n : S \to T$ be Borel-measurable maps with a Borel set $C \subseteq S$ such that
$X \in C$ almost surely and $h_n(s_n) \to h(s)$ whenever $s_n \to s \in C$. Then
$h_n(X_n) \xrightarrow{\mathcal{D}} h(X)$ in $T$. -/
theorem extendedContinuousMapping
    {Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {S T : Type*} [MetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    [MetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    {X : (n : ℕ) → Ω n → S} {Xlim : Ω' → S} {hn : ℕ → S → T} {h : S → T} {C : Set S}
    (hX : TendstoInDistribution X atTop Xlim μ μ')
    (h_hn : ∀ n, Measurable (hn n)) (h_h : Measurable h)
    (hC_meas : MeasurableSet C) (hC_prob : ∀ᵐ ω ∂μ', Xlim ω ∈ C)
    (hC_cont : ∀ s ∈ C, ∀ sn : ℕ → S,
      Tendsto sn atTop (𝓝 s) → Tendsto (fun n ↦ hn n (sn n)) atTop (𝓝 (h s))) :
    TendstoInDistribution (fun n ↦ hn n ∘ X n) atTop (h ∘ Xlim) μ μ' :=
  hX.comp_seq_eval h_hn h_h hC_meas hC_prob hC_cont

end PathTransformations

/-! ### 2. Appendix Theorem A.2: Feller branching SDE -/

section TheoremA2

private lemma hasCompactSupport_deriv_of_hasCompactSupport {f : ℝ → ℝ}
    (hf : HasCompactSupport f) : HasCompactSupport (deriv f) := by
  refine HasCompactSupport.of_support_subset_isCompact hf fun x hx ↦ ?_
  by_contra hnot
  have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
  have hEq : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx (by rw [hEq.deriv_eq]; exact deriv_const x (0 : ℝ))

private lemma exists_bound_and_uc_of_contDiff_compactSupport {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hcs : HasCompactSupport f) :
    ContDiff ℝ 2 f ∧ (∃ M₁, ∀ x, |deriv f x| ≤ M₁) ∧ (∃ M₂, ∀ x, |deriv (deriv f) x| ≤ M₂) ∧
      UniformContinuous (deriv (deriv f)) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by simp)
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv (n := 1)).mp hf2 |>.2.2
  have hcd1 : Continuous (deriv f) := hf1.continuous
  have hcd2 : Continuous (deriv (deriv f)) := hf1.continuous_deriv le_rfl
  have hcs1 : HasCompactSupport (deriv f) := hasCompactSupport_deriv_of_hasCompactSupport hcs
  have hcs2 : HasCompactSupport (deriv (deriv f)) :=
    hasCompactSupport_deriv_of_hasCompactSupport hcs1
  obtain ⟨M₁, hM₁⟩ := hcd1.bounded_above_of_compact_support hcs1
  obtain ⟨M₂, hM₂⟩ := hcd2.bounded_above_of_compact_support hcs2
  exact ⟨hf2, ⟨M₁, fun x ↦ by simpa [Real.norm_eq_abs] using hM₁ x⟩,
    ⟨M₂, fun x ↦ by simpa [Real.norm_eq_abs] using hM₂ x⟩,
    hcs2.uniformContinuous_of_continuous hcd2⟩

/-- **Theorem A.2 (`\label{teo:exist}`, Part 1 — strong existence and pathwise uniqueness)**:
for real constants $a > 0$ and $b, c \in \mathbb{R}$, any almost surely continuous filtered
pre-Brownian motion $(\mathcal{F}, W, P)$, and any initial value $x \in \mathbb{R}$, the Feller
branching SDE $\mathrm{d}X(t) = (b X(t) + c)\,\mathrm{d}t + \sqrt{2 a X(t)^+}\,\mathrm{d}W_t$
has a pathwise unique strong solution starting at $X(0) = x$ almost surely. -/
theorem fellerBranchingSDE_existsUnique {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a : ℝ} (ha : 0 < a) (b c x : ℝ) :
    (∃ X : ℝ≥0 → Ω → ℝ, IsFellerBranchingSDE ℱ W P a b c X ∧ (∀ᵐ ω ∂P, X 0 ω = x)) ∧
      (∀ X Y : ℝ≥0 → Ω → ℝ, IsFellerBranchingSDE ℱ W P a b c X →
        IsFellerBranchingSDE ℱ W P a b c Y →
        (∀ᵐ ω ∂P, X 0 ω = x) → (∀ᵐ ω ∂P, Y 0 ω = x) →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = Y t ω) :=
  ⟨exists_isFellerBranchingSDE_const hW hcW ha.le x,
    fun _ _ hX hY hX0 hY0 ↦ indistinguishable_of_isFellerBranchingSDE ha.le hX hY
      ((hX0.and hY0).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2.symm)⟩

/-- **Theorem A.2 (`\label{teo:exist}`, Parts 2–3 — nonnegativity preservation and diffusion
generator)**: when $a > 0$, $c \ge 0$, and $X$ solves the Feller branching SDE with
$X(0) = x \ge 0$ almost surely, one has $X(t) \ge 0$ for all $t \ge 0$ almost surely, and $X$
solves the martingale problem for the diffusion generator
$T f(y) = (b y + c) f'(y) + a y f''(y)$ on $C_c^\infty(\mathbb{R})$. -/
theorem fellerBranchingSDE_ae_nonneg_and_generator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {a b c x : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (hx : 0 ≤ x)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsFellerBranchingSDE ℱ W P a b c X) (hX0 : ∀ᵐ ω ∂P, X 0 ω = x) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω) ∧
      ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        ∀ {s t : ℝ≥0}, s ≤ t → ∀ {A : Set Ω}, MeasurableSet[ℱ s] A →
          (∫ ω in A, f (X t ω) ∂P) - (∫ ω in A, f (X s ω) ∂P) =
            ∫ r in (s : ℝ)..(t : ℝ),
              ∫ ω in A, diffusionGenerator (fun y ↦ b * y + c) (fun y ↦ 2 * a * y) f
                (X r.toNNReal ω) ∂P := by
  have h0nn : ∀ᵐ ω ∂P, 0 ≤ X 0 ω := hX0.mono fun _ hω ↦ hω.symm ▸ hx
  refine ⟨hX.ae_nonneg ha.le hc h0nn, fun {f} hf hcs {s t} hst {A} hA ↦ ?_⟩
  obtain ⟨hf2, hM₁, hM₂, huc⟩ := exists_bound_and_uc_of_contDiff_compactSupport hf hcs
  exact hX.setIntegral_diffusionGenerator ha.le hc h0nn hf2 hM₁ hM₂ huc hst hA

/-- **Sharpness counterexample for Theorem A.2 (`\label{teo:exist}`, $c < 0$)**: the hypothesis
$c \ge 0$ is necessary for almost-sure nonnegativity preservation; for any $a > 0$ and $c < 0$,
the deterministic path $X(t) = c t$ solves the SDE with $b = 0$ and $X(0) = 0$ yet becomes strictly
negative for $t > 0$. -/
theorem not_fellerBranchingSDE_ae_nonneg_of_neg_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a c : ℝ} (ha : 0 < a) (hc : c < 0) :
    ∃ X : ℝ≥0 → Ω → ℝ, IsFellerBranchingSDE ℱ W P a 0 c X ∧ (∀ ω, X 0 ω = 0) ∧
      ¬ (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω) :=
  not_ae_nonneg_of_neg_drift hW hcW ha.le hc

end TheoremA2

/-! ### 3. Continuous mapping reduction, Feller generator, genuine SDE equivalence,
and Theorems 3.2 and 3.1 -/

namespace IsCriticalCBP

open ControlledBranchingProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable {cbp : ControlledBranchingProcess Ω P}

/-- **Equation (8) / Proof of Theorem 3.1**: applying $\Psi^{(n+1)}$ to the
martingale step process $\mathcal{M}_{n+1}(\omega)$ recovers the rescaled controlled branching
step process $W_{n+1}(\omega)$ identically on $[0, \infty)$. -/
theorem psiSeq_martingaleStepProcess_eq (hcrit : IsCriticalCBP cbp) (n : ℕ) (ω : Ω) :
    psiSeq hcrit.α n (hcrit.martingaleStepProcess n ω) = cbp.rescaledStepProcess n ω := by
  ext t
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  let K : ℕ := ⌊N * (t : ℝ)⌋₊
  let q : ℝ := (K : ℝ) / N
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have hNq : N * ((Real.toNNReal q : ℝ≥0) : ℝ) = (K : ℝ) := by
    rw [Real.coe_toNNReal q hq_nn]
    dsimp only [q]
    exact mul_div_cancel₀ (K : ℝ) hN.ne'
  rw [psiSeq_apply, hcrit.martingaleStepProcess_apply_eq, rescaledStepProcess_apply]
  change (1 / N) * cbp.genReal ⌊N * ((Real.toNNReal q : ℝ≥0) : ℝ)⌋₊ ω -
      (⌊N * ((Real.toNNReal q : ℝ≥0) : ℝ)⌋₊ : ℝ) / N * hcrit.α + q * hcrit.α =
    (1 / N) * cbp.genReal K ω
  rw [hNq, Nat.floor_natCast]
  dsimp only [q]
  ring

/-- **Continuous mapping reduction (`Theorem 3.2 → Theorem 3.1`, `\label{teo:previo}` $\implies$
`\label{teor:main}`)**: if the martingale step processes $\mathcal{M}_{n+1}$ converge in
distribution in `ProbabilityTheory.SkorokhodSpace ℝ` to a process $\mathcal{M}$ with almost surely
continuous sample paths, then the rescaled controlled branching processes $W_{n+1}$ converge in
distribution in `ProbabilityTheory.SkorokhodSpace ℝ` to $W = \Psi \circ \mathcal{M}$
($W(t) = \mathcal{M}(t) + \alpha t$). -/
theorem tendstoInDistribution_rescaledStepProcess_of_martingaleStepProcess
    (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℳ : Ω' → ProbabilityTheory.SkorokhodSpace ℝ}
    (hℳ_conv : TendstoInDistribution hcrit.martingaleStepProcess atTop ℳ (fun _ ↦ P) P')
    (hℳ_cont : ∀ᵐ ω' ∂P', Continuous (ℳ ω')) :
    TendstoInDistribution cbp.rescaledStepProcess atTop (psiLimit hcrit.α ∘ ℳ)
      (fun _ ↦ P) P' := by
  have hcomp : (fun n : ℕ ↦ psiSeq hcrit.α n ∘ hcrit.martingaleStepProcess n) =
      cbp.rescaledStepProcess := by
    ext n ω t
    exact DFunLike.congr_fun (hcrit.psiSeq_martingaleStepProcess_eq n ω) t
  rw [← hcomp]
  exact ProbabilityTheory.SkorokhodSpace.tendstoInDistribution_comp_seq
    hℳ_conv (measurable_psiSeq hcrit.α) (measurable_psiLimit hcrit.α)
    measurableSet_setOf_continuous_skorokhod hℳ_cont
    (fun _ hf ↦ hf) (fun _ hf _ hfn ↦ tendstoLocallyUniformly_psiSeq_of_continuous hcrit.α hf hfn)

/-- **Feller diffusion generator (`Theorem 3.1`)**:
$T f(x) = \alpha f'(x) + \frac{1}{2} \sigma^2 m^{-1} x f''(x)$ expressed via
`ProbabilityTheory.diffusionGenerator`. -/
noncomputable def fellerGenerator (hcrit : IsCriticalCBP cbp) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ProbabilityTheory.diffusionGenerator
    (fun _ ↦ hcrit.α) (fun y ↦ cbp.offspringVar * cbp.offspringMean⁻¹ * y) f x

/-- Definitional unfolding of `hcrit.fellerGenerator`. -/
lemma fellerGenerator_def (hcrit : IsCriticalCBP cbp) (f : ℝ → ℝ) (x : ℝ) :
    hcrit.fellerGenerator f x =
      ProbabilityTheory.diffusionGenerator
        (fun _ ↦ hcrit.α) (fun y ↦ cbp.offspringVar * cbp.offspringMean⁻¹ * y) f x := by
  rfl

/-- Pointwise evaluation of `hcrit.fellerGenerator`. -/
@[simp, grind =]
lemma fellerGenerator_apply (hcrit : IsCriticalCBP cbp) (f : ℝ → ℝ) (x : ℝ) :
    hcrit.fellerGenerator f x =
      hcrit.α * deriv f x + (1 / 2 : ℝ) * (cbp.offspringVar * cbp.offspringMean⁻¹ * x) *
        deriv (deriv f) x := by
  rw [fellerGenerator_def, diffusionGenerator_apply]

/-- Action of `hcrit.fellerGenerator` on an affine observable $y \mapsto c_1 y + c_0$. -/
theorem fellerGenerator_affine (hcrit : IsCriticalCBP cbp) (c₁ c₀ x : ℝ) :
    hcrit.fellerGenerator (fun y ↦ c₁ * y + c₀) x = c₁ * hcrit.α :=
  ProbabilityTheory.diffusionGenerator_affine _ _ c₁ c₀ x

/-- Action of `hcrit.fellerGenerator` on the quadratic observable $y \mapsto y^2$. -/
theorem fellerGenerator_sq (hcrit : IsCriticalCBP cbp) (x : ℝ) :
    hcrit.fellerGenerator (fun y ↦ y ^ 2) x =
      2 * x * hcrit.α + cbp.offspringVar * cbp.offspringMean⁻¹ * x :=
  ProbabilityTheory.diffusionGenerator_sq _ _ x

/-- Bilinear carré du champ of `hcrit.fellerGenerator` on $C^2(\mathbb{R})$ observables:
$\Gamma_T(f, g)(x) = \frac{1}{2} \sigma^2 m^{-1} x f'(x) g'(x)$. -/
theorem bilinearCarreDuChamp_fellerGenerator (hcrit : IsCriticalCBP cbp) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : ℝ) :
    ProbabilityTheory.bilinearCarreDuChamp hcrit.fellerGenerator f g x =
      (1 / 2 : ℝ) * (cbp.offspringVar * cbp.offspringMean⁻¹ * x) * deriv f x * deriv g x :=
  ProbabilityTheory.bilinearCarreDuChamp_diffusionGenerator _ _ hf hg x

/-- **Yamada–Watanabe modulus witness for the Feller diffusion SDE**: when $\sigma^2 > 0$, the
diffusion coefficient
$\gamma_W(x) = \sqrt{\sigma^2 m^{-1} \max(x, 0)}$ is a Yamada–Watanabe modulus on $(0, 1]$,
ensuring pathwise uniqueness in Theorem A.2. -/
theorem isYamadaWatanabeModulus_fellerVolatility (hcrit : IsCriticalCBP cbp)
    (hσ : 0 < cbp.offspringVar) :
    ProbabilityTheory.IsYamadaWatanabeModulus
      (fun u ↦ Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ * max u 0)) 1 := by
  let c : ℝ := Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (mul_pos hσ (inv_pos.mpr hcrit.offspringMean_pos))
  have hbase := ProbabilityTheory.isYamadaWatanabeModulus_sqrt_max
  have h_eq : EqOn
      (fun u ↦ Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ * max u 0))
      (fun u ↦ c * Real.sqrt (max u 0)) (Ici 0) := fun u _ ↦
    Real.sqrt_mul
      (mul_nonneg cbp.offspringVar_nonneg (inv_nonneg.mpr hcrit.offspringMean_pos.le)) _
  have hcont : ContinuousOn (fun u : ℝ ↦ c * Real.sqrt (max u 0)) (Ici 0) :=
    (continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_id.max continuous_const))).continuousOn
  refine ⟨hbase.delta_pos, by simp,
    hcont.congr (fun u hu ↦ by dsimp only; exact h_eq hu),
    fun x hx y hy hxy ↦ h_eq hx ▸ h_eq hy ▸
      mul_le_mul_of_nonneg_left (hbase.monotoneOn hx hy hxy) hc_pos.le,
    fun u hu ↦ h_eq hu.le ▸ mul_pos hc_pos (hbase.pos hu), ?_⟩
  have h_int_eq : (fun r : ℝ ↦ ∫ u in r..1,
        (Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ * max u 0) ^ 2)⁻¹) =ᶠ[𝓝[>] 0]
      fun r : ℝ ↦ (c ^ 2)⁻¹ * ∫ u in r..1, (Real.sqrt (max u 0) ^ 2)⁻¹ := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    have hcongr : EqOn
        (fun u ↦ (Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ * max u 0) ^ 2)⁻¹)
        (fun u ↦ (c ^ 2)⁻¹ * (Real.sqrt (max u 0) ^ 2)⁻¹) (uIcc r 1) := by
      intro u hu
      rw [uIcc_of_le hr.2] at hu
      have heq_u := h_eq (hr.1.le.trans hu.1)
      dsimp only at heq_u ⊢
      rw [heq_u, mul_pow, mul_inv]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul]
  exact (hbase.tendsto_integral_inv_sq.const_mul_atTop (inv_pos.mpr (sq_pos_of_pos hc_pos))).congr'
    h_int_eq.symm

/-- **Hölder-$1/2$ continuity bound for the Feller branching volatility**:
$|\sqrt{\sigma^2 m^{-1} \max(x, 0)} - \sqrt{\sigma^2 m^{-1} \max(y, 0)}| \le
\sqrt{\sigma^2 m^{-1}} \sqrt{|x - y|}$ for all $x, y \in \mathbb{R}$. -/
theorem abs_fellerVolatility_sub_le (hcrit : IsCriticalCBP cbp) (x y : ℝ) :
    |Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ * max x 0) -
      Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ * max y 0)| ≤
      Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹) * Real.sqrt |x - y| := by
  have hc_nn : 0 ≤ cbp.offspringVar * cbp.offspringMean⁻¹ :=
    mul_nonneg cbp.offspringVar_nonneg (inv_nonneg.mpr hcrit.offspringMean_pos.le)
  rw [Real.sqrt_mul hc_nn, Real.sqrt_mul hc_nn, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (ProbabilityTheory.abs_sqrt_max_sub_le x y) (Real.sqrt_nonneg _)

/-- **Genuine Itô-process SDE bijection (`\label{sde2}` $\leftrightarrow$ `\label{sde3}` /
`\label{sde1}`)**: for any filtered pre-Brownian motion $(\mathcal{F}, B, P')$, a process
$\mathcal{M}$ solves the zero-drift SDE
$\mathrm{d}\mathcal{M}(t) = \sqrt{\sigma^2 m^{-1} (\mathcal{M}(t) + \alpha t)^+}\,\mathrm{d}B_t$
if and only if $\mathcal{P}(t) = \mathcal{M}(t) + \alpha t$ solves the constant-drift Feller
branching SDE $\mathrm{d}\mathcal{P}(t) = \alpha\,\mathrm{d}t +
\sqrt{\sigma^2 m^{-1} \mathcal{P}(t)^+}\,\mathrm{d}B_t$. -/
theorem isFellerBranchingSDE_martingale_iff (hcrit : IsCriticalCBP cbp)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ℱ : Filtration ℝ≥0 mΩ'}
    {B : ℝ≥0 → Ω' → ℝ} {P' : Measure Ω'} (ℳ : ℝ≥0 → Ω' → ℝ) :
    IsL2ItoProcess ℱ B P' ℳ 0
        (fun t ω ↦ Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ *
          max (ℳ t ω + hcrit.α * (t : ℝ)) 0)) ↔
      IsFellerBranchingSDE ℱ B P' (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) 0 hcrit.α
        (fun t ω ↦ ℳ t ω + hcrit.α * (t : ℝ)) := by
  have h2a : 2 * (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) =
      cbp.offspringVar * cbp.offspringMean⁻¹ := by ring
  simpa only [h2a] using
    isFellerBranchingSDE_add_linear_drift_iff (ℱ := ℱ) (W := B) (P := P')
      (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) hcrit.α ℳ

/-- **Strong existence and pathwise uniqueness for SDE** for arbitrary initial
value $x \in \mathbb{R}$, proved via the drift-shift equivalence with the Feller branching SDE
(`\label{sde3}`/`\label{sde1}`). -/
theorem existsUnique_martingaleSDE (hcrit : IsCriticalCBP cbp)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ℱ : Filtration ℝ≥0 mΩ'}
    {B : ℝ≥0 → Ω' → ℝ} {P' : Measure Ω'}
    (hB : IsFilteredPreBrownianReal ℱ B P') (hcB : ∀ᵐ ω ∂P', Continuous (fun t ↦ B t ω))
    (x : ℝ) :
    (∃ ℳ : ℝ≥0 → Ω' → ℝ,
      IsL2ItoProcess ℱ B P' ℳ 0
        (fun t ω ↦ Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ *
          max (ℳ t ω + hcrit.α * (t : ℝ)) 0)) ∧
      (∀ᵐ ω ∂P', ℳ 0 ω = x)) ∧
    (∀ ℳ₁ ℳ₂ : ℝ≥0 → Ω' → ℝ,
      IsL2ItoProcess ℱ B P' ℳ₁ 0
        (fun t ω ↦ Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ *
          max (ℳ₁ t ω + hcrit.α * (t : ℝ)) 0)) →
      IsL2ItoProcess ℱ B P' ℳ₂ 0
        (fun t ω ↦ Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ *
          max (ℳ₂ t ω + hcrit.α * (t : ℝ)) 0)) →
      (∀ᵐ ω ∂P', ℳ₁ 0 ω = x) → (∀ᵐ ω ∂P', ℳ₂ 0 ω = x) →
      ∀ᵐ ω ∂P', ∀ t : ℝ≥0, ℳ₁ t ω = ℳ₂ t ω) := by
  have ha : 0 ≤ cbp.offspringVar * cbp.offspringMean⁻¹ / 2 := div_nonneg
    (mul_nonneg cbp.offspringVar_nonneg (inv_nonneg.mpr hcrit.offspringMean_pos.le)) zero_le_two
  constructor
  · obtain ⟨W, hW, hW0⟩ := exists_isFellerBranchingSDE_const hB hcB ha x
    refine ⟨fun t ω ↦ W t ω - hcrit.α * (t : ℝ), ?_, hW0.mono fun ω hω ↦ by simp [hω]⟩
    rw [hcrit.isFellerBranchingSDE_martingale_iff]
    simpa only [sub_add_cancel] using hW
  · intro ℳ₁ ℳ₂ h1 h2 h0₁ h0₂
    have hP₁ := (hcrit.isFellerBranchingSDE_martingale_iff ℳ₁).mp h1
    have hP₂ := (hcrit.isFellerBranchingSDE_martingale_iff ℳ₂).mp h2
    have h0eq : ∀ᵐ ω ∂P', ℳ₁ 0 ω + hcrit.α * ((0 : ℝ≥0) : ℝ) =
        ℳ₂ 0 ω + hcrit.α * ((0 : ℝ≥0) : ℝ) :=
      (h0₁.and h0₂).mono fun _ ⟨ha₁, ha₂⟩ ↦ by simp [ha₁, ha₂]
    exact (indistinguishable_of_isFellerBranchingSDE ha hP₁ hP₂ h0eq).mono fun ω hω t ↦
      add_right_cancel (hω t)

/-- **Equation**: for any solution $\mathcal{M}$ of SDE
with $\mathcal{M}(0) = 0$ a.s. and any solution $W$ of SDE with $W(0) = 0$ a.s.
(possibly on different probability spaces), $\Psi(\mathcal{M}) = \{\mathcal{M}(t) + \alpha t\}$
and $W$ have the same probability law on `ProbabilityTheory.SkorokhodSpace ℝ`. -/
theorem eq_map_psiLimit_martingaleSDE (hcrit : IsCriticalCBP cbp)
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {B₁ : ℝ≥0 → Ω₁ → ℝ} {B₂ : ℝ≥0 → Ω₂ → ℝ}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {ℳ : ℝ≥0 → Ω₁ → ℝ} {W : ℝ≥0 → Ω₂ → ℝ}
    (hℳ : IsL2ItoProcess ℱ₁ B₁ P₁ ℳ 0
      (fun t ω ↦ Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ *
        max (ℳ t ω + hcrit.α * (t : ℝ)) 0)))
    (hℳ0 : ∀ᵐ ω ∂P₁, ℳ 0 ω = 0)
    (hW : IsFellerBranchingSDE ℱ₂ B₂ P₂ (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) 0 hcrit.α W)
    (hW0 : ∀ᵐ ω ∂P₂, W 0 ω = 0) :
    P₁.map (psiLimit hcrit.α ∘ toSkorokhodOfContinuous P₁ ℳ) =
      P₂.map (toSkorokhodOfContinuous P₂ W) := by
  have ha : 0 ≤ cbp.offspringVar * cbp.offspringMean⁻¹ / 2 := div_nonneg
    (mul_nonneg cbp.offspringVar_nonneg (inv_nonneg.mpr hcrit.offspringMean_pos.le)) zero_le_two
  have hP₁ : IsFellerBranchingSDE ℱ₁ B₁ P₁
      (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) 0 hcrit.α
      (fun t ω ↦ ℳ t ω + hcrit.α * (t : ℝ)) :=
    (hcrit.isFellerBranchingSDE_martingale_iff ℳ).mp hℳ
  have hP₁0 : ∀ᵐ ω ∂P₁, ℳ 0 ω + hcrit.α * ((0 : ℝ≥0) : ℝ) = 0 :=
    hℳ0.mono fun _ hω ↦ by simp [hω]
  have hP₁_nn := hP₁.ae_nonneg ha hcrit.α_pos.le (hP₁0.mono fun _ hω ↦ hω.symm.le)
  have hW_nn := hW.ae_nonneg ha hcrit.α_pos.le (hW0.mono fun _ hω ↦ hω.symm.le)
  have hP₁_ito : IsL2ItoProcess ℱ₁ B₁ P₁ (fun t ω ↦ ℳ t ω + hcrit.α * (t : ℝ))
      (fun _ _ ↦ hcrit.α)
      (fun t ω ↦ Real.sqrt (2 * (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) *
        max (ℳ t ω + hcrit.α * (t : ℝ)) 0)) := by
    simpa only [zero_mul, zero_add] using (isFellerBranchingSDE_iff _ _ _ _ _ _ _).mp hP₁
  have hW_ito : IsL2ItoProcess ℱ₂ B₂ P₂ W (fun _ _ ↦ hcrit.α)
      (fun t ω ↦ Real.sqrt (2 * (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) *
        max (W t ω) 0)) := by
    simpa only [zero_mul, zero_add] using (isFellerBranchingSDE_iff _ _ _ _ _ _ _).mp hW
  have h_ae_eq : psiLimit hcrit.α ∘ toSkorokhodOfContinuous P₁ ℳ =ᵐ[P₁]
      toSkorokhodOfContinuous P₁ (fun t ω ↦ ℳ t ω + hcrit.α * (t : ℝ)) := by
    filter_upwards [toSkorokhodOfContinuous_ae_eq hℳ.ae_continuous_X,
      toSkorokhodOfContinuous_ae_eq hP₁_ito.ae_continuous_X] with ω h1 h2
    ext t
    rw [Function.comp_apply, psiLimit_apply, h1 t, h2 t]
  rw [Measure.map_congr h_ae_eq]
  exact map_toSkorokhodOfContinuous_eq_of_isL2ItoProcess ha hcrit.α_pos.le
    hP₁_ito hW_ito hP₁0 hW0 hP₁_nn hW_nn

/-- **Theorem 3.2**: let $\{Z_n\}_{n \ge 0}$ be a critical controlled
branching process satisfying hypotheses (A1) and (A2) with $E[Z_0^2] < \infty$. For any almost
surely continuous filtered pre-Brownian motion $(\mathcal{F}, B, P')$, SDE
$\mathrm{d}\mathcal{M}(t) = \sqrt{m^{-1}\sigma^2(\mathcal{M}(t) + \alpha t)^+}\,\mathrm{d}B_t$
with $\mathcal{M}(0) = 0$ admits a pathwise unique strong solution $\mathcal{M}$, and
$\mathcal{M}_{n+1} \xrightarrow{\mathcal{D}} \mathcal{M}$ in
`ProbabilityTheory.SkorokhodSpace ℝ`. -/
theorem theorem_3_2 (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ℱ : Filtration ℝ≥0 mΩ'}
    {B : ℝ≥0 → Ω' → ℝ} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hB : IsFilteredPreBrownianReal ℱ B P') (hcB : ∀ᵐ ω ∂P', Continuous (fun t ↦ B t ω)) :
    ∃ ℳ : ℝ≥0 → Ω' → ℝ,
      IsL2ItoProcess ℱ B P' ℳ 0
        (fun t ω ↦ Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ *
          max (ℳ t ω + hcrit.α * (t : ℝ)) 0)) ∧
      (∀ᵐ ω ∂P', ℳ 0 ω = 0) ∧
      (∀ ℳ' : ℝ≥0 → Ω' → ℝ,
        IsL2ItoProcess ℱ B P' ℳ' 0
          (fun t ω ↦ Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ *
            max (ℳ' t ω + hcrit.α * (t : ℝ)) 0)) →
        (∀ᵐ ω ∂P', ℳ' 0 ω = 0) →
        ∀ᵐ ω ∂P', ∀ t : ℝ≥0, ℳ' t ω = ℳ t ω) ∧
      TendstoInDistribution hcrit.martingaleStepProcess atTop
        (toSkorokhodOfContinuous P' ℳ) (fun _ ↦ P) P' := by
  have ha : 0 ≤ cbp.offspringVar * cbp.offspringMean⁻¹ / 2 := div_nonneg
    (mul_nonneg cbp.offspringVar_nonneg (inv_nonneg.mpr hcrit.offspringMean_pos.le)) zero_le_two
  obtain ⟨⟨ℳ, hℳ, hℳ0⟩, huniq⟩ := hcrit.existsUnique_martingaleSDE hB hcB 0
  let Wproc : ℝ≥0 → Ω' → ℝ := fun t ω ↦ ℳ t ω + hcrit.α * (t : ℝ)
  have hW_sde : IsFellerBranchingSDE ℱ B P'
      (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) 0 hcrit.α Wproc :=
    (hcrit.isFellerBranchingSDE_martingale_iff ℳ).mp hℳ
  have hW0 : ∀ᵐ ω ∂P', Wproc 0 ω = 0 := hℳ0.mono fun _ hω ↦ by simp [Wproc, hω]
  have hW_nn : ∀ᵐ ω ∂P', ∀ t : ℝ≥0, 0 ≤ Wproc t ω :=
    hW_sde.ae_nonneg ha hcrit.α_pos.le (hW0.mono fun _ hω ↦ hω.symm.le)
  have hW_ito : IsL2ItoProcess ℱ B P' Wproc (fun _ _ ↦ hcrit.α)
      (fun t ω ↦ Real.sqrt (2 * (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) *
        max (Wproc t ω) 0)) := by
    simpa only [zero_mul, zero_add] using (isFellerBranchingSDE_iff _ _ _ _ _ _ _).mp hW_sde
  have hW_meas : Measurable (toSkorokhodOfContinuous P' Wproc) :=
    measurable_toSkorokhodOfContinuous fun t ↦
      ((hW_ito.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ.le t)).measurable
  have hW_sk0 : ∀ᵐ ω ∂P', toSkorokhodOfContinuous P' Wproc ω 0 = 0 :=
    (toSkorokhodOfContinuous_ae_eq hW_ito.ae_continuous_X).and hW0 |>.mono fun _ ⟨h1, h2⟩ ↦ by
      rw [h1 0, h2]
  have hW_sknn : ∀ᵐ ω ∂P', ∀ t : ℝ≥0, 0 ≤ toSkorokhodOfContinuous P' Wproc ω t :=
    (toSkorokhodOfContinuous_ae_eq hW_ito.ae_continuous_X).and hW_nn |>.mono fun _ ⟨h1, h2⟩ t ↦ by
      rw [h1 t]; exact h2 t
  have hconv_inv := hcrit.tendstoInDistribution_martingaleStepProcess_of_fellerExpIdentity
    hW_meas (ae_continuous_toSkorokhodOfContinuous P' Wproc) hW_sk0 hW_sknn
    (fun r t s u lam m hsu hlam hti hm ↦
      fellerExpIdentity_map_toSkorokhodOfContinuous ha hcrit.α_pos.le hW_ito hW_nn
        r t s u hsu lam hlam m hti hm)
  have hℳ_meas : Measurable (toSkorokhodOfContinuous P' ℳ) :=
    measurable_toSkorokhodOfContinuous fun t ↦
      ((hℳ.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ.le t)).measurable
  have h_ae_inv : (fun ω ↦ psiInvLimit hcrit.α (toSkorokhodOfContinuous P' Wproc ω)) =ᵐ[P']
      toSkorokhodOfContinuous P' ℳ := by
    filter_upwards [toSkorokhodOfContinuous_ae_eq hW_ito.ae_continuous_X,
      toSkorokhodOfContinuous_ae_eq hℳ.ae_continuous_X] with ω h1 h2
    ext t
    rw [psiInvLimit_apply, h1 t, h2 t]
    simp [Wproc]
  have hconv : TendstoInDistribution hcrit.martingaleStepProcess atTop
      (toSkorokhodOfContinuous P' ℳ) (fun _ ↦ P) P' :=
    { forall_aemeasurable := hconv_inv.forall_aemeasurable
      aemeasurable_limit := hℳ_meas.aemeasurable
      tendsto := by
        have hmap_eq : P'.map (fun ω ↦ psiInvLimit hcrit.α (toSkorokhodOfContinuous P' Wproc ω)) =
            P'.map (toSkorokhodOfContinuous P' ℳ) := Measure.map_congr h_ae_inv
        have hpm_eq : (⟨P'.map (fun ω ↦ psiInvLimit hcrit.α (toSkorokhodOfContinuous P' Wproc ω)),
            (Measure.isProbabilityMeasure_map_iff hconv_inv.aemeasurable_limit).mpr inferInstance⟩ :
              ProbabilityMeasure (ProbabilityTheory.SkorokhodSpace ℝ)) =
            ⟨P'.map (toSkorokhodOfContinuous P' ℳ),
              (Measure.isProbabilityMeasure_map_iff hℳ_meas.aemeasurable).mpr inferInstance⟩ :=
          Subtype.ext hmap_eq
        exact hpm_eq ▸ hconv_inv.tendsto }
  exact ⟨ℳ, hℳ, hℳ0, fun ℳ' hℳ' hℳ'0 ↦ huniq ℳ' ℳ hℳ' hℳ hℳ'0 hℳ0, hconv⟩

/-- **Theorem 3.1 (`\label{teor:main}`, Main Diffusion Approximation Theorem)**: let
$\{Z_n\}_{n \ge 0}$ be a critical controlled branching process satisfying hypotheses (A1) and (A2)
with $E[Z_0^2] < \infty$. For any almost surely continuous filtered pre-Brownian motion
$(\mathcal{F}, B, P')$, SDE
$\mathrm{d}W(t) = \alpha\,\mathrm{d}t + \sqrt{\sigma^2 m^{-1} W(t)^+}\,\mathrm{d}B_t$
with $W(0) = 0$ admits a pathwise unique nonnegative strong solution $W$ with diffusion generator
$T f(x) = \alpha f'(x) + \frac{1}{2} x \sigma^2 m^{-1} f''(x)$ on $C_c^\infty(\mathbb{R})$, and
the rescaled controlled branching processes $W_{n+1}(t) = (n+1)^{-1} Z_{\lfloor (n+1)t \rfloor}$
converge in distribution to $W$ in `ProbabilityTheory.SkorokhodSpace ℝ`. -/
theorem theorem_3_1 (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {ℱ : Filtration ℝ≥0 mΩ'}
    {B : ℝ≥0 → Ω' → ℝ} {P' : Measure Ω'} [IsProbabilityMeasure P']
    (hB : IsFilteredPreBrownianReal ℱ B P') (hcB : ∀ᵐ ω ∂P', Continuous (fun t ↦ B t ω)) :
    ∃ W : ℝ≥0 → Ω' → ℝ,
      IsFellerBranchingSDE ℱ B P' (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) 0 hcrit.α W ∧
      (∀ᵐ ω ∂P', W 0 ω = 0) ∧
      (∀ᵐ ω ∂P', ∀ t : ℝ≥0, 0 ≤ W t ω) ∧
      (∀ W' : ℝ≥0 → Ω' → ℝ,
        IsFellerBranchingSDE ℱ B P' (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) 0 hcrit.α W' →
        (∀ᵐ ω ∂P', W' 0 ω = 0) →
        ∀ᵐ ω ∂P', ∀ t : ℝ≥0, W' t ω = W t ω) ∧
      (∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        ∀ {s t : ℝ≥0}, s ≤ t → ∀ {A : Set Ω'}, MeasurableSet[ℱ s] A →
          (∫ ω in A, f (W t ω) ∂P') - (∫ ω in A, f (W s ω) ∂P') =
            ∫ r in (s : ℝ)..(t : ℝ),
              ∫ ω in A, hcrit.fellerGenerator f (W r.toNNReal ω) ∂P') ∧
      TendstoInDistribution cbp.rescaledStepProcess atTop
        (toSkorokhodOfContinuous P' W) (fun _ ↦ P) P' := by
  have ha : 0 ≤ cbp.offspringVar * cbp.offspringMean⁻¹ / 2 := div_nonneg
    (mul_nonneg cbp.offspringVar_nonneg (inv_nonneg.mpr hcrit.offspringMean_pos.le)) zero_le_two
  obtain ⟨ℳ, hℳ, hℳ0, _, hℳ_conv⟩ := hcrit.theorem_3_2 hB hcB
  let W : ℝ≥0 → Ω' → ℝ := fun t ω ↦ ℳ t ω + hcrit.α * (t : ℝ)
  have hW_sde : IsFellerBranchingSDE ℱ B P'
      (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) 0 hcrit.α W :=
    (hcrit.isFellerBranchingSDE_martingale_iff ℳ).mp hℳ
  have hW_ito : IsL2ItoProcess ℱ B P' W (fun _ _ ↦ hcrit.α)
      (fun t ω ↦ Real.sqrt (2 * (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) *
        max (W t ω) 0)) := by
    simpa only [zero_mul, zero_add] using (isFellerBranchingSDE_iff _ _ _ _ _ _ _).mp hW_sde
  have hW0 : ∀ᵐ ω ∂P', W 0 ω = 0 := hℳ0.mono fun _ hω ↦ by simp [W, hω]
  have hW_nn : ∀ᵐ ω ∂P', ∀ t : ℝ≥0, 0 ≤ W t ω :=
    hW_sde.ae_nonneg ha hcrit.α_pos.le (hW0.mono fun _ hω ↦ hω.symm.le)
  have hW_uniq : ∀ W' : ℝ≥0 → Ω' → ℝ,
      IsFellerBranchingSDE ℱ B P' (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) 0 hcrit.α W' →
      (∀ᵐ ω ∂P', W' 0 ω = 0) → ∀ᵐ ω ∂P', ∀ t : ℝ≥0, W' t ω = W t ω := fun W' hW' hW'0 ↦
    indistinguishable_of_isFellerBranchingSDE ha hW' hW_sde
      ((hW'0.and hW0).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2.symm)
  have hW_gen : ∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ {s t : ℝ≥0}, s ≤ t → ∀ {A : Set Ω'}, MeasurableSet[ℱ s] A →
        (∫ ω in A, f (W t ω) ∂P') - (∫ ω in A, f (W s ω) ∂P') =
          ∫ r in (s : ℝ)..(t : ℝ),
            ∫ ω in A, hcrit.fellerGenerator f (W r.toNNReal ω) ∂P' := by
    intro f hf hcs s t hst A hA
    obtain ⟨hf2, hM₁, hM₂, huc⟩ := exists_bound_and_uc_of_contDiff_compactSupport hf hcs
    have hgen := hW_sde.setIntegral_diffusionGenerator ha hcrit.α_pos.le
      (hW0.mono fun _ hω ↦ hω.symm.le) hf2 hM₁ hM₂ huc hst hA
    refine hgen.trans (intervalIntegral.integral_congr fun r _ ↦ integral_congr_ae ?_)
    filter_upwards with ω
    simp only [diffusionGenerator_apply, fellerGenerator_apply]
    ring
  have hW_conv_psi := hcrit.tendstoInDistribution_rescaledStepProcess_of_martingaleStepProcess
    hℳ_conv (ae_continuous_toSkorokhodOfContinuous P' ℳ)
  have hW_meas : Measurable (toSkorokhodOfContinuous P' W) :=
    measurable_toSkorokhodOfContinuous fun t ↦
      ((hW_ito.isStronglyPredictable_X.stronglyAdapted t).mono (ℱ.le t)).measurable
  have h_ae_eq : (psiLimit hcrit.α ∘ toSkorokhodOfContinuous P' ℳ) =ᵐ[P']
      toSkorokhodOfContinuous P' W := by
    filter_upwards [toSkorokhodOfContinuous_ae_eq hℳ.ae_continuous_X,
      toSkorokhodOfContinuous_ae_eq hW_ito.ae_continuous_X] with ω h1 h2
    ext t
    rw [Function.comp_apply, psiLimit_apply, h1 t, h2 t]
  have hW_conv : TendstoInDistribution cbp.rescaledStepProcess atTop
      (toSkorokhodOfContinuous P' W) (fun _ ↦ P) P' :=
    { forall_aemeasurable := hW_conv_psi.forall_aemeasurable
      aemeasurable_limit := hW_meas.aemeasurable
      tendsto := by
        have hmap_eq : P'.map (psiLimit hcrit.α ∘ toSkorokhodOfContinuous P' ℳ) =
            P'.map (toSkorokhodOfContinuous P' W) := Measure.map_congr h_ae_eq
        have hpm_eq : (⟨P'.map (psiLimit hcrit.α ∘ toSkorokhodOfContinuous P' ℳ),
            (Measure.isProbabilityMeasure_map_iff hW_conv_psi.aemeasurable_limit).mpr
              inferInstance⟩ :
              ProbabilityMeasure (ProbabilityTheory.SkorokhodSpace ℝ)) =
            ⟨P'.map (toSkorokhodOfContinuous P' W),
              (Measure.isProbabilityMeasure_map_iff hW_meas.aemeasurable).mpr inferInstance⟩ :=
          Subtype.ext hmap_eq
        exact hpm_eq ▸ hW_conv_psi.tendsto }
  exact ⟨W, hW_sde, hW0, hW_nn, hW_uniq, hW_gen, hW_conv⟩

private noncomputable def bmProjMeasure : Measure (ℝ≥0 → ℝ) :=
  MeasureTheory.projectiveLimit BrownianReal.projectiveFamily
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily

private lemma isPreBrownianReal_eval_bmProjMeasure :
    IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) ↦ ω t) bmProjMeasure where
  hasLaw I := ⟨(Finset.measurable_restrict I).aemeasurable,
    MeasureTheory.isProjectiveLimit_projectiveLimit
      BrownianReal.isProjectiveMeasureFamily_projectiveFamily I⟩

private noncomputable def dyadicPt (m k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / (2 : ℝ≥0) ^ m

private noncomputable def dyadicFloor (m : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  dyadicPt m ⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊

private lemma dyadicFloor_le (m : ℕ) (t : ℝ≥0) : dyadicFloor m t ≤ t := by
  rw [← NNReal.coe_le_coe]
  change (⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ) / (2 : ℝ) ^ m ≤ (t : ℝ)
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

private lemma coe_sub_dyadicFloor_le (m : ℕ) (t : ℝ≥0) :
    (t : ℝ) - (dyadicFloor m t : ℝ) ≤ (1 / 2 : ℝ) ^ m := by
  change (t : ℝ) - (⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊ : ℝ) / (2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m
  rw [one_div_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
  have hlt := Nat.lt_floor_add_one ((t : ℝ) * (2 : ℝ) ^ m)
  linarith

private lemma dyadicFloor_succ_eq_or (m : ℕ) (t : ℝ≥0) :
    dyadicFloor (m + 1) t = dyadicFloor m t ∨
      (dyadicFloor m t = dyadicPt (m + 1) (2 * ⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊) ∧
        dyadicFloor (m + 1) t = dyadicPt (m + 1) (2 * ⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊ + 1)) := by
  set k : ℕ := ⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊
  have hk_lo : (k : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ m := Nat.floor_le (by positivity)
  have hk_hi : (t : ℝ) * (2 : ℝ) ^ m < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : (2 * k : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ (m + 1) := by
    rw [pow_succ]; linarith
  have h2 : (t : ℝ) * (2 : ℝ) ^ (m + 1) < (2 * k + 2 : ℝ) := by
    rw [pow_succ]; linarith
  have hfl_ge : 2 * k ≤ ⌊(t : ℝ) * (2 : ℝ) ^ (m + 1)⌋₊ :=
    Nat.le_floor (by exact_mod_cast h1)
  have hfl_lt : ⌊(t : ℝ) * (2 : ℝ) ^ (m + 1)⌋₊ < 2 * k + 2 :=
    (Nat.floor_lt (by positivity)).mpr (by exact_mod_cast h2)
  have hpt_eq : dyadicFloor m t = dyadicPt (m + 1) (2 * k) := by
    apply NNReal.coe_injective
    change (k : ℝ) / (2 : ℝ) ^ m = ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)
    push_cast; rw [pow_succ]; field_simp
  have hcases : ⌊(t : ℝ) * (2 : ℝ) ^ (m + 1)⌋₊ = 2 * k ∨
      ⌊(t : ℝ) * (2 : ℝ) ^ (m + 1)⌋₊ = 2 * k + 1 := by omega
  rcases hcases with heq | heq
  · left; rw [dyadicFloor, heq, hpt_eq]
  · right; exact ⟨hpt_eq, by rw [dyadicFloor, heq]⟩

private def dyadicBadAt (N m : ℕ) : Set (ℝ≥0 → ℝ) :=
  ⋃ k ∈ Finset.range (N * 2 ^ m),
    {ω : ℝ≥0 → ℝ | (9 / 10 : ℝ) ^ m < |ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)|}

private lemma measurableSet_dyadicBadAt (N m : ℕ) : MeasurableSet (dyadicBadAt N m) :=
  Finset.measurableSet_biUnion _ fun k _ ↦
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp
        ((measurable_pi_apply (dyadicPt m (k + 1))).sub (measurable_pi_apply (dyadicPt m k))))

private def dyadicGoodSet : Set (ℝ≥0 → ℝ) :=
  ⋂ N : ℕ, ⋃ M : ℕ, ⋂ m ∈ Set.Ici M, (dyadicBadAt N m)ᶜ

private lemma measurableSet_dyadicGoodSet : MeasurableSet dyadicGoodSet :=
  MeasurableSet.iInter fun N ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.biInter (Set.to_countable _) fun m _ ↦
      (measurableSet_dyadicBadAt N m).compl

private lemma ae_mem_dyadicGoodSet : ∀ᵐ ω ∂bmProjMeasure, ω ∈ dyadicGoodSet := by
  have hB₀ := isPreBrownianReal_eval_bmProjMeasure
  have : IsProbabilityMeasure bmProjMeasure :=
    MeasureTheory.isProbabilityMeasure_projectiveLimit _
  rw [dyadicGoodSet, ae_iff]
  have hcompl : {a : ℝ≥0 → ℝ | a ∉ ⋂ N : ℕ, ⋃ M : ℕ, ⋂ m ∈ Set.Ici M, (dyadicBadAt N m)ᶜ} =
      ⋃ N : ℕ, ⋂ M : ℕ, ⋃ m ∈ Set.Ici M, dyadicBadAt N m := by
    change (⋂ N : ℕ, ⋃ M : ℕ, ⋂ m ∈ Set.Ici M, (dyadicBadAt N m)ᶜ)ᶜ = _
    simp [Set.compl_iInter, Set.compl_iUnion]
  rw [hcompl]
  refine measure_iUnion_null fun N ↦ ?_
  have hsum : (∑' m : ℕ, bmProjMeasure (dyadicBadAt N m)) ≠ ⊤ := by
    have hle : ∀ m : ℕ, bmProjMeasure (dyadicBadAt N m) ≤
        ENNReal.ofReal (3 * (N : ℝ)) * ((5000 / 6561 : ℝ≥0∞) ^ m) := fun m ↦ by
      have hsub : bmProjMeasure (dyadicBadAt N m) ≤
          ∑ k ∈ Finset.range (N * 2 ^ m),
            bmProjMeasure {ω | (9 / 10 : ℝ) ^ m <
              |ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)|} :=
        measure_biUnion_finset_le _ _
      have hterm : ∀ k ∈ Finset.range (N * 2 ^ m),
          bmProjMeasure {ω | (9 / 10 : ℝ) ^ m <
            |ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)|} ≤
            ENNReal.ofReal (3 * ((1 / 4 : ℝ) ^ m) / ((9 / 10 : ℝ) ^ m) ^ 4) := fun k _ ↦ by
        set r : ℝ := (9 / 10 : ℝ) ^ m
        have hr_pos : 0 < r := by positivity
        have hst : dyadicPt m k ≤ dyadicPt m (k + 1) := by
          rw [← NNReal.coe_le_coe]
          change (k : ℝ) / (2 : ℝ) ^ m ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
          gcongr; exact_mod_cast Nat.le_succ k
        have hdiff_coe : (dyadicPt m (k + 1) : ℝ) - (dyadicPt m k : ℝ) = (1 / 2 : ℝ) ^ m := by
          change ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - (k : ℝ) / (2 : ℝ) ^ m = (1 / 2 : ℝ) ^ m
          push_cast; rw [one_div, inv_pow]; ring
        have h4 := hB₀.integral_pow_four_sub_of_le hst
        rw [hdiff_coe] at h4
        have h4_eq : ∫ ω, (ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)) ^ 4 ∂bmProjMeasure =
            3 * (1 / 4 : ℝ) ^ m := by
          rw [h4]; congr 1
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have hinc : {ω : ℝ≥0 → ℝ | r < |ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)|} ⊆
            {ω : ℝ≥0 → ℝ | r ^ 4 ≤ (ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)) ^ 4} := by
          intro ω hω
          change r ^ 4 ≤ (ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)) ^ 4
          have h1 := pow_le_pow_left₀ hr_pos.le (le_of_lt hω) 4
          simpa only [sq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul] using h1
        have hmarkov := mul_meas_ge_le_integral_of_nonneg
          (μ := bmProjMeasure) (f := fun ω ↦ (ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)) ^ 4)
          (Eventually.of_forall fun ω ↦ by positivity)
          (hB₀.integrable_pow_sub (dyadicPt m k) (dyadicPt m (k + 1)) 4) (r ^ 4)
        rw [h4_eq] at hmarkov
        have hreal : bmProjMeasure.real {ω | r ^ 4 ≤
            (ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)) ^ 4} ≤
            3 * (1 / 4 : ℝ) ^ m / r ^ 4 :=
          (le_div_iff₀' (by positivity)).mpr hmarkov
        calc bmProjMeasure {ω | r < |ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)|}
            ≤ bmProjMeasure {ω | r ^ 4 ≤ (ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)) ^ 4} :=
              measure_mono hinc
          _ = ENNReal.ofReal (bmProjMeasure.real
                {ω | r ^ 4 ≤ (ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)) ^ 4}) :=
              (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
          _ ≤ ENNReal.ofReal (3 * (1 / 4 : ℝ) ^ m / r ^ 4) := ENNReal.ofReal_le_ofReal hreal
      refine hsub.trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      have halg : (N : ℝ) * (2 : ℝ) ^ m * (3 * (1 / 4 : ℝ) ^ m / ((9 / 10 : ℝ) ^ m) ^ 4) =
          3 * (N : ℝ) * (5000 / 6561 : ℝ) ^ m := by
        have h1 : (2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = (1 / 2 : ℝ) ^ m := by
          rw [← mul_pow]; norm_num
        have h2 : ((9 / 10 : ℝ) ^ m) ^ 4 = (6561 / 10000 : ℝ) ^ m := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h2, show (N : ℝ) * (2 : ℝ) ^ m * (3 * (1 / 4 : ℝ) ^ m / (6561 / 10000 : ℝ) ^ m) =
          3 * (N : ℝ) * ((2 : ℝ) ^ m * (1 / 4 : ℝ) ^ m / (6561 / 10000 : ℝ) ^ m) by ring,
          h1, ← div_pow]
        norm_num
      have hcast : ((N : ℝ≥0∞) * 2 ^ m) = ENNReal.ofReal ((N : ℝ) * (2 : ℝ) ^ m) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      rw [hcast, ← ENNReal.ofReal_mul (by positivity), halg,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    refine ne_of_lt ((tsum_le_tsum hle).trans_lt ?_)
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [ENNReal.tsum_geometric]
    have hlt1 : (5000 / 6561 : ℝ≥0∞) < 1 :=
      ENNReal.div_lt_of_lt_mul (by norm_num)
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hlt1)
  have hbc := MeasureTheory.measure_limsup_atTop_eq_zero hsum
  have heq : (⋂ M : ℕ, ⋃ m ∈ Set.Ici M, dyadicBadAt N m) =
      Filter.limsup (fun m ↦ dyadicBadAt N m) atTop := by
    ext ω
    simp [Filter.limsup_eq_iInf_iSup_of_nat]
  rwa [heq]

private lemma exists_filteredContinuousBrownian :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (ℱ : Filtration ℝ≥0 mΩ') (B : ℝ≥0 → Ω' → ℝ),
      IsFilteredPreBrownianReal ℱ B P' ∧ (∀ᵐ ω ∂P', Continuous (fun t ↦ B t ω)) := by
  classical
  have hB₀ := isPreBrownianReal_eval_bmProjMeasure
  have : IsProbabilityMeasure bmProjMeasure :=
    MeasureTheory.isProbabilityMeasure_projectiveLimit _
  let B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := fun t ω ↦
    if ω ∈ dyadicGoodSet then
      EReal.toReal (Filter.limsup (fun m : ℕ ↦ (ω (dyadicFloor m t) : EReal)) atTop)
    else 0
  have hB_meas : ∀ t : ℝ≥0, Measurable (B t) := fun t ↦
    Measurable.ite (p := fun ω : ℝ≥0 → ℝ ↦ ω ∈ dyadicGoodSet) measurableSet_dyadicGoodSet
      (measurable_ereal_toReal.comp
        (Measurable.limsup fun m ↦ measurable_coe_real_ereal.comp (measurable_pi_apply _)))
      measurable_const
  have hB_good : ∀ ω ∈ dyadicGoodSet, ∀ N : ℕ, ∃ M : ℕ, ∀ m ≥ M,
      (∀ k < N * 2 ^ m, |ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)| ≤ (9 / 10 : ℝ) ^ m) ∧
      (∀ t : ℝ≥0, (t : ℝ) < (N : ℝ) →
        Tendsto (fun n ↦ ω (dyadicFloor n t)) atTop (𝓝 (B t ω)) ∧
        |B t ω - ω (dyadicFloor m t)| ≤ 10 * (9 / 10 : ℝ) ^ (m + 1)) := by
    intro ω hω N
    have hωN : ω ∈ ⋃ M : ℕ, ⋂ m ∈ Set.Ici M, (dyadicBadAt N m)ᶜ := Set.mem_iInter.mp hω N
    obtain ⟨M, hM⟩ := Set.mem_iUnion.mp hωN
    have hstep : ∀ m ≥ M, ∀ k < N * 2 ^ m,
        |ω (dyadicPt m (k + 1)) - ω (dyadicPt m k)| ≤ (9 / 10 : ℝ) ^ m := by
      intro m hm k hk
      have hnot : ω ∉ dyadicBadAt N m := Set.mem_iInter₂.mp hM m hm
      rw [dyadicBadAt, Set.mem_iUnion₂] at hnot
      push Not at hnot
      exact not_lt.mp (hnot k (Finset.mem_range.mpr hk))
    refine ⟨M, fun m hm ↦ ⟨hstep m hm, fun t htN ↦ ?_⟩⟩
    have hfl_step : ∀ j ≥ M,
        |ω (dyadicFloor (j + 1) t) - ω (dyadicFloor j t)| ≤ (9 / 10 : ℝ) ^ (j + 1) := by
      intro j hj
      rcases dyadicFloor_succ_eq_or j t with heq | ⟨h1, h2⟩
      · rw [heq, sub_self, abs_zero]; positivity
      · rw [h1, h2]
        have hk : 2 * ⌊(t : ℝ) * (2 : ℝ) ^ j⌋₊ < N * 2 ^ (j + 1) := by
          have hfl_lt : ⌊(t : ℝ) * (2 : ℝ) ^ j⌋₊ < N * 2 ^ j :=
            (Nat.floor_lt (by positivity)).mpr (by
              push_cast
              exact mul_lt_mul_of_pos_right htN (by positivity))
          calc 2 * ⌊(t : ℝ) * (2 : ℝ) ^ j⌋₊ < 2 * (N * 2 ^ j) := by omega
            _ = N * 2 ^ (j + 1) := by rw [pow_succ]; ring
        exact hstep (j + 1) (hj.trans (Nat.le_succ j)) _ hk
    have hdiff_le : ∀ j ≥ M, ∀ n ≥ j,
        |ω (dyadicFloor n t) - ω (dyadicFloor j t)| ≤ 10 * (9 / 10 : ℝ) ^ (j + 1) := by
      intro j hj n hjn
      have htele : ∀ d : ℕ, |ω (dyadicFloor (j + d) t) - ω (dyadicFloor j t)| ≤
          ∑ i ∈ Finset.range d, (9 / 10 : ℝ) ^ (j + i + 1) := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          rw [Finset.sum_range_succ]
          have hsplit : ω (dyadicFloor (j + (d + 1)) t) - ω (dyadicFloor j t) =
              (ω (dyadicFloor (j + d) t) - ω (dyadicFloor j t)) +
                (ω (dyadicFloor (j + d + 1) t) - ω (dyadicFloor (j + d) t)) := by
            rw [← add_assoc]; ring
          rw [hsplit]
          exact (abs_add_le _ _).trans
            (add_le_add ih (hfl_step (j + d) (hj.trans (Nat.le_add_right _ _))))
      have hgeom : ∀ d : ℕ, ∑ i ∈ Finset.range d, (9 / 10 : ℝ) ^ (j + i + 1) ≤
          10 * (9 / 10 : ℝ) ^ (j + 1) := fun d ↦ by
        have hfac : ∑ i ∈ Finset.range d, (9 / 10 : ℝ) ^ (j + i + 1) =
            (9 / 10 : ℝ) ^ (j + 1) * ∑ i ∈ Finset.range d, (9 / 10 : ℝ) ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← pow_add]; congr 1; omega
        rw [hfac, geom_sum_eq (by norm_num : (9 / 10 : ℝ) ≠ 1)]
        have hdiv : ((9 / 10 : ℝ) ^ d - 1) / (9 / 10 - 1) = 10 * (1 - (9 / 10 : ℝ) ^ d) := by ring
        rw [hdiv]
        have hpos : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ d := by positivity
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) (j + 1)]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn
      exact (htele d).trans (hgeom d)
    have hcauchy : CauchySeq (fun n ↦ ω (dyadicFloor n t)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have h0 : Tendsto (fun j : ℕ ↦ 10 * (9 / 10 : ℝ) ^ (j + 1)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ))
          (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)).const_mul 10
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h0) (ε / 2) (half_pos hε)
      refine ⟨max M K, fun p hp q hq ↦ ?_⟩
      have hp1 := hdiff_le (max M K) (le_max_left _ _) p hp
      have hq1 := hdiff_le (max M K) (le_max_left _ _) q hq
      have hK' : 10 * (9 / 10 : ℝ) ^ (max M K + 1) < ε / 2 := by
        have := hK (max M K) (le_max_right _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this
      rw [Real.dist_eq]
      have hsp : ω (dyadicFloor p t) - ω (dyadicFloor q t) =
          (ω (dyadicFloor p t) - ω (dyadicFloor (max M K) t)) -
            (ω (dyadicFloor q t) - ω (dyadicFloor (max M K) t)) := by ring
      rw [hsp]
      linarith [abs_sub (ω (dyadicFloor p t) - ω (dyadicFloor (max M K) t))
        (ω (dyadicFloor q t) - ω (dyadicFloor (max M K) t))]
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hB_eq_L : B t ω = L := by
      simp only [B, ite_eq_left hω]
      have hL_ereal : Tendsto (fun n ↦ (ω (dyadicFloor n t) : EReal)) atTop (𝓝 (L : EReal)) :=
        (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hL
      rw [hL_ereal.limsup_eq, EReal.toReal_coe]
    rw [hB_eq_L]
    refine ⟨hL, ?_⟩
    have hlim_abs : Tendsto (fun n ↦ |ω (dyadicFloor n t) - ω (dyadicFloor m t)|) atTop
        (𝓝 |L - ω (dyadicFloor m t)|) :=
      (hL.sub tendsto_const_nhds).abs
    exact le_of_tendsto hlim_abs (eventually_atTop.mpr ⟨m, fun n hn ↦ hdiff_le m hm n hn⟩)
  have hB_cont : ∀ ω, Continuous (fun t ↦ B t ω) := fun ω ↦ by
    by_cases hω : ω ∈ dyadicGoodSet
    · rw [Metric.continuous_iff]
      intro t₀ ε hε
      let N : ℕ := ⌊(t₀ : ℝ)⌋₊ + 2
      have ht₀_lt : (t₀ : ℝ) + 1 < (N : ℝ) := by
        dsimp only [N]; push_cast; linarith [Nat.lt_floor_add_one (t₀ : ℝ)]
      obtain ⟨M, hM⟩ := hB_good ω hω N
      have h0 : Tendsto (fun m : ℕ ↦ 21 * (9 / 10 : ℝ) ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (9 / 10 : ℝ))
          (by norm_num) (by norm_num)).const_mul 21
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp h0) ε hε
      let m : ℕ := max M K
      have hm_M : M ≤ m := le_max_left _ _
      have hm_eps : 21 * (9 / 10 : ℝ) ^ m < ε := by
        have := hK m (le_max_right _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this
      obtain ⟨hstep_m, htail_m⟩ := hM m hm_M
      refine ⟨min (1 / (2 : ℝ) ^ m) 1, lt_min (by positivity) zero_lt_one, fun t ht ↦ ?_⟩
      have hdist_1 : |(t : ℝ) - (t₀ : ℝ)| < 1 := by
        rw [NNReal.dist_eq] at ht; exact ht.trans_le (min_le_right _ _)
      have hdist_2 : |(t : ℝ) - (t₀ : ℝ)| < 1 / (2 : ℝ) ^ m := by
        rw [NNReal.dist_eq] at ht; exact ht.trans_le (min_le_left _ _)
      have ht_ltN : (t : ℝ) < (N : ℝ) := by linarith [(abs_lt.mp hdist_1).2]
      have ht₀_ltN : (t₀ : ℝ) < (N : ℝ) := by linarith
      have htail_t := (htail_m t ht_ltN).2
      have htail_t₀ := (htail_m t₀ ht₀_ltN).2
      have hmid : |ω (dyadicFloor m t) - ω (dyadicFloor m t₀)| ≤ (9 / 10 : ℝ) ^ m := by
        set k₁ : ℕ := ⌊(t : ℝ) * (2 : ℝ) ^ m⌋₊
        set k₂ : ℕ := ⌊(t₀ : ℝ) * (2 : ℝ) ^ m⌋₊
        have hscaled : |(t : ℝ) * (2 : ℝ) ^ m - (t₀ : ℝ) * (2 : ℝ) ^ m| < 1 := by
          rw [← sub_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
          exact (mul_lt_mul_of_pos_right hdist_2 (by positivity)).trans_eq
            (one_div_mul_cancel (by positivity))
        have hk1_lt : k₁ < N * 2 ^ m := (Nat.floor_lt (by positivity)).mpr
          (by push_cast; exact mul_lt_mul_of_pos_right ht_ltN (by positivity))
        have hk2_lt : k₂ < N * 2 ^ m := (Nat.floor_lt (by positivity)).mpr
          (by push_cast; exact mul_lt_mul_of_pos_right ht₀_ltN (by positivity))
        have hk_close : k₁ = k₂ ∨ k₁ = k₂ + 1 ∨ k₂ = k₁ + 1 := by
          have h1lo : (k₁ : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ m := Nat.floor_le (by positivity)
          have h1hi : (t : ℝ) * (2 : ℝ) ^ m < (k₁ : ℝ) + 1 := Nat.lt_floor_add_one _
          have h2lo : (k₂ : ℝ) ≤ (t₀ : ℝ) * (2 : ℝ) ^ m := Nat.floor_le (by positivity)
          have h2hi : (t₀ : ℝ) * (2 : ℝ) ^ m < (k₂ : ℝ) + 1 := Nat.lt_floor_add_one _
          have hdiff_lt2 : (k₁ : ℝ) < (k₂ : ℝ) + 2 ∧ (k₂ : ℝ) < (k₁ : ℝ) + 2 :=
            ⟨by linarith [(abs_lt.mp hscaled).2], by linarith [(abs_lt.mp hscaled).1]⟩
          have h1' : k₁ < k₂ + 2 := by exact_mod_cast hdiff_lt2.1
          have h2' : k₂ < k₁ + 2 := by exact_mod_cast hdiff_lt2.2
          omega
        change |ω (dyadicPt m k₁) - ω (dyadicPt m k₂)| ≤ (9 / 10 : ℝ) ^ m
        rcases hk_close with h | h | h
        · rw [h, sub_self, abs_zero]; positivity
        · rw [h]; exact hstep_m k₂ hk2_lt
        · rw [h, abs_sub_comm]; exact hstep_m k₁ hk1_lt
      have hpow_le : (9 / 10 : ℝ) ^ (m + 1) ≤ (9 / 10 : ℝ) ^ m := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10) m]
      rw [Real.dist_eq]
      have hsp : B t ω - B t₀ ω =
          (B t ω - ω (dyadicFloor m t)) + (ω (dyadicFloor m t) - ω (dyadicFloor m t₀)) -
            (B t₀ ω - ω (dyadicFloor m t₀)) := by ring
      rw [hsp]
      have htri : |(B t ω - ω (dyadicFloor m t)) + (ω (dyadicFloor m t) - ω (dyadicFloor m t₀)) -
          (B t₀ ω - ω (dyadicFloor m t₀))| ≤
          |B t ω - ω (dyadicFloor m t)| + |ω (dyadicFloor m t) - ω (dyadicFloor m t₀)| +
            |B t₀ ω - ω (dyadicFloor m t₀)| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    · have hzero : (fun t ↦ B t ω) = fun _ ↦ 0 := funext fun t ↦ by simp only [B, ite_eq_right hω]
      rw [hzero]; exact continuous_const
  have hB_ae : ∀ t : ℝ≥0, (fun ω : ℝ≥0 → ℝ ↦ ω t) =ᵐ[bmProjMeasure] B t := fun t ↦ by
    have hfm : ∀ m : ℕ, Measurable (fun ω : ℝ≥0 → ℝ ↦
        ENNReal.ofReal ((ω t - ω (dyadicFloor m t)) ^ 2)) := fun m ↦
      ENNReal.measurable_ofReal.comp
        (((measurable_pi_apply t).sub (measurable_pi_apply (dyadicFloor m t))).pow_const 2)
    have hsum_fin : ∫⁻ ω, ∑' m : ℕ,
        ENNReal.ofReal ((ω t - ω (dyadicFloor m t)) ^ 2) ∂bmProjMeasure < ⊤ := by
      rw [lintegral_tsum fun m ↦ (hfm m).aemeasurable]
      have hterm : ∀ m : ℕ, ∫⁻ ω, ENNReal.ofReal ((ω t - ω (dyadicFloor m t)) ^ 2)
          ∂bmProjMeasure ≤ (1 / 2 : ℝ≥0∞) ^ m := fun m ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (hB₀.integrable_pow_sub (dyadicFloor m t) t 2)
          (Eventually.of_forall fun _ ↦ sq_nonneg _),
          hB₀.integral_sq_sub_of_le (dyadicFloor_le m t)]
        exact (ENNReal.ofReal_le_ofReal (coe_sub_dyadicFloor_le m t)).trans_eq (by
          rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos zero_lt_two,
            ENNReal.ofReal_one, ENNReal.ofReal_ofNat])
      refine (tsum_le_tsum hterm).trans_lt ?_
      rw [ENNReal.tsum_geometric]
      exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (by norm_num))
    have htsum_meas : Measurable (fun ω : ℝ≥0 → ℝ ↦
        ∑' m : ℕ, ENNReal.ofReal ((ω t - ω (dyadicFloor m t)) ^ 2)) := by
      have heq : (fun ω : ℝ≥0 → ℝ ↦ ∑' m : ℕ, ENNReal.ofReal ((ω t - ω (dyadicFloor m t)) ^ 2)) =
          fun ω ↦ ⨆ n : ℕ, ∑ m ∈ Finset.range n,
            ENNReal.ofReal ((ω t - ω (dyadicFloor m t)) ^ 2) :=
        funext fun ω ↦ ENNReal.tsum_eq_iSup_nat
      rw [heq]
      exact Measurable.iSup fun n ↦ Finset.measurable_sum _ fun m _ ↦ hfm m
    have hae_fin : ∀ᵐ ω ∂bmProjMeasure,
        (∑' m : ℕ, ENNReal.ofReal ((ω t - ω (dyadicFloor m t)) ^ 2)) ≠ ⊤ :=
      (ae_lt_top htsum_meas hsum_fin.ne).mono fun _ h ↦ h.ne
    obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
    filter_upwards [ae_mem_dyadicGoodSet, hae_fin] with ω hω_good hω_fin
    obtain ⟨M, hM⟩ := hB_good ω hω_good N
    have hlimB := ((hM M le_rfl).2 t hN).1
    have hsummable : Summable (fun m : ℕ ↦ (ω t - ω (dyadicFloor m t)) ^ 2) := by
      refine ENNReal.summable_toReal hω_fin |>.congr fun m ↦ ?_
      exact ENNReal.toReal_ofReal (sq_nonneg _)
    have hsq0 : Tendsto (fun m : ℕ ↦ (ω t - ω (dyadicFloor m t)) ^ 2) atTop (𝓝 0) :=
      hsummable.tendsto_atTop_zero
    have hlimω : Tendsto (fun m : ℕ ↦ ω (dyadicFloor m t)) atTop (𝓝 (ω t)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hsq0) (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨K, fun m hm ↦ ?_⟩
      have hlt := hK m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
      rw [Real.dist_eq, abs_sub_comm]
      nlinarith [sq_abs (ω t - ω (dyadicFloor m t)), abs_nonneg (ω t - ω (dyadicFloor m t))]
    exact tendsto_nhds_unique hlimω hlimB
  have hB_pre : IsPreBrownianReal B bmProjMeasure := hB₀.congr hB_ae
  let ℱ := Filtration.natural B fun t ↦ (hB_meas t).stronglyMeasurable
  exact ⟨ℝ≥0 → ℝ, inferInstance, bmProjMeasure, inferInstance, ℱ, B,
    hB_pre.isFilteredPreBrownianReal_natural fun t ↦ (hB_meas t).stronglyMeasurable,
    Eventually.of_forall hB_cont⟩

/-- **Unconditional existential Theorem 3.2**:
without requiring the caller to supply a Brownian motion, there exists a filtered probability space
supporting a standard continuous Brownian motion $B$ and a pathwise unique strong solution
$\mathcal{M}$ of SDE with $\mathcal{M}(0) = 0$ such that
$\mathcal{M}_{n+1} \xrightarrow{\mathcal{D}} \mathcal{M}$ in `SkorokhodSpace ℝ`. -/
theorem theorem_3_2_exists (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (ℱ : Filtration ℝ≥0 mΩ') (B ℳ : ℝ≥0 → Ω' → ℝ),
      IsFilteredPreBrownianReal ℱ B P' ∧
      (∀ᵐ ω ∂P', Continuous (fun t ↦ B t ω)) ∧
      IsL2ItoProcess ℱ B P' ℳ 0
        (fun t ω ↦ Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ *
          max (ℳ t ω + hcrit.α * (t : ℝ)) 0)) ∧
      (∀ᵐ ω ∂P', ℳ 0 ω = 0) ∧
      (∀ ℳ' : ℝ≥0 → Ω' → ℝ,
        IsL2ItoProcess ℱ B P' ℳ' 0
          (fun t ω ↦ Real.sqrt (cbp.offspringVar * cbp.offspringMean⁻¹ *
            max (ℳ' t ω + hcrit.α * (t : ℝ)) 0)) →
        (∀ᵐ ω ∂P', ℳ' 0 ω = 0) →
        ∀ᵐ ω ∂P', ∀ t : ℝ≥0, ℳ' t ω = ℳ t ω) ∧
      TendstoInDistribution hcrit.martingaleStepProcess atTop
        (toSkorokhodOfContinuous P' ℳ) (fun _ ↦ P) P' := by
  obtain ⟨Ω', mΩ', P', hP', ℱ, B, hB, hcB⟩ := exists_filteredContinuousBrownian
  obtain ⟨ℳ, hℳ, hℳ0, huniq, hconv⟩ := hcrit.theorem_3_2 hB hcB
  exact ⟨Ω', mΩ', P', hP', ℱ, B, ℳ, hB, hcB, hℳ, hℳ0, huniq, hconv⟩

/-- **Unconditional existential Theorem 3.1**:
without requiring the caller to supply a Brownian motion, there exists a filtered probability space
supporting a standard continuous Brownian motion $B$ and a pathwise unique nonnegative strong
solution $W$ of SDE with $W(0) = 0$ and Feller generator
$T f(x) = \alpha f'(x) + \frac{1}{2} x \sigma^2 m^{-1} f''(x)$ on $C_c^\infty(\mathbb{R})$ such that
$W_{n+1} \xrightarrow{\mathcal{D}} W$ in `ProbabilityTheory.SkorokhodSpace ℝ`. -/
theorem theorem_3_1_exists (hcrit : IsCriticalCBP cbp) [IsProbabilityMeasure P] :
    ∃ (Ω' : Type) (mΩ' : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (ℱ : Filtration ℝ≥0 mΩ') (B W : ℝ≥0 → Ω' → ℝ),
      IsFilteredPreBrownianReal ℱ B P' ∧
      (∀ᵐ ω ∂P', Continuous (fun t ↦ B t ω)) ∧
      IsFellerBranchingSDE ℱ B P' (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) 0 hcrit.α W ∧
      (∀ᵐ ω ∂P', W 0 ω = 0) ∧
      (∀ᵐ ω ∂P', ∀ t : ℝ≥0, 0 ≤ W t ω) ∧
      (∀ W' : ℝ≥0 → Ω' → ℝ,
        IsFellerBranchingSDE ℱ B P' (cbp.offspringVar * cbp.offspringMean⁻¹ / 2) 0 hcrit.α W' →
        (∀ᵐ ω ∂P', W' 0 ω = 0) →
        ∀ᵐ ω ∂P', ∀ t : ℝ≥0, W' t ω = W t ω) ∧
      (∀ {f : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        ∀ {s t : ℝ≥0}, s ≤ t → ∀ {A : Set Ω'}, MeasurableSet[ℱ s] A →
          (∫ ω in A, f (W t ω) ∂P') - (∫ ω in A, f (W s ω) ∂P') =
            ∫ r in (s : ℝ)..(t : ℝ),
              ∫ ω in A, hcrit.fellerGenerator f (W r.toNNReal ω) ∂P') ∧
      TendstoInDistribution cbp.rescaledStepProcess atTop
        (toSkorokhodOfContinuous P' W) (fun _ ↦ P) P' := by
  obtain ⟨Ω', mΩ', P', hP', ℱ, B, hB, hcB⟩ := exists_filteredContinuousBrownian
  obtain ⟨W, hW, hW0, hWnn, huniq, hgen, hconv⟩ := hcrit.theorem_3_1 hB hcB
  exact ⟨Ω', mΩ', P', hP', ℱ, B, W, hB, hcB, hW, hW0, hWnn, huniq, hgen, hconv⟩

end IsCriticalCBP

end Papers.arxiv_2112_09887
