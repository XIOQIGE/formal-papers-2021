module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Belluccini, Martín López-García,
   Grant Lythe, Carmen Molina-París, "A multi-stage model of cell proliferation and death:
   tracking cell divisions with Erlang distributions", arXiv:2112.00371 (v1),
   https://arxiv.org/abs/2112.00371. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2112_00371.Generations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Model Calibration Formulas and Division-Time Moments

Formalizes the mathematical definitions and formulas in Section 4 and
Section 5 of Belluccini, López-García, Lythe, and Molina-París
(`arXiv:2112.00371v1`).

## Main declarations

- `densityDepBirthRate`: density-dependent birth rate $\lambda(P) = \bar{\lambda} e^{-\delta
  P}$, together with positivity and strict decrease in population size $P$.
- `linearGenDeathRate`: generation-linear death rate $\mu_g = \alpha g$,
  vanishing at $g = 0$ and monotone in $g$.
- `mergedGenMean`, `sum_prefix_add_mergedGenMean`, `hasDerivAt_mergedGenMean`: merged
  high-generation tail population $M^{5+}(t) = \sum_{g=g_{\mathrm{start}}}^{G_{\max}} M^g(t)$,
  partition of total population, and telescoping differential equation (Section 4, p. 13).
- `calibrationDistance`, `calibrationDistance_nonneg`, `calibrationDistance_symm`,
  `calibrationDistance_eq_zero_iff`: standardized Euclidean calibration distance
  $d(\mathrm{model}, \mathrm{data} \mid \boldsymbol{\theta})$.
- `erlangDivisionMeanTime`, `erlangDivisionMeanTime_eq_integral_gammaMeasure`,
  `erlangDivisionMeanTime_eq_integral_gammaPDFReal`: mean division times $N_0 / \lambda_0$ and
  $N / \lambda$ as the first moment of the $\mathrm{Gamma}(N, \lambda)$ ($\mathrm{Erlang}$)
  distribution (Sections 2.1, 4, and 5).

## Source correspondence

- Eq.: `densityDepBirthRate`, `densityDepBirthRate_zero`,
  `densityDepBirthRate_pos`, `densityDepBirthRate_strictAnti`.
- Eq.: `linearGenDeathRate`, `linearGenDeathRate_zero`,
  `linearGenDeathRate_nonneg`, `linearGenDeathRate_mono`.
- Section 4 merged $5+$ class (p. 13): `mergedGenMean`, `sum_prefix_add_mergedGenMean`,
  `hasDerivAt_mergedGenMean`.
- Eq.: `calibrationDistance`, `calibrationDistance_nonneg`,
  `calibrationDistance_symm`, `calibrationDistance_eq_zero_iff`.
- Mean division times $N_0 / \lambda_0$ and $N / \lambda$ (pp. 4, 15, 17):
  `erlangDivisionMeanTime`, `erlangDivisionMeanTime_eq_integral_gammaMeasure`,
  `erlangDivisionMeanTime_eq_integral_gammaPDFReal`.
-/

public section

namespace Papers.arxiv_2112_00371

open Finset MeasureTheory ProbabilityTheory

/-! ### Density-dependent birth rate and linear death rates -/

/-- Density-dependent birth rate $\lambda(P) = \bar{\lambda} e^{-\delta P}$ accounting for
resource competition at population size $P$. -/
noncomputable def densityDepBirthRate (lamBar delta P : ℝ) : ℝ :=
  lamBar * Real.exp (-delta * P)

lemma densityDepBirthRate_def (lamBar delta P : ℝ) :
    densityDepBirthRate lamBar delta P = lamBar * Real.exp (-delta * P) := by
  unfold densityDepBirthRate; rfl

/-- At zero population size, $\lambda(0) = \bar{\lambda}$. -/
theorem densityDepBirthRate_zero (lamBar delta : ℝ) :
    densityDepBirthRate lamBar delta 0 = lamBar := by
  simp [densityDepBirthRate_def]

/-- Positivity of $\lambda(P)$ whenever $\bar{\lambda} > 0$. -/
theorem densityDepBirthRate_pos {lamBar : ℝ} (hlam : 0 < lamBar) (delta P : ℝ) :
    0 < densityDepBirthRate lamBar delta P := by
  rw [densityDepBirthRate_def]
  exact mul_pos hlam (Real.exp_pos _)

/-- Strict decrease of $\lambda(P)$ with population size $P$ when $\bar{\lambda} > 0$ and
$\delta > 0$. -/
theorem densityDepBirthRate_strictAnti {lamBar delta : ℝ} (hlam : 0 < lamBar) (hdelta : 0 < delta) :
    StrictAnti (densityDepBirthRate lamBar delta) := by
  intro P₁ P₂ hP
  rw [densityDepBirthRate_def, densityDepBirthRate_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hlam
  nlinarith

/-- Generation-linear per-capita death rate $\mu_g = \alpha \cdot g$ for $g \ge 0$. -/
def linearGenDeathRate (alpha : ℝ) (g : ℕ) : ℝ :=
  alpha * (g : ℝ)

lemma linearGenDeathRate_def (alpha : ℝ) (g : ℕ) :
    linearGenDeathRate alpha g = alpha * (g : ℝ) := by
  unfold linearGenDeathRate; rfl

/-- Generation $0$ cells experience zero death rate: $\mu_0 = 0$. -/
@[simp]
theorem linearGenDeathRate_zero (alpha : ℝ) :
    linearGenDeathRate alpha 0 = 0 := by
  simp [linearGenDeathRate_def]

/-- Non-negativity of $\mu_g = \alpha g$ when $\alpha \ge 0$. -/
theorem linearGenDeathRate_nonneg {alpha : ℝ} (halpha : 0 ≤ alpha) (g : ℕ) :
    0 ≤ linearGenDeathRate alpha g := by
  rw [linearGenDeathRate_def]
  exact mul_nonneg halpha (Nat.cast_nonneg g)

/-- Monotonicity of $\mu_g = \alpha g$ in the generation index $g$ when $\alpha \ge 0$. -/
theorem linearGenDeathRate_mono {alpha : ℝ} (halpha : 0 ≤ alpha) :
    Monotone (linearGenDeathRate alpha) := by
  intro g₁ g₂ hg
  rw [linearGenDeathRate_def, linearGenDeathRate_def]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hg) halpha

/-! ### Merged generation class $5+$ and telescoping ODE (Section 4) -/

/-- Merged generation tail population $\sum_{g = g_{\mathrm{start}}}^{G_{\max}} M^g(t)$,
used in Section 4 with $g_{\mathrm{start}} = 5$ for the $5+$ CFSE fluorescence group. -/
def mergedGenMean (M : ℕ → ℝ → ℝ) (gStart gMax : ℕ) (t : ℝ) : ℝ :=
  ∑ g ∈ Finset.Icc gStart gMax, M g t

lemma mergedGenMean_def (M : ℕ → ℝ → ℝ) (gStart gMax : ℕ) (t : ℝ) :
    mergedGenMean M gStart gMax t = ∑ g ∈ Finset.Icc gStart gMax, M g t := by
  unfold mergedGenMean; rfl

/-- Partition of the total population across generations $0, \dots, G_{\max}$ into the unmerged
generations $0, \dots, g_{\mathrm{start}} - 1$ and the merged tail class
$g_{\mathrm{start}}\text{+}$. -/
theorem sum_prefix_add_mergedGenMean (M : ℕ → ℝ → ℝ) {gStart gMax : ℕ}
    (hle : gStart ≤ gMax + 1) (t : ℝ) :
    (∑ g ∈ Finset.range gStart, M g t) + mergedGenMean M gStart gMax t =
      ∑ g ∈ Finset.range (gMax + 1), M g t := by
  rw [mergedGenMean_def, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
    ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_consecutive _ (Nat.zero_le gStart) hle]

private lemma sum_Icc_telescope (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ g ∈ Finset.Icc a b, (f (g + 1) - f g)) = f (b + 1) - f a := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp [Finset.Icc_self]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk), ih]
    ring

/-- Telescoping differential equation for the merged generation tail class
$M^{g_{\mathrm{start}}+}(t) = \sum_{g = g_{\mathrm{start}}}^{G_{\max}} M^g(t)$ with
$g_{\mathrm{start}} \ge 1$ (`\label{EQofGENS_Erlang}`, Section 4). -/
theorem hasDerivAt_mergedGenMean {N_gen : ℕ → ℕ} (hN : ∀ g, 0 < N_gen g)
    {lam mu : ℕ → ℝ} {M : ℕ → ℝ → ℕ → ℝ}
    (hode : IsGenMultiStageODESol N_gen lam mu M)
    {gStart gMax : ℕ} (hstart : 1 ≤ gStart) (hle : gStart ≤ gMax) (t : ℝ) :
    HasDerivAt (mergedGenMean (genTotalOfStages N_gen M) gStart gMax)
      (lam (gStart - 1) * M (gStart - 1) t (N_gen (gStart - 1) - 1) -
        lam gMax * M gMax t (N_gen gMax - 1) +
        (∑ g ∈ Finset.Icc gStart gMax,
          lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1)) -
        ∑ g ∈ Finset.Icc gStart gMax, mu g * genTotalOfStages N_gen M g t) t := by
  have hgen := hasDerivAt_genTotalOfStages hN hode
  have hsum : HasDerivAt
      (fun s ↦ ∑ g ∈ Finset.Icc gStart gMax, genTotalOfStages N_gen M g s)
      (∑ g ∈ Finset.Icc gStart gMax,
        (2 * lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1) -
          lam g * M g t (N_gen g - 1) -
          mu g * genTotalOfStages N_gen M g t)) t := by
    refine HasDerivAt.fun_sum fun g hg ↦ ?_
    have hg1 : 1 ≤ g := le_trans hstart (Finset.mem_Icc.mp hg).1
    have hg0 : g ≠ 0 := by omega
    simpa [hg0] using hgen g t
  have hfun : mergedGenMean (genTotalOfStages N_gen M) gStart gMax =
      fun s ↦ ∑ g ∈ Finset.Icc gStart gMax, genTotalOfStages N_gen M g s :=
    funext (mergedGenMean_def _ gStart gMax)
  rw [hfun]
  convert hsum using 1
  let f : ℕ → ℝ := fun k ↦
    if k = 0 then 0 else lam (k - 1) * M (k - 1) t (N_gen (k - 1) - 1)
  have hterm : ∀ g ∈ Finset.Icc gStart gMax,
      2 * lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1) -
        lam g * M g t (N_gen g - 1) - mu g * genTotalOfStages N_gen M g t =
      (lam (g - 1) * M (g - 1) t (N_gen (g - 1) - 1) -
        mu g * genTotalOfStages N_gen M g t) -
      (f (g + 1) - f g) := by
    intro g hg
    have hg1 : 1 ≤ g := le_trans hstart (Finset.mem_Icc.mp hg).1
    have hg0 : g ≠ 0 := by omega
    dsimp [f]
    simp [hg0]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sum_Icc_telescope f hle]
  have hs0 : gStart ≠ 0 := by omega
  dsimp [f]
  simp [hs0]
  ring

/-! ### Standardized ABC-SMC calibration distance -/

/-- Weighted Euclidean distance $d(\mathrm{model}, \mathrm{data} \mid \boldsymbol{\theta}) =
\sqrt{\sum_{g=0}^G \sum_{t \in \mathscr{T}}
\left(\frac{x^g_M(t) - x^g_D(t)}{\sigma^g_D(t)}\right)^2}$
used in the ABC-SMC inference algorithm. -/
noncomputable def calibrationDistance (T_pts : Finset ℝ) (G_max : ℕ)
    (xM xD sigmaD : ℕ → ℝ → ℝ) : ℝ :=
  Real.sqrt (∑ g ∈ Finset.range (G_max + 1), ∑ t ∈ T_pts, ((xM g t - xD g t) / sigmaD g t) ^ 2)

lemma calibrationDistance_def (T_pts : Finset ℝ) (G_max : ℕ) (xM xD sigmaD : ℕ → ℝ → ℝ) :
    calibrationDistance T_pts G_max xM xD sigmaD =
      Real.sqrt
        (∑ g ∈ Finset.range (G_max + 1), ∑ t ∈ T_pts, ((xM g t - xD g t) / sigmaD g t) ^ 2) := by
  unfold calibrationDistance; rfl

/-- Non-negativity of the calibration distance. -/
theorem calibrationDistance_nonneg (T_pts : Finset ℝ) (G_max : ℕ) (xM xD sigmaD : ℕ → ℝ → ℝ) :
    0 ≤ calibrationDistance T_pts G_max xM xD sigmaD :=
  Real.sqrt_nonneg _

/-- Symmetry of the calibration distance between model predictions and observations. -/
theorem calibrationDistance_symm (T_pts : Finset ℝ) (G_max : ℕ) (xM xD sigmaD : ℕ → ℝ → ℝ) :
    calibrationDistance T_pts G_max xM xD sigmaD =
      calibrationDistance T_pts G_max xD xM sigmaD := by
  rw [calibrationDistance_def, calibrationDistance_def]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  have hneg : (xM g t - xD g t) / sigmaD g t = -((xD g t - xM g t) / sigmaD g t) := by ring
  rw [hneg, neg_sq]

/-- Zero-distance characterization: when every standard deviation
$\sigma^g_D(t)$ is nonzero, $d(\mathrm{model}, \mathrm{data} \mid \boldsymbol{\theta}) = 0$
if and only if $x^g_M(t) = x^g_D(t)$ for all $0 \le g \le G$ and $t \in \mathscr{T}$. -/
theorem calibrationDistance_eq_zero_iff (T_pts : Finset ℝ) (G_max : ℕ)
    (xM xD sigmaD : ℕ → ℝ → ℝ)
    (hsigma : ∀ g ∈ Finset.range (G_max + 1), ∀ t ∈ T_pts, sigmaD g t ≠ 0) :
    calibrationDistance T_pts G_max xM xD sigmaD = 0 ↔
      ∀ g ∈ Finset.range (G_max + 1), ∀ t ∈ T_pts, xM g t = xD g t := by
  rw [calibrationDistance_def, Real.sqrt_eq_zero]
  · rw [Finset.sum_eq_zero_iff_of_nonneg (fun g _ ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _)]
    constructor
    · intro h g hg t ht
      have ht_sum := Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ sq_nonneg _) |>.mp (h g hg) t ht
      have hdiv := sq_eq_zero_iff.mp ht_sum
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right (hsigma g hg t ht))
    · intro h g hg
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      rw [h g hg t ht, sub_self, zero_div, sq, zero_mul]
  · exact Finset.sum_nonneg fun g _ ↦ Finset.sum_nonneg fun t _ ↦ sq_nonneg _

/-! ### Mean division times $N_0 / \lambda_0$ and $N / \lambda$ (Sections 2.1, 4, and 5) -/

/-- Mean inter-division time $N / \lambda$ for an $\mathrm{Erlang}(\lambda, N)$ division clock
(Sections 2.1, 4, and 5). -/
noncomputable def erlangDivisionMeanTime (N : ℕ) (lam : ℝ) : ℝ :=
  (N : ℝ) / lam

lemma erlangDivisionMeanTime_def (N : ℕ) (lam : ℝ) :
    erlangDivisionMeanTime N lam = (N : ℝ) / lam := by
  unfold erlangDivisionMeanTime; rfl

/-- The mean inter-division time $N / \lambda$ equals the first moment of the canonical
$\mathrm{Gamma}(N, \lambda)$ measure (Sections 2.1, 4, and 5). -/
theorem erlangDivisionMeanTime_eq_integral_gammaMeasure {N : ℕ} (hN : 0 < N)
    {lam : ℝ} (hlam : 0 < lam) :
    (∫ x : ℝ, x ∂gammaMeasure (N : ℝ) lam) = erlangDivisionMeanTime N lam := by
  rw [TauCeti.Probability.integral_id_gammaMeasure (Nat.cast_pos.mpr hN) hlam,
    erlangDivisionMeanTime_def]

/-- Density form of the mean division time identity:
$\int_{\mathbb{R}} x \, f_{\mathrm{Gamma}(N, \lambda)}(x)\,dx = N / \lambda$. -/
theorem erlangDivisionMeanTime_eq_integral_gammaPDFReal {N : ℕ} (hN : 0 < N)
    {lam : ℝ} (hlam : 0 < lam) :
    (∫ x : ℝ, gammaPDFReal (N : ℝ) lam x * x) = erlangDivisionMeanTime N lam := by
  have hmeas := TauCeti.Probability.integral_gammaMeasure_eq
    (Nat.cast_pos.mpr hN) hlam (fun x : ℝ ↦ x)
  simpa [smul_eq_mul] using
    hmeas.symm.trans (erlangDivisionMeanTime_eq_integral_gammaMeasure hN hlam)

end Papers.arxiv_2112_00371
