module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamol Pender, Sergio Palomo, "Overlap Times
   in the Infinite Server Queue", arXiv:2104.14437v1, https://arxiv.org/abs/2104.14437v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2104_14437.Defs
public import TauCeti.Probability.Cdf
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.Sum
public import TauCeti.Probability.Distributions.Sums

import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pairwise Overlap Time Distributions in Infinite-Server Queues

Formalization of Section 2.3 (Lemma 2.2, Theorem 2.3, Theorem 2.4, and Corollary 2.5) of
Sergio Palomo and Jamol Pender, *Overlap Times in the Infinite Server Queue* (`arXiv:2104.14437`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_14437.expSubErlangDensity`,
  `map_sub_expMeasure_gammaMeasure_eq_withDensity`, `hasLaw_sub_expMeasure_gammaMeasure`,
  `measureReal_sub_Ioi_of_hasLaw`, `not_source_expSubErlangDensity_eq`: probability density of
  $X - Y$ for independent $X \sim \mathrm{Exp}(\mu)$ and $Y \sim \mathrm{Erlang}(k, \lambda)$,
  its positive-tail probability, and a counterexample refuting the source's $z \le 0$ formula.
* `Papers.arxiv_2104_14437.arrivalTime`, `measureReal_overlapTime_gt_mmInf`,
  `measureReal_overlapTime_eq_zero_mmInf`: exact pairwise overlap distribution
  $\mathbb{P}(O_{n,n+k} > t) = (\lambda / (\lambda + \mu))^k e^{-2\mu t}$ and atom at zero in the
  $M/M/\infty$ queue (Theorem 2.3).
* `Papers.arxiv_2104_14437.convPow`, `measureReal_overlapTime_gt_giDInf`,
  `measureReal_overlapTime_gt_giDInf_eq_cdf`, `measureReal_overlapTime_gt_gammaDInf`,
  `measureReal_overlapTime_gt_gammaDInf_eq_regularizedGamma`: exact pairwise overlap distributions
  in the $GI/D/\infty$ queue (Theorem 2.4) and the $\Gamma(\alpha, \lambda)/D/\infty$ queue
  (Corollary 2.5).

## Source correspondence (`main.tex`, `arXiv:2104.14437`)

* Section 2.3, Lemma 2.2 (`\label{diff_Z}`, Eq. (14)): `expSubErlangDensity`,
  `map_sub_expMeasure_gammaMeasure_eq_withDensity`, `hasLaw_sub_expMeasure_gammaMeasure`,
  `measureReal_sub_Ioi_of_hasLaw`, `not_source_expSubErlangDensity_eq`.
* Section 2.3, Theorem 2.3 (`\label{ssdist}`): `arrivalTime`,
  `measureReal_overlapTime_gt_mmInf`, `measureReal_overlapTime_eq_zero_mmInf`.
* Section 2.3, Theorem 2.4 (`\label{general_overlap}`): `convPow`,
  `measureReal_overlapTime_gt_giDInf`, `measureReal_overlapTime_gt_giDInf_eq_cdf`.
* Section 2.3, Corollary 2.5: `measureReal_overlapTime_gt_gammaDInf`,
  `measureReal_overlapTime_gt_gammaDInf_eq_regularizedGamma`.

## Formalization Notes

* Section 2.3, Lemma 2.2 (Eq. (14)): for $z \le 0$ and $k \ge 1$, the source
  prints $1 - \frac{\mu\lambda^k}{(\lambda+\mu)^k} e^{-\lambda z}
  \sum_{j=0}^{k-1} \frac{[(\lambda+\mu)z]^j}{j!}$ with a spurious leading $1 -$, positive exponent
  $-\lambda z$ instead of $\lambda z$, and $[(\lambda+\mu)z]^j$ instead of $[-(\lambda+\mu)z]^j$.
  `not_source_expSubErlangDensity_eq` refutes Eq. (14) at $(\lambda, \mu, k, z) = (1, 1, 1, -1)$,
  where the source expression evaluates to $1 - e/2 < 0$, while
  `map_sub_expMeasure_gammaMeasure_eq_withDensity` proves the corrected density.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_14437

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Interval

/-! ### Lemma 2.2: Difference of an Exponential and an Erlang Random Variable -/

/-- Probability density function of $Z = X - Y$ where $X \sim \mathrm{Exp}(\mu)$ and
$Y \sim \mathrm{Erlang}(k, \lambda)$ are independent with $\lambda, \mu > 0$ and $k \ge 1$. -/
def expSubErlangDensity (lam mu : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  if z ≤ 0 then
    mu * lam ^ k / (lam + mu) ^ k * Real.exp (lam * z) *
      ∑ j ∈ Finset.range k, (-(lam + mu) * z) ^ j / (Nat.factorial j : ℝ)
  else
    mu * lam ^ k / (lam + mu) ^ k * Real.exp (-(mu * z))

/-- Unfolding lemma for `expSubErlangDensity`. -/
theorem expSubErlangDensity_def (lam mu : ℝ) (k : ℕ) (z : ℝ) :
    expSubErlangDensity lam mu k z =
      if z ≤ 0 then
        mu * lam ^ k / (lam + mu) ^ k * Real.exp (lam * z) *
          ∑ j ∈ Finset.range k, (-(lam + mu) * z) ^ j / (Nat.factorial j : ℝ)
      else
        mu * lam ^ k / (lam + mu) ^ k * Real.exp (-(mu * z)) := rfl

/-- Closed-form branch of `expSubErlangDensity` on `z ≤ 0`. -/
theorem expSubErlangDensity_nonpos_branch (lam mu : ℝ) (k : ℕ) {z : ℝ} (hz : z ≤ 0) :
    expSubErlangDensity lam mu k z =
      mu * lam ^ k / (lam + mu) ^ k * Real.exp (lam * z) *
        ∑ j ∈ Finset.range k, (-(lam + mu) * z) ^ j / (Nat.factorial j : ℝ) := by
  rw [expSubErlangDensity_def, ite_eq_left hz]

/-- Closed-form branch of `expSubErlangDensity` on `0 < z`. -/
theorem expSubErlangDensity_pos_branch (lam mu : ℝ) (k : ℕ) {z : ℝ} (hz : 0 < z) :
    expSubErlangDensity lam mu k z =
      mu * lam ^ k / (lam + mu) ^ k * Real.exp (-(mu * z)) := by
  rw [expSubErlangDensity_def, ite_eq_right (not_le.mpr hz)]

/-- `expSubErlangDensity` is nonnegative whenever `0 ≤ lam` and `0 ≤ mu`. -/
theorem expSubErlangDensity_nonneg {lam mu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (k : ℕ) (z : ℝ) :
    0 ≤ expSubErlangDensity lam mu k z := by
  rcases le_or_gt z 0 with hz | hz
  · rw [expSubErlangDensity_nonpos_branch lam mu k hz]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
    have hbase : 0 ≤ -(lam + mu) * z := by nlinarith
    positivity
  · rw [expSubErlangDensity_pos_branch lam mu k hz]
    positivity

/-- Measurability of `expSubErlangDensity lam mu k`. -/
theorem measurable_expSubErlangDensity (lam mu : ℝ) (k : ℕ) :
    Measurable (expSubErlangDensity lam mu k) := by
  rw [funext (expSubErlangDensity_def lam mu k)]
  refine Measurable.ite measurableSet_Iic ?_ ?_
  · refine Measurable.mul (by fun_prop) ?_
    exact Finset.measurable_sum _ fun j _ ↦ by fun_prop
  · fun_prop

private lemma exponentialPDFReal_eq (r x : ℝ) :
    exponentialPDFReal r x = if 0 ≤ x then r * Real.exp (-(r * x)) else 0 := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]

private lemma gammaPDFReal_mul_exponentialPDFReal_eq_zero_of_notMem
    (lam mu : ℝ) (k : ℕ) (z : ℝ) {y : ℝ} (hy : y ∉ Ici (max (-z) 0)) :
    gammaPDFReal (k : ℝ) lam y * exponentialPDFReal mu (z + y) = 0 := by
  simp only [mem_Ici, max_le_iff, not_and_or, not_le] at hy
  rcases hy with hy1 | hy2
  · rw [exponentialPDFReal_eq, ite_eq_right (by linarith : ¬ 0 ≤ z + y), mul_zero]
  · rw [gammaPDFReal, ite_eq_right (not_le.mpr hy2), zero_mul]

private lemma gammaPDFReal_mul_exponentialPDFReal_eq_on_Ioi
    (lam mu : ℝ) (k : ℕ) (z : ℝ) {y : ℝ} (hy : y ∈ Ioi (max (-z) 0)) :
    gammaPDFReal (k : ℝ) lam y * exponentialPDFReal mu (z + y) =
      (mu * lam ^ k / Real.Gamma (k : ℝ) * Real.exp (-(mu * z))) *
        (y ^ ((k : ℝ) - 1) * Real.exp (-((lam + mu) * y))) := by
  simp only [mem_Ioi, max_lt_iff] at hy
  rw [gammaPDFReal, ite_eq_left hy.2.le, exponentialPDFReal_eq, ite_eq_left (by linarith)]
  have hexp : Real.exp (-(lam * y)) * Real.exp (-(mu * (z + y))) =
      Real.exp (-(mu * z)) * Real.exp (-((lam + mu) * y)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [Real.rpow_natCast]
  calc lam ^ k / Real.Gamma (k : ℝ) * y ^ ((k : ℝ) - 1) * Real.exp (-(lam * y)) *
        (mu * Real.exp (-(mu * (z + y))))
      = (mu * lam ^ k / Real.Gamma (k : ℝ)) * y ^ ((k : ℝ) - 1) *
          (Real.exp (-(lam * y)) * Real.exp (-(mu * (z + y)))) := by ring
    _ = (mu * lam ^ k / Real.Gamma (k : ℝ) * Real.exp (-(mu * z))) *
          (y ^ ((k : ℝ) - 1) * Real.exp (-((lam + mu) * y))) := by rw [hexp]; ring

private lemma integrable_gammaPDFReal_mul_exponentialPDFReal
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    Integrable (fun y : ℝ ↦ gammaPDFReal (k : ℝ) lam y * exponentialPDFReal mu (z + y)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← integrableOn_iff_integrable_of_support_subset (s := Ici (max (-z) 0))
    (fun y hy ↦ by by_contra h; exact hy (gammaPDFReal_mul_exponentialPDFReal_eq_zero_of_notMem
      lam mu k z h)),
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine IntegrableOn.congr_fun
    ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos hk_pos (add_pos hlam hmu)
      (le_max_right (-z) 0)).const_mul (mu * lam ^ k / Real.Gamma (k : ℝ) * Real.exp (-(mu * z))))
    (fun y hy ↦ (gammaPDFReal_mul_exponentialPDFReal_eq_on_Ioi lam mu k z hy).symm)
    measurableSet_Ioi

private lemma integral_gammaPDFReal_mul_exponentialPDFReal
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) {k : ℕ} (hk : 1 ≤ k) (z : ℝ) :
    ∫ y, gammaPDFReal (k : ℝ) lam y * exponentialPDFReal mu (z + y) =
      expSubErlangDensity lam mu k z := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlm_pos : 0 < lam + mu := add_pos hlam hmu
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy ↦ gammaPDFReal_mul_exponentialPDFReal_eq_zero_of_notMem lam mu k z hy),
    integral_Ici_eq_integral_Ioi,
    setIntegral_congr_fun measurableSet_Ioi
      (fun y hy ↦ gammaPDFReal_mul_exponentialPDFReal_eq_on_Ioi lam mu k z hy),
    integral_const_mul, ← scaled_upperIncompleteGamma_eq_integral hlm_pos (le_max_right (-z) 0)]
  have hpow : (lam + mu) ^ (-(k : ℝ)) = ((lam + mu) ^ k)⁻¹ := by
    rw [Real.rpow_neg hlm_pos.le, Real.rpow_natCast]
  rw [hpow]
  rcases le_or_gt z 0 with hz | hz
  · rw [expSubErlangDensity_nonpos_branch lam mu k hz, max_eq_left (neg_nonneg.mpr hz)]
    have hk_split : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hk_cast : (k : ℝ) = (((k - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hk_split
    have harg_nonneg : 0 ≤ (lam + mu) * (-z) := mul_nonneg hlm_pos.le (neg_nonneg.mpr hz)
    have hgamma_fac : Real.Gamma (k : ℝ) = ((k - 1).factorial : ℝ) := by
      rw [hk_cast, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
    have hfac_ne : (((k - 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
    rw [hk_cast, Real.upperIncompleteGamma_nat_add_one (k - 1) harg_nonneg,
      ← hk_cast, hgamma_fac]
    have hexp2 : Real.exp (-(mu * z)) * Real.exp (-((lam + mu) * -z)) = Real.exp (lam * z) := by
      rw [← Real.exp_add]; congr 1; ring
    have harg_eq : (lam + mu) * -z = -(lam + mu) * z := by ring
    have hsum_eq : ∑ j ∈ Finset.range ((k - 1) + 1), (-(lam + mu) * z) ^ j / (j.factorial : ℝ) =
        ∑ j ∈ Finset.range k, (-(lam + mu) * z) ^ j / (j.factorial : ℝ) := by
      rw [← hk_split]
    rw [harg_eq, hsum_eq]
    calc (mu * lam ^ k / ((k - 1).factorial : ℝ) * Real.exp (-(mu * z))) *
          (((lam + mu) ^ k)⁻¹ * (((k - 1).factorial : ℝ) * Real.exp (-(-(lam + mu) * z)) *
            ∑ j ∈ Finset.range k, (-(lam + mu) * z) ^ j / (j.factorial : ℝ)))
        = (mu * lam ^ k / (lam + mu) ^ k) *
            (((k - 1).factorial : ℝ) / ((k - 1).factorial : ℝ)) *
            (Real.exp (-(mu * z)) * Real.exp (-((lam + mu) * -z))) *
            ∑ j ∈ Finset.range k, (-(lam + mu) * z) ^ j / (j.factorial : ℝ) := by
          rw [harg_eq]; ring
      _ = mu * lam ^ k / (lam + mu) ^ k * Real.exp (lam * z) *
            ∑ j ∈ Finset.range k, (-(lam + mu) * z) ^ j / (j.factorial : ℝ) := by
          rw [div_self hfac_ne, mul_one, hexp2]
  · rw [expSubErlangDensity_pos_branch lam mu k hz, max_eq_right (neg_nonpos.mpr hz.le),
      mul_zero, Real.upperIncompleteGamma_zero_right hk_pos]
    have hGamma_ne : Real.Gamma (k : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
    field_simp [hGamma_ne]

/-- **Lemma 2.2 (measure-level density)**: for `1 ≤ k`, `0 < lam`, and `0 < mu`, pushing the
product `(expMeasure mu).prod (gammaMeasure k lam)` forward by `(x, y) ↦ x - y` gives Lebesgue
measure weighted by `expSubErlangDensity lam mu k`. -/
theorem map_sub_expMeasure_gammaMeasure_eq_withDensity
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) {k : ℕ} (hk : 1 ≤ k) :
    ((expMeasure mu).prod (gammaMeasure (k : ℝ) lam)).map (fun p : ℝ × ℝ ↦ p.1 - p.2) =
      volume.withDensity fun z ↦ ENNReal.ofReal (expSubErlangDensity lam mu k z) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) lam) :=
    isProbabilityMeasure_gammaMeasure hk_pos hlam
  ext B hB
  rw [Measure.map_apply (by fun_prop) hB,
    Measure.prod_apply_symm (measurableSet_preimage (by fun_prop) hB),
    withDensity_apply _ hB]
  have hinner : ∀ y : ℝ,
      (expMeasure mu) {x : ℝ | (x, y) ∈ (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' B} =
        ∫⁻ z in B, ENNReal.ofReal (exponentialPDFReal mu (z + y)) := by
    intro y
    have hpre : {x : ℝ | (x, y) ∈ (fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' B} =
        (fun x : ℝ ↦ x + (-y)) ⁻¹' B := by
      ext x; simp [sub_eq_add_neg]
    have hB' : MeasurableSet ((fun x : ℝ ↦ x + (-y)) ⁻¹' B) :=
      measurableSet_preimage (measurable_id.add_const (-y)) hB
    rw [hpre, TauCeti.Probability.expMeasure_eq_withDensity,
      withDensity_apply (exponentialPDF mu) hB',
      ← lintegral_indicator hB', ← lintegral_add_right_eq_self _ y, ← lintegral_indicator hB]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ B
    · have hz' : z + y ∈ (fun x : ℝ ↦ x + (-y)) ⁻¹' B := by
        simp only [mem_preimage]; ring_nf; exact hz
      rw [indicator_of_mem hz', indicator_of_mem hz, exponentialPDF]
    · have hz' : z + y ∉ (fun x : ℝ ↦ x + (-y)) ⁻¹' B := by
        simp only [mem_preimage]
        have heq : z + y + -y = z := by ring
        rwa [heq]
      rw [indicator_of_notMem hz', indicator_of_notMem hz]
  have hinner' : ∀ y : ℝ,
      (expMeasure mu) ((fun x : ℝ ↦ (x, y)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 - p.2) ⁻¹' B)) =
        ∫⁻ z in B, ENNReal.ofReal (exponentialPDFReal mu (z + y)) :=
    fun y ↦ hinner y
  simp_rw [hinner']
  have hmeas_z : Measurable fun y : ℝ ↦
      ∫⁻ z in B, ENNReal.ofReal (exponentialPDFReal mu (z + y)) :=
    (Measurable.lintegral_prod_right' (ν := volume.restrict B)
      (f := fun p : ℝ × ℝ ↦ ENNReal.ofReal (exponentialPDFReal mu (p.2 + p.1))) (by fun_prop))
  rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    lintegral_withDensity_eq_lintegral_mul volume
      (ProbabilityTheory.measurable_gammaPDFReal (k : ℝ) lam).ennreal_ofReal hmeas_z]
  have hprod_eq :
      (∫⁻ y : ℝ, ENNReal.ofReal (gammaPDFReal (k : ℝ) lam y) *
          ∫⁻ z in B, ENNReal.ofReal (exponentialPDFReal mu (z + y))) =
        ∫⁻ y : ℝ, ∫⁻ z in B,
          ENNReal.ofReal (gammaPDFReal (k : ℝ) lam y * exponentialPDFReal mu (z + y)) := by
    refine lintegral_congr fun y ↦ ?_
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun z ↦ ?_
    rw [ENNReal.ofReal_mul (gammaPDFReal_nonneg hk_pos hlam y)]
  simp only [Pi.mul_apply]
  rw [hprod_eq, lintegral_lintegral_swap (by fun_prop)]
  refine setLIntegral_congr_fun hB fun z _ ↦ ?_
  have hint := integrable_gammaPDFReal_mul_exponentialPDFReal hlam hmu hk z
  have hnonneg : ∀ y : ℝ,
      0 ≤ gammaPDFReal (k : ℝ) lam y * exponentialPDFReal mu (z + y) := fun y ↦
    mul_nonneg (gammaPDFReal_nonneg hk_pos hlam y) (exponentialPDFReal_nonneg hmu (z + y))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg),
    integral_gammaPDFReal_mul_exponentialPDFReal hlam hmu hk z]

/-- **Lemma 2.2 (random-variable law)**: if $X \sim \mathrm{Exp}(\mu)$ and
$Y \sim \mathrm{Erlang}(k, \lambda)$ are independent with $\lambda, \mu > 0$ and $k \ge 1$, then
$X - Y$ has Lebesgue density `expSubErlangDensity lam mu k`. -/
theorem hasLaw_sub_expMeasure_gammaMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) {k : ℕ} (hk : 1 ≤ k)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (expMeasure mu) P) (hY : HasLaw Y (gammaMeasure (k : ℝ) lam) P) :
    HasLaw (fun ω ↦ X ω - Y ω)
      (volume.withDensity fun z ↦ ENNReal.ofReal (expSubErlangDensity lam mu k z)) P := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  let _ : IsProbabilityMeasure (gammaMeasure (k : ℝ) lam) :=
    isProbabilityMeasure_gammaMeasure hk_pos hlam
  let _ : IsFiniteMeasure P := hX.isFiniteMeasure
  have hpair : HasLaw (fun ω ↦ (X ω, Y ω))
      ((expMeasure mu).prod (gammaMeasure (k : ℝ) lam)) P := hindep.hasLaw_prod hX hY
  have hsub : HasLaw ((fun p : ℝ × ℝ ↦ p.1 - p.2) ∘ fun ω ↦ (X ω, Y ω))
      (((expMeasure mu).prod (gammaMeasure (k : ℝ) lam)).map (fun p : ℝ × ℝ ↦ p.1 - p.2)) P :=
    (hasLaw_map (by fun_prop)).comp hpair
  rwa [map_sub_expMeasure_gammaMeasure_eq_withDensity hlam hmu hk] at hsub

/-- Upper tail probability $\mathbb{P}(X - Y > t) = (\lambda / (\lambda + \mu))^k e^{-\mu t}$
for `0 ≤ t`, independent $X \sim \mathrm{Exp}(\mu)$, and $Y \sim \mathrm{Erlang}(k, \lambda)$. -/
theorem measureReal_sub_Ioi_of_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) {k : ℕ} (hk : 1 ≤ k)
    (hindep : IndepFun X Y P)
    (hX : HasLaw X (expMeasure mu) P) (hY : HasLaw Y (gammaMeasure (k : ℝ) lam) P)
    {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < X ω - Y ω} = (lam / (lam + mu)) ^ k * Real.exp (-(mu * t)) := by
  have hlaw := hasLaw_sub_expMeasure_gammaMeasure hlam hmu hk hindep hX hY
  rw [hlaw.measureReal_eq (p := fun z : ℝ ↦ t < z) measurableSet_Ioi, Set.Ioi_def]
  have hint_exp : IntegrableOn (fun z : ℝ ↦ Real.exp (-(mu * z))) (Ioi t) := by
    simpa using Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
      (s := 1) zero_lt_one hmu ht
  have hint_on : IntegrableOn (expSubErlangDensity lam mu k) (Ioi t) := by
    refine IntegrableOn.congr_fun (hint_exp.const_mul (mu * lam ^ k / (lam + mu) ^ k))
      (fun z (hz : t < z) ↦ ?_) measurableSet_Ioi
    rw [expSubErlangDensity_pos_branch lam mu k (ht.trans_lt hz)]
  rw [measureReal_def, withDensity_apply _ measurableSet_Ioi,
    ← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_of_all _ fun z ↦ expSubErlangDensity_nonneg hlam.le hmu.le k z),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      fun z _ ↦ expSubErlangDensity_nonneg hlam.le hmu.le k z)]
  have hcongr : (∫ z in Ioi t, expSubErlangDensity lam mu k z) =
      (mu * lam ^ k / (lam + mu) ^ k) * ∫ z in Ioi t, Real.exp (-(mu * z)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi
      fun z (hz : t < z) ↦ expSubErlangDensity_pos_branch lam mu k (ht.trans_lt hz)
  have htail : (∫ z in Ioi t, Real.exp (-(mu * z))) = mu⁻¹ * Real.exp (-(mu * t)) := by
    have h1 := scaled_upperIncompleteGamma_eq_integral (a := 1) hmu ht
    simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_neg_one,
      Real.upperIncompleteGamma_one_left (mul_nonneg hmu.le ht)] at h1
    exact h1.symm
  rw [hcongr, htail]
  have hlm_ne : (lam + mu) ^ k ≠ 0 := pow_ne_zero k (add_pos hlam hmu).ne'
  rw [div_pow]
  field_simp [hmu.ne', hlm_ne]

/-- Candidate density expression printed in Lemma 2.2 (Eq. (14)) of `arXiv:2104.14437`. -/
def sourceExpSubErlangDensity (lam mu : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  if z ≤ 0 then
    1 - mu * lam ^ k / (lam + mu) ^ k * Real.exp (-(lam * z)) *
      ∑ j ∈ Finset.range k, ((lam + mu) * z) ^ j / (Nat.factorial j : ℝ)
  else
    mu * lam ^ k / (lam + mu) ^ k * Real.exp (-(mu * z))

/-- Source erratum counterexample: at $(\lambda, \mu, k, z) = (1, 1, 1, -1)$ for genuine
$\mathrm{Exp}(1)$ and $\mathrm{Erlang}(1, 1)$ laws, the source's $z \le 0$ formula evaluates to
$1 - e/2 < 0$ and differs from the true density $\frac{1}{2} e^{-1} > 0$. -/
theorem not_source_expSubErlangDensity_eq :
    expSubErlangDensity 1 1 1 (-1) ≠ sourceExpSubErlangDensity 1 1 1 (-1) ∧
      sourceExpSubErlangDensity 1 1 1 (-1) < 0 := by
  have htrue : expSubErlangDensity 1 1 1 (-1) = Real.exp (-1) / 2 := by
    rw [expSubErlangDensity_nonpos_branch 1 1 1 (by norm_num)]
    norm_num
    ring
  have hsrc : sourceExpSubErlangDensity 1 1 1 (-1) = 1 - Real.exp 1 / 2 := by
    simp [sourceExpSubErlangDensity]
    ring
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (x := (1 : ℝ)) one_ne_zero]
  have hexp_neg : 0 < Real.exp (-1) := Real.exp_pos (-1)
  refine ⟨?_, ?_⟩
  · rw [htrue, hsrc]
    linarith
  · rw [hsrc]
    linarith

/-! ### Theorem 2.3: Pairwise Overlap Distribution in the $M/M/\infty$ Queue -/

/-- Arrival time $A_n = \sum_{i=0}^{n-1} T_i$ of the $n$-th customer (0-indexed) from
inter-arrival times `T : ℕ → Ω → ℝ`. -/
def arrivalTime {Ω : Type*} (T : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, T i ω

/-- Unfolding lemma for `arrivalTime`. -/
theorem arrivalTime_def {Ω : Type*} (T : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    arrivalTime T n ω = ∑ i ∈ Finset.range n, T i ω := rfl

/-- The $0$-th customer arrives at time $0$. -/
@[simp]
theorem arrivalTime_zero {Ω : Type*} (T : ℕ → Ω → ℝ) (ω : Ω) :
    arrivalTime T 0 ω = 0 := by
  simp [arrivalTime_def]

/-- Inter-arrival difference $A_{n+k} - A_n = \sum_{i=n}^{n+k-1} T_i$. -/
theorem arrivalTime_sub_eq_sum_Ico {Ω : Type*} (T : ℕ → Ω → ℝ) (n k : ℕ) (ω : Ω) :
    arrivalTime T (n + k) ω - arrivalTime T n ω = ∑ i ∈ Finset.Ico n (n + k), T i ω := by
  rw [arrivalTime_def, arrivalTime_def,
    ← Finset.sum_range_add_sum_Ico (fun i ↦ T i ω) (Nat.le_add_right n k)]
  ring

/-- For independent $\mathrm{Exp}(\lambda)$ inter-arrival times and `1 ≤ k`, the inter-arrival
gap $A_{n+k} - A_n$ has the Erlang law `gammaMeasure k lam`. -/
theorem hasLaw_arrivalTime_sub_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hindep : iIndepFun T P) (hT : ∀ i, HasLaw (T i) (expMeasure lam) P)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    HasLaw (fun ω ↦ arrivalTime T (n + k) ω - arrivalTime T n ω)
      (gammaMeasure (k : ℝ) lam) P := by
  have hk_pos : 0 < k := by omega
  have hne : Nonempty (Finset.Ico n (n + k)) :=
    ⟨⟨n, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hk_pos⟩⟩⟩
  have hsub_indep : iIndepFun (fun i : Finset.Ico n (n + k) ↦ T i.1) P :=
    hindep.precomp Subtype.val_injective
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_expMeasure hsub_indep hlam (fun i ↦ hT i.1)
  have hcard : (Fintype.card (Finset.Ico n (n + k)) : ℝ) = (k : ℝ) := by
    simp
  rw [hcard] at hsum
  refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [arrivalTime_sub_eq_sum_Ico, ← Finset.sum_coe_sort (Finset.Ico n (n + k)) (fun i ↦ T i ω)]

/-- **Theorem 2.3 (tail distribution)**: in the $M/M/\infty$ queue with arrival rate $\lambda > 0$
and service rate $\mu > 0$, for every $n \ge 0$, $k \ge 1$, and $t \ge 0$,
$\mathbb{P}(O_{n,n+k} > t) = (\lambda / (\lambda + \mu))^k e^{-2\mu t}$. -/
theorem measureReal_overlapTime_gt_mmInf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T S : ℕ → Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hindep : iIndepFun (Sum.elim T S) P)
    (hT : ∀ i, HasLaw (T i) (expMeasure lam) P)
    (hS : ∀ i, HasLaw (S i) (expMeasure mu) P)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < overlapTime (arrivalTime T n ω) (S n ω)
      (arrivalTime T (n + k) ω) (S (n + k) ω)} =
      (lam / (lam + mu)) ^ k * Real.exp (-(2 * mu * t)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hf_meas : ∀ x : ℕ ⊕ ℕ, AEMeasurable (Sum.elim T S x) P := fun x ↦ by
    cases x with
    | inl i => exact (hT i).aemeasurable
    | inr j => exact (hS j).aemeasurable
  have hT_indep : iIndepFun T P := by simpa using hindep.precomp Sum.inl_injective
  have hgap_law : HasLaw (fun ω ↦ arrivalTime T (n + k) ω - arrivalTime T n ω)
      (gammaMeasure (k : ℝ) lam) P :=
    hasLaw_arrivalTime_sub_expMeasure hlam hT_indep hT n hk
  let J : Finset (ℕ ⊕ ℕ) := (Finset.Ico n (n + k)).image Sum.inl
  have hSn_gap_indep :
      IndepFun (S n) (fun ω ↦ arrivalTime T (n + k) ω - arrivalTime T n ω) P := by
    have hdisj : Disjoint ({Sum.inr n} : Finset (ℕ ⊕ ℕ)) J := by
      simp [J]
    have hfin := hindep.indepFun_finset₀ ({Sum.inr n} : Finset (ℕ ⊕ ℕ)) J hdisj hf_meas
    let φ : (({Sum.inr n} : Finset (ℕ ⊕ ℕ)) → ℝ) → ℝ :=
      fun g ↦ g ⟨Sum.inr n, Finset.mem_singleton_self _⟩
    let ψ : (J → ℝ) → ℝ := fun g ↦
      ∑ i ∈ (Finset.Ico n (n + k)).attach,
        g ⟨Sum.inl i.1, Finset.mem_image_of_mem _ i.2⟩
    have hcomp := hfin.comp (φ := φ) (ψ := ψ) (by fun_prop) (by fun_prop)
    have hψ_eq : (ψ ∘ fun ω (x : J) ↦ Sum.elim T S x.1 ω) =
        fun ω ↦ arrivalTime T (n + k) ω - arrivalTime T n ω := by
      ext ω
      dsimp only [Function.comp_apply, ψ, Sum.elim_inl]
      rw [arrivalTime_sub_eq_sum_Ico]
      exact Finset.sum_attach (Finset.Ico n (n + k)) (fun i ↦ T i ω)
    rw [hψ_eq] at hcomp
    exact hcomp
  have hpair_Snk_indep :
      IndepFun (fun ω ↦ (S n ω, arrivalTime T (n + k) ω - arrivalTime T n ω)) (S (n + k)) P := by
    let I₁ : Finset (ℕ ⊕ ℕ) := insert (Sum.inr n) J
    let I₂ : Finset (ℕ ⊕ ℕ) := {Sum.inr (n + k)}
    have hdisj : Disjoint I₁ I₂ := by
      simp only [I₁, I₂, J, Finset.disjoint_singleton_right, Finset.mem_insert,
        Finset.mem_image, Sum.inr.injEq, reduceCtorEq, and_false, exists_false, or_false]
      omega
    have hfin := hindep.indepFun_finset₀ I₁ I₂ hdisj hf_meas
    let φ : (I₁ → ℝ) → ℝ × ℝ := fun g ↦
      (g ⟨Sum.inr n, Finset.mem_insert_self _ _⟩,
        ∑ i ∈ (Finset.Ico n (n + k)).attach,
          g ⟨Sum.inl i.1, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ i.2)⟩)
    let ψ : (I₂ → ℝ) → ℝ := fun g ↦ g ⟨Sum.inr (n + k), Finset.mem_singleton_self _⟩
    have hcomp := hfin.comp (φ := φ) (ψ := ψ) (by fun_prop) (by fun_prop)
    have hφ_eq : (φ ∘ fun ω (x : I₁) ↦ Sum.elim T S x.1 ω) =
        fun ω ↦ (S n ω, arrivalTime T (n + k) ω - arrivalTime T n ω) := by
      ext ω
      · rfl
      · dsimp only [Function.comp_apply, φ, Sum.elim_inl]
        rw [arrivalTime_sub_eq_sum_Ico]
        exact Finset.sum_attach (Finset.Ico n (n + k)) (fun i ↦ T i ω)
    rw [hφ_eq] at hcomp
    exact hcomp
  have hevent :
      {ω | t < overlapTime (arrivalTime T n ω) (S n ω)
        (arrivalTime T (n + k) ω) (S (n + k) ω)} =
        ((fun ω ↦ (S n ω, arrivalTime T (n + k) ω - arrivalTime T n ω)) ⁻¹'
          {p : ℝ × ℝ | t < p.1 - p.2}) ∩ ((S (n + k)) ⁻¹' Ioi t) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Ioi]
    exact overlapTime_gt_iff ht
  have hS1 : MeasurableSet {p : ℝ × ℝ | t < p.1 - p.2} :=
    measurableSet_lt measurable_const (measurable_fst.sub measurable_snd)
  rw [hevent, measureReal_def,
    hpair_Snk_indep.measure_inter_preimage_eq_mul _ _ hS1 measurableSet_Ioi,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have hfac1 : P.real ((fun ω ↦ (S n ω, arrivalTime T (n + k) ω - arrivalTime T n ω)) ⁻¹'
      {p : ℝ × ℝ | t < p.1 - p.2}) =
      (lam / (lam + mu)) ^ k * Real.exp (-(mu * t)) := by
    simpa using measureReal_sub_Ioi_of_hasLaw hlam hmu hk hSn_gap_indep (hS n) hgap_law ht
  have hfac2 : P.real (S (n + k) ⁻¹' Ioi t) = Real.exp (-(mu * t)) := by
    rw [← map_measureReal_apply_of_aemeasurable (hS (n + k)).aemeasurable measurableSet_Ioi,
      (hS (n + k)).map_eq, TauCeti.Probability.measureReal_Ioi_expMeasure hmu t, ite_eq_left ht]
  rw [hfac1, hfac2, mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- **Theorem 2.3 (atom at zero)**: in the $M/M/\infty$ queue with arrival rate $\lambda > 0$
and service rate $\mu > 0$, for every $n \ge 0$ and $k \ge 1$,
$\mathbb{P}(O_{n,n+k} = 0) = 1 - (\lambda / (\lambda + \mu))^k$. -/
theorem measureReal_overlapTime_eq_zero_mmInf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T S : ℕ → Ω → ℝ} {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu)
    (hindep : iIndepFun (Sum.elim T S) P)
    (hT : ∀ i, HasLaw (T i) (expMeasure lam) P)
    (hS : ∀ i, HasLaw (S i) (expMeasure mu) P)
    (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    P.real {ω | overlapTime (arrivalTime T n ω) (S n ω)
      (arrivalTime T (n + k) ω) (S (n + k) ω) = 0} =
      1 - (lam / (lam + mu)) ^ k := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let E : Set Ω :=
    {ω | 0 < overlapTime (arrivalTime T n ω) (S n ω)
      (arrivalTime T (n + k) ω) (S (n + k) ω)}
  have hcomp : {ω | overlapTime (arrivalTime T n ω) (S n ω)
      (arrivalTime T (n + k) ω) (S (n + k) ω) = 0} = Eᶜ := by
    ext ω
    simp only [E, mem_ofPred_eq, mem_compl_iff, not_lt]
    exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (overlapTime_nonneg _ _ _ _)⟩
  have hmeas_arr : ∀ m : ℕ, AEMeasurable (arrivalTime T m) P := fun m ↦ by
    rw [funext (arrivalTime_def T m)]
    exact Finset.aemeasurable_fun_sum _ fun i _ ↦ (hT i).aemeasurable
  have hmeas_ov : AEMeasurable
      (fun ω ↦ overlapTime (arrivalTime T n ω) (S n ω)
        (arrivalTime T (n + k) ω) (S (n + k) ω)) P := by
    simp only [overlapTime_def, departureTime_def]
    exact (((hS n).aemeasurable.add (hmeas_arr n)).min
      ((hS (n + k)).aemeasurable.add (hmeas_arr (n + k))) |>.sub (hmeas_arr (n + k))).max
      aemeasurable_const
  have hnull_meas : NullMeasurableSet E P :=
    hmeas_ov.nullMeasurable measurableSet_Ioi
  have hsum_one : P.real E + P.real Eᶜ = 1 := by
    rw [measureReal_def, measureReal_def, ← ENNReal.toReal_add (measure_ne_top P E)
      (measure_ne_top P Eᶜ), measure_add_measure_compl₀ hnull_meas, measure_univ,
      ENNReal.toReal_one]
  rw [hcomp, eq_sub_of_add_eq' hsum_one,
    measureReal_overlapTime_gt_mmInf hlam hmu hindep hT hS n hk le_rfl]
  simp

/-! ### Theorem 2.4 & Corollary 2.5: Pairwise Overlap in $GI/D/\infty$ and $\Gamma/D/\infty$ -/

/-- The $k$-fold additive convolution power $F^{(k)}$ of a measure `F` on `ℝ`,
with $F^{(0)} = \delta_0$ and $F^{(k+1)} = F^{(k)} * F$. -/
def convPow (F : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | k + 1 => convPow F k ∗ F

/-- Base case `convPow F 0 = Measure.dirac 0`. -/
@[simp]
theorem convPow_zero (F : Measure ℝ) : convPow F 0 = Measure.dirac 0 := rfl

/-- Recursive step `convPow F (k + 1) = convPow F k ∗ F`. -/
@[simp]
theorem convPow_succ (F : Measure ℝ) (k : ℕ) : convPow F (k + 1) = convPow F k ∗ F := rfl

/-- First convolution power `convPow F 1 = F` for an `SFinite` measure `F`. -/
theorem convPow_one (F : Measure ℝ) [SFinite F] : convPow F 1 = F := by
  rw [convPow_succ, convPow_zero, Measure.dirac_zero_conv]

/-- Every convolution power of a probability measure on `ℝ` is a probability measure. -/
instance isProbabilityMeasure_convPow (F : Measure ℝ) [IsProbabilityMeasure F] (k : ℕ) :
    IsProbabilityMeasure (convPow F k) := by
  induction k with
  | zero => rw [convPow_zero]; infer_instance
  | succ k ih => rw [convPow_succ]; infer_instance

/-- Every positive convolution power of an atomless probability measure has null singletons. -/
theorem nullSingletonClass_convPow (F : Measure ℝ) [IsProbabilityMeasure F]
    [NullSingletonClass F] {k : ℕ} (hk : 1 ≤ k) :
    NullSingletonClass (convPow F k) := by
  refine ⟨fun x ↦ ?_⟩
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [convPow_one]; exact measure_singleton x
    · rw [convPow_succ, ← lintegral_indicator_one (measurableSet_singleton x),
        Measure.lintegral_conv (measurable_one.indicator (measurableSet_singleton x))]
      have hmeas_int : Measurable fun y : ℝ ↦
          ∫⁻ z : ℝ, ({x} : Set ℝ).indicator 1 (y + z) ∂F :=
        ((measurable_one.indicator (measurableSet_singleton x)).comp
          (measurable_fst.add measurable_snd)).lintegral_prod_right'
      refine (lintegral_eq_zero_iff hmeas_int).mpr (ae_of_all _ fun y ↦ ?_)
      have hind : ∀ z : ℝ, ({x} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (y + z) =
          ({x - y} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) z := by
        intro z; simp [indicator_apply, eq_sub_iff_add_eq']
      dsimp only
      rw [lintegral_congr hind, lintegral_indicator_one (measurableSet_singleton _),
        measure_singleton]
      rfl

/-- A finite sum of i.i.d. real random variables with law `F` has law `convPow F s.card`. -/
theorem hasLaw_sum_eq_convPow
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ι → Ω → ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hindep : iIndepFun T P) (hT : ∀ i, HasLaw (T i) F P) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, T i ω) (convPow F s.card) P := by
  classical
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have key : ∀ t : Finset ι, HasLaw (∑ i ∈ t, T i) (convPow F t.card) P := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.card_empty, convPow_zero]
      exact hasLaw_dirac_of_ae_eq (ae_of_all _ fun _ ↦ rfl)
    | insert i t hi ih =>
      have hadd := (hindep.indepFun_finsetSum_of_notMem₀
        (fun j ↦ (hT j).aemeasurable) hi).symm.hasLaw_add (hT i) ih
      rw [Measure.conv_comm, ← convPow_succ, ← Finset.card_insert_of_notMem hi] at hadd
      simpa only [Finset.sum_insert hi] using hadd
  have hfun : (fun ω ↦ ∑ i ∈ s, T i ω) = ∑ i ∈ s, T i :=
    funext fun ω ↦ (Finset.sum_apply ω s T).symm
  rw [hfun]
  exact key s

/-- In a renewal process with inter-arrival law `F`, the gap $A_{n+k} - A_n$ has law
`convPow F k`. -/
theorem hasLaw_arrivalTime_sub_convPow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hindep : iIndepFun T P) (hT : ∀ i, HasLaw (T i) F P) (n k : ℕ) :
    HasLaw (fun ω ↦ arrivalTime T (n + k) ω - arrivalTime T n ω) (convPow F k) P := by
  have hsum := hasLaw_sum_eq_convPow hindep hT (Finset.Ico n (n + k))
  have hcard : (Finset.Ico n (n + k)).card = k := by simp
  rw [hcard] at hsum
  refine hsum.congr (ae_of_all _ fun ω ↦ ?_)
  dsimp only
  rw [arrivalTime_sub_eq_sum_Ico]

/-- If `F` is concentrated on `[0, ∞)`, then so is `convPow F k`. -/
theorem convPow_Iio_zero_eq_zero {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF0 : F (Iio 0) = 0) (k : ℕ) :
    convPow F k (Iio 0) = 0 := by
  induction k with
  | zero =>
    rw [convPow_zero, Measure.dirac_apply' _ measurableSet_Iio]
    simp
  | succ k ih =>
    rw [convPow_succ, ← lintegral_indicator_one measurableSet_Iio,
      Measure.lintegral_conv (measurable_one.indicator measurableSet_Iio)]
    have hmeas_int : Measurable fun x : ℝ ↦
        ∫⁻ y : ℝ, (Iio (0 : ℝ)).indicator 1 (x + y) ∂F :=
      ((measurable_one.indicator measurableSet_Iio).comp
        (measurable_fst.add measurable_snd)).lintegral_prod_right'
    refine (lintegral_eq_zero_iff hmeas_int).mpr ?_
    have hnn : ∀ᵐ x ∂convPow F k, 0 ≤ x := by
      rw [ae_iff]
      have hset : {x : ℝ | ¬ 0 ≤ x} = Iio 0 := by ext x; simp
      rwa [hset]
    filter_upwards [hnn] with x hx
    have hind : ∀ y : ℝ, (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (x + y) =
        (Iio (-x)).indicator (1 : ℝ → ℝ≥0∞) y := by
      intro y
      simp only [indicator_apply, mem_Iio]
      split_ifs with h1 h2
      · rfl
      · exfalso; linarith
      · exfalso; linarith
      · rfl
    rw [lintegral_congr hind, lintegral_indicator_one measurableSet_Iio]
    exact measure_mono_null (Iio_subset_Iio (neg_nonpos.mpr hx)) hF0

/-- **Theorem 2.4**: in the $GI/D/\infty$ queue with i.i.d. nonnegative inter-arrival times of
law `F` and deterministic service time $\Delta$, for all $n, k \ge 0$ and $t \ge 0$,
$\mathbb{P}(O_{n,n+k} > t) = F^{(k)}((-\infty, \Delta - t))$. -/
theorem measureReal_overlapTime_gt_giDInf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF0 : F (Iio 0) = 0)
    (hindep : iIndepFun T P) (hT : ∀ i, HasLaw (T i) F P)
    (Δ : ℝ) (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < overlapTime (arrivalTime T n ω) Δ (arrivalTime T (n + k) ω) Δ} =
      (convPow F k).real (Iio (Δ - t)) := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hgap := hasLaw_arrivalTime_sub_convPow hindep hT n k
  rcases lt_or_ge t Δ with hlt | hge
  · have hevent :
        {ω | t < overlapTime (arrivalTime T n ω) Δ (arrivalTime T (n + k) ω) Δ} =
          {ω | arrivalTime T (n + k) ω - arrivalTime T n ω < Δ - t} := by
      ext ω
      simp only [mem_ofPred_eq, overlapTime_gt_iff ht, hlt, and_true]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hevent, hgap.measureReal_eq (p := fun x : ℝ ↦ x < Δ - t) measurableSet_Iio, Set.Iio_def]
  · have hevent :
        {ω | t < overlapTime (arrivalTime T n ω) Δ (arrivalTime T (n + k) ω) Δ} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, overlapTime_gt_iff ht, not_lt.mpr hge, and_false,
        mem_empty_iff_false]
    have hsub : Iio (Δ - t) ⊆ Iio (0 : ℝ) := Iio_subset_Iio (sub_nonpos.mpr hge)
    have hzero : (convPow F k) (Iio (Δ - t)) = 0 :=
      measure_mono_null hsub (convPow_Iio_zero_eq_zero hF0 k)
    rw [hevent, measureReal_empty, measureReal_def, hzero, ENNReal.toReal_zero]

/-- **Theorem 2.4 (CDF form)**: under the assumptions of `measureReal_overlapTime_gt_giDInf`, if
`convPow F k` has no atom at `max (Δ - t) 0` (for example, when `F` has `NullSingletonClass F`
and `1 ≤ k`), then $\mathbb{P}(O_{n,n+k} > t) = F^{(k)}((\Delta - t)^+)$. -/
theorem measureReal_overlapTime_gt_giDInf_eq_cdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF0 : F (Iio 0) = 0)
    (hindep : iIndepFun T P) (hT : ∀ i, HasLaw (T i) F P)
    (Δ : ℝ) (n k : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hatom : (convPow F k) {max (Δ - t) 0} = 0) :
    P.real {ω | t < overlapTime (arrivalTime T n ω) Δ (arrivalTime T (n + k) ω) Δ} =
      cdf (convPow F k) (max (Δ - t) 0) := by
  rw [measureReal_overlapTime_gt_giDInf hF0 hindep hT Δ n k ht, cdf_eq_real,
    ← measureReal_congr (Iio_ae_eq_Iic' hatom)]
  rcases lt_or_ge t Δ with hlt | hge
  · rw [max_eq_left (sub_nonneg.mpr hlt.le)]
  · rw [max_eq_right (sub_nonpos.mpr hge), measureReal_def, measureReal_def,
      measure_mono_null (Iio_subset_Iio (sub_nonpos.mpr hge)) (convPow_Iio_zero_eq_zero hF0 k),
      convPow_Iio_zero_eq_zero hF0 k]

/-- For `1 ≤ k`, `0 < alpha`, and `0 < lam`, the `k`-fold convolution power of
`gammaMeasure alpha lam` is `gammaMeasure (k * alpha) lam`. -/
theorem convPow_gammaMeasure {alpha lam : ℝ} (halpha : 0 < alpha) (hlam : 0 < lam)
    {k : ℕ} (hk : 1 ≤ k) :
    convPow (gammaMeasure alpha lam) k = gammaMeasure ((k : ℝ) * alpha) lam := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hka : 0 < (k : ℝ) * alpha := mul_pos (Nat.cast_pos.mpr hk1) halpha
      rw [convPow_succ, ih hk1,
        TauCeti.Probability.gammaMeasure_conv_gammaMeasure hka halpha hlam]
      congr 1
      push_cast
      ring

/-- **Corollary 2.5 (regularized incomplete Gamma form)**: in the
$\Gamma(\alpha, \lambda)/D/\infty$ queue with $\alpha, \lambda > 0$ and deterministic service time
$\Delta$, for all $n \ge 0$, $k \ge 1$, and $t \ge 0$,
$\mathbb{P}(O_{n,n+k} > t) = P(k\alpha, \lambda(\Delta - t)^+)$. -/
theorem measureReal_overlapTime_gt_gammaDInf_eq_regularizedGamma
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {alpha lam : ℝ} (halpha : 0 < alpha) (hlam : 0 < lam)
    (hindep : iIndepFun T P) (hT : ∀ i, HasLaw (T i) (gammaMeasure alpha lam) P)
    (Δ : ℝ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < overlapTime (arrivalTime T n ω) Δ (arrivalTime T (n + k) ω) Δ} =
      TauCeti.regularizedGamma ((k : ℝ) * alpha) (lam * max (Δ - t) 0) := by
  let _ : IsProbabilityMeasure (gammaMeasure alpha lam) :=
    isProbabilityMeasure_gammaMeasure halpha hlam
  have hF0 : (gammaMeasure alpha lam) (Iio 0) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr
      ((TauCeti.Probability.ae_pos_gammaMeasure alpha lam).mono fun _ hx ↦ not_lt.mpr hx.le)
  have hconv := convPow_gammaMeasure halpha hlam hk
  have hatom : (convPow (gammaMeasure alpha lam) k) {max (Δ - t) 0} = 0 := by
    rw [hconv]; exact measure_singleton _
  have hka : 0 < (k : ℝ) * alpha := mul_pos (Nat.cast_pos.mpr (by omega)) halpha
  rw [measureReal_overlapTime_gt_giDInf_eq_cdf hF0 hindep hT Δ n k ht hatom,
    hconv, TauCeti.Probability.cdf_gammaMeasure_eq hka hlam]

/-- **Corollary 2.5**: in the $\Gamma(\alpha, \lambda)/D/\infty$ queue with $\alpha, \lambda > 0$
and deterministic service time $\Delta$, for all $n \ge 0$, $k \ge 1$, and $t \ge 0$,
$\mathbb{P}(O_{n,n+k} > t) = \gamma(k\alpha, \lambda(\Delta - t)^+) / \Gamma(k\alpha)$. -/
theorem measureReal_overlapTime_gt_gammaDInf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ → Ω → ℝ} {alpha lam : ℝ} (halpha : 0 < alpha) (hlam : 0 < lam)
    (hindep : iIndepFun T P) (hT : ∀ i, HasLaw (T i) (gammaMeasure alpha lam) P)
    (Δ : ℝ) (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < overlapTime (arrivalTime T n ω) Δ (arrivalTime T (n + k) ω) Δ} =
      TauCeti.lowerIncompleteGamma ((k : ℝ) * alpha) (lam * max (Δ - t) 0) /
        Real.Gamma ((k : ℝ) * alpha) := by
  rw [measureReal_overlapTime_gt_gammaDInf_eq_regularizedGamma halpha hlam hindep hT Δ n hk ht,
    TauCeti.regularizedGamma_eq_div]

end Papers.arxiv_2104_14437

end
