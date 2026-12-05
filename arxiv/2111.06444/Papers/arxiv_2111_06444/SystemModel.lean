module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pouria Nezhadmohammad, Mohsen Abedi,
   Mohammad Javad Emadi, Risto Wichman, "SWIPT-Enabled Multiple Access Channel: Effects of
   Decoding Cost and Non-linear EH Model", arXiv:2111.06444 (v1),
   https://arxiv.org/abs/2111.06444, DOI: https://doi.org/10.1109/TCOMM.2021.3121035. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# PS-SWIPT Multiple Access Channel: Core System Model, Rectifier, and Decoding Cost Functions

This module formalizes the foundational physical and information-theoretic functions of Section II-A
and Section IV of Pouria Nezhadmohammad, Mohsen Abedi, Mohammad Javad Emadi, and Risto Wichman,
*"SWIPT-Enabled Multiple Access Channel: Effects of Decoding Cost and Non-linear EH Model"*
(`arXiv:2111.06444v1`): the Gaussian rate function $g(x) = \frac{1}{2}\log_2(1 + x)$, the
information-decoding rate profile $\rho \mapsto g((1-\rho)S / ((1-\rho)N + N_p))$ including its
concavity in $\rho$, the classical total received power $a$, the non-linear logistic RF-to-DC
rectifier model $\psi^{\mathrm{DC}}$, the linear energy-harvesting model $\psi(P) = \eta P$, and
the four decoding-cost families (exponential convex, logarithmic concave, linear, and constant).

## Main declarations

* `Papers.arxiv_2111_06444.macRate`: Gaussian rate $g(x) = \frac{1}{2}\log_2(1 + x)$ with
  monotonicity, continuity, exponential inverse, and additive-multiplicative API.
* `Papers.arxiv_2111_06444.swiptIdRate`: power-split ID rate
  $\rho \mapsto g((1 - \rho) S / ((1 - \rho) N + N_p))$ with monotonicity, continuity, and
  concavity `Papers.arxiv_2111_06444.concaveOn_swiptIdRate_Icc`.
* `Papers.arxiv_2111_06444.swiptTotalPower`, `Papers.arxiv_2111_06444.swiptLogistic`,
  `Papers.arxiv_2111_06444.swiptTheta`, `Papers.arxiv_2111_06444.swiptRectifierDC`,
  `Papers.arxiv_2111_06444.swiptHarvestedPower`: total received power and non-linear rectifier
  model.
* `Papers.arxiv_2111_06444.linearEH`, `Papers.arxiv_2111_06444.expCost`,
  `Papers.arxiv_2111_06444.expCostInv`, `Papers.arxiv_2111_06444.concaveCost`,
  `Papers.arxiv_2111_06444.linearCost`, `Papers.arxiv_2111_06444.constCost`: linear EH model
  and decoding cost functions with monotonicity, continuity, and inverse identities.

## Source correspondence

* Section II-A, equations (1)–(5) and Remark 1: `swiptTotalPower`, `swiptLogistic`, `swiptTheta`,
  `swiptRectifierDC`, `swiptHarvestedPower`, `linearEH`.
* Section II-B, Remark 4 and Section IV, Fig. 3: `expCost`, `expCostInv`, `concaveCost`,
  `linearCost`, `constCost`.

## Formalization Notes

* None in Section II-A.
-/

public noncomputable section

namespace Papers.arxiv_2111_06444

/-! ### Gaussian MAC Rate Function and Power-Split Information-Decoding Rate -/

/-- The Gaussian MAC rate function $g(x) = \frac{1}{2} \log_2(1 + x)$ in bits per channel use. -/
def macRate (x : ℝ) : ℝ := (1 / 2) * Real.logb 2 (1 + x)

/-- Definitional expansion of `macRate`. -/
theorem macRate_def (x : ℝ) : macRate x = (1 / 2) * Real.logb 2 (1 + x) := by rfl

@[simp]
theorem macRate_zero : macRate 0 = 0 := by simp [macRate]

/-- Non-negativity of `macRate` on $[0, \infty)$. -/
theorem macRate_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ macRate x := by
  rw [macRate_def]
  positivity [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (by linarith : 1 ≤ 1 + x)]

/-- Strict positivity of `macRate` on $(0, \infty)$. -/
theorem macRate_pos {x : ℝ} (hx : 0 < x) : 0 < macRate x := by
  rw [macRate_def]
  have hlog : 0 < Real.logb 2 (1 + x) :=
    Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by linarith : 1 < 1 + x)
  linarith

/-- Strict monotonicity of `macRate` on $(-1, \infty)$. -/
theorem macRate_strictMonoOn_Ioi : StrictMonoOn macRate (Set.Ioi (-1)) := by
  intro x hx y hy hxy
  rw [Set.mem_Ioi] at hx hy
  rw [macRate_def, macRate_def]
  have hlog : Real.logb 2 (1 + x) < Real.logb 2 (1 + y) :=
    (Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 2))
      (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) (by linarith)
  linarith

/-- Strict monotonicity of `macRate` on $[0, \infty)$. -/
theorem macRate_strictMonoOn_Ici : StrictMonoOn macRate (Set.Ici 0) :=
  macRate_strictMonoOn_Ioi.mono fun _ hx ↦ Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx])

/-- Strict order equivalence for `macRate` on $(-1, \infty)$. -/
theorem macRate_lt_macRate_iff {x y : ℝ} (hx : -1 < x) (hy : -1 < y) :
    macRate x < macRate y ↔ x < y :=
  macRate_strictMonoOn_Ioi.lt_iff_lt (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy)

/-- Non-strict order equivalence for `macRate` on $(-1, \infty)$. -/
theorem macRate_le_macRate_iff {x y : ℝ} (hx : -1 < x) (hy : -1 < y) :
    macRate x ≤ macRate y ↔ x ≤ y :=
  macRate_strictMonoOn_Ioi.le_iff_le (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy)

/-- Injectivity equivalence for `macRate` on $(-1, \infty)$. -/
theorem macRate_eq_macRate_iff {x y : ℝ} (hx : -1 < x) (hy : -1 < y) :
    macRate x = macRate y ↔ x = y :=
  macRate_strictMonoOn_Ioi.eq_iff_eq (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy)

/-- If $x \ge 0$ and `macRate x = 0`, then $x = 0$. -/
theorem macRate_eq_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x) (h : macRate x = 0) : x = 0 := by
  have h0 : macRate x = macRate 0 := by rw [h, macRate_zero]
  exact (macRate_eq_macRate_iff (by linarith) (by norm_num)).mp h0

/-- Pointwise continuity of `macRate` on $(-1, \infty)$. -/
theorem continuousAt_macRate {x : ℝ} (hx : -1 < x) : ContinuousAt macRate x := by
  rw [show macRate = fun t ↦ (1 / 2 : ℝ) * (Real.log (1 + t) / Real.log 2) from
    funext fun t ↦ by rw [macRate_def, Real.logb]]
  refine ContinuousAt.mul continuousAt_const
    (ContinuousAt.div ?_ continuousAt_const
      (Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)))
  exact (Real.continuousAt_log (by linarith)).comp (continuousAt_const.add continuousAt_id)

/-- Continuity of `macRate` on $(-1, \infty)$. -/
theorem continuousOn_macRate_Ioi : ContinuousOn macRate (Set.Ioi (-1)) :=
  fun _ hx ↦ (continuousAt_macRate (Set.mem_Ioi.mp hx)).continuousWithinAt

/-- Continuity of `macRate` on $[0, \infty)$. -/
theorem continuousOn_macRate_Ici : ContinuousOn macRate (Set.Ici 0) :=
  continuousOn_macRate_Ioi.mono fun _ hx ↦ Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx])

/-- Exponential inverse identity $2^{2 g(x)} = 1 + x$ for $x > -1$. -/
theorem rpow_two_mul_macRate {x : ℝ} (hx : -1 < x) : (2 : ℝ) ^ (2 * macRate x) = 1 + x := by
  rw [macRate_def]
  have h2 : 2 * (1 / 2 * Real.logb 2 (1 + x)) = Real.logb 2 (1 + x) := by ring
  rw [h2, Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]

/-- Logarithmic inverse identity $g(2^{2 R} - 1) = R$. -/
@[simp]
theorem macRate_rpow_two_sub_one (R : ℝ) : macRate ((2 : ℝ) ^ (2 * R) - 1) = R := by
  rw [macRate_def, add_sub_cancel, Real.logb_rpow (by norm_num) (by norm_num)]
  ring

/-- Additive-multiplicative identity $g(u) + g(v) = g(u + v + u v)$ for $u, v > -1$. -/
theorem macRate_add {u v : ℝ} (hu : -1 < u) (hv : -1 < v) :
    macRate u + macRate v = macRate (u + v + u * v) := by
  rw [macRate_def, macRate_def, macRate_def]
  have hprod : (1 + u) * (1 + v) = 1 + (u + v + u * v) := by ring
  rw [← hprod, Real.logb_mul (by linarith) (by linarith)]
  ring

/-- Concavity of `macRate` on $(-1, \infty)$. -/
theorem concaveOn_macRate_Ioi : ConcaveOn ℝ (Set.Ioi (-1)) macRate := by
  have hderiv : ∀ x ∈ Set.Ioi (-1 : ℝ),
      HasDerivAt macRate (1 / (2 * Real.log 2 * (1 + x))) x := fun x hx ↦ by
    have hxpos : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := (hasDerivAt_id x).const_add 1
    have hlog := (Real.hasDerivAt_log (ne_of_gt hxpos)).comp x h1
    have hmul : HasDerivAt (fun t ↦ (1 / (2 * Real.log 2)) * Real.log (1 + t))
        ((1 / (2 * Real.log 2)) * ((1 + x)⁻¹ * 1)) x := hlog.const_mul _
    have hfn : (fun t ↦ (1 / (2 * Real.log 2)) * Real.log (1 + t)) = macRate := by
      ext t; rw [macRate_def, Real.logb]; ring
    rw [hfn] at hmul
    convert hmul using 1
    have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
    field_simp [hlog2, ne_of_gt hxpos]
  have hdiff : DifferentiableOn ℝ macRate (interior (Set.Ioi (-1 : ℝ))) := fun x hx ↦
    (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Ioi _) continuousOn_macRate_Ioi hdiff ?_
  intro x hx y hy hxy
  rw [interior_Ioi] at hx hy
  rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx1 : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
  have hy1 : 0 < 1 + y := by linarith [Set.mem_Ioi.mp hy]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)

/-- Information-decoding rate profile $\rho \mapsto g((1 - \rho) S / ((1 - \rho) N + N_p))$ as a
function of the power-splitting factor $\rho$. -/
def swiptIdRate (S N Np ρ : ℝ) : ℝ :=
  macRate ((1 - ρ) * S / ((1 - ρ) * N + Np))

/-- Definitional expansion of `swiptIdRate`. -/
theorem swiptIdRate_def (S N Np ρ : ℝ) :
    swiptIdRate S N Np ρ = macRate ((1 - ρ) * S / ((1 - ρ) * N + Np)) := by rfl

@[simp]
theorem swiptIdRate_one (S N Np : ℝ) : swiptIdRate S N Np 1 = 0 := by simp [swiptIdRate]

/-- Non-negativity of `swiptIdRate` when $S \ge 0$, $N \ge 0$, $N_p > 0$, and $\rho \le 1$. -/
theorem swiptIdRate_nonneg {S N Np ρ : ℝ} (hS : 0 ≤ S) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hρ1 : ρ ≤ 1) : 0 ≤ swiptIdRate S N Np ρ := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  rw [swiptIdRate_def]
  exact macRate_nonneg (div_nonneg (mul_nonneg h1ρ hS) (by positivity))

/-- Strict positivity of `swiptIdRate` when $S > 0$, $N \ge 0$, $N_p > 0$, and $\rho < 1$. -/
theorem swiptIdRate_pos {S N Np ρ : ℝ} (hS : 0 < S) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hρ1 : ρ < 1) : 0 < swiptIdRate S N Np ρ := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  rw [swiptIdRate_def]
  exact macRate_pos (div_pos (mul_pos h1ρ hS) (by positivity))

/-- Strict decrease of `swiptIdRate` in $\rho \le 1$ when $S > 0$, $N \ge 0$, and $N_p > 0$. -/
theorem swiptIdRate_lt_of_rho_lt {S N Np ρ1 ρ2 : ℝ} (hS : 0 < S) (hN : 0 ≤ N) (hNp : 0 < Np)
    (hρ2 : ρ2 ≤ 1) (hlt : ρ1 < ρ2) : swiptIdRate S N Np ρ2 < swiptIdRate S N Np ρ1 := by
  rw [swiptIdRate_def, swiptIdRate_def]
  have h1ρ2 : 0 ≤ 1 - ρ2 := sub_nonneg.mpr hρ2
  have h1ρ1 : 0 ≤ 1 - ρ1 := by linarith
  have hd2 : 0 < (1 - ρ2) * N + Np := by positivity
  have hd1 : 0 < (1 - ρ1) * N + Np := by positivity
  have hsnr2 := div_nonneg (mul_nonneg h1ρ2 (le_of_lt hS)) (le_of_lt hd2)
  have hsnr1 := div_nonneg (mul_nonneg h1ρ1 (le_of_lt hS)) (le_of_lt hd1)
  refine (macRate_lt_macRate_iff (by linarith) (by linarith)).mpr ?_
  rw [div_lt_div_iff₀ hd2 hd1]
  have hdiff : (1 - ρ1) * S * ((1 - ρ2) * N + Np) - (1 - ρ2) * S * ((1 - ρ1) * N + Np) =
      S * (ρ2 - ρ1) * Np := by ring
  linarith [mul_pos (mul_pos hS (by linarith : 0 < ρ2 - ρ1)) hNp]

/-- Strict anti-monotonicity of `swiptIdRate` on $[0, 1]$ when $S > 0$, $N \ge 0$, $N_p > 0$. -/
theorem swiptIdRate_strictAntiOn_Icc {S N Np : ℝ} (hS : 0 < S) (hN : 0 ≤ N) (hNp : 0 < Np) :
    StrictAntiOn (swiptIdRate S N Np) (Set.Icc 0 1) :=
  fun _ _ _ hρ2 hlt ↦ swiptIdRate_lt_of_rho_lt hS hN hNp hρ2.2 hlt

/-- Continuity of `swiptIdRate` on $(-\infty, 1]$ when $S \ge 0$, $N \ge 0$, and $N_p > 0$. -/
theorem continuousOn_swiptIdRate_Iic {S N Np : ℝ} (hS : 0 ≤ S) (hN : 0 ≤ N) (hNp : 0 < Np) :
    ContinuousOn (swiptIdRate S N Np) (Set.Iic 1) := by
  have hfn : swiptIdRate S N Np =
      fun ρ ↦ macRate ((1 - ρ) * S / ((1 - ρ) * N + Np)) :=
    funext (swiptIdRate_def S N Np)
  rw [hfn]
  refine continuousOn_macRate_Ici.comp (ContinuousOn.div
    ((continuous_const.sub continuous_id).mul continuous_const).continuousOn
    (((continuous_const.sub continuous_id).mul continuous_const).add
      continuous_const).continuousOn
    (fun _ hρ ↦ ne_of_gt (by have := sub_nonneg.mpr (Set.mem_Iic.mp hρ); positivity))) ?_
  exact fun _ hρ ↦ Set.mem_Ici.mpr (div_nonneg
    (mul_nonneg (sub_nonneg.mpr (Set.mem_Iic.mp hρ)) hS)
    (by have := sub_nonneg.mpr (Set.mem_Iic.mp hρ); positivity))

/-- Continuity of `swiptIdRate` on $[0, 1]$ when $S \ge 0$, $N \ge 0$, and $N_p > 0$. -/
theorem continuousOn_swiptIdRate_Icc {S N Np : ℝ} (hS : 0 ≤ S) (hN : 0 ≤ N) (hNp : 0 < Np) :
    ContinuousOn (swiptIdRate S N Np) (Set.Icc 0 1) :=
  (continuousOn_swiptIdRate_Iic hS hN hNp).mono fun _ hρ ↦ Set.mem_Iic.mpr hρ.2

/-- Concavity of `swiptIdRate S N Np` in $\rho$ on $[0, 1]$ whenever $S \ge 0$, $N \ge 0$, and
$N_p > 0$. -/
theorem concaveOn_swiptIdRate_Icc {S N Np : ℝ} (hS : 0 ≤ S) (hN : 0 ≤ N) (hNp : 0 < Np) :
    ConcaveOn ℝ (Set.Icc 0 1) (swiptIdRate S N Np) := by
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have hderiv : ∀ ρ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (swiptIdRate S N Np)
        (-(S * Np) / (2 * Real.log 2 *
          ((1 - ρ) * (S + N) + Np) * ((1 - ρ) * N + Np))) ρ := by
    intro ρ hρ
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
    have hd1 : 0 < (1 - ρ) * N + Np := by positivity
    have hd2 : 0 < (1 - ρ) * (S + N) + Np := by positivity
    have h_lin : HasDerivAt (fun x : ℝ ↦ (1 - x) * S / ((1 - x) * N + Np))
        (-(S * Np) / ((1 - ρ) * N + Np) ^ 2) ρ := by
      have hnum : HasDerivAt (fun x : ℝ ↦ (1 - x) * S) (-S) ρ := by
        simpa using ((hasDerivAt_id ρ).const_sub 1).mul_const S
      have hden : HasDerivAt (fun x : ℝ ↦ (1 - x) * N + Np) (-N) ρ := by
        simpa using (((hasDerivAt_id ρ).const_sub 1).mul_const N).add_const Np
      convert hnum.div hden (ne_of_gt hd1) using 1
      ring
    have harg : 1 + (1 - ρ) * S / ((1 - ρ) * N + Np) =
        ((1 - ρ) * (S + N) + Np) / ((1 - ρ) * N + Np) := by
      field_simp [ne_of_gt hd1]; ring
    have hpos_arg : 0 < 1 + (1 - ρ) * S / ((1 - ρ) * N + Np) := by positivity
    have houter : HasDerivAt macRate
        (1 / (2 * Real.log 2 * (1 + (1 - ρ) * S / ((1 - ρ) * N + Np))))
        ((1 - ρ) * S / ((1 - ρ) * N + Np)) := by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 ((1 - ρ) * S / ((1 - ρ) * N + Np)) :=
        (hasDerivAt_id _).const_add 1
      have hlog := (Real.hasDerivAt_log (ne_of_gt hpos_arg)).comp _ h1
      have hhmul : HasDerivAt (fun y ↦ (1 / (2 * Real.log 2)) * (Real.log ∘ HAdd.hAdd 1) y)
          ((1 / (2 * Real.log 2)) * ((1 + (1 - ρ) * S / ((1 - ρ) * N + Np))⁻¹ * 1))
          ((1 - ρ) * S / ((1 - ρ) * N + Np)) := hlog.const_mul (1 / (2 * Real.log 2))
      have hfn : (fun y ↦ (1 / (2 * Real.log 2)) * (Real.log ∘ HAdd.hAdd 1) y) = macRate := by
        ext t; simp [macRate_def, Real.logb]; ring
      rw [hfn] at hhmul
      convert hhmul using 1
      field_simp [hlog2, ne_of_gt hpos_arg]
    have hcomp := houter.comp ρ h_lin
    have hfn2 : macRate ∘ (fun x : ℝ ↦ (1 - x) * S / ((1 - x) * N + Np)) =
        swiptIdRate S N Np := by
      ext x; simp [swiptIdRate_def]
    rw [hfn2] at hcomp
    convert hcomp using 1
    rw [harg]
    field_simp [hlog2, ne_of_gt hd1, ne_of_gt hd2]
  have hdiff : DifferentiableOn ℝ (swiptIdRate S N Np) (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    exact fun ρ hρ ↦ (hderiv ρ hρ).differentiableAt.differentiableWithinAt
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1)
    (continuousOn_swiptIdRate_Icc hS hN hNp) hdiff ?_
  rw [interior_Icc]
  intro x hx y hy hxy
  rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have h1y : 0 < 1 - y := sub_pos.mpr hy.2
  have hdx1 : 0 < (1 - x) * (S + N) + Np := by positivity
  have hdx2 : 0 < (1 - x) * N + Np := by positivity
  have hdy1 : 0 < (1 - y) * (S + N) + Np := by positivity
  have hdy2 : 0 < (1 - y) * N + Np := by positivity
  have hle1 : (1 - y) * (S + N) + Np ≤ (1 - x) * (S + N) + Np := by
    nlinarith [add_nonneg hS hN]
  have hle2 : (1 - y) * N + Np ≤ (1 - x) * N + Np := by nlinarith
  have hden_le : 2 * Real.log 2 * ((1 - y) * (S + N) + Np) * ((1 - y) * N + Np) ≤
      2 * Real.log 2 * ((1 - x) * (S + N) + Np) * ((1 - x) * N + Np) := by
    have h1 : 0 < 2 * Real.log 2 := by positivity
    have hprod := mul_le_mul hle1 hle2 (le_of_lt hdy2) (le_of_lt hdx1)
    nlinarith
  rw [neg_div, neg_div, neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (mul_nonneg hS (le_of_lt hNp)) (by positivity) hden_le

/-! ### Classical PS-SWIPT Total Power and Non-Linear / Linear Energy-Harvesting Models -/

/-- Total received RF signal plus noise power $a = h_1^2 P_1 + h_2^2 P_2 + N$ at the
destination. -/
def swiptTotalPower (h1 h2 P1 P2 N : ℝ) : ℝ := h1 ^ 2 * P1 + h2 ^ 2 * P2 + N

/-- Definitional expansion of `swiptTotalPower`. -/
theorem swiptTotalPower_def (h1 h2 P1 P2 N : ℝ) :
    swiptTotalPower h1 h2 P1 P2 N = h1 ^ 2 * P1 + h2 ^ 2 * P2 + N := by rfl

/-- Non-negativity of `swiptTotalPower` when $P_1, P_2, N \ge 0$. -/
theorem swiptTotalPower_nonneg {h1 h2 P1 P2 N : ℝ}
    (hP1 : 0 ≤ P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) :
    0 ≤ swiptTotalPower h1 h2 P1 P2 N := by
  rw [swiptTotalPower_def]; positivity

/-- Strict positivity of `swiptTotalPower` when $h_1 > 0$, $P_1 > 0$, and $P_2, N \ge 0$. -/
theorem swiptTotalPower_pos {h1 h2 P1 P2 N : ℝ}
    (hh1 : 0 < h1) (hP1 : 0 < P1) (hP2 : 0 ≤ P2) (hN : 0 ≤ N) :
    0 < swiptTotalPower h1 h2 P1 P2 N := by
  rw [swiptTotalPower_def]
  have h1_pos : 0 < h1 ^ 2 * P1 := mul_pos (sq_pos_of_pos hh1) hP1
  linarith [show 0 ≤ h2 ^ 2 * P2 by positivity]

/-- Identity $a - N = h_1^2 P_1 + h_2^2 P_2$ relating total power and signal power. -/
theorem swiptTotalPower_sub_noise (h1 h2 P1 P2 N : ℝ) :
    swiptTotalPower h1 h2 P1 P2 N - N = h1 ^ 2 * P1 + h2 ^ 2 * P2 := by
  rw [swiptTotalPower_def]; ring

/-- Non-linear EH logistic function $\Psi(P_{\mathrm{in}}) = P_{\max}^{\mathrm{DC}} /
(1 + \exp(-q_1 (P_{\mathrm{in}} - q_2)))$. -/
def swiptLogistic (PmaxDC q1 q2 Pin : ℝ) : ℝ :=
  PmaxDC / (1 + Real.exp (-q1 * (Pin - q2)))

/-- Definitional expansion of `swiptLogistic`. -/
theorem swiptLogistic_def (PmaxDC q1 q2 Pin : ℝ) :
    swiptLogistic PmaxDC q1 q2 Pin = PmaxDC / (1 + Real.exp (-q1 * (Pin - q2))) := by rfl

/-- Strict positivity of `swiptLogistic` when $P_{\max}^{\mathrm{DC}} > 0$. -/
theorem swiptLogistic_pos {PmaxDC q1 q2 Pin : ℝ} (hP : 0 < PmaxDC) :
    0 < swiptLogistic PmaxDC q1 q2 Pin := by
  rw [swiptLogistic_def]
  exact div_pos hP (by linarith [Real.exp_pos (-q1 * (Pin - q2))])

/-- Strict upper bound $\Psi(P_{\mathrm{in}}) < P_{\max}^{\mathrm{DC}}$ when
$P_{\max}^{\mathrm{DC}} > 0$. -/
theorem swiptLogistic_lt_PmaxDC {PmaxDC q1 q2 Pin : ℝ} (hP : 0 < PmaxDC) :
    swiptLogistic PmaxDC q1 q2 Pin < PmaxDC := by
  rw [swiptLogistic_def]
  exact div_lt_self hP (by linarith [Real.exp_pos (-q1 * (Pin - q2))])

/-- Strict monotonicity of `swiptLogistic` when $P_{\max}^{\mathrm{DC}}, q_1 > 0$. -/
theorem swiptLogistic_strictMono {PmaxDC q1 : ℝ} (hP : 0 < PmaxDC) (hq1 : 0 < q1) (q2 : ℝ) :
    StrictMono (swiptLogistic PmaxDC q1 q2) := by
  intro x y hxy
  rw [swiptLogistic_def, swiptLogistic_def]
  have hexp : Real.exp (-q1 * (y - q2)) < Real.exp (-q1 * (x - q2)) := by
    rw [Real.exp_lt_exp]; nlinarith
  exact div_lt_div_of_pos_left hP (by linarith [Real.exp_pos (-q1 * (y - q2))]) (by linarith)

/-- Monotonicity of `swiptLogistic` when $P_{\max}^{\mathrm{DC}}, q_1 \ge 0$. -/
theorem swiptLogistic_monotone {PmaxDC q1 : ℝ} (hP : 0 ≤ PmaxDC) (hq1 : 0 ≤ q1) (q2 : ℝ) :
    Monotone (swiptLogistic PmaxDC q1 q2) := by
  intro x y hxy
  rw [swiptLogistic_def, swiptLogistic_def]
  have hexp : Real.exp (-q1 * (y - q2)) ≤ Real.exp (-q1 * (x - q2)) := by
    rw [Real.exp_le_exp]; nlinarith
  exact div_le_div_of_nonneg_left hP (by linarith [Real.exp_pos (-q1 * (y - q2))]) (by linarith)

/-- Continuity of `swiptLogistic` in $P_{\mathrm{in}}$. -/
theorem continuous_swiptLogistic (PmaxDC q1 q2 : ℝ) :
    Continuous (swiptLogistic PmaxDC q1 q2) := by
  rw [show swiptLogistic PmaxDC q1 q2 =
      fun Pin ↦ PmaxDC / (1 + Real.exp (-q1 * (Pin - q2))) from
    funext (swiptLogistic_def PmaxDC q1 q2)]
  exact continuous_const.div (continuous_const.add (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const))))
    (fun x ↦ ne_of_gt (by linarith [Real.exp_pos (-q1 * (x - q2))]))

/-- Zero-input rectifier offset parameter $\theta = (1 + e^{q_1 q_2})^{-1}$. -/
def swiptTheta (q1 q2 : ℝ) : ℝ := (1 + Real.exp (q1 * q2))⁻¹

/-- Definitional expansion of `swiptTheta`. -/
theorem swiptTheta_def (q1 q2 : ℝ) : swiptTheta q1 q2 = (1 + Real.exp (q1 * q2))⁻¹ := by rfl

/-- Strict positivity of $\theta = (1 + e^{q_1 q_2})^{-1}$. -/
theorem swiptTheta_pos (q1 q2 : ℝ) : 0 < swiptTheta q1 q2 := by
  rw [swiptTheta_def]; exact inv_pos.mpr (by linarith [Real.exp_pos (q1 * q2)])

/-- Upper bound $\theta = (1 + e^{q_1 q_2})^{-1} < 1$. -/
theorem swiptTheta_lt_one (q1 q2 : ℝ) : swiptTheta q1 q2 < 1 := by
  rw [swiptTheta_def]; exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (q1 * q2)])

/-- Strict positivity of $1 - \theta$. -/
theorem one_sub_swiptTheta_pos (q1 q2 : ℝ) : 0 < 1 - swiptTheta q1 q2 :=
  sub_pos.mpr (swiptTheta_lt_one q1 q2)

/-- Zero-input evaluation $\Psi(0) = P_{\max}^{\mathrm{DC}} \theta$ of the logistic function. -/
theorem swiptLogistic_zero (PmaxDC q1 q2 : ℝ) :
    swiptLogistic PmaxDC q1 q2 0 = PmaxDC * swiptTheta q1 q2 := by
  rw [swiptLogistic_def, swiptTheta_def, div_eq_mul_inv, show -q1 * (0 - q2) = q1 * q2 by ring]

/-- Zero-crossing non-linear rectifier DC output power
$\psi^{\mathrm{DC}}(P_{\mathrm{in}}) = (\Psi(P_{\mathrm{in}}) - P_{\max}^{\mathrm{DC}} \theta) /
(1 - \theta)$. -/
def swiptRectifierDC (PmaxDC q1 q2 Pin : ℝ) : ℝ :=
  (swiptLogistic PmaxDC q1 q2 Pin - PmaxDC * swiptTheta q1 q2) / (1 - swiptTheta q1 q2)

/-- Definitional expansion of `swiptRectifierDC`. -/
theorem swiptRectifierDC_def (PmaxDC q1 q2 Pin : ℝ) :
    swiptRectifierDC PmaxDC q1 q2 Pin =
      (swiptLogistic PmaxDC q1 q2 Pin - PmaxDC * swiptTheta q1 q2) /
        (1 - swiptTheta q1 q2) := by rfl

@[simp]
theorem swiptRectifierDC_zero (PmaxDC q1 q2 : ℝ) : swiptRectifierDC PmaxDC q1 q2 0 = 0 := by
  rw [swiptRectifierDC_def, swiptLogistic_zero, sub_self, zero_div]

/-- Strict monotonicity of `swiptRectifierDC` when $P_{\max}^{\mathrm{DC}} > 0$ and $q_1 > 0$. -/
theorem swiptRectifierDC_strictMono {PmaxDC q1 : ℝ}
    (hP : 0 < PmaxDC) (hq1 : 0 < q1) (q2 : ℝ) :
    StrictMono (swiptRectifierDC PmaxDC q1 q2) := by
  intro x y hxy
  rw [swiptRectifierDC_def, swiptRectifierDC_def]
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (swiptLogistic_strictMono hP hq1 q2 hxy) _) (one_sub_swiptTheta_pos q1 q2)

/-- Strict monotonicity of `swiptRectifierDC` on $[0, \infty)$ for
$P_{\max}^{\mathrm{DC}}, q_1 > 0$. -/
theorem swiptRectifierDC_strictMonoOn_Ici {PmaxDC q1 : ℝ}
    (hP : 0 < PmaxDC) (hq1 : 0 < q1) (q2 : ℝ) :
    StrictMonoOn (swiptRectifierDC PmaxDC q1 q2) (Set.Ici 0) :=
  (swiptRectifierDC_strictMono hP hq1 q2).strictMonoOn _

/-- Non-negativity of `swiptRectifierDC` on $[0, \infty)$. -/
theorem swiptRectifierDC_nonneg {PmaxDC q1 q2 Pin : ℝ}
    (hP : 0 ≤ PmaxDC) (hq1 : 0 ≤ q1) (hPin : 0 ≤ Pin) :
    0 ≤ swiptRectifierDC PmaxDC q1 q2 Pin := by
  rw [swiptRectifierDC_def, ← swiptLogistic_zero]
  exact div_nonneg (sub_nonneg.mpr (swiptLogistic_monotone hP hq1 q2 hPin))
    (le_of_lt (one_sub_swiptTheta_pos q1 q2))

/-- Strict positivity of `swiptRectifierDC` for
$P_{\mathrm{in}}, P_{\max}^{\mathrm{DC}}, q_1 > 0$. -/
theorem swiptRectifierDC_pos {PmaxDC q1 q2 Pin : ℝ}
    (hP : 0 < PmaxDC) (hq1 : 0 < q1) (hPin : 0 < Pin) :
    0 < swiptRectifierDC PmaxDC q1 q2 Pin := by
  rw [← swiptRectifierDC_zero PmaxDC q1 q2]
  exact swiptRectifierDC_strictMono hP hq1 q2 hPin

/-- Strict upper bound $\psi^{\mathrm{DC}}(P_{\mathrm{in}}) < P_{\max}^{\mathrm{DC}}$ when
$P_{\max}^{\mathrm{DC}} > 0$. -/
theorem swiptRectifierDC_lt_PmaxDC {PmaxDC q1 q2 Pin : ℝ} (hP : 0 < PmaxDC) :
    swiptRectifierDC PmaxDC q1 q2 Pin < PmaxDC := by
  rw [swiptRectifierDC_def, div_lt_iff₀ (one_sub_swiptTheta_pos q1 q2)]
  linarith [swiptLogistic_lt_PmaxDC (q1 := q1) (q2 := q2) (Pin := Pin) hP]

/-- Continuity of `swiptRectifierDC`. -/
theorem continuous_swiptRectifierDC (PmaxDC q1 q2 : ℝ) :
    Continuous (swiptRectifierDC PmaxDC q1 q2) := by
  rw [show swiptRectifierDC PmaxDC q1 q2 =
      fun Pin ↦ (swiptLogistic PmaxDC q1 q2 Pin - PmaxDC * swiptTheta q1 q2) /
        (1 - swiptTheta q1 q2) from funext (swiptRectifierDC_def PmaxDC q1 q2)]
  exact ((continuous_swiptLogistic PmaxDC q1 q2).sub continuous_const).div_const _

/-- Continuity of `swiptRectifierDC` on $[0, \infty)$. -/
theorem continuousOn_swiptRectifierDC_Ici (PmaxDC q1 q2 : ℝ) :
    ContinuousOn (swiptRectifierDC PmaxDC q1 q2) (Set.Ici 0) :=
  (continuous_swiptRectifierDC PmaxDC q1 q2).continuousOn

/-- Harvested DC power $P_{\mathrm{EH}} = \psi(\rho (h_1^2 P_1 + h_2^2 P_2 + N))$ at the
destination. -/
def swiptHarvestedPower (ψ : ℝ → ℝ) (h1 h2 P1 P2 N ρ : ℝ) : ℝ :=
  ψ (ρ * swiptTotalPower h1 h2 P1 P2 N)

/-- Definitional expansion of `swiptHarvestedPower`. -/
theorem swiptHarvestedPower_def (ψ : ℝ → ℝ) (h1 h2 P1 P2 N ρ : ℝ) :
    swiptHarvestedPower ψ h1 h2 P1 P2 N ρ = ψ (ρ * swiptTotalPower h1 h2 P1 P2 N) := by rfl

@[simp]
theorem swiptHarvestedPower_rho_zero (ψ : ℝ → ℝ) (h1 h2 P1 P2 N : ℝ) :
    swiptHarvestedPower ψ h1 h2 P1 P2 N 0 = ψ 0 := by simp [swiptHarvestedPower]

/-- Linear energy-harvesting conversion model $\psi(P_{\mathrm{in}}) = \eta P_{\mathrm{in}}$. -/
def linearEH (η Pin : ℝ) : ℝ := η * Pin

/-- Definitional expansion of `linearEH`. -/
theorem linearEH_def (η Pin : ℝ) : linearEH η Pin = η * Pin := by rfl

@[simp]
theorem linearEH_zero (η : ℝ) : linearEH η 0 = 0 := by simp [linearEH]

/-- Non-negativity of `linearEH` on $[0, \infty)$ when $\eta \ge 0$. -/
theorem linearEH_nonneg {η Pin : ℝ} (hη : 0 ≤ η) (hPin : 0 ≤ Pin) : 0 ≤ linearEH η Pin := by
  rw [linearEH_def]; exact mul_nonneg hη hPin

/-- Energy conservation bound $\eta P_{\mathrm{in}} \le P_{\mathrm{in}}$ for $\eta \le 1$ and
$P_{\mathrm{in}} \ge 0$. -/
theorem linearEH_le_self {η Pin : ℝ} (hη : η ≤ 1) (hPin : 0 ≤ Pin) :
    linearEH η Pin ≤ Pin := by
  rw [linearEH_def]; nlinarith

/-- Strict monotonicity of `linearEH η` on $[0, \infty)$ when $\eta > 0$. -/
theorem linearEH_strictMonoOn_Ici {η : ℝ} (hη : 0 < η) :
    StrictMonoOn (linearEH η) (Set.Ici 0) :=
  fun _ _ _ _ hxy ↦ by rw [linearEH_def, linearEH_def]; exact mul_lt_mul_of_pos_left hxy hη

/-- Continuity of `linearEH η` on $[0, \infty)$. -/
theorem continuousOn_linearEH_Ici (η : ℝ) : ContinuousOn (linearEH η) (Set.Ici 0) := by
  rw [show linearEH η = fun Pin ↦ η * Pin from funext (linearEH_def η)]
  exact (continuous_const.mul continuous_id).continuousOn

/-! ### Decoding Cost Functions: Convex, Concave, Linear, and Constant -/

/-- Exponential convex decoding cost $\varphi(R) = \beta (2^{2 R} - 1)$. -/
def expCost (β R : ℝ) : ℝ := β * ((2 : ℝ) ^ (2 * R) - 1)

/-- Definitional expansion of `expCost`. -/
theorem expCost_def (β R : ℝ) : expCost β R = β * ((2 : ℝ) ^ (2 * R) - 1) := by rfl

@[simp]
theorem expCost_zero (β : ℝ) : expCost β 0 = 0 := by simp [expCost]

@[simp]
theorem expCost_macRate {β x : ℝ} (hx : -1 < x) : expCost β (macRate x) = β * x := by
  rw [expCost_def, rpow_two_mul_macRate hx]; ring

/-- Strict monotonicity of `expCost β` when $\beta > 0$. -/
theorem expCost_strictMono {β : ℝ} (hβ : 0 < β) : StrictMono (expCost β) := by
  intro x y hxy
  rw [expCost_def, expCost_def]
  have hrpow : (2 : ℝ) ^ (2 * x) < (2 : ℝ) ^ (2 * y) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  exact mul_lt_mul_of_pos_left (by linarith) hβ

/-- Continuity of `expCost β`. -/
theorem continuous_expCost (β : ℝ) : Continuous (expCost β) := by
  rw [show expCost β = fun R ↦ β * ((2 : ℝ) ^ (2 * R) - 1) from funext (expCost_def β)]
  exact continuous_const.mul ((Continuous.rpow continuous_const
    (continuous_const.mul continuous_id) (fun _ ↦ Or.inl (by norm_num))).sub continuous_const)

/-- Inverse of the exponential decoding cost function $\varphi^{-1}(P) = g(P / \beta)$. -/
def expCostInv (β P : ℝ) : ℝ := macRate (P / β)

/-- Definitional expansion of `expCostInv`. -/
theorem expCostInv_def (β P : ℝ) : expCostInv β P = macRate (P / β) := by rfl

@[simp]
theorem expCostInv_zero (β : ℝ) : expCostInv β 0 = 0 := by simp [expCostInv]

/-- Strict monotonicity of `expCostInv β` on $[0, \infty)$ when $\beta > 0$. -/
theorem expCostInv_strictMonoOn_Ici {β : ℝ} (hβ : 0 < β) :
    StrictMonoOn (expCostInv β) (Set.Ici 0) := by
  intro x hx y hy hxy
  rw [expCostInv_def, expCostInv_def]
  exact macRate_strictMonoOn_Ici
    (Set.mem_Ici.mpr (div_nonneg (Set.mem_Ici.mp hx) (le_of_lt hβ)))
    (Set.mem_Ici.mpr (div_nonneg (Set.mem_Ici.mp hy) (le_of_lt hβ)))
    (div_lt_div_of_pos_right hxy hβ)

/-- Continuity of `expCostInv β` on $[0, \infty)$ when $\beta > 0$. -/
theorem continuousOn_expCostInv_Ici {β : ℝ} (hβ : 0 < β) :
    ContinuousOn (expCostInv β) (Set.Ici 0) := by
  rw [show expCostInv β = fun P ↦ macRate (P / β) from funext (expCostInv_def β)]
  exact continuousOn_macRate_Ici.comp (continuous_id.div_const β).continuousOn
    (fun _ hx ↦ Set.mem_Ici.mpr (div_nonneg (Set.mem_Ici.mp hx) (le_of_lt hβ)))

/-- Right-inverse identity $\varphi(\varphi^{-1}(P)) = P$ for `expCost` and `expCostInv` on
$[0, \infty)$ when $\beta > 0$. -/
theorem expCost_expCostInv {β P : ℝ} (hβ : 0 < β) (hP : 0 ≤ P) :
    expCost β (expCostInv β P) = P := by
  rw [expCostInv_def, expCost_macRate (by linarith [div_nonneg hP (le_of_lt hβ)]),
    mul_div_cancel₀ _ (ne_of_gt hβ)]

/-- Left-inverse identity $\varphi^{-1}(\varphi(R)) = R$ for `expCost` and `expCostInv` when
$\beta > 0$. -/
theorem expCostInv_expCost {β R : ℝ} (hβ : 0 < β) :
    expCostInv β (expCost β R) = R := by
  rw [expCostInv_def, expCost_def, mul_div_cancel_left₀ _ (ne_of_gt hβ), macRate_rpow_two_sub_one]

/-- Concave decoding cost function $\varphi(R) = \beta \log_2(2 R + 1)$. -/
def concaveCost (β R : ℝ) : ℝ := β * Real.logb 2 (2 * R + 1)

/-- Definitional expansion of `concaveCost`. -/
theorem concaveCost_def (β R : ℝ) : concaveCost β R = β * Real.logb 2 (2 * R + 1) := by rfl

@[simp]
theorem concaveCost_zero (β : ℝ) : concaveCost β 0 = 0 := by simp [concaveCost]

/-- Linear decoding cost function $\varphi(R) = \beta (2 R)$. -/
def linearCost (β R : ℝ) : ℝ := β * (2 * R)

/-- Definitional expansion of `linearCost`. -/
theorem linearCost_def (β R : ℝ) : linearCost β R = β * (2 * R) := by rfl

@[simp]
theorem linearCost_zero (β : ℝ) : linearCost β 0 = 0 := by simp [linearCost]

/-- Constant decoding cost function $\varphi(R) = \varphi_0$. -/
def constCost (φ0 _ : ℝ) : ℝ := φ0

/-- Definitional expansion of `constCost`. -/
theorem constCost_def (φ0 R : ℝ) : constCost φ0 R = φ0 := by rfl

end Papers.arxiv_2111_06444
