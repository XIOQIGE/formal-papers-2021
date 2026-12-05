module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Yu. Morozov, Oleg Kuzenkov, Simran
   K. Sandhu, "Global Optimisation in Hilbert Spaces using the Survival of the Fittest
   Algorithm", arXiv:2101.01485, https://arxiv.org/abs/2101.01485. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01485.HilbertBox
public import Papers.arxiv_2101_01485.DVMModels

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Kernel.WithDensity

/-!
# Infinite-Dimensional SoFA Markov Process on $\ell^2$

This module constructs the genuine infinite-dimensional Survival of the Fittest Algorithm (SoFA)
stochastic optimisation process on the Hilbert parallelepiped $\Pi(a, c) \subset \ell^2$,
formalized under standard Lean axioms via Ionescu–Tulcea's theorem.

At iteration $k = 0$, the initial candidate $z_0 \in \Pi(a, c)$ is drawn uniformly along the
first coordinate interval $[a_0 - c_0 / 2, a_0 + c_0 / 2]$ and embedded at centre $a$ on all
higher coordinates. At each subsequent step $k \ge 0$, given the history
$u : \mathrm{Finset.Iic}\,k \to \ell^2$, a reference parent $u_i$ is selected with probability
proportional to $J(u_i)^{k+1}$ (restricted to $\Pi(a, c)$ via indicator extension), and the next
iterate $z_{k+1}$ is sampled from the truncated Gaussian mutation measure in the
$(k + 2)$-dimensional coordinate projection $\Pi_{k+2}(a, c)$ with base $k + 2$ and exponent
$f(r) = -r^2 / (2 \|c\|^2)$, then embedded back into $\Pi(a, c)$.

## Main declarations

* `Papers.arxiv_2101_01485.measurable_indicator_hilbertCube_of_continuousOn`: Borel
  measurability of `(hilbertCube a c).indicator J` whenever `J` is continuous on `hilbertCube a c`.
* `Papers.arxiv_2101_01485.gaussWeight`,
  `Papers.arxiv_2101_01485.gaussNormConst`,
  `Papers.arxiv_2101_01485.gaussCoordMeasure`: one-dimensional truncated Gaussian coordinate
  density and probability measure on `(lo, hi]`, with continuity, measurability, and interval
  mass ratio formulas.
* `Papers.arxiv_2101_01485.gaussBoxMeasure`,
  `Papers.arxiv_2101_01485.gaussBoxMeasure_pi_Icc_eq_prod`,
  `Papers.arxiv_2101_01485.gaussBoxMeasure_eq_jointWithDensity`: finite-dimensional product
  Gaussian box measure and exact identity with the normalized joint density proportional to
  `base ^ auxExponent ‖c‖ ‖embedBox a m y - zbar‖`.
* `Papers.arxiv_2101_01485.sofaMutationMeasure`,
  `Papers.arxiv_2101_01485.sofaMutationMeasure_box_eq_prod`,
  `Papers.arxiv_2101_01485.sofaInitialMeasure`: pushforward mutation and initialization
  probability measures supported on `hilbertCube a c`, together with cylinder mass formulas.
* `Papers.arxiv_2101_01485.sofaStepKernel`,
  `Papers.arxiv_2101_01485.sofaLaw`,
  `Papers.arxiv_2101_01485.ae_mem_hilbertCube_sofaLaw`: fitness-weighted Markov transition
  kernel, Ionescu–Tulcea trajectory probability law on `ℕ → Ell2`, and almost-sure feasibility
  of all iterates in `hilbertCube a c`.

## Source correspondence

* Section 2.1 (, Steps 1–5 and eq. ):
  `sofaInitialMeasure`, `gaussWeight`, `gaussNormConst`, `gaussCoordMeasure`, `gaussBoxMeasure`,
  `gaussBoxMeasure_eq_jointWithDensity`, `sofaMutationMeasure`, `sofaStepKernel`, `sofaLaw`.
* Section 3.1 (, product factorization of $P_{k+1}(\omega)$):
  `gaussCoordMeasure_Icc_eq_div`, `gaussBoxMeasure_pi_Icc_eq_prod`,
  `sofaMutationMeasure_cylinder_eq_prod`, `sofaMutationMeasure_box_eq_prod`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2101_01485

open scoped Papers.arxiv_2101_01485

/-! ### Borel measurability on the closed Hilbert cube and positive norm -/

/-- If $J : \ell^2 \to \mathbb{R}$ is continuous on the closed Hilbert cube `hilbertCube a c`,
then its indicator extension `(hilbertCube a c).indicator J` is Borel measurable on `Ell2`. -/
theorem measurable_indicator_hilbertCube_of_continuousOn {a c : Ell2} {J : Ell2 → ℝ}
    (hJ : ContinuousOn J (hilbertCube a c)) :
    Measurable ((hilbertCube a c).indicator J) := by
  classical
  have hpw : (hilbertCube a c).indicator J = (hilbertCube a c).piecewise J 0 := by
    ext z
    by_cases hz : z ∈ hilbertCube a c <;> simp [Set.piecewise, hz]
  rw [hpw]
  exact hJ.measurable_piecewise continuous_zero.continuousOn
    (isClosed_hilbertCube a c).measurableSet

/-- If at least one coordinate of $c \in \ell^2$ is strictly positive, then $\|c\| > 0$. -/
theorem norm_pos_of_coord_pos {c : Ell2} {n : ℕ} (hc : 0 < c n) : 0 < ‖c‖ :=
  lt_of_lt_of_le (abs_pos.mpr hc.ne') (abs_apply_le_norm_ell2 c n)

/-! ### One-dimensional truncated Gaussian coordinate measure -/

/-- Unnormalized one-dimensional Gaussian mutation weight
`base ^ auxExponent R (y - center)` centred at `center` with scale `R`. -/
noncomputable def gaussWeight (base R center y : ℝ) : ℝ :=
  base ^ auxExponent R (y - center)

/-- Unfolding lemma for `gaussWeight`. -/
theorem gaussWeight_def (base R center y : ℝ) :
    gaussWeight base R center y = base ^ auxExponent R (y - center) :=
  rfl

/-- Strict positivity of `gaussWeight base R center y` whenever `0 < base`. -/
theorem gaussWeight_pos {base : ℝ} (hbase : 0 < base) (R center y : ℝ) :
    0 < gaussWeight base R center y :=
  Real.rpow_pos_of_pos hbase _

/-- Joint continuity of `(center, y) ↦ gaussWeight base R center y` whenever `0 < base`. -/
theorem continuous_uncurry_gaussWeight {base : ℝ} (hbase : 0 < base) (R : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ gaussWeight base R p.1 p.2) := by
  have hpow : Continuous (fun x : ℝ ↦ base ^ x) :=
    Real.continuous_const_rpow hbase.ne'
  have hexp : Continuous (fun p : ℝ × ℝ ↦ auxExponent R (p.2 - p.1)) := by
    simp_rw [auxExponent_def]
    fun_prop
  exact hpow.comp hexp

/-- Continuity of `y ↦ gaussWeight base R center y` whenever `0 < base`. -/
@[fun_prop]
theorem continuous_gaussWeight {base : ℝ} (hbase : 0 < base) (R center : ℝ) :
    Continuous (gaussWeight base R center) :=
  (continuous_uncurry_gaussWeight hbase R).comp (continuous_const.prodMk continuous_id)

/-- Normalizing constant `(∫ y in lo..hi, gaussWeight base R center y)⁻¹` for the one-dimensional
truncated Gaussian mutation density over `[lo, hi]`. -/
noncomputable def gaussNormConst (base R lo hi center : ℝ) : ℝ :=
  (∫ y in lo..hi, gaussWeight base R center y)⁻¹

/-- Unfolding lemma for `gaussNormConst`. -/
theorem gaussNormConst_def (base R lo hi center : ℝ) :
    gaussNormConst base R lo hi center = (∫ y in lo..hi, gaussWeight base R center y)⁻¹ :=
  rfl

/-- Strict positivity of `∫ y in lo..hi, gaussWeight base R center y` when `0 < base` and
`lo < hi`. -/
theorem integral_gaussWeight_pos {base : ℝ} (hbase : 0 < base) (R : ℝ)
    {lo hi : ℝ} (hlh : lo < hi) (center : ℝ) :
    0 < ∫ y in lo..hi, gaussWeight base R center y :=
  intervalIntegral.integral_pos hlh (continuous_gaussWeight hbase R center).continuousOn
    (fun y _ ↦ (gaussWeight_pos hbase R center y).le)
    ⟨lo, Set.left_mem_Icc.mpr hlh.le, gaussWeight_pos hbase R center lo⟩

/-- Strict positivity of `gaussNormConst base R lo hi center` when `0 < base` and `lo < hi`. -/
theorem gaussNormConst_pos {base : ℝ} (hbase : 0 < base) (R : ℝ)
    {lo hi : ℝ} (hlh : lo < hi) (center : ℝ) :
    0 < gaussNormConst base R lo hi center :=
  inv_pos.mpr (integral_gaussWeight_pos hbase R hlh center)

/-- Continuity of `center ↦ gaussNormConst base R lo hi center` when `0 < base` and
`lo < hi`. -/
theorem continuous_gaussNormConst {base : ℝ} (hbase : 0 < base) (R : ℝ)
    {lo hi : ℝ} (hlh : lo < hi) :
    Continuous (gaussNormConst base R lo hi) := by
  have hint : Continuous (fun center : ℝ ↦ ∫ y in lo..hi, gaussWeight base R center y) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_uncurry_gaussWeight hbase R) lo hi
  exact hint.inv₀ fun center ↦ (integral_gaussWeight_pos hbase R hlh center).ne'

/-- One-dimensional normalized truncated Gaussian mutation measure on `(lo, hi]` centred at
`center` with base `base` and scale `R`. -/
noncomputable def gaussCoordMeasure (base R lo hi center : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Set.Ioc lo hi)).withDensity
    (fun y ↦ ENNReal.ofReal (gaussNormConst base R lo hi center * gaussWeight base R center y))

/-- Unfolding lemma for `gaussCoordMeasure`. -/
theorem gaussCoordMeasure_def (base R lo hi center : ℝ) :
    gaussCoordMeasure base R lo hi center =
      ((volume : Measure ℝ).restrict (Set.Ioc lo hi)).withDensity
        (fun y ↦
          ENNReal.ofReal (gaussNormConst base R lo hi center * gaussWeight base R center y)) :=
  rfl

/-- For `0 < base` and `lo < hi`, `gaussCoordMeasure base R lo hi center` is a probability
measure on `ℝ`. -/
theorem isProbabilityMeasure_gaussCoordMeasure {base : ℝ} (hbase : 0 < base) (R : ℝ)
    {lo hi : ℝ} (hlh : lo < hi) (center : ℝ) :
    IsProbabilityMeasure (gaussCoordMeasure base R lo hi center) := by
  refine ⟨?_⟩
  rw [gaussCoordMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let f : ℝ → ℝ := fun y ↦ gaussNormConst base R lo hi center * gaussWeight base R center y
  have hf_cont : Continuous f := continuous_const.mul (continuous_gaussWeight hbase R center)
  have hf_int : Integrable f ((volume : Measure ℝ).restrict (Set.Ioc lo hi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlh.le).mp (hf_cont.intervalIntegrable lo hi)
  have hf_nn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioc lo hi)] f :=
    Eventually.of_forall fun y ↦
      mul_nonneg (gaussNormConst_pos hbase R hlh center).le (gaussWeight_pos hbase R center y).le
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn,
    ← intervalIntegral.integral_of_le hlh.le]
  dsimp [f]
  rw [intervalIntegral.integral_const_mul, gaussNormConst_def,
    inv_mul_cancel₀ (integral_gaussWeight_pos hbase R hlh center).ne', ENNReal.ofReal_one]

/-- `gaussCoordMeasure base R lo hi center` assigns zero mass outside `Set.Ioc lo hi`. -/
theorem gaussCoordMeasure_compl_Ioc_eq_zero (base R lo hi center : ℝ) :
    gaussCoordMeasure base R lo hi center (Set.Ioc lo hi)ᶜ = 0 := by
  rw [gaussCoordMeasure_def, withDensity_apply _ measurableSet_Ioc.compl,
    Measure.restrict_restrict measurableSet_Ioc.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

/-- For `0 < base` and `lo < hi`, `gaussCoordMeasure base R lo hi center` assigns full mass `1`
to `Set.Ioc lo hi`. -/
theorem gaussCoordMeasure_Ioc_eq_one {base : ℝ} (hbase : 0 < base) (R : ℝ)
    {lo hi : ℝ} (hlh : lo < hi) (center : ℝ) :
    gaussCoordMeasure base R lo hi center (Set.Ioc lo hi) = 1 := by
  let _ : IsProbabilityMeasure (gaussCoordMeasure base R lo hi center) :=
    isProbabilityMeasure_gaussCoordMeasure hbase R hlh center
  exact (prob_compl_eq_zero_iff measurableSet_Ioc).mp
    (gaussCoordMeasure_compl_Ioc_eq_zero base R lo hi center)

/-- Measurability of `center ↦ gaussCoordMeasure base R lo hi center` when `0 < base` and
`lo < hi`. -/
theorem measurable_gaussCoordMeasure {base : ℝ} (hbase : 0 < base) (R : ℝ)
    {lo hi : ℝ} (hlh : lo < hi) :
    Measurable (gaussCoordMeasure base R lo hi) := by
  have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Ioc lo hi)) :=
    ⟨by simp⟩
  let κ₀ : Kernel ℝ ℝ := Kernel.const ℝ ((volume : Measure ℝ).restrict (Set.Ioc lo hi))
  let g : ℝ → ℝ → ℝ≥0∞ :=
    fun center y ↦
      ENNReal.ofReal (gaussNormConst base R lo hi center * gaussWeight base R center y)
  have hg_cont : Continuous (fun p : ℝ × ℝ ↦
      gaussNormConst base R lo hi p.1 * gaussWeight base R p.1 p.2) :=
    ((continuous_gaussNormConst hbase R hlh).comp continuous_fst).mul
      (continuous_uncurry_gaussWeight hbase R)
  have hg_meas : Measurable (Function.uncurry g) := hg_cont.measurable.ennreal_ofReal
  have heq : gaussCoordMeasure base R lo hi = ⇑(Kernel.withDensity κ₀ g) := by
    ext center s hs
    rw [Kernel.withDensity_apply κ₀ hg_meas center]
    rfl
  rw [heq]
  exact Kernel.measurable _

private lemma gaussCoordMeasure_apply_eq {base : ℝ} (hbase : 0 < base) (R : ℝ)
    {lo hi : ℝ} (hlh : lo ≤ hi) (center : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    gaussCoordMeasure base R lo hi center s =
      ENNReal.ofReal (gaussNormConst base R lo hi center *
        ∫ y in s, gaussWeight base R center y
          ∂((volume : Measure ℝ).restrict (Set.Ioc lo hi))) := by
  rw [gaussCoordMeasure_def, withDensity_apply _ hs]
  let f : ℝ → ℝ := fun y ↦ gaussNormConst base R lo hi center * gaussWeight base R center y
  have hnorm_nn : 0 ≤ gaussNormConst base R lo hi center := by
    rw [gaussNormConst_def, inv_nonneg]
    exact intervalIntegral.integral_nonneg hlh fun y _ ↦ (gaussWeight_pos hbase R center y).le
  have hw_int : Integrable (gaussWeight base R center)
      ((volume : Measure ℝ).restrict (Set.Ioc lo hi)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlh).mp
      ((continuous_gaussWeight hbase R center).intervalIntegrable lo hi)
  have hf_int : Integrable f (((volume : Measure ℝ).restrict (Set.Ioc lo hi)).restrict s) :=
    (hw_int.const_mul _).restrict
  have hf_nn : 0 ≤ᵐ[((volume : Measure ℝ).restrict (Set.Ioc lo hi)).restrict s] f :=
    Eventually.of_forall fun y ↦
      mul_nonneg hnorm_nn (gaussWeight_pos hbase R center y).le
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  dsimp [f]
  rw [integral_const_mul]

/-- Exact interval mass ratio of `gaussCoordMeasure` on any half-open subinterval
`Set.Ioc u v ⊆ Set.Ioc lo hi`. -/
theorem gaussCoordMeasure_Ioc_eq_div {base : ℝ} (hbase : 0 < base) (R : ℝ)
    {lo hi u v : ℝ} (hlu : lo ≤ u) (huv : u ≤ v) (hvh : v ≤ hi) (center : ℝ) :
    gaussCoordMeasure base R lo hi center (Set.Ioc u v) =
      ENNReal.ofReal
        ((∫ y in u..v, gaussWeight base R center y) /
          (∫ y in lo..hi, gaussWeight base R center y)) := by
  have hlh : lo ≤ hi := hlu.trans (huv.trans hvh)
  rw [gaussCoordMeasure_apply_eq hbase R hlh center measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc hlu hvh),
    ← intervalIntegral.integral_of_le huv, gaussNormConst_def, inv_mul_eq_div]

/-- Exact interval mass ratio of `gaussCoordMeasure` on any closed subinterval
`Set.Icc u v ⊆ Set.Icc lo hi`. -/
theorem gaussCoordMeasure_Icc_eq_div {base : ℝ} (hbase : 0 < base) (R : ℝ)
    {lo hi u v : ℝ} (hlu : lo ≤ u) (huv : u ≤ v) (hvh : v ≤ hi) (center : ℝ) :
    gaussCoordMeasure base R lo hi center (Set.Icc u v) =
      ENNReal.ofReal
        ((∫ y in u..v, gaussWeight base R center y) /
          (∫ y in lo..hi, gaussWeight base R center y)) := by
  have hIcc : gaussCoordMeasure base R lo hi center (Set.Icc u v) =
      gaussCoordMeasure base R lo hi center (Set.Ioc u v) := by
    rw [gaussCoordMeasure_def, withDensity_apply _ measurableSet_Icc,
      withDensity_apply _ measurableSet_Ioc]
    exact setLIntegral_congr (ae_mono Measure.restrict_le_self Ioc_ae_eq_Icc.symm)
  rw [hIcc]
  exact gaussCoordMeasure_Ioc_eq_div hbase R hlu huv hvh center

/-! ### Finite-dimensional product Gaussian box measure and joint density identity -/

/-- Product truncated Gaussian mutation measure on the `(m + 1)`-dimensional coordinate box
`finBox a c m`, centred at `zbar` with base `base` and scale `‖c‖`. -/
noncomputable def gaussBoxMeasure (a c : Ell2) (base : ℝ) (m : ℕ) (zbar : Ell2) :
    Measure (Fin (m + 1) → ℝ) :=
  Measure.pi fun i : Fin (m + 1) ↦
    gaussCoordMeasure base ‖c‖ (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2) (zbar i.1)

/-- Unfolding lemma for `gaussBoxMeasure`. -/
theorem gaussBoxMeasure_def (a c : Ell2) (base : ℝ) (m : ℕ) (zbar : Ell2) :
    gaussBoxMeasure a c base m zbar =
      Measure.pi fun i : Fin (m + 1) ↦
        gaussCoordMeasure base ‖c‖ (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2) (zbar i.1) :=
  rfl

/-- For `∀ n, 0 < c n` and `0 < base`, `gaussBoxMeasure a c base m zbar` is a probability measure
on `Fin (m + 1) → ℝ` (with `0 < ‖c‖` by `norm_pos_of_coord_pos`). -/
theorem isProbabilityMeasure_gaussBoxMeasure {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) (zbar : Ell2) :
    IsProbabilityMeasure (gaussBoxMeasure a c base m zbar) := by
  have _hc0 : 0 < ‖c‖ := norm_pos_of_coord_pos (hc 0)
  let _ : ∀ i : Fin (m + 1), IsProbabilityMeasure
      (gaussCoordMeasure base ‖c‖ (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2) (zbar i.1)) :=
    fun i ↦ isProbabilityMeasure_gaussCoordMeasure hbase ‖c‖ (by linarith [hc i.1]) (zbar i.1)
  rw [gaussBoxMeasure_def]
  infer_instance

/-- `gaussBoxMeasure a c base m zbar` assigns full mass `1` to the half-open box
`Set.univ.pi fun i : Fin (m + 1) ↦ Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2)`. -/
theorem gaussBoxMeasure_finBox_Ioc_eq_one {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) (zbar : Ell2) :
    gaussBoxMeasure a c base m zbar
        (Set.univ.pi fun i : Fin (m + 1) ↦ Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2)) =
      1 := by
  let _ : ∀ i : Fin (m + 1), IsProbabilityMeasure
      (gaussCoordMeasure base ‖c‖ (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2) (zbar i.1)) :=
    fun i ↦ isProbabilityMeasure_gaussCoordMeasure hbase ‖c‖ (by linarith [hc i.1]) (zbar i.1)
  rw [gaussBoxMeasure_def, Measure.pi_pi]
  exact Finset.prod_eq_one fun i _ ↦
    gaussCoordMeasure_Ioc_eq_one hbase ‖c‖ (by linarith [hc i.1]) (zbar i.1)

/-- `gaussBoxMeasure a c base m zbar` assigns full mass `1` to `finBox a c m`. -/
theorem gaussBoxMeasure_finBox_eq_one {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) (zbar : Ell2) :
    gaussBoxMeasure a c base m zbar (finBox a c m) = 1 := by
  let _ : IsProbabilityMeasure (gaussBoxMeasure a c base m zbar) :=
    isProbabilityMeasure_gaussBoxMeasure hc hbase m zbar
  have hsub :
      (Set.univ.pi fun i : Fin (m + 1) ↦ Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2)) ⊆
        finBox a c m := by
    intro y hy i hi
    exact Set.Ioc_subset_Icc_self (hy i hi)
  refine le_antisymm prob_le_one ?_
  rw [← gaussBoxMeasure_finBox_Ioc_eq_one hc hbase m zbar]
  exact measure_mono hsub

/-- `gaussBoxMeasure a c base m zbar` assigns zero mass outside `finBox a c m`. -/
theorem gaussBoxMeasure_compl_finBox_eq_zero {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) (zbar : Ell2) :
    gaussBoxMeasure a c base m zbar (finBox a c m)ᶜ = 0 := by
  let _ : IsProbabilityMeasure (gaussBoxMeasure a c base m zbar) :=
    isProbabilityMeasure_gaussBoxMeasure hc hbase m zbar
  rw [prob_compl_eq_one_sub (measurableSet_finBox a c m),
    gaussBoxMeasure_finBox_eq_one hc hbase m zbar, tsub_self]

/-- Measurability of `zbar ↦ gaussBoxMeasure a c base m zbar` as a map
`Ell2 → Measure (Fin (m + 1) → ℝ)`. -/
theorem measurable_gaussBoxMeasure (a c : Ell2) (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) :
    Measurable (gaussBoxMeasure a c base m) := by
  let _ : ∀ zbar : Ell2, IsProbabilityMeasure (gaussBoxMeasure a c base m zbar) :=
    isProbabilityMeasure_gaussBoxMeasure hc hbase m
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩
  have hpi : ∀ zbar : Ell2,
      gaussBoxMeasure a c base m zbar (Set.pi Set.univ s) =
        ∏ i : Fin (m + 1),
          gaussCoordMeasure base ‖c‖ (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2) (zbar i.1) (s i) := by
    intro zbar
    let _ : ∀ i : Fin (m + 1), IsProbabilityMeasure
        (gaussCoordMeasure base ‖c‖ (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2) (zbar i.1)) :=
      fun i ↦ isProbabilityMeasure_gaussCoordMeasure hbase ‖c‖ (by linarith [hc i.1]) (zbar i.1)
    exact Measure.pi_pi _ s
  simp_rw [hpi]
  refine Finset.measurable_prod Finset.univ fun i _ ↦ ?_
  exact (Measure.measurable_coe (hs i (Set.mem_univ i))).comp
    ((measurable_gaussCoordMeasure hbase ‖c‖ (by linarith [hc i.1])).comp
      (measurable_eval_ell2 i.1))

/-- Exact mass of any sub-box `Set.univ.pi fun i ↦ Set.Icc (u i) (v i)` inside `finBox a c m`
under `gaussBoxMeasure a c base m zbar`. -/
theorem gaussBoxMeasure_pi_Icc_eq_prod {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) {m : ℕ} (zbar : Ell2) {u v : Fin (m + 1) → ℝ}
    (hu : ∀ i, a i.1 - c i.1 / 2 ≤ u i) (huv : ∀ i, u i ≤ v i)
    (hv : ∀ i, v i ≤ a i.1 + c i.1 / 2) :
    gaussBoxMeasure a c base m zbar (Set.univ.pi fun i ↦ Set.Icc (u i) (v i)) =
      ENNReal.ofReal (∏ i : Fin (m + 1),
        (∫ y in (u i)..(v i), gaussWeight base ‖c‖ (zbar i.1) y) /
          (∫ y in (a i.1 - c i.1 / 2)..(a i.1 + c i.1 / 2),
            gaussWeight base ‖c‖ (zbar i.1) y)) := by
  let _ : ∀ i : Fin (m + 1), IsProbabilityMeasure
      (gaussCoordMeasure base ‖c‖ (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2) (zbar i.1)) :=
    fun i ↦ isProbabilityMeasure_gaussCoordMeasure hbase ‖c‖ (by linarith [hc i.1]) (zbar i.1)
  rw [gaussBoxMeasure_def, Measure.pi_pi]
  have hfac : ∀ i : Fin (m + 1),
      gaussCoordMeasure base ‖c‖ (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2) (zbar i.1)
          (Set.Icc (u i) (v i)) =
        ENNReal.ofReal
          ((∫ y in (u i)..(v i), gaussWeight base ‖c‖ (zbar i.1) y) /
            (∫ y in (a i.1 - c i.1 / 2)..(a i.1 + c i.1 / 2),
              gaussWeight base ‖c‖ (zbar i.1) y)) :=
    fun i ↦ gaussCoordMeasure_Icc_eq_div hbase ‖c‖ (hu i) (huv i) (hv i) (zbar i.1)
  simp_rw [hfac]
  refine (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ ?_).symm
  refine div_nonneg ?_ ?_
  · exact intervalIntegral.integral_nonneg (huv i)
      fun y _ ↦ (gaussWeight_pos hbase ‖c‖ (zbar i.1) y).le
  · exact (integral_gaussWeight_pos hbase ‖c‖ (by linarith [hc i.1]) (zbar i.1)).le

private lemma gaussJointWeight_factor (a c : Ell2) {base : ℝ} (hbase : 0 < base)
    (m : ℕ) (zbar : Ell2) (y : Fin (m + 1) → ℝ) :
    base ^ auxExponent ‖c‖ ‖embedBox a m y - zbar‖ =
      base ^ (-(∑' n : ℕ, (a (m + 1 + n) - zbar (m + 1 + n)) ^ 2) / (2 * ‖c‖ ^ 2)) *
        ∏ i : Fin (m + 1), gaussWeight base ‖c‖ (zbar i.1) (y i) := by
  let T : ℝ := ∑' n : ℕ, (a (m + 1 + n) - zbar (m + 1 + n)) ^ 2
  have hexp : auxExponent ‖c‖ ‖embedBox a m y - zbar‖ =
      (-T / (2 * ‖c‖ ^ 2)) + ∑ i : Fin (m + 1), auxExponent ‖c‖ (y i - zbar i.1) := by
    rw [auxExponent_def, norm_embedBox_sub_sq, neg_add, add_div, add_comm]
    congr 1
    exact auxExponent_sum_sq ‖c‖ Finset.univ (fun i : Fin (m + 1) ↦ y i - zbar i.1)
  rw [hexp, Real.rpow_add hbase, Real.rpow_sum_of_pos hbase]
  rfl

/-- Exact product factorization of the normalizing integral of the joint Gaussian mutation
density `y ↦ base ^ auxExponent ‖c‖ ‖embedBox a m y - zbar‖` over `finBox_Ioc`. -/
theorem integral_gaussJointWeight_eq {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) (zbar : Ell2) :
    (∫ y in Set.univ.pi fun i : Fin (m + 1) ↦ Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2),
        base ^ auxExponent ‖c‖ ‖embedBox a m y - zbar‖) =
      base ^ (-(∑' n : ℕ, (a (m + 1 + n) - zbar (m + 1 + n)) ^ 2) / (2 * ‖c‖ ^ 2)) *
        ∏ i : Fin (m + 1),
          ∫ y in (a i.1 - c i.1 / 2)..(a i.1 + c i.1 / 2),
            gaussWeight base ‖c‖ (zbar i.1) y := by
  let σ : Fin (m + 1) → Measure ℝ := fun i ↦
    (volume : Measure ℝ).restrict (Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2))
  have hmeas :
      ((volume : Measure (Fin (m + 1) → ℝ)).restrict
          (Set.univ.pi fun i : Fin (m + 1) ↦
            Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2))) =
        Measure.pi σ := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  let _ : ∀ i : Fin (m + 1), IsFiniteMeasure (σ i) := fun i ↦ ⟨by simp [σ]⟩
  rw [hmeas]
  simp_rw [gaussJointWeight_factor a c hbase m zbar, MeasureTheory.integral_const_mul]
  congr 1
  rw [MeasureTheory.integral_fin_nat_prod_eq_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← intervalIntegral.integral_of_le (by linarith [hc i.1])]

/-- Strict positivity of the normalizing integral of the joint Gaussian mutation density over
`finBox_Ioc`. -/
theorem integral_gaussJointWeight_pos {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) (zbar : Ell2) :
    0 < ∫ y in Set.univ.pi fun i : Fin (m + 1) ↦ Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2),
        base ^ auxExponent ‖c‖ ‖embedBox a m y - zbar‖ := by
  rw [integral_gaussJointWeight_eq hc hbase m zbar]
  refine mul_pos (Real.rpow_pos_of_pos hbase _) (Finset.prod_pos fun i _ ↦ ?_)
  exact integral_gaussWeight_pos hbase ‖c‖ (by linarith [hc i.1]) (zbar i.1)

/-- Exact equivalence between the coordinate product measure `gaussBoxMeasure a c base m zbar`
and the normalized joint Gaussian density measure on `finBox_Ioc` with density proportional to
`base ^ auxExponent ‖c‖ ‖embedBox a m y - zbar‖`. -/
theorem gaussBoxMeasure_eq_jointWithDensity {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) (zbar : Ell2) :
    gaussBoxMeasure a c base m zbar =
      ((volume : Measure (Fin (m + 1) → ℝ)).restrict
          (Set.univ.pi fun i : Fin (m + 1) ↦
            Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2))).withDensity
        (fun y ↦ ENNReal.ofReal
          (base ^ auxExponent ‖c‖ ‖embedBox a m y - zbar‖ /
            ∫ u in Set.univ.pi fun i : Fin (m + 1) ↦
                Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2),
              base ^ auxExponent ‖c‖ ‖embedBox a m u - zbar‖)) := by
  let B : Set (Fin (m + 1) → ℝ) :=
    Set.univ.pi fun i : Fin (m + 1) ↦ Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2)
  let σ : Fin (m + 1) → Measure ℝ := fun i ↦
    (volume : Measure ℝ).restrict (Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2))
  let C_tail : ℝ :=
    base ^ (-(∑' n : ℕ, (a (m + 1 + n) - zbar (m + 1 + n)) ^ 2) / (2 * ‖c‖ ^ 2))
  set Z : ℝ := ∫ u in B, base ^ auxExponent ‖c‖ ‖embedBox a m u - zbar‖
  have hC_pos : 0 < C_tail := Real.rpow_pos_of_pos hbase _
  have hZ_pos : 0 < Z := integral_gaussJointWeight_pos hc hbase m zbar
  have hB_meas : ((volume : Measure (Fin (m + 1) → ℝ)).restrict B) = Measure.pi σ := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  let _ : ∀ i : Fin (m + 1), IsProbabilityMeasure
      (gaussCoordMeasure base ‖c‖ (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2) (zbar i.1)) :=
    fun i ↦ isProbabilityMeasure_gaussCoordMeasure hbase ‖c‖ (by linarith [hc i.1]) (zbar i.1)
  rw [gaussBoxMeasure_def]
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), hB_meas, Measure.restrict_pi_pi]
  set τ : Fin (m + 1) → Measure ℝ := fun i ↦ (σ i).restrict (s i)
  let _ : ∀ i : Fin (m + 1), IsFiniteMeasure (τ i) := fun i ↦ by
    let _ : IsFiniteMeasure (σ i) := ⟨by simp [σ]⟩
    infer_instance
  have hw_int : ∀ i : Fin (m + 1), Integrable (gaussWeight base ‖c‖ (zbar i.1)) (τ i) := by
    intro i
    have hint_σ : Integrable (gaussWeight base ‖c‖ (zbar i.1)) (σ i) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hc i.1])).mp
        ((continuous_gaussWeight hbase ‖c‖ (zbar i.1)).intervalIntegrable _ _)
    exact hint_σ.restrict
  have hprod_int :
      Integrable (fun y : Fin (m + 1) → ℝ ↦
          ∏ i : Fin (m + 1), gaussWeight base ‖c‖ (zbar i.1) (y i))
        (Measure.pi τ) :=
    Integrable.fin_nat_prod hw_int
  have hfac_div : (fun y : Fin (m + 1) → ℝ ↦
      base ^ auxExponent ‖c‖ ‖embedBox a m y - zbar‖ / Z) =
      fun y ↦ (C_tail / Z) * ∏ i : Fin (m + 1), gaussWeight base ‖c‖ (zbar i.1) (y i) := by
    ext y
    rw [gaussJointWeight_factor a c hbase m zbar y, mul_div_right_comm]
  have hdens_int :
      Integrable (fun y : Fin (m + 1) → ℝ ↦
          base ^ auxExponent ‖c‖ ‖embedBox a m y - zbar‖ / Z)
        (Measure.pi τ) := by
    rw [hfac_div]
    exact hprod_int.const_mul (C_tail / Z)
  have hdens_nn :
      0 ≤ᵐ[Measure.pi τ] fun y : Fin (m + 1) → ℝ ↦
        base ^ auxExponent ‖c‖ ‖embedBox a m y - zbar‖ / Z :=
    Eventually.of_forall fun y ↦
      div_nonneg (Real.rpow_pos_of_pos hbase _).le hZ_pos.le
  rw [← ofReal_integral_eq_lintegral_ofReal hdens_int hdens_nn]
  have hint_eq :
      (∫ y : Fin (m + 1) → ℝ,
          base ^ auxExponent ‖c‖ ‖embedBox a m y - zbar‖ / Z ∂(Measure.pi τ)) =
        ∏ i : Fin (m + 1),
          gaussNormConst base ‖c‖ (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2) (zbar i.1) *
            ∫ x, gaussWeight base ‖c‖ (zbar i.1) x ∂(τ i) := by
    rw [hfac_div, MeasureTheory.integral_const_mul, MeasureTheory.integral_fin_nat_prod_eq_prod]
    have hZ_fac : Z = C_tail * ∏ i : Fin (m + 1),
        ∫ x in (a i.1 - c i.1 / 2)..(a i.1 + c i.1 / 2),
          gaussWeight base ‖c‖ (zbar i.1) x :=
      integral_gaussJointWeight_eq hc hbase m zbar
    have hCZ : C_tail / Z = ∏ i : Fin (m + 1),
        gaussNormConst base ‖c‖ (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2) (zbar i.1) := by
      rw [hZ_fac, ← div_div, div_self hC_pos.ne', one_div]
      simp [gaussNormConst_def, Finset.prod_inv_distrib]
    rw [hCZ, ← Finset.prod_mul_distrib]
  rw [hint_eq, ENNReal.ofReal_prod_of_nonneg]
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (gaussCoordMeasure_apply_eq hbase ‖c‖ (by linarith [hc i.1]) (zbar i.1) (hs i)).symm
  · intro i _
    refine mul_nonneg (gaussNormConst_pos hbase ‖c‖ (by linarith [hc i.1]) (zbar i.1)).le ?_
    exact integral_nonneg fun x ↦ (gaussWeight_pos hbase ‖c‖ (zbar i.1) x).le

/-- Variant of `gaussBoxMeasure_eq_jointWithDensity` written directly as a density on the
closed finite coordinate box `finBox a c m`. -/
theorem gaussBoxMeasure_eq_jointWithDensity_finBox {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) (zbar : Ell2) :
    gaussBoxMeasure a c base m zbar =
      ((volume : Measure (Fin (m + 1) → ℝ)).restrict (finBox a c m)).withDensity
        (fun y ↦ ENNReal.ofReal
          (base ^ auxExponent ‖c‖ ‖embedBox a m y - zbar‖ /
            ∫ u in finBox a c m, base ^ auxExponent ‖c‖ ‖embedBox a m u - zbar‖)) := by
  have hae :
      (Set.univ.pi fun i : Fin (m + 1) ↦ Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2)) =ᵐ[
          (volume : Measure (Fin (m + 1) → ℝ))]
        finBox a c m :=
    Measure.pi_Ioc_ae_eq_pi_Icc
  have hres :
      (volume : Measure (Fin (m + 1) → ℝ)).restrict
          (Set.univ.pi fun i : Fin (m + 1) ↦ Set.Ioc (a i.1 - c i.1 / 2) (a i.1 + c i.1 / 2)) =
        (volume : Measure (Fin (m + 1) → ℝ)).restrict (finBox a c m) :=
    Measure.restrict_congr_set hae
  rw [gaussBoxMeasure_eq_jointWithDensity hc hbase m zbar, hres]

/-! ### Mutation and initialization measures on `Ell2` -/

/-- Truncated Gaussian SoFA mutation measure on `Ell2` centred at `zbar`, obtained by pushing
forward `gaussBoxMeasure a c base m zbar` along `embedBox a m`. -/
noncomputable def sofaMutationMeasure (a c : Ell2) (base : ℝ) (m : ℕ) (zbar : Ell2) :
    Measure Ell2 :=
  (gaussBoxMeasure a c base m zbar).map (embedBox a m)

/-- Unfolding lemma for `sofaMutationMeasure`. -/
theorem sofaMutationMeasure_def (a c : Ell2) (base : ℝ) (m : ℕ) (zbar : Ell2) :
    sofaMutationMeasure a c base m zbar =
      (gaussBoxMeasure a c base m zbar).map (embedBox a m) :=
  rfl

/-- For `∀ n, 0 < c n` and `0 < base`, `sofaMutationMeasure a c base m zbar` is a probability
measure on `Ell2`. -/
theorem isProbabilityMeasure_sofaMutationMeasure {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) (zbar : Ell2) :
    IsProbabilityMeasure (sofaMutationMeasure a c base m zbar) := by
  let _ : IsProbabilityMeasure (gaussBoxMeasure a c base m zbar) :=
    isProbabilityMeasure_gaussBoxMeasure hc hbase m zbar
  rw [sofaMutationMeasure_def]
  infer_instance

/-- `sofaMutationMeasure a c base m zbar` assigns full mass `1` to `hilbertCube a c`. -/
theorem sofaMutationMeasure_hilbertCube_eq_one {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) (zbar : Ell2) :
    sofaMutationMeasure a c base m zbar (hilbertCube a c) = 1 := by
  rw [sofaMutationMeasure_def,
    Measure.map_apply (measurable_embedBox a m) (measurableSet_hilbertCube a c)]
  have hpre : embedBox a m ⁻¹' hilbertCube a c = finBox a c m := by
    ext y
    exact embedBox_mem_hilbertCube_iff (fun n ↦ (hc n).le)
  rw [hpre]
  exact gaussBoxMeasure_finBox_eq_one hc hbase m zbar

/-- `sofaMutationMeasure a c base m zbar` assigns zero mass outside `hilbertCube a c`. -/
theorem sofaMutationMeasure_compl_hilbertCube_eq_zero {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) (zbar : Ell2) :
    sofaMutationMeasure a c base m zbar (hilbertCube a c)ᶜ = 0 := by
  let _ : IsProbabilityMeasure (sofaMutationMeasure a c base m zbar) :=
    isProbabilityMeasure_sofaMutationMeasure hc hbase m zbar
  rw [prob_compl_eq_one_sub (measurableSet_hilbertCube a c),
    sofaMutationMeasure_hilbertCube_eq_one hc hbase m zbar, tsub_self]

/-- Measurability of `zbar ↦ sofaMutationMeasure a c base m zbar` as a map
`Ell2 → Measure Ell2`. -/
theorem measurable_sofaMutationMeasure (a c : Ell2) (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) (m : ℕ) :
    Measurable (sofaMutationMeasure a c base m) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [sofaMutationMeasure_def, Measure.map_apply (measurable_embedBox a m) hs]
  exact (Measure.measurable_coe (measurable_embedBox a m hs)).comp
    (measurable_gaussBoxMeasure a c hc hbase m)

/-- Preimage evaluation of `sofaMutationMeasure a c base m zbar` on any measurable subset of
`Ell2`. -/
theorem sofaMutationMeasure_preimage_eq (a c : Ell2) (base : ℝ) (m : ℕ) (zbar : Ell2)
    {s : Set Ell2} (hs : MeasurableSet s) :
    sofaMutationMeasure a c base m zbar s =
      gaussBoxMeasure a c base m zbar (embedBox a m ⁻¹' s) :=
  Measure.map_apply (measurable_embedBox a m) hs

/-- Borel measurability of any finite-coordinate cylinder inside `hilbertCube a c`. -/
theorem measurableSet_hilbertCube_cylinder (a c : Ell2) {N : ℕ} (u v : Fin N → ℝ) :
    MeasurableSet {z ∈ hilbertCube a c | ∀ i : Fin N, z i.1 ∈ Set.Icc (u i) (v i)} := by
  have heq : {z ∈ hilbertCube a c | ∀ i : Fin N, z i.1 ∈ Set.Icc (u i) (v i)} =
      hilbertCube a c ∩ ⋂ i : Fin N, (fun z : Ell2 ↦ z i.1) ⁻¹' Set.Icc (u i) (v i) := by
    ext z
    simp
  rw [heq]
  refine (measurableSet_hilbertCube a c).inter (MeasurableSet.iInter fun i ↦ ?_)
  exact measurableSet_Icc.preimage (measurable_eval_ell2 i.1)

/-- Exact mass of any `N`-coordinate closed cylinder (`N ≤ m + 1`) inside `hilbertCube a c` under
`sofaMutationMeasure a c base m zbar`. -/
theorem sofaMutationMeasure_cylinder_eq_prod {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) {m N : ℕ} (hN : N ≤ m + 1) (zbar : Ell2)
    {u v : Fin N → ℝ} (hu : ∀ i, a i.1 - c i.1 / 2 ≤ u i)
    (huv : ∀ i, u i ≤ v i) (hv : ∀ i, v i ≤ a i.1 + c i.1 / 2) :
    sofaMutationMeasure a c base m zbar
        {z ∈ hilbertCube a c | ∀ i : Fin N, z i.1 ∈ Set.Icc (u i) (v i)} =
      ENNReal.ofReal (∏ i : Fin N,
        (∫ y in (u i)..(v i), gaussWeight base ‖c‖ (zbar i.1) y) /
          (∫ y in (a i.1 - c i.1 / 2)..(a i.1 + c i.1 / 2),
            gaussWeight base ‖c‖ (zbar i.1) y)) := by
  let u' : Fin (m + 1) → ℝ := fun j ↦
    if hj : j.1 < N then u ⟨j.1, hj⟩ else a j.1 - c j.1 / 2
  let v' : Fin (m + 1) → ℝ := fun j ↦
    if hj : j.1 < N then v ⟨j.1, hj⟩ else a j.1 + c j.1 / 2
  have hu'_lt : ∀ i : Fin N, u' (Fin.castLE hN i) = u i := fun i ↦ by
    dsimp [u']
    split_ifs with h
    · rfl
    · exact absurd i.2 h
  have hv'_lt : ∀ i : Fin N, v' (Fin.castLE hN i) = v i := fun i ↦ by
    dsimp [v']
    split_ifs with h
    · rfl
    · exact absurd i.2 h
  have hu' : ∀ j : Fin (m + 1), a j.1 - c j.1 / 2 ≤ u' j := fun j ↦ by
    dsimp [u']
    split_ifs with hj
    · exact hu ⟨j.1, hj⟩
    · exact le_rfl
  have huv' : ∀ j : Fin (m + 1), u' j ≤ v' j := fun j ↦ by
    dsimp [u', v']
    split_ifs with hj
    · exact huv ⟨j.1, hj⟩
    · linarith [hc j.1]
  have hv' : ∀ j : Fin (m + 1), v' j ≤ a j.1 + c j.1 / 2 := fun j ↦ by
    dsimp [v']
    split_ifs with hj
    · exact hv ⟨j.1, hj⟩
    · exact le_rfl
  have hpre :
      embedBox a m ⁻¹' {z ∈ hilbertCube a c | ∀ i : Fin N, z i.1 ∈ Set.Icc (u i) (v i)} =
        Set.univ.pi fun j : Fin (m + 1) ↦ Set.Icc (u' j) (v' j) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      embedBox_mem_hilbertCube_iff (fun n ↦ (hc n).le), mem_finBox_iff, Set.mem_univ_pi]
    constructor
    · rintro ⟨hy_box, hy_cyl⟩ j
      dsimp [u', v']
      split_ifs with hj
      · have hev := hy_cyl ⟨j.1, hj⟩
        rwa [embedBox_apply_lt a m y (lt_of_lt_of_le hj hN)] at hev
      · rw [Set.mem_Icc]
        have hab := abs_sub_le_iff.mp (hy_box j)
        exact ⟨by linarith, by linarith⟩
    · intro hy
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · have hj := hy j
        rw [Set.mem_Icc] at hj
        exact abs_sub_le_iff.mpr ⟨by linarith [hv' j], by linarith [hu' j]⟩
      · have hmem := hy (Fin.castLE hN i)
        rw [hu'_lt i, hv'_lt i, ← embedBox_apply_fin a m y (Fin.castLE hN i),
          Fin.val_castLE] at hmem
        exact hmem
  rw [sofaMutationMeasure_preimage_eq a c base m zbar (measurableSet_hilbertCube_cylinder a c u v),
    hpre, gaussBoxMeasure_pi_Icc_eq_prod hc hbase zbar hu' huv' hv']
  congr 1
  let f : Fin (m + 1) → ℝ := fun j ↦
    (∫ y in (u' j)..(v' j), gaussWeight base ‖c‖ (zbar j.1) y) /
      (∫ y in (a j.1 - c j.1 / 2)..(a j.1 + c j.1 / 2), gaussWeight base ‖c‖ (zbar j.1) y)
  change (∏ j : Fin (m + 1), f j) = _
  let S : Finset (Fin (m + 1)) := Finset.univ.image (Fin.castLE hN)
  have hS_sub : (∏ j : Fin (m + 1), f j) = ∏ j ∈ S, f j := by
    refine (Finset.prod_subset (Finset.subset_univ S) fun j _ hjS ↦ ?_).symm
    have hnot : ¬ j.1 < N := fun hlt ↦
      hjS (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    have hu_ge : u' j = a j.1 - c j.1 / 2 := by dsimp [u']; split_ifs; rfl
    have hv_ge : v' j = a j.1 + c j.1 / 2 := by dsimp [v']; split_ifs; rfl
    have hpos : 0 < ∫ y in (a j.1 - c j.1 / 2)..(a j.1 + c j.1 / 2),
        gaussWeight base ‖c‖ (zbar j.1) y :=
      integral_gaussWeight_pos hbase ‖c‖ (by linarith [hc j.1]) (zbar j.1)
    dsimp [f]
    rw [hu_ge, hv_ge]
    exact div_self hpos.ne'
  rw [hS_sub]
  have himg : (∏ j ∈ S, f j) = ∏ i : Fin N, f (Fin.castLE hN i) :=
    Finset.prod_image fun i₁ _ i₂ _ h ↦ Fin.castLE_injective hN h
  rw [himg]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp [f]
  rw [hu'_lt i, hv'_lt i, Fin.val_castLE]

/-- Exact mass of a full `(m + 1)`-coordinate closed box inside `hilbertCube a c` under
`sofaMutationMeasure a c base m zbar`. -/
theorem sofaMutationMeasure_box_eq_prod {a c : Ell2} (hc : ∀ n, 0 < c n)
    {base : ℝ} (hbase : 0 < base) {m : ℕ} (zbar : Ell2)
    {u v : Fin (m + 1) → ℝ} (hu : ∀ i, a i.1 - c i.1 / 2 ≤ u i)
    (huv : ∀ i, u i ≤ v i) (hv : ∀ i, v i ≤ a i.1 + c i.1 / 2) :
    sofaMutationMeasure a c base m zbar
        {z ∈ hilbertCube a c | ∀ i : Fin (m + 1), z i.1 ∈ Set.Icc (u i) (v i)} =
      ENNReal.ofReal (∏ i : Fin (m + 1),
        (∫ y in (u i)..(v i), gaussWeight base ‖c‖ (zbar i.1) y) /
          (∫ y in (a i.1 - c i.1 / 2)..(a i.1 + c i.1 / 2),
            gaussWeight base ‖c‖ (zbar i.1) y)) :=
  sofaMutationMeasure_cylinder_eq_prod hc hbase le_rfl zbar hu huv hv

/-- Initial SoFA distribution on `Ell2`, sampling the first coordinate uniformly on
`(a 0 - c 0 / 2, a 0 + c 0 / 2]` and setting all higher coordinates equal to `a n`. -/
noncomputable def sofaInitialMeasure (a c : Ell2) : Measure Ell2 :=
  (uniformCoordMeasure (a 0 - c 0 / 2) (a 0 + c 0 / 2)).map
    (fun x : ℝ ↦ embedBox a 0 (fun _ ↦ x))

/-- Unfolding lemma for `sofaInitialMeasure`. -/
theorem sofaInitialMeasure_def (a c : Ell2) :
    sofaInitialMeasure a c =
      (uniformCoordMeasure (a 0 - c 0 / 2) (a 0 + c 0 / 2)).map
        (fun x : ℝ ↦ embedBox a 0 (fun _ ↦ x)) :=
  rfl

private lemma measurable_embedBox_zero_const (a : Ell2) :
    Measurable (fun x : ℝ ↦ embedBox a 0 (fun _ : Fin 1 ↦ x)) :=
  ((continuous_embedBox a 0).comp (continuous_pi fun _ ↦ continuous_id)).measurable

/-- When `0 < c 0`, `sofaInitialMeasure a c` is a probability measure on `Ell2`. -/
theorem isProbabilityMeasure_sofaInitialMeasure {a c : Ell2} (hc0 : 0 < c 0) :
    IsProbabilityMeasure (sofaInitialMeasure a c) := by
  let _ : IsProbabilityMeasure (uniformCoordMeasure (a 0 - c 0 / 2) (a 0 + c 0 / 2)) :=
    isProbabilityMeasure_uniformCoordMeasure (by linarith)
  rw [sofaInitialMeasure_def]
  infer_instance

/-- When `∀ n, 0 < c n`, `sofaInitialMeasure a c` assigns full mass `1` to `hilbertCube a c`. -/
theorem sofaInitialMeasure_hilbertCube_eq_one {a c : Ell2} (hc : ∀ n, 0 < c n) :
    sofaInitialMeasure a c (hilbertCube a c) = 1 := by
  let _ : IsProbabilityMeasure (uniformCoordMeasure (a 0 - c 0 / 2) (a 0 + c 0 / 2)) :=
    isProbabilityMeasure_uniformCoordMeasure (by linarith [hc 0])
  let _ : IsProbabilityMeasure (sofaInitialMeasure a c) :=
    isProbabilityMeasure_sofaInitialMeasure (hc 0)
  rw [sofaInitialMeasure_def,
    Measure.map_apply (measurable_embedBox_zero_const a) (measurableSet_hilbertCube a c)]
  have hsub :
      Set.Ioc (a 0 - c 0 / 2) (a 0 + c 0 / 2) ⊆
        (fun x : ℝ ↦ embedBox a 0 (fun _ ↦ x)) ⁻¹' hilbertCube a c := by
    intro x hx
    refine embedBox_mem_hilbertCube (fun n ↦ (hc n).le) fun i ↦ ?_
    rw [Fin.eq_zero i, Fin.val_zero]
    have hx' := Set.Ioc_subset_Icc_self hx
    exact abs_sub_le_iff.mpr ⟨by linarith [hx'.2], by linarith [hx'.1]⟩
  have h1 : uniformCoordMeasure (a 0 - c 0 / 2) (a 0 + c 0 / 2)
      (Set.Ioc (a 0 - c 0 / 2) (a 0 + c 0 / 2)) = 1 := by
    change ((ENNReal.ofReal ((a 0 + c 0 / 2) - (a 0 - c 0 / 2)))⁻¹ •
        (volume : Measure ℝ).restrict (Set.Ioc (a 0 - c 0 / 2) (a 0 + c 0 / 2)))
        (Set.Ioc (a 0 - c 0 / 2) (a 0 + c 0 / 2)) = 1
    rw [smul_apply, Measure.restrict_apply_self, Real.volume_Ioc, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith [hc 0])).ne'
      ENNReal.ofReal_ne_top
  refine le_antisymm ?_ (h1 ▸ measure_mono hsub)
  exact prob_le_one

/-- When `∀ n, 0 < c n`, `sofaInitialMeasure a c` assigns zero mass outside `hilbertCube a c`. -/
theorem sofaInitialMeasure_compl_hilbertCube_eq_zero {a c : Ell2} (hc : ∀ n, 0 < c n) :
    sofaInitialMeasure a c (hilbertCube a c)ᶜ = 0 := by
  let _ : IsProbabilityMeasure (sofaInitialMeasure a c) :=
    isProbabilityMeasure_sofaInitialMeasure (hc 0)
  rw [prob_compl_eq_one_sub (measurableSet_hilbertCube a c),
    sofaInitialMeasure_hilbertCube_eq_one hc, tsub_self]

/-! ### SoFA Markov transition kernel and Ionescu–Tulcea trajectory law -/

/-- One-step Markov transition kernel of the infinite-dimensional SoFA algorithm at iteration `k`:
from the history `u : Finset.Iic k → Ell2`, selects reference point `u i` with probability
`selectionProb ((hilbertCube a c).indicator J) k u i` and samples the next iterate from
`sofaMutationMeasure a c ((k : ℝ) + 2) (k + 1) (u i)`. -/
noncomputable def sofaStepKernel (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ : Measurable ((hilbertCube a c).indicator J)) (k : ℕ) :
    Kernel (Finset.Iic k → Ell2) Ell2 where
  toFun u :=
    ∑ i : Finset.Iic k,
      ENNReal.ofReal (selectionProb ((hilbertCube a c).indicator J) k u i) •
        sofaMutationMeasure a c ((k : ℝ) + 2) (k + 1) (u i)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hmut := measurable_sofaMutationMeasure a c hc
      (by positivity : (0 : ℝ) < (k : ℝ) + 2) (k + 1)
    simp only [_root_.sum_apply, smul_apply, smul_eq_mul]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (measurable_selectionProb hJ k i).ennreal_ofReal.mul
      ((Measure.measurable_coe hs).comp (hmut.comp (measurable_pi_apply i)))

/-- Evaluation formula for `sofaStepKernel`. -/
@[simp]
theorem sofaStepKernel_apply (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ : Measurable ((hilbertCube a c).indicator J)) (k : ℕ)
    (u : Finset.Iic k → Ell2) :
    sofaStepKernel a c hc J hJ k u =
      ∑ i : Finset.Iic k,
        ENNReal.ofReal (selectionProb ((hilbertCube a c).indicator J) k u i) •
          sofaMutationMeasure a c ((k : ℝ) + 2) (k + 1) (u i) :=
  rfl

/-- Total-probability mixture formula for `sofaStepKernel` when every historical iterate `u i`
lies in `hilbertCube a c` with strictly positive fitness `0 < J (u i)`. -/
theorem sofaStepKernel_apply_of_pos (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ : Measurable ((hilbertCube a c).indicator J)) (k : ℕ)
    {u : Finset.Iic k → Ell2}
    (hu : ∀ i : Finset.Iic k, u i ∈ hilbertCube a c ∧ 0 < J (u i)) :
    sofaStepKernel a c hc J hJ k u =
      ∑ i : Finset.Iic k,
        ENNReal.ofReal (J (u i) ^ (k + 1) / ∑ j : Finset.Iic k, J (u j) ^ (k + 1)) •
          sofaMutationMeasure a c ((k : ℝ) + 2) (k + 1) (u i) := by
  have hpos : ∀ j : Finset.Iic k, 0 < ((hilbertCube a c).indicator J) (u j) := fun j ↦ by
    rw [Set.indicator_of_mem (hu j).1]
    exact (hu j).2
  rw [sofaStepKernel_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [selectionProb_eq_div_of_pos hpos i]
  have hind : ∀ j : Finset.Iic k, ((hilbertCube a c).indicator J) (u j) = J (u j) :=
    fun j ↦ Set.indicator_of_mem (hu j).1 J
  simp_rw [hind]

/-- `sofaStepKernel` is a Markov kernel for every step `k : ℕ`. -/
instance isMarkovKernel_sofaStepKernel (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ : Measurable ((hilbertCube a c).indicator J)) (k : ℕ) :
    IsMarkovKernel (sofaStepKernel a c hc J hJ k) where
  isProbabilityMeasure u := by
    refine ⟨?_⟩
    have hprob : ∀ i : Finset.Iic k,
        sofaMutationMeasure a c ((k : ℝ) + 2) (k + 1) (u i) Set.univ = 1 :=
      fun i ↦ (isProbabilityMeasure_sofaMutationMeasure hc (by positivity) (k + 1)
        (u i)).measure_univ
    rw [sofaStepKernel_apply, _root_.sum_apply]
    simp only [smul_apply, smul_eq_mul, hprob, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg
        (fun i _ ↦ selectionProb_nonneg ((hilbertCube a c).indicator J) k u i),
      sum_selectionProb_eq_one, ENNReal.ofReal_one]

/-- Every transition step of `sofaStepKernel` assigns zero mass outside `hilbertCube a c`. -/
theorem sofaStepKernel_compl_hilbertCube_eq_zero (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ : Measurable ((hilbertCube a c).indicator J)) (k : ℕ)
    (u : Finset.Iic k → Ell2) :
    sofaStepKernel a c hc J hJ k u (hilbertCube a c)ᶜ = 0 := by
  have hzero : ∀ i : Finset.Iic k,
      sofaMutationMeasure a c ((k : ℝ) + 2) (k + 1) (u i) (hilbertCube a c)ᶜ = 0 :=
    fun i ↦ sofaMutationMeasure_compl_hilbertCube_eq_zero hc (by positivity) (k + 1) (u i)
  rw [sofaStepKernel_apply, _root_.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [hzero i]

/-- Infinite-horizon trajectory law on `ℕ → Ell2` of the infinite-dimensional SoFA Markov
process on `hilbertCube a c`, constructed via Ionescu–Tulcea's theorem from `sofaInitialMeasure`
and `sofaStepKernel`. -/
noncomputable def sofaLaw (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ : Measurable ((hilbertCube a c).indicator J)) :
    Measure (ℕ → Ell2) :=
  Kernel.trajMeasure (X := fun _ ↦ Ell2) (sofaInitialMeasure a c) (sofaStepKernel a c hc J hJ)

/-- Unfolding lemma for `sofaLaw`. -/
theorem sofaLaw_def (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ : Measurable ((hilbertCube a c).indicator J)) :
    sofaLaw a c hc J hJ =
      Kernel.trajMeasure (X := fun _ ↦ Ell2) (sofaInitialMeasure a c)
        (sofaStepKernel a c hc J hJ) :=
  rfl

/-- `sofaLaw a c hc J hJ` is a probability measure on the trajectory space `ℕ → Ell2`. -/
instance isProbabilityMeasure_sofaLaw (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ : Measurable ((hilbertCube a c).indicator J)) :
    IsProbabilityMeasure (sofaLaw a c hc J hJ) := by
  let _ : IsProbabilityMeasure (sofaInitialMeasure a c) :=
    isProbabilityMeasure_sofaInitialMeasure (hc 0)
  rw [sofaLaw_def]
  infer_instance

/-- The initial marginal of `sofaLaw a c hc J hJ` at time `0` equals `sofaInitialMeasure a c`. -/
theorem sofaLaw_map_zero (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ : Measurable ((hilbertCube a c).indicator J)) :
    (sofaLaw a c hc J hJ).map (fun ω : ℕ → Ell2 ↦ ω 0) = sofaInitialMeasure a c := by
  let _ : IsProbabilityMeasure (sofaInitialMeasure a c) :=
    isProbabilityMeasure_sofaInitialMeasure (hc 0)
  let κ := sofaStepKernel a c hc J hJ
  let e := MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ Ell2)
  have heval : (fun ω : ℕ → Ell2 ↦ ω 0) = e ∘ Preorder.frestrictLe (π := fun _ ↦ Ell2) 0 := by
    ext ω
    rfl
  rw [sofaLaw_def, heval, ← Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0)]
  change ((Kernel.traj (X := fun _ ↦ Ell2) κ 0 ∘ₘ ((sofaInitialMeasure a c).map e.symm)).map
      (Preorder.frestrictLe (π := fun _ ↦ Ell2) 0)).map e = sofaInitialMeasure a c
  rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe_of_le (le_rfl : 0 ≤ 0)]
  have hid : Preorder.frestrictLe₂ (π := fun _ ↦ Ell2) (le_rfl : 0 ≤ 0) = id := by
    ext x i
    rfl
  rw [Measure.deterministic_comp_eq_map, hid, Measure.map_id, MeasurableEquiv.map_map_symm]

/-- The `(k + 1)`-th marginal of `sofaLaw a c hc J hJ` is given by binding the `k`-th step kernel
`sofaStepKernel a c hc J hJ k` against the prefix law up to time `k`. -/
theorem sofaLaw_map_succ (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ : Measurable ((hilbertCube a c).indicator J)) (k : ℕ) :
    (sofaLaw a c hc J hJ).map (fun ω : ℕ → Ell2 ↦ ω (k + 1)) =
      (sofaStepKernel a c hc J hJ k) ∘ₘ
        ((sofaLaw a c hc J hJ).map (Preorder.frestrictLe k)) := by
  let _ : IsProbabilityMeasure (sofaInitialMeasure a c) :=
    isProbabilityMeasure_sofaInitialMeasure (hc 0)
  have hcp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ ↦ Ell2) (μ₀ := sofaInitialMeasure a c) (κ := sofaStepKernel a c hc J hJ) (a := k)
  have hsnd := congrArg Measure.snd hcp
  rw [Measure.snd_compProd, Measure.snd,
    Measure.map_map measurable_snd (by fun_prop)] at hsnd
  exact hsnd.symm

/-- Almost surely under `sofaLaw`, every iterate `ω k` (`k : ℕ`, including `k = 0`) lies in the
infinite-dimensional Hilbert cube `hilbertCube a c`. -/
theorem ae_mem_hilbertCube_sofaLaw (a c : Ell2) (hc : ∀ n, 0 < c n)
    (J : Ell2 → ℝ) (hJ : Measurable ((hilbertCube a c).indicator J)) :
    ∀ᵐ ω ∂(sofaLaw a c hc J hJ), ∀ k : ℕ, ω k ∈ hilbertCube a c := by
  let _ : IsProbabilityMeasure (sofaInitialMeasure a c) :=
    isProbabilityMeasure_sofaInitialMeasure (hc 0)
  let P := sofaLaw a c hc J hJ
  have h0 : ∀ᵐ ω ∂P, ω 0 ∈ hilbertCube a c := by
    rw [ae_iff]
    change P ((fun ω : ℕ → Ell2 ↦ ω 0) ⁻¹' (hilbertCube a c)ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_hilbertCube a c).compl,
      sofaLaw_map_zero]
    exact sofaInitialMeasure_compl_hilbertCube_eq_zero hc
  have hsucc : ∀ k : ℕ, ∀ᵐ ω ∂P, ω (k + 1) ∈ hilbertCube a c := by
    intro k
    rw [ae_iff]
    change P ((fun ω : ℕ → Ell2 ↦ ω (k + 1)) ⁻¹' (hilbertCube a c)ᶜ) = 0
    rw [← Measure.map_apply (measurable_pi_apply (k + 1)) (measurableSet_hilbertCube a c).compl,
      sofaLaw_map_succ, Measure.bind_apply (measurableSet_hilbertCube a c).compl
        (Kernel.measurable _).aemeasurable]
    simp only [sofaStepKernel_compl_hilbertCube_eq_zero, lintegral_zero]
  rw [← ae_all_iff] at hsucc
  filter_upwards [h0, hsucc] with ω hω0 hωs k
  rcases k with _ | k
  · exact hω0
  · exact hωs k

end Papers.arxiv_2101_01485
