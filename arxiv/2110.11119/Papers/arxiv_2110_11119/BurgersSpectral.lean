module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11119.Basic
public import Papers.arxiv_2110_11119.ColeHopf
public import Papers.arxiv_2110_11119.LinearHeatFlow
public import Papers.arxiv_2110_11119.SturmLiouvilleBasis
public import Papers.arxiv_2110_11119.SturmLiouvilleEstimates
public import Papers.arxiv_2110_11119.SturmLiouvilleGroundState

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Burgers Koopman Modes, Eigen-Observables, and Series Convergence

Formalization of the Burgers Koopman spectral decomposition and its absolute convergence theory
on `[0, 1]` under a regular positive forcing potential `V`, proved with standard Lean axioms:

1. **Eigen-observables & modes**: `phiObservable` (`φ_ν`), `phiObservableCont`, `burgersMode`
   (`a_ν`), continuity, and specialization at `zeroKoopmanIndex` to the stationary sink `s₀`.
2. **Mode & observable bounds**: `abs_burgersMode_le`, `supModeNorm`, centered Fourier
   coefficients `centeredBurgersCoeff` (`c'_q`), Parseval identities, and `abs_phiObservable_le`.
3. **Threshold functions & neighbourhoods**: `h3Fun`, `h4Fun`, `h5Fun`, inverse `h5Inv`, threshold
   time `tauTildeB` (`τ̃_ℬ`), and open basin `nhdOmegaTildeB` (`Ω̃_ℬ`) around `s₀`.
4. **Ordered & unconditional convergence**: `hasSum_ordered_burgersKoopman` under `|k̃_ℬ| < 1`
   and `KoopmanIndex`-indexed `sup`-norm absolute convergence `summable_abs_burgersKoopman_supNorm`
   and `hasSum_burgersKoopman` for `h3Fun V t u₀ < 1` (`t > tauTildeB`, or `t > θ₀` on `Ω̃_ℬ(θ₀)`).

## Main declarations

* `Papers.arxiv_2110_11119.phiObservable`, `Papers.arxiv_2110_11119.phiObservableCont`,
  `Papers.arxiv_2110_11119.burgersMode`, `Papers.arxiv_2110_11119.supModeNorm`,
  `Papers.arxiv_2110_11119.centeredBurgersCoeff`
* `Papers.arxiv_2110_11119.h3Fun`, `Papers.arxiv_2110_11119.h4Fun`,
  `Papers.arxiv_2110_11119.h5Fun`, `Papers.arxiv_2110_11119.h5Inv`,
  `Papers.arxiv_2110_11119.tauTildeB`, `Papers.arxiv_2110_11119.nhdOmegaTildeB`
* `Papers.arxiv_2110_11119.burgersRemainderRatio`,
  `Papers.arxiv_2110_11119.hasSum_ordered_burgersKoopman`,
  `Papers.arxiv_2110_11119.summable_abs_burgersKoopman_supNorm`,
  `Papers.arxiv_2110_11119.hasSum_burgersKoopman`

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`): Section 5.3 Eq. (49)–(50)
(`\label{finalKF}`, `\label{finuanu}`), Section 5.4 (`\label{finalKB}`), Section 5.5
(`\label{vpKB2}`), Section 6.6 (`\label{proof4bis}`), Section 6.7 (`\label{proof4ter}`), and
Section 6.8 (`\label{hyp}`, `\label{finalKFB}`, `\label{proof5}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

/-! ### 1. Burgers Koopman Eigen-Observables `φ_ν` and Modes `a_ν(x)` -/

section EigenObservablesAndModes

private lemma continuous_finset_prod' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using continuous_const
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_prod' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {t : Set α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∏ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using continuousOn_const
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Burgers Koopman eigen-observable
$\varphi_\nu(u_0) = \prod_{i=0}^m \frac{c_{q_i}(H(u_0))}{c_0(H(u_0))}$ on $L^2(0, 1)$. -/
def phiObservable (V : ℝ → ℝ) (ν : KoopmanIndex) (u₀ : L2UnitInterval) : ℝ :=
  (fourierCoeff V ν.q₀ (hopfTransform u₀) / fourierCoeff V 0 (hopfTransform u₀)) *
    ∏ i : Fin ν.m,
      (fourierCoeff V (ν.tail i : ℕ) (hopfTransform u₀) / fourierCoeff V 0 (hopfTransform u₀))

/-- Unfolding identity for `phiObservable`. -/
theorem phiObservable_def (V : ℝ → ℝ) (ν : KoopmanIndex) :
    phiObservable V ν = fun u₀ ↦
      (fourierCoeff V ν.q₀ (hopfTransform u₀) / fourierCoeff V 0 (hopfTransform u₀)) *
        ∏ i : Fin ν.m,
          (fourierCoeff V (ν.tail i : ℕ) (hopfTransform u₀) /
            fourierCoeff V 0 (hopfTransform u₀)) := by unfold phiObservable; rfl

@[simp, grind =]
theorem phiObservable_apply (V : ℝ → ℝ) (ν : KoopmanIndex) (u₀ : L2UnitInterval) :
    phiObservable V ν u₀ =
      (fourierCoeff V ν.q₀ (hopfTransform u₀) / fourierCoeff V 0 (hopfTransform u₀)) *
        ∏ i : Fin ν.m,
          (fourierCoeff V (ν.tail i : ℕ) (hopfTransform u₀) /
            fourierCoeff V 0 (hopfTransform u₀)) := by unfold phiObservable; rfl

/-- At `zeroKoopmanIndex`, `phiObservable` evaluates identically to `1`. -/
theorem phiObservable_zeroKoopmanIndex {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) : phiObservable V zeroKoopmanIndex u₀ = 1 := by
  have hc0 : fourierCoeff V 0 (hopfTransform u₀) ≠ 0 :=
    ((groundMin_pos hV).trans_le (groundMin_le_fourierCoeff_zero_of_mem_unitMeanPosH1Set hV
      (hopfTransform_mem_unitMeanPosH1Set u₀))).ne'
  rw [phiObservable_apply, zeroKoopmanIndex_q₀, div_self hc0, one_mul]
  exact Finset.prod_eq_one fun i _ ↦ Fin.elim0 (zeroKoopmanIndex_m ▸ i)

/-- Continuity of `phiObservable V ν : L2UnitInterval → ℝ` for a regular positive potential. -/
theorem continuous_phiObservable {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (ν : KoopmanIndex) :
    Continuous (phiObservable V ν) := by
  have hc0 : ∀ u₀ : L2UnitInterval, fourierCoeff V 0 (hopfTransform u₀) ≠ 0 := fun u₀ ↦
    ((groundMin_pos hV).trans_le (groundMin_le_fourierCoeff_zero_of_mem_unitMeanPosH1Set hV
      (hopfTransform_mem_unitMeanPosH1Set u₀))).ne'
  have hq : ∀ q : ℕ, Continuous (fun u₀ : L2UnitInterval ↦
      fourierCoeff V q (hopfTransform u₀) / fourierCoeff V 0 (hopfTransform u₀)) := fun q ↦
    ((fourierCoeff V q).continuous.comp continuous_hopfTransform).div
      ((fourierCoeff V 0).continuous.comp continuous_hopfTransform) hc0
  rw [phiObservable_def]
  exact (hq ν.q₀).mul (continuous_finset_prod' Finset.univ fun i _ ↦ hq (ν.tail i : ℕ))

/-- Burgers Koopman eigen-observable bundled as an element of `C(L²(0, 1), ℝ)`. -/
def phiObservableCont (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (ν : KoopmanIndex) :
    C(L2UnitInterval, ℝ) := ⟨phiObservable V ν, continuous_phiObservable hV ν⟩

@[simp, grind =]
theorem phiObservableCont_apply {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (ν : KoopmanIndex)
    (u₀ : L2UnitInterval) : phiObservableCont V hV ν u₀ = phiObservable V ν u₀ := by
  unfold phiObservableCont; rfl

/-- Burgers Koopman spatial mode
$a_\nu(x) = 2(-1)^{m+1} \frac{\partial_x e_{q_0}(x)}{e_0(x)}
\prod_{i=1}^m \frac{e_{q_i}(x)}{e_0(x)}$. -/
def burgersMode (V : ℝ → ℝ) (ν : KoopmanIndex) (x : ℝ) : ℝ :=
  2 * (-1 : ℝ) ^ (ν.m + 1) *
    (derivWithin (eigenfunc V ν.q₀) (Icc (0 : ℝ) 1) x / eigenfunc V 0 x) *
    ∏ i : Fin ν.m, (eigenfunc V (ν.tail i : ℕ) x / eigenfunc V 0 x)

/-- Unfolding identity for `burgersMode`. -/
theorem burgersMode_def (V : ℝ → ℝ) (ν : KoopmanIndex) :
    burgersMode V ν = fun x ↦
      2 * (-1 : ℝ) ^ (ν.m + 1) *
        (derivWithin (eigenfunc V ν.q₀) (Icc (0 : ℝ) 1) x / eigenfunc V 0 x) *
        ∏ i : Fin ν.m, (eigenfunc V (ν.tail i : ℕ) x / eigenfunc V 0 x) := by
  unfold burgersMode; rfl

@[simp, grind =]
theorem burgersMode_apply (V : ℝ → ℝ) (ν : KoopmanIndex) (x : ℝ) :
    burgersMode V ν x =
      2 * (-1 : ℝ) ^ (ν.m + 1) *
        (derivWithin (eigenfunc V ν.q₀) (Icc (0 : ℝ) 1) x / eigenfunc V 0 x) *
        ∏ i : Fin ν.m, (eigenfunc V (ν.tail i : ℕ) x / eigenfunc V 0 x) := by
  unfold burgersMode; rfl

/-- At `zeroKoopmanIndex`, `burgersMode` equals the stationary sink `s₀(x) = -2 e₀'(x) / e₀(x)`. -/
theorem burgersMode_zeroKoopmanIndex (V : ℝ → ℝ) (x : ℝ) :
    burgersMode V zeroKoopmanIndex x =
      -2 * derivWithin (eigenfunc V 0) (Icc (0 : ℝ) 1) x / eigenfunc V 0 x := by
  rw [burgersMode_apply, zeroKoopmanIndex_q₀,
    Finset.prod_eq_one (fun i _ ↦ Fin.elim0 (zeroKoopmanIndex_m ▸ i)), mul_one,
    zeroKoopmanIndex_m, zero_add, pow_one]; ring

/-- Continuity of `burgersMode V ν` on `[0, 1]`. -/
theorem continuousOn_burgersMode {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (ν : KoopmanIndex) :
    ContinuousOn (burgersMode V ν) (Icc (0 : ℝ) 1) := by
  have hd : ContinuousOn (derivWithin (eigenfunc V ν.q₀) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
    (contDiffOn_eigenfunc hV ν.q₀).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  have he0 : ∀ x ∈ Icc (0 : ℝ) 1, eigenfunc V 0 x ≠ 0 := fun _ hx ↦ (eigenfunc_zero_pos hV hx).ne'
  rw [burgersMode_def]
  exact (continuousOn_const.mul (hd.div (continuousOn_eigenfunc hV 0) he0)).mul
    (continuousOn_finset_prod' Finset.univ fun i _ ↦
      (continuousOn_eigenfunc hV (ν.tail i : ℕ)).div (continuousOn_eigenfunc hV 0) he0)

end EigenObservablesAndModes

/-! ### 2. Pointwise Bounds on `a_ν`, Centered Coefficients `c'_q`, and `φ_ν` -/

section ModeAndObservableBounds

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        ((hf0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Pointwise bound on `burgersMode V ν x` for `x ∈ [0, 1]`. -/
theorem abs_burgersMode_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (ν : KoopmanIndex)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |burgersMode V ν x| ≤
      (2 * potConst V / groundMin V) * (1 + eigenval V ν.q₀) *
        ∏ i : Fin ν.m, ((1 + Real.sqrt (eigenval V (ν.tail i : ℕ))) / groundMin V) := by
  have hm0 : 0 < groundMin V := groundMin_pos hV
  have he0 : 0 < eigenfunc V 0 x := eigenfunc_zero_pos hV hx
  have hm0_le : groundMin V ≤ eigenfunc V 0 x := groundMin_le_eigenfunc_zero V hx
  have hd_le : |derivWithin (eigenfunc V ν.q₀) (Icc (0 : ℝ) 1) x| / eigenfunc V 0 x ≤
      potConst V * (1 + eigenval V ν.q₀) / groundMin V :=
    (div_le_div_of_nonneg_right (abs_derivWithin_eigenfunc_le hV ν.q₀ hx) he0.le).trans
      (div_le_div_of_nonneg_left
        (mul_nonneg (potConst_pos V).le (by have := (eigenval_pos hV ν.q₀).le; positivity))
        hm0 hm0_le)
  have hprod_le :
      (∏ i : Fin ν.m, |eigenfunc V (ν.tail i : ℕ) x| / eigenfunc V 0 x) ≤
        ∏ i : Fin ν.m, ((1 + Real.sqrt (eigenval V (ν.tail i : ℕ))) / groundMin V) :=
    finset_prod_le_prod Finset.univ (fun _ _ ↦ div_nonneg (abs_nonneg _) he0.le) fun i _ ↦
      (div_le_div_of_nonneg_right (abs_eigenfunc_le hV (ν.tail i : ℕ) hx) he0.le).trans
        (div_le_div_of_nonneg_left (by positivity) hm0 hm0_le)
  rw [burgersMode_apply, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_pow, abs_neg,
    abs_one, one_pow, mul_one, abs_div, abs_of_pos he0, Finset.abs_prod]
  simp only [abs_div, abs_of_pos he0]
  have h2 : 2 * (|derivWithin (eigenfunc V ν.q₀) (Icc (0 : ℝ) 1) x| / eigenfunc V 0 x) ≤
      (2 * potConst V / groundMin V) * (1 + eigenval V ν.q₀) :=
    (mul_le_mul_of_nonneg_left hd_le zero_le_two).trans_eq (by ring)
  exact mul_le_mul h2 hprod_le (Finset.prod_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) he0.le)
    (mul_nonneg (div_nonneg (mul_nonneg zero_le_two (potConst_pos V).le) hm0.le)
      (by have := (eigenval_pos hV ν.q₀).le; positivity))

/-- Supremum norm $\sup_{x \in [0, 1]} |a_\nu(x)|$ of `burgersMode V ν`. -/
def supModeNorm (V : ℝ → ℝ) (ν : KoopmanIndex) : ℝ :=
  sSup ((fun x ↦ |burgersMode V ν x|) '' Icc (0 : ℝ) 1)

/-- Unfolding identity for `supModeNorm`. -/
theorem supModeNorm_def (V : ℝ → ℝ) (ν : KoopmanIndex) :
    supModeNorm V ν = sSup ((fun x ↦ |burgersMode V ν x|) '' Icc (0 : ℝ) 1) := by
  unfold supModeNorm; rfl

private lemma isCompact_image_abs_burgersMode {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (ν : KoopmanIndex) : IsCompact ((fun x ↦ |burgersMode V ν x|) '' Icc (0 : ℝ) 1) :=
  isCompact_Icc.image_of_continuousOn
    (continuous_abs.comp_continuousOn (continuousOn_burgersMode hV ν))

/-- Pointwise dominance `|burgersMode V ν x| ≤ supModeNorm V ν` on `[0, 1]`. -/
theorem abs_burgersMode_le_supModeNorm {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (ν : KoopmanIndex) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : |burgersMode V ν x| ≤ supModeNorm V ν :=
  le_csSup (isCompact_image_abs_burgersMode hV ν).bddAbove (mem_image_of_mem _ hx)

/-- Nonnegativity `0 ≤ supModeNorm V ν`. -/
theorem supModeNorm_nonneg {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (ν : KoopmanIndex) :
    0 ≤ supModeNorm V ν :=
  (abs_nonneg _).trans (abs_burgersMode_le_supModeNorm hV ν (left_mem_Icc.mpr zero_le_one))

/-- Uniform supremum bound on `supModeNorm V ν`. -/
theorem supModeNorm_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (ν : KoopmanIndex) :
    supModeNorm V ν ≤
      (2 * potConst V / groundMin V) * (1 + eigenval V ν.q₀) *
        ∏ i : Fin ν.m, ((1 + Real.sqrt (eigenval V (ν.tail i : ℕ))) / groundMin V) := by
  rw [supModeNorm_def, csSup_le_iff (isCompact_image_abs_burgersMode hV ν).bddAbove
    ((nonempty_Icc.mpr zero_le_one).image _), Set.forall_mem_image]
  exact fun _ hx ↦ abs_burgersMode_le hV ν hx

/-- Centered Sturm–Liouville Fourier coefficients $c'_q(u_0) = c_q(H(u_0))$ of $H(u_0)$. -/
def centeredBurgersCoeff (V : ℝ → ℝ) (q : ℕ) (u₀ : L2UnitInterval) : ℝ :=
  fourierCoeff V q (hopfTransform u₀)

/-- Unfolding identity for `centeredBurgersCoeff`. -/
theorem centeredBurgersCoeff_def (V : ℝ → ℝ) (q : ℕ) (u₀ : L2UnitInterval) :
    centeredBurgersCoeff V q u₀ = fourierCoeff V q (hopfTransform u₀) := by
  unfold centeredBurgersCoeff; rfl

@[simp, grind =]
theorem centeredBurgersCoeff_apply (V : ℝ → ℝ) (q : ℕ) (u₀ : L2UnitInterval) :
    centeredBurgersCoeff V q u₀ = fourierCoeff V q (hopfTransform u₀) := by
  unfold centeredBurgersCoeff; rfl

/-- For `q ≠ 0`, `centeredBurgersCoeff V q u₀` equals the `q`-th `L²` Fourier coefficient of
`H(u₀) - c₀(H(u₀)) e₀`. -/
theorem centeredBurgersCoeff_eq_fourierCoeffL2_sub {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {q : ℕ} (hq : q ≠ 0) (u₀ : L2UnitInterval) :
    centeredBurgersCoeff V q u₀ =
      fourierCoeffL2 V q
        (TauCeti.W1p.value (hopfTransform u₀) -
          fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0) := by
  rw [centeredBurgersCoeff_apply, fourierCoeff_sub_zero_mode hV hq (hopfTransform u₀),
    fourierCoeff_apply, fourierCoeffL2_apply]
  congr 1
  rw [← TauCeti.W1p.valueL_apply, map_sub, map_smul, TauCeti.W1p.valueL_apply, eigenfuncL2_def,
    TauCeti.W1p.valueL_apply]

/-- Full `L²` Parseval identity for `centeredBurgersCoeff`. -/
theorem hasSum_sq_centeredBurgersCoeff {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) :
    HasSum (fun q : ℕ ↦ (centeredBurgersCoeff V q u₀) ^ 2)
      (‖TauCeti.W1p.value (hopfTransform u₀)‖ ^ 2) :=
  (hasSum_fourierCoeffL2_sq hV (TauCeti.W1p.value (hopfTransform u₀))).congr_fun fun q ↦ by
    rw [centeredBurgersCoeff_apply, fourierCoeff_apply, fourierCoeffL2_apply]

/-- Tail `L²` Parseval identity for `centeredBurgersCoeff` over `q ≥ 1`. -/
theorem hasSum_sq_centeredBurgersCoeff_tail {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) :
    HasSum (fun n : ℕ ↦ (centeredBurgersCoeff V (n + 1) u₀) ^ 2)
      (‖TauCeti.W1p.value (hopfTransform u₀) -
        fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖ ^ 2) := by
  let wOrth : L2UnitInterval :=
    TauCeti.W1p.value (hopfTransform u₀) - fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0
  have h0 : fourierCoeffL2 V 0 wOrth = 0 := by
    simp only [wOrth, fourierCoeffL2_apply, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eigenfuncL2 hV 0, one_pow, mul_one, fourierCoeff_apply,
      sub_self]
  have h0sq : fourierCoeffL2 V 0 wOrth ^ 2 = 0 := by rw [h0]; norm_num
  have hbase : HasSum (fun n : ℕ ↦ fourierCoeffL2 V n wOrth ^ 2)
      (‖wOrth‖ ^ 2 + ∑ i ∈ Finset.range 1, fourierCoeffL2 V i wOrth ^ 2) := by
    rw [Finset.sum_range_one, h0sq, add_zero]; exact hasSum_fourierCoeffL2_sq hV wOrth
  exact ((hasSum_nat_add_iff 1).mpr hbase).congr_fun fun n ↦
    congrArg (fun x : ℝ ↦ x ^ 2)
      (centeredBurgersCoeff_eq_fourierCoeffL2_sub hV (Nat.succ_ne_zero n) u₀)

/-- Tail Bessel/Parseval bound on `∑' n, (centeredBurgersCoeff V (n + 1) u₀) ^ 2`. -/
theorem tsum_sq_centeredBurgersCoeff_tail_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) :
    ∑' n : ℕ, (centeredBurgersCoeff V (n + 1) u₀) ^ 2 ≤
      ‖TauCeti.W1p.value (hopfTransform u₀) -
        fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖ ^ 2 :=
  (hasSum_sq_centeredBurgersCoeff_tail hV u₀).tsum_eq.le

/-- Upper bound on `|phiObservable V ν u₀|` via `centeredBurgersCoeff` and `groundMin V`. -/
theorem abs_phiObservable_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (ν : KoopmanIndex)
    (u₀ : L2UnitInterval) :
    |phiObservable V ν u₀| ≤
      (|centeredBurgersCoeff V ν.q₀ u₀| *
        ∏ i : Fin ν.m, |centeredBurgersCoeff V (ν.tail i : ℕ) u₀|) /
      (groundMin V) ^ (ν.m + 1) := by
  let c₀ : ℝ := fourierCoeff V 0 (hopfTransform u₀)
  have hm0 : 0 < groundMin V := groundMin_pos hV
  have hm0_le : groundMin V ≤ c₀ :=
    groundMin_le_fourierCoeff_zero_of_mem_unitMeanPosH1Set hV
      (hopfTransform_mem_unitMeanPosH1Set u₀)
  have hc0 : 0 < c₀ := hm0.trans_le hm0_le
  have heq : |phiObservable V ν u₀| =
      (|centeredBurgersCoeff V ν.q₀ u₀| *
        ∏ i : Fin ν.m, |centeredBurgersCoeff V (ν.tail i : ℕ) u₀|) / c₀ ^ (ν.m + 1) := by
    rw [phiObservable_apply, abs_mul, abs_div, abs_of_pos hc0, Finset.abs_prod]
    simp only [abs_div, centeredBurgersCoeff_apply, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    change (|fourierCoeff V ν.q₀ (hopfTransform u₀)| / c₀) *
      ((∏ i : Fin ν.m, |fourierCoeff V (ν.tail i : ℕ) (hopfTransform u₀)|) / |c₀| ^ ν.m) = _
    rw [abs_of_pos hc0, div_mul_div_comm, pow_succ']
  rw [heq]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
    (pow_pos hm0 _) (pow_le_pow_left₀ hm0.le hm0_le _)

end ModeAndObservableBounds

/-! ### 3. Threshold Functions `h₃`, `h₄`, `h₅`, Inverse `h₅⁻¹`, `τ̃_ℬ`, and `Ω̃_ℬ` -/

section SpectralThresholds

/-- Auxiliary series $h_3(t, u_0) = \sum_{q=1}^\infty \frac{e^{-(\mu_q - \mu_0)t}}{m_0^2}
(1 + \sqrt{\mu_q}) |c'_q(u_0)|$ for $t > 0$ (`0` for $t \le 0$). -/
def h3Fun (V : ℝ → ℝ) (t : ℝ) (u₀ : L2UnitInterval) : ℝ :=
  if 0 < t then ∑' n : ℕ,
    (Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) / groundMin V ^ 2) *
      (1 + Real.sqrt (eigenval V (n + 1))) * |centeredBurgersCoeff V (n + 1) u₀|
  else 0

/-- Auxiliary weight $h_4(t) = \sqrt{\sum_{q=0}^\infty (1 + \mu_q)^2 e^{-2(\mu_q - \mu_0)t}}$
for $t > 0$ (`0` for $t \le 0$). -/
def h4Fun (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then Real.sqrt
    (∑' q : ℕ, (1 + eigenval V q) ^ 2 * Real.exp (-2 * (eigenval V q - eigenval V 0) * t))
  else 0

/-- Auxiliary threshold function
$h_5(t) = \sqrt{\sum_{q=1}^\infty e^{-2(\mu_q - \mu_0)t} (1 + \sqrt{\mu_q})^2}$ for $t > 0$
(`0` for $t \le 0$). -/
def h5Fun (V : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 < t then Real.sqrt (∑' n : ℕ,
    Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) *
      (1 + Real.sqrt (eigenval V (n + 1))) ^ 2)
  else 0

private lemma summable_pow_mul_exp {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {c : ℝ}
    (hc : 0 < c) (k : ℕ) :
    Summable
      (fun q : ℕ ↦ (1 + eigenval V q) ^ k * Real.exp (-c * (eigenval V q - eigenval V 0))) := by
  let K : ℝ := (infPot V)⁻¹ + 1
  have hK : 0 ≤ K := by dsimp [K]; have := hV.infPot_pos; positivity
  let C : ℝ := Real.exp (c * eigenval V 0) * (K ^ k * ((k + 1).factorial / c ^ (k + 1)))
  refine Summable.of_nonneg_of_le (fun q ↦ by have := (eigenval_pos hV q).le; positivity)
    (fun q ↦ ?_) ((summable_one_div_eigenval hV).mul_left C)
  have hμ := eigenval_pos hV q
  have h1 : 1 ≤ (infPot V)⁻¹ * eigenval V q := by
    rw [inv_mul_eq_div, one_le_div hV.infPot_pos]; exact infPot_le_eigenval hV q
  have hpow : (1 + eigenval V q) ^ k ≤ K ^ k * eigenval V q ^ k :=
    (pow_le_pow_left₀ (by positivity)
      (by linarith : 1 + eigenval V q ≤ K * eigenval V q) k).trans_eq (mul_pow _ _ _)
  have hexp : (eigenval V q * c) ^ (k + 1) * Real.exp (-eigenval V q * c) ≤ (k + 1).factorial := by
    have hA := (div_le_iff₀' (by positivity : (0 : ℝ) < (k + 1).factorial)).mp
      (Real.pow_div_factorial_le_exp (eigenval V q * c) (by positivity) (k + 1))
    exact (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans_eq (by
      rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one])
  have hμ_exp : eigenval V q ^ (k + 1) * Real.exp (-eigenval V q * c) ≤
      (k + 1).factorial / c ^ (k + 1) := by
    rw [mul_pow] at hexp; rw [le_div_iff₀ (pow_pos hc (k + 1))]
    exact (by ring : eigenval V q ^ (k + 1) * Real.exp (-eigenval V q * c) * c ^ (k + 1) =
      eigenval V q ^ (k + 1) * c ^ (k + 1) * Real.exp (-eigenval V q * c)).le.trans hexp
  have hexp_split : Real.exp (-c * (eigenval V q - eigenval V 0)) =
      Real.exp (c * eigenval V 0) * Real.exp (-eigenval V q * c) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  calc (1 + eigenval V q) ^ k * (Real.exp (c * eigenval V 0) * Real.exp (-eigenval V q * c))
      ≤ (K ^ k * eigenval V q ^ k) * (Real.exp (c * eigenval V 0) * Real.exp (-eigenval V q * c)) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = Real.exp (c * eigenval V 0) * K ^ k *
          ((eigenval V q ^ (k + 1) * Real.exp (-eigenval V q * c)) * (1 / eigenval V q)) := by
        rw [pow_succ]; field_simp [hμ.ne']
    _ ≤ C * (1 / eigenval V q) := by
        have h3 := mul_le_mul_of_nonneg_right hμ_exp (by positivity : 0 ≤ 1 / eigenval V q)
        nlinarith [mul_nonneg (Real.exp_pos (c * eigenval V 0)).le (pow_nonneg hK k)]

private lemma summable_h5_series {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦
      Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) *
        (1 + Real.sqrt (eigenval V (n + 1))) ^ 2) := by
  have h4 := ((summable_nat_add_iff 1).mpr
    (summable_pow_mul_exp hV (by positivity : 0 < 2 * t) 2)).mul_left (4 : ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) h4
  have hμ := (eigenval_pos hV (n + 1)).le
  have hsq : Real.sqrt (eigenval V (n + 1)) ≤ 1 + eigenval V (n + 1) := by
    nlinarith [Real.sqrt_nonneg (eigenval V (n + 1)), Real.sq_sqrt hμ]
  have hpow : (1 + Real.sqrt (eigenval V (n + 1))) ^ 2 ≤ 4 * (1 + eigenval V (n + 1)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (eigenval V (n + 1))]
  have hexp : Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) =
      Real.exp (-(2 * t) * (eigenval V (n + 1) - eigenval V 0)) := by congr 1; ring
  rw [hexp]; nlinarith [Real.exp_pos (-(2 * t) * (eigenval V (n + 1) - eigenval V 0))]

private lemma summable_h3_prod {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦
      Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
        (1 + Real.sqrt (eigenval V (n + 1))) * |centeredBurgersCoeff V (n + 1) u₀|) := by
  let a : ℕ → ℝ := fun n ↦
    Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) * (1 + Real.sqrt (eigenval V (n + 1)))
  let b : ℕ → ℝ := fun n ↦ |centeredBurgersCoeff V (n + 1) u₀|
  have ha2 : Summable (fun n ↦ a n ^ 2) := (summable_h5_series hV ht).congr fun n ↦ by
    dsimp only [a]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hb2 : Summable (fun n ↦ b n ^ 2) :=
    (hasSum_sq_centeredBurgersCoeff_tail hV u₀).summable.congr fun n ↦ by simp [b]
  exact Summable.of_nonneg_of_le
    (fun _ ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (abs_nonneg _))
    (fun n ↦ by nlinarith [sq_nonneg (a n - b n)]) ((ha2.add hb2).div_const 2)

/-- Summability of the `h3Fun` series for `t > 0`. -/
theorem summable_h3Fun {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦
      (Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) / groundMin V ^ 2) *
        (1 + Real.sqrt (eigenval V (n + 1))) * |centeredBurgersCoeff V (n + 1) u₀|) :=
  ((summable_h3_prod hV u₀ ht).div_const (groundMin V ^ 2)).congr fun _ ↦ by ring

/-- Cauchy–Schwarz bound `m₀² h₃(t, u₀) ≤ h₅(t) ‖H(u₀) - c₀(H(u₀)) e₀‖_{L²}` for `t > 0`. -/
theorem groundMin_sq_mul_h3Fun_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval)
    {t : ℝ} (ht : 0 < t) :
    groundMin V ^ 2 * h3Fun V t u₀ ≤
      h5Fun V t *
        ‖TauCeti.W1p.value (hopfTransform u₀) -
          fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖ := by
  let a : ℕ → ℝ := fun n ↦
    Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) * (1 + Real.sqrt (eigenval V (n + 1)))
  let b : ℕ → ℝ := fun n ↦ |centeredBurgersCoeff V (n + 1) u₀|
  have ha2 : Summable (fun n ↦ a n ^ 2) := (summable_h5_series hV ht).congr fun n ↦ by
    dsimp only [a]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hb2 : Summable (fun n ↦ b n ^ 2) :=
    (hasSum_sq_centeredBurgersCoeff_tail hV u₀).summable.congr fun n ↦ by simp [b]
  have hab : Summable (fun n ↦ a n * b n) := summable_h3_prod hV u₀ ht
  have hsq : (∑' n, a n * b n) ^ 2 ≤ (∑' n, a n ^ 2) * (∑' n, b n ^ 2) :=
    le_of_tendsto_of_tendsto' (hab.hasSum.tendsto_sum_nat.pow 2) tendsto_const_nhds fun N ↦
      (Finset.sum_mul_sq_le_sq_mul_sq _ a b).trans
        (mul_le_mul (ha2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
          (hb2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (tsum_nonneg fun _ ↦ sq_nonneg _))
  have hcs : ∑' n, a n * b n ≤ Real.sqrt (∑' n, a n ^ 2) * Real.sqrt (∑' n, b n ^ 2) := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (tsum_nonneg fun n ↦ mul_nonneg (by dsimp [a]; positivity) (abs_nonneg _)),
      Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)] at h1
  have ha2_eq : ∑' n, a n ^ 2 = ∑' n, Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) *
      (1 + Real.sqrt (eigenval V (n + 1))) ^ 2 :=
    tsum_congr fun n ↦ by dsimp only [a]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hb2_eq : Real.sqrt (∑' n, b n ^ 2) =
      ‖TauCeti.W1p.value (hopfTransform u₀) -
        fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖ := by
    have heq : ∑' n, b n ^ 2 = ∑' n, (centeredBurgersCoeff V (n + 1) u₀) ^ 2 :=
      tsum_congr fun n ↦ by simp [b]
    rw [heq, (hasSum_sq_centeredBurgersCoeff_tail hV u₀).tsum_eq, Real.sqrt_sq (norm_nonneg _)]
  have hm0 : groundMin V ≠ 0 := (groundMin_pos hV).ne'
  have hh3 : groundMin V ^ 2 * h3Fun V t u₀ = ∑' n, a n * b n := by
    rw [h3Fun, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_; dsimp only [a, b]; field_simp [hm0]
  rw [hh3, h5Fun, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), ← ha2_eq, ← hb2_eq]
  exact hcs

/-- Nonnegativity `0 ≤ h3Fun V t u₀`. -/
theorem h3Fun_nonneg (V : ℝ → ℝ) (t : ℝ) (u₀ : L2UnitInterval) : 0 ≤ h3Fun V t u₀ := by
  rw [h3Fun]; split_ifs
  · exact tsum_nonneg fun _ ↦ by positivity
  · exact le_rfl

/-- Strict positivity `0 < h5Fun V t` for `t > 0`. -/
theorem h5Fun_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t) :
    0 < h5Fun V t := by
  rw [h5Fun, ite_eq_left_iff.mpr (fun h ↦ absurd ht h), Real.sqrt_pos]
  exact (summable_h5_series hV ht).tsum_pos (fun _ ↦ by positivity) 0 (by positivity)

/-- Continuity of `h5Fun V` on `(0, ∞)`. -/
theorem continuousOn_h5Fun {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    ContinuousOn (h5Fun V) (Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]; intro t₀ ht₀
  let f : ℕ → ℝ → ℝ := fun n t ↦
    Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) *
      (1 + Real.sqrt (eigenval V (n + 1))) ^ 2
  have hcont_tsum : ContinuousOn (fun t ↦ ∑' n, f n t) (Ioi (t₀ / 2)) := by
    refine continuousOn_tsum (fun n ↦ Continuous.continuousOn (by dsimp only [f]; fun_prop))
      (summable_h5_series hV (half_pos ht₀)) fun n t ht ↦ ?_
    rw [Real.norm_of_nonneg (by dsimp only [f]; positivity)]
    have hgap : 0 ≤ eigenval V (n + 1) - eigenval V 0 :=
      sub_nonneg.mpr (monotone_eigenval hV (Nat.zero_le _))
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    nlinarith [mem_Ioi.mp ht]
  have hev : (fun t ↦ Real.sqrt (∑' n, f n t)) =ᶠ[𝓝 t₀] h5Fun V :=
    Filter.Eventually.mono (Ioi_mem_nhds ht₀) fun t ht ↦ by
      rw [h5Fun, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
  exact ((Real.continuous_sqrt.continuousAt.comp
    (hcont_tsum.continuousAt (Ioi_mem_nhds (half_lt_self ht₀))))).congr_of_eventuallyEq hev.symm

/-- Strict antitonicity of `h5Fun V` on `(0, ∞)`. -/
theorem strictAntiOn_h5Fun {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    StrictAntiOn (h5Fun V) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₁' : 0 < t₁ := mem_Ioi.mp ht₁
  have ht₂' : 0 < t₂ := mem_Ioi.mp ht₂
  rw [h5Fun, ite_eq_left_iff.mpr (fun h ↦ absurd ht₂' h),
    h5Fun, ite_eq_left_iff.mpr (fun h ↦ absurd ht₁' h),
    Real.sqrt_lt_sqrt_iff (tsum_nonneg fun _ ↦ by positivity)]
  refine (summable_h5_series hV ht₂').tsum_lt_tsum (i := 0) (fun n ↦ ?_) ?_
    (summable_h5_series hV ht₁')
  · have hgap : 0 < eigenval V (n + 1) - eigenval V 0 :=
      sub_pos.mpr ((eigenval_zero_lt_one hV).trans_le (monotone_eigenval hV (Nat.le_add_left 1 n)))
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (sq_nonneg _)
  · have hgap : 0 < eigenval V 1 - eigenval V 0 := sub_pos.mpr (eigenval_zero_lt_one hV)
    exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr (by nlinarith)) (by positivity)

/-- Limit $\lim_{t \to +\infty} h_5(t) = 0$. -/
theorem tendsto_h5Fun_atTop {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Tendsto (h5Fun V) atTop (𝓝 0) := by
  let S₁ : ℝ := ∑' n : ℕ, Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * 1) *
    (1 + Real.sqrt (eigenval V (n + 1))) ^ 2
  have hgap1 : 0 < eigenval V 1 - eigenval V 0 := sub_pos.mpr (eigenval_zero_lt_one hV)
  have hlin : Tendsto (fun t : ℝ ↦ -2 * (eigenval V 1 - eigenval V 0) * (t + -1)) atTop atBot :=
    (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))).const_mul_atTop_of_neg (by linarith)
  have hsum_tendsto : Tendsto (fun t : ℝ ↦ ∑' n : ℕ,
      Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) *
        (1 + Real.sqrt (eigenval V (n + 1))) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_mul] using (Real.tendsto_exp_atBot.comp hlin).mul_const S₁)
      (Eventually.of_forall fun _ ↦ tsum_nonneg fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    refine ((summable_h5_series hV (zero_lt_one.trans_le ht)).tsum_le_tsum (fun n ↦ ?_)
      ((summable_h5_series hV zero_lt_one).mul_left
        (Real.exp (-2 * (eigenval V 1 - eigenval V 0) * (t + -1))))).trans_eq tsum_mul_left
    have hgap_n : eigenval V 1 - eigenval V 0 ≤ eigenval V (n + 1) - eigenval V 0 :=
      sub_le_sub_right (monotone_eigenval hV (Nat.le_add_left 1 n)) _
    have hexp : Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) ≤
        Real.exp (-2 * (eigenval V 1 - eigenval V 0) * (t + -1)) *
          Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * 1) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right hexp (sq_nonneg _)).trans_eq (by ring)
  have hev : (fun t ↦ Real.sqrt (∑' n,
      Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) *
        (1 + Real.sqrt (eigenval V (n + 1))) ^ 2)) =ᶠ[atTop] h5Fun V :=
    Filter.Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun t ht ↦ by
      rw [h5Fun, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
  have hsqrt0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.tendsto 0
  exact (hsqrt0.comp hsum_tendsto).congr' hev

/-- Limit $\lim_{t \to 0^+} h_5(t) = +\infty$. -/
theorem tendsto_h5Fun_nhdsGT_zero {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Tendsto (h5Fun V) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]; intro M
  let B : ℝ := max 0 M
  let N : ℕ := Nat.floor (B ^ 2) + 1
  have hBN : B ^ 2 < (N : ℝ) := by dsimp only [N]; push_cast; exact Nat.lt_floor_add_one (B ^ 2)
  let S : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.range N,
    Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) *
      (1 + Real.sqrt (eigenval V (n + 1))) ^ 2
  have hS_cont : Continuous (fun t ↦ ∑ n ∈ Finset.range N,
      Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) *
        (1 + Real.sqrt (eigenval V (n + 1))) ^ 2) := by fun_prop
  have hS0 : (N : ℝ) ≤ S 0 := by
    dsimp only [S]; simp only [mul_zero, Real.exp_zero, one_mul]
    calc (N : ℝ) = ∑ _ ∈ Finset.range N, (1 : ℝ) := by simp
      _ ≤ ∑ n ∈ Finset.range N, (1 + Real.sqrt (eigenval V (n + 1))) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ by nlinarith [Real.sqrt_nonneg (eigenval V (n + 1))]
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_order.mp (hS_cont.continuousWithinAt (s := Ioi 0) (x := 0))).1 (B ^ 2)
      (hBN.trans_le hS0)] with t ht hSt
  have ht' : 0 < t := mem_Ioi.mp ht
  rw [h5Fun, ite_eq_left_iff.mpr (fun h ↦ absurd ht' h)]
  have hle : S t ≤ ∑' n, Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) *
      (1 + Real.sqrt (eigenval V (n + 1))) ^ 2 :=
    (summable_h5_series hV ht').sum_le_tsum _ fun _ _ ↦ by positivity
  have hsqrt : B < Real.sqrt (∑' n, Real.exp (-2 * (eigenval V (n + 1) - eigenval V 0) * t) *
      (1 + Real.sqrt (eigenval V (n + 1))) ^ 2) := by
    dsimp only [B]; rw [← Real.sqrt_sq (le_max_left 0 M)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (hSt.trans_le hle)
  exact (le_max_right 0 M).trans hsqrt.le

/-- Surjectivity of `h5Fun V` onto `(0, ∞)`. -/
theorem exists_pos_h5Fun_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {y : ℝ} (hy : 0 < y) :
    ∃ t : ℝ, 0 < t ∧ h5Fun V t = y := by
  obtain ⟨t₁, hy₁, ht₁⟩ :=
    (((tendsto_h5Fun_nhdsGT_zero hV).eventually (eventually_gt_atTop y)).and
      self_mem_nhdsWithin).exists
  obtain ⟨t₂, hy₂, ht₂⟩ :=
    (((tendsto_h5Fun_atTop hV).eventually (eventually_lt_nhds hy)).and
      (eventually_gt_atTop t₁)).exists
  have ht₁_pos : 0 < t₁ := mem_Ioi.mp ht₁
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' (a := t₁) (b := t₂) (mem_Ioi.mp ht₂).le
    ((continuousOn_h5Fun hV).mono fun _ hx ↦ mem_Ioi.mpr (ht₁_pos.trans_le hx.1))
    ⟨hy₂.le, hy₁.le⟩
  exact ⟨t, ht₁_pos.trans_le ht.1, rfl⟩

/-- Inverse $h_5^{-1} : (0, \infty) \to (0, \infty)$ of `h5Fun V` (`0` for $y \le 0$). -/
def h5Inv (V : ℝ → ℝ) (y : ℝ) : ℝ :=
  let _ := Classical.propDecidable (∃ t : ℝ, 0 < t ∧ h5Fun V t = y)
  if h : ∃ t : ℝ, 0 < t ∧ h5Fun V t = y then Classical.choose h else 0

/-- Strict positivity `0 < h5Inv V y` for `y > 0`. -/
theorem h5Inv_pos {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {y : ℝ} (hy : 0 < y) :
    0 < h5Inv V y := by
  rw [h5Inv]; split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact absurd (exists_pos_h5Fun_eq hV hy) h

/-- Right-inverse identity `h5Fun V (h5Inv V y) = y` for `y > 0`. -/
theorem h5Fun_h5Inv {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {y : ℝ} (hy : 0 < y) :
    h5Fun V (h5Inv V y) = y := by
  rw [h5Inv]; split_ifs with h
  · exact (Classical.choose_spec h).2
  · exact absurd (exists_pos_h5Fun_eq hV hy) h

/-- Left-inverse identity `h5Inv V (h5Fun V t) = t` for `t > 0`. -/
theorem h5Inv_h5Fun {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t : ℝ} (ht : 0 < t) :
    h5Inv V (h5Fun V t) = t :=
  (strictAntiOn_h5Fun hV).injOn (h5Inv_pos hV (h5Fun_pos hV ht)) ht
    (h5Fun_h5Inv hV (h5Fun_pos hV ht))

/-- Strict antitonicity of `h5Inv V` on `(0, ∞)`. -/
theorem strictAntiOn_h5Inv {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    StrictAntiOn (h5Inv V) (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle; push Not at hle
  have h1 := (strictAntiOn_h5Fun hV).antitoneOn (h5Inv_pos hV hy₁) (h5Inv_pos hV hy₂) hle
  rw [h5Fun_h5Inv hV hy₁, h5Fun_h5Inv hV hy₂] at h1; linarith

/-- Equivalence `h5Fun V t < y ↔ h5Inv V y < t` for `t, y > 0`. -/
theorem h5Fun_lt_iff_h5Inv_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V) {t y : ℝ}
    (ht : 0 < t) (hy : 0 < y) : h5Fun V t < y ↔ h5Inv V y < t := by
  conv_lhs => rw [← h5Fun_h5Inv hV hy]
  exact (strictAntiOn_h5Fun hV).lt_iff_gt ht (h5Inv_pos hV hy)

/-- Continuity of `h5Inv V` on `(0, ∞)`. -/
theorem continuousOn_h5Inv {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    ContinuousOn (h5Inv V) (Ioi 0) := by
  rw [isOpen_Ioi.continuousOn_iff]; intro y₀ hy₀; rw [Metric.continuousAt_iff]; intro ε hε
  let t₀ : ℝ := h5Inv V y₀
  have ht₀ : 0 < t₀ := h5Inv_pos hV hy₀
  let t₁ : ℝ := max (t₀ / 2) (t₀ - ε)
  let t₂ : ℝ := t₀ + ε
  have ht₁ : 0 < t₁ := lt_of_lt_of_le (half_pos ht₀) (le_max_left _ _)
  have ht₁_lt : t₁ < t₀ := max_lt (half_lt_self ht₀) (by linarith)
  have ht₂_gt : t₀ < t₂ := by dsimp [t₂]; linarith
  have hy_lo : h5Fun V t₂ < y₀ := by
    rw [← h5Fun_h5Inv hV hy₀]; exact strictAntiOn_h5Fun hV ht₀ (ht₀.trans ht₂_gt) ht₂_gt
  have hy_hi : y₀ < h5Fun V t₁ := by
    rw [← h5Fun_h5Inv hV hy₀]; exact strictAntiOn_h5Fun hV ht₁ ht₀ ht₁_lt
  refine ⟨min (y₀ - h5Fun V t₂) (h5Fun V t₁ - y₀), by positivity, fun y hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hy_lo' : h5Fun V t₂ < y := by
    linarith [(abs_lt.mp hdist).1, min_le_left (y₀ - h5Fun V t₂) (h5Fun V t₁ - y₀)]
  have hy_hi' : y < h5Fun V t₁ := by
    linarith [(abs_lt.mp hdist).2, min_le_right (y₀ - h5Fun V t₂) (h5Fun V t₁ - y₀)]
  have hy : 0 < y := (h5Fun_pos hV (ht₀.trans ht₂_gt)).trans hy_lo'
  have ht_hi : h5Inv V y < t₂ := (h5Fun_lt_iff_h5Inv_lt hV (ht₀.trans ht₂_gt) hy).mp hy_lo'
  have ht_lo : t₁ < h5Inv V y := by
    rw [← h5Inv_h5Fun hV ht₁]; exact strictAntiOn_h5Inv hV hy (h5Fun_pos hV ht₁) hy_hi'
  have ht₁_ge : t₀ - ε ≤ t₁ := le_max_right _ _
  rw [abs_lt]; constructor <;> dsimp [t₀, t₂] at * <;> linarith

/-- Limit $\lim_{y \to +\infty} h_5^{-1}(y) = 0$. -/
theorem tendsto_h5Inv_atTop {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Tendsto (h5Inv V) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  refine ⟨h5Fun V (ε / 2) + 1, fun y hy ↦ ?_⟩
  have hy_gt : h5Fun V (ε / 2) < y := by linarith
  have hy_pos : 0 < y := (h5Fun_pos hV (half_pos hε)).trans hy_gt
  have hlt : h5Inv V y < ε / 2 := (h5Fun_lt_iff_h5Inv_lt hV (half_pos hε) hy_pos).mp hy_gt
  rw [Real.dist_eq, sub_zero, abs_of_pos (h5Inv_pos hV hy_pos)]; linarith

/-- Absolute-convergence threshold time $\tilde{\tau}_{\mathcal{B}}(u_0) \ge 0$ (`0` when
$H(u_0) = c_0(H(u_0)) e_0$, else $h_5^{-1}(m_0^2 / \|H(u_0) - c_0(H(u_0)) e_0\|_{L^2})$). -/
def tauTildeB (V : ℝ → ℝ) (_hV : IsRegularPosPotential V) (u₀ : L2UnitInterval) : ℝ :=
  if ‖TauCeti.W1p.value (hopfTransform u₀) -
        fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖ = 0 then 0
  else h5Inv V (groundMin V ^ 2 /
    ‖TauCeti.W1p.value (hopfTransform u₀) -
      fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖)

/-- Unfolding identity for `tauTildeB`. -/
theorem tauTildeB_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval) :
    tauTildeB V hV u₀ =
      if ‖TauCeti.W1p.value (hopfTransform u₀) -
            fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖ = 0 then 0
      else h5Inv V (groundMin V ^ 2 /
        ‖TauCeti.W1p.value (hopfTransform u₀) -
          fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖) := by unfold tauTildeB; rfl

/-- Nonnegativity `0 ≤ tauTildeB V hV u₀`. -/
theorem tauTildeB_nonneg {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u₀ : L2UnitInterval) :
    0 ≤ tauTildeB V hV u₀ := by
  rw [tauTildeB_def]; split_ifs with hd
  · exact le_rfl
  · exact (h5Inv_pos hV (div_pos (pow_pos (groundMin_pos hV) 2)
      (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)))).le

private lemma continuous_hopfOrthNorm (V : ℝ → ℝ) :
    Continuous (fun u₀ : L2UnitInterval ↦
      ‖TauCeti.W1p.value (hopfTransform u₀) -
        fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖) := by
  have h1 : Continuous (fun u₀ : L2UnitInterval ↦ TauCeti.W1p.value (hopfTransform u₀)) := by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
      TauCeti.W1p.valueL.continuous.comp continuous_hopfTransform
  have h2 : Continuous (fun u₀ : L2UnitInterval ↦
      fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0) :=
    ((fourierCoeff V 0).continuous.comp continuous_hopfTransform).smul continuous_const
  exact (h1.sub h2).norm

/-- Continuity of `tauTildeB V hV : L2UnitInterval → ℝ`. -/
theorem continuous_tauTildeB {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    Continuous (tauTildeB V hV) := by
  let d : L2UnitInterval → ℝ := fun u₀ ↦
    ‖TauCeti.W1p.value (hopfTransform u₀) -
      fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖
  have hd_cont : Continuous d := continuous_hopfOrthNorm V
  rw [continuous_iff_continuousAt]; intro u₀
  by_cases hd0 : d u₀ = 0
  · rw [Metric.continuousAt_iff]; intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_h5Inv_atTop hV) ε hε
    let M₁ : ℝ := max 1 M
    have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hd_cont.continuousAt
      (groundMin V ^ 2 / M₁) (div_pos (pow_pos (groundMin_pos hV) 2) hM₁)
    refine ⟨δ, hδ, fun u hu ↦ ?_⟩
    have htau0 : tauTildeB V hV u₀ = 0 := by
      rw [tauTildeB_def]; exact ite_eq_left_iff.mpr (fun h ↦ absurd hd0 h)
    rw [htau0, Real.dist_eq, sub_zero, tauTildeB_def]; split_ifs with hdu
    · simpa only [abs_zero] using hε
    · have hdu' : d u ≠ 0 := hdu
      have hdu_pos : 0 < d u := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hdu')
      have hdu_lt : d u < groundMin V ^ 2 / M₁ := by
        have h1 := hδ_ball hu; rw [Real.dist_eq, hd0, sub_zero] at h1
        exact (abs_of_nonneg (norm_nonneg _)).symm.trans_lt h1
      have hM_le : M ≤ groundMin V ^ 2 / d u := by
        have h1 : M₁ < groundMin V ^ 2 / d u := (lt_div_iff₀ hdu_pos).mpr
          (by linarith [mul_comm (d u) M₁, (lt_div_iff₀ hM₁).mp hdu_lt])
        exact (le_max_right 1 M).trans h1.le
      simpa only [Real.dist_eq, sub_zero] using hM (groundMin V ^ 2 / d u) hM_le
  · have hd_pos : 0 < d u₀ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    have hcomp : ContinuousAt (fun u ↦ h5Inv V (groundMin V ^ 2 / d u)) u₀ :=
      ContinuousAt.comp (g := h5Inv V) (f := fun u ↦ groundMin V ^ 2 / d u)
        ((continuousOn_h5Inv hV).continuousAt
          (Ioi_mem_nhds (div_pos (pow_pos (groundMin_pos hV) 2) hd_pos)))
        (continuousAt_const.div hd_cont.continuousAt hd0)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.preimage hd_cont).mem_nhds hd0] with u hu
    rw [tauTildeB_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]

/-- For `t > tauTildeB V hV u₀` (`t > 0`), `h3Fun V t u₀ < 1`. -/
theorem h3Fun_lt_one_of_tauTildeB_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {u₀ : L2UnitInterval} {t : ℝ} (ht_tau : tauTildeB V hV u₀ < t) (ht : 0 < t) :
    h3Fun V t u₀ < 1 := by
  set d : ℝ := ‖TauCeti.W1p.value (hopfTransform u₀) -
    fourierCoeff V 0 (hopfTransform u₀) • eigenfuncL2 V 0‖
  have hm0 : 0 < groundMin V ^ 2 := pow_pos (groundMin_pos hV) 2
  have hcs : groundMin V ^ 2 * h3Fun V t u₀ ≤ h5Fun V t * d := groundMin_sq_mul_h3Fun_le hV u₀ ht
  by_cases hd : d = 0
  · have hle : groundMin V ^ 2 * h3Fun V t u₀ ≤ 0 := by simpa only [hd, mul_zero] using hcs
    nlinarith
  · have hd_pos : 0 < d := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
    have hinv_lt : h5Inv V (groundMin V ^ 2 / d) < t := by
      rwa [tauTildeB_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hd)] at ht_tau
    have hh5_lt : h5Fun V t < groundMin V ^ 2 / d :=
      (h5Fun_lt_iff_h5Inv_lt hV ht (div_pos hm0 hd_pos)).mpr hinv_lt
    have hprod_lt : h5Fun V t * d < groundMin V ^ 2 := (lt_div_iff₀ hd_pos).mp hh5_lt
    nlinarith

/-- Open neighbourhood $\tilde{\Omega}_{\mathcal{B}}(\theta_0) \subset L^2(0, 1)$ of the Burgers
stationary sink $s_0 = C(\tilde{f}_0)$. -/
def nhdOmegaTildeB (V : ℝ → ℝ) (_hV : IsRegularPosPotential V) (θ₀ : ℝ) : Set L2UnitInterval :=
  {u₀ : L2UnitInterval |
    ‖TauCeti.W1p.value (hopfTransform u₀) -
      TauCeti.W1p.value ((spatialMean (eigenfuncH1 V 0))⁻¹ • eigenfuncH1 V 0)‖ <
    groundMin V ^ 2 / h5Fun V θ₀}

/-- Unfolding identity for `nhdOmegaTildeB`. -/
theorem nhdOmegaTildeB_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V) (θ₀ : ℝ) :
    nhdOmegaTildeB V hV θ₀ =
      {u₀ : L2UnitInterval |
        ‖TauCeti.W1p.value (hopfTransform u₀) -
          TauCeti.W1p.value ((spatialMean (eigenfuncH1 V 0))⁻¹ • eigenfuncH1 V 0)‖ <
        groundMin V ^ 2 / h5Fun V θ₀} := by unfold nhdOmegaTildeB; rfl

/-- `nhdOmegaTildeB V hV θ₀` is open in `L²(0, 1)`. -/
theorem isOpen_nhdOmegaTildeB {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (θ₀ : ℝ) :
    IsOpen (nhdOmegaTildeB V hV θ₀) := by
  have h1 : Continuous (fun u₀ : L2UnitInterval ↦ TauCeti.W1p.value (hopfTransform u₀)) := by
    simpa only [Function.comp_def, TauCeti.W1p.valueL_apply] using
      TauCeti.W1p.valueL.continuous.comp continuous_hopfTransform
  rw [nhdOmegaTildeB_def]; exact isOpen_lt (h1.sub continuous_const).norm continuous_const

/-- The stationary Burgers sink `s₀ = C(f̃₀)` belongs to `nhdOmegaTildeB V hV θ₀` (`θ₀ > 0`). -/
theorem steadyBurgers_mem_nhdOmegaTildeB {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) :
    coleTransform ((spatialMean (eigenfuncH1 V 0))⁻¹ • eigenfuncH1 V 0) ∈
      nhdOmegaTildeB V hV θ₀ := by
  have hf0 : (spatialMean (eigenfuncH1 V 0))⁻¹ • eigenfuncH1 V 0 ∈ unitMeanPosH1Set :=
    inv_spatialMean_smul_mem_unitMeanPosH1Set (eigenfuncH1_zero_mem_posH1Set hV)
  rw [nhdOmegaTildeB_def]
  simp only [mem_ofPred_eq, hopfTransform_coleTransform hf0, sub_self, norm_zero]
  exact div_pos (pow_pos (groundMin_pos hV) 2) (h5Fun_pos hV hθ₀)

/-- Every `u₀ ∈ nhdOmegaTildeB V hV θ₀` (`θ₀ > 0`) satisfies `tauTildeB V hV u₀ < θ₀`. -/
theorem tauTildeB_lt_of_mem_nhdOmegaTildeB {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀) {u₀ : L2UnitInterval} (hu₀ : u₀ ∈ nhdOmegaTildeB V hV θ₀) :
    tauTildeB V hV u₀ < θ₀ := by
  set w : L2UnitInterval := TauCeti.W1p.value (hopfTransform u₀)
  set c₀ : ℝ := fourierCoeff V 0 (hopfTransform u₀)
  set s : ℝ := (spatialMean (eigenfuncH1 V 0))⁻¹
  have hw0 : ⟪w, eigenfuncL2 V 0⟫_ℝ = c₀ := by
    dsimp only [w, c₀]; rw [fourierCoeff_apply, real_inner_comm]
  have horth : ⟪w - c₀ • eigenfuncL2 V 0, (c₀ - s) • eigenfuncL2 V 0⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, norm_eigenfuncL2 hV 0, one_pow, mul_one, hw0]; ring
  have hpyth : ‖w - s • eigenfuncL2 V 0‖ ^ 2 =
      ‖w - c₀ • eigenfuncL2 V 0‖ ^ 2 + ‖(c₀ - s) • eigenfuncL2 V 0‖ ^ 2 := by
    have hsplit : w - s • eigenfuncL2 V 0 =
        (w - c₀ • eigenfuncL2 V 0) + (c₀ - s) • eigenfuncL2 V 0 := by rw [sub_smul]; abel
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  have hd_le : ‖w - c₀ • eigenfuncL2 V 0‖ ≤ ‖w - s • eigenfuncL2 V 0‖ :=
    le_of_sq_le_sq (by linarith [sq_nonneg ‖(c₀ - s) • eigenfuncL2 V 0‖]) (norm_nonneg _)
  have hs_val : TauCeti.W1p.value ((spatialMean (eigenfuncH1 V 0))⁻¹ • eigenfuncH1 V 0) =
      s • eigenfuncL2 V 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply, eigenfuncL2_def]
  rw [nhdOmegaTildeB_def] at hu₀
  have hu₀' : ‖w - s • eigenfuncL2 V 0‖ < groundMin V ^ 2 / h5Fun V θ₀ := by
    simpa only [mem_ofPred_eq, w, hs_val] using hu₀
  have hd_lt : ‖w - c₀ • eigenfuncL2 V 0‖ < groundMin V ^ 2 / h5Fun V θ₀ := hd_le.trans_lt hu₀'
  rw [tauTildeB_def]; split_ifs with hd0
  · exact hθ₀
  · have hd_pos : 0 < ‖w - c₀ • eigenfuncL2 V 0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
    have hh5_lt : h5Fun V θ₀ < groundMin V ^ 2 / ‖w - c₀ • eigenfuncL2 V 0‖ :=
      (lt_div_iff₀ hd_pos).mpr
        (by linarith [mul_comm (‖w - c₀ • eigenfuncL2 V 0‖) (h5Fun V θ₀),
          (lt_div_iff₀ (h5Fun_pos hV hθ₀)).mp hd_lt])
    exact (h5Fun_lt_iff_h5Inv_lt hV hθ₀
      (div_pos (pow_pos (groundMin_pos hV) 2) hd_pos)).mp hh5_lt

end SpectralThresholds

/-! ### 4. Ordered Geometric Expansion and Unconditional `sup`-Norm Convergence -/

section KoopmanConvergence

/-- Relative perturbation ratio
$\tilde{k}_{\mathcal{B}}(t, x) = \frac{e^{\mu_0 t} v(t, x) - c_0(v_0) e_0(x)}{c_0(v_0) e_0(x)}$
where $v(t, x) = \Phi^t_{\mathcal{H}}(H(u_0))(x)$. -/
def burgersRemainderRatio (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) (t x : ℝ) : ℝ :=
  (Real.exp (eigenval V 0 * t) * linearHeatEval V hV (hopfTransform u₀) t x -
    fourierCoeff V 0 (hopfTransform u₀) * eigenfunc V 0 x) /
  (fourierCoeff V 0 (hopfTransform u₀) * eigenfunc V 0 x)

/-- Unfolding identity for `burgersRemainderRatio`. -/
theorem burgersRemainderRatio_def (V : ℝ → ℝ) (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) (t x : ℝ) :
    burgersRemainderRatio V hV u₀ t x =
      (Real.exp (eigenval V 0 * t) * linearHeatEval V hV (hopfTransform u₀) t x -
        fourierCoeff V 0 (hopfTransform u₀) * eigenfunc V 0 x) /
      (fourierCoeff V 0 (hopfTransform u₀) * eigenfunc V 0 x) := by
  unfold burgersRemainderRatio; rfl

private lemma koopmanEigenval_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (ν : KoopmanIndex) :
    koopmanEigenval V ν =
      (eigenval V ν.q₀ - eigenval V 0) +
        ∑ i : Fin ν.m, (eigenval V (ν.tail i : ℕ) - eigenval V 0) := by
  let S : Finset ℕ := insert ν.q₀ (Finset.univ.image fun i : Fin ν.m ↦ (ν.tail i : ℕ))
  let v₀ : H1UnitInterval := ∑ q ∈ S, eigenfuncH1 V q
  have hfc : ∀ q ∈ S, fourierCoeff V q v₀ = 1 := fun q hq ↦ by
    simp only [v₀, map_sum, fourierCoeff_eigenfuncH1 hV q]
    rw [Finset.sum_eq_single q]
    · simp
    · intro r _ hrq; simp [Ne.symm hrq]
    · intro hnot; exact absurd hq hnot
  have hobs : linearHeatProductObs V ν v₀ = 1 := by
    rw [linearHeatProductObs_apply, hfc ν.q₀ (Finset.mem_insert_self _ _), one_mul]
    exact Finset.prod_eq_one fun i _ ↦
      hfc (ν.tail i : ℕ) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have h1 := congrArg (fun ϕ : C(H1UnitInterval, ℝ) ↦ ϕ v₀)
    (linearHeatKoopmanH1_linearHeatProductObs hV zero_le_one ν)
  rw [linearHeatKoopmanH1_apply, linearHeatProductObs_apply, ContinuousMap.smul_apply,
    smul_eq_mul, hobs, mul_one, fourierCoeff_linearHeatFlow hV zero_le_one v₀ ν.q₀,
    hfc ν.q₀ (Finset.mem_insert_self _ _), mul_one] at h1
  simp only [fourierCoeff_linearHeatFlow hV zero_le_one v₀,
    fun i : Fin ν.m ↦ hfc (ν.tail i : ℕ)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))),
    mul_one, ← Real.exp_sum, ← Real.exp_add] at h1
  have hexp_eq := Real.exp_injective h1
  simp only [Finset.sum_neg_distrib] at hexp_eq
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith [linearHeatEigenSum_eq_koopmanEigenval_add V ν]

private lemma exp_neg_koopmanEigenval_mul {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (ν : KoopmanIndex) (t : ℝ) :
    Real.exp (-koopmanEigenval V ν * t) =
      Real.exp (-(eigenval V ν.q₀ - eigenval V 0) * t) *
        ∏ i : Fin ν.m, Real.exp (-(eigenval V (ν.tail i : ℕ) - eigenval V 0) * t) := by
  rw [koopmanEigenval_eq hV ν, ← Real.exp_sum, ← Real.exp_add]
  congr 1; simp only [neg_add, add_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]

private lemma hasSum_burgersRemainderRatio {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum
      (fun n : ℕ ↦
        Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
          (fourierCoeff V (n + 1) (hopfTransform u₀) / fourierCoeff V 0 (hopfTransform u₀)) *
          (eigenfunc V (n + 1) x / eigenfunc V 0 x))
      (burgersRemainderRatio V hV u₀ t x) := by
  let c₀ : ℝ := fourierCoeff V 0 (hopfTransform u₀)
  have hc0 : c₀ ≠ 0 :=
    (fourierCoeff_zero_pos_of_mem_posH1Set hV (hopfTransform_mem_posH1Set u₀)).ne'
  have he0 : eigenfunc V 0 x ≠ 0 := (eigenfunc_zero_pos hV hx).ne'
  let f : ℕ → ℝ := fun n ↦
    Real.exp (-eigenval V n * t) * fourierCoeff V n (hopfTransform u₀) * eigenfunc V n x
  have h0 := hasSum_linearHeatEval hV (hopfTransform u₀) ht.le x
  have htail : HasSum (fun n ↦ f (n + 1)) (linearHeatEval V hV (hopfTransform u₀) t x - f 0) :=
    (hasSum_nat_add_iff (f := f) 1).mpr
      (by simpa only [Finset.sum_range_one, sub_add_cancel] using h0)
  have hexp0 : Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V 0 * t) = 1 := by
    rw [← Real.exp_add, show eigenval V 0 * t + -eigenval V 0 * t = 0 by ring, Real.exp_zero]
  have hrhs_eq :
      (linearHeatEval V hV (hopfTransform u₀) t x - f 0) * Real.exp (eigenval V 0 * t) /
        (c₀ * eigenfunc V 0 x) = burgersRemainderRatio V hV u₀ t x := by
    rw [burgersRemainderRatio_def]; dsimp only [f, c₀]
    calc (linearHeatEval V hV (hopfTransform u₀) t x -
            Real.exp (-eigenval V 0 * t) * fourierCoeff V 0 (hopfTransform u₀) *
              eigenfunc V 0 x) * Real.exp (eigenval V 0 * t) /
          (fourierCoeff V 0 (hopfTransform u₀) * eigenfunc V 0 x)
        = (Real.exp (eigenval V 0 * t) * linearHeatEval V hV (hopfTransform u₀) t x -
            (Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V 0 * t)) *
              (fourierCoeff V 0 (hopfTransform u₀) * eigenfunc V 0 x)) /
            (fourierCoeff V 0 (hopfTransform u₀) * eigenfunc V 0 x) := by ring
      _ = _ := by rw [hexp0, one_mul]
  have hscaled := ((htail.mul_right (Real.exp (eigenval V 0 * t))).div_const
    (c₀ * eigenfunc V 0 x))
  rw [hrhs_eq] at hscaled
  refine hscaled.congr_fun fun n ↦ ?_
  dsimp only [f]
  have hexp : Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V (n + 1) * t) =
      Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  exact (calc Real.exp (-eigenval V (n + 1) * t) * fourierCoeff V (n + 1) (hopfTransform u₀) *
        eigenfunc V (n + 1) x * Real.exp (eigenval V 0 * t) / (c₀ * eigenfunc V 0 x)
      = (Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V (n + 1) * t)) *
          (fourierCoeff V (n + 1) (hopfTransform u₀) / c₀) *
          (eigenfunc V (n + 1) x / eigenfunc V 0 x) := by field_simp [hc0, he0]
    _ = Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
          (fourierCoeff V (n + 1) (hopfTransform u₀) / c₀) *
          (eigenfunc V (n + 1) x / eigenfunc V 0 x) := by rw [hexp]).symm

private lemma abs_burgersRemainderRatio_term_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    |Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
        (fourierCoeff V (n + 1) (hopfTransform u₀) / fourierCoeff V 0 (hopfTransform u₀)) *
        (eigenfunc V (n + 1) x / eigenfunc V 0 x)| ≤
      (Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) / groundMin V ^ 2) *
        (1 + Real.sqrt (eigenval V (n + 1))) * |centeredBurgersCoeff V (n + 1) u₀| := by
  let c₀ : ℝ := fourierCoeff V 0 (hopfTransform u₀)
  have hc0 : 0 < c₀ := fourierCoeff_zero_pos_of_mem_posH1Set hV (hopfTransform_mem_posH1Set u₀)
  have he0 : 0 < eigenfunc V 0 x := eigenfunc_zero_pos hV hx
  have hm0 : 0 < groundMin V := groundMin_pos hV
  have h1 : |fourierCoeff V (n + 1) (hopfTransform u₀)| / c₀ ≤
      |centeredBurgersCoeff V (n + 1) u₀| / groundMin V :=
    div_le_div_of_nonneg_left (abs_nonneg _) hm0
      (groundMin_le_fourierCoeff_zero_of_mem_unitMeanPosH1Set hV
        (hopfTransform_mem_unitMeanPosH1Set u₀))
  have h2 : |eigenfunc V (n + 1) x| / eigenfunc V 0 x ≤
      (1 + Real.sqrt (eigenval V (n + 1))) / groundMin V :=
    (div_le_div_of_nonneg_right (abs_eigenfunc_le hV (n + 1) hx) he0.le).trans
      (div_le_div_of_nonneg_left (by positivity) hm0 (groundMin_le_eigenfunc_zero V hx))
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hc0, abs_div,
    abs_of_pos he0]
  calc Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
        (|fourierCoeff V (n + 1) (hopfTransform u₀)| / c₀) *
        (|eigenfunc V (n + 1) x| / eigenfunc V 0 x)
      ≤ Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
          (|centeredBurgersCoeff V (n + 1) u₀| / groundMin V) *
          ((1 + Real.sqrt (eigenval V (n + 1))) / groundMin V) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) h2
          (div_nonneg (abs_nonneg _) he0.le) (by positivity)
    _ = _ := by ring

/-- Pointwise remainder ratio bound `|k̃_ℬ(t, x)| ≤ h₃(t, u₀)` on `[0, 1]` for `t > 0`. -/
theorem abs_burgersRemainderRatio_le_h3Fun {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    |burgersRemainderRatio V hV u₀ t x| ≤ h3Fun V t u₀ := by
  have hh3_sum := summable_h3Fun hV u₀ ht
  have habs_sum : Summable
      (fun n : ℕ ↦
        |Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
          (fourierCoeff V (n + 1) (hopfTransform u₀) / fourierCoeff V 0 (hopfTransform u₀)) *
          (eigenfunc V (n + 1) x / eigenfunc V 0 x)|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_burgersRemainderRatio_term_le hV u₀ hx)
      hh3_sum
  have habs_sum' : Summable
      (fun n : ℕ ↦
        ‖Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
          (fourierCoeff V (n + 1) (hopfTransform u₀) / fourierCoeff V 0 (hopfTransform u₀)) *
          (eigenfunc V (n + 1) x / eigenfunc V 0 x)‖) :=
    habs_sum.congr fun _ ↦ (Real.norm_eq_abs _).symm
  have htsum := (hasSum_burgersRemainderRatio hV u₀ ht hx).tsum_eq
  calc |burgersRemainderRatio V hV u₀ t x|
      = |∑' n : ℕ,
          Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
            (fourierCoeff V (n + 1) (hopfTransform u₀) / fourierCoeff V 0 (hopfTransform u₀)) *
            (eigenfunc V (n + 1) x / eigenfunc V 0 x)| := congrArg abs htsum.symm
    _ ≤ ∑' n : ℕ,
          ‖Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) *
            (fourierCoeff V (n + 1) (hopfTransform u₀) / fourierCoeff V 0 (hopfTransform u₀)) *
            (eigenfunc V (n + 1) x / eigenfunc V 0 x)‖ := norm_tsum_le_tsum_norm habs_sum'
    _ ≤ ∑' n : ℕ,
          (Real.exp (-(eigenval V (n + 1) - eigenval V 0) * t) / groundMin V ^ 2) *
            (1 + Real.sqrt (eigenval V (n + 1))) * |centeredBurgersCoeff V (n + 1) u₀| :=
        habs_sum'.tsum_le_tsum
          (fun n ↦ (Real.norm_eq_abs _).trans_le (abs_burgersRemainderRatio_term_le hV u₀ hx n))
          hh3_sum
    _ = h3Fun V t u₀ := by rw [h3Fun, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]

private def finSuccEquiv (m : ℕ) : (ℕ+ × (Fin m → ℕ+)) ≃ (Fin (m + 1) → ℕ+) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i ↦ f i.succ)
  left_inv _ := Prod.ext rfl (funext fun _ ↦ by simp)
  right_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ by simp) i

private lemma summable_and_hasSum_fin_prod {a : ℕ+ → ℝ} (ha : Summable (fun q : ℕ+ ↦ |a q|)) :
    ∀ m : ℕ,
      Summable (fun tail : Fin m → ℕ+ ↦ ∏ i : Fin m, |a (tail i)|) ∧
      HasSum (fun tail : Fin m → ℕ+ ↦ ∏ i : Fin m, a (tail i)) ((∑' q : ℕ+, a q) ^ m)
  | 0 => ⟨Summable.of_finite, by
      simpa only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero] using
        hasSum_unique (fun _ : Fin 0 → ℕ+ ↦ (1 : ℝ))⟩
  | m + 1 => by
      obtain ⟨ih_sum, ih_has⟩ := summable_and_hasSum_fin_prod ha m
      let e := finSuccEquiv m
      have ha_norm : Summable (fun q : ℕ+ ↦ ‖a q‖) := ha.congr fun q ↦ (Real.norm_eq_abs _).symm
      have hprod_abs :
          Summable (fun p : ℕ+ × (Fin m → ℕ+) ↦ |a p.1| * ∏ i : Fin m, |a (p.2 i)|) :=
        (summable_prod_of_nonneg fun _ ↦ mul_nonneg (abs_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)).2
          ⟨fun q ↦ ih_sum.mul_left |a q|,
            (ha.mul_right (∑' tail : Fin m → ℕ+, ∏ i : Fin m, |a (tail i)|)).congr
              fun _ ↦ tsum_mul_left.symm⟩
      have hprod_norm :
          Summable (fun p : ℕ+ × (Fin m → ℕ+) ↦ ‖a p.1 * ∏ i : Fin m, a (p.2 i)‖) :=
        hprod_abs.congr fun p ↦ by rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
      have hhas_prod :
          HasSum (fun p : ℕ+ × (Fin m → ℕ+) ↦ a p.1 * ∏ i : Fin m, a (p.2 i))
            ((∑' q : ℕ+, a q) ^ (m + 1)) := by
        rw [pow_succ']; exact ha_norm.of_norm.hasSum.mul ih_has hprod_norm.of_norm
      have hprod_e : ∀ (g : ℕ+ → ℝ) (p : ℕ+ × (Fin m → ℕ+)),
          (∏ i : Fin (m + 1), g (e p i)) = g p.1 * ∏ i : Fin m, g (p.2 i) := fun g p ↦ by
        simp [e, finSuccEquiv, Fin.prod_univ_succ]
      have h1 : Summable ((fun tail : Fin (m + 1) → ℕ+ ↦ ∏ i : Fin (m + 1), |a (tail i)|) ∘ e) :=
        hprod_abs.congr fun p ↦ (hprod_e (fun q ↦ |a q|) p).symm
      have h2 : HasSum ((fun tail : Fin (m + 1) → ℕ+ ↦ ∏ i : Fin (m + 1), a (tail i)) ∘ e)
          ((∑' q : ℕ+, a q) ^ (m + 1)) :=
        hhas_prod.congr_fun fun p ↦ hprod_e a p
      exact ⟨e.summable_iff.mp h1, e.hasSum_iff.mp h2⟩

private lemma summable_sigma_fin_prod {β : ℕ+ → ℝ} (hβ_nn : ∀ q, 0 ≤ β q)
    (hβ_sum : Summable (fun q ↦ |β q|)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr_eq : ∑' q : ℕ+, β q = r) (c : ℝ) (hc : 0 ≤ c) :
    Summable (fun p : Σ m : ℕ, (Fin m → ℕ+) ↦ c * ∏ i : Fin p.1, β (p.2 i)) ∧
      (∑' p : Σ m : ℕ, (Fin m → ℕ+), c * ∏ i : Fin p.1, β (p.2 i)) = c * ∑' m : ℕ, r ^ m := by
  have hgeom : Summable (fun m : ℕ ↦ r ^ m) := summable_geometric_of_lt_one hr0 hr1
  have hrow : ∀ m : ℕ, (∑' tail : Fin m → ℕ+, c * ∏ i : Fin m, β (tail i)) = c * r ^ m := fun m ↦ by
    rw [tsum_mul_left, ((summable_and_hasSum_fin_prod hβ_sum m).2).tsum_eq, hr_eq]
  have hsum : Summable (fun p : Σ m : ℕ, (Fin m → ℕ+) ↦ c * ∏ i : Fin p.1, β (p.2 i)) :=
    (summable_sigma_of_nonneg fun _ ↦ mul_nonneg hc (Finset.prod_nonneg fun _ _ ↦ hβ_nn _)).2
      ⟨fun m ↦ ((summable_and_hasSum_fin_prod hβ_sum m).1.congr fun tail ↦
          Finset.prod_congr rfl fun i _ ↦ abs_of_nonneg (hβ_nn (tail i))).mul_left c,
        (hgeom.mul_left c).congr fun m ↦ (hrow m).symm⟩
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_sigma' (fun m ↦ hsum.sigma_factor m), ← tsum_mul_left]
  exact tsum_congr hrow

private lemma hasSum_derivWithin_linearHeatEval {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (v₀ : H1UnitInterval) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum
      (fun q₀ : ℕ ↦
        Real.exp (-eigenval V q₀ * t) * fourierCoeff V q₀ v₀ *
          derivWithin (eigenfunc V q₀) (Icc (0 : ℝ) 1) x)
      (derivWithin (fun y ↦ linearHeatEval V hV v₀ t y) (Icc (0 : ℝ) 1) x) := by
  have hsum_exp : Summable (fun q : ℕ ↦ (1 + eigenval V q) * Real.exp (-eigenval V q * t)) :=
    ((summable_pow_mul_exp hV ht 1).mul_left (Real.exp (-t * eigenval V 0))).congr fun q ↦ by
      rw [pow_one, ← mul_assoc, mul_comm (Real.exp (-t * eigenval V 0)), mul_assoc, ← Real.exp_add]
      congr 2; ring
  let c : ℕ → ℝ := fun q ↦ Real.exp (-eigenval V q * t) * fourierCoeff V q v₀
  have hfc_bd : ∀ q : ℕ, |fourierCoeff V q v₀| ≤ ‖TauCeti.W1p.value v₀‖ := fun q ↦ by
    rw [fourierCoeff_apply]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [norm_eigenfuncL2 hV q, one_mul])
  let u : ℕ → ℝ := fun q ↦
    (‖TauCeti.W1p.value v₀‖ * potConst V) * ((1 + eigenval V q) * Real.exp (-eigenval V q * t))
  have hu_sum : Summable u := hsum_exp.mul_left _
  have hu_bd : ∀ q : ℕ, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖c q * derivWithin (eigenfunc V q) (Icc (0 : ℝ) 1) y‖ ≤ u q := fun q y hy ↦ by
    rw [Real.norm_eq_abs, abs_mul]; dsimp only [c, u]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-eigenval V q * t) * |fourierCoeff V q v₀| *
          |derivWithin (eigenfunc V q) (Icc (0 : ℝ) 1) y|
        ≤ Real.exp (-eigenval V q * t) * ‖TauCeti.W1p.value v₀‖ *
            (potConst V * (1 + eigenval V q)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hfc_bd q) (Real.exp_pos _).le)
            (abs_derivWithin_eigenfunc_le hV q hy) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hd_cont : ∀ q : ℕ,
      ContinuousOn (derivWithin (eigenfunc V q) (Icc (0 : ℝ) 1)) (Icc 0 1) :=
    fun q ↦ (contDiffOn_eigenfunc hV q).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one)
      (by simp)
  have hc_cont : ∀ q : ℕ,
      ContinuousOn (fun y ↦ c q * derivWithin (eigenfunc V q) (Icc (0 : ℝ) 1) y) (Icc 0 1) :=
    fun q ↦ continuousOn_const.mul (hd_cont q)
  have hcont_tsum := continuousOn_tsum hc_cont hu_sum hu_bd
  have hftc : ∀ y ∈ Icc (0 : ℝ) 1,
      linearHeatEval V hV v₀ t y = linearHeatEval V hV v₀ t 0 +
        ∫ ξ in (0 : ℝ)..y, ∑' q, c q * derivWithin (eigenfunc V q) (Icc (0 : ℝ) 1) ξ := by
    intro y hy
    have hsub : Ioo (0 : ℝ) y ⊆ Icc (0 : ℝ) 1 :=
      Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hy.2)
    have hswap :
        ∫ ξ in (0 : ℝ)..y, (∑' q, c q * derivWithin (eigenfunc V q) (Icc (0 : ℝ) 1) ξ) =
          ∑' q, ∫ ξ in (0 : ℝ)..y, c q * derivWithin (eigenfunc V q) (Icc (0 : ℝ) 1) ξ := by
      simp_rw [intervalIntegral.integral_of_le hy.1, integral_Ioc_eq_integral_Ioo]
      refine (integral_tsum_of_summable_integral_norm
        (fun q ↦ (hc_cont q).integrableOn_Icc.mono_set hsub) ?_).symm
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) y)) :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun q ↦ ?_) (hu_sum.mul_left y)
      rw [← (show (∫ _ in Ioo (0 : ℝ) y, u q) = y * u q by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal hy.1])]
      exact setIntegral_mono_on ((hc_cont q).norm.integrableOn_Icc.mono_set hsub)
        (integrableOn_const (hs := by simp)) measurableSet_Ioo
        fun ξ hξ ↦ hu_bd q ξ ⟨hξ.1.le, hξ.2.le.trans hy.2⟩
    have hterm_ftc : ∀ q : ℕ,
        ∫ ξ in (0 : ℝ)..y, c q * derivWithin (eigenfunc V q) (Icc (0 : ℝ) 1) ξ =
          c q * eigenfunc V q y - c q * eigenfunc V q 0 := fun q ↦ by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
          ((continuousOn_eigenfunc hV q).mono (Icc_subset_Icc_right hy.2))
          (fun ξ hξ ↦ by
            have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 ξ := Icc_mem_nhds hξ.1 (hξ.2.trans_le hy.2)
            rw [derivWithin_of_mem_nhds hnhds]
            exact (((contDiffOn_eigenfunc hV q ξ
              (Ioo_subset_Icc_self ⟨hξ.1, hξ.2.trans_le hy.2⟩)).contDiffAt hnhds).differentiableAt
              (by simp)).hasDerivAt)
          (((hd_cont q).mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)]
      ring
    rw [hswap]; simp_rw [hterm_ftc]
    rw [(hasSum_linearHeatEval hV v₀ ht.le y).summable.tsum_sub
      (hasSum_linearHeatEval hV v₀ ht.le 0).summable,
      (hasSum_linearHeatEval hV v₀ ht.le y).tsum_eq,
      (hasSum_linearHeatEval hV v₀ ht.le 0).tsum_eq]
    ring
  have : Fact (x ∈ Icc (0 : ℝ) 1) := ⟨hx⟩
  have hd_at := ((intervalIntegral.integral_hasDerivWithinAt_right
    ((hcont_tsum.intervalIntegrable_of_Icc zero_le_one).mono_set (by
      rw [uIcc_of_le zero_le_one, uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2))
    ⟨Icc 0 1, self_mem_nhdsWithin, hcont_tsum.aestronglyMeasurable measurableSet_Icc⟩
    (hcont_tsum x hx)).const_add (linearHeatEval V hV v₀ t 0)).congr hftc (hftc x hx)
  rw [hd_at.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx)]
  exact (Summable.of_norm_bounded hu_sum fun q ↦ hu_bd q x hx).hasSum

/-- Ordered geometric-series Koopman expansion (`main.tex` `\label{proof4bis}`) under
`|k̃_ℬ(t, x)| < 1`. -/
theorem hasSum_ordered_burgersKoopman {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1)
    (hk : |burgersRemainderRatio V hV u₀ t x| < 1) :
    HasSum
      (fun q₀ : ℕ ↦
        ∑' m : ℕ, ∑' tail : Fin m → ℕ+,
          let ν : KoopmanIndex := ⟨q₀, m, tail⟩
          Real.exp (-koopmanEigenval V ν * t) * phiObservable V ν u₀ * burgersMode V ν x)
      (-2 * Real.exp (eigenval V 0 * t) *
          derivWithin (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y)
            (Icc (0 : ℝ) 1) x /
          (fourierCoeff V 0 (hopfTransform u₀) * eigenfunc V 0 x) /
        (1 + burgersRemainderRatio V hV u₀ t x)) := by
  let c₀ : ℝ := fourierCoeff V 0 (hopfTransform u₀)
  have hc0 : c₀ ≠ 0 :=
    (fourierCoeff_zero_pos_of_mem_posH1Set hV (hopfTransform_mem_posH1Set u₀)).ne'
  have he0 : eigenfunc V 0 x ≠ 0 := (eigenfunc_zero_pos hV hx).ne'
  let r : ℕ+ → ℝ := fun q ↦
    Real.exp (-(eigenval V (q : ℕ) - eigenval V 0) * t) *
      (fourierCoeff V (q : ℕ) (hopfTransform u₀) / c₀) *
      (eigenfunc V (q : ℕ) x / eigenfunc V 0 x)
  have hr_abs_sum : Summable (fun q : ℕ+ ↦ |r q|) :=
    Equiv.pnatEquivNat.symm.summable_iff.mp
      (Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_burgersRemainderRatio_term_le hV u₀ hx)
        (summable_h3Fun hV u₀ ht))
  have hr_tsum : ∑' q : ℕ+, r q = burgersRemainderRatio V hV u₀ t x :=
    (Equiv.pnatEquivNat.symm.tsum_eq r).symm.trans
      (hasSum_burgersRemainderRatio hV u₀ ht hx).tsum_eq
  have hgeom :
      HasSum (fun m : ℕ ↦ ∑' tail : Fin m → ℕ+, (-1 : ℝ) ^ m * ∏ i : Fin m, r (tail i))
        ((1 + burgersRemainderRatio V hV u₀ t x)⁻¹) := by
    have hg := hasSum_geometric_of_abs_lt_one
      (by rwa [abs_neg] : |-burgersRemainderRatio V hV u₀ t x| < 1)
    rw [sub_neg_eq_add] at hg
    refine hg.congr_fun fun m ↦ ?_
    rw [neg_pow, tsum_mul_left, ((summable_and_hasSum_fin_prod hr_abs_sum m).2).tsum_eq, hr_tsum,
      one_pow, mul_one, ← mul_pow, neg_one_mul]
  have hd_sum := ((hasSum_derivWithin_linearHeatEval hV (hopfTransform u₀) ht hx).mul_left
    (-2 * Real.exp (eigenval V 0 * t))).div_const (c₀ * eigenfunc V 0 x)
  have hfull := hd_sum.mul_right ((1 + burgersRemainderRatio V hV u₀ t x)⁻¹)
  rw [div_eq_mul_inv]
  refine hfull.congr_fun fun q₀ ↦ ?_
  rw [← (hgeom.mul_left _).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun tail ↦ ?_
  dsimp only [r, c₀] at hc0 ⊢
  rw [exp_neg_koopmanEigenval_mul hV ⟨q₀, m, tail⟩ t, phiObservable_apply, burgersMode_apply]
  dsimp only
  have hexp0 : Real.exp (eigenval V 0 * t) * Real.exp (-eigenval V q₀ * t) =
      Real.exp (-(eigenval V q₀ - eigenval V 0) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow1 : -2 * (-1 : ℝ) ^ m = 2 * (-1 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
  simp only [Finset.prod_mul_distrib]
  have hterm :
      -2 * Real.exp (eigenval V 0 * t) *
        (Real.exp (-eigenval V q₀ * t) * fourierCoeff V q₀ (hopfTransform u₀) *
          derivWithin (eigenfunc V q₀) (Icc (0 : ℝ) 1) x) /
        (fourierCoeff V 0 (hopfTransform u₀) * eigenfunc V 0 x) *
        ((-1 : ℝ) ^ m *
          ((∏ i : Fin m, Real.exp (-(eigenval V (tail i : ℕ) - eigenval V 0) * t)) *
            (∏ i : Fin m,
              fourierCoeff V (tail i : ℕ) (hopfTransform u₀) /
                fourierCoeff V 0 (hopfTransform u₀)) *
            ∏ i : Fin m, eigenfunc V (tail i : ℕ) x / eigenfunc V 0 x)) =
      (Real.exp (-(eigenval V q₀ - eigenval V 0) * t) *
          ∏ i : Fin m, Real.exp (-(eigenval V (tail i : ℕ) - eigenval V 0) * t)) *
        ((fourierCoeff V q₀ (hopfTransform u₀) / fourierCoeff V 0 (hopfTransform u₀)) *
          ∏ i : Fin m,
            fourierCoeff V (tail i : ℕ) (hopfTransform u₀) /
              fourierCoeff V 0 (hopfTransform u₀)) *
        (2 * (-1 : ℝ) ^ (m + 1) *
          (derivWithin (eigenfunc V q₀) (Icc (0 : ℝ) 1) x / eigenfunc V 0 x) *
          ∏ i : Fin m, eigenfunc V (tail i : ℕ) x / eigenfunc V 0 x) := by
    rw [← hexp0, ← hpow1]; field_simp [hc0, he0]
  exact hterm.symm

/-- Under `|k̃_ℬ(t, x)| < 1`, the ordered Burgers Koopman expansion equals `classicalCole`. -/
theorem hasSum_ordered_burgersKoopman_eq_classicalCole {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1)
    (hk : |burgersRemainderRatio V hV u₀ t x| < 1) :
    HasSum
      (fun q₀ : ℕ ↦
        ∑' m : ℕ, ∑' tail : Fin m → ℕ+,
          let ν : KoopmanIndex := ⟨q₀, m, tail⟩
          Real.exp (-koopmanEigenval V ν * t) * phiObservable V ν u₀ * burgersMode V ν x)
      (classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y) x) := by
  let c₀ : ℝ := fourierCoeff V 0 (hopfTransform u₀)
  have hc0 : c₀ ≠ 0 :=
    (fourierCoeff_zero_pos_of_mem_posH1Set hV (hopfTransform_mem_posH1Set u₀)).ne'
  have he0 : eigenfunc V 0 x ≠ 0 := (eigenfunc_zero_pos hV hx).ne'
  have hk_ne : 1 + burgersRemainderRatio V hV u₀ t x ≠ 0 := by linarith [(abs_lt.mp hk).1]
  have hv_ne : linearHeatEval V hV (hopfTransform u₀) t x ≠ 0 := by
    intro hv0; apply hk_ne
    rw [burgersRemainderRatio_def, hv0, mul_zero, zero_sub, neg_div,
      div_self (mul_ne_zero hc0 he0), add_neg_cancel]
  have hrhs :
      (-2 * Real.exp (eigenval V 0 * t) *
          derivWithin (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y)
            (Icc (0 : ℝ) 1) x /
          (fourierCoeff V 0 (hopfTransform u₀) * eigenfunc V 0 x) /
        (1 + burgersRemainderRatio V hV u₀ t x)) =
      classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y) x := by
    rw [classicalCole_apply, burgersRemainderRatio_def]
    dsimp only [c₀] at hc0
    have hexp0 : Real.exp (eigenval V 0 * t) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hc0, he0, hv_ne, hexp0]; ring
  rw [← hrhs]
  exact hasSum_ordered_burgersKoopman hV u₀ ht hx hk

/-- Supremum-norm absolute summability (`main.tex` `\label{finalKFB}`) over `KoopmanIndex`
whenever `t > 0` and `h3Fun V t u₀ < 1`. -/
theorem summable_abs_burgersKoopman_supNorm {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t : ℝ} (ht : 0 < t) (hh3 : h3Fun V t u₀ < 1) :
    Summable
      (fun ν : KoopmanIndex ↦
        Real.exp (-koopmanEigenval V ν * t) * |phiObservable V ν u₀| * supModeNorm V ν) := by
  let α : ℕ → ℝ := fun q₀ ↦
    Real.exp (-(eigenval V q₀ - eigenval V 0) * t) * |centeredBurgersCoeff V q₀ u₀| *
      (1 + eigenval V q₀)
  let β : ℕ+ → ℝ := fun q ↦
    (Real.exp (-(eigenval V (q : ℕ) - eigenval V 0) * t) / groundMin V ^ 2) *
      (1 + Real.sqrt (eigenval V (q : ℕ))) * |centeredBurgersCoeff V (q : ℕ) u₀|
  let C : ℝ := 2 * potConst V / groundMin V ^ 2
  have hC_nn : 0 ≤ C := div_nonneg (mul_nonneg zero_le_two (potConst_pos V).le) (sq_nonneg _)
  have hβ_nn : ∀ q : ℕ+, 0 ≤ β q := fun q ↦ by dsimp only [β]; positivity
  have hβ_sum : Summable β :=
    Equiv.pnatEquivNat.symm.summable_iff.mp ((summable_h3Fun hV u₀ ht).congr fun _ ↦ rfl)
  have hβ_abs_sum : Summable (fun q : ℕ+ ↦ |β q|) :=
    hβ_sum.congr fun q ↦ (abs_of_nonneg (hβ_nn q)).symm
  have hβ_tsum : ∑' q : ℕ+, β q = h3Fun V t u₀ := by
    rw [h3Fun, ite_eq_left_iff.mpr (fun h ↦ absurd ht h)]
    exact (Equiv.pnatEquivNat.symm.tsum_eq β).symm
  have hα_nn : ∀ q₀ : ℕ, 0 ≤ α q₀ := fun q₀ ↦
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      (by have := (eigenval_pos hV q₀).le; linarith)
  have hα_sum : Summable α := by
    let p : ℕ → ℝ := fun q₀ ↦ |centeredBurgersCoeff V q₀ u₀|
    let w : ℕ → ℝ := fun q₀ ↦ (1 + eigenval V q₀) * Real.exp (-(eigenval V q₀ - eigenval V 0) * t)
    have hp2 : Summable (fun q₀ ↦ p q₀ ^ 2) :=
      (hasSum_sq_centeredBurgersCoeff hV u₀).summable.congr fun q₀ ↦ by simp [p]
    have hw2 : Summable (fun q₀ ↦ w q₀ ^ 2) :=
      (summable_pow_mul_exp hV (by positivity : 0 < 2 * t) 2).congr fun q₀ ↦ by
        dsimp only [w]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    refine Summable.of_nonneg_of_le hα_nn (fun q₀ ↦ ?_) ((hp2.add hw2).div_const 2)
    have h1 : α q₀ = p q₀ * w q₀ := by dsimp only [α, p, w]; ring
    rw [h1]; nlinarith [sq_nonneg (p q₀ - w q₀)]
  let majorant : KoopmanIndex → ℝ := fun ν ↦ C * α ν.q₀ * ∏ i : Fin ν.m, β (ν.tail i)
  have hmaj_sum : Summable majorant := by
    refine koopmanIndexEquivSigma.symm.summable_iff.mp ?_
    refine (summable_sigma_of_nonneg fun _ ↦ mul_nonneg (mul_nonneg hC_nn (hα_nn _))
      (Finset.prod_nonneg fun _ _ ↦ hβ_nn _)).2
      ⟨fun q₀ ↦ (summable_sigma_fin_prod hβ_nn hβ_abs_sum (h3Fun_nonneg V t u₀) hh3 hβ_tsum
          (C * α q₀) (mul_nonneg hC_nn (hα_nn q₀))).1,
        ((hα_sum.mul_left C).mul_right (∑' m : ℕ, (h3Fun V t u₀) ^ m)).congr fun q₀ ↦ by
          change C * α q₀ * ∑' m : ℕ, h3Fun V t u₀ ^ m =
            ∑' p : Σ m : ℕ, (Fin m → ℕ+), C * α q₀ * ∏ i : Fin p.1, β (p.2 i)
          exact (summable_sigma_fin_prod hβ_nn hβ_abs_sum (h3Fun_nonneg V t u₀) hh3 hβ_tsum
            (C * α q₀) (mul_nonneg hC_nn (hα_nn q₀))).2.symm⟩
  refine Summable.of_nonneg_of_le
    (fun ν ↦ mul_nonneg (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (supModeNorm_nonneg hV ν))
    (fun ν ↦ ?_) hmaj_sum
  have hm0_ne : groundMin V ≠ 0 := (groundMin_pos hV).ne'
  calc Real.exp (-koopmanEigenval V ν * t) * |phiObservable V ν u₀| * supModeNorm V ν
      ≤ Real.exp (-koopmanEigenval V ν * t) *
          ((|centeredBurgersCoeff V ν.q₀ u₀| *
            ∏ i : Fin ν.m, |centeredBurgersCoeff V (ν.tail i : ℕ) u₀|) /
            (groundMin V) ^ (ν.m + 1)) *
          ((2 * potConst V / groundMin V) * (1 + eigenval V ν.q₀) *
            ∏ i : Fin ν.m, ((1 + Real.sqrt (eigenval V (ν.tail i : ℕ))) / groundMin V)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_phiObservable_le hV ν u₀) (Real.exp_pos _).le)
          (supModeNorm_le hV ν) (supModeNorm_nonneg hV ν)
          (mul_nonneg (Real.exp_pos _).le (div_nonneg
            (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _))
            (pow_nonneg (groundMin_pos hV).le _)))
    _ = majorant ν := by
        dsimp only [majorant, C, α, β]
        rw [exp_neg_koopmanEigenval_mul hV ν t, pow_succ, ← div_div, mul_div_assoc,
          show (groundMin V) ^ ν.m = ∏ _ : Fin ν.m, groundMin V by simp [Finset.prod_const],
          ← Finset.prod_div_distrib]
        have hprod_eq :
            (∏ i : Fin ν.m, Real.exp (-(eigenval V (ν.tail i : ℕ) - eigenval V 0) * t)) *
              (∏ i : Fin ν.m, |centeredBurgersCoeff V (ν.tail i : ℕ) u₀| / groundMin V) *
              (∏ i : Fin ν.m, (1 + Real.sqrt (eigenval V (ν.tail i : ℕ))) / groundMin V) =
            ∏ i : Fin ν.m,
              (Real.exp (-(eigenval V (ν.tail i : ℕ) - eigenval V 0) * t) / groundMin V ^ 2) *
                (1 + Real.sqrt (eigenval V (ν.tail i : ℕ))) *
                |centeredBurgersCoeff V (ν.tail i : ℕ) u₀| := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          field_simp [hm0_ne]
        calc (Real.exp (-(eigenval V ν.q₀ - eigenval V 0) * t) *
              ∏ i : Fin ν.m, Real.exp (-(eigenval V (ν.tail i : ℕ) - eigenval V 0) * t)) *
              (|centeredBurgersCoeff V ν.q₀ u₀| *
                (∏ i : Fin ν.m, |centeredBurgersCoeff V (ν.tail i : ℕ) u₀| / groundMin V) /
                groundMin V) *
              (2 * potConst V / groundMin V * (1 + eigenval V ν.q₀) *
                ∏ i : Fin ν.m, (1 + Real.sqrt (eigenval V (ν.tail i : ℕ))) / groundMin V)
            = (2 * potConst V / groundMin V ^ 2) *
                (Real.exp (-(eigenval V ν.q₀ - eigenval V 0) * t) *
                  |centeredBurgersCoeff V ν.q₀ u₀| * (1 + eigenval V ν.q₀)) *
                ((∏ i : Fin ν.m, Real.exp (-(eigenval V (ν.tail i : ℕ) - eigenval V 0) * t)) *
                  (∏ i : Fin ν.m, |centeredBurgersCoeff V (ν.tail i : ℕ) u₀| / groundMin V) *
                  (∏ i : Fin ν.m, (1 + Real.sqrt (eigenval V (ν.tail i : ℕ))) / groundMin V)) := by
              field_simp [hm0_ne]
          _ = _ := by rw [hprod_eq]

/-- Unconditional (`KoopmanIndex`-indexed) convergence of the Burgers Koopman series on `[0, 1]`
whenever `t > 0` and `h3Fun V t u₀ < 1`. -/
theorem hasSum_burgersKoopman {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t x : ℝ} (ht : 0 < t) (hx : x ∈ Icc (0 : ℝ) 1)
    (hh3 : h3Fun V t u₀ < 1) :
    HasSum (fun ν : KoopmanIndex ↦
        Real.exp (-koopmanEigenval V ν * t) * phiObservable V ν u₀ * burgersMode V ν x)
      (classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y) x) := by
  let f : KoopmanIndex → ℝ := fun ν ↦
    Real.exp (-koopmanEigenval V ν * t) * phiObservable V ν u₀ * burgersMode V ν x
  have hf_sum : Summable f :=
    Summable.of_norm_bounded (summable_abs_burgersKoopman_supNorm hV u₀ ht hh3) fun ν ↦ by
      rw [Real.norm_eq_abs]; dsimp only [f]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (abs_burgersMode_le_supModeNorm hV ν hx) (by positivity)
  have hk := (abs_burgersRemainderRatio_le_h3Fun hV u₀ ht hx).trans_lt hh3
  have hiter := hasSum_ordered_burgersKoopman_eq_classicalCole hV u₀ ht hx hk
  have hsigma := koopmanIndexEquivSigma.symm.summable_iff.mpr hf_sum
  have htsum_eq : ∑' ν : KoopmanIndex, f ν =
      classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y) x := by
    rw [← koopmanIndexEquivSigma.symm.tsum_eq f]
    change ∑' c, (f ∘ koopmanIndexEquivSigma.symm) c = _
    rw [hsigma.tsum_sigma' (fun q₀ ↦ hsigma.sigma_factor q₀)]
    simp_rw [fun q₀ ↦ (hsigma.sigma_factor q₀).tsum_sigma'
      (fun m ↦ (hsigma.sigma_factor q₀).sigma_factor m)]
    exact hiter.tsum_eq
  exact htsum_eq ▸ hf_sum.hasSum

/-- Unconditional convergence of the Burgers Koopman series for all `t > tauTildeB V hV u₀`
(`t > 0`). -/
theorem hasSum_burgersKoopman_of_tauTildeB_lt {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u₀ : L2UnitInterval) {t x : ℝ} (ht_tau : tauTildeB V hV u₀ < t) (ht : 0 < t)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum
      (fun ν : KoopmanIndex ↦
        Real.exp (-koopmanEigenval V ν * t) * phiObservable V ν u₀ * burgersMode V ν x)
      (classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y) x) :=
  hasSum_burgersKoopman hV u₀ ht hx (h3Fun_lt_one_of_tauTildeB_lt hV ht_tau ht)

/-- Unconditional convergence of the Burgers Koopman series for all `t > θ₀` whenever
`u₀ ∈ nhdOmegaTildeB V hV θ₀` (`θ₀ > 0`). -/
theorem hasSum_burgersKoopman_of_mem_nhdOmegaTildeB {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {θ₀ t x : ℝ} (hθ₀ : 0 < θ₀) {u₀ : L2UnitInterval} (hu₀ : u₀ ∈ nhdOmegaTildeB V hV θ₀)
    (ht : θ₀ < t) (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum
      (fun ν : KoopmanIndex ↦
        Real.exp (-koopmanEigenval V ν * t) * phiObservable V ν u₀ * burgersMode V ν x)
      (classicalCole (fun y ↦ linearHeatEval V hV (hopfTransform u₀) t y) x) :=
  hasSum_burgersKoopman_of_tauTildeB_lt hV u₀
    ((tauTildeB_lt_of_mem_nhdOmegaTildeB hV hθ₀ hu₀).trans ht) (hθ₀.trans ht) hx

end KoopmanConvergence

end Papers.arxiv_2110_11119
