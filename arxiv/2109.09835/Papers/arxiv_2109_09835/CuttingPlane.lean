module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilnura Usmanova, Maryam Kamgarpour, Andreas
   Krause, Kfir Yehuda Levy, "Fast Projection Onto Convex Smooth Constraints", arXiv:2109.09835v1,
   https://arxiv.org/abs/2109.09835. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Convex.Strong

/-!
# Cutting-Plane Method with Approximate Oracles and Concave Smoothness Bounds

Generic convergence theory of $\theta$-rate cutting-plane schemes equipped with approximate
gradient and value oracles on $\mathbb{R}^m$ (`EuclideanSpace ℝ (Fin m)`), coordinate box
separation oracles, concave smoothness gradient-suboptimality bounds, and one-dimensional concave
bisection on $[0, R]$ for `arXiv:2109.09835v1`, proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2109_09835.linfNorm`, `Papers.arxiv_2109_09835.linfBall`,
  `Papers.arxiv_2109_09835.volume_Icc_box`, `Papers.arxiv_2109_09835.volume_linfBall`:
  $\ell_\infty$ norm, closed $\ell_\infty$-balls on `EuclideanSpace ℝ (Fin m)`, the norm bridge
  `‖v‖ ≤ √m * linfNorm v`, and exact $m$-dimensional Lebesgue volume formulas.
* `Papers.arxiv_2109_09835.IsApproxGradOracle`, `Papers.arxiv_2109_09835.IsApproxValOracle`,
  `Papers.arxiv_2109_09835.IsSeparationOracle`, `Papers.arxiv_2109_09835.boxSepOracle`,
  `Papers.arxiv_2109_09835.isSeparationOracle_boxSepOracle`: $(\varepsilon_g, \varepsilon_v)$
  approximate gradient and value oracles, exact separation oracles, and the coordinate box
  separation oracle on $[0, R]^m$.
* `Papers.arxiv_2109_09835.CuttingPlaneSeq`, `Papers.arxiv_2109_09835.IsCuttingPlaneExec`,
  `Papers.arxiv_2109_09835.IsCuttingPlaneOutput`, `Papers.arxiv_2109_09835.cuttingPlaneOutput`,
  `Papers.arxiv_2109_09835.HasCuttingPlaneRate`, `Papers.arxiv_2109_09835.epsOptSet`,
  `Papers.arxiv_2109_09835.cuttingPlane_approx_convergence`,
  `Papers.arxiv_2109_09835.cuttingPlane_approx_convergence_fderiv`: cutting-plane execution
  model, $\theta$-rate volume contraction, concrete coordinate-halving instantiation, and the
  $4\varepsilon$ suboptimality guarantee after $T > \frac{m}{\theta}\log(R / r)$ rounds.
* `Papers.arxiv_2109_09835.norm_grad_sub_sq_le_two_mul_sub_of_concave_smooth`: squared gradient
  deviation bound `‖∇F(λ) - ∇F(λ_*)‖ ^ 2 ≤ 2 * L * (F(λ_*) - F(λ))` for $L$-smooth concave
  objectives over convex domains.
* `Papers.arxiv_2109_09835.bisect1DState`, `Papers.arxiv_2109_09835.bisect1DMid`,
  `Papers.arxiv_2109_09835.bisect1DOutput`,
  `Papers.arxiv_2109_09835.bisect1D_exact_convergence`,
  `Papers.arxiv_2109_09835.bisect1D_approx_dichotomy`,
  `Papers.arxiv_2109_09835.bisect1D_approx_convergence`: one-dimensional concave bisection on
  $[0, R]$ under exact and approximate gradient and value oracles.

## Source correspondence

From I. Usmanova, M. Kamgarpour, A. Krause, and K. Y. Levy, *Fast Projection Onto Convex Smooth
Constraints*, `arXiv:2109.09835v1`:

* `\label{alg:CuttingPlane}` (`main.tex`): `CuttingPlaneSeq`, `cuttingPlaneCutVec`,
  `IsCuttingPlaneExec`, `IsCuttingPlaneOutput`, `cuttingPlaneOutput`.
* `\label{alg:Main}` step (2) (`main.tex`): `boxSepOracle`, `isSeparationOracle_boxSepOracle`.
* `\label{def:rateCP}` (`main.tex`): `HasCuttingPlaneRate`, `coordHalvingSeq`,
  `isCuttingPlaneExec_and_rate_coordHalvingSeq`.
* `\label{lemma:CuttingApproximate}` (`main.tex`): `cuttingPlane_approx_convergence`,
  `cuttingPlane_approx_max_sub_le`, `cuttingPlane_approx_convergence_fderiv`,
  `cuttingPlaneOutput_approx_convergence`.
* `\label{lemma:GradIneqSmooth}` (`main.tex`, `appendix.tex`):
  `norm_grad_sub_sq_le_two_mul_sub_of_concave_smooth`.
* `\label{alg:1DimConc}` and `\label{eq:DualGuaranteesNormBall}` (`appendix.tex`):
  `bisect1DState`, `bisect1DMid`, `bisect1DOutput`, `bisect1D_exact_convergence`,
  `bisect1D_exact_convergence_of_steps`, `bisect1D_approx_dichotomy`,
  `bisect1D_approx_convergence`.

## Formalization Notes

None. Note that in the proof of the approximate cutting-plane guarantee (`main.tex`, Case 2), the
text writes $\mathrm{Vol}(M_1) = (R/2)^m$ for the initial $\ell_\infty$-ball of radius $R/2$
(side length $R$, true volume $R^m$) while simultaneously writing $r(\varepsilon)^m$ for the inner
$\ell_\infty$-ball of diameter $r(\varepsilon)$ (radius $r(\varepsilon)/2$, true volume
$r(\varepsilon)^m$); using the exact volume $R^m$ yields the stated threshold
$T > \frac{m}{\theta}\log(R / r(\varepsilon))$ directly without an extraneous factor of $2$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped BigOperators NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2109_09835

/-! ### $\ell_\infty$ Norm, Coordinate Boxes, and Lebesgue Volume on `EuclideanSpace ℝ (Fin m)` -/

section LinfAndVolume

/-- The $\ell_\infty$ norm $\max_{i \in \mathrm{Fin}\, m} |v_i|$ of a vector
`v : EuclideanSpace ℝ (Fin m)` (evaluating to `0` when `m = 0`). -/
noncomputable def linfNorm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ↑(Finset.univ.sup fun i : Fin m ↦ ‖v i‖₊)

/-- Defining formula for `linfNorm`. -/
theorem linfNorm_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    linfNorm v = ↑(Finset.univ.sup fun i : Fin m ↦ ‖v i‖₊) := rfl

/-- The $\ell_\infty$ norm is always nonnegative. -/
theorem linfNorm_nonneg {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : 0 ≤ linfNorm v :=
  norm_nonneg v.ofLp

@[simp, grind =]
theorem linfNorm_zero (m : ℕ) : linfNorm (0 : EuclideanSpace ℝ (Fin m)) = 0 :=
  norm_zero (E := Fin m → ℝ)

@[simp, grind =]
theorem linfNorm_neg {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : linfNorm (-v) = linfNorm v :=
  norm_neg v.ofLp

/-- Every coordinate magnitude `|v i|` is bounded above by `linfNorm v`. -/
theorem abs_apply_le_linfNorm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |v i| ≤ linfNorm v := by
  change |v.ofLp i| ≤ ‖v.ofLp‖
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v.ofLp i

/-- For `0 ≤ C`, `linfNorm v ≤ C` holds if and only if `|v i| ≤ C` for every coordinate `i`. -/
theorem linfNorm_le_iff {m : ℕ} {v : EuclideanSpace ℝ (Fin m)} {C : ℝ} (hC : 0 ≤ C) :
    linfNorm v ≤ C ↔ ∀ i : Fin m, |v i| ≤ C := by
  change ‖v.ofLp‖ ≤ C ↔ ∀ i : Fin m, |v.ofLp i| ≤ C
  simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (x := v.ofLp) hC)

/-- Triangle inequality for `linfNorm`. -/
theorem linfNorm_add_le {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    linfNorm (u + v) ≤ linfNorm u + linfNorm v :=
  norm_add_le u.ofLp v.ofLp

/-- Euclidean-to-$\ell_\infty$ norm comparison `‖v‖ ≤ √m * linfNorm v` on
`EuclideanSpace ℝ (Fin m)`. -/
theorem norm_le_sqrt_mul_linfNorm {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖v‖ ≤ Real.sqrt m * linfNorm v := by
  refine (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (Real.sqrt_nonneg _) (linfNorm_nonneg v))).1 ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
  calc ∑ i : Fin m, ‖v i‖ ^ 2
      ≤ ∑ _i : Fin m, linfNorm v ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [Real.norm_eq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) (linfNorm_nonneg v)).2 (abs_apply_le_linfNorm v i)
    _ = (m : ℝ) * linfNorm v ^ 2 := by simp

/-- Closed $\ell_\infty$-ball `{λ | ∀ i, |λ i - c i| ≤ rad}` of center `c` and coordinate radius
`rad` (so coordinate diameter / side length equals `2 * rad`). -/
def linfBall {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (rad : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {lam | ∀ i : Fin m, |lam i - c i| ≤ rad}

/-- Defining formula for `linfBall`. -/
theorem linfBall_def {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) (rad : ℝ) :
    linfBall c rad = {lam | ∀ i : Fin m, |lam i - c i| ≤ rad} := rfl

@[simp, grind =]
theorem mem_linfBall_iff {m : ℕ} {c lam : EuclideanSpace ℝ (Fin m)} {rad : ℝ} :
    lam ∈ linfBall c rad ↔ ∀ i : Fin m, |lam i - c i| ≤ rad := Iff.rfl

/-- Any two points in `linfBall c (R / 2)` (`0 ≤ R`) have $\ell_\infty$ distance at most `R`. -/
theorem linfNorm_sub_le_of_mem_linfBall_half {m : ℕ} {c x y : EuclideanSpace ℝ (Fin m)} {R : ℝ}
    (hR : 0 ≤ R) (hx : x ∈ linfBall c (R / 2)) (hy : y ∈ linfBall c (R / 2)) :
    linfNorm (x - y) ≤ R := by
  rw [linfNorm_le_iff hR]
  intro i
  change |x i - y i| ≤ R
  have htri : |x i - y i| ≤ |x i - c i| + |y i - c i| := by
    rw [show x i - y i = (x i - c i) - (y i - c i) by ring]
    exact abs_sub (x i - c i) (y i - c i)
  linarith [hx i, hy i]

/-- Any two points in `linfBall c (R / 2)` (`0 ≤ R`) have Euclidean distance at most `R * √m`. -/
theorem norm_sub_le_of_mem_linfBall_half {m : ℕ} {c x y : EuclideanSpace ℝ (Fin m)} {R : ℝ}
    (hR : 0 ≤ R) (hx : x ∈ linfBall c (R / 2)) (hy : y ∈ linfBall c (R / 2)) :
    ‖x - y‖ ≤ R * Real.sqrt m := by
  calc ‖x - y‖
      ≤ Real.sqrt m * linfNorm (x - y) := norm_le_sqrt_mul_linfNorm (x - y)
    _ ≤ Real.sqrt m * R := mul_le_mul_of_nonneg_left
        (linfNorm_sub_le_of_mem_linfBall_half hR hx hy) (Real.sqrt_nonneg _)
    _ = R * Real.sqrt m := mul_comm _ _

/-- The box `[0, R]^m` equals `linfBall (WithLp.toLp 2 fun _ ↦ R / 2) (R / 2)`. -/
theorem icc_zero_eq_linfBall {m : ℕ} (R : ℝ) :
    {lam : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, lam i ∈ Set.Icc 0 R} =
      linfBall (WithLp.toLp 2 fun _ : Fin m ↦ R / 2) (R / 2) := by
  ext lam
  simp only [Set.mem_ofPred_eq, mem_Icc, mem_linfBall_iff, abs_le]
  refine forall_congr' fun i ↦ ?_
  change (0 ≤ lam i ∧ lam i ≤ R) ↔ -(R / 2) ≤ lam i - R / 2 ∧ lam i - R / 2 ≤ R / 2
  constructor <;> intro h <;> constructor <;> linarith

/-- Exact $m$-dimensional Lebesgue volume of an axis-aligned closed box
`{λ : EuclideanSpace ℝ (Fin m) | ∀ i, λ i ∈ [a i, b i]}` with `a i ≤ b i`. -/
theorem volume_Icc_box {m : ℕ} (a b : Fin m → ℝ) (hab : ∀ i : Fin m, a i ≤ b i) :
    MeasureTheory.volume
        {lam : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, lam i ∈ Set.Icc (a i) (b i)} =
      ENNReal.ofReal (∏ i : Fin m, (b i - a i)) := by
  have hpre :
      {lam : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, lam i ∈ Set.Icc (a i) (b i)} =
        (@WithLp.ofLp 2 (Fin m → ℝ)) ⁻¹' Set.pi Set.univ (fun i : Fin m ↦ Set.Icc (a i) (b i)) := by
    ext lam
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
  have hmeas : MeasurableSet (Set.pi Set.univ (fun i : Fin m ↦ Set.Icc (a i) (b i))) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin m)).measure_preimage hmeas.nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Icc]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ sub_nonneg.2 (hab i)]

/-- Exact $m$-dimensional Lebesgue volume `(2 * rad) ^ m` of the closed $\ell_\infty$-ball
`linfBall c rad` (`0 ≤ rad`). -/
theorem volume_linfBall {m : ℕ} (c : EuclideanSpace ℝ (Fin m)) {rad : ℝ} (hrad : 0 ≤ rad) :
    MeasureTheory.volume (linfBall c rad) = ENNReal.ofReal ((2 * rad) ^ m) := by
  have heq : linfBall c rad =
      {lam : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, lam i ∈ Set.Icc (c i - rad) (c i + rad)} := by
    ext lam
    simp only [mem_linfBall_iff, abs_le, Set.mem_ofPred_eq, mem_Icc]
    exact forall_congr' fun _ ↦ ⟨fun h ↦ ⟨by linarith, by linarith⟩,
      fun h ↦ ⟨by linarith, by linarith⟩⟩
  rw [heq, volume_Icc_box (fun i ↦ c i - rad) (fun i ↦ c i + rad) (fun _ ↦ by linarith)]
  have hdiff : ∀ i : Fin m, c i + rad - (c i - rad) = 2 * rad := fun _ ↦ by ring
  simp [hdiff]

end LinfAndVolume

/-! ### Approximate Gradient/Value Oracles and Coordinate Box Separation Oracle -/

section Oracles

/-- An $\varepsilon_g$-approximate gradient oracle `Og` for `gradD` on a domain `D`:
`‖gradD lam - Og lam‖ ≤ εg` for every `lam ∈ D`. -/
def IsApproxGradOracle {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (gradD Og : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (εg : ℝ) : Prop :=
  ∀ lam ∈ D, ‖gradD lam - Og lam‖ ≤ εg

/-- Defining condition for `IsApproxGradOracle`. -/
theorem isApproxGradOracle_def {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (gradD Og : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) (εg : ℝ) :
    IsApproxGradOracle D gradD Og εg = (∀ lam ∈ D, ‖gradD lam - Og lam‖ ≤ εg) := rfl

@[simp, grind =] theorem isApproxGradOracle_iff {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {gradD Og : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {εg : ℝ} :
    IsApproxGradOracle D gradD Og εg ↔ ∀ lam ∈ D, ‖gradD lam - Og lam‖ ≤ εg := Iff.rfl

/-- An $\varepsilon_v$-approximate value oracle `Ov` for `d` on a domain `D`:
`|d lam - Ov lam| ≤ εv` for every `lam ∈ D`. -/
def IsApproxValOracle {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (d Ov : EuclideanSpace ℝ (Fin m) → ℝ) (εv : ℝ) : Prop :=
  ∀ lam ∈ D, |d lam - Ov lam| ≤ εv

/-- Defining condition for `IsApproxValOracle`. -/
theorem isApproxValOracle_def {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (d Ov : EuclideanSpace ℝ (Fin m) → ℝ) (εv : ℝ) :
    IsApproxValOracle D d Ov εv = (∀ lam ∈ D, |d lam - Ov lam| ≤ εv) := rfl

@[simp, grind =] theorem isApproxValOracle_iff {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {d Ov : EuclideanSpace ℝ (Fin m) → ℝ} {εv : ℝ} :
    IsApproxValOracle D d Ov εv ↔ ∀ lam ∈ D, |d lam - Ov lam| ≤ εv := Iff.rfl

/-- An exact separation oracle `Os` for a set `D`: for every query `lam ∉ D` and every feasible
point `z ∈ D`, `⟪Os lam, z - lam⟫ ≤ 0`. -/
def IsSeparationOracle {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ lam ∉ D, ∀ z ∈ D, ⟪Os lam, z - lam⟫ ≤ 0

/-- Defining condition for `IsSeparationOracle`. -/
theorem isSeparationOracle_def {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)) :
    IsSeparationOracle D Os = (∀ lam ∉ D, ∀ z ∈ D, ⟪Os lam, z - lam⟫ ≤ 0) := rfl

@[simp, grind =] theorem isSeparationOracle_iff {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} :
    IsSeparationOracle D Os ↔ ∀ lam ∉ D, ∀ z ∈ D, ⟪Os lam, z - lam⟫ ≤ 0 := Iff.rfl

/-- Coordinatewise separation oracle for the box `[0, R]^m`: coordinate `i` equals `1` if
`R < lam i`, `-1` if `lam i < 0`, and `0` on `[0, R]`. -/
noncomputable def boxSepOracle {m : ℕ} (R : ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ if R < lam i then 1 else if lam i < 0 then -1 else 0

/-- Defining formula for `boxSepOracle`. -/
theorem boxSepOracle_def {m : ℕ} (R : ℝ) (lam : EuclideanSpace ℝ (Fin m)) :
    boxSepOracle R lam =
      WithLp.toLp 2 (fun i : Fin m ↦ if R < lam i then 1 else if lam i < 0 then -1 else 0) := rfl

@[simp, grind =] theorem boxSepOracle_apply {m : ℕ} (R : ℝ) (lam : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    boxSepOracle R lam i = if R < lam i then 1 else if lam i < 0 then -1 else 0 := rfl

/-- Whenever `lam` violates at least one box bound of `[0, R]^m`, `boxSepOracle R lam` strictly
separates `lam` from `[0, R]^m`. -/
theorem inner_boxSepOracle_sub_lt_zero {m : ℕ} {R : ℝ} {lam z : EuclideanSpace ℝ (Fin m)}
    (hlam : lam ∉ {w : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, w i ∈ Set.Icc 0 R})
    (hz : z ∈ {w : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, w i ∈ Set.Icc 0 R}) :
    ⟪boxSepOracle R lam, z - lam⟫ < 0 := by
  simp only [Set.mem_ofPred_eq, mem_Icc] at hlam hz
  push Not at hlam
  obtain ⟨i₀, hi₀⟩ := hlam
  rw [PiLp.inner_apply]
  have hle : ∀ i : Fin m, inner ℝ (boxSepOracle R lam i) ((z - lam) i) ≤ 0 := fun i ↦ by
    have hzi := hz i
    change (z i - lam i) * (boxSepOracle R lam i) ≤ 0
    rw [boxSepOracle_apply]; split_ifs <;> linarith
  have hlt₀ : inner ℝ (boxSepOracle R lam i₀) ((z - lam) i₀) < 0 := by
    have hzi₀ := hz i₀
    change (z i₀ - lam i₀) * (boxSepOracle R lam i₀) < 0
    rw [boxSepOracle_apply]
    by_cases hgt : R < lam i₀
    · rw [ite_eq_left_iff.2 fun h ↦ absurd hgt h]; linarith
    · have hlt : lam i₀ < 0 := lt_of_not_ge fun hge0 ↦ not_lt.2 (not_lt.1 hgt) (hi₀ hge0)
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hgt, ite_eq_left_iff.2 fun h ↦ absurd hlt h]
      linarith
  simpa using Finset.sum_lt_sum (s := Finset.univ)
    (g := fun _ : Fin m ↦ (0 : ℝ)) (fun i _ ↦ hle i) ⟨i₀, Finset.mem_univ i₀, hlt₀⟩

/-- `boxSepOracle R` satisfies `IsSeparationOracle` for the coordinate box `[0, R]^m`. -/
theorem isSeparationOracle_boxSepOracle {m : ℕ} (R : ℝ) :
    IsSeparationOracle {lam : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, lam i ∈ Set.Icc 0 R}
      (boxSepOracle R) :=
  fun _ hlam _ hz ↦ (inner_boxSepOracle_sub_lt_zero hlam hz).le

end Oracles

/-! ### Cutting-Plane Method with Approximate Oracles and $\theta$-Rate Volume Contraction -/

section CuttingPlane

/-- Trajectory of localization sets `M` and query points `lam` of a cutting-plane method
(0-indexed so `M 0` and `lam 0` correspond to $M_1$ and $\lambda_1$). -/
@[ext] structure CuttingPlaneSeq (m : ℕ) where
  /-- Localization set $M_{t+1}$ at step $t$. -/
  M : ℕ → Set (EuclideanSpace ℝ (Fin m))
  /-- Query iterate $\lambda_{t+1}$ at step $t$. -/
  lam : ℕ → EuclideanSpace ℝ (Fin m)

/-- Cutting-plane normal vector $w_t$ at query `lam`: `-Og lam` on `D`, and `Os lam` outside `D`. -/
noncomputable def cuttingPlaneCutVec {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  @ite _ (lam ∈ D) (Classical.propDecidable _) (-Og lam) (Os lam)

/-- Defining formula for `cuttingPlaneCutVec`. -/
theorem cuttingPlaneCutVec_def {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (lam : EuclideanSpace ℝ (Fin m)) :
    cuttingPlaneCutVec D Og Os lam =
      @ite _ (lam ∈ D) (Classical.propDecidable _) (-Og lam) (Os lam) := rfl

@[simp, grind =] theorem cuttingPlaneCutVec_of_mem {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} (h : lam ∈ D) :
    cuttingPlaneCutVec D Og Os lam = -Og lam := by
  classical rw [cuttingPlaneCutVec_def, ite_eq_left_iff.2 fun hn ↦ absurd h hn]

@[simp, grind =] theorem cuttingPlaneCutVec_of_notMem {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {lam : EuclideanSpace ℝ (Fin m)} (h : lam ∉ D) :
    cuttingPlaneCutVec D Og Os lam = Os lam := by
  classical rw [cuttingPlaneCutVec_def, ite_eq_right_iff.2 fun hmem ↦ absurd hmem h]

/-- Valid `T`-round execution of the cutting-plane scheme with approximate gradient oracle `Og`
and separation oracle `Os` over `D`: `seq.lam 0 ∈ D`, `D ⊆ seq.M 0`, and at every step `t < T`,
`seq.lam t ∈ seq.M t` and `{z ∈ seq.M t | ⟪w_t, z - seq.lam t⟫ ≤ 0} ⊆ seq.M (t + 1)`. -/
def IsCuttingPlaneExec {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (T : ℕ) (seq : CuttingPlaneSeq m) : Prop :=
  seq.lam 0 ∈ D ∧ D ⊆ seq.M 0 ∧ ∀ t < T, seq.lam t ∈ seq.M t ∧
    {z ∈ seq.M t | ⟪cuttingPlaneCutVec D Og Os (seq.lam t), z - seq.lam t⟫ ≤ 0} ⊆ seq.M (t + 1)

/-- Defining condition for `IsCuttingPlaneExec`. -/
theorem isCuttingPlaneExec_def {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (T : ℕ) (seq : CuttingPlaneSeq m) :
    IsCuttingPlaneExec D Og Os T seq =
      (seq.lam 0 ∈ D ∧ D ⊆ seq.M 0 ∧ ∀ t < T, seq.lam t ∈ seq.M t ∧
        {z ∈ seq.M t | ⟪cuttingPlaneCutVec D Og Os (seq.lam t), z - seq.lam t⟫ ≤ 0} ⊆
          seq.M (t + 1)) := rfl

@[simp, grind =] theorem isCuttingPlaneExec_iff {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {T : ℕ} {seq : CuttingPlaneSeq m} :
    IsCuttingPlaneExec D Og Os T seq ↔
      seq.lam 0 ∈ D ∧ D ⊆ seq.M 0 ∧ ∀ t < T, seq.lam t ∈ seq.M t ∧
        {z ∈ seq.M t | ⟪cuttingPlaneCutVec D Og Os (seq.lam t), z - seq.lam t⟫ ≤ 0} ⊆
          seq.M (t + 1) := Iff.rfl

/-- Output selection specification $\bar{\lambda} \in \arg\max_{\lambda \in \{\lambda_0, \dots,
\lambda_{T-1}\} \cap D} O_v(\lambda)$ for a `T`-round cutting-plane run. -/
def IsCuttingPlaneOutput {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (Ov : EuclideanSpace ℝ (Fin m) → ℝ) (T : ℕ) (seq : CuttingPlaneSeq m)
    (lamBar : EuclideanSpace ℝ (Fin m)) : Prop :=
  (∃ t < T, seq.lam t ∈ D ∧ lamBar = seq.lam t) ∧
    ∀ t < T, seq.lam t ∈ D → Ov (seq.lam t) ≤ Ov lamBar

/-- Defining condition for `IsCuttingPlaneOutput`. -/
theorem isCuttingPlaneOutput_def {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (Ov : EuclideanSpace ℝ (Fin m) → ℝ) (T : ℕ) (seq : CuttingPlaneSeq m)
    (lamBar : EuclideanSpace ℝ (Fin m)) :
    IsCuttingPlaneOutput D Ov T seq lamBar =
      ((∃ t < T, seq.lam t ∈ D ∧ lamBar = seq.lam t) ∧
        ∀ t < T, seq.lam t ∈ D → Ov (seq.lam t) ≤ Ov lamBar) := rfl

@[simp, grind =] theorem isCuttingPlaneOutput_iff {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {Ov : EuclideanSpace ℝ (Fin m) → ℝ} {T : ℕ} {seq : CuttingPlaneSeq m}
    {lamBar : EuclideanSpace ℝ (Fin m)} :
    IsCuttingPlaneOutput D Ov T seq lamBar ↔
      (∃ t < T, seq.lam t ∈ D ∧ lamBar = seq.lam t) ∧
        ∀ t < T, seq.lam t ∈ D → Ov (seq.lam t) ≤ Ov lamBar := Iff.rfl

/-- Recursive index selector scanning `0, ..., T - 1` and choosing the feasible index `t`
(`seq.lam t ∈ D`) with largest approximate value `Ov (seq.lam t)`. -/
noncomputable def cuttingPlaneBestIdx {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (Ov : EuclideanSpace ℝ (Fin m) → ℝ) (seq : CuttingPlaneSeq m) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | t + 2 =>
    let best := cuttingPlaneBestIdx D Ov seq (t + 1)
    @ite _ (seq.lam (t + 1) ∈ D ∧ Ov (seq.lam best) < Ov (seq.lam (t + 1)))
      (Classical.propDecidable _) (t + 1) best

/-- Canonical selector returning a feasible iterate `seq.lam t` (`t < T`, `seq.lam t ∈ D`) that
maximizes the approximate value oracle `Ov` whenever `0 < T` and `seq.lam 0 ∈ D` (falling back to
`seq.lam 0` when `T = 0`). -/
noncomputable def cuttingPlaneOutput {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (Ov : EuclideanSpace ℝ (Fin m) → ℝ) (T : ℕ) (seq : CuttingPlaneSeq m) :
    EuclideanSpace ℝ (Fin m) :=
  seq.lam (cuttingPlaneBestIdx D Ov seq T)

/-- Defining formula for `cuttingPlaneOutput`. -/
theorem cuttingPlaneOutput_def {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (Ov : EuclideanSpace ℝ (Fin m) → ℝ) (T : ℕ) (seq : CuttingPlaneSeq m) :
    cuttingPlaneOutput D Ov T seq = seq.lam (cuttingPlaneBestIdx D Ov seq T) := rfl

private lemma cuttingPlaneBestIdx_spec {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {Ov : EuclideanSpace ℝ (Fin m) → ℝ} {seq : CuttingPlaneSeq m} (h0 : seq.lam 0 ∈ D) :
    ∀ {T : ℕ}, 0 < T →
      cuttingPlaneBestIdx D Ov seq T < T ∧ seq.lam (cuttingPlaneBestIdx D Ov seq T) ∈ D ∧
        ∀ t < T, seq.lam t ∈ D → Ov (seq.lam t) ≤ Ov (seq.lam (cuttingPlaneBestIdx D Ov seq T))
  | 0, hT => absurd hT (lt_irrefl 0)
  | 1, _ => ⟨Nat.zero_lt_one, h0, fun _ ht _ ↦ by rw [Nat.lt_one_iff.1 ht]; exact le_rfl⟩
  | k + 2, _ => by
      rcases cuttingPlaneBestIdx_spec h0 (Nat.succ_pos k) with ⟨hlt, hmem, hmax⟩
      simp only [cuttingPlaneBestIdx]
      split_ifs with hcond
      · refine ⟨Nat.lt_succ_self (k + 1), hcond.1, fun t ht htD ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with htk | rfl
        · exact (hmax t htk htD).trans hcond.2.le
        · exact le_rfl
      · refine ⟨Nat.lt_succ_of_lt hlt, hmem, fun t ht htD ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with htk | rfl
        · exact hmax t htk htD
        · exact not_lt.1 fun hgt ↦ hcond ⟨htD, hgt⟩

/-- When `0 < T` and `seq.lam 0 ∈ D`, `cuttingPlaneOutput D Ov T seq` satisfies
`IsCuttingPlaneOutput D Ov T seq`. -/
theorem isCuttingPlaneOutput_cuttingPlaneOutput {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {Ov : EuclideanSpace ℝ (Fin m) → ℝ} {T : ℕ} {seq : CuttingPlaneSeq m}
    (hT : 0 < T) (h0 : seq.lam 0 ∈ D) :
    IsCuttingPlaneOutput D Ov T seq (cuttingPlaneOutput D Ov T seq) := by
  rw [cuttingPlaneOutput_def]
  rcases cuttingPlaneBestIdx_spec (Ov := Ov) h0 hT with ⟨hlt, hmem, hmax⟩
  exact ⟨⟨_, hlt, hmem, rfl⟩, hmax⟩

/-- $\theta$-rate volume contraction of a cutting-plane localization sequence `M`:
`0 < θ` and `volume (M t) ≤ ENNReal.ofReal (Real.exp (-θ * t)) * volume (M 0)` for all `t : ℕ`. -/
def HasCuttingPlaneRate {m : ℕ} (θ : ℝ) (M : ℕ → Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  0 < θ ∧ ∀ t : ℕ,
    MeasureTheory.volume (M t) ≤
      ENNReal.ofReal (Real.exp (-θ * (t : ℝ))) * MeasureTheory.volume (M 0)

/-- Defining condition for `HasCuttingPlaneRate`. -/
theorem hasCuttingPlaneRate_def {m : ℕ} (θ : ℝ) (M : ℕ → Set (EuclideanSpace ℝ (Fin m))) :
    HasCuttingPlaneRate θ M =
      (0 < θ ∧ ∀ t : ℕ,
        MeasureTheory.volume (M t) ≤
          ENNReal.ofReal (Real.exp (-θ * (t : ℝ))) * MeasureTheory.volume (M 0)) := rfl

@[simp, grind =] theorem hasCuttingPlaneRate_iff {m : ℕ} {θ : ℝ}
    {M : ℕ → Set (EuclideanSpace ℝ (Fin m))} :
    HasCuttingPlaneRate θ M ↔
      0 < θ ∧ ∀ t : ℕ,
        MeasureTheory.volume (M t) ≤
          ENNReal.ofReal (Real.exp (-θ * (t : ℝ))) * MeasureTheory.volume (M 0) := Iff.rfl

/-- Concrete coordinate-0 halving cutting-plane witness on `[0, R]^m` (`0 < m`): step `t`
maintains `[0, R / 2 ^ t] × [0, R]^{m-1}` and queries `(R / 2 ^ (t + 1), R / 2, ..., R / 2)`. -/
noncomputable def coordHalvingSeq {m : ℕ} (hm : 0 < m) (R : ℝ) : CuttingPlaneSeq m where
  M t := {lam | ∀ i : Fin m,
    lam i ∈ Set.Icc 0 (if i = ⟨0, hm⟩ then R / (2 : ℝ) ^ t else R)}
  lam t := WithLp.toLp 2 fun i : Fin m ↦
    if i = ⟨0, hm⟩ then R / (2 : ℝ) ^ (t + 1) else R / 2

/-- `coordHalvingSeq hm R` (`0 < R`) is a valid cutting-plane execution on `[0, R]^m` with rate
`θ = Real.log 2` for the linear concave objective `d(λ) = -λ_0` (gradient `-e_0`). -/
theorem isCuttingPlaneExec_and_rate_coordHalvingSeq {m : ℕ} (hm : 0 < m) {R : ℝ} (hR : 0 < R)
    (T : ℕ) :
    let D : Set (EuclideanSpace ℝ (Fin m)) := {lam | ∀ i : Fin m, lam i ∈ Set.Icc 0 R}
    let e0 : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun i : Fin m ↦ if i = ⟨0, hm⟩ then -1 else 0
    IsCuttingPlaneExec D (fun _ ↦ e0) (boxSepOracle R) T (coordHalvingSeq hm R) ∧
      HasCuttingPlaneRate (Real.log 2) (coordHalvingSeq hm R).M := by
  dsimp only
  set D : Set (EuclideanSpace ℝ (Fin m)) := {lam | ∀ i : Fin m, lam i ∈ Set.Icc 0 R}
  set e0 : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i : Fin m ↦ if i = ⟨0, hm⟩ then -1 else 0
  have hlamD : ∀ t : ℕ, (coordHalvingSeq hm R).lam t ∈ D := fun t i ↦ by
    change (if i = ⟨0, hm⟩ then R / (2 : ℝ) ^ (t + 1) else R / 2) ∈ Set.Icc 0 R
    rw [mem_Icc]; split_ifs
    · exact ⟨by positivity, div_le_self hR.le (one_le_pow₀ (by norm_num))⟩
    · exact ⟨by linarith, by linarith⟩
  refine ⟨⟨hlamD 0, fun lam hlam i ↦ by simpa [coordHalvingSeq] using hlam i, fun t _ ↦ ?_⟩,
    ⟨Real.log_pos (by norm_num), fun t ↦ ?_⟩⟩
  · refine ⟨fun i ↦ ?_, fun z ⟨hzM, hcut⟩ i ↦ ?_⟩
    · change (if i = ⟨0, hm⟩ then R / (2 : ℝ) ^ (t + 1) else R / 2) ∈
        Set.Icc 0 (if i = ⟨0, hm⟩ then R / (2 : ℝ) ^ t else R)
      rw [mem_Icc]; split_ifs
      · rw [pow_succ, ← div_div]
        exact ⟨by positivity, by linarith [show 0 ≤ R / (2 : ℝ) ^ t by positivity]⟩
      · exact ⟨by linarith, by linarith⟩
    · rw [cuttingPlaneCutVec_of_mem (hlamD t)] at hcut
      have hinner : ⟪-e0, z - (coordHalvingSeq hm R).lam t⟫ =
          z ⟨0, hm⟩ - R / (2 : ℝ) ^ (t + 1) := by
        rw [PiLp.inner_apply, Finset.sum_eq_single ⟨0, hm⟩]
        · change (z ⟨0, hm⟩ -
              (if (⟨0, hm⟩ : Fin m) = ⟨0, hm⟩ then R / (2 : ℝ) ^ (t + 1) else R / 2)) *
            (-(if (⟨0, hm⟩ : Fin m) = ⟨0, hm⟩ then (-1 : ℝ) else 0)) =
            z ⟨0, hm⟩ - R / (2 : ℝ) ^ (t + 1); simp
        · intro j _ hj
          change (z j - _) * (-(if j = ⟨0, hm⟩ then (-1 : ℝ) else 0)) = 0
          rw [ite_eq_right_iff.2 fun h ↦ absurd h hj]; simp
        · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
      rw [hinner] at hcut
      have hzi : z i ∈ Set.Icc 0 (if i = ⟨0, hm⟩ then R / (2 : ℝ) ^ t else R) := hzM i
      change z i ∈ Set.Icc 0 (if i = ⟨0, hm⟩ then R / (2 : ℝ) ^ (t + 1) else R)
      rw [mem_Icc] at hzi ⊢
      split_ifs with hi0
      · subst hi0; exact ⟨hzi.1, by linarith⟩
      · simpa only [ite_eq_right_iff.2 fun h ↦ absurd h hi0] using hzi
  · have hvol : ∀ k : ℕ, MeasureTheory.volume ((coordHalvingSeq hm R).M k) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k * R ^ m) := fun k ↦ by
      simp only [coordHalvingSeq]
      rw [volume_Icc_box (fun _ ↦ 0)
        (fun i : Fin m ↦ if i = ⟨0, hm⟩ then R / (2 : ℝ) ^ k else R)
        (fun _ ↦ by split_ifs <;> positivity)]
      congr 1
      have hprod : (∏ i : Fin m, ((if i = ⟨0, hm⟩ then R / (2 : ℝ) ^ k else R) - 0)) =
          (∏ i : Fin m, (if i = ⟨0, hm⟩ then (2 : ℝ)⁻¹ ^ k else 1) * R) :=
        Finset.prod_congr rfl fun _ _ ↦ by
          split_ifs
          · rw [div_eq_mul_inv, inv_pow]; ring
          · ring
      rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
      congr 1
      rw [Finset.prod_eq_single ⟨0, hm⟩]
      · simp
      · intro j _ hj; simp [hj]
      · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
    rw [hvol t, hvol 0, pow_zero, one_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      show -Real.log 2 * (t : ℝ) = (t : ℝ) * Real.log (2 : ℝ)⁻¹ by rw [Real.log_inv]; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2⁻¹)]

/-- Set $D_\varepsilon = \{\lambda \in D : d(\lambda) \ge d(\lambda_*) - \varepsilon\}$ of
$\varepsilon$-optimal feasible solutions relative to a reference point `lamStar`. -/
def epsOptSet {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (d : EuclideanSpace ℝ (Fin m) → ℝ) (lamStar : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) :=
  {lam ∈ D | d lamStar - ε ≤ d lam}

/-- Defining formula for `epsOptSet`. -/
theorem epsOptSet_def {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (d : EuclideanSpace ℝ (Fin m) → ℝ) (lamStar : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    epsOptSet D d lamStar ε = {lam ∈ D | d lamStar - ε ≤ d lam} := rfl

@[simp, grind =]
theorem mem_epsOptSet_iff {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {d : EuclideanSpace ℝ (Fin m) → ℝ} {lamStar lam : EuclideanSpace ℝ (Fin m)} {ε : ℝ} :
    lam ∈ epsOptSet D d lamStar ε ↔ lam ∈ D ∧ d lamStar - ε ≤ d lam := Iff.rfl

/-- Every $\varepsilon$-optimal feasible point belongs to `D`. -/
theorem epsOptSet_subset {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (d : EuclideanSpace ℝ (Fin m) → ℝ) (lamStar : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    epsOptSet D d lamStar ε ⊆ D := fun _ h ↦ h.1

/-- **Approximate Cutting-Plane Convergence:** if `D` lies in an $\ell_\infty$-ball of diameter
`R > 0`, `epsOptSet D d lamStar ε` contains an $\ell_\infty$-ball of diameter `r > 0`, `d`
satisfies the concave supergradient inequality with `gradD` on `D`, `Og` and `Ov` have accuracies
`εg ≤ ε / (R * √m)` and `εv ≤ ε`, `Os` is a separation oracle for `D`, `seq` is a `T`-round
cutting-plane execution with rate `θ` and `volume (seq.M 0) ≤ R ^ m`, and
`T > (m / θ) * log (R / r)`, then any valid output `lamBar` satisfies `lamBar ∈ D` and
`d lamStar - d lamBar ≤ 4 * ε`. -/
theorem cuttingPlane_approx_convergence {m T : ℕ} {R r ε εg εv θ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin m))} {d Ov : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradD Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {lam1 lamStar c lamBar : EuclideanSpace ℝ (Fin m)} {seq : CuttingPlaneSeq m}
    (hm : 0 < m) (hR : 0 < R) (hr : 0 < r) (hD_sub : D ⊆ linfBall lam1 (R / 2))
    (hM0_vol : MeasureTheory.volume (seq.M 0) ≤ ENNReal.ofReal (R ^ m))
    (hball_opt : linfBall c (r / 2) ⊆ epsOptSet D d lamStar ε)
    (hconc : ∀ x ∈ D, ∀ y ∈ D, d y ≤ d x + ⟪gradD x, y - x⟫)
    (hOg : IsApproxGradOracle D gradD Og εg) (hεg : εg ≤ ε / (R * Real.sqrt m))
    (hOv : IsApproxValOracle D d Ov εv) (hεv : εv ≤ ε) (hOs : IsSeparationOracle D Os)
    (hexec : IsCuttingPlaneExec D Og Os T seq) (hrate : HasCuttingPlaneRate θ seq.M)
    (hT : ((m : ℝ) / θ) * Real.log (R / r) < (T : ℝ))
    (hout : IsCuttingPlaneOutput D Ov T seq lamBar) :
    lamBar ∈ D ∧ d lamStar - d lamBar ≤ 4 * ε := by
  rcases hout with ⟨⟨tBar, _, hlamBarD, rfl⟩, hBarMax⟩
  refine ⟨hlamBarD, ?_⟩
  by_cases hcase1 : ∃ t < T, seq.lam t ∈ D ∧
      ∃ lamEps ∈ epsOptSet D d lamStar ε, 0 ≤ ⟪Og (seq.lam t), seq.lam t - lamEps⟫
  · rcases hcase1 with ⟨t, htT, hlamtD, lamEps, ⟨hlamEpsD, hlamEpsOpt⟩, hgt_nonneg⟩
    have hconc_rev : d (seq.lam t) ≥ d lamEps + ⟪gradD (seq.lam t), seq.lam t - lamEps⟫ := by
      have hc := hconc (seq.lam t) hlamtD lamEps hlamEpsD
      rw [show lamEps - seq.lam t = -(seq.lam t - lamEps) by abel, inner_neg_right] at hc
      linarith
    have hsplit : ⟪gradD (seq.lam t), seq.lam t - lamEps⟫ =
        ⟪Og (seq.lam t), seq.lam t - lamEps⟫ +
          ⟪gradD (seq.lam t) - Og (seq.lam t), seq.lam t - lamEps⟫ := by
      rw [inner_sub_left]; ring
    have hdist : ‖seq.lam t - lamEps‖ ≤ R * Real.sqrt m :=
      norm_sub_le_of_mem_linfBall_half hR.le (hD_sub hlamtD) (hD_sub hlamEpsD)
    have herr_norm : ‖gradD (seq.lam t) - Og (seq.lam t)‖ ≤ ε / (R * Real.sqrt m) :=
      (hOg (seq.lam t) hlamtD).trans hεg
    have hRsqrt_pos : 0 < R * Real.sqrt m := mul_pos hR (Real.sqrt_pos.2 (Nat.cast_pos.2 hm))
    have herr_inner : -ε ≤ ⟪gradD (seq.lam t) - Og (seq.lam t), seq.lam t - lamEps⟫ := by
      have habs : |⟪gradD (seq.lam t) - Og (seq.lam t), seq.lam t - lamEps⟫| ≤ ε := by
        rw [← Real.norm_eq_abs]
        calc ‖⟪gradD (seq.lam t) - Og (seq.lam t), seq.lam t - lamEps⟫‖
            ≤ ‖gradD (seq.lam t) - Og (seq.lam t)‖ * ‖seq.lam t - lamEps‖ :=
              norm_inner_le_norm _ _
          _ ≤ (ε / (R * Real.sqrt m)) * (R * Real.sqrt m) :=
              mul_le_mul herr_norm hdist (norm_nonneg _) ((norm_nonneg _).trans herr_norm)
          _ = ε := div_mul_cancel₀ ε hRsqrt_pos.ne'
      exact (abs_le.1 habs).1
    linarith [(abs_le.1 (hOv (seq.lam t) hlamtD)).2, (abs_le.1 (hOv (seq.lam tBar) hlamBarD)).1,
      hBarMax t htT hlamtD]
  · exfalso
    push Not at hcase1
    have hsub_all : ∀ t ≤ T, epsOptSet D d lamStar ε ⊆ seq.M t := by
      intro t ht
      induction t with
      | zero => exact (epsOptSet_subset D d lamStar ε).trans hexec.2.1
      | succ k ih =>
        have hkT : k < T := Nat.lt_of_succ_le ht
        intro z hz
        refine (hexec.2.2 k hkT).2 ⟨ih hkT.le hz, ?_⟩
        by_cases hkD : seq.lam k ∈ D
        · rw [cuttingPlaneCutVec_of_mem hkD, inner_neg_left,
            show z - seq.lam k = -(seq.lam k - z) by abel, inner_neg_right]
          linarith [hcase1 k hkT hkD z hz]
        · rw [cuttingPlaneCutVec_of_notMem hkD]
          exact hOs (seq.lam k) hkD z hz.1
    have hvol_low : ENNReal.ofReal (r ^ m) ≤ MeasureTheory.volume (seq.M T) := by
      have hv := volume_linfBall c (show 0 ≤ r / 2 by positivity)
      rw [show 2 * (r / 2) = r by ring] at hv
      rw [← hv]
      exact MeasureTheory.measure_mono (hball_opt.trans (hsub_all T le_rfl))
    have hreal_ineq : r ^ m ≤ Real.exp (-θ * (T : ℝ)) * R ^ m := by
      have hcomb : ENNReal.ofReal (r ^ m) ≤ ENNReal.ofReal (Real.exp (-θ * (T : ℝ)) * R ^ m) :=
        calc ENNReal.ofReal (r ^ m)
            ≤ MeasureTheory.volume (seq.M T) := hvol_low
          _ ≤ ENNReal.ofReal (Real.exp (-θ * (T : ℝ))) * MeasureTheory.volume (seq.M 0) :=
              hrate.2 T
          _ ≤ ENNReal.ofReal (Real.exp (-θ * (T : ℝ))) * ENNReal.ofReal (R ^ m) := by gcongr
          _ = ENNReal.ofReal (Real.exp (-θ * (T : ℝ)) * R ^ m) :=
              (ENNReal.ofReal_mul (Real.exp_nonneg _)).symm
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcomb
    have hexp_le : Real.exp (θ * (T : ℝ)) ≤ (R / r) ^ m := by
      rw [div_pow, le_div_iff₀ (pow_pos hr m)]
      calc Real.exp (θ * (T : ℝ)) * r ^ m
          ≤ Real.exp (θ * (T : ℝ)) * (Real.exp (-θ * (T : ℝ)) * R ^ m) :=
            mul_le_mul_of_nonneg_left hreal_ineq (Real.exp_nonneg _)
        _ = (Real.exp (θ * (T : ℝ)) * Real.exp (-(θ * (T : ℝ)))) * R ^ m := by rw [neg_mul]; ring
        _ = R ^ m := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hlog_le : θ * (T : ℝ) ≤ (m : ℝ) * Real.log (R / r) := by
      have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp, Real.log_pow] at hlog
    have hT_le : (T : ℝ) ≤ ((m : ℝ) / θ) * Real.log (R / r) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hrate.1]; linarith
    linarith

/-- Uniform `4 * ε` suboptimality over all `lam ∈ D` when `lamStar` maximizes `d` on `D`. -/
theorem cuttingPlane_approx_max_sub_le {m T : ℕ} {R r ε εg εv θ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin m))} {d Ov : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradD Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {lam1 lamStar c lamBar : EuclideanSpace ℝ (Fin m)} {seq : CuttingPlaneSeq m}
    (hm : 0 < m) (hR : 0 < R) (hr : 0 < r) (hD_sub : D ⊆ linfBall lam1 (R / 2))
    (hM0_vol : MeasureTheory.volume (seq.M 0) ≤ ENNReal.ofReal (R ^ m))
    (hmax : IsMaxOn d D lamStar)
    (hball_opt : linfBall c (r / 2) ⊆ epsOptSet D d lamStar ε)
    (hconc : ∀ x ∈ D, ∀ y ∈ D, d y ≤ d x + ⟪gradD x, y - x⟫)
    (hOg : IsApproxGradOracle D gradD Og εg) (hεg : εg ≤ ε / (R * Real.sqrt m))
    (hOv : IsApproxValOracle D d Ov εv) (hεv : εv ≤ ε) (hOs : IsSeparationOracle D Os)
    (hexec : IsCuttingPlaneExec D Og Os T seq) (hrate : HasCuttingPlaneRate θ seq.M)
    (hT : ((m : ℝ) / θ) * Real.log (R / r) < (T : ℝ))
    (hout : IsCuttingPlaneOutput D Ov T seq lamBar) :
    lamBar ∈ D ∧ ∀ lam ∈ D, d lam - d lamBar ≤ 4 * ε := by
  obtain ⟨hmem, hsub⟩ := cuttingPlane_approx_convergence hm hR hr hD_sub hM0_vol hball_opt hconc
    hOg hεg hOv hεv hOs hexec hrate hT hout
  exact ⟨hmem, fun lam hlam ↦ by linarith [isMaxOn_iff.1 hmax lam hlam]⟩

/-- Fréchet-differentiable specialization of `cuttingPlane_approx_convergence` on `seq.M 0 ⊆
linfBall lam1 (R / 2)` for `ConcaveOn ℝ D d` with within-domain derivative `innerSL ℝ (gradD x)`. -/
theorem cuttingPlane_approx_convergence_fderiv {m T : ℕ} {R r ε εg εv θ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin m))} {d Ov : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradD Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {lam1 lamStar c lamBar : EuclideanSpace ℝ (Fin m)} {seq : CuttingPlaneSeq m}
    (hm : 0 < m) (hR : 0 < R) (hr : 0 < r) (hM0_sub : seq.M 0 ⊆ linfBall lam1 (R / 2))
    (hball_opt : linfBall c (r / 2) ⊆ epsOptSet D d lamStar ε)
    (hd_conc : ConcaveOn ℝ D d) (hd_grad : ∀ x ∈ D, HasFDerivWithinAt d (innerSL ℝ (gradD x)) D x)
    (hOg : IsApproxGradOracle D gradD Og εg) (hεg : εg ≤ ε / (R * Real.sqrt m))
    (hOv : IsApproxValOracle D d Ov εv) (hεv : εv ≤ ε) (hOs : IsSeparationOracle D Os)
    (hexec : IsCuttingPlaneExec D Og Os T seq) (hrate : HasCuttingPlaneRate θ seq.M)
    (hT : ((m : ℝ) / θ) * Real.log (R / r) < (T : ℝ))
    (hout : IsCuttingPlaneOutput D Ov T seq lamBar) :
    lamBar ∈ D ∧ d lamStar - d lamBar ≤ 4 * ε := by
  have hM0_vol : MeasureTheory.volume (seq.M 0) ≤ ENNReal.ofReal (R ^ m) := by
    have hv := volume_linfBall lam1 (show 0 ≤ R / 2 by positivity)
    rw [show 2 * (R / 2) = R by ring] at hv
    exact hv ▸ MeasureTheory.measure_mono hM0_sub
  have hconc : ∀ x ∈ D, ∀ y ∈ D, d y ≤ d x + ⟪gradD x, y - x⟫ := fun x hx y hy ↦ by
    have hle := (strongConvexOn_zero.2 hd_conc.neg).add_add_le_of_hasFDerivWithinAt
      hx hy (hd_grad x hx).neg
    simp only [Pi.neg_apply, neg_apply, innerSL_apply_apply, zero_div, zero_mul, add_zero] at hle
    linarith
  exact cuttingPlane_approx_convergence hm hR hr (hexec.2.1.trans hM0_sub) hM0_vol hball_opt hconc
    hOg hεg hOv hεv hOs hexec hrate hT hout

/-- End-to-end guarantee for the canonical selector `cuttingPlaneOutput D Ov T seq` (proving
`0 < T` automatically from `T > (m / θ) * log (R / r)` and `r ≤ R`). -/
theorem cuttingPlaneOutput_approx_convergence {m T : ℕ} {R r ε εg εv θ : ℝ}
    {D : Set (EuclideanSpace ℝ (Fin m))} {d Ov : EuclideanSpace ℝ (Fin m) → ℝ}
    {gradD Og Os : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {lam1 lamStar c : EuclideanSpace ℝ (Fin m)} {seq : CuttingPlaneSeq m}
    (hm : 0 < m) (hR : 0 < R) (hr : 0 < r) (hD_sub : D ⊆ linfBall lam1 (R / 2))
    (hM0_vol : MeasureTheory.volume (seq.M 0) ≤ ENNReal.ofReal (R ^ m))
    (hball_opt : linfBall c (r / 2) ⊆ epsOptSet D d lamStar ε)
    (hconc : ∀ x ∈ D, ∀ y ∈ D, d y ≤ d x + ⟪gradD x, y - x⟫)
    (hOg : IsApproxGradOracle D gradD Og εg) (hεg : εg ≤ ε / (R * Real.sqrt m))
    (hOv : IsApproxValOracle D d Ov εv) (hεv : εv ≤ ε) (hOs : IsSeparationOracle D Os)
    (hexec : IsCuttingPlaneExec D Og Os T seq) (hrate : HasCuttingPlaneRate θ seq.M)
    (hT : ((m : ℝ) / θ) * Real.log (R / r) < (T : ℝ)) :
    cuttingPlaneOutput D Ov T seq ∈ D ∧
      d lamStar - d (cuttingPlaneOutput D Ov T seq) ≤ 4 * ε := by
  have hrR : r ≤ R := by
    have hsub : linfBall c (r / 2) ⊆ linfBall lam1 (R / 2) :=
      (hball_opt.trans (epsOptSet_subset D d lamStar ε)).trans hD_sub
    have hvol_le : MeasureTheory.volume (linfBall c (r / 2)) ≤
        MeasureTheory.volume (linfBall lam1 (R / 2)) := MeasureTheory.measure_mono hsub
    rw [volume_linfBall c (by positivity), volume_linfBall lam1 (by positivity),
      show 2 * (r / 2) = r by ring, show 2 * (R / 2) = R by ring] at hvol_le
    have hpow : r ^ m ≤ R ^ m := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hvol_le
    by_contra! hgt
    exact not_lt.2 hpow (pow_lt_pow_left₀ hgt hR.le hm.ne')
  have hlhs_nonneg : 0 ≤ ((m : ℝ) / θ) * Real.log (R / r) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg m) hrate.1.le)
      (Real.log_nonneg ((one_le_div hr).2 hrR))
  exact cuttingPlane_approx_convergence hm hR hr hD_sub hM0_vol hball_opt hconc hOg hεg hOv hεv
    hOs hexec hrate hT
    (isCuttingPlaneOutput_cuttingPlaneOutput (Nat.cast_pos.1 (hlhs_nonneg.trans_lt hT)) hexec.1)

end CuttingPlane

/-! ### Concave $L$-Smooth Gradient Deviation Inequality -/

section ConcaveSmoothGrad

private lemma hasLipschitzGrad_neg_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {F : E → ℝ} {gradF : E → E} :
    TauCeti.HasLipschitzGrad L (-F) (-gradF) ↔ TauCeti.HasLipschitzGrad L F gradF :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, fun h ↦ h.neg⟩

/-- First-order variational inequality at a constrained maximizer `lamStar ∈ D` of a Fréchet
differentiable function `F` over a convex set `D`: `⟪gradF lamStar, lam - lamStar⟫ ≤ 0` for
every `lam ∈ D`. -/
theorem inner_grad_sub_nonpos_of_isMaxOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → ℝ} {gradF : E → E} {D : Set E} {lamStar lam : E}
    (hD : Convex ℝ D) (hlamStar : lamStar ∈ D) (hmax : IsMaxOn F D lamStar) (hlam : lam ∈ D)
    (hd : HasFDerivAt F (innerSL ℝ (gradF lamStar)) lamStar) :
    ⟪gradF lamStar, lam - lamStar⟫ ≤ 0 := by
  let γ : ℝ → E := fun t ↦ lamStar + t • (lam - lamStar)
  have hpath : HasDerivAt γ (lam - lamStar) 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const (lam - lamStar)).const_add lamStar
  have hd0 : HasDerivAt (F ∘ γ) (⟪gradF lamStar, lam - lamStar⟫) 0 := by
    have hf0 : HasFDerivAt F (innerSL ℝ (gradF lamStar)) (γ 0) := by simpa [γ] using hd
    simpa [Function.comp_def] using hf0.comp_hasDerivAt (0 : ℝ) hpath
  have hslope_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, slope (F ∘ γ) 0 t ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hle : F (γ t) ≤ F lamStar :=
      isMaxOn_iff.1 hmax (γ t) (hD.add_smul_sub_mem hlamStar hlam (Set.Ioo_subset_Icc_self ht))
    have h0 : (F ∘ γ) 0 = F lamStar := by simp [γ]
    rw [slope_def_field, h0, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hle) ht.1.le
  exact le_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hd0.hasDerivWithinAt) hslope_ev

/-- **Squared Gradient Suboptimality Bound for Smooth Concave Functions:** if `F` is concave on
`Set.univ`, `-F` has `L`-Lipschitz gradient `-gradF`, `D` is convex, and `lamStar ∈ D` maximizes
`F` over `D`, then `‖gradF lam - gradF lamStar‖ ^ 2 ≤ 2 * L * (F lamStar - F lam)` for every
`lam ∈ D`. -/
theorem norm_grad_sub_sq_le_two_mul_sub_of_concave_smooth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {F : E → ℝ} {gradF : E → E} {D : Set E} {lamStar lam : E}
    (hconc : ConcaveOn ℝ Set.univ F) (hsmooth : TauCeti.HasLipschitzGrad L (-F) (-gradF))
    (hD : Convex ℝ D) (hlamStar : lamStar ∈ D) (hmax : IsMaxOn F D lamStar) (hlam : lam ∈ D) :
    ‖gradF lam - gradF lamStar‖ ^ 2 ≤ 2 * L * (F lamStar - F lam) := by
  have hF : TauCeti.HasLipschitzGrad L F gradF := hasLipschitzGrad_neg_iff.1 hsmooth
  have hvi : ⟪gradF lamStar, lam - lamStar⟫ ≤ 0 :=
    inner_grad_sub_nonpos_of_isMaxOn hD hlamStar hmax hlam (hF.hasFDerivAt lamStar)
  rcases hsmooth.nonneg.eq_or_lt with hL0 | hLpos
  · have hlip := hF.lipschitz lam lamStar
    rw [← hL0, zero_mul, norm_le_zero_iff] at hlip
    rw [hlip, ← hL0]; norm_num
  · have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hLpos hconc.neg
      hsmooth.hasFDerivAt hsmooth.apply_le_add_inner_add_div_norm_sq lamStar lam
    simp only [Pi.neg_apply, inner_neg_left, neg_sub_neg] at hbreg
    have hmul := mul_le_mul_of_nonneg_left hbreg (show 0 ≤ 2 * L by positivity)
    have hlhs : 2 * L * (1 / (2 * L) * ‖gradF lamStar - gradF lam‖ ^ 2) =
        ‖gradF lam - gradF lamStar‖ ^ 2 := by
      rw [norm_sub_rev (gradF lamStar) (gradF lam)]
      have hne : 2 * L ≠ 0 := by positivity
      field_simp
    rw [hlhs] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end ConcaveSmoothGrad

/-! ### One-Dimensional Concave Bisection on `[0, R]` -/

section Bisection1D

/-- Interval state `(a_t, b_t)` of one-dimensional concave bisection on `[0, R]` with derivative
oracle `Og : ℝ → ℝ`: starting from `(0, R)`, at midpoint `m = (a + b) / 2` it updates to `(m, b)`
if `0 < Og m` and to `(a, m)` otherwise. -/
noncomputable def bisect1DState (Og : ℝ → ℝ) (R : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, R)
  | t + 1 =>
    let ab := bisect1DState Og R t
    let mid := (ab.1 + ab.2) / 2
    if 0 < Og mid then (mid, ab.2) else (ab.1, mid)

@[simp, grind =]
theorem bisect1DState_zero (Og : ℝ → ℝ) (R : ℝ) : bisect1DState Og R 0 = (0, R) := rfl

@[simp, grind =]
theorem bisect1DState_succ (Og : ℝ → ℝ) (R : ℝ) (t : ℕ) :
    bisect1DState Og R (t + 1) =
      let ab := bisect1DState Og R t
      let mid := (ab.1 + ab.2) / 2
      if 0 < Og mid then (mid, ab.2) else (ab.1, mid) := rfl

/-- Query midpoint $\lambda_{t+1} = (a_t + b_t) / 2$ at 0-indexed bisection round `t`. -/
noncomputable def bisect1DMid (Og : ℝ → ℝ) (R : ℝ) (t : ℕ) : ℝ :=
  ((bisect1DState Og R t).1 + (bisect1DState Og R t).2) / 2

/-- Defining formula for `bisect1DMid`. -/
theorem bisect1DMid_def (Og : ℝ → ℝ) (R : ℝ) (t : ℕ) :
    bisect1DMid Og R t = ((bisect1DState Og R t).1 + (bisect1DState Og R t).2) / 2 := rfl

/-- Exact interval length `(bisect1DState Og R t).2 - (bisect1DState Og R t).1 = R / 2 ^ t`. -/
@[simp, grind =]
theorem bisect1DState_sub_eq (Og : ℝ → ℝ) (R : ℝ) (t : ℕ) :
    (bisect1DState Og R t).2 - (bisect1DState Og R t).1 = R / (2 : ℝ) ^ t := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [bisect1DState_succ]; dsimp only
    split_ifs <;> · rw [pow_succ, ← div_div, ← ih]; ring

/-- For `0 ≤ R`, `0 ≤ a_t ≤ b_t ≤ R` holds at every bisection step `t`. -/
theorem bisect1DState_bounds (Og : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) (t : ℕ) :
    0 ≤ (bisect1DState Og R t).1 ∧
      (bisect1DState Og R t).1 ≤ (bisect1DState Og R t).2 ∧
      (bisect1DState Og R t).2 ≤ R := by
  induction t with
  | zero => simp [hR]
  | succ k ih =>
    rcases ih with ⟨ha, hab, hb⟩
    rw [bisect1DState_succ]; dsimp only
    split_ifs <;> refine ⟨by linarith, by linarith, by linarith⟩

/-- Every bisection midpoint `bisect1DMid Og R t` lies in `[0, R]` (`0 ≤ R`). -/
theorem bisect1DMid_mem_Icc (Og : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) (t : ℕ) :
    bisect1DMid Og R t ∈ Set.Icc 0 R := by
  have hb := bisect1DState_bounds Og hR t
  rw [bisect1DMid_def, mem_Icc]; exact ⟨by linarith, by linarith⟩

/-- Distance from `bisect1DMid Og R t` to any `x ∈ [a_t, b_t]` is at most `R / 2 ^ (t + 1)`. -/
theorem abs_bisect1DMid_sub_le (Og : ℝ → ℝ) (R : ℝ) (t : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (bisect1DState Og R t).1 (bisect1DState Og R t).2) :
    |bisect1DMid Og R t - x| ≤ R / (2 : ℝ) ^ (t + 1) := by
  rw [bisect1DMid_def, pow_succ, ← div_div, ← bisect1DState_sub_eq Og R t, abs_le]
  exact ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩

/-- Index `τ < T` maximizing `Ov (bisect1DMid Og R τ)` across `0, ..., T - 1` (returning `0` when
`T = 0`). -/
noncomputable def bisect1DBestIdx (Og Ov : ℝ → ℝ) (R : ℝ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | t + 2 =>
    let best := bisect1DBestIdx Og Ov R (t + 1)
    if Ov (bisect1DMid Og R best) < Ov (bisect1DMid Og R (t + 1)) then t + 1 else best

/-- Output iterate $\bar{\lambda} = \lambda_{\tau}$ of `T`-round one-dimensional concave bisection
maximizing the value oracle `Ov` over $\{\lambda_0, \dots, \lambda_{T-1}\}$. -/
noncomputable def bisect1DOutput (Og Ov : ℝ → ℝ) (R : ℝ) (T : ℕ) : ℝ :=
  bisect1DMid Og R (bisect1DBestIdx Og Ov R T)

/-- Defining formula for `bisect1DOutput`. -/
theorem bisect1DOutput_def (Og Ov : ℝ → ℝ) (R : ℝ) (T : ℕ) :
    bisect1DOutput Og Ov R T = bisect1DMid Og R (bisect1DBestIdx Og Ov R T) := rfl

/-- `bisect1DOutput Og Ov R T` lies in `[0, R]` whenever `0 ≤ R`. -/
theorem bisect1DOutput_mem_Icc (Og Ov : ℝ → ℝ) {R : ℝ} (hR : 0 ≤ R) (T : ℕ) :
    bisect1DOutput Og Ov R T ∈ Set.Icc 0 R :=
  bisect1DMid_mem_Icc Og hR _

/-- For every `t < T`, `Ov (bisect1DMid Og R t) ≤ Ov (bisect1DOutput Og Ov R T)`. -/
theorem le_ov_bisect1DOutput (Og Ov : ℝ → ℝ) (R : ℝ) {T t : ℕ} (ht : t < T) :
    Ov (bisect1DMid Og R t) ≤ Ov (bisect1DOutput Og Ov R T) := by
  rw [bisect1DOutput_def]
  induction T with
  | zero => exact absurd ht (Nat.not_lt_zero t)
  | succ k ih =>
    cases k with
    | zero => rw [Nat.lt_one_iff.1 ht]; simp [bisect1DBestIdx]
    | succ m =>
      simp only [bisect1DBestIdx]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | rfl
      · split_ifs with hcmp
        · exact (ih hlt).trans hcmp.le
        · exact ih hlt
      · split_ifs with hcmp
        · exact le_rfl
        · exact not_lt.1 hcmp

/-- **Approximate 1D Concave Bisection Dichotomy:** for a concave function `d` on `[0, R]` (`0 ≤ R`)
with supergradient `g_true`, `εg`-approximate derivative oracle `Og` on `[0, R]`, and maximizer
`lamStar ∈ [0, R]`, after `T` steps either some midpoint `t < T` satisfies
`|Og (bisect1DMid Og R t)| ≤ εg`, or `lamStar` remains inside `[a_t, b_t]` for all `t ≤ T`. -/
theorem bisect1D_approx_dichotomy {R εg : ℝ} {d g_true Og : ℝ → ℝ} {lamStar : ℝ} (hR : 0 ≤ R)
    (hconc : ∀ x ∈ Set.Icc 0 R, ∀ y ∈ Set.Icc 0 R, d y ≤ d x + g_true x * (y - x))
    (hOg : ∀ x ∈ Set.Icc 0 R, |Og x - g_true x| ≤ εg)
    (hlamStar : lamStar ∈ Set.Icc 0 R) (hmax : IsMaxOn d (Set.Icc 0 R) lamStar) (T : ℕ) :
    (∃ t < T, |Og (bisect1DMid Og R t)| ≤ εg) ∨
      ∀ t ≤ T, lamStar ∈ Set.Icc (bisect1DState Og R t).1 (bisect1DState Og R t).2 := by
  by_cases hex : ∃ t < T, |Og (bisect1DMid Og R t)| ≤ εg
  · exact Or.inl hex
  · right
    push Not at hex
    intro t ht
    induction t with
    | zero => simpa [bisect1DState] using hlamStar
    | succ k ih =>
      have hkT : k < T := Nat.lt_of_succ_le ht
      rcases ih hkT.le with ⟨ha, hb⟩
      set mid := bisect1DMid Og R k
      have hmid_mem : mid ∈ Set.Icc 0 R := bisect1DMid_mem_Icc Og hR k
      have herr := abs_le.1 (hOg mid hmid_mem)
      have hgt_abs : εg < |Og mid| := hex k hkT
      have hprod_nonneg : 0 ≤ g_true mid * (lamStar - mid) := by
        linarith [isMaxOn_iff.1 hmax mid hmid_mem, hconc mid hmid_mem lamStar hlamStar]
      rw [bisect1DState_succ]; dsimp only; rw [← bisect1DMid_def]
      change lamStar ∈ Set.Icc
        (if 0 < Og mid then (mid, (bisect1DState Og R k).2) else ((bisect1DState Og R k).1, mid)).1
        (if 0 < Og mid then (mid, (bisect1DState Og R k).2) else ((bisect1DState Og R k).1, mid)).2
      split_ifs with hpos
      · rw [abs_of_pos hpos] at hgt_abs
        have hsub_nonneg : 0 ≤ lamStar - mid :=
          nonneg_of_mul_nonneg_right hprod_nonneg (by linarith)
        exact ⟨by linarith, hb⟩
      · rw [abs_of_nonpos (not_lt.1 hpos)] at hgt_abs
        have hg_neg : g_true mid < 0 := by linarith
        have hsub_nonpos : lamStar - mid ≤ 0 := by
          by_contra hsub_pos
          linarith [mul_neg_of_neg_of_pos hg_neg (not_le.1 hsub_pos)]
        exact ⟨ha, by linarith⟩

/-- **Approximate 1D Concave Bisection Convergence:** for `0 < R`, `εg ≤ ε / R`, and `εv ≤ ε`,
after `T` bisection steps (`0 < T`) either `|Og (bisect1DMid Og R t)| ≤ ε / R` at some `t < T` —
in which case `d lamStar - d (bisect1DMid Og R t) ≤ 2 * ε` and
`d lamStar - d (bisect1DOutput Og Ov R T) ≤ 4 * ε` — or `lamStar ∈ [a_t, b_t]` for all `t ≤ T`
and `|bisect1DMid Og R (T - 1) - lamStar| ≤ R / 2 ^ T`. -/
theorem bisect1D_approx_convergence {R ε εg εv : ℝ} {d g_true Og Ov : ℝ → ℝ} {lamStar : ℝ}
    {T : ℕ} (hR : 0 < R) (hT : 0 < T)
    (hconc : ∀ x ∈ Set.Icc 0 R, ∀ y ∈ Set.Icc 0 R, d y ≤ d x + g_true x * (y - x))
    (hOg : ∀ x ∈ Set.Icc 0 R, |Og x - g_true x| ≤ εg) (hεg : εg ≤ ε / R)
    (hOv : ∀ x ∈ Set.Icc 0 R, |Ov x - d x| ≤ εv) (hεv : εv ≤ ε)
    (hlamStar : lamStar ∈ Set.Icc 0 R) (hmax : IsMaxOn d (Set.Icc 0 R) lamStar) :
    ((∃ t < T, |Og (bisect1DMid Og R t)| ≤ ε / R ∧
        d lamStar - d (bisect1DMid Og R t) ≤ 2 * ε) ∧
      d lamStar - d (bisect1DOutput Og Ov R T) ≤ 4 * ε) ∨
    ((∀ t ≤ T, lamStar ∈ Set.Icc (bisect1DState Og R t).1 (bisect1DState Og R t).2) ∧
      |bisect1DMid Og R (T - 1) - lamStar| ≤ R / (2 : ℝ) ^ T) := by
  have hOg' : ∀ x ∈ Set.Icc 0 R, |Og x - g_true x| ≤ ε / R := fun x hx ↦ (hOg x hx).trans hεg
  rcases bisect1D_approx_dichotomy hR.le hconc hOg' hlamStar hmax T with ⟨t, htT, hsmall⟩ | hinv
  · left
    set mid := bisect1DMid Og R t
    have hmid_mem : mid ∈ Set.Icc 0 R := bisect1DMid_mem_Icc Og hR.le t
    have hg_bound : |g_true mid| ≤ 2 * (ε / R) := by
      rcases abs_le.1 hsmall with ⟨h1, h2⟩
      rcases abs_le.1 (hOg' mid hmid_mem) with ⟨h3, h4⟩
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hdist : |lamStar - mid| ≤ R :=
      abs_le.2 ⟨by linarith [hlamStar.1, hmid_mem.2], by linarith [hlamStar.2, hmid_mem.1]⟩
    have hεR_nonneg : 0 ≤ ε / R := (abs_nonneg _).trans hsmall
    have hprod : g_true mid * (lamStar - mid) ≤ 2 * ε :=
      calc g_true mid * (lamStar - mid)
          ≤ |g_true mid * (lamStar - mid)| := le_abs_self _
        _ = |g_true mid| * |lamStar - mid| := abs_mul _ _
        _ ≤ (2 * (ε / R)) * R := mul_le_mul hg_bound hdist (abs_nonneg _) (by positivity)
        _ = 2 * ε := by rw [mul_assoc, div_mul_cancel₀ _ hR.ne']
    have hd_mid : d lamStar - d mid ≤ 2 * ε := by linarith [hconc mid hmid_mem lamStar hlamStar]
    have hout_mem := bisect1DOutput_mem_Icc Og Ov hR.le T
    exact ⟨⟨t, htT, hsmall, hd_mid⟩, by
      linarith [(abs_le.1 ((hOv mid hmid_mem).trans hεv)).1,
        (abs_le.1 ((hOv _ hout_mem).trans hεv)).2, le_ov_bisect1DOutput Og Ov R htT]⟩
  · right
    exact ⟨hinv, by simpa only [Nat.sub_add_cancel hT] using
      abs_bisect1DMid_sub_le Og R (T - 1) (hinv (T - 1) (Nat.sub_le T 1))⟩

/-- **Exact-Oracle 1D Concave Bisection Convergence:** for a concave function `d` on `[0, R]`
(`0 < R`) with exact supergradient oracle `g_true` bounded by `M` (`|g_true x| ≤ M` on `[0, R]`)
and exact value oracle `d`, `T` steps (`0 < T`) produce `bisect1DOutput g_true d R T ∈ [0, R]`
satisfying `(∃ t < T, g_true (bisect1DMid g_true R t) = 0 ∨
|bisect1DMid g_true R t - lamStar| ≤ R / 2 ^ T)` and
`d lamStar - d (bisect1DOutput g_true d R T) ≤ M * R / 2 ^ T`. -/
theorem bisect1D_exact_convergence {R M : ℝ} {d g_true : ℝ → ℝ} {lamStar : ℝ} {T : ℕ}
    (hR : 0 < R) (hT : 0 < T)
    (hconc : ∀ x ∈ Set.Icc 0 R, ∀ y ∈ Set.Icc 0 R, d y ≤ d x + g_true x * (y - x))
    (hM : ∀ x ∈ Set.Icc 0 R, |g_true x| ≤ M)
    (hlamStar : lamStar ∈ Set.Icc 0 R) (hmax : IsMaxOn d (Set.Icc 0 R) lamStar) :
    bisect1DOutput g_true d R T ∈ Set.Icc 0 R ∧
      (∃ t < T, g_true (bisect1DMid g_true R t) = 0 ∨
        |bisect1DMid g_true R t - lamStar| ≤ R / (2 : ℝ) ^ T) ∧
      d lamStar - d (bisect1DOutput g_true d R T) ≤ M * R / (2 : ℝ) ^ T := by
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hR.le⟩)
  refine ⟨bisect1DOutput_mem_Icc g_true d hR.le T, ?_⟩
  rcases bisect1D_approx_dichotomy hR.le hconc (fun _ _ ↦ by simp : ∀ x ∈ Set.Icc 0 R,
      |g_true x - g_true x| ≤ 0) hlamStar hmax T with ⟨t, htT, hzero⟩ | hinv
  · have hg0 : g_true (bisect1DMid g_true R t) = 0 :=
      abs_eq_zero.1 (le_antisymm hzero (abs_nonneg _))
    refine ⟨⟨t, htT, Or.inl hg0⟩, ?_⟩
    have hsup := hconc _ (bisect1DMid_mem_Icc g_true hR.le t) lamStar hlamStar
    rw [hg0, zero_mul, add_zero] at hsup
    linarith [le_ov_bisect1DOutput g_true d R htT, show 0 ≤ M * R / (2 : ℝ) ^ T by positivity]
  · have hTm1_lt : T - 1 < T := Nat.sub_lt hT zero_lt_one
    have habs : |bisect1DMid g_true R (T - 1) - lamStar| ≤ R / (2 : ℝ) ^ T := by
      simpa only [Nat.sub_add_cancel hT] using
        abs_bisect1DMid_sub_le g_true R (T - 1) (hinv (T - 1) hTm1_lt.le)
    refine ⟨⟨T - 1, hTm1_lt, Or.inr habs⟩, ?_⟩
    set mid := bisect1DMid g_true R (T - 1)
    have hmid_mem : mid ∈ Set.Icc 0 R := bisect1DMid_mem_Icc g_true hR.le (T - 1)
    have hlip_step : g_true mid * (lamStar - mid) ≤ M * (R / (2 : ℝ) ^ T) :=
      calc g_true mid * (lamStar - mid)
          ≤ |g_true mid * (lamStar - mid)| := le_abs_self _
        _ = |g_true mid| * |mid - lamStar| := by rw [abs_mul, abs_sub_comm]
        _ ≤ M * (R / (2 : ℝ) ^ T) :=
            mul_le_mul (hM mid hmid_mem) habs (abs_nonneg _) hM_nonneg
    rw [mul_div_assoc]
    linarith [hconc mid hmid_mem lamStar hlamStar, le_ov_bisect1DOutput g_true d R hTm1_lt]

/-- Iteration-complexity form of `bisect1D_exact_convergence`: for `0 < ε` and
`Nat.ceil (Real.log (M * R / ε) / Real.log 2) + 1 ≤ T`, exact-oracle concave bisection achieves
`d lamStar - d (bisect1DOutput g_true d R T) ≤ ε`. -/
theorem bisect1D_exact_convergence_of_steps {R M ε : ℝ} {d g_true : ℝ → ℝ} {lamStar : ℝ} {T : ℕ}
    (hR : 0 < R) (hε : 0 < ε)
    (hconc : ∀ x ∈ Set.Icc 0 R, ∀ y ∈ Set.Icc 0 R, d y ≤ d x + g_true x * (y - x))
    (hM : ∀ x ∈ Set.Icc 0 R, |g_true x| ≤ M)
    (hlamStar : lamStar ∈ Set.Icc 0 R) (hmax : IsMaxOn d (Set.Icc 0 R) lamStar)
    (hT : Nat.ceil (Real.log (M * R / ε) / Real.log 2) + 1 ≤ T) :
    bisect1DOutput g_true d R T ∈ Set.Icc 0 R ∧
      d lamStar - d (bisect1DOutput g_true d R T) ≤ ε := by
  obtain ⟨hmem, _, hbound⟩ :=
    bisect1D_exact_convergence hR (Nat.lt_of_lt_of_le (Nat.succ_pos _) hT) hconc hM hlamStar hmax
  refine ⟨hmem, hbound.trans ?_⟩
  rcases ((abs_nonneg _).trans (hM 0 ⟨le_rfl, hR.le⟩)).eq_or_lt with rfl | hM_pos
  · simp [hε.le]
  · have hceil_le : Real.log (M * R / ε) / Real.log 2 ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hT)
    have hpow_ge : M * R / ε ≤ (2 : ℝ) ^ T := by
      have hexp := Real.exp_le_exp.2 ((div_le_iff₀ (Real.log_pos (by norm_num))).1 hceil_le)
      rwa [Real.exp_log (by positivity), Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    exact (div_le_iff₀ (by positivity)).2 (by linarith [(div_le_iff₀ hε).1 hpow_ge])

end Bisection1D

end Papers.arxiv_2109_09835

end
