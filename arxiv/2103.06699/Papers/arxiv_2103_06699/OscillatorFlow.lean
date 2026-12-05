module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06699.Defs
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Global Well-Posedness, Time Symmetries, and Energy Blowup Bridge

This module formalizes in Lean under standard Lean axioms the ODE infrastructure for the coupled
asymmetric oscillator system (`\label{eq-intro}`, `\label{oscacc}`) in A. Boscaggin, W. Dambrosio,
and D. Papini, *Unbounded solutions to a system of coupled asymmetric oscillators at resonance*
(`arXiv:2103.06699v1`).

## Main declarations

- `exists_bound_of_continuous_periodic`, `lipschitzWith_asymmetricRestoring`: global bound for
  continuous `2π`-periodic forcing and Lipschitz estimate for `-a x⁺ + b x⁻`.
- `coupledOscillatorRHS` (`_def`, `_fst`, `_snd`, `_fst_apply`, `_snd_apply`),
  `isCoupledAsymmetricOscillatorSol_iff_hasDerivAt_prod`: first-order ODE reformulation.
- `coupledOscillatorRHS_lipschitzOnWith_closedBall`, `coupledOscillatorRHS_norm_le`: local
  Lipschitz and global linear growth bounds.
- `eq_of_isCoupledAsymmetricOscillatorSol`, `existsUnique_isCoupledAsymmetricOscillatorSol`:
  global uniqueness and existence/uniqueness on `ℝ`.
- `isCoupledAsymmetricOscillatorSol_add_two_pi_nat`, `isCoupledAsymmetricOscillatorSol_neg`:
  `2π`-shift and time-reversal invariance.
- `oscillatorEnergy` (`_def`, `_nonneg`), `mul_norm_sq_le_oscillatorEnergy`,
  `oscillatorEnergy_le_mul_norm_sq`, `hasDerivAt_half_posPart_sq`,
  `hasDerivAt_oscillatorEnergy_sol`: oscillator energy coercivity and dissipation identity.
- `tendsto_norm_sq_atTop_of_tendsto_samples`, `tendsto_norm_sq_atBot_of_timeRev`: Gronwall
  continuous-time blowup bridges for `t → +∞` and `t → -∞`.

## Source correspondence

- Standing assumptions on `p_i` and `\phi_i` (`main.tex`, Sections 2 and 4):
  `exists_bound_of_continuous_periodic`, `existsUnique_isCoupledAsymmetricOscillatorSol`.
- Theorem 4.1 (`\label{teo-main}`, `\label{eq-tesi1}`) and Remark 4.2
  (`\label{rem-solmenoinfinito}`): `hasDerivAt_oscillatorEnergy_sol`,
  `tendsto_norm_sq_atTop_of_tendsto_samples`, `tendsto_norm_sq_atBot_of_timeRev`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_06699

open scoped NNReal Topology

/-! ### 1. Periodic forcing bounds and piecewise-linear restoring Lipschitz estimates -/

/-- A continuous `2π`-periodic function `p : ℝ → ℝ` is globally bounded. -/
theorem exists_bound_of_continuous_periodic
    {p : ℝ → ℝ} (hp_cont : Continuous p)
    (hp_per : Function.Periodic p (2 * Real.pi)) :
    ∃ M ≥ 0, ∀ t : ℝ, |p t| ≤ M := by
  obtain ⟨t₀, _, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr Real.two_pi_pos.le)
      hp_cont.abs.continuousOn
  refine ⟨|p t₀|, abs_nonneg _, fun t ↦ ?_⟩
  let k : ℤ := ⌊t / (2 * Real.pi)⌋
  have hs0 : 0 ≤ t - (k : ℝ) * (2 * Real.pi) := by
    have hk := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi)))
    linarith
  have hs1 : t - (k : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by
    have hk := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
    linarith
  rw [← hp_per.sub_int_mul_eq k]
  exact ht₀_max ⟨hs0, hs1⟩

private lemma abs_max_zero_sub_max_zero (u v : ℝ) :
    |max u 0 - max v 0| ≤ |u - v| := by
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
  · simp [max_eq_right hu, max_eq_right hv]
  · simp only [max_eq_right hu, max_eq_left hv, zero_sub, abs_neg, abs_of_nonneg hv]
    exact le_trans (by linarith) (neg_le_abs (u - v))
  · simp only [max_eq_left hu, max_eq_right hv, sub_zero, abs_of_nonneg hu]
    exact le_trans (by linarith) (le_abs_self (u - v))
  · simp [max_eq_left hu, max_eq_left hv]

/-- The asymmetric piecewise-linear restoring term `x ↦ -a x⁺ + b x⁻` is globally Lipschitz
with constant `‖a‖₊ + ‖b‖₊`. -/
theorem lipschitzWith_asymmetricRestoring (a b : ℝ) :
    LipschitzWith (‖a‖₊ + ‖b‖₊) (fun x : ℝ ↦ -a * max x 0 + b * max (-x) 0) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq,
    show (-a * max x 0 + b * max (-x) 0) - (-a * max y 0 + b * max (-y) 0) =
      (-a) * (max x 0 - max y 0) + b * (max (-x) 0 - max (-y) 0) by ring]
  have h1 := mul_le_mul_of_nonneg_left (abs_max_zero_sub_max_zero x y) (abs_nonneg a)
  have h2 := mul_le_mul_of_nonneg_left (abs_max_zero_sub_max_zero (-x) (-y)) (abs_nonneg b)
  calc
    |(-a) * (max x 0 - max y 0) + b * (max (-x) 0 - max (-y) 0)|
        ≤ |(-a) * (max x 0 - max y 0)| + |b * (max (-x) 0 - max (-y) 0)| := abs_add_le _ _
    _ = |a| * |max x 0 - max y 0| + |b| * |max (-x) 0 - max (-y) 0| := by simp [abs_mul]
    _ ≤ |a| * |x - y| + |b| * |-x - -y| := add_le_add h1 h2
    _ = (↑(‖a‖₊ + ‖b‖₊) : ℝ) * |x - y| := by
      rw [show -x - -y = -(x - y) by ring, abs_neg, NNReal.coe_add, coe_nnNorm, coe_nnNorm]
      simp [Real.norm_eq_abs]
      ring

/-! ### 2. First-order ODE right-hand side, Lipschitz and linear growth estimates -/

/-- First-order vector field on `ℝ² × ℝ²` associated with the coupled asymmetric oscillator
system `x_i'' + a_i x_i⁺ - b_i x_i⁻ + φ_i(x_{i+1}) = p_i(t)`. -/
noncomputable def coupledOscillatorRHS
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  (z.2, WithLp.toLp 2 fun i ↦
    -a i * max (z.1 i) 0 + b i * max (-z.1 i) 0 - φ i (z.1 (i + 1)) + p i t)

/-- Definitional expansion of `coupledOscillatorRHS`. -/
theorem coupledOscillatorRHS_def
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    coupledOscillatorRHS a b φ p t z =
      (z.2, WithLp.toLp 2 fun i ↦
        -a i * max (z.1 i) 0 + b i * max (-z.1 i) 0 - φ i (z.1 (i + 1)) + p i t) :=
  by rfl

/-- First component of `coupledOscillatorRHS`. -/
theorem coupledOscillatorRHS_fst
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (coupledOscillatorRHS a b φ p t z).1 = z.2 :=
  by rfl

/-- Second component of `coupledOscillatorRHS`. -/
theorem coupledOscillatorRHS_snd
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    (coupledOscillatorRHS a b φ p t z).2 =
      WithLp.toLp 2 fun i ↦
        -a i * max (z.1 i) 0 + b i * max (-z.1 i) 0 - φ i (z.1 (i + 1)) + p i t :=
  by rfl

@[simp, grind =]
theorem coupledOscillatorRHS_fst_apply
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (coupledOscillatorRHS a b φ p t z).1 i = z.2 i :=
  by rfl

@[simp, grind =]
theorem coupledOscillatorRHS_snd_apply
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (t : ℝ)
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (coupledOscillatorRHS a b φ p t z).2 i =
      -a i * max (z.1 i) 0 + b i * max (-z.1 i) 0 - φ i (z.1 (i + 1)) + p i t :=
  by rfl

/-- Equivalence between `IsCoupledAsymmetricOscillatorSol` and solving the first-order ODE
system generated by `coupledOscillatorRHS`. -/
theorem isCoupledAsymmetricOscillatorSol_iff_hasDerivAt_prod
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsCoupledAsymmetricOscillatorSol a b φ p x ↔
      Differentiable ℝ x ∧
        ∀ t : ℝ, HasDerivAt (fun s ↦ (x s, deriv x s))
          (coupledOscillatorRHS a b φ p t (x t, deriv x t)) t := by
  rw [isCoupledAsymmetricOscillatorSol_iff]
  constructor
  · rintro ⟨hx_diff, hx_deriv2⟩
    refine ⟨hx_diff, fun t ↦ ?_⟩
    rw [coupledOscillatorRHS_def]
    exact (hx_diff t).hasDerivAt.prodMk (hx_deriv2 t)
  · rintro ⟨hx_diff, hprod⟩
    refine ⟨hx_diff, fun t ↦ ?_⟩
    have hsnd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t (hprod t)
    convert hsnd using 1 <;> rfl

private lemma l2_dist_toLp_le {f g : Fin 2 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hfg : ∀ i : Fin 2, |f i - g i| ≤ C) :
    dist (WithLp.toLp 2 f) (WithLp.toLp 2 g) ≤ 2 * C := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_two]
  have h0 : ‖(WithLp.toLp 2 f - WithLp.toLp 2 g) 0‖ ≤ C := by
    simpa [Real.norm_eq_abs] using hfg 0
  have h1 : ‖(WithLp.toLp 2 f - WithLp.toLp 2 g) 1‖ ≤ C := by
    simpa [Real.norm_eq_abs] using hfg 1
  nlinarith [norm_nonneg ((WithLp.toLp 2 f - WithLp.toLp 2 g) 0),
    norm_nonneg ((WithLp.toLp 2 f - WithLp.toLp 2 g) 1)]

private lemma l2_norm_toLp_le {f : Fin 2 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i : Fin 2, |f i| ≤ C) :
    ‖WithLp.toLp 2 f‖ ≤ 2 * C := by
  rw [PiLp.norm_eq_of_L2]
  refine (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_two]
  have h0 : ‖(WithLp.toLp 2 f) 0‖ ≤ C := by simpa [Real.norm_eq_abs] using hf 0
  have h1 : ‖(WithLp.toLp 2 f) 1‖ ≤ C := by simpa [Real.norm_eq_abs] using hf 1
  nlinarith [norm_nonneg ((WithLp.toLp 2 f) 0), norm_nonneg ((WithLp.toLp 2 f) 1)]

/-- On any closed ball `Metric.closedBall z₀ R`, the first-order vector field
`coupledOscillatorRHS a b φ p t` is Lipschitz uniformly in `t : ℝ`, whenever each `φ i` is
locally Lipschitz. -/
theorem coupledOscillatorRHS_lipschitzOnWith_closedBall
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ)
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ t : ℝ,
      LipschitzOnWith K (coupledOscillatorRHS a b φ p t) (Metric.closedBall z₀ R) := by
  let s : Set ℝ := Set.Icc (-R - ‖z₀‖) (R + ‖z₀‖)
  have hs_lip : ∀ i : Fin 2, ∃ Kφ : ℝ≥0, LipschitzOnWith Kφ (φ i) s := fun i ↦
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
      (hφ_lip i).locallyLipschitzOn
  choose Kφ hKφ using hs_lip
  let C : ℝ≥0 := max ((‖a 0‖₊ + ‖b 0‖₊) + Kφ 0) ((‖a 1‖₊ + ‖b 1‖₊) + Kφ 1)
  refine ⟨max 1 (2 * C), fun t ↦ LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hmem_s : ∀ z ∈ Metric.closedBall z₀ R, ∀ j : Fin 2, z.1 j ∈ s := by
    intro z hz j
    have hdist : ‖z - z₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hcoord : |z.1 j| ≤ R + ‖z₀‖ := calc
      |z.1 j| = ‖z.1 j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z.1‖ := PiLp.norm_apply_le z.1 j
      _ ≤ ‖z‖ := le_max_left _ _
      _ = ‖(z - z₀) + z₀‖ := by simp
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ R + ‖z₀‖ := add_le_add hdist le_rfl
    exact ⟨by linarith [(abs_le.mp hcoord).1], (abs_le.mp hcoord).2⟩
  have hcoord_diff : ∀ j : Fin 2, |z₁.1 j - z₂.1 j| ≤ dist z₁ z₂ := fun j ↦ calc
    |z₁.1 j - z₂.1 j| = ‖(z₁.1 - z₂.1) j‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖z₁.1 - z₂.1‖ := PiLp.norm_apply_le (z₁.1 - z₂.1) j
    _ = dist z₁.1 z₂.1 := (dist_eq_norm _ _).symm
    _ ≤ dist z₁ z₂ := le_max_left _ _
  have h2 : dist (coupledOscillatorRHS a b φ p t z₁).2
      (coupledOscillatorRHS a b φ p t z₂).2 ≤ 2 * (C : ℝ) * dist z₁ z₂ := by
    rw [coupledOscillatorRHS_snd, coupledOscillatorRHS_snd]
    calc
      dist (WithLp.toLp 2 fun i ↦
            -a i * max (z₁.1 i) 0 + b i * max (-z₁.1 i) 0 - φ i (z₁.1 (i + 1)) + p i t)
          (WithLp.toLp 2 fun i ↦
            -a i * max (z₂.1 i) 0 + b i * max (-z₂.1 i) 0 - φ i (z₂.1 (i + 1)) + p i t)
          ≤ 2 * ((C : ℝ) * dist z₁ z₂) := by
        refine l2_dist_toLp_le (mul_nonneg C.2 dist_nonneg) fun i ↦ ?_
        have hrest := (lipschitzWith_asymmetricRestoring (a i) (b i)).dist_le_mul (z₁.1 i) (z₂.1 i)
        have hphi := (hKφ i).dist_le_mul _ (hmem_s z₁ hz₁ (i + 1)) _ (hmem_s z₂ hz₂ (i + 1))
        rw [Real.dist_eq] at hrest hphi
        have hCi : (‖a i‖₊ + ‖b i‖₊ : ℝ) + (Kφ i : ℝ) ≤ (C : ℝ) := by
          fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
        rw [show (-a i * max (z₁.1 i) 0 + b i * max (-z₁.1 i) 0 - φ i (z₁.1 (i + 1)) + p i t) -
            (-a i * max (z₂.1 i) 0 + b i * max (-z₂.1 i) 0 - φ i (z₂.1 (i + 1)) + p i t) =
            ((-a i * max (z₁.1 i) 0 + b i * max (-z₁.1 i) 0) -
              (-a i * max (z₂.1 i) 0 + b i * max (-z₂.1 i) 0)) -
            (φ i (z₁.1 (i + 1)) - φ i (z₂.1 (i + 1))) by ring]
        calc
          |_ - _| ≤ |(-a i * max (z₁.1 i) 0 + b i * max (-z₁.1 i) 0) -
                (-a i * max (z₂.1 i) 0 + b i * max (-z₂.1 i) 0)| +
              |φ i (z₁.1 (i + 1)) - φ i (z₂.1 (i + 1))| := abs_sub _ _
          _ ≤ (‖a i‖₊ + ‖b i‖₊ : ℝ) * |z₁.1 i - z₂.1 i| +
                (Kφ i : ℝ) * |z₁.1 (i + 1) - z₂.1 (i + 1)| := by
            rw [← Real.dist_eq (z₁.1 i), ← Real.dist_eq (z₁.1 (i + 1))]
            exact add_le_add hrest hphi
          _ ≤ (‖a i‖₊ + ‖b i‖₊ : ℝ) * dist z₁ z₂ + (Kφ i : ℝ) * dist z₁ z₂ := by
            gcongr; exacts [hcoord_diff i, hcoord_diff (i + 1)]
          _ = ((‖a i‖₊ + ‖b i‖₊ : ℝ) + (Kφ i : ℝ)) * dist z₁ z₂ := by ring
          _ ≤ (C : ℝ) * dist z₁ z₂ := mul_le_mul_of_nonneg_right hCi dist_nonneg
      _ = 2 * (C : ℝ) * dist z₁ z₂ := by ring
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · calc
      dist (coupledOscillatorRHS a b φ p t z₁).1 (coupledOscillatorRHS a b φ p t z₂).1
          ≤ dist z₁ z₂ := le_max_right (dist z₁.1 z₂.1) (dist z₁.2 z₂.2)
      _ = 1 * dist z₁ z₂ := (one_mul _).symm
      _ ≤ (↑(max 1 (2 * C)) : ℝ) * dist z₁ z₂ := by
        gcongr; exact_mod_cast le_max_left (1 : ℝ≥0) (2 * C)
  · calc
      dist (coupledOscillatorRHS a b φ p t z₁).2 (coupledOscillatorRHS a b φ p t z₂).2
          ≤ 2 * (C : ℝ) * dist z₁ z₂ := h2
      _ ≤ (↑(max 1 (2 * C)) : ℝ) * dist z₁ z₂ := by
        gcongr; exact_mod_cast le_max_right (1 : ℝ≥0) (2 * C)

/-- Global linear growth bound on `coupledOscillatorRHS a b φ p` when both `φ` and `p` are
globally bounded. -/
theorem coupledOscillatorRHS_norm_le
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ)
    (hφ_bdd : ∀ i, ∃ M_φ, ∀ x, |φ i x| ≤ M_φ)
    (hp_bdd : ∀ i, ∃ M_p, ∀ t, |p i t| ≤ M_p) :
    ∃ C₁ C₀ : ℝ, 0 < C₁ ∧ 0 ≤ C₀ ∧
      ∀ t z, ‖coupledOscillatorRHS a b φ p t z‖ ≤ C₁ * ‖z‖ + C₀ := by
  choose Mφ hMφ using hφ_bdd
  choose Mp hMp using hp_bdd
  let M : ℝ := max (Mφ 0 + Mp 0) (Mφ 1 + Mp 1)
  let A : ℝ := max (|a 0| + |b 0|) (|a 1| + |b 1|)
  have hM0 : 0 ≤ M := le_trans (add_nonneg ((abs_nonneg _).trans (hMφ 0 0))
    ((abs_nonneg _).trans (hMp 0 0))) (le_max_left _ _)
  have hA0 : 0 ≤ A := le_trans (by positivity) (le_max_left (|a 0| + |b 0|) (|a 1| + |b 1|))
  refine ⟨max 1 (2 * A), 2 * M, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    mul_nonneg (by positivity) hM0, fun t z ↦ ?_⟩
  have h2 : ‖(coupledOscillatorRHS a b φ p t z).2‖ ≤ 2 * (A * ‖z‖ + M) := by
    rw [coupledOscillatorRHS_snd]
    refine l2_norm_toLp_le (by positivity) fun i ↦ ?_
    have hzi : |z.1 i| ≤ ‖z‖ := calc
      |z.1 i| = ‖z.1 i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖z.1‖ := PiLp.norm_apply_le z.1 i
      _ ≤ ‖z‖ := le_max_left _ _
    have hpos : |max (z.1 i) 0| ≤ |z.1 i| := by
      rcases le_total (z.1 i) 0 with h | h <;> simp [h, abs_of_nonneg]
    have hneg : |max (-z.1 i) 0| ≤ |z.1 i| := by
      rcases le_total (-z.1 i) 0 with h | h
      · simp [h]
      · simp [h, abs_of_nonneg h, neg_le_abs]
    have hAi : |a i| + |b i| ≤ A := by
      fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    have hMi : Mφ i + Mp i ≤ M := by
      fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
    calc
      |-a i * max (z.1 i) 0 + b i * max (-z.1 i) 0 - φ i (z.1 (i + 1)) + p i t|
          ≤ |-a i * max (z.1 i) 0 + b i * max (-z.1 i) 0 - φ i (z.1 (i + 1))| + |p i t| :=
        abs_add_le _ _
      _ ≤ |-a i * max (z.1 i) 0 + b i * max (-z.1 i) 0| + |φ i (z.1 (i + 1))| + |p i t| := by
        gcongr; exact abs_sub _ _
      _ ≤ |a i| * |max (z.1 i) 0| + |b i| * |max (-z.1 i) 0| + Mφ i + Mp i := by
        have hab := abs_add_le (-a i * max (z.1 i) 0) (b i * max (-z.1 i) 0)
        simp only [abs_mul, abs_neg] at hab
        gcongr; exacts [hMφ i (z.1 (i + 1)), hMp i t]
      _ ≤ (|a i| + |b i|) * |z.1 i| + (Mφ i + Mp i) := by
        nlinarith [mul_le_mul_of_nonneg_left hpos (abs_nonneg (a i)),
          mul_le_mul_of_nonneg_left hneg (abs_nonneg (b i))]
      _ ≤ A * ‖z‖ + M := by gcongr
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · calc
      ‖(coupledOscillatorRHS a b φ p t z).1‖ ≤ ‖z‖ := le_max_right ‖z.1‖ ‖z.2‖
      _ = 1 * ‖z‖ := (one_mul _).symm
      _ ≤ max 1 (2 * A) * ‖z‖ + 2 * M := by
        nlinarith [le_max_left (1 : ℝ) (2 * A), norm_nonneg z]
  · calc
      ‖(coupledOscillatorRHS a b φ p t z).2‖ ≤ 2 * (A * ‖z‖ + M) := h2
      _ = (2 * A) * ‖z‖ + 2 * M := by ring
      _ ≤ max 1 (2 * A) * ‖z‖ + 2 * M := by gcongr; exact le_max_right 1 (2 * A)

/-! ### 3. Global uniqueness, global existence, and time symmetries -/

/-- Global uniqueness of classical solutions to the coupled asymmetric oscillator system
on `ℝ` under local Lipschitz continuity of `φ`. -/
theorem eq_of_isCoupledAsymmetricOscillatorSol
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    {x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx₁ : IsCoupledAsymmetricOscillatorSol a b φ p x₁)
    (hx₂ : IsCoupledAsymmetricOscillatorSol a b φ p x₂)
    (h0 : x₁ 0 = x₂ 0) (hd0 : deriv x₁ 0 = deriv x₂ 0) :
    x₁ = x₂ := by
  have hprod₁ := (isCoupledAsymmetricOscillatorSol_iff_hasDerivAt_prod.mp hx₁).2
  have hprod₂ := (isCoupledAsymmetricOscillatorSol_iff_hasDerivAt_prod.mp hx₂).2
  let z₁ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun s ↦ (x₁ s, deriv x₁ s)
  let z₂ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun s ↦ (x₂ s, deriv x₂ s)
  have hz₁_cont : Continuous z₁ := continuous_iff_continuousAt.mpr fun s ↦ (hprod₁ s).continuousAt
  have hz₂_cont : Continuous z₂ := continuous_iff_continuousAt.mpr fun s ↦ (hprod₂ s).continuousAt
  refine funext fun t ↦ ?_
  let T : ℝ := |t| + 1
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.bddAbove_image hz₁_cont.norm.continuousOn
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.bddAbove_image hz₂_cont.norm.continuousOn
  obtain ⟨K, hK⟩ := coupledOscillatorRHS_lipschitzOnWith_closedBall a b φ p hφ_lip 0 (max R₁ R₂)
  have heqOn := ODE_solution_unique_of_mem_Ioo
    (v := coupledOscillatorRHS a b φ p) (s := fun _ ↦ Metric.closedBall 0 (max R₁ R₂))
    (fun s _ ↦ hK s) (⟨by linarith [abs_nonneg t], by positivity⟩ : (0 : ℝ) ∈ Set.Ioo (-T) T)
    (fun s hs ↦ ⟨hprod₁ s, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₁ ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩).trans (le_max_left _ _)⟩)
    (fun s hs ↦ ⟨hprod₂ s, by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₂ ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩).trans (le_max_right _ _)⟩)
    (Prod.ext h0 hd0)
  exact congrArg Prod.fst (heqOn ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)

private lemma continuous_coupledOscillatorRHS_time
    (a b : Fin 2 → ℝ) (φ p : Fin 2 → ℝ → ℝ) (hp_cont : ∀ i, Continuous (p i))
    (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun t ↦ coupledOscillatorRHS a b φ p t z) := by
  simp_rw [coupledOscillatorRHS_def]
  exact continuous_const.prodMk
    ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ continuous_const.add (hp_cont i)))

private lemma exists_local_picard_sol
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i)) (hp_cont : ∀ i, Continuous (p i))
    {C₁ C₀ : ℝ} (hC₁ : 0 < C₁) (hC₀ : 0 ≤ C₀)
    (hnorm : ∀ t z, ‖coupledOscillatorRHS a b φ p t z‖ ≤ C₁ * ‖z‖ + C₀)
    (t₀ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    ∃ α : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      α t₀ = z₀ ∧
        ∀ t ∈ Set.Ioo (t₀ - 1 / (2 * C₁)) (t₀ + 1 / (2 * C₁)),
          HasDerivAt α (coupledOscillatorRHS a b φ p t (α t)) t := by
  let δ : ℝ := 1 / (2 * C₁)
  have hδ : 0 < δ := by positivity
  let R : ℝ := 2 * (C₁ * ‖z₀‖ + C₀) * δ + 1
  have hR : 0 < R := by positivity
  let rA : ℝ≥0 := ⟨R, hR.le⟩
  let rL : ℝ≥0 := ⟨R / δ, (div_pos hR hδ).le⟩
  have hrA : (rA : ℝ) = R := rfl
  have hrL : (rL : ℝ) = R / δ := rfl
  obtain ⟨K, hK⟩ := coupledOscillatorRHS_lipschitzOnWith_closedBall a b φ p hφ_lip z₀ R
  have hpl : IsPicardLindelof (coupledOscillatorRHS a b φ p)
      (tmin := t₀ - δ) (tmax := t₀ + δ) ⟨t₀, ⟨by linarith, by linarith⟩⟩ z₀ rA 0 rL K := by
    refine
      { lipschitzOnWith := fun t _ ↦ hK t
        continuousOn := fun z _ ↦
          (continuous_coupledOscillatorRHS_time a b φ p hp_cont z).continuousOn
        norm_le := fun t _ z hz ↦ ?_
        mul_max_le := ?_ }
    · have hdist : ‖z - z₀‖ ≤ R := by
        rw [Metric.mem_closedBall, dist_eq_norm, hrA] at hz
        exact hz
      have hz_norm : ‖z‖ ≤ R + ‖z₀‖ := calc
        ‖z‖ = ‖(z - z₀) + z₀‖ := by simp
        _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
        _ ≤ R + ‖z₀‖ := add_le_add hdist le_rfl
      have hC₁_eq : C₁ = 1 / (2 * δ) := by dsimp [δ]; field_simp
      have h1 : C₁ * R = R / (2 * δ) := by rw [hC₁_eq]; ring
      have h2 : C₁ * ‖z₀‖ + C₀ ≤ R / (2 * δ) := by
        have hR_eq : R / (2 * δ) = (C₁ * ‖z₀‖ + C₀) + 1 / (2 * δ) := by dsimp [R]; field_simp
        linarith [div_pos zero_lt_one (mul_pos (by norm_num : (0 : ℝ) < 2) hδ)]
      calc
        ‖coupledOscillatorRHS a b φ p t z‖ ≤ C₁ * ‖z‖ + C₀ := hnorm t z
        _ ≤ C₁ * (R + ‖z₀‖) + C₀ := by gcongr
        _ = C₁ * R + (C₁ * ‖z₀‖ + C₀) := by ring
        _ ≤ R / (2 * δ) + R / (2 * δ) := add_le_add h1.le h2
        _ = R / δ := by ring
        _ = (rL : ℝ) := hrL.symm
    · have hzero : ((0 : ℝ≥0) : ℝ) = 0 := rfl
      change (rL : ℝ) * max (t₀ + δ - t₀) (t₀ - (t₀ - δ)) ≤ (rA : ℝ) - ((0 : ℝ≥0) : ℝ)
      rw [hrL, hrA, hzero]
      simp only [add_sub_cancel_left, sub_sub_cancel, max_self, sub_zero]
      rw [div_mul_cancel₀ _ hδ.ne']
  obtain ⟨α, hα₀, hα_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα₀, fun t ht ↦
    (hα_deriv t (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩

private lemma eqOn_Ioo_of_hasDerivAt_open
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ} (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    {α β : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)}
    {u v t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo u v) (heq : α t₀ = β t₀)
    (hα : ∀ t ∈ Set.Ioo u v, HasDerivAt α (coupledOscillatorRHS a b φ p t (α t)) t)
    (hβ : ∀ t ∈ Set.Ioo u v, HasDerivAt β (coupledOscillatorRHS a b φ p t (β t)) t) :
    Set.EqOn α β (Set.Ioo u v) := by
  intro t ht
  let A : ℝ := (u + min t t₀) / 2
  let B : ℝ := (max t t₀ + v) / 2
  have hAB : Set.Icc A B ⊆ Set.Ioo u v := fun s hs ↦
    ⟨lt_of_lt_of_le (by dsimp [A]; linarith [lt_min ht.1 ht₀.1]) hs.1,
     lt_of_le_of_lt hs.2 (by dsimp [B]; linarith [max_lt ht.2 ht₀.2])⟩
  have hα_cont : ContinuousOn α (Set.Icc A B) := fun s hs ↦
    (hα s (hAB hs)).continuousAt.continuousWithinAt
  have hβ_cont : ContinuousOn β (Set.Icc A B) := fun s hs ↦
    (hβ s (hAB hs)).continuousAt.continuousWithinAt
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.bddAbove_image hα_cont.norm
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.bddAbove_image hβ_cont.norm
  obtain ⟨K, hK⟩ := coupledOscillatorRHS_lipschitzOnWith_closedBall a b φ p hφ_lip 0 (max R₁ R₂)
  exact ODE_solution_unique_of_mem_Ioo (v := coupledOscillatorRHS a b φ p)
    (s := fun _ ↦ Metric.closedBall 0 (max R₁ R₂)) (fun s _ ↦ hK s)
    (⟨by dsimp [A]; linarith [ht.1, ht₀.1, min_le_right t t₀],
      by dsimp [B]; linarith [ht.2, ht₀.2, le_max_right t t₀]⟩ : t₀ ∈ Set.Ioo A B)
    (fun s hs ↦ ⟨hα s (hAB (Set.Ioo_subset_Icc_self hs)), by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₁ ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩).trans (le_max_left _ _)⟩)
    (fun s hs ↦ ⟨hβ s (hAB (Set.Ioo_subset_Icc_self hs)), by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hR₂ ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩).trans (le_max_right _ _)⟩)
    heq ⟨by dsimp [A]; linarith [ht.1, ht₀.1, min_le_left t t₀],
      by dsimp [B]; linarith [ht.2, ht₀.2, le_max_left t t₀]⟩

/-- Global existence and uniqueness of classical solutions to the coupled asymmetric oscillator
system with arbitrary initial condition `(x 0, x' 0) = (x₀, y₀)`. -/
theorem existsUnique_isCoupledAsymmetricOscillatorSol
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    (hφ_lip : ∀ i, LocallyLipschitz (φ i))
    (hφ_bdd : ∀ i, ∃ M, ∀ u, |φ i u| ≤ M)
    (hp_cont : ∀ i, Continuous (p i))
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) :
    ∃! x : ℝ → EuclideanSpace ℝ (Fin 2),
      IsCoupledAsymmetricOscillatorSol a b φ p x ∧ x 0 = x₀ ∧ deriv x 0 = y₀ := by
  have hp_bdd : ∀ i, ∃ M, ∀ t, |p i t| ≤ M := fun i ↦ by
    obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_periodic (hp_cont i) (hp_per i)
    exact ⟨M, hM⟩
  obtain ⟨C₁, C₀, hC₁, hC₀, hnorm⟩ := coupledOscillatorRHS_norm_le a b φ p hφ_bdd hp_bdd
  let δ : ℝ := 1 / (2 * C₁)
  let step : ℝ := δ / 2
  have hδ : 0 < δ := by positivity
  have hstep : 0 < step := by positivity
  have hδ_eq : δ = 2 * step := by dsimp [step]; ring
  let rad : ℕ → ℝ := fun n ↦ (n : ℝ) * step + δ
  let SolOn : ℕ → Type := fun n ↦
    { α : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) //
      α 0 = (x₀, y₀) ∧
        ∀ t ∈ Set.Ioo (-rad n) (rad n),
          HasDerivAt α (coupledOscillatorRHS a b φ p t (α t)) t }
  have hbase : SolOn 0 := by
    have h0 := exists_local_picard_sol hφ_lip hp_cont hC₁ hC₀ hnorm 0 (x₀, y₀)
    exact ⟨Classical.choose h0, (Classical.choose_spec h0).1, fun t ht ↦
      (Classical.choose_spec h0).2 t (by simpa [rad, δ] using ht)⟩
  have hstep_fn : ∀ (n : ℕ) (αn : SolOn n),
      { s : SolOn (n + 1) // ∀ t ∈ Set.Ioo (-rad n) (rad n), s.1 t = αn.1 t } := by
    intro n αn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    let tPos : ℝ := ((n : ℝ) + 1) * step
    let tNeg : ℝ := -(((n : ℝ) + 1) * step)
    have hrad_eq : rad n = ((n : ℝ) + 2) * step := by dsimp [rad]; linarith [hδ_eq]
    have hrad_succ : rad (n + 1) = ((n : ℝ) + 3) * step := by
      dsimp [rad]; push_cast; linarith [hδ_eq]
    have hpos_ex := exists_local_picard_sol hφ_lip hp_cont hC₁ hC₀ hnorm tPos (αn.1 tPos)
    have hneg_ex := exists_local_picard_sol hφ_lip hp_cont hC₁ hC₀ hnorm tNeg (αn.1 tNeg)
    let βPos := Classical.choose hpos_ex
    have hβPos := Classical.choose_spec hpos_ex
    let βNeg := Classical.choose hneg_ex
    have hβNeg := Classical.choose_spec hneg_ex
    have hPos_ov : Set.EqOn αn.1 βPos (Set.Ioo (((n : ℝ) - 1) * step) (rad n)) :=
      eqOn_Ioo_of_hasDerivAt_open hφ_lip
        (by rw [hrad_eq]; dsimp [tPos]; constructor <;> nlinarith) hβPos.1.symm
        (fun t ht ↦ αn.2.2 t ⟨by rw [hrad_eq]; nlinarith [ht.1], ht.2⟩)
        (fun t ht ↦ hβPos.2 t ⟨by dsimp [tPos]; nlinarith [ht.1],
          by rw [hrad_eq] at ht; dsimp [tPos]; nlinarith [ht.2]⟩)
    have hNeg_ov : Set.EqOn αn.1 βNeg (Set.Ioo (-rad n) (-(((n : ℝ) - 1) * step))) :=
      eqOn_Ioo_of_hasDerivAt_open hφ_lip
        (by rw [hrad_eq]; dsimp [tNeg]; constructor <;> nlinarith) hβNeg.1.symm
        (fun t ht ↦ αn.2.2 t ⟨ht.1, by rw [hrad_eq]; nlinarith [ht.2]⟩)
        (fun t ht ↦ hβNeg.2 t ⟨by rw [hrad_eq] at ht; dsimp [tNeg]; nlinarith [ht.1],
          by dsimp [tNeg]; nlinarith [ht.2]⟩)
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) := fun t ↦
      if t ≤ -rad n + step / 2 then βNeg t
      else if t < rad n - step / 2 then αn.1 t
      else βPos t
    have hγ_eq_α : ∀ t ∈ Set.Ioo (-rad n) (rad n), γ t = αn.1 t := by
      intro t ht
      dsimp [γ]
      split_ifs with h1 h2
      · exact (hNeg_ov ⟨ht.1, by rw [hrad_eq] at h1; nlinarith⟩).symm
      · rfl
      · exact (hPos_ov ⟨by rw [hrad_eq] at h2; nlinarith, ht.2⟩).symm
    have hγ_eq_neg : ∀ t < -rad n + step, γ t = βNeg t := fun t ht ↦ by
      dsimp [γ]
      split_ifs with h1 h2
      · rfl
      · exact hNeg_ov ⟨by rw [hrad_eq] at h1; nlinarith, by rw [hrad_eq] at ht; nlinarith⟩
      · exfalso; rw [hrad_eq] at ht h2; nlinarith
    have hγ_eq_pos : ∀ t > rad n - step, γ t = βPos t := fun t ht ↦ by
      dsimp [γ]
      split_ifs with h1 h2
      · exfalso; rw [hrad_eq] at ht h1; nlinarith
      · exact hPos_ov ⟨by rw [hrad_eq] at ht; nlinarith, by rw [hrad_eq] at h2; nlinarith⟩
      · rfl
    have hγ0 : γ 0 = (x₀, y₀) := by
      rw [hγ_eq_α 0 ⟨by rw [hrad_eq]; nlinarith, by rw [hrad_eq]; nlinarith⟩, αn.2.1]
    have hγ_deriv : ∀ t ∈ Set.Ioo (-rad (n + 1)) (rad (n + 1)),
        HasDerivAt γ (coupledOscillatorRHS a b φ p t (γ t)) t := by
      intro t ht
      rcases lt_or_ge t (-rad n + step) with hlt | hge
      · have hev : γ =ᶠ[𝓝 t] βNeg :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ hγ_eq_neg s hs
        rw [hev.self_of_nhds]
        refine (hβNeg.2 t ⟨?_, ?_⟩).congr_of_eventuallyEq hev
        · rw [hrad_succ] at ht; dsimp [tNeg]; nlinarith [ht.1]
        · rw [hrad_eq] at hlt; dsimp [tNeg]; nlinarith
      · rcases lt_or_ge (rad n - step) t with hgt | hle
        · have hev : γ =ᶠ[𝓝 t] βPos :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ hγ_eq_pos s hs
          rw [hev.self_of_nhds]
          refine (hβPos.2 t ⟨?_, ?_⟩).congr_of_eventuallyEq hev
          · rw [hrad_eq] at hgt; dsimp [tPos]; nlinarith
          · rw [hrad_succ] at ht; dsimp [tPos]; nlinarith [ht.2]
        · have ht_α : t ∈ Set.Ioo (-rad n) (rad n) := by
            rw [hrad_eq] at hge hle ⊢; constructor <;> nlinarith
          have hev : γ =ᶠ[𝓝 t] αn.1 :=
            Filter.eventually_of_mem (Ioo_mem_nhds ht_α.1 ht_α.2) fun s hs ↦ hγ_eq_α s hs
          rw [hev.self_of_nhds]
          exact (αn.2.2 t ht_α).congr_of_eventuallyEq hev
    exact ⟨⟨γ, hγ0, hγ_deriv⟩, hγ_eq_α⟩
  let seq : (n : ℕ) → SolOn n := Nat.rec hbase fun n αn ↦ (hstep_fn n αn).1
  have hseq_mono : ∀ {m n : ℕ}, m ≤ n →
      ∀ t ∈ Set.Ioo (-rad m) (rad m), (seq n).1 t = (seq m).1 t := by
    intro m n hmn t ht
    induction n with
    | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; rfl
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
        have hrad_le : rad m ≤ rad k := by dsimp [rad]; gcongr
        have ht_k : t ∈ Set.Ioo (-rad k) (rad k) :=
          ⟨lt_of_le_of_lt (neg_le_neg hrad_le) ht.1, lt_of_lt_of_le ht.2 hrad_le⟩
        rw [(hstep_fn k (seq k)).2 t ht_k, ih hmk]
  let z : ℝ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (seq (Nat.ceil (|t| / step))).1 t
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (coupledOscillatorRHS a b φ p t (z t)) t := by
    intro t
    let N : ℕ := Nat.ceil ((|t| + 1) / step)
    have hN_bound : (|t| + 1) / step ≤ (N : ℝ) := Nat.le_ceil _
    have hIoo_mem : Set.Ioo (t - 1) (t + 1) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hev : z =ᶠ[𝓝 t] (seq N).1 := by
      refine Filter.eventually_of_mem hIoo_mem fun s hs ↦ ?_
      have hs_abs : |s| < |t| + 1 := abs_lt.mpr
        ⟨by linarith [neg_abs_le t, hs.1], by linarith [le_abs_self t, hs.2]⟩
      let m : ℕ := Nat.ceil (|s| / step)
      have hm_le_N : m ≤ N :=
        Nat.ceil_le.mpr (le_trans (div_le_div_of_nonneg_right hs_abs.le hstep.le) hN_bound)
      have hs_rad_m : s ∈ Set.Ioo (-rad m) (rad m) :=
        abs_lt.mp (by have := (div_le_iff₀ hstep).mp (Nat.le_ceil (|s| / step))
                      dsimp [rad]; linarith)
      exact (hseq_mono hm_le_N s hs_rad_m).symm
    have ht_N : t ∈ Set.Ioo (-rad N) (rad N) :=
      abs_lt.mp (by have := (div_le_iff₀ hstep).mp hN_bound; dsimp [rad]; linarith)
    rw [hev.self_of_nhds]
    exact ((seq N).2.2 t ht_N).congr_of_eventuallyEq hev
  have hz0 : z 0 = (x₀, y₀) := by
    have h0_ceil : Nat.ceil (|(0 : ℝ)| / step) = 0 := by simp
    dsimp [z]; rw [h0_ceil]; exact (seq 0).2.1
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (z t).1
  have hx_deriv1 : ∀ t : ℝ, HasDerivAt x (z t).2 t := fun t ↦ by
    have hfst := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt t (hz_deriv t)
    convert hfst using 1 <;> rfl
  have hderiv_x : deriv x = fun t ↦ (z t).2 := funext fun t ↦ (hx_deriv1 t).deriv
  have hx_sol : IsCoupledAsymmetricOscillatorSol a b φ p x := by
    refine isCoupledAsymmetricOscillatorSol_iff_hasDerivAt_prod.mpr
      ⟨fun t ↦ (hx_deriv1 t).differentiableAt, fun t ↦ ?_⟩
    have hpair : (fun s ↦ (x s, deriv x s)) = z := funext fun s ↦
      Prod.ext rfl (congrFun hderiv_x s)
    rw [hpair, show (x t, deriv x t) = z t from Prod.ext rfl (congrFun hderiv_x t)]
    exact hz_deriv t
  refine ⟨x, ⟨hx_sol, congrArg Prod.fst hz0, by rw [congrFun hderiv_x 0, hz0]⟩, ?_⟩
  intro x' ⟨hx', hx'0, hx'd0⟩
  exact eq_of_isCoupledAsymmetricOscillatorSol hφ_lip hx' hx_sol
    (hx'0.trans (congrArg Prod.fst hz0).symm)
    (hx'd0.trans (by rw [congrFun hderiv_x 0, hz0]))

/-- Time-shift invariance by integer multiples of `2π` for `2π`-periodic forcing `p`. -/
theorem isCoupledAsymmetricOscillatorSol_add_two_pi_nat
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    (hp_per : ∀ i, Function.Periodic (p i) (2 * Real.pi))
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsCoupledAsymmetricOscillatorSol a b φ p x) (k : ℕ) :
    IsCoupledAsymmetricOscillatorSol a b φ p (fun t ↦ x (t + 2 * (k : ℝ) * Real.pi)) := by
  obtain ⟨hx_diff, hx_deriv2⟩ := isCoupledAsymmetricOscillatorSol_iff.mp hx
  let c : ℝ := 2 * (k : ℝ) * Real.pi
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x (t + c)
  have hy_deriv1 : ∀ t : ℝ, HasDerivAt y (deriv x (t + c)) t := fun t ↦
    HasDerivAt.comp_add_const t c (hx_diff (t + c)).hasDerivAt
  have hy_deriv_eq : deriv y = fun t ↦ deriv x (t + c) := funext fun t ↦ (hy_deriv1 t).deriv
  refine isCoupledAsymmetricOscillatorSol_iff.mpr
    ⟨fun t ↦ (hy_deriv1 t).differentiableAt, fun t ↦ ?_⟩
  rw [hy_deriv_eq]
  have hp_eq : ∀ i, p i (t + c) = p i t := fun i ↦ by
    rw [show t + c = t + (k : ℝ) * (2 * Real.pi) by dsimp [c]; ring]
    exact ((hp_per i).nat_mul k) t
  simpa [hp_eq, c, y] using HasDerivAt.comp_add_const t c (hx_deriv2 (t + c))

/-- Time-reversal invariance `t ↦ x (-t)` of the coupled asymmetric oscillator system,
reversing the forcing time to `t ↦ p i (-t)`. -/
theorem isCoupledAsymmetricOscillatorSol_neg
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsCoupledAsymmetricOscillatorSol a b φ p x) :
    IsCoupledAsymmetricOscillatorSol a b φ (fun i t ↦ p i (-t)) (fun t ↦ x (-t)) := by
  obtain ⟨hx_diff, hx_deriv2⟩ := isCoupledAsymmetricOscillatorSol_iff.mp hx
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x (-t)
  have hy_deriv1 : ∀ t : ℝ, HasDerivAt y (-deriv x (-t)) t := fun t ↦ by
    simpa [y] using HasDerivAt.comp_const_sub 0 t (by simpa using (hx_diff (-t)).hasDerivAt)
  have hy_deriv_eq : deriv y = fun t ↦ -deriv x (-t) := funext fun t ↦ (hy_deriv1 t).deriv
  refine isCoupledAsymmetricOscillatorSol_iff.mpr
    ⟨fun t ↦ (hy_deriv1 t).differentiableAt, fun t ↦ ?_⟩
  rw [hy_deriv_eq]
  have hcomp := (HasDerivAt.comp_const_sub 0 t (by simpa using hx_deriv2 (-t))).neg
  convert hcomp using 1
  · funext s; simp
  · simp

/-! ### 4. Oscillator energy, dissipation identity, and continuous-time blowup bridges -/

/-- Mechanical energy `E(x, y) = y² / 2 + a (x⁺)² / 2 + b (x⁻)² / 2` of an uncoupled
asymmetric oscillator. -/
noncomputable def oscillatorEnergy (a b x y : ℝ) : ℝ :=
  y ^ 2 / 2 + a * (max x 0) ^ 2 / 2 + b * (max (-x) 0) ^ 2 / 2

/-- Definitional expansion of `oscillatorEnergy`. -/
theorem oscillatorEnergy_def (a b x y : ℝ) :
    oscillatorEnergy a b x y =
      y ^ 2 / 2 + a * (max x 0) ^ 2 / 2 + b * (max (-x) 0) ^ 2 / 2 :=
  by rfl

/-- Nonnegativity of `oscillatorEnergy` for nonnegative stiffnesses `a, b ≥ 0`. -/
theorem oscillatorEnergy_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    0 ≤ oscillatorEnergy a b x y := by
  rw [oscillatorEnergy_def]
  positivity

private lemma sq_posPart_add_sq_negPart (x : ℝ) :
    (max x 0) ^ 2 + (max (-x) 0) ^ 2 = |x| ^ 2 := by
  rcases le_total x 0 with hx | hx
  · simp [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), sq_abs]
  · simp [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sq_abs]

/-- Lower quadratic coercivity of `oscillatorEnergy` in terms of `|x|² + |y|²`. -/
theorem mul_norm_sq_le_oscillatorEnergy (a b x y : ℝ) :
    min 1 (min a b) / 2 * (|x| ^ 2 + |y| ^ 2) ≤ oscillatorEnergy a b x y := by
  rw [oscillatorEnergy_def]
  let c : ℝ := min 1 (min a b)
  have hc1 : c ≤ 1 := min_le_left _ _
  have hca : c ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have hcb : c ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  have hsq := sq_posPart_add_sq_negPart x
  have hcomb : c / 2 * (|x| ^ 2 + |y| ^ 2) =
      c * |y| ^ 2 / 2 + c * (max x 0) ^ 2 / 2 + c * (max (-x) 0) ^ 2 / 2 := by
    rw [← hsq]; ring
  nlinarith [sq_nonneg y, sq_nonneg (max x 0), sq_nonneg (max (-x) 0), sq_abs y]

/-- Upper quadratic coercivity of `oscillatorEnergy` in terms of `|x|² + |y|²`. -/
theorem oscillatorEnergy_le_mul_norm_sq (a b x y : ℝ) :
    oscillatorEnergy a b x y ≤ max 1 (max a b) / 2 * (|x| ^ 2 + |y| ^ 2) := by
  rw [oscillatorEnergy_def]
  let C : ℝ := max 1 (max a b)
  have h1C : 1 ≤ C := le_max_left _ _
  have haC : a ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hbC : b ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hsq := sq_posPart_add_sq_negPart x
  have hcomb : C / 2 * (|x| ^ 2 + |y| ^ 2) =
      C * |y| ^ 2 / 2 + C * (max x 0) ^ 2 / 2 + C * (max (-x) 0) ^ 2 / 2 := by
    rw [← hsq]; ring
  nlinarith [sq_nonneg y, sq_nonneg (max x 0), sq_nonneg (max (-x) 0), sq_abs y]

/-- The smooth primitive `u ↦ (u⁺)² / 2` is differentiable everywhere on `ℝ` with derivative
`u⁺ = max u 0`. -/
theorem hasDerivAt_half_posPart_sq (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (max u 0) ^ 2 / 2) (max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : (fun u : ℝ ↦ (max u 0) ^ 2 / 2) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hx) fun u hu ↦ by simp [max_eq_right hu.out.le]
    simpa [max_eq_right hx.le] using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, hasDerivAt_iff_tendsto]
    refine squeeze_zero (fun _ ↦ by positivity) (fun u ↦ ?_)
      (by simpa using ((continuous_abs.div_const (2 : ℝ)).continuousAt (x := 0)).tendsto)
    simp only [sub_zero, smul_zero, Real.norm_eq_abs]
    rw [show max (0 : ℝ) 0 ^ 2 / 2 = 0 by norm_num, sub_zero]
    by_cases hu : u = 0
    · subst hu; simp
    · have hpos : |max u 0| ≤ |u| := by
        rcases le_total u 0 with h | h <;> simp [h, abs_of_nonneg]
      have hsq : |max u 0| ^ 2 ≤ |u| ^ 2 := by nlinarith [abs_nonneg (max u 0), abs_nonneg u]
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (max u 0) ^ 2 / 2)]
      calc
        |u|⁻¹ * ((max u 0) ^ 2 / 2) = |u|⁻¹ * (|max u 0| ^ 2 / 2) := by rw [sq_abs]
        _ ≤ |u|⁻¹ * (|u| ^ 2 / 2) := by gcongr
        _ = |u| / 2 := by have hu' : |u| ≠ 0 := abs_ne_zero.mpr hu; field_simp [hu']
  · have hev : (fun u : ℝ ↦ (max u 0) ^ 2 / 2) =ᶠ[𝓝 x] fun u ↦ u ^ 2 / 2 :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun u hu ↦ by simp [max_eq_left hu.out.le]
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x := by
      simpa using (hasDerivAt_pow 2 x).div_const 2
    simpa [max_eq_left hx.le] using hpow.congr_of_eventuallyEq hev

/-- Along any solution `x` of the coupled asymmetric oscillator system, the time derivative
of the `i`-th oscillator energy `oscillatorEnergy (a i) (b i) (x t i) (deriv x t i)` equals
`deriv x t i * (p i t - φ i (x t (i + 1)))`. -/
theorem hasDerivAt_oscillatorEnergy_sol
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : IsCoupledAsymmetricOscillatorSol a b φ p x) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun s ↦ oscillatorEnergy (a i) (b i) (x s i) (deriv x s i))
      (deriv x t i * (p i t - φ i (x t (i + 1)))) t := by
  obtain ⟨hx_diff, hx_deriv2⟩ := isCoupledAsymmetricOscillatorSol_iff.mp hx
  have hxi : HasDerivAt (fun s ↦ x s i) (deriv x t i) t := by
    convert (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hx_diff t).hasDerivAt using 1 <;> rfl
  have hyi : HasDerivAt (fun s ↦ deriv x s i)
      (-a i * max (x t i) 0 + b i * max (-x t i) 0 - φ i (x t (i + 1)) + p i t) t := by
    convert (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hx_deriv2 t) using 1 <;> rfl
  have ht1 := (hyi.pow 2).div_const 2
  have ht2 : HasDerivAt (fun s ↦ a i * ((max (x s i) 0) ^ 2 / 2))
      (a i * (max (x t i) 0 * deriv x t i)) t := by
    simpa [Function.comp_def] using
      (HasDerivAt.comp t (hasDerivAt_half_posPart_sq (x t i)) hxi).const_mul (a i)
  have ht3 : HasDerivAt (fun s ↦ b i * ((max (-x s i) 0) ^ 2 / 2))
      (b i * (max (-x t i) 0 * (-deriv x t i))) t := by
    simpa [Function.comp_def] using
      (HasDerivAt.comp t (hasDerivAt_half_posPart_sq (-x t i)) hxi.neg).const_mul (b i)
  have hsum : HasDerivAt
      (fun s ↦ (deriv x s i) ^ 2 / 2 + a i * ((max (x s i) 0) ^ 2 / 2) +
        b i * ((max (-x s i) 0) ^ 2 / 2))
      ((2 * (deriv x t i) ^ 1 *
          (-a i * max (x t i) 0 + b i * max (-x t i) 0 - φ i (x t (i + 1)) + p i t)) / 2 +
        a i * (max (x t i) 0 * deriv x t i) + b i * (max (-x t i) 0 * (-deriv x t i))) t :=
    (ht1.add ht2).add ht3
  have hfun :
      (fun s ↦ (deriv x s i) ^ 2 / 2 + a i * ((max (x s i) 0) ^ 2 / 2) +
        b i * ((max (-x s i) 0) ^ 2 / 2)) =
      fun s ↦ oscillatorEnergy (a i) (b i) (x s i) (deriv x s i) := funext fun s ↦ by
    rw [oscillatorEnergy_def, mul_div_assoc, mul_div_assoc]
  rwa [hfun, show (2 * (deriv x t i) ^ 1 *
      (-a i * max (x t i) 0 + b i * max (-x t i) 0 - φ i (x t (i + 1)) + p i t)) / 2 +
      a i * (max (x t i) 0 * deriv x t i) + b i * (max (-x t i) 0 * (-deriv x t i)) =
    deriv x t i * (p i t - φ i (x t (i + 1))) by ring] at hsum

/-- Gronwall-type continuous-time blowup bridge in the future (`t → +∞`): if the `2πℕ`-sampled
states `(|x_i(2kπ)|² + |x'_i(2kπ)|²)` diverge to `+∞`, then `|x_i(t)|² + |x'_i(t)|² → +∞`
as `t → +∞`. -/
theorem tendsto_norm_sq_atTop_of_tendsto_samples
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {i : Fin 2}
    (hx : IsCoupledAsymmetricOscillatorSol a b φ p x)
    (ha : 0 < a i) (hb : 0 < b i)
    {M_φ M_p : ℝ}
    (hφ_bdd : ∀ u, |φ i u| ≤ M_φ)
    (hp_bdd : ∀ t, |p i t| ≤ M_p)
    (htend : Filter.Tendsto
      (fun k : ℕ ↦ |x (2 * (k : ℝ) * Real.pi) i| ^ 2 +
        |deriv x (2 * (k : ℝ) * Real.pi) i| ^ 2)
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
      Filter.atTop Filter.atTop := by
  let E : ℝ → ℝ := fun t ↦ oscillatorEnergy (a i) (b i) (x t i) (deriv x t i) + 1
  have hE_pos : ∀ t : ℝ, 0 < E t := fun t ↦ by
    dsimp [E]; linarith [oscillatorEnergy_nonneg ha.le hb.le (x t i) (deriv x t i)]
  let M : ℝ := M_p + M_φ
  have hM0 : 0 ≤ M :=
    add_nonneg ((abs_nonneg _).trans (hp_bdd 0)) ((abs_nonneg _).trans (hφ_bdd 0))
  have hE_deriv : ∀ t : ℝ,
      HasDerivAt (fun s ↦ E s * Real.exp (M * s))
        ((deriv x t i * (p i t - φ i (x t (i + 1))) + M * E t) * Real.exp (M * t)) t := fun t ↦ by
    have hE_d := (hasDerivAt_oscillatorEnergy_sol hx i t).add_const 1
    have hexp_d := ((hasDerivAt_id t).const_mul M).exp
    convert hE_d.mul (by simpa using hexp_d) using 1
    ring
  have hE_mono : Monotone (fun s ↦ E s * Real.exp (M * s)) := by
    refine monotone_of_hasDerivAt_nonneg hE_deriv fun t ↦ mul_nonneg ?_ (Real.exp_pos _).le
    have hy_le : |deriv x t i| ≤ E t := by
      have hy_sq : |deriv x t i| ≤ (deriv x t i) ^ 2 / 2 + 1 / 2 := by
        nlinarith [sq_nonneg (|deriv x t i| - 1), sq_abs (deriv x t i)]
      have hEn : (deriv x t i) ^ 2 / 2 ≤ oscillatorEnergy (a i) (b i) (x t i) (deriv x t i) := by
        rw [oscillatorEnergy_def]
        linarith [show 0 ≤ a i * (max (x t i) 0) ^ 2 / 2 by positivity,
          show 0 ≤ b i * (max (-x t i) 0) ^ 2 / 2 by positivity]
      dsimp [E]; linarith
    have hpf : |p i t - φ i (x t (i + 1))| ≤ M :=
      (abs_sub _ _).trans (add_le_add (hp_bdd t) (hφ_bdd (x t (i + 1))))
    have hprod := mul_le_mul hy_le hpf (abs_nonneg _) (hE_pos t).le
    rw [← abs_mul, mul_comm (E t)] at hprod
    linarith [(abs_le.mp hprod).1]
  let c : ℝ := min 1 (min (a i) (b i)) / 2
  have hc : 0 < c := by dsimp [c]; positivity
  let C : ℝ := max 1 (max (a i) (b i)) / 2
  have hC : 0 < C := by dsimp [C]; positivity
  have hE_samples : Filter.Tendsto (fun k : ℕ ↦ E (2 * (k : ℝ) * Real.pi))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun k ↦ ?_) (htend.const_mul_atTop hc)
    dsimp [E, c]
    linarith [mul_norm_sq_le_oscillatorEnergy (a i) (b i)
      (x (2 * (k : ℝ) * Real.pi) i) (deriv x (2 * (k : ℝ) * Real.pi) i)]
  have hE_atTop : Filter.Tendsto E Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop] at hE_samples ⊢
    intro B
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hE_samples (B * Real.exp (2 * Real.pi * M)))
    refine Filter.eventually_atTop.mpr ⟨2 * (K : ℝ) * Real.pi, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := le_trans (by positivity) ht
    let k : ℕ := Int.toNat ⌊t / (2 * Real.pi)⌋
    have hk_floor : (k : ℝ) = (⌊t / (2 * Real.pi)⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (div_nonneg ht0 Real.two_pi_pos.le))
    have hle_t : 2 * (k : ℝ) * Real.pi ≤ t := by
      have hfl := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (t / (2 * Real.pi)))
      rw [← hk_floor] at hfl; linarith
    have ht_lt : t < 2 * ((k : ℝ) + 1) * Real.pi := by
      have hfl := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
      rw [← hk_floor] at hfl; linarith
    have hk_ge_K : K ≤ k := by
      have hfl : (K : ℤ) ≤ ⌊t / (2 * Real.pi)⌋ := Int.le_floor.mpr (by
        rw [le_div_iff₀ Real.two_pi_pos]; push_cast; linarith)
      have hflR : (K : ℝ) ≤ (⌊t / (2 * Real.pi)⌋ : ℝ) := by exact_mod_cast hfl
      rw [← hk_floor] at hflR
      exact Nat.cast_le.mp hflR
    have hdiv : E (2 * (k : ℝ) * Real.pi) * Real.exp (-(2 * Real.pi * M)) ≤ E t := by
      have hstep1 : E (2 * (k : ℝ) * Real.pi) * Real.exp (M * (2 * (k : ℝ) * Real.pi - t)) ≤
          E t := by
        rw [show Real.exp (M * (2 * (k : ℝ) * Real.pi - t)) =
            Real.exp (M * (2 * (k : ℝ) * Real.pi)) / Real.exp (M * t) by
            rw [← Real.exp_sub]; ring_nf,
          ← mul_div_assoc, div_le_iff₀ (Real.exp_pos (M * t))]
        exact hE_mono hle_t
      calc
        E (2 * (k : ℝ) * Real.pi) * Real.exp (-(2 * Real.pi * M))
            ≤ E (2 * (k : ℝ) * Real.pi) * Real.exp (M * (2 * (k : ℝ) * Real.pi - t)) := by
          gcongr
          · exact (hE_pos _).le
          · nlinarith [show t - 2 * (k : ℝ) * Real.pi ≤ 2 * Real.pi by linarith]
        _ ≤ E t := hstep1
    have hmul : B ≤ E (2 * (k : ℝ) * Real.pi) * Real.exp (-(2 * Real.pi * M)) := by
      have hK_bound := hK k hk_ge_K
      calc
        B = B * Real.exp (2 * Real.pi * M) * Real.exp (-(2 * Real.pi * M)) := by
          rw [Real.exp_neg]
          have hexp_ne : Real.exp (2 * Real.pi * M) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hexp_ne]
        _ ≤ E (2 * (k : ℝ) * Real.pi) * Real.exp (-(2 * Real.pi * M)) := by gcongr
    exact hmul.trans hdiv
  have hsub_atTop : Filter.Tendsto (fun t : ℝ ↦ E t - 1) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop] at hE_atTop ⊢
    intro B
    filter_upwards [hE_atTop (B + 1)] with t ht
    linarith
  have hmul_atTop : Filter.Tendsto (fun t : ℝ ↦ C * (|x t i| ^ 2 + |deriv x t i| ^ 2))
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun t ↦ by
      dsimp [E, C]; simpa [sub_add_cancel] using
        oscillatorEnergy_le_mul_norm_sq (a i) (b i) (x t i) (deriv x t i)) hsub_atTop
  simpa [inv_mul_cancel_left₀ hC.ne'] using hmul_atTop.const_mul_atTop (inv_pos.mpr hC)

/-- Gronwall-type continuous-time blowup bridge in the past (`t → -∞`): if the `(-2πℕ)`-sampled
states `(|x_i(-2kπ)|² + |x'_i(-2kπ)|²)` diverge to `+∞`, then `|x_i(t)|² + |x'_i(t)|² → +∞`
as `t → -∞`. -/
theorem tendsto_norm_sq_atBot_of_timeRev
    {a b : Fin 2 → ℝ} {φ p : Fin 2 → ℝ → ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {i : Fin 2}
    (hx : IsCoupledAsymmetricOscillatorSol a b φ p x)
    (ha : 0 < a i) (hb : 0 < b i)
    {M_φ M_p : ℝ}
    (hφ_bdd : ∀ u, |φ i u| ≤ M_φ)
    (hp_bdd : ∀ t, |p i t| ≤ M_p)
    (htend : Filter.Tendsto
      (fun k : ℕ ↦ |x (-(2 * (k : ℝ) * Real.pi)) i| ^ 2 +
        |deriv x (-(2 * (k : ℝ) * Real.pi)) i| ^ 2)
      Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun t : ℝ ↦ |x t i| ^ 2 + |deriv x t i| ^ 2)
      Filter.atBot Filter.atTop := by
  let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x (-t)
  have hy_deriv : ∀ t : ℝ, deriv y t = -deriv x (-t) := fun t ↦ by
    simpa [y] using deriv_comp_neg (f := x) (x := t)
  have htend_y : Filter.Tendsto
      (fun k : ℕ ↦ |y (2 * (k : ℝ) * Real.pi) i| ^ 2 +
        |deriv y (2 * (k : ℝ) * Real.pi) i| ^ 2)
      Filter.atTop Filter.atTop := by
    simpa [y, hy_deriv, PiLp.neg_apply, abs_neg] using htend
  have hy_atTop := tendsto_norm_sq_atTop_of_tendsto_samples
    (isCoupledAsymmetricOscillatorSol_neg hx) ha hb hφ_bdd (fun t ↦ hp_bdd (-t)) htend_y
  have hneg_tend : Filter.Tendsto (fun t : ℝ ↦ -t) Filter.atBot Filter.atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atBot.mpr ⟨-B, fun _ ht ↦ by linarith⟩
  simpa [Function.comp_def, y, hy_deriv, PiLp.neg_apply, abs_neg] using hy_atTop.comp hneg_tend

end Papers.arxiv_2103_06699

end
