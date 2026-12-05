module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeed Bagherinejad1, S. Mohammad
   Razavizadeh, "Direction-Based Jamming Detection and Suppression in mmWave Massive MIMO
   Networks", arXiv:2104.01856 (v1), https://arxiv.org/abs/2104.01856, DOI:
   https://doi.org/10.1049/cmu2.12190. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2104_01856.Defs
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Distributions.ExponentialThreshold
import Mathlib.Algebra.Field.GeomSum
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Probability.Distributions.Gamma.Sum
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# System Model, Spatial Fourier Basis, and Null-Hypothesis RP Energy Law

Formalizes the mathematical properties of the angular-domain channel model and the first stage of
jamming detection from Sections II and III-A of Bagherinejad and Razavizadeh (`arXiv:2104.01856v1`):

- Bounds on sampled directional sines `sampledSine` and sampled directions of arrival
  `sampledAngle`.
- Orthonormality of the array steering vectors `steeringVector M (sampledAngle M i)` and unitarity
  of the spatial Fourier basis matrix `steeringBasisMatrix M ∈ Matrix.unitaryGroup (Fin M) ℂ`.
- Equivalence between the matrix virtual channel representation `vcrChannel` and the active-RP
  sum `vcrChannelSum`, and orthogonal pilot de-spreading `despreadPilot`.
- Angular-domain signal projection `angularDomainSignal`, vanishing of signal components under
  the null hypothesis `\mathcal{H}_{0,i}^{RP}`, invariance of centered isotropic proper complex
  Gaussian noise under the unitary spatial transform `U^H`, and the Gamma/Erlang distribution
  `gammaMeasure N_d σ_zSq⁻¹` of the multi-subcarrier received energy `rpEnergyStat` under
  `\mathcal{H}_{0,i}^{RP}`.

## Main declarations

- `Papers.arxiv_2104_01856.abs_sampledSine_lt_one`
- `Papers.arxiv_2104_01856.sin_sampledAngle`
- `Papers.arxiv_2104_01856.sampledAngle_mem_Ioo`
- `Papers.arxiv_2104_01856.inner_steeringVector_sampledAngle`
- `Papers.arxiv_2104_01856.steeringBasisMatrix_conjTranspose_mul_self`
- `Papers.arxiv_2104_01856.steeringBasisMatrix_mul_conjTranspose_self`
- `Papers.arxiv_2104_01856.steeringBasisMatrix_mem_unitaryGroup`
- `Papers.arxiv_2104_01856.vcrChannel_eq_vcrChannelSum`
- `Papers.arxiv_2104_01856.pilot_despread_eq`
- `Papers.arxiv_2104_01856.angularDomainSignal_eq`
- `Papers.arxiv_2104_01856.angularDomainSignal_apply_of_notMem_union`
- `Papers.arxiv_2104_01856.null_angularNoise_hasLaw_properComplexGaussian`
- `Papers.arxiv_2104_01856.null_rpEnergyStat_hasLaw_gammaMeasure`

## Source correspondence

- `main.tex` (`arXiv:2104.01856v1`), Sections II and III-A.

## Formalization Notes

None in Sections II and III-A.
-/

public section

namespace Papers.arxiv_2104_01856

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder InnerProductSpace Matrix

/-! ### Section II-A: Sampled Directional Sines, Angles, and Unitary Spatial Basis -/

/-- Each sampled directional sine lies in `[-(M - 1) / M, (M - 1) / M]`. -/
theorem abs_sampledSine_le {M : ℕ} (hM : 0 < M) (i : Fin M) :
    |sampledSine M i| ≤ ((M : ℝ) - 1) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg i.val
  have hiM : (i.val : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i.isLt
  have hmul :
      (2 / (M : ℝ)) * ((i.val : ℝ) - ((M : ℝ) - 1) / 2) * (M : ℝ) =
        2 * (i.val : ℝ) - ((M : ℝ) - 1) := by
    field_simp [hM_pos.ne']
  rw [sampledSine_def, abs_le]
  constructor
  · rw [neg_le, le_div_iff₀ hM_pos]
    linarith
  · rw [le_div_iff₀ hM_pos]
    linarith

/-- Each sampled directional sine has strict magnitude `< 1`. -/
theorem abs_sampledSine_lt_one {M : ℕ} (hM : 0 < M) (i : Fin M) :
    |sampledSine M i| < 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine (abs_sampledSine_le hM i).trans_lt ?_
  rw [div_lt_one hM_pos]
  linarith

/-- Taking the sine of the `i`-th sampled angle recovers `sampledSine M i`. -/
theorem sin_sampledAngle {M : ℕ} (hM : 0 < M) (i : Fin M) :
    Real.sin (sampledAngle M i) = sampledSine M i := by
  have hb := abs_le.mp (abs_sampledSine_lt_one hM i).le
  rw [sampledAngle_def]
  exact Real.sin_arcsin hb.1 hb.2

/-- Every sampled angle `φ_i` lies strictly inside `(-π / 2, π / 2)`. -/
theorem sampledAngle_mem_Ioo {M : ℕ} (hM : 0 < M) (i : Fin M) :
    sampledAngle M i ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hb := abs_lt.mp (abs_sampledSine_lt_one hM i)
  rw [sampledAngle_def]
  exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr hb.1, Real.arcsin_lt_pi_div_two.mpr hb.2⟩

/-- Orthonormality of the discrete spatial steering vectors `a(φ_i)`. -/
theorem inner_steeringVector_sampledAngle {M : ℕ} (hM : 0 < M) (i j : Fin M) :
    inner ℂ (steeringVector M (sampledAngle M i)) (steeringVector M (sampledAngle M j)) =
      if i = j then 1 else 0 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  set z : ℂ :=
    Complex.I * 2 * (Real.pi : ℂ) * ((i.val : ℂ) - (j.val : ℂ)) / (M : ℂ)
  set r : ℂ := Complex.exp z
  have hterm :
      ∀ m : Fin M,
        starRingEnd ℂ (steeringVector M (sampledAngle M i) m) *
            steeringVector M (sampledAngle M j) m =
          ((1 / (M : ℝ) : ℝ) : ℂ) * r ^ m.val := by
    intro m
    rw [steeringVector_apply, steeringVector_apply]
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I,
      map_natCast, Complex.conj_ofReal]
    have hscale :
        ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) =
          ((1 / (M : ℝ) : ℝ) : ℂ) := by
      norm_cast
      rw [one_div_mul_one_div, Real.mul_self_sqrt hM_pos.le]
    have hsin_diff :
        ((Real.sin (sampledAngle M i) : ℝ) : ℂ) - ((Real.sin (sampledAngle M j) : ℝ) : ℂ) =
          2 * ((i.val : ℂ) - (j.val : ℂ)) / (M : ℂ) := by
      rw [sin_sampledAngle hM i, sin_sampledAngle hM j, sampledSine_def, sampledSine_def]
      push_cast
      field_simp [hM_ne]
      ring
    have hexp_arg :
        -(-Complex.I) * (m.val : ℂ) * (Real.pi : ℂ) *
            ((Real.sin (sampledAngle M i) : ℝ) : ℂ) +
          -Complex.I * (m.val : ℂ) * (Real.pi : ℂ) *
            ((Real.sin (sampledAngle M j) : ℝ) : ℂ) =
          (m.val : ℂ) * z := by
      have h1 :
          -(-Complex.I) * (m.val : ℂ) * (Real.pi : ℂ) *
              ((Real.sin (sampledAngle M i) : ℝ) : ℂ) +
            -Complex.I * (m.val : ℂ) * (Real.pi : ℂ) *
              ((Real.sin (sampledAngle M j) : ℝ) : ℂ) =
            Complex.I * (m.val : ℂ) * (Real.pi : ℂ) *
              (((Real.sin (sampledAngle M i) : ℝ) : ℂ) -
                ((Real.sin (sampledAngle M j) : ℝ) : ℂ)) := by
        ring
      rw [h1, hsin_diff]
      dsimp [z]
      field_simp [hM_ne]
    calc
      ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (-(-Complex.I) * (m.val : ℂ) * (Real.pi : ℂ) *
                ((Real.sin (sampledAngle M i) : ℝ) : ℂ)) *
          (((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
            Complex.exp
              (-Complex.I * (m.val : ℂ) * (Real.pi : ℂ) *
                ((Real.sin (sampledAngle M j) : ℝ) : ℂ)))
        = (((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ)) *
            (Complex.exp
                (-(-Complex.I) * (m.val : ℂ) * (Real.pi : ℂ) *
                  ((Real.sin (sampledAngle M i) : ℝ) : ℂ)) *
              Complex.exp
                (-Complex.I * (m.val : ℂ) * (Real.pi : ℂ) *
                  ((Real.sin (sampledAngle M j) : ℝ) : ℂ))) := by ring
      _ = ((1 / (M : ℝ) : ℝ) : ℂ) * Complex.exp ((m.val : ℂ) * z) := by
          rw [hscale, ← Complex.exp_add, hexp_arg]
      _ = ((1 / (M : ℝ) : ℝ) : ℂ) * r ^ m.val := by
          rw [Complex.exp_nat_mul]
  rw [PiLp.inner_apply]
  simp_rw [RCLike.inner_apply, mul_comm _ (starRingEnd ℂ _), hterm, ← Finset.mul_sum]
  split_ifs with hij
  · subst hij
    have hz0 : z = 0 := by simp [z]
    have hr1 : r = 1 := by simp [r, hz0]
    rw [hr1]
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    push_cast
    exact one_div_mul_cancel hM_ne
  · have hr_ne : r ≠ 1 := by
      intro hr1
      rw [Complex.exp_eq_one_iff] at hr1
      rcases hr1 with ⟨n, hn⟩
      have hmul : (M : ℂ) * z = (M : ℂ) * ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) :=
        congrArg ((M : ℂ) * ·) hn
      have hMz : (M : ℂ) * z = Complex.I * 2 * (Real.pi : ℂ) * ((i.val : ℂ) - (j.val : ℂ)) := by
        dsimp [z]
        exact mul_div_cancel₀ _ hM_ne
      rw [hMz] at hmul
      have h2piI : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiff_c : ((i.val : ℂ) - (j.val : ℂ)) = (M : ℂ) * (n : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc
          2 * (Real.pi : ℂ) * Complex.I * ((i.val : ℂ) - (j.val : ℂ))
            = Complex.I * 2 * (Real.pi : ℂ) * ((i.val : ℂ) - (j.val : ℂ)) := by ring
          _ = (M : ℂ) * ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := hmul
          _ = 2 * (Real.pi : ℂ) * Complex.I * ((M : ℂ) * (n : ℂ)) := by ring
      have hdiff_z : (i.val : ℤ) - (j.val : ℤ) = (M : ℤ) * n := by
        exact_mod_cast hdiff_c
      have hi_lt : (i.val : ℤ) < (M : ℤ) := Nat.cast_lt.mpr i.isLt
      have hj_lt : (j.val : ℤ) < (M : ℤ) := Nat.cast_lt.mpr j.isLt
      have hn_lt : n < 1 := by nlinarith
      have hn_gt : -1 < n := by nlinarith
      have hn0 : n = 0 := by omega
      rw [hn0, mul_zero] at hdiff_z
      have hval_eq : i.val = j.val := by omega
      exact hij (Fin.ext hval_eq)
    have hrM : r ^ M = 1 := by
      dsimp [r]
      rw [← Complex.exp_nat_mul]
      have hMz :
          (M : ℂ) * z =
            (((i.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [z]
        rw [mul_div_cancel₀ _ hM_ne]
        push_cast
        ring
      rw [hMz]
      exact Complex.exp_int_mul_two_pi_mul_I ((i.val : ℤ) - (j.val : ℤ))
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hr_ne, hrM]
    simp

/-- The spatial Fourier basis matrix `U` satisfies `U^H U = I`. -/
theorem steeringBasisMatrix_conjTranspose_mul_self {M : ℕ} (hM : 0 < M) :
    (steeringBasisMatrix M)ᴴ * steeringBasisMatrix M = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have hentry :
      ∑ m : Fin M, (steeringBasisMatrix M)ᴴ i m * steeringBasisMatrix M m j =
        inner ℂ (steeringVector M (sampledAngle M i)) (steeringVector M (sampledAngle M j)) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Matrix.conjTranspose_apply, steeringBasisMatrix_apply, steeringBasisMatrix_apply,
      RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [hentry, inner_steeringVector_sampledAngle hM i j, Matrix.one_apply]

/-- The spatial Fourier basis matrix `U` satisfies `U U^H = I`. -/
theorem steeringBasisMatrix_mul_conjTranspose_self {M : ℕ} (hM : 0 < M) :
    steeringBasisMatrix M * (steeringBasisMatrix M)ᴴ = 1 :=
  mul_eq_one_comm.mp (steeringBasisMatrix_conjTranspose_mul_self hM)

/-- The spatial Fourier basis matrix `U` belongs to `Matrix.unitaryGroup (Fin M) ℂ`. -/
theorem steeringBasisMatrix_mem_unitaryGroup {M : ℕ} (hM : 0 < M) :
    steeringBasisMatrix M ∈ Matrix.unitaryGroup (Fin M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  exact steeringBasisMatrix_conjTranspose_mul_self hM

/-! ### Section II-A & II-B: VCR Channel Equivalence and Orthogonal Pilot De-spreading -/

/-- When `g̃` vanishes outside the active RP set `Ω`, the matrix-vector VCR channel `vcrChannel`
equals the active-RP steering-vector sum `vcrChannelSum`. -/
theorem vcrChannel_eq_vcrChannelSum {M : ℕ} (β : ℝ) (C : ℕ) (Ω : Finset (Fin M))
    {gTilde : Fin M → ℂ} (hsupp : ∀ i, i ∉ Ω → gTilde i = 0) :
    vcrChannel M β C gTilde = vcrChannelSum M β C Ω gTilde := by
  ext m
  rw [vcrChannel_apply, vcrChannelSum_apply, Matrix.mulVec, dotProduct]
  congr 1
  simp_rw [steeringBasisMatrix_apply, mul_comm (gTilde _)]
  symm
  refine Finset.sum_subset (Finset.subset_univ Ω) fun i _ hi ↦ ?_
  rw [hsupp i hi, mul_zero]

/-- Specialization of `vcrChannel_eq_vcrChannelSum` to the active RP set `activeRPSet M θBar Δ`. -/
theorem vcrChannel_eq_vcrChannelSum_activeRPSet {M : ℕ} (β : ℝ) (C : ℕ) (θBar Δ : ℝ)
    {gTilde : Fin M → ℂ} (hsupp : ∀ i, i ∉ activeRPSet M θBar Δ → gTilde i = 0) :
    vcrChannel M β C gTilde = vcrChannelSum M β C (activeRPSet M θBar Δ) gTilde :=
  vcrChannel_eq_vcrChannelSum β C (activeRPSet M θBar Δ) hsupp

private theorem mulVec_vecMulVec_star {M τ : ℕ} (u : Fin M → ℂ) (v w : Fin τ → ℂ) (m : Fin M) :
    Matrix.mulVec (Matrix.vecMulVec u (star v)) w m =
      u m * inner ℂ (WithLp.toLp 2 v) (WithLp.toLp 2 w) := by
  rw [Matrix.mulVec, dotProduct, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, RCLike.inner_apply, Complex.star_def]
  ring

/-- Orthogonal pilot de-spreading: multiplying
the received training matrix `Y_t` by the `k`-th user's unit-norm orthogonal pilot `s_{f(k)}`
eliminates all other users' pilot interference while retaining the `k`-th user's channel, the
jammer's correlated contribution `γ_k = s_w^H s_{f(k)}`, and the de-spread noise `Z_t s_{f(k)}`. -/
theorem pilot_despread_eq {M τ K : ℕ} {S : Matrix (Fin τ) (Fin τ) ℂ} (hS : Sᴴ * S = 1)
    {f : Fin K → Fin τ} (hf : Function.Injective f) (p_t : Fin K → ℝ) (q_t : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (h_w : EuclideanSpace ℂ (Fin M))
    (s_w : Fin τ → ℂ) (Z_t : Matrix (Fin M) (Fin τ) ℂ) (k : Fin K) :
    despreadPilot
        ((∑ l : Fin K,
            ((Real.sqrt ((τ : ℝ) * p_t l) : ℝ) : ℂ) •
              Matrix.vecMulVec (h l).ofLp (star fun j ↦ S j (f l))) +
          ((Real.sqrt ((τ : ℝ) * q_t) : ℝ) : ℂ) • Matrix.vecMulVec h_w.ofLp (star s_w) + Z_t)
        (fun j ↦ S j (f k)) =
      ((Real.sqrt ((τ : ℝ) * p_t k) : ℝ) : ℂ) • h k +
        (((Real.sqrt ((τ : ℝ) * q_t) : ℝ) : ℂ) *
          pilotJammerCorr s_w (fun j ↦ S j (f k))) • h_w +
        despreadPilot Z_t (fun j ↦ S j (f k)) := by
  ext m
  simp only [despreadPilot_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply]
  have horth :
      ∀ l : Fin K,
        inner ℂ (WithLp.toLp 2 (fun j ↦ S j (f l))) (WithLp.toLp 2 (fun j ↦ S j (f k))) =
          if l = k then 1 else 0 := by
    intro l
    have hinner :
        inner ℂ (WithLp.toLp 2 (fun j ↦ S j (f l))) (WithLp.toLp 2 (fun j ↦ S j (f k))) =
          (Sᴴ * S) (f l) (f k) := by
      rw [PiLp.inner_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, RCLike.inner_apply, Complex.star_def, mul_comm]
    rw [hinner, hS, Matrix.one_apply]
    simp [hf.eq_iff]
  have husers :
      (∑ l : Fin K,
        ((Real.sqrt ((τ : ℝ) * p_t l) : ℝ) : ℂ) *
          Matrix.mulVec (Matrix.vecMulVec (h l).ofLp (star fun j ↦ S j (f l)))
            (fun j ↦ S j (f k)) m) =
      ((Real.sqrt ((τ : ℝ) * p_t k) : ℝ) : ℂ) * h k m := by
    rw [Finset.sum_eq_single k]
    · simp only [mulVec_vecMulVec_star, horth k, ↓reduceIte, mul_one]
    · intro l _ hlk
      simp only [mulVec_vecMulVec_star, horth l, hlk, ↓reduceIte, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [husers, mulVec_vecMulVec_star, pilotJammerCorr_def]
  ring

/-! ### Section III-A: Angular-Domain Signal Projection and Null-Hypothesis Gamma Law -/

private theorem angularDomainSignal_vcrChannel {M : ℕ} (hM : 0 < M) (β : ℝ)
    (C : ℕ) (g : Fin M → ℂ) :
    angularDomainSignal M (vcrChannel M β C g) =
      ((Real.sqrt ((M : ℝ) * β / (C : ℝ)) : ℝ) : ℂ) • WithLp.toLp 2 g := by
  ext i
  rw [angularDomainSignal_apply, vcrChannel_def, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, steeringBasisMatrix_conjTranspose_mul_self hM, Matrix.one_mulVec]
  rfl

/-- Projecting the de-spread received pilot vector onto the spatial Fourier basis `U^H` yields the
angular-domain representation `\tilde{y}_{t,k}^n` (`\label{Rec_Ang_Dom}`, Eq. (13)). -/
theorem angularDomainSignal_eq {M τ C_k C_w : ℕ} (hM : 0 < M)
    {p_tk q_t β_k β_w : ℝ} (hβk : 0 ≤ β_k) (hβw : 0 ≤ β_w) (γ_k : ℂ)
    (g_k g_w : Fin M → ℂ) (y_tk z_tk : EuclideanSpace ℂ (Fin M))
    (hy :
      y_tk =
        ((Real.sqrt ((τ : ℝ) * p_tk) : ℝ) : ℂ) • vcrChannel M β_k C_k g_k +
          (((Real.sqrt ((τ : ℝ) * q_t) : ℝ) : ℂ) * γ_k) • vcrChannel M β_w C_w g_w + z_tk) :
    angularDomainSignal M y_tk =
      ((Real.sqrt ((τ : ℝ) * p_tk * ((M : ℝ) * β_k / (C_k : ℝ))) : ℝ) : ℂ) •
          WithLp.toLp 2 g_k +
        (((Real.sqrt ((τ : ℝ) * q_t * ((M : ℝ) * β_w / (C_w : ℝ))) : ℝ) : ℂ) * γ_k) •
          WithLp.toLp 2 g_w +
        angularDomainSignal M z_tk := by
  have hμk : 0 ≤ (M : ℝ) * β_k / (C_k : ℝ) := by positivity
  have hμw : 0 ≤ (M : ℝ) * β_w / (C_w : ℝ) := by positivity
  have hlin :
      angularDomainSignal M y_tk =
        ((Real.sqrt ((τ : ℝ) * p_tk) : ℝ) : ℂ) •
            angularDomainSignal M (vcrChannel M β_k C_k g_k) +
          (((Real.sqrt ((τ : ℝ) * q_t) : ℝ) : ℂ) * γ_k) •
            angularDomainSignal M (vcrChannel M β_w C_w g_w) +
          angularDomainSignal M z_tk := by
    subst hy
    ext i
    simp [angularDomainSignal_apply, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hlin, angularDomainSignal_vcrChannel hM β_k, angularDomainSignal_vcrChannel hM β_w,
    smul_smul, smul_smul]
  have hsk :
      ((Real.sqrt ((τ : ℝ) * p_tk) : ℝ) : ℂ) *
          ((Real.sqrt ((M : ℝ) * β_k / (C_k : ℝ)) : ℝ) : ℂ) =
        ((Real.sqrt ((τ : ℝ) * p_tk * ((M : ℝ) * β_k / (C_k : ℝ))) : ℝ) : ℂ) := by
    norm_cast
    rw [mul_comm ((τ : ℝ) * p_tk), Real.sqrt_mul hμk, mul_comm]
  have hsw :
      (((Real.sqrt ((τ : ℝ) * q_t) : ℝ) : ℂ) * γ_k) *
          ((Real.sqrt ((M : ℝ) * β_w / (C_w : ℝ)) : ℝ) : ℂ) =
        ((Real.sqrt ((τ : ℝ) * q_t * ((M : ℝ) * β_w / (C_w : ℝ))) : ℝ) : ℂ) * γ_k := by
    have hsw_real :
        ((Real.sqrt ((τ : ℝ) * q_t) : ℝ) : ℂ) *
            ((Real.sqrt ((M : ℝ) * β_w / (C_w : ℝ)) : ℝ) : ℂ) =
          ((Real.sqrt ((τ : ℝ) * q_t * ((M : ℝ) * β_w / (C_w : ℝ))) : ℝ) : ℂ) := by
      norm_cast
      rw [mul_comm ((τ : ℝ) * q_t), Real.sqrt_mul hμw, mul_comm]
    calc
      (((Real.sqrt ((τ : ℝ) * q_t) : ℝ) : ℂ) * γ_k) *
          ((Real.sqrt ((M : ℝ) * β_w / (C_w : ℝ)) : ℝ) : ℂ)
        = (((Real.sqrt ((τ : ℝ) * q_t) : ℝ) : ℂ) *
            ((Real.sqrt ((M : ℝ) * β_w / (C_w : ℝ)) : ℝ) : ℂ)) * γ_k := by ring
      _ = ((Real.sqrt ((τ : ℝ) * q_t * ((M : ℝ) * β_w / (C_w : ℝ))) : ℝ) : ℂ) * γ_k := by
          rw [hsw_real]
  rw [hsk, hsw]

/-- Under the null hypothesis `\mathcal{H}_{0,i}^{RP}` (`g_{k,i} = 0` and `g_{w,i} = 0`), the
`i`-th angular-domain coordinate equals the noise coordinate `[\tilde{z}_{t,k}^n]_i`
(`\label{RP_Det}`, Eq. (14)). -/
theorem angularDomainSignal_apply_of_notMem_union {M τ C_k C_w : ℕ} (hM : 0 < M)
    {p_tk q_t β_k β_w : ℝ} (hβk : 0 ≤ β_k) (hβw : 0 ≤ β_w) (γ_k : ℂ)
    {g_k g_w : Fin M → ℂ} {y_tk z_tk : EuclideanSpace ℂ (Fin M)}
    (hy :
      y_tk =
        ((Real.sqrt ((τ : ℝ) * p_tk) : ℝ) : ℂ) • vcrChannel M β_k C_k g_k +
          (((Real.sqrt ((τ : ℝ) * q_t) : ℝ) : ℂ) * γ_k) • vcrChannel M β_w C_w g_w + z_tk)
    {i : Fin M} (hgk : g_k i = 0) (hgw : g_w i = 0) :
    angularDomainSignal M y_tk i = angularDomainSignal M z_tk i := by
  rw [angularDomainSignal_eq hM hβk hβw γ_k g_k g_w y_tk z_tk hy]
  simp [hgk, hgw]

/-- Unitary invariance of centered isotropic proper complex Gaussian noise under `U^H`: if
`z \sim \mathcal{CN}(0, \sigma_z^2 I_M)`, then
`\tilde{z} = U^H z \sim \mathcal{CN}(0, \sigma_z^2 I_M)`. -/
theorem null_angularNoise_hasLaw_properComplexGaussian {M : ℕ} (hM : 0 < M)
    {σ_zSq : ℝ} (hσ : 0 ≤ σ_zSq) {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {Z : Ω₀ → Fin M → ℂ}
    (hZ :
      HasLaw Z
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (σ_zSq • (1 : Matrix (Fin M) (Fin M) ℂ))) P) :
    HasLaw (fun ω ↦ (angularDomainSignal M (WithLp.toLp 2 (Z ω))).ofLp)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (σ_zSq • (1 : Matrix (Fin M) (Fin M) ℂ))) P := by
  have hC : (σ_zSq • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hσ
  have haff := hZ.affine_properComplexGaussianMeasure hC (steeringBasisMatrix M)ᴴ 0
  have hmean : (steeringBasisMatrix M)ᴴ *ᵥ (0 : Fin M → ℂ) + 0 = 0 := by simp
  have hcov :
      (steeringBasisMatrix M)ᴴ * (σ_zSq • (1 : Matrix (Fin M) (Fin M) ℂ)) *
          ((steeringBasisMatrix M)ᴴ)ᴴ =
        σ_zSq • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      steeringBasisMatrix_conjTranspose_mul_self hM]
  rw [hmean, hcov] at haff
  simpa [angularDomainSignal_def] using haff

/-- Under the null hypothesis `\mathcal{H}_{0,i}^{RP}` across `N_d > 0` independent subcarriers
with centered proper complex Gaussian noise of variance `\sigma_z^2 > 0`, the multi-subcarrier
received energy `W_{i,k} = \sum_{n=1}^{N_d} |[\tilde{y}_{t,k}^n]_i|^2` follows the Gamma/Erlang
law `gammaMeasure N_d σ_zSq⁻¹` (`\label{Sum_Over_sub-carrier}`, Eq. (18)). -/
theorem null_rpEnergyStat_hasLaw_gammaMeasure {M N_d : ℕ} (hM : 0 < M) (hNd : 0 < N_d)
    {σ_zSq : ℝ} (hσ : 0 < σ_zSq) {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    {yTilde zTilde : Fin N_d → Ω₀ → EuclideanSpace ℂ (Fin M)}
    (hindep : iIndepFun zTilde P)
    (hlaw :
      ∀ n : Fin N_d,
        HasLaw (fun ω ↦ (zTilde n ω).ofLp)
          (TauCeti.Probability.properComplexGaussianMeasure 0
            (σ_zSq • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    (i : Fin M) (hnull : ∀ (n : Fin N_d) (ω : Ω₀), yTilde n ω i = zTilde n ω i) :
    HasLaw (fun ω ↦ rpEnergyStat (fun n ↦ yTilde n ω) i)
      (gammaMeasure (N_d : ℝ) σ_zSq⁻¹) P := by
  have _ := hM
  have hC : (σ_zSq • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hσ.le
  have hi_var : 0 < ((σ_zSq • (1 : Matrix (Fin M) (Fin M) ℂ)) i i).re := by
    simpa using hσ
  have hcoord_law :
      ∀ n ∈ (Finset.univ : Finset (Fin N_d)),
        HasLaw (fun ω ↦ ‖zTilde n ω i‖ ^ 2) (gammaMeasure 1 σ_zSq⁻¹) P := by
    intro n _
    have hre : ((σ_zSq • (1 : Matrix (Fin M) (Fin M) ℂ)) i i).re = σ_zSq := by simp
    have hexp := hasLaw_normSq_properComplexGaussian (hlaw n) hC i hi_var
    rw [hre] at hexp
    exact hexp
  have hmeas : Measurable (fun v : EuclideanSpace ℂ (Fin M) ↦ ‖v i‖ ^ 2) :=
    ((EuclideanSpace.proj i).continuous.norm.pow 2).measurable
  have hindep_sq : iIndepFun (fun (n : Fin N_d) (ω : Ω₀) ↦ ‖zTilde n ω i‖ ^ 2) P :=
    hindep.comp (fun _ v ↦ ‖v i‖ ^ 2) (fun _ ↦ hmeas)
  have hne : (Finset.univ : Finset (Fin N_d)).Nonempty := by
    have _ : Nonempty (Fin N_d) := Fin.pos_iff_nonempty.mp hNd
    exact Finset.univ_nonempty
  have hsum_law :=
    hindep_sq.hasLaw_sum_gammaMeasure (inv_pos.mpr hσ) hne
      (fun _ _ ↦ zero_lt_one) hcoord_law
  have hshape : (∑ _ ∈ (Finset.univ : Finset (Fin N_d)), (1 : ℝ)) = (N_d : ℝ) := by simp
  rw [hshape] at hsum_law
  have heq :
      (fun ω ↦ rpEnergyStat (fun n ↦ yTilde n ω) i) =
        (fun ω ↦ ∑ n ∈ (Finset.univ : Finset (Fin N_d)), ‖zTilde n ω i‖ ^ 2) := by
    funext ω
    simp [rpEnergyStat_def, hnull]
  rwa [heq]

end Papers.arxiv_2104_01856
