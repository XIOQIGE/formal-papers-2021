module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Placido Mursia, Italo Atzeni, Mari
   Kobayashi, David Gesbert, "D2D-Aided Multi-Antenna Multicasting under Generalized CSIT",
   arXiv:2102.01624 (v1), https://arxiv.org/abs/2102.01624. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# System Model for D2D-Aided Multi-Antenna Multicasting (`arXiv:2102.01624v1`, Section 2)

Foundational system model for two-phase device-to-device (D2D) aided multi-antenna multicasting
with an $M$-antenna base station (BS) and $K$ single-antenna user equipments (UEs), formalized
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.01624».quadForm`, `Papers.«arxiv-2102.01624».hermTrace`,
  `Papers.«arxiv-2102.01624».IsTransmitCov`, `Papers.«arxiv-2102.01624».transmitCovSet`,
  `Papers.«arxiv-2102.01624».isCompact_transmitCovSet`,
  `Papers.«arxiv-2102.01624».convex_transmitCovSet`: Hermitian positive-semidefinite transmit
  covariance matrices $\mathbf{\Gamma} \succeq \mathbf{0}$ with
  $\mathrm{tr}(\mathbf{\Gamma}) \le 1$.
- `Papers.«arxiv-2102.01624».phaseOneRate`, `Papers.«arxiv-2102.01624».decodedSet`,
  `Papers.«arxiv-2102.01624».phaseTwoRate`, `Papers.«arxiv-2102.01624».phaseTwoPowerRate`:
  first-phase multicast rate, decoded relay set $\mathcal{U}(r, \mathbf{\Gamma})$, and second-phase
  D2D rates.
- `Papers.«arxiv-2102.01624».ulaArrayVector`, `Papers.«arxiv-2102.01624».norm_sq_ulaArrayVector`,
  `Papers.«arxiv-2102.01624».ulaArrayVector_inner_dft`, `Papers.«arxiv-2102.01624».directChannel`,
  `Papers.«arxiv-2102.01624».d2dChannel`: uniform linear array (ULA) steering vectors and mmWave
  channels.
- `Papers.«arxiv-2102.01624».avgSuccessProb`, `Papers.«arxiv-2102.01624».halfDuplexRate`,
  `Papers.«arxiv-2102.01624».avgMulticastRate`, `Papers.«arxiv-2102.01624».outageMulticastRate`,
  `Papers.«arxiv-2102.01624».ProblemFeasible`, `Papers.«arxiv-2102.01624».problemOptVal`:
  reliability metrics and joint rate-covariance optimization problem.
- `Papers.«arxiv-2102.01624».stdComplexGaussianMeasure`,
  `Papers.«arxiv-2102.01624».statPhaseOneProb`,
  `Papers.«arxiv-2102.01624».prob_phaseOne_ge_eq_statPhaseOneProb`: canonical $\mathcal{CN}(0, I)$
  small-scale fading law and first-phase decoding probability.
- `Papers.«arxiv-2102.01624».exists_channelModel_witness`: concrete $M = 2, K = 3$ ULA witness.

## Source correspondence

- Section 2.1 (`\label{subsec:two-phase}`, `\eqref{eq:yk1}`–(195)): `phaseOneRate`, `decodedSet`,
  `phaseTwoRate`.
- Section 2.3 (`\label{subsec:CM}`, `\eqref{eq:channel}`–`\eqref{eq:channel_d2d}`):
  `ulaArrayVector`, `norm_sq_ulaArrayVector`, `losPathloss`, `nlosPathloss`, `directChannel`,
  `d2dChannel`.
- Section 2.5 (`\label{subsec:metrics}`, `\eqref{eq:av_P}`–`\eqref{eq:R_out}`): `avgSuccessProb`,
  `halfDuplexRate`, `avgMulticastRate`, `outageMulticastRate`.
- Section 2.6 (`\label{subsec:Prob}`, `\eqref{eq:Problem}`): `ProblemFeasible`, `problemOptVal`.
- Section 4 (`\eqref{eq:pk1}`): `stdComplexGaussianMeasure`, `statPhaseOneProb`,
  `prob_phaseOne_ge_eq_statPhaseOneProb`.

## Source discrepancies

None in this module; see `Papers/arxiv-2102.01624/Errata.lean` for Eq. (11).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2102_01624

/-! ### 1. Transmit Covariance Matrices on `Matrix.HermFrobenius (Fin M)` -/

section Covariance

variable {M : ℕ}

/-- Real quadratic form $\mathbf{v}^{\mathrm{H}} \mathbf{\Gamma} \mathbf{v}$ for a Hermitian
matrix $\mathbf{\Gamma} \in \mathbb{H}^M$ and vector $\mathbf{v} \in \mathbb{C}^M$. -/
noncomputable def quadForm (Γ : Matrix.HermFrobenius (Fin M))
    (v : EuclideanSpace ℂ (Fin M)) : ℝ :=
  inner ℝ Γ (Matrix.HermFrobenius.outerSelf v)

/-- Definitional unfolding of `quadForm`. -/
theorem quadForm_def (Γ : Matrix.HermFrobenius (Fin M)) (v : EuclideanSpace ℂ (Fin M)) :
    quadForm Γ v = inner ℝ Γ (Matrix.HermFrobenius.outerSelf v) := by rfl

@[simp, grind =] theorem quadForm_zero_left (v : EuclideanSpace ℂ (Fin M)) :
    quadForm (0 : Matrix.HermFrobenius (Fin M)) v = 0 := by
  simp [quadForm_def]

@[simp, grind =] theorem quadForm_zero_right (Γ : Matrix.HermFrobenius (Fin M)) :
    quadForm Γ 0 = 0 := by
  simp [quadForm_def]

@[simp, grind =] theorem quadForm_add_left (Γ₁ Γ₂ : Matrix.HermFrobenius (Fin M))
    (v : EuclideanSpace ℂ (Fin M)) :
    quadForm (Γ₁ + Γ₂) v = quadForm Γ₁ v + quadForm Γ₂ v := by
  simp [quadForm_def, inner_add_left]

@[simp, grind =] theorem quadForm_sub_left (Γ₁ Γ₂ : Matrix.HermFrobenius (Fin M))
    (v : EuclideanSpace ℂ (Fin M)) :
    quadForm (Γ₁ - Γ₂) v = quadForm Γ₁ v - quadForm Γ₂ v := by
  simp [quadForm_def, inner_sub_left]

@[simp, grind =] theorem quadForm_smul_left (c : ℝ) (Γ : Matrix.HermFrobenius (Fin M))
    (v : EuclideanSpace ℂ (Fin M)) :
    quadForm (c • Γ) v = c * quadForm Γ v := by
  simp [quadForm_def, inner_smul_left]

/-- Entrywise dot-product formula for `quadForm`. -/
theorem quadForm_eq_re_dotProduct (Γ : Matrix.HermFrobenius (Fin M))
    (v : EuclideanSpace ℂ (Fin M)) :
    quadForm Γ v = (star v.ofLp ⬝ᵥ Γ.toMatrix.mulVec v.ofLp).re := by
  rw [quadForm_def, Matrix.HermFrobenius.inner_outerSelf_eq]

/-- Complex equality `((quadForm Γ v : ℝ) : ℂ) = star v ⬝ᵥ Γ *ᵥ v` for Hermitian `Γ`. -/
theorem ofReal_quadForm_eq_dotProduct (Γ : Matrix.HermFrobenius (Fin M))
    (v : EuclideanSpace ℂ (Fin M)) :
    ((quadForm Γ v : ℝ) : ℂ) = star v.ofLp ⬝ᵥ Γ.toMatrix.mulVec v.ofLp := by
  rw [quadForm_eq_re_dotProduct]
  have him : (star v.ofLp ⬝ᵥ Γ.toMatrix.mulVec v.ofLp).im = 0 := by
    have hcomm := congrArg Complex.im
      (Γ.isHermitian_toMatrix.star_dotProduct_mulVec_comm v.ofLp v.ofLp)
    simp only [RCLike.star_def, Complex.conj_im] at hcomm
    linarith
  exact Complex.ext rfl him.symm

/-- Nonnegativity of `quadForm Γ v` when `Γ` is positive semidefinite. -/
theorem quadForm_nonneg {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : Γ.toMatrix.PosSemidef)
    (v : EuclideanSpace ℂ (Fin M)) : 0 ≤ quadForm Γ v := by
  rw [quadForm_eq_re_dotProduct]
  exact (RCLike.nonneg_iff.mp (hΓ.dotProduct_mulVec_nonneg v.ofLp)).1

/-- Quadratic form with a rank-one outer product `outerSelf u` equals `‖⟪u, v⟫_ℂ‖ ^ 2`. -/
@[simp] theorem quadForm_outerSelf (u v : EuclideanSpace ℂ (Fin M)) :
    quadForm (Matrix.HermFrobenius.outerSelf u) v = ‖inner ℂ u v‖ ^ 2 := by
  rw [quadForm_eq_re_dotProduct]
  have hinner : inner ℂ u v = ∑ i : Fin M, v.ofLp i * starRingEnd ℂ (u.ofLp i) := by
    rw [PiLp.inner_apply]
    simp [RCLike.inner_apply]
  have hdot : star v.ofLp ⬝ᵥ (Matrix.HermFrobenius.outerSelf u).toMatrix.mulVec v.ofLp =
      (∑ i : Fin M, v.ofLp i * starRingEnd ℂ (u.ofLp i)) *
        star (∑ j : Fin M, v.ofLp j * starRingEnd ℂ (u.ofLp j)) := by
    simp only [Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply,
      dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul,
      map_sum, map_mul, Complex.star_def, RingHomCompTriple.comp_apply,
      RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hmul : inner ℂ u v * star (inner ℂ u v) = ((‖inner ℂ u v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hdot, ← hinner, hmul, Complex.ofReal_re]

/-- Continuity of `Γ ↦ quadForm Γ v` on `Matrix.HermFrobenius (Fin M)`. -/
@[fun_prop] theorem continuous_quadForm (v : EuclideanSpace ℂ (Fin M)) :
    Continuous (fun Γ : Matrix.HermFrobenius (Fin M) ↦ quadForm Γ v) := by
  simp only [quadForm_def]
  exact continuous_id'.inner continuous_const

/-- Real trace $\mathrm{tr}(\mathbf{\Gamma})$ of a Hermitian matrix $\mathbf{\Gamma}$. -/
noncomputable def hermTrace (Γ : Matrix.HermFrobenius (Fin M)) : ℝ :=
  (Γ.toMatrix.trace).re

/-- Definitional unfolding of `hermTrace`. -/
theorem hermTrace_def (Γ : Matrix.HermFrobenius (Fin M)) :
    hermTrace Γ = (Γ.toMatrix.trace).re := by rfl

@[simp, grind =] theorem hermTrace_zero :
    hermTrace (0 : Matrix.HermFrobenius (Fin M)) = 0 := by
  simp [hermTrace_def]

@[simp, grind =] theorem hermTrace_add (Γ₁ Γ₂ : Matrix.HermFrobenius (Fin M)) :
    hermTrace (Γ₁ + Γ₂) = hermTrace Γ₁ + hermTrace Γ₂ := by
  simp [hermTrace_def, Matrix.trace_add]

@[simp, grind =] theorem hermTrace_sub (Γ₁ Γ₂ : Matrix.HermFrobenius (Fin M)) :
    hermTrace (Γ₁ - Γ₂) = hermTrace Γ₁ - hermTrace Γ₂ := by
  simp [hermTrace_def, Matrix.trace_sub]

@[simp, grind =] theorem hermTrace_smul (c : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    hermTrace (c • Γ) = c * hermTrace Γ := by
  simp [hermTrace_def, Matrix.trace_smul]

/-- Complex trace equality `((hermTrace Γ : ℝ) : ℂ) = Γ.toMatrix.trace` for Hermitian `Γ`. -/
theorem ofReal_hermTrace_eq_trace (Γ : Matrix.HermFrobenius (Fin M)) :
    ((hermTrace Γ : ℝ) : ℂ) = Γ.toMatrix.trace := by
  rw [hermTrace_def]
  have him : Γ.toMatrix.trace.im = 0 := by
    have htr := congrArg Matrix.trace Γ.conjTranspose_toMatrix
    rw [Matrix.trace_conjTranspose] at htr
    have hc := congrArg Complex.im htr
    simp only [RCLike.star_def, Complex.conj_im] at hc
    linarith
  exact Complex.ext rfl him.symm

/-- Trace of `outerSelf v` equals `‖v‖ ^ 2`. -/
@[simp] theorem hermTrace_outerSelf (v : EuclideanSpace ℂ (Fin M)) :
    hermTrace (Matrix.HermFrobenius.outerSelf v) = ‖v‖ ^ 2 := by
  rw [hermTrace_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.HermFrobenius.toMatrix_outerSelf,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.re_sum, Complex.ofReal_re, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.normSq_eq_norm_sq]

/-- Trace of a positive-semidefinite Hermitian matrix is nonnegative. -/
theorem hermTrace_nonneg {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : Γ.toMatrix.PosSemidef) :
    0 ≤ hermTrace Γ := by
  rw [hermTrace_def]
  exact (RCLike.nonneg_iff.mp hΓ.trace_nonneg).1

private lemma hermTrace_eq_inner_one (Γ : Matrix.HermFrobenius (Fin M)) :
    hermTrace Γ = inner ℝ Γ (Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one) := by
  rw [Matrix.HermFrobenius.inner_eq_re_trace_mul, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
    Matrix.mul_one, hermTrace_def]

/-- Continuity of `hermTrace` on `Matrix.HermFrobenius (Fin M)`. -/
@[fun_prop] theorem continuous_hermTrace :
    Continuous (hermTrace (M := M)) := by
  have hfun : (hermTrace (M := M)) =
      fun Γ ↦ inner ℝ Γ (Matrix.HermFrobenius.ofIsHermitian 1 Matrix.isHermitian_one) :=
    funext hermTrace_eq_inner_one
  rw [hfun]
  exact continuous_id'.inner continuous_const

private lemma two_point_quad_re {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian)
    {i j : Fin M} (hij : i ≠ j) (u v : ℂ) :
    let x : Fin M → ℂ := fun k ↦ if k = i then u else if k = j then v else 0
    (star x ⬝ᵥ A.mulVec x).re =
      (Complex.normSq u) * (A i i).re + 2 * (star u * A i j * v).re +
        (Complex.normSq v) * (A j j).re := by
  intro x
  have hji : A j i = star (A i j) := (hA.apply j i).symm
  have hsum_two (f : Fin M → ℂ) (hf : ∀ k, k ≠ i → k ≠ j → f k = 0) :
      (∑ k : Fin M, f k) = f i + f j := by
    rw [Finset.sum_eq_add i j hij]
    · intro k _ hk; exact hf k hk.1 hk.2
    · intro hi; exact (hi (Finset.mem_univ i)).elim
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hrow (r : Fin M) :
      (∑ c : Fin M, star (x r) * (A r c * x c)) =
        star (x r) * (A r i * x i) + star (x r) * (A r j * x j) :=
    hsum_two _ fun c hci hcj ↦ by simp [x, hci, hcj]
  have hdot : star x ⬝ᵥ A.mulVec x =
      star u * A i i * u + star u * A i j * v + star v * star (A i j) * u +
        star v * A j j * v := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    simp_rw [hrow]
    rw [Finset.sum_add_distrib]
    have hs1 : (∑ r : Fin M, star (x r) * (A r i * x i)) =
        star u * (A i i * u) + star v * (star (A i j) * u) := by
      rw [hsum_two _ fun r hri hrj ↦ by simp [x, hri, hrj]]
      simp [x, hij.symm, hji]
    have hs2 : (∑ r : Fin M, star (x r) * (A r j * x j)) =
        star u * (A i j * v) + star v * (A j j * v) := by
      rw [hsum_two _ fun r hri hrj ↦ by simp [x, hri, hrj]]
      simp [x, hij.symm]
    rw [hs1, hs2]
    ring
  rw [hdot]
  have hcross : (star v * star (A i j) * u).re = (star u * A i j * v).re := by
    have hconj : star (star u * A i j * v) = star v * star (A i j) * u := by
      simp only [star_mul, star_star]
      ring
    rw [← hconj, Complex.star_def, Complex.conj_re]
  simp only [Complex.add_re, hcross]
  have h1 : (star u * A i i * u).re = Complex.normSq u * (A i i).re := by
    have hmul : star u * A i i * u = ((Complex.normSq u : ℝ) : ℂ) * A i i := by
      calc star u * A i i * u = (u * starRingEnd ℂ u) * A i i := by
            simp only [Complex.star_def]; ring
        _ = ((Complex.normSq u : ℝ) : ℂ) * A i i := by rw [Complex.mul_conj]
    rw [hmul, Complex.re_ofReal_mul]
  have h2 : (star v * A j j * v).re = Complex.normSq v * (A j j).re := by
    have hmul : star v * A j j * v = ((Complex.normSq v : ℝ) : ℂ) * A j j := by
      calc star v * A j j * v = (v * starRingEnd ℂ v) * A j j := by
            simp only [Complex.star_def]; ring
        _ = ((Complex.normSq v : ℝ) : ℂ) * A j j := by rw [Complex.mul_conj]
    rw [hmul, Complex.re_ofReal_mul]
  rw [h1, h2]
  ring

private lemma normSq_entry_le_diag_mul_diag {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosSemidef) (i j : Fin M) :
    Complex.normSq (A i j) ≤ (A i i).re * (A j j).re := by
  by_cases hij : i = j
  · subst hij
    have him : (A i i).im = 0 := by
      have h := congrArg Complex.im (hA.isHermitian.apply i i)
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq]
  · have hquad (u v : ℂ) :
        0 ≤ Complex.normSq u * (A i i).re + 2 * (star u * A i j * v).re +
          Complex.normSq v * (A j j).re := by
      rw [← two_point_quad_re hA.isHermitian hij u v]
      exact (RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg _)).1
    have hj_nonneg : 0 ≤ (A j j).re := (RCLike.nonneg_iff.mp hA.diag_nonneg).1
    rcases eq_or_lt_of_le hj_nonneg with hj0 | hjpos
    · rw [← hj0, mul_zero]
      by_contra! hlt
      have hpos : 0 < Complex.normSq (A i j) := hlt
      let t : ℝ := ((A i i).re + Complex.normSq (A i j)) / (2 * Complex.normSq (A i j))
      have ht := hquad 1 (-(t : ℂ) * star (A i j))
      have hns1 : Complex.normSq (1 : ℂ) = 1 := by simp
      have hcross : (star (1 : ℂ) * A i j * (-(t : ℂ) * star (A i j))).re =
          -t * Complex.normSq (A i j) := by
        have hmul : star (1 : ℂ) * A i j * (-(t : ℂ) * star (A i j)) =
            ((-t * Complex.normSq (A i j) : ℝ) : ℂ) := by
          simp only [star_one, one_mul, Complex.star_def]
          calc A i j * (-(t : ℂ) * starRingEnd ℂ (A i j))
              = -(t : ℂ) * (A i j * starRingEnd ℂ (A i j)) := by ring
            _ = -(t : ℂ) * ((Complex.normSq (A i j) : ℝ) : ℂ) := by rw [Complex.mul_conj]
            _ = ((-t * Complex.normSq (A i j) : ℝ) : ℂ) := by push_cast; ring
        rw [hmul, Complex.ofReal_re]
      rw [hns1, one_mul, hcross, ← hj0, mul_zero, add_zero] at ht
      have h2t : 2 * (-t * Complex.normSq (A i j)) = -((A i i).re + Complex.normSq (A i j)) := by
        dsimp [t]
        field_simp [hpos.ne']
      linarith
    · have hspec := hquad ((A j j).re : ℂ) (-(star (A i j)))
      have hns_re : Complex.normSq ((A j j).re : ℂ) = (A j j).re ^ 2 := by
        simp [Complex.normSq_apply, sq]
      have hns_neg : Complex.normSq (-(star (A i j))) = Complex.normSq (A i j) := by
        simp
      have hcross : (star ((A j j).re : ℂ) * A i j * (-(star (A i j)))).re =
          -(A j j).re * Complex.normSq (A i j) := by
        have hmul : star ((A j j).re : ℂ) * A i j * (-(star (A i j))) =
            ((-(A j j).re * Complex.normSq (A i j) : ℝ) : ℂ) := by
          simp only [Complex.star_def, Complex.conj_ofReal]
          calc ((A j j).re : ℂ) * A i j * -starRingEnd ℂ (A i j)
              = -((A j j).re : ℂ) * (A i j * starRingEnd ℂ (A i j)) := by ring
            _ = -((A j j).re : ℂ) * ((Complex.normSq (A i j) : ℝ) : ℂ) := by
                rw [Complex.mul_conj]
            _ = ((-(A j j).re * Complex.normSq (A i j) : ℝ) : ℂ) := by push_cast; ring
        rw [hmul, Complex.ofReal_re]
      rw [hns_re, hns_neg, hcross] at hspec
      have hfact : (A j j).re ^ 2 * (A i i).re + 2 * (-(A j j).re * Complex.normSq (A i j)) +
          Complex.normSq (A i j) * (A j j).re =
          (A j j).re * ((A i i).re * (A j j).re - Complex.normSq (A i j)) := by
        ring
      rw [hfact] at hspec
      nlinarith

/-- For any positive-semidefinite Hermitian matrix `Γ`, `‖Γ‖ ^ 2 ≤ hermTrace Γ ^ 2`. -/
theorem norm_sq_le_hermTrace_sq {Γ : Matrix.HermFrobenius (Fin M)}
    (hΓ : Γ.toMatrix.PosSemidef) : ‖Γ‖ ^ 2 ≤ hermTrace Γ ^ 2 := by
  rw [Matrix.HermFrobenius.norm_sq_eq_sum_normSq, hermTrace_def, Matrix.trace]
  simp only [Matrix.diag_apply, Complex.re_sum, sq, Finset.sum_mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    normSq_entry_le_diag_mul_diag hΓ i j

/-- Predicate characterizing feasible BS transmit covariance matrices
$\mathbf{\Gamma} \succeq \mathbf{0}$ with $\mathrm{tr}(\mathbf{\Gamma}) \le 1$. -/
def IsTransmitCov (Γ : Matrix.HermFrobenius (Fin M)) : Prop :=
  Γ.toMatrix.PosSemidef ∧ hermTrace Γ ≤ 1

/-- Definitional unfolding of `IsTransmitCov`. -/
theorem isTransmitCov_def (Γ : Matrix.HermFrobenius (Fin M)) :
    IsTransmitCov Γ = (Γ.toMatrix.PosSemidef ∧ hermTrace Γ ≤ 1) := by rfl

@[simp, grind =] theorem isTransmitCov_iff (Γ : Matrix.HermFrobenius (Fin M)) :
    IsTransmitCov Γ ↔ Γ.toMatrix.PosSemidef ∧ hermTrace Γ ≤ 1 := by rfl

/-- Feasible transmit covariance set
$\{\mathbf{\Gamma} \succeq \mathbf{0} : \mathrm{tr}(\mathbf{\Gamma}) \le 1\}$. -/
def transmitCovSet (M : ℕ) : Set (Matrix.HermFrobenius (Fin M)) :=
  {Γ | IsTransmitCov Γ}

/-- Definitional unfolding of `transmitCovSet`. -/
theorem transmitCovSet_def (M : ℕ) :
    transmitCovSet M = {Γ : Matrix.HermFrobenius (Fin M) | IsTransmitCov Γ} := by rfl

@[simp, grind =] theorem mem_transmitCovSet_iff (Γ : Matrix.HermFrobenius (Fin M)) :
    Γ ∈ transmitCovSet M ↔ IsTransmitCov Γ := by rfl

/-- The zero covariance matrix is feasible. -/
theorem isTransmitCov_zero : IsTransmitCov (0 : Matrix.HermFrobenius (Fin M)) := by
  refine ⟨Matrix.PosSemidef.zero, ?_⟩
  simp

/-- A rank-one outer product `outerSelf v` with `‖v‖ ^ 2 ≤ 1` is a valid transmit covariance. -/
theorem isTransmitCov_outerSelf {v : EuclideanSpace ℂ (Fin M)} (hv : ‖v‖ ^ 2 ≤ 1) :
    IsTransmitCov (Matrix.HermFrobenius.outerSelf v) :=
  ⟨Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf v, by simpa using hv⟩

/-- Convexity of the feasible transmit covariance set. -/
theorem convex_transmitCovSet (M : ℕ) : Convex ℝ (transmitCovSet M) := by
  intro Γ₁ h₁ Γ₂ h₂ a b ha hb hab
  rcases h₁ with ⟨hpsd₁, htr₁⟩
  rcases h₂ with ⟨hpsd₂, htr₂⟩
  refine ⟨?_, ?_⟩
  · change ((a • Γ₁ + b • Γ₂).toMatrix).PosSemidef
    rw [map_add, map_smul, map_smul]
    exact (hpsd₁.smul ha).add (hpsd₂.smul hb)
  · rw [hermTrace_add, hermTrace_smul, hermTrace_smul]
    nlinarith

/-- Closedness of the feasible transmit covariance set. -/
theorem isClosed_transmitCovSet (M : ℕ) : IsClosed (transmitCovSet M) := by
  have h1 : IsClosed {Γ : Matrix.HermFrobenius (Fin M) | Γ.toMatrix.PosSemidef} :=
    isClosed_setOfPred_posSemidef.preimage Matrix.HermFrobenius.continuous_toMatrix
  have h2 : IsClosed {Γ : Matrix.HermFrobenius (Fin M) | hermTrace Γ ≤ 1} :=
    isClosed_le continuous_hermTrace continuous_const
  exact h1.inter h2

/-- Boundedness of the feasible transmit covariance set in Frobenius norm (`‖Γ‖ ≤ 1`). -/
theorem norm_le_one_of_isTransmitCov {Γ : Matrix.HermFrobenius (Fin M)}
    (hΓ : IsTransmitCov Γ) : ‖Γ‖ ≤ 1 := by
  have htr0 : 0 ≤ hermTrace Γ := hermTrace_nonneg hΓ.1
  have hsq : ‖Γ‖ ^ 2 ≤ 1 ^ 2 :=
    (norm_sq_le_hermTrace_sq hΓ.1).trans (by nlinarith [hΓ.2])
  nlinarith [norm_nonneg Γ]

/-- Compactness of the feasible transmit covariance set `transmitCovSet M`. -/
theorem isCompact_transmitCovSet (M : ℕ) : IsCompact (transmitCovSet M) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_transmitCovSet M) ?_
  rw [Metric.isBounded_iff]
  refine ⟨2, fun Γ₁ h₁ Γ₂ h₂ ↦ ?_⟩
  calc dist Γ₁ Γ₂ ≤ ‖Γ₁‖ + ‖Γ₂‖ := dist_le_norm_add_norm Γ₁ Γ₂
    _ ≤ 1 + 1 := add_le_add (norm_le_one_of_isTransmitCov h₁) (norm_le_one_of_isTransmitCov h₂)
    _ = 2 := by norm_num

end Covariance

/-! ### 2. Two-Phase Multicast Rates and Decoded User Sets (`\eqref{eq:yk1}`–(195)) -/

section TwoPhaseRates

/-- First-phase achievable multicast rate $\log_2(1 + \xi_0 \mathbf{h}^{\mathrm{H}} \mathbf{\Gamma}
\mathbf{h})$ at a UE with direct channel `h`. -/
noncomputable def phaseOneRate {M : ℕ} (ξ₀ : ℝ) (h : EuclideanSpace ℂ (Fin M))
    (Γ : Matrix.HermFrobenius (Fin M)) : ℝ :=
  Real.logb 2 (1 + ξ₀ * quadForm Γ h)

/-- Definitional unfolding of `phaseOneRate`. -/
theorem phaseOneRate_def {M : ℕ} (ξ₀ : ℝ) (h : EuclideanSpace ℂ (Fin M))
    (Γ : Matrix.HermFrobenius (Fin M)) :
    phaseOneRate ξ₀ h Γ = Real.logb 2 (1 + ξ₀ * quadForm Γ h) := by rfl

/-- Nonnegativity of `phaseOneRate` when `0 ≤ ξ₀` and `Γ` is positive semidefinite. -/
theorem phaseOneRate_nonneg {M : ℕ} {ξ₀ : ℝ} (hξ : 0 ≤ ξ₀) (h : EuclideanSpace ℂ (Fin M))
    {Γ : Matrix.HermFrobenius (Fin M)} (hΓ : Γ.toMatrix.PosSemidef) :
    0 ≤ phaseOneRate ξ₀ h Γ := by
  rw [phaseOneRate_def]
  exact Real.logb_nonneg (by norm_num)
    (le_add_of_nonneg_right (mul_nonneg hξ (quadForm_nonneg hΓ h)))

/-- Continuity of `Γ ↦ phaseOneRate ξ₀ h Γ` on the PSD cone when `0 ≤ ξ₀`. -/
theorem continuousOn_phaseOneRate {M : ℕ} {ξ₀ : ℝ} (hξ : 0 ≤ ξ₀)
    (h : EuclideanSpace ℂ (Fin M)) :
    ContinuousOn (fun Γ : Matrix.HermFrobenius (Fin M) ↦ phaseOneRate ξ₀ h Γ)
      {Γ | Γ.toMatrix.PosSemidef} := by
  intro Γ hΓ
  refine (Real.continuousAt_logb ?_).comp ?_ |>.continuousWithinAt
  · have hpos : 0 < 1 + ξ₀ * quadForm Γ h :=
      lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hξ (quadForm_nonneg hΓ h)))
    exact hpos.ne'
  · exact (continuous_const.add (continuous_const.mul (continuous_quadForm h))).continuousAt

/-- Subset of UEs $\mathcal{U}(r, \mathbf{\Gamma})$ whose first-phase rate is at least `r`. -/
noncomputable def decodedSet {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) : Finset (Fin K) :=
  Finset.univ.filter fun k ↦ r ≤ phaseOneRate ξ₀ (h k) Γ

/-- Definitional unfolding of `decodedSet`. -/
theorem decodedSet_def {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    decodedSet ξ₀ h r Γ = Finset.univ.filter fun k ↦ r ≤ phaseOneRate ξ₀ (h k) Γ := by rfl

@[simp, grind =] theorem mem_decodedSet_iff {M K : ℕ} (ξ₀ : ℝ)
    (h : Fin K → EuclideanSpace ℂ (Fin M)) (r : ℝ) (Γ : Matrix.HermFrobenius (Fin M))
    (k : Fin K) :
    k ∈ decodedSet ξ₀ h r Γ ↔ r ≤ phaseOneRate ξ₀ (h k) Γ := by
  simp [decodedSet_def]

/-- `decodedSet` is antitone in the target multicast rate `r`. -/
theorem decodedSet_anti_rate {M K : ℕ} (ξ₀ : ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (Γ : Matrix.HermFrobenius (Fin M)) :
    decodedSet ξ₀ h r₂ Γ ⊆ decodedSet ξ₀ h r₁ Γ := by
  intro k hk
  rw [mem_decodedSet_iff] at hk ⊢
  exact hr.trans hk

/-- Second-phase coherent-combining achievable rate
$\log_2\big(1 + \big|\sum_{j \in \mathcal{U} \setminus \{k\}} \sqrt{\xi_j} h_{jk}\big|^2\big)$
at UE `k` for relay set `U`. -/
noncomputable def phaseTwoRate {K : ℕ} (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (U : Finset (Fin K)) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + ‖∑ j ∈ U.erase k, (Real.sqrt (ξ j) : ℂ) * hd2d j k‖ ^ 2)

/-- Definitional unfolding of `phaseTwoRate`. -/
theorem phaseTwoRate_def {K : ℕ} (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (U : Finset (Fin K)) (k : Fin K) :
    phaseTwoRate ξ hd2d U k =
      Real.logb 2 (1 + ‖∑ j ∈ U.erase k, (Real.sqrt (ξ j) : ℂ) * hd2d j k‖ ^ 2) := by rfl

/-- When `k ∉ U`, `U.erase k = U`, recovering the unpunctured relay sum
$\sum_{j \in \mathcal{U}} \sqrt{\xi_j} h_{jk}$. -/
theorem phaseTwoRate_of_not_mem {K : ℕ} (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    {U : Finset (Fin K)} {k : Fin K} (hk : k ∉ U) :
    phaseTwoRate ξ hd2d U k =
      Real.logb 2 (1 + ‖∑ j ∈ U, (Real.sqrt (ξ j) : ℂ) * hd2d j k‖ ^ 2) := by
  rw [phaseTwoRate_def, Finset.erase_eq_of_notMem hk]

/-- Nonnegativity of `phaseTwoRate`. -/
theorem phaseTwoRate_nonneg {K : ℕ} (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (U : Finset (Fin K)) (k : Fin K) :
    0 ≤ phaseTwoRate ξ hd2d U k := by
  rw [phaseTwoRate_def]
  exact Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (sq_nonneg _))

/-- Second-phase non-coherent power-combining rate
$\log_2\big(1 + \sum_{j \in \mathcal{U} \setminus \{k\}} \xi_j |h_{jk}|^2\big)$. -/
noncomputable def phaseTwoPowerRate {K : ℕ} (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (U : Finset (Fin K)) (k : Fin K) : ℝ :=
  Real.logb 2 (1 + ∑ j ∈ U.erase k, ξ j * ‖hd2d j k‖ ^ 2)

/-- Definitional unfolding of `phaseTwoPowerRate`. -/
theorem phaseTwoPowerRate_def {K : ℕ} (ξ : Fin K → ℝ) (hd2d : Fin K → Fin K → ℂ)
    (U : Finset (Fin K)) (k : Fin K) :
    phaseTwoPowerRate ξ hd2d U k =
      Real.logb 2 (1 + ∑ j ∈ U.erase k, ξ j * ‖hd2d j k‖ ^ 2) := by rfl

/-- Monotonicity of non-coherent `phaseTwoPowerRate` with respect to the relay set `U`. -/
theorem phaseTwoPowerRate_mono {K : ℕ} {ξ : Fin K → ℝ} (hξ : ∀ j, 0 ≤ ξ j)
    (hd2d : Fin K → Fin K → ℂ) {U₁ U₂ : Finset (Fin K)} (hU : U₁ ⊆ U₂) (k : Fin K) :
    phaseTwoPowerRate ξ hd2d U₁ k ≤ phaseTwoPowerRate ξ hd2d U₂ k := by
  rw [phaseTwoPowerRate_def, phaseTwoPowerRate_def]
  have hsum : ∑ j ∈ U₁.erase k, ξ j * ‖hd2d j k‖ ^ 2 ≤
      ∑ j ∈ U₂.erase k, ξ j * ‖hd2d j k‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase k hU)
      fun j _ _ ↦ mul_nonneg (hξ j) (sq_nonneg _)
  have hx1 : 0 < 1 + ∑ j ∈ U₁.erase k, ξ j * ‖hd2d j k‖ ^ 2 :=
    lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hξ j) (sq_nonneg _)))
  have hx2 : 0 < 1 + ∑ j ∈ U₂.erase k, ξ j * ‖hd2d j k‖ ^ 2 :=
    lt_of_lt_of_le hx1 (add_le_add_right hsum 1)
  exact (Real.logb_le_logb (by norm_num) hx1 hx2).mpr (add_le_add_right hsum 1)

end TwoPhaseRates

/-! ### 3. mmWave One-Ring and ULA Channel Model (`\eqref{eq:channel}`–`\eqref{eq:channel_d2d}`) -/

section ChannelModel

/-- Uniform linear array (ULA) steering vector with half-wavelength spacing $\delta = 1/2$:
$\mathbf{a}(\theta) = [1, e^{-i \pi \cos\theta}, \dots, e^{-i \pi (M-1) \cos\theta}]^{\mathrm{T}}
\in \mathbb{C}^M$. -/
noncomputable def ulaArrayVector (M : ℕ) (θ : ℝ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun m : Fin M ↦ Complex.exp (-Complex.I * Real.pi * (m : ℝ) * Real.cos θ)

/-- Definitional unfolding of `ulaArrayVector`. -/
theorem ulaArrayVector_def (M : ℕ) (θ : ℝ) :
    ulaArrayVector M θ =
      WithLp.toLp 2 fun m : Fin M ↦ Complex.exp (-Complex.I * Real.pi * (m : ℝ) * Real.cos θ) := by
  rfl

@[simp, grind =] theorem ulaArrayVector_apply (M : ℕ) (θ : ℝ) (m : Fin M) :
    (ulaArrayVector M θ).ofLp m =
      Complex.exp (-Complex.I * Real.pi * (m : ℝ) * Real.cos θ) := by rfl

/-- Squared Euclidean norm $\|\mathbf{a}(\theta)\|^2 = M$ of the ULA steering vector. -/
@[simp] theorem norm_sq_ulaArrayVector (M : ℕ) (θ : ℝ) :
    ‖ulaArrayVector M θ‖ ^ 2 = M := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm (m : Fin M) :
      ‖(ulaArrayVector M θ).ofLp m‖ ^ 2 = 1 := by
    rw [ulaArrayVector_apply]
    have harg : -Complex.I * Real.pi * (m : ℝ) * Real.cos θ =
        ((-(Real.pi * (m : ℝ) * Real.cos θ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
  simp

/-- Inner product of two shifted-DFT virtual-angle steering vectors
$\cos\theta_k = \frac{2k}{M} - 1$ vanishes for `k ≠ j`. -/
theorem ulaArrayVector_inner_dft {M : ℕ} {θ : Fin M → ℝ}
    (hcos : ∀ k : Fin M, Real.cos (θ k) = 2 * (k : ℝ) / M - 1)
    {k j : Fin M} (hkj : k ≠ j) :
    inner ℂ (ulaArrayVector M (θ k)) (ulaArrayVector M (θ j)) = 0 := by
  have hM : M ≠ 0 := fun h0 ↦ by subst h0; exact Fin.elim0 k
  have hMpos : (0 : ℂ) ≠ M := (Nat.cast_ne_zero.mpr hM).symm
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, ulaArrayVector_apply, ← Complex.exp_conj]
  have hterm (m : Fin M) :
      Complex.exp (-Complex.I * Real.pi * (m : ℝ) * Real.cos (θ j)) *
        Complex.exp (starRingEnd ℂ (-Complex.I * Real.pi * (m : ℝ) * Real.cos (θ k))) =
        (Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (j : ℂ)) / M)) ^ (m : ℕ) := by
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    simp only [hcos j, hcos k, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    field_simp [hMpos]
    ring
  simp_rw [hterm]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) - (j : ℂ)) / M)
  have hζM : ζ ^ M = 1 := by
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    have hexp : (M : ℂ) * (2 * Real.pi * Complex.I * ((k : ℂ) - (j : ℂ)) / M) =
        (((k : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      field_simp [hMpos]
    rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
  have hζne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨n, hn⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hratio : ((k : ℂ) - (j : ℂ)) / M = n := by
      apply mul_right_cancel₀ hpi
      calc (((k : ℂ) - (j : ℂ)) / M) * (2 * Real.pi * Complex.I)
          = 2 * Real.pi * Complex.I * ((k : ℂ) - (j : ℂ)) / M := by ring
        _ = n * (2 * Real.pi * Complex.I) := hn
    have hkjeq : (((k : ℤ) - (j : ℤ) : ℤ) : ℂ) = ((n * (M : ℤ) : ℤ) : ℂ) := by
      push_cast
      field_simp [hMpos] at hratio
      linear_combination hratio
    have hkjZ : (k : ℤ) - (j : ℤ) = n * (M : ℤ) := Int.cast_injective hkjeq
    have hlt : |(k : ℤ) - (j : ℤ)| < M := by
      rw [abs_sub_lt_iff]
      constructor <;> omega
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [zero_mul, sub_eq_zero, Int.ofNat_inj] at hkjZ
      exact hkj (Fin.ext hkjZ)
    · have habs : (M : ℤ) ≤ |n * (M : ℤ)| := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg M)]
        exact le_mul_of_one_le_left (Int.natCast_nonneg M) (Int.one_le_abs hn0)
      rw [← hkjZ] at habs
      omega
  rw [Fin.sum_univ_eq_sum_range (fun m ↦ ζ ^ m) M, geom_sum_eq hζne M, hζM, sub_self, zero_div]

/-- Line-of-sight (LoS) pathloss gain $\gamma = d^{-\alpha}$ for distance `d > 0`
(guarded to `0` when `d ≤ 0`). -/
noncomputable def losPathloss (α d : ℝ) : ℝ :=
  if d ≤ 0 then 0 else d ^ (-α)

/-- Definitional unfolding of `losPathloss`. -/
theorem losPathloss_def (α d : ℝ) :
    losPathloss α d = if d ≤ 0 then 0 else d ^ (-α) := by rfl

/-- Non-line-of-sight (NLoS) pathloss gain $\gamma = d^{-\beta}$ for distance `d > 0`
(guarded to `0` when `d ≤ 0`). -/
noncomputable def nlosPathloss (β d : ℝ) : ℝ :=
  if d ≤ 0 then 0 else d ^ (-β)

/-- Definitional unfolding of `nlosPathloss`. -/
theorem nlosPathloss_def (β d : ℝ) :
    nlosPathloss β d = if d ≤ 0 then 0 else d ^ (-β) := by rfl

/-- Direct BS-to-UE channel $\mathbf{h}_k = \eta_k \sqrt{\gamma_k} \mathbf{a}(\theta_k)$. -/
noncomputable def directChannel {M : ℕ} (η : ℂ) (γ θ : ℝ) : EuclideanSpace ℂ (Fin M) :=
  (η * (Real.sqrt γ : ℂ)) • ulaArrayVector M θ

/-- Definitional unfolding of `directChannel`. -/
theorem directChannel_def {M : ℕ} (η : ℂ) (γ θ : ℝ) :
    directChannel (M := M) η γ θ = (η * (Real.sqrt γ : ℂ)) • ulaArrayVector M θ := by rfl

/-- D2D channel $h_{jk} = \eta_{jk} \sqrt{\gamma_{jk}}$. -/
noncomputable def d2dChannel (η : ℂ) (γ : ℝ) : ℂ :=
  η * (Real.sqrt γ : ℂ)

/-- Definitional unfolding of `d2dChannel`. -/
theorem d2dChannel_def (η : ℂ) (γ : ℝ) :
    d2dChannel η γ = η * (Real.sqrt γ : ℂ) := by rfl

/-- Quadratic form of the direct channel `directChannel η γ θ` scales
`quadForm Γ (ulaArrayVector M θ)` by `γ * ‖η‖ ^ 2` for nonnegative `γ`. -/
theorem quadForm_directChannel {M : ℕ} (Γ : Matrix.HermFrobenius (Fin M)) (η : ℂ)
    {γ : ℝ} (hγ : 0 ≤ γ) (θ : ℝ) :
    quadForm Γ (directChannel η γ θ) = γ * ‖η‖ ^ 2 * quadForm Γ (ulaArrayVector M θ) := by
  rw [quadForm_eq_re_dotProduct, quadForm_eq_re_dotProduct, directChannel_def]
  have hmul : star ((η * (Real.sqrt γ : ℂ)) • ulaArrayVector M θ).ofLp ⬝ᵥ
      Γ.toMatrix.mulVec ((η * (Real.sqrt γ : ℂ)) • ulaArrayVector M θ).ofLp =
      ((‖η‖ ^ 2 * γ : ℝ) : ℂ) *
        (star (ulaArrayVector M θ).ofLp ⬝ᵥ Γ.toMatrix.mulVec (ulaArrayVector M θ).ofLp) := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Complex.star_def,
      map_mul, Complex.conj_ofReal, Matrix.mulVec_smul, dotProduct]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconj : starRingEnd ℂ η * η = ((‖η‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsqrt : ((Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ)) = (γ : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ]
    calc (starRingEnd ℂ η * (Real.sqrt γ : ℂ)) *
          starRingEnd ℂ ((ulaArrayVector M θ).ofLp i) *
          ((η * (Real.sqrt γ : ℂ)) * (Γ.toMatrix.mulVec (ulaArrayVector M θ).ofLp i))
        = (starRingEnd ℂ η * η) * ((Real.sqrt γ : ℂ) * (Real.sqrt γ : ℂ)) *
            (starRingEnd ℂ ((ulaArrayVector M θ).ofLp i) *
              (Γ.toMatrix.mulVec (ulaArrayVector M θ).ofLp i)) := by ring
      _ = ((‖η‖ ^ 2 * γ : ℝ) : ℂ) *
            (starRingEnd ℂ ((ulaArrayVector M θ).ofLp i) *
              (Γ.toMatrix.mulVec (ulaArrayVector M θ).ofLp i)) := by
            rw [hconj, hsqrt, Complex.ofReal_mul]
  rw [hmul, Complex.re_ofReal_mul]
  ring

end ChannelModel

/-! ### 4. Performance Metrics and Problem Formulation (`\eqref{eq:av_P}`–`\eqref{eq:Problem}`) -/

section MetricsAndProblem

/-- Average two-phase success probability
$\mathrm{P}_{\mathrm{A}}(r, \mathbf{\Gamma}) = \frac{1}{K} \sum_{k \in \mathcal{K}}
\big[\mathrm{P}_{k,1} + (1 - \mathrm{P}_{k,1})\mathrm{P}_{k,2}\big]$. -/
noncomputable def avgSuccessProb (K : ℕ) (p1 p2 : Fin K → ℝ) : ℝ :=
  if K = 0 then 0 else (1 / (K : ℝ)) * ∑ k : Fin K, (p1 k + (1 - p1 k) * p2 k)

/-- Definitional unfolding of `avgSuccessProb`. -/
theorem avgSuccessProb_def (K : ℕ) (p1 p2 : Fin K → ℝ) :
    avgSuccessProb K p1 p2 =
      if K = 0 then 0 else (1 / (K : ℝ)) * ∑ k : Fin K, (p1 k + (1 - p1 k) * p2 k) := by rfl

/-- When `0 ≤ p1 k ≤ 1` and `0 ≤ p2 k ≤ 1`, `avgSuccessProb K p1 p2` lies in `[0, 1]`. -/
theorem avgSuccessProb_mem_Icc (K : ℕ) {p1 p2 : Fin K → ℝ}
    (hp1 : ∀ k, p1 k ∈ Icc 0 1) (hp2 : ∀ k, p2 k ∈ Icc 0 1) :
    avgSuccessProb K p1 p2 ∈ Icc 0 1 := by
  by_cases hK : K = 0
  · subst hK; simp [avgSuccessProb_def]
  · rw [avgSuccessProb_def, ite_eq_right hK]
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    have hterm_nonneg : ∀ k : Fin K, 0 ≤ p1 k + (1 - p1 k) * p2 k := fun k ↦
      add_nonneg (hp1 k).1 (mul_nonneg (sub_nonneg.mpr (hp1 k).2) (hp2 k).1)
    have hterm_le_one : ∀ k : Fin K, p1 k + (1 - p1 k) * p2 k ≤ 1 := fun k ↦ by
      nlinarith [(hp1 k).1, (hp1 k).2, (hp2 k).1, (hp2 k).2]
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hterm_nonneg k), ?_⟩
    have hsum_le : ∑ k : Fin K, (p1 k + (1 - p1 k) * p2 k) ≤ K := by
      calc ∑ k : Fin K, (p1 k + (1 - p1 k) * p2 k)
          ≤ ∑ _k : Fin K, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm_le_one k
        _ = K := by simp
    rw [one_div, inv_mul_le_iff₀ hKpos, mul_one]
    exact hsum_le

/-- Half-duplex two-phase rate factor $\frac{1}{2} r$. -/
noncomputable def halfDuplexRate (r : ℝ) : ℝ := (1 / 2 : ℝ) * r

/-- Definitional unfolding of `halfDuplexRate`. -/
theorem halfDuplexRate_def (r : ℝ) : halfDuplexRate r = (1 / 2 : ℝ) * r := by rfl

/-- Average multicast rate $\mathrm{R}_{\mathrm{A}}(\mathbf{\Gamma}) = \sup\big\{\frac{1}{2} r :
r \ge 0,\ \mathrm{P}_{\mathrm{A}}(r, \mathbf{\Gamma}) \ge 1 - \epsilon\big\}$ at fixed transmit
covariance `Γ` and target outage `ε`. -/
noncomputable def avgMulticastRate {M : ℕ}
    (P_A : ℝ → Matrix.HermFrobenius (Fin M) → ℝ) (ε : ℝ)
    (Γ : Matrix.HermFrobenius (Fin M)) : ℝ :=
  sSup {v : ℝ | ∃ r ≥ 0, 1 - ε ≤ P_A r Γ ∧ v = halfDuplexRate r}

/-- Definitional unfolding of `avgMulticastRate`. -/
theorem avgMulticastRate_def {M : ℕ}
    (P_A : ℝ → Matrix.HermFrobenius (Fin M) → ℝ) (ε : ℝ)
    (Γ : Matrix.HermFrobenius (Fin M)) :
    avgMulticastRate P_A ε Γ =
      sSup {v : ℝ | ∃ r ≥ 0, 1 - ε ≤ P_A r Γ ∧ v = halfDuplexRate r} := by rfl

/-- Outage multicast rate $\mathrm{R}_{\mathrm{O}}(\mathbf{\Gamma}) = \sup\big\{\frac{1}{2} r :
r \ge 0,\ \mathrm{P}_{\mathrm{J}}(r, \mathbf{\Gamma}) \ge 1 - \epsilon\big\}$ at fixed transmit
covariance `Γ` and target outage `ε`. -/
noncomputable def outageMulticastRate {M : ℕ}
    (P_J : ℝ → Matrix.HermFrobenius (Fin M) → ℝ) (ε : ℝ)
    (Γ : Matrix.HermFrobenius (Fin M)) : ℝ :=
  sSup {v : ℝ | ∃ r ≥ 0, 1 - ε ≤ P_J r Γ ∧ v = halfDuplexRate r}

/-- Definitional unfolding of `outageMulticastRate`. -/
theorem outageMulticastRate_def {M : ℕ}
    (P_J : ℝ → Matrix.HermFrobenius (Fin M) → ℝ) (ε : ℝ)
    (Γ : Matrix.HermFrobenius (Fin M)) :
    outageMulticastRate P_J ε Γ =
      sSup {v : ℝ | ∃ r ≥ 0, 1 - ε ≤ P_J r Γ ∧ v = halfDuplexRate r} := by rfl

/-- Feasibility predicate for joint rate-covariance optimization:
`0 < r`, `IsTransmitCov Γ`, and `1 - ε ≤ P_T r Γ`. -/
def ProblemFeasible {M : ℕ} (P_T : ℝ → Matrix.HermFrobenius (Fin M) → ℝ)
    (ε r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) : Prop :=
  0 < r ∧ IsTransmitCov Γ ∧ 1 - ε ≤ P_T r Γ

/-- Definitional unfolding of `ProblemFeasible`. -/
theorem problemFeasible_def {M : ℕ} (P_T : ℝ → Matrix.HermFrobenius (Fin M) → ℝ)
    (ε r : ℝ) (Γ : Matrix.HermFrobenius (Fin M)) :
    ProblemFeasible P_T ε r Γ = (0 < r ∧ IsTransmitCov Γ ∧ 1 - ε ≤ P_T r Γ) := by rfl

/-- Optimal objective value $\sup \{ \frac{1}{2} r \mid r > 0,\ \mathbf{\Gamma} \succeq \mathbf{0},
\ \mathrm{tr}(\mathbf{\Gamma}) \le 1,\ \mathrm{P}_{\mathrm{T}}(r, \mathbf{\Gamma}) \ge 1 -
\epsilon \}$ of the joint rate-covariance multicast optimization problem. -/
noncomputable def problemOptVal {M : ℕ} (P_T : ℝ → Matrix.HermFrobenius (Fin M) → ℝ)
    (ε : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ r Γ, ProblemFeasible P_T ε r Γ ∧ v = halfDuplexRate r}

/-- Definitional unfolding of `problemOptVal`. -/
theorem problemOptVal_def {M : ℕ} (P_T : ℝ → Matrix.HermFrobenius (Fin M) → ℝ)
    (ε : ℝ) :
    problemOptVal P_T ε =
      sSup {v : ℝ | ∃ r Γ, ProblemFeasible P_T ε r Γ ∧ v = halfDuplexRate r} := by rfl

end MetricsAndProblem

/-! ### 5. Canonical Proper Complex Gaussian Fading Law and `\eqref{eq:pk1}` -/

section StochasticFading

/-- Canonical standard circularly symmetric complex Gaussian product measure
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_\iota)$ on `ι → ℂ`, defined via
`TauCeti.Probability.properComplexGaussianMeasure 0 1`. -/
noncomputable def stdComplexGaussianMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Measure (ι → ℂ) :=
  properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ)

/-- Definitional unfolding of `stdComplexGaussianMeasure`. -/
theorem stdComplexGaussianMeasure_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    stdComplexGaussianMeasure ι = properComplexGaussianMeasure 0 (1 : Matrix ι ι ℂ) := by rfl

/-- `stdComplexGaussianMeasure ι` is a probability measure. -/
instance isProbabilityMeasure_stdComplexGaussianMeasure (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsProbabilityMeasure (stdComplexGaussianMeasure ι) := by
  rw [stdComplexGaussianMeasure]
  infer_instance

/-- Under `stdComplexGaussianMeasure ι`, the squared modulus `‖z i‖ ^ 2` of each coordinate
follows the rate-1 exponential law `expMeasure 1`. -/
theorem map_norm_sq_eval_stdComplexGaussianMeasure (ι : Type*) [Fintype ι] [DecidableEq ι]
    (i : ι) :
    (stdComplexGaussianMeasure ι).map (fun z : ι → ℂ ↦ ‖z i‖ ^ 2) = expMeasure 1 := by
  have h := map_norm_sq_sub_eval_properComplexGaussianMeasure (ι := ι) 0
    (Matrix.PosSemidef.one : (1 : Matrix ι ι ℂ).PosSemidef) i
  simpa [stdComplexGaussianMeasure] using h

/-- Guarded first-phase decoding probability
$\mathrm{P}_{k,1}(r, \mathbf{\Gamma}) = \exp\big(-\frac{2^r - 1}{\xi_0 \gamma_k
\mathbf{a}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{a}_k}\big)$
for $r > 0$ and $\xi_0 \gamma_k \mathbf{a}_k^{\mathrm{H}} \mathbf{\Gamma} \mathbf{a}_k > 0$,
returning `1` when `r ≤ 0` and `0` when `r > 0` and the SNR scale is nonpositive. -/
noncomputable def statPhaseOneProb (ξ₀ γ aGa r : ℝ) : ℝ :=
  if r ≤ 0 then 1
  else if ξ₀ * γ * aGa ≤ 0 then 0
  else Real.exp (-((2 ^ r - 1) / (ξ₀ * γ * aGa)))

/-- Definitional unfolding of `statPhaseOneProb`. -/
theorem statPhaseOneProb_def (ξ₀ γ aGa r : ℝ) :
    statPhaseOneProb ξ₀ γ aGa r =
      if r ≤ 0 then 1
      else if ξ₀ * γ * aGa ≤ 0 then 0
      else Real.exp (-((2 ^ r - 1) / (ξ₀ * γ * aGa))) := by rfl

/-- `statPhaseOneProb` lies in `[0, 1]`. -/
theorem statPhaseOneProb_mem_Icc (ξ₀ γ aGa r : ℝ) :
    statPhaseOneProb ξ₀ γ aGa r ∈ Icc 0 1 := by
  rw [statPhaseOneProb_def]
  split_ifs with hr hs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩
  · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
    push Not at hr hs
    have hnum : 0 ≤ (2 : ℝ) ^ r - 1 := sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr.le)
    exact neg_nonpos.mpr (div_nonneg hnum hs.le)

/-- Guarded deterministic equivalent $\bar{\mathrm{P}}_{\mathrm{J}}(r, \mathbf{\Gamma}) =
\exp\big(-\sum_{k \in \mathcal{K}} \frac{(2^r - 1)(1 - \mathrm{P}_{k,1}(r, \mathbf{\Gamma}))}
{\sum_{j \in \mathcal{K} \setminus \{k\}} \mathrm{P}_{j,1}(r, \mathbf{\Gamma}) \gamma_{jk}
\xi_j}\big)$ of the two-phase joint success probability, returning `1` when `r ≤ 0` and `0` when
`r > 0` and some UE with `P_{k,1} < 1` has nonpositive expected D2D relay power. -/
noncomputable def detJointSuccessProb {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then 1
  else
    let p1 : Fin K → ℝ := fun k ↦ statPhaseOneProb ξ₀ (γ k) (aGa k) r
    let denom : Fin K → ℝ := fun k ↦ ∑ j ∈ Finset.univ.erase k, p1 j * γd2d j k * ξ j
    if ∃ k : Fin K, p1 k < 1 ∧ denom k ≤ 0 then 0
    else Real.exp (-∑ k : Fin K,
      if p1 k = 1 then 0 else ((2 ^ r - 1) * (1 - p1 k)) / denom k)

/-- Definitional unfolding of `detJointSuccessProb`. -/
theorem detJointSuccessProb_def {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) :
    detJointSuccessProb ξ₀ γ aGa γd2d ξ r =
      if r ≤ 0 then 1
      else
        let p1 : Fin K → ℝ := fun k ↦ statPhaseOneProb ξ₀ (γ k) (aGa k) r
        let denom : Fin K → ℝ := fun k ↦ ∑ j ∈ Finset.univ.erase k, p1 j * γd2d j k * ξ j
        if ∃ k : Fin K, p1 k < 1 ∧ denom k ≤ 0 then 0
        else Real.exp (-∑ k : Fin K,
          if p1 k = 1 then 0 else ((2 ^ r - 1) * (1 - p1 k)) / denom k) := by
  rfl

/-- `detJointSuccessProb` lies in `[0, 1]`. -/
theorem detJointSuccessProb_mem_Icc {K : ℕ} (ξ₀ : ℝ) (γ aGa : Fin K → ℝ)
    (γd2d : Fin K → Fin K → ℝ) (ξ : Fin K → ℝ) (r : ℝ) :
    detJointSuccessProb ξ₀ γ aGa γd2d ξ r ∈ Icc 0 1 := by
  classical
  rw [detJointSuccessProb_def]
  split_ifs with hr
  · exact ⟨zero_le_one, le_rfl⟩
  · dsimp only
    split_ifs with hbad
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
      push Not at hr hbad
      refine Finset.sum_nonneg fun k _ ↦ ?_
      split_ifs with hp1
      · exact le_rfl
      · have hp_mem := statPhaseOneProb_mem_Icc ξ₀ (γ k) (aGa k) r
        have hp_lt : statPhaseOneProb ξ₀ (γ k) (aGa k) r < 1 := lt_of_le_of_ne hp_mem.2 hp1
        have hd_pos : 0 < ∑ j ∈ Finset.univ.erase k,
            statPhaseOneProb ξ₀ (γ j) (aGa j) r * γd2d j k * ξ j := hbad k hp_lt
        have hnum : 0 ≤ ((2 : ℝ) ^ r - 1) * (1 - statPhaseOneProb ξ₀ (γ k) (aGa k) r) :=
          mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr.le))
            (sub_nonneg.mpr hp_mem.2)
        exact div_nonneg hnum hd_pos.le

private lemma expMeasure_one_real_Ici {c : ℝ} (hc : 0 ≤ c) :
    (expMeasure 1).real (Ici c) = Real.exp (-c) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have _ := nullSingletonClass_expMeasure 1
  have hsub : Ici c ⊆ Ioi c ∪ {c} := fun x hx ↦ hx.eq_or_lt.elim (fun h ↦ Or.inr h.symm) Or.inl
  have hle : (expMeasure 1).real (Ici c) ≤ (expMeasure 1).real (Ioi c) := by
    calc (expMeasure 1).real (Ici c)
        ≤ (expMeasure 1).real (Ioi c ∪ {c}) := measureReal_mono hsub
      _ ≤ (expMeasure 1).real (Ioi c) + (expMeasure 1).real {c} := measureReal_union_le _ _
      _ = (expMeasure 1).real (Ioi c) := by
            rw [measureReal_def, measureReal_def, measure_singleton, ENNReal.toReal_zero, add_zero]
  have h01 : (expMeasure 1).real (Ici c) = (expMeasure 1).real (Ioi c) :=
    le_antisymm hle (measureReal_mono Ioi_subset_Ici_self)
  rw [h01, measureReal_Ioi_expMeasure zero_lt_one c, ite_eq_left hc, one_mul]

private lemma expMeasure_one_real_inter_Ici_zero (S : Set ℝ) :
    (expMeasure 1).real (S ∩ Ici 0) = (expMeasure 1).real S := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h0 : (expMeasure 1) (Ici 0) = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
      expMeasure_one_real_Ici le_rfl, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
  have hcompl : (expMeasure 1) (Ici 0)ᶜ = 0 := by
    rw [measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ, h0, tsub_self]
  have hdiff : (expMeasure 1) (S \ Ici 0) = 0 :=
    measure_mono_null (Set.sdiff_subset_compl S (Ici 0)) hcompl
  rw [measureReal_def, measureReal_def, ← MeasureTheory.measure_inter_add_sdiff S measurableSet_Ici,
    hdiff, add_zero]

/-- Exact first-phase decoding probability under
$\eta \sim \mathcal{CN}(\mathbf{0}, \mathbf{I}_K)$:
$\mathbb{P}[\log_2(1 + \xi_0 \gamma |\eta_k|^2 (\mathbf{a}^{\mathrm{H}} \mathbf{\Gamma}
\mathbf{a})) \ge r] = \mathrm{statPhaseOneProb}(\xi_0, \gamma, \mathbf{a}^{\mathrm{H}}
\mathbf{\Gamma} \mathbf{a}, r)$. -/
theorem prob_phaseOne_ge_eq_statPhaseOneProb {K : ℕ} (k : Fin K)
    {ξ₀ γ aGa : ℝ} (hξ : 0 ≤ ξ₀) (hγ : 0 ≤ γ) (ha : 0 ≤ aGa) (r : ℝ) :
    (stdComplexGaussianMeasure (Fin K)).real
        {η : Fin K → ℂ | r ≤ Real.logb 2 (1 + ξ₀ * γ * ‖η k‖ ^ 2 * aGa)} =
      statPhaseOneProb ξ₀ γ aGa r := by
  have hs_nonneg : 0 ≤ ξ₀ * γ * aGa := mul_nonneg (mul_nonneg hξ hγ) ha
  let S : Set ℝ := {x : ℝ | r ≤ Real.logb 2 (1 + (ξ₀ * γ * aGa) * x)}
  have hS_meas : MeasurableSet S := by
    refine measurableSet_le measurable_const ?_
    simp only [Real.logb]
    fun_prop
  have hset_eq : {η : Fin K → ℂ | r ≤ Real.logb 2 (1 + ξ₀ * γ * ‖η k‖ ^ 2 * aGa)} =
      (fun η : Fin K → ℂ ↦ ‖η k‖ ^ 2) ⁻¹' S := by
    ext η; simp only [S, mem_preimage, mem_ofPred_eq]; ring_nf
  have hmap_real : (stdComplexGaussianMeasure (Fin K)).real
      {η : Fin K → ℂ | r ≤ Real.logb 2 (1 + ξ₀ * γ * ‖η k‖ ^ 2 * aGa)} =
      (expMeasure 1).real S := by
    rw [hset_eq, ← map_measureReal_apply (by fun_prop) hS_meas,
      map_norm_sq_eval_stdComplexGaussianMeasure]
  rw [hmap_real, ← expMeasure_one_real_inter_Ici_zero S, statPhaseOneProb_def]
  rcases le_or_gt r 0 with hr | hr
  · rw [ite_eq_left hr]
    have hinter : S ∩ Ici 0 = Ici 0 := by
      rw [inter_eq_right]
      intro x hx
      rw [mem_Ici] at hx
      exact hr.trans
        (Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right (mul_nonneg hs_nonneg hx)))
    rw [hinter, expMeasure_one_real_Ici le_rfl, neg_zero, Real.exp_zero]
  · rw [ite_eq_right (not_le.mpr hr)]
    rcases le_or_gt (ξ₀ * γ * aGa) 0 with hs | hs
    · have hs0 : ξ₀ * γ * aGa = 0 := le_antisymm hs hs_nonneg
      rw [ite_eq_left hs]
      have hempty : S ∩ Ici 0 = ∅ := by
        ext x
        simp [S, hs0, hr]
      simp [hempty]
    · rw [ite_eq_right (not_le.mpr hs)]
      let thresh : ℝ := (2 ^ r - 1) / (ξ₀ * γ * aGa)
      have hthresh_nonneg : 0 ≤ thresh :=
        div_nonneg (sub_nonneg.mpr (Real.one_le_rpow (by norm_num) hr.le)) hs.le
      have hinter : S ∩ Ici 0 = Ici thresh := by
        ext x
        simp only [S, mem_inter_iff, mem_ofPred_eq, mem_Ici]
        constructor
        · rintro ⟨hxS, hx0⟩
          have hpos1 : 0 < 1 + (ξ₀ * γ * aGa) * x :=
            lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hs.le hx0))
          rw [Real.le_logb_iff_rpow_le (by norm_num) hpos1] at hxS
          rw [div_le_iff₀ hs]
          linarith
        · intro hxth
          have hx0 : 0 ≤ x := hthresh_nonneg.trans hxth
          have hpos1 : 0 < 1 + (ξ₀ * γ * aGa) * x :=
            lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (mul_nonneg hs.le hx0))
          refine ⟨?_, hx0⟩
          rw [Real.le_logb_iff_rpow_le (by norm_num) hpos1]
          rw [div_le_iff₀ hs] at hxth
          linarith
      rw [hinter, expMeasure_one_real_Ici hthresh_nonneg]

/-- Concrete intended-domain inhabitation witness for `ChannelModel`:
a $M = 2$ antenna, $K = 3$ UE ULA network with $\epsilon = 0$, $\xi_0 = 1$, $\xi_j = 1$,
achieving positive rate $r = 1$ (`halfDuplexRate 1 = 1 / 2`) via rank-1 beamforming onto UE 1
and Phase-2 D2D relaying to UEs 2 and 3. -/
theorem exists_channelModel_witness :
    ∃ (M K : ℕ) (ξ₀ : ℝ) (ξ : Fin K → ℝ) (h : Fin K → EuclideanSpace ℂ (Fin M))
      (hd2d : Fin K → Fin K → ℂ) (Γ : Matrix.HermFrobenius (Fin M)) (r : ℝ),
      M = 2 ∧ K = 3 ∧ 0 < ξ₀ ∧ (∀ j, 0 < ξ j) ∧
      ProblemFeasible
        (fun r' Γ' ↦ avgSuccessProb K
          (fun k ↦ if r' ≤ phaseOneRate ξ₀ (h k) Γ' then 1 else 0)
          (fun k ↦ if r' ≤ phaseTwoRate ξ hd2d (decodedSet ξ₀ h r' Γ') k then 1 else 0))
        0 r Γ ∧ halfDuplexRate r = 1 / 2 := by
  let a₁ : EuclideanSpace ℂ (Fin 2) := ulaArrayVector 2 (Real.pi / 2)
  let a₂ : EuclideanSpace ℂ (Fin 2) := ulaArrayVector 2 0
  let h : Fin 3 → EuclideanSpace ℂ (Fin 2) := ![a₁, a₂, a₂]
  let hd2d : Fin 3 → Fin 3 → ℂ := fun j k ↦ if j = 0 ∧ k ≠ 0 then 1 else 0
  let u₁ : EuclideanSpace ℂ (Fin 2) := (1 / Real.sqrt 2 : ℂ) • a₁
  let Γ : Matrix.HermFrobenius (Fin 2) := Matrix.HermFrobenius.outerSelf u₁
  refine ⟨2, 3, 1, fun _ ↦ 1, h, hd2d, Γ, 1, rfl, rfl, zero_lt_one, fun _ ↦ zero_lt_one,
    ⟨zero_lt_one, ?_, ?_⟩, by norm_num [halfDuplexRate_def]⟩
  · refine isTransmitCov_outerSelf ?_
    rw [EuclideanSpace.norm_sq_eq]
    have ha1_0 : a₁.ofLp 0 = 1 := by simp [a₁]
    have ha1_1 : a₁.ofLp 1 = 1 := by simp [a₁]
    simp only [u₁, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, ha1_0, ha1_1,
      mul_one, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  · have hq0 : quadForm Γ (h 0) = 2 := by
      rw [quadForm_outerSelf]
      have ha1_0 : a₁.ofLp 0 = 1 := by simp [a₁]
      have ha1_1 : a₁.ofLp 1 = 1 := by simp [a₁]
      have hinner : inner ℂ u₁ (h 0) = (Real.sqrt 2 : ℂ) := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, h, Matrix.cons_val_zero, u₁, Fin.sum_univ_two,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ha1_0, ha1_1, mul_one, one_mul,
          map_inv₀, Complex.conj_ofReal, one_div]
        rw [← Complex.ofReal_inv, ← Complex.ofReal_add]
        congr 1
        have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
        field_simp [hs]
        norm_num
      rw [hinner, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
        Real.sq_sqrt (by norm_num)]
    have hp1_0 : (1 : ℝ) ≤ phaseOneRate 1 (h 0) Γ := by
      rw [phaseOneRate_def, hq0, one_mul, show (1 + 2 : ℝ) = 3 by norm_num]
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by norm_num)]
      norm_num
    have h0_mem : (0 : Fin 3) ∈ decodedSet 1 h 1 Γ := (mem_decodedSet_iff 1 h 1 Γ 0).2 hp1_0
    have hp2_pos (k : Fin 3) (hk : k ≠ 0) :
        (1 : ℝ) ≤ phaseTwoRate (fun _ ↦ 1) hd2d (decodedSet 1 h 1 Γ) k := by
      rw [phaseTwoRate_def]
      have hterm_0 : (Real.sqrt 1 : ℂ) * hd2d 0 k = 1 := by simp [hd2d, hk]
      have hsum_ge :
          1 ≤ ‖∑ j ∈ (decodedSet 1 h 1 Γ).erase k, (Real.sqrt 1 : ℂ) * hd2d j k‖ ^ 2 := by
        have hmem_erase : (0 : Fin 3) ∈ (decodedSet 1 h 1 Γ).erase k :=
          Finset.mem_erase.mpr ⟨hk.symm, h0_mem⟩
        have honly0 : ∑ j ∈ (decodedSet 1 h 1 Γ).erase k, (Real.sqrt 1 : ℂ) * hd2d j k = 1 := by
          rw [Finset.sum_eq_single 0]
          · exact hterm_0
          · intro j _ hj0; simp [hd2d, hj0]
          · intro hnot; exact (hnot hmem_erase).elim
        rw [honly0, norm_one, one_pow]
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
      linarith
    have hsum_avg :
        avgSuccessProb 3
          (fun k ↦ if 1 ≤ phaseOneRate 1 (h k) Γ then 1 else 0)
          (fun k ↦ if 1 ≤ phaseTwoRate (fun _ ↦ 1) hd2d (decodedSet 1 h 1 Γ) k then 1 else 0) =
          1 := by
      rw [avgSuccessProb_def, ite_eq_right (by norm_num), Fin.sum_univ_three]
      have hk0 : (if (1 : ℝ) ≤ phaseOneRate 1 (h 0) Γ then (1 : ℝ) else 0) +
          (1 - if (1 : ℝ) ≤ phaseOneRate 1 (h 0) Γ then 1 else 0) *
          (if (1 : ℝ) ≤ phaseTwoRate (fun _ ↦ 1) hd2d (decodedSet 1 h 1 Γ) 0
            then 1 else 0) = 1 := by
        simp [hp1_0]
      have hk1 : (if (1 : ℝ) ≤ phaseOneRate 1 (h 1) Γ then (1 : ℝ) else 0) +
          (1 - if (1 : ℝ) ≤ phaseOneRate 1 (h 1) Γ then 1 else 0) *
          (if (1 : ℝ) ≤ phaseTwoRate (fun _ ↦ 1) hd2d (decodedSet 1 h 1 Γ) 1
            then 1 else 0) = 1 := by
        rw [ite_eq_left (hp2_pos 1 (by decide))]
        ring
      have hk2 : (if (1 : ℝ) ≤ phaseOneRate 1 (h 2) Γ then (1 : ℝ) else 0) +
          (1 - if (1 : ℝ) ≤ phaseOneRate 1 (h 2) Γ then 1 else 0) *
          (if (1 : ℝ) ≤ phaseTwoRate (fun _ ↦ 1) hd2d (decodedSet 1 h 1 Γ) 2
            then 1 else 0) = 1 := by
        rw [ite_eq_left (hp2_pos 2 (by decide))]
        ring
      rw [hk0, hk1, hk2]
      norm_num
    dsimp only
    rw [sub_zero, hsum_avg]

end StochasticFading

end Papers.arxiv_2102_01624
