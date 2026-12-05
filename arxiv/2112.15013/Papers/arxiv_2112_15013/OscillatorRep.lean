module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, S. V.
   Oblezin, "On a matrix element representation of special functions associated with toric
   varieties", arXiv:2112.15013, https://arxiv.org/abs/2112.15013. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. A. Gerasimov, D. R. Lebedev, and
S. V. Oblezin, "On a matrix element representation of special functions associated with toric
varieties", arXiv:2112.15013 (v1), https://arxiv.org/abs/2112.15013. Original paper copyright (c)
2021 A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.Algebra.Lie.HeisenbergOscillator.Basic
public import PaperLib.Algebra.Lie.HeisenbergOscillator.WeylEuler
public import Papers.arxiv_2112_15013.ToricMirrorPeriod
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Positive-Orthant Oscillator Representation, Pairing, and Scaling Group

Formalization of the non-reductive oscillator Lie algebra representation $\pi_{\lambda, c}$,
vanishing of the Casimir-type operator polynomials $\mathcal{C}_\alpha$, multi-index
Weyl--Euler normal ordering, multiplicative Haar Hermitian pairing $\langle a, b \rangle$, left
and right Whittaker/mirror vectors $|\psi_L\rangle$ and $|\psi_R\rangle$, and one-parameter
Cartan scaling group $e^{\sum_j y^j H_j}$ from A. A. Gerasimov, D. R. Lebedev, and S. V. Oblezin,
*On a matrix element representation of special functions associated with toric varieties*
(`arXiv:2112.15013v1`).

## Main declarations

* `Papers.arxiv_2112_15013.piRep`,
  `Papers.arxiv_2112_15013.not_hasCentralRadical_oscillatorLie`,
  `Papers.arxiv_2112_15013.casimirPolyRep`,
  `Papers.arxiv_2112_15013.casimirPolyRep_eq_zero`,
  `Papers.arxiv_2112_15013.piRep_prod_fGen_pow_mul_prod_eGen_pow`:
  differential-operator representation $\pi_{\lambda, c}$ of the non-reductive oscillator Lie
  algebra $\mathcal{L}_N$, vanishing of $\mathcal{C}_\alpha$, and normal ordering in
  $\pi_{\lambda, 1}$.
* `Papers.arxiv_2112_15013.orthantPairing`,
  `Papers.arxiv_2112_15013.orthantPairing_self_eq_zero_iff`,
  `Papers.arxiv_2112_15013.orthantPairing_orthantF`:
  multiplicative Haar Hermitian pairing $\langle a, b \rangle$ on $\mathbb{R}_+^N$, non-degeneracy
  on square-integrable smooth functions, and symmetry of coordinate multiplication.
* `Papers.arxiv_2112_15013.piRep_eGen_one_psiR`,
  `Papers.arxiv_2112_15013.expSumH`,
  `Papers.arxiv_2112_15013.psiL`,
  `Papers.arxiv_2112_15013.psiL_prod_fGen_pow`,
  `Papers.arxiv_2112_15013.psiL_sum_hGen_of_mem_ker`,
  `Papers.arxiv_2112_15013.psiL_sum_hGen_expSumH_psiR`:
  right and left vectors $|\psi_R\rangle$ and $|\psi_L\rangle$, defining Whittaker/toric
  constraints, and Cartan scaling group $e^{\sum_j y^j H_j}$.

## Source correspondence

* Oscillator Lie algebra $\mathcal{L}_N$ , representation $\pi_{\lambda, c}$
  , and trivial-acting polynomials $\mathcal{C}_\alpha$ (`main.tex`, lines
  415--433, 483--491): `piRep`, `piRep_eGen`, `piRep_fGen`, `piRep_hGen`, `piRep_cGen`,
  `not_hasCentralRadical_oscillatorLie`, `casimirPolyRep`, `casimirPolyRep_eq_zero`,
  `piRep_prod_fGen_pow_mul_prod_eGen_pow`.
* Hermitian pairing , defining vector equations , and explicit
  vectors  (`main.tex`, lines 434--451, 475--482): `orthantPairing`,
  `orthantPairing_self_eq_zero_iff`, `orthantPairing_orthantF`, `piRep_eGen_one_psiR`,
  `piRep_prod_eGen_pow_psiR`, `expSumH`, `psiL`, `psiL_prod_fGen_pow`,
  `psiL_sum_hGen_of_mem_ker`, `psiL_sum_hGen_expSumH_psiR`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Measure Set Filter Topology PaperLib
open scoped ENNReal NNReal RealInnerProductSpace Matrix ContDiff

namespace Papers.arxiv_2112_15013

/-! ### 1. Oscillator Lie Algebra Representation `piRep` and Operator Identities -/

section OscillatorRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The positive-orthant differential-operator representation $\pi_{\lambda, c}$ of the oscillator
semidirect-sum Lie algebra $\mathcal{L}_N = \mathfrak{h}_N \rtimes \mathfrak{t}_N$ on
`Analysis.PosOrthantSmooth N`, sending $\mathcal{E}_i \mapsto c\,\partial_{t_i}$,
$\mathcal{F}_i \mapsto t_i$, $\mathcal{H}_i \mapsto t_i\,\partial_{t_i} + \mathrm{i}\lambda_i$,
and $\mathcal{C} \mapsto c$. -/
def piRep {N : ℕ} (lam : Fin N → ℝ) (c : ℂ) :
    LieAlgebra.OscillatorLie ℂ (Fin N) →ₗ⁅ℂ⁆ Module.End ℂ (Analysis.PosOrthantSmooth N) :=
  LieAlgebra.OscillatorLie.liftLieHom
    (Analysis.orthantE N c)
    (Analysis.orthantF N)
    (Analysis.orthantH N lam)
    (Analysis.orthantC N c)
    (Analysis.lie_orthantE_orthantE N c)
    (Analysis.lie_orthantF_orthantF N)
    (Analysis.lie_orthantH_orthantH N lam)
    (Analysis.lie_orthantE_orthantF N c)
    (Analysis.lie_orthantE_orthantH N c lam)
    (Analysis.lie_orthantF_orthantH N lam)
    (fun i ↦ Analysis.lie_orthantC_right N c (Analysis.orthantE N c i))
    (fun i ↦ Analysis.lie_orthantC_right N c (Analysis.orthantF N i))
    (fun i ↦ Analysis.lie_orthantC_right N c (Analysis.orthantH N lam i))

/-- Definitional unfolding of `piRep`. -/
theorem piRep_def {N : ℕ} (lam : Fin N → ℝ) (c : ℂ) :
    piRep lam c =
      LieAlgebra.OscillatorLie.liftLieHom
        (Analysis.orthantE N c)
        (Analysis.orthantF N)
        (Analysis.orthantH N lam)
        (Analysis.orthantC N c)
        (Analysis.lie_orthantE_orthantE N c)
        (Analysis.lie_orthantF_orthantF N)
        (Analysis.lie_orthantH_orthantH N lam)
        (Analysis.lie_orthantE_orthantF N c)
        (Analysis.lie_orthantE_orthantH N c lam)
        (Analysis.lie_orthantF_orthantH N lam)
        (fun i ↦ Analysis.lie_orthantC_right N c (Analysis.orthantE N c i))
        (fun i ↦ Analysis.lie_orthantC_right N c (Analysis.orthantF N i))
        (fun i ↦ Analysis.lie_orthantC_right N c (Analysis.orthantH N lam i)) := by
  rfl

@[simp, grind =]
theorem piRep_eGen {N : ℕ} (lam : Fin N → ℝ) (c : ℂ) (i : Fin N) :
    piRep lam c (LieAlgebra.OscillatorLie.eGen ℂ i) = Analysis.orthantE N c i := by
  rw [piRep_def, LieAlgebra.OscillatorLie.liftLieHom_eGen]

@[simp, grind =]
theorem piRep_fGen {N : ℕ} (lam : Fin N → ℝ) (c : ℂ) (i : Fin N) :
    piRep lam c (LieAlgebra.OscillatorLie.fGen ℂ i) = Analysis.orthantF N i := by
  rw [piRep_def, LieAlgebra.OscillatorLie.liftLieHom_fGen]

@[simp, grind =]
theorem piRep_hGen {N : ℕ} (lam : Fin N → ℝ) (c : ℂ) (i : Fin N) :
    piRep lam c (LieAlgebra.OscillatorLie.hGen ℂ i) = Analysis.orthantH N lam i := by
  rw [piRep_def, LieAlgebra.OscillatorLie.liftLieHom_hGen]

@[simp, grind =]
theorem piRep_cGen {N : ℕ} (lam : Fin N → ℝ) (c : ℂ) :
    piRep lam c (LieAlgebra.OscillatorLie.cGen ℂ (Fin N)) = Analysis.orthantC N c := by
  rw [piRep_def, LieAlgebra.OscillatorLie.liftLieHom_cGen]

/-- For $0 < N$, the complex oscillator Lie algebra $\mathcal{L}_N$ does not have central radical
(and in particular is non-reductive). -/
theorem not_hasCentralRadical_oscillatorLie {N : ℕ} (hN : 0 < N) :
    ¬ LieAlgebra.HasCentralRadical ℂ (LieAlgebra.OscillatorLie ℂ (Fin N)) := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact LieAlgebra.OscillatorLie.not_hasCentralRadical ℂ (Fin N)

/-- Image in $\pi_{\lambda, c}$ of the Casimir-type generator polynomial
$\mathcal{C}_\alpha = \prod_{j=1}^N (F_j E_j)^{m_j^\alpha} -
\prod_{j=1}^N C^{m_j^\alpha} (H_j - \mathrm{i}\lambda_j)^{m_j^\alpha}$. -/
def casimirPolyRep {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ) (c : ℂ)
    (α : Fin n) : Module.End ℂ (Analysis.PosOrthantSmooth N) :=
  ((List.finRange N).map fun j ↦
      (piRep lam c (LieAlgebra.OscillatorLie.fGen ℂ j) *
        piRep lam c (LieAlgebra.OscillatorLie.eGen ℂ j)) ^ (m α j)).prod -
    ((List.finRange N).map fun j ↦
      (piRep lam c (LieAlgebra.OscillatorLie.cGen ℂ (Fin N))) ^ (m α j) *
        (piRep lam c (LieAlgebra.OscillatorLie.hGen ℂ j) -
          (Complex.I * (lam j : ℂ)) •
            (1 : Module.End ℂ (Analysis.PosOrthantSmooth N))) ^ (m α j)).prod

/-- Definitional unfolding of `casimirPolyRep`. -/
theorem casimirPolyRep_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ) (c : ℂ)
    (α : Fin n) :
    casimirPolyRep m lam c α =
      ((List.finRange N).map fun j ↦
          (piRep lam c (LieAlgebra.OscillatorLie.fGen ℂ j) *
            piRep lam c (LieAlgebra.OscillatorLie.eGen ℂ j)) ^ (m α j)).prod -
        ((List.finRange N).map fun j ↦
          (piRep lam c (LieAlgebra.OscillatorLie.cGen ℂ (Fin N))) ^ (m α j) *
            (piRep lam c (LieAlgebra.OscillatorLie.hGen ℂ j) -
              (Complex.I * (lam j : ℂ)) •
                (1 : Module.End ℂ (Analysis.PosOrthantSmooth N))) ^ (m α j)).prod := by
  rfl

/-- The polynomial $\mathcal{C}_\alpha$ acts identically by zero in the representation
$\pi_{\lambda, c}$ for every $\lambda$, $c$, and $\alpha$. -/
@[simp, grind =]
theorem casimirPolyRep_eq_zero {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (c : ℂ) (α : Fin n) :
    casimirPolyRep m lam c α = 0 := by
  rw [casimirPolyRep_def]
  simp only [piRep_fGen, piRep_eGen, piRep_cGen, piRep_hGen]
  rw [Analysis.finRange_prod_orthantF_mul_orthantE_pow N c lam (m α), sub_self]

/-- Multi-index Weyl--Euler normal-ordering identity in the unit-central-charge representation
$\pi_{\lambda, 1}$:
$(\prod_{j=1}^N F_j^{m_j^\alpha}) (\prod_{j=1}^N E_j^{m_j^\alpha}) =
\prod_{j=1}^N \prod_{k=0}^{m_j^\alpha - 1} (H_j - \mathrm{i}\lambda_j - k)$. -/
theorem piRep_prod_fGen_pow_mul_prod_eGen_pow {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ)
    (lam : Fin N → ℝ) (α : Fin n) :
    ((List.finRange N).map fun j ↦
        (piRep lam 1 (LieAlgebra.OscillatorLie.fGen ℂ j)) ^ (m α j)).prod *
      ((List.finRange N).map fun j ↦
        (piRep lam 1 (LieAlgebra.OscillatorLie.eGen ℂ j)) ^ (m α j)).prod =
      ((List.finRange N).map fun j ↦
        Ring.fallingFactorialProd
          (piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ j) -
            (Complex.I * (lam j : ℂ)) •
              (1 : Module.End ℂ (Analysis.PosOrthantSmooth N))) (m α j)).prod := by
  simp only [piRep_fGen, piRep_eGen, piRep_hGen]
  rw [Analysis.finRange_prod_orthantF_pow_mul_orthantE_pow N 1 lam (m α),
    Analysis.orthantC_def, one_smul, one_pow, one_mul]

end OscillatorRepresentation

/-! ### 2. Positive-Orthant Pairing, Left/Right Vectors, & Cartan Scaling Group -/

section PairingAndVectors

/-- Multiplicative Haar Hermitian pairing
$\langle a, b \rangle = \int_{\mathbb{R}_+^N} \overline{a(t)}\,b(t)\,\prod_{i=1}^N dt_i / t_i$ on
`(Fin N → ℝ) → ℂ`. -/
def orthantPairing {N : ℕ} (a b : (Fin N → ℝ) → ℂ) : ℂ :=
  ∫ t, starRingEnd ℂ (a t) * b t ∂(posOrthantHaar N)

/-- Definitional unfolding of `orthantPairing`. -/
theorem orthantPairing_def {N : ℕ} (a b : (Fin N → ℝ) → ℂ) :
    orthantPairing a b = ∫ t, starRingEnd ℂ (a t) * b t ∂(posOrthantHaar N) := by
  rfl

/-- Conjugate symmetry $\langle b, a \rangle = \overline{\langle a, b \rangle}$ of
`orthantPairing`. -/
theorem orthantPairing_conj_symm {N : ℕ} (a b : (Fin N → ℝ) → ℂ) :
    orthantPairing b a = starRingEnd ℂ (orthantPairing a b) := by
  rw [orthantPairing_def, orthantPairing_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [mul_comm]

@[simp, grind =]
theorem orthantPairing_zero_left {N : ℕ} (b : (Fin N → ℝ) → ℂ) :
    orthantPairing 0 b = 0 := by
  simp [orthantPairing_def]

@[simp, grind =]
theorem orthantPairing_zero_right {N : ℕ} (a : (Fin N → ℝ) → ℂ) :
    orthantPairing a 0 = 0 := by
  simp [orthantPairing_def]

/-- Additivity of `orthantPairing` in the second argument under integrability. -/
theorem orthantPairing_add_right {N : ℕ} {a b₁ b₂ : (Fin N → ℝ) → ℂ}
    (hb₁ : Integrable (fun t ↦ starRingEnd ℂ (a t) * b₁ t) (posOrthantHaar N))
    (hb₂ : Integrable (fun t ↦ starRingEnd ℂ (a t) * b₂ t) (posOrthantHaar N)) :
    orthantPairing a (b₁ + b₂) = orthantPairing a b₁ + orthantPairing a b₂ := by
  rw [orthantPairing_def, orthantPairing_def, orthantPairing_def, ← integral_add hb₁ hb₂]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [mul_add]

/-- Additivity of `orthantPairing` in the first argument under integrability. -/
theorem orthantPairing_add_left {N : ℕ} {a₁ a₂ b : (Fin N → ℝ) → ℂ}
    (ha₁ : Integrable (fun t ↦ starRingEnd ℂ (a₁ t) * b t) (posOrthantHaar N))
    (ha₂ : Integrable (fun t ↦ starRingEnd ℂ (a₂ t) * b t) (posOrthantHaar N)) :
    orthantPairing (a₁ + a₂) b = orthantPairing a₁ b + orthantPairing a₂ b := by
  rw [orthantPairing_def, orthantPairing_def, orthantPairing_def, ← integral_add ha₁ ha₂]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [add_mul]

/-- Complex linearity of `orthantPairing` in the second argument. -/
theorem orthantPairing_smul_right {N : ℕ} (c : ℂ) (a b : (Fin N → ℝ) → ℂ) :
    orthantPairing a (c • b) = c * orthantPairing a b := by
  rw [orthantPairing_def, orthantPairing_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [mul_left_comm]

/-- Conjugate-linearity of `orthantPairing` in the first argument. -/
theorem orthantPairing_smul_left {N : ℕ} (c : ℂ) (a b : (Fin N → ℝ) → ℂ) :
    orthantPairing (c • a) b = starRingEnd ℂ c * orthantPairing a b := by
  rw [orthantPairing_def, orthantPairing_def, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp [mul_assoc]

/-- Self-pairing expresses the $L^2(\mathbb{R}_+^N, d^\times t)$ norm squared as a real integral. -/
theorem orthantPairing_self_eq_ofReal {N : ℕ} (a : (Fin N → ℝ) → ℂ) :
    orthantPairing a a = ((∫ t, ‖a t‖ ^ 2 ∂(posOrthantHaar N) : ℝ) : ℂ) := by
  rw [orthantPairing_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.conj_mul', Complex.ofReal_pow]

/-- Non-negativity of the real part of self-pairings $\mathrm{Re}\,\langle a, a \rangle \ge 0$. -/
theorem orthantPairing_self_re_nonneg {N : ℕ} (a : (Fin N → ℝ) → ℂ) :
    0 ≤ (orthantPairing a a).re := by
  rw [orthantPairing_self_eq_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Imaginary part of self-pairings vanishes identically. -/
@[simp, grind =]
theorem orthantPairing_self_im {N : ℕ} (a : (Fin N → ℝ) → ℂ) :
    (orthantPairing a a).im = 0 := by
  rw [orthantPairing_self_eq_ofReal, Complex.ofReal_im]

/-- Non-degeneracy of `orthantPairing` on square-integrable functions in
`Analysis.PosOrthantSmooth N`: $\langle a, a \rangle = 0$ if and only if $a = 0$. -/
theorem orthantPairing_self_eq_zero_iff {N : ℕ} {a : Analysis.PosOrthantSmooth N}
    (ha : Integrable (fun t ↦ ‖a t‖ ^ 2) (posOrthantHaar N)) :
    orthantPairing a a = 0 ↔ a = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · rw [orthantPairing_self_eq_ofReal, Complex.ofReal_eq_zero] at h0
    have hae : (fun t ↦ ‖a t‖ ^ 2) =ᵐ[posOrthantHaar N] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) ha).mp h0
    have hae_vol : (fun s ↦ ‖a (orthantExp N s)‖ ^ 2) =ᵐ[volume] 0 := by
      rw [posOrthantHaar_def] at hae
      exact (measurableEmbedding_orthantExp N).ae_map_iff.mp hae
    have hcont : Continuous (fun s ↦ ‖a (orthantExp N s)‖ ^ 2) := by
      have hcomp : Continuous (fun s ↦ a (orthantExp N s)) :=
        a.contDiffOn_posOrthant.continuousOn.comp_continuous (continuous_orthantExp N)
          fun s ↦ (Analysis.mem_posOrthant).mpr (orthantExp_pos N s)
      exact (continuous_norm.comp hcomp).pow 2
    have heq0 : (fun s ↦ ‖a (orthantExp N s)‖ ^ 2) = 0 :=
      Measure.eq_of_ae_eq hae_vol hcont continuous_const
    refine Analysis.PosOrthantSmooth.ext_of_posOrthant fun t ht ↦ ?_
    have hs := congrFun heq0 (orthantLog N t)
    simp only [Pi.zero_apply, orthantExp_orthantLog (Analysis.mem_posOrthant.mp ht), sq_eq_zero_iff,
      norm_eq_zero] at hs
    exact hs
  · rw [h0]
    simp [orthantPairing_def]

/-- Coordinate multiplication `Analysis.orthantF N j` is symmetric with respect to
`orthantPairing` on `Analysis.PosOrthantSmooth N`. -/
theorem orthantPairing_orthantF {N : ℕ} (j : Fin N) (a b : Analysis.PosOrthantSmooth N) :
    orthantPairing (Analysis.orthantF N j a) b =
      orthantPairing a (Analysis.orthantF N j b) := by
  rw [orthantPairing_def, orthantPairing_def]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Analysis.orthantF_apply, map_mul, Complex.conj_ofReal]
  ring

/-- Right-vector annihilation equation $E_i |\psi_R\rangle = -|\psi_R\rangle$ in $\pi_{\lambda, 1}$
for every $i \in \{1, \ldots, N\}$. -/
@[grind =]
theorem piRep_eGen_one_psiR {N : ℕ} (lam : Fin N → ℝ) (i : Fin N) :
    piRep lam 1 (LieAlgebra.OscillatorLie.eGen ℂ i) (Analysis.psiR N) = -Analysis.psiR N := by
  rw [piRep_eGen, Analysis.orthantE_one_psiR]

private theorem pow_orthantE_one_psiR {N : ℕ} (j : Fin N) (k : ℕ) :
    ((Analysis.orthantE N 1 j) ^ k) (Analysis.psiR N) = ((-1 : ℂ) ^ k) • Analysis.psiR N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
      Analysis.orthantE_one_psiR, pow_succ', neg_one_mul, neg_smul, smul_neg]

private theorem list_prod_orthantE_one_pow_psiR {N : ℕ} (μ : Fin N → ℕ) (l : List (Fin N)) :
    ((l.map fun j ↦ (Analysis.orthantE N 1 j) ^ (μ j)).prod) (Analysis.psiR N) =
      ((-1 : ℂ) ^ (l.map μ).sum) • Analysis.psiR N := by
  induction l with
  | nil => simp
  | cons j tl ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, mul_apply_eq_comp]
    rw [ih, map_smul, pow_orthantE_one_psiR, smul_smul, ← pow_add, add_comm (μ j)]

/-- Multi-index annihilation action $(\prod_{j=1}^N E_j^{m_j^\alpha}) |\psi_R\rangle =
(-1)^{\sum_j m_j^\alpha} |\psi_R\rangle$ in $\pi_{\lambda, 1}$. -/
theorem piRep_prod_eGen_pow_psiR {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (α : Fin n) :
    (((List.finRange N).map fun j ↦
        (piRep lam 1 (LieAlgebra.OscillatorLie.eGen ℂ j)) ^ (m α j)).prod)
      (Analysis.psiR N) =
      ((-1 : ℂ) ^ (∑ j, m α j)) • Analysis.psiR N := by
  simp only [piRep_eGen]
  rw [list_prod_orthantE_one_pow_psiR (m α) (List.finRange N), ← Fin.sum_univ_def]

private def scaleOrthantCLM {N : ℕ} (y : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ Real.exp (y j) • ContinuousLinearMap.proj j

private theorem scaleOrthantCLM_apply {N : ℕ} (y t : Fin N → ℝ) :
    scaleOrthantCLM y t = fun j ↦ Real.exp (y j) * t j := by
  ext j; simp [scaleOrthantCLM]

/-- One-parameter Cartan scaling operator
$(e^{\sum_{j=1}^N y^j H_j} b)(t) = e^{\mathrm{i} \sum_{j=1}^N y^j \lambda_j} b(e^{y^1} t_1,
\ldots, e^{y^N} t_N)$ on `Analysis.PosOrthantSmooth N`. -/
def expSumH {N : ℕ} (lam y : Fin N → ℝ) :
    Analysis.PosOrthantSmooth N →ₗ[ℂ] Analysis.PosOrthantSmooth N where
  toFun b :=
    Analysis.PosOrthantSmooth.mkOfContDiffOn
      (fun t ↦ Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
        b (fun j ↦ Real.exp (y j) * t j)) <| by
      have hb : ContDiffOn ℝ (⊤ : ℕ∞) (fun t ↦ b (scaleOrthantCLM y t)) (Analysis.posOrthant N) :=
        b.contDiffOn_posOrthant.comp (scaleOrthantCLM y).contDiff.contDiffOn fun t ht ↦ by
          rw [scaleOrthantCLM_apply]
          exact Analysis.exp_mul_mem_posOrthant y ht
      exact (contDiffOn_const.mul hb).congr fun t _ ↦ by rw [scaleOrthantCLM_apply]
  map_add' b₁ b₂ := by
    refine Analysis.PosOrthantSmooth.ext_of_posOrthant fun t ht ↦ ?_
    simp [ht, mul_add]
  map_smul' c b := by
    refine Analysis.PosOrthantSmooth.ext_of_posOrthant fun t ht ↦ ?_
    simp only [RingHom.id_apply, Analysis.PosOrthantSmooth.smul_apply,
      Analysis.PosOrthantSmooth.mkOfContDiffOn_apply_of_mem _ _ ht]
    ring

/-- Definitional unfolding of `expSumH`. -/
theorem expSumH_def {N : ℕ} (lam y : Fin N → ℝ) (b : Analysis.PosOrthantSmooth N) :
    ⇑(expSumH lam y b) =
      Set.indicator (Analysis.posOrthant N)
        (fun t ↦ Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
          b (fun j ↦ Real.exp (y j) * t j)) := by
  change ⇑(Analysis.PosOrthantSmooth.mkOfContDiffOn _ _) = _
  rw [Analysis.PosOrthantSmooth.mkOfContDiffOn_def]

@[simp, grind =]
theorem expSumH_apply_of_mem {N : ℕ} (lam y : Fin N → ℝ) (b : Analysis.PosOrthantSmooth N)
    {t : Fin N → ℝ} (ht : t ∈ Analysis.posOrthant N) :
    expSumH lam y b t =
      Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
        b (fun j ↦ Real.exp (y j) * t j) := by
  rw [expSumH_def]
  exact Set.indicator_of_mem ht _

@[simp, grind =]
theorem expSumH_apply_of_notMem {N : ℕ} (lam y : Fin N → ℝ) (b : Analysis.PosOrthantSmooth N)
    {t : Fin N → ℝ} (ht : t ∉ Analysis.posOrthant N) :
    expSumH lam y b t = 0 :=
  (expSumH lam y b).eq_zero_of_notMem t ht

/-- Pointwise evaluation of `expSumH lam y b` across all `t : Fin N → ℝ` (including outside the
open positive orthant, since positive scaling preserves and reflects membership in
`Analysis.posOrthant N`). -/
theorem expSumH_apply {N : ℕ} (lam y : Fin N → ℝ) (b : Analysis.PosOrthantSmooth N)
    (t : Fin N → ℝ) :
    expSumH lam y b t =
      Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
        b (fun j ↦ Real.exp (y j) * t j) := by
  by_cases ht : t ∈ Analysis.posOrthant N
  · exact expSumH_apply_of_mem lam y b ht
  · have ht' : (fun j ↦ Real.exp (y j) * t j) ∉ Analysis.posOrthant N := by
      rwa [Analysis.exp_mul_mem_posOrthant_iff]
    rw [expSumH_apply_of_notMem lam y b ht, b.eq_zero_of_notMem _ ht', mul_zero]

/-- Identity law $e^{\sum_j 0 \cdot H_j} = \mathrm{id}$ for `expSumH`. -/
@[simp, grind =]
theorem expSumH_zero {N : ℕ} (lam : Fin N → ℝ) :
    expSumH lam 0 = LinearMap.id := by
  ext b t
  rw [expSumH_apply]
  simp

/-- One-parameter group law $e^{\sum_j (y_1 + y_2)^j H_j} =
e^{\sum_j y_1^j H_j} \circ e^{\sum_j y_2^j H_j}$ for `expSumH`. -/
theorem expSumH_add {N : ℕ} (lam y₁ y₂ : Fin N → ℝ) :
    expSumH lam (y₁ + y₂) = (expSumH lam y₁).comp (expSumH lam y₂) := by
  ext b t
  simp only [LinearMap.comp_apply, expSumH_apply, Pi.add_apply, Real.exp_add]
  have hsum : (Complex.I * ∑ j, (((y₁ j + y₂ j : ℝ) : ℂ) * (lam j : ℂ))) =
      (Complex.I * ∑ j, (y₁ j : ℂ) * (lam j : ℂ)) +
        (Complex.I * ∑ j, (y₂ j : ℂ) * (lam j : ℂ)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  have hscale : (fun j ↦ Real.exp (y₁ j) * Real.exp (y₂ j) * t j) =
      fun j ↦ Real.exp (y₂ j) * (Real.exp (y₁ j) * t j) := by
    ext j; ring
  rw [hsum, Complex.exp_add, hscale, mul_assoc]

/-- Infinitesimal generator ODE for `expSumH`: at every $t \in \mathbb{R}_+^N$, the Fréchet
derivative of $y \mapsto (e^{\sum_k y^k H_k} b)(t)$ along $v \in \mathbb{R}^N$ equals
$\sum_{j=1}^N v^j (H_j e^{\sum_k y^k H_k} b)(t)$. -/
theorem hasFDerivAt_expSumH {N : ℕ} (lam : Fin N → ℝ) (b : Analysis.PosOrthantSmooth N)
    {t : Fin N → ℝ} (ht : t ∈ Analysis.posOrthant N) (y : Fin N → ℝ) :
    HasFDerivAt (fun z : Fin N → ℝ ↦ expSumH lam z b t)
      (∑ j, (ContinuousLinearMap.proj (R := ℝ) j).smulRight
        (piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ j) (expSumH lam y b) t)) y := by
  let projR (j : Fin N) : (Fin N → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  let phase (z : Fin N → ℝ) : ℂ := Complex.I * ∑ j, (z j : ℂ) * (lam j : ℂ)
  have hphase : HasFDerivAt phase
      (∑ j, (projR j).smulRight (Complex.I * (lam j : ℂ))) y := by
    have hterm (j : Fin N) : HasFDerivAt
        (fun z : Fin N → ℝ ↦ Complex.I * ((Complex.ofRealCLM (z j)) * (lam j : ℂ)))
        ((projR j).smulRight (Complex.I * (lam j : ℂ))) y := by
      have hz := Complex.ofRealCLM.hasFDerivAt.comp y (projR j).hasFDerivAt
      exact ((hz.mul_const (lam j : ℂ)).const_mul Complex.I).congr_fderiv (by
        ext v; simp [projR, Complex.real_smul]; ring)
    exact (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp [phase, Finset.mul_sum])
  have hexp_phase : HasFDerivAt (fun z ↦ Complex.exp (phase z))
      (∑ j, (projR j).smulRight (Complex.exp (phase y) * (Complex.I * (lam j : ℂ)))) y := by
    refine ((Complex.hasDerivAt_exp (phase y)).comp_hasFDerivAt y hphase).congr_fderiv ?_
    ext v
    simp only [projR, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  let sc (z : Fin N → ℝ) : Fin N → ℝ := fun j ↦ Real.exp (z j) * t j
  have hsc_mem : sc y ∈ Analysis.posOrthant N := Analysis.exp_mul_mem_posOrthant y ht
  have hsc : HasFDerivAt sc
      (ContinuousLinearMap.pi fun j ↦ (Real.exp (y j) * t j) • projR j) y := by
    rw [hasFDerivAt_pi]
    intro j
    have hexp_j : HasFDerivAt (fun z : Fin N → ℝ ↦ Real.exp (z j))
        (Real.exp (y j) • projR j) y := by
      have h0 := (Real.hasDerivAt_exp (y j)).comp_hasFDerivAt y (projR j).hasFDerivAt
      exact h0.congr_fderiv (by ext v; simp [projR])
    exact (hexp_j.mul_const (t j)).congr_fderiv (by ext v; simp [projR]; ring)
  have hb_sc : HasFDerivAt (fun z ↦ b (sc z))
      ((fderiv ℝ (b : (Fin N → ℝ) → ℂ) (sc y)).comp
        (ContinuousLinearMap.pi fun j ↦ (Real.exp (y j) * t j) • projR j)) y :=
    (b.differentiableAt_of_mem hsc_mem).hasFDerivAt.comp y hsc
  have hprod := (hexp_phase.mul hb_sc).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ expSumH_apply lam z b t)
  have hHj (j : Fin N) :
      piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ j) (expSumH lam y b) t =
        Complex.exp (phase y) * ((Real.exp (y j) * t j : ℝ) : ℂ) *
            fderiv ℝ (b : (Fin N → ℝ) → ℂ) (sc y) (Pi.single j 1) +
          Complex.I * (lam j : ℂ) * (Complex.exp (phase y) * b (sc y)) := by
    rw [piRep_hGen, Analysis.orthantH_apply_of_mem N lam j _ ht]
    have hev : (expSumH lam y b : (Fin N → ℝ) → ℂ) =ᶠ[𝓝 t]
        fun s ↦ Complex.exp (phase y) * b (scaleOrthantCLM y s) := by
      filter_upwards [(Analysis.isOpen_posOrthant N).mem_nhds ht] with s hs
      rw [expSumH_apply_of_mem lam y b hs, scaleOrthantCLM_apply]
    have hb_t : HasFDerivAt (fun s ↦ b (scaleOrthantCLM y s))
        ((fderiv ℝ (b : (Fin N → ℝ) → ℂ) (sc y)).comp (scaleOrthantCLM y)) t := by
      have h1 : scaleOrthantCLM y t = sc y := scaleOrthantCLM_apply y t
      exact (h1 ▸ (b.differentiableAt_of_mem hsc_mem).hasFDerivAt).comp t
        (scaleOrthantCLM y).hasFDerivAt
    have hconst_t := hb_t.const_mul (Complex.exp (phase y))
    rw [hev.fderiv_eq, hconst_t.fderiv, expSumH_apply_of_mem lam y b ht]
    have hsingle : scaleOrthantCLM y (Pi.single j 1) = (Real.exp (y j) : ℝ) • Pi.single j 1 := by
      ext k
      simp only [scaleOrthantCLM, ContinuousLinearMap.pi_apply, smul_apply,
        ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs with h
      · subst h; simp
      · simp
    simp only [smul_apply, ContinuousLinearMap.comp_apply, hsingle, map_smul,
      Complex.real_smul, smul_eq_mul, sc, phase]
    push_cast
    ring
  refine hprod.congr_fderiv ?_
  ext v
  have hpi_decomp : (ContinuousLinearMap.pi fun j ↦ (Real.exp (y j) * t j) • projR j) v =
      ∑ j, (v j * (Real.exp (y j) * t j)) • (Pi.single j (1 : ℝ)) := by
    ext k; simp [projR, Pi.single_apply, Finset.sum_apply, mul_comm]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, projR, hpi_decomp,
    _root_.map_sum, map_smul, Complex.real_smul, smul_eq_mul, hHj]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- Coordinate partial derivative of $y \mapsto (e^{\sum_k y^k H_k} b)(t)$ with respect to $y^j$
equals $(H_j e^{\sum_k y^k H_k} b)(t)$ at every $t \in \mathbb{R}_+^N$. -/
theorem fderiv_expSumH_single {N : ℕ} (lam : Fin N → ℝ) (b : Analysis.PosOrthantSmooth N)
    {t : Fin N → ℝ} (ht : t ∈ Analysis.posOrthant N) (y : Fin N → ℝ) (j : Fin N) :
    fderiv ℝ (fun z : Fin N → ℝ ↦ expSumH lam z b t) y (Pi.single j 1) =
      piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ j) (expSumH lam y b) t := by
  rw [(hasFDerivAt_expSumH lam b ht y).fderiv]
  simp [sum_apply, Pi.single_apply]

/-- Directional derivative of $y \mapsto (e^{\sum_k y^k H_k} b)(t)$ along $v \in \mathbb{R}^N$
equals $\left(\sum_{j=1}^N v^j H_j e^{\sum_k y^k H_k} b\right)(t)$ for $t \in \mathbb{R}_+^N$. -/
theorem hasDerivAt_expSumH_line {N : ℕ} (lam : Fin N → ℝ) (b : Analysis.PosOrthantSmooth N)
    {t : Fin N → ℝ} (ht : t ∈ Analysis.posOrthant N) (y v : Fin N → ℝ) :
    HasDerivAt (fun τ : ℝ ↦ expSumH lam (y + τ • v) b t)
      (((∑ j, (v j : ℂ) • piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ j))
        (expSumH lam y b)) t) 0 := by
  have hline : HasDerivAt (fun τ : ℝ ↦ y + τ • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hcomp := (hasFDerivAt_expSumH lam b ht (y + (0 : ℝ) • v)).comp_hasDerivAt 0 hline
  simp only [zero_smul, add_zero] at hcomp
  refine hcomp.congr_deriv ?_
  have hsum_eval : ∀ (f : Fin N → Module.End ℂ (Analysis.PosOrthantSmooth N))
      (g : Analysis.PosOrthantSmooth N),
      (∑ j, f j) g t = ∑ j, f j g t := by
    intro f g
    classical
    induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, LinearMap.add_apply, Analysis.PosOrthantSmooth.add_apply,
        Finset.sum_insert hj, ih]
  rw [hsum_eval]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Complex.real_smul, LinearMap.smul_apply, Analysis.PosOrthantSmooth.smul_apply]

/-- Commutation of `expSumH lam y` with every Cartan generator $H_j$ in $\pi_{\lambda, 1}$. -/
theorem expSumH_comm_hGen {N : ℕ} (lam y : Fin N → ℝ) (j : Fin N) :
    (expSumH lam y).comp (piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ j)) =
      (piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ j)).comp (expSumH lam y) := by
  refine LinearMap.ext fun b ↦ Analysis.PosOrthantSmooth.ext_of_posOrthant fun t ht ↦ ?_
  simp only [LinearMap.comp_apply, piRep_hGen]
  let sc (s : Fin N → ℝ) : Fin N → ℝ := scaleOrthantCLM y s
  have hsc_eq : ∀ s, sc s = fun k ↦ Real.exp (y k) * s k := fun s ↦ scaleOrthantCLM_apply y s
  have hsc_mem : sc t ∈ Analysis.posOrthant N := by
    rw [hsc_eq t]
    exact Analysis.exp_mul_mem_posOrthant y ht
  rw [expSumH_apply_of_mem lam y _ ht, ← hsc_eq t, Analysis.orthantH_apply_of_mem N lam j b hsc_mem,
    Analysis.orthantH_apply_of_mem N lam j _ ht, expSumH_apply_of_mem lam y b ht]
  have hev : (expSumH lam y b : (Fin N → ℝ) → ℂ) =ᶠ[𝓝 t]
      fun s ↦ Complex.exp (Complex.I * ∑ k, (y k : ℂ) * (lam k : ℂ)) * b (sc s) := by
    filter_upwards [(Analysis.isOpen_posOrthant N).mem_nhds ht] with s hs
    rw [expSumH_apply_of_mem lam y b hs, ← hsc_eq s]
  have hb_t : HasFDerivAt (fun s ↦ b (sc s))
      ((fderiv ℝ (b : (Fin N → ℝ) → ℂ) (sc t)).comp (scaleOrthantCLM y)) t :=
    (b.differentiableAt_of_mem hsc_mem).hasFDerivAt.comp t (scaleOrthantCLM y).hasFDerivAt
  have hfd_t := (hb_t.const_mul (Complex.exp (Complex.I * ∑ k, (y k : ℂ) * (lam k : ℂ)))).fderiv
  rw [hev.fderiv_eq, hfd_t, ← hsc_eq t]
  have hsingle : scaleOrthantCLM y (Pi.single j 1) = (Real.exp (y j) : ℝ) • Pi.single j 1 := by
    ext k
    simp only [scaleOrthantCLM, ContinuousLinearMap.pi_apply, smul_apply,
      ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h
    · subst h; simp
    · simp
  have hsc_j : sc t j = Real.exp (y j) * t j := by rw [hsc_eq t]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, hsingle, map_smul,
    Complex.real_smul, smul_eq_mul, hsc_j]
  push_cast
  ring

/-- Conjugation of lowering/coordinate generators by `expSumH`:
$e^{\sum_k y^k H_k} F_j = e^{y^j} F_j e^{\sum_k y^k H_k}$. -/
theorem expSumH_comp_fGen {N : ℕ} (lam y : Fin N → ℝ) (j : Fin N) :
    (expSumH lam y).comp (piRep lam 1 (LieAlgebra.OscillatorLie.fGen ℂ j)) =
      (Real.exp (y j) : ℂ) •
        ((piRep lam 1 (LieAlgebra.OscillatorLie.fGen ℂ j)).comp (expSumH lam y)) := by
  refine LinearMap.ext fun b ↦ Analysis.PosOrthantSmooth.ext_of_posOrthant fun t ht ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, Analysis.PosOrthantSmooth.smul_apply,
    piRep_fGen, expSumH_apply_of_mem lam y _ ht, Analysis.orthantF_apply]
  push_cast
  ring

/-- Explicit action of `expSumH lam y` on the right Whittaker vector `Analysis.psiR N` at
$t \in \mathbb{R}_+^N$. -/
theorem expSumH_psiR_apply_of_mem {N : ℕ} (lam y : Fin N → ℝ) {t : Fin N → ℝ}
    (ht : t ∈ Analysis.posOrthant N) :
    expSumH lam y (Analysis.psiR N) t =
      Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
        Complex.exp (-∑ j, (Real.exp (y j) : ℂ) * (t j : ℂ)) := by
  rw [expSumH_apply_of_mem lam y _ ht,
    Analysis.psiR_apply_of_mem N (Analysis.exp_mul_mem_posOrthant y ht)]
  congr 2
  push_cast
  rfl

/-- Distributional left vector pairing
$\langle \psi_L, b \rangle = \int_{\mathbb{R}_+^N} \overline{\prod_{j=1}^N t_j^{-\mathrm{i}
\lambda_j}}\, b(t)\, d\omega_1(t)$ against `toricDeltaMeasure m 0`. -/
def psiL {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (b : Analysis.PosOrthantSmooth N) : ℂ :=
  ∫ t, starRingEnd ℂ (∏ j, (t j : ℂ) ^ (-Complex.I * (lam j : ℂ))) * b t ∂(toricDeltaMeasure m 0)

/-- Definitional unfolding of `psiL`. -/
theorem psiL_def {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (b : Analysis.PosOrthantSmooth N) :
    psiL m lam b =
      ∫ t, starRingEnd ℂ (∏ j, (t j : ℂ) ^ (-Complex.I * (lam j : ℂ))) * b t
        ∂(toricDeltaMeasure m 0) := by
  rfl

private theorem conj_cpow_neg_I_mul_of_pos {t r : ℝ} (ht : 0 < t) :
    starRingEnd ℂ ((t : ℂ) ^ (-Complex.I * (r : ℂ))) = (t : ℂ) ^ (Complex.I * (r : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
    ← Complex.ofReal_log ht.le, ← Complex.exp_conj]
  congr 1
  simp

/-- Because $t_j > 0$ and $\lambda_j \in \mathbb{R}$ almost everywhere under `toricDeltaMeasure`,
$\overline{\prod_j t_j^{-\mathrm{i}\lambda_j}} = \prod_j t_j^{\mathrm{i}\lambda_j}$, simplifying
`psiL` to $\int_{\mathbb{R}_+^N} (\prod_j t_j^{\mathrm{i}\lambda_j}) b(t)\, d\omega_1(t)$. -/
theorem psiL_eq_integral {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (b : Analysis.PosOrthantSmooth N) :
    psiL m lam b =
      ∫ t, (∏ j, (t j : ℂ) ^ (Complex.I * (lam j : ℂ))) * b t ∂(toricDeltaMeasure m 0) := by
  rw [psiL_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_toricDeltaMeasure m 0] with t ⟨ht_pos, _⟩
  rw [map_prod]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ conj_cpow_neg_I_mul_of_pos (ht_pos j)

private theorem list_prod_orthantF_pow_apply {N : ℕ} (μ : Fin N → ℕ) (l : List (Fin N))
    (b : Analysis.PosOrthantSmooth N) (t : Fin N → ℝ) :
    ((l.map fun j ↦ (Analysis.orthantF N j) ^ (μ j)).prod) b t =
      ((l.map fun j ↦ (t j : ℂ) ^ (μ j)).prod) * b t := by
  induction l with
  | nil => simp
  | cons j tl ih =>
    have hpow : ∀ (k : ℕ) (g : Analysis.PosOrthantSmooth N),
        ((Analysis.orthantF N j) ^ k) g t = (t j : ℂ) ^ k * g t := by
      intro k g
      induction k generalizing g with
      | zero => simp
      | succ k ihk =>
        rw [pow_succ', mul_apply_eq_comp, Analysis.orthantF_apply, ihk,
          pow_succ', mul_assoc]
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [hpow, ih, mul_assoc]

/-- Multiplicative defining equation $\prod_{j=1}^N F_j^{m_j^\alpha} |\psi_L\rangle =
|\psi_L\rangle$ for `psiL`, valid unconditionally for every `b : Analysis.PosOrthantSmooth N` and
$\alpha \in \{1, \ldots, n\}$. -/
theorem psiL_prod_fGen_pow {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    (α : Fin n) (b : Analysis.PosOrthantSmooth N) :
    psiL m lam
      ((((List.finRange N).map fun j ↦
          (piRep lam 1 (LieAlgebra.OscillatorLie.fGen ℂ j)) ^ (m α j)).prod) b) =
      psiL m lam b := by
  rw [psiL_eq_integral, psiL_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [ae_toricDeltaMeasure m 0] with t ⟨_, ht_prod⟩
  simp only [piRep_fGen]
  rw [list_prod_orthantF_pow_apply, ← Fin.prod_univ_def]
  have h1 : (∏ j, (t j : ℂ) ^ (m α j)) = 1 := by
    have hreal := ht_prod α
    rw [Pi.zero_apply, Real.exp_zero] at hreal
    exact_mod_cast hreal
  rw [h1, one_mul]

/-- Pullback of the `psiL` integrand along `orthantExp N` into logarithmic coordinates. -/
private theorem psiL_integrand_orthantExp {N : ℕ} (lam : Fin N → ℝ)
    (b : Analysis.PosOrthantSmooth N) (s : Fin N → ℝ) :
    (∏ j, (orthantExp N s j : ℂ) ^ (Complex.I * (lam j : ℂ))) * b (orthantExp N s) =
      Complex.exp (Complex.I * ∑ j, (s j : ℂ) * (lam j : ℂ)) * b (orthantExp N s) := by
  congr 1
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [orthantExp_apply,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos (s j)).ne'),
    ← Complex.ofReal_log (Real.exp_pos (s j)).le, Real.log_exp]
  ring_nf

/-- Kernel invariance defining equation $\sum_{i=1}^N v^i H_i |\psi_L\rangle = 0$ for `psiL`: for
any $v \in \ker(m)$ and any smooth test vector $b$ whose logarithmic pullback and directional
derivative along $v$ are dominated on `toricLogFiberMeasure m 0`, the pairing
`psiL m lam ((∑ i, v i • H_i) b)` vanishes. -/
theorem psiL_sum_hGen_of_mem_ker {n N : ℕ} (m : Matrix (Fin n) (Fin N) ℕ) (lam : Fin N → ℝ)
    {v : Fin N → ℝ} (hv : v ∈ LinearMap.ker (toricProj m)) (b : Analysis.PosOrthantSmooth N)
    {B : (Fin N → ℝ) → ℝ} (hB_int : Integrable B (toricLogFiberMeasure m 0))
    (hb_int : Integrable
      (fun s ↦ Complex.exp (Complex.I * ∑ j, (s j : ℂ) * (lam j : ℂ)) * b (orthantExp N s))
      (toricLogFiberMeasure m 0))
    (hdom : ∀ s, ∀ τ ∈ Metric.ball (0 : ℝ) 1,
      ‖((∑ i, (v i : ℂ) • piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i)) b)
        (orthantExp N (s + τ • v))‖ ≤ B s) :
    psiL m lam ((∑ i, (v i : ℂ) • piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i)) b) = 0 := by
  let G (s : Fin N → ℝ) : ℂ :=
    Complex.exp (Complex.I * ∑ j, (s j : ℂ) * (lam j : ℂ)) * b (orthantExp N s)
  let DG (s : Fin N → ℝ) : ℂ :=
    Complex.exp (Complex.I * ∑ j, (s j : ℂ) * (lam j : ℂ)) *
      ((∑ i, (v i : ℂ) • piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i)) b) (orthantExp N s)
  have hG_cont : Continuous G := by
    have hb_cont : Continuous (fun s ↦ b (orthantExp N s)) :=
      b.contDiffOn_posOrthant.continuousOn.comp_continuous (continuous_orthantExp N)
        fun s ↦ (Analysis.mem_posOrthant).mpr (orthantExp_pos N s)
    have hsum_cont : Continuous (fun s : Fin N → ℝ ↦ ∑ j, (s j : ℂ) * (lam j : ℂ)) := by fun_prop
    exact (Complex.continuous_exp.comp (continuous_const.mul hsum_cont)).mul hb_cont
  have hDG_cont : Continuous DG := by
    let hb' := ((∑ i, (v i : ℂ) • piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i)) b)
    have hb'_cont : Continuous (fun s ↦ hb' (orthantExp N s)) :=
      hb'.contDiffOn_posOrthant.continuousOn.comp_continuous (continuous_orthantExp N)
        fun s ↦ (Analysis.mem_posOrthant).mpr (orthantExp_pos N s)
    have hsum_cont : Continuous (fun s : Fin N → ℝ ↦ ∑ j, (s j : ℂ) * (lam j : ℂ)) := by fun_prop
    exact (Complex.continuous_exp.comp (continuous_const.mul hsum_cont)).mul hb'_cont
  have hderiv_G (s : Fin N → ℝ) (τ : ℝ) :
      HasDerivAt (fun r : ℝ ↦ G (s + r • v)) (DG (s + τ • v)) τ := by
    let p : Fin N → ℝ := s + τ • v
    have hline : HasDerivAt (fun r : ℝ ↦ r - τ) 1 τ := by
      simpa using (hasDerivAt_id τ).sub_const τ
    have hexp_eq : ∀ r : ℝ, G (s + r • v) =
        Complex.exp (Complex.I * ∑ j, (s j : ℂ) * (lam j : ℂ)) *
          expSumH lam ((r - τ) • v + τ • v) b (orthantExp N s) := by
      intro r
      have hr : (r - τ) • v + τ • v = r • v := by rw [← add_smul, sub_add_cancel]
      rw [hr, expSumH_apply_of_mem lam (r • v) b
        ((Analysis.mem_posOrthant).mpr (orthantExp_pos N s))]
      have hsc : (fun j ↦ Real.exp ((r • v) j) * orthantExp N s j) = orthantExp N (s + r • v) := by
        ext j; simp [orthantExp_apply, Real.exp_add, mul_comm]
      rw [hsc, ← mul_assoc, ← Complex.exp_add]
      change Complex.exp (Complex.I * ∑ j, ((s + r • v) j : ℂ) * (lam j : ℂ)) *
          b (orthantExp N (s + r • v)) = _
      congr 2
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    have h0 := hasDerivAt_expSumH_line lam b
      ((Analysis.mem_posOrthant).mpr (orthantExp_pos N p)) 0 v
    have hshift : ∀ u : ℝ,
        Complex.exp (Complex.I * ∑ j, (s j : ℂ) * (lam j : ℂ)) *
          expSumH lam (u • v + τ • v) b (orthantExp N s) =
        Complex.exp (Complex.I * ∑ j, (p j : ℂ) * (lam j : ℂ)) *
          expSumH lam (0 + u • v) b (orthantExp N p) := by
      intro u
      rw [zero_add,
        expSumH_apply_of_mem lam _ b ((Analysis.mem_posOrthant).mpr (orthantExp_pos N s)),
        expSumH_apply_of_mem lam _ b ((Analysis.mem_posOrthant).mpr (orthantExp_pos N p))]
      have hsc : (fun j ↦ Real.exp ((u • v + τ • v) j) * orthantExp N s j) =
          fun j ↦ Real.exp ((u • v) j) * orthantExp N p j := by
        ext j; simp [p, orthantExp_apply, Real.exp_add]; ring
      rw [hsc, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; ring
    have hline' : HasDerivAt (fun r : ℝ ↦ r - τ) 1 τ := hline
    have h0'' : HasDerivAt (fun u : ℝ ↦ Complex.exp (Complex.I * ∑ j, (p j : ℂ) * (lam j : ℂ)) *
        expSumH lam (0 + u • v) b (orthantExp N p))
        (Complex.exp (Complex.I * ∑ j, (p j : ℂ) * (lam j : ℂ)) *
          (((∑ j, (v j : ℂ) • piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ j))
            (expSumH lam 0 b)) (orthantExp N p))) 0 := h0.const_mul _
    have hcomp0 := HasDerivAt.scomp τ (by simpa [sub_self] using h0'') hline'
    have hcomp := hcomp0.congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by
        simpa [Function.comp_def, zero_add] using (hexp_eq r).trans (hshift (r - τ)))
    simpa [DG, p, expSumH_zero] using hcomp
  have hDG_bound : ∀ᵐ s ∂(toricLogFiberMeasure m 0),
      ∀ τ ∈ Metric.ball (0 : ℝ) 1, ‖DG (s + τ • v)‖ ≤ B s := by
    refine Eventually.of_forall fun s τ hτ ↦ ?_
    have hnorm1 : ‖Complex.exp (Complex.I * ∑ j, ((s + τ • v) j : ℂ) * (lam j : ℂ))‖ = 1 := by
      have hre : (Complex.I * ∑ j, ((s + τ • v) j : ℂ) * (lam j : ℂ)).re = 0 := by
        have hsum_cast : (∑ j, ((s + τ • v) j : ℂ) * (lam j : ℂ)) =
            ((∑ j, (s + τ • v) j * lam j : ℝ) : ℂ) := by push_cast; rfl
        rw [hsum_cast, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, one_mul, sub_self]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [norm_mul, hnorm1, one_mul]
    exact hdom s τ hτ
  have hG_int_shift (τ : ℝ) : Integrable (fun s ↦ G (s + τ • v)) (toricLogFiberMeasure m 0) := by
    have hker_τ : τ • v ∈ LinearMap.ker (toricProj m) := Submodule.smul_mem _ τ hv
    have hmap := map_add_right_toricLogFiberMeasure_of_mem_ker m 0 hker_τ
    have hemb : MeasurableEmbedding (fun s : Fin N → ℝ ↦ s + τ • v) :=
      (Homeomorph.addRight (τ • v)).measurableEmbedding
    change Integrable (G ∘ fun s ↦ s + τ • v) (toricLogFiberMeasure m 0)
    rw [← hemb.integrable_map_iff, hmap]
    exact hb_int
  have hconst (τ : ℝ) :
      ∫ s, G (s + τ • v) ∂(toricLogFiberMeasure m 0) =
        ∫ s, G s ∂(toricLogFiberMeasure m 0) := by
    have hker_τ : τ • v ∈ LinearMap.ker (toricProj m) := Submodule.smul_mem _ τ hv
    have hmap := map_add_right_toricLogFiberMeasure_of_mem_ker m 0 hker_τ
    have hemb : MeasurableEmbedding (fun s : Fin N → ℝ ↦ s + τ • v) :=
      (Homeomorph.addRight (τ • v)).measurableEmbedding
    change ∫ s, G ((fun r ↦ r + τ • v) s) ∂(toricLogFiberMeasure m 0) = _
    rw [← hemb.integral_map, hmap]
  have hint_deriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Eventually.of_forall fun τ ↦ (hG_int_shift τ).aestronglyMeasurable)
    (by simpa using hb_int)
    (by simpa using hDG_cont.aestronglyMeasurable)
    hDG_bound hB_int
    (Eventually.of_forall fun s τ _ ↦ hderiv_G s τ)
  have hzero_deriv : HasDerivAt (fun τ : ℝ ↦ ∫ s, G (s + τ • v) ∂(toricLogFiberMeasure m 0)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (∫ s, G s ∂(toricLogFiberMeasure m 0))).congr_of_eventuallyEq
      (Eventually.of_forall hconst)
  have hint_zero : ∫ s, DG s ∂(toricLogFiberMeasure m 0) = 0 := by
    simpa using hint_deriv.2.unique hzero_deriv
  rw [psiL_eq_integral, integral_toricDeltaMeasure_eq_logFiber]
  have heq : (fun s ↦ (∏ j, (orthantExp N s j : ℂ) ^ (Complex.I * (lam j : ℂ))) *
      ((∑ i, (v i : ℂ) • piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i)) b) (orthantExp N s)) =
      DG := by
    ext s; exact psiL_integrand_orthantExp lam _ s
  rw [heq]
  exact hint_zero

/-- Explicit verification of the kernel defining equation on the Cartan-translated right vector
$b = e^{\sum_j y^j H_j} |\psi_R\rangle$ for all $y \in \mathbb{R}^N$ and $v \in \ker(m)$ under
surjectivity and column positivity of $m$. -/
theorem psiL_sum_hGen_expSumH_psiR {n N : ℕ} {m : Matrix (Fin n) (Fin N) ℕ}
    (hm : Function.Surjective (toricProj m)) (hm_pos : ∀ j, ∃ α, 0 < m α j)
    (lam y : Fin N → ℝ) {v : Fin N → ℝ} (hv : v ∈ LinearMap.ker (toricProj m)) :
    psiL m lam
      ((∑ i, (v i : ℂ) • piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i))
        (expSumH lam y (Analysis.psiR N))) = 0 := by
  let b := expSumH lam y (Analysis.psiR N)
  have hb_eval (s : Fin N → ℝ) :
      ((∑ i, (v i : ℂ) • piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i)) b) (orthantExp N s) =
        Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
          (∑ i, (v i : ℂ) * (-(Real.exp (y i + s i) : ℂ) + Complex.I * (lam i : ℂ))) *
          Complex.exp (-∑ j, (Real.exp (y j + s j) : ℂ)) := by
    have hsum_eval : ∀ (f : Fin N → Module.End ℂ (Analysis.PosOrthantSmooth N)),
        (∑ i, f i) b (orthantExp N s) = ∑ i, f i b (orthantExp N s) := by
      intro f; classical
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp
      | insert i u hi ih =>
        rw [Finset.sum_insert hi, LinearMap.add_apply, Analysis.PosOrthantSmooth.add_apply,
          Finset.sum_insert hi, ih]
    rw [hsum_eval]
    have hterm (i : Fin N) :
        ((v i : ℂ) • piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i)) b (orthantExp N s) =
          (v i : ℂ) * (Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
            (-(Real.exp (y i + s i) : ℂ) + Complex.I * (lam i : ℂ)) *
            Complex.exp (-∑ j, (Real.exp (y j + s j) : ℂ))) := by
      have ht : orthantExp N s ∈ Analysis.posOrthant N :=
        (Analysis.mem_posOrthant).mpr (orthantExp_pos N s)
      have hcomm := LinearMap.congr_fun (expSumH_comm_hGen lam y i) (Analysis.psiR N)
      simp only [LinearMap.smul_apply, Analysis.PosOrthantSmooth.smul_apply]
      congr 1
      change (piRep lam 1 (LieAlgebra.OscillatorLie.hGen ℂ i)
        (expSumH lam y (Analysis.psiR N))) (orthantExp N s) = _
      rw [← LinearMap.comp_apply, ← hcomm, LinearMap.comp_apply,
        expSumH_apply_of_mem lam y _ ht, piRep_hGen,
        Analysis.orthantH_apply_of_mem N lam i (Analysis.psiR N)
          (Analysis.exp_mul_mem_posOrthant y ht),
        ← Analysis.orthantPartial_apply_of_mem N i (Analysis.psiR N)
          (Analysis.exp_mul_mem_posOrthant y ht),
        Analysis.orthantPartial_psiR, Analysis.PosOrthantSmooth.neg_apply,
        Analysis.psiR_apply_of_mem N (Analysis.exp_mul_mem_posOrthant y ht)]
      have hexp_sum : (∑ j, ((Real.exp (y j) * orthantExp N s j : ℝ) : ℂ)) =
          ∑ j, (Real.exp (y j + s j) : ℂ) :=
        Finset.sum_congr rfl fun j _ ↦ by simp [orthantExp_apply, Real.exp_add]
      have hexp_i : ((Real.exp (y i) * orthantExp N s i : ℝ) : ℂ) = (Real.exp (y i + s i) : ℂ) := by
        simp [orthantExp_apply, Real.exp_add]
      rw [hexp_sum, hexp_i]
      ring
    simp_rw [hterm]
    have hlhs :
        (∑ i, (v i : ℂ) * (Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
          (-(Real.exp (y i + s i) : ℂ) + Complex.I * (lam i : ℂ)) *
          Complex.exp (-∑ j, (Real.exp (y j + s j) : ℂ)))) =
        (∑ i, (v i : ℂ) * (Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
          (-(Real.exp (y i + s i) : ℂ) + Complex.I * (lam i : ℂ)))) *
          Complex.exp (-∑ j, (Real.exp (y j + s j) : ℂ)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hlhs]
    refine congrArg (· * Complex.exp (-∑ j, (Real.exp (y j + s j) : ℂ))) ?_
    have hrhs :
        Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
            ∑ i, (v i : ℂ) * (-(Real.exp (y i + s i) : ℂ) + Complex.I * (lam i : ℂ)) =
          ∑ i, (v i : ℂ) * (Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)) *
            (-(Real.exp (y i + s i) : ℂ) + Complex.I * (lam i : ℂ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    exact hrhs.symm
  let z : Fin N → ℝ := fun j ↦ y j - |v j|
  have hbase_int (d : Fin N → ℕ) : Integrable
      (fun s ↦ (∏ j, Real.exp (z j + s j) ^ (d j)) * Real.exp (-∑ j, Real.exp (z j + s j)))
      (toricLogFiberMeasure m 0) := by
    have hint := integrable_log_pow_mul_pow_mul_giventalIntegrand hm hm_pos 0 (toricProj m z) 0 d
    have hmap := map_mul_exp_toricDeltaMeasure m 0 z
    rw [zero_add] at hmap
    rw [← hmap, toricDeltaMeasure_def, Measure.map_map (by fun_prop) (measurable_orthantExp N)]
      at hint
    have hcomp : ((fun t : Fin N → ℝ ↦ fun i ↦ Real.exp (z i) * t i) ∘ orthantExp N) =
        fun s ↦ orthantExp N (z + s) := by
      ext s i; simp [orthantExp_apply, Real.exp_add]
    rw [hcomp] at hint
    have hemb : MeasurableEmbedding (fun s : Fin N → ℝ ↦ orthantExp N (z + s)) :=
      (measurableEmbedding_orthantExp N).comp (Homeomorph.addLeft z).measurableEmbedding
    rw [hemb.integrable_map_iff] at hint
    have hint_real := hint.norm
    refine hint_real.congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_apply]
    simp only [Pi.zero_apply, pow_zero, one_mul, norm_mul, norm_prod, Complex.norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      norm_giventalIntegrand_orthantExp, orthantExp_apply, Pi.add_apply]
  have hb_int : Integrable
      (fun s ↦ Complex.exp (Complex.I * ∑ j, (s j : ℂ) * (lam j : ℂ)) * b (orthantExp N s))
      (toricLogFiberMeasure m 0) := by
    have hint := integrable_giventalIntegrand hm hm_pos lam (toricProj m y)
    have hmap := map_mul_exp_toricDeltaMeasure m 0 y
    rw [zero_add] at hmap
    rw [← hmap, toricDeltaMeasure_def, Measure.map_map (by fun_prop) (measurable_orthantExp N)]
      at hint
    have hcomp : ((fun t : Fin N → ℝ ↦ fun i ↦ Real.exp (y i) * t i) ∘ orthantExp N) =
        fun s ↦ orthantExp N (y + s) := by
      ext s i; simp [orthantExp_apply, Real.exp_add]
    rw [hcomp] at hint
    have hemb : MeasurableEmbedding (fun s : Fin N → ℝ ↦ orthantExp N (y + s)) :=
      (measurableEmbedding_orthantExp N).comp (Homeomorph.addLeft y).measurableEmbedding
    rw [hemb.integrable_map_iff] at hint
    refine hint.congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only [Function.comp_apply]
    have ht : orthantExp N s ∈ Analysis.posOrthant N :=
      (Analysis.mem_posOrthant).mpr (orthantExp_pos N s)
    rw [giventalIntegrand_orthantExp, show b = expSumH lam y (Analysis.psiR N) from rfl,
      expSumH_psiR_apply_of_mem lam y ht]
    have hexp_sum : (∑ j, (Real.exp (y j) * orthantExp N s j : ℂ)) =
        ∑ j, (Real.exp (y j + s j) : ℂ) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [orthantExp_apply, Real.exp_add]
    rw [hexp_sum, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    refine congrArg Complex.exp ?_
    simp only [Pi.add_apply]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring
  let B (s : Fin N → ℝ) : ℝ :=
    (∑ i, |v i| * ((Real.exp (2 * |v i|) * Real.exp (z i + s i)) + |lam i|)) *
      Real.exp (-∑ j, Real.exp (z j + s j))
  have hB_int : Integrable B (toricLogFiberMeasure m 0) := by
    have h0 := hbase_int 0
    have hterm (i : Fin N) : Integrable
        (fun s ↦ (|v i| * (Real.exp (2 * |v i|) * Real.exp (z i + s i) + |lam i|)) *
          Real.exp (-∑ j, Real.exp (z j + s j))) (toricLogFiberMeasure m 0) := by
      have hi := hbase_int (Pi.single i 1)
      have hhi : (fun s : Fin N → ℝ ↦ (|v i| * Real.exp (2 * |v i|)) *
          ((∏ j, Real.exp (z j + s j) ^ ((Pi.single i 1 : Fin N → ℕ) j)) *
            Real.exp (-∑ j, Real.exp (z j + s j))) +
          (|v i| * |lam i|) * Real.exp (-∑ j, Real.exp (z j + s j))) =
          fun s ↦ (|v i| * (Real.exp (2 * |v i|) * Real.exp (z i + s i) + |lam i|)) *
            Real.exp (-∑ j, Real.exp (z j + s j)) := by
        ext s
        have hprod1 : (∏ j, Real.exp (z j + s j) ^ ((Pi.single i 1 : Fin N → ℕ) j)) =
            Real.exp (z i + s i) := by
          rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]
          simp
        rw [hprod1]
        ring
      rw [← hhi]
      exact (hi.const_mul _).add ((h0.congr (Eventually.of_forall fun s ↦ by simp)).const_mul _)
    have hsum_int : ∀ (S : Finset (Fin N)), Integrable
        (fun s ↦ ∑ i ∈ S, (|v i| * (Real.exp (2 * |v i|) * Real.exp (z i + s i) + |lam i|)) *
          Real.exp (-∑ j, Real.exp (z j + s j))) (toricLogFiberMeasure m 0) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert i u hi ih =>
        have hadd : (fun s : Fin N → ℝ ↦ ∑ k ∈ insert i u, (|v k| *
            (Real.exp (2 * |v k|) * Real.exp (z k + s k) + |lam k|)) *
            Real.exp (-∑ j, Real.exp (z j + s j))) =
            fun s ↦ ((|v i| * (Real.exp (2 * |v i|) * Real.exp (z i + s i) + |lam i|)) *
              Real.exp (-∑ j, Real.exp (z j + s j))) +
              ∑ k ∈ u, (|v k| * (Real.exp (2 * |v k|) * Real.exp (z k + s k) + |lam k|)) *
                Real.exp (-∑ j, Real.exp (z j + s j)) := by
          ext s; rw [Finset.sum_insert hi]
        rw [hadd]
        exact (hterm i).add ih
    refine (hsum_int Finset.univ).congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only [B]
    rw [Finset.sum_mul]
  refine psiL_sum_hGen_of_mem_ker m lam hv b hB_int hb_int fun s τ hτ ↦ ?_
  have hτ_lt : |τ| < 1 := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hτ
  rw [hb_eval (s + τ • v)]
  have hnorm1 : ‖Complex.exp (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ))‖ = 1 := by
    have hre : (Complex.I * ∑ j, (y j : ℂ) * (lam j : ℂ)).re = 0 := by
      have hcast : (∑ j, (y j : ℂ) * (lam j : ℂ)) = ((∑ j, y j * lam j : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Complex.norm_exp, hre, Real.exp_zero]
  rw [norm_mul, norm_mul, hnorm1, one_mul]
  have hsum_le :
      ‖∑ i, (v i : ℂ) * (-(Real.exp (y i + (s + τ • v) i) : ℂ) + Complex.I * (lam i : ℂ))‖ ≤
        ∑ i, |v i| * (Real.exp (2 * |v i|) * Real.exp (z i + s i) + |lam i|) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have htri : ‖-(Real.exp (y i + (s + τ • v) i) : ℂ) + Complex.I * (lam i : ℂ)‖ ≤
        Real.exp (y i + (s + τ • v) i) + |lam i| := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
        abs_of_pos (Real.exp_pos _), le_refl]
    refine htri.trans (add_le_add_left ?_ _)
    have harg : y i + (s + τ • v) i ≤ 2 * |v i| + (z i + s i) := by
      simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hτv : τ * v i ≤ |v i| :=
        (le_abs_self _).trans (by
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) hτ_lt.le)
      linarith [neg_abs_le (v i)]
    calc Real.exp (y i + (s + τ • v) i)
        ≤ Real.exp (2 * |v i| + (z i + s i)) := Real.exp_le_exp.mpr harg
      _ = Real.exp (2 * |v i|) * Real.exp (z i + s i) := Real.exp_add _ _
  have hexp_le :
      ‖Complex.exp (-∑ j, (Real.exp (y j + (s + τ • v) j) : ℂ))‖ ≤
        Real.exp (-∑ j, Real.exp (z j + s j)) := by
    have hre : (-∑ j, (Real.exp (y j + (s + τ • v) j) : ℂ)).re =
        -∑ j, Real.exp (y j + (s + τ • v) j) := by
      rw [Complex.neg_re, Complex.re_sum]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re _)
    rw [Complex.norm_exp, hre, Real.exp_le_exp]
    refine neg_le_neg (Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr ?_)
    simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hτv : -|v j| ≤ τ * v j := by
      have : |τ * v j| ≤ |v j| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hτ_lt.le
      linarith [neg_abs_le (τ * v j)]
    linarith
  exact mul_le_mul hsum_le hexp_le (norm_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (by positivity))

end PairingAndVectors

end Papers.arxiv_2112_15013
