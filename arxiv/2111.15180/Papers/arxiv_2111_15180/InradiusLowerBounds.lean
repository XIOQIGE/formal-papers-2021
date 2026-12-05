module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Bourin, Eun-Young Lee,
   "Eigenvalue inequalities for positive block matrices with the inradius of the numerical
   range", arXiv:2111.15180, https://arxiv.org/abs/2111.15180. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15180.NormCharacterization
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import PaperLib.Analysis.Matrix.SchurTriangular

/-!
# Functional-Calculus and Numerical-Range Inradius Lower Bounds

This module formalizes Corollaries 3.6–3.7 and Proposition 3.8 of Section 3 of Jean-Christophe
Bourin and Eun-Young Lee, *Eigenvalue inequalities for positive block matrices with the inradius
of the numerical range* (`arXiv:2111.15180v1`):

1. **Functional-calculus elliptical-width bound** (Corollary 3.6): for any $X \in M_n(\mathbb{C})$
   and nonnegative functions $f, g : [0, \infty) \to [0, \infty)$ with $f(0) = g(0) = 0$ and
   $f(t)g(t) = t^2$,
   $\delta_2(X) \ge \|f(|X|) + g(|X|)\|_\infty - \|f(|X^*|) + g(|X|)\|_\infty$
   (`cfc_ellipticalWidth_ge`, `ellipticalWidth_ge_sub_l2_opNorm_cfc`).
2. **Modulus lower bound on elliptical width and inradius** (Proposition 3.8):
   $\delta_2(X) \ge 2\|X\|_\infty - \||X| + |X^*|\|_\infty$ and
   $\varepsilon(X) \ge \|X\|_\infty - \|(|X| + |X^*|)/2\|_\infty$
   (`ellipticalWidth_ge_two_mul_l2_opNorm_sub`, `numericalRangeInradius_ge_l2_opNorm_sub_half`).
3. **Shifted inradius bound and $2 \times 2$ equality** (Corollary 3.7):
   $\varepsilon(X) \ge \|X - aI\|_\infty - \|(|X - aI| + |X^* - \overline{a}I|)/2\|_\infty$, with
   equality for $X \in M_2(\mathbb{C})$ at $a = \mathrm{Tr}(X)/2$
   (`numericalRangeInradius_ge_sub_l2_opNorm`,
   `fin_two_numericalRangeInradius_eq_sub_l2_opNorm_trace`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open scoped Matrix InnerProductSpace ComplexOrder MatrixOrder

namespace Papers.arxiv_2111_15180

section InradiusBounds

open scoped Matrix.Norms.L2Operator

/-- Spectral application `φ(P)` of a real function `φ : ℝ → ℝ` to a positive semidefinite matrix
`P`, defined via the spectral unitary `hP.isHermitian.eigenvectorUnitary`. -/
@[expose] def posFunc {n : ℕ} (φ : ℝ → ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef) :
    Matrix (Fin n) (Fin n) ℂ :=
  hP.isHermitian.cfc φ

/-- Unfolding lemma for `posFunc`. -/
theorem posFunc_def {n : ℕ} (φ : ℝ → ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef) :
    posFunc φ P hP = hP.isHermitian.cfc φ :=
  rfl

/-- `posFunc φ P hP` agrees with the unital continuous functional calculus `cfc φ P`. -/
@[simp]
theorem posFunc_eq_cfc {n : ℕ} (φ : ℝ → ℝ) (P : Matrix (Fin n) (Fin n) ℂ) (hP : P.PosSemidef) :
    posFunc φ P hP = cfc φ P :=
  (hP.isHermitian.cfc_eq φ).symm

private lemma spectrum_nonneg_of_posSemidef {n : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) : ∀ t ∈ spectrum ℝ P, 0 ≤ t := by
  intro t ht
  rw [hP.isHermitian.spectrum_real_eq_range_eigenvalues] at ht
  rcases ht with ⟨i, rfl⟩
  exact hP.eigenvalues_nonneg i

private lemma continuousOn_spectrum_real {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : R.IsHermitian) (φ : ℝ → ℝ) : ContinuousOn φ (spectrum ℝ R) := by
  have : Finite (spectrum ℝ R) := by
    rw [hR.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_of_discreteTopology

private lemma cfc_conjTranspose_real {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ) (φ : ℝ → ℝ) :
    (cfc φ R)ᴴ = cfc φ R := by
  rw [← Matrix.star_eq_conjTranspose, ← cfc_star]
  rfl

/-- **Corollary 3.6 (continuous functional calculus form)**: for any `X : Matrix (Fin n) (Fin n) ℂ`
and nonnegative functions `f, g : ℝ → ℝ` vanishing at `0` with `f t * g t = t ^ 2` for `t ≥ 0`,
`‖cfc f |X| + cfc g |X|‖ - ‖cfc f |X*| + cfc g |X|‖ ≤ X.ellipticalWidth`. -/
theorem cfc_ellipticalWidth_ge {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    {f g : ℝ → ℝ} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf_nonneg : ∀ t, 0 ≤ t → 0 ≤ f t) (hg_nonneg : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hfg : ∀ t, 0 ≤ t → f t * g t = t ^ 2) :
    ‖cfc f (CFC.sqrt (Xᴴ * X)) + cfc g (CFC.sqrt (Xᴴ * X))‖ -
      ‖cfc f (CFC.sqrt (X * Xᴴ)) + cfc g (CFC.sqrt (Xᴴ * X))‖ ≤
      X.ellipticalWidth := by
  let P : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt (Xᴴ * X)
  let Q : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt (X * Xᴴ)
  let U : Matrix (Fin n) (Fin n) ℂ := PaperLib.Matrix.polarFactor X
  have hP_psd : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hP_herm : P.IsHermitian := hP_psd.isHermitian
  have hQ_herm : Q.IsHermitian := hQ_psd.isHermitian
  have hP_spec : ∀ t ∈ spectrum ℝ P, 0 ≤ t := spectrum_nonneg_of_posSemidef hP_psd
  have hQ_spec : ∀ t ∈ spectrum ℝ Q, 0 ≤ t := spectrum_nonneg_of_posSemidef hQ_psd
  have hUP : U * P = X := PaperLib.Matrix.polarFactor_mul_sqrt_conjTranspose_mul_self X
  have hQU : Q * U = X := PaperLib.Matrix.sqrt_mul_conjTranspose_self_mul_polarFactor X
  have hUhX : Uᴴ * X = P := PaperLib.Matrix.conjTranspose_polarFactor_mul_self_eq_sqrt X
  have hXUh : X * Uᴴ = Q := PaperLib.Matrix.mul_conjTranspose_polarFactor_eq_sqrt X
  let qf : ℝ → ℝ := fun t ↦ if t = 0 then 0 else √(f t) / t
  let qg : ℝ → ℝ := fun t ↦ if t = 0 then 0 else √(g t) / t
  have hsf_facP : cfc (fun t ↦ √(f t)) P = P * cfc qf P := by
    rw [hP_herm.mul_cfc qf]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht0 : t = 0
    · subst ht0; simp [qf, hf0]
    · simp [qf, ht0, mul_div_cancel₀ _ ht0]
  have hsg_facP : cfc (fun t ↦ √(g t)) P = P * cfc qg P := by
    rw [hP_herm.mul_cfc qg]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht0 : t = 0
    · subst ht0; simp [qg, hg0]
    · simp [qg, ht0, mul_div_cancel₀ _ ht0]
  have hsf_facQ : cfc (fun t ↦ √(f t)) Q = cfc qf Q * Q := by
    rw [hQ_herm.cfc_mul qf]
    refine cfc_congr fun t _ ↦ ?_
    by_cases ht0 : t = 0
    · subst ht0; simp [qf, hf0]
    · simp [qf, ht0, div_mul_cancel₀ _ ht0]
  let A : Matrix (Fin n) (Fin n) ℂ := U * cfc (fun t ↦ √(f t)) P
  let B : Matrix (Fin n) (Fin n) ℂ := cfc (fun t ↦ √(g t)) P
  have hAhA : Aᴴ * A = cfc f P := by
    have hAh : Aᴴ = cfc (fun t ↦ √(f t)) P * Uᴴ := by
      simp [A, Matrix.conjTranspose_mul, cfc_conjTranspose_real]
    have hUhUP : (Uᴴ * U) * P = P := by rw [Matrix.mul_assoc, hUP, hUhX]
    have hstep : Uᴴ * U * cfc (fun t ↦ √(f t)) P = cfc (fun t ↦ √(f t)) P := by
      calc
        Uᴴ * U * cfc (fun t ↦ √(f t)) P = Uᴴ * U * (P * cfc qf P) := by rw [hsf_facP]
        _ = (Uᴴ * U * P) * cfc qf P := by simp only [Matrix.mul_assoc]
        _ = P * cfc qf P := by rw [hUhUP]
        _ = cfc (fun t ↦ √(f t)) P := hsf_facP.symm
    calc
      Aᴴ * A = cfc (fun t ↦ √(f t)) P * (Uᴴ * U * cfc (fun t ↦ √(f t)) P) := by
            rw [hAh]; simp only [A, Matrix.mul_assoc]
      _ = cfc (fun t ↦ √(f t)) P * cfc (fun t ↦ √(f t)) P := by rw [hstep]
      _ = cfc (fun t ↦ √(f t) * √(f t)) P :=
            (cfc_mul (fun t ↦ √(f t)) (fun t ↦ √(f t)) P
              (hf := continuousOn_spectrum_real hP_herm _)
              (hg := continuousOn_spectrum_real hP_herm _)).symm
      _ = cfc f P := cfc_congr fun t ht ↦ Real.mul_self_sqrt (hf_nonneg t (hP_spec t ht))
  have hBhB : Bᴴ * B = cfc g P := by
    calc
      Bᴴ * B = cfc (fun t ↦ √(g t)) P * cfc (fun t ↦ √(g t)) P := by
            simp [B, cfc_conjTranspose_real]
      _ = cfc (fun t ↦ √(g t) * √(g t)) P :=
            (cfc_mul (fun t ↦ √(g t)) (fun t ↦ √(g t)) P
              (hf := continuousOn_spectrum_real hP_herm _)
              (hg := continuousOn_spectrum_real hP_herm _)).symm
      _ = cfc g P := cfc_congr fun t ht ↦ Real.mul_self_sqrt (hg_nonneg t (hP_spec t ht))
  have hBBh : B * Bᴴ = cfc g P := by
    have hBh : Bᴴ = cfc (fun t ↦ √(g t)) P := cfc_conjTranspose_real P _
    calc
      B * Bᴴ = (P * cfc qg P) * (P * cfc qg P) := by
            rw [show B = cfc (fun t ↦ √(g t)) P from rfl, hBh, hsg_facP]
      _ = cfc (fun t ↦ √(g t)) P * cfc (fun t ↦ √(g t)) P := by rw [← hsg_facP]
      _ = Bᴴ * B := by simp only [B, hBh]
      _ = cfc g P := hBhB
  have hAAh : A * Aᴴ = cfc f Q := by
    have hcomm : cfc (fun t ↦ √(f t)) Q * U = A :=
      hQ_herm.cfc_mul_eq_mul_cfc hP_herm (hQU.trans hUP.symm) (fun t ↦ √(f t))
    have hQUUh : Q * (U * Uᴴ) = Q := by rw [← Matrix.mul_assoc, hQU, hXUh]
    have hstep : cfc (fun t ↦ √(f t)) Q * (U * Uᴴ) = cfc (fun t ↦ √(f t)) Q := by
      calc
        cfc (fun t ↦ √(f t)) Q * (U * Uᴴ) = (cfc qf Q * Q) * (U * Uᴴ) := by rw [hsf_facQ]
        _ = cfc qf Q * (Q * (U * Uᴴ)) := by simp only [Matrix.mul_assoc]
        _ = cfc qf Q * Q := by rw [hQUUh]
        _ = cfc (fun t ↦ √(f t)) Q := hsf_facQ.symm
    calc
      A * Aᴴ = (cfc (fun t ↦ √(f t)) Q * U) * (cfc (fun t ↦ √(f t)) Q * U)ᴴ := by
            rw [← hcomm]
      _ = (cfc (fun t ↦ √(f t)) Q * (U * Uᴴ)) * cfc (fun t ↦ √(f t)) Q := by
            rw [Matrix.conjTranspose_mul, cfc_conjTranspose_real]; simp only [Matrix.mul_assoc]
      _ = cfc (fun t ↦ √(f t)) Q * cfc (fun t ↦ √(f t)) Q := by rw [hstep]
      _ = cfc (fun t ↦ √(f t) * √(f t)) Q :=
            (cfc_mul (fun t ↦ √(f t)) (fun t ↦ √(f t)) Q
              (hf := continuousOn_spectrum_real hQ_herm _)
              (hg := continuousOn_spectrum_real hQ_herm _)).symm
      _ = cfc f Q := cfc_congr fun t ht ↦ Real.mul_self_sqrt (hf_nonneg t (hQ_spec t ht))
  have hABh : A * Bᴴ = X := by
    have hprod : cfc (fun t ↦ √(f t)) P * cfc (fun t ↦ √(g t)) P = P := by
      rw [← cfc_mul (hf := continuousOn_spectrum_real hP_herm _)
        (hg := continuousOn_spectrum_real hP_herm _)]
      have hcongr : cfc (fun t ↦ √(f t) * √(g t)) P = cfc (id : ℝ → ℝ) P := by
        refine cfc_congr fun t ht ↦ ?_
        have ht0 := hP_spec t ht
        rw [← Real.sqrt_mul (hf_nonneg t ht0), hfg t ht0, Real.sqrt_sq ht0]
        rfl
      rw [hcongr, cfc_id ℝ P]
    calc
      A * Bᴴ = U * (cfc (fun t ↦ √(f t)) P * cfc (fun t ↦ √(g t)) P) := by
            simp [A, B, cfc_conjTranspose_real, Matrix.mul_assoc]
      _ = U * P := by rw [hprod]
      _ = X := hUP
  have hbound := l2_opNorm_conjTranspose_mul_self_add_le A B
  rw [hAhA, hBhB, hAAh, hBBh, hABh] at hbound
  linarith

/-- **Corollary 3.6**: for any `X : Matrix (Fin n) (Fin n) ℂ` and nonnegative functions
`f, g : ℝ → ℝ` vanishing at `0` with `f t * g t = t ^ 2` for `t ≥ 0`,
`‖posFunc f |X| + posFunc g |X|‖ - ‖posFunc f |X*| + posFunc g |X|‖ ≤ X.ellipticalWidth`. -/
theorem ellipticalWidth_ge_sub_l2_opNorm_cfc {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    {f g : ℝ → ℝ} (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf_nonneg : ∀ t, 0 ≤ t → 0 ≤ f t) (hg_nonneg : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hfg : ∀ t, 0 ≤ t → f t * g t = t ^ 2) :
    ‖posFunc f (CFC.sqrt (Xᴴ * X)) (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)) +
        posFunc g (CFC.sqrt (Xᴴ * X)) (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))‖ -
      ‖posFunc f (CFC.sqrt (X * Xᴴ)) (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)) +
        posFunc g (CFC.sqrt (Xᴴ * X)) (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _))‖ ≤
      X.ellipticalWidth := by
  simp only [posFunc_eq_cfc]
  exact cfc_ellipticalWidth_ge X hf0 hg0 hf_nonneg hg_nonneg hfg

private lemma l2_opNorm_sqrt_conjTranspose_mul_self {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    ‖CFC.sqrt (Xᴴ * X)‖ = ‖X‖ := by
  let P : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt (Xᴴ * X)
  have hP_herm : P.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hsq : ‖P‖ ^ 2 = ‖X‖ ^ 2 := by
    calc
      ‖P‖ ^ 2 = ‖P‖ * ‖P‖ := sq _
      _ = ‖Pᴴ * P‖ := (Matrix.l2_opNorm_conjTranspose_mul_self P).symm
      _ = ‖P * P‖ := by rw [hP_herm.eq]
      _ = ‖Xᴴ * X‖ := by
            rw [CFC.sqrt_mul_sqrt_self (Xᴴ * X) (Matrix.posSemidef_conjTranspose_mul_self X).nonneg]
      _ = ‖X‖ * ‖X‖ := Matrix.l2_opNorm_conjTranspose_mul_self X
      _ = ‖X‖ ^ 2 := (sq _).symm
  nlinarith [norm_nonneg P, norm_nonneg X]

/-- **Proposition 3.8**: for every `X : Matrix (Fin n) (Fin n) ℂ`,
`2 * ‖X‖ - ‖CFC.sqrt (Xᴴ * X) + CFC.sqrt (X * Xᴴ)‖ ≤ X.ellipticalWidth`. -/
theorem ellipticalWidth_ge_two_mul_l2_opNorm_sub {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    2 * ‖X‖ - ‖CFC.sqrt (Xᴴ * X) + CFC.sqrt (X * Xᴴ)‖ ≤ X.ellipticalWidth := by
  have h1 := cfc_ellipticalWidth_ge X (f := id) (g := id) rfl rfl
    (fun _ ht ↦ ht) (fun _ ht ↦ ht) (fun t _ ↦ (sq t).symm)
  rw [cfc_id ℝ (CFC.sqrt (Xᴴ * X)), cfc_id ℝ (CFC.sqrt (X * Xᴴ)),
    add_comm (CFC.sqrt (X * Xᴴ)) (CFC.sqrt (Xᴴ * X))] at h1
  have htwo : ‖CFC.sqrt (Xᴴ * X) + CFC.sqrt (Xᴴ * X)‖ = 2 * ‖X‖ := by
    have h2smul : CFC.sqrt (Xᴴ * X) + CFC.sqrt (Xᴴ * X) = (2 : ℝ) • CFC.sqrt (Xᴴ * X) :=
      (two_smul ℝ _).symm
    rw [h2smul, norm_smul, Real.norm_of_nonneg zero_le_two, l2_opNorm_sqrt_conjTranspose_mul_self]
  linarith

/-- **Proposition 3.8 (inradius corollary)**: for every `X : Matrix (Fin n) (Fin n) ℂ`,
`‖X‖ - ‖((1 / 2 : ℝ) : ℂ) • (CFC.sqrt (Xᴴ * X) + CFC.sqrt (X * Xᴴ))‖ ≤ X.numericalRangeInradius`. -/
theorem numericalRangeInradius_ge_l2_opNorm_sub_half {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    ‖X‖ - ‖((1 / 2 : ℝ) : ℂ) • (CFC.sqrt (Xᴴ * X) + CFC.sqrt (X * Xᴴ))‖ ≤
      X.numericalRangeInradius := by
  have h1 := ellipticalWidth_ge_two_mul_l2_opNorm_sub X
  have h2 := Matrix.ellipticalWidth_le_numericalRangeIndiameter X
  rw [Matrix.numericalRangeInradius_def]
  have hhalf : ‖((1 / 2 : ℝ) : ℂ) • (CFC.sqrt (Xᴴ * X) + CFC.sqrt (X * Xᴴ))‖ =
      (1 / 2 : ℝ) * ‖CFC.sqrt (Xᴴ * X) + CFC.sqrt (X * Xᴴ)‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  linarith

/-- **Corollary 3.7**: for every `X : Matrix (Fin n) (Fin n) ℂ` and `a : ℂ`,
`‖X - a • 1‖ - ‖((1 / 2 : ℝ) : ℂ) • (|X - a • 1| + |Xᴴ - star a • 1|)‖ ≤
  X.numericalRangeInradius`. -/
theorem numericalRangeInradius_ge_sub_l2_opNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) :
    ‖X - a • (1 : Matrix (Fin n) (Fin n) ℂ)‖ -
      ‖((1 / 2 : ℝ) : ℂ) •
        (CFC.sqrt ((X - a • 1)ᴴ * (X - a • 1)) +
          CFC.sqrt ((Xᴴ - star a • 1)ᴴ * (Xᴴ - star a • 1)))‖ ≤
      X.numericalRangeInradius := by
  have h1 := numericalRangeInradius_ge_l2_opNorm_sub_half (X - a • (1 : Matrix (Fin n) (Fin n) ℂ))
  have hadj1 : (Xᴴ - star a • (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ = X - a • 1 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_star]
  have hadj2 : Xᴴ - star a • (1 : Matrix (Fin n) (Fin n) ℂ) = (X - a • 1)ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  have hinrad : (X - a • (1 : Matrix (Fin n) (Fin n) ℂ)).numericalRangeInradius =
      X.numericalRangeInradius := by
    rw [Matrix.numericalRangeInradius_def, Matrix.numericalRangeInradius_def,
      show X - a • (1 : Matrix (Fin n) (Fin n) ℂ) = (1 : ℂ) • X + (-a) • 1 by
        rw [one_smul, neg_smul, sub_eq_add_neg],
      Matrix.numericalRangeIndiameter_smul_add_smul_one]
    simp
  rw [hadj1, hadj2]
  rwa [hinrad] at h1

private lemma l2_opNorm_conj_unitary_two {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Uᴴ * M * U‖ = ‖M‖ := by
  have hU_mul' : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hle {V : Matrix (Fin 2) (Fin 2) ℂ} (hV_mul : Vᴴ * V = 1)
      (A : Matrix (Fin 2) (Fin 2) ℂ) : ‖Vᴴ * A * V‖ ≤ ‖A‖ := by
    have hV1 : ‖V‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      have hsq : ‖V.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
          ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
        have hcomp : Vᴴ.toEuclideanLin (V.toEuclideanLin v) = v := by
          ext i; change (Vᴴ *ᵥ (V *ᵥ v.ofLp)) i = v.ofLp i
          rw [Matrix.mulVec_mulVec, hV_mul, Matrix.one_mulVec]
        rw [hcomp]
      change ‖V.toEuclideanLin v‖ ≤ 1 * ‖v‖
      rw [one_mul]; nlinarith [norm_nonneg (V.toEuclideanLin v), norm_nonneg v]
    have hVh1 : ‖Vᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
    calc ‖Vᴴ * A * V‖ ≤ (‖Vᴴ‖ * ‖A‖) * ‖V‖ :=
          (Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ (1 * ‖A‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hVh1 (norm_nonneg _)) hV1
            (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
      _ = ‖A‖ := by ring
  refine le_antisymm (hle hU_mul' M) ?_
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hUh_mul : (Uᴴ)ᴴ * Uᴴ = 1 := by rwa [Matrix.conjTranspose_conjTranspose]
  have hM : M = (Uᴴ)ᴴ * (Uᴴ * M * U) * Uᴴ := by
    rw [Matrix.conjTranspose_conjTranspose]
    calc M = (U * Uᴴ) * M * (U * Uᴴ) := by rw [hUUh, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * M * U) * Uᴴ := by simp only [Matrix.mul_assoc]
  conv_lhs => rw [hM]
  exact hle hUh_mul (Uᴴ * M * U)

private lemma exists_mem_unitaryGroup_conj_fin_two_zero_diag
    (T₀ : Matrix (Fin 2) (Fin 2) ℂ) (htri : T₀ 1 0 = 0) (htr : T₀.trace = 0) :
    ∃ W ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ x y : ℂ, Wᴴ * T₀ * W = !![0, y; x, 0] := by
  let d : ℂ := T₀ 0 0
  let γ : ℂ := T₀ 0 1
  have h11 : T₀ 1 1 = -d := by
    have ht : T₀ 0 0 + T₀ 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr
    exact eq_neg_of_add_eq_zero_right ht
  have hT0 : T₀ = !![d, γ; 0, -d] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [d, γ, htri, h11]
  by_cases hd : d = 0
  · refine ⟨1, Submonoid.one_mem _, 0, γ, ?_⟩
    rw [hT0, hd, neg_zero]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
    let g : ℝ := 2 * ‖d‖
    have hg_pos : 0 < g := by positivity
    let α : ℝ := √(‖γ‖ ^ 2 + g ^ 2)
    have hα_sq : α ^ 2 = ‖γ‖ ^ 2 + g ^ 2 := Real.sq_sqrt (by positivity)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
    have hγ_le_α : ‖γ‖ ≤ α := by
      have hsq : ‖γ‖ ^ 2 ≤ α ^ 2 := by linarith [sq_nonneg g]
      nlinarith [norm_nonneg γ, hα_pos]
    let a₀ : ℝ := √((α + ‖γ‖) / (2 * α))
    let a₁ : ℝ := √((α - ‖γ‖) / (2 * α))
    have ha₀_sq : a₀ ^ 2 = (α + ‖γ‖) / (2 * α) := Real.sq_sqrt (by positivity)
    have ha₁_sq : a₁ ^ 2 = (α - ‖γ‖) / (2 * α) :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hγ_le_α) (by positivity))
    have ha_sum : a₀ ^ 2 + a₁ ^ 2 = 1 := by
      rw [ha₀_sq, ha₁_sq]; field_simp [hα_pos.ne']; ring
    have ha_diff : a₀ ^ 2 - a₁ ^ 2 = ‖γ‖ / α := by
      rw [ha₀_sq, ha₁_sq]; field_simp [hα_pos.ne']; ring
    have ha_prod : a₀ * a₁ = ‖d‖ / α := by
      have hmul : (a₀ * a₁) ^ 2 = (‖d‖ / α) ^ 2 := by
        calc
          (a₀ * a₁) ^ 2 = a₀ ^ 2 * a₁ ^ 2 := mul_pow _ _ _
          _ = ((α + ‖γ‖) / (2 * α)) * ((α - ‖γ‖) / (2 * α)) := by rw [ha₀_sq, ha₁_sq]
          _ = (α ^ 2 - ‖γ‖ ^ 2) / (4 * α ^ 2) := by ring
          _ = g ^ 2 / (4 * α ^ 2) := by rw [hα_sq]; ring
          _ = (‖d‖ / α) ^ 2 := by dsimp only [g]; ring
      exact (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (div_nonneg hd_pos.le hα_pos.le)).mp hmul
    let ω : ℂ := if γ = 0 then 1 else -(d * (‖γ‖ : ℂ)) / (γ * (‖d‖ : ℂ))
    have hω_norm : ‖ω‖ = 1 := by
      dsimp only [ω]; split_ifs with hγ0
      · simp
      · rw [norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (norm_nonneg _), mul_comm ‖d‖]
        exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr hγ0) hd_pos.ne')
    have hω_mul : star ω * ω = 1 := by
      rw [RCLike.star_def, Complex.conj_mul', hω_norm]; simp
    have hωγ : ω * γ = -(d * ((‖γ‖ : ℂ) / (‖d‖ : ℂ))) := by
      dsimp only [ω]; split_ifs with hγ0
      · simp [hγ0]
      · have hd0 : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
        field_simp [hγ0, hd0]
    let W : Matrix (Fin 2) (Fin 2) ℂ :=
      !![(a₀ : ℂ), -(star ω * (a₁ : ℂ)); ω * (a₁ : ℂ), (a₀ : ℂ)]
    have hW_mem : W ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      have hdiag1 : (a₀ : ℂ) * (a₀ : ℂ) + (starRingEnd ℂ ω * (a₁ : ℂ)) * (ω * (a₁ : ℂ)) = 1 := by
        calc
          (a₀ : ℂ) * (a₀ : ℂ) + (starRingEnd ℂ ω * (a₁ : ℂ)) * (ω * (a₁ : ℂ))
            = (starRingEnd ℂ ω * ω) * ((a₁ : ℂ) ^ 2) + (a₀ : ℂ) ^ 2 := by ring
          _ = 1 * ((a₁ : ℂ) ^ 2) + (a₀ : ℂ) ^ 2 := by
                have h1 : starRingEnd ℂ ω * ω = 1 := hω_mul
                rw [h1]
          _ = ((a₀ ^ 2 + a₁ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          _ = 1 := by rw [ha_sum, Complex.ofReal_one]
      have hdiag2 : (ω * (a₁ : ℂ)) * (starRingEnd ℂ ω * (a₁ : ℂ)) + (a₀ : ℂ) * (a₀ : ℂ) = 1 := by
        calc
          (ω * (a₁ : ℂ)) * (starRingEnd ℂ ω * (a₁ : ℂ)) + (a₀ : ℂ) * (a₀ : ℂ)
            = (starRingEnd ℂ ω * ω) * ((a₁ : ℂ) ^ 2) + (a₀ : ℂ) ^ 2 := by ring
          _ = 1 * ((a₁ : ℂ) ^ 2) + (a₀ : ℂ) ^ 2 := by
                have h1 : starRingEnd ℂ ω * ω = 1 := hω_mul
                rw [h1]
          _ = ((a₀ ^ 2 + a₁ ^ 2 : ℝ) : ℂ) := by push_cast; ring
          _ = 1 := by rw [ha_sum, Complex.ofReal_one]
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [W, Matrix.mul_apply, Fin.sum_univ_two, hdiag1, hdiag2]
      all_goals ring
    have h00 : (Wᴴ * T₀ * W) 0 0 = 0 := by
      have hexp : (Wᴴ * T₀ * W) 0 0 =
          ((a₀ ^ 2 - a₁ ^ 2 : ℝ) : ℂ) * d + ((a₀ * a₁ : ℝ) : ℂ) * (ω * γ) := by
        suffices (a₀ : ℂ) * d * (a₀ : ℂ) +
              ((a₀ : ℂ) * γ + -(starRingEnd ℂ ω * (a₁ : ℂ) * d)) * (ω * (a₁ : ℂ)) =
            ((a₀ : ℂ) ^ 2 - (a₁ : ℂ) ^ 2) * d + (a₀ : ℂ) * (a₁ : ℂ) * (ω * γ) by
          simpa [W, hT0, Matrix.mul_apply, Fin.sum_univ_two] using this
        calc
          (a₀ : ℂ) * d * (a₀ : ℂ) +
              ((a₀ : ℂ) * γ + -(starRingEnd ℂ ω * (a₁ : ℂ) * d)) * (ω * (a₁ : ℂ))
            = ((a₀ : ℂ) ^ 2 - (starRingEnd ℂ ω * ω) * (a₁ : ℂ) ^ 2) * d +
                (a₀ : ℂ) * (a₁ : ℂ) * (ω * γ) := by ring
          _ = ((a₀ : ℂ) ^ 2 - 1 * (a₁ : ℂ) ^ 2) * d +
                (a₀ : ℂ) * (a₁ : ℂ) * (ω * γ) := by
                rw [show starRingEnd ℂ ω * ω = 1 from hω_mul]
          _ = ((a₀ : ℂ) ^ 2 - (a₁ : ℂ) ^ 2) * d + (a₀ : ℂ) * (a₁ : ℂ) * (ω * γ) := by ring
      rw [hexp, ha_diff, ha_prod, hωγ]
      have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
      have hd0 : (‖d‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
      push_cast; field_simp [hα0, hd0]; ring
    have h11' : (Wᴴ * T₀ * W) 1 1 = 0 := by
      have htrW : (Wᴴ * T₀ * W).trace = 0 := by
        have hWW : W * Wᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW_mem
        rw [Matrix.trace_mul_cycle, hWW, Matrix.one_mul, htr]
      have ht : (Wᴴ * T₀ * W) 0 0 + (Wᴴ * T₀ * W) 1 1 = 0 := by
        simpa [Matrix.trace, Fin.sum_univ_two] using htrW
      rw [h00, zero_add] at ht; exact ht
    refine ⟨W, hW_mem, (Wᴴ * T₀ * W) 1 0, (Wᴴ * T₀ * W) 0 1, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h11']

private lemma cfc_sqrt_conj_unitary {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ}
    (hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ) (P : Matrix (Fin n) (Fin n) ℂ)
    (hP : P.PosSemidef) :
    CFC.sqrt (V * P * Vᴴ) = V * CFC.sqrt P * Vᴴ := by
  have hV_left : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  refine CFC.sqrt_unique ?_ ?_
  · calc
      (V * CFC.sqrt P * Vᴴ) * (V * CFC.sqrt P * Vᴴ)
        = V * CFC.sqrt P * (Vᴴ * V) * CFC.sqrt P * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (CFC.sqrt P * CFC.sqrt P) * Vᴴ := by
            rw [hV_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * P * Vᴴ := by rw [CFC.sqrt_mul_sqrt_self P hP.nonneg]
  · exact ((Matrix.nonneg_iff_posSemidef.mp
      (CFC.sqrt_nonneg P)).mul_mul_conjTranspose_same V).nonneg

private lemma cfc_sqrt_diagonal_ofReal_nonneg {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal (fun i ↦ (d i : ℂ))) =
      Matrix.diagonal (fun i ↦ (√(d i) : ℂ)) := by
  refine CFC.sqrt_unique ?_ ?_
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hd i)]
  · exact (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by
      exact_mod_cast Real.sqrt_nonneg (d i)).nonneg

/-- **Corollary 3.7 (equality for `2 × 2` matrices at `τ = Tr(X)/2`)**: for every
`X : Matrix (Fin 2) (Fin 2) ℂ`, with `τ = X.trace / 2`,
`X.numericalRangeInradius =
  ‖X - τ • 1‖ - ‖((1 / 2 : ℝ) : ℂ) • (|X - τ • 1| + |Xᴴ - star τ • 1|)‖`. -/
theorem fin_two_numericalRangeInradius_eq_sub_l2_opNorm_trace (X : Matrix (Fin 2) (Fin 2) ℂ) :
    let τ : ℂ := X.trace / 2
    X.numericalRangeInradius =
      ‖X - τ • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ -
        ‖((1 / 2 : ℝ) : ℂ) •
          (CFC.sqrt ((X - τ • 1)ᴴ * (X - τ • 1)) +
            CFC.sqrt ((Xᴴ - star τ • 1)ᴴ * (Xᴴ - star τ • 1)))‖ := by
  intro τ
  obtain ⟨U₁, hU₁, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular X
  let T₀ : Matrix (Fin 2) (Fin 2) ℂ := star U₁ * (X - τ • 1) * U₁
  have hU₁_left : U₁ᴴ * U₁ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU₁
  have hT₀_tri : T₀ 1 0 = 0 := by
    have h1 : (star U₁ * X * U₁) 1 0 = 0 := htri (by decide)
    have h2 : T₀ = star U₁ * X * U₁ - τ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      simp [T₀, Matrix.sub_mul, Matrix.mul_sub, Matrix.star_eq_conjTranspose, hU₁_left]
    rw [h2]; simp [h1]
  have hT₀_tr : T₀.trace = 0 := by
    have hU₁_right : U₁ * U₁ᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU₁
    rw [show T₀ = U₁ᴴ * (X - τ • 1) * U₁ by simp [T₀, Matrix.star_eq_conjTranspose],
      Matrix.trace_mul_cycle, hU₁_right, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin]
    dsimp only [τ]; norm_num
  obtain ⟨W, hW, x, y, hWTW⟩ := exists_mem_unitaryGroup_conj_fin_two_zero_diag T₀ hT₀_tri hT₀_tr
  let V : Matrix (Fin 2) (Fin 2) ℂ := U₁ * W
  have hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := Submonoid.mul_mem _ hU₁ hW
  have hV_left : Vᴴ * V = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hV_right : V * Vᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  let Y : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), y; x, 0]
  have hVY : Vᴴ * (X - τ • 1) * V = Y := by
    calc
      Vᴴ * (X - τ • 1) * V = Wᴴ * (star U₁ * (X - τ • 1) * U₁) * W := by
            simp [V, Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
      _ = Y := hWTW
  have hVX : Vᴴ * X * V = !![τ, y; x, τ] := by
    have h1 : Vᴴ * X * V = Vᴴ * (X - τ • 1) * V + τ • 1 := by
      simp [Matrix.sub_mul, Matrix.mul_sub, hV_left]
    rw [h1, hVY]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y]
  have hLHS : X.numericalRangeInradius = |‖x‖ - ‖y‖| / 2 := by
    rw [Matrix.numericalRangeInradius_def,
      ← Matrix.numericalRangeIndiameter_conjTranspose_mul_mul_unitary hV X, hVX,
      ← Matrix.numericalRangeInradius_def, Matrix.numericalRangeInradius_fin_two_const_diag]
  have hXY_eq : X - τ • (1 : Matrix (Fin 2) (Fin 2) ℂ) = V * Y * Vᴴ := by
    calc
      X - τ • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        = (V * Vᴴ) * (X - τ • 1) * (V * Vᴴ) := by rw [hV_right, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᴴ * (X - τ • 1) * V) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Y * Vᴴ := by rw [hVY]
  have hnorm1 : ‖X - τ • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = ‖Y‖ := by
    rw [← l2_opNorm_conj_unitary_two hV, hVY]
  have hY_gram1 : Yᴴ * Y = Matrix.diagonal (fun i : Fin 2 ↦ ((![‖x‖ ^ 2, ‖y‖ ^ 2] i : ℝ) : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        RCLike.star_def, Complex.conj_mul']
  have hY_gram2 : Y * Yᴴ = Matrix.diagonal (fun i : Fin 2 ↦ ((![‖y‖ ^ 2, ‖x‖ ^ 2] i : ℝ) : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsqrt1 : CFC.sqrt (Yᴴ * Y) =
      Matrix.diagonal (fun i : Fin 2 ↦ ((![‖x‖, ‖y‖] i : ℝ) : ℂ)) := by
    rw [hY_gram1, cfc_sqrt_diagonal_ofReal_nonneg _ (fun i ↦ by fin_cases i <;> exact sq_nonneg _)]
    congr 1; funext i; fin_cases i <;> simp [Real.sqrt_sq (norm_nonneg _)]
  have hsqrt2 : CFC.sqrt (Y * Yᴴ) =
      Matrix.diagonal (fun i : Fin 2 ↦ ((![‖y‖, ‖x‖] i : ℝ) : ℂ)) := by
    rw [hY_gram2, cfc_sqrt_diagonal_ofReal_nonneg _ (fun i ↦ by fin_cases i <;> exact sq_nonneg _)]
    congr 1; funext i; fin_cases i <;> simp [Real.sqrt_sq (norm_nonneg _)]
  have hconj_gram1 : (X - τ • 1)ᴴ * (X - τ • 1) = V * (Yᴴ * Y) * Vᴴ := by
    calc
      (X - τ • 1)ᴴ * (X - τ • 1) = (V * Y * Vᴴ)ᴴ * (V * Y * Vᴴ) := by rw [hXY_eq]
      _ = (V * Yᴴ * Vᴴ) * (V * Y * Vᴴ) := by
            rw [Matrix.conjTranspose_mul (V * Y) Vᴴ, Matrix.conjTranspose_mul V Y,
              Matrix.conjTranspose_conjTranspose V]
            simp only [Matrix.mul_assoc]
      _ = V * (Yᴴ * (Vᴴ * V) * Y) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Yᴴ * Y) * Vᴴ := by rw [hV_left, Matrix.mul_one]
  have hconj_gram2 : (Xᴴ - star τ • 1)ᴴ * (Xᴴ - star τ • 1) = V * (Y * Yᴴ) * Vᴴ := by
    have hadj1 : (Xᴴ - star τ • (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ = X - τ • 1 := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_star]
    have hadj2 : Xᴴ - star τ • (1 : Matrix (Fin 2) (Fin 2) ℂ) = (X - τ • 1)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    calc
      (Xᴴ - star τ • 1)ᴴ * (Xᴴ - star τ • 1) = (X - τ • 1) * (X - τ • 1)ᴴ := by
            rw [hadj1, hadj2]
      _ = (V * Y * Vᴴ) * (V * Y * Vᴴ)ᴴ := by rw [hXY_eq]
      _ = (V * Y * Vᴴ) * (V * Yᴴ * Vᴴ) := by
            rw [Matrix.conjTranspose_mul (V * Y) Vᴴ, Matrix.conjTranspose_mul V Y,
              Matrix.conjTranspose_conjTranspose V]
            simp only [Matrix.mul_assoc]
      _ = V * (Y * (Vᴴ * V) * Yᴴ) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Y * Yᴴ) * Vᴴ := by rw [hV_left, Matrix.mul_one]
  have hsum_norm : ‖CFC.sqrt ((X - τ • 1)ᴴ * (X - τ • 1)) +
      CFC.sqrt ((Xᴴ - star τ • 1)ᴴ * (Xᴴ - star τ • 1))‖ = ‖x‖ + ‖y‖ := by
    rw [hconj_gram1, hconj_gram2,
      cfc_sqrt_conj_unitary hV _ (Matrix.posSemidef_conjTranspose_mul_self Y),
      cfc_sqrt_conj_unitary hV _ (Matrix.posSemidef_self_mul_conjTranspose Y)]
    have hsum_conj : V * CFC.sqrt (Yᴴ * Y) * Vᴴ + V * CFC.sqrt (Y * Yᴴ) * Vᴴ =
        (Vᴴ)ᴴ * (CFC.sqrt (Yᴴ * Y) + CFC.sqrt (Y * Yᴴ)) * Vᴴ := by
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul]
    rw [hsum_conj,
      l2_opNorm_conj_unitary_two
        (by rw [← Matrix.star_eq_conjTranspose]; exact Unitary.star_mem hV),
      hsqrt1, hsqrt2]
    have hdiag_sum : Matrix.diagonal (fun i : Fin 2 ↦ ((![‖x‖, ‖y‖] i : ℝ) : ℂ)) +
        Matrix.diagonal (fun i : Fin 2 ↦ ((![‖y‖, ‖x‖] i : ℝ) : ℂ)) =
        Matrix.diagonal (fun _ : Fin 2 ↦ ((‖x‖ + ‖y‖ : ℝ) : ℂ)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
    rw [hdiag_sum, Matrix.l2_opNorm_diagonal]
    have hc : ‖((‖x‖ + ‖y‖ : ℝ) : ℂ)‖ = ‖x‖ + ‖y‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ hc.le) ?_
    calc
      ‖x‖ + ‖y‖ = ‖((‖x‖ + ‖y‖ : ℝ) : ℂ)‖ := hc.symm
      _ ≤ ‖fun _ : Fin 2 ↦ ((‖x‖ + ‖y‖ : ℝ) : ℂ)‖ :=
            norm_le_pi_norm (fun _ : Fin 2 ↦ ((‖x‖ + ‖y‖ : ℝ) : ℂ)) 0
  have hY_norm : ‖Y‖ = max ‖x‖ ‖y‖ := by
    have hsq : ‖Y‖ ^ 2 = (max ‖x‖ ‖y‖) ^ 2 := by
      calc
        ‖Y‖ ^ 2 = ‖Y‖ * ‖Y‖ := sq _
        _ = ‖Yᴴ * Y‖ := (Matrix.l2_opNorm_conjTranspose_mul_self Y).symm
        _ = ‖Matrix.diagonal (fun i : Fin 2 ↦ ((![‖x‖ ^ 2, ‖y‖ ^ 2] i : ℝ) : ℂ))‖ := by
              rw [hY_gram1]
        _ = max (‖x‖ ^ 2) (‖y‖ ^ 2) := by
              rw [Matrix.l2_opNorm_diagonal]
              refine le_antisymm ?_ ?_
              · rw [pi_norm_le_iff_of_nonneg (by positivity)]
                intro i; fin_cases i <;> simp
              · refine max_le ?_ ?_
                · have h0 := norm_le_pi_norm (fun i : Fin 2 ↦ ((![‖x‖ ^ 2, ‖y‖ ^ 2] i : ℝ) : ℂ)) 0
                  simpa [Real.norm_of_nonneg (sq_nonneg _)] using h0
                · have h1 := norm_le_pi_norm (fun i : Fin 2 ↦ ((![‖x‖ ^ 2, ‖y‖ ^ 2] i : ℝ) : ℂ)) 1
                  simpa [Real.norm_of_nonneg (sq_nonneg _)] using h1
        _ = (max ‖x‖ ‖y‖) ^ 2 := by
              rcases le_total ‖x‖ ‖y‖ with h | h
              · rw [max_eq_right h, max_eq_right (sq_le_sq.mpr (by
                  rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y)]))]
              · rw [max_eq_left h, max_eq_left (sq_le_sq.mpr (by
                  rwa [abs_of_nonneg (norm_nonneg x), abs_of_nonneg (norm_nonneg y)]))]
    nlinarith [norm_nonneg Y, le_max_of_le_left (b := ‖x‖) (c := ‖y‖) (norm_nonneg x)]
  have hhalf : ‖((1 / 2 : ℝ) : ℂ) •
      (CFC.sqrt ((X - τ • 1)ᴴ * (X - τ • 1)) +
        CFC.sqrt ((Xᴴ - star τ • 1)ᴴ * (Xᴴ - star τ • 1)))‖ = (‖x‖ + ‖y‖) / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hsum_norm]; ring
  rw [hLHS, hnorm1, hY_norm, hhalf]
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

end InradiusBounds

end Papers.arxiv_2111_15180
