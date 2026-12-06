module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaik Basheeruddin Shah, Vijay Kumar
   Chakka, Arikatla Satyanarayana Reddy, "Orthogonal and Non-Orthogonal Signal Representations
   Using New Transformation Matrices Having NPM Structure", arXiv:2107.06173 (v1),
   https://arxiv.org/abs/2107.06173, DOI: https://doi.org/10.1109/TSP.2020.2971936. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2107_06173.Defs
public import Papers.arxiv_2107_06173.PeriodDictionaries
import Papers.arxiv_2107_06173.ConjugatePairSums
import Papers.arxiv_2107_06173.DictBasisEquiv

/-!
# Weighted Minimum-Norm Period Estimation and Real Bridge

Formalizes the weighted $\ell_2$-norm period-estimation optimization of Section VIII-B of
Shah–Chakka–Reddy (`arXiv:2107.06173v1`): diagonal weight matrix $\mathbf{T} =
\mathrm{diag}(f(p_J))$, Hermitian positive definiteness of $\mathbf{F}\mathbf{T}^{-2}
\mathbf{F}^H$, the closed-form minimizer $\hat{\mathbf{b}} = \mathbf{T}^{-2}\mathbf{F}^H
(\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H)^{-1}\mathbf{x}$, Pythagorean decomposition and
variational optimality (`IsLeast`) with uniqueness across all five dictionaries, purely real
entries of the RPT/CCPT dictionaries, and the exact bridge to
`PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm`.

## Main declarations

* `Papers.arxiv_2107_06173.periodColWeight`, `periodWeightMatrix`,
  `periodWeightInvSqMatrix`, `periodWeightInvSqMatrixR`: period-indexed weights and diagonal
  matrices $\mathbf{T}$ and $\mathbf{T}^{-2}$.
* `Papers.arxiv_2107_06173.posDef_mul_periodWeightInvSq_mul_conjTranspose`,
  `isUnit_mul_periodWeightInvSq_mul_conjTranspose`: Hermitian positive definiteness and
  invertibility of $\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H$.
* `Papers.arxiv_2107_06173.weightedMinNormCoeff`, `mulVec_weightedMinNormCoeff`,
  `weightedNormSq_eq_add_of_mulVec_eq`, `isLeast_weightedMinNormCoeff`,
  `eq_weightedMinNormCoeff_iff`, `weightedMinNorm_dictionaries`: closed-form solution and
  variational optimality.
* `Papers.arxiv_2107_06173.rptPeriodDict_im_eq_zero`, `ccpt1PeriodDict_im_eq_zero`,
  `ccpt2PeriodDict_im_eq_zero`, `occptPeriodDict_im_eq_zero`,
  `weightedMinNormCoeff_eq_ofReal_weightedMinNormSol`,
  `isLeast_weightedNormSq_re_weightedMinNormCoeff`: real dictionary bridge to
  `Matrix.weightedMinNormSol` and `Matrix.weightedMinNormSolPinv`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2107.06173v1`): Section VIII-B
  (lines 1950–1964).
-/

public section

namespace Papers.arxiv_2107_06173

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### Part 3: Weighted least-norm closed form -/

/-- Period weight $f(p_J)$ attached to column $J$ of a period-set dictionary. -/
def periodColWeight (S : Finset ℕ) (f : ℕ → ℝ) (J : Fin (periodSumTotient S)) : ℝ :=
  f (periodEmb S ((periodIndexEquiv S).symm J).1)

theorem periodColWeight_def (S : Finset ℕ) (f : ℕ → ℝ) (J : Fin (periodSumTotient S)) :
    periodColWeight S f J = f (periodEmb S ((periodIndexEquiv S).symm J).1) := by rfl

@[simp]
theorem periodColWeight_apply_equiv (S : Finset ℕ) (f : ℕ → ℝ) (i : Fin S.card)
    (j : Fin (periodEmb S i).totient) :
    periodColWeight S f (periodIndexEquiv S ⟨i, j⟩) = f (periodEmb S i) := by
  rw [periodColWeight_def, Equiv.symm_apply_apply]

theorem periodColWeight_pos {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ S, 0 < f p)
    (J : Fin (periodSumTotient S)) : 0 < periodColWeight S f J :=
  hf _ (periodEmb_mem S _)

/-- Diagonal weight matrix $\mathbf{T} = \mathrm{diag}(f(p_J))$ over $\mathbb{C}$. -/
def periodWeightMatrix (S : Finset ℕ) (f : ℕ → ℝ) :
    Matrix (Fin (periodSumTotient S)) (Fin (periodSumTotient S)) ℂ :=
  Matrix.diagonal (fun J ↦ (periodColWeight S f J : ℂ))

theorem periodWeightMatrix_def (S : Finset ℕ) (f : ℕ → ℝ) :
    periodWeightMatrix S f = Matrix.diagonal (fun J ↦ (periodColWeight S f J : ℂ)) := by rfl

@[simp]
theorem periodWeightMatrix_apply (S : Finset ℕ) (f : ℕ → ℝ)
    (J₁ J₂ : Fin (periodSumTotient S)) :
    periodWeightMatrix S f J₁ J₂ = if J₁ = J₂ then (periodColWeight S f J₁ : ℂ) else 0 := by
  rw [periodWeightMatrix_def, Matrix.diagonal_apply]

/-- Inverse-square diagonal weight matrix $\mathbf{T}^{-2} = \mathrm{diag}(f(p_J)^{-2})$ over
$\mathbb{C}$. -/
noncomputable def periodWeightInvSqMatrix (S : Finset ℕ) (f : ℕ → ℝ) :
    Matrix (Fin (periodSumTotient S)) (Fin (periodSumTotient S)) ℂ :=
  Matrix.diagonal (fun J ↦ ((((periodColWeight S f J) ^ 2)⁻¹ : ℝ) : ℂ))

theorem periodWeightInvSqMatrix_def (S : Finset ℕ) (f : ℕ → ℝ) :
    periodWeightInvSqMatrix S f =
      Matrix.diagonal (fun J ↦ ((((periodColWeight S f J) ^ 2)⁻¹ : ℝ) : ℂ)) := by rfl

@[simp]
theorem periodWeightInvSqMatrix_apply (S : Finset ℕ) (f : ℕ → ℝ)
    (J₁ J₂ : Fin (periodSumTotient S)) :
    periodWeightInvSqMatrix S f J₁ J₂ =
      if J₁ = J₂ then ((((periodColWeight S f J₁) ^ 2)⁻¹ : ℝ) : ℂ) else 0 := by
  rw [periodWeightInvSqMatrix_def, Matrix.diagonal_apply]

/-- Inverse-square diagonal weight matrix $\mathbf{T}^{-2}$ over $\mathbb{R}$. -/
noncomputable def periodWeightInvSqMatrixR (S : Finset ℕ) (f : ℕ → ℝ) :
    Matrix (Fin (periodSumTotient S)) (Fin (periodSumTotient S)) ℝ :=
  Matrix.diagonal (fun J ↦ ((periodColWeight S f J) ^ 2)⁻¹)

theorem periodWeightInvSqMatrixR_def (S : Finset ℕ) (f : ℕ → ℝ) :
    periodWeightInvSqMatrixR S f =
      Matrix.diagonal (fun J ↦ ((periodColWeight S f J) ^ 2)⁻¹) := by rfl

@[simp]
theorem periodWeightInvSqMatrixR_apply (S : Finset ℕ) (f : ℕ → ℝ)
    (J₁ J₂ : Fin (periodSumTotient S)) :
    periodWeightInvSqMatrixR S f J₁ J₂ =
      if J₁ = J₂ then ((periodColWeight S f J₁) ^ 2)⁻¹ else 0 := by
  rw [periodWeightInvSqMatrixR_def, Matrix.diagonal_apply]

/-- Hermitian positive definiteness of $\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H$ whenever
$\mathbf{F}^H$ has injective multiplication and $f(p) > 0$ on $S$. -/
theorem posDef_mul_periodWeightInvSq_mul_conjTranspose {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
    {F : Matrix (Fin N) (Fin (periodSumTotient S)) ℂ}
    (hF : Function.Injective Fᴴ.mulVec) (hf : ∀ p ∈ S, 0 < f p) :
    (F * periodWeightInvSqMatrix S f * Fᴴ).PosDef := by
  let Tinv : Matrix (Fin (periodSumTotient S)) (Fin (periodSumTotient S)) ℂ :=
    Matrix.diagonal (fun J ↦ (((periodColWeight S f J)⁻¹ : ℝ) : ℂ))
  have hTinv_inj : Function.Injective Tinv.mulVec := by
    intro u v huv
    ext J
    have hJ := congrFun huv J
    simp only [Tinv, Matrix.mulVec_diagonal] at hJ
    have hne : (((periodColWeight S f J)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (periodColWeight_pos hf J).ne')
    exact mul_left_cancel₀ hne hJ
  have hA_inj : Function.Injective (Tinv * Fᴴ).mulVec := fun u v huv ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at huv
    exact hF (hTinv_inj huv)
  have hfact : (Tinv * Fᴴ)ᴴ * (Tinv * Fᴴ) = F * periodWeightInvSqMatrix S f * Fᴴ := by
    have hTinv_H : Tinvᴴ = Tinv := by
      ext J₁ J₂
      rw [Matrix.conjTranspose_apply]
      by_cases h : J₁ = J₂ <;> simp [Tinv, h, Ne.symm]
    have hTinv_sq : Tinv * Tinv = periodWeightInvSqMatrix S f := by
      change Matrix.diagonal _ * Matrix.diagonal _ = _
      rw [Matrix.diagonal_mul_diagonal, periodWeightInvSqMatrix_def]
      congr 1; funext J; push_cast; ring
    calc (Tinv * Fᴴ)ᴴ * (Tinv * Fᴴ)
        = F * Tinvᴴ * (Tinv * Fᴴ) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = F * (Tinv * (Tinv * Fᴴ)) := by rw [hTinv_H]; simp only [Matrix.mul_assoc]
      _ = F * ((Tinv * Tinv) * Fᴴ) := by simp only [Matrix.mul_assoc]
      _ = F * periodWeightInvSqMatrix S f * Fᴴ := by rw [hTinv_sq, Matrix.mul_assoc]
  rw [← hfact]
  exact Matrix.PosDef.conjTranspose_mul_self (Tinv * Fᴴ) hA_inj

/-- Invertibility of $\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H$. -/
theorem isUnit_mul_periodWeightInvSq_mul_conjTranspose {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
    {F : Matrix (Fin N) (Fin (periodSumTotient S)) ℂ}
    (hF : Function.Injective Fᴴ.mulVec) (hf : ∀ p ∈ S, 0 < f p) :
    IsUnit (F * periodWeightInvSqMatrix S f * Fᴴ) :=
  (posDef_mul_periodWeightInvSq_mul_conjTranspose hF hf).isUnit

/-- Weighted minimum-norm coefficient estimator
$\hat{\mathbf{b}} =
  \mathbf{T}^{-2}\mathbf{F}^H (\mathbf{F}\mathbf{T}^{-2}\mathbf{F}^H)^{-1}\mathbf{x}$. -/
noncomputable def weightedMinNormCoeff {N M : ℕ} (F : Matrix (Fin N) (Fin M) ℂ)
    (TinvSq : Matrix (Fin M) (Fin M) ℂ) (x : Fin N → ℂ) : Fin M → ℂ :=
  (TinvSq * Fᴴ * (F * TinvSq * Fᴴ)⁻¹) *ᵥ x

theorem weightedMinNormCoeff_def {N M : ℕ} (F : Matrix (Fin N) (Fin M) ℂ)
    (TinvSq : Matrix (Fin M) (Fin M) ℂ) (x : Fin N → ℂ) :
    weightedMinNormCoeff F TinvSq x = (TinvSq * Fᴴ * (F * TinvSq * Fᴴ)⁻¹) *ᵥ x := by rfl

/-- Feasibility: $\mathbf{F}\hat{\mathbf{b}} = \mathbf{x}$. -/
theorem mulVec_weightedMinNormCoeff {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
    {F : Matrix (Fin N) (Fin (periodSumTotient S)) ℂ}
    (hF : Function.Injective Fᴴ.mulVec) (hf : ∀ p ∈ S, 0 < f p) (x : Fin N → ℂ) :
    F *ᵥ weightedMinNormCoeff F (periodWeightInvSqMatrix S f) x = x := by
  have hdet : IsUnit (F * periodWeightInvSqMatrix S f * Fᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_mul_periodWeightInvSq_mul_conjTranspose hF hf)
  rw [weightedMinNormCoeff_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc F,
    ← Matrix.mul_assoc F, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Pythagorean decomposition of the weighted $\ell_2$-norm squared around $\hat{\mathbf{b}}$. -/
theorem weightedNormSq_eq_add_of_mulVec_eq {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
    {F : Matrix (Fin N) (Fin (periodSumTotient S)) ℂ}
    (hF : Function.Injective Fᴴ.mulVec) (hf : ∀ p ∈ S, 0 < f p) {x : Fin N → ℂ}
    {b : Fin (periodSumTotient S) → ℂ} (hb : F *ᵥ b = x) :
    let T := periodWeightMatrix S f
    let bHat := weightedMinNormCoeff F (periodWeightInvSqMatrix S f) x
    ∑ J, ‖(T *ᵥ b) J‖ ^ 2 = ∑ J, ‖(T *ᵥ bHat) J‖ ^ 2 + ∑ J, ‖(T *ᵥ (b - bHat)) J‖ ^ 2 := by
  intro T bHat
  let u := T *ᵥ bHat
  let v := T *ᵥ (b - bHat)
  have hfeas : F *ᵥ (b - bHat) = 0 := by
    rw [Matrix.mulVec_sub, hb, mulVec_weightedMinNormCoeff hF hf x, sub_self]
  let y := (F * periodWeightInvSqMatrix S f * Fᴴ)⁻¹ *ᵥ x
  have hbHat_eq : bHat = periodWeightInvSqMatrix S f *ᵥ (Fᴴ *ᵥ y) := by
    dsimp only [bHat, y]
    rw [weightedMinNormCoeff_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have horth : (∑ J, star (u J) * v J) = 0 := by
    have hterm : ∀ J, star (u J) * v J = star ((Fᴴ *ᵥ y) J) * (b J - bHat J) := fun J ↦ by
      have hbHatJ : bHat J = ((((periodColWeight S f J) ^ 2)⁻¹ : ℝ) : ℂ) * (Fᴴ *ᵥ y) J := by
        rw [hbHat_eq, periodWeightInvSqMatrix_def, Matrix.mulVec_diagonal]
      have huJ : u J = (periodColWeight S f J : ℂ) * bHat J := by
        simp [u, T, periodWeightMatrix_def, Matrix.mulVec_diagonal]
      have hvJ : v J = (periodColWeight S f J : ℂ) * (b J - bHat J) := by
        simp [v, T, periodWeightMatrix_def, Matrix.mulVec_diagonal]
      rw [huJ, hvJ, hbHatJ, star_mul, star_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_ofReal, ← Complex.star_def]
      have hsq : ((((periodColWeight S f J) ^ 2)⁻¹ : ℝ) : ℂ) *
          ((periodColWeight S f J : ℂ) * (periodColWeight S f J : ℂ)) = 1 := by
        rw [← Complex.ofReal_mul, ← sq, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (sq_pos_of_pos (periodColWeight_pos hf J)).ne', Complex.ofReal_one]
      generalize (b J - ((((periodColWeight S f J) ^ 2)⁻¹ : ℝ) : ℂ) * (Fᴴ *ᵥ y) J) = d
      rw [← one_mul (star ((Fᴴ *ᵥ y) J) * d), ← hsq]
      ring
    simp_rw [hterm, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
      star_star, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hn := congrFun hfeas n
    simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.zero_apply] at hn
    have hrow : (∑ J, star (y n) * F n J * (b J - bHat J)) =
        star (y n) * ∑ J, F n J * (b J - bHat J) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrow, hn, mul_zero]
  have horth' : (∑ J, star (v J) * u J) = 0 := by
    have h0 := congrArg star horth
    simpa [star_sum, star_mul, mul_comm] using h0
  refine Complex.ofReal_injective ?_
  have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.star_def, mul_comm, Complex.mul_conj]
  have hadd : T *ᵥ b = u + v := by
    change T *ᵥ b = T *ᵥ bHat + T *ᵥ (b - bHat)
    rw [← Matrix.mulVec_add, add_sub_cancel]
  simp_rw [Complex.ofReal_add, Complex.ofReal_sum, hadd, Pi.add_apply, hnorm_sq, star_add]
  have hexp : ∀ J, (star (u J) + star (v J)) * (u J + v J) =
      star (u J) * u J + star (v J) * v J + (star (u J) * v J + star (v J) * u J) := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, horth, horth', add_zero]
  dsimp only [u, v]

/-- Variational optimality (`IsLeast`): $\hat{\mathbf{b}}$ minimizes $\|\mathbf{T}\mathbf{b}\|_2^2$
over all feasible vectors $\mathbf{F}\mathbf{b} = \mathbf{x}$. -/
theorem isLeast_weightedMinNormCoeff {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
    {F : Matrix (Fin N) (Fin (periodSumTotient S)) ℂ}
    (hF : Function.Injective Fᴴ.mulVec) (hf : ∀ p ∈ S, 0 < f p) (x : Fin N → ℂ) :
    let T := periodWeightMatrix S f
    let bHat := weightedMinNormCoeff F (periodWeightInvSqMatrix S f) x
    IsLeast ((fun b ↦ ∑ J, ‖(T *ᵥ b) J‖ ^ 2) '' {b | F *ᵥ b = x})
      (∑ J, ‖(T *ᵥ bHat) J‖ ^ 2) := by
  intro T bHat
  refine ⟨⟨bHat, mulVec_weightedMinNormCoeff hF hf x, rfl⟩, ?_⟩
  rintro _ ⟨b, hb, rfl⟩
  dsimp only
  rw [weightedNormSq_eq_add_of_mulVec_eq hF hf hb]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Uniqueness of the weighted minimum-norm minimizer $\hat{\mathbf{b}}$. -/
theorem eq_weightedMinNormCoeff_iff {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
    {F : Matrix (Fin N) (Fin (periodSumTotient S)) ℂ}
    (hF : Function.Injective Fᴴ.mulVec) (hf : ∀ p ∈ S, 0 < f p) {x : Fin N → ℂ}
    {b : Fin (periodSumTotient S) → ℂ} (hb : F *ᵥ b = x) :
    let T := periodWeightMatrix S f
    let bHat := weightedMinNormCoeff F (periodWeightInvSqMatrix S f) x
    ∑ J, ‖(T *ᵥ b) J‖ ^ 2 = ∑ J, ‖(T *ᵥ bHat) J‖ ^ 2 ↔ b = bHat := by
  intro T bHat
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hdecomp := weightedNormSq_eq_add_of_mulVec_eq hF hf hb
  dsimp only at hdecomp
  rw [heq] at hdecomp
  have hzero : ∑ J, ‖(T *ᵥ (b - bHat)) J‖ ^ 2 = 0 := by linarith
  have hterm : ∀ J, ‖(T *ᵥ (b - bHat)) J‖ ^ 2 = 0 := fun J ↦
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hzero J (Finset.mem_univ J)
  ext J
  have hJ := sq_eq_zero_iff.mp (hterm J)
  rw [norm_eq_zero] at hJ
  simp only [T, periodWeightMatrix_def, Matrix.mulVec_diagonal, Pi.sub_apply] at hJ
  rcases mul_eq_zero.mp hJ with hw | hdiff
  · exact absurd (Complex.ofReal_eq_zero.mp hw) (periodColWeight_pos hf J).ne'
  · exact sub_eq_zero.mp hdiff

/-- Feasibility, unique weighted least-norm optimality, and uniqueness across all five
$\{1, \dots, P_{\max}\}$ dictionaries (Farey, RPT, CCPT$^{(1)}$, CCPT$^{(2)}$, OCCPT). -/
theorem weightedMinNorm_dictionaries {N Pmax : ℕ} {f : ℕ → ℝ}
    (hle : N ≤ periodSumTotient (Finset.Icc 1 Pmax))
    (hf : ∀ p ∈ Finset.Icc 1 Pmax, 0 < f p) (x : Fin N → ℂ)
    {F : Matrix (Fin N) (Fin (periodSumTotient (Finset.Icc 1 Pmax))) ℂ}
    (hF : F = fareyDictionary N Pmax ∨ F = rptDictionary N Pmax ∨
      F = ccpt1Dictionary N Pmax ∨ F = ccpt2Dictionary N Pmax ∨ F = occptDictionary N Pmax) :
    let T := periodWeightMatrix (Finset.Icc 1 Pmax) f
    let bHat := weightedMinNormCoeff F (periodWeightInvSqMatrix (Finset.Icc 1 Pmax) f) x
    F *ᵥ bHat = x ∧
      IsLeast ((fun b ↦ ∑ J, ‖(T *ᵥ b) J‖ ^ 2) '' {b | F *ᵥ b = x})
        (∑ J, ‖(T *ᵥ bHat) J‖ ^ 2) ∧
      ∀ b, F *ᵥ b = x →
        (∑ J, ‖(T *ᵥ b) J‖ ^ 2 = ∑ J, ‖(T *ᵥ bHat) J‖ ^ 2 ↔ b = bHat) := by
  have hS : ∀ p ∈ Finset.Icc 1 Pmax, 1 ≤ p := fun _ hp ↦ (Finset.mem_Icc.mp hp).1
  have hinj : Function.Injective Fᴴ.mulVec := by
    rcases hF with rfl | rfl | rfl | rfl | rfl
    · rw [fareyDictionary_def]; exact injective_conjTranspose_fareyPeriodDict_mulVec hS hle
    · rw [rptDictionary_def]; exact injective_conjTranspose_rptPeriodDict_mulVec hS hle
    · rw [ccpt1Dictionary_def]; exact injective_conjTranspose_ccpt1PeriodDict_mulVec hS hle
    · rw [ccpt2Dictionary_def]; exact injective_conjTranspose_ccpt2PeriodDict_mulVec hS hle
    · rw [occptDictionary_def]; exact injective_conjTranspose_occptPeriodDict_mulVec hS hle
  exact ⟨mulVec_weightedMinNormCoeff hinj hf x, isLeast_weightedMinNormCoeff hinj hf x,
    fun _ hb ↦ eq_weightedMinNormCoeff_iff hinj hf hb⟩

/-! ### Part 3b: Real dictionaries and bridge to `WeightedMinNorm` -/

/-- The RPT dictionary has purely real entries. -/
theorem rptPeriodDict_im_eq_zero (N : ℕ) (S : Finset ℕ) (n : Fin N)
    (J : Fin (periodSumTotient S)) : (rptPeriodDict N S n J).im = 0 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (periodIndexEquiv S).surjective J
  rw [rptPeriodDict_def, assemblePeriodDict_apply_equiv, rptGenBlock_apply]
  split_ifs with hp
  · have : NeZero (periodEmb S i) := ⟨by omega⟩
    rw [ramanujanSeq_def, ZMod.ramanujanSum_im]
  · simp

/-- The CCPT$^{(1)}$ dictionary has purely real entries. -/
theorem ccpt1PeriodDict_im_eq_zero (N : ℕ) (S : Finset ℕ) (n : Fin N)
    (J : Fin (periodSumTotient S)) : (ccpt1PeriodDict N S n J).im = 0 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (periodIndexEquiv S).surjective J
  rw [ccpt1PeriodDict_def, assemblePeriodDict_apply_equiv, ccpt1GenBlock_apply]
  split_ifs <;> simp

/-- The CCPT$^{(2)}$ dictionary has purely real entries. -/
theorem ccpt2PeriodDict_im_eq_zero (N : ℕ) (S : Finset ℕ) (n : Fin N)
    (J : Fin (periodSumTotient S)) : (ccpt2PeriodDict N S n J).im = 0 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (periodIndexEquiv S).surjective J
  rw [ccpt2PeriodDict_def, assemblePeriodDict_apply_equiv, ccpt2GenBlock_apply]
  split_ifs <;> simp

/-- The OCCPT dictionary has purely real entries. -/
theorem occptPeriodDict_im_eq_zero (N : ℕ) (S : Finset ℕ) (n : Fin N)
    (J : Fin (periodSumTotient S)) : (occptPeriodDict N S n J).im = 0 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (periodIndexEquiv S).surjective J
  rw [occptPeriodDict_def, assemblePeriodDict_apply_equiv, occptGenBlock_apply]
  split_ifs <;> simp

/-- Positive definiteness of the real diagonal matrix `periodWeightInvSqMatrixR S f` when
`∀ p ∈ S, 0 < f p`. -/
theorem periodWeightInvSqMatrixR_posDef {S : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ p ∈ S, 0 < f p) :
    (periodWeightInvSqMatrixR S f).PosDef :=
  Matrix.PosDef.diagonal fun J ↦ inv_pos.mpr (sq_pos_of_pos (periodColWeight_pos hf J))

private lemma real_dict_gram_eq_map {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
    {F : Matrix (Fin N) (Fin (periodSumTotient S)) ℂ} (hF_real : ∀ n J, (F n J).im = 0) :
    F = (F.map Complex.re).map Complex.ofRealHom ∧
      Fᴴ = (F.map Complex.re)ᵀ.map Complex.ofRealHom ∧
      periodWeightInvSqMatrix S f = (periodWeightInvSqMatrixR S f).map Complex.ofRealHom ∧
      F * periodWeightInvSqMatrix S f * Fᴴ =
        (F.map Complex.re * periodWeightInvSqMatrixR S f * (F.map Complex.re)ᵀ).map
          Complex.ofRealHom := by
  have hF_map : F = (F.map Complex.re).map Complex.ofRealHom := by
    ext n J; apply Complex.ext <;> simp [hF_real n J]
  have hFH_map : Fᴴ = (F.map Complex.re)ᵀ.map Complex.ofRealHom := by
    ext J n; apply Complex.ext <;> simp [hF_real n J]
  have hW_map : periodWeightInvSqMatrix S f =
      (periodWeightInvSqMatrixR S f).map Complex.ofRealHom := by
    ext J₁ J₂; by_cases h : J₁ = J₂ <;> simp [h]
  refine ⟨hF_map, hFH_map, hW_map, ?_⟩
  conv_lhs => arg 1; arg 1; rw [hF_map]
  conv_lhs => arg 1; arg 2; rw [hW_map]
  conv_lhs => arg 2; rw [hFH_map]
  simp only [← Matrix.map_mul]

private lemma real_gram_isUnit {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
    {F : Matrix (Fin N) (Fin (periodSumTotient S)) ℂ}
    (hF : Function.Injective Fᴴ.mulVec) (hf : ∀ p ∈ S, 0 < f p)
    (hF_real : ∀ n J, (F n J).im = 0) :
    IsUnit (F.map Complex.re * periodWeightInvSqMatrixR S f * (F.map Complex.re)ᵀ) := by
  have hG_map := (real_dict_gram_eq_map (f := f) hF_real).2.2.2
  have hG_det := ((Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_mul_periodWeightInvSq_mul_conjTranspose hF hf)).ne_zero
  rw [hG_map] at hG_det
  change (Complex.ofRealHom.mapMatrix _).det ≠ 0 at hG_det
  rw [← RingHom.map_det Complex.ofRealHom] at hG_det
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (fun h ↦ hG_det (by simp [h])))

/-- For real-entry `F` and real signal `x`, `weightedMinNormCoeff` coincides with the complex
embedding of `Matrix.weightedMinNormSol`. -/
theorem weightedMinNormCoeff_eq_ofReal_weightedMinNormSol {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
    {F : Matrix (Fin N) (Fin (periodSumTotient S)) ℂ}
    (hF : Function.Injective Fᴴ.mulVec) (hf : ∀ p ∈ S, 0 < f p)
    (hF_real : ∀ n J, (F n J).im = 0) {x : Fin N → ℂ} (hx_real : ∀ n, (x n).im = 0) :
    weightedMinNormCoeff F (periodWeightInvSqMatrix S f) x =
      fun J ↦ (Matrix.weightedMinNormSol (periodWeightInvSqMatrixR S f) (F.map Complex.re)
        (fun n ↦ (x n).re) J : ℂ) := by
  obtain ⟨_, hFH_map, hW_map, hG_map⟩ := real_dict_gram_eq_map (f := f) hF_real
  let FR := F.map Complex.re
  let WR := periodWeightInvSqMatrixR S f
  let xR := fun n ↦ (x n).re
  let GR := FR * WR * FRᵀ
  have hx_map : x = fun n ↦ (xR n : ℂ) := by
    ext n; apply Complex.ext <;> simp [xR, hx_real n]
  have hGR : IsUnit GR := real_gram_isUnit hF hf hF_real
  have hG_inv : (F * periodWeightInvSqMatrix S f * Fᴴ)⁻¹ = GR⁻¹.map Complex.ofRealHom := by
    have hmul : (F * periodWeightInvSqMatrix S f * Fᴴ) * (GR⁻¹.map Complex.ofRealHom) = 1 := by
      rw [hG_map, ← Matrix.map_mul,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hGR),
        Matrix.map_one Complex.ofRealHom Complex.ofRealHom.map_zero Complex.ofRealHom.map_one]
    exact Matrix.inv_eq_right_inv hmul
  rw [weightedMinNormCoeff_def, Matrix.weightedMinNormSol_def, hG_inv]
  dsimp only [GR, FR, WR]
  rw [hW_map, hFH_map, ← Matrix.map_mul, ← Matrix.map_mul]
  ext J
  conv_lhs => rw [hx_map]
  simp [Matrix.mulVec, dotProduct]
  dsimp only [xR]

/-- For real-entry `F` and real signal `x`, `weightedMinNormCoeff` has zero imaginary part. -/
theorem weightedMinNormCoeff_im_eq_zero {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
    {F : Matrix (Fin N) (Fin (periodSumTotient S)) ℂ}
    (hF : Function.Injective Fᴴ.mulVec) (hf : ∀ p ∈ S, 0 < f p)
    (hF_real : ∀ n J, (F n J).im = 0) {x : Fin N → ℂ} (hx_real : ∀ n, (x n).im = 0)
    (J : Fin (periodSumTotient S)) :
    (weightedMinNormCoeff F (periodWeightInvSqMatrix S f) x J).im = 0 := by
  rw [weightedMinNormCoeff_eq_ofReal_weightedMinNormSol hF hf hF_real hx_real]; simp

/-- Bridge to `Matrix.weightedMinNormSol`: for real-entry `F` and real signal `x`, the real part
of `weightedMinNormCoeff` equals `Matrix.weightedMinNormSol`. -/
theorem re_weightedMinNormCoeff_eq_weightedMinNormSol {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
    {F : Matrix (Fin N) (Fin (periodSumTotient S)) ℂ}
    (hF : Function.Injective Fᴴ.mulVec) (hf : ∀ p ∈ S, 0 < f p)
    (hF_real : ∀ n J, (F n J).im = 0) {x : Fin N → ℂ} (hx_real : ∀ n, (x n).im = 0) :
    (fun J ↦ (weightedMinNormCoeff F (periodWeightInvSqMatrix S f) x J).re) =
      Matrix.weightedMinNormSol (periodWeightInvSqMatrixR S f) (F.map Complex.re)
        (fun n ↦ (x n).re) := by
  rw [weightedMinNormCoeff_eq_ofReal_weightedMinNormSol hF hf hF_real hx_real]
  ext J; simp

/-- Bridge to `Matrix.weightedMinNormSolPinv` and variational `IsLeast` in
`PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm`. -/
theorem isLeast_weightedNormSq_re_weightedMinNormCoeff {N : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}
    {F : Matrix (Fin N) (Fin (periodSumTotient S)) ℂ}
    (hF : Function.Injective Fᴴ.mulVec) (hf : ∀ p ∈ S, 0 < f p)
    (hF_real : ∀ n J, (F n J).im = 0) {x : Fin N → ℂ} (hx_real : ∀ n, (x n).im = 0) :
    let FR := F.map Complex.re
    let WR := periodWeightInvSqMatrixR S f
    let xR := fun n ↦ (x n).re
    let bR := fun J ↦ (weightedMinNormCoeff F (periodWeightInvSqMatrix S f) x J).re
    bR = Matrix.weightedMinNormSolPinv WR FR xR ∧
      IsLeast ((fun p ↦ p ⬝ᵥ (WR⁻¹ *ᵥ p)) '' {p | FR *ᵥ p = xR}) (bR ⬝ᵥ (WR⁻¹ *ᵥ bR)) := by
  intro FR WR xR bR
  have hGR : IsUnit (FR * WR * FRᵀ) := real_gram_isUnit hF hf hF_real
  have hbR : bR = Matrix.weightedMinNormSolPinv WR FR xR := by
    rw [show bR = Matrix.weightedMinNormSol WR FR xR from
        re_weightedMinNormCoeff_eq_weightedMinNormSol hF hf hF_real hx_real,
      ← Matrix.weightedMinNormSolPinv_eq_weightedMinNormSol hGR xR]
  have hW_pos : WR.PosDef := periodWeightInvSqMatrixR_posDef hf
  have hcons : ∃ p, FR *ᵥ p = xR :=
    ⟨Matrix.weightedMinNormSol WR FR xR, Matrix.mulVec_weightedMinNormSol hGR xR⟩
  refine ⟨hbR, ?_⟩
  rw [hbR]
  exact Matrix.isLeast_weightedNormSq_weightedMinNormSolPinv hW_pos FR hcons

end Papers.arxiv_2107_06173
