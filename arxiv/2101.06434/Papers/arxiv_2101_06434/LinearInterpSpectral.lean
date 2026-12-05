module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.LinearInterpGram

/-!
# Linear Interpolation Projector: Even-Degree Idempotence, Odd-Degree Determinant, and `r = 2`

Formalization of Section 5.4 item 1 (`\label{sec:V-cycle_Qp}`, lines 1713–1730) and the `r = 2`
projector spectral properties of Section 5.5 (lines 1747–1808) of Bolten, Donatelli, Ferrari, and
Furci (`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `linInterpSymbol_two_mul_add_col`, `linInterpSymbol_two_mul_mul_conjTranspose_add_pi`,
  `det_linInterpSymbol_two_mul`, `linInterpSymbol_two_mul_projector_mul_self`: even-degree row-space
  orthogonality, singularity, and projector idempotence $\mathbf{s}(\theta)^2 = \mathbf{s}(\theta)$.
* `det_linInterpSymbol_odd_add_pi_mul_conjTranspose`,
  `det_linInterpSymbol_odd_add_pi_mul_conjTranspose_eq_sin_pow`: analytic proof for all odd degrees
  `r = 2 * m + 1` that $\det(\mathbf{p}_{L_{2m+1}}(\theta + \pi)
  \mathbf{p}_{L_{2m+1}}(\theta + \pi)^H) = e^{-2i\theta}(e^{i\theta} - 1)^4 =
  16\sin^4(\theta/2)$.
* `linInterpSymbol_two`, `det_linInterpSymbol_two_add_pi`, `linInterpSymbol_two_add_pi_mulVec_null`,
  `hasEigenvalue_zero_linInterpSymbol_two_add_pi`: explicit `r = 2` matrix formula, nullvector, and
  identically zero eigenvalue.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`):
* `\label{sec:V-cycle_Qp}` item 1 (lines 1713–1730): `linInterpSymbol_two_mul_projector_mul_self`,
  `det_linInterpSymbol_odd_add_pi_mul_conjTranspose`,
  `det_linInterpSymbol_odd_add_pi_mul_conjTranspose_eq_sin_pow`.
* Section 5.5 (lines 1747–1808): `linInterpSymbol_two`, `det_linInterpSymbol_two_add_pi`,
  `linInterpSymbol_two_add_pi_mulVec_null`, `hasEigenvalue_zero_linInterpSymbol_two_add_pi`.
-/

public section

open scoped BigOperators ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2101_06434

open Matrix

section PhaseHelpers

private lemma split_fin_two_mul_sum {M : Type*} [AddCommMonoid M] (m : ℕ) (g : Fin (2 * m) → M) :
    ∑ β : Fin (2 * m), g β =
      (∑ j : Fin m, g ⟨j.val, by omega⟩) + ∑ j : Fin m, g ⟨j.val + m, by omega⟩ := by
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    (finSumFinEquiv (m := m) (n := m)).trans (finCongr (Nat.two_mul m).symm)
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ congrArg g (Fin.ext (by simp [e, Nat.add_comm]))

private lemma exp_I_add_pi (θ : ℝ) :
    Complex.exp (Complex.I * ((θ + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [show Complex.I * ((θ + Real.pi : ℝ) : ℂ) =
      Complex.I * (θ : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]; ring

private lemma exp_neg_I_add_pi (θ : ℝ) :
    Complex.exp (-Complex.I * ((θ + Real.pi : ℝ) : ℂ)) = -Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [show -Complex.I * ((θ + Real.pi : ℝ) : ℂ) =
      -Complex.I * (θ : ℂ) + ((Real.pi : ℂ) * Complex.I - (2 * ↑Real.pi * Complex.I)) by
      push_cast; ring,
    Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I, div_one]; ring

private lemma star_exp_I (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ))) = Complex.exp (-Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private lemma star_exp_neg_I (θ : ℝ) :
    star (Complex.exp (-Complex.I * (θ : ℂ))) = Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]

end PhaseHelpers

/-! ### 4. Even-Degree Projector Idempotence, Odd-Degree Determinant, and `r = 2` Analysis -/

section EvenOddAndDegreeTwo

/-- For even degree `r = 2 * m`, column `j + m` of `linInterpSymbol (2 * m) θ` equals
$e^{i\theta}$ times column `j`. -/
theorem linInterpSymbol_two_mul_add_col (m : ℕ) (θ : ℝ) (α : Fin (2 * m)) (j : Fin m) :
    linInterpSymbol (2 * m) θ α ⟨j.val + m, by omega⟩ =
      Complex.exp (Complex.I * (θ : ℂ)) * linInterpSymbol (2 * m) θ α ⟨j.val, by omega⟩ := by
  let j₀ : Fin (2 * m) := ⟨j.val, by omega⟩; let j₁ : Fin (2 * m) := ⟨j.val + m, by omega⟩
  have hshift : ∀ s : ℤ, linInterpCoeff s (2 * m) α j₁ = linInterpCoeff (s - 1) (2 * m) α j₀ :=
    fun s ↦ by
      rw [linInterpCoeff_apply, linInterpCoeff_apply]; dsimp only [j₀, j₁]
      rw [show (s * ((2 * m : ℕ) : ℤ) + (α.val : ℤ)) -
          (2 * ((j.val + m : ℕ) : ℤ) + 1 - ((2 * m : ℕ) : ℤ)) =
          ((s - 1) * ((2 * m : ℕ) : ℤ) + (α.val : ℤ)) -
          (2 * (j.val : ℤ) + 1 - ((2 * m : ℕ) : ℤ)) by push_cast; ring]
  have h0 : linInterpCoeff (-2) (2 * m) α j₀ = 0 := by
    rw [linInterpCoeff_eq_zero_of_natAbs_gt_one (by decide) (2 * m), Matrix.zero_apply]
  have h1 : linInterpCoeff 1 (2 * m) α j₀ = 0 := by
    have := j.isLt; have := α.isLt; rw [linInterpCoeff_apply_eq_tent]; dsimp only [j₀]
    push_cast; split_ifs <;> first | rfl | omega
  have hzw : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  change linInterpSymbol (2 * m) θ α j₁ =
    Complex.exp (Complex.I * (θ : ℂ)) * linInterpSymbol (2 * m) θ α j₀
  rw [linInterpSymbol_apply, linInterpSymbol_apply, hshift 0, hshift (-1), hshift 1,
    show (0 : ℤ) - 1 = -1 by ring, show (-1 : ℤ) - 1 = -2 by ring, sub_self, h0, h1]
  linear_combination (linInterpCoeff (-1) (2 * m) α j₀) * hzw.symm

/-- For even degree `r = 2 * m`, $\mathbf{p}_{L_{2m}}(\theta)$ and
$\mathbf{p}_{L_{2m}}(\theta + \pi)$ have mutually orthogonal row spaces:
$\mathbf{p}_{L_{2m}}(\theta) \mathbf{p}_{L_{2m}}(\theta + \pi)^{\mathrm{H}} = 0$. -/
theorem linInterpSymbol_two_mul_mul_conjTranspose_add_pi (m : ℕ) (θ : ℝ) :
    linInterpSymbol (2 * m) θ * (linInterpSymbol (2 * m) (θ + Real.pi))ᴴ = 0 := by
  ext α₁ α₂; rw [Matrix.mul_apply, Matrix.zero_apply, split_fin_two_mul_sum]
  have hcancel : ∀ j : Fin m,
      linInterpSymbol (2 * m) θ α₁ ⟨j.val + m, by omega⟩ *
        (linInterpSymbol (2 * m) (θ + Real.pi))ᴴ ⟨j.val + m, by omega⟩ α₂ =
      -(linInterpSymbol (2 * m) θ α₁ ⟨j.val, by omega⟩ *
        (linInterpSymbol (2 * m) (θ + Real.pi))ᴴ ⟨j.val, by omega⟩ α₂) := fun j ↦ by
    simp only [conjTranspose_apply, linInterpSymbol_two_mul_add_col, exp_I_add_pi, star_mul,
      star_neg, star_exp_I]
    have hzw : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    linear_combination -(linInterpSymbol (2 * m) θ α₁ ⟨j.val, by omega⟩ *
      star (linInterpSymbol (2 * m) (θ + Real.pi) α₂ ⟨j.val, by omega⟩)) * hzw
  rw [Finset.sum_congr rfl fun j _ ↦ hcancel j, Finset.sum_neg_distrib, add_neg_cancel]

/-- For even degree `r = 2 * m` (`m ≥ 1`), `linInterpSymbol (2 * m) θ` is singular for every
`θ : ℝ`. -/
theorem det_linInterpSymbol_two_mul {m : ℕ} (hm : 0 < m) (θ : ℝ) :
    (linInterpSymbol (2 * m) θ).det = 0 := by
  refine exists_mulVec_eq_zero_iff.mp ?_
  let j₀ : Fin (2 * m) := ⟨0, by omega⟩; let j₁ : Fin (2 * m) := ⟨m, by omega⟩
  let u : Fin (2 * m) → ℂ := Pi.single j₀ (Complex.exp (Complex.I * (θ : ℂ))) - Pi.single j₁ 1
  refine ⟨u, fun hu ↦ ?_, ?_⟩
  · have hval := congrFun hu j₁
    have hj : j₁ ≠ j₀ := fun h ↦ by have hv := congrArg Fin.val h; simp [j₀, j₁] at hv; omega
    simp [u, hj] at hval
  · ext α; simp only [mulVec, dotProduct, u, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
      Pi.single_apply, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply, j₀, j₁]
    have hcol := linInterpSymbol_two_mul_add_col m θ α ⟨0, hm⟩
    simp only [zero_add] at hcol; linear_combination -hcol

private def evenPhaseFold (m : ℕ) (z : ℂ) : Matrix (Fin m) (Fin (2 * m)) ℂ :=
  of fun j β ↦ if β.val = j.val then 1 else if β.val = j.val + m then z else 0

private lemma mul_conjTranspose_evenPhaseFold {ι : Type*} (m : ℕ) (z : ℂ)
    (M : Matrix ι (Fin (2 * m)) ℂ) (x : ι) (j : Fin m) :
    (M * (evenPhaseFold m z)ᴴ) x j =
      M x ⟨j.val, by omega⟩ + star z * M x ⟨j.val + m, by omega⟩ := by
  rw [Matrix.mul_apply, split_fin_two_mul_sum]
  congr 1
  · rw [Finset.sum_eq_single j]
    · simp [evenPhaseFold]
    · intro k _ hk
      simp only [conjTranspose_apply, evenPhaseFold, of_apply, Fin.val_ne_of_ne hk,
        show k.val ≠ j.val + m by have := k.isLt; omega, ↓reduceIte, star_zero, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · rw [Finset.sum_eq_single j]
    · have hne : j.val + m ≠ j.val := by have := j.isLt; omega
      simp only [conjTranspose_apply, evenPhaseFold, of_apply, hne, ↓reduceIte]; ring
    · intro k _ hk
      simp only [conjTranspose_apply, evenPhaseFold, of_apply,
        show k.val + m ≠ j.val by have := j.isLt; omega,
        show k.val + m ≠ j.val + m from fun h ↦ hk (Fin.ext (by omega)),
        ↓reduceIte, star_zero, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ _) habs

/-- Even-degree projector idempotence: for all `m : ℕ` and `θ : ℝ`, the matrix
$\mathbf{s}(\theta) = \mathbf{p}_{L_{2m}}(\theta)\big(\mathbf{p}_{L_{2m}}(\theta)^{\mathrm{H}}
\mathbf{p}_{L_{2m}}(\theta) + \mathbf{p}_{L_{2m}}(\theta + \pi)^{\mathrm{H}}
\mathbf{p}_{L_{2m}}(\theta + \pi)\big)^{-1}\mathbf{p}_{L_{2m}}(\theta)^{\mathrm{H}}$
satisfies $\mathbf{s}(\theta)^2 = \mathbf{s}(\theta)$. -/
theorem linInterpSymbol_two_mul_projector_mul_self (m : ℕ) (θ : ℝ) :
    let P₀ := linInterpSymbol (2 * m) θ
    let P₁ := linInterpSymbol (2 * m) (θ + Real.pi)
    let S := P₀ * (P₀ᴴ * P₀ + P₁ᴴ * P₁)⁻¹ * P₀ᴴ
    S * S = S := by
  dsimp only
  set P₀ := linInterpSymbol (2 * m) θ; set P₁ := linInterpSymbol (2 * m) (θ + Real.pi)
  set G := P₀ᴴ * P₀ + P₁ᴴ * P₁; let z := Complex.exp (Complex.I * (θ : ℂ))
  have hz_norm : z * star z = 1 := by
    dsimp only [z]; rw [star_exp_I, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  let U := evenPhaseFold m z
  let C₀ : Matrix (Fin (2 * m)) (Fin m) ℂ := P₀.submatrix id (fun j ↦ ⟨j.val, by omega⟩)
  have hP₀ : P₀ = C₀ * U := by
    ext α β; rw [Matrix.mul_apply]
    rcases lt_or_ge β.val m with hlt | hge
    · rw [Finset.sum_eq_single (⟨β.val, hlt⟩ : Fin m)]
      · simp [C₀, U, evenPhaseFold]
      · intro j _ hj; simp [U, evenPhaseFold, show β.val ≠ j.val from fun h ↦ hj (Fin.ext h.symm),
          show β.val ≠ j.val + m by omega]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    · let j₀ : Fin m := ⟨β.val - m, by have := β.isLt; omega⟩
      have hβ_eq : β = ⟨j₀.val + m, by omega⟩ := Fin.ext (Nat.sub_add_cancel hge).symm
      rw [hβ_eq, Finset.sum_eq_single j₀]
      · have hne : j₀.val + m ≠ j₀.val := by have := j₀.isLt; omega
        simp only [C₀, submatrix_apply, id_eq, U, evenPhaseFold, of_apply, hne, ↓reduceIte]
        simpa only [P₀, z, mul_comm] using linInterpSymbol_two_mul_add_col m θ α j₀
      · intro j _ hj
        simp only [U, evenPhaseFold, of_apply,
          show j₀.val + m ≠ j.val by have := j.isLt; omega,
          show j₀.val + m ≠ j.val + m from fun h ↦ hj (Fin.ext (by omega)),
          ↓reduceIte, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ _) habs
  have hUU : U * Uᴴ = (2 : ℂ) • 1 := by
    ext j₁ j₂; rw [mul_conjTranspose_evenPhaseFold]
    have hne1 : j₂.val ≠ j₁.val + m := by have := j₂.isLt; omega
    have hne2 : j₂.val + m ≠ j₁.val := by have := j₁.isLt; omega
    simp only [U, evenPhaseFold, of_apply, hne1, hne2, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Fin.ext_iff]
    by_cases h : j₁.val = j₂.val
    · simp only [h, ↓reduceIte, mul_one]; linear_combination hz_norm
    · simp [h, Ne.symm h]
  have hP₁U : P₁ * Uᴴ = 0 := by
    ext α j; rw [mul_conjTranspose_evenPhaseFold, Matrix.zero_apply]
    have hcol := linInterpSymbol_two_mul_add_col m (θ + Real.pi) α j; rw [exp_I_add_pi] at hcol
    dsimp only [P₁]; rw [hcol]; dsimp only [z] at hz_norm ⊢
    linear_combination -(linInterpSymbol (2 * m) (θ + Real.pi) α ⟨j.val, by omega⟩) * hz_norm
  let Q₀ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := (2⁻¹ : ℂ) • (Uᴴ * U)
  have hP₀_Q : P₀ * Q₀ = P₀ := by
    calc P₀ * Q₀ = (2⁻¹ : ℂ) • ((C₀ * (U * Uᴴ)) * U) := by
          dsimp only [Q₀]; rw [hP₀, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
      _ = P₀ := by
          rw [hUU, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
          norm_num; exact hP₀.symm
  have hP₁_Q : P₁ * Q₀ = 0 := by
    dsimp only [Q₀]; rw [Matrix.mul_smul, ← Matrix.mul_assoc, hP₁U, Matrix.zero_mul, smul_zero]
  have hG_Q : G * Q₀ = P₀ᴴ * P₀ := by
    dsimp only [G]
    rw [Matrix.add_mul, Matrix.mul_assoc, hP₀_Q, Matrix.mul_assoc, hP₁_Q, Matrix.mul_zero, add_zero]
  have hG_inv : G⁻¹ * G = 1 :=
    nonsing_inv_mul G (G.isUnit_iff_isUnit_det.mp (posDef_linInterpSymbol_gram (2 * m) θ).isUnit)
  have hQ_eq : G⁻¹ * (P₀ᴴ * P₀) = Q₀ := by rw [← hG_Q, ← Matrix.mul_assoc, hG_inv, Matrix.one_mul]
  calc (P₀ * G⁻¹ * P₀ᴴ) * (P₀ * G⁻¹ * P₀ᴴ)
      = P₀ * (G⁻¹ * (P₀ᴴ * P₀)) * G⁻¹ * P₀ᴴ := by simp only [Matrix.mul_assoc]
    _ = P₀ * Q₀ * G⁻¹ * P₀ᴴ := by rw [hQ_eq]
    _ = P₀ * G⁻¹ * P₀ᴴ := by rw [hP₀_Q]

private noncomputable def linInterpColPerm (r : ℕ) (φ : ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  of fun γ β ↦
    if 2 * β.val + 1 < r then
      if γ.val = 2 * β.val + 1 then Complex.exp (-Complex.I * (φ : ℂ)) else 0
    else if γ.val + r = 2 * β.val + 1 then 1 else 0

private lemma floquetTridiag_apply (r : ℕ) [NeZero r] (φ : ℝ) (α γ : Fin r) :
    ((2 : ℂ) • 1 + floquetShift r (Complex.exp (Complex.I * (φ : ℂ))) +
      (floquetShift r (Complex.exp (Complex.I * (φ : ℂ))))ᴴ) α γ =
      tentStencil ((α.val : ℤ) - (γ.val : ℤ)) +
        Complex.exp (-Complex.I * (φ : ℂ)) * tentStencil (-(r : ℤ) + (α.val : ℤ) - (γ.val : ℤ)) +
        Complex.exp (Complex.I * (φ : ℂ)) * tentStencil ((r : ℤ) + (α.val : ℤ) - (γ.val : ℤ)) := by
  have := NeZero.pos r; have := α.isLt; have := γ.isLt
  rw [conjTranspose_floquetShift, star_exp_I]
  simp only [floquetShift_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    shiftMatrix_apply, single_apply, Fin.ext_iff, Fin.val_zero]
  have ht_mid : tentStencil ((α.val : ℤ) - (γ.val : ℤ)) =
      2 * (if α.val = γ.val then (1 : ℂ) else 0) +
        (if (α.val : ℤ) - (γ.val : ℤ) = 1 then 1 else 0) +
        (if (α.val : ℤ) - (γ.val : ℤ) = -1 then 1 else 0) := by
    simp only [tentStencil_def]
    by_cases h0 : α.val = γ.val
    · simp [h0]
    · by_cases h1 : (α.val : ℤ) - (γ.val : ℤ) = 1
      · simp [h0, h1]
      · by_cases hm1 : (α.val : ℤ) - (γ.val : ℤ) = -1
        · simp [h0, hm1]
        · simp [h0, h1, hm1, show (α.val : ℤ) - (γ.val : ℤ) ≠ 0 by omega]
  have ht_neg : tentStencil (-(r : ℤ) + (α.val : ℤ) - (γ.val : ℤ)) =
      if r - 1 = α.val ∧ 0 = γ.val then 1 else 0 := by
    simp only [tentStencil_def]; split_ifs <;> first | rfl | omega
  have ht_pos : tentStencil ((r : ℤ) + (α.val : ℤ) - (γ.val : ℤ)) =
      if 0 = α.val ∧ r - 1 = γ.val then 1 else 0 := by
    simp only [tentStencil_def]; split_ifs <;> first | rfl | omega
  rw [ht_mid, ht_neg, ht_pos]; ring

private lemma linInterpSymbol_eq_floquet_mul_colPerm (r : ℕ) [NeZero r] (φ : ℝ) :
    linInterpSymbol r φ =
      ((1 + floquetShift r (Complex.exp (Complex.I * (φ : ℂ)))) *
        (1 + floquetShift r (Complex.exp (Complex.I * (φ : ℂ))))ᴴ) *
        linInterpColPerm r φ := by
  let z := Complex.exp (Complex.I * (φ : ℂ)); let w := Complex.exp (-Complex.I * (φ : ℂ))
  have hzw : z * w = 1 := by
    dsimp only [z, w]; rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  let U := floquetShift r z
  have hUU : (1 + U) * (1 + U)ᴴ = (2 : ℂ) • 1 + U + Uᴴ := by
    rw [conjTranspose_add, conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      floquetShift_mul_conjTranspose r (by rw [star_exp_I]; exact hzw), two_smul]; abel
  rw [show floquetShift r (Complex.exp (Complex.I * (φ : ℂ))) = U from rfl, hUU]
  ext α β; have := α.isLt; have := β.isLt; rw [Matrix.mul_apply]
  rcases lt_or_ge (2 * β.val + 1) r with hlt | hge
  · rw [Finset.sum_eq_single (⟨2 * β.val + 1, hlt⟩ : Fin r)]
    · simp only [linInterpColPerm, of_apply, hlt, ↓reduceIte, U, z, floquetTridiag_apply]
      rw [linInterpSymbol_apply, linInterpCoeff_eq_tentStencil, linInterpCoeff_eq_tentStencil,
        linInterpCoeff_eq_tentStencil]
      have ht_neg2 : tentStencil (-(r : ℤ) + (α.val : ℤ) - (2 * (β.val : ℤ) + 1)) = 0 := by
        simp only [tentStencil_def]; split_ifs <;> first | rfl | omega
      have ht_pos1 : tentStencil ((1 * (r : ℤ) + (α.val : ℤ)) -
          (2 * (β.val : ℤ) + 1 - (r : ℤ))) = 0 := by
        simp only [tentStencil_def]; split_ifs <;> first | rfl | omega
      rw [show ((α.val : ℤ) - ((2 * β.val + 1 : ℕ) : ℤ)) =
          ((-1 * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))) by push_cast; ring,
        show ((r : ℤ) + (α.val : ℤ) - ((2 * β.val + 1 : ℕ) : ℤ)) =
          ((0 * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))) by push_cast; ring,
        show (-(r : ℤ) + (α.val : ℤ) - ((2 * β.val + 1 : ℕ) : ℤ)) =
          -(r : ℤ) + (α.val : ℤ) - (2 * (β.val : ℤ) + 1) by push_cast; ring,
        ht_neg2, ht_pos1, mul_zero, add_zero, mul_zero, add_zero]
      dsimp only [z, w] at hzw
      linear_combination -tentStencil
        ((0 * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ))) * hzw
    · intro γ _ hγ
      simp [linInterpColPerm, hlt, show γ.val ≠ 2 * β.val + 1 from fun h ↦ hγ (Fin.ext h)]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · let γ₀ : Fin r := ⟨2 * β.val + 1 - r, by omega⟩
    rw [Finset.sum_eq_single γ₀]
    · have hγ₀ : γ₀.val + r = 2 * β.val + 1 := Nat.sub_add_cancel hge
      have hγ₀_int : (γ₀.val : ℤ) = 2 * (β.val : ℤ) + 1 - (r : ℤ) := by dsimp only [γ₀]; omega
      simp only [linInterpColPerm, of_apply, show ¬ (2 * β.val + 1 < r) by omega, hγ₀, ↓reduceIte,
        mul_one, U, z, floquetTridiag_apply, hγ₀_int]
      rw [linInterpSymbol_apply, linInterpCoeff_eq_tentStencil, linInterpCoeff_eq_tentStencil,
        linInterpCoeff_eq_tentStencil,
        show (α.val : ℤ) - (2 * (β.val : ℤ) + 1 - (r : ℤ)) =
          (0 * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ)) by ring,
        show -(r : ℤ) + (α.val : ℤ) - (2 * (β.val : ℤ) + 1 - (r : ℤ)) =
          (-1 * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ)) by ring,
        show (r : ℤ) + (α.val : ℤ) - (2 * (β.val : ℤ) + 1 - (r : ℤ)) =
          (1 * (r : ℤ) + (α.val : ℤ)) - (2 * (β.val : ℤ) + 1 - (r : ℤ)) by ring]
    · intro γ _ hγ
      simp [linInterpColPerm, show ¬ (2 * β.val + 1 < r) by omega,
        show γ.val + r ≠ 2 * β.val + 1 from fun h ↦ hγ (Fin.ext (by simp [γ₀]; omega))]
    · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma linInterpColPerm_odd_mul_conjTranspose (m : ℕ) (φ : ℝ) :
    linInterpColPerm (2 * m + 1) φ * (linInterpColPerm (2 * m + 1) φ)ᴴ = 1 := by
  ext γ₁ γ₂; have := γ₁.isLt; have := γ₂.isLt; rw [Matrix.mul_apply, Matrix.one_apply]
  rcases Nat.even_or_odd' γ₁.val with ⟨q, hq | hq⟩
  · let β₀ : Fin (2 * m + 1) := ⟨q + m, by omega⟩
    have hβ₀_val : β₀.val = q + m := rfl
    rw [Finset.sum_eq_single β₀]
    · simp only [linInterpColPerm, conjTranspose_apply, of_apply, hβ₀_val,
        show ¬ (2 * (q + m) + 1 < 2 * m + 1) by omega,
        show γ₁.val + (2 * m + 1) = 2 * (q + m) + 1 by omega, ↓reduceIte, one_mul, Fin.ext_iff]
      by_cases hγ₂_eq : γ₂.val + (2 * m + 1) = 2 * (q + m) + 1
      · simp [hγ₂_eq, show γ₁.val = γ₂.val by omega]
      · simp [hγ₂_eq, show γ₁.val ≠ γ₂.val by omega]
    · intro β _ hβ; by_cases hlt : 2 * β.val + 1 < 2 * m + 1
      · simp only [linInterpColPerm, of_apply, hlt, ↓reduceIte,
          show γ₁.val ≠ 2 * β.val + 1 by omega, zero_mul]
      · simp only [linInterpColPerm, of_apply, hlt, show γ₁.val + (2 * m + 1) ≠ 2 * β.val + 1 from
          fun h ↦ hβ (Fin.ext (by rw [hβ₀_val]; omega)), ↓reduceIte, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  · let β₀ : Fin (2 * m + 1) := ⟨q, by omega⟩
    have hβ₀_val : β₀.val = q := rfl
    rw [Finset.sum_eq_single β₀]
    · have hnorm : Complex.exp (-Complex.I * (φ : ℂ)) *
          star (Complex.exp (-Complex.I * (φ : ℂ))) = 1 := by
        rw [star_exp_neg_I, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
      simp only [linInterpColPerm, conjTranspose_apply, of_apply, hβ₀_val,
        show 2 * q + 1 < 2 * m + 1 by omega, hq, ↓reduceIte, Fin.ext_iff]
      by_cases hγ₂_eq : γ₂.val = 2 * q + 1
      · simp only [hγ₂_eq, ↓reduceIte]; exact hnorm
      · simp [hγ₂_eq, show 2 * q + 1 ≠ γ₂.val from Ne.symm hγ₂_eq]
    · intro β _ hβ; by_cases hlt : 2 * β.val + 1 < 2 * m + 1
      · simp only [linInterpColPerm, of_apply, hlt, show γ₁.val ≠ 2 * β.val + 1 from
          fun h ↦ hβ (Fin.ext (by rw [hβ₀_val]; omega)), ↓reduceIte, zero_mul]
      · simp only [linInterpColPerm, of_apply, hlt,
          show γ₁.val + (2 * m + 1) ≠ 2 * β.val + 1 by omega, ↓reduceIte, zero_mul]
    · intro habs; exact absurd (Finset.mem_univ _) habs

private lemma det_one_add_floquetShift (n : ℕ) (z : ℂ) :
    (1 + floquetShift (n + 1) z).det = 1 + (-1 : ℂ) ^ n * z := by
  rcases n with _ | k
  · rw [det_fin_one]; simp [floquetShift_apply]
  · let M : Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := 1 + floquetShift (k + 2) z
    change M.det = 1 + (-1 : ℂ) ^ (k + 1) * z; rw [det_succ_row_zero M]
    have h0_ne_last : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv
    rw [← Finset.sum_subset (Finset.subset_univ ({0, Fin.last (k + 1)} : Finset (Fin (k + 2))))]
    · rw [Finset.sum_pair h0_ne_last]
      have hM00 : M 0 0 = 1 := by simp [M, floquetShift_apply]
      have hM0L : M 0 (Fin.last (k + 1)) = z := by simp [M, floquetShift_apply, Fin.val_last]
      have hsub0 : (M.submatrix Fin.succ (Fin.succAbove 0)).det = 1 := by
        rw [Fin.succAbove_zero]
        let L := M.submatrix Fin.succ Fin.succ
        have htri : L.IsLowerTriangular := fun a b hab ↦ by
          change a < b at hab
          simp only [L, submatrix_apply, M, Matrix.add_apply, Matrix.one_apply, Fin.succ_inj,
            show a ≠ b from ne_of_lt hab, ↓reduceIte, floquetShift_apply, Fin.val_succ, zero_add]
          by_cases hlt : b.val + 1 + 1 < k + 2
          · simp [hlt, show a.val ≠ b.val + 1 by omega]
          · simp [hlt]
        rw [det_of_isLowerTriangular L htri]; refine Finset.prod_eq_one fun a _ ↦ ?_
        simp only [L, submatrix_apply, M, Matrix.add_apply, Matrix.one_apply, ↓reduceIte,
          floquetShift_apply, Fin.val_succ, Nat.ne_of_lt (Nat.lt_succ_self _), Nat.add_one_ne_zero,
          ite_self, add_zero]
      have hsubL : (M.submatrix Fin.succ (Fin.last (k + 1)).succAbove).det = 1 := by
        rw [Fin.succAbove_last]
        let U' := M.submatrix Fin.succ Fin.castSucc
        have htri : U'.IsUpperTriangular := fun a b hab ↦ by
          change b < a at hab
          simp only [U', submatrix_apply, M, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff,
            Fin.val_succ, Fin.val_castSucc, show a.val + 1 ≠ b.val by omega, ↓reduceIte,
            floquetShift_apply, show b.val + 1 < k + 2 by have := b.isLt; omega,
            show a.val + 1 ≠ b.val + 1 by omega, add_zero]
        rw [det_of_isUpperTriangular htri]; refine Finset.prod_eq_one fun a _ ↦ ?_
        simp only [U', submatrix_apply, M, Matrix.add_apply, Matrix.one_apply, Fin.ext_iff,
          Fin.val_succ, Fin.val_castSucc, show a.val + 1 ≠ a.val by omega, ↓reduceIte,
          floquetShift_apply, show a.val + 1 < k + 2 by have := a.isLt; omega, zero_add]
      rw [hM00, hM0L, hsub0, hsubL]; simp [Fin.val_last]
    · intro j _ hj; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : (0 : Fin (k + 2)) ≠ j := Ne.symm hj.1
      have hne : j.val ≠ k + 1 := fun h ↦ hj.2 (Fin.ext (by simpa [Fin.val_last] using h))
      have hlt : j.val + 1 < k + 2 := by have := j.isLt; omega
      have hM0j : M 0 j = 0 := by
        simp only [M, Matrix.add_apply, Matrix.one_apply, hj0, ↓reduceIte,
          floquetShift_apply, hlt, Fin.val_zero, Nat.zero_ne_add_one, add_zero]
      rw [hM0j, mul_zero, zero_mul]

/-- Analytic determinant identity for all odd degrees `r = 2 * m + 1` and all `θ : ℝ`:
$\det\big(\mathbf{p}_{L_{2m+1}}(\theta + \pi)\mathbf{p}_{L_{2m+1}}(\theta + \pi)^{\mathrm{H}}\big)
= e^{-2i\theta}(e^{i\theta} - 1)^4$. -/
theorem det_linInterpSymbol_odd_add_pi_mul_conjTranspose (m : ℕ) (θ : ℝ) :
    ((linInterpSymbol (2 * m + 1) (θ + Real.pi)) *
      (linInterpSymbol (2 * m + 1) (θ + Real.pi))ᴴ).det =
      Complex.exp (-2 * Complex.I * (θ : ℂ)) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ 4 := by
  let φ := θ + Real.pi; let z := Complex.exp (Complex.I * (φ : ℂ))
  let A := 1 + floquetShift (2 * m + 1) z; let H := A * Aᴴ
  let Q := linInterpColPerm (2 * m + 1) φ
  have hP : linInterpSymbol (2 * m + 1) φ = H * Q :=
    linInterpSymbol_eq_floquet_mul_colPerm (2 * m + 1) φ
  have hHH : Hᴴ = H := by dsimp only [H]; rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hprod : (linInterpSymbol (2 * m + 1) φ) * (linInterpSymbol (2 * m + 1) φ)ᴴ = H * H := by
    rw [hP, conjTranspose_mul, hHH]
    calc H * Q * (Qᴴ * H) = H * (Q * Qᴴ) * H := by simp only [Matrix.mul_assoc]
      _ = H * H := by rw [linInterpColPerm_odd_mul_conjTranspose, Matrix.mul_one]
  have hdetA : A.det = 1 - Complex.exp (Complex.I * (θ : ℂ)) := by
    dsimp only [A, z, φ]
    rw [det_one_add_floquetShift (2 * m), Even.neg_one_pow ⟨m, Nat.two_mul m⟩,
      one_mul, exp_I_add_pi θ, sub_eq_add_neg]
  have hdetH : H.det = -Complex.exp (-Complex.I * (θ : ℂ)) *
      (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ 2 := by
    dsimp only [H]; rw [det_mul, det_conjTranspose, hdetA, star_sub, star_one, star_exp_I]
    have hzw : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
      rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
    linear_combination (1 - Complex.exp (Complex.I * (θ : ℂ))) * hzw.symm
  change ((linInterpSymbol (2 * m + 1) φ) * (linInterpSymbol (2 * m + 1) φ)ᴴ).det = _
  rw [hprod, det_mul, hdetH]
  have hexp2 : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) =
      Complex.exp (-2 * Complex.I * (θ : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
  calc (-Complex.exp (-Complex.I * (θ : ℂ)) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ 2) *
        (-Complex.exp (-Complex.I * (θ : ℂ)) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ 2)
      = (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ))) *
          (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ 4 := by ring
    _ = Complex.exp (-2 * Complex.I * (θ : ℂ)) *
          (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ 4 := by rw [hexp2]

/-- Real trigonometric form of the odd-degree determinant identity:
$\det\big(\mathbf{p}_{L_{2m+1}}(\theta + \pi)\mathbf{p}_{L_{2m+1}}(\theta + \pi)^{\mathrm{H}}\big)
= 16 \sin^4(\theta / 2)$ for all `m : ℕ` and `θ : ℝ`. -/
theorem det_linInterpSymbol_odd_add_pi_mul_conjTranspose_eq_sin_pow (m : ℕ) (θ : ℝ) :
    ((linInterpSymbol (2 * m + 1) (θ + Real.pi)) *
      (linInterpSymbol (2 * m + 1) (θ + Real.pi))ᴴ).det =
      ((16 * Real.sin (θ / 2) ^ 4 : ℝ) : ℂ) := by
  rw [det_linInterpSymbol_odd_add_pi_mul_conjTranspose]
  let h : ℝ := θ / 2
  have hh_diff : Complex.exp (Complex.I * (h : ℂ)) - Complex.exp (-Complex.I * (h : ℂ)) =
      2 * Complex.I * (Real.sin h : ℂ) := by
    rw [show Complex.I * (h : ℂ) = (h : ℂ) * Complex.I by ring,
      show -Complex.I * (h : ℂ) = ((-h : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]; ring
  have hfactor : Complex.exp (-Complex.I * (h : ℂ)) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) =
      Complex.exp (Complex.I * (h : ℂ)) - Complex.exp (-Complex.I * (h : ℂ)) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 1; congr 1; dsimp only [h]; push_cast; ring
  have hexp4 : Complex.exp (-Complex.I * (h : ℂ)) ^ 4 =
      Complex.exp (-2 * Complex.I * (θ : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; dsimp only [h]; push_cast; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  calc Complex.exp (-2 * Complex.I * (θ : ℂ)) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) ^ 4
      = (Complex.exp (-Complex.I * (h : ℂ)) * (Complex.exp (Complex.I * (θ : ℂ)) - 1)) ^ 4 := by
        rw [mul_pow, hexp4]
    _ = (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) ^ 4 := by rw [hfactor, hh_diff]
    _ = 16 * Complex.I ^ 4 * (Real.sin (θ / 2) : ℂ) ^ 4 := by ring
    _ = ((16 * Real.sin (θ / 2) ^ 4 : ℝ) : ℂ) := by
        rw [hI4, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]

/-- Explicit $2 \times 2$ matrix formula for `linInterpSymbol 2 θ`:
$\mathbf{p}_{L_2}(\theta) = \begin{bmatrix} 1 + e^{-i\theta} & e^{i\theta} + 1 \\
2 e^{-i\theta} & 2 \end{bmatrix}$. -/
theorem linInterpSymbol_two (θ : ℝ) :
    linInterpSymbol 2 θ = of fun i j : Fin 2 ↦
      if i = 0 then
        if j = 0 then 1 + Complex.exp (-Complex.I * (θ : ℂ))
        else Complex.exp (Complex.I * (θ : ℂ)) + 1
      else if j = 0 then 2 * Complex.exp (-Complex.I * (θ : ℂ)) else 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [linInterpSymbol_apply, linInterpCoeff_apply] <;>
    ring

/-- For all `θ : ℝ`, `linInterpSymbol 2 (θ + Real.pi)` has determinant `0`. -/
theorem det_linInterpSymbol_two_add_pi (θ : ℝ) :
    (linInterpSymbol 2 (θ + Real.pi)).det = 0 :=
  det_linInterpSymbol_two_mul (m := 1) zero_lt_one (θ + Real.pi)

/-- Explicit nullvector identity $\mathbf{p}_{L_2}(\theta + \pi) [1, e^{-i\theta}]^\top = 0$ for
all `θ : ℝ`. -/
theorem linInterpSymbol_two_add_pi_mulVec_null (θ : ℝ) :
    linInterpSymbol 2 (θ + Real.pi) *ᵥ ![1, Complex.exp (-Complex.I * (θ : ℂ))] = 0 := by
  have hzw : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext i; fin_cases i
  · rw [linInterpSymbol_two]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, of_apply,
      ↓reduceIte, h10, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, Pi.zero_apply, exp_neg_I_add_pi, exp_I_add_pi]
    linear_combination -hzw
  · rw [linInterpSymbol_two]
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Fin.mk_one, Fin.isValue, of_apply,
      h10, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      mul_one, Pi.zero_apply, exp_neg_I_add_pi]; ring

/-- Zero is an eigenvalue of `linInterpSymbol 2 (θ + Real.pi)` for every `θ : ℝ`. -/
theorem hasEigenvalue_zero_linInterpSymbol_two_add_pi (θ : ℝ) :
    Module.End.HasEigenvalue (toLin' (linInterpSymbol 2 (θ + Real.pi))) 0 :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr
      (by rw [zero_smul, toLin'_apply, linInterpSymbol_two_add_pi_mulVec_null]),
      fun h0 ↦ one_ne_zero (congrFun h0 0)⟩

end EvenOddAndDegreeTwo

end Papers.arxiv_2101_06434
