module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Pandey, Shibabrat Naik, Srihari
   Keshavamurthy, "Influence of low frequency modes on dynamical concertedness in double proton
   transfer dynamics", arXiv:2108.02398 (v1), https://arxiv.org/abs/2108.02398, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106326. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2108_02398.LinearStability
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Stability of the Reactant, Product, and Intermediate Wells

This module formalizes the `C-C-C` linear stability, mode-block decoupling, exact characteristic
polynomials, `λ'`- and `λ`-invariance, benchmark frequencies, and Footnote 1 harmonic degeneracy
condition at the reactant, product, and intermediate minima under standard Lean axioms.

## Main declarations

- `jacobian3D_reactantMin_decoupled`, `jacobian3D_productMin_decoupled`,
  `charpoly_jacobian3D_reactantMin`, `charpoly_jacobian3D_productMin`,
  `reactantMin_ccc_stability`, `productMin_ccc_stability`: `(X_a, P_a)` decoupling, quartic
  factorization, and `C-C-C` stability at `reactantMin` and `productMin`.
- `reactantMin_lam'_invariant`, `productMin_lam'_invariant`: `λ'`-invariance of `jacobian3D`,
  characteristic polynomials, and complex spectrum at `reactantMin` and `productMin`.
- `benchmark_reactantMin_frequencies`, `footnote1_harmonic_degeneracy_iff`,
  `benchmark_footnote1_degeneracy_ratio`: Section 3.1–3.2 frequencies and Footnote 1 resonance.
- `jacobian3D_intermediateMin1_decoupled`, `jacobian3D_intermediateMin2_decoupled`,
  `charpoly_jacobian3D_intermediateMin1`, `charpoly_jacobian3D_intermediateMin2`,
  `intermediateMin_ccc_stability`, `intermediateMin1_lam_invariant`,
  `intermediateMin2_lam_invariant`: decoupling, `C-C-C` stability, and `λ`-invariance at
  `I_1, I_2`.

## Source correspondence

- `manuscript.tex`, Section 2
  (`tab:eqpt_energy_stab_scaledham3dof`), Section 3.1 (Footnote 1), Section 3.2, Section 3.3, and
  Appendix B (`jacobian_vf`, Eq. `eqn:jacobian_3dof`).
-/

namespace Papers.arxiv_2108_02398

noncomputable section

public section

/-! ### Block Characteristic Polynomial and `C-C-C` Spectral Helpers -/

private theorem sign_sumComm_fin2 :
    Equiv.Perm.sign (Equiv.sumComm (Fin 2) (Fin 2)) = 1 := by
  have heq :
      Equiv.sumComm (Fin 2) (Fin 2) =
        Equiv.swap (Sum.inl (0 : Fin 2)) (Sum.inr 0) *
          Equiv.swap (Sum.inl (1 : Fin 2)) (Sum.inr 1) := by
    ext x; rcases x with i | i <;> fin_cases i <;> rfl
  rw [heq, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  norm_num

private theorem charpoly_decoupledPlusCoupled (ωdec2 A b c B s : ℝ) (hs : s ^ 2 = 1)
    (hB : A * c - b ^ 2 = B) :
    (Matrix.fromBlocks (companion2 (-ωdec2)) 0 0
      (Matrix.fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℝ) 1
        (-!![A, s * b; s * b, c]) 0)).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C ωdec2) *
        (Polynomial.X ^ 4 + Polynomial.C (A + c) * Polynomial.X ^ 2 + Polynomial.C B) := by
  rw [Matrix.charpoly_fromBlocks_zero₁₂, charpoly_companion2, map_neg, sub_neg_eq_add,
    charpoly_fromBlocks_zero_one sign_sumComm_fin2]
  congr 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.map_apply, Matrix.of_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ↓reduceIte]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h01, h10, ↓reduceIte, zero_add]
  have hs2 :
      (Polynomial.C (s * b) : Polynomial ℝ) * Polynomial.C (s * b) = Polynomial.C (b ^ 2) := by
    rw [← map_mul]; congr 1
    calc
      s * b * (s * b) = s ^ 2 * b ^ 2 := by ring
      _ = 1 * b ^ 2 := by rw [hs]
      _ = b ^ 2 := one_mul _
  rw [hs2, ← hB]
  simp only [map_add, map_sub, map_mul, map_pow]
  ring

private theorem quartic_factor_ccc (A c B disc : ℝ) (hdisc : disc = (A + c) ^ 2 - 4 * B)
    (hnonneg : 0 ≤ disc) :
    let μpos := (A + c + Real.sqrt disc) / 2
    let μneg := (A + c - Real.sqrt disc) / 2
    (Polynomial.X ^ 4 + Polynomial.C (A + c) * Polynomial.X ^ 2 + Polynomial.C B : Polynomial ℝ) =
      (Polynomial.X ^ 2 + Polynomial.C μpos) * (Polynomial.X ^ 2 + Polynomial.C μneg) := by
  intro μpos μneg
  have hsum : μpos + μneg = A + c := by simp only [μpos, μneg]; ring
  have hprod : μpos * μneg = B := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hnonneg
    calc
      μpos * μneg = ((A + c) ^ 2 - Real.sqrt disc ^ 2) / 4 := by simp only [μpos, μneg]; ring
      _ = ((A + c) ^ 2 - disc) / 4 := by rw [hsq]
      _ = B := by rw [hdisc]; ring
  rw [← hsum, ← hprod]
  simp only [map_add, map_mul]
  ring

private theorem quartic_roots_pos {A c B : ℝ} (hA : 0 < A) (hc : 0 < c) (hB : 0 < B)
    (hdisc : 4 * B ≤ (A + c) ^ 2) :
    let disc := (A + c) ^ 2 - 4 * B
    let μpos := (A + c + Real.sqrt disc) / 2
    let μneg := (A + c - Real.sqrt disc) / 2
    0 ≤ disc ∧ 0 < μneg ∧ μneg ≤ μpos ∧ 0 < μpos := by
  intro disc μpos μneg
  have hnonneg : 0 ≤ disc := sub_nonneg.mpr hdisc
  have hsqrt : 0 ≤ Real.sqrt disc := Real.sqrt_nonneg _
  have hμpos : 0 < μpos := by dsimp only [μpos]; linarith
  have hle : μneg ≤ μpos := by dsimp only [μpos, μneg]; linarith
  have hprod : μpos * μneg = B := by
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hnonneg
    calc
      μpos * μneg = ((A + c) ^ 2 - Real.sqrt disc ^ 2) / 4 := by simp only [μpos, μneg]; ring
      _ = ((A + c) ^ 2 - disc) / 4 := by rw [hsq]
      _ = B := by dsimp only [disc]; ring
  exact ⟨hnonneg, pos_of_mul_pos_right (by rw [hprod]; exact hB) (le_of_lt hμpos), hle, hμpos⟩

private theorem spectrum_ccc_of_charpoly {J : Matrix (Fin 6) (Fin 6) ℝ} {ωdec2 A c B : ℝ}
    (hcp :
      J.charpoly =
        (Polynomial.X ^ 2 + Polynomial.C ωdec2) *
          (Polynomial.X ^ 4 + Polynomial.C (A + c) * Polynomial.X ^ 2 + Polynomial.C B))
    (hω : 0 < ωdec2) (hA : 0 < A) (hc : 0 < c) (hB : 0 < B)
    (hdisc : 4 * B ≤ (A + c) ^ 2) :
    ∀ r ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)), r ≠ 0 ∧ r.re = 0 := by
  let disc := (A + c) ^ 2 - 4 * B
  let μpos := (A + c + Real.sqrt disc) / 2
  let μneg := (A + c - Real.sqrt disc) / 2
  obtain ⟨hnonneg, hμneg, _, hμpos⟩ := quartic_roots_pos hA hc hB hdisc
  rw [quartic_factor_ccc A c B disc rfl hnonneg] at hcp
  intro r hr
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.charpoly_map, hcp] at hr
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero] at hr
  have hroot (m : ℝ) (hm : 0 < m) (hrm : r ^ 2 + (m : ℂ) = 0) : r ≠ 0 ∧ r.re = 0 := by
    have h1 : r ^ 2 = -((m : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left hrm
    have hne : r ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by decide)] at h1
      exact (ne_of_gt hm) (Complex.ofReal_eq_zero.mp (neg_eq_zero.mp h1.symm))
    have him : (Complex.I * Real.sqrt m) ^ 2 = -((m : ℝ) : ℂ) := by
      calc
        (Complex.I * Real.sqrt m) ^ 2 = Complex.I ^ 2 * ((Real.sqrt m : ℝ) : ℂ) ^ 2 := by ring
        _ = (-1) * ((Real.sqrt m ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; rfl
        _ = -((m : ℝ) : ℂ) := by rw [Real.sq_sqrt (le_of_lt hm)]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h1.trans him.symm) with rfl | rfl <;>
      exact ⟨hne, by simp⟩
  rcases hr with h1 | h2 | h3
  · exact hroot ωdec2 hω h1
  · exact hroot μpos hμpos h2
  · exact hroot μneg hμneg h3

private theorem jacobian3D_spectral_congr {p₁ p₂ : DptParameters} {z₁ z₂ : PhasePoint}
    (hJ : jacobian3D p₁ z₁ = jacobian3D p₂ z₂) :
    jacobian3D p₁ z₁ = jacobian3D p₂ z₂ ∧
      (jacobian3D p₁ z₁).charpoly = (jacobian3D p₂ z₂).charpoly ∧
      ((jacobian3D p₁ z₁).map (algebraMap ℝ ℂ)).charpoly =
        ((jacobian3D p₂ z₂).map (algebraMap ℝ ℂ)).charpoly ∧
      spectrum ℂ ((jacobian3D p₁ z₁).map (algebraMap ℝ ℂ)) =
        spectrum ℂ ((jacobian3D p₂ z₂).map (algebraMap ℝ ℂ)) := by
  refine ⟨hJ, ?_, ?_, ?_⟩ <;> rw [hJ]

/-! ### Reactant and Product Minima (`C-C-C`, `λ'`-Independence, Footnote 1) -/

private def reactantBlockEquiv : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 6 where
  toFun
    | Sum.inl 0 => 1
    | Sum.inl 1 => 4
    | Sum.inr (Sum.inl 0) => 0
    | Sum.inr (Sum.inl 1) => 2
    | Sum.inr (Sum.inr 0) => 3
    | Sum.inr (Sum.inr 1) => 5
  invFun
    | 0 => Sum.inr (Sum.inl 0)
    | 1 => Sum.inl 0
    | 2 => Sum.inr (Sum.inl 1)
    | 3 => Sum.inr (Sum.inr 0)
    | 4 => Sum.inl 1
    | 5 => Sum.inr (Sum.inr 1)
  left_inv := by rintro (i | (i | i)) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Block decoupling at the reactant minimum: the `(X_a, P_a)` subspace (indices `1, 4`) decouples
completely from `(X_s, Y, P_s, P_y)`, has entries `0, 1` and
`-4 (R̄ (ΔX_s)^2 - ᾱ_a (ΔX_a)^2), 0` independent of `(p.lam, p.lam', p.ωY)`, and has strictly
positive restoring constant `ω_a^2 = 8 (1 + D + 2 G) / (M (1 - D)) > 0`. -/
theorem jacobian3D_reactantMin_decoupled {p : DptParameters} (ha : p.IsAdmissible)
    (hs : p.IsSymmetricMass) :
    let J := jacobian3D p (reactantMin p)
    J 1 1 = 0 ∧ J 1 4 = 1 ∧
      J 4 1 = -4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2) ∧ J 4 4 = 0 ∧
      4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2) =
        8 * (1 + p.D + 2 * p.G) / (p.totalMass * (1 - p.D)) ∧
      0 < 4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2) ∧
      (∀ i : Fin 6, i ≠ 1 → i ≠ 4 → J i 1 = 0 ∧ J i 4 = 0 ∧ J 1 i = 0 ∧ J 4 i = 0) := by
  intro J
  have hm : p.m1 = p.m2 := (DptParameters.isSymmetricMass_iff p).mp hs
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  have h1D : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  have hformula : 4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2) =
      8 * (1 + p.D + 2 * p.G) / (p.totalMass * (1 - p.D)) := by
    simp only [DptParameters.rBar_eq, DptParameters.alphaBarA_eq, ha.deltaXs_sq, ha.deltaXa_sq]
    field_simp [hM, h1D]
    ring
  have hpos : 0 < 4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2) := by
    rw [hformula]
    have hD1 : -(2 * p.G) < p.D := (abs_lt.mp ha.abs_D_lt).1
    exact div_pos (by linarith) (mul_pos ha.totalMass_pos ha.one_sub_D_pos)
  refine ⟨by simp [J, jacobian3D_apply], by simp [J, jacobian3D_apply], ?_,
    by simp [J, jacobian3D_apply], hformula, hpos, ?_⟩
  · simp only [J, jacobian3D_apply, reactantMin_def]; ring
  · intro i hi1 hi4
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq,
        not_true_eq_false] at hi1 hi4 <;>
      simp [J, jacobian3D_apply, reactantMin_def, hm]

/-- Block decoupling at the product minimum: identical `(X_a, P_a)` block structure to the
reactant minimum, independent of `(p.lam, p.lam', p.ωY)`. -/
theorem jacobian3D_productMin_decoupled {p : DptParameters} (hs : p.IsSymmetricMass) :
    let J := jacobian3D p (productMin p)
    J 1 1 = 0 ∧ J 1 4 = 1 ∧
      J 4 1 = -4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2) ∧ J 4 4 = 0 ∧
      (∀ i : Fin 6, i ≠ 1 → i ≠ 4 → J i 1 = 0 ∧ J i 4 = 0 ∧ J 1 i = 0 ∧ J 4 i = 0) := by
  intro J
  have hm : p.m1 = p.m2 := (DptParameters.isSymmetricMass_iff p).mp hs
  refine ⟨by simp [J, jacobian3D_apply], by simp [J, jacobian3D_apply], ?_,
    by simp [J, jacobian3D_apply], ?_⟩
  · simp only [J, jacobian3D_apply, productMin_def]; ring
  · intro i hi1 hi4
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq,
        not_true_eq_false] at hi1 hi4 <;>
      simp [J, jacobian3D_apply, productMin_def, hm]

private theorem charpoly_jacobian3D_reactOrProd {p : DptParameters} (hs : p.IsSymmetricMass)
    (hω : p.ωY ≠ 0) (s : ℝ) (hs2 : s ^ 2 = 1) :
    let z : PhasePoint := ⟨s * p.deltaXs, 0, p.lam / p.ωY ^ 2 * p.deltaXs ^ 2, 0, 0, 0⟩
    let ωa2 := 4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2)
    let A := 4 * p.deltaXs ^ 2 * (2 * p.alphaBarS + p.lam ^ 2 / p.ωY ^ 2)
    (jacobian3D p z).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C ωa2) *
        (Polynomial.X ^ 4 + Polynomial.C (A + p.ωY ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (8 * p.alphaBarS * p.deltaXs ^ 2 * p.ωY ^ 2)) := by
  intro z ωa2 A
  have hdm : p.massDiff = 0 := hs.massDiff_eq_zero
  have hω2 : p.ωY ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hpow : (s * p.deltaXs) ^ 2 = p.deltaXs ^ 2 := by rw [mul_pow, hs2, one_mul]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let b := 2 * p.lam * p.deltaXs
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![A, (-s) * b; (-s) * b, p.ωY ^ 2]
  have hblock :
      Matrix.reindex reactantBlockEquiv.symm reactantBlockEquiv.symm (jacobian3D p z) =
        Matrix.fromBlocks (companion2 (-ωa2)) 0 0 (Matrix.fromBlocks 0 1 (-K) 0) := by
    ext (i | (i | i)) (j | (j | j)) <;>
      fin_cases i <;> fin_cases j <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        reactantBlockEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, companion2_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply,
        K, Matrix.cons_val_zero, Matrix.cons_val_one, jacobian3D_apply, z, hdm, zero_div, ωa2,
        A, b, Fin.zero_eta, Fin.mk_one, Fin.isValue, h01, h10, ↓reduceIte] <;>
      (try simp only [hpow]) <;>
      ring
  rw [← Matrix.charpoly_reindex reactantBlockEquiv.symm (jacobian3D p z), hblock]
  refine charpoly_decoupledPlusCoupled ωa2 A b (p.ωY ^ 2)
    (8 * p.alphaBarS * p.deltaXs ^ 2 * p.ωY ^ 2) (-s) (by rw [neg_sq, hs2]) ?_
  dsimp only [A, b]
  field_simp [hω2]
  ring

/-- Exact real characteristic polynomial of the Jacobian at the reactant minimum, factoring into
the decoupled `(X_a, P_a)` center block and the coupled `(X_s, Y)` quartic polynomial,
independent of `p.lam'` (Section 3.2 and 3.3). -/
theorem charpoly_jacobian3D_reactantMin {p : DptParameters} (hs : p.IsSymmetricMass)
    (hω : p.ωY ≠ 0) :
    let ωa2 := 4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2)
    let A := 4 * p.deltaXs ^ 2 * (2 * p.alphaBarS + p.lam ^ 2 / p.ωY ^ 2)
    (jacobian3D p (reactantMin p)).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C ωa2) *
        (Polynomial.X ^ 4 + Polynomial.C (A + p.ωY ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (8 * p.alphaBarS * p.deltaXs ^ 2 * p.ωY ^ 2)) := by
  have hz :
      reactantMin p = ⟨(-1) * p.deltaXs, 0, p.lam / p.ωY ^ 2 * p.deltaXs ^ 2, 0, 0, 0⟩ := by
    rw [reactantMin_def]; simp
  rw [hz]
  exact charpoly_jacobian3D_reactOrProd hs hω (-1) (by norm_num)

/-- Exact real characteristic polynomial of the Jacobian at the product minimum, coinciding with
that at the reactant minimum and independent of `p.lam'`. -/
theorem charpoly_jacobian3D_productMin {p : DptParameters} (hs : p.IsSymmetricMass)
    (hω : p.ωY ≠ 0) :
    let ωa2 := 4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2)
    let A := 4 * p.deltaXs ^ 2 * (2 * p.alphaBarS + p.lam ^ 2 / p.ωY ^ 2)
    (jacobian3D p (productMin p)).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C ωa2) *
        (Polynomial.X ^ 4 + Polynomial.C (A + p.ωY ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (8 * p.alphaBarS * p.deltaXs ^ 2 * p.ωY ^ 2)) := by
  have hz :
      productMin p = ⟨1 * p.deltaXs, 0, p.lam / p.ωY ^ 2 * p.deltaXs ^ 2, 0, 0, 0⟩ := by
    rw [productMin_def]; simp
  rw [hz]
  exact charpoly_jacobian3D_reactOrProd hs hω 1 (by norm_num)

private theorem reactant_disc_identity {p : DptParameters} (hω : p.ωY ≠ 0) :
    let A := 4 * p.deltaXs ^ 2 * (2 * p.alphaBarS + p.lam ^ 2 / p.ωY ^ 2)
    (A + p.ωY ^ 2) ^ 2 - 4 * (8 * p.alphaBarS * p.deltaXs ^ 2 * p.ωY ^ 2) =
      (A - p.ωY ^ 2) ^ 2 + 16 * p.lam ^ 2 * p.deltaXs ^ 2 := by
  intro A
  have hω2 : p.ωY ^ 2 ≠ 0 := pow_ne_zero 2 hω
  dsimp only [A]; field_simp [hω2]; ring

private theorem reactant_well_pos_bounds {p : DptParameters} (ha : p.IsAdmissible) :
    let A := 4 * p.deltaXs ^ 2 * (2 * p.alphaBarS + p.lam ^ 2 / p.ωY ^ 2)
    let B := 8 * p.alphaBarS * p.deltaXs ^ 2 * p.ωY ^ 2
    0 < A ∧ 0 < p.ωY ^ 2 ∧ 0 < B ∧ 4 * B ≤ (A + p.ωY ^ 2) ^ 2 := by
  intro A B
  have hdisc_id := reactant_disc_identity ha.ωY_ne_zero (p := p)
  have hdisc_nn : 0 ≤ (A - p.ωY ^ 2) ^ 2 + 16 * p.lam ^ 2 * p.deltaXs ^ 2 := by positivity
  have h1 := ha.deltaXs_pos; have h2 := ha.alphaBarS_pos; have h3 := ha.ωY_pos
  have h4 : 0 ≤ p.lam ^ 2 / p.ωY ^ 2 := by positivity
  refine ⟨by dsimp only [A]; positivity, sq_pos_of_pos h3, by dsimp only [B]; positivity, ?_⟩
  linarith [hdisc_id, hdisc_nn]

/-- Linear `C-C-C` stability of the reactant minimum: the coupled quartic factors over `ℝ` with
positive roots `0 < μ_neg ≤ μ_pos`, and every complex eigenvalue `r` satisfies `r ≠ 0 ∧ r.re = 0`.
-/
theorem reactantMin_ccc_stability {p : DptParameters} (ha : p.IsAdmissible)
    (hs : p.IsSymmetricMass) :
    let ωa2 := 4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2)
    let A := 4 * p.deltaXs ^ 2 * (2 * p.alphaBarS + p.lam ^ 2 / p.ωY ^ 2)
    let disc := (A - p.ωY ^ 2) ^ 2 + 16 * p.lam ^ 2 * p.deltaXs ^ 2
    let μpos := (A + p.ωY ^ 2 + Real.sqrt disc) / 2
    let μneg := (A + p.ωY ^ 2 - Real.sqrt disc) / 2
    0 < μneg ∧ μneg ≤ μpos ∧
      (Polynomial.X ^ 4 + Polynomial.C (A + p.ωY ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C (8 * p.alphaBarS * p.deltaXs ^ 2 * p.ωY ^ 2) : Polynomial ℝ) =
        (Polynomial.X ^ 2 + Polynomial.C μpos) * (Polynomial.X ^ 2 + Polynomial.C μneg) ∧
      0 < ωa2 ∧
      ∀ r ∈ spectrum ℂ ((jacobian3D p (reactantMin p)).map (algebraMap ℝ ℂ)),
        r ≠ 0 ∧ r.re = 0 := by
  intro ωa2 A disc μpos μneg
  have hω := ha.ωY_ne_zero
  have hωa2 := (jacobian3D_reactantMin_decoupled ha hs).2.2.2.2.2.1
  have hdisc_id := reactant_disc_identity hω (p := p)
  have hdisc_nn : 0 ≤ disc := by dsimp only [disc]; positivity
  obtain ⟨hA, hc, hB, hle⟩ := reactant_well_pos_bounds ha
  obtain ⟨_, hμneg, hμle, _⟩ := quartic_roots_pos hA hc hB hle
  have hfac := quartic_factor_ccc (A := A) (c := p.ωY ^ 2)
    (B := 8 * p.alphaBarS * p.deltaXs ^ 2 * p.ωY ^ 2) (disc := disc) hdisc_id.symm hdisc_nn
  dsimp only [μpos, μneg, disc]; rw [hdisc_id] at hμneg hμle
  exact ⟨hμneg, hμle, hfac, hωa2,
    spectrum_ccc_of_charpoly (charpoly_jacobian3D_reactantMin hs hω) hωa2 hA hc hB hle⟩

/-- Linear `C-C-C` stability of the product minimum: every complex eigenvalue `r` satisfies
`r ≠ 0 ∧ r.re = 0`. -/
theorem productMin_ccc_stability {p : DptParameters} (ha : p.IsAdmissible)
    (hs : p.IsSymmetricMass) :
    ∀ r ∈ spectrum ℂ ((jacobian3D p (productMin p)).map (algebraMap ℝ ℂ)),
      r ≠ 0 ∧ r.re = 0 := by
  have hωa2 := (jacobian3D_reactantMin_decoupled ha hs).2.2.2.2.2.1
  obtain ⟨hA, hc, hB, hle⟩ := reactant_well_pos_bounds ha
  exact spectrum_ccc_of_charpoly (charpoly_jacobian3D_productMin hs ha.ωY_ne_zero)
    hωa2 hA hc hB hle

/-- Explicit `λ'`-invariance at the reactant minimum: varying `p.lam'` leaves the Jacobian,
its real and complex characteristic polynomials, and its complex spectrum unchanged (Section 3.3,
Fig. `fig:mag_eigenvalues`). -/
theorem reactantMin_lam'_invariant (p : DptParameters) (lam'₁ lam'₂ : ℝ) :
    let p₁ : DptParameters := { p with lam' := lam'₁ }
    let p₂ : DptParameters := { p with lam' := lam'₂ }
    jacobian3D p₁ (reactantMin p₁) = jacobian3D p₂ (reactantMin p₂) ∧
      (jacobian3D p₁ (reactantMin p₁)).charpoly =
        (jacobian3D p₂ (reactantMin p₂)).charpoly ∧
      ((jacobian3D p₁ (reactantMin p₁)).map (algebraMap ℝ ℂ)).charpoly =
        ((jacobian3D p₂ (reactantMin p₂)).map (algebraMap ℝ ℂ)).charpoly ∧
      spectrum ℂ ((jacobian3D p₁ (reactantMin p₁)).map (algebraMap ℝ ℂ)) =
        spectrum ℂ ((jacobian3D p₂ (reactantMin p₂)).map (algebraMap ℝ ℂ)) :=
  jacobian3D_spectral_congr <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jacobian3D_apply, reactantMin_def, DptParameters.massDiff_eq,
        DptParameters.totalMass_eq, DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq,
        DptParameters.rBar_eq, DptParameters.deltaXs_eq, DptParameters.deltaXa_eq]

/-- Explicit `λ'`-invariance at the product minimum: varying `p.lam'` leaves the Jacobian,
its real and complex characteristic polynomials, and its complex spectrum unchanged (Section 3.3,
Fig. `fig:mag_eigenvalues`). -/
theorem productMin_lam'_invariant (p : DptParameters) (lam'₁ lam'₂ : ℝ) :
    let p₁ : DptParameters := { p with lam' := lam'₁ }
    let p₂ : DptParameters := { p with lam' := lam'₂ }
    jacobian3D p₁ (productMin p₁) = jacobian3D p₂ (productMin p₂) ∧
      (jacobian3D p₁ (productMin p₁)).charpoly =
        (jacobian3D p₂ (productMin p₂)).charpoly ∧
      ((jacobian3D p₁ (productMin p₁)).map (algebraMap ℝ ℂ)).charpoly =
        ((jacobian3D p₂ (productMin p₂)).map (algebraMap ℝ ℂ)).charpoly ∧
      spectrum ℂ ((jacobian3D p₁ (productMin p₁)).map (algebraMap ℝ ℂ)) =
        spectrum ℂ ((jacobian3D p₂ (productMin p₂)).map (algebraMap ℝ ℂ)) :=
  jacobian3D_spectral_congr <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jacobian3D_apply, productMin_def, DptParameters.massDiff_eq,
        DptParameters.totalMass_eq, DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq,
        DptParameters.rBar_eq, DptParameters.deltaXs_eq, DptParameters.deltaXa_eq]

/-- Benchmark reactant-well harmonic frequencies (Section 3.2): `ω_a^2 = 124 / 17` (`≈ 2.70`),
and for `lam = 3 / 10`, `√μ_pos ∈ (5.49, 5.51)` at `ωY = 0.2` and `√μ_pos ∈ (2.99, 3.00)`
(`≈ 3.0`) at `ωY = 0.5`. -/
theorem benchmark_reactantMin_frequencies :
    let p := benchmarkParameters
    let ωa2 := 4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2)
    let μposOf (ω : ℝ) :=
      let q : DptParameters := { p with ωY := ω }
      let A := 4 * q.deltaXs ^ 2 * (2 * q.alphaBarS + q.lam ^ 2 / q.ωY ^ 2)
      let disc := (A - q.ωY ^ 2) ^ 2 + 16 * q.lam ^ 2 * q.deltaXs ^ 2
      (A + q.ωY ^ 2 + Real.sqrt disc) / 2
    ωa2 = 124 / 17 ∧
      (2.70 : ℝ) < Real.sqrt ωa2 ∧ Real.sqrt ωa2 < 2.71 ∧
      (5.49 : ℝ) < Real.sqrt (μposOf (2 / 10)) ∧ Real.sqrt (μposOf (2 / 10)) < 5.51 ∧
      (2.99 : ℝ) < Real.sqrt (μposOf (5 / 10)) ∧ Real.sqrt (μposOf (5 / 10)) < 3.00 := by
  intro p ωa2 μposOf
  have ha := benchmarkParameters_isAdmissible
  have hωa2 : ωa2 = 124 / 17 := by
    dsimp only [ωa2]
    rw [(jacobian3D_reactantMin_decoupled ha benchmarkParameters_isSymmetricMass).2.2.2.2.1]
    simp only [DptParameters.totalMass_eq, benchmarkParameters_m1, benchmarkParameters_m2,
      benchmarkParameters_G, benchmarkParameters_D]
    norm_num
  have hbounds (ω lo hi : ℝ) (hω : 0 < ω) (hlo_nn : 0 ≤ lo) (hhi_nn : 0 ≤ hi)
      (hlo :
        let A := 4 * (48 / 17 : ℝ) * (2 * (17 / 80) + (3 / 10) ^ 2 / ω ^ 2)
        let disc := (A - ω ^ 2) ^ 2 + 16 * (3 / 10) ^ 2 * (48 / 17)
        0 ≤ 2 * lo ^ 2 - (A + ω ^ 2) ∧ (2 * lo ^ 2 - (A + ω ^ 2)) ^ 2 < disc)
      (hhi :
        let A := 4 * (48 / 17 : ℝ) * (2 * (17 / 80) + (3 / 10) ^ 2 / ω ^ 2)
        let disc := (A - ω ^ 2) ^ 2 + 16 * (3 / 10) ^ 2 * (48 / 17)
        0 ≤ 2 * hi ^ 2 - (A + ω ^ 2) ∧ disc < (2 * hi ^ 2 - (A + ω ^ 2)) ^ 2) :
      lo < Real.sqrt (μposOf ω) ∧ Real.sqrt (μposOf ω) < hi := by
    let q : DptParameters := { p with ωY := ω }
    have hq_adm : q.IsAdmissible := by
      simp only [q, p, DptParameters.isAdmissible_iff, benchmarkParameters_m1,
        benchmarkParameters_m2, benchmarkParameters_G, benchmarkParameters_D]
      norm_num; exact hω
    have hxs : q.deltaXs ^ 2 = 48 / 17 := by
      rw [hq_adm.deltaXs_sq]; simp [q, p, DptParameters.totalMass_eq]; norm_num
    have has : q.alphaBarS = 17 / 80 := by
      simp [q, p, DptParameters.alphaBarS_eq, DptParameters.totalMass_eq]; norm_num
    have hlam : q.lam = 3 / 10 := by simp [q, p]
    have hμ : μposOf ω =
        (4 * (48 / 17 : ℝ) * (2 * (17 / 80) + (3 / 10) ^ 2 / ω ^ 2) + ω ^ 2 +
          Real.sqrt ((4 * (48 / 17 : ℝ) * (2 * (17 / 80) + (3 / 10) ^ 2 / ω ^ 2) - ω ^ 2) ^ 2 +
            16 * (3 / 10) ^ 2 * (48 / 17))) / 2 := by
      dsimp only [μposOf]; change (4 * q.deltaXs ^ 2 * _ + q.ωY ^ 2 + Real.sqrt _) / 2 = _
      rw [hxs, has, hlam]
    rw [hμ]
    refine ⟨?_, ?_⟩
    · rw [Real.lt_sqrt hlo_nn]; have hsq := (Real.lt_sqrt hlo.1).mpr hlo.2; linarith
    · rw [Real.sqrt_lt (by positivity) hhi_nn]
      have hsq := (Real.sqrt_lt (by positivity) hhi.1).mpr hhi.2; linarith
  have h2 := hbounds (2 / 10) 5.49 5.51 (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have h5 := hbounds (5 / 10) 2.99 3.00 (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  exact ⟨hωa2, by rw [hωa2, Real.lt_sqrt (by norm_num)]; norm_num,
    by rw [hωa2, Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num, h2.1, h2.2, h5.1, h5.2⟩

/-- Reactant-well harmonic degeneracy condition (Section 3.1, Footnote 1): matching the coupled
symmetric-mode curvature `4 (ΔX_s)^2 (2 ᾱ_s + λ^2 / ω_Y^2)` to `ω_a^2` holds if and only if
`λ^2 = ω_Y^2 ((ω_a / (2 ΔX_s))^2 - 2 ᾱ_s)`. -/
theorem footnote1_harmonic_degeneracy_iff {p : DptParameters} (ha : p.IsAdmissible) (ωa : ℝ) :
    4 * p.deltaXs ^ 2 * (2 * p.alphaBarS + p.lam ^ 2 / p.ωY ^ 2) = ωa ^ 2 ↔
      p.lam ^ 2 = p.ωY ^ 2 * ((ωa / (2 * p.deltaXs)) ^ 2 - 2 * p.alphaBarS) := by
  have hω2 : p.ωY ^ 2 ≠ 0 := pow_ne_zero 2 ha.ωY_ne_zero
  have hXs2 : (2 * p.deltaXs) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (by norm_num) (ne_of_gt ha.deltaXs_pos))
  constructor
  · intro h
    have h1 : 2 * p.alphaBarS + p.lam ^ 2 / p.ωY ^ 2 = (ωa / (2 * p.deltaXs)) ^ 2 := by
      rw [div_pow, eq_div_iff hXs2]; linarith
    have h2 : p.lam ^ 2 / p.ωY ^ 2 = (ωa / (2 * p.deltaXs)) ^ 2 - 2 * p.alphaBarS := by linarith
    rw [mul_comm]; exact (div_eq_iff hω2).mp h2
  · intro h
    have h1 : p.lam ^ 2 / p.ωY ^ 2 = (ωa / (2 * p.deltaXs)) ^ 2 - 2 * p.alphaBarS := by
      rw [div_eq_iff hω2]; linarith
    have h2 : 2 * p.alphaBarS + p.lam ^ 2 / p.ωY ^ 2 = (ωa / (2 * p.deltaXs)) ^ 2 := by
      rw [h1]; ring
    have h3 : (2 * p.deltaXs) ^ 2 * (2 * p.alphaBarS + p.lam ^ 2 / p.ωY ^ 2) = ωa ^ 2 := by
      rw [h2, div_pow]; exact mul_div_cancel₀ _ hXs2
    linarith

/-- Benchmark Footnote 1 degeneracy ratio: `(ω_a / (2 ΔX_s))^2 - 2 ᾱ_s = 53 / 240`, so
`λ_p / ω_Y = √(53 / 240) ∈ (0.469, 0.471)` (`≈ 0.47`). -/
theorem benchmark_footnote1_degeneracy_ratio :
    let p := benchmarkParameters
    let ωa2 := 4 * (p.rBar * p.deltaXs ^ 2 - p.alphaBarA * p.deltaXa ^ 2)
    ωa2 / (2 * p.deltaXs) ^ 2 - 2 * p.alphaBarS = 53 / 240 ∧
      (0.469 : ℝ) < Real.sqrt (53 / 240) ∧ Real.sqrt (53 / 240) < 0.471 := by
  intro p ωa2
  have ha := benchmarkParameters_isAdmissible
  have hωa2 : ωa2 = 124 / 17 := by
    dsimp only [ωa2]
    rw [(jacobian3D_reactantMin_decoupled ha benchmarkParameters_isSymmetricMass).2.2.2.2.1]
    simp only [DptParameters.totalMass_eq, benchmarkParameters_m1, benchmarkParameters_m2,
      benchmarkParameters_G, benchmarkParameters_D]
    norm_num
  have hxs2 : p.deltaXs ^ 2 = 48 / 17 := by
    rw [ha.deltaXs_sq]; simp [DptParameters.totalMass_eq]; norm_num
  have has : p.alphaBarS = 17 / 80 := by
    dsimp only [p]; simp [DptParameters.alphaBarS_eq, DptParameters.totalMass_eq]; norm_num
  have hratio : ωa2 / (2 * p.deltaXs) ^ 2 - 2 * p.alphaBarS = 53 / 240 := by
    have hsq : (2 * p.deltaXs) ^ 2 = 4 * p.deltaXs ^ 2 := by ring
    rw [hsq, hωa2, hxs2, has]; norm_num
  exact ⟨hratio, by rw [Real.lt_sqrt (by norm_num)]; norm_num,
    by rw [Real.sqrt_lt (by norm_num) (by norm_num)]; norm_num⟩

/-! ### Intermediate Minima `I_1, I_2` (`C-C-C` and `λ`-Independence) -/

private def intermediateBlockEquiv : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 6 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 3
    | Sum.inr (Sum.inl 0) => 1
    | Sum.inr (Sum.inl 1) => 2
    | Sum.inr (Sum.inr 0) => 4
    | Sum.inr (Sum.inr 1) => 5
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr (Sum.inl 0)
    | 2 => Sum.inr (Sum.inl 1)
    | 3 => Sum.inl 1
    | 4 => Sum.inr (Sum.inr 0)
    | 5 => Sum.inr (Sum.inr 1)
  left_inv := by rintro (i | (i | i)) <;> fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- Block decoupling at the first intermediate minimum: the `(X_s, P_s)` subspace (indices `0, 3`)
decouples completely from `(X_a, Y, P_a, P_y)` and has entries `0, 1` and
`-4 (R̄ (ΔX_a)^2 - ᾱ_s (ΔX_s)^2), 0`, independent of `(p.lam, p.lam', p.ωY)`, with
`ω_{s,I}^2 = 8 (1 + D - 2 G) / (M (1 - D))`. -/
theorem jacobian3D_intermediateMin1_decoupled {p : DptParameters} (ha : p.IsAdmissible)
    (hs : p.IsSymmetricMass) :
    let J := jacobian3D p (intermediateMin1 p)
    J 0 0 = 0 ∧ J 0 3 = 1 ∧
      J 3 0 = -4 * (p.rBar * p.deltaXa ^ 2 - p.alphaBarS * p.deltaXs ^ 2) ∧ J 3 3 = 0 ∧
      4 * (p.rBar * p.deltaXa ^ 2 - p.alphaBarS * p.deltaXs ^ 2) =
        8 * (1 + p.D - 2 * p.G) / (p.totalMass * (1 - p.D)) ∧
      (∀ i : Fin 6, i ≠ 0 → i ≠ 3 → J i 0 = 0 ∧ J i 3 = 0 ∧ J 0 i = 0 ∧ J 3 i = 0) := by
  intro J
  have hm : p.m1 = p.m2 := (DptParameters.isSymmetricMass_iff p).mp hs
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  have h1D : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  have hformula : 4 * (p.rBar * p.deltaXa ^ 2 - p.alphaBarS * p.deltaXs ^ 2) =
      8 * (1 + p.D - 2 * p.G) / (p.totalMass * (1 - p.D)) := by
    simp only [DptParameters.rBar_eq, DptParameters.alphaBarS_eq, ha.deltaXs_sq, ha.deltaXa_sq]
    field_simp [hM, h1D]
    ring
  refine ⟨by simp [J, jacobian3D_apply], by simp [J, jacobian3D_apply], ?_,
    by simp [J, jacobian3D_apply], hformula, ?_⟩
  · simp only [J, jacobian3D_apply, intermediateMin1_def]; ring
  · intro i hi0 hi3
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hi0 hi3 <;>
      simp [J, jacobian3D_apply, intermediateMin1_def, hm]

/-- Block decoupling at the second intermediate minimum: identical `(X_s, P_s)` block structure
to `intermediateMin1`, independent of `(p.lam, p.lam', p.ωY)`. -/
theorem jacobian3D_intermediateMin2_decoupled {p : DptParameters} (hs : p.IsSymmetricMass) :
    let J := jacobian3D p (intermediateMin2 p)
    J 0 0 = 0 ∧ J 0 3 = 1 ∧
      J 3 0 = -4 * (p.rBar * p.deltaXa ^ 2 - p.alphaBarS * p.deltaXs ^ 2) ∧ J 3 3 = 0 ∧
      (∀ i : Fin 6, i ≠ 0 → i ≠ 3 → J i 0 = 0 ∧ J i 3 = 0 ∧ J 0 i = 0 ∧ J 3 i = 0) := by
  intro J
  have hm : p.m1 = p.m2 := (DptParameters.isSymmetricMass_iff p).mp hs
  refine ⟨by simp [J, jacobian3D_apply], by simp [J, jacobian3D_apply], ?_,
    by simp [J, jacobian3D_apply], ?_⟩
  · simp only [J, jacobian3D_apply, intermediateMin2_def]; ring
  · intro i hi0 hi3
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hi0 hi3 <;>
      simp [J, jacobian3D_apply, intermediateMin2_def, hm]

private theorem charpoly_jacobian3D_interm {p : DptParameters} (hs : p.IsSymmetricMass)
    (hω : p.ωY ≠ 0) (s : ℝ) (hs2 : s ^ 2 = 1) :
    let z : PhasePoint := ⟨0, s * p.deltaXa, p.lam' / p.ωY ^ 2 * p.deltaXa ^ 2, 0, 0, 0⟩
    let ωsI2 := 4 * (p.rBar * p.deltaXa ^ 2 - p.alphaBarS * p.deltaXs ^ 2)
    let A' := 4 * p.deltaXa ^ 2 * (2 * p.alphaBarA + p.lam' ^ 2 / p.ωY ^ 2)
    (jacobian3D p z).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C ωsI2) *
        (Polynomial.X ^ 4 + Polynomial.C (A' + p.ωY ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (8 * p.alphaBarA * p.deltaXa ^ 2 * p.ωY ^ 2)) := by
  intro z ωsI2 A'
  have hdm : p.massDiff = 0 := hs.massDiff_eq_zero
  have hω2 : p.ωY ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hpow : (s * p.deltaXa) ^ 2 = p.deltaXa ^ 2 := by rw [mul_pow, hs2, one_mul]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let b' := 2 * p.lam' * p.deltaXa
  let K : Matrix (Fin 2) (Fin 2) ℝ := !![A', (-s) * b'; (-s) * b', p.ωY ^ 2]
  have hblock :
      Matrix.reindex intermediateBlockEquiv.symm intermediateBlockEquiv.symm (jacobian3D p z) =
        Matrix.fromBlocks (companion2 (-ωsI2)) 0 0 (Matrix.fromBlocks 0 1 (-K) 0) := by
    ext (i | (i | i)) (j | (j | j)) <;>
      fin_cases i <;> fin_cases j <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        intermediateBlockEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, companion2_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply,
        K, Matrix.cons_val_zero, Matrix.cons_val_one, jacobian3D_apply, z, hdm, zero_div, ωsI2,
        A', b', Fin.zero_eta, Fin.mk_one, Fin.isValue, h01, h10, ↓reduceIte] <;>
      (try simp only [hpow]) <;>
      ring
  rw [← Matrix.charpoly_reindex intermediateBlockEquiv.symm (jacobian3D p z), hblock]
  refine charpoly_decoupledPlusCoupled ωsI2 A' b' (p.ωY ^ 2)
    (8 * p.alphaBarA * p.deltaXa ^ 2 * p.ωY ^ 2) (-s) (by rw [neg_sq, hs2]) ?_
  dsimp only [A', b']
  field_simp [hω2]
  ring

/-- Exact real characteristic polynomial of the Jacobian at `intermediateMin1`, independent of
`p.lam`. -/
theorem charpoly_jacobian3D_intermediateMin1 {p : DptParameters} (hs : p.IsSymmetricMass)
    (hω : p.ωY ≠ 0) :
    let ωsI2 := 4 * (p.rBar * p.deltaXa ^ 2 - p.alphaBarS * p.deltaXs ^ 2)
    let A' := 4 * p.deltaXa ^ 2 * (2 * p.alphaBarA + p.lam' ^ 2 / p.ωY ^ 2)
    (jacobian3D p (intermediateMin1 p)).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C ωsI2) *
        (Polynomial.X ^ 4 + Polynomial.C (A' + p.ωY ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (8 * p.alphaBarA * p.deltaXa ^ 2 * p.ωY ^ 2)) := by
  have hz :
      intermediateMin1 p = ⟨0, 1 * p.deltaXa, p.lam' / p.ωY ^ 2 * p.deltaXa ^ 2, 0, 0, 0⟩ := by
    rw [intermediateMin1_def]; simp
  rw [hz]
  exact charpoly_jacobian3D_interm hs hω 1 (by norm_num)

/-- Exact real characteristic polynomial of the Jacobian at `intermediateMin2`, independent of
`p.lam`. -/
theorem charpoly_jacobian3D_intermediateMin2 {p : DptParameters} (hs : p.IsSymmetricMass)
    (hω : p.ωY ≠ 0) :
    let ωsI2 := 4 * (p.rBar * p.deltaXa ^ 2 - p.alphaBarS * p.deltaXs ^ 2)
    let A' := 4 * p.deltaXa ^ 2 * (2 * p.alphaBarA + p.lam' ^ 2 / p.ωY ^ 2)
    (jacobian3D p (intermediateMin2 p)).charpoly =
      (Polynomial.X ^ 2 + Polynomial.C ωsI2) *
        (Polynomial.X ^ 4 + Polynomial.C (A' + p.ωY ^ 2) * Polynomial.X ^ 2 +
          Polynomial.C (8 * p.alphaBarA * p.deltaXa ^ 2 * p.ωY ^ 2)) := by
  have hz :
      intermediateMin2 p =
        ⟨0, (-1) * p.deltaXa, p.lam' / p.ωY ^ 2 * p.deltaXa ^ 2, 0, 0, 0⟩ := by
    rw [intermediateMin2_def]; simp
  rw [hz]
  exact charpoly_jacobian3D_interm hs hω (-1) (by norm_num)

/-- Linear `C-C-C` stability of both intermediate minima `I_1, I_2` under `p.IsAdmissible` and
`2 * p.G - 1 < p.D`: every complex eigenvalue `r` satisfies `r ≠ 0 ∧ r.re = 0`. -/
theorem intermediateMin_ccc_stability {p : DptParameters} (ha : p.IsAdmissible)
    (hs : p.IsSymmetricMass) (hD : 2 * p.G - 1 < p.D) :
    (∀ r ∈ spectrum ℂ ((jacobian3D p (intermediateMin1 p)).map (algebraMap ℝ ℂ)),
      r ≠ 0 ∧ r.re = 0) ∧
    (∀ r ∈ spectrum ℂ ((jacobian3D p (intermediateMin2 p)).map (algebraMap ℝ ℂ)),
      r ≠ 0 ∧ r.re = 0) := by
  have hω := ha.ωY_ne_zero
  have hωsI2 : 0 < 4 * (p.rBar * p.deltaXa ^ 2 - p.alphaBarS * p.deltaXs ^ 2) := by
    rw [(jacobian3D_intermediateMin1_decoupled ha hs).2.2.2.2.1]
    exact div_pos (by linarith) (mul_pos ha.totalMass_pos ha.one_sub_D_pos)
  let A' := 4 * p.deltaXa ^ 2 * (2 * p.alphaBarA + p.lam' ^ 2 / p.ωY ^ 2)
  have hdisc_id :
      (A' + p.ωY ^ 2) ^ 2 - 4 * (8 * p.alphaBarA * p.deltaXa ^ 2 * p.ωY ^ 2) =
        (A' - p.ωY ^ 2) ^ 2 + 16 * p.lam' ^ 2 * p.deltaXa ^ 2 := by
    have hω2 : p.ωY ^ 2 ≠ 0 := pow_ne_zero 2 hω
    dsimp only [A']; field_simp [hω2]; ring
  have hdisc_nn : 0 ≤ (A' - p.ωY ^ 2) ^ 2 + 16 * p.lam' ^ 2 * p.deltaXa ^ 2 := by positivity
  have hle : 4 * (8 * p.alphaBarA * p.deltaXa ^ 2 * p.ωY ^ 2) ≤ (A' + p.ωY ^ 2) ^ 2 := by linarith
  have h1 := ha.deltaXa_pos; have h2 := ha.alphaBarA_pos; have h3 := ha.ωY_pos
  have h4 : 0 ≤ p.lam' ^ 2 / p.ωY ^ 2 := by positivity
  have hA' : 0 < A' := by dsimp only [A']; positivity
  have hc : 0 < p.ωY ^ 2 := sq_pos_of_pos h3
  have hB : 0 < 8 * p.alphaBarA * p.deltaXa ^ 2 * p.ωY ^ 2 := by positivity
  exact
    ⟨spectrum_ccc_of_charpoly (charpoly_jacobian3D_intermediateMin1 hs hω) hωsI2 hA' hc hB hle,
     spectrum_ccc_of_charpoly (charpoly_jacobian3D_intermediateMin2 hs hω) hωsI2 hA' hc hB hle⟩

/-- Explicit `λ`-invariance at `intermediateMin1`: varying `p.lam` leaves the Jacobian, its real
and complex characteristic polynomials, and its complex spectrum unchanged (Section 3.3,
Fig. `fig:mag_eigenvalues`). -/
theorem intermediateMin1_lam_invariant (p : DptParameters) (lam₁ lam₂ : ℝ) :
    let p₁ : DptParameters := { p with lam := lam₁ }
    let p₂ : DptParameters := { p with lam := lam₂ }
    jacobian3D p₁ (intermediateMin1 p₁) = jacobian3D p₂ (intermediateMin1 p₂) ∧
      (jacobian3D p₁ (intermediateMin1 p₁)).charpoly =
        (jacobian3D p₂ (intermediateMin1 p₂)).charpoly ∧
      ((jacobian3D p₁ (intermediateMin1 p₁)).map (algebraMap ℝ ℂ)).charpoly =
        ((jacobian3D p₂ (intermediateMin1 p₂)).map (algebraMap ℝ ℂ)).charpoly ∧
      spectrum ℂ ((jacobian3D p₁ (intermediateMin1 p₁)).map (algebraMap ℝ ℂ)) =
        spectrum ℂ ((jacobian3D p₂ (intermediateMin1 p₂)).map (algebraMap ℝ ℂ)) :=
  jacobian3D_spectral_congr <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jacobian3D_apply, intermediateMin1_def, DptParameters.massDiff_eq,
        DptParameters.totalMass_eq, DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq,
        DptParameters.rBar_eq, DptParameters.deltaXs_eq, DptParameters.deltaXa_eq]

/-- Explicit `λ`-invariance at `intermediateMin2`: varying `p.lam` leaves the Jacobian, its real
and complex characteristic polynomials, and its complex spectrum unchanged (Section 3.3,
Fig. `fig:mag_eigenvalues`). -/
theorem intermediateMin2_lam_invariant (p : DptParameters) (lam₁ lam₂ : ℝ) :
    let p₁ : DptParameters := { p with lam := lam₁ }
    let p₂ : DptParameters := { p with lam := lam₂ }
    jacobian3D p₁ (intermediateMin2 p₁) = jacobian3D p₂ (intermediateMin2 p₂) ∧
      (jacobian3D p₁ (intermediateMin2 p₁)).charpoly =
        (jacobian3D p₂ (intermediateMin2 p₂)).charpoly ∧
      ((jacobian3D p₁ (intermediateMin2 p₁)).map (algebraMap ℝ ℂ)).charpoly =
        ((jacobian3D p₂ (intermediateMin2 p₂)).map (algebraMap ℝ ℂ)).charpoly ∧
      spectrum ℂ ((jacobian3D p₁ (intermediateMin2 p₁)).map (algebraMap ℝ ℂ)) =
        spectrum ℂ ((jacobian3D p₂ (intermediateMin2 p₂)).map (algebraMap ℝ ℂ)) :=
  jacobian3D_spectral_congr <| by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [jacobian3D_apply, intermediateMin2_def, DptParameters.massDiff_eq,
        DptParameters.totalMass_eq, DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq,
        DptParameters.rBar_eq, DptParameters.deltaXs_eq, DptParameters.deltaXa_eq]

end

end

end Papers.arxiv_2108_02398
