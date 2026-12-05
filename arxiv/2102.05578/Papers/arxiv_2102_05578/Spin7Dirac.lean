module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi Hu, Runhong Zong, "$U(1)$-Gauge
   Theories on $G_2$-Manifolds", arXiv:2102.05578 (v1), https://arxiv.org/abs/2102.05578.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.OfAssociative
public import Papers.arxiv_2102_05578.PointwiseG2

/-!
# $\mathfrak{spin}(7)$ Clifford Representation, $\mathfrak{g}_2$ Subalgebra, and Invariant Spinor

Formalizes the concrete $8 \times 8$ Dirac representation of $\mathrm{Cl}(\mathbb{R}^7)$, the
$21$-dimensional $\mathfrak{spin}(7)$ Lie algebra, the $14$-dimensional $\mathfrak{g}_2$
subalgebra, its unique invariant unit spinor, and the bilinear spinor reconstruction of the
standard $G_2$ $3$-form $\varphi_0$ from Section 2 (`main.tex` L511–908) of `arXiv:2102.05578v1`
under standard Lean axioms.

## Main declarations

- $8 \times 8$ purely imaginary Hermitian Dirac matrices:
  `diracInt`, `diracGamma`, `diracGamma_anticomm`, `diracGamma_mul_self`, `diracGamma_mul_of_ne`,
  `diracGamma_conjTranspose`, `diracGamma_transpose`, `diracGamma_re`, `diracGamma_six_eq_prod`.
- $\mathfrak{spin}(7)$ generators and $21$-dimensional Lie subalgebra:
  `spin7Sigma`, `spin7Sigma_swap`, `spin7Sigma_conjTranspose`, `spin7Sigma_transpose`,
  `spin7Sigma_im`, `spin7Sigma_lie`, `spin7LieSubalgebra`, `finrank_spin7LieSubalgebra`.
- $14$ $\mathfrak{g}_2$ generators, instanton connection expansion, all $91$ commutator pairs,
  and $14$-dimensional Lie subalgebra:
  `g2V`, `g2W`, `spin7Connection_eq_g2_sum`, `g2V_lie_g2W_self`, `g2V1_lie_g2W5`,
  `g2V0_lie_g2V`..`g2V45_lie_g2V`, `g2V0_lie_g2W`..`g2V6_lie_g2W`, `g2W0_lie_g2W`..`g2W45_lie_g2W`,
  `g2Gen`, `linearIndependent_complex_g2Gen`, `linearIndependent_real_g2Gen`, `g2LieSubalgebra`,
  `g2LieSubalgebra_eq_lieSpan`, `g2LieSubalgebra_le_spin7LieSubalgebra`, `finrank_g2LieSubalgebra`.
- Unique $\mathfrak{g}_2$-invariant unit spinor and sign repair:
  `eta0Paper`, `eta0Repaired`, `dotProduct_star_eta0Paper`, `dotProduct_star_eta0Repaired`,
  `norm_sq_sum_eta0Repaired`, `g2V_zero_mulVec_eta0Paper`, `g2V_zero_mulVec_eta0Paper_ne_zero`,
  `not_forall_g2_mulVec_eta0Paper`, `g2V_mulVec_eta0Repaired`, `g2W_mulVec_eta0Repaired`,
  `mulVec_eta0Repaired_of_mem_g2LieSubalgebra`, `g2SpinorKernel`, `g2SpinorKernel_eq_span`,
  `finrank_g2SpinorKernel`.
- Antisymmetrized triple Dirac product and reconstructed $G_2$ $3$-form:
  `diracGamma3`, `diracGamma3_conjTranspose`, `spinorThreeFormCoeffC`, `spinorThreeFormCoeffC_im`,
  `spinorThreeFormCoeff`, `spinorThreeForm`, `spinorThreeFormCoeff_eta0Repaired`,
  `spinorThreeForm_eta0Repaired`, `spinorThreeFormCoeff_eta0Paper_printed`.

## Source correspondence

- `main.tex` L515–519, L683–685 (`\eqref{jk}`): `spin7Sigma`, `spin7Sigma_swap`, `spin7Sigma_lie`,
  `spin7LieSubalgebra`, `finrank_spin7LieSubalgebra`.
- `main.tex` L520–538 (`\eqref{ft}`): `g2V`, `g2W`, `spin7Connection_eq_g2_sum`.
- `main.tex` L540–583, L688–874: `g2V0_lie_g2V`..`g2W45_lie_g2W`, `g2V1_lie_g2W5`,
  `g2V_lie_g2W_self`, `g2LieSubalgebra`, `finrank_g2LieSubalgebra`.
- `main.tex` L585–681: `diracInt`, `diracGamma`, `diracGamma_anticomm`,
  `diracGamma_conjTranspose`, `diracGamma_six_eq_prod`.
- `main.tex` L876–908 (`\eqref{788}`, `\eqref{ui}`): `eta0Paper`, `eta0Repaired`,
  `g2SpinorKernel`, `g2SpinorKernel_eq_span`, `diracGamma3`, `spinorThreeForm`,
  `spinorThreeForm_eta0Repaired`.

## Formalization Notes

- **Omitted $84$th nonzero commutator in `main.tex` L541–580 (`arXiv:2102.05578v1`)**: All $83$
  printed commutator identities among $V_1, \dots, V_7, W_1, \dots, W_7$ and all $14$ explicit
  $8 \times 8$ matrices in L688–874 hold verbatim, and $[V_k, W_k] = 0$ for $k = 1, \dots, 7$;
  the $84$th nonzero commutator $[V_2, W_6] = V_4$ (`g2V1_lie_g2W5`) is omitted from the display
  in L548–549 and completes closure across all $\binom{14}{2} = 91$ generator pairs.
- **Sign discrepancy in `\eqref{788}` (`main.tex` L881–894) and downstream components L903–907
  (`arXiv:2102.05578v1`)**: The printed spinor $\eta_0 = \frac{1}{\sqrt{2}}(0,1,0,0,0,0,0,-1)^T$
  (`eta0Paper`) is not annihilated by $\mathfrak{g}_2$ (`g2V_zero_mulVec_eta0Paper_ne_zero`).
  Flipping the eighth entry gives $\eta_0^{\mathrm{rep}} = \frac{1}{\sqrt{2}}(0,1,0,0,0,0,0,1)^T$
  (`eta0Repaired`), which spans the $1$-dimensional joint kernel of $\{V_k, W_k\}_{k=1}^7$
  (`g2SpinorKernel_eq_span`) and directly satisfies $\psi = 6\varphi_0$ in the original frame
  $\{e_1, \dots, e_7\}$ (`spinorThreeForm_eta0Repaired`), whereas `eta0Paper` produces the signs
  printed in L903–905 (`spinorThreeFormCoeff_eta0Paper_printed`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_05578

open Matrix Module SpecialHolonomy

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Fast integer-matrix kernel evaluators -/

private lemma forall_fin7 {P : Fin 7 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) :
    ∀ k : Fin 7, P k
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨_ + 7, h⟩ => absurd h (by omega)

private lemma forall_fin8 {P : Fin 8 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ k : Fin 8, P k
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4 | ⟨5, _⟩ => h5 | ⟨6, _⟩ => h6 | ⟨7, _⟩ => h7
  | ⟨_ + 8, h⟩ => absurd h (by omega)

private lemma all_fin7_apply {f : Fin 7 → Bool}
    (h : ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).all f = true) (k : Fin 7) : f k = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  exact forall_fin7 (P := fun x ↦ f x = true)
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2 k

private lemma all_fin8_apply {f : Fin 8 → Bool}
    (h : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).all f = true) (k : Fin 8) : f k = true := by
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  exact forall_fin8 (P := fun x ↦ f x = true) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2 k

private def mul8Int (A B : Matrix (Fin 8) (Fin 8) ℤ) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun r c ↦
    A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c +
    A r 4 * B 4 c + A r 5 * B 5 c + A r 6 * B 6 c + A r 7 * B 7 c

private lemma matrix_mul_eq_mul8Int (A B : Matrix (Fin 8) (Fin 8) ℤ) : A * B = mul8Int A B := by
  ext r c; simp [Matrix.mul_apply, Fin.sum_univ_eight, mul8Int]

private def eq8Int (A B : Matrix (Fin 8) (Fin 8) ℤ) : Bool :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).all fun r ↦
    ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).all fun c ↦ decide (A r c = B r c)

private lemma eq_of_eq8Int {A B : Matrix (Fin 8) (Fin 8) ℤ} (h : eq8Int A B = true) : A = B := by
  ext r c
  exact of_decide_eq_true (all_fin8_apply (all_fin8_apply h r) c)

private def intMatToC : Matrix (Fin 8) (Fin 8) ℤ →+* Matrix (Fin 8) (Fin 8) ℂ :=
  RingHom.mapMatrix (Int.castRingHom ℂ)

private lemma intMatToC_apply (M : Matrix (Fin 8) (Fin 8) ℤ) (r c : Fin 8) :
    intMatToC M r c = (M r c : ℂ) := rfl

private lemma intMatToC_zsmul (n : ℤ) (M : Matrix (Fin 8) (Fin 8) ℤ) :
    intMatToC (n • M) = (n : ℂ) • intMatToC M := by
  rw [map_zsmul, Int.cast_smul_eq_zsmul]

private lemma intMatToC_transpose (M : Matrix (Fin 8) (Fin 8) ℤ) :
    (intMatToC M)ᵀ = intMatToC Mᵀ := by ext r c; rfl

private lemma intMatToC_conjTranspose (M : Matrix (Fin 8) (Fin 8) ℤ) :
    (intMatToC M)ᴴ = intMatToC Mᵀ := by
  ext r c; simp [conjTranspose_apply, intMatToC_apply]

/-! ### $8 \times 8$ purely imaginary Hermitian Dirac matrices (`main.tex` L585–681) -/

/-- Skew-symmetric integer core $A_k \in M_8(\mathbb{Z})$ of the $k$-th $7$-dimensional Dirac
matrix $\Gamma_k = i A_k$ (`0`-indexed `0..6`). -/
def diracInt (k : Fin 7) : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun r c ↦
    match k.val, r.val, c.val with
    | 0, 0, 7 => 1  | 0, 1, 2 => 1  | 0, 2, 1 => -1 | 0, 3, 6 => 1
    | 0, 4, 5 => -1 | 0, 5, 4 => 1  | 0, 6, 3 => -1 | 0, 7, 0 => -1
    | 1, 0, 2 => -1 | 1, 1, 7 => 1  | 1, 2, 0 => 1  | 1, 3, 5 => 1
    | 1, 4, 6 => 1  | 1, 5, 3 => -1 | 1, 6, 4 => -1 | 1, 7, 1 => -1
    | 2, 0, 1 => 1  | 2, 1, 0 => -1 | 2, 2, 7 => 1  | 2, 3, 4 => -1
    | 2, 4, 3 => 1  | 2, 5, 6 => 1  | 2, 6, 5 => -1 | 2, 7, 2 => -1
    | 3, 0, 6 => -1 | 3, 1, 5 => -1 | 3, 2, 4 => 1  | 3, 3, 7 => 1
    | 3, 4, 2 => -1 | 3, 5, 1 => 1  | 3, 6, 0 => 1  | 3, 7, 3 => -1
    | 4, 0, 5 => 1  | 4, 1, 6 => -1 | 4, 2, 3 => -1 | 4, 3, 2 => 1
    | 4, 4, 7 => 1  | 4, 5, 0 => -1 | 4, 6, 1 => 1  | 4, 7, 4 => -1
    | 5, 0, 4 => -1 | 5, 1, 3 => 1  | 5, 2, 6 => -1 | 5, 3, 1 => -1
    | 5, 4, 0 => 1  | 5, 5, 7 => 1  | 5, 6, 2 => 1  | 5, 7, 5 => -1
    | 6, 0, 3 => 1  | 6, 1, 4 => 1  | 6, 2, 5 => 1  | 6, 3, 0 => -1
    | 6, 4, 1 => -1 | 6, 5, 2 => -1 | 6, 6, 7 => 1  | 6, 7, 6 => -1
    | _, _, _ => 0

private lemma diracInt_transpose (i : Fin 7) : (diracInt i)ᵀ = -diracInt i := by
  fin_cases i <;> exact eq_of_eq8Int rfl

private lemma diracInt_anticomm (i j : Fin 7) :
    diracInt i * diracInt j + diracInt j * diracInt i =
      if i = j then (-2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) else 0 := by
  rw [matrix_mul_eq_mul8Int, matrix_mul_eq_mul8Int]
  fin_cases i <;> fin_cases j <;> exact eq_of_eq8Int rfl

/-- The seven $8 \times 8$ purely imaginary Hermitian Dirac matrices $\Gamma_0, \dots, \Gamma_6$
generating the Euclidean Clifford algebra on $\mathbb{R}^7$. -/
def diracGamma (i : Fin 7) : Matrix (Fin 8) (Fin 8) ℂ :=
  Complex.I • (diracInt i).map (Int.castRingHom ℂ)

theorem diracGamma_def (i : Fin 7) :
    diracGamma i = Complex.I • (diracInt i).map (Int.castRingHom ℂ) :=
  diracGamma.eq_def i

private lemma diracGamma_eq_intMatToC (i : Fin 7) :
    diracGamma i = Complex.I • intMatToC (diracInt i) := by
  rw [diracGamma_def]; rfl

@[simp]
theorem diracGamma_apply (i : Fin 7) (r c : Fin 8) :
    diracGamma i r c = Complex.I * (diracInt i r c : ℂ) := by
  rw [diracGamma_def]; rfl

/-- Clifford anticommutation relation $\{\Gamma_i, \Gamma_j\} = 2\delta_{ij} I_8$. -/
theorem diracGamma_anticomm (i j : Fin 7) :
    diracGamma i * diracGamma j + diracGamma j * diracGamma i =
      if i = j then 2 • (1 : Matrix (Fin 8) (Fin 8) ℂ) else 0 := by
  rw [diracGamma_eq_intMatToC, diracGamma_eq_intMatToC, mul_smul_comm, smul_mul_assoc, smul_smul,
    mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I, ← smul_add,
    ← map_mul, ← map_mul, ← map_add, diracInt_anticomm]
  split_ifs
  · rw [intMatToC_zsmul, map_one, smul_smul]; norm_num [two_smul]
  · simp

/-- Each Dirac matrix squares to the $8 \times 8$ identity matrix. -/
@[simp]
theorem diracGamma_mul_self (i : Fin 7) :
    diracGamma i * diracGamma i = (1 : Matrix (Fin 8) (Fin 8) ℂ) := by
  have h := diracGamma_anticomm i i
  simp only [↓reduceIte, two_smul] at h
  ext r c
  have hrc : (diracGamma i * diracGamma i + diracGamma i * diracGamma i) r c =
      ((1 : Matrix (Fin 8) (Fin 8) ℂ) + 1) r c := by rw [h]
  rw [Matrix.add_apply, Matrix.add_apply] at hrc
  linear_combination (1 / 2 : ℂ) * hrc

/-- Distinct Dirac matrices anticommute: $\Gamma_i \Gamma_j = -\Gamma_j \Gamma_i$ for $i \neq j$. -/
theorem diracGamma_mul_of_ne {i j : Fin 7} (hij : i ≠ j) :
    diracGamma i * diracGamma j = -(diracGamma j * diracGamma i) := by
  have h := diracGamma_anticomm i j
  simp only [hij, ↓reduceIte] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Each Dirac matrix is Hermitian: $\Gamma_i^\dagger = \Gamma_i$. -/
@[simp]
theorem diracGamma_conjTranspose (i : Fin 7) : (diracGamma i)ᴴ = diracGamma i := by
  rw [diracGamma_eq_intMatToC, conjTranspose_smul, Complex.star_def, Complex.conj_I,
    intMatToC_conjTranspose, diracInt_transpose, map_neg, smul_neg, neg_smul, neg_neg]

/-- Each Dirac matrix is skew-symmetric under matrix transpose: $\Gamma_i^T = -\Gamma_i$. -/
@[simp]
theorem diracGamma_transpose (i : Fin 7) : (diracGamma i)ᵀ = -diracGamma i := by
  rw [diracGamma_eq_intMatToC, transpose_smul, intMatToC_transpose, diracInt_transpose, map_neg,
    smul_neg]

/-- Every entry of `diracGamma i` has vanishing real part (purely imaginary entries). -/
theorem diracGamma_re (i : Fin 7) (r c : Fin 8) : (diracGamma i r c).re = 0 := by
  simp

/-- Seven-dimensional chirality relation $\Gamma_7 = i \Gamma_1 \Gamma_2 \Gamma_3 \Gamma_4
\Gamma_5 \Gamma_6$ (`0`-indexed: $\Gamma_6 = i \Gamma_0 \Gamma_1 \Gamma_2 \Gamma_3 \Gamma_4
\Gamma_5$). -/
theorem diracGamma_six_eq_prod :
    diracGamma 6 =
      Complex.I • (diracGamma 0 * diracGamma 1 * diracGamma 2 *
        diracGamma 3 * diracGamma 4 * diracGamma 5) := by
  have hint : diracInt 6 =
      -(mul8Int (mul8Int (mul8Int (mul8Int (mul8Int (diracInt 0) (diracInt 1)) (diracInt 2))
        (diracInt 3)) (diracInt 4)) (diracInt 5)) := eq_of_eq8Int rfl
  simp only [diracGamma_eq_intMatToC, mul_smul_comm, smul_mul_assoc, smul_smul, ← map_mul,
    matrix_mul_eq_mul8Int]
  have hI : Complex.I * (Complex.I * (Complex.I * (Complex.I *
      (Complex.I * (Complex.I * Complex.I))))) = -Complex.I := by
    calc Complex.I * (Complex.I * (Complex.I * (Complex.I *
            (Complex.I * (Complex.I * Complex.I)))))
      _ = Complex.I * (Complex.I * Complex.I) ^ 3 := by ring
      _ = -Complex.I := by rw [Complex.I_mul_I]; ring
  rw [hI, hint, map_neg, smul_neg, neg_smul]

/-! ### $\mathfrak{spin}(7)$ generators and Lie bracket (`main.tex` L515–519, L683–685) -/

/-- The $\mathfrak{spin}(7)$ generators $\Sigma_{ij} = \frac{1}{4}[\Gamma_i, \Gamma_j]$ in the
$8$-dimensional complex spinor representation. -/
def spin7Sigma (i j : Fin 7) : Matrix (Fin 8) (Fin 8) ℂ :=
  (1 / 4 : ℂ) • (diracGamma i * diracGamma j - diracGamma j * diracGamma i)

theorem spin7Sigma_def (i j : Fin 7) :
    spin7Sigma i j = (1 / 4 : ℂ) • (diracGamma i * diracGamma j - diracGamma j * diracGamma i) :=
  spin7Sigma.eq_def i j

private def sigma2Int (i j : Fin 7) : Matrix (Fin 8) (Fin 8) ℤ :=
  if i = j then 0 else -mul8Int (diracInt i) (diracInt j)

private lemma spin7Sigma_eq_half_int (i j : Fin 7) :
    spin7Sigma i j = (1 / 2 : ℂ) • intMatToC (sigma2Int i j) := by
  rw [spin7Sigma_def]
  by_cases hij : i = j
  · subst hij; simp [sigma2Int]
  · rw [diracGamma_mul_of_ne (Ne.symm hij), sub_neg_eq_add, diracGamma_eq_intMatToC,
      diracGamma_eq_intMatToC, mul_smul_comm, smul_mul_assoc, smul_smul, Complex.I_mul_I,
      ← map_mul, matrix_mul_eq_mul8Int]
    simp only [sigma2Int, hij, ↓reduceIte, map_neg]; module

/-- Diagonal $\mathfrak{spin}(7)$ generators vanish: $\Sigma_{ii} = 0$. -/
@[simp]
theorem spin7Sigma_self (i : Fin 7) : spin7Sigma i i = 0 := by
  simp [spin7Sigma_def]

/-- Index antisymmetry of the $\mathfrak{spin}(7)$ generators: $\Sigma_{ji} = -\Sigma_{ij}$. -/
theorem spin7Sigma_swap (i j : Fin 7) : spin7Sigma j i = -spin7Sigma i j := by
  rw [spin7Sigma_def, spin7Sigma_def, ← smul_neg, neg_sub]

/-- Off-diagonal simplification $\Sigma_{ij} = \frac{1}{2}\Gamma_i\Gamma_j$ for $i \neq j$. -/
theorem spin7Sigma_of_ne {i j : Fin 7} (hij : i ≠ j) :
    spin7Sigma i j = (1 / 2 : ℂ) • (diracGamma i * diracGamma j) := by
  rw [spin7Sigma_def, diracGamma_mul_of_ne hij.symm, sub_neg_eq_add]; module

/-- Each $\mathfrak{spin}(7)$ generator is skew-Hermitian: $\Sigma_{ij}^\dagger = -\Sigma_{ij}$. -/
@[simp]
theorem spin7Sigma_conjTranspose (i j : Fin 7) : (spin7Sigma i j)ᴴ = -spin7Sigma i j := by
  rw [spin7Sigma_def, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, diracGamma_conjTranspose, diracGamma_conjTranspose]
  have hs : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by norm_num
  rw [hs, ← neg_sub, smul_neg]

/-- Each $\mathfrak{spin}(7)$ generator is skew-symmetric under matrix transpose. -/
@[simp]
theorem spin7Sigma_transpose (i j : Fin 7) : (spin7Sigma i j)ᵀ = -spin7Sigma i j := by
  rw [spin7Sigma_def, transpose_smul, transpose_sub, transpose_mul, transpose_mul,
    diracGamma_transpose, diracGamma_transpose, neg_mul_neg, neg_mul_neg, ← smul_neg, neg_sub]

/-- Every entry of `spin7Sigma i j` is real (`im = 0`). -/
@[simp]
theorem spin7Sigma_im (i j : Fin 7) (r c : Fin 8) : (spin7Sigma i j r c).im = 0 := by
  rw [spin7Sigma_eq_half_int]; simp [intMatToC_apply]

private lemma halfMat_lie_eq {A B C : Matrix (Fin 8) (Fin 8) ℤ}
    (h : eq8Int (mul8Int A B - mul8Int B A) ((2 : ℤ) • C) = true) :
    ⁅(1 / 2 : ℂ) • intMatToC A, (1 / 2 : ℂ) • intMatToC B⁆ =
      (1 / 2 : ℂ) • intMatToC C := by
  have hab : A * B - B * A = (2 : ℤ) • C := by
    rw [matrix_mul_eq_mul8Int, matrix_mul_eq_mul8Int]; exact eq_of_eq8Int h
  rw [LieRing.of_associative_ring_bracket, mul_smul_comm, smul_mul_assoc, smul_smul,
    mul_smul_comm, smul_mul_assoc, smul_smul, ← smul_sub, ← map_mul, ← map_mul, ← map_sub,
    hab, intMatToC_zsmul, smul_smul]
  norm_num

/-- The $\mathfrak{spin}(7)$ Lie bracket relation
$[\Sigma_{ij}, \Sigma_{kl}] = \Sigma_{il}\delta_{jk} + \Sigma_{jk}\delta_{il}
- \Sigma_{ik}\delta_{jl} - \Sigma_{jl}\delta_{ik}$. -/
theorem spin7Sigma_lie (i j k l : Fin 7) :
    ⁅spin7Sigma i j, spin7Sigma k l⁆ =
      (if j = k then spin7Sigma i l else 0) + (if i = l then spin7Sigma j k else 0) -
      (if j = l then spin7Sigma i k else 0) - (if i = k then spin7Sigma j l else 0) := by
  by_cases hij : i = j
  · subst hij; rw [spin7Sigma_self, zero_lie]
    by_cases hik : i = k <;> by_cases hil : i = l <;> simp [hik, hil]
  by_cases hkl : k = l
  · subst hkl; rw [spin7Sigma_self, lie_zero]
    by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]
  have move_right (a b : Fin 7) : diracGamma a * diracGamma b =
      (if a = b then (2 : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) else 0) -
        diracGamma b * diracGamma a := by
    have ha := diracGamma_anticomm a b
    rw [← Nat.cast_smul_eq_nsmul ℂ 2 (1 : Matrix (Fin 8) (Fin 8) ℂ)] at ha
    exact eq_sub_of_add_eq (by simpa using ha)
  have s1 : diracGamma i * diracGamma j * (diracGamma k * diracGamma l) =
      (if j = k then (2 : ℂ) • (diracGamma i * diracGamma l) else 0) -
        diracGamma i * diracGamma k * diracGamma j * diracGamma l := by
    rw [show diracGamma i * diracGamma j * (diracGamma k * diracGamma l) =
        diracGamma i * (diracGamma j * diracGamma k) * diracGamma l by noncomm_ring,
      move_right j k]
    split_ifs <;> noncomm_ring
  have s2 : diracGamma i * diracGamma k * diracGamma j * diracGamma l =
      (if i = k then (2 : ℂ) • (diracGamma j * diracGamma l) else 0) -
        diracGamma k * diracGamma i * diracGamma j * diracGamma l := by
    rw [move_right i k]; split_ifs <;> noncomm_ring
  have s3 : diracGamma k * diracGamma i * diracGamma j * diracGamma l =
      (if j = l then (2 : ℂ) • (diracGamma k * diracGamma i) else 0) -
        diracGamma k * diracGamma i * diracGamma l * diracGamma j := by
    rw [show diracGamma k * diracGamma i * diracGamma j * diracGamma l =
        diracGamma k * diracGamma i * (diracGamma j * diracGamma l) by noncomm_ring,
      move_right j l]
    split_ifs <;> noncomm_ring
  have s4 : diracGamma k * diracGamma i * diracGamma l * diracGamma j =
      (if i = l then (2 : ℂ) • (diracGamma k * diracGamma j) else 0) -
        diracGamma k * diracGamma l * (diracGamma i * diracGamma j) := by
    rw [show diracGamma k * diracGamma i * diracGamma l * diracGamma j =
        diracGamma k * (diracGamma i * diracGamma l) * diracGamma j by noncomm_ring,
      move_right i l]
    split_ifs <;> noncomm_ring
  have hcomm : ⁅diracGamma i * diracGamma j, diracGamma k * diracGamma l⁆ =
      ((if j = k then (2 : ℂ) • (diracGamma i * diracGamma l) else 0) -
        (if i = l then (2 : ℂ) • (diracGamma k * diracGamma j) else 0)) +
      ((if j = l then (2 : ℂ) • (diracGamma k * diracGamma i) else 0) -
        (if i = k then (2 : ℂ) • (diracGamma j * diracGamma l) else 0)) := by
    rw [LieRing.of_associative_ring_bracket, s1, s2, s3, s4]; abel
  have t1 : (if j = k then (2 : ℂ) • (diracGamma i * diracGamma l) else 0) -
      (if i = l then (2 : ℂ) • (diracGamma k * diracGamma j) else 0) =
      (4 : ℂ) • ((if j = k then spin7Sigma i l else 0) +
        (if i = l then spin7Sigma j k else 0)) := by
    by_cases hjk : j = k <;> by_cases hil : i = l
    · subst hjk; subst hil; simp
    · subst hjk; simp only [↓reduceIte, hil, spin7Sigma_of_ne hil]; module
    · subst hil; simp only [hjk, ↓reduceIte, diracGamma_mul_of_ne (Ne.symm hjk),
        spin7Sigma_of_ne hjk]; module
    · simp [hjk, hil]
  have t2 : (if j = l then (2 : ℂ) • (diracGamma k * diracGamma i) else 0) -
      (if i = k then (2 : ℂ) • (diracGamma j * diracGamma l) else 0) =
      -(4 : ℂ) • ((if j = l then spin7Sigma i k else 0) +
        (if i = k then spin7Sigma j l else 0)) := by
    by_cases hjl : j = l <;> by_cases hik : i = k
    · subst hjl; subst hik; simp
    · subst hjl; simp only [↓reduceIte, hik, diracGamma_mul_of_ne (Ne.symm hik),
        spin7Sigma_of_ne hik]; module
    · subst hik; simp only [hjl, ↓reduceIte, spin7Sigma_of_ne hjl]; module
    · simp [hjl, hik]
  rw [spin7Sigma_of_ne hij, spin7Sigma_of_ne hkl, smul_lie, lie_smul, smul_smul, hcomm, t1, t2]
  module

private def trace8Int (M : Matrix (Fin 8) (Fin 8) ℤ) : ℤ :=
  M 0 0 + M 1 1 + M 2 2 + M 3 3 + M 4 4 + M 5 5 + M 6 6 + M 7 7

private lemma trace_eq_trace8Int (M : Matrix (Fin 8) (Fin 8) ℤ) : M.trace = trace8Int M := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_eight, trace8Int]

private lemma trace_sigma2Int_mul (i j k l : Fin 7) (_ : i < j) (_ : k < l) :
    (sigma2Int i j * sigma2Int k l).trace = if i = k ∧ j = l then -8 else 0 := by
  have hall :
      ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).all (fun a ↦
        ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).all (fun b ↦
          ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).all (fun c ↦
            ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).all (fun d ↦
              decide ( ¬ (a < b ∧ c < d) ∨
                trace8Int (mul8Int (sigma2Int a b) (sigma2Int c d)) =
                  if a = c ∧ b = d then -8 else 0))))) = true := rfl
  have h := of_decide_eq_true
    (all_fin7_apply (all_fin7_apply (all_fin7_apply (all_fin7_apply hall i) j) k) l)
  rw [matrix_mul_eq_mul8Int, trace_eq_trace8Int]
  exact h.resolve_left (not_not.mpr ⟨‹i < j›, ‹k < l›⟩)

private lemma trace_spin7Sigma_mul_of_lt {i j k l : Fin 7} (hij : i < j) (hkl : k < l) :
    (spin7Sigma i j * spin7Sigma k l).trace = if i = k ∧ j = l then (-2 : ℂ) else 0 := by
  rw [spin7Sigma_eq_half_int, spin7Sigma_eq_half_int, mul_smul_comm, smul_mul_assoc,
    smul_smul, ← map_mul, trace_smul]
  have htr : (intMatToC (sigma2Int i j * sigma2Int k l)).trace =
      ((sigma2Int i j * sigma2Int k l).trace : ℂ) := by
    simp [Matrix.trace, Matrix.diag, intMatToC_apply]
  rw [htr, trace_sigma2Int_mul i j k l hij hkl]
  split_ifs <;> norm_num

private lemma linearIndependent_complex_spin7Upper :
    LinearIndependent ℂ (fun p : {p : Fin 7 × Fin 7 // p.1 < p.2} ↦ spin7Sigma p.1.1 p.1.2) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc q
  have h0 : (spin7Sigma q.1.1 q.1.2 *
      ∑ p : {p : Fin 7 × Fin 7 // p.1 < p.2}, c p • spin7Sigma p.1.1 p.1.2).trace = 0 := by
    rw [hc, mul_zero, trace_zero]
  rw [Finset.mul_sum, trace_sum] at h0
  have hsum : (∑ p : {p : Fin 7 × Fin 7 // p.1 < p.2},
      (spin7Sigma q.1.1 q.1.2 * (c p • spin7Sigma p.1.1 p.1.2)).trace) = (-2 : ℂ) * c q := by
    trans ∑ p : {p : Fin 7 × Fin 7 // p.1 < p.2}, if p = q then c p * (-2 : ℂ) else 0
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_smul_comm, trace_smul, smul_eq_mul, trace_spin7Sigma_mul_of_lt q.2 p.2]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hneq : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨h1, h2⟩ ↦
          hpq (Subtype.ext (Prod.ext h1.symm h2.symm))
        simp [hpq, hneq]
    · rw [Finset.sum_ite_eq' Finset.univ q]; simp [mul_comm]
  rw [hsum] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by norm_num)

private def spin7SpanR : Submodule ℝ (Matrix (Fin 8) (Fin 8) ℂ) :=
  Submodule.span ℝ (Set.range fun p : Fin 7 × Fin 7 ↦ spin7Sigma p.1 p.2)

private lemma spin7Sigma_mem_spin7SpanR (i j : Fin 7) : spin7Sigma i j ∈ spin7SpanR :=
  Submodule.subset_span ⟨(i, j), rfl⟩

/-- The $21$-dimensional real Lie subalgebra $\mathfrak{spin}(7) \subset M_8(\mathbb{C})$
spanned by $\{\Sigma_{ij}\}_{i,j=0}^6$. -/
def spin7LieSubalgebra : LieSubalgebra ℝ (Matrix (Fin 8) (Fin 8) ℂ) where
  __ := spin7SpanR
  lie_mem' {X Y} hX hY := by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨⟨i, j⟩, rfl⟩
      induction hY using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨⟨k, l⟩, rfl⟩
        rw [spin7Sigma_lie]
        refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
          (split_ifs; exacts [spin7Sigma_mem_spin7SpanR _ _, Submodule.zero_mem _])
      | zero => simp
      | add a b _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
      | smul r a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ r ha
    | zero => simp
    | add a b _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ r ha

@[simp]
theorem mem_spin7LieSubalgebra_iff {X : Matrix (Fin 8) (Fin 8) ℂ} :
    X ∈ spin7LieSubalgebra ↔
      X ∈ Submodule.span ℝ (Set.range fun p : Fin 7 × Fin 7 ↦ spin7Sigma p.1 p.2) :=
  Iff.rfl

/-- The real Lie subalgebra `spin7LieSubalgebra` has dimension $\binom{7}{2} = 21$. -/
theorem finrank_spin7LieSubalgebra : Module.finrank ℝ spin7LieSubalgebra = 21 := by
  have hspan : spin7SpanR = Submodule.span ℝ
      (Set.range fun p : {p : Fin 7 × Fin 7 // p.1 < p.2} ↦ spin7Sigma p.1.1 p.1.2) := by
    apply le_antisymm
    · rw [spin7SpanR, Submodule.span_le]
      rintro _ ⟨⟨i, j⟩, rfl⟩; dsimp only
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact Submodule.subset_span ⟨⟨(i, j), hij⟩, rfl⟩
      · simp
      · rw [spin7Sigma_swap]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨(j, i), hji⟩, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨p, rfl⟩; exact spin7Sigma_mem_spin7SpanR p.1.1 p.1.2
  change Module.finrank ℝ spin7SpanR = 21
  rw [hspan, finrank_span_eq_card (linearIndependent_complex_spin7Upper.restrict_scalars' ℝ)]
  decide

/-! ### $14$ $\mathfrak{g}_2$ generators, instanton connection, and commutators
(`main.tex` L520–583, L688–874) -/

/-- The first seven $\mathfrak{g}_2$ generators $V_1, \dots, V_7$ (`0`-indexed `0..6`) as linear
combinations of $\Sigma_{ij}$. -/
def g2V : Fin 7 → Matrix (Fin 8) (Fin 8) ℂ
  | 0 => spin7Sigma 4 5 + spin7Sigma 0 1 | 1 => spin7Sigma 4 6 + spin7Sigma 0 2
  | 2 => spin7Sigma 2 5 - spin7Sigma 0 3 | 3 => spin7Sigma 2 6 - spin7Sigma 0 4
  | 4 => spin7Sigma 1 4 + spin7Sigma 0 5 | 5 => spin7Sigma 2 4 + spin7Sigma 0 6
  | 6 => spin7Sigma 5 6 + spin7Sigma 1 2

/-- The second seven $\mathfrak{g}_2$ generators $W_1, \dots, W_7$ (`0`-indexed `0..6`) as linear
combinations of $\Sigma_{ij}$. -/
def g2W : Fin 7 → Matrix (Fin 8) (Fin 8) ℂ
  | 0 => spin7Sigma 3 6 - spin7Sigma 0 1 | 1 => spin7Sigma 3 5 + spin7Sigma 0 2
  | 2 => spin7Sigma 1 6 + spin7Sigma 0 3 | 3 => spin7Sigma 1 5 - spin7Sigma 0 4
  | 4 => spin7Sigma 2 3 + spin7Sigma 0 5 | 5 => spin7Sigma 1 3 - spin7Sigma 0 6
  | 6 => spin7Sigma 3 4 - spin7Sigma 1 2

/-- Spin-connection decomposition: whenever a skew-symmetric coefficient array $\Omega_{jk}$
satisfies the seven anti-self-dual $G_2$-instanton component equations, $\frac{1}{2}\sum_{j,k}
\Omega_{jk} \Sigma_{jk}$ expands purely in $\{V_0, \dots, V_6, W_0, \dots, W_6\}$. -/
theorem spin7Connection_eq_g2_sum (Ω : Fin 7 → Fin 7 → ℂ)
    (hskew : ∀ j k : Fin 7, Ω k j = -Ω j k)
    (h01 : Ω 0 1 = Ω 4 5 - Ω 3 6) (h02 : Ω 0 2 = Ω 4 6 + Ω 3 5)
    (h03 : Ω 0 3 = -Ω 2 5 + Ω 1 6) (h04 : Ω 0 4 = -Ω 2 6 - Ω 1 5)
    (h05 : Ω 0 5 = Ω 1 4 + Ω 2 3) (h06 : Ω 0 6 = Ω 2 4 - Ω 1 3)
    (h12 : Ω 1 2 = Ω 5 6 - Ω 3 4) :
    (1 / 2 : ℂ) • ∑ j : Fin 7, ∑ k : Fin 7, Ω j k • spin7Sigma j k =
      Ω 4 5 • g2V 0 + Ω 3 6 • g2W 0 + Ω 4 6 • g2V 1 + Ω 3 5 • g2W 1 +
      Ω 2 5 • g2V 2 + Ω 1 6 • g2W 2 + Ω 2 6 • g2V 3 + Ω 1 5 • g2W 3 +
      Ω 1 4 • g2V 4 + Ω 2 3 • g2W 4 + Ω 2 4 • g2V 5 + Ω 1 3 • g2W 5 +
      Ω 5 6 • g2V 6 + Ω 3 4 • g2W 6 := by
  have hdiag (j : Fin 7) : Ω j j = 0 := by linear_combination hskew j j / 2
  simp only [Fin.sum_univ_seven, hdiag, zero_smul, spin7Sigma_self,
    hskew 0 1, hskew 0 2, hskew 0 3, hskew 0 4, hskew 0 5, hskew 0 6,
    hskew 1 2, hskew 1 3, hskew 1 4, hskew 1 5, hskew 1 6,
    hskew 2 3, hskew 2 4, hskew 2 5, hskew 2 6, hskew 3 4, hskew 3 5, hskew 3 6,
    hskew 4 5, hskew 4 6, hskew 5 6,
    spin7Sigma_swap 0 1, spin7Sigma_swap 0 2, spin7Sigma_swap 0 3,
    spin7Sigma_swap 0 4, spin7Sigma_swap 0 5, spin7Sigma_swap 0 6,
    spin7Sigma_swap 1 2, spin7Sigma_swap 1 3, spin7Sigma_swap 1 4,
    spin7Sigma_swap 1 5, spin7Sigma_swap 1 6,
    spin7Sigma_swap 2 3, spin7Sigma_swap 2 4, spin7Sigma_swap 2 5, spin7Sigma_swap 2 6,
    spin7Sigma_swap 3 4, spin7Sigma_swap 3 5, spin7Sigma_swap 3 6,
    spin7Sigma_swap 4 5, spin7Sigma_swap 4 6, spin7Sigma_swap 5 6,
    h01, h02, h03, h04, h05, h06, h12, g2V, g2W]
  module

private def g2V2Int : Fin 7 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => sigma2Int 4 5 + sigma2Int 0 1 | 1 => sigma2Int 4 6 + sigma2Int 0 2
  | 2 => sigma2Int 2 5 - sigma2Int 0 3 | 3 => sigma2Int 2 6 - sigma2Int 0 4
  | 4 => sigma2Int 1 4 + sigma2Int 0 5 | 5 => sigma2Int 2 4 + sigma2Int 0 6
  | 6 => sigma2Int 5 6 + sigma2Int 1 2

private def g2W2Int : Fin 7 → Matrix (Fin 8) (Fin 8) ℤ
  | 0 => sigma2Int 3 6 - sigma2Int 0 1 | 1 => sigma2Int 3 5 + sigma2Int 0 2
  | 2 => sigma2Int 1 6 + sigma2Int 0 3 | 3 => sigma2Int 1 5 - sigma2Int 0 4
  | 4 => sigma2Int 2 3 + sigma2Int 0 5 | 5 => sigma2Int 1 3 - sigma2Int 0 6
  | 6 => sigma2Int 3 4 - sigma2Int 1 2

private lemma g2V_eq_half_int (k : Fin 7) : g2V k = (1 / 2 : ℂ) • intMatToC (g2V2Int k) := by
  fin_cases k <;>
    simp only [g2V, g2V2Int, spin7Sigma_eq_half_int, map_add, map_sub, smul_add, smul_sub]

private lemma g2W_eq_half_int (k : Fin 7) : g2W k = (1 / 2 : ℂ) • intMatToC (g2W2Int k) := by
  fin_cases k <;>
    simp only [g2W, g2W2Int, spin7Sigma_eq_half_int, map_add, map_sub, smul_add, smul_sub]

private lemma half_int_neg (M : Matrix (Fin 8) (Fin 8) ℤ) :
    -((1 / 2 : ℂ) • intMatToC M) = (1 / 2 : ℂ) • intMatToC (-M) := by rw [map_neg, smul_neg]

private lemma half_int_add (M N : Matrix (Fin 8) (Fin 8) ℤ) :
    (1 / 2 : ℂ) • intMatToC M + (1 / 2 : ℂ) • intMatToC N =
      (1 / 2 : ℂ) • intMatToC (M + N) := by rw [map_add, smul_add]

private lemma half_int_sub (M N : Matrix (Fin 8) (Fin 8) ℤ) :
    (1 / 2 : ℂ) • intMatToC M - (1 / 2 : ℂ) • intMatToC N =
      (1 / 2 : ℂ) • intMatToC (M - N) := by rw [map_sub, smul_sub]

private lemma half_int_two_nsmul (M : Matrix (Fin 8) (Fin 8) ℤ) :
    2 • ((1 / 2 : ℂ) • intMatToC M) = (1 / 2 : ℂ) • intMatToC ((2 : ℤ) • M) := by
  rw [intMatToC_zsmul, two_smul]; module

private lemma half_int_zero : (0 : Matrix (Fin 8) (Fin 8) ℂ) = (1 / 2 : ℂ) • intMatToC 0 := by
  simp

/-- Each matching pair $(V_k, W_k)$ commutes: $[V_k, W_k] = 0$ for all $k \in \mathrm{Fin}\,7$. -/
@[simp]
theorem g2V_lie_g2W_self (k : Fin 7) : ⁅g2V k, g2W k⁆ = 0 := by
  rw [g2V_eq_half_int, g2W_eq_half_int, half_int_zero]
  fin_cases k <;> exact halfMat_lie_eq rfl

/-- The $84$th nonzero $\mathfrak{g}_2$ commutator $[V_2, W_6] = V_4$ (`0`-indexed:
$[V_1, W_5] = V_3$) completing the $83$ displayed commutator identities. -/
theorem g2V1_lie_g2W5 : ⁅g2V 1, g2W 5⁆ = g2V 3 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int]; exact halfMat_lie_eq rfl

/-- Commutator relations $[V_0, V_j]$ for $0 < j < 7$. -/
theorem g2V0_lie_g2V :
    ⁅g2V 0, g2V 1⁆ = -g2V 6 ∧ ⁅g2V 0, g2V 2⁆ = g2V 5 + g2W 5 ∧
    ⁅g2V 0, g2V 3⁆ = g2V 4 ∧ ⁅g2V 0, g2V 4⁆ = -(2 • g2W 3) ∧
    ⁅g2V 0, g2V 5⁆ = -g2V 2 - g2W 2 ∧ ⁅g2V 0, g2V 6⁆ = g2V 1 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_two_nsmul, half_int_neg, half_int_add,
    half_int_sub]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl,
    halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Commutator relations $[V_1, V_j]$ for $1 < j < 7$. -/
theorem g2V1_lie_g2V :
    ⁅g2V 1, g2V 2⁆ = g2W 4 ∧ ⁅g2V 1, g2V 3⁆ = 2 • g2V 5 ∧
    ⁅g2V 1, g2V 4⁆ = -g2V 2 - g2W 2 ∧ ⁅g2V 1, g2V 5⁆ = -(2 • g2V 3) ∧
    ⁅g2V 1, g2V 6⁆ = -g2V 0 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_two_nsmul, half_int_neg, half_int_sub]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl,
    halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Commutator relations $[V_2, V_j]$ for $2 < j < 7$. -/
theorem g2V2_lie_g2V :
    ⁅g2V 2, g2V 3⁆ = -g2V 6 - g2W 6 ∧ ⁅g2V 2, g2V 4⁆ = g2W 1 ∧
    ⁅g2V 2, g2V 5⁆ = g2V 0 + g2W 0 ∧ ⁅g2V 2, g2V 6⁆ = g2V 3 - g2W 3 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_neg, half_int_add, half_int_sub]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Commutator relations $[V_3, V_j]$ for $3 < j < 7$. -/
theorem g2V3_lie_g2V :
    ⁅g2V 3, g2V 4⁆ = g2V 0 ∧ ⁅g2V 3, g2V 5⁆ = 2 • g2V 1 ∧
    ⁅g2V 3, g2V 6⁆ = -g2V 2 - g2W 2 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_two_nsmul, half_int_neg, half_int_sub]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Commutator relations $[V_4, V_5], [V_4, V_6]$, and $[V_5, V_6]$. -/
theorem g2V45_lie_g2V :
    ⁅g2V 4, g2V 5⁆ = -g2V 6 ∧ ⁅g2V 4, g2V 6⁆ = g2V 5 ∧ ⁅g2V 5, g2V 6⁆ = -g2V 4 := by
  simp only [g2V_eq_half_int, half_int_neg]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Mixed commutator relations $[V_0, W_j]$ for $j \neq 0$. -/
theorem g2V0_lie_g2W :
    ⁅g2V 0, g2W 1⁆ = g2W 6 ∧ ⁅g2V 0, g2W 2⁆ = -g2W 5 ∧
    ⁅g2V 0, g2W 3⁆ = 2 • g2V 4 ∧ ⁅g2V 0, g2W 4⁆ = -g2W 3 ∧
    ⁅g2V 0, g2W 5⁆ = g2W 2 ∧ ⁅g2V 0, g2W 6⁆ = -g2W 1 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_two_nsmul, half_int_neg]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl,
    halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Mixed commutator relations $[V_1, W_j]$ for $j \neq 1$ (including $[V_1, W_5] = V_3$). -/
theorem g2V1_lie_g2W :
    ⁅g2V 1, g2W 0⁆ = g2W 6 ∧ ⁅g2V 1, g2W 2⁆ = g2V 4 - g2W 4 ∧
    ⁅g2V 1, g2W 3⁆ = g2V 5 ∧ ⁅g2V 1, g2W 4⁆ = -g2V 2 ∧
    ⁅g2V 1, g2W 5⁆ = g2V 3 ∧ ⁅g2V 1, g2W 6⁆ = -g2W 0 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_neg, half_int_sub]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl,
    halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Mixed commutator relations $[V_2, W_j]$ for $j \neq 2$. -/
theorem g2V2_lie_g2W :
    ⁅g2V 2, g2W 0⁆ = g2W 5 ∧ ⁅g2V 2, g2W 1⁆ = -(2 • g2W 4) ∧
    ⁅g2V 2, g2W 3⁆ = -g2W 6 ∧ ⁅g2V 2, g2W 4⁆ = 2 • g2W 1 ∧
    ⁅g2V 2, g2W 5⁆ = -g2W 0 ∧ ⁅g2V 2, g2W 6⁆ = g2W 3 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_two_nsmul, half_int_neg]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl,
    halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Mixed commutator relations $[V_3, W_j]$ for $j \neq 3$. -/
theorem g2V3_lie_g2W :
    ⁅g2V 3, g2W 0⁆ = g2V 4 - g2W 4 ∧ ⁅g2V 3, g2W 1⁆ = -g2V 5 ∧
    ⁅g2V 3, g2W 2⁆ = -g2W 6 ∧ ⁅g2V 3, g2W 4⁆ = g2V 0 + g2W 0 ∧
    ⁅g2V 3, g2W 5⁆ = -g2V 1 ∧ ⁅g2V 3, g2W 6⁆ = g2W 2 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_neg, half_int_add, half_int_sub]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl,
    halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Mixed commutator relations $[V_4, W_j]$ for $j \neq 4$. -/
theorem g2V4_lie_g2W :
    ⁅g2V 4, g2W 0⁆ = -g2W 3 ∧ ⁅g2V 4, g2W 1⁆ = g2V 2 ∧
    ⁅g2V 4, g2W 2⁆ = -g2V 1 + g2W 1 ∧ ⁅g2V 4, g2W 3⁆ = -(2 • g2V 0) ∧
    ⁅g2V 4, g2W 5⁆ = g2V 6 + g2W 6 ∧ ⁅g2V 4, g2W 6⁆ = -g2V 5 - g2W 5 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_two_nsmul, half_int_neg, half_int_add,
    half_int_sub]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl,
    halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Mixed commutator relations $[V_5, W_j]$ for $j \neq 5$. -/
theorem g2V5_lie_g2W :
    ⁅g2V 5, g2W 0⁆ = -g2W 2 ∧ ⁅g2V 5, g2W 1⁆ = g2V 3 ∧
    ⁅g2V 5, g2W 2⁆ = g2W 0 ∧ ⁅g2V 5, g2W 3⁆ = -g2V 1 ∧
    ⁅g2V 5, g2W 4⁆ = g2V 6 + g2W 6 ∧ ⁅g2V 5, g2W 6⁆ = g2V 4 - g2W 4 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_neg, half_int_add, half_int_sub]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl,
    halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Mixed commutator relations $[V_6, W_j]$ for $j \neq 6$. -/
theorem g2V6_lie_g2W :
    ⁅g2V 6, g2W 0⁆ = g2W 1 ∧ ⁅g2V 6, g2W 1⁆ = -g2W 0 ∧
    ⁅g2V 6, g2W 2⁆ = -g2V 3 + g2W 3 ∧ ⁅g2V 6, g2W 3⁆ = -g2V 2 - g2W 2 ∧
    ⁅g2V 6, g2W 4⁆ = g2W 5 ∧ ⁅g2V 6, g2W 5⁆ = -g2W 4 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_neg, half_int_add, half_int_sub]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl,
    halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Commutator relations $[W_0, W_j]$ for $0 < j < 7$. -/
theorem g2W0_lie_g2W :
    ⁅g2W 0, g2W 1⁆ = g2V 6 ∧ ⁅g2W 0, g2W 2⁆ = 2 • g2W 5 ∧
    ⁅g2W 0, g2W 3⁆ = -g2V 4 ∧ ⁅g2W 0, g2W 4⁆ = -g2V 3 + g2W 3 ∧
    ⁅g2W 0, g2W 5⁆ = -(2 • g2W 2) ∧ ⁅g2W 0, g2W 6⁆ = g2V 1 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_two_nsmul, half_int_neg, half_int_add]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl,
    halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Commutator relations $[W_1, W_j]$ for $1 < j < 7$. -/
theorem g2W1_lie_g2W :
    ⁅g2W 1, g2W 2⁆ = -g2W 4 ∧ ⁅g2W 1, g2W 3⁆ = g2V 5 + g2W 5 ∧
    ⁅g2W 1, g2W 4⁆ = -(2 • g2V 2) ∧ ⁅g2W 1, g2W 5⁆ = g2V 3 - g2W 3 ∧
    ⁅g2W 1, g2W 6⁆ = g2V 0 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_two_nsmul, half_int_neg, half_int_add,
    half_int_sub]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl,
    halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Commutator relations $[W_2, W_j]$ for $2 < j < 7$. -/
theorem g2W2_lie_g2W :
    ⁅g2W 2, g2W 3⁆ = g2V 6 + g2W 6 ∧ ⁅g2W 2, g2W 4⁆ = -g2W 1 ∧
    ⁅g2W 2, g2W 5⁆ = 2 • g2W 0 ∧ ⁅g2W 2, g2W 6⁆ = -g2V 3 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_two_nsmul, half_int_neg, half_int_add]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Commutator relations $[W_3, W_j]$ for $3 < j < 7$. -/
theorem g2W3_lie_g2W :
    ⁅g2W 3, g2W 4⁆ = g2V 0 ∧ ⁅g2W 3, g2W 5⁆ = -g2V 1 + g2W 1 ∧ ⁅g2W 3, g2W 6⁆ = -g2V 2 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_neg, half_int_add]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Commutator relations $[W_4, W_5], [W_4, W_6]$, and $[W_5, W_6]$. -/
theorem g2W45_lie_g2W :
    ⁅g2W 4, g2W 5⁆ = g2V 6 ∧ ⁅g2W 4, g2W 6⁆ = g2V 5 + g2W 5 ∧
    ⁅g2W 5, g2W 6⁆ = g2V 4 - g2W 4 := by
  simp only [g2V_eq_half_int, g2W_eq_half_int, half_int_add, half_int_sub]
  exact ⟨halfMat_lie_eq rfl, halfMat_lie_eq rfl, halfMat_lie_eq rfl⟩

/-- Combined $14$-element indexing of the $\mathfrak{g}_2$ basis $\{V_0, \dots, V_6,
W_0, \dots, W_6\}$. -/
def g2Gen : Fin 7 ⊕ Fin 7 → Matrix (Fin 8) (Fin 8) ℂ :=
  Sum.elim g2V g2W

@[simp]
theorem g2Gen_inl (k : Fin 7) : g2Gen (Sum.inl k) = g2V k := by rw [g2Gen]; rfl

@[simp]
theorem g2Gen_inr (k : Fin 7) : g2Gen (Sum.inr k) = g2W k := by rw [g2Gen]; rfl

/-- The range of `g2Gen` is the union of the ranges of `g2V` and `g2W`. -/
theorem range_g2Gen : Set.range g2Gen = Set.range g2V ∪ Set.range g2W := by
  rw [g2Gen]; exact Set.Sum.elim_range g2V g2W

private def g2DualSigma : Fin 7 ⊕ Fin 7 → Matrix (Fin 8) (Fin 8) ℂ
  | Sum.inl 0 => spin7Sigma 4 5 | Sum.inl 1 => spin7Sigma 4 6
  | Sum.inl 2 => spin7Sigma 2 5 | Sum.inl 3 => spin7Sigma 2 6
  | Sum.inl 4 => spin7Sigma 1 4 | Sum.inl 5 => spin7Sigma 2 4
  | Sum.inl 6 => spin7Sigma 5 6
  | Sum.inr 0 => spin7Sigma 3 6 | Sum.inr 1 => spin7Sigma 3 5
  | Sum.inr 2 => spin7Sigma 1 6 | Sum.inr 3 => spin7Sigma 1 5
  | Sum.inr 4 => spin7Sigma 2 3 | Sum.inr 5 => spin7Sigma 1 3
  | Sum.inr 6 => spin7Sigma 3 4

private lemma trace_g2DualSigma_mul_g2Gen (t s : Fin 7 ⊕ Fin 7) :
    (g2DualSigma t * g2Gen s).trace = if t = s then (-2 : ℂ) else 0 := by
  rcases t with i | i <;> rcases s with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [g2DualSigma, g2Gen, g2V, g2W, mul_add, mul_sub, trace_add, trace_sub,
      trace_spin7Sigma_mul_of_lt]

/-- The $14$ generators $\{V_0, \dots, V_6, W_0, \dots, W_6\}$ are linearly independent over
$\mathbb{C}$. -/
theorem linearIndependent_complex_g2Gen : LinearIndependent ℂ g2Gen := by
  rw [Fintype.linearIndependent_iff]
  intro c hc t
  have h0 : (g2DualSigma t * ∑ s : Fin 7 ⊕ Fin 7, c s • g2Gen s).trace = 0 := by
    rw [hc, mul_zero, trace_zero]
  rw [Finset.mul_sum, trace_sum] at h0
  have hsum : (∑ s : Fin 7 ⊕ Fin 7, (g2DualSigma t * (c s • g2Gen s)).trace) = (-2 : ℂ) * c t := by
    trans ∑ s : Fin 7 ⊕ Fin 7, if s = t then c s * (-2 : ℂ) else 0
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_smul_comm, trace_smul, smul_eq_mul, trace_g2DualSigma_mul_g2Gen]
      by_cases hst : s = t
      · subst hst; simp
      · simp [hst, Ne.symm hst]
    · rw [Finset.sum_ite_eq' Finset.univ t]; simp [mul_comm]
  rw [hsum] at h0
  exact (mul_eq_zero.mp h0).resolve_left (by norm_num)

/-- The $14$ generators $\{V_0, \dots, V_6, W_0, \dots, W_6\}$ are linearly independent over
$\mathbb{R}$. -/
theorem linearIndependent_real_g2Gen : LinearIndependent ℝ g2Gen :=
  linearIndependent_complex_g2Gen.restrict_scalars' ℝ

private def g2SpanR : Submodule ℝ (Matrix (Fin 8) (Fin 8) ℂ) :=
  Submodule.span ℝ (Set.range g2V ∪ Set.range g2W)

private lemma g2V_mem_g2SpanR (k : Fin 7) : g2V k ∈ g2SpanR :=
  Submodule.subset_span (Or.inl ⟨k, rfl⟩)

private lemma g2W_mem_g2SpanR (k : Fin 7) : g2W k ∈ g2SpanR :=
  Submodule.subset_span (Or.inr ⟨k, rfl⟩)

private lemma add_mem_g2 {X Y} (hX : X ∈ g2SpanR) (hY : Y ∈ g2SpanR) : X + Y ∈ g2SpanR :=
  Submodule.add_mem _ hX hY

private lemma sub_mem_g2 {X Y} (hX : X ∈ g2SpanR) (hY : Y ∈ g2SpanR) : X - Y ∈ g2SpanR :=
  Submodule.sub_mem _ hX hY

private lemma neg_mem_g2 {X} (hX : X ∈ g2SpanR) : -X ∈ g2SpanR :=
  Submodule.neg_mem _ hX

private lemma g2V_lie_g2V_mem (i j : Fin 7) : ⁅g2V i, g2V j⁆ ∈ g2SpanR := by
  have hlt : ∀ a b : Fin 7, a < b → ⁅g2V a, g2V b⁆ ∈ g2SpanR := by
    refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro hab
    all_goals try exact absurd hab (by decide)
    all_goals
      simp only [g2V0_lie_g2V, g2V1_lie_g2V, g2V2_lie_g2V, g2V3_lie_g2V, g2V45_lie_g2V, two_smul]
      repeat with_reducible first
        | apply add_mem_g2 | apply sub_mem_g2 | apply neg_mem_g2
        | exact g2V_mem_g2SpanR _ | exact g2W_mem_g2SpanR _
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt i j hij
  · simp
  · rw [← lie_skew]; exact neg_mem_g2 (hlt j i hji)

private lemma g2W_lie_g2W_mem (i j : Fin 7) : ⁅g2W i, g2W j⁆ ∈ g2SpanR := by
  have hlt : ∀ a b : Fin 7, a < b → ⁅g2W a, g2W b⁆ ∈ g2SpanR := by
    refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro hab
    all_goals try exact absurd hab (by decide)
    all_goals
      simp only [g2W0_lie_g2W, g2W1_lie_g2W, g2W2_lie_g2W, g2W3_lie_g2W, g2W45_lie_g2W, two_smul]
      repeat with_reducible first
        | apply add_mem_g2 | apply sub_mem_g2 | apply neg_mem_g2
        | exact g2V_mem_g2SpanR _ | exact g2W_mem_g2SpanR _
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt i j hij
  · simp
  · rw [← lie_skew]; exact neg_mem_g2 (hlt j i hji)

private lemma g2V_lie_g2W_mem : ∀ i j : Fin 7, ⁅g2V i, g2W j⁆ ∈ g2SpanR := by
  refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine forall_fin7 ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [g2V_lie_g2W_self, g2V0_lie_g2W, g2V1_lie_g2W, g2V2_lie_g2W, g2V3_lie_g2W,
      g2V4_lie_g2W, g2V5_lie_g2W, g2V6_lie_g2W, two_smul]
    repeat with_reducible first
      | apply add_mem_g2 | apply sub_mem_g2 | apply neg_mem_g2
      | exact Submodule.zero_mem _ | exact g2V_mem_g2SpanR _ | exact g2W_mem_g2SpanR _

/-- The $14$-dimensional real Lie subalgebra $\mathfrak{g}_2 \subset M_8(\mathbb{C})$ spanned by
$\{V_0, \dots, V_6, W_0, \dots, W_6\}$. -/
def g2LieSubalgebra : LieSubalgebra ℝ (Matrix (Fin 8) (Fin 8) ℂ) where
  __ := g2SpanR
  lie_mem' {X Y} hX hY := by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      induction hY using Submodule.span_induction with
      | mem y hy =>
        rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases hy with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact g2V_lie_g2V_mem i j
        · exact g2V_lie_g2W_mem i j
        · rw [← lie_skew]; exact neg_mem_g2 (g2V_lie_g2W_mem j i)
        · exact g2W_lie_g2W_mem i j
      | zero => simp
      | add a b _ _ ha hb => rw [lie_add]; exact add_mem_g2 ha hb
      | smul r a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ r ha
    | zero => simp
    | add a b _ _ ha hb => rw [add_lie]; exact add_mem_g2 ha hb
    | smul r a _ ha => rw [smul_lie]; exact Submodule.smul_mem _ r ha

@[simp]
theorem mem_g2LieSubalgebra_iff {X : Matrix (Fin 8) (Fin 8) ℂ} :
    X ∈ g2LieSubalgebra ↔ X ∈ Submodule.span ℝ (Set.range g2V ∪ Set.range g2W) :=
  Iff.rfl

/-- `g2LieSubalgebra` equals the Lie span generated by $\{V_0, \dots, V_6, W_0, \dots, W_6\}$. -/
theorem g2LieSubalgebra_eq_lieSpan :
    g2LieSubalgebra =
      LieSubalgebra.lieSpan ℝ (Matrix (Fin 8) (Fin 8) ℂ) (Set.range g2V ∪ Set.range g2W) := by
  apply le_antisymm
  · rw [← LieSubalgebra.toSubmodule_le_toSubmodule]
    change Submodule.span ℝ (Set.range g2V ∪ Set.range g2W) ≤ _
    exact Submodule.span_le.mpr LieSubalgebra.subset_lieSpan
  · exact LieSubalgebra.lieSpan_le.mpr Submodule.subset_span

/-- `g2LieSubalgebra` is a Lie subalgebra of `spin7LieSubalgebra`. -/
theorem g2LieSubalgebra_le_spin7LieSubalgebra : g2LieSubalgebra ≤ spin7LieSubalgebra := by
  rw [← LieSubalgebra.toSubmodule_le_toSubmodule]
  change g2SpanR ≤ spin7SpanR
  rw [g2SpanR, Submodule.span_le]
  rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩) <;> fin_cases k <;> simp only [g2V, g2W] <;>
    first
    | exact Submodule.add_mem _ (spin7Sigma_mem_spin7SpanR _ _) (spin7Sigma_mem_spin7SpanR _ _)
    | exact Submodule.sub_mem _ (spin7Sigma_mem_spin7SpanR _ _) (spin7Sigma_mem_spin7SpanR _ _)

/-- The real Lie subalgebra `g2LieSubalgebra` has dimension $14$. -/
theorem finrank_g2LieSubalgebra : Module.finrank ℝ g2LieSubalgebra = 14 := by
  change Module.finrank ℝ g2SpanR = 14
  rw [g2SpanR, ← range_g2Gen, finrank_span_eq_card linearIndependent_real_g2Gen]
  decide

/-! ### Unique $G_2$-invariant unit spinor and sign repair (`main.tex` L876–894) -/

/-- The spinor vector $\frac{1}{\sqrt{2}}(0, 1, 0, 0, 0, 0, 0, -1)^T$ with a minus sign in the
last component. -/
def eta0Paper : Fin 8 → ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • ![(0 : ℂ), 1, 0, 0, 0, 0, 0, -1]

/-- The repaired unit $\mathfrak{g}_2$-invariant spinor
$\eta_0 = \frac{1}{\sqrt{2}}(0, 1, 0, 0, 0, 0, 0, 1)^T$. -/
def eta0Repaired : Fin 8 → ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ • ![(0 : ℂ), 1, 0, 0, 0, 0, 0, 1]

private def etaPaperInt : Fin 8 → ℤ
  | 1 => 1 | 7 => -1 | _ => 0

private def etaRepInt : Fin 8 → ℤ
  | 1 => 1 | 7 => 1 | _ => 0

private def mulVec8Int (A : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  fun r ↦
    A r 0 * v 0 + A r 1 * v 1 + A r 2 * v 2 + A r 3 * v 3 +
    A r 4 * v 4 + A r 5 * v 5 + A r 6 * v 6 + A r 7 * v 7

private lemma intMatToC_mulVec_int (M : Matrix (Fin 8) (Fin 8) ℤ) (v : Fin 8 → ℤ) :
    intMatToC M *ᵥ (fun r ↦ (v r : ℂ)) = fun r ↦ (mulVec8Int M v r : ℂ) := by
  ext r; simp [mulVec, dotProduct, Fin.sum_univ_eight, intMatToC_apply, mulVec8Int]

private lemma inv_sqrt2_mul_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, h2, one_div]

/-- Hermitian inner-product normalization $\eta_0^\dagger \eta_0 = 1$ for `eta0Paper`. -/
theorem dotProduct_star_eta0Paper : dotProduct (star eta0Paper) eta0Paper = 1 := by
  simp only [eta0Paper, Pi.star_def, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, dotProduct, Fin.sum_univ_eight]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination 2 * inv_sqrt2_mul_self

/-- Hermitian inner-product normalization $\eta_0^\dagger \eta_0 = 1$ for `eta0Repaired`. -/
theorem dotProduct_star_eta0Repaired : dotProduct (star eta0Repaired) eta0Repaired = 1 := by
  simp only [eta0Repaired, Pi.star_def, Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, dotProduct, Fin.sum_univ_eight]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  linear_combination 2 * inv_sqrt2_mul_self

/-- Euclidean norm-squared normalization $\sum_{i=0}^7 \|\eta_0(i)\|^2 = 1$ for `eta0Repaired`. -/
theorem norm_sq_sum_eta0Repaired : ∑ i : Fin 8, ‖eta0Repaired i‖ ^ 2 = 1 := by
  simp only [eta0Repaired, Fin.sum_univ_eight, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), norm_inv]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

private lemma eta0Paper_eq_int :
    eta0Paper = (Real.sqrt 2 : ℂ)⁻¹ • fun r ↦ (etaPaperInt r : ℂ) := by
  funext r; revert r
  refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [eta0Paper, etaPaperInt]

private lemma eta0Repaired_eq_int :
    eta0Repaired = (Real.sqrt 2 : ℂ)⁻¹ • fun r ↦ (etaRepInt r : ℂ) := by
  funext r; revert r
  refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [eta0Repaired, etaRepInt]

/-- Explicit nonzero action of $V_1$ (`g2V 0`) on `eta0Paper`. -/
theorem g2V_zero_mulVec_eta0Paper :
    g2V 0 *ᵥ eta0Paper = (Real.sqrt 2 : ℂ)⁻¹ • ![(1 : ℂ), 0, -1, 0, 0, 0, 0, 0] := by
  have hm : ∀ r : Fin 8, mulVec8Int (g2V2Int 0) etaPaperInt r =
      2 * ![(1 : ℤ), 0, -1, 0, 0, 0, 0, 0] r :=
    forall_fin8 rfl rfl rfl rfl rfl rfl rfl rfl
  rw [eta0Paper_eq_int, mulVec_smul, g2V_eq_half_int 0, smul_mulVec, intMatToC_mulVec_int]
  congr 1; funext r; revert r
  refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [hm]

/-- `eta0Paper` is not annihilated by $V_1$ (`g2V 0`). -/
theorem g2V_zero_mulVec_eta0Paper_ne_zero : g2V 0 *ᵥ eta0Paper ≠ 0 := by
  rw [g2V_zero_mulVec_eta0Paper]
  intro h0
  have h := congrFun h0 0
  simp only [Pi.smul_apply, Pi.zero_apply, Matrix.cons_val_zero, smul_eq_mul, mul_one,
    inv_eq_zero, Complex.ofReal_eq_zero] at h
  exact (Real.sqrt_ne_zero'.mpr (by norm_num)) h

/-- `eta0Paper` does not lie in the joint kernel of $\{V_k, W_k\}_{k=0}^6$. -/
theorem not_forall_g2_mulVec_eta0Paper :
    ¬ ∀ k : Fin 7, g2V k *ᵥ eta0Paper = 0 ∧ g2W k *ᵥ eta0Paper = 0 :=
  fun h ↦ g2V_zero_mulVec_eta0Paper_ne_zero (h 0).1

/-- `eta0Repaired` is annihilated by all seven generators $V_0, \dots, V_6$. -/
@[simp]
theorem g2V_mulVec_eta0Repaired (k : Fin 7) : g2V k *ᵥ eta0Repaired = 0 := by
  have hall : ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).all (fun j ↦
      ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).all (fun r ↦
        decide (mulVec8Int (g2V2Int j) etaRepInt r = 0))) = true := rfl
  rw [eta0Repaired_eq_int, mulVec_smul, g2V_eq_half_int k, smul_mulVec, intMatToC_mulVec_int]
  ext r
  have hr := of_decide_eq_true (all_fin8_apply (all_fin7_apply hall k) r)
  simp [hr]

/-- `eta0Repaired` is annihilated by all seven generators $W_0, \dots, W_6$. -/
@[simp]
theorem g2W_mulVec_eta0Repaired (k : Fin 7) : g2W k *ᵥ eta0Repaired = 0 := by
  have hall : ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).all (fun j ↦
      ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).all (fun r ↦
        decide (mulVec8Int (g2W2Int j) etaRepInt r = 0))) = true := rfl
  rw [eta0Repaired_eq_int, mulVec_smul, g2W_eq_half_int k, smul_mulVec, intMatToC_mulVec_int]
  ext r
  have hr := of_decide_eq_true (all_fin8_apply (all_fin7_apply hall k) r)
  simp [hr]

/-- Every element of `g2LieSubalgebra` annihilates `eta0Repaired`. -/
theorem mulVec_eta0Repaired_of_mem_g2LieSubalgebra {X : Matrix (Fin 8) (Fin 8) ℂ}
    (hX : X ∈ g2LieSubalgebra) : X *ᵥ eta0Repaired = 0 := by
  rw [mem_g2LieSubalgebra_iff] at hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact g2V_mulVec_eta0Repaired k
    · exact g2W_mulVec_eta0Repaired k
  | zero => exact zero_mulVec eta0Repaired
  | add a b _ _ ha hb => rw [add_mulVec, ha, hb, add_zero]
  | smul r a _ ha => rw [Algebra.smul_def, ← mulVec_mulVec, ha, mulVec_zero]

/-- The joint $\mathfrak{g}_2$-spinor kernel
$\{\eta \in \mathbb{C}^8 \mid \forall k,\, V_k \eta = 0 \land W_k \eta = 0\}$. -/
def g2SpinorKernel : Submodule ℂ (Fin 8 → ℂ) where
  carrier := {η | ∀ k : Fin 7, g2V k *ᵥ η = 0 ∧ g2W k *ᵥ η = 0}
  zero_mem' k := ⟨mulVec_zero _, mulVec_zero _⟩
  add_mem' {η₁ η₂} h₁ h₂ k :=
    ⟨by rw [mulVec_add, (h₁ k).1, (h₂ k).1, add_zero],
      by rw [mulVec_add, (h₁ k).2, (h₂ k).2, add_zero]⟩
  smul_mem' c {η} h k :=
    ⟨by rw [mulVec_smul, (h k).1, smul_zero],
      by rw [mulVec_smul, (h k).2, smul_zero]⟩

@[simp]
theorem mem_g2SpinorKernel_iff {η : Fin 8 → ℂ} :
    η ∈ g2SpinorKernel ↔ ∀ k : Fin 7, g2V k *ᵥ η = 0 ∧ g2W k *ᵥ η = 0 :=
  Iff.rfl

private lemma half_int_row_eq_zero {M : Matrix (Fin 8) (Fin 8) ℤ} {η : Fin 8 → ℂ}
    (h : ((1 / 2 : ℂ) • intMatToC M) *ᵥ η = 0) (r : Fin 8) :
    ∑ c : Fin 8, (M r c : ℂ) * η c = 0 := by
  have hr : (((1 / 2 : ℂ) • intMatToC M) *ᵥ η) r = 0 := congrFun h r
  rw [smul_mulVec, Pi.smul_apply, smul_eq_mul] at hr
  simpa only [mulVec, dotProduct, intMatToC_apply] using
    (mul_eq_zero.mp hr).resolve_left (by norm_num)

private def isSingleRow (M : Matrix (Fin 8) (Fin 8) ℤ) (r c : Fin 8) : Bool :=
  decide (M r c ≠ 0) &&
    ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).all fun j ↦ decide (j = c ∨ M r j = 0)

private lemma eq_zero_of_isSingleRow {M : Matrix (Fin 8) (Fin 8) ℤ} {η : Fin 8 → ℂ}
    (h : ((1 / 2 : ℂ) • intMatToC M) *ᵥ η = 0) {r c : Fin 8}
    (hs : isSingleRow M r c = true) : η c = 0 := by
  rw [isSingleRow, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hr := half_int_row_eq_zero h r
  rw [Finset.sum_eq_single c
    (fun j _ hj ↦ by
      have hj0 := (of_decide_eq_true (all_fin8_apply hs.2 j)).resolve_left hj
      simp [hj0])
    (by simp)] at hr
  exact (mul_eq_zero.mp hr).resolve_left (Int.cast_ne_zero.mpr hs.1)

/-- The joint kernel of $\{V_k, W_k\}_{k=0}^6$ on $\mathbb{C}^8$ is spanned by `eta0Repaired`. -/
theorem g2SpinorKernel_eq_span : g2SpinorKernel = Submodule.span ℂ {eta0Repaired} := by
  apply le_antisymm
  · intro η hη
    rw [mem_g2SpinorKernel_iff] at hη
    have hv1 := (hη 1).1; rw [g2V_eq_half_int 1] at hv1
    have hw1 := (hη 1).2; rw [g2W_eq_half_int 1] at hw1
    have hv0 := (hη 0).1; rw [g2V_eq_half_int 0] at hv0
    have h2 : η 2 = 0 := eq_zero_of_isSingleRow hv1 (r := 0) rfl
    have h0 : η 0 = 0 := eq_zero_of_isSingleRow hv1 (r := 2) rfl
    have h6 : η 6 = 0 := eq_zero_of_isSingleRow hv1 (r := 4) rfl
    have h4 : η 4 = 0 := eq_zero_of_isSingleRow hv1 (r := 6) rfl
    have h5 : η 5 = 0 := eq_zero_of_isSingleRow hw1 (r := 3) rfl
    have h3 : η 3 = 0 := eq_zero_of_isSingleRow hw1 (r := 5) rfl
    have hr0 := half_int_row_eq_zero hv0 0
    rw [Fin.sum_univ_eight,
      show g2V2Int 0 0 0 = 0 from rfl, show g2V2Int 0 0 1 = 1 from rfl,
      show g2V2Int 0 0 2 = 0 from rfl, show g2V2Int 0 0 3 = 0 from rfl,
      show g2V2Int 0 0 4 = 0 from rfl, show g2V2Int 0 0 5 = 0 from rfl,
      show g2V2Int 0 0 6 = 0 from rfl, show g2V2Int 0 0 7 = -1 from rfl] at hr0
    simp only [Int.cast_zero, Int.cast_one, Int.cast_neg] at hr0
    have h17 : η 7 = η 1 := by linear_combination -hr0
    rw [Submodule.mem_span_singleton]
    refine ⟨η 1 * (Real.sqrt 2 : ℂ), ?_⟩
    have hsq : (η 1 * (Real.sqrt 2 : ℂ)) * ((Real.sqrt 2 : ℂ)⁻¹ * 1) = η 1 := by
      rw [mul_one, mul_assoc, mul_inv_cancel₀, mul_one]
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    funext r; revert r
    refine forall_fin8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [eta0Repaired, h0]
    · exact hsq
    · simp [eta0Repaired, h2]
    · simp [eta0Repaired, h3]
    · simp [eta0Repaired, h4]
    · simp [eta0Repaired, h5]
    · simp [eta0Repaired, h6]
    · exact hsq.trans h17.symm
  · rw [Submodule.span_singleton_le_iff_mem, mem_g2SpinorKernel_iff]
    exact fun k ↦ ⟨g2V_mulVec_eta0Repaired k, g2W_mulVec_eta0Repaired k⟩

/-- The joint kernel `g2SpinorKernel` is $1$-dimensional over $\mathbb{C}$. -/
theorem finrank_g2SpinorKernel : Module.finrank ℂ g2SpinorKernel = 1 := by
  have hne : eta0Repaired ≠ 0 := fun h0 ↦ by
    have h := dotProduct_star_eta0Repaired; rw [h0, dotProduct_zero] at h; exact zero_ne_one h
  rw [g2SpinorKernel_eq_span]
  exact finrank_span_singleton hne

/-! ### Antisymmetrized triple Dirac product and reconstructed $G_2$ $3$-form
(`main.tex` L895–908) -/

/-- Antisymmetrized triple product $\Gamma_{ijk} = \frac{1}{3!} \sum_{\sigma \in S_3}
\mathrm{sgn}(\sigma)\, \Gamma_{\sigma(i)}\Gamma_{\sigma(j)}\Gamma_{\sigma(k)}$. -/
def diracGamma3 (i j k : Fin 7) : Matrix (Fin 8) (Fin 8) ℂ :=
  (1 / 6 : ℂ) • ∑ σ : Equiv.Perm (Fin 3),
    Equiv.Perm.sign σ •
      (diracGamma (![i, j, k] (σ 0)) *
        diracGamma (![i, j, k] (σ 1)) *
        diracGamma (![i, j, k] (σ 2)))

theorem diracGamma3_def (i j k : Fin 7) :
    diracGamma3 i j k =
      (1 / 6 : ℂ) • ∑ σ : Equiv.Perm (Fin 3),
        Equiv.Perm.sign σ •
          (diracGamma (![i, j, k] (σ 0)) *
            diracGamma (![i, j, k] (σ 1)) *
            diracGamma (![i, j, k] (σ 2))) :=
  diracGamma3.eq_def i j k

/-- The antisymmetrized triple Dirac product $\Gamma_{ijk}$ is skew-Hermitian:
$\Gamma_{ijk}^\dagger = -\Gamma_{ijk}$. -/
@[simp]
theorem diracGamma3_conjTranspose (i j k : Fin 7) :
    (diracGamma3 i j k)ᴴ = -diracGamma3 i j k := by
  rw [diracGamma3_def, conjTranspose_smul]
  have hs : star (1 / 6 : ℂ) = (1 / 6 : ℂ) := by norm_num
  rw [hs, ← smul_neg]; congr 1
  rw [conjTranspose_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0 : Fin 3) 2)) _ _ fun σ ↦ ?_
  have hswap : Equiv.Perm.sign (σ * Equiv.swap (0 : Fin 3) 2) = -Equiv.Perm.sign σ := by
    rw [map_mul, Equiv.Perm.sign_swap (by decide)]; simp
  have h0 : (σ * Equiv.swap (0 : Fin 3) 2) 0 = σ 2 := rfl
  have h1 : (σ * Equiv.swap (0 : Fin 3) 2) 1 = σ 1 := rfl
  have h2 : (σ * Equiv.swap (0 : Fin 3) 2) 2 = σ 0 := rfl
  simp only [Equiv.coe_mulRight, hswap, h0, h1, h2, Units.smul_def, Units.val_neg,
    conjTranspose_zsmul, conjTranspose_mul, diracGamma_conjTranspose, Matrix.mul_assoc,
    neg_zsmul, neg_neg]

/-- Complex-valued spinor $3$-form pairing $i \eta^\dagger \Gamma_{ijk} \eta$. -/
def spinorThreeFormCoeffC (η : Fin 8 → ℂ) (i j k : Fin 7) : ℂ :=
  Complex.I * dotProduct (star η) (diracGamma3 i j k *ᵥ η)

theorem spinorThreeFormCoeffC_def (η : Fin 8 → ℂ) (i j k : Fin 7) :
    spinorThreeFormCoeffC η i j k = Complex.I * dotProduct (star η) (diracGamma3 i j k *ᵥ η) :=
  spinorThreeFormCoeffC.eq_def η i j k

/-- For every spinor $\eta \in \mathbb{C}^8$, $i \eta^\dagger \Gamma_{ijk} \eta$ has zero
imaginary part. -/
@[simp]
theorem spinorThreeFormCoeffC_im (η : Fin 8 → ℂ) (i j k : Fin 7) :
    (spinorThreeFormCoeffC η i j k).im = 0 := by
  have hstar : star (spinorThreeFormCoeffC η i j k) = spinorThreeFormCoeffC η i j k := by
    rw [spinorThreeFormCoeffC_def, star_mul', ← star_dotProduct, star_mulVec,
      diracGamma3_conjTranspose, vecMul_neg, neg_dotProduct, dotProduct_mulVec,
      Complex.star_def, Complex.conj_I]
    ring
  exact Complex.conj_eq_iff_im.mp hstar

/-- Real coefficient $\psi_{ijk}(\eta) = \mathrm{Re}(i \eta^\dagger \Gamma_{ijk} \eta)$ of the
spinor $3$-form. -/
def spinorThreeFormCoeff (η : Fin 8 → ℂ) (i j k : Fin 7) : ℝ :=
  (spinorThreeFormCoeffC η i j k).re

@[simp]
theorem ofReal_spinorThreeFormCoeff (η : Fin 8 → ℂ) (i j k : Fin 7) :
    (spinorThreeFormCoeff η i j k : ℂ) = spinorThreeFormCoeffC η i j k := by
  apply Complex.ext; exacts [rfl, by simp]

/-- The reconstructed real $3$-form $\psi(\eta) = \sum_{i,j,k} \psi_{ijk}(\eta)\, e^{ijk}$ on
`EuclideanSpace ℝ (Fin 7)`. -/
def spinorThreeForm (η : Fin 8 → ℂ) : (EuclideanSpace ℝ (Fin 7)) [⋀^Fin 3]→L[ℝ] ℝ :=
  ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
    spinorThreeFormCoeff η i j k • stdBasisForm ![i, j, k]

theorem spinorThreeForm_def (η : Fin 8 → ℂ) :
    spinorThreeForm η =
      ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
        spinorThreeFormCoeff η i j k • stdBasisForm ![i, j, k] :=
  spinorThreeForm.eq_def η

private lemma sum_perm_fin3 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    (∑ σ : Equiv.Perm (Fin 3), f σ) =
      f 1 + f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) +
      f (Equiv.swap 0 1) + f (Equiv.swap 0 2) + f (Equiv.swap 1 2) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
        Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by decide
  rw [huniv]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; abel

private def dot8Int (u v : Fin 8 → ℤ) : ℤ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3 +
  u 4 * v 4 + u 5 * v 5 + u 6 * v 6 + u 7 * v 7

private def tripleVecInt (a b c : Fin 7) (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  mulVec8Int (diracInt a) (mulVec8Int (diracInt b) (mulVec8Int (diracInt c) v))

private def gamma3QuadInt (v : Fin 8 → ℤ) (i j k : Fin 7) : ℤ :=
  dot8Int v (tripleVecInt i j k v) + dot8Int v (tripleVecInt j k i v) +
  dot8Int v (tripleVecInt k i j v) - dot8Int v (tripleVecInt j i k v) -
  dot8Int v (tripleVecInt k j i v) - dot8Int v (tripleVecInt i k j v)

private lemma diracGamma3_six_perm (i j k : Fin 7) :
    diracGamma3 i j k =
      (1 / 6 : ℂ) •
        (diracGamma i * diracGamma j * diracGamma k +
          diracGamma j * diracGamma k * diracGamma i +
          diracGamma k * diracGamma i * diracGamma j -
          diracGamma j * diracGamma i * diracGamma k -
          diracGamma k * diracGamma j * diracGamma i -
          diracGamma i * diracGamma k * diracGamma j) := by
  rw [diracGamma3_def, sum_perm_fin3,
    show Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 from rfl,
    show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 by decide,
    show Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 1 by decide,
    show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 by decide,
    show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 by decide,
    show Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 by decide]
  change (1 / 6 : ℂ) •
      ((1 : ℤˣ) • (diracGamma i * diracGamma j * diracGamma k) +
        (1 : ℤˣ) • (diracGamma j * diracGamma k * diracGamma i) +
        (1 : ℤˣ) • (diracGamma k * diracGamma i * diracGamma j) +
        (-1 : ℤˣ) • (diracGamma j * diracGamma i * diracGamma k) +
        (-1 : ℤˣ) • (diracGamma k * diracGamma j * diracGamma i) +
        (-1 : ℤˣ) • (diracGamma i * diracGamma k * diracGamma j)) = _
  simp only [Units.smul_def, Units.val_one, Units.val_neg, one_smul, neg_smul]
  congr 1

private lemma dot_triple_diracGamma_int (v : Fin 8 → ℤ) (a b c : Fin 7) :
    dotProduct (fun r : Fin 8 ↦ (v r : ℂ))
        ((diracGamma a * diracGamma b * diracGamma c) *ᵥ fun r : Fin 8 ↦ (v r : ℂ)) =
      (-Complex.I) * ((dot8Int v (tripleVecInt a b c v) : ℤ) : ℂ) := by
  have hI3 : Complex.I * (Complex.I * Complex.I) = -Complex.I := by rw [Complex.I_mul_I]; ring
  rw [diracGamma_eq_intMatToC, diracGamma_eq_intMatToC, diracGamma_eq_intMatToC]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, hI3, smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  congr 1
  rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, intMatToC_mulVec_int,
    intMatToC_mulVec_int, intMatToC_mulVec_int]
  simp [dotProduct, Fin.sum_univ_eight, dot8Int, tripleVecInt]

private lemma spinorThreeFormCoeffC_int_vec (v : Fin 8 → ℤ) (i j k : Fin 7) :
    spinorThreeFormCoeffC ((Real.sqrt 2 : ℂ)⁻¹ • fun r ↦ (v r : ℂ)) i j k =
      (1 / 12 : ℂ) * (gamma3QuadInt v i j k : ℂ) := by
  rw [spinorThreeFormCoeffC_def, diracGamma3_six_perm, smul_mulVec, mulVec_smul]
  have hst : star ((Real.sqrt 2 : ℂ)⁻¹ • fun r : Fin 8 ↦ (v r : ℂ)) =
      (Real.sqrt 2 : ℂ)⁻¹ • fun r : Fin 8 ↦ (v r : ℂ) := by ext r; simp
  rw [hst, smul_dotProduct, dotProduct_smul, dotProduct_smul]
  simp only [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add,
    dot_triple_diracGamma_int, smul_eq_mul, gamma3QuadInt, Int.cast_sub, Int.cast_add]
  have hcalc : ∀ x : ℂ,
      Complex.I * ((Real.sqrt 2 : ℂ)⁻¹ * (1 / 6 * ((Real.sqrt 2 : ℂ)⁻¹ * x))) =
        (Complex.I / 6) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * x := fun x ↦ by ring
  rw [hcalc, inv_sqrt2_mul_self]
  linear_combination (-(1 / 12 : ℂ) *
    ((dot8Int v (tripleVecInt i j k v) : ℂ) + (dot8Int v (tripleVecInt j k i v) : ℂ) +
      (dot8Int v (tripleVecInt k i j v) : ℂ) - (dot8Int v (tripleVecInt j i k v) : ℂ) -
      (dot8Int v (tripleVecInt k j i v) : ℂ) - (dot8Int v (tripleVecInt i k j v) : ℂ))) *
    Complex.I_mul_I

private def paperPhi0Sign (i j k : Fin 7) : ℤ :=
  det3Int 0 1 2 i j k + det3Int 0 3 4 i j k + det3Int 1 3 5 i j k +
  det3Int 2 3 6 i j k - det3Int 0 5 6 i j k + det3Int 1 4 6 i j k -
  det3Int 2 4 5 i j k

private lemma paperStdG2Form_apply_stdBasis7 (i j k : Fin 7) :
    paperStdG2Form ![stdBasis7 i, stdBasis7 j, stdBasis7 k] = (paperPhi0Sign i j k : ℝ) := by
  rw [paperStdG2Form_eq]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    stdBasisForm_apply_three, paperPhi0Sign]
  push_cast; ring

private lemma etaRep_gamma3QuadInt (i j k : Fin 7) :
    gamma3QuadInt etaRepInt i j k = 12 * paperPhi0Sign i j k := by
  have hall : ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).all (fun a ↦
      ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).all (fun b ↦
        ([0, 1, 2, 3, 4, 5, 6] : List (Fin 7)).all (fun c ↦
          decide (gamma3QuadInt etaRepInt a b c = 12 * paperPhi0Sign a b c)))) = true := rfl
  exact of_decide_eq_true (all_fin7_apply (all_fin7_apply (all_fin7_apply hall i) j) k)

/-- Evaluating $\psi_{ijk}$ on the repaired unit spinor `eta0Repaired` recovers the exact basis
components of `paperStdG2Form`: $\psi_{ijk}(\eta_0) = \varphi_0(e_i, e_j, e_k)$. -/
theorem spinorThreeFormCoeff_eta0Repaired (i j k : Fin 7) :
    spinorThreeFormCoeff eta0Repaired i j k =
      paperStdG2Form ![stdBasis7 i, stdBasis7 j, stdBasis7 k] := by
  rw [paperStdG2Form_apply_stdBasis7]
  apply Complex.ofReal_injective
  rw [ofReal_spinorThreeFormCoeff, eta0Repaired_eq_int, spinorThreeFormCoeffC_int_vec,
    etaRep_gamma3QuadInt]
  push_cast; ring

private lemma sum_kDelta_int (a : Fin 7) (f : Fin 7 → ℤ) :
    (∑ i : Fin 7, kDelta i a * f i) = f a := by
  have h (i : Fin 7) : kDelta i a * f i = if i = a then f i else 0 := by
    rw [kDelta_def]; split_ifs <;> simp
  simp [h]

private lemma paperPhi0Sign_swap12 (i j k : Fin 7) :
    paperPhi0Sign j i k = -paperPhi0Sign i j k := by
  unfold paperPhi0Sign; simp only [det3Int_def, det2Int_def]; ring

private lemma paperPhi0Sign_swap23 (i j k : Fin 7) :
    paperPhi0Sign i k j = -paperPhi0Sign i j k := by
  unfold paperPhi0Sign; simp only [det3Int_def, det2Int_def]; ring

private lemma sum_paperPhi0Sign_mul_det3Int (a b c : Fin 7) :
    (∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7, paperPhi0Sign i j k * det3Int i j k a b c) =
      6 * paperPhi0Sign a b c := by
  have h1 (i j k : Fin 7) :
      paperPhi0Sign i j k * det3Int i j k a b c =
        kDelta i a * (kDelta j b * (kDelta k c * paperPhi0Sign i j k)) -
        kDelta i a * (kDelta j c * (kDelta k b * paperPhi0Sign i j k)) -
        kDelta i b * (kDelta j a * (kDelta k c * paperPhi0Sign i j k)) +
        kDelta i b * (kDelta j c * (kDelta k a * paperPhi0Sign i j k)) +
        kDelta i c * (kDelta j a * (kDelta k b * paperPhi0Sign i j k)) -
        kDelta i c * (kDelta j b * (kDelta k a * paperPhi0Sign i j k)) := by
    rw [det3Int_def, det2Int_def, det2Int_def, det2Int_def]; ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_kDelta_int]
  have hbac : paperPhi0Sign b a c = -paperPhi0Sign a b c := paperPhi0Sign_swap12 a b c
  have hacb : paperPhi0Sign a c b = -paperPhi0Sign a b c := paperPhi0Sign_swap23 a b c
  have hbca : paperPhi0Sign b c a = paperPhi0Sign a b c := by
    rw [paperPhi0Sign_swap23, hbac, neg_neg]
  have hcab : paperPhi0Sign c a b = paperPhi0Sign a b c := by
    rw [paperPhi0Sign_swap12, hacb, neg_neg]
  have hcba : paperPhi0Sign c b a = -paperPhi0Sign a b c := by
    rw [paperPhi0Sign_swap23, hcab]
  rw [hacb, hbac, hbca, hcab, hcba]; ring

/-- Reconstructed $G_2$ $3$-form theorem: for the repaired $\mathfrak{g}_2$-invariant unit spinor
`eta0Repaired`, $\psi(\eta_0) = 6 \varphi_0$ directly in the standard frame
$\{e_0, \dots, e_6\}$. -/
theorem spinorThreeForm_eta0Repaired :
    spinorThreeForm eta0Repaired = (6 : ℝ) • paperStdG2Form := by
  apply (TauCeti.alternatingFormEquiv (EuclideanSpace ℝ (Fin 7)) 3).symm.injective
  refine InnerProductSpace.ext_inner_right_basis (stdBasis7.toBasis.exteriorPower 3) fun s ↦ ?_
  let f : Fin 3 → Fin 7 := Set.powersetCard.ofFinEmbEquiv.symm s
  have hs : stdBasis7.toBasis.exteriorPower 3 s =
      exteriorPower.ιMulti ℝ 3 (stdBasis7 ∘ f) := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, OrthonormalBasis.coe_toBasis]
  rw [hs, TauCeti.inner_alternatingFormEquiv_symm_ιMulti,
    TauCeti.inner_alternatingFormEquiv_symm_ιMulti]
  have hf : stdBasis7 ∘ f = ![stdBasis7 (f 0), stdBasis7 (f 1), stdBasis7 (f 2)] := by
    funext r; fin_cases r <;> rfl
  rw [hf, spinorThreeForm_def, ContinuousAlternatingMap.smul_apply,
    paperStdG2Form_apply_stdBasis7]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    spinorThreeFormCoeff_eta0Repaired, paperStdG2Form_apply_stdBasis7, stdBasisForm_apply_three,
    smul_eq_mul]
  norm_cast
  exact sum_paperPhi0Sign_mul_det3Int (f 0) (f 1) (f 2)

/-- Evaluating $\psi_{ijk}$ on `eta0Paper` produces $+1$ on $(0,1,2), (1,3,5), (0,5,6), (1,4,6),
(2,4,5)$ and $-1$ on $(2,3,6), (0,3,4)$ when using the un-repaired spinor. -/
theorem spinorThreeFormCoeff_eta0Paper_printed :
    spinorThreeFormCoeff eta0Paper 0 1 2 = 1 ∧ spinorThreeFormCoeff eta0Paper 1 3 5 = 1 ∧
    spinorThreeFormCoeff eta0Paper 0 5 6 = 1 ∧ spinorThreeFormCoeff eta0Paper 1 4 6 = 1 ∧
    spinorThreeFormCoeff eta0Paper 2 4 5 = 1 ∧ spinorThreeFormCoeff eta0Paper 2 3 6 = -1 ∧
    spinorThreeFormCoeff eta0Paper 0 3 4 = -1 := by
  have eval_one {i j k : Fin 7} {s : ℤ}
      (hd : gamma3QuadInt etaPaperInt i j k = 12 * s) :
      spinorThreeFormCoeff eta0Paper i j k = (s : ℝ) := by
    apply Complex.ofReal_injective
    rw [ofReal_spinorThreeFormCoeff, eta0Paper_eq_int, spinorThreeFormCoeffC_int_vec, hd]
    push_cast; ring
  exact ⟨mod_cast eval_one (s := 1) rfl, mod_cast eval_one (s := 1) rfl,
    mod_cast eval_one (s := 1) rfl, mod_cast eval_one (s := 1) rfl,
    mod_cast eval_one (s := 1) rfl, mod_cast eval_one (s := -1) rfl,
    mod_cast eval_one (s := -1) rfl⟩

end Papers.arxiv_2102_05578
