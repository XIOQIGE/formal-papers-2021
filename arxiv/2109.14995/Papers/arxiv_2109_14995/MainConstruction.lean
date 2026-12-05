module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Kharaghani, Sho Suda, Vlad Zaitsev,
   "On a class of optimal constant weight ternary codes", arXiv:2109.14995,
   https://arxiv.org/abs/2109.14995. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_14995.Defs
public import Papers.arxiv_2109_14995.Prelims
public import Papers.arxiv_2109_14995.ProjectiveOA

/-!
# Main Recursive Constructions of Optimal Constant-Weight Ternary Codes

This module formalizes Section 3 of `arXiv:2109.14995`:

1. **Kronecker all-ones replication** (`kroneckerOneRow`): repeating each column of a weighing
   matrix `q` times preserves row orthogonality while scaling lengths, weights, and Hamming
   distances by `q`.
2. **Row-substitution codes (`\ref{T1}`)**: substituting rows of a Jacobsthal matrix of odd prime
   power order `p` into a projective orthogonal array yields an optimal equidistant constant-weight
   ternary code with `A_3(p * ((p ^ (m + 1) - 1) / (p - 1)), p ^ m * ((p + 3) / 2),
   p ^ (m + 1) - 1) = p ^ (m + 1)`.
3. **Recursive weighing matrix family (`\ref{main}` & Remark)**: an inductive block construction
   `W_{m + 1} = [[0, R], [1, D]]` yields weighing matrices `W((p ^ (m + 1) - 1) / (p - 1), p ^ m)`
   whose rows and negations form optimal constant-weight ternary codes attaining
   `A_3((p ^ (m + 1) - 1) / (p - 1), p ^ (m - 1) * ((p + 3) / 2), p ^ m) =
   2 * ((p ^ (m + 1) - 1) / (p - 1))`, equidistant when `p = 3` and two-distance when `5 ≤ p`.
4. **Worked example (`\ref{eq:3}`)**: explicit verification of all seven steps constructing
   `A_3(12, 9, 8) = 9`, `W(13, 9)`, `A_3(13, 9, 9) = 26`, and `A_3(40, 27, 27) = 80`.

## Main declarations

* `kroneckerOneRow`, `kroneckerOneRow_zeroOneNegOne`, `kroneckerOneRow_row_dotProduct`,
  `kroneckerOneRow_row_hammingNorm`, `kroneckerOneRow_row_hammingDist`,
  `kroneckerOneRow_code_params`, `kroneckerOneRow_code_equidistant`.
* `rowSubstMatrix`, `rowSubstMatrix_zeroOneNegOne`, `rowSubstMatrix_row_hammingNorm`,
  `rowSubstMatrix_row_hammingDist`, `rowSubstMatrix_row_dotProduct`.
* `exists_familyOne_code`, `familyOne_theorem`.
* `mainStepMatrix`, `exists_familyTwo_weighingMatrix`, `familyTwo_theorem`,
  `familyTwo_equidistant_three`, `familyTwo_twoDistance_of_five_le`.
* `exampleW43`, `exampleD3`, `exampleOA94`, `exampleCalD`, `exampleCalR`, `exampleC13`,
  `exampleT26`, `maxHammingConstWeightCodeCard_12_9_8`, `maxHammingConstWeightCodeCard_13_9_9`,
  `maxHammingConstWeightCodeCard_40_27_27`.

## Source correspondence

* `main.tex` (`arXiv:2109.14995`):
  * Section 3, Kronecker all-ones lemma (`main.tex:207-210`): `kroneckerOneRow_code_params`.
  * Section 3, Example `\ref{eq:3}` (`main.tex:214-319`): `exampleW43` through
    `maxHammingConstWeightCodeCard_13_9_9`.
  * Section 3, Remark (`main.tex:320-322`): `maxHammingConstWeightCodeCard_40_27_27`.
  * Section 3, Theorem `\ref{T1}` (`main.tex:326-335`): `exists_familyOne_code`,
    `familyOne_theorem`.
  * Section 3, Theorem `\ref{main}` (`main.tex:339-359`): `exists_familyTwo_weighingMatrix`,
    `familyTwo_theorem`.
  * Section 3, Remark (`main.tex:361-362`): `familyTwo_equidistant_three`,
    `familyTwo_twoDistance_of_five_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_14995

open Finset Function Matrix

section KroneckerAllOnes

/-- Kronecker product `W ⊗ [1, ..., 1]` duplicating each column of `W` into `q` copies. -/
def kroneckerOneRow {m n : Type*} (W : Matrix m n ℤ) (q : ℕ) : Matrix m (n × Fin q) ℤ :=
  Matrix.of fun i p ↦ W i p.1

/-- Definitional unfolding of `kroneckerOneRow`. -/
theorem kroneckerOneRow_def {m n : Type*} (W : Matrix m n ℤ) (q : ℕ) :
    kroneckerOneRow W q = Matrix.of fun i p ↦ W i p.1 := by
  rw [kroneckerOneRow.eq_1]

@[simp]
theorem kroneckerOneRow_apply {m n : Type*} (W : Matrix m n ℤ) (q : ℕ) (i : m) (p : n × Fin q) :
    kroneckerOneRow W q i p = W i p.1 := by
  rw [kroneckerOneRow_def]; rfl

/-- `kroneckerOneRow` preserves `(0, ±1)` entries. -/
theorem kroneckerOneRow_zeroOneNegOne {m n : Type*} {W : Matrix m n ℤ} (q : ℕ)
    (hW : IsZeroOneNegOneMatrix W) : IsZeroOneNegOneMatrix (kroneckerOneRow W q) :=
  isZeroOneNegOneMatrix_iff.mpr fun i p ↦
    by simp only [kroneckerOneRow_apply]; exact (isZeroOneNegOneMatrix_iff.mp hW) i p.1

/-- Row inner products scale by `q` under `kroneckerOneRow W q`. -/
theorem kroneckerOneRow_row_dotProduct {m n : Type*} [Fintype n] (W : Matrix m n ℤ) (q : ℕ)
    (i₁ i₂ : m) :
    kroneckerOneRow W q i₁ ⬝ᵥ kroneckerOneRow W q i₂ = (q : ℤ) * (W i₁ ⬝ᵥ W i₂) := by
  simp only [dotProduct, Fintype.sum_prod_type, kroneckerOneRow_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]

/-- Row Hamming weight scales by `q` under `kroneckerOneRow W q`. -/
theorem kroneckerOneRow_row_hammingNorm {m n : Type*} [Fintype n] (W : Matrix m n ℤ) (q : ℕ)
    (i : m) : hammingNorm (kroneckerOneRow W q i) = q * hammingNorm (W i) := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type, kroneckerOneRow_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : W i j = 0
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]

/-- Pairwise row Hamming distance scales by `q` under `kroneckerOneRow W q`. -/
theorem kroneckerOneRow_row_hammingDist {m n : Type*} [Fintype n] (W : Matrix m n ℤ) (q : ℕ)
    (i₁ i₂ : m) :
    hammingDist (kroneckerOneRow W q i₁) (kroneckerOneRow W q i₂) =
      q * hammingDist (W i₁) (W i₂) := by
  simp only [hammingDist, Finset.card_filter, Fintype.sum_prod_type, kroneckerOneRow_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : W i₁ j = W i₂ j
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]

/-- Kronecker all-ones replication lemma: for a weighing matrix `W` of weight `p`
whose `|m|` rows form a ternary code of minimum distance `d`, and `1 ≤ q`, the rows of
`kroneckerOneRow W q` are mutually orthogonal, distinct, have constant weight `p * q`, and have
pairwise Hamming distance at least `q * d`. -/
theorem kroneckerOneRow_code_params {m : Type*} [Fintype m] [DecidableEq m]
    {W : Matrix m m ℤ} {p q d : ℕ} (hW : IsWeighingMatrix W p) (hq : 1 ≤ q)
    (hcard : (matrixRowCode W).card = Fintype.card m)
    (hd : ∀ x ∈ matrixRowCode W, ∀ y ∈ matrixRowCode W, x ≠ y → d ≤ hammingDist x y) :
    (∀ i₁ i₂ : m, i₁ ≠ i₂ → kroneckerOneRow W q i₁ ⬝ᵥ kroneckerOneRow W q i₂ = 0) ∧
    (matrixRowCode (kroneckerOneRow W q)).card = Fintype.card m ∧
    (∀ c ∈ matrixRowCode (kroneckerOneRow W q), hammingNorm c = p * q) ∧
    (∀ x ∈ matrixRowCode (kroneckerOneRow W q), ∀ y ∈ matrixRowCode (kroneckerOneRow W q),
      x ≠ y → q * d ≤ hammingDist x y) := by
  classical
  have hinjW : Function.Injective (fun i : m ↦ toFin3 ∘ W i) := by
    intro i₁ i₂ heq
    rw [matrixRowCode_def, ← Finset.card_univ (α := m)] at hcard
    exact Finset.card_image_iff.mp hcard (Finset.mem_univ i₁) (Finset.mem_univ i₂) heq
  have hinjK : Function.Injective (fun i : m ↦ toFin3 ∘ kroneckerOneRow W q i) := by
    intro i₁ i₂ heq
    apply hinjW
    funext j
    have h0 := congrFun heq (j, ⟨0, hq⟩)
    simpa [kroneckerOneRow_apply] using h0
  have hK01 : IsZeroOneNegOneMatrix (kroneckerOneRow W q) :=
    kroneckerOneRow_zeroOneNegOne q hW.zeroOneNegOne
  refine ⟨fun i₁ i₂ hne ↦ ?_, ?_, fun c hc ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [kroneckerOneRow_row_dotProduct, hW.row_dotProduct_ne hne, mul_zero]
  · rw [matrixRowCode_def, Finset.card_image_of_injective _ hinjK, Finset.card_univ]
  · rcases mem_matrixRowCode_iff.mp hc with ⟨i, rfl⟩
    rw [hammingNorm_toFin3_comp (hK01.row i), kroneckerOneRow_row_hammingNorm,
      hW.row_hammingNorm_eq i, mul_comm]
  · rcases mem_matrixRowCode_iff.mp hx with ⟨i₁, rfl⟩
    rcases mem_matrixRowCode_iff.mp hy with ⟨i₂, rfl⟩
    have hne : i₁ ≠ i₂ := fun h ↦ hxy (by rw [h])
    rw [hammingDist_toFin3_comp (hK01.row i₁) (hK01.row i₂), kroneckerOneRow_row_hammingDist,
      ← hammingDist_toFin3_comp (hW.zeroOneNegOne.row i₁) (hW.zeroOneNegOne.row i₂)]
    exact Nat.mul_le_mul_left q (hd _ (mem_matrixRowCode_iff.mpr ⟨i₁, rfl⟩)
      _ (mem_matrixRowCode_iff.mpr ⟨i₂, rfl⟩) (hinjW.ne hne))

/-- Equidistant variant of `kroneckerOneRow_code_params`: if distinct rows of `W` have exact
Hamming distance `d`, then distinct rows of `kroneckerOneRow W q` have exact distance `q * d`. -/
theorem kroneckerOneRow_code_equidistant {m : Type*} [Fintype m] [DecidableEq m]
    {W : Matrix m m ℤ} {p q d : ℕ} (hW : IsWeighingMatrix W p) (hq : 1 ≤ q)
    (hcard : (matrixRowCode W).card = Fintype.card m)
    (hd : ∀ x ∈ matrixRowCode W, ∀ y ∈ matrixRowCode W, x ≠ y → hammingDist x y = d) :
    (∀ i₁ i₂ : m, i₁ ≠ i₂ → kroneckerOneRow W q i₁ ⬝ᵥ kroneckerOneRow W q i₂ = 0) ∧
    (matrixRowCode (kroneckerOneRow W q)).card = Fintype.card m ∧
    (∀ c ∈ matrixRowCode (kroneckerOneRow W q), hammingNorm c = p * q) ∧
    (∀ x ∈ matrixRowCode (kroneckerOneRow W q), ∀ y ∈ matrixRowCode (kroneckerOneRow W q),
      x ≠ y → hammingDist x y = q * d) := by
  have hbase := kroneckerOneRow_code_params hW hq hcard (fun x hx y hy hxy ↦ (hd x hx y hy hxy).ge)
  have hinjW : Function.Injective (fun i : m ↦ toFin3 ∘ W i) := by
    intro i₁ i₂ heq
    rw [matrixRowCode_def, ← Finset.card_univ (α := m)] at hcard
    exact Finset.card_image_iff.mp hcard (Finset.mem_univ i₁) (Finset.mem_univ i₂) heq
  have hK01 := kroneckerOneRow_zeroOneNegOne q hW.zeroOneNegOne
  refine ⟨hbase.1, hbase.2.1, hbase.2.2.1, fun x hx y hy hxy ↦ ?_⟩
  rcases mem_matrixRowCode_iff.mp hx with ⟨i₁, rfl⟩
  rcases mem_matrixRowCode_iff.mp hy with ⟨i₂, rfl⟩
  have hne : i₁ ≠ i₂ := fun h ↦ hxy (by rw [h])
  rw [hammingDist_toFin3_comp (hK01.row i₁) (hK01.row i₂), kroneckerOneRow_row_hammingDist,
    ← hammingDist_toFin3_comp (hW.zeroOneNegOne.row i₁) (hW.zeroOneNegOne.row i₂),
    hd _ (mem_matrixRowCode_iff.mpr ⟨i₁, rfl⟩) _ (mem_matrixRowCode_iff.mpr ⟨i₂, rfl⟩)
      (hinjW.ne hne)]

end KroneckerAllOnes

section RowSubstitution

/-- Row-substitution matrix `O[D]` obtained by replacing each entry `O r j : Fin p` of an array
`O` with row `O r j` of `D`. -/
def rowSubstMatrix {N k c : Type*} {p : ℕ} (O : Matrix N k (Fin p)) (D : Matrix (Fin p) c ℤ) :
    Matrix N (k × c) ℤ :=
  Matrix.of fun r p' ↦ D (O r p'.1) p'.2

/-- Definitional unfolding of `rowSubstMatrix`. -/
theorem rowSubstMatrix_def {N k c : Type*} {p : ℕ} (O : Matrix N k (Fin p))
    (D : Matrix (Fin p) c ℤ) :
    rowSubstMatrix O D = Matrix.of fun r p' ↦ D (O r p'.1) p'.2 := by
  rw [rowSubstMatrix.eq_1]

@[simp]
theorem rowSubstMatrix_apply {N k c : Type*} {p : ℕ} (O : Matrix N k (Fin p))
    (D : Matrix (Fin p) c ℤ) (r : N) (p' : k × c) :
    rowSubstMatrix O D r p' = D (O r p'.1) p'.2 := by
  rw [rowSubstMatrix_def]; rfl

/-- `rowSubstMatrix` preserves `(0, ±1)` entries. -/
theorem rowSubstMatrix_zeroOneNegOne {N k c : Type*} {p : ℕ} (O : Matrix N k (Fin p))
    {D : Matrix (Fin p) c ℤ} (hD : IsZeroOneNegOneMatrix D) :
    IsZeroOneNegOneMatrix (rowSubstMatrix O D) :=
  isZeroOneNegOneMatrix_iff.mpr fun r p' ↦
    by simp only [rowSubstMatrix_apply]; exact (isZeroOneNegOneMatrix_iff.mp hD) _ _

/-- If every row of `D` has Hamming weight `wD`, then every row of `rowSubstMatrix O D` has
Hamming weight `|k| * wD`. -/
theorem rowSubstMatrix_row_hammingNorm {N k c : Type*} {p : ℕ} [Fintype k] [Fintype c]
    (O : Matrix N k (Fin p)) {D : Matrix (Fin p) c ℤ} {wD : ℕ}
    (hwD : ∀ a : Fin p, hammingNorm (D a) = wD) (r : N) :
    hammingNorm (rowSubstMatrix O D r) = Fintype.card k * wD := by
  simp only [hammingNorm, Finset.card_filter, Fintype.sum_prod_type, rowSubstMatrix_apply]
  have hterm : ∀ j : k, (∑ l : c, if D (O r j) l ≠ 0 then 1 else 0) = wD := fun j ↦ by
    simpa [hammingNorm, Finset.card_filter] using hwD (O r j)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- If distinct rows of `D` have Hamming distance `dD` and rows `r₁, r₂` of `O` agree in `s`
columns, then `hammingDist (rowSubstMatrix O D r₁) (rowSubstMatrix O D r₂) = (|k| - s) * dD`. -/
theorem rowSubstMatrix_row_hammingDist {N k c : Type*} {p : ℕ} [Fintype k] [Fintype c]
    (O : Matrix N k (Fin p)) {D : Matrix (Fin p) c ℤ} {dD s : ℕ}
    (hdD : ∀ a₁ a₂ : Fin p, a₁ ≠ a₂ → hammingDist (D a₁) (D a₂) = dD)
    {r₁ r₂ : N} (hagree : (Finset.univ.filter fun j : k ↦ O r₁ j = O r₂ j).card = s) :
    hammingDist (rowSubstMatrix O D r₁) (rowSubstMatrix O D r₂) = (Fintype.card k - s) * dD := by
  classical
  simp only [hammingDist, Finset.card_filter, Fintype.sum_prod_type, rowSubstMatrix_apply]
  have hterm : ∀ j : k, (∑ l : c, if D (O r₁ j) l ≠ D (O r₂ j) l then 1 else 0) =
      if O r₁ j ≠ O r₂ j then dD else 0 := fun j ↦ by
    by_cases hj : O r₁ j = O r₂ j
    · simp [hj]
    · simpa [hj, hammingDist, Finset.card_filter] using hdD (O r₁ j) (O r₂ j) hj
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset k))
    (fun j ↦ O r₁ j = O r₂ j)
  rw [Finset.card_univ, hagree] at hpart
  have hdis : (Finset.univ.filter fun j : k ↦ O r₁ j ≠ O r₂ j).card = Fintype.card k - s := by
    change (Finset.univ.filter fun j : k ↦ ¬O r₁ j = O r₂ j).card = Fintype.card k - s
    omega
  rw [hdis]

/-- Inner product of two rows of `rowSubstMatrix O D`. -/
theorem rowSubstMatrix_row_dotProduct {N k c : Type*} {p : ℕ} [Fintype k] [Fintype c]
    (O : Matrix N k (Fin p)) (D : Matrix (Fin p) c ℤ) (r₁ r₂ : N) :
    rowSubstMatrix O D r₁ ⬝ᵥ rowSubstMatrix O D r₂ = ∑ j : k, D (O r₁ j) ⬝ᵥ D (O r₂ j) := by
  simp only [dotProduct, Fintype.sum_prod_type, rowSubstMatrix_apply]

/-- Orthogonality between rows of `kroneckerOneRow W p` and `rowSubstMatrix O Q` whenever rows of
`Q` sum to zero. -/
theorem kroneckerOneRow_dotProduct_rowSubstMatrix {m N k : Type*} {p : ℕ} [Fintype k]
    (W : Matrix m k ℤ) (O : Matrix N k (Fin p)) {Q : Matrix (Fin p) (Fin p) ℤ}
    (hsum : ∀ a : Fin p, ∑ l : Fin p, Q a l = 0) (i : m) (r : N) :
    kroneckerOneRow W p i ⬝ᵥ rowSubstMatrix O Q r = 0 := by
  simp only [dotProduct, Fintype.sum_prod_type, kroneckerOneRow_apply, rowSubstMatrix_apply,
    ← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]

/-- Common support cardinality between a row of `kroneckerOneRow W p` and a row of
`rowSubstMatrix O Q` when every row of `Q` has constant Hamming weight `wQ`. -/
theorem kroneckerOneRow_commonSupport_rowSubstMatrix {m N k : Type*} {p : ℕ} [Fintype k]
    (W : Matrix m k ℤ) (O : Matrix N k (Fin p)) {Q : Matrix (Fin p) (Fin p) ℤ} {wQ : ℕ}
    (hwQ : ∀ a : Fin p, hammingNorm (Q a) = wQ) (i : m) (r : N) :
    commonSupport (kroneckerOneRow W p i) (rowSubstMatrix O Q r) = hammingNorm (W i) * wQ := by
  simp only [commonSupport_def, Finset.card_filter, Fintype.sum_prod_type, kroneckerOneRow_apply,
    rowSubstMatrix_apply]
  have hterm : ∀ j : k, (∑ l : Fin p, if W i j ≠ 0 ∧ Q (O r j) l ≠ 0 then 1 else 0) =
      if W i j ≠ 0 then wQ else 0 := fun j ↦ by
    by_cases hij : W i j = 0
    · simp [hij]
    · simp only [hij, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
      simpa [hammingNorm, Finset.card_filter] using hwQ (O r j)
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hammingNorm]

end RowSubstitution

section ArithmeticAndJacobsthal

private lemma pred_mul_geom_sum_eq (p n : ℕ) (hp : 1 ≤ p) :
    (p - 1) * ∑ k ∈ Finset.range n, p ^ k = p ^ n - 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.mul_sub_right_distrib, one_mul, pow_succ]
    have hk : 1 ≤ p ^ k := Nat.one_le_pow k p hp
    have hle : p ^ k ≤ p * p ^ k := Nat.le_mul_of_pos_left _ hp
    rw [mul_comm (p ^ k) p]
    omega

private lemma pred_mul_div_pow_sub_one {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    (p - 1) * ((p ^ n - 1) / (p - 1)) = p ^ n - 1 := by
  have h := pred_mul_geom_sum_eq p n (by omega)
  rw [← h, Nat.mul_div_cancel_left _ (by omega)]

private lemma geom_card_pos {p m : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) :
    0 < (p ^ m - 1) / (p - 1) := by
  have hp_pow : p ≤ p ^ m := Nat.le_self_pow (by omega) p
  exact Nat.div_pos (by omega) (by omega)

private lemma geom_card_succ {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    (p ^ (m + 1) - 1) / (p - 1) + p ^ (m + 1) = (p ^ (m + 2) - 1) / (p - 1) := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1)
  rw [mul_add, pred_mul_div_pow_sub_one hp (m + 1), pred_mul_div_pow_sub_one hp (m + 2)]
  zify [Nat.one_le_pow (m + 1) p (by omega), Nat.one_le_pow (m + 2) p (by omega),
    (by omega : 1 ≤ p)]
  rw [pow_succ']
  ring

private lemma geom_card_mul_add_one {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    1 + ((p ^ (m + 1) - 1) / (p - 1)) * p = (p ^ (m + 2) - 1) / (p - 1) := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1)
  rw [mul_add, mul_one, show (p - 1) * (((p ^ (m + 1) - 1) / (p - 1)) * p) =
      p * ((p - 1) * ((p ^ (m + 1) - 1) / (p - 1))) by ring,
    pred_mul_div_pow_sub_one hp (m + 1), pred_mul_div_pow_sub_one hp (m + 2)]
  zify [Nat.one_le_pow (m + 1) p (by omega), Nat.one_le_pow (m + 2) p (by omega),
    (by omega : 1 ≤ p)]
  rw [pow_succ']
  ring

private lemma geom_card_sub {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    (p ^ (m + 1) - 1) / (p - 1) - (p ^ m - 1) / (p - 1) = p ^ m := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1)
  have hle : (p ^ m - 1) / (p - 1) ≤ (p ^ (m + 1) - 1) / (p - 1) :=
    Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (Nat.le_succ m)) 1)
  have hp_le : p ^ m ≤ p ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
  rw [Nat.mul_sub_left_distrib, pred_mul_div_pow_sub_one hp (m + 1),
    pred_mul_div_pow_sub_one hp m]
  zify [Nat.one_le_pow m p (by omega), Nat.one_le_pow (m + 1) p (by omega),
    (by omega : 1 ≤ p), Nat.sub_le_sub_right hp_le 1]
  rw [pow_succ']
  ring

private lemma odd_primePow_ge_three {p : ℕ} (hp : IsPrimePow p) (hodd : Odd p) : 3 ≤ p := by
  have h2 : 2 ≤ p := hp.two_le
  obtain ⟨k, rfl⟩ := hodd
  omega

private lemma jacobsthal_row_params {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p)
    {Q : Matrix (Fin p) (Fin p) ℤ} (hQ01 : IsZeroOneNegOneMatrix Q)
    (hdiag : ∀ i, Q i i = 0) (hoff : ∀ i j, i ≠ j → Q i j = 1 ∨ Q i j = -1)
    (hGram : Q * Qᵀ = (p : ℤ) • (1 : Matrix (Fin p) (Fin p) ℤ) - Matrix.of fun _ _ ↦ 1) :
    (∀ i, hammingNorm (Q i) = p - 1) ∧
    (∀ i, Q i ⬝ᵥ Q i = (p : ℤ) - 1) ∧
    (∀ i j, i ≠ j → Q i ⬝ᵥ Q j = -1) ∧
    (∀ i j, i ≠ j → hammingDist (Q i) (Q j) = (p + 3) / 2) := by
  have hnz_iff : ∀ i k : Fin p, Q i k ≠ 0 ↔ k ≠ i := fun i k ↦ by
    constructor
    · intro hne heq; subst heq; exact hne (hdiag _)
    · intro hne; rcases hoff i k hne.symm with h | h <;> simp [h]
  have hwt : ∀ i, hammingNorm (Q i) = p - 1 := fun i ↦ by
    rw [hammingNorm]
    have heq : (Finset.univ.filter fun k : Fin p ↦ Q i k ≠ 0) = Finset.univ.erase i := by
      ext k; simp [hnz_iff i k]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hdot_self : ∀ i, Q i ⬝ᵥ Q i = (p : ℤ) - 1 := fun i ↦ by
    have h := congrFun (congrFun hGram i) i
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul] at h
    simpa [Matrix.transpose_apply, dotProduct] using h
  have hdot_ne : ∀ i j, i ≠ j → Q i ⬝ᵥ Q j = -1 := fun i j hij ↦ by
    have h := congrFun (congrFun hGram i) j
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul] at h
    simpa [Matrix.transpose_apply, dotProduct, hij] using h
  refine ⟨hwt, hdot_self, hdot_ne, fun i j hij ↦ ?_⟩
  have hcomm : commonSupport (Q i) (Q j) = p - 2 := by
    rw [commonSupport_def]
    have heq : (Finset.univ.filter fun k : Fin p ↦ Q i k ≠ 0 ∧ Q j k ≠ 0) =
        (Finset.univ.erase i).erase j := by
      ext k; simp [hnz_iff i k, hnz_iff j k, and_comm]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hid := two_mul_hammingDist_eq (hQ01.row i) (hQ01.row j)
  rw [hwt i, hwt j, hcomm, hdot_ne i j hij] at hid
  obtain ⟨k, rfl⟩ := hodd
  zify [show 1 ≤ 2 * k + 1 by omega, show 2 ≤ 2 * k + 1 by omega] at hid
  omega

private lemma geom_card_one {p : ℕ} (hp : 2 ≤ p) :
    (p ^ (1 + 1) - 1) / (p - 1) = p + 1 := by
  apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < p - 1)
  rw [pred_mul_div_pow_sub_one hp 2]
  zify [show 1 ≤ p by omega, Nat.one_le_pow 2 p (by omega)]
  ring

private lemma hammingNorm_reindex_col {m n n' : Type*} [Fintype n] [Fintype n']
    (e : n ≃ n') (M : Matrix m n ℤ) (i : m) :
    hammingNorm (Matrix.reindex (Equiv.refl m) e M i) = hammingNorm (M i) := by
  rw [hammingNorm, hammingNorm, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp e.symm fun q ↦ if M i q ≠ 0 then 1 else 0

private lemma hammingDist_reindex {m m' n n' : Type*} [Fintype n] [Fintype n']
    (eR : m ≃ m') (eC : n ≃ n') (M : Matrix m n ℤ) (i₁ i₂ : m') :
    hammingDist (Matrix.reindex eR eC M i₁) (Matrix.reindex eR eC M i₂) =
      hammingDist (M (eR.symm i₁)) (M (eR.symm i₂)) := by
  rw [hammingDist, hammingDist, Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp eC.symm fun q ↦ if M (eR.symm i₁) q ≠ M (eR.symm i₂) q then 1 else 0

private lemma matrixRowCode_params_of_equidistant {r c w d : ℕ} {M : Matrix (Fin r) (Fin c) ℤ}
    (h01 : IsZeroOneNegOneMatrix M) (hwt : ∀ i, hammingNorm (M i) = w)
    (hdist : ∀ i₁ i₂, i₁ ≠ i₂ → hammingDist (M i₁) (M i₂) = d) (hd : 0 < d) :
    (matrixRowCode M).card = r ∧
    (∀ u ∈ matrixRowCode M, hammingNorm u = w) ∧
    (∀ x ∈ matrixRowCode M, ∀ y ∈ matrixRowCode M, x ≠ y → hammingDist x y = d) := by
  classical
  have hinj : Function.Injective (fun i : Fin r ↦ toFin3 ∘ M i) := by
    intro i₁ i₂ heq
    by_contra hi
    have h0 : hammingDist (toFin3 ∘ M i₁) (toFin3 ∘ M i₂) = 0 := by
      rw [show toFin3 ∘ M i₁ = toFin3 ∘ M i₂ from heq, hammingDist_self]
    rw [hammingDist_toFin3_comp (h01.row i₁) (h01.row i₂), hdist i₁ i₂ hi] at h0
    omega
  refine ⟨?_, fun u hu ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · rw [matrixRowCode_def, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_fin]
  · rcases mem_matrixRowCode_iff.mp hu with ⟨i, rfl⟩
    rw [hammingNorm_toFin3_comp (h01.row i), hwt i]
  · rcases mem_matrixRowCode_iff.mp hx with ⟨i₁, rfl⟩
    rcases mem_matrixRowCode_iff.mp hy with ⟨i₂, rfl⟩
    rw [hammingDist_toFin3_comp (h01.row i₁) (h01.row i₂),
      hdist i₁ i₂ (fun h ↦ hxy (by rw [h]))]

end ArithmeticAndJacobsthal

section FamilyOne

/-- Explicit row-substitution ternary code: for any odd prime power `p` and `1 ≤ m`,
substituting rows of a Jacobsthal matrix of order `p` into a projective orthogonal array gives a
`(0, ±1)` matrix of size `p ^ (m + 1) × (p * ((p ^ (m + 1) - 1) / (p - 1)))` whose rows form an
equidistant constant-weight `p ^ (m + 1) - 1` ternary code of size `p ^ (m + 1)` and constant
distance `p ^ m * ((p + 3) / 2)`. -/
theorem exists_familyOne_code {p m : ℕ} (hp : IsPrimePow p) (hodd : Odd p) (hm : 1 ≤ m) :
    ∃ T : Matrix (Fin (p ^ (m + 1))) (Fin (p * ((p ^ (m + 1) - 1) / (p - 1)))) ℤ,
      IsZeroOneNegOneMatrix T ∧
      (matrixRowCode T).card = p ^ (m + 1) ∧
      (∀ c ∈ matrixRowCode T, hammingNorm c = p ^ (m + 1) - 1) ∧
      (∀ x ∈ matrixRowCode T, ∀ y ∈ matrixRowCode T, x ≠ y →
        hammingDist x y = p ^ m * ((p + 3) / 2)) := by
  have hp3 : 3 ≤ p := odd_primePow_ge_three hp hodd
  obtain ⟨Q, hQ01, hdiag, hoff, -, -, hGram⟩ := exists_jacobsthal_matrix hp hodd
  obtain ⟨hQwt, -, -, hQdist⟩ := jacobsthal_row_params hp3 hodd hQ01 hdiag hoff hGram
  obtain ⟨O, -, hOagree⟩ := exists_projective_orthogonal_array hp hm
  let k := (p ^ (m + 1) - 1) / (p - 1)
  let eC : Fin k × Fin p ≃ Fin (p * k) := finProdFinEquiv.trans (finCongr (mul_comm k p))
  let T : Matrix (Fin (p ^ (m + 1))) (Fin (p * k)) ℤ :=
    Matrix.reindex (Equiv.refl _) eC (rowSubstMatrix O Q)
  have hT01 : IsZeroOneNegOneMatrix T := isZeroOneNegOneMatrix_iff.mpr fun r j ↦
    (isZeroOneNegOneMatrix_iff.mp (rowSubstMatrix_zeroOneNegOne O hQ01)) r (eC.symm j)
  have hTwt : ∀ r, hammingNorm (T r) = p ^ (m + 1) - 1 := fun r ↦ by
    have hr := rowSubstMatrix_row_hammingNorm O hQwt r
    rw [Fintype.card_fin] at hr
    rw [hammingNorm_reindex_col, hr, mul_comm]
    exact pred_mul_div_pow_sub_one (by omega) (m + 1)
  have hTdist : ∀ r₁ r₂ : Fin (p ^ (m + 1)), r₁ ≠ r₂ →
      hammingDist (T r₁) (T r₂) = p ^ m * ((p + 3) / 2) := fun r₁ r₂ hr ↦ by
    have hd := rowSubstMatrix_row_hammingDist O hQdist (hOagree r₁ r₂ hr)
    rw [Fintype.card_fin, geom_card_sub (by omega) m] at hd
    rw [hammingDist_reindex, Equiv.refl_symm, Equiv.coe_refl, id, id, hd]
  exact ⟨T, hT01, matrixRowCode_params_of_equidistant hT01 hTwt hTdist
    (Nat.mul_pos (pow_pos (by omega) m) (by omega))⟩

/-- For any odd prime power `p` and `1 ≤ m`,
`A_3(p * ((p ^ (m + 1) - 1) / (p - 1)), p ^ m * ((p + 3) / 2), p ^ (m + 1) - 1) = p ^ (m + 1)`. -/
theorem familyOne_theorem {p m : ℕ} (hp : IsPrimePow p) (hodd : Odd p) (hm : 1 ≤ m) :
    TauCeti.maxHammingConstWeightCodeCard 3 (p * ((p ^ (m + 1) - 1) / (p - 1)))
      (p ^ m * ((p + 3) / 2)) (p ^ (m + 1) - 1) = p ^ (m + 1) := by
  have hp3 : 3 ≤ p := odd_primePow_ge_three hp hodd
  obtain ⟨T, -, hcard, hwt, hdist⟩ := exists_familyOne_code hp hodd hm
  have hle_lower : p ^ (m + 1) ≤
      TauCeti.maxHammingConstWeightCodeCard 3 (p * ((p ^ (m + 1) - 1) / (p - 1)))
        (p ^ m * ((p + 3) / 2)) (p ^ (m + 1) - 1) := by
    calc p ^ (m + 1) = (matrixRowCode T).card := hcard.symm
      _ ≤ TauCeti.maxHammingConstWeightCodeCard 3 (p * ((p ^ (m + 1) - 1) / (p - 1)))
            (p ^ m * ((p + 3) / 2)) (p ^ (m + 1) - 1) :=
        TauCeti.card_le_maxHammingConstWeightCodeCard hwt
          (fun x hx y hy hxy ↦ (hdist x hx y hy hxy).ge)
          (Fintype.card_fin _) (Fintype.card_fin 3)
  let s : ℕ := (p ^ (m + 1) - 1) / (p - 1)
  have hs_pos : 0 < s := geom_card_pos (by omega) (by omega)
  have hmul_s : (p - 1) * s = p ^ (m + 1) - 1 := pred_mul_div_pow_sub_one (by omega) (m + 1)
  obtain ⟨k, hk⟩ := hodd
  have hdiv2 : 2 * ((p + 3) / 2) = p + 3 := by omega
  have hden_eq : 3 * ((p ^ (m + 1) - 1 : ℕ) : ℤ) ^ 2 -
      4 * ((p * s : ℕ) : ℤ) * ((p ^ (m + 1) - 1 : ℕ) : ℤ) +
      2 * ((p * s : ℕ) : ℤ) * ((p ^ m * ((p + 3) / 2) : ℕ) : ℤ) =
      (s : ℤ) * ((p : ℤ) + 3) := by
    have hp1 : 1 ≤ p ^ (m + 1) := Nat.one_le_pow (m + 1) p (by omega)
    have hps_z : ((p : ℤ) - 1) * (s : ℤ) = (p : ℤ) ^ (m + 1) - 1 := by
      zify [show 1 ≤ p by omega, hp1] at hmul_s
      exact hmul_s
    have h2d : 2 * (((p + 3) / 2 : ℕ) : ℤ) = (p : ℤ) + 3 := by exact_mod_cast hdiv2
    rw [Int.ofNat_sub hp1]
    push_cast
    rw [← hps_z]
    have hp_pow : (p : ℤ) * (p : ℤ) ^ m = (p : ℤ) ^ (m + 1) := by rw [pow_succ']
    calc 3 * (((p : ℤ) - 1) * s) ^ 2 - 4 * (p * s) * (((p : ℤ) - 1) * s) +
          2 * (p * s) * (p ^ m * (((p + 3) / 2 : ℕ) : ℤ))
        = s * (((p : ℤ) - 1) * s * (3 * (p - 1) - 4 * p) +
            p * p ^ m * (2 * (((p + 3) / 2 : ℕ) : ℤ))) := by ring
      _ = s * ((p ^ (m + 1) - 1) * (-(p + 3)) + p ^ (m + 1) * (p + 3)) := by
          rw [hps_z, hp_pow, h2d]; ring
      _ = s * (p + 3) := by ring
  have hden_pos : 0 < 3 * ((p ^ (m + 1) - 1 : ℕ) : ℤ) ^ 2 -
      4 * ((p * s : ℕ) : ℤ) * ((p ^ (m + 1) - 1 : ℕ) : ℤ) +
      2 * ((p * s : ℕ) : ℤ) * ((p ^ m * ((p + 3) / 2) : ℕ) : ℤ) := by
    rw [hden_eq]; positivity
  have hmul_j := restricted_johnson_bound_ternary_mul hden_pos
  have hrhs_eq : 2 * ((p * s : ℕ) : ℤ) * ((p ^ m * ((p + 3) / 2) : ℕ) : ℤ) =
      ((s : ℤ) * ((p : ℤ) + 3)) * ((p ^ (m + 1) : ℕ) : ℤ) := by
    have h2d : 2 * (((p + 3) / 2 : ℕ) : ℤ) = (p : ℤ) + 3 := by exact_mod_cast hdiv2
    have hp_pow : (p : ℤ) * (p : ℤ) ^ m = (p : ℤ) ^ (m + 1) := by rw [pow_succ']
    push_cast
    calc 2 * (p * (s : ℤ)) * (p ^ m * (((p + 3) / 2 : ℕ) : ℤ))
        = s * (p * p ^ m * (2 * (((p + 3) / 2 : ℕ) : ℤ))) := by ring
      _ = (s * (p + 3)) * p ^ (m + 1) := by rw [hp_pow, h2d]; ring
  rw [hden_eq, hrhs_eq] at hmul_j
  have hle_upper : TauCeti.maxHammingConstWeightCodeCard 3 (p * s)
      (p ^ m * ((p + 3) / 2)) (p ^ (m + 1) - 1) ≤ p ^ (m + 1) := by
    exact_mod_cast le_of_mul_le_mul_left hmul_j (by positivity : (0 : ℤ) < (s : ℤ) * (p + 3))
  exact le_antisymm hle_upper hle_lower

end FamilyOne

section FamilyTwo

/-- Block step matrix `[[0, R], [1, D]]` combining residual part `R` bordered by `0` and derived
part `D` bordered by `1`. -/
def mainStepMatrix {a b c : Type*} (R : Matrix a c ℤ) (D : Matrix b c ℤ) :
    Matrix (a ⊕ b) (Unit ⊕ c) ℤ :=
  Matrix.fromBlocks (0 : Matrix a Unit ℤ) R (Matrix.of fun _ _ ↦ 1) D

/-- Definitional unfolding of `mainStepMatrix`. -/
theorem mainStepMatrix_def {a b c : Type*} (R : Matrix a c ℤ) (D : Matrix b c ℤ) :
    mainStepMatrix R D = Matrix.fromBlocks (0 : Matrix a Unit ℤ) R (Matrix.of fun _ _ ↦ 1) D := by
  rw [mainStepMatrix.eq_1]

@[simp]
theorem mainStepMatrix_inl_inl {a b c : Type*} (R : Matrix a c ℤ) (D : Matrix b c ℤ) (i : a)
    (u : Unit) : mainStepMatrix R D (Sum.inl i) (Sum.inl u) = 0 := by
  rw [mainStepMatrix_def]; rfl

@[simp]
theorem mainStepMatrix_inl_inr {a b c : Type*} (R : Matrix a c ℤ) (D : Matrix b c ℤ) (i : a)
    (j : c) : mainStepMatrix R D (Sum.inl i) (Sum.inr j) = R i j := by
  rw [mainStepMatrix_def]; rfl

@[simp]
theorem mainStepMatrix_inr_inl {a b c : Type*} (R : Matrix a c ℤ) (D : Matrix b c ℤ) (r : b)
    (u : Unit) : mainStepMatrix R D (Sum.inr r) (Sum.inl u) = 1 := by
  rw [mainStepMatrix_def]; rfl

@[simp]
theorem mainStepMatrix_inr_inr {a b c : Type*} (R : Matrix a c ℤ) (D : Matrix b c ℤ) (r : b)
    (j : c) : mainStepMatrix R D (Sum.inr r) (Sum.inr j) = D r j := by
  rw [mainStepMatrix_def]; rfl

private def mainStepSquare {n N p n' : ℕ} (hn_add : n + N = n') (hm_add : 1 + n * p = n')
    (W : Matrix (Fin n) (Fin n) ℤ) (O : Matrix (Fin N) (Fin n) (Fin p))
    (Q : Matrix (Fin p) (Fin p) ℤ) : Matrix (Fin n') (Fin n') ℤ :=
  let eU : Unit ≃ Fin 1 := ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun i ↦ Fin.ext (by omega)⟩
  let eR : Fin n ⊕ Fin N ≃ Fin n' := finSumFinEquiv.trans (finCongr hn_add)
  let eC : Unit ⊕ Fin n × Fin p ≃ Fin n' :=
    (Equiv.sumCongr eU finProdFinEquiv).trans (finSumFinEquiv.trans (finCongr hm_add))
  Matrix.reindex eR eC (mainStepMatrix (kroneckerOneRow W p) (rowSubstMatrix O Q))

private lemma mainStep_weighing_and_dist {p n w d N s n' : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p)
    (hw : 1 ≤ w) (hnp : n * (p - 1) = p * w - 1) (hsp : s * (p - 1) = w - 1)
    (hns : n - s = w) (hpd : p * d = w * ((p + 3) / 2))
    (hn_add : n + N = n') (hm_add : 1 + n * p = n')
    {W : Matrix (Fin n) (Fin n) ℤ} (hW : IsWeighingMatrix W w)
    (hWdist : ∀ i₁ i₂, i₁ ≠ i₂ → hammingDist (W i₁) (W i₂) = d)
    {O : Matrix (Fin N) (Fin n) (Fin p)}
    (hOagree : ∀ r₁ r₂, r₁ ≠ r₂ → (Finset.univ.filter fun j ↦ O r₁ j = O r₂ j).card = s)
    {Q : Matrix (Fin p) (Fin p) ℤ} (hQ01 : IsZeroOneNegOneMatrix Q)
    (hQdiag : ∀ a, Q a a = 0) (hQoff : ∀ a b, a ≠ b → Q a b = 1 ∨ Q a b = -1)
    (hQsum : ∀ a, ∑ b, Q a b = 0)
    (hQgram : Q * Qᵀ = (p : ℤ) • (1 : Matrix (Fin p) (Fin p) ℤ) - Matrix.of fun _ _ ↦ 1) :
    IsWeighingMatrix (mainStepSquare hn_add hm_add W O Q) (p * w) ∧
      ∀ i₁ i₂ : Fin n', i₁ ≠ i₂ →
        hammingDist (mainStepSquare hn_add hm_add W O Q i₁)
          (mainStepSquare hn_add hm_add W O Q i₂) = w * ((p + 3) / 2) := by
  obtain ⟨hQwt, hQdot_self, hQdot_ne, hQdist⟩ :=
    jacobsthal_row_params hp3 hodd hQ01 hQdiag hQoff hQgram
  let R := kroneckerOneRow W p
  let D := rowSubstMatrix O Q
  let B := mainStepMatrix R D
  have hB01 : IsZeroOneNegOneMatrix B := by
    rw [isZeroOneNegOneMatrix_iff]
    rintro (i | r) (⟨⟩ | c)
    · simp [B]
    · simpa [B, R] using
        (isZeroOneNegOneMatrix_iff.mp (kroneckerOneRow_zeroOneNegOne p hW.zeroOneNegOne)) i c
    · simp [B]
    · simpa [B, D] using (isZeroOneNegOneMatrix_iff.mp (rowSubstMatrix_zeroOneNegOne O hQ01)) r c
  have hDdot_self : ∀ r, D r ⬝ᵥ D r = ((p * w : ℕ) : ℤ) - 1 := fun r ↦ by
    rw [rowSubstMatrix_row_dotProduct]
    have hterm : ∀ j : Fin n, Q (O r j) ⬝ᵥ Q (O r j) = (p : ℤ) - 1 := fun j ↦ hQdot_self (O r j)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    zify [show 1 ≤ p by omega, show 1 ≤ p * w by exact Nat.mul_pos (by omega) hw] at hnp ⊢
    exact hnp
  have hDdot_ne : ∀ r₁ r₂, r₁ ≠ r₂ → D r₁ ⬝ᵥ D r₂ = -1 := fun r₁ r₂ hr ↦ by
    rw [rowSubstMatrix_row_dotProduct,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun j ↦ O r₁ j = O r₂ j)]
    have hA_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ O r₁ j = O r₂ j),
        Q (O r₁ j) ⬝ᵥ Q (O r₂ j) = (s : ℤ) * ((p : ℤ) - 1) := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ O r₁ j = O r₂ j),
          Q (O r₁ j) ⬝ᵥ Q (O r₂ j) = (p : ℤ) - 1 := fun j hj ↦ by
        rw [(Finset.mem_filter.mp hj).2]; exact hQdot_self _
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hOagree r₁ r₂ hr, nsmul_eq_mul]
    have hB_card : (Finset.univ.filter fun j : Fin n ↦ ¬O r₁ j = O r₂ j).card = w := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (fun j ↦ O r₁ j = O r₂ j)
      rw [hOagree r₁ r₂ hr, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    have hB_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬O r₁ j = O r₂ j),
        Q (O r₁ j) ⬝ᵥ Q (O r₂ j) = -(w : ℤ) := by
      have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬O r₁ j = O r₂ j),
          Q (O r₁ j) ⬝ᵥ Q (O r₂ j) = -1 := fun j hj ↦
        hQdot_ne _ _ (Finset.mem_filter.mp hj).2
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hB_card, nsmul_eq_mul]
      ring
    have hs_mul : (s : ℤ) * ((p : ℤ) - 1) = (w : ℤ) - 1 := by
      zify [show 1 ≤ p by omega, hw] at hsp
      exact hsp
    rw [hA_sum, hB_sum, hs_mul]
    ring
  have hB_dot : ∀ a₁ a₂, B a₁ ⬝ᵥ B a₂ = if a₁ = a₂ then ((p * w : ℕ) : ℤ) else 0 := by
    intro a₁ a₂
    rw [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
    cases a₁ with
    | inl i₁ => cases a₂ with
      | inl i₂ =>
        simp only [B, mainStepMatrix_inl_inl, mul_zero, zero_add, mainStepMatrix_inl_inr,
          Sum.inl.injEq]
        change R i₁ ⬝ᵥ R i₂ = if i₁ = i₂ then ((p * w : ℕ) : ℤ) else 0
        rw [kroneckerOneRow_row_dotProduct]
        by_cases hi : i₁ = i₂
        · subst hi; simp [hW.row_dotProduct_self i₁]
        · simp [hi, hW.row_dotProduct_ne hi]
      | inr r₂ =>
        simp only [B, mainStepMatrix_inl_inl, mainStepMatrix_inr_inl, zero_mul, zero_add,
          mainStepMatrix_inl_inr, mainStepMatrix_inr_inr, reduceCtorEq, ↓reduceIte]
        exact kroneckerOneRow_dotProduct_rowSubstMatrix W O hQsum i₁ r₂
    | inr r₁ => cases a₂ with
      | inl i₂ =>
        simp only [B, mainStepMatrix_inr_inl, mainStepMatrix_inl_inl, mul_zero, zero_add,
          mainStepMatrix_inr_inr, mainStepMatrix_inl_inr, reduceCtorEq, ↓reduceIte]
        change D r₁ ⬝ᵥ R i₂ = 0
        rw [dotProduct_comm]
        exact kroneckerOneRow_dotProduct_rowSubstMatrix W O hQsum i₂ r₁
      | inr r₂ =>
        simp only [B, mainStepMatrix_inr_inl, mul_one, mainStepMatrix_inr_inr, Sum.inr.injEq]
        change 1 + D r₁ ⬝ᵥ D r₂ = if r₁ = r₂ then ((p * w : ℕ) : ℤ) else 0
        by_cases hr : r₁ = r₂
        · subst hr; simp [hDdot_self r₁]
        · simp [hr, hDdot_ne r₁ r₂ hr]
  have hB_wt : ∀ a, hammingNorm (B a) = p * w := fun a ↦ by
    cases a with
    | inl i =>
      rw [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [B, mainStepMatrix_inl_inl, mainStepMatrix_inl_inr,
        show ((0 : ℤ) ≠ 0) ↔ False by decide, ↓reduceIte, zero_add, ← Finset.card_filter]
      exact (kroneckerOneRow_row_hammingNorm W p i).trans (by rw [hW.row_hammingNorm_eq i])
    | inr r =>
      rw [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [B, mainStepMatrix_inr_inl, mainStepMatrix_inr_inr,
        show ((1 : ℤ) ≠ 0) ↔ True by decide, ↓reduceIte, ← Finset.card_filter]
      change 1 + hammingNorm (D r) = p * w
      rw [rowSubstMatrix_row_hammingNorm O hQwt r, Fintype.card_fin]
      have hpw : 1 ≤ p * w := Nat.mul_pos (by omega) hw
      omega
  have hcross : ∀ i r, hammingDist (B (Sum.inl i)) (B (Sum.inr r)) = w * ((p + 3) / 2) := by
    intro i r
    have hcomm : commonSupport (B (Sum.inl i)) (B (Sum.inr r)) = w * (p - 1) := by
      rw [commonSupport_def, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [B, mainStepMatrix_inl_inl, mainStepMatrix_inr_inl, mainStepMatrix_inl_inr,
        mainStepMatrix_inr_inr, show ((0 : ℤ) ≠ 0 ∧ (1 : ℤ) ≠ 0) ↔ False by decide, ↓reduceIte,
        zero_add, ← Finset.card_filter, ← commonSupport_def]
      exact (kroneckerOneRow_commonSupport_rowSubstMatrix W O hQwt i r).trans
        (by rw [hW.row_hammingNorm_eq i])
    have horth : B (Sum.inl i) ⬝ᵥ B (Sum.inr r) = 0 := by rw [hB_dot]; simp
    have hid := two_mul_hammingDist_of_dotProduct_zero (hB01.row _) (hB01.row _) horth
    rw [hB_wt, hB_wt, hcomm] at hid
    obtain ⟨k, hk⟩ := hodd
    have hmul_div : 2 * ((p + 3) / 2) = p + 3 := by omega
    have hle_sub : 3 * (w * (p - 1)) ≤ 2 * (p * w) + 2 * (p * w) := by
      zify [show 1 ≤ p by omega]; nlinarith
    have h2d : 2 * hammingDist (B (Sum.inl i)) (B (Sum.inr r)) = w * (p + 3) := by
      zify [hle_sub, show 1 ≤ p by omega] at hid ⊢
      linarith
    have h2d' : 2 * (w * ((p + 3) / 2)) = w * (p + 3) := by rw [mul_left_comm, hmul_div]
    omega
  have hB_dist : ∀ a₁ a₂, a₁ ≠ a₂ → hammingDist (B a₁) (B a₂) = w * ((p + 3) / 2) := by
    intro a₁ a₂ ha
    cases a₁ with
    | inl i₁ => cases a₂ with
      | inl i₂ =>
        have hi : i₁ ≠ i₂ := fun h ↦ ha (by rw [h])
        rw [hammingDist, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_unique]
        simp only [B, mainStepMatrix_inl_inl, mainStepMatrix_inl_inr,
          show ((0 : ℤ) ≠ 0) ↔ False by decide, ↓reduceIte, zero_add, ← Finset.card_filter]
        exact (kroneckerOneRow_row_hammingDist W p i₁ i₂).trans (by rw [hWdist i₁ i₂ hi, hpd])
      | inr r₂ => exact hcross i₁ r₂
    | inr r₁ => cases a₂ with
      | inl i₂ => rw [hammingDist_comm]; exact hcross i₂ r₁
      | inr r₂ =>
        have hr : r₁ ≠ r₂ := fun h ↦ ha (by rw [h])
        rw [hammingDist, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_unique]
        simp only [B, mainStepMatrix_inr_inl, mainStepMatrix_inr_inr,
          show ((1 : ℤ) ≠ 1) ↔ False by decide, ↓reduceIte, zero_add, ← Finset.card_filter]
        exact (rowSubstMatrix_row_hammingDist O hQdist (hOagree r₁ r₂ hr)).trans
          (by rw [Fintype.card_fin, hns])
  let eU : Unit ≃ Fin 1 := ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun i ↦ Fin.ext (by omega)⟩
  let eR : Fin n ⊕ Fin N ≃ Fin n' := finSumFinEquiv.trans (finCongr hn_add)
  let eC : Unit ⊕ Fin n × Fin p ≃ Fin n' :=
    (Equiv.sumCongr eU finProdFinEquiv).trans (finSumFinEquiv.trans (finCongr hm_add))
  refine ⟨isWeighingMatrix_iff.mpr ⟨?_, ?_⟩, fun i₁ i₂ hi ↦ ?_⟩
  · rw [isZeroOneNegOneMatrix_iff]; intro i j
    exact (isZeroOneNegOneMatrix_iff.mp hB01) (eR.symm i) (eC.symm j)
  · ext i j
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [Matrix.transpose_apply, mainStepSquare, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp eC.symm (fun k ↦ B (eR.symm i) k * B (eR.symm j) k)]
    change B (eR.symm i) ⬝ᵥ B (eR.symm j) = ((p * w : ℕ) : ℤ) * if i = j then 1 else 0
    rw [hB_dot]
    simp only [eR.symm.apply_eq_iff_eq]
    split_ifs <;> simp
  · change hammingDist (Matrix.reindex eR eC B i₁) (Matrix.reindex eR eC B i₂) = w * ((p + 3) / 2)
    rw [hammingDist_reindex]
    exact hB_dist (eR.symm i₁) (eR.symm i₂) (eR.symm.injective.ne hi)

private lemma conference_row_hammingDist {n : ℕ} (hn : 2 ≤ n)
    {C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hC : IsConferenceMatrix C)
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    hammingDist (C i) (C j) = (n + 3) / 2 := by
  classical
  have hCn : IsWeighingMatrix C n := (isConferenceMatrix_fin_succ C).mp hC
  have hno_both : ∀ k : Fin (n + 1), C i k ≠ 0 ∨ C j k ≠ 0 := fun k ↦ by
    by_contra hboth
    push Not at hboth
    let Z : Finset (Fin (n + 1)) := Finset.univ.filter fun r ↦ C r k = 0
    have hcol : hammingNorm (fun r : Fin (n + 1) ↦ C r k) = n := hCn.col_hammingNorm_eq k
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (n + 1)))) (fun r ↦ C r k = 0)
    have hnz : (Finset.univ.filter fun r : Fin (n + 1) ↦ ¬C r k = 0).card = n := hcol
    rw [hnz, Finset.card_univ, Fintype.card_fin] at hpart
    have hZ : Z.card = 1 := by change Z.card + n = n + 1 at hpart; omega
    have hlt1 : 1 < Z.card := Finset.one_lt_card.mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.1⟩,
        j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hboth.2⟩, hij⟩
    omega
  let S₁ : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ C i k ≠ 0
  let S₂ : Finset (Fin (n + 1)) := Finset.univ.filter fun k ↦ C j k ≠ 0
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext k; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using hno_both k
  have hinter : S₁ ∩ S₂ = Finset.univ.filter fun k ↦ C i k ≠ 0 ∧ C j k ≠ 0 := by
    ext k; simp [S₁, S₂]
  have hcard_ui := Finset.card_union_add_card_inter S₁ S₂
  rw [hunion, Finset.card_univ, Fintype.card_fin, hinter] at hcard_ui
  have hS₁ : S₁.card = n := hCn.row_hammingNorm_eq i
  have hS₂ : S₂.card = n := hCn.row_hammingNorm_eq j
  have hcomm : commonSupport (C i) (C j) = n - 1 := by
    rw [commonSupport_def]
    change (Finset.univ.filter fun k ↦ C i k ≠ 0 ∧ C j k ≠ 0).card = n - 1
    omega
  have hid := two_mul_hammingDist_of_dotProduct_zero (hCn.zeroOneNegOne.row i)
    (hCn.zeroOneNegOne.row j) (hCn.row_dotProduct_ne hij)
  rw [hCn.row_hammingNorm_eq i, hCn.row_hammingNorm_eq j, hcomm] at hid
  omega

private lemma weighingMatrix_double_code_props {n w d : ℕ}
    {W : Matrix (Fin n) (Fin n) ℤ} (hW : IsWeighingMatrix W w)
    (hdist : ∀ i j : Fin n, i ≠ j → hammingDist (W i) (W j) = d)
    (hd_pos : 0 < d) (hdw : d ≤ w) :
    let code := matrixRowCode W ∪ matrixRowCode (-W)
    code.card = 2 * n ∧
    (∀ c ∈ code, hammingNorm c = w) ∧
    (∀ x ∈ code, ∀ y ∈ code, x ≠ y → d ≤ hammingDist x y) ∧
    (∀ x ∈ code, ∀ y ∈ code, x ≠ y → hammingDist x y = d ∨ hammingDist x y = w) := by
  have h01 := hW.zeroOneNegOne
  have hneg_dist : ∀ i j : Fin n, hammingDist ((-W) i) ((-W) j) = hammingDist (W i) (W j) :=
    fun i j ↦ hammingDist_comp (fun _ (z : ℤ) ↦ -z) (fun _ ↦ neg_injective)
  obtain ⟨hcard1, hwt1, hd1⟩ :=
    matrixRowCode_params_of_equidistant h01 hW.row_hammingNorm_eq hdist hd_pos
  obtain ⟨hcard2, hwt2, hd2⟩ := matrixRowCode_params_of_equidistant h01.neg
    hW.neg.row_hammingNorm_eq (fun i j hij ↦ (hneg_dist i j).trans (hdist i j hij)) hd_pos
  have hcross : ∀ i j : Fin n, hammingDist (W i) ((-W) j) = d ∨
      hammingDist (W i) ((-W) j) = w := fun i j ↦ by
    change hammingDist (W i) (-(W j)) = d ∨ hammingDist (W i) (-(W j)) = w
    rcases eq_or_ne i j with rfl | hij
    · right; rw [hammingDist_self_neg (h01.row i), hW.row_hammingNorm_eq i]
    · left; rw [hammingDist_neg_right_of_dotProduct_zero (h01.row i) (h01.row j)
        (hW.row_dotProduct_ne hij), hdist i j hij]
  have hdisj : Disjoint (matrixRowCode W) (matrixRowCode (-W)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases mem_matrixRowCode_iff.mp hx1 with ⟨i, rfl⟩
    rcases mem_matrixRowCode_iff.mp hx2 with ⟨j, hj⟩
    have h0 : hammingDist (toFin3 ∘ W i) (toFin3 ∘ (-W) j) = 0 := by rw [hj, hammingDist_self]
    rw [hammingDist_toFin3_comp (h01.row i) (h01.neg.row j)] at h0
    rcases hcross i j with h | h <;> omega
  have htwo : ∀ x ∈ matrixRowCode W ∪ matrixRowCode (-W),
      ∀ y ∈ matrixRowCode W ∪ matrixRowCode (-W), x ≠ y →
        hammingDist x y = d ∨ hammingDist x y = w := by
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact Or.inl (hd1 x hx y hy hxy)
    · rcases mem_matrixRowCode_iff.mp hx with ⟨i, rfl⟩
      rcases mem_matrixRowCode_iff.mp hy with ⟨j, rfl⟩
      rw [hammingDist_toFin3_comp (h01.row i) (h01.neg.row j)]
      exact hcross i j
    · rcases mem_matrixRowCode_iff.mp hx with ⟨i, rfl⟩
      rcases mem_matrixRowCode_iff.mp hy with ⟨j, rfl⟩
      rw [hammingDist_comm, hammingDist_toFin3_comp (h01.row j) (h01.neg.row i)]
      exact hcross j i
    · exact Or.inl (hd2 x hx y hy hxy)
  refine ⟨by rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2]; ring, fun c hc ↦ ?_,
    fun x hx y hy hxy ↦ ?_, htwo⟩
  · rcases Finset.mem_union.mp hc with hc | hc
    · exact hwt1 c hc
    · exact hwt2 c hc
  · rcases htwo x hx y hy hxy with h | h
    · exact h.ge
    · omega

/-- Explicit recursive weighing matrix and ternary code construction: for every odd prime power
`p` and `1 ≤ m`, setting `n = (p ^ (m + 1) - 1) / (p - 1)`, `w = p ^ m`, and
`d = p ^ (m - 1) * ((p + 3) / 2)`, there exists a weighing matrix `W : Matrix (Fin n) (Fin n) ℤ`
of weight `w` whose distinct rows are at constant Hamming distance `d` and such that the
`2 * n` rows of `W` and `-W` form a ternary code of constant weight `w`, minimum distance at
least `d`, and pairwise distances in `{d, w}`. -/
theorem exists_familyTwo_weighingMatrix {p m : ℕ} (hp : IsPrimePow p) (hodd : Odd p)
    (hm : 1 ≤ m) :
    let n := (p ^ (m + 1) - 1) / (p - 1)
    let w := p ^ m
    let d := p ^ (m - 1) * ((p + 3) / 2)
    ∃ W : Matrix (Fin n) (Fin n) ℤ,
      IsWeighingMatrix W w ∧
      (∀ i j : Fin n, i ≠ j → hammingDist (W i) (W j) = d) ∧
      let code := matrixRowCode W ∪ matrixRowCode (-W)
      code.card = 2 * n ∧
      (∀ c ∈ code, hammingNorm c = w) ∧
      (∀ x ∈ code, ∀ y ∈ code, x ≠ y → d ≤ hammingDist x y) ∧
      (∀ x ∈ code, ∀ y ∈ code, x ≠ y → hammingDist x y = d ∨ hammingDist x y = w) := by
  have hp3 : 3 ≤ p := odd_primePow_ge_three hp hodd
  have hcore : ∀ m ≥ 1,
      ∃ W : Matrix (Fin ((p ^ (m + 1) - 1) / (p - 1)))
          (Fin ((p ^ (m + 1) - 1) / (p - 1))) ℤ,
        IsWeighingMatrix W (p ^ m) ∧
        ∀ i j, i ≠ j → hammingDist (W i) (W j) = p ^ (m - 1) * ((p + 3) / 2) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      cases k with
      | zero =>
        obtain ⟨C, hC⟩ := exists_conference_of_odd_primePow hp hodd
        let e : Fin (p + 1) ≃ Fin ((p ^ (1 + 1) - 1) / (p - 1)) :=
          finCongr (geom_card_one (by omega)).symm
        let W : Matrix (Fin ((p ^ (1 + 1) - 1) / (p - 1)))
            (Fin ((p ^ (1 + 1) - 1) / (p - 1))) ℤ := Matrix.reindex e e C
        have hW : IsWeighingMatrix W (p ^ 1) := by
          rw [pow_one]
          exact ((isConferenceMatrix_fin_succ C).mp hC).reindex e e
        refine ⟨W, hW, fun i j hij ↦ ?_⟩
        rw [show W = Matrix.reindex e e C from rfl, hammingDist_reindex]
        simp only [Nat.add_sub_cancel, pow_zero, one_mul]
        exact conference_row_hammingDist (by omega : 2 ≤ p) hC (e.symm.injective.ne hij)
      | succ k =>
        obtain ⟨W, hW, hWdist⟩ := ih (by omega)
        obtain ⟨Q, hQ01, hQdiag, hQoff, hQsum, -, hQgram⟩ := exists_jacobsthal_matrix hp hodd
        obtain ⟨O, -, hOagree⟩ := exists_projective_orthogonal_array hp (by omega : 1 ≤ k + 1)
        have hnp : ((p ^ (k + 2) - 1) / (p - 1)) * (p - 1) = p * p ^ (k + 1) - 1 := by
          rw [mul_comm, pred_mul_div_pow_sub_one (by omega) (k + 2), pow_succ']
        have hsp : ((p ^ (k + 1) - 1) / (p - 1)) * (p - 1) = p ^ (k + 1) - 1 := by
          rw [mul_comm, pred_mul_div_pow_sub_one (by omega) (k + 1)]
        have hpd : p * (p ^ (k + 1 - 1) * ((p + 3) / 2)) = p ^ (k + 1) * ((p + 3) / 2) := by
          rw [show k + 1 - 1 = k by omega, ← mul_assoc, ← pow_succ']
        have hstep := mainStep_weighing_and_dist hp3 hodd (Nat.one_le_pow (k + 1) p (by omega))
          hnp hsp (geom_card_sub (by omega) (k + 1)) hpd
          (geom_card_succ (by omega) (k + 1)) (geom_card_mul_add_one (by omega) (k + 1))
          hW hWdist hOagree hQ01 hQdiag hQoff hQsum hQgram
        rw [show p * p ^ (k + 1) = p ^ (k + 1 + 1) by rw [← pow_succ'],
          show p ^ (k + 1) * ((p + 3) / 2) = p ^ (k + 1 + 1 - 1) * ((p + 3) / 2) by simp] at hstep
        exact ⟨_, hstep.1, hstep.2⟩
  obtain ⟨W, hW, hWdist⟩ := hcore m hm
  have hd_pos : 0 < p ^ (m - 1) * ((p + 3) / 2) :=
    Nat.mul_pos (pow_pos (by omega) (m - 1)) (by omega)
  have hdw : p ^ (m - 1) * ((p + 3) / 2) ≤ p ^ m := by
    have hle : (p + 3) / 2 ≤ p := by omega
    calc p ^ (m - 1) * ((p + 3) / 2) ≤ p ^ (m - 1) * p := Nat.mul_le_mul_left _ hle
      _ = p ^ m := by rw [← pow_succ, show m - 1 + 1 = m by omega]
  have hprops := weighingMatrix_double_code_props hW hWdist hd_pos hdw
  exact ⟨W, hW, hWdist, hprops⟩

/-- For every odd prime power `p` and `m ≥ 1`,
`A_3((p ^ (m + 1) - 1) / (p - 1), p ^ (m - 1) * ((p + 3) / 2), p ^ m) =
2 * ((p ^ (m + 1) - 1) / (p - 1))`. -/
theorem familyTwo_theorem {p m : ℕ} (hp : IsPrimePow p) (hodd : Odd p) (hm : 1 ≤ m) :
    TauCeti.maxHammingConstWeightCodeCard 3 ((p ^ (m + 1) - 1) / (p - 1))
      (p ^ (m - 1) * ((p + 3) / 2)) (p ^ m) = 2 * ((p ^ (m + 1) - 1) / (p - 1)) := by
  have hp3 : 3 ≤ p := odd_primePow_ge_three hp hodd
  obtain ⟨W, -, -, hcard, hwt, hdist, -⟩ := exists_familyTwo_weighingMatrix hp hodd hm
  let n := (p ^ (m + 1) - 1) / (p - 1)
  let d := p ^ (m - 1) * ((p + 3) / 2)
  have hle_lower : 2 * n ≤ TauCeti.maxHammingConstWeightCodeCard 3 n d (p ^ m) := by
    calc 2 * n = (matrixRowCode W ∪ matrixRowCode (-W)).card := hcard.symm
      _ ≤ TauCeti.maxHammingConstWeightCodeCard 3 n d (p ^ m) :=
        TauCeti.card_le_maxHammingConstWeightCodeCard hwt hdist
          (Fintype.card_fin n) (Fintype.card_fin 3)
  have hle_upper : TauCeti.maxHammingConstWeightCodeCard 3 n d (p ^ m) ≤ 2 * n := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · have hcor := maxHammingConstWeightCodeCard_odd_prime_pow_succ hp hodd (m := 1) le_rfl
      simpa [n, d, geom_card_one (by omega : 2 ≤ p)] using hcor.le
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm2
      subst hk
      have hn_sub : n - 1 = p * ((p ^ (k + 2) - 1) / (p - 1)) := by
        have hadd := geom_card_mul_add_one (by omega : 2 ≤ p) (k + 1)
        dsimp [n]
        rw [show k + 2 + 1 = k + 1 + 2 by omega, ← hadd, show k + 1 + 1 = k + 2 by omega,
          mul_comm p]
        omega
      have hw_pos : 1 ≤ p ^ (k + 2) := Nat.one_le_pow (k + 2) p (by omega)
      have hj2 := second_johnson_bound_ternary_mul (n := n) (d := d) (w := p ^ (k + 2)) hw_pos
      have hf1 := familyOne_theorem hp hodd (m := k + 1) (by omega)
      have hd_eq : d = p ^ (k + 1) * ((p + 3) / 2) := by simp [d]
      rw [hn_sub, hd_eq, hf1] at hj2
      exact Nat.le_of_mul_le_mul_left (hj2.trans_eq (mul_comm _ _)) (by omega)
  exact le_antisymm hle_upper hle_lower

/-- When `p = 3` and `m ≥ 1`, the recursive weighing-matrix construction yields an optimal
equidistant constant-weight ternary code of size `3 ^ (m + 1) - 1`, length `(3 ^ (m + 1) - 1) / 2`,
weight `3 ^ m`, and constant pairwise distance `3 ^ m`. -/
theorem familyTwo_equidistant_three {m : ℕ} (hm : 1 ≤ m) :
    (∃ C : Finset (Fin ((3 ^ (m + 1) - 1) / 2) → Fin 3),
      C.card = 3 ^ (m + 1) - 1 ∧
      (∀ c ∈ C, hammingNorm c = 3 ^ m) ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → hammingDist x y = 3 ^ m)) ∧
    TauCeti.maxHammingConstWeightCodeCard 3 ((3 ^ (m + 1) - 1) / 2) (3 ^ m) (3 ^ m) =
      3 ^ (m + 1) - 1 := by
  have hp3 : IsPrimePow 3 := Nat.Prime.isPrimePow (by decide)
  have hodd3 : Odd 3 := by decide
  obtain ⟨W, -, -, hcard, hwt, -, htwo⟩ := exists_familyTwo_weighingMatrix hp3 hodd3 hm
  have hthm := familyTwo_theorem hp3 hodd3 hm
  have hdiv : 2 * ((3 ^ (m + 1) - 1) / 2) = 3 ^ (m + 1) - 1 :=
    pred_mul_div_pow_sub_one (by omega : 2 ≤ 3) (m + 1)
  have hd_eq : 3 ^ (m - 1) * ((3 + 3) / 2) = 3 ^ m := by
    rw [show (3 + 3) / 2 = 3 by decide, ← pow_succ, show m - 1 + 1 = m by omega]
  have h31 : (3 - 1 : ℕ) = 2 := by decide
  rw [h31, hdiv] at hthm
  rw [hd_eq] at hthm htwo
  have hcard' : (matrixRowCode W ∪ matrixRowCode (-W)).card = 3 ^ (m + 1) - 1 := by
    rw [hcard]; exact hdiv
  simp only [or_self] at htwo
  exact ⟨⟨matrixRowCode W ∪ matrixRowCode (-W), hcard', hwt, htwo⟩, hthm⟩

/-- For every odd prime power `p ≥ 5` and `m ≥ 1`, `p ^ (m - 1) * ((p + 3) / 2) < p ^ m` and
`W ∪ (-W)` is a genuine two-distance code whose distinct pairwise distances lie in `{d, p ^ m}` with
both values realized. -/
theorem familyTwo_twoDistance_of_five_le {p m : ℕ} (hp : IsPrimePow p) (hodd : Odd p)
    (hp5 : 5 ≤ p) (hm : 1 ≤ m) :
    let n := (p ^ (m + 1) - 1) / (p - 1)
    let w := p ^ m
    let d := p ^ (m - 1) * ((p + 3) / 2)
    d < w ∧
    ∃ W : Matrix (Fin n) (Fin n) ℤ,
      IsWeighingMatrix W w ∧
      let code := matrixRowCode W ∪ matrixRowCode (-W)
      code.card = 2 * n ∧
      (∀ c ∈ code, hammingNorm c = w) ∧
      (∀ x ∈ code, ∀ y ∈ code, x ≠ y → hammingDist x y = d ∨ hammingDist x y = w) ∧
      (∃ x ∈ code, ∃ y ∈ code, x ≠ y ∧ hammingDist x y = d) ∧
      (∃ x ∈ code, ∃ y ∈ code, x ≠ y ∧ hammingDist x y = w) := by
  obtain ⟨W, hW, hWdist, hcard, hwt, -, htwo⟩ := exists_familyTwo_weighingMatrix hp hodd hm
  let n := (p ^ (m + 1) - 1) / (p - 1)
  let w := p ^ m
  let d := p ^ (m - 1) * ((p + 3) / 2)
  have hlt : d < w := by
    have h1 : (p + 3) / 2 < p := by omega
    calc p ^ (m - 1) * ((p + 3) / 2) < p ^ (m - 1) * p :=
          Nat.mul_lt_mul_of_pos_left h1 (pow_pos (by omega) (m - 1))
      _ = p ^ m := by rw [← pow_succ, show m - 1 + 1 = m by omega]
  have hn2 : 2 ≤ n := by
    have hmul : (p - 1) * 2 ≤ p ^ (m + 1) - 1 := by
      have hpow : p ^ 2 ≤ p ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      zify [show 1 ≤ p by omega, Nat.one_le_pow (m + 1) p (by omega)]
      nlinarith
    have hdiv := Nat.div_le_div_right (c := p - 1) hmul
    rwa [Nat.mul_div_cancel_left _ (by omega)] at hdiv
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, hn2⟩
  have hi01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let x0 : Fin n → Fin 3 := toFin3 ∘ W i0
  let x1 : Fin n → Fin 3 := toFin3 ∘ W i1
  let y0 : Fin n → Fin 3 := toFin3 ∘ (-W) i0
  have hx0 : x0 ∈ matrixRowCode W ∪ matrixRowCode (-W) :=
    Finset.mem_union_left _ (mem_matrixRowCode_iff.mpr ⟨i0, rfl⟩)
  have hx1 : x1 ∈ matrixRowCode W ∪ matrixRowCode (-W) :=
    Finset.mem_union_left _ (mem_matrixRowCode_iff.mpr ⟨i1, rfl⟩)
  have hy0 : y0 ∈ matrixRowCode W ∪ matrixRowCode (-W) :=
    Finset.mem_union_right _ (mem_matrixRowCode_iff.mpr ⟨i0, rfl⟩)
  have hd01 : hammingDist x0 x1 = d := by
    rw [hammingDist_toFin3_comp (hW.zeroOneNegOne.row i0) (hW.zeroOneNegOne.row i1),
      hWdist i0 i1 hi01]
  have hw00 : hammingDist x0 y0 = w := by
    rw [hammingDist_toFin3_comp (hW.zeroOneNegOne.row i0) (hW.zeroOneNegOne.neg.row i0)]
    have heq : (-W) i0 = -(W i0) := rfl
    rw [heq, hammingDist_self_neg (hW.zeroOneNegOne.row i0), hW.row_hammingNorm_eq i0]
  have hd_pos : 0 < d := Nat.mul_pos (pow_pos (by omega) (m - 1)) (by omega)
  have hw_pos : 0 < w := pow_pos (by omega) m
  refine ⟨hlt, W, hW, hcard, hwt, htwo,
    ⟨x0, hx0, x1, hx1, fun h ↦ by simp [h, hammingDist_self] at hd01; omega, hd01⟩,
    ⟨x0, hx0, y0, hy0, fun h ↦ by simp [h, hammingDist_self] at hw00; omega, hw00⟩⟩

end FamilyTwo

section WorkedExample

/-- Normalized `4 × 4` conference matrix `W(4, 3)`. -/
def exampleW43 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![0, 1, 1, 1; 1, 0, 1, -1; 1, -1, 0, 1; 1, 1, -1, 0]

/-- Definitional unfolding of `exampleW43`. -/
theorem exampleW43_def :
    exampleW43 = !![0, 1, 1, 1; 1, 0, 1, -1; 1, -1, 0, 1; 1, 1, -1, 0] := by
  rw [exampleW43.eq_1]

@[simp]
theorem exampleW43_apply (i j : Fin 4) :
    exampleW43 i j =
      (![![0, 1, 1, 1], ![1, 0, 1, -1], ![1, -1, 0, 1], ![1, 1, -1, 0]] :
        Fin 4 → Fin 4 → ℤ) i j := by
  rw [exampleW43_def, Matrix.of_apply]

/-- `exampleW43` is a conference matrix `W(4, 3)`. -/
theorem exampleW43_isConferenceMatrix : IsConferenceMatrix exampleW43 := by
  rw [isConferenceMatrix_fin_succ, isWeighingMatrix_iff, isZeroOneNegOneMatrix_iff]
  refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  revert i j
  decide

/-- `exampleW43` is in normal form with weight `3`. -/
theorem exampleW43_isNormalForm : IsNormalForm 3 exampleW43 := by
  rw [isNormalForm_def]
  exact ⟨(isConferenceMatrix_fin_succ exampleW43).mp exampleW43_isConferenceMatrix,
    by decide, by decide⟩

/-- Derived `3 × 3` matrix `D` of `exampleW43`. -/
def exampleD3 : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 1, -1; -1, 0, 1; 1, -1, 0]

/-- Definitional unfolding of `exampleD3`. -/
theorem exampleD3_def : exampleD3 = !![0, 1, -1; -1, 0, 1; 1, -1, 0] := by
  rw [exampleD3.eq_1]

@[simp]
theorem exampleD3_apply (i j : Fin 3) :
    exampleD3 i j = (![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]] : Fin 3 → Fin 3 → ℤ) i j := by
  rw [exampleD3_def, Matrix.of_apply]

/-- `exampleD3` equals the derived part `normalFormDerived` of `exampleW43`. -/
theorem exampleD3_eq_normalFormDerived :
    exampleD3 =
      Matrix.reindex (Equiv.refl _) (finCongr (by decide))
        (normalFormDerived (by decide : 3 ≤ 4) exampleW43) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl,
    id_eq, normalFormDerived_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `9 × 4` orthogonal array `OA_1(9, 4, 3, 2)` over `Fin 3`. -/
def exampleOA94 : Matrix (Fin 9) (Fin 4) (Fin 3) :=
  !![0, 0, 0, 0; 0, 1, 1, 1; 0, 2, 2, 2;
     1, 0, 1, 2; 1, 2, 0, 1; 1, 1, 2, 0;
     2, 0, 2, 1; 2, 1, 0, 2; 2, 2, 1, 0]

/-- Definitional unfolding of `exampleOA94`. -/
theorem exampleOA94_def :
    exampleOA94 =
      !![0, 0, 0, 0; 0, 1, 1, 1; 0, 2, 2, 2;
         1, 0, 1, 2; 1, 2, 0, 1; 1, 1, 2, 0;
         2, 0, 2, 1; 2, 1, 0, 2; 2, 2, 1, 0] := by
  rw [exampleOA94.eq_1]

@[simp]
theorem exampleOA94_apply (i : Fin 9) (j : Fin 4) :
    exampleOA94 i j =
      (![![0, 0, 0, 0], ![0, 1, 1, 1], ![0, 2, 2, 2],
         ![1, 0, 1, 2], ![1, 2, 0, 1], ![1, 1, 2, 0],
         ![2, 0, 2, 1], ![2, 1, 0, 2], ![2, 2, 1, 0]] : Fin 9 → Fin 4 → Fin 3) i j := by
  rw [exampleOA94_def, Matrix.of_apply]

/-- `exampleOA94` is an orthogonal array of strength `2` and index `1`. -/
theorem exampleOA94_isOrthogonalArray : IsOrthogonalArray 1 2 exampleOA94 := by
  rw [isOrthogonalArray_iff]
  intro f x
  have hfilter : (Finset.univ.filter fun r : Fin 9 ↦ (fun i ↦ exampleOA94 r (f i)) = x) =
      Finset.univ.filter fun r : Fin 9 ↦
        exampleOA94 r (f 0) = x 0 ∧ exampleOA94 r (f 1) = x 1 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ funext fun i ↦ by
      fin_cases i <;> assumption⟩
  rw [hfilter]
  have hne : f 0 ≠ f 1 := fun h ↦ absurd (f.injective h) (by decide)
  generalize f 0 = c₀ at hne ⊢
  generalize f 1 = c₁ at hne ⊢
  generalize x 0 = a₀
  generalize x 1 = a₁
  fin_cases c₀ <;> fin_cases c₁
  all_goals first
    | exact absurd rfl hne
    | (fin_cases a₀ <;> fin_cases a₁ <;> decide)

/-- Any two distinct rows of `exampleOA94` agree in exactly `1` column. -/
theorem exampleOA94_row_agree_card :
    ∀ r₁ r₂ : Fin 9, r₁ ≠ r₂ →
      (Finset.univ.filter fun c : Fin 4 ↦ exampleOA94 r₁ c = exampleOA94 r₂ c).card = 1 := by
  decide

/-- Explicit `9 × 12` row-substitution matrix `\mathcal{D}` for `exampleW43`. -/
def exampleCalD : Matrix (Fin 9) (Fin 12) ℤ :=
  !![0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1; 0, 1, -1, -1, 0, 1, -1, 0, 1, -1, 0, 1;
     0, 1, -1, 1, -1, 0, 1, -1, 0, 1, -1, 0; -1, 0, 1, 0, 1, -1, -1, 0, 1, 1, -1, 0;
     -1, 0, 1, 1, -1, 0, 0, 1, -1, -1, 0, 1; -1, 0, 1, -1, 0, 1, 1, -1, 0, 0, 1, -1;
     1, -1, 0, 0, 1, -1, 1, -1, 0, -1, 0, 1; 1, -1, 0, -1, 0, 1, 0, 1, -1, 1, -1, 0;
     1, -1, 0, 1, -1, 0, -1, 0, 1, 0, 1, -1]

/-- Definitional unfolding of `exampleCalD`. -/
theorem exampleCalD_def :
    exampleCalD =
      !![0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1; 0, 1, -1, -1, 0, 1, -1, 0, 1, -1, 0, 1;
         0, 1, -1, 1, -1, 0, 1, -1, 0, 1, -1, 0; -1, 0, 1, 0, 1, -1, -1, 0, 1, 1, -1, 0;
         -1, 0, 1, 1, -1, 0, 0, 1, -1, -1, 0, 1; -1, 0, 1, -1, 0, 1, 1, -1, 0, 0, 1, -1;
         1, -1, 0, 0, 1, -1, 1, -1, 0, -1, 0, 1; 1, -1, 0, -1, 0, 1, 0, 1, -1, 1, -1, 0;
         1, -1, 0, 1, -1, 0, -1, 0, 1, 0, 1, -1] := by
  rw [exampleCalD.eq_1]

@[simp]
theorem exampleCalD_apply (i : Fin 9) (j : Fin 12) :
    exampleCalD i j =
      (![![0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1], ![0, 1, -1, -1, 0, 1, -1, 0, 1, -1, 0, 1],
         ![0, 1, -1, 1, -1, 0, 1, -1, 0, 1, -1, 0], ![-1, 0, 1, 0, 1, -1, -1, 0, 1, 1, -1, 0],
         ![-1, 0, 1, 1, -1, 0, 0, 1, -1, -1, 0, 1], ![-1, 0, 1, -1, 0, 1, 1, -1, 0, 0, 1, -1],
         ![1, -1, 0, 0, 1, -1, 1, -1, 0, -1, 0, 1], ![1, -1, 0, -1, 0, 1, 0, 1, -1, 1, -1, 0],
         ![1, -1, 0, 1, -1, 0, -1, 0, 1, 0, 1, -1]] : Fin 9 → Fin 12 → ℤ) i j := by
  rw [exampleCalD_def, Matrix.of_apply]

/-- `exampleCalD` equals `rowSubstMatrix exampleOA94 exampleD3` reindexed by `finProdFinEquiv`. -/
theorem exampleCalD_eq_rowSubst :
    exampleCalD =
      Matrix.reindex (Equiv.refl _) (finProdFinEquiv.trans (finCongr (by decide)))
        (rowSubstMatrix exampleOA94 exampleD3) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl,
    id_eq, rowSubstMatrix_apply]
  fin_cases i <;> (revert j; decide)

/-- The rows of `exampleCalD` form an equidistant `(12, 9, 9)` ternary code of constant weight
`8`. -/
theorem exampleCalD_code_params :
    (matrixRowCode exampleCalD).card = 9 ∧
    (∀ c ∈ matrixRowCode exampleCalD, hammingNorm c = 8) ∧
    (∀ x ∈ matrixRowCode exampleCalD, ∀ y ∈ matrixRowCode exampleCalD, x ≠ y →
      hammingDist x y = 9) := by
  have hD301 : IsZeroOneNegOneMatrix exampleD3 := by
    rw [isZeroOneNegOneMatrix_iff]
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hD3wt : ∀ a : Fin 3, hammingNorm (exampleD3 a) = 2 := by decide
  have hD3dist : ∀ a₁ a₂ : Fin 3, a₁ ≠ a₂ → hammingDist (exampleD3 a₁) (exampleD3 a₂) = 3 := by
    decide
  have h01 : IsZeroOneNegOneMatrix exampleCalD := by
    rw [exampleCalD_eq_rowSubst, isZeroOneNegOneMatrix_iff]
    intro i j
    exact (isZeroOneNegOneMatrix_iff.mp (rowSubstMatrix_zeroOneNegOne exampleOA94 hD301)) i _
  have hwt : ∀ r : Fin 9, hammingNorm (exampleCalD r) = 8 := fun r ↦ by
    have hnorm := rowSubstMatrix_row_hammingNorm exampleOA94 hD3wt r
    rw [Fintype.card_fin] at hnorm
    rw [exampleCalD_eq_rowSubst, hammingNorm_reindex_col, hnorm]
  have hdist : ∀ r₁ r₂ : Fin 9, r₁ ≠ r₂ → hammingDist (exampleCalD r₁) (exampleCalD r₂) = 9 :=
    fun r₁ r₂ hr ↦ by
      have hd := rowSubstMatrix_row_hammingDist exampleOA94 hD3dist
        (exampleOA94_row_agree_card r₁ r₂ hr)
      rw [Fintype.card_fin] at hd
      rw [exampleCalD_eq_rowSubst, hammingDist_reindex, Equiv.refl_symm, Equiv.coe_refl,
        id, id, hd]
  exact matrixRowCode_params_of_equidistant h01 hwt hdist (by decide)

/-- Optimality of the `9 × 12` row-substitution code `exampleCalD`: `A_3(12, 9, 8) = 9`. -/
theorem maxHammingConstWeightCodeCard_12_9_8 :
    TauCeti.maxHammingConstWeightCodeCard 3 12 9 8 = 9 := by
  obtain ⟨hcard, hwt, hdist⟩ := exampleCalD_code_params
  have hle_lower : 9 ≤ TauCeti.maxHammingConstWeightCodeCard 3 12 9 8 := by
    calc 9 = (matrixRowCode exampleCalD).card := hcard.symm
      _ ≤ TauCeti.maxHammingConstWeightCodeCard 3 12 9 8 :=
        TauCeti.card_le_maxHammingConstWeightCodeCard hwt
          (fun x hx y hy hxy ↦ (hdist x hx y hy hxy).ge)
          (Fintype.card_fin 12) (Fintype.card_fin 3)
  have hden : (0 : ℤ) < 3 * (8 : ℤ) ^ 2 - 4 * 12 * 8 + 2 * 12 * 9 := by norm_num
  have hmul := restricted_johnson_bound_ternary_mul (n := 12) (d := 9) (w := 8) hden
  push_cast at hmul
  omega

/-- Explicit `4 × 12` matrix `\mathcal{R} = W \otimes [1, 1, 1]` for `exampleW43`. -/
def exampleCalR : Matrix (Fin 4) (Fin 12) ℤ :=
  !![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1; 1, 1, 1, 0, 0, 0, 1, 1, 1, -1, -1, -1;
     1, 1, 1, -1, -1, -1, 0, 0, 0, 1, 1, 1; 1, 1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0]

/-- Definitional unfolding of `exampleCalR`. -/
theorem exampleCalR_def :
    exampleCalR =
      !![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1; 1, 1, 1, 0, 0, 0, 1, 1, 1, -1, -1, -1;
         1, 1, 1, -1, -1, -1, 0, 0, 0, 1, 1, 1; 1, 1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0] := by
  rw [exampleCalR.eq_1]

@[simp]
theorem exampleCalR_apply (i : Fin 4) (j : Fin 12) :
    exampleCalR i j =
      (![![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, 0, 0, 0, 1, 1, 1, -1, -1, -1],
         ![1, 1, 1, -1, -1, -1, 0, 0, 0, 1, 1, 1],
         ![1, 1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0]] : Fin 4 → Fin 12 → ℤ) i j := by
  rw [exampleCalR_def, Matrix.of_apply]

/-- `exampleCalR` matches `kroneckerOneRow exampleW43 3` via `finProdFinEquiv`. -/
theorem exampleCalR_eq_kronecker :
    exampleCalR =
      Matrix.reindex (Equiv.refl _) (finProdFinEquiv.trans (finCongr (by decide)))
        (kroneckerOneRow exampleW43 3) := by
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.coe_refl,
    id_eq, kroneckerOneRow_apply]
  fin_cases i <;> (revert j; decide)

/-- Explicit `13 × 13` weighing matrix `C = W(13, 9)`. -/
def exampleC13 : Matrix (Fin 13) (Fin 13) ℤ :=
  !![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1; 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, -1, -1, -1;
     0, 1, 1, 1, -1, -1, -1, 0, 0, 0, 1, 1, 1; 0, 1, 1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0;
     1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1; 1, 0, 1, -1, -1, 0, 1, -1, 0, 1, -1, 0, 1;
     1, 0, 1, -1, 1, -1, 0, 1, -1, 0, 1, -1, 0; 1, -1, 0, 1, 0, 1, -1, -1, 0, 1, 1, -1, 0;
     1, -1, 0, 1, 1, -1, 0, 0, 1, -1, -1, 0, 1; 1, -1, 0, 1, -1, 0, 1, 1, -1, 0, 0, 1, -1;
     1, 1, -1, 0, 0, 1, -1, 1, -1, 0, -1, 0, 1; 1, 1, -1, 0, -1, 0, 1, 0, 1, -1, 1, -1, 0;
     1, 1, -1, 0, 1, -1, 0, -1, 0, 1, 0, 1, -1]

/-- Definitional unfolding of `exampleC13`. -/
theorem exampleC13_def :
    exampleC13 =
      !![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1; 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, -1, -1, -1;
         0, 1, 1, 1, -1, -1, -1, 0, 0, 0, 1, 1, 1; 0, 1, 1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0;
         1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1; 1, 0, 1, -1, -1, 0, 1, -1, 0, 1, -1, 0, 1;
         1, 0, 1, -1, 1, -1, 0, 1, -1, 0, 1, -1, 0; 1, -1, 0, 1, 0, 1, -1, -1, 0, 1, 1, -1, 0;
         1, -1, 0, 1, 1, -1, 0, 0, 1, -1, -1, 0, 1; 1, -1, 0, 1, -1, 0, 1, 1, -1, 0, 0, 1, -1;
         1, 1, -1, 0, 0, 1, -1, 1, -1, 0, -1, 0, 1; 1, 1, -1, 0, -1, 0, 1, 0, 1, -1, 1, -1, 0;
         1, 1, -1, 0, 1, -1, 0, -1, 0, 1, 0, 1, -1] := by
  rw [exampleC13.eq_1]

@[simp]
theorem exampleC13_apply (i j : Fin 13) :
    exampleC13 i j =
      (![![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 0, 0, 0, 1, 1, 1, -1, -1, -1],
         ![0, 1, 1, 1, -1, -1, -1, 0, 0, 0, 1, 1, 1], ![0, 1, 1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0],
         ![1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1], ![1, 0, 1, -1, -1, 0, 1, -1, 0, 1, -1, 0, 1],
         ![1, 0, 1, -1, 1, -1, 0, 1, -1, 0, 1, -1, 0], ![1, -1, 0, 1, 0, 1, -1, -1, 0, 1, 1, -1, 0],
         ![1, -1, 0, 1, 1, -1, 0, 0, 1, -1, -1, 0, 1], ![1, -1, 0, 1, -1, 0, 1, 1, -1, 0, 0, 1, -1],
         ![1, 1, -1, 0, 0, 1, -1, 1, -1, 0, -1, 0, 1], ![1, 1, -1, 0, -1, 0, 1, 0, 1, -1, 1, -1, 0],
         ![1, 1, -1, 0, 1, -1, 0, -1, 0, 1, 0, 1, -1]] : Fin 13 → Fin 13 → ℤ) i j := by
  rw [exampleC13_def, Matrix.of_apply]

private lemma exampleC13_eq_step :
    exampleC13 =
      mainStepSquare (by decide : 4 + 9 = 13) (by decide : 1 + 4 * 3 = 13)
        exampleW43 exampleOA94 exampleD3 := by
  ext i j
  simp only [mainStepSquare, Matrix.reindex_apply, Matrix.submatrix_apply]
  fin_cases i <;> (revert j; decide)

private lemma exampleC13_weighing_and_dist :
    IsWeighingMatrix exampleC13 9 ∧
    ∀ i₁ i₂ : Fin 13, i₁ ≠ i₂ → hammingDist (exampleC13 i₁) (exampleC13 i₂) = 9 := by
  have hW43 : IsWeighingMatrix exampleW43 3 :=
    (isConferenceMatrix_fin_succ exampleW43).mp exampleW43_isConferenceMatrix
  have hW43_dist : ∀ i₁ i₂ : Fin 4, i₁ ≠ i₂ → hammingDist (exampleW43 i₁) (exampleW43 i₂) = 3 :=
    fun i₁ i₂ hi ↦ conference_row_hammingDist (by decide) exampleW43_isConferenceMatrix hi
  have hD301 : IsZeroOneNegOneMatrix exampleD3 := by
    rw [isZeroOneNegOneMatrix_iff]
    intro i j; fin_cases i <;> fin_cases j <;> decide
  have hD3diag : ∀ a : Fin 3, exampleD3 a a = 0 := by decide
  have hD3off : ∀ a b : Fin 3, a ≠ b → exampleD3 a b = 1 ∨ exampleD3 a b = -1 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | decide
  have hD3sum : ∀ a : Fin 3, ∑ b : Fin 3, exampleD3 a b = 0 := by decide
  have hD3gram :
      exampleD3 * exampleD3ᵀ =
        (3 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) - Matrix.of fun _ _ ↦ 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul]
    revert i j; decide
  have hstep := mainStep_weighing_and_dist (p := 3) (n := 4) (w := 3) (d := 3) (N := 9) (s := 1)
    (n' := 13) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hW43 hW43_dist exampleOA94_row_agree_card hD301 hD3diag
    hD3off hD3sum hD3gram
  rw [← exampleC13_eq_step] at hstep
  simpa using hstep

/-- `exampleC13` is a weighing matrix `W(13, 9)`. -/
theorem exampleC13_isWeighingMatrix : IsWeighingMatrix exampleC13 9 :=
  exampleC13_weighing_and_dist.1

/-- The rows of `exampleC13` form a `(13, 13, 9)` ternary code of constant weight `9`. -/
theorem exampleC13_code_params :
    (matrixRowCode exampleC13).card = 13 ∧
    (∀ c ∈ matrixRowCode exampleC13, hammingNorm c = 9) ∧
    (∀ x ∈ matrixRowCode exampleC13, ∀ y ∈ matrixRowCode exampleC13, x ≠ y →
      hammingDist x y = 9) := by
  obtain ⟨hW, hdist⟩ := exampleC13_weighing_and_dist
  exact matrixRowCode_params_of_equidistant hW.zeroOneNegOne hW.row_hammingNorm_eq hdist (by decide)

/-- Explicit `26 × 13` ternary code matrix `T_{13, 9, 9}` formed by stacking `exampleC13`
and `-exampleC13`. -/
def exampleT26 : Matrix (Fin 26) (Fin 13) ℤ :=
  !![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1; 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, -1, -1, -1;
     0, 1, 1, 1, -1, -1, -1, 0, 0, 0, 1, 1, 1; 0, 1, 1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0;
     1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1; 1, 0, 1, -1, -1, 0, 1, -1, 0, 1, -1, 0, 1;
     1, 0, 1, -1, 1, -1, 0, 1, -1, 0, 1, -1, 0; 1, -1, 0, 1, 0, 1, -1, -1, 0, 1, 1, -1, 0;
     1, -1, 0, 1, 1, -1, 0, 0, 1, -1, -1, 0, 1; 1, -1, 0, 1, -1, 0, 1, 1, -1, 0, 0, 1, -1;
     1, 1, -1, 0, 0, 1, -1, 1, -1, 0, -1, 0, 1; 1, 1, -1, 0, -1, 0, 1, 0, 1, -1, 1, -1, 0;
     1, 1, -1, 0, 1, -1, 0, -1, 0, 1, 0, 1, -1; 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1;
     0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 1, 1, 1; 0, -1, -1, -1, 1, 1, 1, 0, 0, 0, -1, -1, -1;
     0, -1, -1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0; -1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1;
     -1, 0, -1, 1, 1, 0, -1, 1, 0, -1, 1, 0, -1; -1, 0, -1, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0;
     -1, 1, 0, -1, 0, -1, 1, 1, 0, -1, -1, 1, 0; -1, 1, 0, -1, -1, 1, 0, 0, -1, 1, 1, 0, -1;
     -1, 1, 0, -1, 1, 0, -1, -1, 1, 0, 0, -1, 1; -1, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, 0, -1;
     -1, -1, 1, 0, 1, 0, -1, 0, -1, 1, -1, 1, 0; -1, -1, 1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 1]

/-- Definitional unfolding of `exampleT26`. -/
theorem exampleT26_def :
    exampleT26 =
      !![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1; 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, -1, -1, -1;
         0, 1, 1, 1, -1, -1, -1, 0, 0, 0, 1, 1, 1; 0, 1, 1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0;
         1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1; 1, 0, 1, -1, -1, 0, 1, -1, 0, 1, -1, 0, 1;
         1, 0, 1, -1, 1, -1, 0, 1, -1, 0, 1, -1, 0; 1, -1, 0, 1, 0, 1, -1, -1, 0, 1, 1, -1, 0;
         1, -1, 0, 1, 1, -1, 0, 0, 1, -1, -1, 0, 1; 1, -1, 0, 1, -1, 0, 1, 1, -1, 0, 0, 1, -1;
         1, 1, -1, 0, 0, 1, -1, 1, -1, 0, -1, 0, 1; 1, 1, -1, 0, -1, 0, 1, 0, 1, -1, 1, -1, 0;
         1, 1, -1, 0, 1, -1, 0, -1, 0, 1, 0, 1, -1; 0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1;
         0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 1, 1, 1; 0, -1, -1, -1, 1, 1, 1, 0, 0, 0, -1, -1, -1;
         0, -1, -1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0; -1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1;
         -1, 0, -1, 1, 1, 0, -1, 1, 0, -1, 1, 0, -1; -1, 0, -1, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0;
         -1, 1, 0, -1, 0, -1, 1, 1, 0, -1, -1, 1, 0; -1, 1, 0, -1, -1, 1, 0, 0, -1, 1, 1, 0, -1;
         -1, 1, 0, -1, 1, 0, -1, -1, 1, 0, 0, -1, 1; -1, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, 0, -1;
         -1, -1, 1, 0, 1, 0, -1, 0, -1, 1, -1, 1, 0;
         -1, -1, 1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 1] := by
  rw [exampleT26.eq_1]

@[simp]
theorem exampleT26_apply (i : Fin 26) (j : Fin 13) :
    exampleT26 i j =
      (![![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1], ![0, 1, 1, 1, 0, 0, 0, 1, 1, 1, -1, -1, -1],
         ![0, 1, 1, 1, -1, -1, -1, 0, 0, 0, 1, 1, 1], ![0, 1, 1, 1, 1, 1, 1, -1, -1, -1, 0, 0, 0],
         ![1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1], ![1, 0, 1, -1, -1, 0, 1, -1, 0, 1, -1, 0, 1],
         ![1, 0, 1, -1, 1, -1, 0, 1, -1, 0, 1, -1, 0], ![1, -1, 0, 1, 0, 1, -1, -1, 0, 1, 1, -1, 0],
         ![1, -1, 0, 1, 1, -1, 0, 0, 1, -1, -1, 0, 1], ![1, -1, 0, 1, -1, 0, 1, 1, -1, 0, 0, 1, -1],
         ![1, 1, -1, 0, 0, 1, -1, 1, -1, 0, -1, 0, 1], ![1, 1, -1, 0, -1, 0, 1, 0, 1, -1, 1, -1, 0],
         ![1, 1, -1, 0, 1, -1, 0, -1, 0, 1, 0, 1, -1],
         ![0, 0, 0, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1],
         ![0, -1, -1, -1, 0, 0, 0, -1, -1, -1, 1, 1, 1],
         ![0, -1, -1, -1, 1, 1, 1, 0, 0, 0, -1, -1, -1],
         ![0, -1, -1, -1, -1, -1, -1, 1, 1, 1, 0, 0, 0],
         ![-1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1],
         ![-1, 0, -1, 1, 1, 0, -1, 1, 0, -1, 1, 0, -1],
         ![-1, 0, -1, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0],
         ![-1, 1, 0, -1, 0, -1, 1, 1, 0, -1, -1, 1, 0],
         ![-1, 1, 0, -1, -1, 1, 0, 0, -1, 1, 1, 0, -1],
         ![-1, 1, 0, -1, 1, 0, -1, -1, 1, 0, 0, -1, 1],
         ![-1, -1, 1, 0, 0, -1, 1, -1, 1, 0, 1, 0, -1],
         ![-1, -1, 1, 0, 1, 0, -1, 0, -1, 1, -1, 1, 0],
         ![-1, -1, 1, 0, -1, 1, 0, 1, 0, -1, 0, -1, 1]] : Fin 26 → Fin 13 → ℤ) i j := by
  rw [exampleT26_def, Matrix.of_apply]

private lemma exampleT26_top (i : Fin 13) : exampleT26 ⟨i.val, by omega⟩ = exampleC13 i := by
  funext j
  fin_cases i <;> (revert j; decide)

private lemma exampleT26_bot (i : Fin 13) :
    exampleT26 ⟨13 + i.val, by omega⟩ = (-exampleC13) i := by
  funext j
  fin_cases i <;> (revert j; decide)

/-- The row code of `exampleT26` equals `matrixRowCode exampleC13 ∪ matrixRowCode (-exampleC13)`. -/
theorem exampleT26_code_eq :
    matrixRowCode exampleT26 = matrixRowCode exampleC13 ∪ matrixRowCode (-exampleC13) := by
  ext c
  simp only [Finset.mem_union, mem_matrixRowCode_iff]
  constructor
  · rintro ⟨r, rfl⟩
    by_cases hr : r.val < 13
    · left; exact ⟨⟨r.val, hr⟩, by rw [← exampleT26_top ⟨r.val, hr⟩]⟩
    · right; refine ⟨⟨r.val - 13, by omega⟩, ?_⟩
      have heq : (⟨13 + (r.val - 13), by omega⟩ : Fin 26) = r := by ext; dsimp; omega
      rw [← exampleT26_bot ⟨r.val - 13, by omega⟩, heq]
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨⟨i.val, by omega⟩, by rw [exampleT26_top i]⟩
    · exact ⟨⟨13 + i.val, by omega⟩, by rw [exampleT26_bot i]⟩

/-- The rows of `exampleT26` form an equidistant `(13, 26, 9)` ternary code of constant weight
`9`. -/
theorem exampleT26_code_params :
    (matrixRowCode exampleT26).card = 26 ∧
    (∀ c ∈ matrixRowCode exampleT26, hammingNorm c = 9) ∧
    (∀ x ∈ matrixRowCode exampleT26, ∀ y ∈ matrixRowCode exampleT26, x ≠ y →
      hammingDist x y = 9) := by
  rw [exampleT26_code_eq]
  have hprops := weighingMatrix_double_code_props exampleC13_weighing_and_dist.1
    exampleC13_weighing_and_dist.2 (by decide) (by decide)
  simp only [or_self] at hprops
  exact ⟨hprops.1, hprops.2.1, hprops.2.2.2⟩

/-- Optimality of `exampleT26`: `A_3(13, 9, 9) = 26`. -/
theorem maxHammingConstWeightCodeCard_13_9_9 :
    TauCeti.maxHammingConstWeightCodeCard 3 13 9 9 = 26 := by
  obtain ⟨hcard, hwt, hdist⟩ := exampleT26_code_params
  have hle_lower : 26 ≤ TauCeti.maxHammingConstWeightCodeCard 3 13 9 9 := by
    calc 26 = (matrixRowCode exampleT26).card := hcard.symm
      _ ≤ TauCeti.maxHammingConstWeightCodeCard 3 13 9 9 :=
        TauCeti.card_le_maxHammingConstWeightCodeCard hwt
          (fun x hx y hy hxy ↦ (hdist x hx y hy hxy).ge)
          (Fintype.card_fin 13) (Fintype.card_fin 3)
  have hj2 := second_johnson_bound_ternary_mul (n := 13) (d := 9) (w := 9) (by decide)
  rw [show 13 - 1 = 12 by decide, show 9 - 1 = 8 by decide,
    maxHammingConstWeightCodeCard_12_9_8] at hj2
  omega

/-- Recursive `p = 3, m = 3` instance: `A_3(40, 27, 27) = 80`. -/
theorem maxHammingConstWeightCodeCard_40_27_27 :
    TauCeti.maxHammingConstWeightCodeCard 3 40 27 27 = 80 := by
  have h := familyTwo_theorem (p := 3) (m := 3) (Nat.Prime.isPrimePow (by decide))
    (by decide) (by decide)
  have h40 : (3 ^ (3 + 1) - 1) / (3 - 1) = 40 := by decide
  have h27 : 3 ^ (3 - 1) * ((3 + 3) / 2) = 27 := by decide
  have h27' : 3 ^ 3 = 27 := by decide
  rw [h40, h27, h27'] at h
  exact h

end WorkedExample

end Papers.arxiv_2109_14995
