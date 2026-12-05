module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Habibul Islam, Edgar Martínez-Moro, and Om Prakash, "Cyclic codes over a non-chain ring
R_{e,q} and their application to LCD codes", arXiv:2106.07962 (v1),
https://arxiv.org/abs/2106.07962. Original paper copyright (c) 2021 Habibul Islam, Edgar
Martínez-Moro, and Om Prakash, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2106_07962.CodeParameters

/-!
# Computable Parity-Check Matrices and Column-Rank Distance Checkers

Computable parity-check matrix construction for Gray images of CRT direct-sum cyclic codes over
$R_{e,q}$ and computable Gaussian-elimination column-independence checkers for certifying
minimum Hamming distance lower bounds and MDS status via `by decide`.

## Main declarations

- `explicitGrayGenMatrix`, `grayGeneratorMatrix_eq_explicitGrayGenMatrix`,
  `isParityCheckMatrix_submatrix_row_equiv`, `isParityCheckMatrix_grayGeneratorMatrix_of_comp`
- `shiftMatrixFromDesc`, `isParityCheckMatrix_shiftMatrixFromDesc`
- `e2RowEquiv`, `sigmaRowEquiv`, `flatGrayParityMatrix2`, `flatGrayParityMatrix`,
  `isParityCheckMatrix_flatGrayParityMatrix2`, `isParityCheckMatrix_flatGrayParityMatrix`
- `hasFullColRank`, `linearIndependent_cols_of_hasFullColRank`,
  `checkIncreasingFrom`, `checkIncreasingUpTo`, `linearIndependent_of_checkIncreasing`,
  `le_hammingMinDist_of_checkIncreasing`, `isMDS_of_checkIncreasing`
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2106_07962

/-! ### Computable Gray block matrices and parity-check reflection -/

section GrayParityReflection

/-- Computable Gray-image block matrix from component matrices $G_i$ and scaling matrix $M$,
matching `grayGeneratorMatrix α hα hroots M G` entrywise without `RingR` quotients. -/
@[expose] def explicitGrayGenMatrix {F : Type*} [Mul F] {e : ℕ}
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} {κ : Fin e → Type*}
    (G : ∀ i : Fin e, Matrix (κ i) (Fin n) F) : Matrix ((i : Fin e) × κ i) (Fin (e * n)) F :=
  Matrix.of fun ⟨i, r⟩ k ↦ let jc := (grayIndexEquiv e n).symm k; G i r jc.1 * M i jc.2

/-- Defining equation for `explicitGrayGenMatrix`. -/
theorem explicitGrayGenMatrix_def {F : Type*} [Mul F] {e : ℕ}
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} {κ : Fin e → Type*}
    (G : ∀ i : Fin e, Matrix (κ i) (Fin n) F) :
    explicitGrayGenMatrix M G = Matrix.of fun ⟨i, r⟩ k ↦
      let jc := (grayIndexEquiv e n).symm k; G i r jc.1 * M i jc.2 := (rfl)

/-- Entry evaluation of `explicitGrayGenMatrix`. -/
@[simp]
theorem explicitGrayGenMatrix_apply {F : Type*} [Mul F] {e : ℕ}
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} {κ : Fin e → Type*}
    (G : ∀ i : Fin e, Matrix (κ i) (Fin n) F) (i : Fin e) (r : κ i) (k : Fin (e * n)) :
    explicitGrayGenMatrix M G ⟨i, r⟩ k =
      let jc := (grayIndexEquiv e n).symm k; G i r jc.1 * M i jc.2 := (rfl)

/-- Block-coordinate evaluation of `explicitGrayGenMatrix`. -/
theorem explicitGrayGenMatrix_apply_grayIndexEquiv {F : Type*} [Mul F] {e : ℕ}
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} {κ : Fin e → Type*}
    (G : ∀ i : Fin e, Matrix (κ i) (Fin n) F) (i : Fin e) (r : κ i) (j : Fin n) (c : Fin e) :
    explicitGrayGenMatrix M G ⟨i, r⟩ (grayIndexEquiv e n (j, c)) = G i r j * M i c := by
  rw [explicitGrayGenMatrix_apply, (grayIndexEquiv e n).symm_apply_apply]

/-- `grayGeneratorMatrix` equals the computable `explicitGrayGenMatrix`. -/
theorem grayGeneratorMatrix_eq_explicitGrayGenMatrix {F : Type*} [Field F] {e : ℕ} [NeZero e]
    (α : Fin e → F) (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} {κ : Fin e → Type*}
    (G : ∀ i : Fin e, Matrix (κ i) (Fin n) F) :
    grayGeneratorMatrix α hα hroots M G = explicitGrayGenMatrix M G := by
  ext ⟨i, r⟩ k
  obtain ⟨⟨j, c⟩, rfl⟩ := (grayIndexEquiv e n).surjective k
  rw [explicitGrayGenMatrix_apply_grayIndexEquiv]
  change grayMap α hα hroots M n
    (fun j' ↦ algebraMap F (RingR F e) (G i r j') * crtIdempotent α i)
    (grayIndexEquiv e n (j, c)) = G i r j * M i c
  rw [grayMap_apply_grayIndexEquiv, grayMapSingle_def, Matrix.vecMul_apply, dotProduct]
  exact (Finset.sum_eq_single i (fun _ _ h ↦ by simp [h.symm])
    (fun h ↦ absurd (Finset.mem_univ i) h)).trans (by simp)

/-- Reindexing rows of a parity-check matrix by an equivalence preserves `IsParityCheckMatrix`. -/
theorem isParityCheckMatrix_submatrix_row_equiv {F ι ρ ρ' : Type*} [Field F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {H : Matrix ρ ι F} (σ : ρ' ≃ ρ) (hH : C.IsParityCheckMatrix H) :
    C.IsParityCheckMatrix (H.submatrix σ id) := by
  rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem] at hH ⊢
  refine fun x ↦ (hH x).trans ⟨fun hx ↦ funext fun r' ↦ ?_, fun hx ↦ funext fun r ↦ ?_⟩
  · change (H *ᵥ x) (σ r') = 0; rw [hx]; rfl
  · have hr := congrFun hx (σ.symm r)
    change (H *ᵥ x) (σ (σ.symm r)) = 0 at hr; rwa [σ.apply_symm_apply] at hr

/-- When $M M^T = \gamma I_e$ ($\gamma \neq 0$) and each $H_i$ is a parity-check matrix for
$\mathcal{C}_i$, `explicitGrayGenMatrix M H_comp` is a parity-check matrix for
$\varphi(\bigoplus_{i=1}^e \mu_i \mathcal{C}_i)$. -/
theorem isParityCheckMatrix_grayGeneratorMatrix_of_comp {F : Type*} [Field F] {e : ℕ} [NeZero e]
    (α : Fin e → F) (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    {M : Matrix (Fin e) (Fin e) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) {n : ℕ}
    (comp : Fin e → TauCeti.LinearCode F (Fin n)) {κ : Fin e → Type*}
    (H_comp : ∀ i : Fin e, Matrix (κ i) (Fin n) F)
    (hH : ∀ i : Fin e, (comp i).IsParityCheckMatrix (H_comp i)) :
    (grayImage α hα hroots M (directSumRingCode α hα hroots comp)).IsParityCheckMatrix
      (explicitGrayGenMatrix M H_comp) := by
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul hγ hM
  rw [TauCeti.LinearCode.isParityCheckMatrix_iff_mem]
  intro w
  obtain ⟨v, rfl⟩ := (grayMap_bijective α hα hroots hunit n).surjective w
  let s : Fin e → Fin n → F := fun i j ↦ ringRCrtEquiv α hα hroots (v j) i
  have hmul (i : Fin e) (r : κ i) :
      (explicitGrayGenMatrix M H_comp *ᵥ grayMap α hα hroots M n v) ⟨i, r⟩ =
        γ * (H_comp i *ᵥ s i) r := by
    rw [Matrix.mulVec_apply, dotProduct, ← Equiv.sum_comp (grayIndexEquiv e n),
      Fintype.sum_prod_type]
    have hsum_j (j : Fin n) :
        (∑ c : Fin e, (explicitGrayGenMatrix M H_comp).row ⟨i, r⟩ (grayIndexEquiv e n (j, c)) *
          grayMap α hα hroots M n v (grayIndexEquiv e n (j, c))) =
          H_comp i r j * (γ * s i j) := by
      calc ∑ c : Fin e, (explicitGrayGenMatrix M H_comp).row ⟨i, r⟩ (grayIndexEquiv e n (j, c)) *
            grayMap α hα hroots M n v (grayIndexEquiv e n (j, c))
          = ∑ c : Fin e, H_comp i r j * ∑ i' : Fin e, s i' j * (M i c * M i' c) :=
            Finset.sum_congr rfl fun c _ ↦ by
              rw [Matrix.row_apply, explicitGrayGenMatrix_apply_grayIndexEquiv,
                grayMap_apply_grayIndexEquiv, grayMapSingle_def, Matrix.vecMul_apply, dotProduct,
                Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun i' _ ↦ by
                change (H_comp i r j * M i c) * (s i' j * M i' c) = _; ring
        _ = H_comp i r j * ∑ i' : Fin e, s i' j * (M * Mᵀ) i i' := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            refine congrArg (H_comp i r j * ·) (Finset.sum_congr rfl fun i' _ ↦ ?_)
            rw [← Finset.mul_sum, Matrix.mul_apply]; simp [Matrix.transpose_apply]
        _ = H_comp i r j * (γ * s i j) := by
            rw [hM, Finset.sum_eq_single i (fun _ _ h ↦ by simp [Matrix.smul_apply, h.symm])
              (fun h ↦ absurd (Finset.mem_univ i) h)]
            simp [Matrix.smul_apply, mul_comm]
    simp_rw [hsum_j, mul_left_comm (H_comp i r _), ← Finset.mul_sum]; rfl
  rw [mem_grayImage]
  refine ⟨fun ⟨v', hv', hv_eq⟩ ↦ ?_, fun hmul0 ↦ ⟨v, (mem_directSumRingCode _ _ _ _ _).mpr
    fun i ↦ ((TauCeti.LinearCode.isParityCheckMatrix_iff_mem).mp (hH i) (s i)).mpr
      (funext fun r ↦ ?_), rfl⟩⟩
  · obtain rfl := (grayMap_bijective α hα hroots hunit n).injective hv_eq
    rw [mem_directSumRingCode] at hv'; ext ⟨i, r⟩
    simp [hmul i r, ((TauCeti.LinearCode.isParityCheckMatrix_iff_mem).mp (hH i) (s i)).mp (hv' i)]
  · have hr := congrFun hmul0 ⟨i, r⟩; rw [hmul i r, Pi.zero_apply, mul_eq_zero] at hr
    exact hr.resolve_left hγ

end GrayParityReflection

/-! ### Computable cyclic parity-check matrices from decreasing coefficient lists -/

section CyclicShiftParity

/-- Computable $d \times n$ cyclic shift matrix whose $r$-th row represents $x^r p(x)$ where
$p = \mathrm{polyFromDesc}\ L$. -/
@[expose] def shiftMatrixFromDesc {F : Type*} [Ring F] (n d : ℕ) (L : List F) :
    Matrix (Fin d) (Fin n) F :=
  Matrix.of fun (r : Fin d) (j : Fin n) ↦
    if (j : ℕ) < (r : ℕ) then 0 else (L.reverse[(j : ℕ) - (r : ℕ)]?).getD 0

/-- Defining equation for `shiftMatrixFromDesc`. -/
theorem shiftMatrixFromDesc_def {F : Type*} [Ring F] (n d : ℕ) (L : List F) :
    shiftMatrixFromDesc n d L = Matrix.of fun (r : Fin d) (j : Fin n) ↦
      if (j : ℕ) < (r : ℕ) then 0 else (L.reverse[(j : ℕ) - (r : ℕ)]?).getD 0 := (rfl)

/-- Entry evaluation of `shiftMatrixFromDesc`. -/
@[simp]
theorem shiftMatrixFromDesc_apply {F : Type*} [Ring F] (n d : ℕ) (L : List F)
    (r : Fin d) (j : Fin n) :
    shiftMatrixFromDesc n d L r j =
      if (j : ℕ) < (r : ℕ) then 0 else (L.reverse[(j : ℕ) - (r : ℕ)]?).getD 0 := (rfl)

/-- Soundness of `shiftMatrixFromDesc`: when $g h = x^n - 1$ and $h^* = \mathrm{polyFromDesc}\ L$,
`shiftMatrixFromDesc n g.natDegree L` is a parity-check matrix for $\langle g \rangle$. -/
theorem isParityCheckMatrix_shiftMatrixFromDesc {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {g h : F[X]} (hgh : g * h = X ^ n - 1) {L : List F} (hL : h.reverse = polyFromDesc L) :
    (TauCeti.cyclicCodeOfGenPoly n g).IsParityCheckMatrix
      (shiftMatrixFromDesc n g.natDegree L) := by
  classical
  rw [TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
    TauCeti.euclideanDual_cyclicCodeOfGenPoly_of_mul_eq (by rw [mul_comm, hgh]),
    TauCeti.LinearCode.isGeneratorMatrix_def]
  set H : Matrix (Fin g.natDegree) (Fin n) F := shiftMatrixFromDesc n g.natDegree L
  have hh_dvd : h ∣ X ^ n - 1 := ⟨g, by rw [mul_comm, hgh]⟩
  have hg0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one ⟨h, hgh.symm⟩
  have hh0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hh_dvd
  have hrev_dvd := TauCeti.reverse_dvd_X_pow_sub_one (by rw [mul_comm, hgh])
  have hrev0 := TauCeti.ne_zero_of_dvd_X_pow_sub_one hrev_dvd
  have hdeg_rev := TauCeti.natDegree_reverse_of_dvd_X_pow_sub_one hh_dvd
  have hdeg_sum : g.natDegree + h.natDegree = n := by
    rw [← natDegree_mul hg0 hh0, hgh, ← C_1, natDegree_X_pow_sub_C]
  have hrow (r : Fin g.natDegree) :
      H.row r = TauCeti.polyToCodeword n (X ^ (r : ℕ) * h.reverse) := by
    ext j; change shiftMatrixFromDesc n g.natDegree L r j = _
    rw [shiftMatrixFromDesc_apply, TauCeti.polyToCodeword_apply, coeff_X_pow_mul', hL,
      coeff_polyFromDesc]; split_ifs <;> first | omega | rfl
  have hle : H.generatedBy ≤ TauCeti.cyclicCodeOfGenPoly n h.reverse := by
    rw [Matrix.generatedBy_le_iff]
    refine fun r ↦ hrow r ▸ TauCeti.polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt ?_
      (dvd_mul_left _ _)
    rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero (r : ℕ) Polynomial.X_ne_zero) hrev0),
      natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hrev0, natDegree_X_pow, hdeg_rev,
      Nat.cast_lt]; omega
  have hli : LinearIndependent F H.row := by
    rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hne; push Not at hne
    let S : Finset (Fin g.natDegree) := univ.filter fun r ↦ c r ≠ 0
    have hSne : S.Nonempty := let ⟨r, hr⟩ := hne; ⟨r, mem_filter.mpr ⟨mem_univ r, hr⟩⟩
    set r₀ : Fin g.natDegree := S.max' hSne
    have hr0_lt : (r₀ : ℕ) < g.natDegree := r₀.2
    let j₀ : Fin n := ⟨(r₀ : ℕ) + h.reverse.natDegree, by omega⟩
    have hj0_val : (j₀ : ℕ) = (r₀ : ℕ) + h.reverse.natDegree := rfl
    have heval := congrFun hc j₀
    rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single r₀] at heval
    · have hj0 : H.row r₀ j₀ = h.reverse.leadingCoeff := by
        rw [hrow r₀, TauCeti.polyToCodeword_apply, coeff_X_pow_mul',
          ite_eq_left_iff.mpr (by omega), hj0_val, Nat.add_sub_cancel_left]; exact coeff_natDegree
      rw [Pi.smul_apply, smul_eq_mul, hj0, mul_eq_zero] at heval
      exact heval.elim (mem_filter.mp (max'_mem S hSne)).2 (leadingCoeff_ne_zero.mpr hrev0)
    · intro r _ hr_ne
      rcases lt_or_gt_of_ne hr_ne with hr_lt | hr_gt
      · have hr_lt_n : (r : ℕ) < (r₀ : ℕ) := hr_lt
        have hr_row : H.row r j₀ = 0 := by
          rw [hrow r, TauCeti.polyToCodeword_apply, coeff_X_pow_mul',
            ite_eq_left_iff.mpr (by omega)]
          exact coeff_eq_zero_of_natDegree_lt (by omega)
        rw [Pi.smul_apply, smul_eq_mul, hr_row, mul_zero]
      · simp [by_contra fun hcr ↦ not_le_of_gt hr_gt
          (le_max' S r (mem_filter.mpr ⟨mem_univ r, hcr⟩))]
    · exact fun hmem ↦ absurd (mem_univ r₀) hmem
  have hfin : Module.finrank F H.generatedBy =
      Module.finrank F (TauCeti.cyclicCodeOfGenPoly n h.reverse) := by
    rw [Module.finrank_eq_card_basis ((Matrix.isGeneratorMatrix_generatedBy H).basis hli),
      Fintype.card_fin, TauCeti.finrank_cyclicCodeOfGenPoly hrev_dvd, hdeg_rev]; omega
  exact Submodule.eq_of_le_of_finrank_eq hle hfin

end CyclicShiftParity

/-! ### Flattening `Sigma` rows to `Fin R` -/

section FlatParityMatrix

/-- Computable row equivalence flattening two blocks of sizes `d₀` and `d₁`. -/
@[expose] def e2RowEquiv (d₀ d₁ : ℕ) : Fin (d₀ + d₁) ≃ (i : Fin 2) × Fin (![d₀, d₁] i) where
  toFun := Fin.addCases (fun i ↦ ⟨0, i⟩) (fun j ↦ ⟨1, j⟩)
  invFun
    | ⟨⟨0, _⟩, i⟩ => Fin.castAdd d₁ i
    | ⟨⟨1, _⟩, j⟩ => Fin.natAdd d₀ j
    | ⟨⟨_ + 2, h⟩, _⟩ => False.elim (by omega)
  left_inv k := by by_cases hk : (k : ℕ) < d₀ <;> simp [Fin.addCases, hk]
  right_inv p := by
    rcases p with ⟨i, r⟩
    fin_cases i <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at r ⊢ <;>
      simp [Fin.addCases]

/-- Computable general row equivalence flattening `(i : Fin e) × Fin (d i)` to
`Fin (∑ i : Fin e, d i)`. -/
@[expose] def sigmaRowEquiv {e : ℕ} (d : Fin e → ℕ) :
    Fin (∑ i : Fin e, d i) ≃ (i : Fin e) × Fin (d i) := finSigmaFinEquiv.symm

/-- Defining equation for `sigmaRowEquiv`. -/
theorem sigmaRowEquiv_def {e : ℕ} (d : Fin e → ℕ) :
    sigmaRowEquiv d = finSigmaFinEquiv.symm := (rfl)

/-- Flattened parity-check matrix for $e = 2$ Gray images with component parity matrices
$H_0, H_1$. -/
@[expose] def flatGrayParityMatrix2 {F : Type*} [Mul F] (M : Matrix (Fin 2) (Fin 2) F)
    {n d₀ d₁ : ℕ} (H₀ : Matrix (Fin d₀) (Fin n) F) (H₁ : Matrix (Fin d₁) (Fin n) F) :
    Matrix (Fin (d₀ + d₁)) (Fin (2 * n)) F :=
  (explicitGrayGenMatrix M fun i : Fin 2 ↦ match i with
    | ⟨0, _⟩ => H₀ | ⟨1, _⟩ => H₁ | ⟨_ + 2, h⟩ => False.elim (by omega)).submatrix
      (e2RowEquiv d₀ d₁) id

/-- Defining equation for `flatGrayParityMatrix2`. -/
theorem flatGrayParityMatrix2_def {F : Type*} [Mul F] (M : Matrix (Fin 2) (Fin 2) F)
    {n d₀ d₁ : ℕ} (H₀ : Matrix (Fin d₀) (Fin n) F) (H₁ : Matrix (Fin d₁) (Fin n) F) :
    flatGrayParityMatrix2 M H₀ H₁ =
      (explicitGrayGenMatrix M fun i : Fin 2 ↦ match i with
        | ⟨0, _⟩ => H₀ | ⟨1, _⟩ => H₁ | ⟨_ + 2, h⟩ => False.elim (by omega)).submatrix
          (e2RowEquiv d₀ d₁) id := (rfl)

/-- Flattened parity-check matrix for general-$e$ Gray images with component parity matrices
`H_comp`. -/
@[expose] def flatGrayParityMatrix {F : Type*} [Mul F] {e : ℕ}
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} {d : Fin e → ℕ}
    (H_comp : ∀ i : Fin e, Matrix (Fin (d i)) (Fin n) F) :
    Matrix (Fin (∑ i : Fin e, d i)) (Fin (e * n)) F :=
  (explicitGrayGenMatrix M H_comp).submatrix (sigmaRowEquiv d) id

/-- Defining equation for `flatGrayParityMatrix`. -/
theorem flatGrayParityMatrix_def {F : Type*} [Mul F] {e : ℕ}
    (M : Matrix (Fin e) (Fin e) F) {n : ℕ} {d : Fin e → ℕ}
    (H_comp : ∀ i : Fin e, Matrix (Fin (d i)) (Fin n) F) :
    flatGrayParityMatrix M H_comp =
      (explicitGrayGenMatrix M H_comp).submatrix (sigmaRowEquiv d) id := (rfl)

/-- `flatGrayParityMatrix2 M H₀ H₁` is a parity-check matrix for the $e = 2$ Gray image of
$\mu_0 C_0 \oplus \mu_1 C_1$ whenever $H_0, H_1$ are parity-check matrices of $C_0, C_1$. -/
theorem isParityCheckMatrix_flatGrayParityMatrix2 {F : Type*} [Field F]
    (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) F)) {n d₀ d₁ : ℕ}
    {C₀ C₁ : TauCeti.LinearCode F (Fin n)} {H₀ : Matrix (Fin d₀) (Fin n) F}
    {H₁ : Matrix (Fin d₁) (Fin n) F}
    (hH₀ : C₀.IsParityCheckMatrix H₀) (hH₁ : C₁.IsParityCheckMatrix H₁) :
    (grayImage α hα hroots M (directSumRingCode α hα hroots ![C₀, C₁])).IsParityCheckMatrix
      (flatGrayParityMatrix2 M H₀ H₁) :=
  flatGrayParityMatrix2_def M H₀ H₁ ▸ isParityCheckMatrix_submatrix_row_equiv (e2RowEquiv d₀ d₁)
    (isParityCheckMatrix_grayGeneratorMatrix_of_comp α hα hroots hγ hM ![C₀, C₁]
      (κ := fun i ↦ Fin (![d₀, d₁] i))
      (fun i ↦ match i with | ⟨0, _⟩ => H₀ | ⟨1, _⟩ => H₁ | ⟨_ + 2, h⟩ => False.elim (by omega))
      fun i ↦ by fin_cases i <;> assumption)

/-- `flatGrayParityMatrix M H_comp` is a parity-check matrix for the Gray image of
$\bigoplus_{i=1}^e \mu_i \mathcal{C}_i$ whenever each $H_i$ is a parity-check matrix of
$\mathcal{C}_i$. -/
theorem isParityCheckMatrix_flatGrayParityMatrix {F : Type*} [Field F] {e : ℕ} [NeZero e]
    (α : Fin e → F) (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    {M : Matrix (Fin e) (Fin e) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) {n : ℕ} {d : Fin e → ℕ}
    (comp : Fin e → TauCeti.LinearCode F (Fin n))
    (H_comp : ∀ i : Fin e, Matrix (Fin (d i)) (Fin n) F)
    (hH : ∀ i : Fin e, (comp i).IsParityCheckMatrix (H_comp i)) :
    (grayImage α hα hroots M (directSumRingCode α hα hroots comp)).IsParityCheckMatrix
      (flatGrayParityMatrix M H_comp) :=
  flatGrayParityMatrix_def M H_comp ▸ isParityCheckMatrix_submatrix_row_equiv (sigmaRowEquiv d)
    (isParityCheckMatrix_grayGeneratorMatrix_of_comp α hα hroots hγ hM comp H_comp hH)

end FlatParityMatrix

/-! ### Computable Gaussian elimination column-rank checker -/

section GaussianColumnRank

/-- Fraction-free row elimination step using pivot entry `p ≠ 0` and tail `r0`. -/
@[expose] def elimRow {F : Type*} [Field F] (p : F) (r0 : List F) : List F → List F
  | [] => []
  | a :: rest => List.zipWith (fun x y ↦ p * x - a * y) rest r0

/-- Fraction-free Gaussian column-elimination step on a row-major `List (List F)`. -/
@[expose] def colElimList {F : Type*} [Field F] [DecidableEq F] :
    List (List F) → Option (List (List F))
  | [] => none
  | [] :: _ => none
  | (a :: rest) :: rows =>
    if a = 0 then (colElimList rows).map (rest :: ·)
    else some (rows.map (elimRow a rest))

/-- Computable Boolean checker certifying full column rank on a row-major `List (List F)` with `m`
columns. -/
@[expose] def hasFullColRankList {F : Type*} [Field F] [DecidableEq F] :
    ℕ → List (List F) → Bool
  | 0, _ => true
  | m + 1, mat =>
    match colElimList mat with
    | none => false
    | some mat' => hasFullColRankList m mat'

/-- Transpose a list of columns of length `r` into `r` rows. -/
@[expose] def transposeCols {F : Type*} [Zero F] : ℕ → List (List F) → List (List F)
  | 0, _ => []
  | r + 1, cols => cols.map (·.headD 0) :: transposeCols r (cols.map List.tail)

/-- Recursive Boolean checker certifying full column rank of an $r \times m$ matrix via
fraction-free `hasFullColRankList`. -/
@[expose] def hasFullColRank {F : Type*} [Field F] [DecidableEq F] {r m : ℕ}
    (A : Fin r → Fin m → F) : Bool :=
  match m, r, A with
  | 0, _, _ => true
  | _ + 1, 0, _ => false
  | m' + 1, r' + 1, A =>
    hasFullColRankList (m' + 1)
      (List.ofFn fun i : Fin (r' + 1) ↦ List.ofFn fun j : Fin (m' + 1) ↦ A i j)

/-- Base case of `hasFullColRank` for zero columns. -/
@[simp] theorem hasFullColRank_zero_right {F : Type*} [Field F] [DecidableEq F] {r : ℕ}
    (A : Fin r → Fin 0 → F) : hasFullColRank A = true := by rw [hasFullColRank]

/-- Base case of `hasFullColRank` for zero rows and positive columns. -/
@[simp] theorem hasFullColRank_zero_left {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (A : Fin 0 → Fin (m + 1) → F) : hasFullColRank A = false := by rw [hasFullColRank]

private lemma getD_elimRow {F : Type*} [Field F] (p : F) (r0 : List F) (a : F) (rest : List F)
    {m : ℕ} (hr0 : r0.length = m) (hrest : rest.length = m) (j : Fin m) :
    (elimRow p r0 (a :: rest)).getD j.1 0 = p * rest.getD j.1 0 - a * r0.getD j.1 0 := by
  have h1 : j.1 < (List.zipWith (fun x y ↦ p * x - a * y) rest r0).length := by
    rw [List.length_zipWith, hrest, hr0, min_self]; exact j.2
  simp only [elimRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem (by omega : j.1 < rest.length),
    List.getElem?_eq_getElem (by omega : j.1 < r0.length), Option.getD_some, List.getElem_zipWith]

private lemma colElimList_spec {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (mat mat' : List (List F)) (hlen : ∀ row ∈ mat, row.length = m + 1)
    (hcol : colElimList mat = some mat') :
    (∀ row' ∈ mat', row'.length = m) ∧ ∀ (c : Fin (m + 1) → F),
      (∀ row ∈ mat, (∑ j : Fin (m + 1), c j * row.getD j.1 0) = 0) →
      (∀ row' ∈ mat', (∑ j : Fin m, c j.succ * row'.getD j.1 0) = 0) ∧
        ((∀ j : Fin m, c j.succ = 0) → c 0 = 0) := by
  induction mat generalizing mat' with
  | nil => simp [colElimList] at hcol
  | cons row rows ih =>
    rcases row with _ | ⟨a, rest⟩
    · exact absurd (hlen [] (by simp)) (by simp)
    · have hrest : rest.length = m := by simpa using hlen (a :: rest) (by simp)
      have hrows : ∀ r' ∈ rows, r'.length = m + 1 := fun r' hr' ↦ hlen r' (by simp [hr'])
      dsimp only [colElimList] at hcol
      split_ifs at hcol with ha0
      · rcases hsub : colElimList rows with _ | rows'
        · simp [hsub] at hcol
        · simp only [hsub, Option.map_some, Option.some.injEq] at hcol; subst hcol
          obtain ⟨ih_len, ih_spec⟩ := ih rows' hrows hsub
          refine ⟨List.forall_mem_cons.mpr ⟨hrest, ih_len⟩, fun c hc ↦ ?_⟩
          obtain ⟨ih_eq, ih_c0⟩ := ih_spec c fun r' hr' ↦ hc r' (by simp [hr'])
          refine ⟨List.forall_mem_cons.mpr ⟨?_, ih_eq⟩, ih_c0⟩
          have hhead := hc (a :: rest) (by simp); rw [Fin.sum_univ_succ] at hhead
          simpa [ha0] using hhead
      · simp only [Option.some.injEq] at hcol; subst hcol
        have hmem {r₀ : List F} (hr₀ : r₀ ∈ rows) :
            ∃ b rest₀, r₀ = b :: rest₀ ∧ rest₀.length = m := match r₀, hrows r₀ hr₀ with
          | b :: rest₀, h => ⟨b, rest₀, rfl, by simpa using h⟩
        refine ⟨List.forall_mem_map.mpr fun r₀ hr₀ ↦ ?_, fun c hc ↦ ?_⟩
        · obtain ⟨_, rest₀, rfl, h0⟩ := hmem hr₀; simp [elimRow, h0, hrest]
        · have htail (x : F) (xs : List F) (hx : (x :: xs) ∈ (a :: rest) :: rows) :
              (∑ j : Fin m, c j.succ * xs.getD j.1 0) = -(c 0 * x) := by
            have h := hc (x :: xs) hx; rw [Fin.sum_univ_succ] at h
            exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; simpa using h)
          refine ⟨List.forall_mem_map.mpr fun r₀ hr₀ ↦ ?_, fun hs ↦ ?_⟩
          · obtain ⟨b, rest₀, rfl, h0⟩ := hmem hr₀
            simp_rw [getD_elimRow a rest b rest₀ hrest h0, mul_sub, Finset.sum_sub_distrib,
              mul_left_comm (c _), ← Finset.mul_sum, htail b rest₀ (by simp [hr₀]),
              htail a rest (by simp)]; ring
          · have h0 := hc (a :: rest) (by simp); rw [Fin.sum_univ_succ] at h0
            exact (mul_eq_zero.mp (by simpa [hs] using h0)).resolve_right ha0

private lemma linearIndependent_of_hasFullColRankList {F : Type*} [Field F] [DecidableEq F] :
    ∀ (m : ℕ) (mat : List (List F)),
      (∀ row ∈ mat, row.length = m) → hasFullColRankList m mat = true →
      ∀ c : Fin m → F, (∀ row ∈ mat, (∑ j : Fin m, c j * row.getD j.1 0) = 0) →
        ∀ j : Fin m, c j = 0
  | 0, _, _, _, _, _ => fun j ↦ Fin.elim0 j
  | m + 1, mat, hlen, hcheck, c, hc => by
    rw [hasFullColRankList] at hcheck
    rcases hcol : colElimList mat with _ | mat'
    · simp [hcol] at hcheck
    · simp only [hcol] at hcheck
      obtain ⟨hlen', hspec⟩ := colElimList_spec mat mat' hlen hcol
      obtain ⟨hc', hc0⟩ := hspec c hc
      have hs := linearIndependent_of_hasFullColRankList m mat' hlen' hcheck (c ∘ Fin.succ) hc'
      exact Fin.cases (hc0 hs) hs

private lemma linearIndependent_cols_of_mat {F : Type*} [Field F] [DecidableEq F] {r m : ℕ}
    (A : Fin r → Fin m → F) (mat : List (List F)) (hlen : ∀ row ∈ mat, row.length = m)
    (hmat : mat.length = r)
    (hent : ∀ (i : Fin r) (j : Fin m), (mat.getD i.1 []).getD j.1 0 = A i j)
    (hcheck : hasFullColRankList m mat = true) :
    LinearIndependent F (fun j : Fin m ↦ fun i : Fin r ↦ A i j) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  refine linearIndependent_of_hasFullColRankList m mat hlen hcheck c fun row hrow ↦ ?_
  obtain ⟨k, hk, hrow_eq⟩ := List.mem_iff_getElem.mp hrow; subst hrow_eq
  have hi := congrFun hc ⟨k, hmat ▸ hk⟩; rw [Finset.sum_apply, Pi.zero_apply] at hi
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hi
  rw [show mat[k] = mat.getD k [] from by simp [List.getD_eq_getElem?_getD, hk],
    hent ⟨k, hmat ▸ hk⟩ j, Pi.smul_apply, smul_eq_mul]

/-- **Soundness of `hasFullColRank`**: if `hasFullColRank A = true`, the columns of `A` are
linearly independent over `F`. -/
theorem linearIndependent_cols_of_hasFullColRank {F : Type*} [Field F] [DecidableEq F] :
    ∀ {r m : ℕ} (A : Fin r → Fin m → F),
      hasFullColRank A = true → LinearIndependent F (fun j : Fin m ↦ fun i : Fin r ↦ A i j)
  | _, 0, _, _ => linearIndependent_empty_type
  | 0, _ + 1, A, h => by rw [hasFullColRank_zero_left] at h; exact absurd h Bool.false_ne_true
  | r + 1, m + 1, A, h => by
    rw [hasFullColRank] at h
    let mat := List.ofFn fun i : Fin (r + 1) ↦ List.ofFn fun j : Fin (m + 1) ↦ A i j
    refine linearIndependent_cols_of_mat A mat
      (fun row hr ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr; exact List.length_ofFn)
      List.length_ofFn (fun i j ↦ ?_) h
    rw [List.getD_eq_getElem?_getD (l := mat),
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2), Option.getD_some,
      List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.2), Option.getD_some,
      List.getElem_ofFn]

private lemma getD_transposeCols {F : Type*} [Zero F] :
    ∀ (r : ℕ) (cols : List (List F)) (i : Fin r) (j : Fin cols.length),
      ((transposeCols r cols).getD i.1 []).getD j.1 0 = (cols[j.1]).getD i.1 0
  | 0, _, i, _ => Fin.elim0 i
  | _ + 1, cols, ⟨0, _⟩, j => by
    simp [transposeCols, List.getD_eq_getElem?_getD]; cases cols[j.1] <;> rfl
  | r + 1, cols, ⟨i' + 1, hi⟩, j => by
    have hih := getD_transposeCols r (cols.map List.tail) ⟨i', by omega⟩ ⟨j.1, by simp⟩
    rw [transposeCols, List.getD_cons_succ, hih, List.getElem_map]; cases cols[j.1] <;> rfl

private lemma transposeCols_length {F : Type*} [Zero F] :
    ∀ (r : ℕ) (cols : List (List F)), (transposeCols r cols).length = r
  | 0, _ => rfl
  | r + 1, cols => by simp [transposeCols, transposeCols_length r]

private lemma transposeCols_row_length {F : Type*} [Zero F] :
    ∀ (r : ℕ) (cols : List (List F)) (row : List F),
      row ∈ transposeCols r cols → row.length = cols.length
  | 0, _, _, h => by simp [transposeCols] at h
  | r + 1, cols, row, h => (List.mem_cons.mp h).elim (fun hr ↦ by simp [hr])
    fun h' ↦ by simpa using transposeCols_row_length r (cols.map List.tail) row h'

/-- Structural list-based subset rank checker scanning `cols` for all `need`-subsets appended to
`accCols`. -/
@[expose] def checkIncreasingList {F : Type*} [Field F] [DecidableEq F]
    (r m : ℕ) : ℕ → ℕ → List (List F) → List (List F) → Bool
  | 0, _, _, accCols => hasFullColRankList m (transposeCols r accCols)
  | _ + 1, _, [], _ => true
  | need + 1, remLen, col :: rest, accCols =>
    if remLen < need + 1 then true
    else
      checkIncreasingList r m need (remLen - 1) rest (col :: accCols) &&
        checkIncreasingList r m (need + 1) (remLen - 1) rest accCols

/-- Computable recursive checker verifying that every strictly increasing `m`-tuple of columns
(starting from `start` with accumulated prefix `acc`) of `H` has full column rank `m`. -/
@[expose] def checkIncreasingFrom {F : Type*} [Field F] [DecidableEq F] {r N : ℕ}
    (H : Matrix (Fin r) (Fin N) F) (m : ℕ) (start : ℕ) (acc : List (Fin N)) : Bool :=
  if m < acc.length then true
  else
    let Hcols := (List.finRange N).map fun k ↦ List.ofFn fun i : Fin r ↦ H i k
    let accCols := acc.map fun k ↦ List.ofFn fun i : Fin r ↦ H i k
    checkIncreasingList r m (m - acc.length) (N - start) (Hcols.drop start) accCols

/-- Check that every `< d`-element subset of columns of `H` is linearly independent. -/
@[expose] def checkIncreasingUpTo {F : Type*} [Field F] [DecidableEq F] {r N : ℕ}
    (H : Matrix (Fin r) (Fin N) F) (d : ℕ) : Bool :=
  let Hcols := (List.finRange N).map fun k ↦ List.ofFn fun i : Fin r ↦ H i k
  (List.range d).all fun m ↦ checkIncreasingList r m m N Hcols []

private lemma getD_append_eq {α : Type*} (l₁ l₂ : List α) (d : α) (k : ℕ) :
    (l₁ ++ l₂).getD k d = if k < l₁.length then l₁.getD k d else l₂.getD (k - l₁.length) d := by
  simp only [List.getD_eq_getElem?_getD]; split_ifs with h
  exacts [congrArg (·.getD d) (List.getElem?_append_left h),
    congrArg (·.getD d) (List.getElem?_append_right (Nat.le_of_not_lt h))]

private def insIdx (a j : ℕ) : ℕ := if j < a then j + 1 else if j = a then 0 else j

private lemma insIdx_lt {a b j : ℕ} (hj : j < a + (b + 1)) : insIdx a j < (a + 1) + b := by
  dsimp [insIdx]; split_ifs <;> omega

private lemma insIdx_inj {a : ℕ} : Function.Injective (insIdx a) := fun _ _ h ↦ by
  dsimp [insIdx] at h; split_ifs at h <;> omega

private lemma linearIndependent_of_checkIncreasingList {F : Type*} [Field F] [DecidableEq F]
    (r m : ℕ) :
    ∀ (cols : List (List F)) (need remLen : ℕ) (accCols : List (List F)),
      remLen = cols.length → accCols.length + need = m →
      checkIncreasingList r m need remLen cols accCols = true →
      ∀ (sub : List (List F)), sub.Sublist cols → sub.length = need →
        LinearIndependent F (fun j : Fin (accCols.length + sub.length) ↦
          fun i : Fin r ↦ ((accCols ++ sub).getD j.1 []).getD i.1 0)
  | _, 0, _, accCols, _, hlen_sum, hcheck, sub, _, hsub_len => by
    obtain rfl : sub = [] := List.eq_nil_of_length_eq_zero hsub_len
    obtain rfl : accCols.length = m := by omega
    rw [checkIncreasingList] at hcheck
    refine linearIndependent_cols_of_mat _ (transposeCols r accCols)
      (transposeCols_row_length r accCols) (transposeCols_length r accCols) (fun i j ↦ ?_) hcheck
    rw [List.append_nil, List.getD_eq_getElem?_getD (l := accCols),
      List.getElem?_eq_getElem (by simp), Option.getD_some]
    exact getD_transposeCols r accCols i j
  | [], _ + 1, _, _, _, _, _, _, hsub, hsub_len => by
    obtain rfl := List.sublist_nil.mp hsub; simp at hsub_len
  | col :: rest, need + 1, remLen, accCols, hrem, hlen_sum, hcheck, sub, hsub, hsub_len => by
    rw [checkIncreasingList] at hcheck; split_ifs at hcheck with hlt
    · have hle := hsub.length_le; rw [hrem] at hlt; omega
    · rw [Bool.and_eq_true] at hcheck
      rcases List.sublist_cons_iff.mp hsub with hsub' | ⟨sub', rfl, hsub'⟩
      · exact linearIndependent_of_checkIncreasingList r m rest (need + 1) (remLen - 1)
          accCols (by simp [hrem]) hlen_sum hcheck.2 sub hsub' hsub_len
      · have hih := linearIndependent_of_checkIncreasingList r m rest need (remLen - 1)
          (col :: accCols) (by simp [hrem]) (by simp; omega) hcheck.1 sub' hsub'
          (by simpa using hsub_len)
        let f : Fin (accCols.length + (col :: sub').length) →
            Fin ((col :: accCols).length + sub'.length) := fun j ↦
          ⟨insIdx accCols.length j.1, insIdx_lt j.2⟩
        have heq : (fun j : Fin (accCols.length + (col :: sub').length) ↦
            fun i : Fin r ↦ ((accCols ++ col :: sub').getD j.1 []).getD i.1 0) =
            (fun k : Fin ((col :: accCols).length + sub'.length) ↦
              fun i : Fin r ↦ (((col :: accCols) ++ sub').getD k.1 []).getD i.1 0) ∘ f := by
          ext j i; dsimp only [Function.comp_apply, f, insIdx]; split_ifs with hj hj0
          · rw [getD_append_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hj h), getD_append_eq,
              ite_eq_left_iff.mpr (by simp; omega), List.getD_cons_succ]
          · simp [hj0]
          · rw [getD_append_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hj), getD_append_eq,
              ite_eq_right_iff.mpr (by simp; omega),
              show j.1 - accCols.length = (j.1 - (col :: accCols).length) + 1 by simp; omega,
              List.getD_cons_succ]
        rw [heq]; exact hih.comp f fun _ _ h ↦ Fin.ext (insIdx_inj (congrArg Fin.val h))

private lemma linearIndependent_of_checkIncreasingList_finset {F : Type*} [Field F]
    [DecidableEq F] {r N : ℕ} (H : Matrix (Fin r) (Fin N) F) (m : ℕ)
    (hcheck : checkIncreasingList r m m N
      ((List.finRange N).map fun k ↦ List.ofFn fun i : Fin r ↦ H i k) [] = true) :
    ∀ s : Finset (Fin N), s.card = m → LinearIndependent F (fun x : s ↦ H.col x) := by
  intro s hs
  let colOf := fun k : Fin N ↦ List.ofFn fun i : Fin r ↦ H i k
  let L := (List.finRange N).filter (· ∈ s)
  have hmem_L (x : Fin N) : x ∈ L ↔ x ∈ s := by simp [L]
  have hL_len : L.length = m := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _),
      show L.toFinset = s from Finset.ext fun x ↦ by simp [hmem_L], hs]
  have hli := linearIndependent_of_checkIncreasingList r m ((List.finRange N).map colOf) m N []
    (by simp) (by simp) hcheck (L.map colOf) (List.filter_sublist.map colOf)
    (by rw [List.length_map, hL_len])
  have hmem (x : s) : L.idxOf x.1 < L.length := List.idxOf_lt_length_of_mem ((hmem_L x.1).mpr x.2)
  let f : s → Fin (0 + (L.map colOf).length) :=
    fun x ↦ ⟨L.idxOf x.1, by rw [Nat.zero_add, List.length_map]; exact hmem x⟩
  have hf : Function.Injective f := fun x y hxy ↦ Subtype.ext <| by
    have hq := congrArg (L[·]?) (congrArg Fin.val hxy)
    rw [List.getElem?_eq_getElem (hmem x), List.getElem?_eq_getElem (hmem y),
      List.getElem_idxOf (hmem x), List.getElem_idxOf (hmem y)] at hq
    exact Option.some.inj hq
  have heq : (fun x : s ↦ H.col x) = (fun j : Fin (0 + (L.map colOf).length) ↦
      fun i : Fin r ↦ (([] ++ L.map colOf).getD j.1 []).getD i.1 0) ∘ f := by
    ext x i; dsimp only [Function.comp_apply, Matrix.col_apply, List.nil_append]
    rw [List.getD_eq_getElem?_getD (l := L.map colOf), List.getElem?_eq_getElem (by omega),
      Option.getD_some, List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.2), Option.getD_some,
      List.getElem_ofFn, List.getElem_idxOf (hmem x)]
  rw [heq]; exact hli.comp f hf

/-- **Soundness of `checkIncreasingFrom`**: if `checkIncreasingFrom H m 0 [] = true`, then
every `m`-element subset of columns of `H` is linearly independent over `F`. -/
theorem linearIndependent_of_checkIncreasing {F : Type*} [Field F] [DecidableEq F] {r N : ℕ}
    {H : Matrix (Fin r) (Fin N) F} {m : ℕ} (hcheck : checkIncreasingFrom H m 0 [] = true) :
    ∀ s : Finset (Fin N), s.card = m → LinearIndependent F (fun x : s ↦ H.col x) := by
  simp only [checkIncreasingFrom, List.length_nil, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
    List.drop_zero, List.map_nil] at hcheck
  exact linearIndependent_of_checkIncreasingList_finset H m hcheck

/-- **Minimum-distance lower bound via `checkIncreasingUpTo`**: if `C ≠ ⊥` has parity-check
matrix `H`, `1 ≤ d`, and `checkIncreasingUpTo H d = true`, then `d ≤ hammingMinDist C`. -/
theorem le_hammingMinDist_of_checkIncreasing {F : Type*} [Field F] [DecidableEq F] {r N : ℕ}
    {C : TauCeti.LinearCode F (Fin N)} {H : Matrix (Fin r) (Fin N) F}
    (hC : C ≠ ⊥) (hH : C.IsParityCheckMatrix H) {d : ℕ} (hd : 1 ≤ d)
    (hcheck : checkIncreasingUpTo H d = true) : d ≤ (C : Set (Fin N → F)).hammingMinDist := by
  rw [TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hC hH hd]
  dsimp only [checkIncreasingUpTo] at hcheck
  exact fun s hs ↦ linearIndependent_of_checkIncreasingList_finset H s.card
    (List.all_eq_true.mp hcheck s.card (List.mem_range.mpr hs)) s rfl

/-- **Single-cardinality minimum-distance lower bound**: checking only `(d - 1)`-element column
subsets (when `d - 1 ≤ N`) suffices to prove `d ≤ hammingMinDist C`. -/
theorem le_hammingMinDist_of_checkIncreasing_sub_one {F : Type*} [Field F] [DecidableEq F]
    {r N : ℕ} {C : TauCeti.LinearCode F (Fin N)} {H : Matrix (Fin r) (Fin N) F}
    (hC : C ≠ ⊥) (hH : C.IsParityCheckMatrix H) {d : ℕ} (hd : 1 ≤ d) (hdN : d - 1 ≤ N)
    (hcheck : checkIncreasingFrom H (d - 1) 0 [] = true) :
    d ≤ (C : Set (Fin N → F)).hammingMinDist := by
  rw [TauCeti.LinearCode.le_hammingMinDist_iff_linearIndependent_col_finset hC hH hd]
  intro s hs
  obtain ⟨t, hst, ht_card⟩ :=
    exists_superset_card_eq (by omega : s.card ≤ d - 1) (by simpa using hdN)
  exact (linearIndependent_of_checkIncreasing hcheck t ht_card).comp
    (fun x : s ↦ ⟨x.1, hst x.2⟩) fun _ _ hxy ↦
      Subtype.ext (congrArg (fun z : t ↦ (z : Fin N)) hxy)

/-- **MDS certification via `checkIncreasingFrom`**: if `C ≠ ⊥` has parity-check matrix `H`,
dimension `k`, and every `(N - k)`-subset of columns of `H` passes `checkIncreasingFrom`, then `C`
is MDS. -/
theorem isMDS_of_checkIncreasing {F : Type*} [Field F] [DecidableEq F] {r N k : ℕ}
    {C : TauCeti.LinearCode F (Fin N)} {H : Matrix (Fin r) (Fin N) F}
    (hC : C ≠ ⊥) (hH : C.IsParityCheckMatrix H) (hk : Module.finrank F C = k)
    (hcheck : checkIncreasingFrom H (N - k) 0 [] = true) : TauCeti.IsMDS C := by
  classical
  rw [TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isParityCheckMatrix hC hH]; intro t ht
  have hli := linearIndependent_of_checkIncreasing hcheck t.toFinset
    (by rw [← Set.ncard_eq_toFinset_card', ht, Fintype.card_fin, hk])
  change LinearIndepOn F H.col (t.toFinset : Set (Fin N)) at hli; rwa [Set.coe_toFinset] at hli

end GaussianColumnRank

end Papers.arxiv_2106_07962
