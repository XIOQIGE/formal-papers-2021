module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864v4,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/S021919972350013X. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Sort
public import Papers.arxiv_2108_06864.PartialDerivations

import TauCeti.GroupTheory.Perm.Inversion

/-!
# Set-Indexed Minors, Block Laplace Expansions, and Determinantal Derivative Relations

Set-indexed minors, Laplace parity signs, block Laplace expansions, and row/column partial
higher-derivation relations in $\mathfrak{R}[h]$ under standard Lean axioms:

1. **Set-indexed minors and block Laplace expansions**: Laplace parity sign
   $\epsilon(I, K) = (-1)^{\sum_{i \in I} i + \sum_{j \in K} j}$ (`laplaceSign`), submatrix
   determinant `minorDet`, block Laplace expansions (`det_eq_sum_powersetCard_row`,
   `det_eq_sum_powersetCard_col`), ordered-subset minors $\mathcal{A}(I, K)$ (`setMinorPoly`), and
   row-subset Laplace expansion of $\mathcal{A}(I, K)$ (`setMinorPoly_eq_sum_powersetCard_row`).
2. **Row-product, column-subset, and mixed/complementary Laplace derivative relations**:
   row-product triviality (`arcRowProdBPartial_eq_one_of_zero`), support-cardinality bound in
   $\mathfrak{R}[|I| - c]$ (`arcRowProdBPartial_setMinorPoly_mem_of_filter_card_le`), column-subset
   derivative bound in $\mathfrak{R}[|U| - m]$ (`arcColBPartial_setMinorPoly_mem_arcMinorIdeal`),
   row-support intersection and stability (`arcRowBPartial_inter_of_mem_rowSupportedSubalg`,
   `arcRowBPartial_mem_rowSupportedSubalg`), fixed-size row-extension summation
   (`sum_arcRowProdBPartial_of_subset_mem_arcMinorIdeal`), row-subset derivative vanishing modulo
   $\mathfrak{R}[|I| - n + 1]$ (`sum_arcRowBPartial_setMinorPoly_mem_arcMinorIdeal`), mixed
   row/column Laplace derivative relation in $\mathfrak{R}[s - |J| - |T| - a]$
   (`sum_laplaceSign_arcBPartial_mul_arcRowBPartial_mem_arcMinorIdeal`), and complementary block
   derivative relation in $\mathfrak{R}[n + 1]$
   (`sum_laplaceSign_setMinorPoly_mul_arcBPartial_mem_arcMinorIdeal`).

## Main declarations

- `Papers.arxiv_2108_06864.laplaceSign`, `Papers.arxiv_2108_06864.minorDet`,
  `Papers.arxiv_2108_06864.det_eq_sum_powersetCard_row`,
  `Papers.arxiv_2108_06864.det_eq_sum_powersetCard_col`,
  `Papers.arxiv_2108_06864.setMinorPoly`
- `Papers.arxiv_2108_06864.setMinorPoly_eq_sum_powersetCard_row`,
  `Papers.arxiv_2108_06864.arcRowProdBPartial_eq_one_of_zero`,
  `Papers.arxiv_2108_06864.arcRowProdBPartial_setMinorPoly_mem_of_filter_card_le`,
  `Papers.arxiv_2108_06864.arcColBPartial_setMinorPoly_mem_arcMinorIdeal`,
  `Papers.arxiv_2108_06864.arcRowBPartial_inter_of_mem_rowSupportedSubalg`,
  `Papers.arxiv_2108_06864.arcRowBPartial_mem_rowSupportedSubalg`,
  `Papers.arxiv_2108_06864.sum_arcRowProdBPartial_of_subset_mem_arcMinorIdeal`,
  `Papers.arxiv_2108_06864.sum_arcRowBPartial_setMinorPoly_mem_arcMinorIdeal`,
  `Papers.arxiv_2108_06864.sum_laplaceSign_arcBPartial_mul_arcRowBPartial_mem_arcMinorIdeal`,
  `Papers.arxiv_2108_06864.sum_laplaceSign_setMinorPoly_mul_arcBPartial_mem_arcMinorIdeal`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (*Commun. Contemp. Math.* **26** (2024), Paper
  No. 2350013): Section 6 (set-indexed minors $\mathcal{A}(I, K)$, Laplace parity sign
  $\epsilon(I, J)$, Properties 1–2, Lemma 6.1 with $L \subseteq I$ omitted since the filtered sum
  vanishes otherwise, Lemma 6.2 parameterized by $b = l - a \in \mathbb{N}$, and Lemma 6.3 with
  $|L|, |K| \le s - n$ omitted since the powerset sums vanish when exceeded).
-/

@[expose] public section

namespace Papers.arxiv_2108_06864

open scoped Matrix Function

/-! ### 1. Set-indexed minors, Laplace signs, and block Laplace expansions -/

section SetMinors

/-- Laplace parity sign $\epsilon(I, J) = (-1)^{\sum_{i \in I} i + \sum_{j \in J} j}$. -/
def laplaceSign {s : ℕ} (I J : Finset (Fin s)) : ℤˣ :=
  (-1) ^ ((∑ i ∈ I, (i : ℕ)) + ∑ j ∈ J, (j : ℕ))

/-- Symmetry $\epsilon(I, J) = \epsilon(J, I)$ of `laplaceSign`. -/
theorem laplaceSign_comm {s : ℕ} (I J : Finset (Fin s)) :
    laplaceSign I J = laplaceSign J I := by
  simp only [laplaceSign, Nat.add_comm]

private lemma map_orderEmbOfFin_eq {s k : ℕ} (I : Finset (Fin s)) (hI : I.card = k) :
    Finset.univ.map (I.orderEmbOfFin hI).toEmbedding = I := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by simp [hI])
  rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
  exact Finset.orderEmbOfFin_mem I hI a

private lemma sum_orderEmbOfFin {s k : ℕ} (I : Finset (Fin s)) (hI : I.card = k) :
    ∑ a : Fin k, (I.orderEmbOfFin hI a : ℕ) = ∑ i ∈ I, (i : ℕ) := by
  conv_rhs => rw [← map_orderEmbOfFin_eq I hI, Finset.sum_map]
  rfl

/-- Permutation sign between `finSumEquivOfFinset` enumerations of `(I, Iᶜ)` and `(J, Jᶜ)` equals
`laplaceSign I J`. -/
theorem sign_finSumEquivOfFinset_symm_trans {s k m : ℕ} {I J : Finset (Fin s)}
    (hI : I.card = k) (hIc : Iᶜ.card = m) (hJ : J.card = k) (hJc : Jᶜ.card = m)
    (hkm : k + m = s) :
    Equiv.Perm.sign ((finSumEquivOfFinset hI hIc).symm.trans (finSumEquivOfFinset hJ hJc)) =
      laplaceSign I J := by
  let e₀ : Fin k ⊕ Fin m ≃ Fin s := finSumFinEquiv.trans (finCongr hkm)
  let eI : Fin k ⊕ Fin m ≃ Fin s := finSumEquivOfFinset hI hIc
  let eJ : Fin k ⊕ Fin m ≃ Fin s := finSumEquivOfFinset hJ hJc
  have h1 : Equiv.Perm.sign (e₀.symm.trans eI) =
      (-1 : ℤˣ) ^ ((∑ i ∈ I, (i : ℕ)) + ∑ a : Fin k, (a : ℕ)) := by
    rw [TauCeti.sign_shuffle hkm eI (I.orderEmbOfFin hI).strictMono
      (Iᶜ.orderEmbOfFin hIc).strictMono]
    dsimp only [eI]; simp_rw [finSumEquivOfFinset_inl]; rw [sum_orderEmbOfFin I hI]
  have h2 : Equiv.Perm.sign (e₀.symm.trans eJ) =
      (-1 : ℤˣ) ^ ((∑ j ∈ J, (j : ℕ)) + ∑ a : Fin k, (a : ℕ)) := by
    rw [TauCeti.sign_shuffle hkm eJ (J.orderEmbOfFin hJ).strictMono
      (Jᶜ.orderEmbOfFin hJc).strictMono]
    dsimp only [eJ]; simp_rw [finSumEquivOfFinset_inl]; rw [sum_orderEmbOfFin J hJ]
  have hcomp : eI.symm.trans eJ = (e₀.symm.trans eI).symm.trans (e₀.symm.trans eJ) := by
    ext x; simp
  have h2k : (-1 : ℤˣ) ^ (2 * ∑ a : Fin k, (a : ℕ)) = 1 := by
    rw [pow_mul]; simp
  rw [show (finSumEquivOfFinset hI hIc).symm.trans (finSumEquivOfFinset hJ hJc) =
    eI.symm.trans eJ from rfl, hcomp, Equiv.Perm.sign_trans, Equiv.Perm.sign_symm, h1, h2,
    ← pow_add, laplaceSign,
    show (∑ j ∈ J, (j : ℕ)) + (∑ a : Fin k, (a : ℕ)) +
      ((∑ i ∈ I, (i : ℕ)) + ∑ a : Fin k, (a : ℕ)) =
      (∑ i ∈ I, (i : ℕ)) + (∑ j ∈ J, (j : ℕ)) + 2 * ∑ a : Fin k, (a : ℕ) by omega,
    pow_add, h2k, mul_one]

/-- Determinant of the $I \times K$ submatrix of $M$ ordered increasingly (`0` if
`|I| ≠ |K|`). -/
def minorDet {R : Type*} [CommRing R] {s : ℕ} (M : Matrix (Fin s) (Fin s) R)
    (I K : Finset (Fin s)) : R :=
  if hIK : I.card = K.card then
    (M.submatrix (I.orderEmbOfFin rfl) (K.orderEmbOfFin hIK.symm)).det
  else 0

@[simp, grind =]
theorem minorDet_of_card_eq {R : Type*} [CommRing R] {s : ℕ} (M : Matrix (Fin s) (Fin s) R)
    {I K : Finset (Fin s)} (hIK : I.card = K.card) :
    minorDet M I K = (M.submatrix (I.orderEmbOfFin rfl) (K.orderEmbOfFin hIK.symm)).det := by
  rw [minorDet, dite_eq_left_of_eq_true (eq_true hIK)]

@[simp, grind =]
theorem minorDet_of_card_ne {R : Type*} [CommRing R] {s : ℕ} (M : Matrix (Fin s) (Fin s) R)
    {I K : Finset (Fin s)} (hIK : I.card ≠ K.card) : minorDet M I K = 0 := by
  rw [minorDet, dite_eq_right_of_eq_false (eq_false hIK)]

/-- Transposing a matrix swaps the row and column subsets in `minorDet`. -/
theorem minorDet_transpose {R : Type*} [CommRing R] {s : ℕ} (M : Matrix (Fin s) (Fin s) R)
    (I K : Finset (Fin s)) : minorDet Mᵀ I K = minorDet M K I := by
  by_cases hIK : I.card = K.card
  · rw [minorDet_of_card_eq _ hIK, minorDet_of_card_eq _ hIK.symm, ← Matrix.det_transpose,
      Matrix.transpose_submatrix, Matrix.transpose_transpose,
      ← Matrix.det_reindex_self (finCongr hIK.symm)]
    rfl
  · rw [minorDet_of_card_ne _ hIK, minorDet_of_card_ne _ (Ne.symm hIK)]

/-- Congruence of `minorDet` when two matrices agree on `I × K`. -/
theorem minorDet_congr {R : Type*} [CommRing R] {s : ℕ} {M₁ M₂ : Matrix (Fin s) (Fin s) R}
    {I K : Finset (Fin s)} (h : ∀ i ∈ I, ∀ j ∈ K, M₁ i j = M₂ i j) :
    minorDet M₁ I K = minorDet M₂ I K := by
  by_cases hIK : I.card = K.card
  · rw [minorDet_of_card_eq _ hIK, minorDet_of_card_eq _ hIK]
    congr 1; ext a b
    exact h _ (Finset.orderEmbOfFin_mem I rfl a) _ (Finset.orderEmbOfFin_mem K hIK.symm b)
  · rw [minorDet_of_card_ne _ hIK, minorDet_of_card_ne _ hIK]

/-- If `M` vanishes on `i₀ × K` for some `i₀ ∈ I`, then `minorDet M I K = 0`. -/
theorem minorDet_eq_zero_of_row_zero {R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) R) {I K : Finset (Fin s)} {i₀ : Fin s} (hi₀ : i₀ ∈ I)
    (hrow : ∀ j ∈ K, M i₀ j = 0) : minorDet M I K = 0 := by
  by_cases hIK : I.card = K.card
  · rw [minorDet_of_card_eq _ hIK]
    have hmem : i₀ ∈ Finset.univ.map (I.orderEmbOfFin rfl).toEmbedding := by
      rwa [map_orderEmbOfFin_eq]
    rcases Finset.mem_map.mp hmem with ⟨a, _, ha⟩
    have ha' : I.orderEmbOfFin rfl a = i₀ := ha
    exact Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ by
      change M (I.orderEmbOfFin rfl a) (K.orderEmbOfFin hIK.symm b) = 0
      rw [ha']; exact hrow _ (Finset.orderEmbOfFin_mem K hIK.symm b)
  · exact minorDet_of_card_ne _ hIK

/-- If `M` vanishes on `I × j₀` for some `j₀ ∈ K`, then `minorDet M I K = 0`. -/
theorem minorDet_eq_zero_of_col_zero {R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) R) {I K : Finset (Fin s)} {j₀ : Fin s} (hj₀ : j₀ ∈ K)
    (hcol : ∀ i ∈ I, M i j₀ = 0) : minorDet M I K = 0 := by
  rw [← minorDet_transpose]
  exact minorDet_eq_zero_of_row_zero Mᵀ hj₀ fun i hi ↦ hcol i hi

/-- Block Laplace expansion of `M.det` along a fixed row subset `I`:
$\det(M) = \sum_{|J| = |I|} \epsilon(I, J)\,\det(M_{I, J})\,\det(M_{I^c, J^c})$. -/
theorem det_eq_sum_powersetCard_row {R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) R) (I : Finset (Fin s)) :
    M.det = ∑ J ∈ Finset.univ.powersetCard I.card,
      laplaceSign I J • (minorDet M I J * minorDet M Iᶜ Jᶜ) := by
  set k := I.card; set m := Iᶜ.card
  have hkm : k + m = s := by simp [k, m]
  let eI : Fin k ⊕ Fin m ≃ Fin s := finSumEquivOfFinset rfl rfl
  let α := Σ J : (Finset.univ : Finset (Fin s)).powersetCard k,
    Equiv.Perm (Fin k) × Equiv.Perm (Fin m)
  let eJ : (Finset.univ : Finset (Fin s)).powersetCard k → (Fin k ⊕ Fin m ≃ Fin s) := fun J ↦
    finSumEquivOfFinset (Finset.mem_powersetCard.mp J.2).2
      (by have hc : J.1.card + J.1ᶜ.card = s := by rw [Finset.card_add_card_compl, Fintype.card_fin]
          have hJ : J.1.card = k := (Finset.mem_powersetCard.mp J.2).2; omega)
  let Φ : α → Equiv.Perm (Fin s) := fun ⟨J, τ₁, τ₂⟩ ↦
    (eJ J).symm.trans ((Equiv.sumCongr τ₁ τ₂).trans eI)
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨J₁, τ₁, τ₂⟩ ⟨J₂, σ₁, σ₂⟩ hΦ
    have hiff : ∀ (J : (Finset.univ : Finset (Fin s)).powersetCard k)
        (ρ₁ : Equiv.Perm (Fin k)) (ρ₂ : Equiv.Perm (Fin m)) (x : Fin s),
        ((eJ J).symm.trans ((Equiv.sumCongr ρ₁ ρ₂).trans eI)) x ∈ I ↔ x ∈ J.1 := fun J ρ₁ ρ₂ x ↦ by
      rcases hy : (eJ J).symm x with a | b
      · have hxa : eJ J (Sum.inl a) = x := ((Equiv.symm_apply_eq (eJ J)).mp hy).symm
        simp only [Equiv.trans_apply, hy, Equiv.sumCongr_apply, Sum.map_inl, eI,
          finSumEquivOfFinset_inl, Finset.orderEmbOfFin_mem, true_iff]
        rw [← hxa, finSumEquivOfFinset_inl]; exact Finset.orderEmbOfFin_mem J.1 _ a
      · have hxb : eJ J (Sum.inr b) = x := ((Equiv.symm_apply_eq (eJ J)).mp hy).symm
        simp only [Equiv.trans_apply, hy, Equiv.sumCongr_apply, Sum.map_inr, eI,
          finSumEquivOfFinset_inr, Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ rfl (ρ₂ b)),
          false_iff]
        rw [← hxb, finSumEquivOfFinset_inr]
        exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem J.1ᶜ _ b)
    have hJeq : J₁ = J₂ := Subtype.ext <| Finset.ext fun x ↦ by
      rw [← hiff J₁ τ₁ τ₂ x, Equiv.Perm.ext_iff.mp hΦ x, hiff J₂ σ₁ σ₂ x]
    subst hJeq
    have hcong : Equiv.sumCongr τ₁ τ₂ = Equiv.sumCongr σ₁ σ₂ := by
      ext z; rcases z with a | b
      · exact eI.injective (by simpa [Φ] using Equiv.Perm.ext_iff.mp hΦ (eJ J₁ (Sum.inl a)))
      · exact eI.injective (by simpa [Φ] using Equiv.Perm.ext_iff.mp hΦ (eJ J₁ (Sum.inr b)))
    have h1 : τ₁ = σ₁ := Equiv.Perm.ext fun a ↦ Sum.inl.inj (Equiv.ext_iff.mp hcong (Sum.inl a))
    have h2 : τ₂ = σ₂ := Equiv.Perm.ext fun b ↦ Sum.inr.inj (Equiv.ext_iff.mp hcong (Sum.inr b))
    subst h1 h2; rfl
  have hcard : Fintype.card α = Fintype.card (Equiv.Perm (Fin s)) := by
    simp only [α, Fintype.card_sigma, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard, smul_eq_mul]
    rw [← Nat.mul_assoc, ← show s - k = m by omega,
      Nat.choose_mul_factorial_mul_factorial (Nat.le_of_add_right_le hkm.le)]
  have hΦ_bij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard⟩
  rw [Matrix.det_apply, ← Equiv.sum_comp (Equiv.ofBijective Φ hΦ_bij), Fintype.sum_sigma,
    ← Finset.sum_attach ((Finset.univ : Finset (Fin s)).powersetCard k)]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hJ : J.1.card = k := (Finset.mem_powersetCard.mp J.2).2
  have hJc : J.1ᶜ.card = m := by
    have hc : J.1.card + J.1ᶜ.card = s := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  rw [minorDet_of_card_eq _ hJ.symm, minorDet_of_card_eq _ hJc.symm,
    Matrix.det_apply, Matrix.det_apply, Finset.sum_mul, Finset.smul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
  have hprod : (∏ i : Fin s, M (Φ ⟨J, τ₁, τ₂⟩ i) i) =
      (∏ a : Fin k, M (I.orderEmbOfFin rfl (τ₁ a)) (J.1.orderEmbOfFin hJ a)) *
        (∏ b : Fin m, M (Iᶜ.orderEmbOfFin rfl (τ₂ b)) (J.1ᶜ.orderEmbOfFin hJc b)) := by
    rw [← (eJ J).prod_comp, Fintype.prod_sum_type]; simp [Φ, eI]; simp [eJ]
  have hsign : Equiv.Perm.sign (Φ ⟨J, τ₁, τ₂⟩) =
      laplaceSign I J.1 * (Equiv.Perm.sign τ₁ * Equiv.Perm.sign τ₂) := by
    have hsplit : Φ ⟨J, τ₁, τ₂⟩ =
        ((eJ J).symm.trans eI).trans (eI.permCongr (Equiv.sumCongr τ₁ τ₂)) := by
      ext x; simp [Φ]
    rw [hsplit, Equiv.Perm.sign_trans, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
      sign_finSumEquivOfFinset_symm_trans hJ hJc rfl rfl hkm, laplaceSign_comm,
      mul_comm _ (laplaceSign I J.1)]
  change Equiv.Perm.sign (Φ ⟨J, τ₁, τ₂⟩) • (∏ i : Fin s, M (Φ ⟨J, τ₁, τ₂⟩ i) i) =
    laplaceSign I J.1 •
      ((Equiv.Perm.sign τ₁ • ∏ a : Fin k, M (I.orderEmbOfFin rfl (τ₁ a)) (J.1.orderEmbOfFin hJ a)) *
        (Equiv.Perm.sign τ₂ •
          ∏ b : Fin m, M (Iᶜ.orderEmbOfFin rfl (τ₂ b)) (J.1ᶜ.orderEmbOfFin hJc b)))
  simp only [hprod, hsign, Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
  ring

/-- Block Laplace expansion of `M.det` along a fixed column subset `K`:
$\det(M) = \sum_{|I| = |K|} \epsilon(I, K)\,\det(M_{I, K})\,\det(M_{I^c, K^c})$. -/
theorem det_eq_sum_powersetCard_col {R : Type*} [CommRing R] {s : ℕ}
    (M : Matrix (Fin s) (Fin s) R) (K : Finset (Fin s)) :
    M.det = ∑ I ∈ Finset.univ.powersetCard K.card,
      laplaceSign I K • (minorDet M I K * minorDet M Iᶜ Kᶜ) := by
  rw [← Matrix.det_transpose, det_eq_sum_powersetCard_row Mᵀ K]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [laplaceSign_comm, minorDet_transpose, minorDet_transpose]

/-- Ordered-subset minor polynomial $\mathcal{A}(I, K) \in R[x^{(k)}_{ij}]$ (`0` if
`|I| ≠ |K|`). -/
noncomputable def setMinorPoly (R : Type*) [CommRing R] (s : ℕ) (I K : Finset (Fin s)) :
    ArcMatPoly R s s :=
  minorDet (Matrix.of fun i j : Fin s ↦ arcX (R := R) i j 0) I K

/-- When `|I| = |K| = k`, `setMinorPoly R s I K` equals `minorPoly` along the increasing
enumerations of `I` and `K`. -/
theorem setMinorPoly_eq_minorPoly {R : Type*} [CommRing R] {s k : ℕ} {I K : Finset (Fin s)}
    (hI : I.card = k) (hK : K.card = k) :
    setMinorPoly R s I K = minorPoly (R := R) (I.orderEmbOfFin hI) (K.orderEmbOfFin hK) := by
  rw [setMinorPoly, minorDet_of_card_eq _ (hI.trans hK.symm), minorPoly_def,
    ← Matrix.det_reindex_self (finCongr hI.symm)]
  rfl

@[simp, grind =]
theorem setMinorPoly_eq_zero_of_card_ne {R : Type*} [CommRing R] {s : ℕ} {I K : Finset (Fin s)}
    (hIK : I.card ≠ K.card) : setMinorPoly R s I K = 0 :=
  minorDet_of_card_ne _ hIK

/-- `setMinorPoly R s I K` lies in `rowSupportedSubalg R s s I`. -/
theorem setMinorPoly_mem_rowSupportedSubalg {R : Type*} [CommRing R] {s : ℕ}
    (I K : Finset (Fin s)) : setMinorPoly R s I K ∈ rowSupportedSubalg R s s I := by
  by_cases hIK : I.card = K.card
  · rw [setMinorPoly_eq_minorPoly hIK rfl, minorPoly_def, Matrix.det_apply]
    refine Subalgebra.sum_mem _ fun σ _ ↦ Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun a _ ↦
      arcX_mem_rowSupportedSubalg (Finset.orderEmbOfFin_mem I hIK (σ a)) _ 0) _
  · rw [setMinorPoly_eq_zero_of_card_ne hIK]; exact Subalgebra.zero_mem _

/-- `setMinorPoly R s I K` lies in `colSupportedSubalg R s s K`. -/
theorem setMinorPoly_mem_colSupportedSubalg {R : Type*} [CommRing R] {s : ℕ}
    (I K : Finset (Fin s)) : setMinorPoly R s I K ∈ colSupportedSubalg R s s K := by
  by_cases hIK : I.card = K.card
  · rw [setMinorPoly_eq_minorPoly hIK rfl, minorPoly_def, Matrix.det_apply]
    refine Subalgebra.sum_mem _ fun σ _ ↦ Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun a _ ↦
      arcX_mem_colSupportedSubalg _ (Finset.orderEmbOfFin_mem K rfl a) 0) _
  · rw [setMinorPoly_eq_zero_of_card_ne hIK]; exact Subalgebra.zero_mem _

/-- Every normalized derivative $\bar\partial^l \mathcal{A}(I, K)$ lies in
$\mathfrak{R}[|I|]$. -/
theorem arcBPartial_setMinorPoly_mem_arcMinorIdeal {R : Type*} [CommRing R] {s : ℕ}
    (I K : Finset (Fin s)) (l : ℕ) :
    arcBPartial R s s l (setMinorPoly R s I K) ∈ arcMinorIdeal R s s I.card := by
  by_cases hIK : I.card = K.card
  · rw [setMinorPoly_eq_minorPoly hIK rfl, hIK]
    exact Ideal.subset_span ⟨(I.orderEmbOfFin hIK, K.orderEmbOfFin rfl, l), rfl⟩
  · rw [setMinorPoly_eq_zero_of_card_ne hIK, map_zero]; exact Submodule.zero_mem _

end SetMinors

/-! ### 2. Determinantal derivative relations -/

section DeterminantalRelations

/-- When $f_i = 0$ for every $i \in N$, the row-product operator `arcRowProdBPartial` acts as the
identity endomorphism. -/
theorem arcRowProdBPartial_eq_one_of_zero {R : Type*} [CommRing R] {p q : ℕ}
    (N : Finset (Fin p)) (f : Fin p → ℕ) (hf : ∀ i ∈ N, f i = 0) :
    arcRowProdBPartial R p q N f = 1 :=
  Finset.noncommProd_induction N (fun i ↦ arcRowBPartial R p q {i} (f i)) _
    (fun L : Module.End R (ArcMatPoly R p q) ↦ L = 1)
    (fun _ _ h₁ h₂ ↦ by rw [h₁, h₂, mul_one]) rfl fun i hi ↦ by
      rw [hf i hi]; exact LinearMap.ext fun a ↦ arcRowBPartial_zero R {i} a

private lemma minorDet_submatrix_orderEmb {R : Type*} [CommRing R] {s k : ℕ}
    (A : Matrix (Fin s) (Fin s) R) (eI : Fin k ↪o Fin s) (eK : Fin k ↪o Fin s)
    (U V : Finset (Fin k)) :
    minorDet (A.submatrix eI eK) U V =
      minorDet A (U.map eI.toEmbedding) (V.map eK.toEmbedding) := by
  by_cases hUV : U.card = V.card
  · have hmap : (U.map eI.toEmbedding).card = (V.map eK.toEmbedding).card := by simp [hUV]
    rw [minorDet_of_card_eq _ hUV, minorDet_of_card_eq _ hmap,
      ← Matrix.det_reindex_self (finCongr (Finset.card_map eI.toEmbedding).symm)]
    have hUeq : (fun a ↦ eI (U.orderEmbOfFin rfl a)) =
        ⇑((U.map eI.toEmbedding).orderEmbOfFin (Finset.card_map _)) :=
      Finset.orderEmbOfFin_unique (Finset.card_map _)
        (fun a ↦ Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem U rfl a))
        (eI.strictMono.comp (U.orderEmbOfFin rfl).strictMono)
    have hVeq : (fun a ↦ eK (V.orderEmbOfFin hUV.symm a)) =
        ⇑((V.map eK.toEmbedding).orderEmbOfFin (hmap.symm.trans (Finset.card_map _))) :=
      Finset.orderEmbOfFin_unique (hmap.symm.trans (Finset.card_map _))
        (fun a ↦ Finset.mem_map_of_mem _ (Finset.orderEmbOfFin_mem V hUV.symm a))
        (eK.strictMono.comp (V.orderEmbOfFin hUV.symm).strictMono)
    congr 1; ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
    rw [congr_fun hUeq _, congr_fun hVeq _]; rfl
  · have hmap : (U.map eI.toEmbedding).card ≠ (V.map eK.toEmbedding).card := by simp [hUV]
    rw [minorDet_of_card_ne _ hUV, minorDet_of_card_ne _ hmap]

private lemma filter_orderEmb_map_eq {s k : ℕ} {I U : Finset (Fin s)} (hI : I.card = k)
    (hUI : U ⊆ I) :
    (Finset.univ.filter fun a ↦ I.orderEmbOfFin hI a ∈ U).map
      (I.orderEmbOfFin hI).toEmbedding = U := by
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ?_⟩
  have hmem : x ∈ Finset.univ.map (I.orderEmbOfFin hI).toEmbedding := by
    rw [map_orderEmbOfFin_eq]; exact hUI hx
  rcases Finset.mem_map.mp hmem with ⟨a, _, ha⟩; exact ⟨a, ha ▸ hx, ha⟩

private lemma compl_map_orderEmb_eq_sdiff {s k : ℕ} {I : Finset (Fin s)} (hI : I.card = k)
    (M' : Finset (Fin k)) :
    M'ᶜ.map (I.orderEmbOfFin hI).toEmbedding = I \ M'.map (I.orderEmbOfFin hI).toEmbedding := by
  let e := (I.orderEmbOfFin hI).toEmbedding
  have hdisj : Disjoint (M'.map e) (M'ᶜ.map e) := Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rcases Finset.mem_map.mp hx1 with ⟨a, ha1, rfl⟩
    rcases Finset.mem_map.mp hx2 with ⟨b, hb2, h⟩
    exact Finset.mem_compl.mp hb2 (e.injective h ▸ ha1)
  have hunion : M'.map e ∪ M'ᶜ.map e = I := by
    rw [← Finset.map_union, Finset.union_compl]; exact map_orderEmbOfFin_eq I hI
  change M'ᶜ.map e = I \ M'.map e
  rw [← hunion, Finset.union_sdiff_cancel_left hdisj]

/-- Block Laplace expansion of `minorDet A I K` along a row subset $M \subseteq I$ when
$|K| = |I|$. -/
theorem minorDet_eq_sum_powersetCard_row {R : Type*} [CommRing R] {s : ℕ}
    (A : Matrix (Fin s) (Fin s) R) {M I K : Finset (Fin s)} (hMI : M ⊆ I) (hIK : K.card = I.card) :
    ∃ ε : Finset (Fin s) → ℤˣ, minorDet A I K = ∑ J ∈ K.powersetCard M.card,
      ε J • (minorDet A M J * minorDet A (I \ M) (K \ J)) := by
  let eI : Fin I.card ↪o Fin s := I.orderEmbOfFin rfl
  let eK : Fin I.card ↪o Fin s := K.orderEmbOfFin hIK
  let M' : Finset (Fin I.card) := Finset.univ.filter fun a ↦ eI a ∈ M
  have hM'_map : M'.map eI.toEmbedding = M := filter_orderEmb_map_eq rfl hMI
  have hM'_compl_map : M'ᶜ.map eI.toEmbedding = I \ M := by
    rw [compl_map_orderEmb_eq_sdiff rfl M', hM'_map]
  have hM'_card : M'.card = M.card := by rw [← hM'_map, Finset.card_map]
  let g : Finset (Fin I.card) → Finset (Fin s) := fun J' ↦ J'.map eK.toEmbedding
  refine ⟨fun J ↦ laplaceSign M' (Finset.univ.filter fun b ↦ eK b ∈ J), ?_⟩
  rw [minorDet_of_card_eq _ hIK.symm, det_eq_sum_powersetCard_row (A.submatrix eI eK) M']
  refine Finset.sum_nbij g (fun J' hJ' ↦ Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩)
    (fun J₁ _ J₂ _ h ↦ Finset.map_injective eK.toEmbedding h) (fun J hJ ↦ ?_) fun J' _ ↦ ?_
  · rcases Finset.mem_map.mp hx with ⟨b, _, rfl⟩; exact Finset.orderEmbOfFin_mem K hIK b
  · rw [Finset.card_map, (Finset.mem_powersetCard.mp hJ').2, hM'_card]
  · rcases Finset.mem_powersetCard.mp hJ with ⟨hJK, hJcard⟩
    refine ⟨Finset.univ.filter fun b ↦ eK b ∈ J,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      filter_orderEmb_map_eq hIK hJK⟩
    rw [← Finset.card_map eK.toEmbedding, filter_orderEmb_map_eq hIK hJK, hJcard, hM'_card]
  · have hg_pre : (Finset.univ.filter fun b ↦ eK b ∈ g J') = J' :=
      Finset.map_injective eK.toEmbedding (filter_orderEmb_map_eq hIK fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨b, _, rfl⟩; exact Finset.orderEmbOfFin_mem K hIK b)
    have hJ'_compl_map : J'ᶜ.map eK.toEmbedding = K \ g J' :=
      compl_map_orderEmb_eq_sdiff hIK J'
    dsimp only
    rw [hg_pre, minorDet_submatrix_orderEmb, minorDet_submatrix_orderEmb, hM'_map, hM'_compl_map,
      hJ'_compl_map]

/-- Block Laplace expansion of $\mathcal{A}(I, K)$ along a row subset $M \subseteq I$ when
$|K| = |I|$. -/
theorem setMinorPoly_eq_sum_powersetCard_row {R : Type*} [CommRing R] {s : ℕ}
    {M I K : Finset (Fin s)} (hMI : M ⊆ I) (hIK : K.card = I.card) :
    ∃ ε : Finset (Fin s) → ℤˣ, setMinorPoly R s I K = ∑ J ∈ K.powersetCard M.card,
      ε J • (setMinorPoly R s M J * setMinorPoly R s (I \ M) (K \ J)) :=
  minorDet_eq_sum_powersetCard_row (Matrix.of fun i j ↦ arcX i j 0) hMI hIK

private noncomputable def arcTransposeHom (R : Type*) [CommRing R] (s : ℕ) :
    ArcMatPoly R s s →ₐ[R] ArcMatPoly R s s :=
  MvPolynomial.aeval fun v : ArcMatVar s s ↦ arcX v.2.1 v.1 v.2.2

private lemma arcTransposeHom_arcX (R : Type*) [CommRing R] {s : ℕ} (i j : Fin s) (k : ℕ) :
    arcTransposeHom R s (arcX i j k) = arcX j i k :=
  MvPolynomial.aeval_X _ (i, j, k)

private lemma arcTransposeHom_involutive (R : Type*) [CommRing R] (s : ℕ) (f : ArcMatPoly R s s) :
    arcTransposeHom R s (arcTransposeHom R s f) = f := by
  induction f using MvPolynomial.induction_on with
  | C r => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
  | add g₁ g₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | mul_X g v ih =>
    rcases v with ⟨i, j, k⟩
    rw [← arcX_def, map_mul, map_mul, ih, arcTransposeHom_arcX, arcTransposeHom_arcX]

private lemma arcTransposeHom_setMinorPoly (R : Type*) [CommRing R] (s : ℕ)
    (I K : Finset (Fin s)) :
    arcTransposeHom R s (setMinorPoly R s I K) = setMinorPoly R s K I := by
  by_cases hIK : I.card = K.card
  · rw [setMinorPoly_eq_minorPoly hIK rfl,
      setMinorPoly_eq_minorPoly (I := K) (K := I) rfl hIK,
      minorPoly_def, minorPoly_def]
    change (arcTransposeHom R s).toRingHom _ = _
    rw [RingHom.map_det, ← Matrix.det_transpose]
    have hmat : ((arcTransposeHom R s).toRingHom.mapMatrix
        (Matrix.of fun a b ↦ arcX ((I.orderEmbOfFin hIK) a) ((K.orderEmbOfFin rfl) b) 0))ᵀ =
        Matrix.of fun a b ↦ arcX ((K.orderEmbOfFin rfl) a) ((I.orderEmbOfFin hIK) b) 0 := by
      ext a b; simp [Matrix.transpose_apply, arcTransposeHom_arcX]
    rw [hmat]
  · rw [setMinorPoly_eq_zero_of_card_ne hIK, setMinorPoly_eq_zero_of_card_ne (Ne.symm hIK),
      map_zero]

private lemma arcTransposeHom_arcColBPartial (R : Type*) [CommRing R] (s : ℕ)
    (K : Finset (Fin s)) (l : ℕ) (f : ArcMatPoly R s s) :
    arcTransposeHom R s (arcColBPartial R s s K l f) =
      arcRowBPartial R s s K l (arcTransposeHom R s f) := by
  induction f using MvPolynomial.induction_on generalizing l with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, (arcColBPartial R s s K).apply_algebraMap, AlgHom.commutes,
      (arcRowBPartial R s s K).apply_algebraMap]
    split_ifs <;> simp
  | add g₁ g₂ ih₁ ih₂ => simp [ih₁ l, ih₂ l]
  | mul_X g v ih =>
    rcases v with ⟨i, j, k⟩
    rw [← arcX_def, (arcColBPartial R s s K).apply_mul, map_sum, map_mul, arcTransposeHom_arcX,
      (arcRowBPartial R s s K).apply_mul]
    refine Finset.sum_congr rfl fun mn _ ↦ ?_
    rw [map_mul, ih mn.1, arcColBPartial_arcX, arcRowBPartial_arcX]
    by_cases hj : j ∈ K <;> [simp [hj, arcTransposeHom_arcX];
      (by_cases hm : mn.2 = 0 <;> simp [hj, hm, arcTransposeHom_arcX])]

private lemma arcTransposeHom_mem_arcMinorIdeal {R : Type*} [CommRing R] {s h : ℕ}
    {f : ArcMatPoly R s s} (hf : f ∈ arcMinorIdeal R s s h) :
    arcTransposeHom R s f ∈ arcMinorIdeal R s s h := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨u, v, n⟩, rfl⟩; dsimp only
    have hcomm : ∀ (m : ℕ) (a : ArcMatPoly R s s),
        arcTransposeHom R s (arcBPartial R s s m a) =
          arcBPartial R s s m (arcTransposeHom R s a) := fun m a ↦ by
      conv_lhs => rw [← arcColBPartial_univ R s s]
      rw [arcTransposeHom_arcColBPartial, arcRowBPartial_univ]
    have hdet : arcTransposeHom R s (minorPoly (R := R) u v) = minorPoly (R := R) v u := by
      rw [minorPoly_def, minorPoly_def]
      change (arcTransposeHom R s).toRingHom _ = _
      rw [RingHom.map_det, ← Matrix.det_transpose]
      have hmat : ((arcTransposeHom R s).toRingHom.mapMatrix
          (Matrix.of fun a b ↦ arcX (u a) (v b) 0))ᵀ =
          Matrix.of fun a b ↦ arcX (v a) (u b) 0 := by
        ext a b; simp [Matrix.transpose_apply, arcTransposeHom_arcX]
      rw [hmat]
    rw [hcomm, hdet]
    exact Ideal.subset_span ⟨(v, u, n), rfl⟩
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ihx

/-- If at most $c < |I|$ rows of $I$ carry nonzero exponents under $f$, then
$(\prod_{i \in I} \bar\partial^{f_i}_i)\mathcal{A}(I, K) \in \mathfrak{R}[|I| - c]$. -/
theorem arcRowProdBPartial_setMinorPoly_mem_of_filter_card_le {R : Type*} [CommRing R]
    {s c : ℕ} (I K : Finset (Fin s)) (f : Fin s → ℕ)
    (hS : (I.filter fun i ↦ f i ≠ 0).card ≤ c) (hc : c < I.card) :
    arcRowProdBPartial R s s I f (setMinorPoly R s I K) ∈ arcMinorIdeal R s s (I.card - c) := by
  by_cases hIK : I.card = K.card
  · let S := I.filter fun i ↦ f i ≠ 0
    have hSI : S ⊆ I := Finset.filter_subset _ I
    have hdisj : Disjoint S (I \ S) := Finset.disjoint_sdiff
    have hprod_eq : arcRowProdBPartial R s s I f = arcRowProdBPartial R s s S f := by
      rw [← Finset.union_sdiff_of_subset hSI, arcRowProdBPartial_union R hdisj,
        arcRowProdBPartial_eq_one_of_zero (I \ S) f fun i hi ↦ by
          by_contra hne; exact (Finset.mem_sdiff.mp hi).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hne⟩), mul_one]
    rcases setMinorPoly_eq_sum_powersetCard_row (R := R) hSI hIK.symm with ⟨ε, hexp⟩
    rw [hexp, map_sum]
    refine Submodule.sum_mem _ fun J _ ↦ ?_
    rw [Units.smul_def, map_zsmul, zsmul_eq_mul, hprod_eq,
      arcRowProdBPartial_mul_right_of_disjoint hdisj f _ (setMinorPoly_mem_rowSupportedSubalg _ _)]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)
    have hmem0 := arcBPartial_setMinorPoly_mem_arcMinorIdeal (R := R) (I \ S) (K \ J) 0
    rw [arcBPartial_zero] at hmem0
    have hScard : S.card ≤ c := hS
    have hle : I.card - c ≤ (I \ S).card := by rw [Finset.card_sdiff_of_subset hSI]; omega
    exact arcMinorIdeal_antitone R s s hle hmem0
  · rw [setMinorPoly_eq_zero_of_card_ne hIK, map_zero]; exact Submodule.zero_mem _

/-- On elements supported on row subset $U$, $\bar\partial^l_N$ agrees with
$\bar\partial^l_{N \cap U}$. -/
theorem arcRowBPartial_inter_of_mem_rowSupportedSubalg {R : Type*} [CommRing R] {p q : ℕ}
    {U : Finset (Fin p)} (N : Finset (Fin p)) (l : ℕ) {a : ArcMatPoly R p q}
    (ha : a ∈ rowSupportedSubalg R p q U) :
    arcRowBPartial R p q N l a = arcRowBPartial R p q (N ∩ U) l a := by
  have hdisj : Disjoint (N ∩ U) (N \ U) := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunion : (N ∩ U) ∪ (N \ U) = N := by ext x; by_cases hx : x ∈ U <;> simp
  have hcomp := arcRowBPartial_comp_of_disjoint R (p := p) (q := q) hdisj
  rw [hunion] at hcomp
  rw [← hcomp, Algebra.HigherDerivation.comp_apply, Finset.sum_eq_single (l, 0)]
  · simp
  · intro ab hab hne; rw [Finset.mem_antidiagonal] at hab
    have hb : ab.2 ≠ 0 := fun h0 ↦ hne (Prod.ext (by omega) h0)
    have h0 : arcRowBPartial R p q (N \ U) ab.2 a = 0 := by
      have hconj := arcRowBPartial_mul_right_of_disjoint (N := N \ U) (U := U)
        Finset.sdiff_disjoint ab.2 (1 : ArcMatPoly R p q) ha
      rw [one_mul, (arcRowBPartial R p q (N \ U)).apply_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h hb, zero_mul] at hconj
      exact hconj
    rw [h0, map_zero]
  · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (Nat.add_zero l)) h

/-- Applying $\bar{\tilde\partial}^m_K$ to $\mathcal{A}(U, V)$ for any column subset $K$ yields an
element of $\mathfrak{R}[|U| - m]$. -/
theorem arcColBPartial_setMinorPoly_mem_arcMinorIdeal {R : Type*} [CommRing R] {s : ℕ}
    (K U V : Finset (Fin s)) (m : ℕ) :
    arcColBPartial R s s K m (setMinorPoly R s U V) ∈ arcMinorIdeal R s s (U.card - m) := by
  by_cases hUV : U.card = V.card
  · by_cases hm : V.card ≤ m
    · rw [show U.card - m = 0 by omega, arcMinorIdeal_zero]; trivial
    · rw [← arcTransposeHom_involutive R s (arcColBPartial R s s K m (setMinorPoly R s U V))]
      refine arcTransposeHom_mem_arcMinorIdeal ?_
      rw [arcTransposeHom_arcColBPartial, arcTransposeHom_setMinorPoly,
        arcRowBPartial_inter_of_mem_rowSupportedSubalg K m
          (setMinorPoly_mem_rowSupportedSubalg V U)]
      have heq := DFunLike.congr_fun (arcRowBPartial_eq_sum_piAntidiag R s s (K ∩ V) m)
        (setMinorPoly R s V U)
      rw [heq, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun f hf ↦ ?_
      have hsub : K ∩ V ⊆ V := Finset.inter_subset_right
      have hprod : arcRowProdBPartial R s s V f = arcRowProdBPartial R s s (K ∩ V) f := by
        conv_lhs => rw [← Finset.union_sdiff_of_subset hsub]
        rw [arcRowProdBPartial_union R Finset.disjoint_sdiff,
          arcRowProdBPartial_eq_one_of_zero (V \ (K ∩ V)) f fun j hj ↦ by
            by_contra hne
            exact (Finset.mem_sdiff.mp hj).2 ((Finset.mem_piAntidiag.mp hf).2 j hne),
          mul_one]
      have hcard_le : (V.filter fun j ↦ f j ≠ 0).card ≤ m := by
        have hfilt : (V.filter fun j ↦ f j ≠ 0) ⊆ (K ∩ V).filter (fun j ↦ f j ≠ 0) :=
          fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_piAntidiag.mp hf).2 j
            (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hj).2⟩
        calc (V.filter fun j ↦ f j ≠ 0).card
            ≤ ((K ∩ V).filter fun j ↦ f j ≠ 0).card := Finset.card_le_card hfilt
          _ = ∑ j ∈ (K ∩ V).filter (fun j ↦ f j ≠ 0), 1 := by simp
          _ ≤ ∑ j ∈ (K ∩ V).filter (fun j ↦ f j ≠ 0), f j :=
              Finset.sum_le_sum fun j hj ↦ Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hj).2
          _ ≤ ∑ j ∈ K ∩ V, f j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ Nat.zero_le _
          _ = m := (Finset.mem_piAntidiag.mp hf).1
      rw [← hprod, hUV]
      exact arcRowProdBPartial_setMinorPoly_mem_of_filter_card_le V U f hcard_le (by omega)
  · rw [setMinorPoly_eq_zero_of_card_ne hUV, map_zero]; exact Submodule.zero_mem _

/-- Stability of `rowSupportedSubalg` under `arcRowBPartial`. -/
theorem arcRowBPartial_mem_rowSupportedSubalg {R : Type*} [CommRing R] {p q : ℕ}
    {U : Finset (Fin p)} (N : Finset (Fin p)) (l : ℕ) {a : ArcMatPoly R p q}
    (ha : a ∈ rowSupportedSubalg R p q U) :
    arcRowBPartial R p q N l a ∈ rowSupportedSubalg R p q U := by
  induction ha using Algebra.adjoin_induction generalizing l with
  | mem x hx =>
    rcases hx with ⟨i, j, k, hi, rfl⟩; rw [arcRowBPartial_arcX]
    split_ifs
    · exact Subalgebra.nsmul_mem _ (arcX_mem_rowSupportedSubalg hi j (k + l)) _
    · exact arcX_mem_rowSupportedSubalg hi j k
    · exact Subalgebra.zero_mem _
  | algebraMap r =>
    rw [(arcRowBPartial R p q N).apply_algebraMap]
    split_ifs
    · exact Subalgebra.algebraMap_mem _ r
    · exact Subalgebra.zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact Subalgebra.add_mem _ (ihx l) (ihy l)
  | mul x y _ _ ihx ihy =>
    rw [(arcRowBPartial R p q N).apply_mul]
    exact Subalgebra.sum_mem _ fun ab _ ↦ Subalgebra.mul_mem _ (ihx ab.1) (ihy ab.2)

private lemma sum_arcRowProdBPartial_extension_mem {R : Type*} [CommRing R] {s n m : ℕ}
    {M I : Finset (Fin s)} (K : Finset (Fin s)) (hMI : M ⊆ I) (hmn : m < n)
    (hM : M.card = m) (hn : n ≤ I.card) (g : Fin s → ℕ) :
    (∑ N ∈ (I.powersetCard n).filter (M ⊆ ·),
      arcRowProdBPartial R s s N (fun i ↦ if i ∈ N \ M then 1 else g i) (setMinorPoly R s I K)) -
      arcRowBPartial R s s (I \ M) (n - m)
        (arcRowProdBPartial R s s M g (setMinorPoly R s I K)) ∈
      arcMinorIdeal R s s (I.card - n + 1) := by
  have hdisj : Disjoint M (I \ M) := Finset.disjoint_sdiff
  have h1 : arcRowBPartial R s s (I \ M) (n - m)
      (arcRowProdBPartial R s s M g (setMinorPoly R s I K)) =
      ∑ h ∈ Finset.piAntidiag (I \ M) (n - m),
        arcRowProdBPartial R s s I (fun i ↦ if i ∈ M then g i else h i) (setMinorPoly R s I K) := by
    have heq := DFunLike.congr_fun (arcRowBPartial_eq_sum_piAntidiag R s s (I \ M) (n - m))
      (arcRowProdBPartial R s s M g (setMinorPoly R s I K))
    rw [heq, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    let f₀ : Fin s → ℕ := fun i ↦ if i ∈ M then g i else h i
    have hL : arcRowProdBPartial R s s (I \ M) h = arcRowProdBPartial R s s (I \ M) f₀ :=
      arcRowProdBPartial_congr R rfl fun i hi ↦ by
        simp [f₀, (Finset.mem_sdiff.mp hi).2]
    have hR : arcRowProdBPartial R s s M g = arcRowProdBPartial R s s M f₀ :=
      arcRowProdBPartial_congr R rfl fun i hi ↦ by simp [f₀, hi]
    rw [← mul_apply_eq_comp, hL, hR, ← arcRowProdBPartial_union R hdisj.symm f₀,
      Finset.sdiff_union_of_subset hMI]
  let emb : Finset (Fin s) → (Fin s → ℕ) := fun N i ↦ if i ∈ N \ M then 1 else 0
  let T := (Finset.piAntidiag (I \ M) (n - m)).filter
    fun h ↦ ((I \ M).filter fun j ↦ h j ≠ 0).card = n - m
  have hemb_inj : Set.InjOn emb ((I.powersetCard n).filter (M ⊆ ·)) := by
    intro N₁ hN₁ N₂ hN₂ heq
    have hMN₁ : M ⊆ N₁ := (Finset.mem_filter.mp hN₁).2
    have hMN₂ : M ⊆ N₂ := (Finset.mem_filter.mp hN₂).2
    ext x; by_cases hxM : x ∈ M
    · simp [hMN₁ hxM, hMN₂ hxM]
    · have hx := congr_fun heq x
      simp only [emb, Finset.mem_sdiff, hxM, not_false_eq_true, and_true] at hx
      by_cases hx1 : x ∈ N₁ <;> by_cases hx2 : x ∈ N₂ <;> simp [hx1, hx2] at hx ⊢
  have hemb_maps : Set.MapsTo emb ((I.powersetCard n).filter (M ⊆ ·)) T := by
    intro N hN
    rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hN).1 with ⟨hNI, hNcard⟩
    have hMN : M ⊆ N := (Finset.mem_filter.mp hN).2
    have hNM_sub : N \ M ⊆ I \ M := Finset.sdiff_subset_sdiff hNI Finset.Subset.rfl
    have hNM_card : (N \ M).card = n - m := by rw [Finset.card_sdiff_of_subset hMN, hNcard, hM]
    have hfilt : ((I \ M).filter fun j ↦ emb N j ≠ 0) = N \ M := by
      ext j; simp only [emb, Finset.mem_filter, Finset.mem_sdiff, ne_eq, ite_eq_right_iff,
        one_ne_zero, imp_false, Decidable.not_not]
      exact ⟨fun ⟨_, hj⟩ ↦ hj, fun ⟨hjN, hjM⟩ ↦ ⟨⟨hNI hjN, hjM⟩, hjN, hjM⟩⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, ?_⟩, by rw [hfilt, hNM_card]⟩
    · rw [← Finset.sum_subset hNM_sub fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj,
        Finset.sum_congr rfl (g := fun _ ↦ 1) fun j hj ↦
          ite_eq_left_iff.mpr fun h ↦ absurd hj h,
        Finset.sum_const, smul_eq_mul, mul_one, hNM_card]
    · intro j hj
      exact hNM_sub (by by_contra h; exact hj (ite_eq_right_iff.mpr fun hmem ↦ absurd hmem h))
  have himg : ((I.powersetCard n).filter (M ⊆ ·)).image emb = T := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hemb_maps) ?_
    rw [Finset.card_image_of_injOn hemb_inj]
    refine Finset.card_le_card_of_injOn (fun h ↦ M ∪ ((I \ M).filter fun j ↦ h j ≠ 0))
      (fun h hh ↦ ?_) (fun h₁ hh₁ h₂ hh₂ heq ↦ ?_)
    · rcases Finset.mem_filter.mp hh with ⟨_, hh_card⟩
      have hsub : (I \ M).filter (fun j ↦ h j ≠ 0) ⊆ I \ M := Finset.filter_subset _ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset hMI (hsub.trans Finset.sdiff_subset), ?_⟩, Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x hxM hx ↦
        (Finset.mem_sdiff.mp (hsub hx)).2 hxM), hM, hh_card]; omega
    · rcases Finset.mem_filter.mp hh₁ with ⟨hh₁_pi, hh₁_card⟩
      rcases Finset.mem_filter.mp hh₂ with ⟨hh₂_pi, hh₂_card⟩
      have hsupp_eq : ((I \ M).filter fun j ↦ h₁ j ≠ 0) = ((I \ M).filter fun j ↦ h₂ j ≠ 0) := by
        ext x; by_cases hxM : x ∈ M
        · simp [hxM]
        · have hx := Finset.ext_iff.mp heq x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, hxM, false_or] at hx
          by_cases hxIM : x ∈ I \ M
          · rcases Finset.mem_sdiff.mp hxIM with ⟨hxI, _⟩
            by_cases h1 : h₁ x = 0 <;> by_cases h2 : h₂ x = 0 <;> simp [hxI, hxM, h1, h2] at hx ⊢
          · simp [hxIM]
      have hone : ∀ h ∈ Finset.piAntidiag (I \ M) (n - m),
          ((I \ M).filter fun j ↦ h j ≠ 0).card = n - m →
          ∀ j ∈ (I \ M).filter (fun j ↦ h j ≠ 0), h j = 1 := fun h hh_pi hc j hj ↦ by
        by_contra hne1
        have hge2 : 2 ≤ h j := by have hne0 := (Finset.mem_filter.mp hj).2; omega
        have hsum_le : (n - m) + 1 ≤ ∑ x ∈ (I \ M).filter (fun j ↦ h j ≠ 0), h x := by
          rw [← Finset.add_sum_erase _ _ hj]
          have hcard1 := (Finset.card_erase_add_one hj).symm
          have hrest : ∑ x ∈ ((I \ M).filter (fun j ↦ h j ≠ 0)).erase j, 1 ≤
              ∑ x ∈ ((I \ M).filter (fun j ↦ h j ≠ 0)).erase j, h x :=
            Finset.sum_le_sum fun x hx ↦
              Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2
          simp only [Finset.sum_const, smul_eq_mul, mul_one] at hrest; omega
        have htot : ∑ x ∈ (I \ M).filter (fun j ↦ h j ≠ 0), h x = n - m := by
          rw [Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx ↦ by
            simp only [Finset.mem_filter, not_and, Decidable.not_not] at hx; exact hx ‹_›,
            (Finset.mem_piAntidiag.mp hh_pi).1]
        omega
      funext x
      by_cases hx1 : x ∈ (I \ M).filter (fun j ↦ h₁ j ≠ 0)
      · rw [hone h₁ hh₁_pi hh₁_card x hx1, hone h₂ hh₂_pi hh₂_card x (hsupp_eq ▸ hx1)]
      · have hx2 : x ∉ (I \ M).filter (fun j ↦ h₂ j ≠ 0) := hsupp_eq ▸ hx1
        by_cases hxIM : x ∈ I \ M
        · simp only [Finset.mem_filter, hxIM, true_and, ne_eq, Decidable.not_not] at hx1 hx2
          rw [hx1, hx2]
        · have h10 : h₁ x = 0 := by
            by_contra hne; exact hxIM ((Finset.mem_piAntidiag.mp hh₁_pi).2 x hne)
          have h20 : h₂ x = 0 := by
            by_contra hne; exact hxIM ((Finset.mem_piAntidiag.mp hh₂_pi).2 x hne)
          rw [h10, h20]
  have h2 : (∑ N ∈ (I.powersetCard n).filter (M ⊆ ·),
      arcRowProdBPartial R s s N (fun i ↦ if i ∈ N \ M then 1 else g i) (setMinorPoly R s I K)) =
      ∑ h ∈ T, arcRowProdBPartial R s s I (fun i ↦ if i ∈ M then g i else h i)
        (setMinorPoly R s I K) := by
    rw [← himg, Finset.sum_image hemb_inj]
    refine Finset.sum_congr rfl fun N hN ↦ ?_
    rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hN).1 with ⟨hNI, _⟩
    have hMN : M ⊆ N := (Finset.mem_filter.mp hN).2
    rw [← Finset.union_sdiff_of_subset hNI, arcRowProdBPartial_union R Finset.disjoint_sdiff,
      arcRowProdBPartial_eq_one_of_zero (I \ N) _ fun i hi ↦ by
        have hniN : i ∉ N := (Finset.mem_sdiff.mp hi).2
        have hniM : i ∉ M := fun h ↦ hniN (hMN h)
        simp [emb, hniN, hniM], mul_one]
    exact DFunLike.congr_fun (arcRowProdBPartial_congr R rfl fun i hiN ↦ by
      by_cases hiM : i ∈ M
      · have hni : i ∉ N \ M := fun hx ↦ (Finset.mem_sdiff.mp hx).2 hiM
        simp [emb, hiM, hni]
      · have hhi : i ∈ N \ M := Finset.mem_sdiff.mpr ⟨hiN, hiM⟩
        simp [emb, hiM, hhi, hiN]) _
  rw [h1, h2, ← Finset.sum_filter_add_sum_filter_not (Finset.piAntidiag (I \ M) (n - m))
    (fun h ↦ ((I \ M).filter fun j ↦ h j ≠ 0).card = n - m), sub_add_eq_sub_sub, sub_self,
    zero_sub, neg_mem_iff]
  refine Submodule.sum_mem _ fun h hh ↦ ?_
  rcases Finset.mem_filter.mp hh with ⟨hh_pi, hh_ne⟩
  have hh_lt : ((I \ M).filter fun j ↦ h j ≠ 0).card < n - m := by
    have hle : ((I \ M).filter fun j ↦ h j ≠ 0).card ≤ n - m := by
      calc ((I \ M).filter fun j ↦ h j ≠ 0).card
          ≤ ∑ j ∈ (I \ M).filter (fun j ↦ h j ≠ 0), h j := by
            simpa using Finset.sum_le_sum fun j hj ↦
              Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hj).2
        _ ≤ ∑ j ∈ I \ M, h j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ Nat.zero_le _
        _ = n - m := (Finset.mem_piAntidiag.mp hh_pi).1
    omega
  have hfilt_sub : (I.filter fun i ↦ (if i ∈ M then g i else h i) ≠ 0) ⊆
      M ∪ ((I \ M).filter fun j ↦ h j ≠ 0) := by
    intro i hi; rcases Finset.mem_filter.mp hi with ⟨hiI, hne⟩
    by_cases hiM : i ∈ M
    · exact Finset.mem_union_left _ hiM
    · simp only [hiM, ↓reduceIte] at hne
      exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiI, hiM⟩, hne⟩)
  have hcard_tot : (I.filter fun i ↦ (if i ∈ M then g i else h i) ≠ 0).card ≤ n - 1 := by
    calc (I.filter fun i ↦ (if i ∈ M then g i else h i) ≠ 0).card
        ≤ (M ∪ ((I \ M).filter fun j ↦ h j ≠ 0)).card := Finset.card_le_card hfilt_sub
      _ ≤ M.card + ((I \ M).filter fun j ↦ h j ≠ 0).card := Finset.card_union_le _ _
      _ ≤ n - 1 := by omega
  have hmem := arcRowProdBPartial_setMinorPoly_mem_of_filter_card_le (R := R) I K
    (fun i ↦ if i ∈ M then g i else h i) hcard_tot (by omega)
  rwa [show I.card - (n - 1) = I.card - n + 1 by omega] at hmem

/-- For $M \subseteq I$ with $|K| = |I|$, $|M| = m < n$, and $n \le |I|$, summing
$(\prod_{j \in N \setminus M} \partial_j)(\prod_{i \in M} \bar\partial^{g_i}_i) \mathcal{A}(I, K)$
over all $N \subseteq I$ with $M \subseteq N$ and $|N| = n$ yields an element of
$\mathfrak{R}[|I| - n + 1]$. -/
theorem sum_arcRowProdBPartial_of_subset_mem_arcMinorIdeal {R : Type*} [CommRing R] {s n m : ℕ}
    {M I K : Finset (Fin s)} (hMI : M ⊆ I) (hIK : K.card = I.card) (hmn : m < n)
    (hM : M.card = m) (hn : n ≤ I.card) (g : Fin s → ℕ) :
    ∑ N ∈ (I.powersetCard n).filter (M ⊆ ·),
      arcRowProdBPartial R s s N (fun i ↦ if i ∈ N \ M then 1 else g i) (setMinorPoly R s I K) ∈
      arcMinorIdeal R s s (I.card - n + 1) := by
  have hdiff := sum_arcRowProdBPartial_extension_mem (R := R) K hMI hmn hM hn g
  suffices hterm : arcRowBPartial R s s (I \ M) (n - m)
      (arcRowProdBPartial R s s M g (setMinorPoly R s I K)) ∈
      arcMinorIdeal R s s (I.card - n + 1) by
    simpa using Submodule.add_mem _ hdiff hterm
  rcases setMinorPoly_eq_sum_powersetCard_row (R := R) hMI hIK with ⟨ε, hexp⟩
  rw [hexp, map_sum, map_sum]
  refine Submodule.sum_mem _ fun J _ ↦ ?_
  rw [Units.smul_def, map_zsmul, map_zsmul, zsmul_eq_mul]
  have hdisj : Disjoint M (I \ M) := Finset.disjoint_sdiff
  have hsupp1 : setMinorPoly R s (I \ M) (K \ J) ∈ rowSupportedSubalg R s s (I \ M) :=
    setMinorPoly_mem_rowSupportedSubalg _ _
  have hsupp2 : arcRowProdBPartial R s s M g (setMinorPoly R s M J) ∈
      rowSupportedSubalg R s s M := by
    refine Finset.noncommProd_induction M (fun i ↦ arcRowBPartial R s s {i} (g i)) _
      (fun L : Module.End R (ArcMatPoly R s s) ↦ ∀ x ∈ rowSupportedSubalg R s s M,
        L x ∈ rowSupportedSubalg R s s M)
      (fun _ _ h₁ h₂ x hx ↦ h₁ _ (h₂ x hx)) (fun _ hx ↦ hx)
      (fun i _ x hx ↦ arcRowBPartial_mem_rowSupportedSubalg {i} (g i) hx) _
      (setMinorPoly_mem_rowSupportedSubalg M J)
  rw [arcRowProdBPartial_mul_right_of_disjoint hdisj g _ hsupp1,
    mul_comm _ (setMinorPoly R s (I \ M) (K \ J)),
    arcRowBPartial_mul_right_of_disjoint hdisj.symm (n - m) _ hsupp2,
    arcRowBPartial_eq_arcBPartial_of_mem_rowSupportedSubalg Finset.Subset.rfl (n - m) hsupp1]
  refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ ?_)
  have hmem := arcBPartial_setMinorPoly_mem_arcMinorIdeal (R := R) (I \ M) (K \ J) (n - m)
  have hle : I.card - n + 1 ≤ (I \ M).card := by rw [Finset.card_sdiff_of_subset hMI]; omega
  exact arcMinorIdeal_antitone R s s hle hmem

private lemma rowSupportedSubalg_mono {R : Type*} [CommRing R] {p q : ℕ}
    {U₁ U₂ : Finset (Fin p)} (h : U₁ ⊆ U₂) :
    rowSupportedSubalg R p q U₁ ≤ rowSupportedSubalg R p q U₂ :=
  Algebra.adjoin_mono fun _ ⟨i, j, k, hi, hx⟩ ↦ ⟨i, j, k, h hi, hx⟩

/-- For $L, I, K \subseteq S$ with $|K| = |I|$, $|L| \le n \le |I|$, and $l + |L| < 2n$,
$\sum_{L \subseteq N \subseteq I,\, |N| = n} \bar\partial^l_N \mathcal{A}(I, K) \in
\mathfrak{R}[|I| - n + 1]$. -/
theorem sum_arcRowBPartial_setMinorPoly_mem_arcMinorIdeal {R : Type*} [CommRing R] {s n l : ℕ}
    (L : Finset (Fin s)) {I K : Finset (Fin s)} (hIK : K.card = I.card) (hLn : L.card ≤ n)
    (hnI : n ≤ I.card) (hl : l + L.card < 2 * n) :
    ∑ N ∈ (I.powersetCard n).filter (L ⊆ ·),
      arcRowBPartial R s s N l (setMinorPoly R s I K) ∈
      arcMinorIdeal R s s (I.card - n + 1) := by
  let S_N : Finset (Finset (Fin s)) := (I.powersetCard n).filter (L ⊆ ·)
  let S_M : Finset (Finset (Fin s)) := I.powerset.filter fun M ↦ L ⊆ M ∧ M.card ≤ n
  let G : Finset (Fin s) → Finset (Fin s → ℕ) := fun M ↦
    if n - M.card ≤ l then
      (Finset.piAntidiag M (l - (n - M.card))).filter fun g ↦ ∀ i ∈ M \ L, g i ≠ 1
    else ∅
  let extF : Finset (Fin s) → Finset (Fin s) → (Fin s → ℕ) → (Fin s → ℕ) :=
    fun M N g i ↦ if i ∈ N \ M then 1 else g i
  have hexp : (∑ N ∈ S_N, arcRowBPartial R s s N l (setMinorPoly R s I K)) =
      ∑ p ∈ S_N.sigma (fun N ↦ Finset.piAntidiag N l),
        arcRowProdBPartial R s s p.1 p.2 (setMinorPoly R s I K) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun N _ ↦ ?_
    rw [DFunLike.congr_fun (arcRowBPartial_eq_sum_piAntidiag R s s N l) (setMinorPoly R s I K),
      LinearMap.sum_apply]
  let fwd : (Σ _ : Finset (Fin s), Fin s → ℕ) →
      (Σ _ : (Σ _ : Finset (Fin s), Fin s → ℕ), Finset (Fin s)) := fun p ↦
    let M := L ∪ (p.1.filter fun j ↦ p.2 j ≠ 1)
    ⟨⟨M, fun i ↦ if i ∈ M then p.2 i else 0⟩, p.1⟩
  let bwd : (Σ _ : (Σ _ : Finset (Fin s), Fin s → ℕ), Finset (Fin s)) →
      (Σ _ : Finset (Fin s), Fin s → ℕ) := fun q ↦ ⟨q.2, extF q.1.1 q.2 q.1.2⟩
  have hbij : (∑ p ∈ S_N.sigma (fun N ↦ Finset.piAntidiag N l),
        arcRowProdBPartial R s s p.1 p.2 (setMinorPoly R s I K)) =
      ∑ q ∈ (S_M.sigma G).sigma (fun Mg ↦ (I.powersetCard n).filter (Mg.1 ⊆ ·)),
        arcRowProdBPartial R s s q.2 (extF q.1.1 q.2 q.1.2) (setMinorPoly R s I K) := by
    refine Finset.sum_nbij' fwd bwd (fun p hp ↦ ?_) (fun q hq ↦ ?_)
      (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ ?_)
    · rcases Finset.mem_sigma.mp hp with ⟨hN, hf⟩
      rcases Finset.mem_filter.mp hN with ⟨hNcard, hLN⟩
      rcases Finset.mem_powersetCard.mp hNcard with ⟨hNI, hNc⟩
      rcases Finset.mem_piAntidiag.mp hf with ⟨hf_sum, _⟩
      dsimp only [fwd]
      set M := L ∪ (p.1.filter fun j ↦ p.2 j ≠ 1)
      have hMN : M ⊆ p.1 := Finset.union_subset hLN (Finset.filter_subset _ _)
      have hMc : M.card ≤ n := hNc ▸ Finset.card_le_card hMN
      have hNM_one : ∀ j ∈ p.1 \ M, p.2 j = 1 := fun j hj ↦ by
        rcases Finset.mem_sdiff.mp hj with ⟨hjN, hjM⟩
        by_contra hne
        exact hjM (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjN, hne⟩))
      have hsum_split : (∑ i ∈ M, p.2 i) + (n - M.card) = l := by
        have hs := (Finset.sum_sdiff hMN (f := p.2)).symm
        rw [Finset.sum_congr rfl (g := fun _ ↦ 1) hNM_one, Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_sdiff_of_subset hMN, hNc, hf_sum] at hs
        omega
      refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨?_, ?_⟩,
        Finset.mem_filter.mpr ⟨hNcard, hMN⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hMN.trans hNI),
          Finset.subset_union_left, hMc⟩
      · dsimp only [G]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : n - M.card ≤ l) h]
        refine Finset.mem_filter.mpr ⟨Finset.mem_piAntidiag.mpr ⟨?_, ?_⟩, fun i hi ↦ ?_⟩
        · rw [Finset.sum_congr rfl (g := fun i ↦ p.2 i) fun i hi ↦
            ite_eq_left_iff.mpr fun h ↦ absurd hi h]
          omega
        · intro i hi; by_contra hni; exact hi (ite_eq_right_iff.mpr fun h ↦ absurd h hni)
        · rcases Finset.mem_sdiff.mp hi with ⟨hiM, hiL⟩
          rcases Finset.mem_union.mp hiM with hL | hF
          · exact absurd hL hiL
          · dsimp only
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hiM h]
            exact (Finset.mem_filter.mp hF).2
    · rcases Finset.mem_sigma.mp hq with ⟨hMg, hN⟩
      rcases Finset.mem_sigma.mp hMg with ⟨hM, hg⟩
      rcases Finset.mem_filter.mp hM with ⟨_, hLM, _⟩
      rcases Finset.mem_filter.mp hN with ⟨hNcard, hMN⟩
      rcases Finset.mem_powersetCard.mp hNcard with ⟨_, hNc⟩
      have hle : n - q.1.1.card ≤ l := by
        by_contra hlt; simp only [G, hlt, ↓reduceIte, Finset.notMem_empty] at hg
      simp only [G, hle, ↓reduceIte, Finset.mem_filter, Finset.mem_piAntidiag] at hg
      rcases hg with ⟨⟨hg_sum, hg_supp⟩, _⟩
      dsimp only [bwd]
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hNcard, hLM.trans hMN⟩,
        Finset.mem_piAntidiag.mpr ⟨?_, ?_⟩⟩
      · have hs := (Finset.sum_sdiff hMN (f := extF q.1.1 q.2 q.1.2)).symm
        have h1 : ∑ i ∈ q.2 \ q.1.1, extF q.1.1 q.2 q.1.2 i = n - q.1.1.card := by
          rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun i hi ↦
              ite_eq_left_iff.mpr fun h ↦ absurd hi h,
            Finset.sum_const, smul_eq_mul, mul_one, Finset.card_sdiff_of_subset hMN, hNc]
        have h2 : ∑ i ∈ q.1.1, extF q.1.1 q.2 q.1.2 i = l - (n - q.1.1.card) := by
          rw [Finset.sum_congr rfl (g := q.1.2) fun i hi ↦
            ite_eq_right_iff.mpr fun h ↦ absurd hi (Finset.mem_sdiff.mp h).2, hg_sum]
        change (∑ x ∈ q.2, extF q.1.1 q.2 q.1.2 x) = l
        omega
      · intro i hi
        by_cases hiNM : i ∈ q.2 \ q.1.1
        · exact (Finset.mem_sdiff.mp hiNM).1
        · have hi' : q.1.2 i ≠ 0 := by
            dsimp only [extF] at hi
            rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hiNM] at hi
          exact hMN (hg_supp i hi')
    · rcases p with ⟨N, f⟩
      rcases Finset.mem_sigma.mp hp with ⟨_, hf⟩
      rcases Finset.mem_piAntidiag.mp hf with ⟨_, hf_supp⟩
      refine Sigma.ext rfl (heq_of_eq (funext fun i ↦ ?_))
      dsimp only [bwd, fwd, extF]
      set M := L ∪ (N.filter fun j ↦ f j ≠ 1)
      by_cases hiNM : i ∈ N \ M
      · rcases Finset.mem_sdiff.mp hiNM with ⟨hiN, hiM⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hiNM h]
        by_contra hne
        exact hiM (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiN, fun h1 ↦ hne h1.symm⟩))
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiNM]
        by_cases hiM : i ∈ M
        · exact ite_eq_left_iff.mpr fun h ↦ absurd hiM h
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiM]
          by_contra hne
          exact hiNM (Finset.mem_sdiff.mpr ⟨hf_supp i (Ne.symm hne), hiM⟩)
    · rcases q with ⟨⟨M, g⟩, N⟩
      rcases Finset.mem_sigma.mp hq with ⟨hMg, hN⟩
      rcases Finset.mem_sigma.mp hMg with ⟨hM, hg⟩
      rcases Finset.mem_filter.mp hM with ⟨_, hLM, _⟩
      rcases Finset.mem_filter.mp hN with ⟨_, hMN⟩
      have hle : n - M.card ≤ l := by
        by_contra hlt; simp only [G, hlt, ↓reduceIte, Finset.notMem_empty] at hg
      simp only [G, hle, ↓reduceIte, Finset.mem_filter, Finset.mem_piAntidiag] at hg
      rcases hg with ⟨⟨_, hg_supp⟩, hg_ne1⟩
      have hM_eq : L ∪ (N.filter fun j ↦ extF M N g j ≠ 1) = M := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, extF]
        refine ⟨fun hx ↦ ?_, fun hxM ↦ ?_⟩
        · rcases hx with hxL | ⟨hxN, hne⟩
          · exact hLM hxL
          · by_contra hxM
            exact hne (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_sdiff.mpr ⟨hxN, hxM⟩) h)
        · by_cases hxL : x ∈ L
          · exact Or.inl hxL
          · refine Or.inr ⟨hMN hxM, ?_⟩
            rw [ite_eq_right_iff.mpr fun h ↦ absurd hxM (Finset.mem_sdiff.mp h).2]
            exact hg_ne1 x (Finset.mem_sdiff.mpr ⟨hxM, hxL⟩)
      have hg_eq : (fun i ↦ if i ∈ M then extF M N g i else 0) = g := by
        funext i
        by_cases hiM : i ∈ M
        · simp only [hiM, ↓reduceIte, extF, Finset.mem_sdiff, not_true_eq_false, and_false]
        · simp only [hiM, ↓reduceIte]
          by_contra hne; exact hiM (hg_supp i (Ne.symm hne))
      dsimp only [fwd, bwd]
      exact Sigma.ext (Sigma.ext hM_eq (heq_of_eq (by rw [hM_eq, hg_eq]))) (heq_of_eq rfl)
    · rcases p with ⟨N, f⟩
      dsimp only [fwd]
      refine DFunLike.congr_fun (arcRowProdBPartial_congr R rfl fun i hiN ↦ ?_) _
      dsimp only [extF]
      set M := L ∪ (N.filter fun j ↦ f j ≠ 1)
      by_cases hiM : i ∈ M
      · have hni : i ∉ N \ M := fun h ↦ (Finset.mem_sdiff.mp h).2 hiM
        simp [hiM, hni]
      · have hhi : i ∈ N \ M := Finset.mem_sdiff.mpr ⟨hiN, hiM⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hhi h]
        by_contra hne
        exact hiM (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hiN, hne⟩))
  rw [hexp, hbij, Finset.sum_sigma, Finset.sum_sigma]
  refine Submodule.sum_mem _ fun M hM ↦ Submodule.sum_mem _ fun g hg ↦ ?_
  rcases Finset.mem_filter.mp hM with ⟨hMI_pow, hLM, hMc⟩
  have hMI : M ⊆ I := Finset.mem_powerset.mp hMI_pow
  rcases lt_or_eq_of_le hMc with hlt | heq_n
  · exact sum_arcRowProdBPartial_of_subset_mem_arcMinorIdeal hMI hIK hlt rfl hnI g
  · refine Submodule.sum_mem _ fun N hN ↦ ?_
    rcases Finset.mem_filter.mp hN with ⟨hNcard, hMN⟩
    rcases Finset.mem_powersetCard.mp hNcard with ⟨_, hNc⟩
    have hMN_eq : M = N := Finset.eq_of_subset_of_card_le hMN (by omega)
    rw [← hMN_eq]
    simp only [G, heq_n, Nat.sub_self, zero_le, ↓reduceIte, Nat.sub_zero, Finset.mem_filter,
      Finset.mem_piAntidiag] at hg
    rcases hg with ⟨⟨hg_sum, hg_supp⟩, hg_ne1⟩
    have hprod_eq : arcRowProdBPartial R s s M (extF M M g) = arcRowProdBPartial R s s I g := by
      have h1 : arcRowProdBPartial R s s M (extF M M g) = arcRowProdBPartial R s s M g :=
        arcRowProdBPartial_congr R rfl fun i _ ↦ by simp [extF]
      have h2 : arcRowProdBPartial R s s I g = arcRowProdBPartial R s s M g := by
        conv_lhs => rw [← Finset.union_sdiff_of_subset hMI]
        rw [arcRowProdBPartial_union R Finset.disjoint_sdiff,
          arcRowProdBPartial_eq_one_of_zero (I \ M) g fun i hi ↦ by
            by_contra hne; exact (Finset.mem_sdiff.mp hi).2 (hg_supp i hne), mul_one]
      rw [h1, h2]
    have hcard_lt : (I.filter fun i ↦ g i ≠ 0).card ≤ n - 1 := by
      have hsub : (I.filter fun i ↦ g i ≠ 0) ⊆ M := fun i hi ↦
        hg_supp i (Finset.mem_filter.mp hi).2
      by_contra hge
      have hall : I.filter (fun i ↦ g i ≠ 0) = M :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hpos : ∀ i ∈ M, 1 ≤ g i := fun i hi ↦ by
        rw [← hall] at hi; exact Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hi).2
      have hge2 : ∀ i ∈ M \ L, 2 ≤ g i := fun i hi ↦ by
        have h1 := hpos i (Finset.sdiff_subset hi); have hne := hg_ne1 i hi; omega
      have hs := (Finset.sum_sdiff hLM (f := g)).symm
      change (∑ x ∈ M, g x) = l at hg_sum
      have hsL : L.card ≤ ∑ i ∈ L, g i := by
        simpa using Finset.sum_le_sum fun i hi ↦ hpos i (hLM hi)
      have hsML : 2 * (n - L.card) ≤ ∑ i ∈ M \ L, g i := by
        have h := Finset.sum_le_sum hge2
        simp only [Finset.sum_const, smul_eq_mul] at h
        have hcd : (M \ L).card = n - L.card := by
          rw [Finset.card_sdiff_of_subset hLM, heq_n]
        omega
      omega
    rw [hprod_eq]
    have hmem := arcRowProdBPartial_setMinorPoly_mem_of_filter_card_le (R := R) I K g
      hcard_lt (by omega)
    rwa [show I.card - (n - 1) = I.card - n + 1 by omega] at hmem

/-- For disjoint subsets $J, T \subseteq S$ and $a, b \in \mathbb{N}$,
$\sum_{|I| = |K|,\, J \subseteq I \subseteq T^c} \epsilon(I, K)\,\bar\partial^a \mathcal{A}(I, K)
\,\bar\partial^b_T \mathcal{A}(I^c, K^c) \in \mathfrak{R}[s - |J| - |T| - a]$. -/
theorem sum_laplaceSign_arcBPartial_mul_arcRowBPartial_mem_arcMinorIdeal {R : Type*}
    [CommRing R] {s : ℕ} {T J K : Finset (Fin s)} (hJT : Disjoint J T) (a b : ℕ) :
    ∑ I ∈ (Finset.univ.powersetCard K.card).filter (fun I ↦ J ⊆ I ∧ I ⊆ Tᶜ),
      laplaceSign I K •
        (arcBPartial R s s a (setMinorPoly R s I K) *
          arcRowBPartial R s s T b (setMinorPoly R s Iᶜ Kᶜ)) ∈
      arcMinorIdeal R s s (s - J.card - T.card - a) := by
  let M_B : Matrix (Fin s) (Fin s) (ArcMatPoly R s s) :=
    Matrix.of fun i j ↦ if (i ∈ T ∧ j ∈ K) ∨ (i ∈ J ∧ j ∉ K) then 0 else arcX i j 0
  have hcol_exp : M_B.det =
      ∑ I ∈ (Finset.univ.powersetCard K.card).filter (fun I ↦ J ⊆ I ∧ I ⊆ Tᶜ),
        laplaceSign I K • (setMinorPoly R s I K * setMinorPoly R s Iᶜ Kᶜ) := by
    rw [det_eq_sum_powersetCard_col M_B K, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hcond : J ⊆ I ∧ I ⊆ Tᶜ
    · rcases hcond with ⟨hJI, hITc⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hJI, hITc⟩ h]
      congr 1; congr 1
      · refine minorDet_congr fun i hi j hj ↦ ?_
        have hiT : i ∉ T := Finset.mem_compl.mp (hITc hi)
        simp [M_B, hiT, hj]
      · refine minorDet_congr fun i hi j hj ↦ ?_
        have hjK : j ∉ K := Finset.mem_compl.mp hj
        have hiJ : i ∉ J := fun h ↦ Finset.mem_compl.mp hi (hJI h)
        simp [M_B, hjK, hiJ]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
      by_cases hJI : J ⊆ I
      · have hnot : ¬ I ⊆ Tᶜ := fun h ↦ hcond ⟨hJI, h⟩
        rcases Finset.not_subset.mp hnot with ⟨i₀, hi₀I, hi₀Tc⟩
        have hi₀T : i₀ ∈ T := Finset.notMem_compl.mp hi₀Tc
        rw [minorDet_eq_zero_of_row_zero M_B hi₀I fun j hj ↦ by simp [M_B, hi₀T, hj],
          zero_mul, smul_zero]
      · rcases Finset.not_subset.mp hJI with ⟨i₀, hi₀J, hi₀I⟩
        have hi₀Ic : i₀ ∈ Iᶜ := Finset.mem_compl.mpr hi₀I
        rw [minorDet_eq_zero_of_row_zero M_B hi₀Ic fun j hj ↦ by
          have hjK : j ∉ K := Finset.mem_compl.mp hj
          simp [M_B, hi₀J, hjK], mul_zero, smul_zero]
  have hLHS : arcRowBPartial R s s T b (arcColBPartial R s s K a M_B.det) =
      ∑ I ∈ (Finset.univ.powersetCard K.card).filter (fun I ↦ J ⊆ I ∧ I ⊆ Tᶜ),
        laplaceSign I K •
          (arcBPartial R s s a (setMinorPoly R s I K) *
            arcRowBPartial R s s T b (setMinorPoly R s Iᶜ Kᶜ)) := by
    rw [hcol_exp, map_sum, map_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rcases (Finset.mem_filter.mp hI).2 with ⟨_, hITc⟩
    rw [Units.smul_def, map_zsmul, map_zsmul, ← Units.smul_def]
    congr 1
    have h1 : arcColBPartial R s s K a (setMinorPoly R s I K * setMinorPoly R s Iᶜ Kᶜ) =
        arcBPartial R s s a (setMinorPoly R s I K) * setMinorPoly R s Iᶜ Kᶜ := by
      rw [arcColBPartial_mul_right_of_disjoint disjoint_compl_right a _
          (setMinorPoly_mem_colSupportedSubalg _ _),
        arcColBPartial_eq_arcBPartial_of_mem_colSupportedSubalg Finset.Subset.rfl a
          (setMinorPoly_mem_colSupportedSubalg _ _)]
    have hTI : Disjoint T I :=
      Finset.disjoint_left.mpr fun x hxT hxI ↦ Finset.mem_compl.mp (hITc hxI) hxT
    rw [h1, mul_comm, arcRowBPartial_mul_right_of_disjoint hTI b _
      (arcBPartial_mem_rowSupportedSubalg a (setMinorPoly_mem_rowSupportedSubalg I K)), mul_comm]
  rw [← hLHS, det_eq_sum_powersetCard_row M_B T, map_sum, map_sum]
  refine Submodule.sum_mem _ fun U hU ↦ ?_
  have hUcard : U.card = T.card := (Finset.mem_powersetCard.mp hU).2
  by_cases hUKc : U ⊆ Kᶜ
  · have hTU_eq : minorDet M_B T U = setMinorPoly R s T U := by
      refine minorDet_congr fun i hi j hj ↦ ?_
      have hjK : j ∉ K := Finset.mem_compl.mp (hUKc hj)
      have hiJ : i ∉ J := Finset.disjoint_right.mp hJT hi
      simp [M_B, hjK, hiJ]
    have hJTc : J ⊆ Tᶜ := fun x hx ↦ Finset.mem_compl.mpr (Finset.disjoint_left.mp hJT hx)
    have hcompl_card : Uᶜ.card = Tᶜ.card := by
      have h1 : U.card + Uᶜ.card = s := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      have h2 : T.card + Tᶜ.card = s := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      omega
    rcases minorDet_eq_sum_powersetCard_row M_B hJTc hcompl_card with ⟨ε, hexp⟩
    rw [hTU_eq, hexp, Finset.mul_sum, Units.smul_def, map_zsmul, map_zsmul, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [map_sum, map_sum]
    refine Submodule.sum_mem _ fun V _ ↦ ?_
    by_cases hVK : V ⊆ K
    · have hJV_eq : minorDet M_B J V = setMinorPoly R s J V := by
        refine minorDet_congr fun i hi j hj ↦ ?_
        have hiT : i ∉ T := Finset.disjoint_left.mp hJT hi
        have hjK : j ∈ K := hVK hj
        simp [M_B, hiT, hjK]
      have hrem_eq : minorDet M_B (Tᶜ \ J) (Uᶜ \ V) = setMinorPoly R s (Tᶜ \ J) (Uᶜ \ V) := by
        refine minorDet_congr fun i hi _ _ ↦ ?_
        rcases Finset.mem_sdiff.mp hi with ⟨hiTc, hiJ⟩
        have hiT : i ∉ T := Finset.mem_compl.mp hiTc
        simp [M_B, hiT, hiJ]
      rw [hJV_eq, hrem_eq, Units.smul_def, mul_smul_comm, map_zsmul, map_zsmul, zsmul_eq_mul]
      refine Ideal.mul_mem_left _ _ ?_
      have hKU : Disjoint K U :=
        Finset.disjoint_left.mpr fun x hxK hxU ↦ Finset.mem_compl.mp (hUKc hxU) hxK
      rw [mul_comm (setMinorPoly R s T U),
        arcColBPartial_mul_right_of_disjoint hKU a _ (setMinorPoly_mem_colSupportedSubalg T U),
        arcColBPartial_mul, Finset.sum_mul, map_sum]
      refine Submodule.sum_mem _ fun c _ ↦ ?_
      have hsupp1 : arcColBPartial R s s K c (setMinorPoly R s J V) ∈
          rowSupportedSubalg R s s Tᶜ :=
        rowSupportedSubalg_mono hJTc
          (arcColBPartial_mem_rowSupportedSubalg K c (setMinorPoly_mem_rowSupportedSubalg J V))
      have hsupp2 : arcColBPartial R s s K (a - c) (setMinorPoly R s (Tᶜ \ J) (Uᶜ \ V)) ∈
          rowSupportedSubalg R s s Tᶜ :=
        rowSupportedSubalg_mono Finset.sdiff_subset
          (arcColBPartial_mem_rowSupportedSubalg K (a - c)
            (setMinorPoly_mem_rowSupportedSubalg _ _))
      rw [mul_comm _ (setMinorPoly R s T U),
        arcRowBPartial_mul_right_of_disjoint disjoint_compl_right b _
          (Subalgebra.mul_mem _ hsupp1 hsupp2)]
      refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)
      have hmem := arcColBPartial_setMinorPoly_mem_arcMinorIdeal (R := R) K (Tᶜ \ J) (Uᶜ \ V)
        (a - c)
      have hTc : T.card + Tᶜ.card = s := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      have hcard_sdiff : (Tᶜ \ J).card = Tᶜ.card - J.card := Finset.card_sdiff_of_subset hJTc
      exact arcMinorIdeal_antitone R s s (by omega) hmem
    · rcases Finset.not_subset.mp hVK with ⟨j₀, hj₀V, hj₀K⟩
      rw [minorDet_eq_zero_of_col_zero M_B hj₀V fun i hi ↦ by simp [M_B, hi, hj₀K],
        zero_mul, smul_zero, mul_zero, map_zero, map_zero]
      exact Submodule.zero_mem _
  · rcases Finset.not_subset.mp hUKc with ⟨j₀, hj₀U, hj₀Kc⟩
    have hj₀K : j₀ ∈ K := Finset.notMem_compl.mp hj₀Kc
    rw [minorDet_eq_zero_of_col_zero M_B hj₀U fun i hi ↦ by simp [M_B, hi, hj₀K],
      zero_mul, smul_zero, map_zero, map_zero]
    exact Submodule.zero_mem _

/-- For any subsets $L, K \subseteq S$ and $l + |L| + |K| + 1 \le 2(s - n)$,
$\sum_{N \subseteq L^c,\, |N| = n} \sum_{J \subseteq K^c,\, |J| = n}
\epsilon(N, J)\,\mathcal{A}(N, J)\,\bar\partial^l \mathcal{A}(N^c, J^c) \in
\mathfrak{R}[n + 1]$. -/
theorem sum_laplaceSign_setMinorPoly_mul_arcBPartial_mem_arcMinorIdeal {R : Type*}
    [CommRing R] {s n l : ℕ} (L K : Finset (Fin s))
    (hl : l + L.card + K.card + 1 ≤ 2 * (s - n)) :
    ∑ N ∈ Lᶜ.powersetCard n, ∑ J ∈ Kᶜ.powersetCard n,
      laplaceSign N J •
        (setMinorPoly R s N J * arcBPartial R s s l (setMinorPoly R s Nᶜ Jᶜ)) ∈
      arcMinorIdeal R s s (n + 1) := by
  by_cases hLn : n ≤ Lᶜ.card
  swap
  · rw [Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty]; exact Submodule.zero_mem _
  by_cases hKn : n ≤ Kᶜ.card
  swap
  · refine Submodule.sum_mem _ fun N _ ↦ ?_
    rw [Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty]; exact Submodule.zero_mem _
  have hLs : L.card + Lᶜ.card = s := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hKs : K.card + Kᶜ.card = s := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  set k := K.card
  set m := s - k - n
  let M_D : Finset (Fin s) → Matrix (Fin s) (Fin s) (ArcMatPoly R s s) :=
    fun N ↦ Matrix.of fun i j ↦ if i ∈ N ∧ j ∈ K then 0 else arcX i j 0
  have hN_row : ∀ N ∈ Lᶜ.powersetCard n,
      (∑ J ∈ Kᶜ.powersetCard n, laplaceSign N J •
        (setMinorPoly R s N J * arcBPartial R s s l (setMinorPoly R s Nᶜ Jᶜ))) =
        arcRowBPartial R s s Nᶜ l (M_D N).det := fun N hN ↦ by
    have hNc : N.card = n := (Finset.mem_powersetCard.mp hN).2
    rw [det_eq_sum_powersetCard_row (M_D N) N, hNc, map_sum,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.powersetCard n) (· ⊆ Kᶜ)]
    have hzero : ∑ J ∈ (Finset.univ.powersetCard n).filter (fun J ↦ ¬ J ⊆ Kᶜ),
        arcRowBPartial R s s Nᶜ l
          (laplaceSign N J • (minorDet (M_D N) N J * minorDet (M_D N) Nᶜ Jᶜ)) = 0 := by
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      rcases Finset.not_subset.mp (Finset.mem_filter.mp hJ).2 with ⟨j₀, hj₀J, hj₀Kc⟩
      have hj₀K : j₀ ∈ K := Finset.notMem_compl.mp hj₀Kc
      rw [minorDet_eq_zero_of_col_zero (M_D N) hj₀J fun i hi ↦ by simp [M_D, hi, hj₀K],
        zero_mul, smul_zero, map_zero]
    have hset : (Finset.univ.powersetCard n).filter (· ⊆ Kᶜ) = Kᶜ.powersetCard n := by
      ext J; simp [Finset.mem_powersetCard, and_comm]
    rw [hzero, add_zero, hset]
    refine Finset.sum_congr rfl fun J hJ ↦ ?_
    have hJKc : J ⊆ Kᶜ := (Finset.mem_powersetCard.mp hJ).1
    have h1 : minorDet (M_D N) N J = setMinorPoly R s N J :=
      minorDet_congr fun i _ j hj ↦ by
        have hjK : j ∉ K := Finset.mem_compl.mp (hJKc hj); simp [M_D, hjK]
    have h2 : minorDet (M_D N) Nᶜ Jᶜ = setMinorPoly R s Nᶜ Jᶜ :=
      minorDet_congr fun i hi _ _ ↦ by
        have hiN : i ∉ N := Finset.mem_compl.mp hi; simp [M_D, hiN]
    rw [h1, h2]
    simp_rw [Units.smul_def, map_zsmul]
    congr 1
    conv_rhs =>
      rw [mul_comm, arcRowBPartial_mul_right_of_disjoint disjoint_compl_left l _
          (setMinorPoly_mem_rowSupportedSubalg N J),
        arcRowBPartial_eq_arcBPartial_of_mem_rowSupportedSubalg Finset.Subset.rfl l
          (setMinorPoly_mem_rowSupportedSubalg Nᶜ Jᶜ), mul_comm]
  have hN_col : ∀ N : Finset (Fin s),
      arcRowBPartial R s s Nᶜ l (M_D N).det =
        ∑ I ∈ Nᶜ.powersetCard k, ∑ a ∈ Finset.range (l + 1),
          laplaceSign I K •
            (arcBPartial R s s a (setMinorPoly R s I K) *
              arcRowBPartial R s s (Nᶜ ∩ Iᶜ) (l - a) (setMinorPoly R s Iᶜ Kᶜ)) := fun N ↦ by
    rw [det_eq_sum_powersetCard_col (M_D N) K, map_sum,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.powersetCard k) (· ⊆ Nᶜ)]
    have hzero : ∑ I ∈ (Finset.univ.powersetCard k).filter (fun I ↦ ¬ I ⊆ Nᶜ),
        arcRowBPartial R s s Nᶜ l
          (laplaceSign I K • (minorDet (M_D N) I K * minorDet (M_D N) Iᶜ Kᶜ)) = 0 := by
      refine Finset.sum_eq_zero fun I hI ↦ ?_
      rcases Finset.not_subset.mp (Finset.mem_filter.mp hI).2 with ⟨i₀, hi₀I, hi₀Nc⟩
      have hi₀N : i₀ ∈ N := Finset.notMem_compl.mp hi₀Nc
      rw [minorDet_eq_zero_of_row_zero (M_D N) hi₀I fun j hj ↦ by simp [M_D, hi₀N, hj],
        zero_mul, smul_zero, map_zero]
    have hset : (Finset.univ.powersetCard k).filter (· ⊆ Nᶜ) = Nᶜ.powersetCard k := by
      ext I; simp [Finset.mem_powersetCard, k, and_comm]
    rw [hzero, add_zero, hset]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hINc : I ⊆ Nᶜ := (Finset.mem_powersetCard.mp hI).1
    have h1 : minorDet (M_D N) I K = setMinorPoly R s I K :=
      minorDet_congr fun i hi _ _ ↦ by
        have hiN : i ∉ N := Finset.mem_compl.mp (hINc hi); simp [M_D, hiN]
    have h2 : minorDet (M_D N) Iᶜ Kᶜ = setMinorPoly R s Iᶜ Kᶜ :=
      minorDet_congr fun _ _ j hj ↦ by
        have hjK : j ∉ K := Finset.mem_compl.mp hj; simp [M_D, hjK]
    rw [h1, h2, Units.smul_def, map_zsmul, arcRowBPartial_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Units.smul_def, arcRowBPartial_eq_arcBPartial_of_mem_rowSupportedSubalg hINc a
        (setMinorPoly_mem_rowSupportedSubalg I K),
      arcRowBPartial_inter_of_mem_rowSupportedSubalg Nᶜ (l - a)
        (setMinorPoly_mem_rowSupportedSubalg Iᶜ Kᶜ)]
  rw [Finset.sum_congr rfl hN_row, Finset.sum_congr rfl fun N _ ↦ hN_col N]
  have hswap : (∑ N ∈ Lᶜ.powersetCard n, ∑ I ∈ Nᶜ.powersetCard k, ∑ a ∈ Finset.range (l + 1),
        laplaceSign I K • (arcBPartial R s s a (setMinorPoly R s I K) *
          arcRowBPartial R s s (Nᶜ ∩ Iᶜ) (l - a) (setMinorPoly R s Iᶜ Kᶜ))) =
      ∑ a ∈ Finset.range (l + 1), ∑ J ∈ L.powerset,
        ∑ I ∈ (Finset.univ.powersetCard k).filter (fun I ↦ I ∩ L = J),
          ∑ N ∈ (Iᶜ ∩ Lᶜ).powersetCard n,
            laplaceSign I K • (arcBPartial R s s a (setMinorPoly R s I K) *
              arcRowBPartial R s s (Iᶜ \ N) (l - a) (setMinorPoly R s Iᶜ Kᶜ)) := by
    have hNI : (∑ N ∈ Lᶜ.powersetCard n, ∑ I ∈ Nᶜ.powersetCard k, ∑ a ∈ Finset.range (l + 1),
          laplaceSign I K • (arcBPartial R s s a (setMinorPoly R s I K) *
            arcRowBPartial R s s (Nᶜ ∩ Iᶜ) (l - a) (setMinorPoly R s Iᶜ Kᶜ))) =
        ∑ I ∈ Finset.univ.powersetCard k, ∑ N ∈ (Iᶜ ∩ Lᶜ).powersetCard n,
          ∑ a ∈ Finset.range (l + 1),
            laplaceSign I K • (arcBPartial R s s a (setMinorPoly R s I K) *
              arcRowBPartial R s s (Iᶜ \ N) (l - a) (setMinorPoly R s Iᶜ Kᶜ)) := by
      have hsL := (Finset.sum_sigma (Lᶜ.powersetCard n) (fun N ↦ Nᶜ.powersetCard k)
        (fun p ↦ ∑ a ∈ Finset.range (l + 1), laplaceSign p.2 K •
          (arcBPartial R s s a (setMinorPoly R s p.2 K) *
            arcRowBPartial R s s (p.1ᶜ ∩ p.2ᶜ) (l - a) (setMinorPoly R s p.2ᶜ Kᶜ)))).symm
      have hsR := (Finset.sum_sigma (Finset.univ.powersetCard k)
        (fun I ↦ (Iᶜ ∩ Lᶜ).powersetCard n)
        (fun q ↦ ∑ a ∈ Finset.range (l + 1), laplaceSign q.1 K •
          (arcBPartial R s s a (setMinorPoly R s q.1 K) *
            arcRowBPartial R s s (q.1ᶜ \ q.2) (l - a) (setMinorPoly R s q.1ᶜ Kᶜ)))).symm
      rw [hsL, hsR]
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩)
        (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun p _ ↦ ?_)
      · rcases Finset.mem_sigma.mp hp with ⟨hN, hI⟩
        rcases Finset.mem_powersetCard.mp hN with ⟨hNLc, hNc⟩
        rcases Finset.mem_powersetCard.mp hI with ⟨hINc, hIc⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIc⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_inter (fun x hx ↦ ?_) hNLc, hNc⟩⟩
        exact Finset.mem_compl.mpr fun hxI ↦ Finset.mem_compl.mp (hINc hxI) hx
      · rcases Finset.mem_sigma.mp hq with ⟨hI, hN⟩
        rcases Finset.mem_powersetCard.mp hI with ⟨_, hIc⟩
        rcases Finset.mem_powersetCard.mp hN with ⟨hNIL, hNc⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨hNIL.trans Finset.inter_subset_right, hNc⟩,
          Finset.mem_powersetCard.mpr ⟨fun x hxI ↦ ?_, hIc⟩⟩
        exact Finset.mem_compl.mpr fun hxN ↦ Finset.mem_compl.mp
          ((Finset.subset_inter_iff.mp hNIL).1 hxN) hxI
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [show p.1ᶜ ∩ p.2ᶜ = p.2ᶜ \ p.1 by ext x; simp [Finset.mem_sdiff, and_comm]]
    rw [hNI]
    trans ∑ a ∈ Finset.range (l + 1), ∑ I ∈ Finset.univ.powersetCard k,
      ∑ N ∈ (Iᶜ ∩ Lᶜ).powersetCard n,
        laplaceSign I K • (arcBPartial R s s a (setMinorPoly R s I K) *
          arcRowBPartial R s s (Iᶜ \ N) (l - a) (setMinorPoly R s Iᶜ Kᶜ))
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun I _ ↦ Finset.sum_comm
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun I ↦ I ∩ L)
        (fun I _ ↦ Finset.mem_powerset.mpr Finset.inter_subset_right)]
  rw [hswap]
  refine Submodule.sum_mem _ fun a ha ↦ Submodule.sum_mem _ fun J hJL_pow ↦ ?_
  have hal : a ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hJL : J ⊆ L := Finset.mem_powerset.mp hJL_pow
  have hJcard_le : J.card ≤ L.card := Finset.card_le_card hJL
  by_cases hcase : (l - a) + (L.card - J.card) < 2 * m
  · refine Submodule.sum_mem _ fun I hI ↦ ?_
    rcases Finset.mem_filter.mp hI with ⟨hIk, hIL⟩
    have hIc_card : Iᶜ.card = s - k := by
      have h1 : I.card + Iᶜ.card = s := by rw [Finset.card_add_card_compl, Fintype.card_fin]
      have h2 : I.card = k := (Finset.mem_powersetCard.mp hIk).2
      omega
    have hKc_card : Kᶜ.card = Iᶜ.card := by omega
    have hLIc_card : (Iᶜ ∩ L).card = L.card - J.card := by
      have heq : Iᶜ ∩ L = L \ J := by
        ext x; simp only [Finset.mem_inter, Finset.mem_compl, Finset.mem_sdiff]
        exact ⟨fun ⟨hxI, hxL⟩ ↦ ⟨hxL, fun hxJ ↦ hxI (Finset.mem_inter.mp (hIL ▸ hxJ)).1⟩,
          fun ⟨hxL, hxJ⟩ ↦ ⟨fun hxI ↦ hxJ (hIL ▸ Finset.mem_inter.mpr ⟨hxI, hxL⟩), hxL⟩⟩
      rw [heq, Finset.card_sdiff_of_subset hJL]
    have hbij_N : (∑ N ∈ (Iᶜ ∩ Lᶜ).powersetCard n,
          arcRowBPartial R s s (Iᶜ \ N) (l - a) (setMinorPoly R s Iᶜ Kᶜ)) =
        ∑ T ∈ (Iᶜ.powersetCard m).filter (Iᶜ ∩ L ⊆ ·),
          arcRowBPartial R s s T (l - a) (setMinorPoly R s Iᶜ Kᶜ) := by
      refine Finset.sum_nbij' (fun N ↦ Iᶜ \ N) (fun T ↦ Iᶜ \ T)
        (fun N hN ↦ ?_) (fun T hT ↦ ?_) (fun N hN ↦ ?_) (fun T hT ↦ ?_) (fun _ _ ↦ rfl)
      · rcases Finset.mem_powersetCard.mp hN with ⟨hNIL, hNc⟩
        have hNIc : N ⊆ Iᶜ := hNIL.trans Finset.inter_subset_left
        have hNLc : N ⊆ Lᶜ := hNIL.trans Finset.inter_subset_right
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, ?_⟩,
          fun x hx ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).1,
            fun hxN ↦ Finset.mem_compl.mp (hNLc hxN) (Finset.mem_inter.mp hx).2⟩⟩
        rw [Finset.card_sdiff_of_subset hNIc, hIc_card, hNc]
      · rcases Finset.mem_filter.mp hT with ⟨hTm, hLT⟩
        rcases Finset.mem_powersetCard.mp hTm with ⟨hTIc, hTc⟩
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_inter Finset.sdiff_subset fun x hx ↦ ?_,
          by rw [Finset.card_sdiff_of_subset hTIc, hIc_card, hTc]; omega⟩
        rcases Finset.mem_sdiff.mp hx with ⟨hxIc, hxT⟩
        exact Finset.mem_compl.mpr fun hxL ↦ hxT (hLT (Finset.mem_inter.mpr ⟨hxIc, hxL⟩))
      · exact Finset.sdiff_sdiff_eq_self ((Finset.mem_powersetCard.mp hN).1.trans
          Finset.inter_subset_left)
      · exact Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
    rw [← Finset.smul_sum, ← Finset.mul_sum, hbij_N, Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ ?_)
    by_cases hLle : (Iᶜ ∩ L).card ≤ m
    · have hmem := sum_arcRowBPartial_setMinorPoly_mem_arcMinorIdeal (R := R) (Iᶜ ∩ L)
        hKc_card hLle (by omega) (by rw [hLIc_card]; exact hcase)
      rwa [show Iᶜ.card - m + 1 = n + 1 by omega] at hmem
    · rw [show (Iᶜ.powersetCard m).filter (Iᶜ ∩ L ⊆ ·) = ∅ from Finset.filter_eq_empty_iff.mpr
        fun T hT hsub ↦ hLle ((Finset.card_le_card hsub).trans
          (Finset.mem_powersetCard.mp hT).2.le), Finset.sum_empty]
      exact Submodule.zero_mem _
  · have hbij_TI : (∑ I ∈ (Finset.univ.powersetCard k).filter (fun I ↦ I ∩ L = J),
          ∑ N ∈ (Iᶜ ∩ Lᶜ).powersetCard n,
            laplaceSign I K • (arcBPartial R s s a (setMinorPoly R s I K) *
              arcRowBPartial R s s (Iᶜ \ N) (l - a) (setMinorPoly R s Iᶜ Kᶜ))) =
        ∑ T ∈ (Jᶜ.powersetCard m).filter (L \ J ⊆ ·),
          ∑ I ∈ (Finset.univ.powersetCard k).filter (fun I ↦ J ⊆ I ∧ I ⊆ Tᶜ),
            laplaceSign I K • (arcBPartial R s s a (setMinorPoly R s I K) *
              arcRowBPartial R s s T (l - a) (setMinorPoly R s Iᶜ Kᶜ)) := by
      have hsL := (Finset.sum_sigma
        ((Finset.univ.powersetCard k).filter (fun I ↦ I ∩ L = J))
        (fun I ↦ (Iᶜ ∩ Lᶜ).powersetCard n)
        (fun p ↦ laplaceSign p.1 K • (arcBPartial R s s a (setMinorPoly R s p.1 K) *
          arcRowBPartial R s s (p.1ᶜ \ p.2) (l - a) (setMinorPoly R s p.1ᶜ Kᶜ)))).symm
      have hsR := (Finset.sum_sigma
        ((Jᶜ.powersetCard m).filter (L \ J ⊆ ·))
        (fun T ↦ (Finset.univ.powersetCard k).filter (fun I ↦ J ⊆ I ∧ I ⊆ Tᶜ))
        (fun q ↦ laplaceSign q.2 K • (arcBPartial R s s a (setMinorPoly R s q.2 K) *
          arcRowBPartial R s s q.1 (l - a) (setMinorPoly R s q.2ᶜ Kᶜ)))).symm
      rw [hsL, hsR]
      refine Finset.sum_nbij' (fun p ↦ ⟨p.1ᶜ \ p.2, p.1⟩) (fun q ↦ ⟨q.2, q.2ᶜ \ q.1⟩)
        (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
      · rcases Finset.mem_sigma.mp hp with ⟨hI, hN⟩
        rcases Finset.mem_filter.mp hI with ⟨hIk, hIL⟩
        rcases Finset.mem_powersetCard.mp hN with ⟨hNIL, hNc⟩
        have hNIc : p.2 ⊆ p.1ᶜ := hNIL.trans Finset.inter_subset_left
        have hNLc : p.2 ⊆ Lᶜ := hNIL.trans Finset.inter_subset_right
        have hIc_card : p.1ᶜ.card = s - k := by
          have h1 : p.1.card + p.1ᶜ.card = s := by rw [Finset.card_add_card_compl, Fintype.card_fin]
          have h2 : p.1.card = k := (Finset.mem_powersetCard.mp hIk).2
          omega
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩, fun x hx ↦ ?_⟩,
          Finset.mem_filter.mpr ⟨hIk, hIL ▸ Finset.inter_subset_left, fun x hxI ↦ ?_⟩⟩
        · exact Finset.mem_compl.mpr fun hxJ ↦
            Finset.mem_compl.mp (Finset.mem_sdiff.mp hx).1 (Finset.mem_inter.mp (hIL ▸ hxJ)).1
        · rw [Finset.card_sdiff_of_subset hNIc, hIc_card, hNc]
        · rcases Finset.mem_sdiff.mp hx with ⟨hxL, hxJ⟩
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr fun hxI ↦
            hxJ (hIL ▸ Finset.mem_inter.mpr ⟨hxI, hxL⟩), fun hxN ↦
            Finset.mem_compl.mp (hNLc hxN) hxL⟩
        · exact Finset.mem_compl.mpr fun hxT ↦ Finset.mem_compl.mp (Finset.mem_sdiff.mp hxT).1 hxI
      · rcases Finset.mem_sigma.mp hq with ⟨hT, hI⟩
        rcases Finset.mem_filter.mp hT with ⟨hTm, hLJT⟩
        rcases Finset.mem_powersetCard.mp hTm with ⟨_, hTc⟩
        rcases Finset.mem_filter.mp hI with ⟨hIk, hJI, hITc⟩
        have hTIc : q.1 ⊆ q.2ᶜ := fun x hxT ↦
          Finset.mem_compl.mpr fun hxI ↦ Finset.mem_compl.mp (hITc hxI) hxT
        have hIc_card : q.2ᶜ.card = s - k := by
          have h1 : q.2.card + q.2ᶜ.card = s := by rw [Finset.card_add_card_compl, Fintype.card_fin]
          have h2 : q.2.card = k := (Finset.mem_powersetCard.mp hIk).2
          omega
        have hIL_eq : q.2 ∩ L = J := by
          refine Finset.Subset.antisymm (fun x hx ↦ ?_) (Finset.subset_inter hJI hJL)
          rcases Finset.mem_inter.mp hx with ⟨hxI, hxL⟩
          by_contra hxJ
          exact Finset.mem_compl.mp (hITc hxI) (hLJT (Finset.mem_sdiff.mpr ⟨hxL, hxJ⟩))
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hIk, hIL_eq⟩,
          Finset.mem_powersetCard.mpr ⟨Finset.subset_inter Finset.sdiff_subset fun x hx ↦ ?_, ?_⟩⟩
        · rcases Finset.mem_sdiff.mp hx with ⟨hxIc, hxT⟩
          refine Finset.mem_compl.mpr fun hxL ↦ hxT (hLJT (Finset.mem_sdiff.mpr ⟨hxL, fun hxJ ↦
            Finset.mem_compl.mp hxIc (hJI hxJ)⟩))
        · rw [Finset.card_sdiff_of_subset hTIc, hIc_card, hTc]; omega
      · rcases Finset.mem_sigma.mp hp with ⟨_, hN⟩
        have hNIc : p.2 ⊆ p.1ᶜ := (Finset.mem_powersetCard.mp hN).1.trans Finset.inter_subset_left
        exact Sigma.ext rfl (heq_of_eq (Finset.sdiff_sdiff_eq_self hNIc))
      · rcases Finset.mem_sigma.mp hq with ⟨_, hI⟩
        rcases Finset.mem_filter.mp hI with ⟨_, _, hITc⟩
        have hTIc : q.1 ⊆ q.2ᶜ := fun x hxT ↦
          Finset.mem_compl.mpr fun hxI ↦ Finset.mem_compl.mp (hITc hxI) hxT
        exact Sigma.ext (Finset.sdiff_sdiff_eq_self hTIc) (heq_of_eq rfl)
    rw [hbij_TI]
    refine Submodule.sum_mem _ fun T hT ↦ ?_
    rcases Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1 with ⟨hTJc, hTc⟩
    have hJT : Disjoint J T :=
      Finset.disjoint_right.mpr fun x hxT hxJ ↦ Finset.mem_compl.mp (hTJc hxT) hxJ
    have hmem := sum_laplaceSign_arcBPartial_mul_arcRowBPartial_mem_arcMinorIdeal
      (R := R) (K := K) hJT a (l - a)
    exact arcMinorIdeal_antitone R s s (by omega) hmem

end DeterminantalRelations

end Papers.arxiv_2108_06864
