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

public import Papers.arxiv_2106_07962.ParityCheckDist

/-!
# Linear MDS Codes from Gray Images over $R_{2,q}$ (Example 3 and Table 2)

Formal verification of Example 3 (`main.tex:375-388`) and all seven MDS rows of Table 2
(`main.tex:679-691`, including repaired Row 6 parameters $[18, 16, 3]$ instead of $[18, 6, 3]$)
of Islam, Martínez-Moro, and Prakash (`arXiv:2106.07962v1`).

Every code is proved cyclic over $R_{2,q}$, shown to satisfy $g_1, g_2 \mid x^n - 1$, verified to
have exact dimension $k$ and minimum Hamming distance $d = 2n - k + 1$, and certified as
`TauCeti.IsMDS` via `ParityCheckDist.isMDS_of_checkIncreasing` and
`TauCeti.IsMDS.hammingMinDist_eq` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2106_07962.example3`: $[10, 6, 5]$ MDS code over $\mathbb{F}_{11}$ with
  $M = \begin{psmallmatrix} 9 & 2 \\ 2 & 2 \end{psmallmatrix}$ and explicit factorization of
  $x^5 - 1$.
- `Papers.arxiv_2106_07962.table2_row1` – `Papers.arxiv_2106_07962.table2_row7`: all seven
  MDS codes in Table 2 over $\mathbb{F}_7$, $\mathbb{F}_{11}$, $\mathbb{F}_{19}$, and
  $\mathbb{F}_{23}$ with $M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$.
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2106_07962

local instance instFactPrimeSevenMDS : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instFactPrimeElevenMDS : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrimeNineteenMDS : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance instFactPrimeTwentyThreeMDS : Fact (Nat.Prime 23) := ⟨by decide⟩

/-! ### Private polynomial-factorization and parity-check reflection helpers -/

private def polyMulCheck {R : Type*} [Ring R] [DecidableEq R]
    (A B : List R) (n : ℕ) : Bool :=
  (List.range (A.length + B.length + n + 1)).all fun k ↦
    let lhs : R := ((List.range (k + 1)).map fun i ↦
      (A.reverse[i]?).getD 0 * (B.reverse[k - i]?).getD 0).sum
    let rhs : R := (if k = n then 1 else 0) - (if k = 0 then 1 else 0)
    lhs == rhs

private lemma list_sum_map_range {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    ∀ m : ℕ, ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ,
      list_sum_map_range f m]
    simp

private lemma coeff_polyFromDesc_eq_zero_of_le {R : Type*} [Semiring R] (L : List R) {k : ℕ}
    (hk : L.length ≤ k) : (polyFromDesc L).coeff k = 0 := by
  rw [coeff_polyFromDesc, List.getElem?_eq_none (by simpa using hk)]
  rfl

private lemma polyFromDesc_mul_eq_X_pow_sub_one {R : Type*} [CommRing R] [DecidableEq R]
    (A B : List R) (n : ℕ) (hchk : polyMulCheck A B n = true) :
    polyFromDesc A * polyFromDesc B = X ^ n - 1 := by
  ext k
  by_cases hk : k < A.length + B.length + n + 1
  · have hall := List.all_eq_true.mp hchk k (List.mem_range.mpr hk)
    dsimp only at hall
    rw [beq_iff_eq] at hall
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (f := fun a b ↦ (polyFromDesc A).coeff a * (polyFromDesc B).coeff b),
      Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    simp_rw [coeff_polyFromDesc]
    rwa [← list_sum_map_range (fun i ↦ (A.reverse[i]?).getD 0 * (B.reverse[k - i]?).getD 0)]
  · have hk_ab : A.length + B.length ≤ k := by omega
    have hmul0 : (polyFromDesc A * polyFromDesc B).coeff k = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : A.length ≤ x.1
      · rw [coeff_polyFromDesc_eq_zero_of_le A h1, zero_mul]
      · have h2 : B.length ≤ x.2 := by omega
        rw [coeff_polyFromDesc_eq_zero_of_le B h2, mul_zero]
    rw [hmul0, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), sub_zero]

private lemma reverse_polyFromDesc_cons {R : Type*} [Semiring R] {a : R} (ha : a ≠ 0)
    (L : List R) :
    (polyFromDesc (a :: L)).reverse = polyFromDesc (a :: L).reverse := by
  ext k
  rw [Polynomial.coeff_reverse, natDegree_polyFromDesc_cons ha L, coeff_polyFromDesc,
    coeff_polyFromDesc, List.reverse_reverse]
  by_cases hk : k ≤ L.length
  · have hrev : Polynomial.revAt L.length k = L.length - k := Polynomial.revAt_le hk
    have hlt1 : L.length - k < (a :: L).reverse.length := by
      rw [List.length_reverse, List.length_cons]
      omega
    have hlt2 : k < (a :: L).length := by
      rw [List.length_cons]
      omega
    rw [hrev, List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
      Option.getD_some, Option.getD_some, List.getElem_reverse]
    congr 1
    rw [List.length_cons]
    omega
  · have hrev : Polynomial.revAt L.length k = k := by
      change (if k ≤ L.length then L.length - k else k) = k
      exact ite_eq_right_iff.mpr (fun h ↦ absurd h hk)
    have hge1 : (a :: L).reverse.length ≤ k := by
      rw [List.length_reverse, List.length_cons]
      omega
    have hge2 : (a :: L).length ≤ k := by
      rw [List.length_cons]
      omega
    rw [hrev, List.getElem?_eq_none hge1, List.getElem?_eq_none hge2]

private lemma reverse_polyFromDesc_reverse {R : Type*} [Semiring R] {L : List R}
    (hne : L ≠ []) (hlast : L.getLast hne ≠ 0) :
    (polyFromDesc L.reverse).reverse = polyFromDesc L := by
  have hrev_eq : L.reverse = L.getLast hne :: L.dropLast.reverse := by
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    simp
  rw [hrev_eq, reverse_polyFromDesc_cons hlast, ← hrev_eq, List.reverse_reverse]

private lemma isParityCheckMatrix_shiftMatrixFromDesc_of_natDegree {F : Type*} [Field F]
    {n d : ℕ} [NeZero n] {g h : F[X]} (hgh : g * h = X ^ n - 1) (hd : g.natDegree = d)
    {L : List F} (hL : h.reverse = polyFromDesc L) :
    (TauCeti.cyclicCodeOfGenPoly n g).IsParityCheckMatrix (shiftMatrixFromDesc n d L) :=
  hd ▸ isParityCheckMatrix_shiftMatrixFromDesc hgh hL

private lemma table2_zmod_mds (q n N k d : ℕ) [Fact (Nat.Prime q)] [NeZero n]
    (hq_odd : q ≠ 2) (hdivq : 2 ∣ Fintype.card (ZMod q) - 1) (hn1 : 1 ≤ n) (hN : 2 * n = N)
    (hk_pos : 0 < k) (hd_eq : N - k + 1 = d) (h2q : (2 : ZMod q) ≠ 0)
    (M : Matrix (Fin 2) (Fin 2) (ZMod q)) (γ : ZMod q) (hγ : γ ≠ 0)
    (hMMT : M * Mᵀ = γ • (1 : Matrix (Fin 2) (Fin 2) (ZMod q)))
    (hcγ : ∃ c : ZMod q, c ≠ 0 ∧ γ ^ 2 = c ^ 2)
    (L₁ L₂ Lh₁ Lh₂ : List (ZMod q))
    (hne₁ : Lh₁ ≠ []) (hl₁ : Lh₁.getLast hne₁ ≠ 0)
    (hne₂ : Lh₂ ≠ []) (hl₂ : Lh₂.getLast hne₂ ≠ 0)
    (hmul₁ : polyMulCheck ((1 : ZMod q) :: L₁) Lh₁.reverse n = true)
    (hmul₂ : polyMulCheck ((1 : ZMod q) :: L₂) Lh₂.reverse n = true)
    (hk_eq : (n - L₁.length) + (n - L₂.length) = k)
    (hcheck : checkIncreasingFrom
      (flatGrayParityMatrix2 M
        (shiftMatrixFromDesc n L₁.length Lh₁)
        (shiftMatrixFromDesc n L₂.length Lh₂))
      (N - k) 0 [] = true) :
    let α : Fin 2 → ZMod q := twoRoots (ZMod q)
    have hα : Function.Injective α := twoRoots_injective h2q
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod q)
    let g₁ : (ZMod q)[X] := polyFromDesc ((1 : ZMod q) :: L₁)
    let g₂ : (ZMod q)[X] := polyFromDesc ((1 : ZMod q) :: L₂)
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂]
    Nat.Prime q ∧ q ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod q) - 1 ∧ 1 ≤ n ∧ IsUnit M ∧
      M * Mᵀ = γ • 1 ∧ γ ≠ 0 ∧ (∃ c : ZMod q, c ≠ 0 ∧ γ ^ 2 = c ^ 2) ∧
      2 * n = N ∧ Module.finrank (ZMod q) (grayImage α hα hroots M code) = k ∧
      g₁ ∣ X ^ n - 1 ∧ g₂ ∣ X ^ n - 1 ∧ TauCeti.IsCyclicCode code ∧
      (grayImage α hα hroots M code : Set (Fin (2 * n) → ZMod q)).hammingMinDist = d ∧
      TauCeti.IsMDS (grayImage α hα hroots M code) := by
  intro α hα hroots g₁ g₂ code
  subst hN
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul hγ hMMT
  let h₁ : (ZMod q)[X] := polyFromDesc Lh₁.reverse
  let h₂ : (ZMod q)[X] := polyFromDesc Lh₂.reverse
  have hgh₁ : g₁ * h₁ = X ^ n - 1 := polyFromDesc_mul_eq_X_pow_sub_one _ _ n hmul₁
  have hgh₂ : g₂ * h₂ = X ^ n - 1 := polyFromDesc_mul_eq_X_pow_sub_one _ _ n hmul₂
  have hd₁ : g₁ ∣ X ^ n - 1 := ⟨h₁, hgh₁.symm⟩
  have hd₂ : g₂ ∣ X ^ n - 1 := ⟨h₂, hgh₂.symm⟩
  have hcyc : TauCeti.IsCyclicCode code := by
    dsimp only [code]
    rw [show ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂] =
        (fun i : Fin 2 ↦ TauCeti.cyclicCodeOfGenPoly n (![g₁, g₂] i)) from
      funext fun i ↦ by fin_cases i <;> rfl]
    exact isCyclicCode_directSum_cyclic α hα hroots ![g₁, g₂] fun i ↦ by
      fin_cases i <;> assumption
  have hdim : Module.finrank (ZMod q) (grayImage α hα hroots M code) = k := by
    rw [finrank_grayImage_directSum_cyclic_e2 α hα hroots hunit hd₁ hd₂,
      natDegree_polyFromDesc_cons one_ne_zero L₁,
      natDegree_polyFromDesc_cons one_ne_zero L₂, hk_eq]
  have hne_bot : grayImage α hα hroots M code ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim
    omega
  have hH₁ := isParityCheckMatrix_shiftMatrixFromDesc_of_natDegree hgh₁
    (natDegree_polyFromDesc_cons one_ne_zero L₁) (reverse_polyFromDesc_reverse hne₁ hl₁)
  have hH₂ := isParityCheckMatrix_shiftMatrixFromDesc_of_natDegree hgh₂
    (natDegree_polyFromDesc_cons one_ne_zero L₂) (reverse_polyFromDesc_reverse hne₂ hl₂)
  have hH := isParityCheckMatrix_flatGrayParityMatrix2 α hα hroots hγ hMMT hH₁ hH₂
  have hmds : TauCeti.IsMDS (grayImage α hα hroots M code) :=
    isMDS_of_checkIncreasing hne_bot hH hdim hcheck
  have hdist :
      (grayImage α hα hroots M code : Set (Fin (2 * n) → ZMod q)).hammingMinDist = d := by
    rw [hmds.hammingMinDist_eq, Fintype.card_fin, hdim]
    omega
  exact ⟨Fact.out, hq_odd, le_rfl, hdivq, hn1, hunit, hMMT, hγ, hcγ, rfl, hdim, hd₁, hd₂,
    hcyc, hdist, hmds⟩

/-! ### Example 3 (`main.tex:375-388`) -/

/-- **Example 3 (`main.tex:375-388`)**: over $R_{2,11}$ with $n = 5$,
$x^5 - 1 = (x+2)(x+6)(x+7)(x+8)(x+10)$, $g_1(x) = (x+8)(x+10) = x^2 + 7x + 3$,
$g_2(x) = (x+6)(x+7) = x^2 + 2x + 9$, and
$M = \begin{psmallmatrix} 9 & 2 \\ 2 & 2 \end{psmallmatrix}$ ($M M^T = 8 I_2$, $8^2 = 3^2$),
the Gray image $\varphi(\mathcal{C})$ is a $[10, 6, 5]$ MDS linear code over $\mathbb{F}_{11}$. -/
theorem example3 :
    let α : Fin 2 → ZMod 11 := twoRoots (ZMod 11)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 11) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 11)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 11) := Matrix.of ![![9, 2], ![2, 2]]
    let g₁ : (ZMod 11)[X] := polyFromDesc ([1, 7, 3] : List (ZMod 11))
    let g₂ : (ZMod 11)[X] := polyFromDesc ([1, 2, 9] : List (ZMod 11))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 5 g₁, TauCeti.cyclicCodeOfGenPoly 5 g₂]
    Nat.Prime 11 ∧ 11 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 11) - 1 ∧ 1 ≤ 5 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 11) • 1 ∧ (8 : ZMod 11) ≠ 0 ∧ (∃ c : ZMod 11, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      (X ^ 5 - 1 : (ZMod 11)[X]) = (X + 2) * (X + 6) * (X + 7) * (X + 8) * (X + 10) ∧
      g₁ = (X + 8) * (X + 10) ∧ g₂ = (X + 6) * (X + 7) ∧
      2 * 5 = 10 ∧ Module.finrank (ZMod 11) (grayImage α hα hroots M code) = 6 ∧
      g₁ ∣ X ^ 5 - 1 ∧ g₂ ∣ X ^ 5 - 1 ∧ TauCeti.IsCyclicCode code ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 5) → ZMod 11)).hammingMinDist = 5 ∧
      TauCeti.IsMDS (grayImage α hα hroots M code) := by
  intro α hα hroots M g₁ g₂ code
  have hmain := table2_zmod_mds 11 5 10 6 5 (by decide) (by decide) (by omega) rfl (by omega)
    rfl (by decide) M 8 (by decide) (by ext i j; fin_cases i <;> fin_cases j <;> decide)
    ⟨3, by decide, by decide⟩ [7, 3] [2, 9] [7, 2, 4, 1] [6, 6, 9, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  have hC : ∀ x : ZMod 11, x = 0 → (C x : (ZMod 11)[X]) = 0 := fun x hx ↦ by rw [hx, map_zero]
  have hfac : (X ^ 5 - 1 : (ZMod 11)[X]) =
      (X + 2) * (X + 6) * (X + 7) * (X + 8) * (X + 10) := by
    rw [← sub_eq_zero]
    ring_nf
    simp only [← map_ofNat Polynomial.C]
    rw [hC 6721 (by decide), hC 6952 (by decide), hC 2508 (by decide),
      hC 418 (by decide), hC 33 (by decide)]
    ring
  have hg1_eq : g₁ = (X + 8) * (X + 10) := by
    simp only [g₁, polyFromDesc_triple, map_one, map_ofNat, one_mul]
    rw [← sub_eq_zero]
    ring_nf
    simp only [← map_ofNat Polynomial.C]
    rw [hC 77 (by decide), hC 11 (by decide)]
    ring
  have hg2_eq : g₂ = (X + 6) * (X + 7) := by
    simp only [g₂, polyFromDesc_triple, map_one, map_ofNat, one_mul]
    rw [← sub_eq_zero]
    ring_nf
    simp only [← map_ofNat Polynomial.C]
    rw [hC 33 (by decide), hC 11 (by decide)]
    ring
  rcases hmain with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hfac, hg1_eq, hg2_eq, h10, h11, h12, h13, h14, h15,
    h16⟩

/-! ### Table 2: Linear MDS codes over $R_{2,q}$ (`main.tex:679-691`) -/

/-- **Table 2, Row 1 (`main.tex:679`)**: $q = 7$, $n = 3$, $g_1(x) = x + 3$, $g_2(x) = x + 5$,
and $M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$, producing a $[6, 4, 3]$ MDS
cyclic Gray image over $\mathbb{F}_7$. -/
theorem table2_row1 :
    let α : Fin 2 → ZMod 7 := twoRoots (ZMod 7)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 7)[X] := polyFromDesc ([1, 3] : List (ZMod 7))
    let g₂ : (ZMod 7)[X] := polyFromDesc ([1, 5] : List (ZMod 7))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 3 g₁, TauCeti.cyclicCodeOfGenPoly 3 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧ 1 ≤ 3 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 7) • 1 ∧ (8 : ZMod 7) ≠ 0 ∧ (∃ c : ZMod 7, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 3 = 6 ∧ Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 4 ∧
      g₁ ∣ X ^ 3 - 1 ∧ g₂ ∣ X ^ 3 - 1 ∧ TauCeti.IsCyclicCode code ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 3) → ZMod 7)).hammingMinDist = 3 ∧
      TauCeti.IsMDS (grayImage α hα hroots M code) :=
  table2_zmod_mds 7 3 6 4 3 (by decide) (by decide) (by omega) rfl (by omega) rfl (by decide)
    (Matrix.of ![![-2, 2], ![2, 2]]) 8 (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) ⟨1, by decide, by decide⟩
    [3] [5] [2, 4, 1] [4, 2, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)

/-- **Table 2, Row 2 (`main.tex:681`)**: $q = 7$, $n = 3$, $g_1(x) = x + 3$,
$g_2(x) = x^2 + 4x + 2$, and $M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$,
producing a $[6, 3, 4]$ MDS cyclic Gray image over $\mathbb{F}_7$. -/
theorem table2_row2 :
    let α : Fin 2 → ZMod 7 := twoRoots (ZMod 7)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 7)[X] := polyFromDesc ([1, 3] : List (ZMod 7))
    let g₂ : (ZMod 7)[X] := polyFromDesc ([1, 4, 2] : List (ZMod 7))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 3 g₁, TauCeti.cyclicCodeOfGenPoly 3 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧ 1 ≤ 3 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 7) • 1 ∧ (8 : ZMod 7) ≠ 0 ∧ (∃ c : ZMod 7, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 3 = 6 ∧ Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 3 ∧
      g₁ ∣ X ^ 3 - 1 ∧ g₂ ∣ X ^ 3 - 1 ∧ TauCeti.IsCyclicCode code ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 3) → ZMod 7)).hammingMinDist = 4 ∧
      TauCeti.IsMDS (grayImage α hα hroots M code) :=
  table2_zmod_mds 7 3 6 3 4 (by decide) (by decide) (by omega) rfl (by omega) rfl (by decide)
    (Matrix.of ![![-2, 2], ![2, 2]]) 8 (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) ⟨1, by decide, by decide⟩
    [3] [4, 2] [2, 4, 1] [3, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)

/-- **Table 2, Row 3 (`main.tex:683`)**: $q = 7$, $n = 3$, $g_1(x) = x^2 + x + 1$,
$g_2(x) = x^2 + 4x + 2$, and $M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$,
producing a $[6, 2, 5]$ MDS cyclic Gray image over $\mathbb{F}_7$. -/
theorem table2_row3 :
    let α : Fin 2 → ZMod 7 := twoRoots (ZMod 7)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 7) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 7)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 7) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 7)[X] := polyFromDesc ([1, 1, 1] : List (ZMod 7))
    let g₂ : (ZMod 7)[X] := polyFromDesc ([1, 4, 2] : List (ZMod 7))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 3 g₁, TauCeti.cyclicCodeOfGenPoly 3 g₂]
    Nat.Prime 7 ∧ 7 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 7) - 1 ∧ 1 ≤ 3 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 7) • 1 ∧ (8 : ZMod 7) ≠ 0 ∧ (∃ c : ZMod 7, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 3 = 6 ∧ Module.finrank (ZMod 7) (grayImage α hα hroots M code) = 2 ∧
      g₁ ∣ X ^ 3 - 1 ∧ g₂ ∣ X ^ 3 - 1 ∧ TauCeti.IsCyclicCode code ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 3) → ZMod 7)).hammingMinDist = 5 ∧
      TauCeti.IsMDS (grayImage α hα hroots M code) :=
  table2_zmod_mds 7 3 6 2 5 (by decide) (by decide) (by omega) rfl (by omega) rfl (by decide)
    (Matrix.of ![![-2, 2], ![2, 2]]) 8 (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) ⟨1, by decide, by decide⟩
    [1, 1] [4, 2] [6, 1] [3, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)

/-- **Table 2, Row 4 (`main.tex:685`)**: $q = 11$, $n = 5$, $g_1(x) = x + 6$,
$g_2(x) = x + 8$, and $M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$,
producing a $[10, 8, 3]$ MDS cyclic Gray image over $\mathbb{F}_{11}$. -/
theorem table2_row4 :
    let α : Fin 2 → ZMod 11 := twoRoots (ZMod 11)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 11) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 11)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 11) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 11)[X] := polyFromDesc ([1, 6] : List (ZMod 11))
    let g₂ : (ZMod 11)[X] := polyFromDesc ([1, 8] : List (ZMod 11))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 5 g₁, TauCeti.cyclicCodeOfGenPoly 5 g₂]
    Nat.Prime 11 ∧ 11 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 11) - 1 ∧ 1 ≤ 5 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 11) • 1 ∧ (8 : ZMod 11) ≠ 0 ∧ (∃ c : ZMod 11, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 5 = 10 ∧ Module.finrank (ZMod 11) (grayImage α hα hroots M code) = 8 ∧
      g₁ ∣ X ^ 5 - 1 ∧ g₂ ∣ X ^ 5 - 1 ∧ TauCeti.IsCyclicCode code ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 5) → ZMod 11)).hammingMinDist = 3 ∧
      TauCeti.IsMDS (grayImage α hα hroots M code) :=
  table2_zmod_mds 11 5 10 8 3 (by decide) (by decide) (by omega) rfl (by omega) rfl (by decide)
    (Matrix.of ![![-2, 2], ![2, 2]]) 8 (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) ⟨3, by decide, by decide⟩
    [6] [8] [9, 4, 3, 5, 1] [4, 5, 9, 3, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)

/-- **Table 2, Row 5 (`main.tex:687`)**: $q = 11$, $n = 5$, $g_1(x) = x^2 + 7x + 3$,
$g_2(x) = x^2 + 2x + 9$, and $M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$,
producing a $[10, 6, 5]$ MDS cyclic Gray image over $\mathbb{F}_{11}$. -/
theorem table2_row5 :
    let α : Fin 2 → ZMod 11 := twoRoots (ZMod 11)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 11) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 11)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 11) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 11)[X] := polyFromDesc ([1, 7, 3] : List (ZMod 11))
    let g₂ : (ZMod 11)[X] := polyFromDesc ([1, 2, 9] : List (ZMod 11))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 5 g₁, TauCeti.cyclicCodeOfGenPoly 5 g₂]
    Nat.Prime 11 ∧ 11 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 11) - 1 ∧ 1 ≤ 5 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 11) • 1 ∧ (8 : ZMod 11) ≠ 0 ∧ (∃ c : ZMod 11, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 5 = 10 ∧ Module.finrank (ZMod 11) (grayImage α hα hroots M code) = 6 ∧
      g₁ ∣ X ^ 5 - 1 ∧ g₂ ∣ X ^ 5 - 1 ∧ TauCeti.IsCyclicCode code ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 5) → ZMod 11)).hammingMinDist = 5 ∧
      TauCeti.IsMDS (grayImage α hα hroots M code) :=
  table2_zmod_mds 11 5 10 6 5 (by decide) (by decide) (by omega) rfl (by omega) rfl (by decide)
    (Matrix.of ![![-2, 2], ![2, 2]]) 8 (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) ⟨3, by decide, by decide⟩
    [7, 3] [2, 9] [7, 2, 4, 1] [6, 6, 9, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)

/-- **Table 2, Row 6 (`main.tex:689`, repaired dimension)**: $q = 19$, $n = 9$,
$g_1(x) = x + 3$, $g_2(x) = x + 8$, and
$M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$, producing a repaired $[18, 16, 3]$
MDS cyclic Gray image over $\mathbb{F}_{19}$ (the source prints $[18, 6, 3]$). -/
theorem table2_row6 :
    let α : Fin 2 → ZMod 19 := twoRoots (ZMod 19)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 19) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 19)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 19) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 19)[X] := polyFromDesc ([1, 3] : List (ZMod 19))
    let g₂ : (ZMod 19)[X] := polyFromDesc ([1, 8] : List (ZMod 19))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 9 g₁, TauCeti.cyclicCodeOfGenPoly 9 g₂]
    Nat.Prime 19 ∧ 19 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 19) - 1 ∧ 1 ≤ 9 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 19) • 1 ∧ (8 : ZMod 19) ≠ 0 ∧ (∃ c : ZMod 19, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 9 = 18 ∧ Module.finrank (ZMod 19) (grayImage α hα hroots M code) = 16 ∧
      g₁ ∣ X ^ 9 - 1 ∧ g₂ ∣ X ^ 9 - 1 ∧ TauCeti.IsCyclicCode code ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 9) → ZMod 19)).hammingMinDist = 3 ∧
      TauCeti.IsMDS (grayImage α hα hroots M code) :=
  table2_zmod_mds 19 9 18 16 3 (by decide) (by decide) (by omega) rfl (by omega) rfl (by decide)
    (Matrix.of ![![-2, 2], ![2, 2]]) 8 (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) ⟨8, by decide, by decide⟩
    [3] [8] [6, 17, 7, 4, 5, 11, 9, 16, 1] [7, 11, 1, 7, 11, 1, 7, 11, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)

/-- **Table 2, Row 7 (`main.tex:691`)**: $q = 23$, $n = 11$, $g_1(x) = x + 5$,
$g_2(x) = x + 7$, and $M = \begin{psmallmatrix} -2 & 2 \\ 2 & 2 \end{psmallmatrix}$,
producing a $[22, 20, 3]$ MDS cyclic Gray image over $\mathbb{F}_{23}$. -/
theorem table2_row7 :
    let α : Fin 2 → ZMod 23 := twoRoots (ZMod 23)
    have hα : Function.Injective α := twoRoots_injective (by decide : (2 : ZMod 23) ≠ 0)
    have hroots : ∀ i : Fin 2, α i ^ 2 = 1 := twoRoots_pow_two (ZMod 23)
    let M : Matrix (Fin 2) (Fin 2) (ZMod 23) := Matrix.of ![![-2, 2], ![2, 2]]
    let g₁ : (ZMod 23)[X] := polyFromDesc ([1, 5] : List (ZMod 23))
    let g₂ : (ZMod 23)[X] := polyFromDesc ([1, 7] : List (ZMod 23))
    let code := directSumRingCode α hα hroots
      ![TauCeti.cyclicCodeOfGenPoly 11 g₁, TauCeti.cyclicCodeOfGenPoly 11 g₂]
    Nat.Prime 23 ∧ 23 ≠ 2 ∧ 2 ≤ 2 ∧ 2 ∣ Fintype.card (ZMod 23) - 1 ∧ 1 ≤ 11 ∧ IsUnit M ∧
      M * Mᵀ = (8 : ZMod 23) • 1 ∧ (8 : ZMod 23) ≠ 0 ∧ (∃ c : ZMod 23, c ≠ 0 ∧ 8 ^ 2 = c ^ 2) ∧
      2 * 11 = 22 ∧ Module.finrank (ZMod 23) (grayImage α hα hroots M code) = 20 ∧
      g₁ ∣ X ^ 11 - 1 ∧ g₂ ∣ X ^ 11 - 1 ∧ TauCeti.IsCyclicCode code ∧
      (grayImage α hα hroots M code : Set (Fin (2 * 11) → ZMod 23)).hammingMinDist = 3 ∧
      TauCeti.IsMDS (grayImage α hα hroots M code) :=
  table2_zmod_mds 23 11 22 20 3 (by decide) (by decide) (by omega) rfl (by omega) rfl (by decide)
    (Matrix.of ![![-2, 2], ![2, 2]]) 8 (by decide)
    (by ext i j; fin_cases i <;> fin_cases j <;> decide) ⟨8, by decide, by decide⟩
    [5] [7]
    [9, 12, 16, 6, 8, 3, 4, 13, 2, 18, 1] [13, 8, 12, 18, 4, 6, 9, 2, 3, 16, 1]
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)

end Papers.arxiv_2106_07962
