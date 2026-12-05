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

public import Papers.arxiv_2106_07962.GrayMap

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Concrete Code Parameter Evaluation, Gray Weight Bounds, and Cyclic Distance Checkers

Reusable algebraic and reflection-friendly infrastructure for evaluating code parameters
$[N, k, d]$, cyclicity, LCD status, MDS status, and Gray-image minimum distances over
$R_{e,q}$ (Sections 3–4 and Tables 1–3 of Islam, Martínez-Moro, and Prakash,
`arXiv:2106.07962v1`).

## Main declarations

- `Papers.arxiv_2106_07962.twoRoots`, `Papers.arxiv_2106_07962.twoRoots_injective`,
  `Papers.arxiv_2106_07962.twoRoots_pow_two`: canonical root vector $(1, -1)$ for $e = 2$
  over any ring with $2 \neq 0$.
- `Papers.arxiv_2106_07962.polyFromDesc`, `Papers.arxiv_2106_07962.coeff_polyFromDesc`,
  `Papers.arxiv_2106_07962.natDegree_polyFromDesc_of_head_ne_zero`: polynomial construction
  from decreasing-order coefficient lists (`Remark 1(1)`, `main.tex:534`).
- `Papers.arxiv_2106_07962.finrank_grayImage_directSum_cyclic`,
  `Papers.arxiv_2106_07962.finrank_grayImage_directSum_cyclic_e2`,
  `Papers.arxiv_2106_07962.isCyclicCode_directSum_cyclic`,
  `Papers.arxiv_2106_07962.isLCD_grayImage_iff_forall_component`,
  `Papers.arxiv_2106_07962.isLCD_directSum_cyclic_of_coprime`: Gray-image dimension,
  ring cyclicity, and LCD criteria for CRT direct sums of cyclic codes.
- `Papers.arxiv_2106_07962.hammingMinDist_le_of_mem_ne_zero`,
  `Papers.arxiv_2106_07962.two_le_hammingNorm_of_mem_cyclicCodeOfGenPoly`,
  `Papers.arxiv_2106_07962.hammingNorm_grayMap_e2_bounds`,
  `Papers.arxiv_2106_07962.three_le_hammingMinDist_grayImage_e2_of_comp`,
  `Papers.arxiv_2106_07962.four_le_hammingMinDist_grayImage_e2_of_comp`: upper and lower
  minimum-distance bounds for Gray images over $R_{2,q}$.
- `Papers.arxiv_2106_07962.polyRemCoeff`, `Papers.arxiv_2106_07962.noBinomialDvdCheck`,
  `Papers.arxiv_2106_07962.three_le_hammingNorm_of_dvd`,
  `Papers.arxiv_2106_07962.noTrinomialPairAt`, `Papers.arxiv_2106_07962.noTrinomialDvdCheck`,
  `Papers.arxiv_2106_07962.four_le_hammingNorm_of_dvd`: field-polymorphic computable remainder
  checkers and soundness theorems for $d_H \ge 3$ and $d_H \ge 4$ on cyclic codes.
-/

public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2106_07962

/-! ### Canonical $e = 2$ CRT roots over odd fields -/

section TwoRoots

/-- Canonical root vector $(1, -1)$ of $u^2 - 1$ over a ring $R$. -/
def twoRoots (R : Type*) [Ring R] : Fin 2 → R := ![1, -1]

/-- Defining equation for `twoRoots`. -/
theorem twoRoots_def (R : Type*) [Ring R] : twoRoots R = ![1, -1] := (rfl)

/-- Evaluation of `twoRoots` at `0`. -/
@[simp]
theorem twoRoots_zero (R : Type*) [Ring R] : twoRoots R 0 = 1 := (rfl)

/-- Evaluation of `twoRoots` at `1`. -/
@[simp]
theorem twoRoots_one (R : Type*) [Ring R] : twoRoots R 1 = -1 := (rfl)

/-- Over any ring where $2 \neq 0$, `twoRoots` is injective. -/
theorem twoRoots_injective {F : Type*} [Ring F] (h2 : (2 : F) ≠ 0) :
    Function.Injective (twoRoots F) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · simp only [Fin.zero_eta, Fin.mk_one, twoRoots_zero, twoRoots_one] at hij
    exact absurd (eq_neg_iff_add_eq_zero.mp hij) (by simpa only [one_add_one_eq_two] using h2)
  · simp only [Fin.mk_one, Fin.zero_eta, twoRoots_one, twoRoots_zero] at hij
    exact absurd (eq_neg_iff_add_eq_zero.mp hij.symm)
      (by simpa only [one_add_one_eq_two] using h2)
  · rfl

/-- Both entries of `twoRoots` square to $1$. -/
theorem twoRoots_pow_two (R : Type*) [Ring R] (i : Fin 2) : twoRoots R i ^ 2 = 1 := by
  fin_cases i <;> simp

end TwoRoots

/-! ### Polynomial construction from decreasing coefficient lists (Remark 1(1)) -/

section PolyFromDesc

/-- Construct a polynomial in `R[X]` from its coefficients in decreasing degree order
(`Remark 1(1)`, `main.tex:534`), e.g., `[1, 3, 0, 2, 4]` represents $X^4 + 3X^3 + 2X + 4$. -/
noncomputable def polyFromDesc {R : Type*} [Semiring R] (L : List R) : R[X] :=
  L.foldl (fun p c ↦ p * X + C c) 0

/-- Defining equation for `polyFromDesc`. -/
theorem polyFromDesc_def {R : Type*} [Semiring R] (L : List R) :
    polyFromDesc L = L.foldl (fun p c ↦ p * X + C c) 0 := (rfl)

/-- `polyFromDesc` on the empty list is `0`. -/
@[simp]
theorem polyFromDesc_nil {R : Type*} [Semiring R] :
    polyFromDesc ([] : List R) = 0 := (rfl)

/-- Degree-0 expansion of `polyFromDesc`. -/
@[simp]
theorem polyFromDesc_singleton {R : Type*} [Semiring R] (a₀ : R) :
    polyFromDesc [a₀] = C a₀ := by
  simp [polyFromDesc_def]

/-- Degree-1 expansion of `polyFromDesc`. -/
@[simp]
theorem polyFromDesc_pair {R : Type*} [Semiring R] (a₁ a₀ : R) :
    polyFromDesc [a₁, a₀] = C a₁ * X + C a₀ := by
  simp [polyFromDesc_def]

/-- Degree-2 expansion of `polyFromDesc`. -/
@[simp]
theorem polyFromDesc_triple {R : Type*} [Semiring R] (a₂ a₁ a₀ : R) :
    polyFromDesc [a₂, a₁, a₀] = C a₂ * X ^ 2 + C a₁ * X + C a₀ := by
  simp only [polyFromDesc_def, List.foldl_cons, List.foldl_nil, zero_mul, zero_add, add_mul,
    mul_assoc, ← sq, add_assoc]

/-- Degree-3 expansion of `polyFromDesc`. -/
@[simp]
theorem polyFromDesc_quad {R : Type*} [Semiring R] (a₃ a₂ a₁ a₀ : R) :
    polyFromDesc [a₃, a₂, a₁, a₀] =
      C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ := by
  simp only [polyFromDesc_def, List.foldl_cons, List.foldl_nil, zero_mul, zero_add, add_mul,
    pow_succ, pow_zero, one_mul, mul_assoc, add_assoc]

/-- Degree-4 expansion of `polyFromDesc`. -/
@[simp]
theorem polyFromDesc_quint {R : Type*} [Semiring R] (a₄ a₃ a₂ a₁ a₀ : R) :
    polyFromDesc [a₄, a₃, a₂, a₁, a₀] =
      C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ := by
  simp only [polyFromDesc_def, List.foldl_cons, List.foldl_nil, zero_mul, zero_add, add_mul,
    pow_succ, pow_zero, one_mul, mul_assoc, add_assoc]

/-- Degree-5 expansion of `polyFromDesc`. -/
@[simp]
theorem polyFromDesc_sext {R : Type*} [Semiring R] (a₅ a₄ a₃ a₂ a₁ a₀ : R) :
    polyFromDesc [a₅, a₄, a₃, a₂, a₁, a₀] =
      C a₅ * X ^ 5 + C a₄ * X ^ 4 + C a₃ * X ^ 3 + C a₂ * X ^ 2 + C a₁ * X + C a₀ := by
  simp only [polyFromDesc_def, List.foldl_cons, List.foldl_nil, zero_mul, zero_add, add_mul,
    pow_succ, pow_zero, one_mul, mul_assoc, add_assoc]

/-- Coefficient-list representation of `polyFromDesc`: the $j$-th coefficient of
`polyFromDesc L` is the entry of `L.reverse` at index `j` (or `0` out of bounds). -/
@[simp]
theorem coeff_polyFromDesc {R : Type*} [Semiring R] (L : List R) (j : ℕ) :
    (polyFromDesc L).coeff j = (L.reverse[j]?).getD 0 := by
  have hfold : ∀ (acc : R[X]) (M : List R) (k : ℕ),
      (M.foldl (fun p c ↦ p * X + C c) acc).coeff k =
        if k < M.length then (M.reverse[k]?).getD 0 else acc.coeff (k - M.length) := by
    intro acc M
    induction M generalizing acc with
    | nil =>
      intro k
      simp
    | cons c M ih =>
      intro k
      rw [List.foldl_cons, ih (acc * X + C c) k, List.length_cons, List.reverse_cons]
      by_cases hk : k < M.length
      · have hk1 : k < M.length + 1 := Nat.lt_succ_of_lt hk
        have hlen : k < M.reverse.length := by simpa using hk
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hk1 h),
          List.getElem?_append_left hlen]
      · by_cases hkeq : k = M.length
        · subst hkeq
          have hlen : M.reverse.length = M.length := List.length_reverse
          simp [hlen]
        · have hnot1 : ¬ k < M.length + 1 := by omega
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1)]
          have hsub : k - M.length = (k - (M.length + 1)) + 1 := by omega
          rw [hsub, coeff_add, coeff_mul_X, coeff_C_succ, add_zero]
  rw [polyFromDesc_def, hfold 0 L j]
  by_cases hj : j < L.length
  · exact ite_eq_left_iff.mpr fun h ↦ absurd hj h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, coeff_zero]
    have hge : L.reverse.length ≤ j := by
      rw [List.length_reverse]
      omega
    rw [List.getElem?_eq_none hge]
    rfl

/-- Degree of `polyFromDesc (a :: L)` when the leading coefficient `a` is nonzero. -/
theorem natDegree_polyFromDesc_cons {R : Type*} [Semiring R] {a : R} (ha : a ≠ 0) (L : List R) :
    (polyFromDesc (a :: L)).natDegree = L.length := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · intro N hN
    rw [coeff_polyFromDesc]
    have hge : (a :: L).reverse.length ≤ N := by
      rw [List.length_reverse, List.length_cons]
      omega
    rw [List.getElem?_eq_none hge]
    rfl
  · rw [coeff_polyFromDesc, List.reverse_cons]
    have hlen : L.reverse.length = L.length := List.length_reverse
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
    exact ha

/-- Monicity of `polyFromDesc (1 :: L)`. -/
theorem monic_polyFromDesc_cons_one {R : Type*} [Semiring R] [Nontrivial R] (L : List R) :
    (polyFromDesc ((1 : R) :: L)).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff,
    natDegree_polyFromDesc_cons (one_ne_zero : (1 : R) ≠ 0) L, coeff_polyFromDesc,
    List.reverse_cons]
  have hlen : L.reverse.length = L.length := List.length_reverse
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

end PolyFromDesc

/-! ### Parameters, cyclicity, and LCD criteria for direct-sum Gray images -/

section DirectSumParameters

variable {F : Type*} [Field F] {e : ℕ}

/-- **Gray-image dimension of a CRT direct sum of cyclic codes**: when each $g_i \mid X^n - 1$ and
$M \in GL_e(\mathbb{F}_q)$, $\dim_{\mathbb{F}_q} \varphi(\bigoplus_i \mu_i \langle g_i \rangle) =
\sum_{i=1}^e (n - \deg g_i)$. -/
theorem finrank_grayImage_directSum_cyclic [Finite F] [NeZero e] {n : ℕ}
    [NeZero n] (α : Fin e → F) (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    {M : Matrix (Fin e) (Fin e) F} (hM : IsUnit M) (g : Fin e → F[X])
    (hg : ∀ i : Fin e, g i ∣ X ^ n - 1) :
    Module.finrank F
        (grayImage α hα hroots M
          (directSumRingCode α hα hroots (fun i ↦ TauCeti.cyclicCodeOfGenPoly n (g i)))) =
      ∑ i : Fin e, (n - (g i).natDegree) := by
  classical
  let _ := Fintype.ofFinite F
  rw [(theorem_1_grayImage_parameters α hα hroots hM _).1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [componentCode_directSumRingCode, TauCeti.finrank_cyclicCodeOfGenPoly (hg i)]

/-- Specialized $e = 2$ Gray-image dimension formula: $(n - \deg g_1) + (n - \deg g_2)$. -/
theorem finrank_grayImage_directSum_cyclic_e2 [Finite F] {n : ℕ} [NeZero n]
    (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M) {g₁ g₂ : F[X]}
    (hg₁ : g₁ ∣ X ^ n - 1) (hg₂ : g₂ ∣ X ^ n - 1) :
    Module.finrank F
        (grayImage α hα hroots M
          (directSumRingCode α hα hroots
            ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂])) =
      (n - g₁.natDegree) + (n - g₂.natDegree) := by
  have h := finrank_grayImage_directSum_cyclic α hα hroots hM ![g₁, g₂] fun i ↦ by
    fin_cases i
    · exact hg₁
    · exact hg₂
  have hcomp : (fun i : Fin 2 ↦ TauCeti.cyclicCodeOfGenPoly n (![g₁, g₂] i)) =
      ![TauCeti.cyclicCodeOfGenPoly n g₁, TauCeti.cyclicCodeOfGenPoly n g₂] := by
    ext i v
    fin_cases i <;> rfl
  rw [← hcomp, h, Fin.sum_univ_two]
  rfl

/-- A CRT direct sum $\bigoplus_{i=1}^e \mu_i \mathcal{C}_i$ is cyclic over $R_{e,q}$ whenever
each component code $\mathcal{C}_i$ is cyclic over $\mathbb{F}_q$. -/
theorem isCyclicCode_directSumRingCode [NeZero e] {n : ℕ} (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    (comp : Fin e → TauCeti.LinearCode F (Fin n))
    (hcyc : ∀ i : Fin e, TauCeti.IsCyclicCode (comp i)) :
    TauCeti.IsCyclicCode (directSumRingCode α hα hroots comp) := by
  rw [TauCeti.isCyclicCode_iff]
  intro v hv
  rw [mem_directSumRingCode] at hv ⊢
  intro i
  have hshift : (fun j : Fin n ↦
      ringRCrtEquiv α hα hroots (TauCeti.cyclicShift (RingR F e) n v j) i) =
      TauCeti.cyclicShift F n (fun j : Fin n ↦ ringRCrtEquiv α hα hroots (v j) i) := by
    ext j
    simp [TauCeti.cyclicShift_apply]
  rw [hshift]
  exact (TauCeti.isCyclicCode_iff.mp (hcyc i)) _ (hv i)

/-- A CRT direct sum of generator-polynomial cyclic codes is cyclic over $R_{e,q}$. -/
theorem isCyclicCode_directSum_cyclic [NeZero e] {n : ℕ} [NeZero n] (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1) (g : Fin e → F[X])
    (hg : ∀ i : Fin e, g i ∣ X ^ n - 1) :
    TauCeti.IsCyclicCode
      (directSumRingCode α hα hroots (fun i ↦ TauCeti.cyclicCodeOfGenPoly n (g i))) :=
  isCyclicCode_directSumRingCode α hα hroots _ fun i ↦
    TauCeti.isCyclicCode_cyclicCodeOfGenPoly (hg i)

/-- When $M M^T = \gamma I_e$ with $\gamma \neq 0$, the Gray image $\varphi(\mathcal{C})$ is LCD
if and only if every component code $\mathcal{C}_i$ is LCD over $\mathbb{F}_q$. -/
theorem isLCD_grayImage_iff_forall_component [NeZero e] {n : ℕ} (α : Fin e → F)
    (hα : Function.Injective α) (hroots : ∀ i : Fin e, α i ^ e = 1)
    {M : Matrix (Fin e) (Fin e) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F))
    (C : TauCeti.LinearCode (RingR F e) (Fin n)) :
    Submodule.IsLCD (grayImage α hα hroots M C) ↔
      ∀ i : Fin e, Submodule.IsLCD (componentCode α C i) := by
  have hunit : IsUnit M := isUnit_of_mul_transpose_eq_smul hγ hM
  have hinj : Function.Injective (grayMap α hα hroots M n) :=
    (grayMap_bijective α hα hroots hunit n).injective
  simp only [Submodule.isLCD_iff_inf_eq_bot, Submodule.eq_bot_iff, Submodule.mem_inf]
  rw [← euclideanDual_grayImage α hα hroots hγ hM C]
  constructor
  · intro h i s ⟨hs, hs_perp⟩
    let v : Fin n → RingR F e := fun j ↦ algebraMap F (RingR F e) (s j) * crtIdempotent α i
    have hvC : v ∈ C := (mem_componentCode α C i s).mp hs
    have hv_perp : v ∈ C.euclideanDual := by
      have hs' : s ∈ componentCode α C.euclideanDual i := by
        rwa [componentCode_euclideanDual α hα hroots C i]
      exact (mem_componentCode α C.euclideanDual i s).mp hs'
    have hgv0 : grayMap α hα hroots M n v = 0 :=
      h _ ⟨⟨v, hvC, rfl⟩, ⟨v, hv_perp, rfl⟩⟩
    have hv0 : v = 0 := hinj (hgv0.trans (map_zero _).symm)
    ext j
    have hj := congrArg (fun z ↦ ringRCrtEquiv α hα hroots z i) (congrFun hv0 j)
    simpa [v] using hj
  · rintro hcomp w ⟨⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, hgv⟩⟩
    have hv12 : v₁ = v₂ := hinj hgv.symm
    subst hv12
    have hv0 : v₁ = 0 := by
      apply funext fun j ↦ (ringRCrtEquiv α hα hroots).injective (funext fun i ↦ ?_)
      have hci : (fun k ↦ ringRCrtEquiv α hα hroots (v₁ k) i) ∈ componentCode α C i := by
        have hv₁' : v₁ ∈ directSumRingCode α hα hroots (componentCode α C) := by
          rw [directSumRingCode_componentCode]
          exact hv₁
        exact (mem_directSumRingCode α hα hroots (componentCode α C) v₁).mp hv₁' i
      have hci_perp : (fun k ↦ ringRCrtEquiv α hα hroots (v₁ k) i) ∈
          (componentCode α C i).euclideanDual := by
        rw [← componentCode_euclideanDual α hα hroots C i]
        have hv₂' : v₁ ∈ directSumRingCode α hα hroots (componentCode α C.euclideanDual) := by
          rw [directSumRingCode_componentCode]
          exact hv₂
        exact (mem_directSumRingCode α hα hroots (componentCode α C.euclideanDual) v₁).mp hv₂' i
      have hsi0 := hcomp i _ ⟨hci, hci_perp⟩
      rw [Pi.zero_apply, map_zero]
      exact congrFun hsi0 j
    rw [hv0, map_zero]

/-- When $\gcd(n, q) = 1$, $M M^T = \gamma I_e$ ($\gamma \neq 0$), and each $g_i \mid X^n - 1$
is self-reciprocal, the Gray image of $\bigoplus_{i=1}^e \mu_i \langle g_i \rangle$ is LCD. -/
theorem isLCD_directSum_cyclic_of_coprime [Fintype F] [NeZero e] {n : ℕ} [NeZero n]
    (hnq : Nat.Coprime n (Fintype.card F)) (α : Fin e → F) (hα : Function.Injective α)
    (hroots : ∀ i : Fin e, α i ^ e = 1) {M : Matrix (Fin e) (Fin e) F} {γ : F} (hγ : γ ≠ 0)
    (hM : M * Mᵀ = γ • (1 : Matrix (Fin e) (Fin e) F)) (g : Fin e → F[X])
    (hg : ∀ i : Fin e, g i ∣ X ^ n - 1 ∧ (g i).IsSelfReciprocalPoly) :
    Submodule.IsLCD
      (grayImage α hα hroots M
        (directSumRingCode α hα hroots (fun i ↦ TauCeti.cyclicCodeOfGenPoly n (g i)))) := by
  rw [isLCD_grayImage_iff_forall_component α hα hroots hγ hM]
  intro i
  rw [componentCode_directSumRingCode]
  exact (InformationTheory.isLCD_cyclicCodeOfGenPoly_iff_isSelfReciprocalPoly_of_coprime
    hnq (hg i).1).mpr (hg i).2

end DirectSumParameters

/-! ### Minimum distance upper bounds and Gray-image lower bounds -/

section DistanceBounds

private lemma le_hammingMinDist_linearCode_iff {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {E : TauCeti.LinearCode F ι} (hE : E ≠ ⊥) {d : ℕ} :
    d ≤ (E : Set (ι → F)).hammingMinDist ↔ ∀ x ∈ E, x ≠ 0 → d ≤ hammingNorm x :=
  Set.le_hammingMinDist_iff_hammingNorm (E := E.toAddSubgroup) fun h ↦
    hE (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp h x)

private lemma isCoprime_X_of_coeff_zero_ne_zero {F : Type*} [Field F] {g : F[X]}
    (hc0 : g.coeff 0 ≠ 0) : IsCoprime g X := by
  refine ⟨C (g.coeff 0)⁻¹, -C (g.coeff 0)⁻¹ * g.divX, ?_⟩
  have h1 : g - X * g.divX = C (g.coeff 0) :=
    sub_eq_iff_eq_add'.mpr (Polynomial.X_mul_divX_add g).symm
  rw [show C (g.coeff 0)⁻¹ * g + (-C (g.coeff 0)⁻¹ * g.divX) * X =
      C (g.coeff 0)⁻¹ * (g - X * g.divX) by ring, h1, ← map_mul, inv_mul_cancel₀ hc0, map_one]

/-- Nonzero codeword upper bound on `hammingMinDist` (together with `D ≠ ⊥`). -/
theorem hammingMinDist_le_of_mem_ne_zero {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    {D : TauCeti.LinearCode F ι} {w : ι → F} {d : ℕ}
    (hw : w ∈ D) (hne : w ≠ 0) (hd : hammingNorm w ≤ d) :
    D ≠ ⊥ ∧ (D : Set (ι → F)).hammingMinDist ≤ d := by
  refine ⟨fun hbot ↦ hne ((Submodule.mem_bot F).mp (hbot ▸ hw)), ?_⟩
  exact (Set.hammingMinDist_le_hammingNorm D.zero_mem hw hne).trans hd

/-- Every nonzero codeword of `cyclicCodeOfGenPoly n g` has Hamming weight at least $2$ whenever
$\deg g \ge 1$ and $g(0) \neq 0$. -/
theorem two_le_hammingNorm_of_mem_cyclicCodeOfGenPoly {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} {g : F[X]} (hdeg : 1 ≤ g.natDegree) (hc0 : g.coeff 0 ≠ 0)
    {v : Fin n → F} (hv : v ∈ TauCeti.cyclicCodeOfGenPoly n g) (hv0 : v ≠ 0) :
    2 ≤ hammingNorm v := by
  by_contra hlt
  have hpos : 0 < hammingNorm v := hammingNorm_pos_iff.mpr hv0
  have hnorm1 : hammingNorm v = 1 := by omega
  have hcard1 : (Finset.univ.filter fun i : Fin n ↦ v i ≠ 0).card = 1 := hnorm1
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard1
  have hv_eq : ∀ j : Fin n, j ≠ i₀ → v j = 0 := by
    intro j hj
    by_contra hj0
    have hmem : j ∈ ({i₀} : Finset (Fin n)) := hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
    exact hj (Finset.mem_singleton.mp hmem)
  have hvi₀ : v i₀ ≠ 0 := by
    have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin n ↦ v i ≠ 0) := by
      rw [hi₀]
      exact Finset.mem_singleton_self i₀
    exact (Finset.mem_filter.mp hmem).2
  have hpoly : TauCeti.codewordToPoly v = C (v i₀) * X ^ (i₀ : ℕ) := by
    ext k
    by_cases hk : k < n
    · rw [TauCeti.coeff_codewordToPoly v ⟨k, hk⟩, coeff_C_mul_X_pow]
      by_cases hki : k = (i₀ : ℕ)
      · subst hki
        simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hki)]
        exact hv_eq ⟨k, hk⟩ (fun h ↦ hki (congrArg Fin.val h))
    · rw [TauCeti.coeff_codewordToPoly_of_ge v (by omega), coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr (by omega)]
  have hdvd : g ∣ C (v i₀) * X ^ (i₀ : ℕ) := hpoly ▸ TauCeti.mem_cyclicCodeOfGenPoly.mp hv
  have hdvd_X : g ∣ X ^ (i₀ : ℕ) := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨C (v i₀)⁻¹ * q, ?_⟩
    calc X ^ (i₀ : ℕ) = C (v i₀)⁻¹ * (C (v i₀) * X ^ (i₀ : ℕ)) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hvi₀, map_one, one_mul]
      _ = C (v i₀)⁻¹ * (g * q) := by rw [hq]
      _ = g * (C (v i₀)⁻¹ * q) := by ring
  obtain ⟨a, b, hab⟩ := (isCoprime_X_of_coeff_zero_ne_zero hc0).pow_right (n := (i₀ : ℕ))
  obtain ⟨q, hq⟩ := hdvd_X
  have hunit : IsUnit g :=
    ⟨⟨g, a + b * q, by linear_combination hab - b * hq, by linear_combination hab - b * hq⟩, rfl⟩
  have hdeg0 : g.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  omega

private lemma grayWeight_e2_bounds {F : Type*} [Field F] [DecidableEq F]
    (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M)
    (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0) (h10 : M 1 0 ≠ 0) (h11 : M 1 1 ≠ 0)
    (a b : F) :
    (a ≠ 0 → 1 ≤ grayWeight α hα hroots M
      (algebraMap F (RingR F 2) a * crtIdempotent α 0 +
        algebraMap F (RingR F 2) b * crtIdempotent α 1)) ∧
    (b ≠ 0 → 1 ≤ grayWeight α hα hroots M
      (algebraMap F (RingR F 2) a * crtIdempotent α 0 +
        algebraMap F (RingR F 2) b * crtIdempotent α 1)) ∧
    (a = 0 → b ≠ 0 → grayWeight α hα hroots M
      (algebraMap F (RingR F 2) a * crtIdempotent α 0 +
        algebraMap F (RingR F 2) b * crtIdempotent α 1) = 2) ∧
    (b = 0 → a ≠ 0 → grayWeight α hα hroots M
      (algebraMap F (RingR F 2) a * crtIdempotent α 0 +
        algebraMap F (RingR F 2) b * crtIdempotent α 1) = 2) := by
  set r : RingR F 2 :=
    algebraMap F (RingR F 2) a * crtIdempotent α 0 +
      algebraMap F (RingR F 2) b * crtIdempotent α 1
  have hcrt : ringRCrtEquiv α hα hroots r = ![a, b] := by
    ext i
    fin_cases i <;> simp [r]
  have hgw : grayWeight α hα hroots M r = hammingNorm (![a, b] ᵥ* M) := by
    rw [grayWeight_def, grayMapSingle_def, hcrt]
  have hvec_ne : ∀ (ha_or_hb : a ≠ 0 ∨ b ≠ 0), (![a, b] ᵥ* M) ≠ 0 := by
    intro hor h0
    have hab0 : (![a, b] : Fin 2 → F) = 0 :=
      (Matrix.vecMul_injective_of_isUnit hM) (h0.trans (Matrix.zero_vecMul M).symm)
    rcases hor with ha | hb
    · exact ha (congrFun hab0 0)
    · exact hb (congrFun hab0 1)
  have hcard2 : ∀ w : Fin 2 → F, w 0 ≠ 0 → w 1 ≠ 0 → hammingNorm w = 2 := by
    intro w hw0 hw1
    have hfilt : (Finset.univ.filter fun j : Fin 2 ↦ w j ≠ 0) = Finset.univ := by
      ext j
      fin_cases j <;> simp [hw0, hw1]
    change (Finset.univ.filter fun j : Fin 2 ↦ w j ≠ 0).card = 2
    rw [hfilt, Finset.card_fin]
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_, fun ha0 hb ↦ ?_, fun hb0 ha ↦ ?_⟩
  · rw [hgw]
    exact Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr (hvec_ne (Or.inl ha)))
  · rw [hgw]
    exact Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr (hvec_ne (Or.inr hb)))
  · rw [hgw]
    refine hcard2 _ ?_ ?_
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ha0, mul_ne_zero hb h10]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, ha0, mul_ne_zero hb h11]
  · rw [hgw]
    refine hcard2 _ ?_ ?_
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hb0, mul_ne_zero ha h00]
    · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hb0, mul_ne_zero ha h01]

/-- **Componentwise Hamming-weight bounds for $e = 2$ Gray maps**: when
$M \in GL_2(\mathbb{F}_q)$ has all four entries nonzero, every CRT word
$v = s_1 \mu_1 + s_2 \mu_2 \in R_{2,q}^n$ satisfies $w_H(s_1) \le w_H(\varphi(v))$,
$w_H(s_2) \le w_H(\varphi(v))$, $w_H(\varphi(s_2 \mu_2)) = 2 w_H(s_2)$, and
$w_H(\varphi(s_1 \mu_1)) = 2 w_H(s_1)$. -/
theorem hammingNorm_grayMap_e2_bounds {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M)
    (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0) (h10 : M 1 0 ≠ 0) (h11 : M 1 1 ≠ 0)
    (s₁ s₂ : Fin n → F) :
    let v : Fin n → RingR F 2 := fun j ↦
      algebraMap F (RingR F 2) (s₁ j) * crtIdempotent α 0 +
        algebraMap F (RingR F 2) (s₂ j) * crtIdempotent α 1
    hammingNorm s₁ ≤ hammingNorm (grayMap α hα hroots M n v) ∧
      hammingNorm s₂ ≤ hammingNorm (grayMap α hα hroots M n v) ∧
      (s₁ = 0 → hammingNorm (grayMap α hα hroots M n v) = 2 * hammingNorm s₂) ∧
      (s₂ = 0 → hammingNorm (grayMap α hα hroots M n v) = 2 * hammingNorm s₁) := by
  intro v
  have hnorm_ite : ∀ u : Fin n → F, hammingNorm u = ∑ j : Fin n, if u j ≠ 0 then 1 else 0 := by
    intro u
    change (Finset.univ.filter fun j ↦ u j ≠ 0).card = _
    rw [Finset.card_filter]
  rw [hammingNorm_grayMap, grayWordWeight_def]
  refine ⟨?_, ?_, fun hs₁ ↦ ?_, fun hs₂ ↦ ?_⟩
  · rw [hnorm_ite s₁]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hj
    · exact (grayWeight_e2_bounds α hα hroots hM h00 h01 h10 h11 (s₁ j) (s₂ j)).1 hj
    · exact Nat.zero_le _
  · rw [hnorm_ite s₂]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hj
    · exact (grayWeight_e2_bounds α hα hroots hM h00 h01 h10 h11 (s₁ j) (s₂ j)).2.1 hj
    · exact Nat.zero_le _
  · rw [hnorm_ite s₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs1j : s₁ j = 0 := congrFun hs₁ j
    split_ifs with hj
    · exact (grayWeight_e2_bounds α hα hroots hM h00 h01 h10 h11 (s₁ j) (s₂ j)).2.2.1 hs1j hj
    · push Not at hj
      have hr0 : v j = 0 := by simp [v, hs1j, hj]
      rw [hr0, grayWeight_zero, mul_zero]
  · rw [hnorm_ite s₁, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs2j : s₂ j = 0 := congrFun hs₂ j
    split_ifs with hj
    · exact (grayWeight_e2_bounds α hα hroots hM h00 h01 h10 h11 (s₁ j) (s₂ j)).2.2.2 hs2j hj
    · push Not at hj
      have hr0 : v j = 0 := by simp [v, hj, hs2j]
      rw [hr0, grayWeight_zero, mul_zero]

/-- Lower bound $d_H(\varphi(\mathcal{C})) \ge 3$ for $e = 2$ when $M \in GL_2(\mathbb{F}_q)$ has
all entries nonzero, one component code has minimum weight $\ge 3$, and the other has minimum
weight $\ge 2$. -/
theorem three_le_hammingMinDist_grayImage_e2_of_comp {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M)
    (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0) (h10 : M 1 0 ≠ 0) (h11 : M 1 1 ≠ 0)
    {C₁ C₂ : TauCeti.LinearCode F (Fin n)}
    (hne_bot : grayImage α hα hroots M (directSumRingCode α hα hroots ![C₁, C₂]) ≠ ⊥)
    (hcomp : ((∀ v ∈ C₁, v ≠ 0 → 3 ≤ hammingNorm v) ∧ (∀ v ∈ C₂, v ≠ 0 → 2 ≤ hammingNorm v)) ∨
      ((∀ v ∈ C₁, v ≠ 0 → 2 ≤ hammingNorm v) ∧ (∀ v ∈ C₂, v ≠ 0 → 3 ≤ hammingNorm v))) :
    3 ≤ (grayImage α hα hroots M (directSumRingCode α hα hroots ![C₁, C₂]) :
      Set (Fin (2 * n) → F)).hammingMinDist := by
  rw [le_hammingMinDist_linearCode_iff hne_bot]
  rintro w ⟨v, hv, rfl⟩ hw0
  change v ∈ directSumRingCode α hα hroots ![C₁, C₂] at hv
  rw [mem_directSumRingCode_iff_exists] at hv
  obtain ⟨a, ha, rfl⟩ := hv
  have hv_eq : (fun j ↦ ∑ i : Fin 2, algebraMap F (RingR F 2) (a i j) * crtIdempotent α i) =
      fun j ↦ algebraMap F (RingR F 2) (a 0 j) * crtIdempotent α 0 +
        algebraMap F (RingR F 2) (a 1 j) * crtIdempotent α 1 := by
    ext j
    exact Fin.sum_univ_two _
  rw [hv_eq]
  have hbds := hammingNorm_grayMap_e2_bounds α hα hroots hM h00 h01 h10 h11 (a 0) (a 1)
  have hnot_both0 : ¬ (a 0 = 0 ∧ a 1 = 0) := by
    rintro ⟨ha0, ha1⟩
    apply hw0
    rw [hv_eq]
    have h0 : (fun j ↦ algebraMap F (RingR F 2) (a 0 j) * crtIdempotent α 0 +
        algebraMap F (RingR F 2) (a 1 j) * crtIdempotent α 1) = 0 := by
      ext j
      simp [congrFun ha0 j, congrFun ha1 j]
    rw [h0, map_zero]
  rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases ha0 : a 0 = 0
    · have ha1 : a 1 ≠ 0 := fun h ↦ hnot_both0 ⟨ha0, h⟩
      have hw2 : 2 ≤ hammingNorm (a 1) := h2 (a 1) (ha 1) ha1
      have heq := hbds.2.2.1 ha0
      omega
    · exact (h1 (a 0) (ha 0) ha0).trans hbds.1
  · by_cases ha1 : a 1 = 0
    · have ha0 : a 0 ≠ 0 := fun h ↦ hnot_both0 ⟨h, ha1⟩
      have hw2 : 2 ≤ hammingNorm (a 0) := h1 (a 0) (ha 0) ha0
      have heq := hbds.2.2.2 ha1
      omega
    · exact (h2 (a 1) (ha 1) ha1).trans hbds.2.1

/-- Lower bound $d_H(\varphi(\mathcal{C})) \ge 4$ for $e = 2$ when $M \in GL_2(\mathbb{F}_q)$ has
all entries nonzero, one component code has minimum weight $\ge 4$, and the other has minimum
weight $\ge 2$. -/
theorem four_le_hammingMinDist_grayImage_e2_of_comp {F : Type*} [Field F] [DecidableEq F]
    {n : ℕ} (α : Fin 2 → F) (hα : Function.Injective α) (hroots : ∀ i : Fin 2, α i ^ 2 = 1)
    {M : Matrix (Fin 2) (Fin 2) F} (hM : IsUnit M)
    (h00 : M 0 0 ≠ 0) (h01 : M 0 1 ≠ 0) (h10 : M 1 0 ≠ 0) (h11 : M 1 1 ≠ 0)
    {C₁ C₂ : TauCeti.LinearCode F (Fin n)}
    (hne_bot : grayImage α hα hroots M (directSumRingCode α hα hroots ![C₁, C₂]) ≠ ⊥)
    (hcomp : ((∀ v ∈ C₁, v ≠ 0 → 4 ≤ hammingNorm v) ∧ (∀ v ∈ C₂, v ≠ 0 → 2 ≤ hammingNorm v)) ∨
      ((∀ v ∈ C₁, v ≠ 0 → 2 ≤ hammingNorm v) ∧ (∀ v ∈ C₂, v ≠ 0 → 4 ≤ hammingNorm v))) :
    4 ≤ (grayImage α hα hroots M (directSumRingCode α hα hroots ![C₁, C₂]) :
      Set (Fin (2 * n) → F)).hammingMinDist := by
  rw [le_hammingMinDist_linearCode_iff hne_bot]
  rintro w ⟨v, hv, rfl⟩ hw0
  change v ∈ directSumRingCode α hα hroots ![C₁, C₂] at hv
  rw [mem_directSumRingCode_iff_exists] at hv
  obtain ⟨a, ha, rfl⟩ := hv
  have hv_eq : (fun j ↦ ∑ i : Fin 2, algebraMap F (RingR F 2) (a i j) * crtIdempotent α i) =
      fun j ↦ algebraMap F (RingR F 2) (a 0 j) * crtIdempotent α 0 +
        algebraMap F (RingR F 2) (a 1 j) * crtIdempotent α 1 := by
    ext j
    exact Fin.sum_univ_two _
  rw [hv_eq]
  have hbds := hammingNorm_grayMap_e2_bounds α hα hroots hM h00 h01 h10 h11 (a 0) (a 1)
  have hnot_both0 : ¬ (a 0 = 0 ∧ a 1 = 0) := by
    rintro ⟨ha0, ha1⟩
    apply hw0
    rw [hv_eq]
    have h0 : (fun j ↦ algebraMap F (RingR F 2) (a 0 j) * crtIdempotent α 0 +
        algebraMap F (RingR F 2) (a 1 j) * crtIdempotent α 1) = 0 := by
      ext j
      simp [congrFun ha0 j, congrFun ha1 j]
    rw [h0, map_zero]
  rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · by_cases ha0 : a 0 = 0
    · have ha1 : a 1 ≠ 0 := fun h ↦ hnot_both0 ⟨ha0, h⟩
      have hw2 : 2 ≤ hammingNorm (a 1) := h2 (a 1) (ha 1) ha1
      have heq := hbds.2.2.1 ha0
      omega
    · exact (h1 (a 0) (ha 0) ha0).trans hbds.1
  · by_cases ha1 : a 1 = 0
    · have ha0 : a 0 ≠ 0 := fun h ↦ hnot_both0 ⟨h, ha1⟩
      have hw2 : 2 ≤ hammingNorm (a 0) := h1 (a 0) (ha 0) ha0
      have heq := hbds.2.2.2 ha1
      omega
    · exact (h2 (a 1) (ha 1) ha1).trans hbds.2.1

end DistanceBounds

/-! ### Reflection-friendly cyclic minimum distance checkers ($d_H \ge 3$ and $d_H \ge 4$) -/

section CyclicDistanceCheckers

/-- One step of the monic companion-matrix shift `(r_0, ..., r_{d-1}) ↦ X * r mod g`, where `t`
lists the lower coefficients `(g_0, ..., g_{d-1})` of a monic degree-`d` polynomial
`g = X^d + ∑_{l < d} g_l X^l`. -/
def polyShiftStep {R : Type*} [Ring R] {d : ℕ} (t : Fin d → R) (r : Fin d → R) : Fin d → R :=
  fun l ↦
    if hd : 0 < d then
      let top := r ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
      (if h0 : (l : ℕ) = 0 then 0 else r ⟨(l : ℕ) - 1, by omega⟩) - top * t l
    else 0

/-- Defining equation for `polyShiftStep`. -/
theorem polyShiftStep_def {R : Type*} [Ring R] {d : ℕ} (t : Fin d → R) (r : Fin d → R) :
    polyShiftStep t r = fun l : Fin d ↦
      if hd : 0 < d then
        let top := r ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
        (if l.1 = 0 then 0 else r ⟨l.1 - 1, by omega⟩) - top * t l
      else 0 := (rfl)

/-- Coordinate evaluation of `polyShiftStep`. -/
@[simp]
theorem polyShiftStep_apply {R : Type*} [Ring R] {d : ℕ} (t : Fin d → R) (r : Fin d → R)
    (l : Fin d) :
    polyShiftStep t r l =
      (if l.1 = 0 then 0 else r ⟨l.1 - 1, by omega⟩) -
        r ⟨d - 1, Nat.sub_lt (Fin.pos l) Nat.one_pos⟩ * t l := by
  rw [polyShiftStep_def]
  simp [Fin.pos l]

/-- Computable coefficient vector of $X^k \bmod g$ for a monic polynomial
$g = X^d + \sum_{l < d} t_l X^l$ of degree $d \ge 1$. -/
def polyRemCoeff {R : Type*} [Ring R] {d : ℕ} (t : Fin d → R) : ℕ → (Fin d → R)
  | 0 => fun l ↦ if l.1 = 0 then 1 else 0
  | k + 1 => polyShiftStep t (polyRemCoeff t k)

/-- Base case of `polyRemCoeff` at `k = 0`. -/
@[simp]
theorem polyRemCoeff_zero {R : Type*} [Ring R] {d : ℕ} (t : Fin d → R) (l : Fin d) :
    polyRemCoeff t 0 l = if l.1 = 0 then 1 else 0 := (rfl)

/-- Inductive step of `polyRemCoeff` at `k + 1`. -/
@[simp]
theorem polyRemCoeff_succ {R : Type*} [Ring R] {d : ℕ} (t : Fin d → R) (k : ℕ) :
    polyRemCoeff t (k + 1) = polyShiftStep t (polyRemCoeff t k) := (rfl)

/-- Soundness of `polyRemCoeff`: for a monic polynomial $g$ of positive degree $d$ with lower
coefficient vector $t_l = g.\mathrm{coeff}\ l$, $X^k$ is congruent modulo $g$ to
$\sum_{l < d} (\mathrm{polyRemCoeff}\ t\ k\ l) X^l$. -/
theorem dvd_X_pow_sub_sum_polyRemCoeff {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    {g : R[X]} (hmon : g.Monic) (hdeg : g.natDegree = d)
    (t : Fin d → R) (ht : ∀ l : Fin d, t l = g.coeff (l : ℕ)) (k : ℕ) :
    g ∣ X ^ k - ∑ l : Fin d, C (polyRemCoeff t k l) * X ^ (l : ℕ) := by
  have hd_pos : 0 < d := NeZero.pos d
  have hg_decomp : g = X ^ d + ∑ l : Fin d, C (t l) * X ^ (l : ℕ) := by
    ext m
    by_cases hm : m < d
    · rw [coeff_add, coeff_X_pow, ite_eq_right_iff.mpr (by omega), zero_add,
        Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [ht ⟨m, hm⟩]
      · intro b _ hbm
        rw [coeff_C_mul_X_pow]
        split_ifs with h
        · exact absurd (Fin.ext h.symm) hbm
        · rfl
      · exact fun h ↦ absurd (Finset.mem_univ (⟨m, hm⟩ : Fin d)) h
    · by_cases hmeq : m = d
      · subst hmeq
        rw [coeff_add, coeff_X_pow, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          Polynomial.finsetSum_coeff, Finset.sum_eq_zero, add_zero, ← hdeg]
        · exact hmon.leadingCoeff
        · intro b _
          rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt b.2))]
      · rw [coeff_add, coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ absurd h hmeq), zero_add,
          Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · intro b _
          rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]
  induction k with
  | zero =>
    have hsum0 : (∑ l : Fin d, C (polyRemCoeff t 0 l) * X ^ (l : ℕ)) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hd_pos⟩]
      · simp
      · intro l _ hl0
        have hne : (l : ℕ) ≠ 0 := fun h ↦ hl0 (Fin.ext h)
        simp [hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [pow_zero, hsum0, sub_self]
    exact dvd_zero g
  | succ k ih =>
    set r := polyRemCoeff t k
    set top := r ⟨d - 1, Nat.sub_lt hd_pos Nat.one_pos⟩
    have hstep_poly : X * (∑ l : Fin d, C (r l) * X ^ (l : ℕ)) -
        (∑ l : Fin d, C (polyShiftStep t r l) * X ^ (l : ℕ)) = C top * g := by
      have h1 : (∑ l : Fin d, C (polyShiftStep t r l) * X ^ (l : ℕ)) =
          (∑ l : Fin d,
            C (if l.1 = 0 then 0 else r ⟨l.1 - 1, by omega⟩) * X ^ (l : ℕ)) -
          C top * ∑ l : Fin d, C (t l) * X ^ (l : ℕ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [polyShiftStep_apply, map_sub, map_mul, sub_mul, mul_assoc]
      have hshift_sum : X * (∑ l : Fin d, C (r l) * X ^ (l : ℕ)) =
          (∑ l : Fin d,
            C (if l.1 = 0 then 0 else r ⟨l.1 - 1, by omega⟩) * X ^ (l : ℕ)) +
          C top * X ^ d := by
        ext m
        cases m with
        | zero =>
          rw [Polynomial.coeff_X_mul_zero, coeff_add, Polynomial.finsetSum_coeff,
            coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero]
          symm
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          rw [coeff_C_mul_X_pow]
          by_cases hl : (l : ℕ) = 0
          · simp [hl]
          · simp [Ne.symm hl]
        | succ m' =>
          rw [Polynomial.coeff_X_mul, coeff_add, Polynomial.finsetSum_coeff,
            Polynomial.finsetSum_coeff, coeff_C_mul_X_pow]
          by_cases hlt : m' + 1 < d
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_lt hlt)), add_zero]
            have hm' : m' < d := by omega
            have hL : (∑ l : Fin d, (C (r l) * X ^ (l : ℕ)).coeff m') = r ⟨m', hm'⟩ := by
              rw [Finset.sum_eq_single ⟨m', hm'⟩]
              · simp
              · intro l _ hl
                rw [coeff_C_mul_X_pow, ite_eq_right_iff]
                intro h
                exact absurd (Fin.ext h.symm) hl
              · exact fun h ↦ absurd (Finset.mem_univ (⟨m', hm'⟩ : Fin d)) h
            have hR : (∑ l : Fin d,
                (C (if l.1 = 0 then 0 else r ⟨l.1 - 1, by omega⟩) *
                  X ^ (l : ℕ)).coeff (m' + 1)) = r ⟨m', hm'⟩ := by
              rw [Finset.sum_eq_single ⟨m' + 1, hlt⟩]
              · simp
              · intro l _ hl
                rw [coeff_C_mul_X_pow, ite_eq_right_iff]
                intro h
                exact absurd (Fin.ext h.symm) hl
              · exact fun h ↦ absurd (Finset.mem_univ (⟨m' + 1, hlt⟩ : Fin d)) h
            rw [hL, hR]
          · by_cases heq : m' + 1 = d
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
              have hsum_zero : (∑ x : Fin d,
                  (C (if x.1 = 0 then 0 else r ⟨x.1 - 1, by omega⟩) *
                    X ^ (x : ℕ)).coeff (m' + 1)) = 0 := by
                refine Finset.sum_eq_zero fun l _ ↦ ?_
                rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]
              rw [hsum_zero, zero_add]
              have hm'_eq : m' = d - 1 := by omega
              subst hm'_eq
              rw [Finset.sum_eq_single ⟨d - 1, Nat.sub_lt hd_pos Nat.one_pos⟩]
              · simp [top]
              · intro l _ hl
                rw [coeff_C_mul_X_pow, ite_eq_right_iff]
                intro h
                exact absurd (Fin.ext h.symm) hl
              · exact fun h ↦
                  absurd (Finset.mem_univ (⟨d - 1, Nat.sub_lt hd_pos Nat.one_pos⟩ : Fin d)) h
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq), add_zero, Finset.sum_eq_zero,
                Finset.sum_eq_zero]
              · intro l _
                rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]
              · intro l _
                rw [coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]
      rw [hshift_sum, h1, hg_decomp]
      ring
    have hident : X ^ (k + 1) - ∑ l : Fin d, C (polyRemCoeff t (k + 1) l) * X ^ (l : ℕ) =
        X * (X ^ k - ∑ l : Fin d, C (r l) * X ^ (l : ℕ)) + C top * g := by
      rw [polyRemCoeff_succ, ← hstep_poly, pow_succ']
      ring
    rw [hident]
    exact dvd_add (dvd_mul_of_dvd_right ih X) (dvd_mul_left g (C top))

/-- Exact polynomial remainder equation: for a monic polynomial $g$ of positive degree $d$,
$X^k \bmod g = \sum_{l < d} (\mathrm{polyRemCoeff}\ t\ k\ l) X^l$. -/
theorem modByMonic_X_pow_eq_sum_polyRemCoeff {R : Type*} [CommRing R] [Nontrivial R]
    {d : ℕ} [NeZero d] {g : R[X]} (hmon : g.Monic) (hdeg : g.natDegree = d)
    (t : Fin d → R) (ht : ∀ l : Fin d, t l = g.coeff (l : ℕ)) (k : ℕ) :
    (X ^ k) %ₘ g = ∑ l : Fin d, C (polyRemCoeff t k l) * X ^ (l : ℕ) := by
  set rem := ∑ l : Fin d, C (polyRemCoeff t k l) * X ^ (l : ℕ)
  have hdvd := dvd_X_pow_sub_sum_polyRemCoeff hmon hdeg t ht k
  obtain ⟨q, hq⟩ := hdvd
  have hrem_deg : rem.degree < g.degree := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    refine (Polynomial.degree_sum_le Finset.univ _).trans_lt ?_
    exact (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun l _ ↦
      (Polynomial.degree_C_mul_X_pow_le (l : ℕ) _).trans_lt (WithBot.coe_lt_coe.mpr l.2)
  have heq : rem + g * q = X ^ k := by linear_combination -hq
  exact (Polynomial.div_modByMonic_unique q rem hmon ⟨heq, hrem_deg⟩).2

/-- Computable Boolean check that for every $1 \le k < n$, $X^k \bmod g$ has a nonzero
coefficient at some degree $1 \le l < d$ (i.e., $X^k \bmod g$ is not constant). -/
def noBinomialDvdCheck {R : Type*} [Ring R] [DecidableEq R] (n : ℕ) {d : ℕ}
    (t : Fin d → R) : Bool :=
  (List.range n).all fun k ↦
    if k = 0 then true
    else (List.finRange d).any fun l : Fin d ↦ (l.1 != 0) && (polyRemCoeff t k l != 0)

/-- Defining equation for `noBinomialDvdCheck`. -/
theorem noBinomialDvdCheck_def {R : Type*} [Ring R] [DecidableEq R] (n : ℕ) {d : ℕ}
    (t : Fin d → R) :
    noBinomialDvdCheck n t =
      (List.range n).all fun k ↦
        if k = 0 then true
        else (List.finRange d).any fun l : Fin d ↦ (l.1 != 0) && (polyRemCoeff t k l != 0) :=
  (rfl)

/-- **Soundness of `noBinomialDvdCheck` ($d_H \ge 3$)**: if $g \in F[X]$ is monic of degree
$d \ge 1$ with $g(0) \neq 0$ and `noBinomialDvdCheck n t = true`, then every nonzero codeword
$v \in \langle g \rangle \subseteq F^n$ has Hamming weight at least $3$. -/
theorem three_le_hammingNorm_of_dvd {F : Type*} [Field F] [DecidableEq F]
    {n d : ℕ} [NeZero d] {g : F[X]} (hmon : g.Monic) (hdeg : g.natDegree = d)
    (hc0 : g.coeff 0 ≠ 0) (t : Fin d → F) (ht : ∀ l : Fin d, t l = g.coeff (l : ℕ))
    (hcheck : noBinomialDvdCheck n t = true)
    {v : Fin n → F} (hv : v ∈ TauCeti.cyclicCodeOfGenPoly n g) (hv0 : v ≠ 0) :
    3 ≤ hammingNorm v := by
  have hd1 : 1 ≤ g.natDegree := by
    have := NeZero.pos d
    omega
  have hge2 : 2 ≤ hammingNorm v := two_le_hammingNorm_of_mem_cyclicCodeOfGenPoly hd1 hc0 hv hv0
  by_contra hlt3
  have hnorm2 : hammingNorm v = 2 := by omega
  let S := Finset.univ.filter fun i : Fin n ↦ v i ≠ 0
  have hScard : S.card = 2 := hnorm2
  obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp hScard
  wlog hij_lt : (i : ℕ) < (j : ℕ) generalizing i j
  · have hji_lt : (j : ℕ) < (i : ℕ) :=
      Nat.lt_of_le_of_ne (Nat.not_lt.mp hij_lt) fun h ↦ hij (Fin.ext h).symm
    exact this j i hij.symm (by rw [Finset.pair_comm]; exact hS) hji_lt
  have hmem_i : i ∈ S := by rw [hS]; exact Finset.mem_insert_self i {j}
  have hmem_j : j ∈ S := by rw [hS]; simp
  have hvi : v i ≠ 0 := (Finset.mem_filter.mp hmem_i).2
  have hvj : v j ≠ 0 := (Finset.mem_filter.mp hmem_j).2
  have hpoly : TauCeti.codewordToPoly v = C (v i) * X ^ (i : ℕ) + C (v j) * X ^ (j : ℕ) := by
    ext m
    by_cases hm : m < n
    · rw [TauCeti.coeff_codewordToPoly v ⟨m, hm⟩, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      by_cases hmi : m = (i : ℕ)
      · subst hmi
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_lt hij_lt)), add_zero]
      · by_cases hmj : m = (j : ℕ)
        · subst hmj
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.ne_of_gt hij_lt)),
            ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmi),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hmj), add_zero]
          by_contra hvm
          have hmS : (⟨m, hm⟩ : Fin n) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvm⟩
          rw [hS, Finset.mem_insert, Finset.mem_singleton] at hmS
          rcases hmS with h1 | h2
          · exact hmi (congrArg Fin.val h1)
          · exact hmj (congrArg Fin.val h2)
    · rw [TauCeti.coeff_codewordToPoly_of_ge v (by omega), coeff_add, coeff_C_mul_X_pow,
        coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        add_zero]
  set k : ℕ := (j : ℕ) - (i : ℕ)
  have hk_pos : 0 < k := by omega
  have hk_lt : k < n := by omega
  have hcop : IsCoprime g (X ^ (i : ℕ)) :=
    (isCoprime_X_of_coeff_zero_ne_zero hc0).pow_right
  have hdvd_v : g ∣ C (v i) * X ^ (i : ℕ) + C (v j) * X ^ (j : ℕ) :=
    hpoly ▸ TauCeti.mem_cyclicCodeOfGenPoly.mp hv
  have hfactor : C (v i) * X ^ (i : ℕ) + C (v j) * X ^ (j : ℕ) =
      X ^ (i : ℕ) * (C (v i) + C (v j) * X ^ k) := by
    have hj_eq : (j : ℕ) = (i : ℕ) + k := by omega
    rw [hj_eq, pow_add]
    ring
  rw [hfactor] at hdvd_v
  have hdvd_bin : g ∣ C (v i) + C (v j) * X ^ k := hcop.dvd_of_dvd_mul_left hdvd_v
  have hdvd_monic : g ∣ X ^ k + C ((v j)⁻¹ * v i) := by
    obtain ⟨q, hq⟩ := hdvd_bin
    refine ⟨C (v j)⁻¹ * q, ?_⟩
    calc X ^ k + C ((v j)⁻¹ * v i)
        = C (v j)⁻¹ * (C (v i) + C (v j) * X ^ k) := by
          rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hvj, map_one, one_mul,
            add_comm]
      _ = C (v j)⁻¹ * (g * q) := by rw [hq]
      _ = g * (C (v j)⁻¹ * q) := by ring
  have hall := List.all_eq_true.mp (by rwa [noBinomialDvdCheck_def] at hcheck)
  have hmem_k : k ∈ List.range n := List.mem_range.mpr hk_lt
  have hk_check := hall k hmem_k
  simp only [Nat.ne_of_gt hk_pos, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
    bne_iff_ne, ne_eq] at hk_check
  obtain ⟨l, _, hl0, hrl_ne⟩ := hk_check
  have hdvd_rem := dvd_X_pow_sub_sum_polyRemCoeff hmon hdeg t ht k
  have hdvd_diff : g ∣ (∑ m : Fin d, C (polyRemCoeff t k m) * X ^ (m : ℕ)) +
      C ((v j)⁻¹ * v i) := by
    have hsub := dvd_sub hdvd_monic hdvd_rem
    have heq : X ^ k + C ((v j)⁻¹ * v i) -
        (X ^ k - ∑ m : Fin d, C (polyRemCoeff t k m) * X ^ (m : ℕ)) =
        (∑ m : Fin d, C (polyRemCoeff t k m) * X ^ (m : ℕ)) + C ((v j)⁻¹ * v i) := by ring
    rwa [heq] at hsub
  set p := (∑ m : Fin d, C (polyRemCoeff t k m) * X ^ (m : ℕ)) + C ((v j)⁻¹ * v i)
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hcl := congrArg (fun q : F[X] ↦ q.coeff (l : ℕ)) hp0
    rw [coeff_zero, coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_C,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hl0), add_zero] at hcl
    rw [Finset.sum_eq_single l] at hcl
    · simp only [coeff_C_mul_X_pow, ↓reduceIte] at hcl
      exact hrl_ne hcl
    · intro b _ hbl
      rw [coeff_C_mul_X_pow]
      split_ifs with h
      · exact absurd (Fin.ext h.symm) hbl
      · rfl
    · exact fun h ↦ absurd (Finset.mem_univ l) h
  have hp_deg : p.natDegree < g.natDegree := by
    rw [hdeg]
    refine Nat.lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · refine Nat.lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨NeZero.pos d, fun m _ ↦ ?_⟩
      exact Nat.lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) m.2
    · rw [Polynomial.natDegree_C]
      exact NeZero.pos d
  exact Nat.not_le_of_lt hp_deg (Polynomial.natDegree_le_of_dvd hdvd_diff hp_ne)

/-- Algebraic pairwise check at exponents `(i, j)` (`1 ≤ i < j < n`) certifying that
`1 + a X^i + b X^j` is not divisible by `g` for any `a, b ∈ Fˣ`: either every degree-`≥ 1`
coefficient of `X^i mod g` vanishes (ruled out by `noBinomialDvdCheck`), or for the first
nonzero degree-`≥ 1` index `m` of `r_1 = X^i mod g`, either `r_1.coeff m * r_2.coeff k ≠
r_2.coeff m * r_1.coeff k` for some `1 ≤ k < d` or `r_1.coeff m * r_2.coeff 0 =
r_2.coeff m * r_1.coeff 0`. -/
def noTrinomialPairAt {R : Type*} [Ring R] [DecidableEq R] {d : ℕ} (t : Fin d → R)
    (i j : ℕ) : Bool :=
  let r₁ := polyRemCoeff t i
  let r₂ := polyRemCoeff t j
  ((List.finRange d).filter fun m : Fin d ↦ (m.1 != 0) && (r₁ m != 0)).all fun m : Fin d ↦
    ((List.finRange d).any fun k : Fin d ↦
      (k.1 != 0) && (r₁ m * r₂ k != r₂ m * r₁ k)) ||
    (r₁ m * r₂ ⟨0, Fin.pos m⟩ == r₂ m * r₁ ⟨0, Fin.pos m⟩)

/-- Defining equation for `noTrinomialPairAt`. -/
theorem noTrinomialPairAt_def {R : Type*} [Ring R] [DecidableEq R] {d : ℕ} (t : Fin d → R)
    (i j : ℕ) :
    noTrinomialPairAt t i j =
      let r₁ := polyRemCoeff t i
      let r₂ := polyRemCoeff t j
      ((List.finRange d).filter fun m : Fin d ↦ (m.1 != 0) && (r₁ m != 0)).all fun m : Fin d ↦
        ((List.finRange d).any fun k : Fin d ↦
          (k.1 != 0) && (r₁ m * r₂ k != r₂ m * r₁ k)) ||
        (r₁ m * r₂ ⟨0, Fin.pos m⟩ == r₂ m * r₁ ⟨0, Fin.pos m⟩) := (rfl)

/-- Range-restricted trinomial non-divisibility check over `lo ≤ i < hi` and `i < j < n`,
allowing large lengths `n` (such as `n = 24, 25`) to be split into sub-ranges of size `< 200`. -/
def noTrinomialRangeCheck {R : Type*} [Ring R] [DecidableEq R] (n lo hi : ℕ) {d : ℕ}
    (t : Fin d → R) : Bool :=
  (List.range (hi - lo)).all fun δ ↦
    let i := lo + δ
    if i = 0 then true
    else (List.range (n - (i + 1))).all fun ε ↦
      noTrinomialPairAt t i (i + 1 + ε)

/-- Defining equation for `noTrinomialRangeCheck`. -/
theorem noTrinomialRangeCheck_def {R : Type*} [Ring R] [DecidableEq R] (n lo hi : ℕ) {d : ℕ}
    (t : Fin d → R) :
    noTrinomialRangeCheck n lo hi t =
      (List.range (hi - lo)).all fun δ ↦
        let i := lo + δ
        if i = 0 then true
        else (List.range (n - (i + 1))).all fun ε ↦
          noTrinomialPairAt t i (i + 1 + ε) := (rfl)

/-- Full trinomial non-divisibility check over all `1 ≤ i < j < n`. -/
def noTrinomialDvdCheck {R : Type*} [Ring R] [DecidableEq R] (n : ℕ) {d : ℕ}
    (t : Fin d → R) : Bool :=
  noTrinomialRangeCheck n 1 n t

/-- Defining equation for `noTrinomialDvdCheck`. -/
theorem noTrinomialDvdCheck_def {R : Type*} [Ring R] [DecidableEq R] (n : ℕ) {d : ℕ}
    (t : Fin d → R) :
    noTrinomialDvdCheck n t = noTrinomialRangeCheck n 1 n t := (rfl)

/-- Splitting lemma for `noTrinomialRangeCheck`: checking `[1, mid)` and `[mid, n)` separately
implies the full `noTrinomialDvdCheck n t` without ever exceeding 200 pairs per `decide` call. -/
theorem noTrinomialDvdCheck_of_split {R : Type*} [Ring R] [DecidableEq R] {n : ℕ} (mid : ℕ)
    (h1 : 1 ≤ mid) (h2 : mid ≤ n) {d : ℕ} (t : Fin d → R)
    (hlo : noTrinomialRangeCheck n 1 mid t = true)
    (hhi : noTrinomialRangeCheck n mid n t = true) :
    noTrinomialDvdCheck n t = true := by
  rw [noTrinomialDvdCheck_def, noTrinomialRangeCheck_def]
  rw [noTrinomialRangeCheck_def] at hlo hhi
  rw [List.all_eq_true] at hlo hhi ⊢
  intro δ hδ
  rw [List.mem_range] at hδ
  by_cases hlt : 1 + δ < mid
  · exact hlo δ (List.mem_range.mpr (by omega))
  · have hmem : (1 + δ - mid) ∈ List.range (n - mid) := List.mem_range.mpr (by omega)
    have h := hhi (1 + δ - mid) hmem
    have heq : mid + (1 + δ - mid) = 1 + δ := by omega
    rwa [heq] at h

/-- **Soundness of `noTrinomialDvdCheck` ($d_H \ge 4$)**: if $g \in F[X]$ is monic of degree
$d \ge 1$ with $g(0) \neq 0$, `noBinomialDvdCheck n t = true`, and
`noTrinomialDvdCheck n t = true`, then every nonzero codeword
$v \in \langle g \rangle \subseteq F^n$ has Hamming weight at least $4$. -/
theorem four_le_hammingNorm_of_dvd {F : Type*} [Field F] [DecidableEq F]
    {n d : ℕ} [NeZero d] {g : F[X]} (hmon : g.Monic) (hdeg : g.natDegree = d)
    (hc0 : g.coeff 0 ≠ 0) (t : Fin d → F) (ht : ∀ l : Fin d, t l = g.coeff (l : ℕ))
    (hbin : noBinomialDvdCheck n t = true) (htri : noTrinomialDvdCheck n t = true)
    {v : Fin n → F} (hv : v ∈ TauCeti.cyclicCodeOfGenPoly n g) (hv0 : v ≠ 0) :
    4 ≤ hammingNorm v := by
  have hge3 : 3 ≤ hammingNorm v :=
    three_le_hammingNorm_of_dvd hmon hdeg hc0 t ht hbin hv hv0
  by_contra hlt4
  have hnorm3 : hammingNorm v = 3 := by omega
  let S := Finset.univ.filter fun i : Fin n ↦ v i ≠ 0
  have hScard : S.card = 3 := hnorm3
  set L := S.sort (· ≤ ·)
  have hLlen : L.length = 3 := by rw [Finset.length_sort, hScard]
  obtain ⟨i₀, i₁, i₂, hL⟩ : ∃ i₀ i₁ i₂ : Fin n, L = [i₀, i₁, i₂] := by
    rcases L with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩ <;> simp at hLlen
    exact ⟨i₀, i₁, i₂, rfl⟩
  have hnodup : L.Nodup := S.sort_nodup (· ≤ ·)
  have hsorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  rw [hL] at hnodup hsorted
  have hle01 : i₀ ≤ i₁ := (List.pairwise_cons.mp hsorted).1 i₁ (by simp)
  have hle12 : i₁ ≤ i₂ :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 i₂ (by simp)
  have hne01 : i₀ ≠ i₁ := fun h ↦ (List.nodup_cons.mp hnodup).1 (by simp [h])
  have hne12 : i₁ ≠ i₂ :=
    fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1 (by simp [h])
  have hlt01 : (i₀ : ℕ) < (i₁ : ℕ) := Nat.lt_of_le_of_ne hle01 (fun h ↦ hne01 (Fin.ext h))
  have hlt12 : (i₁ : ℕ) < (i₂ : ℕ) := Nat.lt_of_le_of_ne hle12 (fun h ↦ hne12 (Fin.ext h))
  have hS_eq : S = {i₀, i₁, i₂} := by
    ext x
    rw [← Finset.mem_sort (· ≤ ·)]
    change x ∈ L ↔ _
    rw [hL]
    simp
  have hv_mem : ∀ x : Fin n, x ∈ S ↔ v x ≠ 0 := fun x ↦ by
    simp [S]
  have hvi₀ : v i₀ ≠ 0 := (hv_mem i₀).mp (by rw [hS_eq]; simp)
  have hvi₁ : v i₁ ≠ 0 := (hv_mem i₁).mp (by rw [hS_eq]; simp)
  have hvi₂ : v i₂ ≠ 0 := (hv_mem i₂).mp (by rw [hS_eq]; simp)
  have hpoly : TauCeti.codewordToPoly v =
      C (v i₀) * X ^ (i₀ : ℕ) + C (v i₁) * X ^ (i₁ : ℕ) + C (v i₂) * X ^ (i₂ : ℕ) := by
    ext m
    by_cases hm : m < n
    · rw [TauCeti.coeff_codewordToPoly v ⟨m, hm⟩, coeff_add, coeff_add, coeff_C_mul_X_pow,
        coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      by_cases hm0 : m = (i₀ : ℕ)
      · subst hm0
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega), add_zero, add_zero]
      · by_cases hm1 : m = (i₁ : ℕ)
        · subst hm1
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
            ite_eq_right_iff.mpr (by omega), zero_add, add_zero]
        · by_cases hm2 : m = (i₂ : ℕ)
          · subst hm2
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_zero, zero_add]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hm2), add_zero, add_zero]
            by_contra hvm
            have hmS : (⟨m, hm⟩ : Fin n) ∈ S := (hv_mem _).mpr hvm
            rw [hS_eq] at hmS
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmS
            rcases hmS with h | h | h
            · exact hm0 (congrArg Fin.val h)
            · exact hm1 (congrArg Fin.val h)
            · exact hm2 (congrArg Fin.val h)
    · rw [TauCeti.coeff_codewordToPoly_of_ge v (by omega), coeff_add, coeff_add,
        coeff_C_mul_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X_pow,
        ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), add_zero, add_zero]
  set p₁ : ℕ := (i₁ : ℕ) - (i₀ : ℕ)
  set p₂ : ℕ := (i₂ : ℕ) - (i₀ : ℕ)
  have hp₁_pos : 1 ≤ p₁ := by omega
  have hp₁₂ : p₁ < p₂ := by omega
  have hp₂_lt : p₂ < n := by omega
  have hcop : IsCoprime g (X ^ (i₀ : ℕ)) :=
    (isCoprime_X_of_coeff_zero_ne_zero hc0).pow_right
  have hdvd_v : g ∣ C (v i₀) * X ^ (i₀ : ℕ) + C (v i₁) * X ^ (i₁ : ℕ) +
      C (v i₂) * X ^ (i₂ : ℕ) :=
    hpoly ▸ TauCeti.mem_cyclicCodeOfGenPoly.mp hv
  have hfac : C (v i₀) * X ^ (i₀ : ℕ) + C (v i₁) * X ^ (i₁ : ℕ) + C (v i₂) * X ^ (i₂ : ℕ) =
      X ^ (i₀ : ℕ) * (C (v i₀) + C (v i₁) * X ^ p₁ + C (v i₂) * X ^ p₂) := by
    have h1 : (i₁ : ℕ) = (i₀ : ℕ) + p₁ := by omega
    have h2 : (i₂ : ℕ) = (i₀ : ℕ) + p₂ := by omega
    rw [h1, h2, pow_add, pow_add]
    ring
  rw [hfac] at hdvd_v
  have hdvd_tri0 : g ∣ C (v i₀) + C (v i₁) * X ^ p₁ + C (v i₂) * X ^ p₂ :=
    hcop.dvd_of_dvd_mul_left hdvd_v
  set a : F := (v i₀)⁻¹ * v i₁
  set b : F := (v i₀)⁻¹ * v i₂
  have hb_ne : b ≠ 0 := mul_ne_zero (inv_ne_zero hvi₀) hvi₂
  have hdvd_tri : g ∣ 1 + C a * X ^ p₁ + C b * X ^ p₂ := by
    obtain ⟨q, hq⟩ := hdvd_tri0
    refine ⟨C (v i₀)⁻¹ * q, ?_⟩
    calc 1 + C a * X ^ p₁ + C b * X ^ p₂
        = C (v i₀)⁻¹ * (C (v i₀) + C (v i₁) * X ^ p₁ + C (v i₂) * X ^ p₂) := by
          simp only [a, b, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hvi₀, map_one]
      _ = C (v i₀)⁻¹ * (g * q) := by rw [hq]
      _ = g * (C (v i₀)⁻¹ * q) := by ring
  set r₁ := polyRemCoeff t p₁
  set r₂ := polyRemCoeff t p₂
  have hdvd1 := dvd_X_pow_sub_sum_polyRemCoeff hmon hdeg t ht p₁
  have hdvd2 := dvd_X_pow_sub_sum_polyRemCoeff hmon hdeg t ht p₂
  set R₁ : F[X] := ∑ l : Fin d, C (r₁ l) * X ^ (l : ℕ)
  set R₂ : F[X] := ∑ l : Fin d, C (r₂ l) * X ^ (l : ℕ)
  have hdvd_lin : g ∣ 1 + C a * R₁ + C b * R₂ := by
    have hsub1 : g ∣ C a * (X ^ p₁ - R₁) := dvd_mul_of_dvd_right hdvd1 (C a)
    have hsub2 : g ∣ C b * (X ^ p₂ - R₂) := dvd_mul_of_dvd_right hdvd2 (C b)
    have hcomb := dvd_sub (dvd_sub hdvd_tri hsub1) hsub2
    have heq : 1 + C a * X ^ p₁ + C b * X ^ p₂ - C a * (X ^ p₁ - R₁) -
        C b * (X ^ p₂ - R₂) = 1 + C a * R₁ + C b * R₂ := by ring
    rwa [heq] at hcomb
  set P : F[X] := 1 + C a * R₁ + C b * R₂
  have hP0 : P = 0 := by
    by_contra hP_ne
    have hP_deg : P.natDegree < g.natDegree := by
      rw [hdeg]
      have hR1_deg : (C a * R₁).natDegree < d := by
        refine Nat.lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine Nat.lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        exact ⟨NeZero.pos d, fun l _ ↦
          Nat.lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) l.2⟩
      have hR2_deg : (C b * R₂).natDegree < d := by
        refine Nat.lt_of_le_of_lt (Polynomial.natDegree_mul_le) ?_
        rw [Polynomial.natDegree_C, zero_add]
        refine Nat.lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        exact ⟨NeZero.pos d, fun l _ ↦
          Nat.lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) l.2⟩
      refine Nat.lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ hR2_deg)
      refine Nat.lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ hR1_deg)
      rw [Polynomial.natDegree_one]
      exact NeZero.pos d
    exact Nat.not_le_of_lt hP_deg (Polynomial.natDegree_le_of_dvd hdvd_lin hP_ne)
  have hcoeff_P : ∀ l : Fin d,
      (if (l : ℕ) = 0 then (1 : F) else 0) + a * r₁ l + b * r₂ l = 0 := by
    intro l
    have hcl := congrArg (fun q : F[X] ↦ q.coeff (l : ℕ)) hP0
    have hR1_c : (C a * R₁).coeff (l : ℕ) = a * r₁ l := by
      rw [coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_single l]
      · simp
      · intro m _ hml
        rw [coeff_C_mul_X_pow]
        split_ifs with h
        · exact absurd (Fin.ext h.symm) hml
        · rfl
      · exact fun h ↦ absurd (Finset.mem_univ l) h
    have hR2_c : (C b * R₂).coeff (l : ℕ) = b * r₂ l := by
      rw [coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_single l]
      · simp
      · intro m _ hml
        rw [coeff_C_mul_X_pow]
        split_ifs with h
        · exact absurd (Fin.ext h.symm) hml
        · rfl
      · exact fun h ↦ absurd (Finset.mem_univ l) h
    rw [coeff_zero, coeff_add, coeff_add, Polynomial.coeff_one, hR1_c, hR2_c] at hcl
    simpa [eq_comm] using hcl
  -- Extract a nonzero higher coefficient `m` of `r₁` from `noBinomialDvdCheck`
  have hall_bin := List.all_eq_true.mp (by rwa [noBinomialDvdCheck_def] at hbin)
  have hp₁_check := hall_bin p₁ (List.mem_range.mpr (by omega))
  simp only [Nat.ne_of_gt hp₁_pos, ↓reduceIte, List.any_eq_true, Bool.and_eq_true,
    bne_iff_ne, ne_eq] at hp₁_check
  obtain ⟨m, hm_mem, hm0, hrm1_ne⟩ := hp₁_check
  -- Extract `noTrinomialPairAt t p₁ p₂ = true` from `noTrinomialDvdCheck`
  have hall_tri := List.all_eq_true.mp
    (by rwa [noTrinomialDvdCheck_def, noTrinomialRangeCheck_def] at htri)
  have hδ := hall_tri (p₁ - 1) (List.mem_range.mpr (by omega))
  have hp1_eq : 1 + (p₁ - 1) = p₁ := by omega
  rw [hp1_eq] at hδ
  simp only [Nat.ne_of_gt hp₁_pos, ↓reduceIte, List.all_eq_true] at hδ
  have hpair := hδ (p₂ - (p₁ + 1)) (List.mem_range.mpr (by omega))
  have hp2_eq : p₁ + 1 + (p₂ - (p₁ + 1)) = p₂ := by omega
  rw [hp2_eq, noTrinomialPairAt_def] at hpair
  have hall_pair := List.all_eq_true.mp hpair
  have hm_filt : m ∈ (List.finRange d).filter (fun m : Fin d ↦ (m.1 != 0) && (r₁ m != 0)) := by
    rw [List.mem_filter]
    exact ⟨hm_mem, by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]; exact ⟨hm0, hrm1_ne⟩⟩
  have hm_cond := hall_pair m hm_filt
  simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
    beq_iff_eq] at hm_cond
  have hm_rel := hcoeff_P m
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm0), zero_add] at hm_rel
  rcases hm_cond with ⟨k, _, hk0, hdet_ne⟩ | hdet0_eq
  · have hk_rel := hcoeff_P k
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), zero_add] at hk_rel
    have hdet : b * (r₁ m * r₂ k - r₂ m * r₁ k) = 0 := by
      linear_combination r₁ m * hk_rel - r₁ k * hm_rel
    rcases mul_eq_zero.mp hdet with hb0 | hsub0
    · exact hb_ne hb0
    · exact hdet_ne (sub_eq_zero.mp hsub0)
  · have h0_rel := hcoeff_P ⟨0, Fin.pos m⟩
    simp only [↓reduceIte] at h0_rel
    have h1 : r₁ m + b * (r₁ m * r₂ ⟨0, Fin.pos m⟩ - r₂ m * r₁ ⟨0, Fin.pos m⟩) = 0 := by
      linear_combination r₁ m * h0_rel - r₁ ⟨0, Fin.pos m⟩ * hm_rel
    rw [hdet0_eq, sub_self, mul_zero, add_zero] at h1
    exact hrm1_ne h1

end CyclicDistanceCheckers

end Papers.arxiv_2106_07962
