module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Neri, Paolo Santonastaso,
   Ferdinando Zullo, "The geometry of one-weight codes in the sum-rank metric",
   arXiv:2112.04989, https://arxiv.org/abs/2112.04989, DOI:
   https://doi.org/10.1016/j.jcta.2022.105703. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2112_04989.MultiLinearSets

import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Extremal `t = q + 1` Block-Length Classification and `2`-Fold Linearized Reed–Solomon Codes

Formalization of the extremal $t = q + 1$ part of Section 7.1 (`sec:non-hom`, lines 1270–1353) of
Alessandro Neri, Paolo Santonastaso, and Ferdinando Zullo, "The geometry of one-weight codes in the
sum-rank metric" (`arXiv:2112.04989`, JCTA 2023), under standard Lean axioms. Twisted linearized
Reed–Solomon codes and their completions continue in `TwistedLRS.lean`, and Section 7.2 (the
general lifting construction and club example) continues in `LiftingConstruction.lean`.

## Main declarations

* `oneWeight_msrd_blockLengths_of_card_add_one`, `oneWeight_msrd_blockLengths_perm_of_card_add_one`
  (Theorem `th:boundq+1`: complete classification of block-length vectors of $2$-dimensional
  one-weight MSRD codes with $t = q + 1$ blocks into $(m, \dots, m, 1, 1)$ and the binary sporadic
  profile $(m - 1, m - 1, 2)$ for $q = 2$, $m \ge 3$).
* `twoFoldMapX`, `twoFoldMapY`, `twoFoldSubspaceX`, `twoFoldSubspaceY`, `twoFoldSubspaceZ`,
  `twoFoldLRSSystem`, `isSumRankSystem_twoFoldLRSSystem`,
  `twoFoldLRSSystem_code_isOneWeight_and_isMSRD` (Theorem `thm:oneweight_MSRD_sporadic`:
  construction of $2$-fold linearized Reed–Solomon one-weight MSRD
  $[(m - 1, m - 1, 2), 2, 2 m - 1]_{2^m/2}$ codes).
* `exists_twoFoldLRSCode_gf16` (Example 7.7: concrete instantiation over
  $\mathbb{F}_{16} / \mathbb{F}_2$ yielding a nondegenerate one-weight MSRD
  $[(3, 3, 2), 2, 7]_{16/2}$ code).

## Source correspondence

* `main.tex` (Section 7 / `sec:non-hom`, Subsection 7.1: Theorem
  `th:boundq+1`, Theorem `thm:oneweight_MSRD_sporadic`, and Example 7.7).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_04989

open Function Matrix
open scoped LinearAlgebra.Projectivization

/-! ### 1. Extremal block-length classification for `t = q + 1` (Theorem 7.4) -/

section ExtremalBlockLengths

private lemma card_filter_lt_eq {t k : ℕ} (hk : k ≤ t) :
    (Finset.univ.filter fun i : Fin t ↦ i.1 < k).card = k := by
  have himg : (Finset.univ.filter fun i : Fin t ↦ i.1 < k).image Fin.val = Finset.range k := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range]
    exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hx ↦ ⟨⟨x, by omega⟩, hx, rfl⟩⟩
  rw [← Finset.card_image_of_injOn (fun _ _ _ _ h ↦ Fin.ext h), himg, Finset.card_range]

private theorem qSum_eq_card_add_one_cases {q m t : ℕ} (hq : 2 ≤ q) (hm2 : 2 ≤ m)
    (ht : t = q + 1) {n : Fin t → ℕ} (hn : ∀ i : Fin t, 1 ≤ n i)
    (hni_le_m : ∀ i : Fin t, n i ≤ m) (hanti : Antitone n)
    (hqsum_eq : q ^ m + 1 = ∑ i : Fin t, Projectivization.qSum q (n i)) :
    (∀ i : Fin t, n i = if i.1 < q - 1 then m else 1) ∨
      (q = 2 ∧ 3 ≤ m ∧ ∀ i : Fin t, n i = if i.1 < 2 then m - 1 else 2) := by
  have hpow_sum : ∑ i : Fin t, q ^ n i = (q - 1) * q ^ m + 2 * q := by
    have hmul := congrArg ((q - 1) * ·) hqsum_eq
    rw [Finset.mul_sum] at hmul
    simp_rw [Projectivization.mul_sub_one_qSum q _ (by omega : 1 ≤ q)] at hmul
    have hadd : (∑ i : Fin t, (q ^ n i - 1)) + t = ∑ i : Fin t, q ^ n i := by
      have h1 : ∑ i : Fin t, ((q ^ n i - 1) + 1) = ∑ i : Fin t, q ^ n i :=
        Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (Nat.one_le_pow (n i) q (by omega))
      rw [Finset.sum_add_distrib] at h1; simpa using h1
    have hqm_split : (q - 1) * (q ^ m + 1) = (q - 1) * q ^ m + (q - 1) := by ring
    omega
  let idx₀ : Fin t := ⟨q - 2, by omega⟩; let idx₁ : Fin t := ⟨q - 1, by omega⟩
  let idx₂ : Fin t := ⟨q, by omega⟩
  have h01 : idx₀ ≤ idx₁ := Fin.mk_le_mk.mpr (by omega)
  have h02 : idx₀ ≤ idx₂ := Fin.mk_le_mk.mpr (by omega)
  have h12 : idx₁ ≤ idx₂ := Fin.mk_le_mk.mpr (by omega)
  by_cases hidx₀ : n idx₀ = m
  · left
    have hfirst : ∀ i : Fin t, i.1 < q - 1 → n i = m := fun i hi ↦
      le_antisymm (hni_le_m i) (hidx₀ ▸ hanti (Fin.le_iff_val_le_val.mpr (by dsimp [idx₀]; omega)))
    set S := Finset.univ.filter fun i : Fin t ↦ i.1 < q - 1
    have hSc : Sᶜ = ({idx₁, idx₂} : Finset (Fin t)) := by
      ext i; simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, idx₁, idx₂]; have := i.2; omega
    have hsplit := Finset.sum_add_sum_compl S (fun i ↦ q ^ n i)
    have hsum_S : ∑ i ∈ S, q ^ n i = (q - 1) * q ^ m := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [hfirst i (Finset.mem_filter.mp hi).2],
        Finset.sum_const, card_filter_lt_eq (by omega : q - 1 ≤ t), smul_eq_mul]
    have hsum_Sc : ∑ i ∈ Sᶜ, q ^ n i = q ^ n idx₁ + q ^ n idx₂ := by
      rw [hSc, Finset.sum_pair (show idx₁ ≠ idx₂ by simp [Fin.ext_iff, idx₁, idx₂]; omega)]
    rw [hpow_sum, hsum_S, hsum_Sc] at hsplit
    have hge₁ : q ≤ q ^ n idx₁ := by simpa using Nat.pow_le_pow_right (by omega) (hn idx₁)
    have hge₂ : q ≤ q ^ n idx₂ := by simpa using Nat.pow_le_pow_right (by omega) (hn idx₂)
    have hn₁ : n idx₁ = 1 :=
      Nat.pow_right_injective hq (show q ^ n idx₁ = q ^ 1 by rw [pow_one]; omega)
    have hn₂ : n idx₂ = 1 :=
      Nat.pow_right_injective hq (show q ^ n idx₂ = q ^ 1 by rw [pow_one]; omega)
    intro i; by_cases hi : i.1 < q - 1
    · simp only [hi, ↓reduceIte]; exact hfirst i hi
    · simp only [hi, ↓reduceIte]
      rcases (show i = idx₁ ∨ i = idx₂ by
        have := i.2; simp only [Fin.ext_iff, idx₁, idx₂]; omega) with rfl | rfl <;> assumption
  · right
    have hidx₀_le : n idx₀ ≤ m - 1 := by have := hni_le_m idx₀; omega
    set T := Finset.univ.filter fun i : Fin t ↦ i.1 < q - 2
    have hT_card : T.card = q - 2 := card_filter_lt_eq (by omega)
    have hTc : Tᶜ = ({idx₀, idx₁, idx₂} : Finset (Fin t)) := by
      ext i; simp only [T, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, idx₀, idx₁, idx₂]; have := i.2; omega
    have hsplit := Finset.sum_add_sum_compl T (fun i ↦ q ^ n i)
    have hsum_T : ∑ i ∈ T, q ^ n i ≤ (q - 2) * q ^ m :=
      (Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_right (by omega) (hni_le_m i)).trans_eq
        (by rw [Finset.sum_const, hT_card, smul_eq_mul])
    have hsum_Tc : ∑ i ∈ Tᶜ, q ^ n i = q ^ n idx₀ + q ^ n idx₁ + q ^ n idx₂ := by
      rw [hTc, Finset.sum_insert (by simp [Fin.ext_iff, idx₀, idx₁, idx₂]; omega),
        Finset.sum_pair (by simp [Fin.ext_iff, idx₁, idx₂]; omega), add_assoc]
    have hn₁_le : n idx₁ ≤ m - 1 := (hanti h01).trans hidx₀_le
    have hn₂_le : n idx₂ ≤ m - 1 := (hanti h02).trans hidx₀_le
    have hsum_3 : q ^ n idx₀ + q ^ n idx₁ + q ^ n idx₂ ≤ 3 * q ^ (m - 1) := by
      have h0 := Nat.pow_le_pow_right (by omega : 1 ≤ q) hidx₀_le
      have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ q) hn₁_le
      have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ q) hn₂_le; omega
    have hqm_split : (q - 1) * q ^ m = (q - 2) * q ^ m + q ^ m := by
      rw [show q - 1 = (q - 2) + 1 by omega, add_one_mul]
    have hineq : q ^ m + 2 * q ≤ 3 * q ^ (m - 1) := by
      have hs := hsplit; rw [hpow_sum, hqm_split, hsum_Tc] at hs; omega
    have hqm_pow : q ^ m = q * q ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hq2 : q = 2 := by
      by_contra hne2
      have hge3 : 3 * q ^ (m - 1) ≤ q ^ m := by
        rw [hqm_pow]; exact Nat.mul_le_mul_right _ (by omega : 3 ≤ q)
      omega
    have h3sum : 2 ^ n idx₀ + 2 ^ n idx₁ + 2 ^ n idx₂ = 2 ^ m + 4 := by
      have hT_empty : T = ∅ := by rw [← Finset.card_eq_zero, hT_card, hq2]
      rw [hsum_Tc, hT_empty, Finset.sum_empty, zero_add, hpow_sum, hq2] at hsplit
      simpa using hsplit
    have hm3 : 3 ≤ m := by
      by_contra hlt3; have hm_eq2 : m = 2 := by omega
      have hle2 : ∀ i, n i ≤ m - 1 → 2 ^ n i ≤ 2 := fun i hi ↦ by
        simpa [hm_eq2] using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hi
      have := hle2 idx₀ hidx₀_le; have := hle2 idx₁ hn₁_le; have := hle2 idx₂ hn₂_le
      rw [hm_eq2] at h3sum; omega
    have hn₁_ge : m - 1 ≤ n idx₁ := by
      by_contra hlt; have hle_m2 : n idx₁ ≤ m - 2 := by omega
      have h0 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hidx₀_le
      have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hle_m2
      have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) ((hanti h12).trans hle_m2)
      have h2m_split : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 2) + 2 ^ (m - 2) := by
        have ha : 2 ^ (m - 1) = 2 ^ (m - 2) * 2 := by
          conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
        have hb : 2 ^ m = 2 ^ (m - 1) * 2 := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        omega
      omega
    have hn₀_eq : n idx₀ = m - 1 := by have := hanti h01; omega
    have hn₁_eq : n idx₁ = m - 1 := by omega
    have hn₂_eq : n idx₂ = 2 := by
      rw [hn₀_eq, hn₁_eq] at h3sum
      have hb : 2 ^ m = 2 ^ (m - 1) * 2 := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      exact Nat.pow_right_injective (by omega) (show 2 ^ n idx₂ = 2 ^ 2 by omega)
    refine ⟨hq2, hm3, fun i ↦ ?_⟩
    by_cases hi : i.1 < 2
    · simp only [hi, ↓reduceIte]
      rcases (show i = idx₀ ∨ i = idx₁ by simp only [Fin.ext_iff, idx₀, idx₁, hq2]; omega) with
        rfl | rfl <;> assumption
    · simp only [hi, ↓reduceIte]
      rw [show i = idx₂ by have := i.2; simp only [Fin.ext_iff, idx₂, hq2]; omega]; exact hn₂_eq

/-- For any $[(n_1, \dots, n_{q+1}), 2]_{q^m/q}$ one-weight MSRD code $C$ with non-increasing
positive block lengths $n_1 \ge \dots \ge n_{q+1} \ge 1$ ($q = |F|$, $m = [E : F]$), either
(1) $n_1 = \dots = n_{q-1} = m$ and $n_q = n_{q+1} = 1$, or
(2) $q = 2$, $3 \le m$, $n_1 = n_2 = m - 1$, and $n_3 = 2$. -/
theorem oneWeight_msrd_blockLengths_of_card_add_one {F E : Type*}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E] {t : ℕ} {n : Fin t → ℕ}
    (ht : t = Fintype.card F + 1) (hn : ∀ i : Fin t, 1 ≤ n i) (hanti : Antitone n)
    {C : Submodule E (VecSumRank E n)} (hk : Module.finrank E C = 2)
    (h1w : IsOneWeight F C (vecCodeMinDist F C)) (hMSRD : IsMSRD F C) :
    let q := Fintype.card F; let m := Module.finrank F E
    (∀ i : Fin t, n i = if i.1 < q - 1 then m else 1) ∨
      (q = 2 ∧ 3 ≤ m ∧ ∀ i : Fin t, n i = if i.1 < 2 then m - 1 else 2) := by
  dsimp only; have _ : FiniteDimensional F E := Module.Finite.of_finite
  set q := Fintype.card F; set m := Module.finrank F E
  have hq : 2 ≤ q := Fintype.one_lt_card; have hm_pos : 1 ≤ m := Module.finrank_pos
  obtain ⟨hqsum_eq, hni_le_m'⟩ := oneWeight_msrd_qSum_eq_and_finrank_le hn hk h1w hMSRD
  change q ^ m + 1 = ∑ i : Fin t, Projectivization.qSum q (n i) at hqsum_eq
  by_cases hm1 : m = 1
  · left
    have hsum1 : ∑ i : Fin t, Projectivization.qSum q (n i) = ∑ _i : Fin t, 1 := by
      rw [← hqsum_eq, hm1, pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ht]
    have hall1 := (Finset.sum_eq_sum_iff_of_le fun i (_ : i ∈ Finset.univ) ↦
      Projectivization.qSum_pos (by omega) (hn i)).mp hsum1.symm
    intro i; have hni1 : n i = 1 := (Projectivization.qSum_strictMono (by omega : 1 ≤ q)).injective
      ((hall1 i (Finset.mem_univ i)).symm.trans (Projectivization.qSum_one q).symm)
    rw [hni1, hm1]; split_ifs <;> rfl
  · exact qSum_eq_card_add_one_cases hq (by omega) ht hn (hni_le_m' (by omega)) hanti hqsum_eq

/-- Without assuming non-increasing order on $\mathbf{n}$, any $[(n_1, \dots, n_{q+1}), 2]_{q^m/q}$
one-weight MSRD code with $n_i \ge 1$ has block lengths equal up to a block permutation
$\sigma \in S_t$ to either $(m, \dots, m, 1, 1)$ or ($q = 2$, $3 \le m$) $(m - 1, m - 1, 2)$. -/
theorem oneWeight_msrd_blockLengths_perm_of_card_add_one {F E : Type*}
    [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E] {t : ℕ} {n : Fin t → ℕ}
    (ht : t = Fintype.card F + 1) (hn : ∀ i : Fin t, 1 ≤ n i)
    {C : Submodule E (VecSumRank E n)} (hk : Module.finrank E C = 2)
    (h1w : IsOneWeight F C (vecCodeMinDist F C)) (hMSRD : IsMSRD F C) :
    let q := Fintype.card F; let m := Module.finrank F E
    ∃ σ : Equiv.Perm (Fin t),
      (∀ i : Fin t, n (σ i) = if i.1 < q - 1 then m else 1) ∨
        (q = 2 ∧ 3 ≤ m ∧ ∀ i : Fin t, n (σ i) = if i.1 < 2 then m - 1 else 2) := by
  dsimp only; let σ := Tuple.sortDesc n; let n' := n ∘ σ
  let ePerm : VecSumRank E n ≃ₗ[E] VecSumRank E n' :=
    LinearEquiv.piCongrLeft' E (fun i : Fin t ↦ Fin (n i) → E) σ.symm
  have hwt_perm : ∀ x : VecSumRank E n,
      vecSumRankWeight F (ePerm.toLinearMap x) = vecSumRankWeight F x := fun x ↦
    Fintype.sum_equiv σ (fun i ↦ vecRank F (x (σ i))) (fun i ↦ vecRank F (x i)) (fun _ ↦ rfl)
  let C' : Submodule E (VecSumRank E n') := C.map ePerm.toLinearMap
  have hk' : Module.finrank E C' = 2 := (ePerm.finrank_map_eq C).trans hk
  have hmin_eq : vecCodeMinDist F C' = vecCodeMinDist F C := by
    rw [vecCodeMinDist_def, vecCodeMinDist_def]; congr 1; ext w; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨y, hy, hy0, hwx⟩ ↦ ?_, fun ⟨x, hx, hx0, hwx⟩ ↦ ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      exact ⟨x, hx, fun h0 ↦ hy0 (by simp [h0]), (hwt_perm x).symm.trans hwx⟩
    · exact ⟨ePerm.toLinearMap x, Submodule.mem_map_of_mem hx,
        fun h0 ↦ hx0 (ePerm.injective (h0.trans (map_zero ePerm).symm)), (hwt_perm x).trans hwx⟩
  have h1w' : IsOneWeight F C' (vecCodeMinDist F C') := by
    rw [hmin_eq, isOneWeight_def]; rintro y hy hy0
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
    rw [hwt_perm x]; exact (isOneWeight_def C _).mp h1w x hx fun h0 ↦ hy0 (by simp [h0])
  have hMSRD' : IsMSRD F C' := by
    obtain ⟨_, hd_eq⟩ := (isMSRD_def C).mp hMSRD
    have hsum_n : ∑ i : Fin t, n' i = ∑ i : Fin t, n i :=
      Fintype.sum_equiv σ (fun i ↦ n (σ i)) n (fun _ ↦ rfl)
    rw [isMSRD_def, hk', hmin_eq, hsum_n, ← hk]; exact ⟨by omega, hd_eq⟩
  exact ⟨σ, oneWeight_msrd_blockLengths_of_card_add_one ht (fun i ↦ hn (σ i))
    (Tuple.antitone_sortDesc n) hk' h1w' hMSRD'⟩

end ExtremalBlockLengths

/-! ### 2. Sporadic `2`-fold linearized Reed–Solomon codes for `q = 2` (Section 7.1) -/

section TwoFoldLRS

private theorem zmod2_eq_zero_or_one : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

/-- The $\mathbb{F}_2$-linear embedding $x \mapsto (x, x^2)$ from $E$ into $E^2$. -/
def twoFoldMapX (E : Type*) [Field E] [Algebra (ZMod 2) E] :
    E →ₗ[ZMod 2] (Fin 2 → E) where
  toFun x := ![x, x ^ 2]
  map_add' x y := by
    have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
    ext j; fin_cases j <;> simp [add_pow_char]
  map_smul' c x := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-- The $\mathbb{F}_2$-linear embedding $x \mapsto (x, x^2 + \delta x)$ from $E$ into $E^2$. -/
def twoFoldMapY {E : Type*} [Field E] [Algebra (ZMod 2) E] (δ : E) :
    E →ₗ[ZMod 2] (Fin 2 → E) where
  toFun x := ![x, x ^ 2 + δ * x]
  map_add' x y := by
    have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
    ext j; fin_cases j
    · simp
    · change (x + y) ^ 2 + δ * (x + y) = (x ^ 2 + δ * x) + (y ^ 2 + δ * y)
      rw [add_pow_char]; ring
  map_smul' c x := by
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp

/-- The first block subspace $\mathcal{X} = \{(x, x^2) \mid x \in \mathcal{H}\} \le E^2$ of a
$2$-fold linearized Reed–Solomon system over $\mathbb{F}_2$. -/
def twoFoldSubspaceX {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (H : Submodule (ZMod 2) E) : Submodule (ZMod 2) (Fin 2 → E) :=
  H.map (twoFoldMapX E)

/-- The second block subspace $\mathcal{Y}_\delta = \{(x, x^2 + \delta x) \mid x \in \mathcal{H}\}
\le E^2$ of a $2$-fold linearized Reed–Solomon system over $\mathbb{F}_2$. -/
def twoFoldSubspaceY {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (H : Submodule (ZMod 2) E) (δ : E) : Submodule (ZMod 2) (Fin 2 → E) :=
  H.map (twoFoldMapY δ)

/-- The third block subspace
$\mathcal{Z}_\delta = \langle (1, 0), (0, \delta) \rangle_{\mathbb{F}_2} \le E^2$ of a $2$-fold
linearized Reed–Solomon system over $\mathbb{F}_2$. -/
def twoFoldSubspaceZ {E : Type*} [Field E] [Algebra (ZMod 2) E] (δ : E) :
    Submodule (ZMod 2) (Fin 2 → E) :=
  Submodule.span (ZMod 2) {![1, 0], ![0, δ]}

/-- The $3$-block subspace tuple $\mathcal{U} = (\mathcal{X}, \mathcal{Y}_\delta,
\mathcal{Z}_\delta)$ defining $2$-fold linearized Reed–Solomon codes over $\mathbb{F}_2$. -/
def twoFoldLRSSystem {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (H : Submodule (ZMod 2) E) (δ : E) : Fin 3 → Submodule (ZMod 2) (Fin 2 → E) :=
  ![twoFoldSubspaceX H, twoFoldSubspaceY H δ, twoFoldSubspaceZ δ]

variable {E : Type*} [Field E] [Algebra (ZMod 2) E]

theorem mem_twoFoldSubspaceX_iff {H : Submodule (ZMod 2) E} {v : Fin 2 → E} :
    v ∈ twoFoldSubspaceX H ↔ ∃ x ∈ H, ![x, x ^ 2] = v := Submodule.mem_map

theorem mem_twoFoldSubspaceY_iff {H : Submodule (ZMod 2) E} {δ : E} {v : Fin 2 → E} :
    v ∈ twoFoldSubspaceY H δ ↔ ∃ x ∈ H, ![x, x ^ 2 + δ * x] = v := Submodule.mem_map

theorem twoFoldSubspaceZ_def (δ : E) :
    twoFoldSubspaceZ δ = Submodule.span (ZMod 2) {![1, 0], ![0, δ]} := rfl

theorem twoFoldLRSSystem_def (H : Submodule (ZMod 2) E) (δ : E) :
    twoFoldLRSSystem H δ = ![twoFoldSubspaceX H, twoFoldSubspaceY H δ, twoFoldSubspaceZ δ] := rfl

private theorem finrank_map_of_injective_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {f : E →ₗ[ZMod 2] V} (hf : Function.Injective f) (H : Submodule (ZMod 2) E) :
    Module.finrank (ZMod 2) (H.map f) = Module.finrank (ZMod 2) H := by
  have hrange : LinearMap.range (f.comp H.subtype) = H.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  exact hrange ▸ LinearMap.finrank_range_of_inj (hf.comp H.subtype_injective)

private theorem isScatteredLinearSet_twoFoldSubspaceX [FiniteDimensional (ZMod 2) E]
    (H : Submodule (ZMod 2) E) :
    Projectivization.IsScatteredLinearSet E (twoFoldSubspaceX H) := by
  have _ : FiniteDimensional (ZMod 2) (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  let eProd : (E × E) ≃ₗ[E] (Fin 2 → E) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun v ↦ (v 0, v 1), left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun v ↦ by ext j; fin_cases j <;> rfl
      map_add' := fun _ _ ↦ by ext j; fin_cases j <;> rfl
      map_smul' := fun _ _ ↦ by ext j; fin_cases j <;> rfl }
  refine ((Projectivization.isScatteredLinearSet_graph_frobeniusMul (ZMod 2) E
    (one_ne_zero : (1 : E) ≠ 0)).map_linearEquiv eProd).mono ?_
  rintro _ ⟨x, _, rfl⟩
  exact ⟨(x, x ^ 2), by simp [Projectivization.frobeniusMulLinearMap_apply], rfl⟩

private theorem isScatteredLinearSet_twoFoldSubspaceY [FiniteDimensional (ZMod 2) E]
    (H : Submodule (ZMod 2) E) (δ : E) :
    Projectivization.IsScatteredLinearSet E (twoFoldSubspaceY H δ) := by
  let eShear : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E) :=
    { toFun := fun v ↦ ![v 0, v 1 + δ * v 0], invFun := fun v ↦ ![v 0, v 1 - δ * v 0]
      left_inv := fun v ↦ by ext j; fin_cases j <;> simp
      right_inv := fun v ↦ by ext j; fin_cases j <;> simp
      map_add' := fun u v ↦ by ext j; fin_cases j <;> simp; ring
      map_smul' := fun c v ↦ by ext j; fin_cases j <;> simp; ring }
  have heq : twoFoldSubspaceY H δ =
      (twoFoldSubspaceX H).map (eShear.restrictScalars (ZMod 2)).toLinearMap := by
    ext v; simp only [mem_twoFoldSubspaceY_iff, Submodule.mem_map, mem_twoFoldSubspaceX_iff]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨![x, x ^ 2], ⟨x, hx, rfl⟩, h ▸ rfl⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩
  rw [heq]; exact (isScatteredLinearSet_twoFoldSubspaceX H).map_linearEquiv eShear

private lemma linearIndependent_one_zero_zero_mul {δ : E} (hδ0 : δ ≠ 0) :
    LinearIndependent (ZMod 2) (![![(1 : E), 0], ![(0 : E), δ]] : Fin 2 → Fin 2 → E) := by
  rw [Fintype.linearIndependent_iff]; intro g hg j
  fin_cases j
  · exact by simpa [Fin.sum_univ_two] using congrFun hg 0
  · exact (smul_eq_zero.mp (by simpa [Fin.sum_univ_two] using congrFun hg 1)).resolve_right hδ0

private theorem isScatteredLinearSet_twoFoldSubspaceZ {δ : E} (hδ0 : δ ≠ 0) :
    Projectivization.IsScatteredLinearSet E (twoFoldSubspaceZ δ) := by
  let eDiag : (Fin 2 → E) ≃ₗ[E] (Fin 2 → E) :=
    { toFun := fun v ↦ ![v 0, δ * v 1], invFun := fun v ↦ ![v 0, δ⁻¹ * v 1]
      left_inv := fun v ↦ by ext j; fin_cases j <;> simp [inv_mul_cancel_left₀ hδ0]
      right_inv := fun v ↦ by ext j; fin_cases j <;> simp [mul_inv_cancel_left₀ hδ0]
      map_add' := fun u v ↦ by ext j; fin_cases j <;> simp [mul_add]
      map_smul' := fun c v ↦ by ext j; fin_cases j <;> simp [mul_left_comm] }
  let S₀ := Projectivization.stdFieldSubspace (ZMod 2) E 2
  have hsc0 := (Projectivization.isHScattered_stdFieldSubspace (ZMod 2) E 2 1).isScatteredLinearSet
  have hle : twoFoldSubspaceZ δ ≤ S₀.map (eDiag.restrictScalars (ZMod 2)).toLinearMap := by
    rw [twoFoldSubspaceZ_def, Submodule.span_le]; rintro v (rfl | rfl)
    · exact ⟨Pi.single 0 1, Projectivization.single_mem_stdFieldSubspace _ _ _,
        by ext j; fin_cases j <;> simp [eDiag]⟩
    · exact ⟨Pi.single 1 1, Projectivization.single_mem_stdFieldSubspace _ _ _,
        by ext j; fin_cases j <;> simp [eDiag]⟩
  have _ : Module.Finite (ZMod 2) ↥S₀ :=
    Module.finite_of_finrank_pos (by rw [Projectivization.finrank_stdFieldSubspace]; omega)
  have _ : Module.Finite (ZMod 2) ↥(S₀.map (eDiag.restrictScalars (ZMod 2)).toLinearMap) :=
    Module.Finite.map _ _
  exact (hsc0.map_linearEquiv eDiag).mono hle

/-- For $3 \le m$, an extension field $E$ of $\mathbb{F}_2$ of degree $m$, an
$(m - 1)$-dimensional $\mathbb{F}_2$-subspace $\mathcal{H} \le E$, and $\delta \notin \mathcal{H}$,
`twoFoldLRSSystem H δ` is an $[(m - 1, m - 1, 2), 2, 2 m - 1]_{2^m/2}$ system whose multi-linear
set is scattered and covers $\mathrm{PG}(1, E)$. -/
theorem isSumRankSystem_twoFoldLRSSystem [FiniteDimensional (ZMod 2) E] {m : ℕ}
    (hm : 3 ≤ m) (hE : Module.finrank (ZMod 2) E = m)
    {H : Submodule (ZMod 2) E} (hH : Module.finrank (ZMod 2) H = m - 1)
    {δ : E} (hδ : δ ∉ H) :
    IsScatteredMultiLinearSet E (twoFoldLRSSystem H δ) ∧
      multiLinearSet E (twoFoldLRSSystem H δ) = Set.univ ∧
      IsSumRankSystem (ZMod 2) E ![m - 1, m - 1, 2] 2 (2 * m - 1) (twoFoldLRSSystem H δ) := by
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) E).injective 2
  have _ : Finite E := Module.finite_of_finite (ZMod 2)
  have _ : FiniteDimensional (ZMod 2) (Fin 2 → E) := Module.Finite.trans E (Fin 2 → E)
  have _ : Finite (ℙ E (Fin 2 → E)) :=
    Finite.of_surjective (fun x : {v : Fin 2 → E // v ≠ 0} ↦ Projectivization.mk E x.1 x.2)
      fun P ↦ ⟨⟨P.rep, P.rep_ne_zero⟩, P.mk_rep⟩
  have hδ0 : δ ≠ 0 := fun h0 ↦ hδ (h0 ▸ H.zero_mem)
  set U := twoFoldLRSSystem H δ
  have hdim : ∀ i : Fin 3, Module.finrank (ZMod 2) (U i) = (![m - 1, m - 1, 2] : Fin 3 → ℕ) i :=
    fun i ↦ by
      fin_cases i
      · exact (finrank_map_of_injective_zmod2
          (fun x y h ↦ by simpa [twoFoldMapX] using congrFun h 0) H).trans hH
      · exact (finrank_map_of_injective_zmod2
          (fun x y h ↦ by simpa [twoFoldMapY] using congrFun h 0) H).trans hH
      · have hr : Set.range ![![(1 : E), 0], ![(0 : E), δ]] = {![1, 0], ![0, δ]} := by
          ext v; simp [or_comm]
        change Module.finrank (ZMod 2) (twoFoldSubspaceZ δ) = 2
        rw [twoFoldSubspaceZ_def, ← hr,
          finrank_span_eq_card (linearIndependent_one_zero_zero_mul hδ0), Fintype.card_fin]
  have hsc_comp : ∀ i : Fin 3, Projectivization.IsScatteredLinearSet E (U i) := fun i ↦ by
    fin_cases i
    · exact isScatteredLinearSet_twoFoldSubspaceX H
    · exact isScatteredLinearSet_twoFoldSubspaceY H δ
    · exact isScatteredLinearSet_twoFoldSubspaceZ hδ0
  have hdisj : Pairwise (Disjoint on fun i : Fin 3 ↦ Projectivization.linearSet E (U i)) := by
    have hdisj01 : Disjoint (Projectivization.linearSet E (twoFoldSubspaceX H))
        (Projectivization.linearSet E (twoFoldSubspaceY H δ)) := by
      refine Set.disjoint_left.mpr fun P hPX hPY ↦ ?_
      obtain ⟨_, ⟨x, hxH, rfl⟩, hx0, rfl⟩ := hPX
      obtain ⟨_, ⟨y, hyH, rfl⟩, hy0, hmk⟩ := hPY
      have hy_ne : y ≠ 0 := fun h ↦ hy0 (by simp [twoFoldMapY, h])
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' E _ _ hy0 hx0).mp hmk
      have hcx : c * x = y := by simpa [twoFoldMapX, twoFoldMapY] using congrFun hc 0
      have hcy : c * x ^ 2 = y ^ 2 + δ * y := by
        simpa [twoFoldMapX, twoFoldMapY] using congrFun hc 1
      have h1 : y * x = y ^ 2 + δ * y :=
        calc y * x = (c * x) * x := by rw [hcx]
          _ = c * x ^ 2 := by ring
          _ = y ^ 2 + δ * y := hcy
      have hxy : y * (x + y + δ) = 0 := by
        calc y * (x + y + δ) = y * x + (y ^ 2 + δ * y) := by ring
          _ = 0 := by rw [h1, CharTwo.add_self_eq_zero]
      exact hδ ((CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hxy).resolve_left hy_ne)).symm ▸
        H.add_mem hxH hyH)
    have hZ_sub : ∀ {v : Fin 2 → E}, v ∈ twoFoldSubspaceZ δ → v ≠ 0 →
        v = ![0, δ] ∨ v = ![1, 0] ∨ v = ![1, δ] := fun {v} hv hv0 ↦ by
      rw [twoFoldSubspaceZ_def, Set.pair_comm, Submodule.mem_span_insert] at hv
      obtain ⟨b, _, hu, rfl⟩ := hv; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl
      · exact (hv0 (by simp)).elim
      · exact Or.inl (by ext j; fin_cases j <;> simp)
      · exact Or.inr (Or.inl (by ext j; fin_cases j <;> simp))
      · exact Or.inr (Or.inr (by ext j; fin_cases j <;> simp))
    have hdisj02 : Disjoint (Projectivization.linearSet E (twoFoldSubspaceX H))
        (Projectivization.linearSet E (twoFoldSubspaceZ δ)) := by
      refine Set.disjoint_left.mpr fun P hPX hPZ ↦ ?_
      rcases hPX with ⟨_, ⟨x, hxH, rfl⟩, hx0, rfl⟩; rcases hPZ with ⟨v, hvZ, hv0, hmk⟩
      have hx_ne : x ≠ 0 := fun h ↦ hx0 (by simp [twoFoldMapX, h])
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' E _ _ hv0 hx0).mp hmk
      have hc0 : c * x = v 0 := by simpa [twoFoldMapX] using congrFun hc 0
      have hc1 : c * x ^ 2 = v 1 := by simpa [twoFoldMapX] using congrFun hc 1
      rcases hZ_sub hvZ hv0 with rfl | rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
      · exact hδ0 (by rw [← hc1, show c * x ^ 2 = (c * x) * x by ring, hc0, zero_mul])
      · exact hx_ne (by rw [← hc1, show c * x ^ 2 = (c * x) * x by ring, hc0, one_mul])
      · have hxeq : x = δ := by rw [← hc1, show c * x ^ 2 = (c * x) * x by ring, hc0, one_mul]
        exact hδ (hxeq ▸ hxH)
    have hdisj12 : Disjoint (Projectivization.linearSet E (twoFoldSubspaceY H δ))
        (Projectivization.linearSet E (twoFoldSubspaceZ δ)) := by
      refine Set.disjoint_left.mpr fun P hPY hPZ ↦ ?_
      rcases hPY with ⟨_, ⟨x, hxH, rfl⟩, hx0, rfl⟩; rcases hPZ with ⟨v, hvZ, hv0, hmk⟩
      have hx_ne : x ≠ 0 := fun h ↦ hx0 (by simp [twoFoldMapY, h])
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' E _ _ hv0 hx0).mp hmk
      have hc0 : c * x = v 0 := by simpa [twoFoldMapY] using congrFun hc 0
      have hc1 : c * (x ^ 2 + δ * x) = v 1 := by simpa [twoFoldMapY] using congrFun hc 1
      rcases hZ_sub hvZ hv0 with rfl | rfl | rfl <;>
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
      · exact hδ0 (by rw [← hc1, show c * (x ^ 2 + δ * x) = (c * x) * (x + δ) by ring, hc0,
          zero_mul])
      · have hx_eq : x * (x + δ) = 0 := by
          calc x * (x + δ) = (c * x) * (x ^ 2 + δ * x) := by rw [hc0, one_mul]; ring
            _ = x * (c * (x ^ 2 + δ * x)) := by ring
            _ = 0 := by rw [hc1, mul_zero]
        exact hδ (CharTwo.add_eq_zero.mp ((mul_eq_zero.mp hx_eq).resolve_left hx_ne) ▸ hxH)
      · have h1 : x ^ 2 + δ * x = x * δ := by
          calc x ^ 2 + δ * x = (c * x) * (x ^ 2 + δ * x) := by rw [hc0, one_mul]
            _ = x * (c * (x ^ 2 + δ * x)) := by ring
            _ = x * δ := by rw [hc1]
        have h2 : x * x = 0 := by
          calc x * x = (x ^ 2 + δ * x) + δ * x := by
                rw [sq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
            _ = 0 := by rw [h1, mul_comm x δ, CharTwo.add_self_eq_zero]
        exact hx_ne (mul_self_eq_zero.mp h2)
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      (first | exact absurd rfl hij | exact hdisj01 | exact hdisj02 | exact hdisj01.symm |
        exact hdisj12 | exact hdisj02.symm | exact hdisj12.symm)
  have hsc : IsScatteredMultiLinearSet E U :=
    (isScatteredMultiLinearSet_iff_pairwiseDisjoint_and_scattered U).mpr ⟨hdisj, hsc_comp⟩
  have huniv : multiLinearSet E U = Set.univ := by
    have hcard_u : (multiLinearSet E U).ncard = 2 ^ m + 1 := by
      rw [(ncard_multiLinearSet_eq_sum_iff_pairwiseDisjoint U).mpr hdisj, Fin.sum_univ_three]
      simp_rw [(linearSet_scattered_iff_card_eq_div _).mp (hsc_comp _), hdim, ZMod.card 2]
      dsimp
      have hb : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        ring
      have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ 2 (by omega)
      omega
    have huniv_card : (Set.univ : Set (ℙ E (Fin 2 → E))).ncard = 2 ^ m + 1 := by
      rw [Projectivization.ncard_univ_eq_qSum, Module.finrank_fin_fun,
        Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E), Nat.card_zmod, hE,
        Projectivization.qSum_succ, Projectivization.qSum_one, pow_one, add_comm]
    exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by rw [huniv_card, hcard_u]) (Set.toFinite _)
  have hw1 : ∀ P : ℙ E (Fin 2 → E), multiLinearSetWeight E U P = 1 := fun P ↦ by
    have hpos := (multiLinearSetWeight_pos_iff_mem_multiLinearSet U P).mpr
      (huniv ▸ Set.mem_univ P)
    have hle1 := hsc P; omega
  have hsys := (isSumRankSystem_of_forall_multiLinearSetWeight_eq hdim (le_refl 1) hw1).2
  have hsum_len : (∑ i : Fin 3, (![m - 1, m - 1, 2] : Fin 3 → ℕ) i) - 1 = 2 * m - 1 := by
    rw [Fin.sum_univ_three]; dsimp; omega
  rw [hsum_len] at hsys; exact ⟨hsc, huniv, hsys⟩

/-- For $3 \le m$, every code $C$ in $\Phi([\mathcal{U}])$ associated with `twoFoldLRSSystem H δ`
is a sum-rank nondegenerate one-weight MSRD $[(m - 1, m - 1, 2), 2, 2 m - 1]_{2^m/2}$ code. -/
theorem twoFoldLRSSystem_code_isOneWeight_and_isMSRD [FiniteDimensional (ZMod 2) E] {m : ℕ}
    (hm : 3 ≤ m) (hE : Module.finrank (ZMod 2) E = m)
    {H : Submodule (ZMod 2) E} (hH : Module.finrank (ZMod 2) H = m - 1)
    {δ : E} (hδ : δ ∉ H)
    (b : (i : Fin 3) → Module.Basis (Fin ((![m - 1, m - 1, 2] : Fin 3 → ℕ) i)) (ZMod 2)
      (twoFoldLRSSystem H δ i))
    {C : Submodule E (VecSumRank E ![m - 1, m - 1, 2])}
    (hC : AreSumRankEquivalent (ZMod 2) (codeOfSystemBasis (twoFoldLRSSystem H δ) b) C) :
    IsVecSumRankNondegenerate (ZMod 2) C ∧ Module.finrank E C = 2 ∧
      vecCodeMinDist (ZMod 2) C = 2 * m - 1 ∧
      IsOneWeight (ZMod 2) C (2 * m - 1) ∧ IsMSRD (ZMod 2) C := by
  obtain ⟨hsc, huniv, hsys⟩ := isSumRankSystem_twoFoldLRSSystem hm hE hH hδ
  obtain ⟨_, hfin₀, _, _, _⟩ := codeOfSystemBasis_spec hsys b
  obtain ⟨h1w, hmsrd⟩ :=
    (isOneWeight_and_isMSRD_iff_isScatteredMultiLinearSet_and_univ hsys b hC).mpr ⟨hsc, huniv⟩
  have hmin : vecCodeMinDist (ZMod 2) C = 2 * m - 1 := by
    obtain ⟨_, hd_eq⟩ := (isMSRD_def C).mp hmsrd
    rw [hd_eq, hC.finrank_eq.symm, hfin₀, Fin.sum_univ_three]; dsimp; omega
  exact ⟨hmsrd.isVecSumRankNondegenerate, hC.finrank_eq.symm.trans hfin₀, hmin, h1w, hmsrd⟩

end TwoFoldLRS

private lemma zmod2_factor_eq_x2_add_x_add_one {p q c : Polynomial (ZMod 2)}
    (hp_ev : ∀ r : ZMod 2, p.eval r ≠ 0) (hpq : p = q * c) (hq1 : 1 ≤ q.natDegree)
    (hq2 : q.natDegree ≤ 2) : q = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  have hq0 : q.eval 0 ≠ 0 := fun h ↦ hp_ev 0 (by rw [hpq, Polynomial.eval_mul, h, zero_mul])
  have hq1e : q.eval 1 ≠ 0 := fun h ↦ hp_ev 1 (by rw [hpq, Polynomial.eval_mul, h, zero_mul])
  have hqf : q = Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) := by
    ext k; by_cases hk : k ≤ 2
    · interval_cases k <;> simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      have h1 : (Polynomial.C (q.coeff 2) * Polynomial.X ^ 2 + Polynomial.C (q.coeff 1) *
          Polynomial.X + Polynomial.C (q.coeff 0)).natDegree ≤ 2 := by compute_degree!
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hc0 : q.coeff 0 = 1 := (zmod2_eq_zero_or_one _).resolve_left fun h ↦ hq0 <| by
    rw [hqf]; simp [h]
  have hc12 : q.coeff 1 = q.coeff 2 := by
    rcases zmod2_eq_zero_or_one (q.coeff 1) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (q.coeff 2) with hb | hb <;>
      first | (rw [ha, hb]; done) | (rw [hqf, hc0, ha, hb] at hq1e; exfalso; exact absurd (by
        simpa only [map_one, one_mul, map_zero, zero_mul, add_zero, zero_add,
          Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
          Polynomial.eval_one] using hq1e) (by decide))
  have hc2 : q.coeff 2 = 1 := (zmod2_eq_zero_or_one _).resolve_left fun h ↦ by
    have hq1' : q = 1 := by
      simpa only [h, hc12, hc0, map_zero, zero_mul, add_zero, zero_add, map_one] using hqf
    rw [hq1', Polynomial.natDegree_one] at hq1; omega
  rw [hqf, hc12, hc2, hc0]; simp

private theorem irreducible_x4_add_x_add_one :
    Irreducible (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2)) := by
  let p : Polynomial (ZMod 2) := Polynomial.X ^ 4 + Polynomial.X + 1
  have hp_deg : p.natDegree = 4 := by dsimp [p]; compute_degree!
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp_deg
  have hp_ev : ∀ r : ZMod 2, p.eval r ≠ 0 := fun r ↦ by
    rcases zmod2_eq_zero_or_one r with rfl | rfl <;>
      simp only [p, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] <;> decide
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨u, _, hu_eq⟩ := Polynomial.isUnit_iff.mp hu
    exact absurd (congrArg Polynomial.natDegree hu_eq)
      (by rw [Polynomial.natDegree_C, hp_deg]; omega)
  · change p = a * b at hab
    have ha0 := left_ne_zero_of_mul (hab ▸ hp_ne); have hb0 := right_ne_zero_of_mul (hab ▸ hp_ne)
    by_contra hnot; push Not at hnot
    have deg_pos : ∀ {q : Polynomial (ZMod 2)}, q ≠ 0 → ¬ IsUnit q → 1 ≤ q.natDegree := fun {q}
        hq0 hnu ↦ Nat.pos_of_ne_zero fun hqd ↦ hnu <| by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hqd]
      exact Polynomial.isUnit_C.mpr ((zmod2_eq_zero_or_one (q.coeff 0)).resolve_left
        (fun hc0 ↦ hq0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hqd, hc0, map_zero])) ▸
          isUnit_one)
    have had := deg_pos ha0 hnot.1; have hbd := deg_pos hb0 hnot.2
    have hsum : a.natDegree + b.natDegree = 4 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp_deg]
    have hdeg_x2 : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree = 2 := by
      compute_degree!
    have h_eq : a = Polynomial.X ^ 2 + Polynomial.X + 1 ∧
        b = Polynomial.X ^ 2 + Polynomial.X + 1 := by
      by_cases hle : a.natDegree ≤ 2
      · have ha := zmod2_factor_eq_x2_add_x_add_one hp_ev hab had hle
        have : a.natDegree = 2 := ha ▸ hdeg_x2
        exact ⟨ha, zmod2_factor_eq_x2_add_x_add_one hp_ev (hab.trans (mul_comm a b)) hbd (by omega)⟩
      · have hb := zmod2_factor_eq_x2_add_x_add_one hp_ev (hab.trans (mul_comm a b)) hbd (by omega)
        have : b.natDegree = 2 := hb ▸ hdeg_x2
        exact absurd hsum (by omega)
    rw [h_eq.1, h_eq.2] at hab
    have hsq : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) *
        (Polynomial.X ^ 2 + Polynomial.X + 1) = Polynomial.X ^ 4 + Polynomial.X ^ 2 + 1 := by
      rw [← sq, show (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial (ZMod 2)) =
        Polynomial.X ^ 2 + (Polynomial.X + 1) by ring, add_pow_char, add_pow_char]; ring
    have hc2 := congrArg (fun f : Polynomial (ZMod 2) ↦ f.coeff 2) (hab.trans hsq)
    dsimp only [p] at hc2; simp [Polynomial.coeff_X] at hc2

/-- Explicit $2 \times (3 + 3 + 2)$ block generator matrix of the $2$-fold linearized
Reed–Solomon code over $\mathbb{F}_{16}/\mathbb{F}_2$ (Example 7.7). -/
def twoFoldExGenMat {E : Type*} [Ring E] (β : E) :
    (i : Fin 3) → Matrix (Fin 2) (Fin ((![3, 3, 2] : Fin 3 → ℕ) i)) E :=
  fun i ↦ Matrix.of fun r j ↦ match i.1, r.1, j.1 with
    | 0, 0, 0 => 1 | 0, 0, 1 => β | 0, 0, 2 => β ^ 2
    | 0, 1, 0 => 1 | 0, 1, 1 => β ^ 2 | 0, 1, 2 => β ^ 4
    | 1, 0, 0 => 1 | 1, 0, 1 => β | 1, 0, 2 => β ^ 2
    | 1, 1, 0 => β ^ 14 | 1, 1, 1 => β ^ 10 | 1, 1, 2 => β ^ 8
    | 2, 0, 0 => 1 | 2, 0, 1 => 0 | 2, 1, 0 => 0 | 2, 1, 1 => β ^ 3 | _, _, _ => 0

/-- Example 7.7: concrete instantiation over $\mathbb{F}_{16} / \mathbb{F}_2$ ($m = 4$) with
$\beta^4 + \beta + 1 = 0$, $\mathcal{H} = \langle 1, \beta, \beta^2 \rangle_{\mathbb{F}_2}$,
and $\delta = \beta^3$, realizing the explicit block generator matrix `twoFoldExGenMat β` of
the $[(3, 3, 2), 2, 7]_{16/2}$ one-weight MSRD $2$-fold linearized Reed–Solomon code. -/
theorem exists_twoFoldLRSCode_gf16 :
    ∃ (β : GaloisField 2 4) (C : Submodule (GaloisField 2 4)
        (VecSumRank (GaloisField 2 4) ![3, 3, 2])),
      β ^ 4 + β + 1 = 0 ∧
      let H := Submodule.span (ZMod 2) ({1, β, β ^ 2} : Set (GaloisField 2 4))
      let G := twoFoldExGenMat β
      β ^ 3 ∉ H ∧ Module.finrank (ZMod 2) H = 3 ∧
      (flatCode C).IsGeneratorMatrix (blockMatrix G) ∧
      systemOfGeneratorMatrix (ZMod 2) G = twoFoldLRSSystem H (β ^ 3) ∧
      IsVecSumRankNondegenerate (ZMod 2) C ∧ Module.finrank (GaloisField 2 4) C = 2 ∧
      vecCodeMinDist (ZMod 2) C = 7 ∧ IsOneWeight (ZMod 2) C 7 ∧ IsMSRD (ZMod 2) C := by
  let GF16 := GaloisField 2 4
  let _ : Fintype GF16 := Fintype.ofFinite GF16
  have hfinE : Module.finrank (ZMod 2) GF16 = 4 := GaloisField.finrank 2 (by decide)
  have hcard16 : Fintype.card GF16 = 16 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hfinE]; norm_num
  have _ : CharP GF16 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) GF16).injective 2
  let p : Polynomial (ZMod 2) := Polynomial.X ^ 4 + Polynomial.X + 1
  have hp_dvd : p ∣ Polynomial.X ^ 16 - Polynomial.X := by
    refine ⟨Polynomial.X ^ 12 + Polynomial.X ^ 9 + Polynomial.X ^ 8 + Polynomial.X ^ 6 +
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X, ?_⟩
    have h2 : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [← map_ofNat Polynomial.C 2, show (2 : ZMod 2) = 0 from rfl, map_zero]
    rw [sub_eq_add_neg, CharTwo.neg_eq]; dsimp [p]; ring_nf; simp [h2]
  have hbig_splits : ((Polynomial.X ^ 16 - Polynomial.X : Polynomial (ZMod 2)).map
      (algebraMap (ZMod 2) GF16)).Splits := by
    let P : Polynomial GF16 := Polynomial.X ^ 16 - Polynomial.X
    have hP_deg : P.natDegree = 16 := Polynomial.natDegree_X_pow_sub_X (by omega)
    have hP_ne : P ≠ 0 := fun h0 ↦ by simp [h0] at hP_deg
    rw [show (Polynomial.X ^ 16 - Polynomial.X : Polynomial (ZMod 2)).map
        (algebraMap (ZMod 2) GF16) = P by simp [P], Polynomial.splits_iff_card_roots]
    have hsub : (Finset.univ : Finset GF16).val ≤ P.roots := by
      rw [Multiset.le_iff_subset Finset.univ.nodup]; intro x _
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      rw [← hcard16, FiniteField.pow_card, sub_self]
    exact le_antisymm (Polynomial.card_roots' P)
      (by simpa [hP_deg, hcard16] using Multiset.card_le_card hsub)
  have hp_deg4 : p.natDegree = 4 := by dsimp [p]; compute_degree!
  have hp_deg : (p.map (algebraMap (ZMod 2) GF16)).natDegree = 4 := by
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap (ZMod 2) GF16).injective]
  have hp_ne : p.map (algebraMap (ZMod 2) GF16) ≠ 0 := fun h ↦ by simp [h] at hp_deg
  have hp_splits := hbig_splits.of_dvd (Polynomial.map_ne_zero fun h0 ↦ by
    have hdeg := Polynomial.natDegree_X_pow_sub_X (R := ZMod 2) (n := 16) (by decide)
    rw [h0, Polynomial.natDegree_zero] at hdeg; omega) (Polynomial.map_dvd _ hp_dvd)
  obtain ⟨β, hβ_mem⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp
    (by rw [Polynomial.splits_iff_card_roots.mp hp_splits, hp_deg]; omega))
  have hβ_root : Polynomial.eval₂ (algebraMap (ZMod 2) GF16) β p = 0 := by
    simpa [Polynomial.IsRoot.def, Polynomial.eval_map] using (Polynomial.mem_roots hp_ne).mp hβ_mem
  have hβ4 : β ^ 4 + β + 1 = 0 := by
    simpa [p, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X] using hβ_root
  have hβ4_eq : β ^ 4 = β + 1 := CharTwo.add_eq_zero.mp (by rw [add_assoc] at hβ4; exact hβ4)
  have hβ41 : β ^ 4 + β = 1 := by
    rw [hβ4_eq, add_comm β 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hβ0 : β ≠ 0 := fun h0 ↦ one_ne_zero (α := GF16) (by simp [h0] at hβ4)
  have hβ15 : β ^ 15 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one β hβ0; rwa [hcard16] at this
  have hβ14 : β ^ 14 = 1 + β ^ 3 := mul_left_cancel₀ hβ0 <|
    calc β * β ^ 14 = β ^ 15 := by ring
      _ = 1 := hβ15
      _ = β ^ 4 + β := hβ41.symm
      _ = β * (1 + β ^ 3) := by ring
  have hβ10 : β ^ 10 = β ^ 2 + β ^ 4 := by
    calc β ^ 10 = β ^ 2 * (β ^ 4) ^ 2 := by ring
      _ = β ^ 2 * (β ^ 2 + 1) := by rw [hβ4_eq, add_pow_char, one_pow]
      _ = β ^ 2 + β ^ 4 := by ring
  have hβ8 : β ^ 8 = β ^ 4 + β ^ 5 := by
    calc β ^ 8 = (β ^ 4) ^ 2 := by ring
      _ = β ^ 2 + 1 := by rw [hβ4_eq, add_pow_char, one_pow]
      _ = β ^ 2 + (β ^ 4 + β) := by rw [hβ41]
      _ = β ^ 4 + β * (β + 1) := by ring
      _ = β ^ 4 + β ^ 5 := by rw [← hβ4_eq]; ring
  have hmin_eq : minpoly (ZMod 2) β = p :=
    (minpoly.eq_of_irreducible_of_monic irreducible_x4_add_x_add_one
      (by rw [Polynomial.aeval_def]; exact hβ_root)
      (by monicity! : (Polynomial.X ^ 4 + Polynomial.X + 1 : Polynomial (ZMod 2)).Monic)).symm
  have hli : LinearIndependent (ZMod 2) (fun i : Fin 4 ↦ β ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    let f : Polynomial (ZMod 2) := ∑ i : Fin 4, Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)
    have hf_deg : f.natDegree ≤ 3 := Polynomial.natDegree_sum_le_of_forall_le Finset.univ _
      fun i _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le i.1).trans (by omega))
    have hf0 : f = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd
        (minpoly.dvd (ZMod 2) β (by simpa [f, map_sum, Algebra.smul_def] using hg)) hne
      rw [hmin_eq, hp_deg4] at hle; omega
    intro i; have hcoeff := congrArg (fun q : Polynomial (ZMod 2) ↦ q.coeff i.1) hf0
    simp only [f, Polynomial.coeff_zero] at hcoeff; simpa [Fin.val_inj, eq_comm] using hcoeff
  let H : Submodule (ZMod 2) GF16 := Submodule.span (ZMod 2) ({1, β, β ^ 2} : Set GF16)
  have hH_eq : H = Submodule.span (ZMod 2) (Set.range fun j : Fin 3 ↦ β ^ (j : ℕ)) := by
    dsimp only [H]; congr 1; ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range]
    exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, pow_zero β⟩, ⟨1, pow_one _⟩, ⟨2, rfl⟩],
      by rintro ⟨j, rfl⟩; fin_cases j <;> simp⟩
  have hli3 : LinearIndependent (ZMod 2) (fun j : Fin 3 ↦ β ^ (j : ℕ)) :=
    hli.comp Fin.castSucc (Fin.castSucc_injective 3)
  have hH_dim : Module.finrank (ZMod 2) H = 3 := by
    rw [hH_eq, finrank_span_eq_card hli3, Fintype.card_fin]
  have hδ_notMem : β ^ 3 ∉ H := by
    rw [hH_eq, Finsupp.mem_span_range_iff_exists_finsupp]; rintro ⟨c, hc⟩
    let g : Fin 4 → ZMod 2 := Fin.snoc (fun j : Fin 3 ↦ c j) 1
    have hg0 : ∑ k : Fin 4, g k • β ^ (k : ℕ) = 0 := by
      rw [Fin.sum_univ_castSucc]; simp only [g, Fin.snoc_castSucc, Fin.snoc_last,
        Fin.val_castSucc, Fin.val_last, one_smul]
      rw [show (∑ i : Fin 3, c i • β ^ (i : ℕ)) = β ^ 3 by simpa [Finsupp.sum_fintype] using hc,
        CharTwo.add_self_eq_zero]
    have hg3 := Fintype.linearIndependent_iff.mp hli g hg0 (Fin.last 3)
    change (1 : ZMod 2) = 0 at hg3; exact one_ne_zero hg3
  let G := twoFoldExGenMat β
  let bH0 : Module.Basis (Fin 3) (ZMod 2) H :=
    (Module.Basis.span hli3).map (LinearEquiv.ofEq _ _ hH_eq.symm)
  let eX : H ≃ₗ[ZMod 2] twoFoldLRSSystem H (β ^ 3) 0 := Submodule.equivMapOfInjective
    (twoFoldMapX GF16) (fun x y h ↦ by simpa [twoFoldMapX] using congrFun h 0) H
  let eY : H ≃ₗ[ZMod 2] twoFoldLRSSystem H (β ^ 3) 1 := Submodule.equivMapOfInjective
    (twoFoldMapY (β ^ 3)) (fun x y h ↦ by simpa [twoFoldMapY] using congrFun h 0) H
  have hliZ := linearIndependent_one_zero_zero_mul (pow_ne_zero 3 hβ0)
  have hspanZ : twoFoldLRSSystem H (β ^ 3) 2 =
      Submodule.span (ZMod 2) (Set.range ![![(1 : GF16), 0], ![0, β ^ 3]]) := by
    change twoFoldSubspaceZ (β ^ 3) = _; rw [twoFoldSubspaceZ_def]; congr 1; ext v; simp [or_comm]
  let bZ : Module.Basis (Fin 2) (ZMod 2) (twoFoldLRSSystem H (β ^ 3) 2) :=
    (Module.Basis.span hliZ).map (LinearEquiv.ofEq _ _ hspanZ.symm)
  let b : (i : Fin 3) → Module.Basis (Fin ((![3, 3, 2] : Fin 3 → ℕ) i)) (ZMod 2)
      (twoFoldLRSSystem H (β ^ 3) i)
    | 0 => bH0.map eX | 1 => bH0.map eY | 2 => bZ
  have hbG : genMatOfSystemBasis (twoFoldLRSSystem H (β ^ 3)) b = G := by
    have hj (j' : Fin 3) : (bH0 j').1 = β ^ (j' : ℕ) :=
      congrArg Subtype.val (Module.Basis.span_apply hli3 j')
    have hzj (j' : Fin 2) : (bZ j').1 = ![![(1 : GF16), 0], ![0, β ^ 3]] j' :=
      congrArg Subtype.val (Module.Basis.span_apply hliZ j')
    have h0' (r : Fin 2) (j' : Fin 3) : (twoFoldMapX GF16 (bH0 j').1) r = G 0 r j' := by
      rw [hj]; fin_cases r <;> fin_cases j' <;>
        first | exact pow_zero β | exact pow_one β | rfl |
          (change (β ^ 0) ^ 2 = 1; rw [pow_zero, one_pow]) |
          (change (β ^ 1) ^ 2 = β ^ 2; rw [pow_one]) |
          (change (β ^ 2) ^ 2 = β ^ 4; ring)
    have h1' (r : Fin 2) (j' : Fin 3) :
        (twoFoldMapY (β ^ 3) (bH0 j').1) r = G 1 r j' := by
      rw [hj]; fin_cases r <;> fin_cases j' <;>
        first | exact pow_zero β | exact pow_one β | rfl |
          (change (β ^ 0) ^ 2 + β ^ 3 * β ^ 0 = β ^ 14; rw [pow_zero, one_pow, mul_one, hβ14]) |
          (change (β ^ 1) ^ 2 + β ^ 3 * β ^ 1 = β ^ 10; rw [pow_one, hβ10]; ring) |
          (change (β ^ 2) ^ 2 + β ^ 3 * β ^ 2 = β ^ 8; rw [hβ8]; ring)
    have h2' (r : Fin 2) (j' : Fin 2) : (bZ j').1 r = G 2 r j' := by
      rw [hzj]; fin_cases r <;> fin_cases j' <;> rfl
    funext i; fin_cases i <;> ext r j <;> [exact h0' r j; exact h1' r j; exact h2' r j]
  let C : Submodule GF16 (VecSumRank GF16 ![3, 3, 2]) :=
    codeOfSystemBasis (twoFoldLRSSystem H (β ^ 3)) b
  obtain ⟨_, _, hsys⟩ :=
    isSumRankSystem_twoFoldLRSSystem (by decide : 3 ≤ 4) hfinE hH_dim hδ_notMem
  obtain ⟨hG, _, _, _, hsys_eq⟩ := codeOfSystemBasis_spec hsys b
  rw [hbG] at hG hsys_eq
  obtain ⟨hnd, hdimC, hminC, h1w, hmsrd⟩ :=
    twoFoldLRSSystem_code_isOneWeight_and_isMSRD (by decide : 3 ≤ 4) hfinE hH_dim hδ_notMem b
      (AreSumRankEquivalent.refl C)
  exact ⟨β, C, hβ4, hδ_notMem, hH_dim, hG, hsys_eq, hnd, hdimC, hminC, h1w, hmsrd⟩

end Papers.arxiv_2112_04989
