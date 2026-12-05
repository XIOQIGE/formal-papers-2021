module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "A Schwartz-Zippel
   Type Estimate for Homogenous Finite Field Polynomials", arXiv:2112.05618v1,
   https://arxiv.org/abs/2112.05618. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2112_05618.ZeroBounds

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common Zeros of Multilinear Homogeneous Finite-Field Polynomials

Sufficient conditions on the family size `N` ensuring that at least two polynomials among `N`
nonzero multilinear homogeneous degree-`k` polynomials over a finite field share a common zero,
formalized from `arXiv:2112.05618v1` under standard Lean axioms, together with concrete
intended-domain witnesses over `GaloisField 3 2` and `ZMod 3`.

## Main declarations

* `Papers.arxiv_2112_05618.pow_lt_mul_lower_bound_of_threshold`: strict cardinality inequality
  `q ^ m < N * (q ^ (m - k) * (q - 1) ^ (k - 1))` deduced from the threshold
  `1 + q * (q / (q - 1)) ^ (k - 1) ≤ N`.
* `Papers.arxiv_2112_05618.exists_nonempty_inter_of_ncard_ge`: disjoint-union pigeonhole lemma
  guaranteeing a nonempty pairwise intersection in a family of subsets of a finite space of size
  `q ^ m`.
* `Papers.arxiv_2112_05618.exists_common_zeroSet`,
  `Papers.arxiv_2112_05618.exists_common_zero`,
  `Papers.arxiv_2112_05618.exists_common_zero_fin`: common-zero existence theorems for families
  of multilinear homogeneous finite-field polynomials exceeding the threshold
  `1 + q * (q / (q - 1)) ^ (k - 1)`.
* `Papers.arxiv_2112_05618.elementarySym2Fin3`,
  `Papers.arxiv_2112_05618.zeroSet_ncard_bounds_galoisField_three_two`: explicit non-monomial
  degree-`2` witness over the non-prime finite field `GaloisField 3 2` of order `9`.
* `Papers.arxiv_2112_05618.pairMonomialFamily`,
  `Papers.arxiv_2112_05618.exists_common_zero_pairMonomialFamily_zmod3`: explicit family of `6`
  pairwise distinct degree-`2` polynomials in `4` variables over `ZMod 3` satisfying all
  hypotheses of `exists_common_zero`.

## Source correspondence

* `ICMC_134_AAM_template.tex`, `\label{prop1}`: `pow_lt_mul_lower_bound_of_threshold`,
  `exists_nonempty_inter_of_ncard_ge`, `exists_common_zeroSet`, `exists_common_zero`,
  `exists_common_zero_fin`, `exists_common_zero_pairMonomialFamily_zmod3`.
* `ICMC_134_AAM_template.tex`, `\label{thm1}`, `\label{z_est}`:
  `zeroSet_ncard_bounds_galoisField_three_two`.
-/

public section

namespace Papers.arxiv_2112_05618

/-! ### Pairwise-disjoint set union cardinality and threshold arithmetic -/

private lemma ncard_biUnion_pairwiseDisjoint {ι α : Type*} [Finite α] {s : Finset ι}
    {Z : ι → Set α} (hd : (s : Set ι).PairwiseDisjoint Z) :
    (⋃ i ∈ s, Z i).ncard = ∑ i ∈ s, (Z i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hd_sub : (s : Set ι).PairwiseDisjoint Z := hd.subset (Finset.subset_insert a s)
    have hdisj : Disjoint (Z a) (⋃ i ∈ s, Z i) := by
      rw [Set.disjoint_iUnion₂_right]
      intro i hi
      exact hd (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
        (fun hEq ↦ ha (hEq ▸ hi))
    rw [Finset.set_biUnion_insert, Set.ncard_union_eq hdisj, Finset.sum_insert ha, ih hd_sub]

private lemma ncard_iUnion_of_pairwiseDisjoint {ι α : Type*} [Fintype ι] [Finite α]
    {Z : ι → Set α} (hd : ∀ i j : ι, i ≠ j → Disjoint (Z i) (Z j)) :
    (⋃ i : ι, Z i).ncard = ∑ i : ι, (Z i).ncard := by
  have hd' : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint Z :=
    fun i _ j _ hij ↦ hd i j hij
  have hEq : (⋃ i : ι, Z i) = ⋃ i ∈ (Finset.univ : Finset ι), Z i := by simp
  rw [hEq, ncard_biUnion_pairwiseDisjoint hd']

/-- Strict cardinality lower bound `q ^ m < N * (q ^ (m - k) * (q - 1) ^ (k - 1))`
implied by the threshold `1 + q * (q / (q - 1)) ^ (k - 1) ≤ N` for `2 ≤ q` and `1 ≤ k ≤ m`. -/
theorem pow_lt_mul_lower_bound_of_threshold {q m k N : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hkm : k ≤ m)
    (hN : 1 + (q : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) ^ (k - 1) ≤ (N : ℝ)) :
    q ^ m < N * (q ^ (m - k) * (q - 1) ^ (k - 1)) := by
  have hL_pos : (0 : ℝ) < ((q ^ (m - k) * (q - 1) ^ (k - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  have hsub_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := hsub_cast ▸ Nat.cast_pos.mpr (by omega)
  have hq1_pow_ne : ((q : ℝ) - 1) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hq1_pos.ne'
  have hmul := mul_le_mul_of_nonneg_right hN hL_pos.le
  have hpow_m : (q : ℝ) * (q : ℝ) ^ (k - 1) * (q : ℝ) ^ (m - k) = ((q ^ m : ℕ) : ℝ) := by
    have hm_eq : 1 + (k - 1) + (m - k) = m := by omega
    calc (q : ℝ) * (q : ℝ) ^ (k - 1) * (q : ℝ) ^ (m - k)
        = (q : ℝ) ^ (1 + (k - 1) + (m - k)) := by rw [pow_add, pow_add, pow_one]
      _ = ((q ^ m : ℕ) : ℝ) := by rw [hm_eq, Nat.cast_pow]
  have hlhs :
      (1 + (q : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) ^ (k - 1)) *
          ((q ^ (m - k) * (q - 1) ^ (k - 1) : ℕ) : ℝ) =
        ((q ^ (m - k) * (q - 1) ^ (k - 1) : ℕ) : ℝ) + ((q ^ m : ℕ) : ℝ) := by
    rw [add_mul, one_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hsub_cast, div_pow]
    have hterm :
        (q : ℝ) * ((q : ℝ) ^ (k - 1) / ((q : ℝ) - 1) ^ (k - 1)) *
            ((q : ℝ) ^ (m - k) * ((q : ℝ) - 1) ^ (k - 1)) =
          (q : ℝ) * (q : ℝ) ^ (k - 1) * (q : ℝ) ^ (m - k) := by
      calc (q : ℝ) * ((q : ℝ) ^ (k - 1) / ((q : ℝ) - 1) ^ (k - 1)) *
              ((q : ℝ) ^ (m - k) * ((q : ℝ) - 1) ^ (k - 1))
          = (q : ℝ) * (q : ℝ) ^ (m - k) *
              (((q : ℝ) ^ (k - 1) / ((q : ℝ) - 1) ^ (k - 1)) * ((q : ℝ) - 1) ^ (k - 1)) := by
            ring
        _ = (q : ℝ) * (q : ℝ) ^ (k - 1) * (q : ℝ) ^ (m - k) := by
            rw [div_mul_cancel₀ _ hq1_pow_ne]; ring
    rw [hterm, hpow_m]
  have hlt_real : ((q ^ m : ℕ) : ℝ) < ((N * (q ^ (m - k) * (q - 1) ^ (k - 1)) : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; linarith
  exact Nat.cast_lt.mp hlt_real

/-- Pigeonhole intersection lemma for families of subsets of a finite space of size `q ^ m`:
if every set `Z i` has cardinality at least `q ^ (m - k) * (q - 1) ^ (k - 1)` and the index
set has cardinality at least `1 + q * (q / (q - 1)) ^ (k - 1)`, then two distinct sets in the
family have nonempty intersection. -/
theorem exists_nonempty_inter_of_ncard_ge {ι α : Type*} [Fintype ι] [Fintype α]
    {q m k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) (hkm : k ≤ m) (hcard : Fintype.card α = q ^ m)
    {Z : ι → Set α} (hZ : ∀ i : ι, q ^ (m - k) * (q - 1) ^ (k - 1) ≤ (Z i).ncard)
    (hN : 1 + (q : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) ^ (k - 1) ≤ (Fintype.card ι : ℝ)) :
    ∃ i j : ι, i ≠ j ∧ (Z i ∩ Z j).Nonempty := by
  by_contra hcontra
  push Not at hcontra
  have hdisj : ∀ i j : ι, i ≠ j → Disjoint (Z i) (Z j) :=
    fun i j hij ↦ Set.disjoint_iff_inter_eq_empty.mpr (hcontra i j hij)
  have hunion_eq : (⋃ i : ι, Z i).ncard = ∑ i : ι, (Z i).ncard :=
    ncard_iUnion_of_pairwiseDisjoint hdisj
  have hsum_ge :
      Fintype.card ι * (q ^ (m - k) * (q - 1) ^ (k - 1)) ≤ ∑ i : ι, (Z i).ncard := by
    calc Fintype.card ι * (q ^ (m - k) * (q - 1) ^ (k - 1))
        = ∑ _i : ι, (q ^ (m - k) * (q - 1) ^ (k - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ ∑ i : ι, (Z i).ncard := Finset.sum_le_sum fun i _ ↦ hZ i
  have hunion_le : (⋃ i : ι, Z i).ncard ≤ q ^ m := by
    calc (⋃ i : ι, Z i).ncard
        ≤ Nat.card α := Set.ncard_le_card (⋃ i : ι, Z i)
      _ = q ^ m := Nat.card_eq_fintype_card.trans hcard
  have hlt : q ^ m < Fintype.card ι * (q ^ (m - k) * (q - 1) ^ (k - 1)) :=
    pow_lt_mul_lower_bound_of_threshold hq hk hkm hN
  omega

/-! ### Common zeros of multilinear homogeneous finite-field polynomials -/

private lemma nonempty_of_common_zero_threshold {ι : Type*} [Fintype ι] {q k : ℕ} (hq : 2 ≤ q)
    (hN : 1 + (q : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) ^ (k - 1) ≤ (Fintype.card ι : ℝ)) :
    Nonempty ι := by
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have hsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    exact hsub ▸ Nat.cast_pos.mpr (by omega)
  have hterm_nonneg : 0 ≤ (q : ℝ) * ((q : ℝ) / ((q : ℝ) - 1)) ^ (k - 1) := by positivity
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by linarith
  exact Fintype.card_pos_iff.mp (Nat.cast_pos.mp hcard_pos)

/-- Zero-set intersection form of the common-zero theorem: if a finite family `Q` of nonzero
multilinear homogeneous degree-`k` polynomials (`1 ≤ k`) over a finite field `F` of size `q` has
at least `1 + q * (q / (q - 1)) ^ (k - 1)` members, then two distinct members have intersecting
affine zero sets. -/
theorem exists_common_zeroSet {ι σ F : Type*} [Fintype ι] [Finite σ] [Field F] [Fintype F]
    {k : ℕ} (hk : 1 ≤ k) {Q : ι → MvPolynomial σ F}
    (hQ : ∀ i : ι, IsMultilinearHomogeneous k (Q i))
    (hN : 1 + (Fintype.card F : ℝ) *
        ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) ^ (k - 1) ≤
      (Fintype.card ι : ℝ)) :
    ∃ i j : ι, i ≠ j ∧ (zeroSet (Q i) ∩ zeroSet (Q j)).Nonempty := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨i₀⟩ := nonempty_of_common_zero_threshold hq hN
  have hkm : k ≤ Fintype.card σ := (hQ i₀).le_card
  exact exists_nonempty_inter_of_ncard_ge hq hk hkm Fintype.card_fun
    (fun i ↦ zeroSet_ncard_ge hk (hQ i)) hN

/-- Common-zero existence for families of nonzero multilinear homogeneous polynomials of degree
`k ≥ 1` over a finite field `F`: whenever `#ι ≥ 1 + q * (q / (q - 1)) ^ (k - 1)` for
`q = Fintype.card F`, there exist distinct indices `i ≠ j` and a point `y : σ → F` at which both
`Q i` and `Q j` vanish. -/
theorem exists_common_zero {ι σ F : Type*} [Fintype ι] [Finite σ] [Field F] [Fintype F]
    {k : ℕ} (hk : 1 ≤ k) {Q : ι → MvPolynomial σ F}
    (hQ : ∀ i : ι, IsMultilinearHomogeneous k (Q i))
    (hN : 1 + (Fintype.card F : ℝ) *
        ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) ^ (k - 1) ≤
      (Fintype.card ι : ℝ)) :
    ∃ i j : ι, i ≠ j ∧
      ∃ y : σ → F, MvPolynomial.eval y (Q i) = 0 ∧ MvPolynomial.eval y (Q j) = 0 := by
  obtain ⟨i, j, hij, y, hyi, hyj⟩ := exists_common_zeroSet hk hQ hN
  rw [mem_zeroSet_iff] at hyi hyj
  exact ⟨i, j, hij, y, hyi, hyj⟩

/-- Specialization of `exists_common_zero` to `N` polynomials in `m` variables indexed by
`Fin N` and `Fin m`. -/
theorem exists_common_zero_fin {F : Type*} [Field F] [Fintype F] {N m k : ℕ}
    (hk : 1 ≤ k) {Q : Fin N → MvPolynomial (Fin m) F}
    (hQ : ∀ i : Fin N, IsMultilinearHomogeneous k (Q i))
    (hN : 1 + (Fintype.card F : ℝ) *
        ((Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1)) ^ (k - 1) ≤ (N : ℝ)) :
    ∃ i j : Fin N, i ≠ j ∧
      ∃ y : Fin m → F, MvPolynomial.eval y (Q i) = 0 ∧ MvPolynomial.eval y (Q j) = 0 := by
  refine exists_common_zero hk hQ ?_
  simpa [Fintype.card_fin] using hN

/-! ### Intended-domain witnesses over `GaloisField 3 2` and `ZMod 3` -/

/-- Over any nontrivial commutative semiring, distinct variable subsets yield distinct squarefree
monomials `subsetMonomial R I`. -/
theorem subsetMonomial_injective {σ : Type*} (R : Type*) [CommSemiring R] [Nontrivial R] :
    Function.Injective (subsetMonomial (σ := σ) R) := by
  classical
  intro I J hIJ
  have hmem : ∀ (S : Finset σ) (x : σ),
      x ∈ S ↔
        MvPolynomial.eval (fun z ↦ if z = x then (0 : R) else 1) (subsetMonomial R S) = 0 := by
    intro S x
    rw [eval_subsetMonomial]
    constructor
    · intro hx
      exact Finset.prod_eq_zero hx (by simp)
    · intro hprod
      by_contra hx
      have hone : (∏ z ∈ S, if z = x then (0 : R) else 1) = 1 :=
        Finset.prod_eq_one fun z hz ↦ ite_eq_right_iff.mpr fun hzx ↦ (hx (hzx ▸ hz)).elim
      rw [hone] at hprod
      exact one_ne_zero hprod
  ext x
  rw [hmem I x, hmem J x, hIJ]

/-- Degree-`2` elementary symmetric polynomial `X 0 * X 1 + X 1 * X 2 + X 0 * X 2` in three
variables over `R`. -/
noncomputable def elementarySym2Fin3 (R : Type*) [CommSemiring R] : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.X 1 * MvPolynomial.X 2 +
    MvPolynomial.X 0 * MvPolynomial.X 2

lemma elementarySym2Fin3_def (R : Type*) [CommSemiring R] :
    elementarySym2Fin3 R =
      MvPolynomial.X 0 * MvPolynomial.X 1 +
        MvPolynomial.X 1 * MvPolynomial.X 2 +
        MvPolynomial.X 0 * MvPolynomial.X 2 := by rfl

@[simp]
lemma eval_elementarySym2Fin3 {R : Type*} [CommSemiring R] (y : Fin 3 → R) :
    MvPolynomial.eval y (elementarySym2Fin3 R) =
      y 0 * y 1 + y 1 * y 2 + y 0 * y 2 := by
  simp [elementarySym2Fin3_def]

private lemma subsetMonomial_pair_eq {R : Type*} [CommSemiring R] {a b : Fin 3} (hab : a ≠ b) :
    subsetMonomial R ({a, b} : Finset (Fin 3)) = MvPolynomial.X a * MvPolynomial.X b := by
  rw [subsetMonomial_def, Finset.prod_pair hab]

/-- Over any nontrivial commutative semiring, `elementarySym2Fin3 R` is a nonzero multilinear
homogeneous polynomial of degree `2`. -/
theorem isMultilinearHomogeneous_elementarySym2Fin3 (R : Type*) [CommSemiring R] [Nontrivial R] :
    IsMultilinearHomogeneous 2 (elementarySym2Fin3 R) := by
  have hpair : ∀ {a b : Fin 3}, a ≠ b →
      IsMultilinearHomogeneous 2 (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin 3) R) :=
    fun {a b} hab ↦ by
      rw [← subsetMonomial_pair_eq hab, ← Finset.card_pair hab]
      exact isMultilinearHomogeneous_subsetMonomial (R := R) ({a, b} : Finset (Fin 3))
  have h01 := hpair (by decide : (0 : Fin 3) ≠ 1)
  have h12 := hpair (by decide : (1 : Fin 3) ≠ 2)
  have h02 := hpair (by decide : (0 : Fin 3) ≠ 2)
  rw [isMultilinearHomogeneous_iff, elementarySym2Fin3_def]
  refine ⟨?_, (h01.isHomogeneous.add h12.isHomogeneous).add h02.isHomogeneous, fun i ↦ ?_⟩
  · intro h0
    have heval := congrArg (MvPolynomial.eval (fun j : Fin 3 ↦ if j = 2 then (0 : R) else 1)) h0
    simp at heval
  · refine (MvPolynomial.degreeOf_add_le i _ _).trans (max_le ?_ (h02.degreeOf_le_one i))
    exact (MvPolynomial.degreeOf_add_le i _ _).trans
      (max_le (h01.degreeOf_le_one i) (h12.degreeOf_le_one i))

/-- `elementarySym2Fin3 R` is genuinely non-monomial: it never equals `C c * subsetMonomial R I`
for any scalar `c : R` and subset `I : Finset (Fin 3)`. -/
theorem elementarySym2Fin3_ne_C_mul_subsetMonomial (R : Type*) [CommSemiring R] [Nontrivial R]
    (c : R) (I : Finset (Fin 3)) :
    elementarySym2Fin3 R ≠ MvPolynomial.C c * subsetMonomial R I := by
  intro hEq
  have hnot_mem : ∀ i : Fin 3, i ∉ I := by
    intro i hi
    let y : Fin 3 → R := fun j ↦ if j = i then 0 else 1
    have heval := congrArg (MvPolynomial.eval y) hEq
    have hlhs : MvPolynomial.eval y (elementarySym2Fin3 R) = 1 := by fin_cases i <;> simp [y]
    have hrhs : MvPolynomial.eval y (MvPolynomial.C c * subsetMonomial R I) = 0 := by
      rw [map_mul, MvPolynomial.eval_C, eval_subsetMonomial,
        Finset.prod_eq_zero hi (by simp [y]), mul_zero]
    rw [hlhs, hrhs] at heval
    exact one_ne_zero heval
  have hIempty : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr hnot_mem
  subst hIempty
  have hc0 : c = 0 := by
    have heval0 := congrArg (MvPolynomial.eval (0 : Fin 3 → R)) hEq
    rw [eval_elementarySym2Fin3] at heval0
    simpa [subsetMonomial_empty] using heval0.symm
  subst hc0
  have heval1 := congrArg (MvPolynomial.eval (fun j : Fin 3 ↦ if j = 2 then (0 : R) else 1)) hEq
  simp at heval1

/-- Non-prime finite-field witness over `GaloisField 3 2` (`q = 3 ^ 2 = 9`), `m = 3`, `k = 2`:
`elementarySym2Fin3 (GaloisField 3 2)` is a non-monomial multilinear homogeneous degree-`2`
polynomial whose affine zero set satisfies the two-sided cardinality bounds
`9 * 8 ≤ #Z(Q) ≤ 9 * (81 - 64)`. -/
theorem zeroSet_ncard_bounds_galoisField_three_two :
    Nat.card (GaloisField 3 2) = 9 ∧
      IsMultilinearHomogeneous 2 (elementarySym2Fin3 (GaloisField 3 2)) ∧
      (∀ (c : GaloisField 3 2) (I : Finset (Fin 3)),
        elementarySym2Fin3 (GaloisField 3 2) ≠
          MvPolynomial.C c * subsetMonomial (GaloisField 3 2) I) ∧
      9 * 8 ≤ (zeroSet (elementarySym2Fin3 (GaloisField 3 2))).ncard ∧
      (zeroSet (elementarySym2Fin3 (GaloisField 3 2))).ncard ≤ 9 * (81 - 64) := by
  have hcard_nat : Nat.card (GaloisField 3 2) = 9 := by
    simpa using GaloisField.card 3 2 (by decide)
  have hQ : IsMultilinearHomogeneous 2 (elementarySym2Fin3 (GaloisField 3 2)) :=
    isMultilinearHomogeneous_elementarySym2Fin3 (GaloisField 3 2)
  have : Fintype (GaloisField 3 2) := Fintype.ofFinite (GaloisField 3 2)
  have hcard_fin : Fintype.card (GaloisField 3 2) = 9 := by rwa [← Nat.card_eq_fintype_card]
  have hbounds := zeroSet_ncard_bounds (by decide : 1 ≤ 2) hQ
  rw [hcard_fin, Fintype.card_fin] at hbounds
  exact ⟨hcard_nat, hQ, elementarySym2Fin3_ne_C_mul_subsetMonomial (GaloisField 3 2),
    by simpa using hbounds.1, by simpa using hbounds.2⟩

/-- Explicit enumeration of the `6` two-element subsets of `Fin 4`. -/
def pairSubsetFin4 : Fin 6 → Finset (Fin 4)
  | ⟨0, _⟩ => {0, 1}
  | ⟨1, _⟩ => {0, 2}
  | ⟨2, _⟩ => {0, 3}
  | ⟨3, _⟩ => {1, 2}
  | ⟨4, _⟩ => {1, 3}
  | ⟨5, _⟩ => {2, 3}

lemma pairSubsetFin4_card (i : Fin 6) : (pairSubsetFin4 i).card = 2 := by
  fin_cases i <;> decide

lemma pairSubsetFin4_injective : Function.Injective pairSubsetFin4 := by decide

/-- Family of `6` distinct degree-`2` squarefree monomials in `4` variables over `R`. -/
noncomputable def pairMonomialFamily (R : Type*) [CommSemiring R] (i : Fin 6) :
    MvPolynomial (Fin 4) R :=
  subsetMonomial R (pairSubsetFin4 i)

lemma pairMonomialFamily_def (R : Type*) [CommSemiring R] :
    pairMonomialFamily R = fun i ↦ subsetMonomial R (pairSubsetFin4 i) := by rfl

@[simp]
lemma pairMonomialFamily_apply (R : Type*) [CommSemiring R] (i : Fin 6) :
    pairMonomialFamily R i = subsetMonomial R (pairSubsetFin4 i) := by rfl

lemma eval_pairMonomialFamily {R : Type*} [CommSemiring R] (i : Fin 6) (y : Fin 4 → R) :
    MvPolynomial.eval y (pairMonomialFamily R i) = ∏ x ∈ pairSubsetFin4 i, y x := by
  simp

/-- Over any nontrivial commutative semiring, the `6` polynomials `pairMonomialFamily R i` are
pairwise distinct. -/
theorem pairMonomialFamily_injective (R : Type*) [CommSemiring R] [Nontrivial R] :
    Function.Injective (pairMonomialFamily R) :=
  (subsetMonomial_injective R).comp pairSubsetFin4_injective

/-- Every member of `pairMonomialFamily R` over a nontrivial commutative semiring is a nonzero
multilinear homogeneous polynomial of degree `2`. -/
theorem isMultilinearHomogeneous_pairMonomialFamily (R : Type*) [CommSemiring R] [Nontrivial R]
    (i : Fin 6) :
    IsMultilinearHomogeneous 2 (pairMonomialFamily R i) := by
  rw [pairMonomialFamily_apply, ← pairSubsetFin4_card i]
  exact isMultilinearHomogeneous_subsetMonomial (pairSubsetFin4 i)

/-- Intended-domain witness for `exists_common_zero` over `ZMod 3` (`q = 3`), `m = 4` variables,
degree `k = 2`, and `N = 6` pairwise distinct polynomials (`1 + 3 * (3 / 2) ^ 1 = 11 / 2 ≤ 6`). -/
theorem exists_common_zero_pairMonomialFamily_zmod3 :
    Function.Injective (pairMonomialFamily (ZMod 3)) ∧
      (∀ i : Fin 6, IsMultilinearHomogeneous 2 (pairMonomialFamily (ZMod 3) i)) ∧
      1 + (Fintype.card (ZMod 3) : ℝ) *
          ((Fintype.card (ZMod 3) : ℝ) / ((Fintype.card (ZMod 3) : ℝ) - 1)) ^ (2 - 1) ≤
        (Fintype.card (Fin 6) : ℝ) ∧
      ∃ i j : Fin 6, i ≠ j ∧
        ∃ y : Fin 4 → ZMod 3,
          MvPolynomial.eval y (pairMonomialFamily (ZMod 3) i) = 0 ∧
            MvPolynomial.eval y (pairMonomialFamily (ZMod 3) j) = 0 := by
  have hQ : ∀ i : Fin 6, IsMultilinearHomogeneous 2 (pairMonomialFamily (ZMod 3) i) :=
    isMultilinearHomogeneous_pairMonomialFamily (ZMod 3)
  have hN :
      1 + (Fintype.card (ZMod 3) : ℝ) *
          ((Fintype.card (ZMod 3) : ℝ) / ((Fintype.card (ZMod 3) : ℝ) - 1)) ^ (2 - 1) ≤
        (Fintype.card (Fin 6) : ℝ) := by
    rw [ZMod.card 3, Fintype.card_fin]
    norm_num
  exact ⟨pairMonomialFamily_injective (ZMod 3), hQ, hN,
    exists_common_zero (by decide : 1 ≤ 2) hQ hN⟩

end Papers.arxiv_2112_05618
