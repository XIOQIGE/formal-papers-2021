module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa, Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", arXiv:2107.00223,
   https://arxiv.org/abs/2107.00223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00223.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Rank

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-!
# Communication Matrix Rank Facts and Disjointness / Equality Ranks

This module formalizes Section 2.2 of `arXiv:2107.00223` (`disj.tex:361-390`) and the equality rank
observation at `disj.tex:554`:

* Fact 1(i) (`disj.tex:386`): rank subadditivity under matrix addition (`rank_add_le`,
  `rank_sum_le`).
* Fact 1(ii) (`disj.tex:387`): rank submultiplicativity under the Hadamard product
  (`rank_hadamard_le`, `rank_hadamardProd_le`).
* Theorem (`thm:rank_of_disj`, `disj.tex:373-376`, Jukna Theorem 13.10): exact rank of `DISJ_{n,k}`
  over any field (in particular `ZMod 2`), proved via Möbius factorization `L * D * Lᵀ`.
* Corollary (`thm:rank_of_conj`, `disj.tex:378-380`): exact rank `2 ^ n` of `CD_n` (`disj.tex:126`),
  together with the exact rank `2 ^ n - 1` of the Boolean complement `¬DISJ_n` (`disj.tex:128,820`)
  and a disproof witness showing `rk(M_{¬DISJ_n}) ≠ 2 ^ n`.
* Exact rank `2 ^ n` of `EQ_n` (`disj.tex:554`).

## Main results

* `Papers.arxiv_2107_00223.rank_add_le`: Fact 1(i).
* `Papers.arxiv_2107_00223.rank_hadamard_le`: Fact 1(ii).
* `Papers.arxiv_2107_00223.rank_disjK_field`, `rank_disjK`, `rank_disj`:
  `thm:rank_of_disj` (`disj.tex:373-376`).
* `Papers.arxiv_2107_00223.rank_cd`: `thm:rank_of_conj` (`disj.tex:378-380`).
* `Papers.arxiv_2107_00223.rank_coincidence`, `rank_coincidence_ne_two_pow`: exact rank of
  `¬DISJ_n` (`2 ^ n - 1`).
* `Papers.arxiv_2107_00223.rank_eqFun`: exact rank `2 ^ n` of `EQ_n`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2107_00223

open Cslib Cslib.Communication Finset

/-! ### Fact 1: Subadditivity and Hadamard Submultiplicativity of Matrix Rank -/

/-- **Fact 1(i)** (`disj.tex:386`): over any field, the rank of a sum of two matrices is at most
the sum of their ranks. -/
theorem rank_add_le {m n K : Type*} [Fintype n] [Field K]
    (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank :=
  Matrix.rank_add_le A B

/-- Iterated subadditivity of matrix rank over a finite sum. -/
theorem rank_sum_le {ι m n K : Type*} [Fintype n] [Field K]
    (s : Finset ι) (A : ι → Matrix m n K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Matrix.rank_add_le (A i) (∑ j ∈ s, A j)).trans (Nat.add_le_add_left ih _)

/-- **Fact 1(ii)** (`disj.tex:387`): over any field, the rank of the Hadamard product `A ⊙ B` is at
most `A.rank * B.rank`. -/
theorem rank_hadamard_le {m n K : Type*} [Fintype n] [Field K]
    (A B : Matrix m n K) : (A ⊙ B).rank ≤ A.rank * B.rank := by
  obtain ⟨LA, RA, hA⟩ := Matrix.exists_eq_mul_rank A
  obtain ⟨LB, RB, hB⟩ := Matrix.exists_eq_mul_rank B
  let L : Matrix m (Fin A.rank × Fin B.rank) K :=
    Matrix.of fun i pq => LA i pq.1 * LB i pq.2
  let R : Matrix (Fin A.rank × Fin B.rank) n K :=
    Matrix.of fun pq j => RA pq.1 j * RB pq.2 j
  have hAB : A ⊙ B = L * R := by
    ext i j
    have hAij : A i j = (LA * RA) i j := congrFun (congrFun hA i) j
    have hBij : B i j = (LB * RB) i j := congrFun (congrFun hB i) j
    rw [Matrix.hadamard_apply, hAij, hBij, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [L, R, Matrix.of_apply, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      mul_mul_mul_comm (LA i p) (RA p j) (LB i q) (RB q j)
  calc
    (A ⊙ B).rank = (L * R).rank := congrArg Matrix.rank hAB
    _ ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card (Fin A.rank × Fin B.rank) := Matrix.rank_le_card_width L
    _ = A.rank * B.rank := by simp

/-- Entrywise (iterated Hadamard) product of a finite family of matrices. -/
def hadamardProd {ι m n R : Type*} [CommMonoid R]
    (s : Finset ι) (M : ι → Matrix m n R) : Matrix m n R :=
  Matrix.of fun i j => ∏ k ∈ s, M k i j

/-- Entry formula for an iterated Hadamard product. -/
theorem hadamardProd_apply {ι m n R : Type*} [CommMonoid R]
    (s : Finset ι) (M : ι → Matrix m n R) (i : m) (j : n) :
    hadamardProd s M i j = ∏ k ∈ s, M k i j := by
  simp only [hadamardProd, Matrix.of_apply]

/-- Iterated Hadamard rank bound: the rank of `hadamardProd s M` is at most `∏ k ∈ s, (M k).rank`.
-/
theorem rank_hadamardProd_le {ι m n K : Type*} [Fintype n] [Field K]
    (s : Finset ι) (M : ι → Matrix m n K) :
    (hadamardProd s M).rank ≤ ∏ k ∈ s, (M k).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : hadamardProd (∅ : Finset ι) M =
        Matrix.vecMulVec (fun _ : m => (1 : K)) (fun _ : n => (1 : K)) := by
      ext i j
      simp [hadamardProd_apply, Matrix.vecMulVec_apply]
    rw [h1, Finset.prod_empty]
    exact Matrix.rank_vecMulVec_le _ _
  | @insert k s hk ih =>
    have hins : hadamardProd (insert k s) M = M k ⊙ hadamardProd s M := by
      ext i j
      simp [hadamardProd_apply, Finset.prod_insert hk]
    rw [hins, Finset.prod_insert hk]
    exact (rank_hadamard_le (M k) (hadamardProd s M)).trans (Nat.mul_le_mul_left _ ih)

/-! ### Theorem (`thm:rank_of_disj`): Exact Rank of `k`-Disjointness -/

/-- Support subset of an `n`-bit string. -/
private def supportFinset {n : ℕ} (a : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => a i = true

private theorem card_supportFinset {n : ℕ} (a : Fin n → Bool) :
    (supportFinset a).card = BitString.weight a := by
  rfl

private theorem supportFinset_disjoint_iff {n : ℕ} (a b : Fin n → Bool) :
    Disjoint (supportFinset a) (supportFinset b) ↔ disj n a b = true := by
  rw [Finset.disjoint_left, disj_eq_true_iff]
  simp only [supportFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h i
    cases ha : a i
    · exact Or.inl rfl
    · right
      have hb := h ha
      cases hbi : b i <;> simp_all
  · intro h i ha hb
    rcases h i with h1 | h2 <;> simp_all

/-- Alternating sum over subsets of a finite set equals `1` if empty and `0` otherwise. -/
private theorem sum_neg_one_pow_card_powerset {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) :
    (∑ c ∈ s.powerset, (-1 : R) ^ c.card) = if s = ∅ then 1 else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha _ =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    simp only [hne, ↓reduceIte, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
      rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a u))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro t1 ht1 t2 ht2 heq
      have h1 : a ∉ t1 := fun h => ha (Finset.mem_powerset.mp ht1 h)
      have h2 : a ∉ t2 := fun h => ha (Finset.mem_powerset.mp ht2 h)
      rw [← Finset.erase_insert h1, heq, Finset.erase_insert h2]
    rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have hneg : (∑ u ∈ s.powerset, (-1 : R) ^ (insert a u).card) =
        -(∑ u ∈ s.powerset, (-1 : R) ^ u.card) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hau : a ∉ u := fun h => ha (Finset.mem_powerset.mp hu h)
      rw [Finset.card_insert_of_notMem hau, pow_succ]
      ring
    rw [hneg, add_neg_cancel]

/-- Alternating sum over the Boolean interval `[B, A]` equals `1` if `A = B` and `0` otherwise. -/
private theorem sum_mobius_interval {α R : Type*} [DecidableEq α] [CommRing R]
    {A B : Finset α} (hBA : B ⊆ A) :
    (∑ C ∈ (A \ B).powerset, (-1 : R) ^ C.card) = if A = B then 1 else 0 := by
  rw [sum_neg_one_pow_card_powerset]
  have hiff : A \ B = ∅ ↔ A = B := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm h hBA, fun h => h ▸ Finset.Subset.refl _⟩
  by_cases h : A = B
  · simp [h]
  · simp [h, mt hiff.mp h]

/-- Equiv between `WeightLeStrings n k` and subsets of `Fin n` of size at most `k`. -/
private def weightLeEquiv (n k : ℕ) :
    WeightLeStrings n k ≃ { S : Finset (Fin n) // S.card ≤ k } where
  toFun a := ⟨supportFinset a.1, a.2⟩
  invFun S :=
    ⟨fun i => decide (i ∈ S.1), by
      have hsup : supportFinset (fun i : Fin n => decide (i ∈ S.1)) = S.1 := by
        ext i
        simp [supportFinset]
      rw [← card_supportFinset, hsup]
      exact S.2⟩
  left_inv a := by
    ext i
    simp [supportFinset]
  right_inv S := by
    ext i
    simp [supportFinset]

/-- Cardinality of `{S : Finset (Fin n) // S.card ≤ k}` equals `∑ i ∈ range (k + 1), n.choose i`.
-/
theorem card_weightLeStrings (n k : ℕ) :
    Fintype.card (WeightLeStrings n k) = ∑ i ∈ Finset.range (k + 1), n.choose i := by
  classical
  rw [Fintype.card_congr (weightLeEquiv n k)]
  have h1 : Fintype.card { S : Finset (Fin n) // S.card ≤ k } =
      ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ k).card := by
    rw [Fintype.card_subtype]
  rw [h1]
  have hbi : ((Finset.univ : Finset (Finset (Fin n))).filter fun S => S.card ≤ k) =
      (Finset.range (k + 1)).biUnion fun i => (Finset.univ : Finset (Fin n)).powersetCard i := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h => ⟨S.card, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨i, hi, heq⟩ => heq ▸ Nat.lt_succ_iff.mp hi⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun S hSi hSj => ?_
    rw [Finset.mem_powersetCard] at hSi hSj
    exact hij (hSi.2.symm.trans hSj.2)

/-- **Theorem (`thm:rank_of_disj`, general field version)**: over any field `K`, the communication
matrix of `DISJ_{n, k}` on `Z_k × Z_k` has full rank `∑_{i=0}^k C(n, i)`. -/
theorem rank_disjK_field (K : Type*) [Field K] (n k : ℕ) :
    (communicationMatrix K (disjK n k)).rank = ∑ i ∈ Finset.range (k + 1), n.choose i := by
  classical
  let e := weightLeEquiv n k
  let D : Matrix { S : Finset (Fin n) // S.card ≤ k }
      { S : Finset (Fin n) // S.card ≤ k } K :=
    Matrix.of fun A B => if Disjoint A.1 B.1 then (1 : K) else 0
  have hM : communicationMatrix K (disjK n k) = D.submatrix e e := by
    ext a b
    simp only [communicationMatrix_apply, disjK_eq_disj, Matrix.submatrix_apply, D, Matrix.of_apply,
      e, weightLeEquiv, Equiv.coe_fn_mk]
    by_cases h : Disjoint (supportFinset a.1) (supportFinset b.1)
    · have h1 := (supportFinset_disjoint_iff a.1 b.1).mp h
      simp only [h, h1, ↓reduceIte]
    · have h1 : disj n a.1 b.1 = false :=
        Bool.eq_false_iff.mpr fun h' => h ((supportFinset_disjoint_iff a.1 b.1).mpr h')
      simp only [h, h1, Bool.false_eq_true, ↓reduceIte]
  rw [hM, Matrix.rank_submatrix]
  -- Möbius factorization: D = L * Δ * Lᵀ where L(A, C) = [C ⊆ A] and Δ = diag((-1)^|C|).
  let L : Matrix { S : Finset (Fin n) // S.card ≤ k }
      { S : Finset (Fin n) // S.card ≤ k } K :=
    Matrix.of fun A C => if C.1 ⊆ A.1 then 1 else 0
  let Linv : Matrix { S : Finset (Fin n) // S.card ≤ k }
      { S : Finset (Fin n) // S.card ≤ k } K :=
    Matrix.of fun C B => if B.1 ⊆ C.1 then (-1 : K) ^ (C.1.card - B.1.card) else 0
  let Δ : Matrix { S : Finset (Fin n) // S.card ≤ k }
      { S : Finset (Fin n) // S.card ≤ k } K :=
    Matrix.diagonal fun C => (-1 : K) ^ C.1.card
  have hD : D = L * Δ * Lᵀ := by
    ext A B
    simp only [D, L, Δ, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply]
    have hinner : ∀ C : { S : Finset (Fin n) // S.card ≤ k },
        (∑ x : { S : Finset (Fin n) // S.card ≤ k },
          (if x.1 ⊆ A.1 then (1 : K) else 0) * if x = C then (-1 : K) ^ x.1.card else 0) =
        if C.1 ⊆ A.1 then (-1 : K) ^ C.1.card else 0 := by
      intro C
      rw [Finset.sum_eq_single C]
      · simp
      · intro x _ hne
        simp [hne]
      · intro h
        exact absurd (Finset.mem_univ C) h
    simp_rw [hinner]
    have hsum :
        (∑ C : { S : Finset (Fin n) // S.card ≤ k },
          (if C.1 ⊆ A.1 then (-1 : K) ^ C.1.card else 0) * if C.1 ⊆ B.1 then 1 else 0) =
        ∑ C ∈ (A.1 ∩ B.1).powerset, (-1 : K) ^ C.card := by
      have hterm : ∀ C : { S : Finset (Fin n) // S.card ≤ k },
          (if C.1 ⊆ A.1 then (-1 : K) ^ C.1.card else 0) * (if C.1 ⊆ B.1 then 1 else 0) =
          if C.1 ∈ (A.1 ∩ B.1).powerset then (-1 : K) ^ C.1.card else 0 := by
        intro C
        simp only [Finset.mem_powerset, Finset.subset_inter_iff]
        by_cases h1 : C.1 ⊆ A.1 <;> by_cases h2 : C.1 ⊆ B.1 <;> simp [h1, h2]
      simp_rw [hterm, ← Finset.sum_filter]
      refine Finset.sum_nbij (fun C => C.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro C hC
        exact (Finset.mem_filter.mp hC).2
      · intro C1 _ C2 _ h
        exact Subtype.ext h
      · intro S hS
        have hSA : S ⊆ A.1 := (Finset.mem_powerset.mp hS).trans Finset.inter_subset_left
        have hcard : S.card ≤ k := (Finset.card_le_card hSA).trans A.2
        exact ⟨⟨S, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, rfl⟩
    rw [hsum, sum_neg_one_pow_card_powerset]
    have hiff : A.1 ∩ B.1 = ∅ ↔ Disjoint A.1 B.1 := Finset.disjoint_iff_inter_eq_empty.symm
    by_cases h : Disjoint A.1 B.1
    · simp only [h, hiff.mpr h, ↓reduceIte]
    · simp only [h, mt hiff.mp h, ↓reduceIte]
  have hLLinv : L * Linv = 1 := by
    ext A B
    simp only [L, Linv, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hBA : B.1 ⊆ A.1
    · have hsum :
          (∑ C : { S : Finset (Fin n) // S.card ≤ k },
            (if C.1 ⊆ A.1 then (1 : K) else 0) *
              if B.1 ⊆ C.1 then (-1 : K) ^ (C.1.card - B.1.card) else 0) =
          ∑ E ∈ (A.1 \ B.1).powerset, (-1 : K) ^ E.card := by
        have hterm : ∀ C : { S : Finset (Fin n) // S.card ≤ k },
            (if C.1 ⊆ A.1 then (1 : K) else 0) *
              (if B.1 ⊆ C.1 then (-1 : K) ^ (C.1.card - B.1.card) else 0) =
            if B.1 ⊆ C.1 ∧ C.1 ⊆ A.1 then (-1 : K) ^ (C.1.card - B.1.card) else 0 := by
          intro C
          by_cases h1 : C.1 ⊆ A.1 <;> by_cases h2 : B.1 ⊆ C.1 <;> simp [h1, h2]
        simp_rw [hterm, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun C => C.1 \ B.1) ?_ ?_ ?_ ?_
        · intro C hC
          have ⟨_, hCA⟩ := (Finset.mem_filter.mp hC).2
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hCA (Finset.Subset.refl _))
        · intro C1 hC1 C2 hC2 heq
          have ⟨hBC1, _⟩ := (Finset.mem_filter.mp hC1).2
          have ⟨hBC2, _⟩ := (Finset.mem_filter.mp hC2).2
          dsimp only at heq
          apply Subtype.ext
          rw [← Finset.sdiff_union_of_subset hBC1, ← Finset.sdiff_union_of_subset hBC2, heq]
        · intro E hE
          have hEsub : E ⊆ A.1 \ B.1 := Finset.mem_powerset.mp hE
          have hEUA : E ∪ B.1 ⊆ A.1 :=
            Finset.union_subset (hEsub.trans Finset.sdiff_subset) hBA
          have hcard : (E ∪ B.1).card ≤ k := (Finset.card_le_card hEUA).trans A.2
          refine ⟨⟨E ∪ B.1, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.subset_union_right, hEUA⟩, ?_⟩
          dsimp only
          have hdisj : Disjoint E B.1 :=
            Finset.disjoint_of_subset_left hEsub Finset.sdiff_disjoint
          rw [Finset.union_sdiff_cancel_right hdisj]
        · intro C hC
          have ⟨hBC, _⟩ := (Finset.mem_filter.mp hC).2
          rw [Finset.card_sdiff_of_subset hBC]
      rw [hsum, sum_mobius_interval hBA]
      by_cases heq : A = B
      · simp [heq]
      · have hne : A.1 ≠ B.1 := fun h => heq (Subtype.ext h)
        simp [heq, hne]
    · have hne : A ≠ B := fun h => hBA (h ▸ Finset.Subset.refl _)
      simp only [hne, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro C _
      by_cases h1 : C.1 ⊆ A.1
      · by_cases h2 : B.1 ⊆ C.1
        · exact absurd (h2.trans h1) hBA
        · simp [h2]
      · simp [h1]
  have hdetL : L.det ≠ 0 := by
    have hmul : L.det * Linv.det = 1 := by
      rw [← Matrix.det_mul, hLLinv, Matrix.det_one]
    exact left_ne_zero_of_mul_eq_one hmul
  have hdetΔ : Δ.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hdetD : D.det ≠ 0 := by
    rw [hD, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hdetL hdetΔ) hdetL
  have hrank : D.rank = Fintype.card { S : Finset (Fin n) // S.card ≤ k } := by
    have hinv : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hdetD)
    obtain ⟨u, hu⟩ := hinv
    have hright : D * (↑u⁻¹ : Matrix _ _ K) = 1 := by
      rw [← hu]
      exact Units.mul_inv u
    refine le_antisymm D.rank_le_card_width ?_
    calc
      Fintype.card { S : Finset (Fin n) // S.card ≤ k }
          = (1 : Matrix { S : Finset (Fin n) // S.card ≤ k }
              { S : Finset (Fin n) // S.card ≤ k } K).rank := Matrix.rank_one.symm
      _ = (D * (↑u⁻¹ : Matrix _ _ K)).rank := by rw [hright]
      _ ≤ D.rank := Matrix.rank_mul_le_left D _
  rw [hrank, ← Fintype.card_congr e, card_weightLeStrings]

/-- **Theorem (`thm:rank_of_disj`, `disj.tex:373-376`)**: the `ZMod 2`-rank of `M_{DISJ_{n,k}}`
equals `∑_{i=0}^k C(n, i)`. -/
theorem rank_disjK (n k : ℕ) :
    (commMatrix (disjK n k)).rank = ∑ i ∈ Finset.range (k + 1), n.choose i :=
  rank_disjK_field (ZMod 2) n k

/-- **Theorem (`thm:rank_of_disj`, `disj.tex:375`)**: the rank of `M_{DISJ_{n,n}}` over any field
`K` equals `2 ^ n`. -/
theorem rank_disj_field (K : Type*) [Field K] (n : ℕ) :
    (communicationMatrix K (disj n)).rank = 2 ^ n := by
  let e : (Fin n → Bool) ≃ WeightLeStrings n n :=
    { toFun := fun a => ⟨a, BitString.weight_le_length a⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hM : communicationMatrix K (disj n) = (communicationMatrix K (disjK n n)).submatrix e e := by
    ext a b
    simp only [communicationMatrix_apply, Matrix.submatrix_apply, disjK_eq_disj, e, Equiv.coe_fn_mk]
  rw [hM, Matrix.rank_submatrix, rank_disjK_field K n n, Nat.sum_range_choose]

/-- **Theorem (`thm:rank_of_disj`, `disj.tex:375`)**: the `ZMod 2`-rank of `M_{DISJ_n}` is `2 ^ n`.
-/
theorem rank_disj (n : ℕ) : (commMatrix (disj n)).rank = 2 ^ n :=
  rank_disj_field (ZMod 2) n

/-! ### Corollary (`thm:rank_of_conj`): Rank of `CD_n` and `¬DISJ_n` -/

/-- **Corollary (`thm:rank_of_conj`, `disj.tex:378-380`)**: under the display definition
`CD_n(x, y) = ⋀_{i=1}^n (x_i ∨ y_i)` (`disj.tex:126`), `M_{CD_n}` has rank `2 ^ n` over any field
`K` (in particular `ZMod 2`). -/
theorem rank_cd_field (K : Type*) [Field K] (n : ℕ) :
    (communicationMatrix K (cd n)).rank = 2 ^ n := by
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun a i => !a i
      invFun := fun a i => !a i
      left_inv := fun a => funext fun i => Bool.not_not (a i)
      right_inv := fun a => funext fun i => Bool.not_not (a i) }
  have hM : communicationMatrix K (cd n) =
      (communicationMatrix K (disj n)).submatrix flip flip := by
    ext a b
    simp [communicationMatrix_apply, cd_eq_disj_not, flip]
  rw [hM, Matrix.rank_submatrix, rank_disj_field K n]

/-- **Corollary (`thm:rank_of_conj`, `disj.tex:378-380`)**: `rk(M_{CD_n}) = 2 ^ n` over `ZMod 2`.
-/
theorem rank_cd (n : ℕ) : (commMatrix (cd n)).rank = 2 ^ n :=
  rank_cd_field (ZMod 2) n

/-- Exact rank of the Boolean complement `¬DISJ_n(x, y) = ⋁_{i=1}^n (x_i ∧ y_i)` over any field `K`:
its all-false row and column vanish, and the remaining `(2^n - 1) × (2^n - 1)` minor has full rank
`2 ^ n - 1`. -/
theorem rank_coincidence_field (K : Type*) [Field K] (n : ℕ) :
    (communicationMatrix K (coincidence n)).rank = 2 ^ n - 1 := by
  classical
  let M := communicationMatrix K (coincidence n)
  let J : Matrix (Fin n → Bool) (Fin n → Bool) K :=
    Matrix.vecMulVec (fun _ => (1 : K)) (fun _ => (1 : K))
  have hJM : communicationMatrix K (disj n) = J - M := by
    ext a b
    simp only [M, J, communicationMatrix_apply, coincidence_eq_not_disj, Matrix.sub_apply,
      Matrix.vecMulVec_apply, mul_one]
    cases disj n a b <;> simp
  have hlower : 2 ^ n - 1 ≤ M.rank := by
    have h1 : 2 ^ n ≤ J.rank + M.rank := by
      calc
        2 ^ n = (communicationMatrix K (disj n)).rank := (rank_disj_field K n).symm
        _ = (J - M).rank := by rw [hJM]
        _ ≤ J.rank + M.rank := Matrix.rank_sub_le J M
    have hJ : J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    omega
  have hupper : M.rank ≤ 2 ^ n - 1 := by
    -- The all-false column of M vanishes, so M factors through the 2^n - 1 nonzero columns.
    let zeroVec : Fin n → Bool := fun _ => false
    have hcol0 : ∀ a, M a zeroVec = 0 := by
      intro a
      have hd : disj n a zeroVec = true :=
        (disj_eq_true_iff a zeroVec).mpr fun _ => Or.inr rfl
      simp [M, communicationMatrix_apply, coincidence_eq_not_disj, hd]
    let NZ := { b : Fin n → Bool // b ≠ zeroVec }
    let L : Matrix (Fin n → Bool) NZ K := Matrix.of fun a b => M a b.1
    let R : Matrix NZ (Fin n → Bool) K := Matrix.of fun b c => if b.1 = c then 1 else 0
    have hLR : M = L * R := by
      ext a c
      simp only [Matrix.mul_apply, L, R, Matrix.of_apply]
      by_cases hc : c = zeroVec
      · subst hc
        rw [hcol0 a]
        symm
        apply Finset.sum_eq_zero
        intro b _
        simp [b.2]
      · rw [Finset.sum_eq_single ⟨c, hc⟩]
        · simp
        · intro b _ hne
          have hb : b.1 ≠ c := fun h => hne (Subtype.ext h)
          simp [hb]
        · intro h
          exact absurd (Finset.mem_univ _) h
    have hcard : Fintype.card NZ = 2 ^ n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have h1 : Fintype.card { x : Fin n → Bool // x = zeroVec } = 1 := Fintype.card_unique
      rw [h1]
    calc
      M.rank = (L * R).rank := congrArg Matrix.rank hLR
      _ ≤ L.rank := Matrix.rank_mul_le_left L R
      _ ≤ Fintype.card NZ := Matrix.rank_le_card_width L
      _ = 2 ^ n - 1 := hcard
  exact le_antisymm hupper hlower

/-- Exact `ZMod 2`-rank of the Boolean complement `¬DISJ_n` is `2 ^ n - 1`. -/
theorem rank_coincidence (n : ℕ) : (commMatrix (coincidence n)).rank = 2 ^ n - 1 :=
  rank_coincidence_field (ZMod 2) n

/-- Formalization Note witness: for every `n`, the Boolean complement `¬DISJ_n` has
`rk(M_{¬DISJ_n}) = 2 ^ n - 1 ≠ 2 ^ n`. -/
theorem rank_coincidence_ne_two_pow (n : ℕ) :
    (commMatrix (coincidence n)).rank ≠ 2 ^ n := by
  rw [rank_coincidence]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  omega

/-! ### Equality Matrix Rank (`disj.tex:554`) -/

/-- Over any field `K`, the communication matrix of `EQ_n` is the identity matrix and hence has
rank `2 ^ n` (`disj.tex:554`). -/
theorem rank_eqFun_field (K : Type*) [Field K] (n : ℕ) :
    (communicationMatrix K (eqFun n)).rank = 2 ^ n := by
  have h1 : communicationMatrix K (eqFun n) = (1 : Matrix (Fin n → Bool) (Fin n → Bool) K) := by
    ext a b
    simp [communicationMatrix_apply, eqFun_eq_decide, Matrix.one_apply]
  rw [h1, Matrix.rank_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- The `ZMod 2`-rank of `M_{EQ_n}` is `2 ^ n` (`disj.tex:554`). -/
theorem rank_eqFun (n : ℕ) : (commMatrix (eqFun n)).rank = 2 ^ n :=
  rank_eqFun_field (ZMod 2) n

end Papers.arxiv_2107_00223
