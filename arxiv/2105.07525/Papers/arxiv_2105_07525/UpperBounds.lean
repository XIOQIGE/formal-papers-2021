module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Hakoniemi, "Monomial-size vs.
   Bit-complexity in Sums-of-Squares and Polynomial Calculus", arXiv:2105.07525,
   https://arxiv.org/abs/2105.07525. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07525.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 5 Upper Bounds: Degree-2 Polynomial-Size Refutations of `Q_n`

This module formalizes Section 5 of Tuomas Hakoniemi, *Monomial-size vs. Bit-complexity in
Sums-of-Squares and Polynomial Calculus* (`arXiv:2105.07525`):

* **Lemma 2** (`ArXiv_Version.tex:369-379`): `Q_n` has a `PCR/ℚ` refutation of degree `2` and
  monomial-size `poly(n)`.
* **Lemma 3** (`ArXiv_Version.tex:381-391`): `Q_n` has an SOS refutation (even with rational
  coefficients) of degree `2` and monomial-size `poly(n)`.

## Main results

* `Papers.arxiv_2105_07525.exists_pcrRefutation_constraintsQ_degree_two_poly_size`: Lemma 2.
* `Papers.arxiv_2105_07525.exists_sosRefutation_constraintsQ_rat_degree_two_poly_size`: rational
  version of Lemma 3.
* `Papers.arxiv_2105_07525.exists_sosRefutation_constraintsQ_degree_two_poly_size`: Lemma 3.
-/

public section

namespace Papers.arxiv_2105_07525

open MvPolynomial Cslib.Logic.PL

/-! ### Degree and Support Bounds for `ksPoly` -/

section KsBounds

variable {R : Type*} [CommRing R]

theorem totalDegree_ksPoly_le (n : ℕ) (i : Fin n) :
    (ksPoly (R := R) n i).totalDegree ≤ 1 := by
  rw [ksPoly_eq]
  refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; exact Nat.zero_le _))
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
  exact totalDegree_X_le_one (R := R) ((i, j), true)

theorem totalDegree_ksPoly_sq_le (n : ℕ) (i : Fin n) :
    ((ksPoly (R := R) n i) ^ 2).totalDegree ≤ 2 := by
  rw [sq]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_ksPoly_le n i)
    (totalDegree_ksPoly_le n i))

theorem card_support_ksPoly_le (n : ℕ) (i : Fin n) :
    (ksPoly (R := R) n i).support.card ≤ 2 * n + 1 := by
  classical
  have hsum : (∑ j : Fin (2 * n), (posVar (i, j) : MvPolynomial (Literal (QVar n)) R)).support.card
      ≤ 2 * n := by
    calc (∑ j : Fin (2 * n), (posVar (i, j) : MvPolynomial (Literal (QVar n)) R)).support.card
        ≤ (Finset.univ.biUnion fun j : Fin (2 * n) =>
            (posVar (i, j) : MvPolynomial (Literal (QVar n)) R).support).card :=
          Finset.card_le_card MvPolynomial.support_sum
      _ ≤ ∑ j : Fin (2 * n), (posVar (i, j) : MvPolynomial (Literal (QVar n)) R).support.card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin (2 * n), 1 := Finset.sum_le_sum fun j _ => by
          rw [posVar_eq, X]
          exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
      _ = 2 * n := by simp
  have hC : (C (n : R) : MvPolynomial (Literal (QVar n)) R).support.card ≤ 1 := by
    rw [← MvPolynomial.monomial_zero']
    exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
  have hsub : (ksPoly (R := R) n i).support.card ≤
      (∑ j : Fin (2 * n), (posVar (i, j) : MvPolynomial (Literal (QVar n)) R)).support.card +
      (C (n : R) : MvPolynomial (Literal (QVar n)) R).support.card := by
    rw [ksPoly_eq, sub_eq_add_neg]
    exact (Finset.card_le_card MvPolynomial.support_add).trans
      ((Finset.card_union_le _ _).trans (by simp))
  omega

theorem card_support_mul_le {σ : Type*} (p q : MvPolynomial σ R) :
    (p * q).support.card ≤ p.support.card * q.support.card := by
  classical
  have hsub : (p * q).support ⊆ p.support.biUnion fun m₁ => q.support.image fun m₂ => m₁ + m₂ := by
    intro m hm
    obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hm)
    exact Finset.mem_biUnion.2 ⟨m₁, h₁, Finset.mem_image.2 ⟨m₂, h₂, rfl⟩⟩
  calc (p * q).support.card
      ≤ (p.support.biUnion fun m₁ => q.support.image fun m₂ => m₁ + m₂).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ m₁ ∈ p.support, (q.support.image fun m₂ => m₁ + m₂).card := Finset.card_biUnion_le
    _ ≤ ∑ _m₁ ∈ p.support, q.support.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = p.support.card * q.support.card := by simp

theorem card_support_ksPoly_sq_le (n : ℕ) (i : Fin n) :
    ((ksPoly (R := R) n i) ^ 2).support.card ≤ (2 * n + 1) ^ 2 := by
  rw [sq]
  exact (card_support_mul_le _ _).trans
    (by rw [sq]; exact Nat.mul_le_mul (card_support_ksPoly_le n i) (card_support_ksPoly_le n i))

theorem card_support_add_le {σ : Type*} (p q : MvPolynomial σ R) :
    (p + q).support.card ≤ p.support.card + q.support.card := by
  classical
  exact (Finset.card_le_card MvPolynomial.support_add).trans (Finset.card_union_le _ _)

theorem card_support_sub_le {σ : Type*} (p q : MvPolynomial σ R) :
    (p - q).support.card ≤ p.support.card + q.support.card := by
  rw [sub_eq_add_neg]
  exact (card_support_add_le p (-q)).trans (by simp)

theorem card_support_C_mul_le {σ : Type*} (a : R) (p : MvPolynomial σ R) :
    (C a * p).support.card ≤ p.support.card := by
  rw [C_mul']
  exact Finset.card_le_card MvPolynomial.support_smul

theorem card_support_X_mul_le {σ : Type*} (v : σ) (p : MvPolynomial σ R) :
    (X v * p).support.card ≤ p.support.card := by
  have h1 : (X v : MvPolynomial σ R).support.card ≤ 1 := by
    rw [X]
    exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
  exact (card_support_mul_le (X v) p).trans (by simpa using Nat.mul_le_mul_right p.support.card h1)

end KsBounds

/-! ### PCR Derivation Snoc Builder -/

section PCRBuilder

variable {ι : Type*} [Fintype ι] {Q : Finset (MvPolynomial (Literal ι) ℚ)}

/-- Append one step at the end of a `PCRDerivation`. -/
private def pcrSnoc (π : PCRDerivation Q) (s : PCRStep Q π.len) : PCRDerivation Q where
  len := π.len + 1
  step i :=
    if h : i.1 < π.len then π.step ⟨i.1, h⟩
    else (show π.len = i.1 by omega) ▸ s

private theorem pcrSnoc_step_lt (π : PCRDerivation Q) (s : PCRStep Q π.len)
    {i : ℕ} (hi : i < π.len) :
    (pcrSnoc π s).step ⟨i, Nat.lt_succ_of_lt hi⟩ = π.step ⟨i, hi⟩ := by
  simp [pcrSnoc, hi]

private theorem pcrSnoc_step_last (π : PCRDerivation Q) (s : PCRStep Q π.len) :
    (pcrSnoc π s).step ⟨π.len, Nat.lt_succ_self π.len⟩ = s := by
  simp [pcrSnoc]

private theorem pcrSnoc_linePoly_lt (π : PCRDerivation Q) (s : PCRStep Q π.len)
    (i : ℕ) (hi : i < π.len) :
    (pcrSnoc π s).linePoly i (show i < (pcrSnoc π s).len from Nat.lt_succ_of_lt hi) =
      π.linePoly i hi := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [PCRDerivation.linePoly_eq (pcrSnoc π s) i _, PCRDerivation.linePoly_eq π i hi]
    have hstep : (pcrSnoc π s).step ⟨i, show i < (pcrSnoc π s).len from Nat.lt_succ_of_lt hi⟩ =
        π.step ⟨i, hi⟩ := pcrSnoc_step_lt π s hi
    rw [hstep]
    cases hst : π.step ⟨i, hi⟩ with
    | nonLogical _ _ => rfl
    | logical _ _ => rfl
    | mulVar v j hj =>
      dsimp only
      rw [ih j hj (hj.trans hi)]
    | linComb a b j k hj hk =>
      dsimp only
      rw [ih j hj (hj.trans hi), ih k hk (hk.trans hi)]

private noncomputable def pcrStepEval (π : PCRDerivation Q) :
    PCRStep Q π.len → MvPolynomial (Literal ι) ℚ
  | .nonLogical q _ => q
  | .logical p _ => p
  | .mulVar v j hj => X v * π.linePoly j hj
  | .linComb a b j k hj hk => C a * π.linePoly j hj + C b * π.linePoly k hk

private theorem pcrSnoc_linePoly_last (π : PCRDerivation Q) (s : PCRStep Q π.len) :
    (pcrSnoc π s).linePoly π.len (show π.len < (pcrSnoc π s).len from Nat.lt_succ_self π.len) =
      pcrStepEval π s := by
  rw [PCRDerivation.linePoly_eq (pcrSnoc π s) π.len _]
  have hstep : (pcrSnoc π s).step ⟨π.len, show π.len < (pcrSnoc π s).len from
      Nat.lt_succ_self π.len⟩ = s := pcrSnoc_step_last π s
  rw [hstep]
  cases s with
  | nonLogical _ _ => rfl
  | logical _ _ => rfl
  | mulVar v j hj =>
    dsimp only [pcrStepEval]
    rw [pcrSnoc_linePoly_lt π _ j hj]
  | linComb a b j k hj hk =>
    dsimp only [pcrStepEval]
    rw [pcrSnoc_linePoly_lt π _ j hj, pcrSnoc_linePoly_lt π _ k hk]

private theorem pcrSnoc_degreeLe (π : PCRDerivation Q) (s : PCRStep Q π.len) {d : ℕ}
    (hπ : π.DegreeLe d) (hs : (pcrStepEval π s).totalDegree ≤ d) :
    (pcrSnoc π s).DegreeLe d := by
  rw [PCRDerivation.degreeLe_iff] at hπ ⊢
  intro ⟨i, hi⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
  · rw [pcrSnoc_linePoly_lt π s i hlt]
    exact hπ ⟨i, hlt⟩
  · rw [pcrSnoc_linePoly_last]
    exact hs

private theorem pcrSnoc_monomialSize (π : PCRDerivation Q) (s : PCRStep Q π.len) :
    (pcrSnoc π s).monomialSize = π.monomialSize + (pcrStepEval π s).support.card := by
  rw [PCRDerivation.monomialSize_eq, PCRDerivation.monomialSize_eq]
  change ∑ i : Fin (π.len + 1), ((pcrSnoc π s).linePoly i.1 i.2).support.card = _
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    change ((pcrSnoc π s).linePoly i.1 (Nat.lt_succ_of_lt i.2)).support.card = _
    rw [pcrSnoc_linePoly_lt π s i.1 i.2]
  · change ((pcrSnoc π s).linePoly π.len (Nat.lt_succ_self π.len)).support.card = _
    rw [pcrSnoc_linePoly_last]

/-- Helper: given a derivation containing `p = ks_i - C c` at line `j`, append lines to derive
`ks_i ^ 2 - C (c ^ 2)` while keeping degree `≤ 2` and adding at most `6 * (2 * n + 1) ^ 3`
monomials. -/
private theorem pcr_derive_ks_sq_sub {n : ℕ} (hn : 0 < n) (i : Fin n) (c : ℚ)
    (π : PCRDerivation (constraintsQ ℚ n hn)) (j : ℕ) (hj : j < π.len)
    (hp : π.linePoly j hj = ksPoly n i - C c) (hdeg : π.DegreeLe 2) :
    ∃ (π' : PCRDerivation (constraintsQ ℚ n hn)) (j' : ℕ) (hj' : j' < π'.len),
      π'.linePoly j' hj' = (ksPoly n i) ^ 2 - C (c ^ 2) ∧
      π'.DegreeLe 2 ∧
      π'.monomialSize ≤ π.monomialSize + 6 * (2 * n + 1) ^ 3 := by
  let p : MvPolynomial (Literal (QVar n)) ℚ := ksPoly n i - C c
  have hp_deg : p.totalDegree ≤ 1 :=
    (totalDegree_sub _ _).trans (max_le (totalDegree_ksPoly_le n i) (by simp))
  have hp_card : p.support.card ≤ 2 * n + 2 := by
    have hC : (C c : MvPolynomial (Literal (QVar n)) ℚ).support.card ≤ 1 := by
      rw [← MvPolynomial.monomial_zero']
      exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
    exact ((card_support_sub_le _ _).trans
      (Nat.add_le_add (card_support_ksPoly_le n i) hC)).trans (by omega)
  -- Step 1: accumulate `(∑_{m < t} X (i, m)) * p` for `t ≤ 2 * n`.
  have hloop : ∀ t ≤ 2 * n,
      ∃ (πt : PCRDerivation (constraintsQ ℚ n hn)) (jt : ℕ) (hjt : jt < πt.len)
        (j0 : ℕ) (hj0 : j0 < πt.len),
        πt.linePoly j0 hj0 = p ∧
        πt.linePoly jt hjt =
          (∑ m : Fin (2 * n) with m.1 < t, (posVar (i, m) : MvPolynomial (Literal (QVar n)) ℚ)) *
            p ∧
        πt.DegreeLe 2 ∧
        πt.monomialSize ≤ π.monomialSize + t * (2 * n + 1) * (2 * n + 2) +
          t * (2 * n + 2) := by
    intro t ht
    induction t with
    | zero =>
      let s0 : PCRStep (constraintsQ ℚ n hn) π.len := .linComb 0 0 j j hj hj
      let π0 := pcrSnoc π s0
      have heval0 : pcrStepEval π s0 = 0 := by simp [pcrStepEval, s0]
      refine ⟨π0, π.len, Nat.lt_succ_self π.len, j, Nat.lt_succ_of_lt hj, ?_, ?_, ?_, ?_⟩
      · rw [pcrSnoc_linePoly_lt]; exact hp
      · rw [pcrSnoc_linePoly_last, heval0]; simp
      · exact pcrSnoc_degreeLe π s0 hdeg (by rw [heval0]; simp)
      · rw [pcrSnoc_monomialSize, heval0]; simp
    | succ t ih =>
      obtain ⟨πt, jt, hjt, j0, hj0, hlj0, hljt, hdegt, hsizet⟩ := ih (Nat.le_of_succ_le ht)
      let mt : Fin (2 * n) := ⟨t, ht⟩
      let s1 : PCRStep (constraintsQ ℚ n hn) πt.len := .mulVar ((i, mt), true) j0 hj0
      let π1 := pcrSnoc πt s1
      have heval1 : pcrStepEval πt s1 = posVar (i, mt) * p := by
        simp [pcrStepEval, s1, hlj0, posVar_eq]
      have hdeg1 : (pcrStepEval πt s1).totalDegree ≤ 2 := by
        rw [heval1]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X_le_one _) hp_deg)
      have hcard1 : (pcrStepEval πt s1).support.card ≤ 2 * n + 2 := by
        rw [heval1]
        exact (card_support_X_mul_le _ _).trans hp_card
      let s2 : PCRStep (constraintsQ ℚ n hn) π1.len :=
        .linComb 1 1 jt πt.len (Nat.lt_succ_of_lt hjt) (Nat.lt_succ_self πt.len)
      let π2 := pcrSnoc π1 s2
      have heval2 : pcrStepEval π1 s2 =
          (∑ m : Fin (2 * n) with m.1 < t + 1,
            (posVar (i, m) : MvPolynomial (Literal (QVar n)) ℚ)) * p := by
        simp only [pcrStepEval, s2, map_one, one_mul]
        rw [pcrSnoc_linePoly_lt πt s1 jt hjt, pcrSnoc_linePoly_last, hljt, heval1, ← add_mul]
        congr 1
        have hfilt : (Finset.univ.filter fun m : Fin (2 * n) => m.1 < t + 1) =
            insert mt (Finset.univ.filter fun m : Fin (2 * n) => m.1 < t) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, mt]
          omega
        have hnotmem : mt ∉ Finset.univ.filter (fun m : Fin (2 * n) => m.1 < t) := by
          simp [mt]
        rw [hfilt, Finset.sum_insert hnotmem, add_comm]
      have hdeg2 : (pcrStepEval π1 s2).totalDegree ≤ 2 := by
        rw [heval2]
        refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ hp_deg)
        exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun _ _ => totalDegree_X_le_one _)
      have hcard2 : (pcrStepEval π1 s2).support.card ≤ (2 * n + 1) * (2 * n + 2) := by
        rw [heval2]
        refine (card_support_mul_le _ _).trans (Nat.mul_le_mul ?_ hp_card)
        calc (∑ m : Fin (2 * n) with m.1 < t + 1,
              (posVar (i, m) : MvPolynomial (Literal (QVar n)) ℚ)).support.card
            ≤ ∑ m : Fin (2 * n) with m.1 < t + 1,
              (posVar (i, m) : MvPolynomial (Literal (QVar n)) ℚ).support.card :=
              (Finset.card_le_card MvPolynomial.support_sum).trans Finset.card_biUnion_le
          _ ≤ ∑ _m : Fin (2 * n) with _m.1 < t + 1, 1 := Finset.sum_le_sum fun m _ => by
              rw [posVar_eq, X]
              exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
          _ ≤ (Finset.univ : Finset (Fin (2 * n))).card := by
              simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (2 * n))) _
          _ ≤ 2 * n + 1 := by simp
      refine ⟨π2, π1.len, Nat.lt_succ_self π1.len, j0,
        Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hj0), ?_, ?_, ?_, ?_⟩
      · rw [pcrSnoc_linePoly_lt π1 s2 j0 (Nat.lt_succ_of_lt hj0), pcrSnoc_linePoly_lt πt s1 j0 hj0]
        exact hlj0
      · rw [pcrSnoc_linePoly_last]; exact heval2
      · exact pcrSnoc_degreeLe π1 s2 (pcrSnoc_degreeLe πt s1 hdegt hdeg1) hdeg2
      · rw [pcrSnoc_monomialSize, pcrSnoc_monomialSize]
        have hmul_eq : (t + 1) * (2 * n + 1) * (2 * n + 2) + (t + 1) * (2 * n + 2) =
            (t * (2 * n + 1) * (2 * n + 2) + t * (2 * n + 2)) +
              (2 * n + 1) * (2 * n + 2) + (2 * n + 2) := by ring
        omega
  obtain ⟨πa, ja, hja, j0, hj0, hlj0, hlja, hdega, hsizea⟩ := hloop (2 * n) le_rfl
  have hsum_all :
      (∑ m : Fin (2 * n) with m.1 < 2 * n, (posVar (i, m) : MvPolynomial (Literal (QVar n)) ℚ)) =
      ∑ m : Fin (2 * n), posVar (i, m) := by
    congr 1
    ext m
    simp
  rw [hsum_all] at hlja
  -- Step 2: derive `ks_i * p = (∑ x_{i,m}) * p - n * p`.
  let sb : PCRStep (constraintsQ ℚ n hn) πa.len := .linComb 1 (-(n : ℚ)) ja j0 hja hj0
  let πb := pcrSnoc πa sb
  have hevalb : pcrStepEval πa sb = ksPoly n i * p := by
    simp only [pcrStepEval, sb, hlja, hlj0, map_one, one_mul, map_neg, map_natCast, ksPoly_eq]
    ring
  have hdegb : (pcrStepEval πa sb).totalDegree ≤ 2 := by
    rw [hevalb]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_ksPoly_le n i) hp_deg)
  have hcardb : (pcrStepEval πa sb).support.card ≤ (2 * n + 1) * (2 * n + 2) := by
    rw [hevalb]
    exact (card_support_mul_le _ _).trans (Nat.mul_le_mul (card_support_ksPoly_le n i) hp_card)
  -- Step 3: derive `ks_i ^ 2 - C (c ^ 2) = ks_i * p + C c * p`.
  let sc : PCRStep (constraintsQ ℚ n hn) πb.len :=
    .linComb 1 c πa.len j0 (Nat.lt_succ_self πa.len) (Nat.lt_succ_of_lt hj0)
  let πc := pcrSnoc πb sc
  have hevalc : pcrStepEval πb sc = (ksPoly n i) ^ 2 - C (c ^ 2) := by
    simp only [pcrStepEval, sc, map_one, one_mul]
    rw [pcrSnoc_linePoly_last, pcrSnoc_linePoly_lt πa sb j0 hj0, hevalb, hlj0]
    simp only [p, map_pow]
    ring
  have hdegc : (pcrStepEval πb sc).totalDegree ≤ 2 := by
    rw [hevalc]
    exact (totalDegree_sub _ _).trans
      (max_le (totalDegree_ksPoly_sq_le n i) (by rw [totalDegree_C]; exact Nat.zero_le _))
  have hcardc : (pcrStepEval πb sc).support.card ≤ (2 * n + 1) ^ 2 + 1 := by
    rw [hevalc]
    have hC : (C (c ^ 2) : MvPolynomial (Literal (QVar n)) ℚ).support.card ≤ 1 := by
      rw [← MvPolynomial.monomial_zero']
      exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
    exact (card_support_sub_le _ _).trans (Nat.add_le_add (card_support_ksPoly_sq_le n i) hC)
  refine ⟨πc, πb.len, Nat.lt_succ_self πb.len, ?_, ?_, ?_⟩
  · rw [pcrSnoc_linePoly_last]; exact hevalc
  · exact pcrSnoc_degreeLe πb sc (pcrSnoc_degreeLe πa sb hdega hdegb) hdegc
  · rw [pcrSnoc_monomialSize, pcrSnoc_monomialSize]
    have hbound : 2 * n * (2 * n + 1) * (2 * n + 2) + 2 * n * (2 * n + 2) +
        (2 * n + 1) * (2 * n + 2) + ((2 * n + 1) ^ 2 + 1) ≤ 6 * (2 * n + 1) ^ 3 := by
      nlinarith
    omega

end PCRBuilder

/-! ### Lemma 2: Degree-2 Polynomial-Size `PCR/ℚ` Refutation of `Q_n` -/

/-- **Lemma 2** (`ArXiv_Version.tex:369-379`): There is a `PCR/ℚ` refutation of `Q_n` of degree
`2` and monomial-size `poly(n)` (explicitly at most `400 * n ^ 4` for all `n ≥ 1`). -/
theorem exists_pcrRefutation_constraintsQ_degree_two_poly_size :
    ∃ C k : ℕ, ∀ (n : ℕ) (hn : 0 < n),
      ∃ π : PCRDerivation (constraintsQ ℚ n hn),
        π.IsRefutation ∧ π.DegreeLe 2 ∧ π.monomialSize ≤ C * n ^ k := by
  refine ⟨400, 4, fun n hn => ?_⟩
  let val (m : ℕ) : ℚ := ((2 : ℚ)⁻¹) ^ (2 ^ m)
  have hchain : ∀ m (hm : m < n),
      ∃ (π : PCRDerivation (constraintsQ ℚ n hn)) (j : ℕ) (hj : j < π.len),
        π.linePoly j hj = ksPoly n ⟨m, hm⟩ - C (val m) ∧
        π.DegreeLe 2 ∧
        π.monomialSize ≤ (m + 1) * (7 * (2 * n + 1) ^ 3) := by
    intro m
    induction m with
    | zero =>
      intro hm
      let π0 : PCRDerivation (constraintsQ ℚ n hn) := ⟨0, fun i => (Nat.not_lt_zero i.1 i.2).elim⟩
      let s0 : PCRStep (constraintsQ ℚ n hn) 0 :=
        .nonLogical (ksPoly n ⟨0, hn⟩ - C ((2 : ℚ)⁻¹)) (ks1_sub_half_mem_constraintsQ hn)
      let π1 := pcrSnoc π0 s0
      have heval : pcrStepEval π0 s0 = ksPoly n ⟨0, hn⟩ - C (val 0) := by
        simp [pcrStepEval, s0, val]
      have hdeg0 : π0.DegreeLe 2 := by
        rw [PCRDerivation.degreeLe_iff]
        intro i; exact (Nat.not_lt_zero i.1 i.2).elim
      have hdeg1 : (pcrStepEval π0 s0).totalDegree ≤ 2 := by
        rw [heval]
        exact (totalDegree_sub _ _).trans
          (max_le ((totalDegree_ksPoly_le n ⟨0, hn⟩).trans (by omega))
            (by rw [totalDegree_C]; exact Nat.zero_le _))
      have hcard1 : (pcrStepEval π0 s0).support.card ≤ 2 * n + 2 := by
        rw [heval]
        have hC : (C (val 0) : MvPolynomial (Literal (QVar n)) ℚ).support.card ≤ 1 := by
          rw [← MvPolynomial.monomial_zero']
          exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
        exact ((card_support_sub_le _ _).trans
          (Nat.add_le_add (card_support_ksPoly_le n _) hC)).trans (by omega)
      refine ⟨π1, 0, Nat.lt_succ_self 0, ?_, ?_, ?_⟩
      · rw [pcrSnoc_linePoly_last]; exact heval
      · exact pcrSnoc_degreeLe π0 s0 hdeg0 hdeg1
      · rw [pcrSnoc_monomialSize]
        have h0size : π0.monomialSize = 0 := by
          rw [PCRDerivation.monomialSize_eq]
          simp [π0]
        rw [h0size, zero_add]
        have hbig : 2 * n + 2 ≤ (0 + 1) * (7 * (2 * n + 1) ^ 3) := by
          have hsq : 1 ≤ (2 * n + 1) ^ 2 := by nlinarith
          have hcub : 2 * n + 1 ≤ (2 * n + 1) ^ 3 := by
            calc 2 * n + 1 = (2 * n + 1) * 1 := (mul_one _).symm
              _ ≤ (2 * n + 1) * (2 * n + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
              _ = (2 * n + 1) ^ 3 := by ring
          omega
        exact hcard1.trans hbig
    | succ m ih =>
      intro hm
      obtain ⟨π, j, hj, hlj, hdeg, hsize⟩ := ih (Nat.lt_of_succ_lt hm)
      obtain ⟨π₁, j₁, hj₁, hlj₁, hdeg₁, hsize₁⟩ :=
        pcr_derive_ks_sq_sub hn ⟨m, Nat.lt_of_succ_lt hm⟩ (val m) π j hj hlj hdeg
      let qstep : MvPolynomial (Literal (QVar n)) ℚ :=
        (ksPoly n ⟨m, Nat.lt_of_succ_lt hm⟩) ^ 2 - ksPoly n ⟨m + 1, hm⟩
      have hqmem : qstep ∈ constraintsQ ℚ n hn := by
        have hlt : m < n - 1 := by omega
        exact ksStep_mem_constraintsQ hn ⟨m, hlt⟩
      let s1 : PCRStep (constraintsQ ℚ n hn) π₁.len := .nonLogical qstep hqmem
      let π₂ := pcrSnoc π₁ s1
      have hdeg_q : qstep.totalDegree ≤ 2 :=
        (totalDegree_sub _ _).trans (max_le (totalDegree_ksPoly_sq_le n _)
          ((totalDegree_ksPoly_le n _).trans (by omega)))
      have hcard_q : qstep.support.card ≤ (2 * n + 1) ^ 2 + (2 * n + 1) :=
        (card_support_sub_le _ _).trans
          (Nat.add_le_add (card_support_ksPoly_sq_le n _) (card_support_ksPoly_le n _))
      let s2 : PCRStep (constraintsQ ℚ n hn) π₂.len :=
        .linComb 1 (-1) j₁ π₁.len (Nat.lt_succ_of_lt hj₁) (Nat.lt_succ_self π₁.len)
      let π₃ := pcrSnoc π₂ s2
      have hval_sq : (val m) ^ 2 = val (m + 1) := by
        simp only [val]
        rw [← pow_mul, ← pow_succ]
      have heval2 : pcrStepEval π₂ s2 = ksPoly n ⟨m + 1, hm⟩ - C (val (m + 1)) := by
        simp only [pcrStepEval, s2, map_one, one_mul, map_neg]
        rw [pcrSnoc_linePoly_lt π₁ s1 j₁ hj₁, pcrSnoc_linePoly_last, hlj₁, pcrStepEval, hval_sq]
        simp only [qstep]
        ring
      have hdeg2 : (pcrStepEval π₂ s2).totalDegree ≤ 2 := by
        rw [heval2]
        exact (totalDegree_sub _ _).trans
          (max_le ((totalDegree_ksPoly_le n _).trans (by omega))
            (by rw [totalDegree_C]; exact Nat.zero_le _))
      have hcard2 : (pcrStepEval π₂ s2).support.card ≤ 2 * n + 2 := by
        rw [heval2]
        have hC : (C (val (m + 1)) : MvPolynomial (Literal (QVar n)) ℚ).support.card ≤ 1 := by
          rw [← MvPolynomial.monomial_zero']
          exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
        exact ((card_support_sub_le _ _).trans
          (Nat.add_le_add (card_support_ksPoly_le n _) hC)).trans (by omega)
      refine ⟨π₃, π₂.len, Nat.lt_succ_self π₂.len, ?_, ?_, ?_⟩
      · rw [pcrSnoc_linePoly_last]; exact heval2
      · exact pcrSnoc_degreeLe π₂ s2 (pcrSnoc_degreeLe π₁ s1 hdeg₁ hdeg_q) hdeg2
      · rw [pcrSnoc_monomialSize, pcrSnoc_monomialSize]
        have hstep_bound : 6 * (2 * n + 1) ^ 3 + ((2 * n + 1) ^ 2 + (2 * n + 1)) +
            (2 * n + 2) ≤ 7 * (2 * n + 1) ^ 3 := by
          nlinarith
        have hlin : (m + 1) * (7 * (2 * n + 1) ^ 3) + 7 * (2 * n + 1) ^ 3 =
            (m + 1 + 1) * (7 * (2 * n + 1) ^ 3) := by ring
        have hcard_s1 : (pcrStepEval π₁ s1).support.card ≤ (2 * n + 1) ^ 2 + (2 * n + 1) :=
          hcard_q
        omega
  obtain ⟨π, j, hj, hlj, hdeg, hsize⟩ := hchain (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)
  obtain ⟨π₁, j₁, hj₁, hlj₁, hdeg₁, hsize₁⟩ :=
    pcr_derive_ks_sq_sub hn ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ (val (n - 1)) π j hj hlj hdeg
  let qlast : MvPolynomial (Literal (QVar n)) ℚ :=
    (ksPoly n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ^ 2
  let s1 : PCRStep (constraintsQ ℚ n hn) π₁.len :=
    .nonLogical qlast (ksLast_sq_mem_constraintsQ hn)
  let π₂ := pcrSnoc π₁ s1
  have hval_ne : (val (n - 1)) ^ 2 ≠ 0 := by
    have h2 : ((2 : ℚ)⁻¹) ≠ 0 := by norm_num
    exact pow_ne_zero 2 (pow_ne_zero _ h2)
  let cInv : ℚ := ((val (n - 1)) ^ 2)⁻¹
  let s2 : PCRStep (constraintsQ ℚ n hn) π₂.len :=
    .linComb (-cInv) cInv j₁ π₁.len (Nat.lt_succ_of_lt hj₁) (Nat.lt_succ_self π₁.len)
  let π₃ := pcrSnoc π₂ s2
  have heval2 : pcrStepEval π₂ s2 = 1 := by
    simp only [pcrStepEval, s2]
    rw [pcrSnoc_linePoly_lt π₁ s1 j₁ hj₁, pcrSnoc_linePoly_last, hlj₁, pcrStepEval]
    simp only [qlast, map_neg]
    calc -(C cInv) * ((ksPoly n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ^ 2 - C (val (n - 1) ^ 2)) +
            C cInv * (ksPoly n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ^ 2
        = C (cInv * (val (n - 1) ^ 2)) := by rw [map_mul]; ring
      _ = C 1 := by rw [inv_mul_cancel₀ hval_ne]
      _ = 1 := map_one C
  refine ⟨π₃, PCRDerivation.isRefutation_iff.2 ⟨Nat.succ_pos _, ?_⟩, ?_, ?_⟩
  · change (pcrSnoc π₂ s2).linePoly π₂.len (Nat.lt_succ_self π₂.len) = 1
    rw [pcrSnoc_linePoly_last]; exact heval2
  · exact pcrSnoc_degreeLe π₂ s2
      (pcrSnoc_degreeLe π₁ s1 hdeg₁ (totalDegree_ksPoly_sq_le n _))
      (by rw [heval2]; simp)
  · rw [pcrSnoc_monomialSize, pcrSnoc_monomialSize]
    have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [hn1] at hsize
    have hcard_s1 : (pcrStepEval π₁ s1).support.card ≤ (2 * n + 1) ^ 2 :=
      card_support_ksPoly_sq_le n _
    have hcard_s2 : (pcrStepEval π₂ s2).support.card ≤ 1 := by
      rw [heval2, ← MvPolynomial.C_1, ← MvPolynomial.monomial_zero']
      exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
    have hcube : (2 * n + 1) ^ 3 ≤ 27 * n ^ 3 := by
      have h3 : 2 * n + 1 ≤ 3 * n := by omega
      calc (2 * n + 1) ^ 3 ≤ (3 * n) ^ 3 := Nat.pow_le_pow_left h3 3
        _ = 27 * n ^ 3 := by ring
    have hfinal : n * (7 * (2 * n + 1) ^ 3) + 6 * (2 * n + 1) ^ 3 + (2 * n + 1) ^ 2 + 1 ≤
        400 * n ^ 4 := by
      have h1 : 1 ≤ n := hn
      have hpow : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by omega)
      have hsq : (2 * n + 1) ^ 2 ≤ 9 * n ^ 2 := by
        have h3 : 2 * n + 1 ≤ 3 * n := by omega
        calc (2 * n + 1) ^ 2 ≤ (3 * n) ^ 2 := Nat.pow_le_pow_left h3 2
          _ = 9 * n ^ 2 := by ring
      have hpow2 : n ^ 2 ≤ n ^ 4 := Nat.pow_le_pow_right hn (by omega)
      have hpow0 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn
      nlinarith
    omega

/-! ### Lemma 3: Degree-2 Polynomial-Size SOS Refutation of `Q_n` -/

/-- The telescoping sequence `b_0 = n + 1`, `b_{i+1} = b_i^2 / 2` over `ℚ` for the rational
degree-2 SOS refutation of `Q_n`. -/
private def sosCoeffSeq (n : ℕ) : ℕ → ℚ
  | 0 => (n : ℚ) + 1
  | i + 1 => (sosCoeffSeq n i) ^ 2 / 2

/-- Helper separating the `n + 1` constraints of `Q_n` via coefficients of `x_{i, 0}^2`. -/
private theorem coeff_ksPoly_sq_single_two {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (i k : Fin n) :
    ((ksPoly (R := R) n i) ^ 2).coeff (Finsupp.single ((k, ⟨0, by omega⟩), true) 2) =
      if k = i then 1 else 0 := by
  classical
  let v : Literal (QVar n) := ((k, ⟨0, by omega⟩), true)
  have hks_exp : (ksPoly (R := R) n i) ^ 2 =
      (∑ j₁ : Fin (2 * n), ∑ j₂ : Fin (2 * n),
        (posVar (i, j₁) : MvPolynomial (Literal (QVar n)) R) * posVar (i, j₂)) -
      2 * C (n : R) * (∑ j : Fin (2 * n), posVar (i, j)) + C (n : R) ^ 2 := by
    rw [ksPoly_eq]
    have hmul : (∑ j : Fin (2 * n), (posVar (i, j) : MvPolynomial (Literal (QVar n)) R)) ^ 2 =
        ∑ j₁ : Fin (2 * n), ∑ j₂ : Fin (2 * n), posVar (i, j₁) * posVar (i, j₂) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
    linear_combination hmul
  rw [hks_exp]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sub,
    MvPolynomial.coeff_sum]
  have hne0 : (0 : Monomial (Literal (QVar n))) ≠ Finsupp.single v 2 :=
    (Finsupp.single_ne_zero.2 (by decide)).symm
  have hC0 :
      (C (n : R) ^ 2 : MvPolynomial (Literal (QVar n)) R).coeff (Finsupp.single v 2) = 0 := by
    rw [← map_pow, MvPolynomial.coeff_C]
    simp [hne0]
  have hlin0 : (2 * C (n : R) * ∑ j : Fin (2 * n),
      (posVar (i, j) : MvPolynomial (Literal (QVar n)) R)).coeff (Finsupp.single v 2) = 0 := by
    rw [show (2 : MvPolynomial (Literal (QVar n)) R) * C (n : R) = C (2 * (n : R)) by
      rw [map_mul, map_ofNat], MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
    suffices h : ∑ j : Fin (2 * n), (posVar (i, j) : MvPolynomial (Literal (QVar n)) R).coeff
        (Finsupp.single v 2) = 0 by rw [h, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [posVar_eq, MvPolynomial.coeff_X]
    have hne : Finsupp.single ((i, j), true) 1 ≠ Finsupp.single v 2 := by
      intro heq
      have hdeg := congrArg Finsupp.degree heq
      simp [Finsupp.degree_single] at hdeg
    simp [hne]
  rw [hC0, hlin0, sub_zero, add_zero]
  have hpair (j₁ j₂ : Fin (2 * n)) :
      ((posVar (i, j₁) : MvPolynomial (Literal (QVar n)) R) * posVar (i, j₂)).coeff
        (Finsupp.single v 2) =
      if k = i ∧ j₁ = ⟨0, by omega⟩ ∧ j₂ = ⟨0, by omega⟩ then 1 else 0 := by
    rw [posVar_eq, posVar_eq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      mul_one, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single ((i, j₁), true) 1 + Finsupp.single ((i, j₂), true) 1 =
        Finsupp.single v 2 ↔ k = i ∧ j₁ = ⟨0, by omega⟩ ∧ j₂ = ⟨0, by omega⟩ := by
      constructor
      · intro heq
        have h1 := congrArg (fun f : Monomial (Literal (QVar n)) => f ((i, j₁), true)) heq
        have h2 := congrArg (fun f : Monomial (Literal (QVar n)) => f ((i, j₂), true)) heq
        simp only [Finsupp.add_apply, Finsupp.single_apply] at h1 h2
        have hj1 : ((i, j₁), true) = v := by
          by_contra hne
          simp [Ne.symm hne] at h1
        have hj2 : ((i, j₂), true) = v := by
          by_contra hne
          simp [Ne.symm hne] at h2
        simp only [v, Prod.mk.injEq, and_true] at hj1 hj2
        exact ⟨hj1.1.symm, hj1.2, hj2.2⟩
      · rintro ⟨rfl, rfl, rfl⟩
        rw [← Finsupp.single_add]
    exact if_congr hiff rfl rfl
  change ∑ j₁ : Fin (2 * n), ∑ j₂ : Fin (2 * n),
      ((posVar (i, j₁) : MvPolynomial (Literal (QVar n)) R) * posVar (i, j₂)).coeff
        (Finsupp.single v 2) = _
  simp only [hpair]
  split_ifs with hki
  · subst hki
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · rw [Finset.sum_eq_single ⟨0, by omega⟩]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro b _ hb
      exact Finset.sum_eq_zero fun c _ => by simp [hb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero fun j₁ _ => Finset.sum_eq_zero fun j₂ _ => ?_
    simp [hki]

private theorem coeff_ksPoly_single_two_eq_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (i k : Fin n) :
    (ksPoly (R := R) n i).coeff (Finsupp.single ((k, ⟨0, by omega⟩), true) 2) = 0 := by
  classical
  let v : Literal (QVar n) := ((k, ⟨0, by omega⟩), true)
  rw [ksPoly_eq, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum, MvPolynomial.coeff_C]
  have h1 : ∑ j : Fin (2 * n), (posVar (i, j) : MvPolynomial (Literal (QVar n)) R).coeff
      (Finsupp.single v 2) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [posVar_eq, MvPolynomial.coeff_X]
    have hne : Finsupp.single ((i, j), true) 1 ≠ Finsupp.single v 2 := by
      intro heq
      have hdeg := congrArg Finsupp.degree heq
      simp [Finsupp.degree_single] at hdeg
    simp [hne]
  have hne0 : (0 : Monomial (Literal (QVar n))) ≠ Finsupp.single v 2 :=
    (Finsupp.single_ne_zero.2 (by decide)).symm
  change (∑ j : Fin (2 * n), (posVar (i, j) : MvPolynomial (Literal (QVar n)) R).coeff
      (Finsupp.single v 2)) - (if (0 : Monomial (Literal (QVar n))) = Finsupp.single v 2 then
      (n : R) else 0) = 0
  rw [h1]
  simp [hne0]

/-- **Rational version of Lemma 3** (`ArXiv_Version.tex:381-391`): For every `n ≥ 1`, there is a
rational SOS refutation of `Q_n` of degree `2` and monomial-size at most `200 * n ^ 3`. -/
theorem exists_sosRefutation_constraintsQ_rat_degree_two_poly_size :
    ∃ C k : ℕ, ∀ (n : ℕ) (hn : 0 < n),
      ∃ π : SOSRefutation (constraintsQ ℚ n hn),
        π.DegreeLe 2 ∧ π.monomialSize ≤ C * n ^ k := by
  classical
  refine ⟨200, 3, fun n hn => ?_⟩
  let b := sosCoeffSeq n
  let q1 : MvPolynomial (Literal (QVar n)) ℚ := ksPoly n ⟨0, hn⟩ - C ((2 : ℚ)⁻¹)
  let q3 : MvPolynomial (Literal (QVar n)) ℚ :=
    (ksPoly n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) ^ 2
  let qstep (i : Fin (n - 1)) : MvPolynomial (Literal (QVar n)) ℚ :=
    (ksPoly n ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩) ^ 2 -
      ksPoly n ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩
  -- Pairwise distinctness of the constraints in `Q_n`:
  have hq1_coeff (k : Fin n) :
      q1.coeff (Finsupp.single ((k, ⟨0, by omega⟩), true) 2) = 0 := by
    have hne0 : (0 : Monomial (Literal (QVar n))) ≠
        Finsupp.single ((k, ⟨0, by omega⟩), true) 2 :=
      (Finsupp.single_ne_zero.2 (by decide)).symm
    rw [MvPolynomial.coeff_sub, coeff_ksPoly_single_two_eq_zero hn, MvPolynomial.coeff_C]
    simp [hne0]
  have hq3_coeff (k : Fin n) :
      q3.coeff (Finsupp.single ((k, ⟨0, by omega⟩), true) 2) =
        if k = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ then 1 else 0 :=
    coeff_ksPoly_sq_single_two hn _ k
  have hqstep_coeff (i : Fin (n - 1)) (k : Fin n) :
      (qstep i).coeff (Finsupp.single ((k, ⟨0, by omega⟩), true) 2) =
        if k = ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ then 1 else 0 := by
    rw [MvPolynomial.coeff_sub, coeff_ksPoly_sq_single_two hn,
      coeff_ksPoly_single_two_eq_zero hn, sub_zero]
  have hq1_ne_q3 : q1 ≠ q3 := fun h => by
    have := congrArg (fun p : MvPolynomial (Literal (QVar n)) ℚ =>
      p.coeff (Finsupp.single ((⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, ⟨0, by omega⟩), true) 2)) h
    rw [hq1_coeff, hq3_coeff] at this
    simp at this
  have hq1_ne_step (i : Fin (n - 1)) : q1 ≠ qstep i := fun h => by
    have := congrArg (fun p : MvPolynomial (Literal (QVar n)) ℚ =>
      p.coeff (Finsupp.single ((⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩,
        ⟨0, by omega⟩), true) 2)) h
    rw [hq1_coeff, hqstep_coeff] at this
    simp at this
  have hq3_ne_step (i : Fin (n - 1)) : q3 ≠ qstep i := fun h => by
    have := congrArg (fun p : MvPolynomial (Literal (QVar n)) ℚ =>
      p.coeff (Finsupp.single ((⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩, ⟨0, by omega⟩), true) 2)) h
    rw [hq3_coeff, hqstep_coeff] at this
    have hne : (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ : Fin n) ≠
        ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ := by
      intro heq
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    simp [hne] at this
  have hqstep_inj : Function.Injective qstep := fun i j hij => by
    have := congrArg (fun p : MvPolynomial (Literal (QVar n)) ℚ =>
      p.coeff (Finsupp.single ((⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩,
        ⟨0, by omega⟩), true) 2)) hij
    rw [hqstep_coeff, hqstep_coeff] at this
    simp only [↓reduceIte] at this
    by_contra hne
    have hne' : (⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ : Fin n) ≠
        ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le n 1)⟩ := fun heq =>
      hne (Fin.ext (congrArg (Fin.val (n := n)) heq))
    simp [hne'] at this
  -- Define lifts explicitly on `Q_n`.
  let liftsFn (q : MvPolynomial (Literal (QVar n)) ℚ) : MvPolynomial (Literal (QVar n)) ℚ :=
    if q = q1 then C (2 * ((n : ℚ) + 1))
    else if q = q3 then C (-(b (n - 1)) ^ 2)
    else if h : ∃ i : Fin (n - 1), qstep i = q then C (-(b h.choose.1) ^ 2)
    else 0
  have hlifts_q1 : liftsFn q1 = C (2 * ((n : ℚ) + 1)) := by simp [liftsFn]
  have hlifts_q3 : liftsFn q3 = C (-(b (n - 1)) ^ 2) := by
    simp [liftsFn, hq1_ne_q3.symm]
  have hlifts_step (i : Fin (n - 1)) : liftsFn (qstep i) = C (-(b i.1) ^ 2) := by
    have hex : ∃ j : Fin (n - 1), qstep j = qstep i := ⟨i, rfl⟩
    simp only [liftsFn, (hq1_ne_step i).symm, ↓reduceIte, (hq3_ne_step i).symm,
      dite_eq_left_of_eq_true (eq_true hex)]
    rw [hqstep_inj hex.choose_spec]
  -- Evaluate the sum over `Q_n`.
  have hQ_eq : constraintsQ ℚ n hn =
      insert q1 (insert q3 ((Finset.univ : Finset (Fin (n - 1))).image qstep)) := by
    ext p
    simp [mem_constraintsQ_iff, q1, q3, qstep]
  have hq3_notmem : q3 ∉ (Finset.univ : Finset (Fin (n - 1))).image qstep := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact fun i hi => hq3_ne_step i hi.symm
  have hq1_notmem : q1 ∉ insert q3 ((Finset.univ : Finset (Fin (n - 1))).image qstep) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨hq1_ne_q3, fun i hi => hq1_ne_step i hi.symm⟩
  have hsumQ : ∑ q ∈ constraintsQ ℚ n hn, liftsFn q * q =
      C (2 * ((n : ℚ) + 1)) * q1 + C (-(b (n - 1)) ^ 2) * q3 +
        ∑ i : Fin (n - 1), C (-(b i.1) ^ 2) * qstep i := by
    rw [hQ_eq, Finset.sum_insert hq1_notmem, Finset.sum_insert hq3_notmem,
      Finset.sum_image (fun i _ j _ h => hqstep_inj h), hlifts_q1, hlifts_q3]
    rw [add_assoc]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hlifts_step i]
  -- Evaluate the sum of squares.
  let sqList : List (MvPolynomial (Literal (QVar n)) ℚ) :=
    (List.finRange n).map fun i => 1 - C (b i.1) * ksPoly n i
  have hsqSum : (sqList.map (· ^ 2)).sum =
      ∑ i : Fin n, (1 - C (b i.1) * ksPoly n i) ^ 2 := by
    rw [List.map_map, ← Fin.sum_univ_def]
    rfl
  -- Telescoping identity!
  have htelescope :
      (∑ i : Fin n, (1 - C (b i.1) * ksPoly n i) ^ 2) +
        (C (2 * ((n : ℚ) + 1)) * q1 + C (-(b (n - 1)) ^ 2) * q3 +
          ∑ i : Fin (n - 1), C (-(b i.1) ^ 2) * qstep i) = -1 := by
    have hexpand : ∀ i : Fin n,
        (1 - C (b i.1) * ksPoly n i) ^ 2 =
          1 - C (2 * b i.1) * ksPoly n i + C (b i.1 ^ 2) * (ksPoly n i) ^ 2 := fun i => by
      rw [map_mul, map_ofNat, map_pow]; ring
    simp only [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hlin_split :
        ∑ i : Fin (m + 1), C (2 * b i.1) * ksPoly (m + 1) i =
          C (2 * b 0) * ksPoly (m + 1) ⟨0, Nat.succ_pos m⟩ +
            ∑ i : Fin m, C (2 * b (i.1 + 1)) * ksPoly (m + 1) ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
      rw [Fin.sum_univ_succ]
      rfl
    have hsq_split :
        ∑ i : Fin (m + 1), C (b i.1 ^ 2) * (ksPoly (m + 1) i) ^ 2 =
          (∑ i : Fin m, C (b i.1 ^ 2) * (ksPoly (m + 1) ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ^ 2) +
            C (b m ^ 2) * (ksPoly (m + 1) ⟨m, Nat.lt_succ_self m⟩) ^ 2 := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hstep_expand :
        ∑ i : Fin m, C (-(b i.1) ^ 2) * qstep i =
          -(∑ i : Fin m, C (b i.1 ^ 2) * (ksPoly (m + 1) ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ^ 2) +
            ∑ i : Fin m, C (2 * b (i.1 + 1)) * ksPoly (m + 1) ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb_next : 2 * b (i.1 + 1) = (b i.1) ^ 2 := by
        simp only [b, sosCoeffSeq]
        ring
      simp only [qstep, hb_next, map_neg]
      ring
    rw [hlin_split, hsq_split]
    have hstep_cast : ∑ i : Fin (m + 1 - 1), C (-(b i.1) ^ 2) * qstep i =
        ∑ i : Fin m, C (-(b i.1) ^ 2) * qstep i := rfl
    rw [hstep_cast, hstep_expand]
    have hb0 : 2 * b 0 = 2 * (((m + 1 : ℕ) : ℚ) + 1) := by
      simp [b, sosCoeffSeq]
    simp only [q1, q3, hb0, Nat.add_sub_cancel, Nat.succ_eq_add_one, map_neg, map_mul, map_add,
      map_natCast, map_one, map_ofNat]
    have hhalf : (2 * C ((2 : ℚ)⁻¹) : MvPolynomial (Literal (QVar (m + 1))) ℚ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]; norm_num
    linear_combination (((m + 1 : ℕ) : MvPolynomial (Literal (QVar (m + 1))) ℚ) + 1) * (-hhalf)
  -- Assemble the `SOSRefutation`.
  let π : SOSRefutation (constraintsQ ℚ n hn) :=
    { squares := sqList
      lifts := liftsFn
      boolLifts := fun _ => 0
      compLifts := fun _ => 0
      eq := by
        rw [hsqSum, hsumQ]
        simp only [zero_mul, add_zero, Finset.sum_const_zero]
        exact htelescope.symm }
  refine ⟨π, ?_, ?_⟩
  · -- Degree `≤ 2`
    rw [SOSProof.degreeLe_iff]
    refine ⟨fun r hr => ?_, fun q hq => ?_, fun _ => by simp [π], fun _ => by simp [π]⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
      rw [sq]
      have hdeg1 : (1 - C (b i.1) * ksPoly n i).totalDegree ≤ 1 :=
        (totalDegree_sub _ _).trans (max_le (by simp)
          ((totalDegree_mul _ _).trans
            (by rw [totalDegree_C, zero_add]; exact totalDegree_ksPoly_le n i)))
      exact (totalDegree_mul _ _).trans (Nat.add_le_add hdeg1 hdeg1)
    · have hconst : (π.lifts q).totalDegree ≤ 0 := by
        change (liftsFn q).totalDegree ≤ 0
        dsimp only [liftsFn]
        split_ifs <;> simp only [totalDegree_C, totalDegree_zero, le_refl]
      have hqdeg : q.totalDegree ≤ 2 := by
        rw [hQ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hq
        rcases hq with rfl | rfl | ⟨i, _, rfl⟩
        · exact (totalDegree_sub _ _).trans
            (max_le ((totalDegree_ksPoly_le n _).trans (by omega))
              (by rw [totalDegree_C]; exact Nat.zero_le _))
        · exact totalDegree_ksPoly_sq_le n _
        · exact (totalDegree_sub _ _).trans
            (max_le (totalDegree_ksPoly_sq_le n _) ((totalDegree_ksPoly_le n _).trans (by omega)))
      exact (totalDegree_mul _ _).trans (Nat.add_le_add hconst hqdeg)
  · -- Monomial-size `≤ 200 * n ^ 3`
    rw [SOSProof.monomialSize_eq]
    have h1 : (π.squares.map fun r => r.support.card).sum ≤ n * (2 * n + 2) := by
      change ((sqList.map fun r => r.support.card).sum) ≤ n * (2 * n + 2)
      rw [List.map_map, ← Fin.sum_univ_def]
      simp only [Function.comp_def]
      have hterm1 : ∀ i : Fin n,
          (1 - C (b i.1) * ksPoly n i).support.card ≤ 2 * n + 2 := fun i => by
        have h1c : (1 : MvPolynomial (Literal (QVar n)) ℚ).support.card ≤ 1 := by
          rw [← MvPolynomial.C_1, ← MvPolynomial.monomial_zero']
          exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
        exact ((card_support_sub_le _ _).trans
          (Nat.add_le_add h1c ((card_support_C_mul_le _ _).trans
            (card_support_ksPoly_le n i)))).trans (by omega)
      calc ∑ i : Fin n, (1 - C (b i.1) * ksPoly n i).support.card
          ≤ ∑ _i : Fin n, (2 * n + 2) :=
            Finset.sum_le_sum (f := fun i : Fin n => (1 - C (b i.1) * ksPoly n i).support.card)
              fun i _ => hterm1 i
        _ = n * (2 * n + 2) := by simp
    have h2 : ∑ q ∈ constraintsQ ℚ n hn, ((π.lifts q).support.card + q.support.card) ≤
        (n + 1) * ((2 * n + 1) ^ 2 + (2 * n + 3)) := by
      have hcardQ : (constraintsQ ℚ n hn).card ≤ n + 1 := by
        rw [hQ_eq]
        calc (insert q1 (insert q3 ((Finset.univ : Finset (Fin (n - 1))).image qstep))).card
            ≤ (insert q3 ((Finset.univ : Finset (Fin (n - 1))).image qstep)).card + 1 :=
              Finset.card_insert_le _ _
          _ ≤ ((Finset.univ : Finset (Fin (n - 1))).image qstep).card + 1 + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ (Finset.univ : Finset (Fin (n - 1))).card + 2 :=
              Nat.add_le_add_right Finset.card_image_le 2
          _ = n - 1 + 2 := by simp
          _ = n + 1 := by omega
      have hterm : ∀ q ∈ constraintsQ ℚ n hn,
          (π.lifts q).support.card + q.support.card ≤ (2 * n + 1) ^ 2 + (2 * n + 3) := by
        intro q hq
        have hlift1 : (π.lifts q).support.card ≤ 1 := by
          simp only [π, liftsFn]
          split_ifs
          all_goals
            first
            | (rw [← MvPolynomial.monomial_zero'];
               exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp))
            | simp
        have hqcard : q.support.card ≤ (2 * n + 1) ^ 2 + (2 * n + 2) := by
          rw [hQ_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hq
          rcases hq with rfl | rfl | ⟨i, _, rfl⟩
          · have hC : (C ((2 : ℚ)⁻¹) : MvPolynomial (Literal (QVar n)) ℚ).support.card ≤ 1 := by
              rw [← MvPolynomial.monomial_zero']
              exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
            have hq1_card : q1.support.card ≤ 2 * n + 2 :=
              ((card_support_sub_le _ _).trans
                (Nat.add_le_add (card_support_ksPoly_le n ⟨0, hn⟩) hC)).trans (by omega)
            omega
          · exact (card_support_ksPoly_sq_le n _).trans (Nat.le_add_right _ _)
          · exact (card_support_sub_le _ _).trans
              (Nat.add_le_add (card_support_ksPoly_sq_le n _)
                ((card_support_ksPoly_le n _).trans (by omega)))
        omega
      calc ∑ q ∈ constraintsQ ℚ n hn, ((π.lifts q).support.card + q.support.card)
          ≤ ∑ _q ∈ constraintsQ ℚ n hn, ((2 * n + 1) ^ 2 + (2 * n + 3)) :=
            Finset.sum_le_sum hterm
        _ = (constraintsQ ℚ n hn).card * ((2 * n + 1) ^ 2 + (2 * n + 3)) := by simp
        _ ≤ (n + 1) * ((2 * n + 1) ^ 2 + (2 * n + 3)) :=
            Nat.mul_le_mul_right _ hcardQ
    have h3 : ∑ i : QVar n, ((π.boolLifts i).support.card + (π.compLifts i).support.card +
        (posBoolAxiom i : MvPolynomial (Literal (QVar n)) ℚ).support.card +
        (twinCompAxiom i : MvPolynomial (Literal (QVar n)) ℚ).support.card) ≤ 10 * n ^ 2 := by
      calc _ ≤ ∑ _i : QVar n, 5 := Finset.sum_le_sum fun i _ => by
            have hb : (posBoolAxiom i : MvPolynomial (Literal (QVar n)) ℚ).support.card ≤ 2 := by
              rw [posBoolAxiom_eq, sq]
              have hX : (X (i, true) : MvPolynomial (Literal (QVar n)) ℚ).support.card ≤ 1 := by
                rw [X]
                exact (Finset.card_le_card MvPolynomial.support_monomial_subset).trans (by simp)
              exact (card_support_sub_le _ _).trans
                (Nat.add_le_add ((card_support_X_mul_le _ _).trans hX) hX)
            have hc : (twinCompAxiom i : MvPolynomial (Literal (QVar n)) ℚ).support.card ≤ 3 :=
              PCR.card_support_complementAxiom_le i
            simp only [π, MvPolynomial.support_zero, Finset.card_empty, zero_add]
            omega
        _ = Fintype.card (QVar n) * 5 := by simp
        _ = 10 * n ^ 2 := by rw [card_QVar]; ring
    have hfinal : n * (2 * n + 2) + (n + 1) * ((2 * n + 1) ^ 2 + (2 * n + 3)) + 10 * n ^ 2 ≤
        200 * n ^ 3 := by
      nlinarith
    omega

/-- **Lemma 3** (`ArXiv_Version.tex:381-391`): There is an SOS refutation of `Q_n` (over `ℝ`) of
degree `2` and monomial-size `poly(n)` (explicitly at most `200 * n ^ 3` for all `n ≥ 1`). -/
theorem exists_sosRefutation_constraintsQ_degree_two_poly_size :
    ∃ C k : ℕ, ∀ (n : ℕ) (hn : 0 < n),
      ∃ π : SOSRefutation (constraintsQ ℝ n hn),
        π.DegreeLe 2 ∧ π.monomialSize ≤ C * n ^ k := by
  obtain ⟨C, k, hrat⟩ := exists_sosRefutation_constraintsQ_rat_degree_two_poly_size
  refine ⟨C, k, fun n hn => ?_⟩
  obtain ⟨π, hdeg, hsize⟩ := hrat n hn
  let πR0 : SOSProof (SOSProof.imageToRealPoly (constraintsQ ℚ n hn)) (toRealPoly (-1)) :=
    π.toReal
  have hQ : SOSProof.imageToRealPoly (constraintsQ ℚ n hn) = constraintsQ ℝ n hn :=
    image_toRealPoly_constraintsQ hn
  have hneg1 : toRealPoly (-1 : MvPolynomial (Literal (QVar n)) ℚ) = -1 := by
    simp [toRealPoly_eq]
  let πR : SOSRefutation (constraintsQ ℝ n hn) :=
    { squares := πR0.squares
      lifts := πR0.lifts
      boolLifts := πR0.boolLifts
      compLifts := πR0.compLifts
      eq := by
        have heq := πR0.eq
        have hsum : ∑ q ∈ SOSProof.imageToRealPoly (constraintsQ ℚ n hn), πR0.lifts q * q =
            ∑ q ∈ constraintsQ ℝ n hn, πR0.lifts q * q :=
          Finset.sum_congr hQ fun _ _ => rfl
        rw [hsum] at heq
        exact hneg1.symm.trans heq }
  rw [SOSProof.degreeLe_iff] at hdeg
  refine ⟨πR, ?_, ?_⟩
  · rw [SOSProof.degreeLe_iff]
    refine ⟨fun r hr => ?_, fun q hq => ?_, fun i => ?_, fun i => ?_⟩
    · change r ∈ π.toReal.squares at hr
      rw [SOSProof.toReal_squares] at hr
      obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
      rw [← map_pow, totalDegree_toRealPoly]
      exact hdeg.1 r₀ hr₀
    · rw [← hQ, SOSProof.mem_imageToRealPoly] at hq
      obtain ⟨q₀, hq₀, rfl⟩ := hq
      change (π.toReal.lifts (toRealPoly q₀) * toRealPoly q₀).totalDegree ≤ 2
      rw [SOSProof.toReal_lifts_apply π hq₀, ← map_mul, totalDegree_toRealPoly]
      exact hdeg.2.1 q₀ hq₀
    · have hbool : (posBoolAxiom i : MvPolynomial (Literal (QVar n)) ℝ) =
          toRealPoly (posBoolAxiom i) := by
        simp [toRealPoly_eq, posBoolAxiom_eq]
      change (π.toReal.boolLifts i * posBoolAxiom i).totalDegree ≤ 2
      rw [SOSProof.toReal_boolLifts, hbool, ← map_mul, totalDegree_toRealPoly]
      exact hdeg.2.2.1 i
    · have hcomp : (twinCompAxiom i : MvPolynomial (Literal (QVar n)) ℝ) =
          toRealPoly (twinCompAxiom i) := by
        simp [toRealPoly_eq, twinCompAxiom_eq]
      change (π.toReal.compLifts i * twinCompAxiom i).totalDegree ≤ 2
      rw [SOSProof.toReal_compLifts, hcomp, ← map_mul, totalDegree_toRealPoly]
      exact hdeg.2.2.2 i
  · have hms : πR.monomialSize = π.toReal.monomialSize := by
      rw [SOSProof.monomialSize_eq, SOSProof.monomialSize_eq]
      congr 1; congr 1
      exact Finset.sum_congr hQ.symm fun _ _ => rfl
    rw [hms, SOSProof.toReal_monomialSize]
    exact hsize

end Papers.arxiv_2105_07525
