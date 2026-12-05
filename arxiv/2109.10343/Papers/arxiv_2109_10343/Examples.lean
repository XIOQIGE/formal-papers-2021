module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajal Kumar Mukherjee and Sanjay Mukherjee,
   "Generalized Larcombe-Fenessey invariants of matrix powers", arXiv:2109.10343,
   https://arxiv.org/abs/2109.10343 (DOI 10.1080/03081087.2022.2036087). Original paper copyright
   (c) 2021 Sajal Kumar Mukherjee and Sanjay Mukherjee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2109_10343.MainTheorems

/-!
# Section 1 Examples: Bordered Symmetric and Two-Hub Matrices

This module formalizes the two infinite families of structured matrices presented in Section 1 of
Mukherjee and Mukherjee (`arXiv:2109.10343`), proving the generalized Larcombe–Fennessey
matrix-power identity both unconditionally over arbitrary commutative semirings (including zero
entries) and, in the nondegenerate integral-domain regime, directly via
`larcombeFennessey_of_triangleCondition` and an explicit cycle `ℤ`-basis
`twoHubMatrixHomologyBasis` of `H₁(D(M)^; ℤ)` via `larcombeFennessey_of_cycleBasis`.

## Main declarations

* `Papers.arxiv_2109_10343.borderedSymmetricMatrix`,
  `Papers.arxiv_2109_10343.borderedSymmetricMatrix_triangleCondition`,
  `Papers.arxiv_2109_10343.borderedSymmetricMatrix_larcombeFennessey_of_ne_zero`,
  `Papers.arxiv_2109_10343.borderedSymmetricMatrix_larcombeFennessey`: Section 1 Example 1.
* `Papers.arxiv_2109_10343.twoHubMatrix`, `Papers.arxiv_2109_10343.twoHubTriangleList`,
  `Papers.arxiv_2109_10343.twoHubMatrixHomologyBasis`,
  `Papers.arxiv_2109_10343.twoHubMatrixHomologyBasis_apply`,
  `Papers.arxiv_2109_10343.twoHubMatrix_larcombeFennessey_via_cycleBasis`,
  `Papers.arxiv_2109_10343.twoHubMatrix_larcombeFennessey`: Section 1 Example 2.

## Source correspondence

* `main.tex` (`arXiv:2109.10343`):
  - Section 1 (lines 52–71): `borderedSymmetricMatrix`,
    `borderedSymmetricMatrix_triangleCondition`,
    `borderedSymmetricMatrix_larcombeFennessey_of_ne_zero`,
    `borderedSymmetricMatrix_larcombeFennessey`, `twoHubMatrix`, `twoHubTriangleList`,
    `twoHubMatrixHomologyBasis`, `twoHubMatrix_larcombeFennessey_via_cycleBasis`,
    `twoHubMatrix_larcombeFennessey`.
-/

namespace Papers.arxiv_2109_10343

open AbstractSimplicialComplex TauCeti

public section

/-! ### 1. Off-Diagonal Rank-One Factor Reduction -/

section OffDiagFactor

private lemma sum_sub_fin {m : ℕ} (g : Fin (m + 1) → ℤ) :
    (∑ t : Fin m, (g t.castSucc - g t.succ)) = g 0 - g (Fin.last m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h1 := ih (fun i : Fin (m + 1) ↦ g i.castSucc)
    simp_rw [Fin.castSucc_succ] at h1
    rw [h1, Fin.castSucc_zero, Fin.succ_last]
    abel

private lemma pow_apply_eq_sum_tuple {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (A : Matrix V V R) (m : ℕ) (u v : V) :
    (A ^ m) u v =
      ∑ f : { f : Fin (m + 1) → V // f 0 = u ∧ f (Fin.last m) = v },
        ∏ t : Fin m, A (f.1 t.castSucc) (f.1 t.succ) := by
  induction m generalizing u v with
  | zero =>
    rw [pow_zero]
    by_cases huv : u = v
    · subst huv
      let f₀ : { f : Fin 1 → V // f 0 = u ∧ f (Fin.last 0) = u } := ⟨fun _ ↦ u, rfl, rfl⟩
      rw [Matrix.one_apply_eq, Finset.sum_eq_single f₀]
      · simp
      · intro f _ hf
        exact absurd (Subtype.ext (funext fun i ↦ by fin_cases i; exact f.2.1)) hf
      · intro h; exact absurd (Finset.mem_univ f₀) h
    · rw [Matrix.one_apply_ne huv]; symm
      exact Finset.sum_eq_zero fun f _ ↦ absurd (f.2.1.symm.trans f.2.2) huv
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    let e : (Σ w : V, { f : Fin (m + 1) → V // f 0 = u ∧ f (Fin.last m) = w }) ≃
        { g : Fin (m + 2) → V // g 0 = u ∧ g (Fin.last (m + 1)) = v } :=
      { toFun := fun ⟨_, f⟩ ↦ ⟨Fin.snoc f.1 v, by simp [f.2.1], by simp⟩
        invFun := fun g ↦
          ⟨g.1 (Fin.last m).castSucc, ⟨Fin.init g.1, by simp [Fin.init, g.2.1], rfl⟩⟩
        left_inv := fun ⟨w, ⟨f, h0, hlast⟩⟩ ↦ by
          subst hlast
          refine Sigma.ext (by simp) ?_
          exact (Subtype.heq_iff_coe_eq fun _ ↦ by simp).mpr (by simp)
        right_inv := fun ⟨g, h0, hlast⟩ ↦ by
          apply Subtype.ext; dsimp only; rw [← hlast, Fin.snoc_init_self] }
    rw [← Fintype.sum_sigma (f := fun p : Σ w : V,
      { f : Fin (m + 1) → V // f 0 = u ∧ f (Fin.last m) = w } ↦
        (∏ t : Fin m, A (p.2.1 t.castSucc) (p.2.1 t.succ)) * A p.1 v)]
    refine Fintype.sum_equiv e _ _ fun ⟨w, f⟩ ↦ ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.succ_last, Fin.snoc_last, f.2.2]

private lemma prod_ite_eq_pow_card {V J R : Type*} [Fintype V] [Fintype J] [DecidableEq V]
    [CommSemiring R] (src tgt : J → V) (g : V → R) :
    (∏ p : J, if src p = tgt p then 1 else g (src p)) =
      ∏ v : V, g v ^ (Finset.univ.filter fun p : J ↦ src p = v ∧ tgt p ≠ v).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := src) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ.filter fun p : J ↦ src p = v)
      (p := fun p : J ↦ tgt p ≠ v)]
  have h1 : (Finset.univ.filter fun p : J ↦ src p = v).filter (fun p : J ↦ tgt p ≠ v) =
      Finset.univ.filter fun p : J ↦ src p = v ∧ tgt p ≠ v := by ext p; simp [Finset.mem_filter]
  have h2 : (∏ p ∈ (Finset.univ.filter fun p : J ↦ src p = v).filter (fun p : J ↦ ¬ tgt p ≠ v),
      if src p = tgt p then 1 else g (src p)) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp; simp [hp.1, hp.2]
  rw [h2, mul_one, h1]
  trans ∏ _p ∈ Finset.univ.filter (fun p : J ↦ src p = v ∧ tgt p ≠ v), g v
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; simp [hp.1, hp.2.symm]
  · simp

private lemma larcombeFennessey_of_offDiag_factor {V R : Type*} [Fintype V] [DecidableEq V]
    [CommSemiring R] (A : Matrix V V R) (α β : V → R) (S : V → V → R)
    (hS : ∀ i j, S i j = S j i) (hA : ∀ i j, i ≠ j → A i j = α i * β j * S i j)
    (k : ℕ) (m : Fin k → ℕ) (idx : Fin k → V) :
    ∏ r : Fin k, (A ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (A ^ (m r)) (idx (finRotate k r)) (idx r) := by
  simp_rw [pow_apply_eq_sum_tuple, Fintype.prod_sum]
  let Φ : (∀ r : Fin k, { f : Fin (m r + 1) → V // f 0 = idx r ∧ f (Fin.last (m r)) =
        idx (finRotate k r) }) ≃
      (∀ r : Fin k, { f : Fin (m r + 1) → V // f 0 = idx (finRotate k r) ∧ f (Fin.last (m r)) =
        idx r }) :=
    { toFun := fun F r ↦ ⟨fun t ↦ (F r).1 t.rev, by simp [(F r).2.2], by simp [(F r).2.1]⟩
      invFun := fun G r ↦ ⟨fun t ↦ (G r).1 t.rev, by simp [(G r).2.2], by simp [(G r).2.1]⟩
      left_inv := fun F ↦ funext fun r ↦ Subtype.ext (funext fun t ↦ by simp)
      right_inv := fun G ↦ funext fun r ↦ Subtype.ext (funext fun t ↦ by simp) }
  refine Fintype.sum_equiv Φ _ _ fun F ↦ ?_
  have hrev_prod : ∀ r : Fin k,
      (∏ t : Fin (m r), A ((Φ F r).1 t.castSucc) ((Φ F r).1 t.succ)) =
        ∏ t : Fin (m r), A ((F r).1 t.succ) ((F r).1 t.castSucc) := fun r ↦ by
    rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    dsimp only [Φ, Equiv.coe_fn_mk]
    rw [Fin.revPerm_apply, Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev]
  simp_rw [hrev_prod]
  let J := Σ r : Fin k, Fin (m r)
  let src : J → V := fun p ↦ (F p.1).1 p.2.castSucc
  let tgt : J → V := fun p ↦ (F p.1).1 p.2.succ
  rw [← Fintype.prod_sigma (f := fun p : J ↦ A (src p) (tgt p)),
    ← Fintype.prod_sigma (f := fun p : J ↦ A (tgt p) (src p))]
  have hbal : ∀ v : V,
      (Finset.univ.filter fun p : J ↦ src p = v ∧ tgt p ≠ v).card =
        (Finset.univ.filter fun p : J ↦ tgt p = v ∧ src p ≠ v).card := fun v ↦ by
    have hdiff : ((Finset.univ.filter fun p : J ↦ src p = v ∧ tgt p ≠ v).card : ℤ) -
        ((Finset.univ.filter fun p : J ↦ tgt p = v ∧ src p ≠ v).card : ℤ) =
        ∑ p : J, ((if src p = v then (1 : ℤ) else 0) - (if tgt p = v then 1 else 0)) := by
      have hsub : ∀ p : J,
          ((if src p = v then (1 : ℤ) else 0) - (if tgt p = v then 1 else 0)) =
            (if src p = v ∧ tgt p ≠ v then (1 : ℤ) else 0) -
              (if tgt p = v ∧ src p ≠ v then 1 else 0) := fun p ↦ by
        by_cases hs : src p = v <;> by_cases ht : tgt p = v <;> simp [hs, ht]
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_boole]
    have hsum0 :
        (∑ p : J, ((if src p = v then (1 : ℤ) else 0) - (if tgt p = v then 1 else 0))) = 0 := by
      rw [Fintype.sum_sigma]
      have htele : ∀ r : Fin k,
          (∑ t : Fin (m r), ((if (F r).1 t.castSucc = v then (1 : ℤ) else 0) -
              (if (F r).1 t.succ = v then 1 else 0))) =
            (if idx r = v then (1 : ℤ) else 0) - (if idx (finRotate k r) = v then 1 else 0) :=
        fun r ↦ by
          rw [sum_sub_fin (fun t ↦ if (F r).1 t = v then (1 : ℤ) else 0), (F r).2.1, (F r).2.2]
      simp_rw [src, tgt, htele, Finset.sum_sub_distrib]
      rw [Equiv.sum_comp (finRotate k) (fun r ↦ if idx r = v then (1 : ℤ) else 0), sub_self]
    omega
  have hswap : ∀ g : V → R,
      (∏ p : J, if src p = tgt p then 1 else g (src p)) =
        ∏ p : J, if src p = tgt p then 1 else g (tgt p) := fun g ↦ by
    rw [prod_ite_eq_pow_card src tgt g]
    have hr := prod_ite_eq_pow_card tgt src g
    have hlhs : (∏ p : J, if src p = tgt p then 1 else g (tgt p)) =
        ∏ p : J, if tgt p = src p then 1 else g (tgt p) :=
      Finset.prod_congr rfl fun p _ ↦ by by_cases h : src p = tgt p <;> simp [h, eq_comm]
    rw [hlhs, hr]
    exact Finset.prod_congr rfl fun v _ ↦ by rw [hbal v]
  have h1 : (∏ p : J, A (src p) (tgt p)) =
      (∏ p : J, if src p = tgt p then 1 else α (src p)) *
        (∏ p : J, if src p = tgt p then 1 else β (tgt p)) *
        (∏ p : J, if src p = tgt p then A (src p) (src p) else S (src p) (tgt p)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by by_cases h : src p = tgt p <;> simp [h, hA]
  have h2 : (∏ p : J, A (tgt p) (src p)) =
      (∏ p : J, if src p = tgt p then 1 else α (tgt p)) *
        (∏ p : J, if src p = tgt p then 1 else β (src p)) *
        (∏ p : J, if src p = tgt p then A (src p) (src p) else S (src p) (tgt p)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦ by
      by_cases h : src p = tgt p
      · simp [h]
      · simp [h, hA (tgt p) (src p) (Ne.symm h), hS (tgt p) (src p)]
  change (∏ p : J, A (src p) (tgt p)) = ∏ p : J, A (tgt p) (src p)
  rw [h1, h2, hswap α, hswap β]

end OffDiagFactor

/-! ### 2. Example 1: Bordered Symmetric Matrix -/

section ExampleOne

/-- Bordered symmetric `n × n` matrix (Example 1): off-diagonal row `0` entries equal `b`,
off-diagonal column `0` entries equal `c`, top-left entry is `a 0 0`, and the bottom-right block
`(0 < i.1, 0 < j.1)` is symmetrized as `a (min i j) (max i j)`. -/
def borderedSymmetricMatrix {n : ℕ} {R : Type*} (b c : R) (a : Fin n → Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 0 then a i j
    else if i.1 = 0 then b
    else if j.1 = 0 then c
    else if i ≤ j then a i j else a j i

/-- Definitional formula for `borderedSymmetricMatrix`. -/
lemma borderedSymmetricMatrix_def {n : ℕ} {R : Type*} (b c : R) (a : Fin n → Fin n → R) :
    borderedSymmetricMatrix b c a =
      Matrix.of fun i j ↦
        if i.1 = 0 ∧ j.1 = 0 then a i j
        else if i.1 = 0 then b
        else if j.1 = 0 then c
        else if i ≤ j then a i j else a j i := by
  rfl

private lemma borderedSymmetricMatrix_symm_of_pos {n : ℕ} {R : Type*} (b c : R)
    (a : Fin n → Fin n → R) {i j : Fin n} (hi : 0 < i.1) (hj : 0 < j.1) :
    borderedSymmetricMatrix b c a i j = borderedSymmetricMatrix b c a j i := by
  rw [borderedSymmetricMatrix_def, Matrix.of_apply, Matrix.of_apply]
  simp only [hi.ne', hj.ne', false_and, ↓reduceIte]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · simp [hlt.le, hlt.not_ge]
  · simp
  · simp [hgt.le, hgt.not_ge]

/-- Every bordered symmetric matrix satisfies the elementary triangle balance condition over any
commutative semiring `R`. -/
theorem borderedSymmetricMatrix_triangleCondition {n : ℕ} {R : Type*} [CommSemiring R] (b c : R)
    (a : Fin n → Fin n → R) (i j : Fin n) (hij : i < j) (hjn : j.1 + 1 < n) :
    borderedSymmetricMatrix b c a i j * borderedSymmetricMatrix b c a j ⟨j.1 + 1, hjn⟩ *
        borderedSymmetricMatrix b c a ⟨j.1 + 1, hjn⟩ i =
      borderedSymmetricMatrix b c a j i * borderedSymmetricMatrix b c a ⟨j.1 + 1, hjn⟩ j *
        borderedSymmetricMatrix b c a i ⟨j.1 + 1, hjn⟩ := by
  have hj_pos : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le i.1) hij
  have hk_pos : 0 < (⟨j.1 + 1, hjn⟩ : Fin n).1 := Nat.succ_pos j.1
  have hjk := borderedSymmetricMatrix_symm_of_pos b c a hj_pos hk_pos
  by_cases hi0 : i.1 = 0
  · simp only [borderedSymmetricMatrix_def, Matrix.of_apply, hi0, hj_pos.ne', and_false, false_and,
      ↓reduceIte, Nat.succ_ne_zero]
    rw [show (if j ≤ ⟨j.1 + 1, hjn⟩ then a j ⟨j.1 + 1, hjn⟩ else a ⟨j.1 + 1, hjn⟩ j) =
        if ⟨j.1 + 1, hjn⟩ ≤ j then a ⟨j.1 + 1, hjn⟩ j else a j ⟨j.1 + 1, hjn⟩ by
      simpa [borderedSymmetricMatrix_def, hj_pos.ne'] using hjk]
    ac_rfl
  · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    rw [borderedSymmetricMatrix_symm_of_pos b c a hi_pos hj_pos, hjk,
      borderedSymmetricMatrix_symm_of_pos b c a hk_pos hi_pos]

/-- Over an integral domain `R`, a bordered symmetric matrix with nonzero `b`, `c`, and off-diagonal
bottom-right entries satisfies the generalized Larcombe–Fennessey identity directly via
`larcombeFennessey_of_triangleCondition`. -/
theorem borderedSymmetricMatrix_larcombeFennessey_of_ne_zero {n : ℕ} {R : Type*} [CommRing R]
    [IsDomain R] {b c : R} {a : Fin n → Fin n → R} (hb : b ≠ 0) (hc : c ≠ 0)
    (ha : ∀ i j : Fin n, 0 < i.1 → 0 < j.1 → i < j → a i j ≠ 0) (k : ℕ) (m : Fin k → ℕ)
    (idx : Fin k → Fin n) :
    ∏ r : Fin k, (borderedSymmetricMatrix b c a ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (borderedSymmetricMatrix b c a ^ (m r)) (idx (finRotate k r)) (idx r) := by
  refine larcombeFennessey_of_triangleCondition (borderedSymmetricMatrix b c a) ?_
    (borderedSymmetricMatrix_triangleCondition b c a) k m idx
  intro i j hij
  rw [borderedSymmetricMatrix_def, Matrix.of_apply]
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
  · exact absurd (Fin.ext (hi0.trans hj0.symm)) hij
  · simp [hi0, hj0, hb]
  · simp [hi0, hj0, hc]
  · simp only [hi0, hj0, false_and, ↓reduceIte]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · simp only [hlt.le, ↓reduceIte]
      exact ha i j (Nat.pos_of_ne_zero hi0) (Nat.pos_of_ne_zero hj0) hlt
    · simp only [hgt.not_ge, ↓reduceIte]
      exact ha j i (Nat.pos_of_ne_zero hj0) (Nat.pos_of_ne_zero hi0) hgt

/-- Every bordered symmetric matrix over any commutative semiring `R` satisfies the generalized
Larcombe–Fennessey identity for all entries (including zero entries). -/
theorem borderedSymmetricMatrix_larcombeFennessey {n : ℕ} {R : Type*} [CommSemiring R] (b c : R)
    (a : Fin n → Fin n → R) (k : ℕ) (m : Fin k → ℕ) (idx : Fin k → Fin n) :
    ∏ r : Fin k, (borderedSymmetricMatrix b c a ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k, (borderedSymmetricMatrix b c a ^ (m r)) (idx (finRotate k r)) (idx r) := by
  refine larcombeFennessey_of_offDiag_factor (borderedSymmetricMatrix b c a)
    (fun i ↦ if i.1 = 0 then b else 1) (fun j ↦ if j.1 = 0 then c else 1)
    (fun i j ↦ if i.1 = 0 ∨ j.1 = 0 then 1 else if i ≤ j then a i j else a j i)
    (fun i j ↦ ?_) (fun i j hij ↦ ?_) k m idx
  · by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0 <;> simp only [hi, hj, or_self, or_true,
      true_or, ↓reduceIte]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt.le, hlt.not_ge]
    · simp
    · simp [hgt.le, hgt.not_ge]
  · rw [borderedSymmetricMatrix_def, Matrix.of_apply]
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · exact absurd (Fin.ext (hi.trans hj.symm)) hij
    · simp [hi, hj]
    · simp [hi, hj]
    · simp [hi, hj]

end ExampleOne

/-! ### 3. Example 2: Two-Hub Matrix and Explicit Homology Basis -/

section ExampleTwo

/-- Two-hub `n × n` matrix (Example 2): diagonal entries are `diag i`, off-diagonal entries
connecting hubs `{0, n - 1}` equal `corner`, entries from either hub to an interior vertex `j`
(`1 ≤ j < n - 1`) equal `topRow j`, entries from an interior vertex `i` to either hub equal
`colFirst i`, and all off-diagonal entries between distinct interior vertices are `0`. -/
def twoHubMatrix {n : ℕ} {R : Type*} [Zero R] (diag topRow colFirst : Fin n → R) (corner : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i = j then diag i
    else if (i.1 = 0 ∨ i.1 + 1 = n) ∧ (j.1 = 0 ∨ j.1 + 1 = n) then corner
    else if i.1 = 0 ∨ i.1 + 1 = n then topRow j
    else if j.1 = 0 ∨ j.1 + 1 = n then colFirst i
    else 0

/-- Definitional formula for `twoHubMatrix`. -/
lemma twoHubMatrix_def {n : ℕ} {R : Type*} [Zero R] (diag topRow colFirst : Fin n → R)
    (corner : R) :
    twoHubMatrix diag topRow colFirst corner =
      Matrix.of fun i j ↦
        if i = j then diag i
        else if (i.1 = 0 ∨ i.1 + 1 = n) ∧ (j.1 = 0 ∨ j.1 + 1 = n) then corner
        else if i.1 = 0 ∨ i.1 + 1 = n then topRow j
        else if j.1 = 0 ∨ j.1 + 1 = n then colFirst i
        else 0 := by
  rfl

/-- Every two-hub matrix over any commutative semiring `R` satisfies the generalized
Larcombe–Fennessey identity for all entries (including zero entries). -/
theorem twoHubMatrix_larcombeFennessey {n : ℕ} {R : Type*} [CommSemiring R]
    (diag topRow colFirst : Fin n → R) (corner : R) (k : ℕ) (m : Fin k → ℕ)
    (idx : Fin k → Fin n) :
    ∏ r : Fin k, (twoHubMatrix diag topRow colFirst corner ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k,
        (twoHubMatrix diag topRow colFirst corner ^ (m r)) (idx (finRotate k r)) (idx r) := by
  refine larcombeFennessey_of_offDiag_factor (twoHubMatrix diag topRow colFirst corner)
    (fun i ↦ if i.1 = 0 ∨ i.1 + 1 = n then 1 else colFirst i)
    (fun j ↦ if j.1 = 0 ∨ j.1 + 1 = n then 1 else topRow j)
    (fun i j ↦
      if (i.1 = 0 ∨ i.1 + 1 = n) ∧ (j.1 = 0 ∨ j.1 + 1 = n) then corner
      else if (i.1 = 0 ∨ i.1 + 1 = n) ∨ (j.1 = 0 ∨ j.1 + 1 = n) then 1 else 0)
    (fun i j ↦ by by_cases hi : i.1 = 0 ∨ i.1 + 1 = n <;> by_cases hj : j.1 = 0 ∨ j.1 + 1 = n <;>
      simp [hi, hj])
    (fun i j hij ↦ by
      rw [twoHubMatrix_def, Matrix.of_apply]
      by_cases hi : i.1 = 0 ∨ i.1 + 1 = n <;> by_cases hj : j.1 = 0 ∨ j.1 + 1 = n <;>
        simp [hij, hi, hj])
    k m idx

/-- Vertex list `[0, j, n - 1]` of the `j`-th triangle in a two-hub matrix of size `n ≥ 3`. -/
def twoHubTriangleList {n : ℕ} (hn : 3 ≤ n) (j : { j : Fin n // 0 < j.1 ∧ j.1 + 1 < n }) :
    List (Fin n) :=
  [⟨0, by omega⟩, j.1, ⟨n - 1, by omega⟩]

/-- Definitional formula for `twoHubTriangleList`. -/
lemma twoHubTriangleList_def {n : ℕ} (hn : 3 ≤ n)
    (j : { j : Fin n // 0 < j.1 ∧ j.1 + 1 < n }) :
    twoHubTriangleList hn j = [⟨0, by omega⟩, j.1, ⟨n - 1, by omega⟩] := by
  rfl

private lemma twoHubMatrix_isDirectedCycle {n : ℕ} {R : Type*} [Zero R]
    (diag topRow colFirst : Fin n → R) (corner : R) (hn : 3 ≤ n)
    (hcorner : corner ≠ 0)
    (htop : ∀ j : Fin n, 0 < j.1 → j.1 + 1 < n → topRow j ≠ 0)
    (hcol : ∀ j : Fin n, 0 < j.1 → j.1 + 1 < n → colFirst j ≠ 0)
    (j : { j : Fin n // 0 < j.1 ∧ j.1 + 1 < n }) :
    (supportDigraph (twoHubMatrix diag topRow colFirst corner)).IsDirectedCycle
        (twoHubTriangleList hn j) ∧
      3 ≤ (twoHubTriangleList hn j).length := by
  have hj_lt : j.1.1 < n - 1 := by have := j.2.2; omega
  have hj0 : (⟨0, by omega⟩ : Fin n) ≠ j.1 := Fin.ne_of_lt (Fin.mk_lt_mk.mpr j.2.1)
  have hjn : j.1 ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_lt (Fin.mk_lt_mk.mpr hj_lt)
  have h0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
    Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))
  have hj_nhub : ¬ (j.1.1 = 0 ∨ j.1.1 + 1 = n) := by have := j.2.1; have := j.2.2; omega
  have hlast : (⟨n - 1, by omega⟩ : Fin n).1 = 0 ∨ (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n :=
    Or.inr (by change n - 1 + 1 = n; omega)
  have ha0j : (supportDigraph (twoHubMatrix diag topRow colFirst corner)).Adj ⟨0, by omega⟩ j.1 :=
    by simpa [supportDigraph_adj, twoHubMatrix_def, hj0, hj_nhub] using htop j.1 j.2.1 j.2.2
  have hajn : (supportDigraph (twoHubMatrix diag topRow colFirst corner)).Adj
      j.1 ⟨n - 1, by omega⟩ := by
    simpa [supportDigraph_adj, twoHubMatrix_def, hjn, hj_nhub, hlast] using hcol j.1 j.2.1 j.2.2
  have han0 : (supportDigraph (twoHubMatrix diag topRow colFirst corner)).Adj
      ⟨n - 1, by omega⟩ ⟨0, by omega⟩ := by
    simpa [supportDigraph_adj, twoHubMatrix_def, Ne.symm h0n, hlast] using hcorner
  refine ⟨⟨by simp [twoHubTriangleList_def], by simp [twoHubTriangleList_def, hj0, h0n, hjn],
    ?_, han0⟩, by simp [twoHubTriangleList_def]⟩
  rw [twoHubTriangleList_def, List.isChain_cons_cons, List.isChain_cons_cons]
  exact ⟨ha0j, hajn, List.isChain_singleton _⟩

private lemma twoHub_simpleGraph_adj_iff {n : ℕ} {R : Type*} [Zero R]
    (diag topRow colFirst : Fin n → R) (corner : R) (hn : 3 ≤ n)
    (hcorner : corner ≠ 0)
    (htop : ∀ j : Fin n, 0 < j.1 → j.1 + 1 < n → topRow j ≠ 0)
    (hcol : ∀ j : Fin n, 0 < j.1 → j.1 + 1 < n → colFirst j ≠ 0)
    (u v : Fin n) :
    (supportDigraph (twoHubMatrix diag topRow colFirst corner)).toSimpleGraphInclusive.Adj u v ↔
      u ≠ v ∧ ((u.1 = 0 ∨ u.1 + 1 = n) ∨ (v.1 = 0 ∨ v.1 + 1 = n)) := by
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, supportDigraph_adj,
    supportDigraph_adj]
  refine and_congr_right fun huv ↦ ?_
  by_cases hu : u.1 = 0 ∨ u.1 + 1 = n <;> by_cases hv : v.1 = 0 ∨ v.1 + 1 = n
  · simp [twoHubMatrix_def, huv, hu, hv, hcorner]
  · have hv' : 0 < v.1 ∧ v.1 + 1 < n := by omega
    simp [twoHubMatrix_def, huv, hu, hv, htop v hv'.1 hv'.2]
  · have hu' : 0 < u.1 ∧ u.1 + 1 < n := by omega
    simp [twoHubMatrix_def, huv, hu, hv, hcol u hu'.1 hu'.2]
  · simp [twoHubMatrix_def, huv, Ne.symm huv, hu, hv]

private lemma apply_eq_zero_of_unique_cell_at_vertex {V : Type*} [LinearOrder V]
    (G : SimpleGraph V) {w : OrderedSimplicialChain (graphSimplicialComplex G) ℤ 1}
    (hw : OrderedSimplicialChain.boundary ℤ 0 w = 0)
    (c₀ : (graphSimplicialComplex G).RealizationCell 1) (x : V) (hx : x ∈ c₀.1.1)
    (huniq : ∀ c ∈ w.support, x ∈ c.1.1 → c = c₀) : w c₀ = 0 := by
  by_contra hne
  have hc₀_supp : c₀ ∈ w.support := Finsupp.mem_support_iff.mpr hne
  have hzero : OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0 w
      (RealizationCell.vertex (graphSimplicialComplex G) x) = 0 := by
    rw [hw, Finsupp.coe_zero, Pi.zero_apply]
  have hsum : OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0 w
      (RealizationCell.vertex (graphSimplicialComplex G) x) =
      ∑ c ∈ w.support, w c * OrderedSimplicialChain.boundaryCell ℤ c
        (RealizationCell.vertex (graphSimplicialComplex G) x) := by
    conv_lhs => rw [← w.sum_single]
    simp only [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [show Finsupp.single c (w c) = w c • Finsupp.single c (1 : ℤ) by simp, map_smul,
      OrderedSimplicialChain.boundary_single_one, Finsupp.smul_apply, smul_eq_mul]
  rw [hsum, Finset.sum_eq_single c₀] at hzero
  · have hsub : (RealizationCell.vertex (graphSimplicialComplex G) x).1.1 ⊆ c₀.1.1 := by
      rw [RealizationCell.vertex_val, Finset.singleton_subset_iff]; exact hx
    exact mul_ne_zero hne
      ((OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff ℤ c₀ _).mpr hsub) hzero
  · intro c hc hne_c
    have hnot : ¬ (RealizationCell.vertex (graphSimplicialComplex G) x).1.1 ⊆ c.1.1 := by
      rw [RealizationCell.vertex_val, Finset.singleton_subset_iff]
      exact fun hmem ↦ hne_c (huniq c hc hmem)
    rw [OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℤ c _ hnot, mul_zero]
  · intro habs; exact absurd hc₀_supp habs

private lemma cell_val_eq_pair {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    (c : (graphSimplicialComplex G).RealizationCell 1) :
    c.1.1 = {c.vertexEmbedding 0, c.vertexEmbedding 1} ∧
      c.vertexEmbedding 0 < c.vertexEmbedding 1 ∧
      G.Adj (c.vertexEmbedding 0) (c.vertexEmbedding 1) := by
  have hlt : c.vertexEmbedding 0 < c.vertexEmbedding 1 :=
    c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  refine ⟨?_, hlt, (mem_graphSimplicialComplex_iff.mp c.1.2).2.1
    (c.vertexEmbedding_mem 0) (c.vertexEmbedding_mem 1) hlt.ne⟩
  rw [← c.image_vertexEmbedding]
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
    fun h ↦ h.elim (fun h ↦ ⟨0, h.symm⟩) (fun h ↦ ⟨1, h.symm⟩)⟩

private lemma exists_other_vertex_of_mem_cell {V : Type*} [LinearOrder V] {G : SimpleGraph V}
    {c : (graphSimplicialComplex G).RealizationCell 1} {u : V} (hu : u ∈ c.1.1) :
    ∃ v : V, c.1.1 = {u, v} ∧ G.Adj u v := by
  obtain ⟨hpair, _, hadj⟩ := cell_val_eq_pair c
  rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨c.vertexEmbedding 1, hpair, hadj⟩
  · exact ⟨c.vertexEmbedding 0, by rw [hpair, Finset.pair_comm], hadj.symm⟩

/-- For `n ≥ 3` and nonzero `corner`, `topRow`, and `colFirst` on interior indices, the triangles
`[0, j, n - 1]` (`0 < j < n - 1`) form a `ℤ`-basis of `H₁(D(M)^; ℤ)` for the two-hub matrix
`M = twoHubMatrix diag topRow colFirst corner`. -/
noncomputable def twoHubMatrixHomologyBasis {n : ℕ} {R : Type*} [Zero R]
    (diag topRow colFirst : Fin n → R) (corner : R) (hn : 3 ≤ n)
    (hcorner : corner ≠ 0)
    (htop : ∀ j : Fin n, 0 < j.1 → j.1 + 1 < n → topRow j ≠ 0)
    (hcol : ∀ j : Fin n, 0 < j.1 → j.1 + 1 < n → colFirst j ≠ 0) :
    Module.Basis { j : Fin n // 0 < j.1 ∧ j.1 + 1 < n } ℤ
      ((graphSimplicialComplex (supportDigraph
        (twoHubMatrix diag topRow colFirst corner)).toSimpleGraphInclusive).SimplicialHomology
          ℤ 1) := by
  let M := twoHubMatrix diag topRow colFirst corner
  let G : SimpleGraph (Fin n) := (supportDigraph M).toSimpleGraphInclusive
  let Idx := { j : Fin n // 0 < j.1 ∧ j.1 + 1 < n }
  have hC := twoHubMatrix_isDirectedCycle diag topRow colFirst corner hn hcorner htop hcol
  let gen : Idx → LinearMap.ker
      (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0) := fun j ↦
    ⟨cycleChain G (twoHubTriangleList hn j) (hC j).1.ne_nil
        (isChain_toSimpleGraphInclusive_of_isDirectedCycle (hC j).1)
        (adj_getLast_head_toSimpleGraphInclusive_of_isDirectedCycle (hC j).1
          (Nat.le_of_succ_le (hC j).2)),
      boundary_cycleChain G _ _ _ _⟩
  let v0 : Fin n := ⟨0, by omega⟩
  let vLast : Fin n := ⟨n - 1, by omega⟩
  have h0_lt : ∀ j : Idx, v0 < j.1 := fun j ↦ Fin.mk_lt_mk.mpr j.2.1
  have hj_lt : ∀ j : Idx, j.1 < vLast := fun j ↦
    Fin.mk_lt_mk.mpr (by have := j.2.2; change j.1.1 < n - 1; omega)
  have h0_ltL : v0 < vLast := Fin.mk_lt_mk.mpr (by omega)
  have hadj_iff := twoHub_simpleGraph_adj_iff diag topRow colFirst corner hn hcorner htop hcol
  have hadj_left : ∀ j : Idx, G.Adj v0 j.1 := fun j ↦
    (hadj_iff v0 j.1).mpr ⟨(h0_lt j).ne, .inl (.inl rfl)⟩
  have hadj_right : ∀ j : Idx, G.Adj j.1 vLast := fun j ↦
    (hadj_iff j.1 vLast).mpr ⟨(hj_lt j).ne, .inr (.inr (by change n - 1 + 1 = n; omega))⟩
  have hadj_spine : G.Adj v0 vLast := (hadj_iff v0 vLast).mpr ⟨h0_ltL.ne, .inl (.inl rfl)⟩
  have hgen_left : ∀ j₁ j₂ : Idx, (gen j₁).1 (graphEdgeCell G (hadj_left j₂)) =
      if j₁ = j₂ then 1 else 0 := fun j₁ j₂ ↦ by
    by_cases heq : j₁ = j₂
    · subst heq
      have hmem : (⟨(v0, j₁.1), hadj_left j₁⟩ : G.Dart) ∈
          cycleDarts G (twoHubTriangleList hn j₁) (hC j₁).1.ne_nil
            (isChain_toSimpleGraphInclusive_of_isDirectedCycle (hC j₁).1)
            (adj_getLast_head_toSimpleGraphInclusive_of_isDirectedCycle (hC j₁).1
              (Nat.le_of_succ_le (hC j₁).2)) := by
        rw [cycleDarts_def]
        refine List.mem_append_left _ ?_
        simp_rw [twoHubTriangleList_def]
        rw [listPathDarts_cons_cons]
        exact List.mem_cons_self
      simpa [gen, h0_lt j₁] using cycleChain_apply_edgeCell_of_mem_cycleDarts G
        (twoHubTriangleList hn j₁) (hC j₁).1.ne_nil _ _ (hC j₁).1.nodup (hC j₁).2 hmem
    · simp only [heq, ↓reduceIte]
      refine cycleChain_apply_eq_zero_of_notMem_cycleEdgeCells G _ _ _ _ ?_
      rw [cycleEdgeCells_def]
      simp_rw [twoHubTriangleList_def]
      rw [listPathEdgeCells_cons_cons, listPathEdgeCells_cons_cons, listPathEdgeCells_singleton]
      simp only [List.head_cons, List.getLast_cons_cons, List.getLast_singleton,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
        not_or, graphEdgeCell_eq_iff]
      exact ⟨⟨fun h ↦ heq (Subtype.ext h.2.symm), fun h ↦ (h0_lt j₁).ne h.1⟩,
        ⟨fun h ↦ (h0_lt j₁).ne h.1, fun h ↦ h0_ltL.ne h.1⟩,
        ⟨fun h ↦ h0_ltL.ne h.1, fun h ↦ (hj_lt j₂).ne h.2⟩⟩
  have hli : LinearIndependent ℤ gen := by
    classical
    rw [linearIndependent_iff']
    intro s c hc j hj
    have hval := congrArg (fun z : LinearMap.ker
        (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0) ↦
      z.1 (graphEdgeCell G (hadj_left j))) hc
    have hsum : (∑ i ∈ s, c i • gen i).1 (graphEdgeCell G (hadj_left j)) =
        ∑ i ∈ s, c i * (gen i).1 (graphEdgeCell G (hadj_left j)) := by
      simp [Finsupp.finsetSum_apply]
    rw [hsum, ZeroMemClass.coe_zero, Finsupp.coe_zero, Pi.zero_apply] at hval
    simpa [hgen_left, hj] using hval
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range gen) := by
    classical
    rintro ⟨z, hz⟩ _
    let w : OrderedSimplicialChain (graphSimplicialComplex G) ℤ 1 :=
      z - ∑ j : Idx, z (graphEdgeCell G (hadj_left j)) • (gen j).1
    have hw_ker : OrderedSimplicialChain.boundary ℤ 0 w = 0 := by
      dsimp only [w]
      rw [map_sub, LinearMap.mem_ker.mp hz, zero_sub, neg_eq_zero, map_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, LinearMap.mem_ker.mp (gen j).2, smul_zero]
    have hw_left : ∀ j : Idx, w (graphEdgeCell G (hadj_left j)) = 0 := fun j ↦ by
      dsimp only [w]; rw [Finsupp.coe_sub, Pi.sub_apply, Finsupp.finsetSum_apply]; simp [hgen_left]
    have hw_right : ∀ j : Idx, w (graphEdgeCell G (hadj_right j)) = 0 := fun j ↦ by
      refine apply_eq_zero_of_unique_cell_at_vertex G hw_ker _ j.1 (by simp) fun c hc hjc ↦ ?_
      obtain ⟨v, hpair, hadj⟩ := exists_other_vertex_of_mem_cell hjc
      have hv_hub : v.1 = 0 ∨ v.1 + 1 = n := by
        have := ((hadj_iff _ _).mp hadj).2; have := j.2.1; have := j.2.2; omega
      rcases hv_hub with hv0 | hvl
      · exfalso
        have hceq : c = graphEdgeCell G (hadj_left j) := RealizationCell.ext (by
          rw [hpair, graphEdgeCell_val, show v = v0 from Fin.ext hv0, Finset.pair_comm])
        exact Finsupp.mem_support_iff.mp hc (hceq ▸ hw_left j)
      · exact RealizationCell.ext (by
          rw [hpair, graphEdgeCell_val, show v = vLast from Fin.ext (by change _ = n - 1; omega)])
    have hw_spine : w (graphEdgeCell G hadj_spine) = 0 := by
      refine apply_eq_zero_of_unique_cell_at_vertex G hw_ker _ v0 (by simp) fun c hc h0c ↦ ?_
      obtain ⟨v, hpair, hadj⟩ := exists_other_vertex_of_mem_cell h0c
      have hv_pos : 0 < v.1 := by
        have hne := hadj.ne'
        exact Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
      by_cases hvl : v.1 + 1 = n
      · exact RealizationCell.ext (by
          rw [hpair, graphEdgeCell_val, show v = vLast from Fin.ext (by change _ = n - 1; omega)])
      · exfalso
        have hceq : c = graphEdgeCell G (hadj_left ⟨v, hv_pos, by omega⟩) :=
          RealizationCell.ext (by rw [hpair, graphEdgeCell_val])
        exact Finsupp.mem_support_iff.mp hc (hceq ▸ hw_left ⟨v, hv_pos, by omega⟩)
    have hw0 : w = 0 := by
      ext c
      obtain ⟨hpair, hlt, hadj⟩ := cell_val_eq_pair c
      have hhub := ((hadj_iff _ _).mp hadj).2
      have h0_val : (c.vertexEmbedding 0).1 < (c.vertexEmbedding 1).1 := hlt
      have h1_val : (c.vertexEmbedding 1).1 < n := (c.vertexEmbedding 1).2
      by_cases h0z : (c.vertexEmbedding 0).1 = 0
      · by_cases h1l : (c.vertexEmbedding 1).1 + 1 = n
        · rw [show c = graphEdgeCell G hadj_spine from RealizationCell.ext (by
            rw [hpair, graphEdgeCell_val, show c.vertexEmbedding 0 = v0 from Fin.ext h0z,
              show c.vertexEmbedding 1 = vLast from Fin.ext (by change _ = n - 1; omega)])]
          exact hw_spine
        · rw [show c = graphEdgeCell G (hadj_left ⟨c.vertexEmbedding 1, by omega, by omega⟩) from
            RealizationCell.ext (by
              rw [hpair, graphEdgeCell_val, show c.vertexEmbedding 0 = v0 from Fin.ext h0z])]
          exact hw_left _
      · rw [show c = graphEdgeCell G (hadj_right ⟨c.vertexEmbedding 0, by omega, by omega⟩) from
          RealizationCell.ext (by
            rw [hpair, graphEdgeCell_val,
              show c.vertexEmbedding 1 = vLast from Fin.ext (by change _ = n - 1; omega)])]
        exact hw_right _
    have hz_eq : (⟨z, hz⟩ : LinearMap.ker
        (OrderedSimplicialChain.boundary (K := graphSimplicialComplex G) ℤ 0)) =
        ∑ j : Idx, z (graphEdgeCell G (hadj_left j)) • gen j :=
      Subtype.ext (by simpa [w] using sub_eq_zero.mp hw0)
    rw [hz_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact (Module.Basis.mk hli hspan).map (simplicialHomologyOneEquivKer G).symm

/-- Evaluation of `twoHubMatrixHomologyBasis` at an interior index `j` equals the homology
class of the triangle `[0, j, n - 1]`. -/
theorem twoHubMatrixHomologyBasis_apply {n : ℕ} {R : Type*} [Zero R]
    (diag topRow colFirst : Fin n → R) (corner : R) (hn : 3 ≤ n)
    (hcorner : corner ≠ 0)
    (htop : ∀ j : Fin n, 0 < j.1 → j.1 + 1 < n → topRow j ≠ 0)
    (hcol : ∀ j : Fin n, 0 < j.1 → j.1 + 1 < n → colFirst j ≠ 0)
    (j : { j : Fin n // 0 < j.1 ∧ j.1 + 1 < n })
    (hC : (supportDigraph (twoHubMatrix diag topRow colFirst corner)).IsDirectedCycle
      (twoHubTriangleList hn j)) :
    twoHubMatrixHomologyBasis diag topRow colFirst corner hn hcorner htop hcol j =
      cycleHomologyClass
        (supportDigraph (twoHubMatrix diag topRow colFirst corner)).toSimpleGraphInclusive
        (twoHubTriangleList hn j) hC.ne_nil
        (isChain_toSimpleGraphInclusive_of_isDirectedCycle hC)
        (adj_getLast_head_toSimpleGraphInclusive_of_isDirectedCycle hC
          (by simp [twoHubTriangleList_def])) := by
  dsimp only [twoHubMatrixHomologyBasis]
  rw [Module.Basis.map_apply, Module.Basis.mk_apply, cycleHomologyClass_def]

/-- Over an integral domain `R`, for `n ≥ 3` and nonzero `corner`, `topRow`, and `colFirst` on
interior indices, the two-hub matrix satisfies the generalized Larcombe–Fennessey identity directly
via the cycle-basis theorem `larcombeFennessey_of_cycleBasis` and
`twoHubMatrixHomologyBasis`. -/
theorem twoHubMatrix_larcombeFennessey_via_cycleBasis {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (diag topRow colFirst : Fin n → R) (corner : R) (hn : 3 ≤ n)
    (hcorner : corner ≠ 0)
    (htop : ∀ j : Fin n, 0 < j.1 → j.1 + 1 < n → topRow j ≠ 0)
    (hcol : ∀ j : Fin n, 0 < j.1 → j.1 + 1 < n → colFirst j ≠ 0)
    (k : ℕ) (m : Fin k → ℕ) (idx : Fin k → Fin n) :
    ∏ r : Fin k, (twoHubMatrix diag topRow colFirst corner ^ (m r)) (idx r) (idx (finRotate k r)) =
      ∏ r : Fin k,
        (twoHubMatrix diag topRow colFirst corner ^ (m r)) (idx (finRotate k r)) (idx r) := by
  let M := twoHubMatrix diag topRow colFirst corner
  have hsym : ∀ i j : Fin n, i ≠ j → (M i j = 0 ↔ M j i = 0) := by
    intro i j hij
    by_cases hi : i.1 = 0 ∨ i.1 + 1 = n <;> by_cases hj : j.1 = 0 ∨ j.1 + 1 = n
    · simp [M, twoHubMatrix_def, hij, Ne.symm hij, hi, hj]
    · have hj' : 0 < j.1 ∧ j.1 + 1 < n := by omega
      simp [M, twoHubMatrix_def, hij, Ne.symm hij, hi, hj, htop j hj'.1 hj'.2, hcol j hj'.1 hj'.2]
    · have hi' : 0 < i.1 ∧ i.1 + 1 < n := by omega
      simp [M, twoHubMatrix_def, hij, Ne.symm hij, hi, hj, htop i hi'.1 hi'.2, hcol i hi'.1 hi'.2]
    · simp [M, twoHubMatrix_def, hij, Ne.symm hij, hi, hj]
  have hC := twoHubMatrix_isDirectedCycle diag topRow colFirst corner hn hcorner htop hcol
  let b := twoHubMatrixHomologyBasis diag topRow colFirst corner hn hcorner htop hcol
  have hb : ∀ j : { j : Fin n // 0 < j.1 ∧ j.1 + 1 < n },
      b j = cycleHomologyClass (supportDigraph M).toSimpleGraphInclusive (twoHubTriangleList hn j)
        (hC j).1.ne_nil
        (isChain_toSimpleGraphInclusive_of_isDirectedCycle (hC j).1)
        (adj_getLast_head_toSimpleGraphInclusive_of_isDirectedCycle (hC j).1
          (Nat.le_of_succ_le (hC j).2)) := fun j ↦
    twoHubMatrixHomologyBasis_apply diag topRow colFirst corner hn hcorner htop hcol j (hC j).1
  have hw : ∀ j : { j : Fin n // 0 < j.1 ∧ j.1 + 1 < n },
      cycleWeight M (twoHubTriangleList hn j) =
        cycleWeight M (twoHubTriangleList hn j).reverse := fun j ↦ by
    rw [twoHubTriangleList_def, cycleWeight_triple, cycleWeight_triple_reverse]
    have hj_lt : j.1.1 < n - 1 := by have := j.2.2; omega
    have hj0 : (⟨0, by omega⟩ : Fin n) ≠ j.1 := Fin.ne_of_lt (Fin.mk_lt_mk.mpr j.2.1)
    have hjn : j.1 ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_lt (Fin.mk_lt_mk.mpr hj_lt)
    have h0n : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ :=
      Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega))
    have hj_nhub : ¬ (j.1.1 = 0 ∨ j.1.1 + 1 = n) := by have := j.2.1; have := j.2.2; omega
    have hlast : (⟨n - 1, by omega⟩ : Fin n).1 = 0 ∨ (⟨n - 1, by omega⟩ : Fin n).1 + 1 = n :=
      Or.inr (by change n - 1 + 1 = n; omega)
    simp only [M, twoHubMatrix_def, Matrix.of_apply, hj0, Ne.symm hj0, hjn, Ne.symm hjn, h0n,
      Ne.symm h0n, hj_nhub, hlast, true_or, and_false, false_and, and_self, ↓reduceIte]
    rw [mul_comm (topRow j.1) (colFirst j.1)]
  exact larcombeFennessey_of_cycleBasis M hsym (twoHubTriangleList hn) hC b hb hw k m idx

end ExampleTwo

end

end Papers.arxiv_2109_10343
