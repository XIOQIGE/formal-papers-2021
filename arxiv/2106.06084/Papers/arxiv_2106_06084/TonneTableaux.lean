module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Schmidt, "A determinant of the
   Artin-Hasse exponential coefficients", arXiv:2106.06084, https://arxiv.org/abs/2106.06084.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.TonneBinomial
public import Papers.arxiv_2106_06084.StaircaseTableaux

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tonne's Binomial Determinant and Staircase Tableau Enumeration

This module formalizes the combinatorial expansion of Tonne's binomial coefficient determinant in
terms of staircase tableaux `T_n` together with the closed-form and recursive cardinality formulas
of Section 2 (`\label{corr:tn}` and `\label{Tn_recursive}`) of Matthew Schmidt,
*A determinant of the Artin-Hasse exponential coefficients*, `arXiv:2106.06084v1`, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_06084.det_choose_mul_eq_card_staircaseTableau`: combinatorial determinant
  expansion `det ((p * (i + 1)).choose (j + 1)) = |StaircaseTableau p ℓ|`.
- `Papers.arxiv_2106_06084.det_choose_mul_eq_pow_sum` and
  `Papers.arxiv_2106_06084.det_choose_mul_eq_pow_sum_int`: evaluation of Tonne's determinant over
  `ℚ` and `ℤ` recalled from `PaperLib.LinearAlgebra.Determinant.TonneBinomial`.
- `Papers.arxiv_2106_06084.card_staircaseTableau`: closed-form cardinality
  `Fintype.card (StaircaseTableau p n) = p ^ (∑ k ∈ Finset.Icc 1 n, k)`.
- `Papers.arxiv_2106_06084.det_choose_mul_eq_pow_mul_card`: factored identity
  `det ((p * (i + 1)).choose (j + 1)) = p ^ ℓ * |StaircaseTableau p (ℓ - 1)|` for `1 ≤ ℓ`.
- `Papers.arxiv_2106_06084.card_staircaseTableau_sub_two_dvd_sq`,
  `Papers.arxiv_2106_06084.card_staircaseTableau_rec`, and
  `Papers.arxiv_2106_06084.card_staircaseTableau_rec_rat`: exact divisibility and recursive
  cardinality formulas `|T_n| = |T_{n-1}|^2 / |T_{n-2}| * p` over `ℕ` and `ℚ`.
-/

public section

namespace Papers.arxiv_2106_06084

open scoped Papers.arxiv_2106_06084

/-! ### 1. Row-difference determinant expansion and intermediate Tonne tableaux -/

private lemma choose_succ_sub_eq_sum_Ico {a b : ℕ} (hab : a ≤ b) (j : ℕ) :
    (b.choose (j + 1) : ℚ) - (a.choose (j + 1) : ℚ) = ∑ y ∈ Finset.Ico a b, (y.choose j : ℚ) := by
  have hnat : a.choose (j + 1) + ∑ y ∈ Finset.Ico a b, y.choose j = b.choose (j + 1) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hle ih =>
      rw [Finset.sum_Ico_succ_top hle, ← add_assoc, ih, Nat.choose_succ_succ' b j, add_comm]
  have hrat : (a.choose (j + 1) : ℚ) + ∑ y ∈ Finset.Ico a b, (y.choose j : ℚ) =
      (b.choose (j + 1) : ℚ) := by exact_mod_cast hnat
  linarith

private lemma det_of_row_diff_succ {m : ℕ} (f : Fin (m + 1) → Fin (m + 1) → ℚ) :
    (Matrix.of f).det =
      (Matrix.of fun i j : Fin (m + 1) ↦
        Fin.cases (f 0 j) (fun k ↦ f k.succ j - f k.castSucc j) i).det := by
  refine Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ ↦ 1) (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp only [Matrix.of_apply, Fin.cases_succ, one_mul, sub_add_cancel]

private lemma det_row_sum {m : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    (g : (i : Fin m) → α i → Fin m → ℚ) :
    (Matrix.of fun i j : Fin m ↦ ∑ y : α i, g i y j).det =
      ∑ r : (i : Fin m) → α i, (Matrix.of fun i j : Fin m ↦ g i (r i) j).det := by
  have hmat : (Matrix.of fun i j : Fin m ↦ ∑ y : α i, g i y j) =
      fun i : Fin m ↦ ∑ y : α i, g i y := by ext i j; simp [Finset.sum_apply]
  rw [hmat]; exact Matrix.detRowAlternating.toMultilinearMap.map_sum g

private def tonneAux (m : ℕ) (x : Fin m → ℕ) : ℚ :=
  (Matrix.of fun i j : Fin m ↦ ((x i).choose j.1 : ℚ)).det

private lemma tonneAux_zero (x : Fin 0 → ℕ) : tonneAux 0 x = 1 := by simp [tonneAux]

private lemma monotone_of_mem_Ico_succ {m : ℕ} {x : Fin (m + 1) → ℕ}
    (y : (i : Fin m) → Finset.Ico (x i.castSucc) (x i.succ)) :
    Monotone (fun i : Fin m ↦ (y i).1) := by
  intro i j hij
  have haux : ∀ k (hk : k < m), i.1 ≤ k → (y i).1 ≤ (y ⟨k, hk⟩).1 := by
    intro k hk hik
    induction k, hik using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      have hkm : k < m := Nat.lt_of_succ_lt hk
      have h1 := (Finset.mem_Ico.mp (y ⟨k, hkm⟩).2).2
      have h2 := (Finset.mem_Ico.mp (y ⟨k + 1, hk⟩).2).1
      have hx_eq : x (⟨k, hkm⟩ : Fin m).succ = x (⟨k + 1, hk⟩ : Fin m).castSucc :=
        congrArg x (by ext; simp)
      have h1' : (y ⟨k, hkm⟩).1 < x (⟨k + 1, hk⟩ : Fin m).castSucc := lt_of_lt_of_eq h1 hx_eq
      exact (ih hkm).trans (h1'.le.trans h2)
  exact haux j.1 j.2 hij

private lemma tonneAux_succ {m : ℕ} {x : Fin (m + 1) → ℕ} (hx : Monotone x) :
    tonneAux (m + 1) x =
      ∑ y : (i : Fin m) → Finset.Ico (x i.castSucc) (x i.succ),
        tonneAux m (fun i ↦ (y i).1) := by
  rw [tonneAux, det_of_row_diff_succ]
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    Matrix.of fun i j : Fin (m + 1) ↦
      Fin.cases (((x 0).choose j.1 : ℚ))
        (fun k ↦ ((x k.succ).choose j.1 : ℚ) - ((x k.castSucc).choose j.1 : ℚ)) i
  change B.det = _
  rw [Matrix.det_succ_column_zero B, Finset.sum_eq_single 0]
  · have hB00 : B 0 0 = 1 := by simp [B]
    rw [Fin.val_zero, pow_zero, one_mul, hB00, one_mul, Fin.succAbove_zero]
    have hsub : B.submatrix Fin.succ Fin.succ = Matrix.of fun i j : Fin m ↦
        ∑ y : Finset.Ico (x i.castSucc) (x i.succ), ((y.1).choose j.1 : ℚ) := by
      ext i j
      simp only [B, Matrix.submatrix_apply, Matrix.of_apply, Fin.cases_succ, Fin.val_succ]
      rw [choose_succ_sub_eq_sum_Ico (hx (Fin.castSucc_le_succ i)), ← Finset.sum_coe_sort]
    rw [hsub, det_row_sum]; rfl
  · intro i _ hi0
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
    have hB : B k.succ 0 = 0 := by simp [B]
    rw [hB, mul_zero, zero_mul]
  · simp

private lemma det_choose_mul_eq_sum_tonneAux (p ℓ : ℕ) :
    (Matrix.of fun i j : Fin ℓ ↦ ((p * (i.1 + 1)).choose (j.1 + 1) : ℚ)).det =
      ∑ x : (i : Fin ℓ) → Finset.Ico (p * i.1) (p * (i.1 + 1)),
        tonneAux ℓ (fun i ↦ (x i).1) := by
  rcases ℓ with _ | m
  · simp [tonneAux_zero]
  · rw [det_of_row_diff_succ]
    have hmat :
        (Matrix.of fun i j : Fin (m + 1) ↦
          Fin.cases (((p * ((0 : Fin (m + 1)).1 + 1)).choose (j.1 + 1) : ℚ))
            (fun k ↦ ((p * (k.succ.1 + 1)).choose (j.1 + 1) : ℚ) -
              ((p * (k.castSucc.1 + 1)).choose (j.1 + 1) : ℚ)) i) =
          Matrix.of fun i j : Fin (m + 1) ↦
            ∑ y : Finset.Ico (p * i.1) (p * (i.1 + 1)), ((y.1).choose j.1 : ℚ) := by
      ext i j; simp only [Matrix.of_apply]
      rw [Finset.sum_coe_sort (Finset.Ico (p * i.1) (p * (i.1 + 1)))
        (fun z : ℕ ↦ (z.choose j.1 : ℚ))]
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp only [Fin.cases_zero, Fin.val_zero, zero_add, mul_one, mul_zero]
        have h0 := choose_succ_sub_eq_sum_Ico (Nat.zero_le p) j.1
        rwa [Nat.choose_zero_succ, Nat.cast_zero, sub_zero] at h0
      · simp only [Fin.cases_succ, Fin.val_succ, Fin.val_castSucc]
        exact choose_succ_sub_eq_sum_Ico (Nat.mul_le_mul_left p (Nat.le_add_right (k.1 + 1) 1)) j.1
    rw [hmat, det_row_sum]; rfl

private lemma sigma_subtype_ext {A B : Type*} {P : A → B → Prop}
    {s₁ s₂ : Σ a : A, {b : B // P a b}} (ha : s₁.1 = s₂.1) (hb : s₁.2.1 = s₂.2.1) :
    s₁ = s₂ := by
  rcases s₁ with ⟨_, _, _⟩; rcases s₂ with ⟨_, _, _⟩; dsimp at ha hb; subst ha hb; rfl

private def IsTonneTail (m : ℕ) (x : Fin m → ℕ) (X : IntTableau (YoungDiagram.staircase m)) :
    Prop :=
  (∀ j (hj : j < m), X 0 j = (x ⟨j, hj⟩ : ℤ)) ∧
    ∀ r j, r + 1 + j < m → X r j ≤ X (r + 1) j ∧ X (r + 1) j < X r (j + 1)

private def shiftUpTableau {m : ℕ} (X : IntTableau (YoungDiagram.staircase (m + 1))) :
    IntTableau (YoungDiagram.staircase m) where
  entry r j := X (r + 1) j
  zeros' {r j} h := by apply X.zeros; rw [mem_staircase] at h ⊢; omega

private def consRowZeroTableau {m : ℕ} (x : Fin (m + 1) → ℕ)
    (Y : IntTableau (YoungDiagram.staircase m)) : IntTableau (YoungDiagram.staircase (m + 1)) where
  entry r j :=
    match r with | 0 => if hj : j < m + 1 then (x ⟨j, hj⟩ : ℤ) else 0 | r + 1 => Y r j
  zeros' {r j} h := by
    rw [mem_staircase] at h
    rcases r with _ | r
    · exact dite_eq_right (by omega : ¬ j < m + 1)
    · apply Y.zeros; rw [mem_staircase]; omega

private def tonneTailSuccEquiv (m : ℕ) (x : Fin (m + 1) → ℕ) :
    {X : IntTableau (YoungDiagram.staircase (m + 1)) // IsTonneTail (m + 1) x X} ≃
      Σ y : (i : Fin m) → Finset.Ico (x i.castSucc) (x i.succ),
        {Y : IntTableau (YoungDiagram.staircase m) // IsTonneTail m (fun i ↦ (y i).1) Y} where
  toFun X :=
    let y : (i : Fin m) → Finset.Ico (x i.castSucc) (x i.succ) := fun i ↦
      ⟨(X.1 1 i.1).toNat, by
        have hstep : X.1 0 i.1 ≤ X.1 1 i.1 ∧ X.1 1 i.1 < X.1 0 (i.1 + 1) :=
          X.2.2 0 i.1 (by omega)
        have h0a : X.1 0 i.1 = (x i.castSucc : ℤ) := X.2.1 i.1 (by omega)
        have h0b : X.1 0 (i.1 + 1) = (x i.succ : ℤ) := X.2.1 (i.1 + 1) (by omega)
        rw [h0a, h0b] at hstep
        rw [Finset.mem_Ico]; omega⟩
    ⟨y, ⟨shiftUpTableau X.1, ⟨fun j hj ↦ by
        have hstep : X.1 0 j ≤ X.1 1 j := (X.2.2 0 j (by omega)).1
        have h0 : X.1 0 j = (x ⟨j, by omega⟩ : ℤ) := X.2.1 j (by omega)
        rw [h0] at hstep
        change X.1 1 j = (((X.1 1 j).toNat : ℕ) : ℤ); omega,
      fun r j hrj ↦ X.2.2 (r + 1) j (by omega)⟩⟩⟩
  invFun s :=
    ⟨consRowZeroTableau x s.2.1, ⟨fun j hj ↦ dite_eq_left hj, fun r j hrj ↦ by
        rcases r with _ | r
        · have hj1 : j < m + 1 := by omega
          have hj2 : j + 1 < m + 1 := by omega
          have hjm : j < m := by omega
          have hy0 := s.2.2.1 j hjm
          have hy := Finset.mem_Ico.mp (s.1 ⟨j, hjm⟩).2
          change (if h : j < m + 1 then (x ⟨j, h⟩ : ℤ) else 0) ≤ s.2.1 0 j ∧
            s.2.1 0 j < (if h : j + 1 < m + 1 then (x ⟨j + 1, h⟩ : ℤ) else 0)
          rw [dite_eq_left hj1, dite_eq_left hj2, hy0]
          exact ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
        · exact s.2.2.2 r j (by omega)⟩⟩
  left_inv X := by
    apply Subtype.ext; ext r j; rcases r with _ | r
    · by_cases hj : j < m + 1
      · change (if h : j < m + 1 then (x ⟨j, h⟩ : ℤ) else 0) = X.1 0 j
        rw [dite_eq_left hj, X.2.1 j hj]
      · change (if h : j < m + 1 then (x ⟨j, h⟩ : ℤ) else 0) = X.1 0 j
        rw [dite_eq_right hj, X.1.zeros]; rw [mem_staircase]; omega
    · rfl
  right_inv s := by
    refine sigma_subtype_ext ?_ (by ext r j; rfl)
    ext i; change (s.2.1 0 i.1).toNat = (s.1 i).1
    rw [s.2.2.1 i.1 i.2]; exact Int.toNat_natCast (s.1 i).1

private instance instFintypeTonneTail :
    (m : ℕ) → (x : Fin m → ℕ) →
      Fintype {X : IntTableau (YoungDiagram.staircase m) // IsTonneTail m x X}
  | 0, _ =>
      { elems := {⟨default, ⟨fun _ hj ↦ absurd hj (Nat.not_lt_zero _),
            fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩⟩}
        complete := fun X ↦ by
          rw [Finset.mem_singleton]; apply Subtype.ext; ext i j
          rw [X.1.zeros (by simp), IntTableau.default_apply] }
  | m + 1, x => by
      let _ := fun y : (i : Fin m) → Finset.Ico (x i.castSucc) (x i.succ) ↦
        instFintypeTonneTail m (fun i ↦ (y i).1)
      exact Fintype.ofEquiv _ (tonneTailSuccEquiv m x).symm

private lemma tonneAux_eq_card_tonneTail :
    ∀ {m : ℕ} {x : Fin m → ℕ}, Monotone x →
      tonneAux m x = (Fintype.card {X // IsTonneTail m x X} : ℚ)
  | 0, x, _ => by
      have hcard : Fintype.card {X // IsTonneTail 0 x X} = 1 := rfl
      rw [tonneAux_zero, hcard, Nat.cast_one]
  | m + 1, x, hx => by
      rw [tonneAux_succ hx]
      let _ := fun y : (i : Fin m) → Finset.Ico (x i.castSucc) (x i.succ) ↦
        instFintypeTonneTail m (fun i ↦ (y i).1)
      rw [Fintype.card_congr (tonneTailSuccEquiv m x), Fintype.card_sigma, Nat.cast_sum]
      exact Finset.sum_congr rfl fun y _ ↦ tonneAux_eq_card_tonneTail (monotone_of_mem_Ico_succ y)

private def IsTonneTableau (p ℓ : ℕ) (X : IntTableau (YoungDiagram.staircase ℓ)) : Prop :=
  (∀ j, j < ℓ → ((p * j : ℕ) : ℤ) ≤ X 0 j ∧ X 0 j < ((p * (j + 1) : ℕ) : ℤ)) ∧
    ∀ r j, r + 1 + j < ℓ → X r j ≤ X (r + 1) j ∧ X (r + 1) j < X r (j + 1)

private def tonneSigmaEquivTonneTableau (p ℓ : ℕ) :
    (Σ x : (j : Fin ℓ) → Finset.Ico (p * j.1) (p * (j.1 + 1)),
        {X : IntTableau (YoungDiagram.staircase ℓ) // IsTonneTail ℓ (fun j ↦ (x j).1) X}) ≃
      {X : IntTableau (YoungDiagram.staircase ℓ) // IsTonneTableau p ℓ X} where
  toFun s :=
    ⟨s.2.1, ⟨fun j hj ↦ by
        rw [s.2.2.1 j hj]
        have hx := Finset.mem_Ico.mp (s.1 ⟨j, hj⟩).2
        exact ⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2⟩, s.2.2.2⟩⟩
  invFun X :=
    ⟨fun j ↦ ⟨(X.1 0 j.1).toNat, by have := X.2.1 j.1 j.2; rw [Finset.mem_Ico]; omega⟩,
      ⟨X.1, ⟨fun j hj ↦ by
          have := (X.2.1 j hj).1
          change X.1 0 j = (((X.1 0 j).toNat : ℕ) : ℤ); omega, X.2.2⟩⟩⟩
  left_inv s := by
    refine sigma_subtype_ext ?_ rfl
    ext j; change (s.2.1 0 j.1).toNat = (s.1 j).1
    rw [s.2.2.1 j.1 j.2]; exact Int.toNat_natCast (s.1 j).1
  right_inv _ := rfl

private def tonneToStaircaseTableau (p ℓ : ℕ) (X : IntTableau (YoungDiagram.staircase ℓ)) :
    IntTableau (YoungDiagram.staircase ℓ) :=
  staircaseOfFn ℓ fun i j ↦
    match i with | 0 => X 0 j - ((p * j : ℕ) : ℤ) + 1 | r + 1 => X (r + 1) j - X r j + 1

private def staircaseToTonneTableau (p ℓ : ℕ) (T : IntTableau (YoungDiagram.staircase ℓ)) :
    IntTableau (YoungDiagram.staircase ℓ) :=
  staircaseOfFn ℓ fun i j ↦
    ((p * j : ℕ) : ℤ) + (∑ k ∈ Finset.range (i + 1), T k j) - ((i + 1 : ℕ) : ℤ)

private lemma sum_tonneToStaircase (p ℓ : ℕ) (X : IntTableau (YoungDiagram.staircase ℓ))
    {i j : ℕ} (hij : i + j < ℓ) :
    ((p * j : ℕ) : ℤ) + (∑ k ∈ Finset.range (i + 1), tonneToStaircaseTableau p ℓ X k j) -
        ((i + 1 : ℕ) : ℤ) = X i j := by
  induction i with
  | zero =>
    have hj : j < ℓ := by omega
    simp [tonneToStaircaseTableau, hj]; ring
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hlast : tonneToStaircaseTableau p ℓ X (r + 1) j = X (r + 1) j - X r j + 1 := by
      simp [tonneToStaircaseTableau, hij]
    rw [hlast]
    have hih := ih (by omega : r + j < ℓ)
    push_cast at hih ⊢; linarith

private def tonneTableauEquivStaircase (p ℓ : ℕ) :
    {X : IntTableau (YoungDiagram.staircase ℓ) // IsTonneTableau p ℓ X} ≃
      StaircaseTableau p ℓ where
  toFun X :=
    ⟨tonneToStaircaseTableau p ℓ X.1, by
      rw [isStaircaseTableau_def]
      intro i j hij; rw [mem_staircase] at hij
      have hpj : (p : ℤ) * ((j : ℤ) + 1) = (p : ℤ) * (j : ℤ) + (p : ℤ) := by ring
      rcases i with _ | r
      · have hj : j < ℓ := by omega
        have h0 := X.2.1 j hj
        simp only [tonneToStaircaseTableau, staircaseOfFn_apply, zero_add, ite_eq_left hj,
          Finset.range_zero, Finset.sum_empty, add_zero]
        push_cast at h0 ⊢; constructor <;> linarith
      · have hstep := X.2.2 r j hij
        have hcol1 := sum_tonneToStaircase p ℓ X.1 (i := r) (j := j + 1) (by omega)
        have hcol0 := sum_tonneToStaircase p ℓ X.1 (i := r) (j := j) (by omega)
        have hcur : tonneToStaircaseTableau p ℓ X.1 (r + 1) j = X.1 (r + 1) j - X.1 r j + 1 := by
          simp [tonneToStaircaseTableau, hij]
        rw [hcur, Finset.sum_sub_distrib]
        push_cast at hcol1 hcol0 hstep ⊢; constructor <;> linarith⟩
  invFun T :=
    ⟨staircaseToTonneTableau p ℓ T.1, by
      have hTprop := (isStaircaseTableau_def p ℓ T.1).mp T.2
      refine ⟨fun j hj ↦ ?_, fun r j hrj ↦ ?_⟩
      · have hT := hTprop (mem_staircase.mpr (by omega : 0 + j < ℓ))
        have hpj : (p : ℤ) * ((j : ℤ) + 1) = (p : ℤ) * (j : ℤ) + (p : ℤ) := by ring
        simp only [staircaseToTonneTableau, staircaseOfFn_apply, zero_add, ite_eq_left hj,
          Finset.sum_range_one, Nat.cast_one]
        simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hT
        push_cast at hT ⊢; constructor <;> linarith
      · have hT := hTprop (mem_staircase.mpr hrj)
        have hpj : (p : ℤ) * ((j : ℤ) + 1) = (p : ℤ) * (j : ℤ) + (p : ℤ) := by ring
        have hm1 : r + j < ℓ := by omega
        have hm3 : r + (j + 1) < ℓ := by omega
        simp only [staircaseToTonneTableau, staircaseOfFn_apply, ite_eq_left hm1,
          ite_eq_left hrj, ite_eq_left hm3]
        rw [Finset.sum_range_succ (f := fun k ↦ T.1 k j) (r + 1)]
        rw [Finset.sum_sub_distrib] at hT
        push_cast at hT ⊢; constructor <;> linarith⟩
  left_inv X := by
    refine Subtype.ext (IntTableau.ext_on_mem fun i j hij ↦ ?_)
    rw [mem_staircase] at hij
    simp only [staircaseToTonneTableau, staircaseOfFn_apply, ite_eq_left hij]
    exact sum_tonneToStaircase p ℓ X.1 hij
  right_inv T := by
    refine Subtype.ext (IntTableau.ext_on_mem fun i j hij ↦ ?_)
    rw [mem_staircase] at hij
    rcases i with _ | r
    · have hj : j < ℓ := by omega
      simp [tonneToStaircaseTableau, staircaseToTonneTableau, hj]; ring
    · have hmr : r + j < ℓ := by omega
      simp only [tonneToStaircaseTableau, staircaseToTonneTableau, staircaseOfFn_apply,
        ite_eq_left hij, ite_eq_left hmr, Finset.sum_range_succ (n := r + 1)]
      push_cast; ring

/-! ### 2. Combinatorial determinant expansion and Vandermonde evaluation -/

/-- Combinatorial Tonne determinant expansion: for all `p, ℓ : ℕ`,
`det ((p * (i + 1)).choose (j + 1)) = |StaircaseTableau p ℓ|`. -/
theorem det_choose_mul_eq_card_staircaseTableau (p ℓ : ℕ) :
    (Matrix.of fun i j : Fin ℓ ↦ ((p * (i.1 + 1)).choose (j.1 + 1) : ℚ)).det =
      (Fintype.card (StaircaseTableau p ℓ) : ℚ) := by
  rw [det_choose_mul_eq_sum_tonneAux]
  let _ := fun x : (i : Fin ℓ) → Finset.Ico (p * i.1) (p * (i.1 + 1)) ↦
    instFintypeTonneTail ℓ (fun i ↦ (x i).1)
  have hmono : ∀ x : (i : Fin ℓ) → Finset.Ico (p * i.1) (p * (i.1 + 1)),
      Monotone (fun i : Fin ℓ ↦ (x i).1) := fun x i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (Finset.mem_Ico.mp (x i).2).2.le.trans
        ((Nat.mul_le_mul_left p hlt).trans (Finset.mem_Ico.mp (x j).2).1)
  have hsum :
      (∑ x : (i : Fin ℓ) → Finset.Ico (p * i.1) (p * (i.1 + 1)), tonneAux ℓ (fun i ↦ (x i).1)) =
        (Fintype.card (Σ x : (i : Fin ℓ) → Finset.Ico (p * i.1) (p * (i.1 + 1)),
          {X : IntTableau (YoungDiagram.staircase ℓ) //
            IsTonneTail ℓ (fun i ↦ (x i).1) X}) : ℚ) := by
    rw [Fintype.card_sigma, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ ↦ tonneAux_eq_card_tonneTail (hmono x)
  rw [hsum]
  let _ : Fintype {X : IntTableau (YoungDiagram.staircase ℓ) // IsTonneTableau p ℓ X} :=
    Fintype.ofEquiv (StaircaseTableau p ℓ) (tonneTableauEquivStaircase p ℓ).symm
  exact_mod_cast Fintype.card_congr
    ((tonneSigmaEquivTonneTableau p ℓ).trans (tonneTableauEquivStaircase p ℓ))

/-- Vandermonde evaluation of Tonne's binomial determinant over `ℚ`: for all `p, ℓ : ℕ`,
`det ((p * (i + 1)).choose (j + 1)) = p ^ (∑ k ∈ Finset.Icc 1 ℓ, k)`. -/
theorem det_choose_mul_eq_pow_sum (p ℓ : ℕ) :
    (Matrix.of fun i j : Fin ℓ ↦ ((p * (i.1 + 1)).choose (j.1 + 1) : ℚ)).det =
      (p : ℚ) ^ (∑ k ∈ Finset.Icc 1 ℓ, k) :=
  Matrix.det_choose_mul_succ_eq_pow_sum p ℓ

/-- Vandermonde evaluation of Tonne's binomial determinant over `ℤ`: for all `p, ℓ : ℕ`,
`det ((p * (i + 1)).choose (j + 1)) = p ^ (∑ k ∈ Finset.Icc 1 ℓ, k)`. -/
theorem det_choose_mul_eq_pow_sum_int (p ℓ : ℕ) :
    (Matrix.of fun i j : Fin ℓ ↦ ((p * (i.1 + 1)).choose (j.1 + 1) : ℤ)).det =
      (p : ℤ) ^ (∑ k ∈ Finset.Icc 1 ℓ, k) :=
  Matrix.det_choose_mul_succ_eq_pow_sum_int p ℓ

/-! ### 3. Closed-form and recursive cardinality formulas for `StaircaseTableau` -/

/-- Closed-form cardinality of `StaircaseTableau p n`: `|T_n| = p ^ (∑ k ∈ Finset.Icc 1 n, k)`. -/
theorem card_staircaseTableau (p n : ℕ) :
    Fintype.card (StaircaseTableau p n) = p ^ (∑ k ∈ Finset.Icc 1 n, k) := by
  exact_mod_cast (det_choose_mul_eq_card_staircaseTableau p n).symm.trans
    (det_choose_mul_eq_pow_sum p n)

/-- Factored Tonne binomial determinant `det ((p * (i + 1)).choose (j + 1)) = p ^ ℓ * |T_{ℓ - 1}|`
for `1 ≤ ℓ`. -/
theorem det_choose_mul_eq_pow_mul_card (p : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Matrix.of fun i j : Fin ℓ ↦ ((p * (i.1 + 1)).choose (j.1 + 1) : ℚ)).det =
      (p : ℚ) ^ ℓ * (Fintype.card (StaircaseTableau p (ℓ - 1)) : ℚ) := by
  rw [det_choose_mul_eq_pow_sum, card_staircaseTableau, Nat.cast_pow, ← pow_add]; congr 1
  have htop : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
  rw [← htop, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (ℓ - 1)), htop, add_comm]

private lemma sum_Icc_sub_two_le_sum_Icc_sub_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n - 2), k ≤ ∑ k ∈ Finset.Icc 1 (n - 1), k :=
  Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))

/-- Exact divisibility `|T_{n-2}| ∣ |T_{n-1}|^2` for all `p, n : ℕ`. -/
theorem card_staircaseTableau_sub_two_dvd_sq (p n : ℕ) :
    Fintype.card (StaircaseTableau p (n - 2)) ∣ Fintype.card (StaircaseTableau p (n - 1)) ^ 2 := by
  rw [card_staircaseTableau, card_staircaseTableau, ← pow_mul]
  have hle := sum_Icc_sub_two_le_sum_Icc_sub_one n
  exact pow_dvd_pow p (by omega)

private lemma sum_Icc_staircase_rec_eq {n : ℕ} (hn : 3 ≤ n) :
    (∑ k ∈ Finset.Icc 1 (n - 1), k) * 2 - (∑ k ∈ Finset.Icc 1 (n - 2), k) + 1 =
      ∑ k ∈ Finset.Icc 1 n, k := by
  have h1 : n - 1 + 1 = n := by omega
  have h2 : n - 2 + 1 = n - 1 := by omega
  have hs1 : ∑ k ∈ Finset.Icc 1 n, k = (∑ k ∈ Finset.Icc 1 (n - 1), k) + n := by
    rw [← h1, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (n - 1)), h1]
  have hs2 : ∑ k ∈ Finset.Icc 1 (n - 1), k = (∑ k ∈ Finset.Icc 1 (n - 2), k) + (n - 1) := by
    rw [← h2, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (n - 2)), h2]
  omega

/-- Exact `ℕ` recursive cardinality formula `|T_n| = |T_{n-1}|^2 / |T_{n-2}| * p` (`1 ≤ p`,
`3 ≤ n`). -/
theorem card_staircaseTableau_rec {p n : ℕ} (hp : 1 ≤ p) (hn : 3 ≤ n) :
    Fintype.card (StaircaseTableau p n) =
      Fintype.card (StaircaseTableau p (n - 1)) ^ 2 /
        Fintype.card (StaircaseTableau p (n - 2)) * p := by
  rw [card_staircaseTableau p n, card_staircaseTableau p (n - 1), card_staircaseTableau p (n - 2),
    ← pow_mul]
  have hle := sum_Icc_sub_two_le_sum_Icc_sub_one n
  rw [Nat.pow_div (by omega) hp, ← pow_succ, sum_Icc_staircase_rec_eq hn]

/-- Exact `ℚ` recursive cardinality formula
`(|T_n| : ℚ) = (|T_{n-1}| : ℚ) ^ 2 / (|T_{n-2}| : ℚ) * p` (`1 ≤ p`, `3 ≤ n`). -/
theorem card_staircaseTableau_rec_rat {p n : ℕ} (hp : 1 ≤ p) (hn : 3 ≤ n) :
    (Fintype.card (StaircaseTableau p n) : ℚ) =
      (Fintype.card (StaircaseTableau p (n - 1)) : ℚ) ^ 2 /
        (Fintype.card (StaircaseTableau p (n - 2)) : ℚ) * (p : ℚ) := by
  have hdvd := card_staircaseTableau_sub_two_dvd_sq p n
  have hpos : 0 < Fintype.card (StaircaseTableau p (n - 2)) := by
    rw [card_staircaseTableau]; exact pow_pos hp _
  have hne : (Fintype.card (StaircaseTableau p (n - 2)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  rw [card_staircaseTableau_rec hp hn, Nat.cast_mul]; congr 1
  rw [eq_div_iff hne]; exact_mod_cast Nat.div_mul_cancel hdvd

end Papers.arxiv_2106_06084

end
