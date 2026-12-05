module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edita Pelantová, Tomáš Vávra, "On
   positional representation of integer vectors", arXiv:2103.02599,
   https://arxiv.org/abs/2103.02599, DOI: https://doi.org/10.1016/j.laa.2021.10.018. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Jordan.RealJordan.Blocks
public import Papers.arxiv_2103_02599.Defs

/-!
# Unimodular Jordan Blocks and Orbit Stabilization

Formalization of Section 3.1 of Pelantová and Vávra, *On positional representation of integer
vectors* (`arXiv:2103.02599`), covering unimodular real Jordan blocks (`|λ| = 1`):

1. **Block-pair Euclidean slices and index function** (`euclidPair`,
   `unimodularBlockIndex`): Euclidean `2`-slices of `Fin (2 * l) → ℝ` and the maximal
   block index exceeding a threshold profile `K : Fin l → ℝ`.
2. **Cross integer digits** (`crossIntDigits`, `crossEuclidDigits`): the 5-element
   integer cross `{0, ±(3q, 0), ±(0, 3q)}` achieving radial contraction or uniform boundedness
   in `EuclideanSpace ℝ (Fin 2)` (`exists_crossIntDigit_norm_lt`,
   `exists_crossIntDigit_norm_le`).
3. **Rotation-perturbation reduction** (`exists_crossIntDigit_rotation_norm_lt`,
   `exists_crossIntDigit_rotAngle_norm_lt`): single-block estimate for `realBlockTwo a b`
   with `a ^ 2 + b ^ 2 = 1` under bounded superdiagonal coupling `‖v‖ ≤ c₁`.
4. **One-step index descent for `2 × 2`-block unimodular Jordan matrices**
   (`unimodularThresholds`, `unimodularJordanTwoDigitSet`,
   `exists_digitSet_unimodularJordanTwo`, `exists_feedback_unimodularJordanTwo`).
5. **Real `λ = ±1` blocks (`Matrix.realJordanBlockOne`)**: `unimodularRealIndex`,
   `lineIntDigits`, the `{0, ±3q}` descent theorem
   (`exists_digitSet_unimodularJordanOne`), and the counterexample showing `{-1, 0, 1}^2`
   is insufficient for one-step index descent
   (`not_unimodularJordanOne_smallDigits_fin_two`).
6. **Eventually bounded trajectories and quantifier-order counterexample**: uniform feedback
   and `∀ ε_seq, ∃ d_seq` stabilization (`unimodularJordanTwo_eventually_bounded`,
   `unimodularJordanOne_eventually_bounded`), together with the counterexample refuting
   the `∃ d_seq, ∀ ε_seq` quantifier order (`not_unitCoro_exists_forall_fin_one`).

## Main declarations

* `euclidPair`, `euclidPair_add`, `euclidPair_sub`,
  `euclidPair_realJordanBlockTwo_mulVec`.
* `unimodularBlockIndex`, `unimodularBlockIndex_le`,
  `unimodularBlockIndex_eq_zero_iff`,
  `le_norm_euclidPair_of_unimodularBlockIndex_eq_succ`,
  `norm_euclidPair_lt_of_unimodularBlockIndex_lt`.
* `crossIntDigits`, `crossIntDigits_card_of_pos`, `crossEuclidDigits`,
  `exists_crossIntDigit_norm_lt`, `exists_crossIntDigit_norm_le`.
* `exists_crossIntDigit_rotation_norm_lt`, `exists_crossIntDigit_rotAngle_norm_lt`.
* `unimodularThresholds`, `unimodularJordanTwoDigitSet`,
  `exists_digitSet_unimodularJordanTwo`,
  `exists_digitSet_unimodularJordanTwo_cos_sin`,
  `exists_feedback_unimodularJordanTwo`.
* `unimodularRealIndex`, `lineIntDigits`,
  `exists_digitSet_unimodularJordanOne`, `exists_feedback_unimodularJordanOne`,
  `not_unimodularJordanOne_smallDigits_fin_two`.
* `affineOrbit`, `feedbackOrbit`, `unimodularJordanTwo_eventually_bounded`,
  `unimodularJordanOne_eventually_bounded`, `not_unitCoro_exists_forall_fin_one`,
  `not_unitCoro_index_exists_forall_fin_one`.

## Source correspondence

Corresponds to `main.tex`, Section 3.1 (`arXiv:2103.02599`):
* Definition 5 (lines 367–377): `euclidPair`, `unimodularBlockIndex`.
* Claim 6 (lines 381–394): `crossIntDigits`, `crossEuclidDigits`,
  `exists_crossIntDigit_norm_le`, `exists_crossIntDigit_norm_lt`.
* Claim 7 (lines 395–411): `exists_crossIntDigit_rotation_norm_lt`,
  `exists_crossIntDigit_rotAngle_norm_lt`.
* Lemma 8 (lines 415–538): `unimodularThresholds`,
  `unimodularJordanTwoDigitSet`, `exists_digitSet_unimodularJordanTwo`,
  `exists_digitSet_unimodularJordanTwo_cos_sin`,
  `exists_feedback_unimodularJordanTwo`.
* Real `λ = ±1` remark (lines 540–541): `unimodularRealIndex`,
  `exists_digitSet_unimodularJordanOne`,
  `not_unimodularJordanOne_smallDigits_fin_two`.
* Corollary 9 (lines 544–556): `unimodularJordanTwo_eventually_bounded`,
  `unimodularJordanOne_eventually_bounded`, `not_unitCoro_exists_forall_fin_one`.

## Formalization notes

Two statement discrepancies in Section 3.1 of `arXiv:2103.02599` are documented with compiling
counterexamples and repaired theorems:
1. Lines 540–541 assert that `{-1, 0, 1}^m` suffices for the one-step index-descent analogue of
   Lemma 8 in the real `λ = ±1` case. This fails for `m = 2`, `λ = 1`
   (`not_unimodularJordanOne_smallDigits_fin_two`); scaling the cross digits to `{0, ±3q}`
   repairs the one-step lemma (`exists_digitSet_unimodularJordanOne`).
2. Lines 544–556 (Corollary 9) quantify `(∃ d_seq, ∀ ε_seq, ...)` before the
   perturbation sequence `(ε_n)`. Already for `m = 1`, `λ = 1`, no fixed digit sequence keeps
   norms uniformly bounded over all perturbations in `perturbationSet 1`
   (`not_unitCoro_exists_forall_fin_one`); repairing the quantifier order to a uniform
   feedback policy (`∀ ε_seq, ∃ d_seq`) restores eventual boundedness
   (`unimodularJordanTwo_eventually_bounded`,
   `unimodularJordanOne_eventually_bounded`).
-/

@[expose] public section

namespace Papers.arxiv_2103_02599

open Matrix PaperLib.Matrix

/-! ### 1. Block-pair Euclidean slices and block index -/

section EuclidPairAndIndex

/-- The `i`-th consecutive coordinate pair `(x_{2i}, x_{2i+1})` viewed in
`EuclideanSpace ℝ (Fin 2)`. -/
def euclidPair (l : ℕ) (x : Fin (2 * l) → ℝ) (i : Fin l) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (pairSlice l x i)

theorem euclidPair_def (l : ℕ) (x : Fin (2 * l) → ℝ) (i : Fin l) :
    euclidPair l x i = (WithLp.equiv 2 (Fin 2 → ℝ)).symm (pairSlice l x i) := rfl

@[simp, grind =]
theorem euclidPair_apply (l : ℕ) (x : Fin (2 * l) → ℝ) (i : Fin l) (r : Fin 2) :
    (euclidPair l x i).ofLp r = x ⟨2 * i.1 + r.1, by omega⟩ := by
  rw [euclidPair_def, WithLp.equiv_symm_apply, WithLp.ofLp_toLp, pairSlice_apply]

private lemma euclidPair_ext {u v : EuclideanSpace ℝ (Fin 2)}
    (h : ∀ r : Fin 2, u.ofLp r = v.ofLp r) : u = v := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; ext r; exact h r

@[simp]
theorem euclidPair_zero (l : ℕ) (i : Fin l) : euclidPair l 0 i = 0 :=
  euclidPair_ext fun r ↦ by simp

@[simp]
theorem euclidPair_neg (l : ℕ) (x : Fin (2 * l) → ℝ) (i : Fin l) :
    euclidPair l (-x) i = -euclidPair l x i :=
  euclidPair_ext fun r ↦ by simp

@[simp]
theorem euclidPair_add (l : ℕ) (x y : Fin (2 * l) → ℝ) (i : Fin l) :
    euclidPair l (x + y) i = euclidPair l x i + euclidPair l y i :=
  euclidPair_ext fun r ↦ by simp

@[simp]
theorem euclidPair_sub (l : ℕ) (x y : Fin (2 * l) → ℝ) (i : Fin l) :
    euclidPair l (x - y) i = euclidPair l x i - euclidPair l y i :=
  euclidPair_ext fun r ↦ by simp

/-- Action of `Matrix.realJordanBlockTwo a b l` on `euclidPair`. -/
theorem euclidPair_realJordanBlockTwo_mulVec (a b : ℝ) (l : ℕ) (x : Fin (2 * l) → ℝ)
    (i : Fin l) :
    euclidPair l (realJordanBlockTwo a b l *ᵥ x) i =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        (realBlockTwo a b *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) (euclidPair l x i)) +
      if h : i.1 + 1 < l then euclidPair l x ⟨i.1 + 1, h⟩ else 0 := by
  rw [euclidPair_def, realJordanBlockTwo_mulVec_pair, WithLp.equiv_symm_apply, WithLp.toLp_add]
  congr 1; split_ifs with h
  · rfl
  · exact WithLp.toLp_zero 2

/-- Each consecutive pair of a vector in `perturbationSet (2 * l)` has Euclidean norm
strictly less than `1 / 2`. -/
theorem norm_euclidPair_lt_half {l : ℕ} {ε : Fin (2 * l) → ℝ}
    (hε : ε ∈ perturbationSet (2 * l)) (i : Fin l) : ‖euclidPair l ε i‖ < (1 : ℝ) / 2 := by
  have heq : euclidPair l ε i =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun r : Fin 2 ↦ ε ⟨2 * i.1 + r.1, by omega⟩) :=
    euclidPair_ext fun r ↦ by simp [WithLp.equiv_symm_apply]
  rw [heq]; exact norm_euclidPair_lt_half_of_mem_perturbationSet hε i

/-- Any coordinate `|x k|` is bounded above by the Euclidean norm of its enclosing pair slice. -/
theorem abs_apply_le_norm_euclidPair {l : ℕ} (x : Fin (2 * l) → ℝ) (k : Fin (2 * l)) :
    |x k| ≤ ‖euclidPair l x ⟨k.1 / 2, by have := k.isLt; omega⟩‖ := by
  have hpi := PiLp.norm_apply_le (euclidPair l x ⟨k.1 / 2, by have := k.isLt; omega⟩)
    ⟨k.1 % 2, Nat.mod_lt k.1 (by decide)⟩
  rw [euclidPair_apply, Real.norm_eq_abs] at hpi
  rwa [show (⟨2 * (k.1 / 2) + k.1 % 2, by omega⟩ : Fin (2 * l)) = k by
    ext; simp; omega] at hpi

private lemma pi_norm_lt_of_forall_lt {d : ℕ} {x : Fin d → ℝ} {C : ℝ} (hC : 0 < C)
    (hx : ∀ k : Fin d, ‖x k‖ < C) : ‖x‖ < C := by
  cases d with
  | zero => have hx0 : x = 0 := funext fun k ↦ Fin.elim0 k; rwa [hx0, norm_zero]
  | succ m =>
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (m + 1) ↦ ‖x k‖)
    have hMnn : 0 ≤ M := le_trans (norm_nonneg (x 0))
      (Finset.le_sup' (fun k : Fin (m + 1) ↦ ‖x k‖) (Finset.mem_univ 0))
    have hle : ‖x‖ ≤ M := (pi_norm_le_iff_of_nonneg hMnn).mpr fun k ↦
      Finset.le_sup' (fun k : Fin (m + 1) ↦ ‖x k‖) (Finset.mem_univ k)
    exact hle.trans_lt ((Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ hx k)

private noncomputable def thresholdSupIndex {n : ℕ} (K f : Fin n → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ K i ≤ f i).sup (fun i ↦ i.1 + 1)

private lemma thresholdSupIndex_le {n : ℕ} (K f : Fin n → ℝ) : thresholdSupIndex K f ≤ n :=
  Finset.sup_le fun i _ ↦ i.isLt

private lemma thresholdSupIndex_eq_zero_iff {n : ℕ} (K f : Fin n → ℝ) :
    thresholdSupIndex K f = 0 ↔ ∀ i : Fin n, f i < K i := by
  rw [thresholdSupIndex, Nat.le_zero.symm, Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.le_zero, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, imp_false, not_le]

private lemma thresholdSupIndex_le_iff {n : ℕ} (K f : Fin n → ℝ) (k : ℕ) :
    thresholdSupIndex K f ≤ k ↔ ∀ i : Fin n, k ≤ i.1 → f i < K i := by
  rw [thresholdSupIndex, Finset.sup_le_iff]
  constructor
  · intro h i hik; by_contra hle
    have := h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, not_lt.mp hle⟩); omega
  · intro h i hi; by_contra hk
    exact not_lt_of_ge (Finset.mem_filter.mp hi).2 (h i (by omega))

private lemma le_of_thresholdSupIndex_eq_succ {n : ℕ} {K f : Fin n → ℝ} {j : Fin n}
    (hj : thresholdSupIndex K f = j.1 + 1) : K j ≤ f j := by
  let s := Finset.univ.filter fun i : Fin n ↦ K i ≤ f i
  have hsne : s.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : thresholdSupIndex K f = 0 := by simp [thresholdSupIndex, s, hne]
    omega
  obtain ⟨i, hi, hisup⟩ := Finset.exists_mem_eq_sup s hsne (fun i : Fin n ↦ i.1 + 1)
  have hij : i = j := Fin.ext (by
    have : thresholdSupIndex K f = s.sup (fun i : Fin n ↦ i.1 + 1) := rfl; omega)
  exact hij ▸ (Finset.mem_filter.mp hi).2

private lemma lt_of_thresholdSupIndex_lt {n : ℕ} {K f : Fin n → ℝ} {i : Fin n}
    (hi : thresholdSupIndex K f < i.1 + 1) : f i < K i :=
  (thresholdSupIndex_le_iff K f (thresholdSupIndex K f)).mp le_rfl i (by omega)

private lemma succ_le_thresholdSupIndex_of_le {n : ℕ} {K f : Fin n → ℝ} {i : Fin n}
    (hi : K i ≤ f i) : i.1 + 1 ≤ thresholdSupIndex K f :=
  Finset.le_sup (f := fun k : Fin n ↦ k.1 + 1) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

/-- The block index of `x : Fin (2 * l) → ℝ` with respect to thresholds `K : Fin l → ℝ`:
`0` if `‖euclidPair l x i‖ < K i` for all `i`, and otherwise the maximal `j + 1` with
`K j ≤ ‖euclidPair l x j‖`. -/
noncomputable def unimodularBlockIndex {l : ℕ} (K : Fin l → ℝ) (x : Fin (2 * l) → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin l ↦ K i ≤ ‖euclidPair l x i‖).sup (fun i ↦ i.1 + 1)

theorem unimodularBlockIndex_def {l : ℕ} (K : Fin l → ℝ) (x : Fin (2 * l) → ℝ) :
    unimodularBlockIndex K x =
      (Finset.univ.filter fun i : Fin l ↦ K i ≤ ‖euclidPair l x i‖).sup (fun i ↦ i.1 + 1) :=
  rfl

/-- `unimodularBlockIndex K x` never exceeds `l`. -/
theorem unimodularBlockIndex_le {l : ℕ} (K : Fin l → ℝ) (x : Fin (2 * l) → ℝ) :
    unimodularBlockIndex K x ≤ l := thresholdSupIndex_le K (fun i ↦ ‖euclidPair l x i‖)

/-- `unimodularBlockIndex K x = 0` iff every block pair norm is strictly below `K i`. -/
theorem unimodularBlockIndex_eq_zero_iff {l : ℕ} (K : Fin l → ℝ) (x : Fin (2 * l) → ℝ) :
    unimodularBlockIndex K x = 0 ↔ ∀ i : Fin l, ‖euclidPair l x i‖ < K i :=
  thresholdSupIndex_eq_zero_iff K (fun i ↦ ‖euclidPair l x i‖)

/-- `unimodularBlockIndex K x ≤ k` iff all blocks `i` with `k ≤ i.1` have norm
strictly below `K i`. -/
theorem unimodularBlockIndex_le_iff {l : ℕ} (K : Fin l → ℝ) (x : Fin (2 * l) → ℝ) (k : ℕ) :
    unimodularBlockIndex K x ≤ k ↔ ∀ i : Fin l, k ≤ i.1 → ‖euclidPair l x i‖ < K i :=
  thresholdSupIndex_le_iff K (fun i ↦ ‖euclidPair l x i‖) k

/-- If `unimodularBlockIndex K x = j.1 + 1`, then `K j ≤ ‖euclidPair l x j‖`. -/
theorem le_norm_euclidPair_of_unimodularBlockIndex_eq_succ {l : ℕ} {K : Fin l → ℝ}
    {x : Fin (2 * l) → ℝ} {j : Fin l} (hj : unimodularBlockIndex K x = j.1 + 1) :
    K j ≤ ‖euclidPair l x j‖ := le_of_thresholdSupIndex_eq_succ hj

/-- If `unimodularBlockIndex K x < i.1 + 1`, then `‖euclidPair l x i‖ < K i`. -/
theorem norm_euclidPair_lt_of_unimodularBlockIndex_lt {l : ℕ} {K : Fin l → ℝ}
    {x : Fin (2 * l) → ℝ} {i : Fin l} (hi : unimodularBlockIndex K x < i.1 + 1) :
    ‖euclidPair l x i‖ < K i := lt_of_thresholdSupIndex_lt hi

/-- If `K i ≤ ‖euclidPair l x i‖`, then `i.1 + 1 ≤ unimodularBlockIndex K x`. -/
theorem succ_le_unimodularBlockIndex_of_le_norm {l : ℕ} {K : Fin l → ℝ} {x : Fin (2 * l) → ℝ}
    {i : Fin l} (hi : K i ≤ ‖euclidPair l x i‖) : i.1 + 1 ≤ unimodularBlockIndex K x :=
  succ_le_thresholdSupIndex_of_le hi

/-- When `unimodularBlockIndex K x = 0` and all thresholds satisfy `K i ≤ C` (`0 < C`),
the supremum norm `‖x‖` is strictly less than `C`. -/
theorem norm_lt_of_unimodularBlockIndex_eq_zero {l : ℕ} {K : Fin l → ℝ} {x : Fin (2 * l) → ℝ}
    (hx : unimodularBlockIndex K x = 0) {C : ℝ} (hC : 0 < C) (hKC : ∀ i : Fin l, K i ≤ C) :
    ‖x‖ < C := by
  have hall := (unimodularBlockIndex_eq_zero_iff K x).mp hx
  refine pi_norm_lt_of_forall_lt hC fun k ↦ ?_
  rw [Real.norm_eq_abs]
  exact (abs_apply_le_norm_euclidPair x k).trans_lt
    ((hall ⟨k.1 / 2, by have := k.isLt; omega⟩).trans_le (hKC _))

end EuclidPairAndIndex

/-! ### 2. Five-element cross integer digits -/

section CrossIntDigits

/-- The five-element integer cross digit set
`{(0,0), (3q,0), (0,3q), (-3q,0), (0,-3q)}` in `Fin 2 → ℤ`. -/
def crossIntDigits (q : ℕ) : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![3 * (q : ℤ), 0], ![0, 3 * (q : ℤ)], ![-(3 * (q : ℤ)), 0], ![0, -(3 * (q : ℤ))]}

theorem crossIntDigits_def (q : ℕ) :
    crossIntDigits q =
      {![0, 0], ![3 * (q : ℤ), 0], ![0, 3 * (q : ℤ)],
        ![-(3 * (q : ℤ)), 0], ![0, -(3 * (q : ℤ))]} := rfl

@[simp]
theorem zero_mem_crossIntDigits (q : ℕ) : (0 : Fin 2 → ℤ) ∈ crossIntDigits q := by
  have h0 : (0 : Fin 2 → ℤ) = ![0, 0] := by ext i; fin_cases i <;> rfl
  rw [crossIntDigits_def, h0]; simp

theorem mem_crossIntDigits_iff (q : ℕ) (b : Fin 2 → ℤ) :
    b ∈ crossIntDigits q ↔
      b = ![0, 0] ∨ b = ![3 * (q : ℤ), 0] ∨ b = ![0, 3 * (q : ℤ)] ∨
        b = ![-(3 * (q : ℤ)), 0] ∨ b = ![0, -(3 * (q : ℤ))] := by
  simp [crossIntDigits_def]

/-- When `0 < q`, `crossIntDigits q` has cardinality `5`. -/
theorem crossIntDigits_card_of_pos {q : ℕ} (hq : 0 < q) : (crossIntDigits q).card = 5 := by
  rw [crossIntDigits_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]; intro h; have h1 := congrFun h 1; simp at h1; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;>
      [have h' := congrFun h 0; have h' := congrFun h 1] <;> simp at h' <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h) <;>
      [have h' := congrFun h 1; have h' := congrFun h 0; have h' := congrFun h 1] <;>
      simp at h' <;> omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h | h | h) <;>
      [have h' := congrFun h 0; have h' := congrFun h 1;
        have h' := congrFun h 0; have h' := congrFun h 1] <;> simp at h' <;> omega

/-- Embedding `crossIntDigits q` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def crossEuclidDigits (q : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact (crossIntDigits q).image fun b ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec b)

theorem crossEuclidDigits_def (q : ℕ) :
    crossEuclidDigits q = by
      classical
      exact (crossIntDigits q).image fun b ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec b) :=
  rfl

theorem mem_crossEuclidDigits_iff (q : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ crossEuclidDigits q ↔
      ∃ b ∈ crossIntDigits q, (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec b) = v := by
  classical
  simp [crossEuclidDigits_def]

/-- When `0 < q`, `crossEuclidDigits q` has cardinality `5`. -/
theorem crossEuclidDigits_card_of_pos {q : ℕ} (hq : 0 < q) : (crossEuclidDigits q).card = 5 := by
  classical
  rw [crossEuclidDigits_def, Finset.card_image_of_injective _ fun _ _ h ↦
    intCastVec_injective ((WithLp.equiv 2 (Fin 2 → ℝ)).symm.injective h)]
  exact crossIntDigits_card_of_pos hq

private lemma crossIntDigits_neg_mem {q : ℕ} {b : Fin 2 → ℤ} (hb : b ∈ crossIntDigits q) :
    -b ∈ crossIntDigits q := by
  rw [mem_crossIntDigits_iff] at hb ⊢
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · left; ext i; fin_cases i <;> simp
  · right; right; right; left; ext i; fin_cases i <;> simp
  · right; right; right; right; ext i; fin_cases i <;> simp
  · right; left; ext i; fin_cases i <;> simp
  · right; right; left; ext i; fin_cases i <;> simp

private def swapVec2 (b : Fin 2 → ℤ) : Fin 2 → ℤ := ![b 1, b 0]

private lemma crossIntDigits_swap_mem {q : ℕ} {b : Fin 2 → ℤ} (hb : b ∈ crossIntDigits q) :
    swapVec2 b ∈ crossIntDigits q := by
  rw [mem_crossIntDigits_iff] at hb ⊢
  rcases hb with rfl | rfl | rfl | rfl | rfl
  · left; ext i; fin_cases i <;> simp [swapVec2]
  · right; right; left; ext i; fin_cases i <;> simp [swapVec2]
  · right; left; ext i; fin_cases i <;> simp [swapVec2]
  · right; right; right; right; ext i; fin_cases i <;> simp [swapVec2]
  · right; right; right; left; ext i; fin_cases i <;> simp [swapVec2]

private def swapEuclid (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.ofLp 1, z.ofLp 0]

private lemma norm_swapEuclid (z : EuclideanSpace ℝ (Fin 2)) : ‖swapEuclid z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [swapEuclid, WithLp.equiv_symm_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, add_comm]

private lemma swapEuclid_sub_cast (z : EuclideanSpace ℝ (Fin 2)) (b : Fin 2 → ℤ) :
    swapEuclid z - (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec b) =
      swapEuclid (z - (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec (swapVec2 b))) := by
  apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
  ext i; fin_cases i <;>
    simp [swapEuclid, swapVec2, WithLp.equiv_apply, WithLp.equiv_symm_apply, intCastVec_apply]

private lemma crossIntDigit_first_quadrant_lt {q : ℕ} (hq : 0 < q)
    (z : EuclideanSpace ℝ (Fin 2)) (hz0 : 0 ≤ z.ofLp 0) (hz1 : |z.ofLp 1| ≤ z.ofLp 0) :
    ∃ b ∈ crossIntDigits q,
      let bE := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec b)
      ‖z - bE‖ < 6 * (q : ℝ) ∨ ‖z - bE‖ < ‖z‖ - (q : ℝ) := by
  set z₀ : ℝ := z.ofLp 0
  set z₁ : ℝ := z.ofLp 1
  set qR : ℝ := (q : ℝ)
  have hqR : 0 < qR := Nat.cast_pos.mpr hq
  have hz1_sq : z₁ ^ 2 ≤ z₀ ^ 2 := by
    rw [← sq_abs z₁]; exact sq_le_sq' (by linarith [abs_nonneg z₁]) hz1
  by_cases hzlt : z₀ < 3 * qR
  · refine ⟨![0, 0], by rw [crossIntDigits_def]; simp, Or.inl ?_⟩
    have hb0 : (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec (![0, 0] : Fin 2 → ℤ)) = 0 := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective
      ext r; fin_cases r <;> simp [WithLp.equiv_apply, WithLp.equiv_symm_apply, intCastVec_apply]
    rw [hb0, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]
    change z₀ ^ 2 + z₁ ^ 2 < (6 * qR) ^ 2
    have hsq0 : z₀ ^ 2 < (3 * qR) ^ 2 := by nlinarith
    nlinarith
  · have hzge : 3 * qR ≤ z₀ := le_of_not_gt hzlt
    refine ⟨![3 * (q : ℤ), 0], by rw [mem_crossIntDigits_iff]; right; left; rfl, Or.inr ?_⟩
    have hnorm_z : ‖z‖ = Real.sqrt (z₀ ^ 2 + z₁ ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [z₀, z₁, Real.norm_eq_abs, sq_abs]
    have hnorm_diff :
        ‖z - (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec (![3 * (q : ℤ), 0]))‖ =
          Real.sqrt ((z₀ - 3 * qR) ^ 2 + z₁ ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [z₀, z₁, qR, WithLp.equiv_symm_apply, intCastVec_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm_diff, hnorm_z]
    set B : ℝ := Real.sqrt (z₀ ^ 2 + z₁ ^ 2)
    have hq_lt_B : qR < B := by rw [Real.lt_sqrt (by positivity)]; nlinarith
    have hB_lt : B < 3 * z₀ - 4 * qR := by
      rw [Real.sqrt_lt' (by linarith)]
      have hpoly : 7 * (z₀ - 3 * qR) ^ 2 + 18 * qR * (z₀ - 3 * qR) + 7 * qR ^ 2 > 0 := by nlinarith
      nlinarith
    have hsq_B : B ^ 2 = z₀ ^ 2 + z₁ ^ 2 := Real.sq_sqrt (by positivity)
    rw [Real.sqrt_lt' (by linarith)]; nlinarith

private lemma crossIntDigit_ge_abs_lt {q : ℕ} (hq : 0 < q) (z : EuclideanSpace ℝ (Fin 2))
    (hz : |z.ofLp 1| ≤ |z.ofLp 0|) :
    ∃ b ∈ crossIntDigits q,
      let bE := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec b)
      ‖z - bE‖ < 6 * (q : ℝ) ∨ ‖z - bE‖ < ‖z‖ - (q : ℝ) := by
  by_cases hz0 : 0 ≤ z.ofLp 0
  · rw [abs_of_nonneg hz0] at hz; exact crossIntDigit_first_quadrant_lt hq z hz0 hz
  · have hneg0 : 0 ≤ (-z).ofLp 0 := by simp; linarith
    have hneg1 : |(-z).ofLp 1| ≤ (-z).ofLp 0 := by
      simp only [PiLp.neg_apply, abs_neg]
      rw [abs_of_neg (lt_of_not_ge hz0)] at hz; linarith
    obtain ⟨b, hb, hlt⟩ := crossIntDigit_first_quadrant_lt hq (-z) hneg0 hneg1
    refine ⟨-b, crossIntDigits_neg_mem hb, ?_⟩
    have heq : z - (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec (-b)) =
        -(-z - (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec b)) := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; ext r
      simp only [WithLp.equiv_apply, PiLp.sub_apply, PiLp.neg_apply, WithLp.equiv_symm_apply,
        intCastVec_apply, Pi.neg_apply, Int.cast_neg]
      ring
    simpa only [heq, norm_neg] using hlt

/-- For every positive integer `q` and every `z : EuclideanSpace ℝ (Fin 2)`, there is a cross
digit `b ∈ crossIntDigits q` satisfying either `‖z - bE‖ < 6 * q` or
`‖z - bE‖ < ‖z‖ - q`. -/
theorem exists_crossIntDigit_norm_lt {q : ℕ} (hq : 0 < q) (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ b ∈ crossIntDigits q,
      let bE := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec b)
      ‖z - bE‖ < 6 * (q : ℝ) ∨ ‖z - bE‖ < ‖z‖ - (q : ℝ) := by
  by_cases hcmp : |z.ofLp 1| ≤ |z.ofLp 0|
  · exact crossIntDigit_ge_abs_lt hq z hcmp
  · have hswap_cmp : |(swapEuclid z).ofLp 1| ≤ |(swapEuclid z).ofLp 0| := by
      simp [swapEuclid, WithLp.equiv_symm_apply, le_of_not_ge hcmp]
    obtain ⟨b, hb, hlt⟩ := crossIntDigit_ge_abs_lt hq (swapEuclid z) hswap_cmp
    refine ⟨swapVec2 b, crossIntDigits_swap_mem hb, ?_⟩
    have hsub : ‖z - (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec (swapVec2 b))‖ =
        ‖swapEuclid z - (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec b)‖ := by
      rw [swapEuclid_sub_cast, norm_swapEuclid]
    simpa only [hsub, norm_swapEuclid] using hlt

/-- For every `q : ℕ` and `z : EuclideanSpace ℝ (Fin 2)`, some `b ∈ crossIntDigits q`
satisfies `‖z - bE‖ ≤ 6 * q` or `‖z - bE‖ ≤ ‖z‖ - q`. -/
theorem exists_crossIntDigit_norm_le (q : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ b ∈ crossIntDigits q,
      let bE := (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec b)
      ‖z - bE‖ ≤ 6 * (q : ℝ) ∨ ‖z - bE‖ ≤ ‖z‖ - (q : ℝ) := by
  cases q with
  | zero =>
    refine ⟨0, zero_mem_crossIntDigits 0, Or.inr ?_⟩
    simp [intCastVec_zero, WithLp.equiv_symm_apply, WithLp.toLp_zero]
  | succ m =>
    obtain ⟨b, hb, hlt⟩ := exists_crossIntDigit_norm_lt (Nat.succ_pos m) z
    exact ⟨b, hb, hlt.imp le_of_lt le_of_lt⟩

end CrossIntDigits

/-! ### 3. Rotation-perturbation reduction -/

section RotationClaim

/-- Integer cross-scale parameter `⌈c + 1⌉₊` for threshold step starting at `c ≥ 0`. -/
noncomputable def unimodularStepQ (c : ℝ) : ℕ := ⌈c + 1⌉₊

theorem unimodularStepQ_def (c : ℝ) : unimodularStepQ c = ⌈c + 1⌉₊ := rfl

/-- Next-level threshold `6 * unimodularStepQ c + 1 / 2` from coupling bound `c ≥ 0`. -/
noncomputable def unimodularStepK (c : ℝ) : ℝ := 6 * (unimodularStepQ c : ℝ) + 1 / 2

theorem unimodularStepK_def (c : ℝ) :
    unimodularStepK c = 6 * (unimodularStepQ c : ℝ) + 1 / 2 := rfl

private lemma unimodularStepQ_pos {c : ℝ} (hc : 0 ≤ c) : 0 < unimodularStepQ c := by
  rw [unimodularStepQ_def]; exact Nat.ceil_pos.mpr (by linarith)

private lemma unimodularStepK_pos {c : ℝ} (hc : 0 ≤ c) : 0 < unimodularStepK c := by
  have _ := unimodularStepQ_pos hc; rw [unimodularStepK_def]; positivity

private lemma le_unimodularStepQ_sub_one (c : ℝ) : c + 1 ≤ (unimodularStepQ c : ℝ) := by
  rw [unimodularStepQ_def]; exact Nat.le_ceil (c + 1)

private lemma exists_crossIntDigit_rotation_step {c₁ : ℝ} (hc₁ : 0 ≤ c₁) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) (u v : EuclideanSpace ℝ (Fin 2)) (hv : ‖v‖ ≤ c₁) :
    ∃ d ∈ crossIntDigits (unimodularStepQ c₁),
      let r := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        (realBlockTwo a b *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) u) + v -
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec d)
      ‖r‖ < unimodularStepK c₁ - 1 / 2 ∨ ‖r‖ < ‖u‖ - 1 := by
  let Ru : EuclideanSpace ℝ (Fin 2) :=
    (WithLp.equiv 2 (Fin 2 → ℝ)).symm (realBlockTwo a b *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) u)
  have hRu : ‖Ru‖ = ‖u‖ := by
    change ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm
      (realBlockTwo a b *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) u)‖ = ‖u‖
    rw [norm_realBlockTwo_mulVec, hab, Real.sqrt_one, one_mul]
  obtain ⟨d, hd, hlt⟩ := exists_crossIntDigit_norm_lt (unimodularStepQ_pos hc₁) (Ru + v)
  refine ⟨d, hd, ?_⟩
  rcases hlt with h1 | h2
  · left; change ‖Ru + v - (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec d)‖ <
      unimodularStepK c₁ - 1 / 2
    rw [unimodularStepK_def]; linarith
  · right
    have htri : ‖Ru + v‖ ≤ ‖u‖ + c₁ := (norm_add_le Ru v).trans (by rw [hRu]; linarith)
    have hq := le_unimodularStepQ_sub_one c₁
    change ‖Ru + v - (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec d)‖ < ‖u‖ - 1
    linarith

/-- For any `c₁ ≥ 0` and conformal rotation block `Matrix.realBlockTwo a b` with
`a ^ 2 + b ^ 2 = 1`, there exist `c₂ > 0` and a five-element integer digit set `B` reducing
`realBlockTwo a b *ᵥ u + v` whenever `‖v‖ ≤ c₁`. -/
theorem exists_crossIntDigit_rotation_norm_lt {c₁ : ℝ} (hc₁ : 0 ≤ c₁) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ c₂ > 0, ∃ B : Finset (Fin 2 → ℤ), B.card = 5 ∧
      ∀ u v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ c₁ →
        ∃ d ∈ B,
          let r := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
            (realBlockTwo a b *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) u) + v -
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec d)
          ‖r‖ < c₂ - 1 / 2 ∨ ‖r‖ < ‖u‖ - 1 :=
  ⟨unimodularStepK c₁, unimodularStepK_pos hc₁, crossIntDigits (unimodularStepQ c₁),
    crossIntDigits_card_of_pos (unimodularStepQ_pos hc₁),
    fun u v hv ↦ exists_crossIntDigit_rotation_step hc₁ hab u v hv⟩

/-- Angle-parameterized specialization of `exists_crossIntDigit_rotation_norm_lt` to
`Matrix.realBlockTwo (Real.cos φ) (-Real.sin φ)`. -/
theorem exists_crossIntDigit_rotAngle_norm_lt {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (φ : ℝ) :
    ∃ c₂ > 0, ∃ B : Finset (Fin 2 → ℤ), B.card = 5 ∧
      ∀ u v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ c₁ →
        ∃ d ∈ B,
          let r := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
            (realBlockTwo (Real.cos φ) (-Real.sin φ) *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) u) + v -
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec d)
          ‖r‖ < c₂ - 1 / 2 ∨ ‖r‖ < ‖u‖ - 1 :=
  exists_crossIntDigit_rotation_norm_lt hc₁ (by simp [Real.cos_sq_add_sin_sq φ])

end RotationClaim

/-! ### 4. One-step index descent for `2 × 2`-block unimodular Jordan blocks -/

section UnimodularJordanTwo

/-- Inductive threshold tower starting from `0` at depth `0` and iterating `unimodularStepK`. -/
noncomputable def unimodularTowerK : ℕ → ℝ
  | 0 => 0
  | k + 1 => unimodularStepK (unimodularTowerK k)

/-- Integer cross-scale parameter at depth `k` of `unimodularTowerK`. -/
noncomputable def unimodularTowerQ (k : ℕ) : ℕ := unimodularStepQ (unimodularTowerK k)

private lemma unimodularTowerK_nonneg (k : ℕ) : 0 ≤ unimodularTowerK k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (unimodularStepK_pos ih).le

private lemma unimodularTowerK_pos {k : ℕ} (hk : 0 < k) : 0 < unimodularTowerK k := by
  cases k with
  | zero => omega
  | succ k => exact unimodularStepK_pos (unimodularTowerK_nonneg k)

/-- Decreasing-index threshold profile `K : Fin l → ℝ` constructed inductively from
`K (l - 1)` (with `c₁ = 0`) down to `K 0`. -/
noncomputable def unimodularThresholds (l : ℕ) : Fin l → ℝ := fun i ↦ unimodularTowerK (l - i.1)

theorem unimodularThresholds_def (l : ℕ) :
    unimodularThresholds l = fun i : Fin l ↦ unimodularTowerK (l - i.1) := rfl

/-- Every entry of `unimodularThresholds l` is strictly positive. -/
theorem unimodularThresholds_pos (l : ℕ) (i : Fin l) : 0 < unimodularThresholds l i := by
  rw [unimodularThresholds_def]; exact unimodularTowerK_pos (Nat.sub_pos_of_lt i.isLt)

private lemma unimodularThresholds_succ_eq {l : ℕ} (i : Fin l) :
    unimodularThresholds l i =
      unimodularStepK (if h : i.1 + 1 < l then unimodularThresholds l ⟨i.1 + 1, h⟩ else 0) ∧
    unimodularTowerQ (l - 1 - i.1) =
      unimodularStepQ (if h : i.1 + 1 < l then unimodularThresholds l ⟨i.1 + 1, h⟩ else 0) := by
  by_cases h : i.1 + 1 < l
  · have h1 : l - i.1 = (l - (i.1 + 1)) + 1 := by omega
    have h2 : l - 1 - i.1 = l - (i.1 + 1) := by omega
    simp only [unimodularThresholds_def, h, ↓reduceDIte, h1, h2, unimodularTowerK,
      unimodularTowerQ, and_self]
  · have h1 : l - i.1 = 1 := by have := i.isLt; omega
    have h2 : l - 1 - i.1 = 0 := by have := i.isLt; omega
    simp only [unimodularThresholds_def, h, ↓reduceDIte, h1, h2, unimodularTowerK,
      unimodularTowerQ, and_self]

/-- Assembles `l` integer `Fin 2 → ℤ` pair slices into a vector in `Fin (2 * l) → ℤ`. -/
def assemblePairsInt (l : ℕ) (f : Fin l → Fin 2 → ℤ) : Fin (2 * l) → ℤ :=
  fun k ↦ f ⟨k.1 / 2, by have := k.isLt; omega⟩ ⟨k.1 % 2, Nat.mod_lt k.1 (by decide)⟩

private lemma pairSlice_assemblePairsInt (l : ℕ) (f : Fin l → Fin 2 → ℤ) (i : Fin l) :
    pairSlice l (assemblePairsInt l f) i = f i := by
  ext r; simp [pairSlice_apply, assemblePairsInt, show (2 * i.1 + r.1) / 2 = i.1 by omega,
    show (2 * i.1 + r.1) % 2 = r.1 by omega]

private lemma pairSlice_intCastVec (l : ℕ) (d : Fin (2 * l) → ℤ) (i : Fin l) :
    pairSlice l (intCastVec d) i = intCastVec (pairSlice l d i) := by
  ext r; simp [pairSlice_apply, intCastVec_apply]

/-- Finite integer digit set in `Fin (2 * l) → ℤ` formed as the Cartesian product of the
five-element cross digit sets at each pair slice `i : Fin l`. -/
noncomputable def unimodularJordanTwoDigitSet (l : ℕ) : Finset (Fin (2 * l) → ℤ) :=
  (Fintype.piFinset fun i : Fin l ↦ crossIntDigits (unimodularTowerQ (l - 1 - i.1))).image
    (assemblePairsInt l)

theorem unimodularJordanTwoDigitSet_def (l : ℕ) :
    unimodularJordanTwoDigitSet l =
      (Fintype.piFinset fun i : Fin l ↦ crossIntDigits (unimodularTowerQ (l - 1 - i.1))).image
        (assemblePairsInt l) := rfl

private lemma one_step_threshold_descent {n : ℕ} {K xNorm rNorm yNorm : Fin n → ℝ}
    (hy_eps : ∀ i : Fin n, yNorm i < rNorm i + 1 / 2)
    (hr_choice : ∀ i : Fin n,
      thresholdSupIndex K xNorm ≤ i.1 + 1 → rNorm i < K i - 1 / 2 ∨ rNorm i < xNorm i - 1) :
    thresholdSupIndex K yNorm ≤ thresholdSupIndex K xNorm ∧
      ∀ j : Fin n, thresholdSupIndex K xNorm = j.1 + 1 →
        thresholdSupIndex K yNorm = j.1 + 1 → yNorm j ≤ xNorm j - 1 / 2 := by
  constructor
  · rw [thresholdSupIndex_le_iff]; intro i hi
    have hxlt : xNorm i < K i := lt_of_thresholdSupIndex_lt (by omega)
    have hylt := hy_eps i
    rcases hr_choice i (by omega) with h1 | h2 <;> linarith
  · intro j hjx hjy
    have hKy : K j ≤ yNorm j := le_of_thresholdSupIndex_eq_succ hjy
    have hylt := hy_eps j
    rcases hr_choice j (by omega) with h1 | h2
    · exfalso; linarith
    · linarith

/-- One-step index descent for the `2 * l × 2 * l` unimodular complex Jordan block
`Matrix.realJordanBlockTwo a b l` when `a ^ 2 + b ^ 2 = 1`: there exist a finite integer digit
set `D` and positive thresholds `K` such that every vector `x` admits a digit `d ∈ D` yielding
non-increasing block index and strict `1 / 2` Euclidean-norm decrease on the active block under
all perturbations `ε ∈ perturbationSet (2 * l)`. -/
theorem exists_digitSet_unimodularJordanTwo {l : ℕ} {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ (D : Finset (Fin (2 * l) → ℤ)) (K : Fin l → ℝ), (∀ i, 0 < K i) ∧
      ∀ x : Fin (2 * l) → ℝ, ∃ d ∈ D, ∀ ε ∈ perturbationSet (2 * l),
        let y := realJordanBlockTwo a b l *ᵥ x - intCastVec d + ε
        unimodularBlockIndex K y ≤ unimodularBlockIndex K x ∧
          (∀ j : Fin l, unimodularBlockIndex K x = j.1 + 1 →
            unimodularBlockIndex K y = j.1 + 1 →
            ‖euclidPair l y j‖ ≤ ‖euclidPair l x j‖ - 1 / 2) := by
  refine ⟨unimodularJordanTwoDigitSet l, unimodularThresholds l,
    unimodularThresholds_pos l, fun x ↦ ?_⟩
  let K := unimodularThresholds l
  let vSlice : Fin l → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if h : i.1 + 1 < l then euclidPair l x ⟨i.1 + 1, h⟩ else 0
  let c₁Slice : Fin l → ℝ := fun i ↦ if h : i.1 + 1 < l then K ⟨i.1 + 1, h⟩ else 0
  have hex : ∀ i : Fin l, ∃ bᵢ ∈ crossIntDigits (unimodularTowerQ (l - 1 - i.1)),
      unimodularBlockIndex K x ≤ i.1 + 1 →
        let rᵢ := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
          (realBlockTwo a b *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) (euclidPair l x i)) + vSlice i -
          (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec bᵢ)
        ‖rᵢ‖ < K i - 1 / 2 ∨ ‖rᵢ‖ < ‖euclidPair l x i‖ - 1 := by
    intro i; by_cases hi : unimodularBlockIndex K x ≤ i.1 + 1
    · have hv_le : ‖vSlice i‖ ≤ c₁Slice i := by
        dsimp [vSlice, c₁Slice]; split_ifs with h
        · exact (norm_euclidPair_lt_of_unimodularBlockIndex_lt (K := K) (x := x)
            (i := ⟨i.1 + 1, h⟩) (by dsimp; omega)).le
        · simp
      have hc₁_nn : 0 ≤ c₁Slice i := by
        dsimp [c₁Slice]; split_ifs with h
        · exact (unimodularThresholds_pos l ⟨i.1 + 1, h⟩).le
        · exact le_rfl
      obtain ⟨hK_eq, hQ_eq⟩ := unimodularThresholds_succ_eq i
      have hres := exists_crossIntDigit_rotation_step hc₁_nn hab (euclidPair l x i) (vSlice i) hv_le
      rw [← hQ_eq, ← hK_eq] at hres
      obtain ⟨bᵢ, hbᵢ, hlt⟩ := hres; exact ⟨bᵢ, hbᵢ, fun _ ↦ hlt⟩
    · exact ⟨![0, 0], by rw [crossIntDigits_def]; simp, fun hbad ↦ False.elim (hi hbad)⟩
  choose f hf_mem hf_prop using hex
  refine ⟨assemblePairsInt l f, ?_, fun ε hε ↦ ?_⟩
  · rw [unimodularJordanTwoDigitSet_def, Finset.mem_image]
    exact ⟨f, Fintype.mem_piFinset.mpr hf_mem, rfl⟩
  · let d := assemblePairsInt l f
    let y := realJordanBlockTwo a b l *ᵥ x - intCastVec d + ε
    let rVec : Fin l → EuclideanSpace ℝ (Fin 2) := fun i ↦
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        (realBlockTwo a b *ᵥ WithLp.equiv 2 (Fin 2 → ℝ) (euclidPair l x i)) + vSlice i -
        (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec (f i))
    have hy_eps : ∀ i : Fin l, ‖euclidPair l y i‖ < ‖rVec i‖ + 1 / 2 := fun i ↦ by
      have hy_eq : euclidPair l y i = rVec i + euclidPair l ε i := by
        dsimp [y, rVec, d]
        rw [euclidPair_add, euclidPair_sub, euclidPair_realJordanBlockTwo_mulVec]
        have hd_eq : euclidPair l (intCastVec (assemblePairsInt l f)) i =
            (WithLp.equiv 2 (Fin 2 → ℝ)).symm (intCastVec (f i)) := by
          rw [euclidPair_def, pairSlice_intCastVec, pairSlice_assemblePairsInt]
        rw [hd_eq]; rfl
      rw [hy_eq]
      have h1 : ‖rVec i + euclidPair l ε i‖ ≤ ‖rVec i‖ + ‖euclidPair l ε i‖ := norm_add_le _ _
      have h2 := norm_euclidPair_lt_half hε i; linarith
    exact one_step_threshold_descent hy_eps (fun i hi ↦ hf_prop i hi)

/-- Specialization of `exists_digitSet_unimodularJordanTwo` to rotation angle `φ`
(`Matrix.realJordanBlockTwo (Real.cos φ) (-Real.sin φ) l`). -/
theorem exists_digitSet_unimodularJordanTwo_cos_sin (l : ℕ) (φ : ℝ) :
    ∃ (D : Finset (Fin (2 * l) → ℤ)) (K : Fin l → ℝ), (∀ i, 0 < K i) ∧
      ∀ x : Fin (2 * l) → ℝ, ∃ d ∈ D, ∀ ε ∈ perturbationSet (2 * l),
        let y := realJordanBlockTwo (Real.cos φ) (-Real.sin φ) l *ᵥ x - intCastVec d + ε
        unimodularBlockIndex K y ≤ unimodularBlockIndex K x ∧
          (∀ j : Fin l, unimodularBlockIndex K x = j.1 + 1 →
            unimodularBlockIndex K y = j.1 + 1 →
            ‖euclidPair l y j‖ ≤ ‖euclidPair l x j‖ - 1 / 2) :=
  exists_digitSet_unimodularJordanTwo (by simp [Real.cos_sq_add_sin_sq φ])

/-- Feedback-selector form of one-step index descent for `Matrix.realJordanBlockTwo a b l`:
extracts a single state-dependent policy `d : (Fin (2 * l) → ℝ) → Fin (2 * l) → ℤ`. -/
theorem exists_feedback_unimodularJordanTwo {l : ℕ} {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ (D : Finset (Fin (2 * l) → ℤ)) (K : Fin l → ℝ)
      (d : (Fin (2 * l) → ℝ) → Fin (2 * l) → ℤ),
      (∀ i, 0 < K i) ∧ (∀ x, d x ∈ D) ∧
      ∀ (x : Fin (2 * l) → ℝ), ∀ ε ∈ perturbationSet (2 * l),
        let y := realJordanBlockTwo a b l *ᵥ x - intCastVec (d x) + ε
        unimodularBlockIndex K y ≤ unimodularBlockIndex K x ∧
          (∀ j : Fin l, unimodularBlockIndex K x = j.1 + 1 →
            unimodularBlockIndex K y = j.1 + 1 →
            ‖euclidPair l y j‖ ≤ ‖euclidPair l x j‖ - 1 / 2) := by
  obtain ⟨D, K, hK, hstep⟩ := exists_digitSet_unimodularJordanTwo (l := l) hab
  choose d hd_mem hd_prop using hstep
  exact ⟨D, K, d, hK, hd_mem, hd_prop⟩

/-- Angle-parameterized feedback-selector form for
`Matrix.realJordanBlockTwo (Real.cos φ) (-Real.sin φ) l`. -/
theorem exists_feedback_unimodularJordanTwo_cos_sin (l : ℕ) (φ : ℝ) :
    ∃ (D : Finset (Fin (2 * l) → ℤ)) (K : Fin l → ℝ)
      (d : (Fin (2 * l) → ℝ) → Fin (2 * l) → ℤ),
      (∀ i, 0 < K i) ∧ (∀ x, d x ∈ D) ∧
      ∀ (x : Fin (2 * l) → ℝ), ∀ ε ∈ perturbationSet (2 * l),
        let y := realJordanBlockTwo (Real.cos φ) (-Real.sin φ) l *ᵥ x - intCastVec (d x) + ε
        unimodularBlockIndex K y ≤ unimodularBlockIndex K x ∧
          (∀ j : Fin l, unimodularBlockIndex K x = j.1 + 1 →
            unimodularBlockIndex K y = j.1 + 1 →
            ‖euclidPair l y j‖ ≤ ‖euclidPair l x j‖ - 1 / 2) :=
  exists_feedback_unimodularJordanTwo (by simp [Real.cos_sq_add_sin_sq φ])

end UnimodularJordanTwo

/-! ### 5. Real `λ = ±1` blocks (`realJordanBlockOne`) and small-digit counterexample -/

section UnimodularJordanOne

/-- The coordinate index of `x : Fin m → ℝ` with respect to thresholds `K : Fin m → ℝ`:
`0` if `|x i| < K i` for all `i`, and otherwise the maximal `j + 1` with `K j ≤ |x j|`. -/
noncomputable def unimodularRealIndex {m : ℕ} (K : Fin m → ℝ) (x : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ K i ≤ |x i|).sup (fun i ↦ i.1 + 1)

theorem unimodularRealIndex_def {m : ℕ} (K : Fin m → ℝ) (x : Fin m → ℝ) :
    unimodularRealIndex K x =
      (Finset.univ.filter fun i : Fin m ↦ K i ≤ |x i|).sup (fun i ↦ i.1 + 1) := rfl

/-- `unimodularRealIndex K x` never exceeds `m`. -/
theorem unimodularRealIndex_le {m : ℕ} (K : Fin m → ℝ) (x : Fin m → ℝ) :
    unimodularRealIndex K x ≤ m := thresholdSupIndex_le K (fun i ↦ |x i|)

/-- `unimodularRealIndex K x = 0` iff every coordinate satisfies `|x i| < K i`. -/
theorem unimodularRealIndex_eq_zero_iff {m : ℕ} (K : Fin m → ℝ) (x : Fin m → ℝ) :
    unimodularRealIndex K x = 0 ↔ ∀ i : Fin m, |x i| < K i :=
  thresholdSupIndex_eq_zero_iff K (fun i ↦ |x i|)

/-- `unimodularRealIndex K x ≤ k` iff all coordinates `i` with `k ≤ i.1` satisfy
`|x i| < K i`. -/
theorem unimodularRealIndex_le_iff {m : ℕ} (K : Fin m → ℝ) (x : Fin m → ℝ) (k : ℕ) :
    unimodularRealIndex K x ≤ k ↔ ∀ i : Fin m, k ≤ i.1 → |x i| < K i :=
  thresholdSupIndex_le_iff K (fun i ↦ |x i|) k

/-- If `unimodularRealIndex K x = j.1 + 1`, then `K j ≤ |x j|`. -/
theorem le_abs_of_unimodularRealIndex_eq_succ {m : ℕ} {K : Fin m → ℝ} {x : Fin m → ℝ}
    {j : Fin m} (hj : unimodularRealIndex K x = j.1 + 1) : K j ≤ |x j| :=
  le_of_thresholdSupIndex_eq_succ hj

/-- If `unimodularRealIndex K x < i.1 + 1`, then `|x i| < K i`. -/
theorem abs_lt_of_unimodularRealIndex_lt {m : ℕ} {K : Fin m → ℝ} {x : Fin m → ℝ}
    {i : Fin m} (hi : unimodularRealIndex K x < i.1 + 1) : |x i| < K i :=
  lt_of_thresholdSupIndex_lt hi

/-- If `K i ≤ |x i|`, then `i.1 + 1 ≤ unimodularRealIndex K x`. -/
theorem succ_le_unimodularRealIndex_of_le_abs {m : ℕ} {K : Fin m → ℝ} {x : Fin m → ℝ}
    {i : Fin m} (hi : K i ≤ |x i|) : i.1 + 1 ≤ unimodularRealIndex K x :=
  succ_le_thresholdSupIndex_of_le hi

/-- When `unimodularRealIndex K x = 0` and all thresholds satisfy `K i ≤ C` (`0 < C`),
the supremum norm `‖x‖` is strictly less than `C`. -/
theorem norm_lt_of_unimodularRealIndex_eq_zero {m : ℕ} {K : Fin m → ℝ} {x : Fin m → ℝ}
    (hx : unimodularRealIndex K x = 0) {C : ℝ} (hC : 0 < C) (hKC : ∀ i : Fin m, K i ≤ C) :
    ‖x‖ < C := by
  have hall := (unimodularRealIndex_eq_zero_iff K x).mp hx
  refine pi_norm_lt_of_forall_lt hC fun i ↦ ?_
  rw [Real.norm_eq_abs]; exact (hall i).trans_le (hKC i)

/-- The three-element integer line digit set `{0, 3q, -3q}` in `ℤ`. -/
def lineIntDigits (q : ℕ) : Finset ℤ := {0, 3 * (q : ℤ), -(3 * (q : ℤ))}

theorem lineIntDigits_def (q : ℕ) :
    lineIntDigits q = {0, 3 * (q : ℤ), -(3 * (q : ℤ))} := rfl

@[simp]
theorem zero_mem_lineIntDigits (q : ℕ) : (0 : ℤ) ∈ lineIntDigits q := by
  simp [lineIntDigits_def]

theorem mem_lineIntDigits_iff (q : ℕ) (b : ℤ) :
    b ∈ lineIntDigits q ↔ b = 0 ∨ b = 3 * (q : ℤ) ∨ b = -(3 * (q : ℤ)) := by
  simp [lineIntDigits_def]

/-- When `0 < q`, `lineIntDigits q` has cardinality `3`. -/
theorem lineIntDigits_card_of_pos {q : ℕ} (hq : 0 < q) : (lineIntDigits q).card = 3 := by
  rw [lineIntDigits_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp only [Finset.mem_singleton]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- 1D cross-digit bound (`0 < q`): for any `z : ℝ`, some `b ∈ lineIntDigits q`
satisfies `|z - b| < 6 * q` or `|z - b| < |z| - q`. -/
theorem exists_lineIntDigit_abs_lt {q : ℕ} (hq : 0 < q) (z : ℝ) :
    ∃ b ∈ lineIntDigits q, |z - (b : ℝ)| < 6 * (q : ℝ) ∨ |z - (b : ℝ)| < |z| - (q : ℝ) := by
  set qR : ℝ := (q : ℝ)
  have hqR : 0 < qR := Nat.cast_pos.mpr hq
  by_cases hzlt : |z| < 3 * qR
  · refine ⟨0, zero_mem_lineIntDigits q, Or.inl ?_⟩
    simp only [Int.cast_zero, sub_zero]; linarith
  · have hzge : 3 * qR ≤ |z| := le_of_not_gt hzlt
    rcases le_or_gt 0 z with hz0 | hz0
    · refine ⟨3 * (q : ℤ), by rw [mem_lineIntDigits_iff]; right; left; rfl, Or.inr ?_⟩
      rw [abs_of_nonneg hz0] at hzge ⊢; push_cast
      rw [abs_of_nonneg (by linarith)]; linarith
    · refine ⟨-(3 * (q : ℤ)), by rw [mem_lineIntDigits_iff]; right; right; rfl, Or.inr ?_⟩
      rw [abs_of_neg hz0] at hzge ⊢; push_cast
      rw [sub_neg_eq_add, abs_of_nonpos (by linarith)]; linarith

private lemma exists_lineIntDigit_scale_step {c₁ : ℝ} (hc₁ : 0 ≤ c₁) {lam : ℝ}
    (hlam : |lam| = 1) (u v : ℝ) (hv : |v| ≤ c₁) :
    ∃ b ∈ lineIntDigits (unimodularStepQ c₁),
      |lam * u + v - (b : ℝ)| < unimodularStepK c₁ - 1 / 2 ∨
        |lam * u + v - (b : ℝ)| < |u| - 1 := by
  obtain ⟨b, hb, hlt⟩ := exists_lineIntDigit_abs_lt (unimodularStepQ_pos hc₁) (lam * u + v)
  refine ⟨b, hb, ?_⟩
  rcases hlt with h1 | h2
  · left; rw [unimodularStepK_def]; linarith
  · right
    have htri : |lam * u + v| ≤ |u| + c₁ :=
      (abs_add_le _ _).trans (by rw [abs_mul, hlam, one_mul]; exact add_le_add le_rfl hv)
    have hq := le_unimodularStepQ_sub_one c₁
    linarith

/-- Finite integer digit set in `Fin m → ℤ` built from `{0, ±3q}` coordinatewise using the
thresholds `unimodularThresholds m`. -/
noncomputable def unimodularJordanOneDigitSet (m : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun i : Fin m ↦ lineIntDigits (unimodularTowerQ (m - 1 - i.1))

theorem unimodularJordanOneDigitSet_def (m : ℕ) :
    unimodularJordanOneDigitSet m =
      Fintype.piFinset fun i : Fin m ↦ lineIntDigits (unimodularTowerQ (m - 1 - i.1)) := rfl

/-- One-step index descent for the `m × m` unimodular real Jordan block
`Matrix.realJordanBlockOne lam m` (`|lam| = 1`), using `{0, ±3q}` digits. -/
theorem exists_digitSet_unimodularJordanOne {m : ℕ} {lam : ℝ} (hlam : |lam| = 1) :
    ∃ (D : Finset (Fin m → ℤ)) (K : Fin m → ℝ), (∀ i, 0 < K i) ∧
      ∀ x : Fin m → ℝ, ∃ d ∈ D, ∀ ε ∈ perturbationSet m,
        let y := realJordanBlockOne lam m *ᵥ x - intCastVec d + ε
        unimodularRealIndex K y ≤ unimodularRealIndex K x ∧
          (∀ j : Fin m, unimodularRealIndex K x = j.1 + 1 →
            unimodularRealIndex K y = j.1 + 1 → |y j| ≤ |x j| - 1 / 2) := by
  refine ⟨unimodularJordanOneDigitSet m, unimodularThresholds m,
    unimodularThresholds_pos m, fun x ↦ ?_⟩
  let K := unimodularThresholds m
  let vCoord : Fin m → ℝ := fun i ↦ if h : i.1 + 1 < m then x ⟨i.1 + 1, h⟩ else 0
  let c₁Coord : Fin m → ℝ := fun i ↦ if h : i.1 + 1 < m then K ⟨i.1 + 1, h⟩ else 0
  have hex : ∀ i : Fin m, ∃ bᵢ ∈ lineIntDigits (unimodularTowerQ (m - 1 - i.1)),
      unimodularRealIndex K x ≤ i.1 + 1 →
        let rᵢ := lam * x i + vCoord i - (bᵢ : ℝ)
        |rᵢ| < K i - 1 / 2 ∨ |rᵢ| < |x i| - 1 := by
    intro i; by_cases hi : unimodularRealIndex K x ≤ i.1 + 1
    · have hv_le : |vCoord i| ≤ c₁Coord i := by
        dsimp [vCoord, c₁Coord]; split_ifs with h
        · exact (abs_lt_of_unimodularRealIndex_lt (K := K) (x := x)
            (i := ⟨i.1 + 1, h⟩) (by dsimp; omega)).le
        · simp
      have hc₁_nn : 0 ≤ c₁Coord i := by
        dsimp [c₁Coord]; split_ifs with h
        · exact (unimodularThresholds_pos m ⟨i.1 + 1, h⟩).le
        · exact le_rfl
      obtain ⟨hK_eq, hQ_eq⟩ := unimodularThresholds_succ_eq i
      have hres := exists_lineIntDigit_scale_step hc₁_nn hlam (x i) (vCoord i) hv_le
      rw [← hQ_eq, ← hK_eq] at hres
      obtain ⟨bᵢ, hbᵢ, hlt⟩ := hres; exact ⟨bᵢ, hbᵢ, fun _ ↦ hlt⟩
    · exact ⟨0, zero_mem_lineIntDigits _, fun hbad ↦ False.elim (hi hbad)⟩
  choose d hd_mem hd_prop using hex
  refine ⟨d, (Fintype.mem_piFinset.mpr hd_mem), fun ε hε ↦ ?_⟩
  let y := realJordanBlockOne lam m *ᵥ x - intCastVec d + ε
  let rVec : Fin m → ℝ := fun i ↦ lam * x i + vCoord i - (d i : ℝ)
  have hy_eps : ∀ i : Fin m, |y i| < |rVec i| + 1 / 2 := fun i ↦ by
    have hy_eq : y i = rVec i + ε i := by
      simp only [y, rVec, vCoord, Pi.add_apply, Pi.sub_apply, realJordanBlockOne_mulVec_apply,
        intCastVec_apply]
    rw [hy_eq]
    have h1 : |rVec i + ε i| ≤ |rVec i| + |ε i| := abs_add_le _ _
    have hεi : |ε i| < 1 / 2 := (abs_apply_lt_of_mem_perturbationSet hε i).trans (by norm_num)
    linarith
  exact one_step_threshold_descent hy_eps (fun i hi ↦ hd_prop i hi)

/-- Feedback-selector form of `exists_digitSet_unimodularJordanOne`. -/
theorem exists_feedback_unimodularJordanOne {m : ℕ} {lam : ℝ} (hlam : |lam| = 1) :
    ∃ (D : Finset (Fin m → ℤ)) (K : Fin m → ℝ) (d : (Fin m → ℝ) → Fin m → ℤ),
      (∀ i, 0 < K i) ∧ (∀ x, d x ∈ D) ∧
      ∀ (x : Fin m → ℝ), ∀ ε ∈ perturbationSet m,
        let y := realJordanBlockOne lam m *ᵥ x - intCastVec (d x) + ε
        unimodularRealIndex K y ≤ unimodularRealIndex K x ∧
          (∀ j : Fin m, unimodularRealIndex K x = j.1 + 1 →
            unimodularRealIndex K y = j.1 + 1 → |y j| ≤ |x j| - 1 / 2) := by
  obtain ⟨D, K, hK, hstep⟩ := exists_digitSet_unimodularJordanOne (m := m) hlam
  choose d hd_mem hd_prop using hstep
  exact ⟨D, K, d, hK, hd_mem, hd_prop⟩

/-- Counterexample showing that for `m = 2`, `λ = 1`, and `D = {-1, 0, 1}^2`, no positive
thresholds `K : Fin 2 → ℝ` satisfy the one-step index-descent property under perturbations in
`perturbationSet 2`. -/
theorem not_unimodularJordanOne_smallDigits_fin_two :
    let D : Set (Fin 2 → ℤ) := {d | ∀ i, d i ∈ ({-1, 0, 1} : Set ℤ)}
    ¬ ∃ K : Fin 2 → ℝ, (∀ i, 0 < K i) ∧
      ∀ x : Fin 2 → ℝ, ∃ d ∈ D, ∀ ε ∈ perturbationSet 2,
        let y := realJordanBlockOne (1 : ℝ) 2 *ᵥ x - intCastVec d + ε
        unimodularRealIndex K y ≤ unimodularRealIndex K x ∧
          (∀ j : Fin 2, unimodularRealIndex K x = j.1 + 1 →
            unimodularRealIndex K y = j.1 + 1 → |y j| ≤ |x j| - 1 / 2) := by
  dsimp only; rintro ⟨K, hKpos, hstep⟩
  let εp : Fin 2 → ℝ := ![0, 1 / 4]
  let εn : Fin 2 → ℝ := ![0, -(1 / 4)]
  have hεp : εp ∈ perturbationSet 2 := (mem_perturbationSet_iff).mpr
    (pi_norm_lt_of_forall_lt (by norm_num) fun i ↦ by (fin_cases i <;> simp [εp]); norm_num)
  have hεn : εn ∈ perturbationSet 2 := (mem_perturbationSet_iff).mpr
    (pi_norm_lt_of_forall_lt (by norm_num) fun i ↦ by (fin_cases i <;> simp [εn]); norm_num)
  have hK0 : 0 < K 0 := hKpos 0
  have hK1 : 0 < K 1 := hKpos 1
  rcases le_or_gt (K 1) (1 / 4) with hsmall | hmid
  · obtain ⟨d, _, hd⟩ := hstep 0
    have hind0 : unimodularRealIndex K (0 : Fin 2 → ℝ) = 0 :=
      (unimodularRealIndex_eq_zero_iff K 0).mpr fun i ↦ by simpa using hKpos i
    have hy1 := ((unimodularRealIndex_eq_zero_iff K _).mp
      (Nat.eq_zero_of_le_zero ((hd εp hεp).1.trans_eq hind0))) 1
    have hy2 := ((unimodularRealIndex_eq_zero_iff K _).mp
      (Nat.eq_zero_of_le_zero ((hd εn hεn).1.trans_eq hind0))) 1
    have hval1 : (realJordanBlockOne (1 : ℝ) 2 *ᵥ (0 : Fin 2 → ℝ) - intCastVec d + εp) 1 =
        -(d 1 : ℝ) + 1 / 4 := by simp [εp, intCastVec_apply]
    have hval2 : (realJordanBlockOne (1 : ℝ) 2 *ᵥ (0 : Fin 2 → ℝ) - intCastVec d + εn) 1 =
        -(d 1 : ℝ) - 1 / 4 := by simp [εn, intCastVec_apply]; ring
    rw [hval1] at hy1; rw [hval2] at hy2
    rcases abs_cases (-(d 1 : ℝ) + 1 / 4) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (-(d 1 : ℝ) - 1 / 4) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  · rcases le_or_gt (K 1) (5 / 8) with hle58 | hgt58
    · let x : Fin 2 → ℝ := ![0, K 1 - 1 / 8]
      have hx1_lt : |x 1| < K 1 := by
        dsimp [x]; rw [abs_of_pos (by linarith)]; linarith
      have hindx : unimodularRealIndex K x = 0 :=
        (unimodularRealIndex_eq_zero_iff K x).mpr fun i ↦ by
          fin_cases i
          · simpa [x] using hK0
          · exact hx1_lt
      obtain ⟨d, hd_mem, hd⟩ := hstep x
      have hy1 := ((unimodularRealIndex_eq_zero_iff K _).mp
        (Nat.eq_zero_of_le_zero ((hd εp hεp).1.trans_eq hindx))) 1
      have hy2 := ((unimodularRealIndex_eq_zero_iff K _).mp
        (Nat.eq_zero_of_le_zero ((hd εn hεn).1.trans_eq hindx))) 1
      have hval1 : (realJordanBlockOne (1 : ℝ) 2 *ᵥ x - intCastVec d + εp) 1 =
          K 1 + 1 / 8 - (d 1 : ℝ) := by
        simp [x, εp, realJordanBlockOne_mulVec_apply, intCastVec_apply]; ring
      have hval2 : (realJordanBlockOne (1 : ℝ) 2 *ᵥ x - intCastVec d + εn) 1 =
          K 1 - 3 / 8 - (d 1 : ℝ) := by
        simp [x, εn, realJordanBlockOne_mulVec_apply, intCastVec_apply]; ring
      rw [hval1] at hy1; rw [hval2] at hy2
      have hd1_1 : d 1 = 1 := by
        have hlt1 : K 1 + 1 / 8 - (d 1 : ℝ) < K 1 := (le_abs_self _).trans_lt hy1
        rcases hd_mem 1 with h | h | h <;> [exfalso; exfalso; exact h] <;>
          [rw [h] at hlt1; rw [h] at hlt1] <;> linarith
      rw [hd1_1, Int.cast_one] at hy2
      have hneg : |K 1 - 3 / 8 - 1| = 11 / 8 - K 1 := by rw [abs_of_neg (by linarith)]; ring
      rw [hneg] at hy2; linarith
    · let x : Fin 2 → ℝ := ![K 0 + 2, K 1 - 1 / 8]
      have hx0_eq : |x 0| = K 0 + 2 := by
        simp only [x, Matrix.cons_val_zero]; exact abs_of_pos (by linarith)
      have hx1 : |x 1| < K 1 := by
        simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [abs_of_pos (by linarith)]; linarith
      have hindx : unimodularRealIndex K x = 1 := by
        refine le_antisymm ((unimodularRealIndex_le_iff K x 1).mpr fun i hi ↦ ?_)
          (succ_le_unimodularRealIndex_of_le_abs (K := K) (i := 0) (by linarith))
        fin_cases i
        · exfalso; simp at hi
        · exact hx1
      obtain ⟨d, hd_mem, hd⟩ := hstep x
      obtain ⟨hle, hdec⟩ := hd 0 (zero_mem_perturbationSet 2)
      let y := realJordanBlockOne (1 : ℝ) 2 *ᵥ x - intCastVec d + 0
      have hd0_le : (d 0 : ℝ) ≤ 1 := by
        rcases hd_mem 0 with h | h | h <;> rw [h] <;> norm_num
      have hy0_ge : K 0 + 3 / 2 < y 0 := by
        have : y 0 = (K 0 + 2) + (K 1 - 1 / 8) - (d 0 : ℝ) := by
          simp [y, x, realJordanBlockOne_mulVec_apply, intCastVec_apply]
        linarith
      have hindy : unimodularRealIndex K y = 1 :=
        le_antisymm (hle.trans_eq hindx)
          (succ_le_unimodularRealIndex_of_le_abs (K := K) (i := 0)
            (le_trans (by linarith) (le_abs_self _)))
      have hcontra := hdec 0 hindx hindy
      change |y 0| ≤ |x 0| - 1 / 2 at hcontra
      rw [hx0_eq, abs_of_pos (by linarith)] at hcontra; linarith

end UnimodularJordanOne

/-! ### 6. Eventually bounded trajectories and quantifier-order counterexample -/

section EventuallyBounded

/-- Recursive affine trajectory `x^{(0)} = x`,
`x^{(n+1)} = A *ᵥ x^{(n)} - intCastVec (dSeq n) + εSeq n`. -/
def affineOrbit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (dSeq : ℕ → Fin d → ℤ)
    (εSeq : ℕ → Fin d → ℝ) (x : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => x
  | n + 1 => A *ᵥ affineOrbit A dSeq εSeq x n - intCastVec (dSeq n) + εSeq n

theorem affineOrbit_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (dSeq : ℕ → Fin d → ℤ)
    (εSeq : ℕ → Fin d → ℝ) (x : Fin d → ℝ) :
    affineOrbit A dSeq εSeq x 0 = x ∧
      ∀ n, affineOrbit A dSeq εSeq x (n + 1) =
        A *ᵥ affineOrbit A dSeq εSeq x n - intCastVec (dSeq n) + εSeq n :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp]
theorem affineOrbit_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (dSeq : ℕ → Fin d → ℤ)
    (εSeq : ℕ → Fin d → ℝ) (x : Fin d → ℝ) : affineOrbit A dSeq εSeq x 0 = x := rfl

@[simp]
theorem affineOrbit_succ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (dSeq : ℕ → Fin d → ℤ)
    (εSeq : ℕ → Fin d → ℝ) (x : Fin d → ℝ) (n : ℕ) :
    affineOrbit A dSeq εSeq x (n + 1) =
      A *ᵥ affineOrbit A dSeq εSeq x n - intCastVec (dSeq n) + εSeq n := rfl

/-- Feedback trajectory `x^{(0)} = x`,
`x^{(n+1)} = A *ᵥ x^{(n)} - intCastVec (dMap (x^{(n)})) + εSeq n`. -/
def feedbackOrbit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (dMap : (Fin d → ℝ) → Fin d → ℤ)
    (εSeq : ℕ → Fin d → ℝ) (x : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => x
  | n + 1 =>
    let cur := feedbackOrbit A dMap εSeq x n
    A *ᵥ cur - intCastVec (dMap cur) + εSeq n

theorem feedbackOrbit_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (dMap : (Fin d → ℝ) → Fin d → ℤ)
    (εSeq : ℕ → Fin d → ℝ) (x : Fin d → ℝ) :
    feedbackOrbit A dMap εSeq x 0 = x ∧
      ∀ n, feedbackOrbit A dMap εSeq x (n + 1) =
        A *ᵥ feedbackOrbit A dMap εSeq x n -
          intCastVec (dMap (feedbackOrbit A dMap εSeq x n)) + εSeq n :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp]
theorem feedbackOrbit_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (dMap : (Fin d → ℝ) → Fin d → ℤ) (εSeq : ℕ → Fin d → ℝ) (x : Fin d → ℝ) :
    feedbackOrbit A dMap εSeq x 0 = x := rfl

@[simp]
theorem feedbackOrbit_succ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (dMap : (Fin d → ℝ) → Fin d → ℤ) (εSeq : ℕ → Fin d → ℝ) (x : Fin d → ℝ) (n : ℕ) :
    feedbackOrbit A dMap εSeq x (n + 1) =
      A *ᵥ feedbackOrbit A dMap εSeq x n -
        intCastVec (dMap (feedbackOrbit A dMap εSeq x n)) + εSeq n := rfl

/-- Any `feedbackOrbit` equals `affineOrbit` evaluated along the induced digit
sequence `n ↦ dMap (x^{(n)})`. -/
theorem feedbackOrbit_eq_affineOrbit {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (dMap : (Fin d → ℝ) → Fin d → ℤ) (εSeq : ℕ → Fin d → ℝ) (x : Fin d → ℝ) :
    feedbackOrbit A dMap εSeq x =
      affineOrbit A (fun n ↦ dMap (feedbackOrbit A dMap εSeq x n)) εSeq x := by
  ext n k
  have hpoint : ∀ m : ℕ, feedbackOrbit A dMap εSeq x m =
      affineOrbit A (fun r ↦ dMap (feedbackOrbit A dMap εSeq x r)) εSeq x m := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => simp only [feedbackOrbit_succ, affineOrbit_succ]; rw [ih]
  exact congrFun (hpoint n) k

private lemma eventually_index_eq_zero_of_descent {α : Type*} (seq : ℕ → α)
    (idx : α → ℕ) (blkNorm : α → ℕ → ℝ) (hnn : ∀ a k, 0 ≤ blkNorm a k)
    (hmono : ∀ n, idx (seq (n + 1)) ≤ idx (seq n))
    (hdec : ∀ n k, idx (seq n) = k + 1 → idx (seq (n + 1)) = k + 1 →
      blkNorm (seq (n + 1)) k ≤ blkNorm (seq n) k - 1 / 2) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, idx (seq N) = 0 := by
  have hanti : ∀ m n, m ≤ n → idx (seq n) ≤ idx (seq m) := fun m n hmn ↦ by
    induction hmn with
    | refl => exact le_rfl
    | @step p _ ih => exact (hmono p).trans ih
  suffices hreach : ∀ k n : ℕ, idx (seq n) ≤ k → ∃ N ≥ n, idx (seq N) = 0 by
    obtain ⟨N₀, _, h0⟩ := hreach (idx (seq 0)) 0 le_rfl
    exact ⟨N₀, fun N hN ↦ Nat.eq_zero_of_le_zero (h0 ▸ hanti N₀ N hN)⟩
  intro k; induction k with
  | zero => intro n hn; exact ⟨n, le_rfl, Nat.eq_zero_of_le_zero hn⟩
  | succ k ih =>
    intro n hn; by_cases hle : idx (seq n) ≤ k
    · exact ih n hle
    · have heq_n : idx (seq n) = k + 1 := by omega
      let steps : ℕ := 2 * ⌈blkNorm (seq n) k⌉₊ + 1
      by_cases hdrop : ∃ t ≤ steps, idx (seq (n + t)) ≤ k
      · obtain ⟨t, _, ht⟩ := hdrop; obtain ⟨N, _, h0⟩ := ih (n + t) ht; exact ⟨N, by omega, h0⟩
      · exfalso
        have hstay : ∀ t ≤ steps, idx (seq (n + t)) = k + 1 := fun t ht ↦ by
          have h1 : k + 1 ≤ idx (seq (n + t)) := by
            by_contra hlt; exact hdrop ⟨t, ht, by omega⟩
          have h2 : idx (seq (n + t)) ≤ k + 1 := heq_n ▸ hanti n (n + t) (by omega)
          omega
        have hnorm : ∀ t ≤ steps, blkNorm (seq (n + t)) k ≤ blkNorm (seq n) k - (t : ℝ) / 2 := by
          intro t ht; induction t with
          | zero => simp
          | succ t iht =>
            have hstep := hdec (n + t) k (hstay t (by omega)) (hstay (t + 1) ht)
            have ihv := iht (by omega); rw [← Nat.add_assoc]; push_cast; linarith
        have hfin := hnorm steps le_rfl
        have hceil : blkNorm (seq n) k ≤ (⌈blkNorm (seq n) k⌉₊ : ℝ) := Nat.le_ceil _
        have hsteps_val : (steps : ℝ) = 2 * (⌈blkNorm (seq n) k⌉₊ : ℝ) + 1 := by
          dsimp [steps]; push_cast; ring
        have h0 := hnn (seq (n + steps)) k; linarith

private lemma eventually_bounded_of_feedback_descent {d n : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (D : Finset (Fin d → ℤ)) (K : Fin n → ℝ)
    (dMap : (Fin d → ℝ) → Fin d → ℤ) (idx : (Fin d → ℝ) → ℕ)
    (blkNorm : (Fin d → ℝ) → ℕ → ℝ) (hKpos : ∀ i, 0 < K i) (hdMem : ∀ u, dMap u ∈ D)
    (hidx_le : ∀ u, idx u ≤ n) (hnn : ∀ u k, 0 ≤ blkNorm u k)
    (hnorm_bound : ∀ u, idx u = 0 → ∀ {C : ℝ}, 0 < C → (∀ i, K i ≤ C) → ‖u‖ < C)
    (hstep : ∀ x, ∀ ε ∈ perturbationSet d,
      let y := A *ᵥ x - intCastVec (dMap x) + ε
      idx y ≤ idx x ∧ (∀ j : Fin n, idx x = j.1 + 1 → idx y = j.1 + 1 →
        blkNorm y j.1 ≤ blkNorm x j.1 - 1 / 2)) :
    ∃ C > 0,
      (∀ (x : Fin d → ℝ) (εSeq : ℕ → Fin d → ℝ),
        (∀ m, εSeq m ∈ perturbationSet d) →
        let xSeq := feedbackOrbit A dMap εSeq x
        ∀ᶠ N in Filter.atTop, idx (xSeq N) = 0 ∧ ‖xSeq N‖ < C) ∧
      (∀ (x : Fin d → ℝ) (εSeq : ℕ → Fin d → ℝ),
        (∀ m, εSeq m ∈ perturbationSet d) →
        ∃ dSeq : ℕ → Fin d → ℤ,
          (∀ m, dSeq m ∈ D) ∧
          let xSeq := affineOrbit A dSeq εSeq x
          ∀ᶠ N in Filter.atTop, idx (xSeq N) = 0 ∧ ‖xSeq N‖ < C) := by
  let C : ℝ := 1 + ∑ i : Fin n, K i
  have hCpos : 0 < C := by
    have hsum : 0 ≤ ∑ i : Fin n, K i := Finset.sum_nonneg fun i _ ↦ (hKpos i).le
    dsimp [C]; linarith
  have hKC : ∀ i : Fin n, K i ≤ C := fun i ↦ by
    have hle := Finset.single_le_sum (f := K) (fun j _ ↦ (hKpos j).le) (Finset.mem_univ i)
    dsimp [C]; linarith
  have hfb : ∀ (x : Fin d → ℝ) (εSeq : ℕ → Fin d → ℝ),
      (∀ m, εSeq m ∈ perturbationSet d) →
      let xSeq := feedbackOrbit A dMap εSeq x
      ∀ᶠ N in Filter.atTop, idx (xSeq N) = 0 ∧ ‖xSeq N‖ < C := by
    intro x εSeq hε xSeq
    have hdec : ∀ m k, idx (xSeq m) = k + 1 → idx (xSeq (m + 1)) = k + 1 →
        blkNorm (xSeq (m + 1)) k ≤ blkNorm (xSeq m) k - 1 / 2 := fun m k hm hm1 ↦ by
      have hkn : k < n := by have hle := hidx_le (xSeq m); omega
      exact (hstep (xSeq m) (εSeq m) (hε m)).2 ⟨k, hkn⟩ hm hm1
    obtain ⟨N₀, hN₀⟩ := eventually_index_eq_zero_of_descent xSeq idx blkNorm hnn
      (fun m ↦ (hstep (xSeq m) (εSeq m) (hε m)).1) hdec
    rw [Filter.eventually_atTop]
    exact ⟨N₀, fun N hN ↦ ⟨hN₀ N hN, hnorm_bound (xSeq N) (hN₀ N hN) hCpos hKC⟩⟩
  refine ⟨C, hCpos, hfb, fun x εSeq hε ↦
    ⟨fun m ↦ dMap (feedbackOrbit A dMap εSeq x m), fun m ↦ hdMem _, ?_⟩⟩
  rw [← feedbackOrbit_eq_affineOrbit]; exact hfb x εSeq hε

/-- Uniform eventual stabilization for unimodular complex-conjugate Jordan blocks
`Matrix.realJordanBlockTwo a b l` (`a ^ 2 + b ^ 2 = 1`), proved in both uniform feedback-policy
form and repaired `∀ εSeq, ∃ dSeq` form. -/
theorem unimodularJordanTwo_eventually_bounded {l : ℕ} {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    ∃ (D : Finset (Fin (2 * l) → ℤ)) (K : Fin l → ℝ) (C : ℝ)
      (dMap : (Fin (2 * l) → ℝ) → Fin (2 * l) → ℤ),
      (∀ i, 0 < K i) ∧ 0 < C ∧ (∀ u, dMap u ∈ D) ∧
      (∀ (x : Fin (2 * l) → ℝ) (εSeq : ℕ → Fin (2 * l) → ℝ),
        (∀ n, εSeq n ∈ perturbationSet (2 * l)) →
        let xSeq := feedbackOrbit (realJordanBlockTwo a b l) dMap εSeq x
        ∀ᶠ N in Filter.atTop, unimodularBlockIndex K (xSeq N) = 0 ∧ ‖xSeq N‖ < C) ∧
      (∀ (x : Fin (2 * l) → ℝ) (εSeq : ℕ → Fin (2 * l) → ℝ),
        (∀ n, εSeq n ∈ perturbationSet (2 * l)) →
        ∃ dSeq : ℕ → Fin (2 * l) → ℤ,
          (∀ n, dSeq n ∈ D) ∧
          let xSeq := affineOrbit (realJordanBlockTwo a b l) dSeq εSeq x
          ∀ᶠ N in Filter.atTop, unimodularBlockIndex K (xSeq N) = 0 ∧ ‖xSeq N‖ < C) := by
  obtain ⟨D, K, dMap, hKpos, hdMem, hstep⟩ := exists_feedback_unimodularJordanTwo (l := l) hab
  let blkNorm : (Fin (2 * l) → ℝ) → ℕ → ℝ :=
    fun u k ↦ if hk : k < l then ‖euclidPair l u ⟨k, hk⟩‖ else 0
  have hnn : ∀ u k, 0 ≤ blkNorm u k := fun u k ↦ by
    dsimp [blkNorm]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hstep' : ∀ x, ∀ ε ∈ perturbationSet (2 * l),
      let y := realJordanBlockTwo a b l *ᵥ x - intCastVec (dMap x) + ε
      unimodularBlockIndex K y ≤ unimodularBlockIndex K x ∧
        (∀ j : Fin l, unimodularBlockIndex K x = j.1 + 1 →
          unimodularBlockIndex K y = j.1 + 1 → blkNorm y j.1 ≤ blkNorm x j.1 - 1 / 2) := by
    intro x ε hε; obtain ⟨h1, h2⟩ := hstep x ε hε
    refine ⟨h1, fun j hjx hjy ↦ ?_⟩
    dsimp [blkNorm]; simp only [j.isLt, ↓reduceIte]; exact h2 j hjx hjy
  obtain ⟨C, hCpos, hfb, hseq⟩ := eventually_bounded_of_feedback_descent
    (realJordanBlockTwo a b l) D K dMap (unimodularBlockIndex K) blkNorm
    hKpos hdMem (unimodularBlockIndex_le K) hnn
    (fun u hu _ hC hKC ↦ norm_lt_of_unimodularBlockIndex_eq_zero hu hC hKC) hstep'
  exact ⟨D, K, C, dMap, hKpos, hCpos, hdMem, hfb, hseq⟩

/-- Angle-parameterized specialization of `unimodularJordanTwo_eventually_bounded`. -/
theorem unimodularJordanTwo_cos_sin_eventually_bounded (l : ℕ) (φ : ℝ) :
    ∃ (D : Finset (Fin (2 * l) → ℤ)) (K : Fin l → ℝ) (C : ℝ)
      (dMap : (Fin (2 * l) → ℝ) → Fin (2 * l) → ℤ),
      (∀ i, 0 < K i) ∧ 0 < C ∧ (∀ u, dMap u ∈ D) ∧
      (∀ (x : Fin (2 * l) → ℝ) (εSeq : ℕ → Fin (2 * l) → ℝ),
        (∀ n, εSeq n ∈ perturbationSet (2 * l)) →
        let xSeq := feedbackOrbit (realJordanBlockTwo (Real.cos φ) (-Real.sin φ) l) dMap εSeq x
        ∀ᶠ N in Filter.atTop, unimodularBlockIndex K (xSeq N) = 0 ∧ ‖xSeq N‖ < C) ∧
      (∀ (x : Fin (2 * l) → ℝ) (εSeq : ℕ → Fin (2 * l) → ℝ),
        (∀ n, εSeq n ∈ perturbationSet (2 * l)) →
        ∃ dSeq : ℕ → Fin (2 * l) → ℤ,
          (∀ n, dSeq n ∈ D) ∧
          let xSeq := affineOrbit (realJordanBlockTwo (Real.cos φ) (-Real.sin φ) l) dSeq εSeq x
          ∀ᶠ N in Filter.atTop, unimodularBlockIndex K (xSeq N) = 0 ∧ ‖xSeq N‖ < C) :=
  unimodularJordanTwo_eventually_bounded (by simp [Real.cos_sq_add_sin_sq φ])

/-- Uniform eventual stabilization for unimodular real Jordan blocks
`Matrix.realJordanBlockOne lam m` (`|lam| = 1`), proved in both uniform feedback-policy form and
repaired `∀ εSeq, ∃ dSeq` form. -/
theorem unimodularJordanOne_eventually_bounded {m : ℕ} {lam : ℝ} (hlam : |lam| = 1) :
    ∃ (D : Finset (Fin m → ℤ)) (K : Fin m → ℝ) (C : ℝ)
      (dMap : (Fin m → ℝ) → Fin m → ℤ),
      (∀ i, 0 < K i) ∧ 0 < C ∧ (∀ u, dMap u ∈ D) ∧
      (∀ (x : Fin m → ℝ) (εSeq : ℕ → Fin m → ℝ),
        (∀ n, εSeq n ∈ perturbationSet m) →
        let xSeq := feedbackOrbit (realJordanBlockOne lam m) dMap εSeq x
        ∀ᶠ N in Filter.atTop, unimodularRealIndex K (xSeq N) = 0 ∧ ‖xSeq N‖ < C) ∧
      (∀ (x : Fin m → ℝ) (εSeq : ℕ → Fin m → ℝ),
        (∀ n, εSeq n ∈ perturbationSet m) →
        ∃ dSeq : ℕ → Fin m → ℤ,
          (∀ n, dSeq n ∈ D) ∧
          let xSeq := affineOrbit (realJordanBlockOne lam m) dSeq εSeq x
          ∀ᶠ N in Filter.atTop, unimodularRealIndex K (xSeq N) = 0 ∧ ‖xSeq N‖ < C) := by
  obtain ⟨D, K, dMap, hKpos, hdMem, hstep⟩ := exists_feedback_unimodularJordanOne (m := m) hlam
  let blkNorm : (Fin m → ℝ) → ℕ → ℝ := fun u k ↦ if hk : k < m then |u ⟨k, hk⟩| else 0
  have hnn : ∀ u k, 0 ≤ blkNorm u k := fun u k ↦ by
    dsimp [blkNorm]; split_ifs <;> [exact abs_nonneg _; exact le_rfl]
  have hstep' : ∀ x, ∀ ε ∈ perturbationSet m,
      let y := realJordanBlockOne lam m *ᵥ x - intCastVec (dMap x) + ε
      unimodularRealIndex K y ≤ unimodularRealIndex K x ∧
        (∀ j : Fin m, unimodularRealIndex K x = j.1 + 1 →
          unimodularRealIndex K y = j.1 + 1 → blkNorm y j.1 ≤ blkNorm x j.1 - 1 / 2) := by
    intro x ε hε; obtain ⟨h1, h2⟩ := hstep x ε hε
    refine ⟨h1, fun j hjx hjy ↦ ?_⟩
    dsimp [blkNorm]; simp only [j.isLt, ↓reduceIte]; exact h2 j hjx hjy
  obtain ⟨C, hCpos, hfb, hseq⟩ := eventually_bounded_of_feedback_descent
    (realJordanBlockOne lam m) D K dMap (unimodularRealIndex K) blkNorm
    hKpos hdMem (unimodularRealIndex_le K) hnn
    (fun u hu _ hC hKC ↦ norm_lt_of_unimodularRealIndex_eq_zero hu hC hKC) hstep'
  exact ⟨D, K, C, dMap, hKpos, hCpos, hdMem, hfb, hseq⟩

/-- Quantifier-order counterexample for `m = 1`, `λ = 1`: for any finite digit set
`D : Finset (Fin 1 → ℤ)` and any initial vector `x : Fin 1 → ℝ`, no fixed digit sequence `dSeq`
and constant `C` can keep `‖x^{(N)}‖ < C` eventually uniformly over all perturbation sequences
`εSeq : ℕ → Fin 1 → ℝ` in `perturbationSet 1`. -/
theorem not_unitCoro_exists_forall_fin_one (D : Finset (Fin 1 → ℤ)) (x : Fin 1 → ℝ) :
    ¬ ∃ (dSeq : ℕ → Fin 1 → ℤ) (C : ℝ),
      (∀ n, dSeq n ∈ D) ∧
      ∀ εSeq : ℕ → Fin 1 → ℝ, (∀ n, εSeq n ∈ perturbationSet 1) →
        ∀ᶠ N in Filter.atTop,
          ‖affineOrbit (realJordanBlockOne (1 : ℝ) 1) dSeq εSeq x N‖ < C := by
  rintro ⟨dSeq, C, _, hforall⟩
  let ε₀ : ℕ → Fin 1 → ℝ := fun _ ↦ 0
  let ε₁ : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1 / 4
  have hε₀ : ∀ n, ε₀ n ∈ perturbationSet 1 := fun _ ↦ zero_mem_perturbationSet 1
  have hε₁ : ∀ n, ε₁ n ∈ perturbationSet 1 := fun _ ↦ (mem_perturbationSet_iff).mpr
    (pi_norm_lt_of_forall_lt (by norm_num) fun _ ↦ by simp [ε₁]; norm_num)
  have hdiff : ∀ N : ℕ,
      affineOrbit (realJordanBlockOne (1 : ℝ) 1) dSeq ε₁ x N 0 =
        affineOrbit (realJordanBlockOne (1 : ℝ) 1) dSeq ε₀ x N 0 + (N : ℝ) / 4 := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      simp only [affineOrbit_succ, Pi.add_apply, Pi.sub_apply, realJordanBlockOne_mulVec_apply,
        one_mul, Fin.val_zero, Nat.zero_add, lt_self_iff_false, ↓reduceDIte, add_zero,
        intCastVec_apply, ε₀, ε₁, Pi.zero_apply] at ih ⊢
      push_cast; linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hforall ε₀ hε₀)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hforall ε₁ hε₁)
  let N : ℕ := max N₀ N₁ + (Nat.ceil (8 * max C 0) + 1)
  have hb₀ : |affineOrbit (realJordanBlockOne (1 : ℝ) 1) dSeq ε₀ x N 0| < C := by
    have hpi := norm_le_pi_norm (affineOrbit (realJordanBlockOne (1 : ℝ) 1) dSeq ε₀ x N) 0
    rw [Real.norm_eq_abs] at hpi; exact hpi.trans_lt (hN₀ N (by omega))
  have hb₁ : |affineOrbit (realJordanBlockOne (1 : ℝ) 1) dSeq ε₁ x N 0| < C := by
    have hpi := norm_le_pi_norm (affineOrbit (realJordanBlockOne (1 : ℝ) 1) dSeq ε₁ x N) 0
    rw [Real.norm_eq_abs] at hpi; exact hpi.trans_lt (hN₁ N (by omega))
  have htri : (N : ℝ) / 4 < 2 * C := by
    have h1 : (N : ℝ) / 4 =
        affineOrbit (realJordanBlockOne (1 : ℝ) 1) dSeq ε₁ x N 0 -
          affineOrbit (realJordanBlockOne (1 : ℝ) 1) dSeq ε₀ x N 0 := by linarith [hdiff N]
    have h2 := abs_sub (affineOrbit (realJordanBlockOne (1 : ℝ) 1) dSeq ε₁ x N 0)
      (affineOrbit (realJordanBlockOne (1 : ℝ) 1) dSeq ε₀ x N 0)
    rw [← h1, abs_of_nonneg (by positivity)] at h2; linarith
  have hN_ge : (Nat.ceil (8 * max C 0) + 1 : ℝ) ≤ (N : ℝ) := by
    dsimp [N]; exact_mod_cast Nat.le_add_left _ (max N₀ N₁)
  have hceil : 8 * max C 0 ≤ (Nat.ceil (8 * max C 0) : ℝ) := Nat.le_ceil _
  have hmax : C ≤ max C 0 := le_max_left C 0
  linarith

/-- Index-vanishing form of `not_unitCoro_exists_forall_fin_one`: no fixed digit sequence
keeps `unimodularRealIndex K (x^{(N)}) = 0` eventually uniformly over all perturbations. -/
theorem not_unitCoro_index_exists_forall_fin_one (D : Finset (Fin 1 → ℤ)) (K : Fin 1 → ℝ)
    (hK : 0 < K 0) (x : Fin 1 → ℝ) :
    ¬ ∃ dSeq : ℕ → Fin 1 → ℤ,
      (∀ n, dSeq n ∈ D) ∧
      ∀ εSeq : ℕ → Fin 1 → ℝ, (∀ n, εSeq n ∈ perturbationSet 1) →
        ∀ᶠ N in Filter.atTop,
          unimodularRealIndex K (affineOrbit (realJordanBlockOne (1 : ℝ) 1) dSeq εSeq x N) = 0 := by
  rintro ⟨dSeq, hd, hidx⟩
  refine not_unitCoro_exists_forall_fin_one D x ⟨dSeq, K 0, hd, fun εSeq hε ↦ ?_⟩
  filter_upwards [hidx εSeq hε] with N hN
  exact norm_lt_of_unimodularRealIndex_eq_zero hN hK (fun i ↦ by fin_cases i; exact le_rfl)

end EventuallyBounded

end Papers.arxiv_2103_02599
