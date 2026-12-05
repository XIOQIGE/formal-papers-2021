module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Schönlein, "Feedback equivalence
   and uniform ensemble reachability", arXiv:2106.00658, https://arxiv.org/abs/2106.00658, DOI:
   https://doi.org/10.1016/j.laa.2022.03.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00658.ControllabilityIndices

import Mathlib.Data.List.Sort

/-!
# Hermite, Kronecker, and Controllability Index Examples

Formalization of the strict-extension witness for Remark 1 and Example 1
(``, lines 1188–1342 of `main.tex`,
`arXiv:2106.00658`) under standard Lean axioms:

1. **Strict-extension witness for Remark 1**:
   `remark1_strict_extension_witness` exhibits a continuous `3 × 2` complex system on `[0, 1] ⊂ ℂ`
   with constant controllability indices `![2, 1]` whose Kronecker indices jump (`![1, 2]` at
   `θ = 0` vs `![2, 1]` at `θ = 1`, precluding restricted feedback equivalence to any constant
   pair) while full feedback achieves uniform ensemble reachability.
2. **Example 1(a) (lines 1188–1268)**:
   `ex1A₁` (`ex1A₁_def`), `ex1B₁` (`ex1B₁_def`), `ex1_kalman_cols₁`, `kroneckerIndices_ex1₁`,
   `hermiteIndices_ex1₁`, and `controllabilityIndices_ex1₁`, demonstrating constant Kronecker and
   controllability indices `![2, 2]` alongside jumping Hermite indices (`![2, 2]` at `θ = 0` vs
   `![3, 1]` for `θ ≠ 0`).
3. **Example 1(b) (lines 1270–1342)**:
   `ex1A₂` (`ex1A₂_def`), `ex1B₂` (`ex1B₂_def`), `ex1_kalman_cols₂`, `hermiteIndices_ex1₂`,
   `kroneckerIndices_ex1₂`, `controllabilityIndices_ex1₂`, and `ex1b_paper_formula_counterexample`,
   demonstrating constant Hermite indices `![3, 1]` alongside jumping Kronecker and controllability
   indices (`![3, 1]` when `θ ^ 2 = 1 / 2` vs `![2, 2]` when `θ ^ 2 ≠ 1 / 2`).

## Formalization Notes

* Lines 1236 and 1248 omit `-2\theta^2` and `4\theta^3` in `A_1^2 b_1` and `A_1^3 b_1` of Example
  1(a) (`ex1_kalman_cols₁` proves the exact 8 Kalman columns; the index values are unaffected).
* Lines 1337–1338 swap the `\theta^2 \ne 1/2` and `\theta^2 = 1/2` cases of `\kappa(A_2, B_2)` in
  Example 1(b); `kroneckerIndices_ex1₂` proves the corrected formula and
  `ex1b_paper_formula_counterexample` exhibits explicit counterexamples `\theta = 0` and
  `\theta = \sqrt{1/2}` to the printed swap.
-/

public section

namespace Papers.arxiv_2106_00658

open Matrix Polynomial

section ExampleOne

private lemma lex_lt_one_zero_fst' {n m : ℕ} [NeZero n] [NeZero m]
    {q : Lex (Fin n × Fin m)} (hq : q < toLex (1, 0)) : (ofLex q).1 = 0 := by
  rw [Prod.Lex.lt_iff] at hq
  exact hq.elim (fun h ↦ Fin.ext (Nat.lt_one_iff.mp
      (lt_of_lt_of_le (Fin.lt_def.mp h) (Nat.mod_le 1 n))))
    (fun ⟨_, h⟩ ↦ absurd h (Fin.not_lt_zero _))

private lemma isKroneckerPivot_of_linearMap {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) {k : Fin n} {j : Fin m}
    (φ : (Fin n → K) →ₗ[K] K) (hne : φ (A ^ (k : ℕ) *ᵥ B.col j) ≠ 0)
    (hzero : ∀ q < toLex (k, j), φ (A ^ ((ofLex q).1 : ℕ) *ᵥ B.col (ofLex q).2) = 0) :
    IsKroneckerPivot A B k j := by
  rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def]; dsimp only [ofLex_toLex]; intro hmem
  have h0 : ∀ w ∈ Submodule.span K ((fun p : Lex (Fin n × Fin m) ↦
      A ^ ((ofLex p).1 : ℕ) *ᵥ B.col (ofLex p).2) '' {q | q < toLex (k, j)}),
      φ w = 0 := fun w hw ↦ Submodule.span_induction (by rintro _ ⟨q, hq, rfl⟩; exact hzero q hq)
    (map_zero φ) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun c _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hw
  exact hne (h0 _ hmem)

private lemma isHermitePivot_of_linearMap {K : Type*} [Field K] {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K) {j : Fin m} {k : Fin n}
    (φ : (Fin n → K) →ₗ[K] K) (hne : φ (A ^ (k : ℕ) *ᵥ B.col j) ≠ 0)
    (hzero : ∀ q < toLex (j, k), φ (A ^ ((ofLex q).2 : ℕ) *ᵥ B.col (ofLex q).1) = 0) :
    IsHermitePivot A B j k := by
  rw [isHermitePivot_def, Submodule.isGreedyPivot_def]; dsimp only [ofLex_toLex]; intro hmem
  have h0 : ∀ w ∈ Submodule.span K ((fun p : Lex (Fin m × Fin n) ↦
      A ^ ((ofLex p).2 : ℕ) *ᵥ B.col (ofLex p).1) '' {q | q < toLex (j, k)}),
      φ w = 0 := fun w hw ↦ Submodule.span_induction (by rintro _ ⟨q, hq, rfl⟩; exact hzero q hq)
    (map_zero φ) (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun c _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hw
  exact hne (h0 _ hmem)

private lemma lex_lt_one_zero_col {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (B : Matrix (Fin 4) (Fin 2) K)
    (q : Lex (Fin 4 × Fin 2)) (hq : q < toLex (1, 0)) :
    A ^ ((ofLex q).1 : ℕ) *ᵥ B.col (ofLex q).2 = B.col 0 ∨
      A ^ ((ofLex q).1 : ℕ) *ᵥ B.col (ofLex q).2 = B.col 1 := by
  rw [lex_lt_one_zero_fst' hq, Fin.val_zero, pow_zero, one_mulVec]
  generalize (ofLex q).2 = j; fin_cases j <;> simp

private lemma lex_lt_one_one_cases {n : ℕ} [NeZero n]
    {q : Lex (Fin n × Fin 2)} (hq : q < toLex (1, 1)) :
    (ofLex q).1 = 0 ∨ q = toLex (1, 0) := by
  rw [Prod.Lex.lt_iff] at hq; dsimp only [ofLex_toLex] at hq
  rcases hq with h | ⟨h1, h2⟩
  · exact Or.inl (Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_le (Fin.lt_def.mp h) (Nat.mod_le 1 n))))
  · exact Or.inr (ofLex.injective (Prod.ext h1 (Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp h2)))))

private lemma lex_lt_zero_one_col {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (B : Matrix (Fin 4) (Fin 2) K)
    (q : Lex (Fin 2 × Fin 4)) (hq : q < toLex (0, 1)) :
    A ^ ((ofLex q).2 : ℕ) *ᵥ B.col (ofLex q).1 = B.col 0 := by
  rw [Prod.Lex.lt_iff] at hq; dsimp only [ofLex_toLex] at hq
  rcases hq with h | ⟨h1, h2⟩
  · exact absurd h (Fin.not_lt_zero _)
  · have hq_eq : q = toLex (0, 0) :=
      ofLex.injective (Prod.ext h1 (Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp h2))))
    rw [hq_eq]; simp

private lemma lex_lt_zero_two_cases {q : Lex (Fin 2 × Fin 4)} (hq : q < toLex (0, 2)) :
    q = toLex (0, 0) ∨ q = toLex (0, 1) := by
  rw [Prod.Lex.lt_iff] at hq; dsimp only [ofLex_toLex] at hq
  rcases hq with h | ⟨h1, h2⟩
  · exact absurd h (Fin.not_lt_zero _)
  · have hq2 : ((ofLex q).2 : ℕ) < 2 := h2; interval_cases hk : ((ofLex q).2 : ℕ)
    · exact Or.inl (ofLex.injective (Prod.ext h1 (Fin.ext hk)))
    · exact Or.inr (ofLex.injective (Prod.ext h1 (Fin.ext hk)))

private lemma sum_kroneckerIndices_fin_two_le {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin 2) K) :
    kroneckerIndices A B 0 + kroneckerIndices A B 1 ≤ n := by
  have h := (sum_kroneckerIndices_eq_controllabilityRank A B).trans_le
    (controllabilityRank_le A B)
  rw [Fin.sum_univ_two, Fintype.card_fin] at h; exact h

private lemma sum_hermiteIndices_fin_two_le {K : Type*} [Field K]
    (A : Matrix (Fin 4) (Fin 4) K) (B : Matrix (Fin 4) (Fin 2) K) :
    hermiteIndices A B 0 + hermiteIndices A B 1 ≤ 4 := by
  have h := (sum_hermiteIndices_eq_controllabilityRank A B).trans_le
    (controllabilityRank_le A B)
  rw [Fin.sum_univ_two, Fintype.card_fin] at h; exact h

private lemma controllabilityIndices_fin_two_of_kronecker {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin 2) K} {a b : ℕ}
    (hκ : kroneckerIndices A B = ![a, b]) :
    controllabilityIndices A B = if b ≤ a then ![a, b] else ![b, a] := by
  have hperm : List.Perm (List.ofFn (controllabilityIndices A B)) [a, b] := by
    have hp := (List.Perm.of_eq (controllabilityIndices_eq_mergeSort_kroneckerIndices A B)).trans
      (List.mergeSort_perm _ _)
    rw [hκ] at hp; simpa [List.ofFn_succ] using hp
  have hp1 : (List.ofFn (controllabilityIndices A B)).Pairwise (fun x y ↦ y ≤ x) := by
    rw [List.pairwise_ofFn]; intro _ _ hij; exact controllabilityIndices_antitone A B hij.le
  by_cases hab : b ≤ a
  · simp only [hab, ↓reduceIte]
    have hlist := hperm.eq_of_pairwise' hp1 (by simp [hab])
    ext j; fin_cases j <;> [exact congrArg (·[0]!) hlist; exact congrArg (·[1]!) hlist]
  · simp only [hab, ↓reduceIte]
    have hba : a ≤ b := (not_le.mp hab).le
    have hperm' : List.Perm (List.ofFn (controllabilityIndices A B)) [b, a] :=
      hperm.trans (List.Perm.swap b a [])
    have hlist := hperm'.eq_of_pairwise' hp1 (by simp [hba])
    ext j; fin_cases j <;> [exact congrArg (·[0]!) hlist; exact congrArg (·[1]!) hlist]

/-- **Strict-extension witness for full-feedback uniform ensemble reachability**: on the planar
Jordan arc `K = [0, 1] ⊂ ℂ` (`n = 3`, `m = 2`), the pair `A(θ) = [[0, 1, 0], [0, 0, 0], [0, 0, 0]]`
and `B(θ) = [[0, 0], [θ, 1], [1, 0]]` has constant controllability indices `![2, 1]` summing to `3`
everywhere on `K`, yet its Kronecker indices jump from `![1, 2]` at `θ = 0` to `![2, 1]` at
`θ = 1` (so `(A, B)` is not restricted feedback equivalent to any constant pair), while full
feedback transforms `(A, B)` into a uniformly ensemble reachable system. -/
theorem remark1_strict_extension_witness :
    let K : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
    let A : C(K, Matrix (Fin 3) (Fin 3) ℂ) := ContinuousMap.const K
      (Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then 1 else 0)
    let B : C(K, Matrix (Fin 3) (Fin 2) ℂ) :=
      ⟨fun θ ↦ Matrix.of fun i : Fin 3 ↦ fun j : Fin 2 ↦
        if i = 1 ∧ j = 0 then (θ : ℂ) else if (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 0) then 1 else 0,
       continuous_matrix fun i j ↦ by
         dsimp only [of_apply]
         split_ifs <;> [exact continuous_subtype_val; exact continuous_const;
           exact continuous_const]⟩
    Complex.IsJordanArc K ∧
      (∀ θ : K, controllabilityIndices (A θ) (B θ) = ![2, 1]) ∧
      (∃ θ₀ θ₁ : K, kroneckerIndices (A θ₀) (B θ₀) ≠ kroneckerIndices (A θ₁) (B θ₁)) ∧
      (∀ A₀ : Matrix (Fin 3) (Fin 3) ℂ, ∀ B₀ : Matrix (Fin 3) (Fin 2) ℂ,
        ¬ RestrictedFeedbackEquiv A B (ContinuousMap.const K A₀) (ContinuousMap.const K B₀)) ∧
      ∃ g : FullFeedback K 3 2 ℂ,
        IsContinuousUniformEnsembleReachable (fun θ ↦ (g • (A, B)).1 θ)
          (fun θ ↦ (g • (A, B)).2 θ) := by
  intro K A B
  have hK : Complex.IsJordanArc K := Complex.isJordanArc_ofReal_Icc
  have hk_at : ∀ θ : K, kroneckerIndices (A θ) (B θ) =
      if (θ : ℂ) = 0 then ![1, 2] else ![2, 1] := fun θ ↦ by
    have hb0 : (B θ).col 0 = ![0, (θ : ℂ), 1] := by ext i; fin_cases i <;> simp [B]
    have hb1 : (B θ).col 1 = ![0, 1, 0] := by ext i; fin_cases i <;> simp [B]
    have h10 : A θ *ᵥ (B θ).col 0 = ![(θ : ℂ), 0, 0] := by
      rw [hb0]; ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
    have h11 : A θ *ᵥ (B θ).col 1 = ![1, 0, 0] := by
      rw [hb1]; ext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
    have hp00 : IsKroneckerPivot (A θ) (B θ) 0 0 :=
      isKroneckerPivot_of_linearMap _ _ (LinearMap.proj 2) (by simp [hb0]) fun q hq ↦ by
        rw [Prod.Lex.lt_iff] at hq; rcases hq with h | ⟨_, h⟩ <;> exact absurd h (Fin.not_lt_zero _)
    let φ01 : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 1 - (θ : ℂ) • LinearMap.proj 2
    have hp01 : IsKroneckerPivot (A θ) (B θ) 0 1 :=
      isKroneckerPivot_of_linearMap _ _ φ01 (by simp [φ01, hb1]) fun q hq ↦ by
        rw [Prod.Lex.lt_iff] at hq; dsimp only [ofLex_toLex] at hq
        rcases hq with h | ⟨h1, h2⟩
        · exact absurd h (Fin.not_lt_zero _)
        · have hq_eq : q = toLex (0, 0) :=
            ofLex.injective (Prod.ext h1 (Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp h2))))
          rw [hq_eq]; simp [φ01, hb0]
    have hk0_ge := (isKroneckerPivot_iff_val_lt (A θ) (B θ) 0 0).mp hp00
    have hk1_ge := (isKroneckerPivot_iff_val_lt (A θ) (B θ) 0 1).mp hp01
    have hsum_le := sum_kroneckerIndices_fin_two_le (A θ) (B θ)
    by_cases hθ : (θ : ℂ) = 0
    · simp only [hθ, ↓reduceIte]
      have hp11 : IsKroneckerPivot (A θ) (B θ) 1 1 :=
        isKroneckerPivot_of_linearMap _ _ (LinearMap.proj 0) (by simp [h11]) fun q hq ↦ by
          rcases lex_lt_one_one_cases hq with hq1 | rfl
          · rw [hq1, Fin.val_zero, pow_zero, one_mulVec]; generalize (ofLex q).2 = j
            fin_cases j <;> simp [hb0, hb1]
          · simp [h10, hθ]
      have := (isKroneckerPivot_iff_val_lt (A θ) (B θ) 1 1).mp hp11
      ext j; fin_cases j <;> simp <;> omega
    · simp only [hθ, ↓reduceIte]
      have hp10 : IsKroneckerPivot (A θ) (B θ) 1 0 :=
        isKroneckerPivot_of_linearMap _ _ (LinearMap.proj 0) (by simp [h10, hθ]) fun q hq ↦ by
          rw [lex_lt_one_zero_fst' hq, Fin.val_zero, pow_zero, one_mulVec]
          generalize (ofLex q).2 = j; fin_cases j <;> simp [hb0, hb1]
      have := (isKroneckerPivot_iff_val_lt (A θ) (B θ) 1 0).mp hp10
      ext j; fin_cases j <;> simp <;> omega
  have hc_const : ∀ θ : K, controllabilityIndices (A θ) (B θ) = ![2, 1] := fun θ ↦ by
    have hk := hk_at θ
    by_cases hθ : (θ : ℂ) = 0 <;> simp only [hθ, ↓reduceIte] at hk
    · simpa using controllabilityIndices_fin_two_of_kronecker hk
    · simpa using controllabilityIndices_fin_two_of_kronecker hk
  let θ₀ : K := ⟨0, 0, ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero⟩
  let θ₁ : K := ⟨1, 1, ⟨zero_le_one, le_rfl⟩, Complex.ofReal_one⟩
  have hjump : kroneckerIndices (A θ₀) (B θ₀) ≠ kroneckerIndices (A θ₁) (B θ₁) := by
    have h0 := hk_at θ₀; have h1 := hk_at θ₁
    simp only [θ₀, θ₁, one_ne_zero, ↓reduceIte] at h0 h1
    intro heq; have := congrFun (h0.symm.trans (heq.trans h1)) 0; norm_num at this
  have hnot_restr : ∀ A₀ B₀,
      ¬ RestrictedFeedbackEquiv A B (ContinuousMap.const K A₀) (ContinuousMap.const K B₀) :=
    fun A₀ B₀ hr ↦ hjump ((kroneckerIndices_eq_of_restrictedFeedbackEquiv hr θ₀).trans
      (kroneckerIndices_eq_of_restrictedFeedbackEquiv hr θ₁).symm)
  have hsum : (∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i) = 3 := by decide
  obtain ⟨g, _, _, hcont_uer, _⟩ := multi_uer_fullFeedback_of_isJordanArc hK A B hc_const hsum
  exact ⟨hK, hc_const, ⟨θ₀, θ₁, hjump⟩, hnot_restr, g, hcont_uer⟩

private lemma mulVec_four (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    M *ᵥ v = ![∑ j, M 0 j * v j, ∑ j, M 1 j * v j, ∑ j, M 2 j * v j, ∑ j, M 3 j * v j] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Parameter-dependent `4 × 4` state matrix `A₁(θ)` on `ℝ` with constant Kronecker and
controllability indices `(2, 2)` and jumping Hermite indices. -/
@[expose] def ex1A₁ (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦ match i, j with
  | 0, 1 => 1 | 1, 0 => 2 * θ ^ 2 | 1, 3 => 2 * θ | 2, 3 => 1 | 3, 1 => -2 * θ | _, _ => 0

theorem ex1A₁_def (θ : ℝ) : ex1A₁ θ = Matrix.of fun i j ↦ match i, j with
  | 0, 1 => 1 | 1, 0 => 2 * θ ^ 2 | 1, 3 => 2 * θ | 2, 3 => 1 | 3, 1 => -2 * θ | _, _ => 0 := rfl

@[simp, grind =] theorem ex1A₁_apply (θ : ℝ) (i j : Fin 4) : ex1A₁ θ i j = match i, j with
  | 0, 1 => 1 | 1, 0 => 2 * θ ^ 2 | 1, 3 => 2 * θ | 2, 3 => 1 | 3, 1 => -2 * θ | _, _ => 0 := rfl

/-- Constant `4 × 2` input matrix `B₁` paired with `ex1A₁`. -/
@[expose] def ex1B₁ : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 1, 0 => 1 | 3, 1 => 1 | _, _ => 0

theorem ex1B₁_def :
    ex1B₁ = Matrix.of fun i j ↦ match i, j with | 1, 0 => 1 | 3, 1 => 1 | _, _ => 0 := rfl

@[simp, grind =] theorem ex1B₁_apply (i : Fin 4) (j : Fin 2) :
    ex1B₁ i j = match i, j with | 1, 0 => 1 | 3, 1 => 1 | _, _ => 0 := rfl

/-- Exact 8 columns of the Kalman reachability matrix `[B₁, A₁ B₁, A₁² B₁, A₁³ B₁]` for
`(ex1A₁ θ, ex1B₁)`, including the `-2 * θ ^ 2` and `4 * θ ^ 3` entries in `A₁² b₁` and `A₁³ b₁`. -/
theorem ex1_kalman_cols₁ (θ : ℝ) :
    ex1B₁.col 0 = ![0, 1, 0, 0] ∧ ex1B₁.col 1 = ![0, 0, 0, 1] ∧
    ex1A₁ θ *ᵥ ex1B₁.col 0 = ![1, 0, 0, -2 * θ] ∧ ex1A₁ θ *ᵥ ex1B₁.col 1 = ![0, 2 * θ, 1, 0] ∧
    ex1A₁ θ ^ 2 *ᵥ ex1B₁.col 0 = ![0, -2 * θ ^ 2, -2 * θ, 0] ∧
    ex1A₁ θ ^ 2 *ᵥ ex1B₁.col 1 = ![2 * θ, 0, 0, -4 * θ ^ 2] ∧
    ex1A₁ θ ^ 3 *ᵥ ex1B₁.col 0 = ![-2 * θ ^ 2, 0, 0, 4 * θ ^ 3] ∧
    ex1A₁ θ ^ 3 *ᵥ ex1B₁.col 1 = ![0, -4 * θ ^ 3, -4 * θ ^ 2, 0] := by
  have hb0 : ex1B₁.col 0 = ![0, 1, 0, 0] := by ext i; fin_cases i <;> simp
  have hb1 : ex1B₁.col 1 = ![0, 0, 0, 1] := by ext i; fin_cases i <;> simp
  have h10 : ex1A₁ θ *ᵥ ex1B₁.col 0 = ![1, 0, 0, -2 * θ] := by
    rw [hb0]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h11 : ex1A₁ θ *ᵥ ex1B₁.col 1 = ![0, 2 * θ, 1, 0] := by
    rw [hb1]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h20 : ex1A₁ θ ^ 2 *ᵥ ex1B₁.col 0 = ![0, -2 * θ ^ 2, -2 * θ, 0] := by
    rw [pow_two, ← mulVec_mulVec, h10, mulVec_four]; simp [Fin.sum_univ_four]; ring
  have h21 : ex1A₁ θ ^ 2 *ᵥ ex1B₁.col 1 = ![2 * θ, 0, 0, -4 * θ ^ 2] := by
    rw [pow_two, ← mulVec_mulVec, h11, mulVec_four]; simp [Fin.sum_univ_four]; ring
  have h30 : ex1A₁ θ ^ 3 *ᵥ ex1B₁.col 0 = ![-2 * θ ^ 2, 0, 0, 4 * θ ^ 3] := by
    rw [pow_succ', ← mulVec_mulVec, h20, mulVec_four]; simp [Fin.sum_univ_four]; ring
  have h31 : ex1A₁ θ ^ 3 *ᵥ ex1B₁.col 1 = ![0, -4 * θ ^ 3, -4 * θ ^ 2, 0] := by
    rw [pow_succ', ← mulVec_mulVec, h21, mulVec_four]; simp [Fin.sum_univ_four]; ring
  exact ⟨hb0, hb1, h10, h11, h20, h21, h30, h31⟩

/-- The Kronecker indices `kroneckerIndices (ex1A₁ θ) ex1B₁` equal `![2, 2]` identically on
`[-1, 1]`. -/
theorem kroneckerIndices_ex1₁ (θ : Set.Icc (-1 : ℝ) 1) :
    kroneckerIndices (ex1A₁ (θ : ℝ)) ex1B₁ = ![2, 2] := by
  obtain ⟨hb0, hb1, h10, h11, _⟩ := ex1_kalman_cols₁ (θ : ℝ)
  have hpiv10 : IsKroneckerPivot (ex1A₁ (θ : ℝ)) ex1B₁ 1 0 :=
    isKroneckerPivot_of_linearMap _ _ (LinearMap.proj 0) (by simp [h10]) fun q hq ↦ by
      rcases lex_lt_one_zero_col (ex1A₁ (θ : ℝ)) ex1B₁ q hq with h | h <;> simp [h, hb0, hb1]
  have hpiv11 : IsKroneckerPivot (ex1A₁ (θ : ℝ)) ex1B₁ 1 1 :=
    isKroneckerPivot_of_linearMap _ _ (LinearMap.proj 2) (by simp [h11]) fun q hq ↦ by
      rcases lex_lt_one_one_cases hq with hq1 | rfl
      · rw [hq1, Fin.val_zero, pow_zero, one_mulVec]; generalize (ofLex q).2 = j
        fin_cases j <;> simp [hb0, hb1]
      · simp [h10]
  have hk0 := (isKroneckerPivot_iff_val_lt (ex1A₁ (θ : ℝ)) ex1B₁ 1 0).mp hpiv10
  have hk1 := (isKroneckerPivot_iff_val_lt (ex1A₁ (θ : ℝ)) ex1B₁ 1 1).mp hpiv11
  have hsum := sum_kroneckerIndices_fin_two_le (ex1A₁ (θ : ℝ)) ex1B₁
  ext j; fin_cases j <;> simp <;> omega

/-- The Hermite indices `hermiteIndices (ex1A₁ θ) ex1B₁` equal `![2, 2]` if `θ = 0` and `![3, 1]`
otherwise on `[-1, 1]`. -/
theorem hermiteIndices_ex1₁ (θ : Set.Icc (-1 : ℝ) 1) :
    hermiteIndices (ex1A₁ (θ : ℝ)) ex1B₁ = if (θ : ℝ) = 0 then ![2, 2] else ![3, 1] := by
  obtain ⟨hb0, hb1, h10, _, h20, _, h30, _⟩ := ex1_kalman_cols₁ (θ : ℝ)
  have hsum : hermiteIndices (ex1A₁ (θ : ℝ)) ex1B₁ 0 +
      hermiteIndices (ex1A₁ (θ : ℝ)) ex1B₁ 1 = 4 := by
    have hkr := congrArg (fun v : Fin 2 → ℕ ↦ v 0 + v 1) (kroneckerIndices_ex1₁ θ)
    rw [← Fin.sum_univ_two, sum_kroneckerIndices_eq_controllabilityRank] at hkr
    rw [← Fin.sum_univ_two, sum_hermiteIndices_eq_controllabilityRank, hkr]; norm_num
  by_cases hθ : (θ : ℝ) = 0
  · simp only [hθ, ↓reduceIte]
    have h10' : ex1A₁ (0 : ℝ) *ᵥ ex1B₁.col 0 = ![1, 0, 0, -2 * (0 : ℝ)] := hθ ▸ h10
    have hp01 : IsHermitePivot (ex1A₁ (0 : ℝ)) ex1B₁ 0 1 :=
      isHermitePivot_of_linearMap _ _ (LinearMap.proj 0) (by simp [h10']) fun q hq ↦ by
        rw [lex_lt_zero_one_col _ _ q hq]; simp [hb0]
    have hnp02 : ¬ IsHermitePivot (ex1A₁ (0 : ℝ)) ex1B₁ 0 2 := by
      rw [isHermitePivot_def, Submodule.isGreedyPivot_def, not_not]
      dsimp only [ofLex_toLex, Fin.val_two]
      rw [show ex1A₁ (0 : ℝ) ^ 2 *ᵥ ex1B₁.col 0 = 0 by
        have h' := hθ ▸ h20; rw [h']; ext i; fin_cases i <;> simp]; simp
    have := (isHermitePivot_iff_val_lt (ex1A₁ (0 : ℝ)) ex1B₁ 0 1).mp hp01
    have : ¬ (2 < hermiteIndices (ex1A₁ (0 : ℝ)) ex1B₁ 0) :=
      fun h ↦ hnp02 ((isHermitePivot_iff_val_lt _ _ 0 2).mpr h)
    rw [hθ] at hsum; ext j; fin_cases j <;> simp <;> omega
  · simp only [hθ, ↓reduceIte]
    have hp02 : IsHermitePivot (ex1A₁ (θ : ℝ)) ex1B₁ 0 2 :=
      isHermitePivot_of_linearMap _ _ (LinearMap.proj 2) (by simp [h20, hθ]) fun q hq ↦ by
        rcases lex_lt_zero_two_cases hq with rfl | rfl
        · simp [hb0]
        · simp [h10]
    have hnp03 : ¬ IsHermitePivot (ex1A₁ (θ : ℝ)) ex1B₁ 0 3 := by
      rw [isHermitePivot_def, Submodule.isGreedyPivot_def, not_not]; dsimp only [ofLex_toLex]
      change ex1A₁ (θ : ℝ) ^ 3 *ᵥ ex1B₁.col 0 ∈ _
      rw [show ex1A₁ (θ : ℝ) ^ 3 *ᵥ ex1B₁.col 0 =
          (-2 * (θ : ℝ) ^ 2) • (ex1A₁ (θ : ℝ) ^ 1 *ᵥ ex1B₁.col 0) by
        rw [h30, pow_one, h10]; ext i; fin_cases i <;> simp; ring]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨toLex (0, 1), Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, by decide⟩), rfl⟩)
    let φ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := (2 * (θ : ℝ)) • LinearMap.proj 0 + LinearMap.proj 3
    have hp10 : IsHermitePivot (ex1A₁ (θ : ℝ)) ex1B₁ 1 0 :=
      isHermitePivot_of_linearMap _ _ φ (by simp [φ, hb1]) fun q hq ↦ by
        rw [Prod.Lex.lt_iff] at hq; dsimp only [ofLex_toLex] at hq
        rcases hq with h | ⟨_, h2⟩
        · rw [(Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp h)) : (ofLex q).1 = 0)]
          generalize (ofLex q).2 = k; fin_cases k
          · simp [φ, hb0]
          · simp [φ, h10]
          · simp [φ, h20]
          · simp [φ, h30]; ring
        · exact absurd h2 (Fin.not_lt_zero _)
    have := (isHermitePivot_iff_val_lt (ex1A₁ (θ : ℝ)) ex1B₁ 0 2).mp hp02
    have := (isHermitePivot_iff_val_lt (ex1A₁ (θ : ℝ)) ex1B₁ 1 0).mp hp10
    have : ¬ (3 < hermiteIndices (ex1A₁ (θ : ℝ)) ex1B₁ 0) :=
      fun h ↦ hnp03 ((isHermitePivot_iff_val_lt _ _ 0 3).mpr h)
    ext j; fin_cases j <;> simp <;> omega

/-- The controllability indices `controllabilityIndices (ex1A₁ θ) ex1B₁` equal `![2, 2]` constantly
on `[-1, 1]`. -/
theorem controllabilityIndices_ex1₁ (θ : Set.Icc (-1 : ℝ) 1) :
    controllabilityIndices (ex1A₁ (θ : ℝ)) ex1B₁ = ![2, 2] := by
  simpa using controllabilityIndices_fin_two_of_kronecker (kroneckerIndices_ex1₁ θ)

/-- Parameter-dependent `4 × 4` state matrix `A₂(θ)` on `ℝ` with constant Hermite indices `(3, 1)`
and jumping Kronecker and controllability indices. -/
@[expose] noncomputable def ex1A₂ (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
  match i, j with
  | 0, 2 => 2 | 0, 3 => θ ^ 2 - 1 / 2 | 1, 0 => 1 | 1, 3 => 1 | 2, 1 => 1 | _, _ => 0

theorem ex1A₂_def (θ : ℝ) : ex1A₂ θ = Matrix.of fun i j ↦ match i, j with
  | 0, 2 => 2 | 0, 3 => θ ^ 2 - 1 / 2 | 1, 0 => 1 | 1, 3 => 1 | 2, 1 => 1 | _, _ => 0 := rfl

@[simp, grind =] theorem ex1A₂_apply (θ : ℝ) (i j : Fin 4) : ex1A₂ θ i j = match i, j with
  | 0, 2 => 2 | 0, 3 => θ ^ 2 - 1 / 2 | 1, 0 => 1 | 1, 3 => 1 | 2, 1 => 1 | _, _ => 0 := rfl

/-- Constant `4 × 2` input matrix `B₂` paired with `ex1A₂`. -/
@[expose] def ex1B₂ : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 1, 0 => 1 | 3, 1 => 1 | _, _ => 0

theorem ex1B₂_def :
    ex1B₂ = Matrix.of fun i j ↦ match i, j with | 1, 0 => 1 | 3, 1 => 1 | _, _ => 0 := rfl

@[simp, grind =] theorem ex1B₂_apply (i : Fin 4) (j : Fin 2) :
    ex1B₂ i j = match i, j with | 1, 0 => 1 | 3, 1 => 1 | _, _ => 0 := rfl

/-- Exact 8 columns of the Kalman reachability matrix `[B₂, A₂ B₂, A₂² B₂, A₂³ B₂]` for
`(ex1A₂ θ, ex1B₂)`. -/
theorem ex1_kalman_cols₂ (θ : ℝ) :
    ex1B₂.col 0 = ![0, 1, 0, 0] ∧ ex1B₂.col 1 = ![0, 0, 0, 1] ∧
    ex1A₂ θ *ᵥ ex1B₂.col 0 = ![0, 0, 1, 0] ∧
    ex1A₂ θ *ᵥ ex1B₂.col 1 = ![θ ^ 2 - 1 / 2, 1, 0, 0] ∧
    ex1A₂ θ ^ 2 *ᵥ ex1B₂.col 0 = ![2, 0, 0, 0] ∧
    ex1A₂ θ ^ 2 *ᵥ ex1B₂.col 1 = ![0, θ ^ 2 - 1 / 2, 1, 0] ∧
    ex1A₂ θ ^ 3 *ᵥ ex1B₂.col 0 = ![0, 2, 0, 0] ∧
    ex1A₂ θ ^ 3 *ᵥ ex1B₂.col 1 = ![2, 0, θ ^ 2 - 1 / 2, 0] := by
  have hb0 : ex1B₂.col 0 = ![0, 1, 0, 0] := by ext i; fin_cases i <;> simp
  have hb1 : ex1B₂.col 1 = ![0, 0, 0, 1] := by ext i; fin_cases i <;> simp
  have h10 : ex1A₂ θ *ᵥ ex1B₂.col 0 = ![0, 0, 1, 0] := by
    rw [hb0, mulVec_four]; simp [Fin.sum_univ_four]
  have h11 : ex1A₂ θ *ᵥ ex1B₂.col 1 = ![θ ^ 2 - 1 / 2, 1, 0, 0] := by
    rw [hb1, mulVec_four]; simp [Fin.sum_univ_four]
  have h20 : ex1A₂ θ ^ 2 *ᵥ ex1B₂.col 0 = ![2, 0, 0, 0] := by
    rw [pow_two, ← mulVec_mulVec, h10, mulVec_four]; simp [Fin.sum_univ_four]
  have h21 : ex1A₂ θ ^ 2 *ᵥ ex1B₂.col 1 = ![0, θ ^ 2 - 1 / 2, 1, 0] := by
    rw [pow_two, ← mulVec_mulVec, h11, mulVec_four]; simp [Fin.sum_univ_four]
  have h30 : ex1A₂ θ ^ 3 *ᵥ ex1B₂.col 0 = ![0, 2, 0, 0] := by
    rw [pow_succ', ← mulVec_mulVec, h20, mulVec_four]; simp [Fin.sum_univ_four]
  have h31 : ex1A₂ θ ^ 3 *ᵥ ex1B₂.col 1 = ![2, 0, θ ^ 2 - 1 / 2, 0] := by
    rw [pow_succ', ← mulVec_mulVec, h21, mulVec_four]; simp [Fin.sum_univ_four]
  exact ⟨hb0, hb1, h10, h11, h20, h21, h30, h31⟩

/-- The Hermite indices `hermiteIndices (ex1A₂ θ) ex1B₂` equal `![3, 1]` constantly on `[-1, 1]`. -/
theorem hermiteIndices_ex1₂ (θ : Set.Icc (-1 : ℝ) 1) :
    hermiteIndices (ex1A₂ (θ : ℝ)) ex1B₂ = ![3, 1] := by
  obtain ⟨hb0, hb1, h10, _, h20, _, h30, _⟩ := ex1_kalman_cols₂ (θ : ℝ)
  have hp02 : IsHermitePivot (ex1A₂ (θ : ℝ)) ex1B₂ 0 2 :=
    isHermitePivot_of_linearMap _ _ (LinearMap.proj 0) (by simp [h20]) fun q hq ↦ by
      rcases lex_lt_zero_two_cases hq with rfl | rfl
      · simp [hb0]
      · simp [h10]
  have hnp03 : ¬ IsHermitePivot (ex1A₂ (θ : ℝ)) ex1B₂ 0 3 := by
    rw [isHermitePivot_def, Submodule.isGreedyPivot_def, not_not]; dsimp only [ofLex_toLex]
    change ex1A₂ (θ : ℝ) ^ 3 *ᵥ ex1B₂.col 0 ∈ _
    rw [show ex1A₂ (θ : ℝ) ^ 3 *ᵥ ex1B₂.col 0 = (2 : ℝ) • ex1B₂.col 0 by
      rw [h30, hb0]; ext i; fin_cases i <;> simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨toLex (0, 0), Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, by decide⟩), by simp⟩)
  have hp10 : IsHermitePivot (ex1A₂ (θ : ℝ)) ex1B₂ 1 0 :=
    isHermitePivot_of_linearMap _ _ (LinearMap.proj 3) (by simp [hb1]) fun q hq ↦ by
      rw [Prod.Lex.lt_iff] at hq; dsimp only [ofLex_toLex] at hq
      rcases hq with h | ⟨_, h2⟩
      · rw [(Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp h)) : (ofLex q).1 = 0)]
        generalize (ofLex q).2 = k; fin_cases k
        · simp [hb0]
        · simp [h10]
        · simp [h20]
        · simp [h30]
      · exact absurd h2 (Fin.not_lt_zero _)
  have := (isHermitePivot_iff_val_lt (ex1A₂ (θ : ℝ)) ex1B₂ 0 2).mp hp02
  have := (isHermitePivot_iff_val_lt (ex1A₂ (θ : ℝ)) ex1B₂ 1 0).mp hp10
  have : ¬ (3 < hermiteIndices (ex1A₂ (θ : ℝ)) ex1B₂ 0) :=
    fun h ↦ hnp03 ((isHermitePivot_iff_val_lt _ _ 0 3).mpr h)
  have := sum_hermiteIndices_fin_two_le (ex1A₂ (θ : ℝ)) ex1B₂
  ext j; fin_cases j <;> simp <;> omega

/-- Exact Kronecker indices of `(ex1A₂ θ, ex1B₂)` on `[-1, 1]`: `![3, 1]` when `θ ^ 2 = 1 / 2`,
and `![2, 2]` when `θ ^ 2 ≠ 1 / 2`. -/
theorem kroneckerIndices_ex1₂ (θ : Set.Icc (-1 : ℝ) 1) :
    kroneckerIndices (ex1A₂ (θ : ℝ)) ex1B₂ =
      if (θ : ℝ) ^ 2 = 1 / 2 then ![3, 1] else ![2, 2] := by
  obtain ⟨hb0, hb1, h10, h11, h20, _⟩ := ex1_kalman_cols₂ (θ : ℝ)
  have hsum : kroneckerIndices (ex1A₂ (θ : ℝ)) ex1B₂ 0 +
      kroneckerIndices (ex1A₂ (θ : ℝ)) ex1B₂ 1 = 4 := by
    have hh := congrArg (fun v : Fin 2 → ℕ ↦ v 0 + v 1) (hermiteIndices_ex1₂ θ)
    rw [← Fin.sum_univ_two, sum_hermiteIndices_eq_controllabilityRank] at hh
    rw [← Fin.sum_univ_two, sum_kroneckerIndices_eq_controllabilityRank, hh]; norm_num
  have hp10 : IsKroneckerPivot (ex1A₂ (θ : ℝ)) ex1B₂ 1 0 :=
    isKroneckerPivot_of_linearMap _ _ (LinearMap.proj 2) (by simp [h10]) fun q hq ↦ by
      rcases lex_lt_one_zero_col (ex1A₂ (θ : ℝ)) ex1B₂ q hq with h | h <;> simp [h, hb0, hb1]
  have hk0_ge := (isKroneckerPivot_iff_val_lt (ex1A₂ (θ : ℝ)) ex1B₂ 1 0).mp hp10
  have hp01 : IsKroneckerPivot (ex1A₂ (θ : ℝ)) ex1B₂ 0 1 :=
    isKroneckerPivot_of_linearMap _ _ (LinearMap.proj 3) (by simp [hb1]) fun q hq ↦ by
      rw [Prod.Lex.lt_iff] at hq; dsimp only [ofLex_toLex] at hq
      rcases hq with h | ⟨h1, h2⟩
      · exact absurd h (Fin.not_lt_zero _)
      · have hq_eq : q = toLex (0, 0) :=
          ofLex.injective (Prod.ext h1 (Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp h2))))
        rw [hq_eq]; simp [hb0]
  have hk1_ge := (isKroneckerPivot_iff_val_lt (ex1A₂ (θ : ℝ)) ex1B₂ 0 1).mp hp01
  by_cases hθ : (θ : ℝ) ^ 2 = 1 / 2
  · simp only [hθ, ↓reduceIte]
    have hnp11 : ¬ IsKroneckerPivot (ex1A₂ (θ : ℝ)) ex1B₂ 1 1 := by
      rw [isKroneckerPivot_def, Submodule.isGreedyPivot_def, not_not]; dsimp only [ofLex_toLex]
      change ex1A₂ (θ : ℝ) ^ 1 *ᵥ ex1B₂.col 1 ∈ _
      rw [show ex1A₂ (θ : ℝ) ^ 1 *ᵥ ex1B₂.col 1 = ex1B₂.col 0 by
        rw [pow_one, h11, hb0, hθ]; norm_num]
      exact Submodule.subset_span ⟨toLex (0, 0), Prod.Lex.lt_iff.mpr (Or.inl (by decide)), by simp⟩
    have hp20 : IsKroneckerPivot (ex1A₂ (θ : ℝ)) ex1B₂ 2 0 :=
      isKroneckerPivot_of_linearMap _ _ (LinearMap.proj 0) (by simp [h20]) fun q hq ↦ by
        rw [Prod.Lex.lt_iff] at hq; dsimp only [ofLex_toLex] at hq
        rcases hq with h | ⟨_, h2⟩
        · have hlt : ((ofLex q).1 : ℕ) < 2 := h; interval_cases hk : ((ofLex q).1 : ℕ)
          · rw [pow_zero, one_mulVec]; generalize (ofLex q).2 = j; fin_cases j <;> simp [hb0, hb1]
          · rw [pow_one]; generalize (ofLex q).2 = j; fin_cases j <;> simp [h10, h11, hθ]
        · exact absurd h2 (Fin.not_lt_zero _)
    have := (isKroneckerPivot_iff_val_lt (ex1A₂ (θ : ℝ)) ex1B₂ 2 0).mp hp20
    have : ¬ (1 < kroneckerIndices (ex1A₂ (θ : ℝ)) ex1B₂ 1) :=
      fun h ↦ hnp11 ((isKroneckerPivot_iff_val_lt _ _ 1 1).mpr h)
    ext j; fin_cases j <;> simp <;> omega
  · simp only [hθ, ↓reduceIte]
    have hp11 : IsKroneckerPivot (ex1A₂ (θ : ℝ)) ex1B₂ 1 1 :=
      isKroneckerPivot_of_linearMap _ _ (LinearMap.proj 0)
        (by rw [Fin.val_one, pow_one, h11]; simp only [LinearMap.proj_apply, cons_val_zero]
            exact sub_ne_zero.mpr hθ)
        fun q hq ↦ by
          rcases lex_lt_one_one_cases hq with hq1 | rfl
          · rw [hq1, Fin.val_zero, pow_zero, one_mulVec]; generalize (ofLex q).2 = j
            fin_cases j <;> simp [hb0, hb1]
          · simp [h10]
    have hk1_ge2 := (isKroneckerPivot_iff_val_lt (ex1A₂ (θ : ℝ)) ex1B₂ 1 1).mp hp11
    ext j; fin_cases j <;> simp <;> omega

/-- Exact controllability indices of `(ex1A₂ θ, ex1B₂)` on `[-1, 1]`: `![3, 1]` when
`θ ^ 2 = 1 / 2` and `![2, 2]` otherwise. -/
theorem controllabilityIndices_ex1₂ (θ : Set.Icc (-1 : ℝ) 1) :
    controllabilityIndices (ex1A₂ (θ : ℝ)) ex1B₂ =
      if (θ : ℝ) ^ 2 = 1 / 2 then ![3, 1] else ![2, 2] := by
  have hk := kroneckerIndices_ex1₂ θ
  by_cases hθ : (θ : ℝ) ^ 2 = 1 / 2 <;> simp only [hθ, ↓reduceIte] at hk ⊢ <;>
    simpa using controllabilityIndices_fin_two_of_kronecker hk

/-- **Swapped-case counterexample for `(ex1A₂, ex1B₂)`**: `θ = 0` satisfies `θ ^ 2 ≠ 1 / 2` yet
`kroneckerIndices = ![2, 2] ≠ ![3, 1]`, while `θ = √(1 / 2) ∈ [-1, 1]` satisfies `θ ^ 2 = 1 / 2`
yet `kroneckerIndices = ![3, 1] ≠ ![2, 2]`. -/
theorem ex1b_paper_formula_counterexample :
    let θ₀ : Set.Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
    let θ₁ : Set.Icc (-1 : ℝ) 1 := ⟨Real.sqrt (1 / 2),
      by have := Real.sqrt_nonneg (1 / 2 : ℝ); linarith, by rw [Real.sqrt_le_one]; norm_num⟩
    ((θ₀ : ℝ) ^ 2 ≠ 1 / 2 ∧ kroneckerIndices (ex1A₂ (θ₀ : ℝ)) ex1B₂ = ![2, 2] ∧
      kroneckerIndices (ex1A₂ (θ₀ : ℝ)) ex1B₂ ≠ ![3, 1]) ∧
    ((θ₁ : ℝ) ^ 2 = 1 / 2 ∧ kroneckerIndices (ex1A₂ (θ₁ : ℝ)) ex1B₂ = ![3, 1] ∧
      kroneckerIndices (ex1A₂ (θ₁ : ℝ)) ex1B₂ ≠ ![2, 2]) := by
  intro θ₀ θ₁
  have hsq0 : (θ₀ : ℝ) ^ 2 ≠ 1 / 2 := by dsimp [θ₀]; norm_num
  have hsq1 : (θ₁ : ℝ) ^ 2 = 1 / 2 := by dsimp [θ₁]; exact Real.sq_sqrt (by norm_num)
  have hk0 := kroneckerIndices_ex1₂ θ₀; have hk1 := kroneckerIndices_ex1₂ θ₁
  simp only [hsq0, ↓reduceIte] at hk0; simp only [hsq1, ↓reduceIte] at hk1
  exact ⟨⟨hsq0, hk0, fun h ↦ by have h0 := congrFun (hk0.symm.trans h) 0; norm_num at h0⟩,
    ⟨hsq1, hk1, fun h ↦ by have h0 := congrFun (hk1.symm.trans h) 0; norm_num at h0⟩⟩

end ExampleOne

end Papers.arxiv_2106_00658
