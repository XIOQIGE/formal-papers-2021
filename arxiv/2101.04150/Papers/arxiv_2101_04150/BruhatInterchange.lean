module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard A. Brualdi, Geir Dahl,
   "Sign-restricted matrices of 0's, 1's, and −1's", arXiv:2101.04150 (arXiv:2101.04150v1),
   https://arxiv.org/abs/2101.04150, DOI: https://doi.org/10.1016/j.laa.2021.01.001. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GaleRyser.Interchange
public import Papers.arxiv_2101_04150.CornerSum

/-!
# Bruhat Interchanges and Connectivity in $\mathcal{A}(R, \mathbf{1})$

Combinatorial transition theory for the Bruhat partial order $\le_B$ on $\{0, 1\}$-matrices with
unit column sums, formalizing lines 1036--1075 of Section 4 of Brualdi and Dahl (2021):

1. **Bruhat interchanges (`IsBruhatInterchangeStep`)**: elementary $2 \times 2$ replacements
   $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix} \to \begin{bmatrix} 1 & 0 \\ 0 & 1 \end{bmatrix}$
   on rows $i_1 < i_2$ and columns $j_1 < j_2$, preservation of `{0, 1}`-entries, line sums, and
   `IsNonnegSignRestricted`, explicit rectangular indicator formula for `cornerSum`,
   strict Bruhat decrease $C' <_B C$, and strict increase of $\sum_{i,j} \Sigma(C)_{i,j}$.
2. **Bruhat interchange connectivity in $\mathcal{A}(R, \mathbf{1})$
   (`bruhatLE_iff_reflTransGen_isBruhatInterchangeStep`)**: for $\{0, 1\}$-matrices $A, C$
   with identical row sums $R$ and all column sums equal to $1$, $A \le_B C$ holds if and only if
   $C$ can be transformed into $A$ by a finite sequence of Bruhat interchanges, together with
   nonemptiness of $\mathcal{A}(R, \mathbf{1})$ for nonnegative $R$ summing to $n$, the explicit
   sequence formulation, and the specialization to permutation matrices
   (`IntPermutationMatrix`).

## Main declarations

* Bruhat interchanges: `cornerSum_interchangeDelta_of_lt`,
  `cornerSum_add_interchangeDelta_of_lt`, `sum_cornerSum_interchangeDelta_of_lt`,
  `IsBruhatInterchangeStep`, `isBruhatInterchangeStep_def`,
  `isBruhatInterchangeStep_iff`, `IsBruhatInterchangeStep.isInterchangeStep`,
  `IsBruhatInterchangeStep.rowSum_eq`, `IsBruhatInterchangeStep.colSum_eq`,
  `IsBruhatInterchangeStep.isZeroOneValued`,
  `IsBruhatInterchangeStep.isNonnegSignRestricted`,
  `IsBruhatInterchangeStep.exists_cornerSum_eq`,
  `IsBruhatInterchangeStep.bruhatLE`, `IsBruhatInterchangeStep.ne`,
  `IsBruhatInterchangeStep.sum_cornerSum_lt`.
* Connectivity in $\mathcal{A}(R, \mathbf{1})$:
  `first_diff_of_bruhatLE_of_ne`,
  `exists_bruhatInterchangeStep_of_exists_zero_diff`,
  `exists_isZeroOneValued_rowSum_colSum_const_one`,
  `bruhatLE_iff_reflTransGen_isBruhatInterchangeStep`,
  `nonempty_and_bruhatLE_iff_reflTransGen_isBruhatInterchangeStep`,
  `exists_bruhatInterchange_seq`,
  `IntPermutationMatrix.le_iff_reflTransGen_isBruhatInterchangeStep`,
  `exists_bruhatInterchange_two_steps_fin3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04150v1`), Section 4
(``,
lines 1036--1075):
* Lines 1036--1047 (Bruhat interchange definition and basic properties):
  `IsBruhatInterchangeStep`, `cornerSum_add_interchangeDelta_of_lt`,
  `IsBruhatInterchangeStep.bruhatLE`, `IsBruhatInterchangeStep.sum_cornerSum_lt`.
* Lemma 4.6 (``, lines 1049--1075):
  `exists_isZeroOneValued_rowSum_colSum_const_one`,
  `bruhatLE_iff_reflTransGen_isBruhatInterchangeStep`,
  `nonempty_and_bruhatLE_iff_reflTransGen_isBruhatInterchangeStep`,
  `exists_bruhatInterchange_seq`.

## Formalization Notes

* **Lemma 4.6 proof (``, lines 1068--1072)**: Line 1068 writes the typo
  $\Sigma(A)_{ij} = \Sigma(A)_{il'} = 0$ and compares $(i, j)$ with $(i, l')$, where
  $\Sigma(C)_{il'} - 1 \ge \Sigma(C)_{ij}$ can fail when $l' < t$ (e.g., on $3 \times 3$
  permutation matrices). Choosing $t > l_0$ minimal with $\Sigma(A)_{kt} = \Sigma(C)_{kt}$, $l < t$
  maximal with $A_{kl} = 1$, and comparing $(i, j)$ with $(i, t)$ makes the statement of Lemma 4.6
  unconditionally valid (`bruhatLE_iff_reflTransGen_isBruhatInterchangeStep`).
-/

@[expose] public section

namespace Papers.arxiv_2101_04150

open Finset Relation Matrix

/-! ### 1. Bruhat interchanges and corner-sum perturbations -/

section BruhatInterchangeStep

private lemma sum_le_sub_indicator_of_lt {k : ℕ} {a b : Fin k} (hab : a < b) (x : Fin k) :
    (∑ p : Fin k with p ≤ x, ((if p = a then (1 : ℤ) else 0) - (if p = b then 1 else 0))) =
      if a ≤ x ∧ x < b then 1 else 0 := by
  rw [sum_sub_distrib]
  have hind (c : Fin k) :
      (∑ p : Fin k with p ≤ x, if p = c then (1 : ℤ) else 0) = if c ≤ x then 1 else 0 := by
    by_cases hcx : c ≤ x
    · rw [sum_eq_single c]
      · simp [hcx]
      · intro p _ hne; simp [hne]
      · simp [hcx]
    · rw [sum_eq_zero]
      · simp [hcx]
      · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp
        have hne : p ≠ c := fun hpc ↦ hcx (hpc ▸ hp)
        simp [hne]
  rw [hind a, hind b]
  by_cases ha : a ≤ x <;> by_cases hb : x < b
  · simp [ha, hb, not_le.mpr hb]
  · simp [ha, hb, not_lt.mp hb]
  · have hbx : ¬ b ≤ x := fun hbx ↦ ha (le_trans (le_of_lt hab) hbx); simp [ha, hbx]
  · have hbx : ¬ b ≤ x := fun hbx ↦ ha (le_trans (le_of_lt hab) hbx); simp [ha, hbx]

private lemma sum_ite_val_Ico_fin {k a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) :
    (∑ x : Fin k, if a ≤ x.1 ∧ x.1 < b then (1 : ℤ) else 0) = (b : ℤ) - (a : ℤ) := by
  have hlt_sum (c : ℕ) (hck : c ≤ k) :
      (∑ x : Fin k, if x.1 < c then (1 : ℤ) else 0) = (c : ℤ) := by
    rw [sum_boole]
    have hbij : univ.filter (fun x : Fin k ↦ x.1 < c) = univ.map (Fin.castLEEmb hck) := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
      exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
    rw [hbij, card_map, card_fin]
  have hpt : ∀ x : Fin k, (if a ≤ x.1 ∧ x.1 < b then (1 : ℤ) else 0) =
      (if x.1 < b then 1 else 0) - (if x.1 < a then 1 else 0) := fun x ↦ by
    by_cases h1 : a ≤ x.1 <;> by_cases h2 : x.1 < b <;> by_cases h3 : x.1 < a <;>
      simp only [h1, h2, h3, and_self, and_false, false_and, ↓reduceIte] <;> omega
  simp_rw [hpt, sum_sub_distrib, hlt_sum b hbk, hlt_sum a (le_trans hab hbk)]

private lemma sum_rect_indicator {m n a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ ≤ a₂) (ham : a₂ ≤ m) (hb : b₁ ≤ b₂) (hbn : b₂ ≤ n) (f : Fin m → Fin n → ℤ)
    (hf : ∀ i j, f i j = if (a₁ ≤ i.1 ∧ i.1 < a₂) ∧ (b₁ ≤ j.1 ∧ j.1 < b₂) then 1 else 0) :
    ∑ i : Fin m, ∑ j : Fin n, f i j = ((a₂ : ℤ) - (a₁ : ℤ)) * ((b₂ : ℤ) - (b₁ : ℤ)) := by
  have hrow (i : Fin m) : (∑ j : Fin n, f i j) =
      (if a₁ ≤ i.1 ∧ i.1 < a₂ then (1 : ℤ) else 0) * ((b₂ : ℤ) - (b₁ : ℤ)) := by
    by_cases hi : a₁ ≤ i.1 ∧ i.1 < a₂
    · have hpt : ∀ j : Fin n, f i j = if b₁ ≤ j.1 ∧ j.1 < b₂ then 1 else 0 := fun j ↦ by
        rw [hf i j]; simp only [hi, true_and]
      simp_rw [hpt, ite_eq_left_iff.mpr (fun h ↦ absurd hi h), one_mul]
      exact sum_ite_val_Ico_fin hb hbn
    · have hpt : ∀ j : Fin n, f i j = 0 := fun j ↦ by rw [hf i j]; simp [hi]
      simp [hpt, hi]
  simp_rw [hrow, ← sum_mul]
  exact congrArg (· * ((b₂ : ℤ) - (b₁ : ℤ))) (sum_ite_val_Ico_fin ha ham)

/-- Corner-sum formula for `interchangeDelta i₁ i₂ j₁ j₂` when `i₁ < i₂` and `j₁ < j₂`: the `(i, j)`
corner sum equals `1` on `[i₁, i₂) × [j₁, j₂)` and `0` elsewhere. -/
theorem cornerSum_interchangeDelta_of_lt {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (hi : i₁ < i₂) (hj : j₁ < j₂) (i : Fin m) (j : Fin n) :
    (cornerSum (interchangeDelta i₁ i₂ j₁ j₂)) i j =
      if (i₁ ≤ i ∧ i < i₂) ∧ (j₁ ≤ j ∧ j < j₂) then 1 else 0 := by
  rw [cornerSum_apply]; simp only [interchangeDelta_apply, ← mul_sum, ← sum_mul]
  rw [sum_le_sub_indicator_of_lt hi i, sum_le_sub_indicator_of_lt hj j]
  by_cases h1 : i₁ ≤ i ∧ i < i₂ <;> by_cases h2 : j₁ ≤ j ∧ j < j₂ <;> simp [h1, h2]

/-- Adding `interchangeDelta i₁ i₂ j₁ j₂` with `i₁ < i₂` and `j₁ < j₂` increments `cornerSum` by `1`
on `[i₁, i₂) × [j₁, j₂)` and leaves all other corner sums unchanged. -/
theorem cornerSum_add_interchangeDelta_of_lt {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℤ)
    {i₁ i₂ : Fin m} {j₁ j₂ : Fin n} (hi : i₁ < i₂) (hj : j₁ < j₂) (i : Fin m) (j : Fin n) :
    (cornerSum (C + interchangeDelta i₁ i₂ j₁ j₂)) i j =
      (cornerSum C) i j + if (i₁ ≤ i ∧ i < i₂) ∧ (j₁ ≤ j ∧ j < j₂) then 1 else 0 := by
  rw [cornerSum_add, Matrix.add_apply, cornerSum_interchangeDelta_of_lt hi hj]

/-- Total sum of all entries of `(interchangeDelta i₁ i₂ j₁ j₂).cornerSum` when `i₁ < i₂` and
`j₁ < j₂`, equal to `(i₂ - i₁) * (j₂ - j₁)`. -/
theorem sum_cornerSum_interchangeDelta_of_lt {m n : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}
    (hi : i₁ < i₂) (hj : j₁ < j₂) :
    ∑ i, ∑ j, (cornerSum (interchangeDelta i₁ i₂ j₁ j₂)) i j =
      ((i₂.1 : ℤ) - (i₁.1 : ℤ)) * ((j₂.1 : ℤ) - (j₁.1 : ℤ)) :=
  sum_rect_indicator (le_of_lt hi) (le_of_lt i₂.2) (le_of_lt hj) (le_of_lt j₂.2) _
    fun i j ↦ by rw [cornerSum_interchangeDelta_of_lt hi hj]; simp only [Fin.le_def, Fin.lt_def]

/-- A matrix `C'` is obtained from `C` by a single **Bruhat interchange**
(`IsBruhatInterchangeStep C C'`) if `C'` replaces a `2 × 2` submatrix `![![0, 1], ![1, 0]]` on
rows `i₁ < i₂` and columns `j₁ < j₂` of `C` by `![![1, 0], ![0, 1]]`. -/
def IsBruhatInterchangeStep {m n : ℕ} (C C' : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
    i₁ < i₂ ∧ j₁ < j₂ ∧
      C i₁ j₁ = 0 ∧ C i₁ j₂ = 1 ∧ C i₂ j₁ = 1 ∧ C i₂ j₂ = 0 ∧
      C' = C + interchangeDelta i₁ i₂ j₁ j₂

theorem isBruhatInterchangeStep_def {m n : ℕ} (C C' : Matrix (Fin m) (Fin n) ℤ) :
    IsBruhatInterchangeStep C C' ↔
      ∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
        i₁ < i₂ ∧ j₁ < j₂ ∧
          C i₁ j₁ = 0 ∧ C i₁ j₂ = 1 ∧ C i₂ j₁ = 1 ∧ C i₂ j₂ = 0 ∧
          C' = C + interchangeDelta i₁ i₂ j₁ j₂ := Iff.rfl

@[simp, grind =]
theorem isBruhatInterchangeStep_iff {m n : ℕ} {C C' : Matrix (Fin m) (Fin n) ℤ} :
    IsBruhatInterchangeStep C C' ↔
      ∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
        i₁ < i₂ ∧ j₁ < j₂ ∧
          C i₁ j₁ = 0 ∧ C i₁ j₂ = 1 ∧ C i₂ j₁ = 1 ∧ C i₂ j₂ = 0 ∧
          C' = C + interchangeDelta i₁ i₂ j₁ j₂ := Iff.rfl

/-- Computable decidability of `IsBruhatInterchangeStep`. -/
instance instDecidableIsBruhatInterchangeStep {m n : ℕ} (C C' : Matrix (Fin m) (Fin n) ℤ) :
    Decidable (IsBruhatInterchangeStep C C') :=
  have : ∀ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n), Decidable (C' = C + interchangeDelta i₁ i₂ j₁ j₂) :=
    fun _ _ _ _ ↦ inferInstance
  have : ∀ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n),
      Decidable (i₁ < i₂ ∧ j₁ < j₂ ∧ C i₁ j₁ = 0 ∧ C i₁ j₂ = 1 ∧ C i₂ j₁ = 1 ∧ C i₂ j₂ = 0 ∧
        C' = C + interchangeDelta i₁ i₂ j₁ j₂) := fun _ _ _ _ ↦ inferInstance
  decidable_of_iff _ isBruhatInterchangeStep_iff.symm

namespace IsBruhatInterchangeStep

variable {m n : ℕ} {C C' : Matrix (Fin m) (Fin n) ℤ}

/-- Every Bruhat interchange step is an elementary `2 × 2` interchange step. -/
theorem isInterchangeStep (h : IsBruhatInterchangeStep C C') : IsInterchangeStep C C' := by
  rcases h with ⟨i₁, i₂, j₁, j₂, hi, hj, -, -, -, -, hC'⟩
  exact isInterchangeStep_iff.mpr ⟨i₁, i₂, j₁, j₂, hi.ne, hj.ne, hC'⟩

/-- A Bruhat interchange preserves all row sums. -/
theorem rowSum_eq (h : IsBruhatInterchangeStep C C') : C'.rowSum = C.rowSum :=
  h.isInterchangeStep.rowSum_eq.symm

/-- A Bruhat interchange preserves all column sums. -/
theorem colSum_eq (h : IsBruhatInterchangeStep C C') : C'.colSum = C.colSum :=
  h.isInterchangeStep.colSum_eq.symm

/-- Equivalence of `IsZeroOneValued` across a Bruhat interchange step. -/
theorem isZeroOneValued_iff (h : IsBruhatInterchangeStep C C') :
    C'.IsZeroOneValued ↔ C.IsZeroOneValued := by
  rcases h with ⟨i₁, i₂, j₁, j₂, hi, hj, h11, h12, h21, h22, rfl⟩
  simp only [isZeroOneValued_iff]
  refine ⟨fun h' i j ↦ ?_, fun h' i j ↦ ?_⟩
  · by_cases hi1 : i = i₁
    · subst i; by_cases hj1 : j = j₁
      · subst j; exact Or.inl h11
      · by_cases hj2 : j = j₂
        · subst j; exact Or.inr h12
        · have hz := h' i₁ j
          rwa [Matrix.add_apply, interchangeDelta_apply_of_ne_cols _ _ _ hj1 hj2, add_zero] at hz
    · by_cases hi2 : i = i₂
      · subst i; by_cases hj1 : j = j₁
        · subst j; exact Or.inr h21
        · by_cases hj2 : j = j₂
          · subst j; exact Or.inl h22
          · have hz := h' i₂ j
            rwa [Matrix.add_apply, interchangeDelta_apply_of_ne_cols _ _ _ hj1 hj2, add_zero] at hz
      · have hz := h' i j
        rwa [Matrix.add_apply, interchangeDelta_apply_of_ne_rows _ _ _ hi1 hi2, add_zero] at hz
  · by_cases hi1 : i = i₁
    · subst i; by_cases hj1 : j = j₁
      · subst j
        rw [Matrix.add_apply, h11, interchangeDelta_apply_fst_fst hi.ne hj.ne]; exact Or.inr rfl
      · by_cases hj2 : j = j₂
        · subst j
          rw [Matrix.add_apply, h12, interchangeDelta_apply_fst_snd hi.ne hj.ne]; exact Or.inl rfl
        · rw [Matrix.add_apply, interchangeDelta_apply_of_ne_cols _ _ _ hj1 hj2, add_zero]
          exact h' i₁ j
    · by_cases hi2 : i = i₂
      · subst i; by_cases hj1 : j = j₁
        · subst j
          rw [Matrix.add_apply, h21, interchangeDelta_apply_snd_fst hi.ne hj.ne]; exact Or.inl rfl
        · by_cases hj2 : j = j₂
          · subst j
            rw [Matrix.add_apply, h22, interchangeDelta_apply_snd_snd hi.ne hj.ne]; exact Or.inr rfl
          · rw [Matrix.add_apply, interchangeDelta_apply_of_ne_cols _ _ _ hj1 hj2, add_zero]
            exact h' i₂ j
      · rw [Matrix.add_apply, interchangeDelta_apply_of_ne_rows _ _ _ hi1 hi2, add_zero]
        exact h' i j

/-- A Bruhat interchange preserves `{0, 1}`-valuedness. -/
theorem isZeroOneValued (h : IsBruhatInterchangeStep C C') (hC : C.IsZeroOneValued) :
    C'.IsZeroOneValued :=
  h.isZeroOneValued_iff.mpr hC

/-- On `{0, 1}`-matrices, every Bruhat interchange step is a `[0, 1]`-box interchange step. -/
theorem isBoxInterchangeStep (h : IsBruhatInterchangeStep C C') (hC : C.IsZeroOneValued) :
    IsBoxInterchangeStep 0 1 C C' :=
  isBoxInterchangeStep_iff.mpr ⟨(isZeroOneValued_int_iff_icc C).mp hC,
    (isZeroOneValued_int_iff_icc C').mp (h.isZeroOneValued hC), h.isInterchangeStep⟩

/-- Equivalence of `IsNonnegSignRestricted` across a Bruhat interchange step. -/
theorem isNonnegSignRestricted_iff (h : IsBruhatInterchangeStep C C') :
    (IsNonnegSignRestricted C') ↔ (IsNonnegSignRestricted C) := by
  simp only [isNonnegSignRestricted_iff_isZeroOneValued_colSum_le_one, h.isZeroOneValued_iff,
    h.colSum_eq]

/-- A Bruhat interchange preserves `IsNonnegSignRestricted`. -/
theorem isNonnegSignRestricted (h : IsBruhatInterchangeStep C C') (hC : IsNonnegSignRestricted C) :
    (IsNonnegSignRestricted C') :=
  h.isNonnegSignRestricted_iff.mpr hC

/-- Rectangular indicator formula for the corner-sum matrix after a Bruhat interchange step. -/
theorem exists_cornerSum_eq (h : IsBruhatInterchangeStep C C') :
    ∃ (i₁ i₂ : Fin m) (j₁ j₂ : Fin n), i₁ < i₂ ∧ j₁ < j₂ ∧
      ∀ i j, (cornerSum C') i j =
        (cornerSum C) i j + if (i₁ ≤ i ∧ i < i₂) ∧ (j₁ ≤ j ∧ j < j₂) then 1 else 0 := by
  rcases h with ⟨i₁, i₂, j₁, j₂, hi, hj, -, -, -, -, rfl⟩
  exact ⟨i₁, i₂, j₁, j₂, hi, hj, cornerSum_add_interchangeDelta_of_lt C hi hj⟩

/-- A Bruhat interchange moves `C` strictly downward in the Bruhat order (`BruhatLE C' C`). -/
theorem bruhatLE (h : IsBruhatInterchangeStep C C') : BruhatLE C' C := by
  obtain ⟨_, _, _, _, -, -, hcs⟩ := h.exists_cornerSum_eq
  rw [bruhatLE_iff]; intro i j; rw [hcs i j]; split_ifs <;> omega

/-- A Bruhat interchange always produces a distinct matrix (`C' ≠ C`). -/
theorem ne (h : IsBruhatInterchangeStep C C') : C' ≠ C :=
  h.isInterchangeStep.ne.symm

/-- A Bruhat interchange strictly increases the total sum of all corner-sum entries. -/
theorem sum_cornerSum_lt (h : IsBruhatInterchangeStep C C') :
    ∑ i, ∑ j, (cornerSum C) i j < ∑ i, ∑ j, (cornerSum C') i j := by
  rcases h with ⟨i₁, i₂, j₁, j₂, hi, hj, -, -, -, -, rfl⟩
  simp only [cornerSum_add, Matrix.add_apply, sum_add_distrib]
  rw [sum_cornerSum_interchangeDelta_of_lt hi hj]
  have hpos : 0 < ((i₂.1 : ℤ) - (i₁.1 : ℤ)) * ((j₂.1 : ℤ) - (j₁.1 : ℤ)) :=
    mul_pos (by omega) (by omega)
  omega

/-- A Bruhat interchange is strictly asymmetric in the Bruhat order (`¬ BruhatLE C C'`). -/
theorem not_bruhatLE_symm (h : IsBruhatInterchangeStep C C') : ¬ BruhatLE C C' :=
  fun hsymm ↦ h.ne (BruhatLE.antisymm h.bruhatLE hsymm)

end IsBruhatInterchangeStep

end BruhatInterchangeStep

/-! ### 2. Bruhat interchange connectivity in `𝒜(R, 1)` -/

section BruhatConnectivityUnitColSum

private lemma cornerSum_sub_col_of_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) (i : Fin m)
    {j t : Fin n} (hjt : j ≤ t) :
    (cornerSum M) i t - (cornerSum M) i j =
      ∑ p : Fin m with p ≤ i, ∑ q : Fin n with j < q ∧ q ≤ t, M p q := by
  simp only [cornerSum_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  have hdisj : Disjoint (univ.filter fun q : Fin n ↦ q ≤ j)
      (univ.filter fun q : Fin n ↦ j < q ∧ q ≤ t) := by
    rw [disjoint_filter]; intro q _ h1 h2; exact not_lt_of_ge h1 h2.1
  have hunion : (univ.filter fun q : Fin n ↦ q ≤ t) =
      (univ.filter fun q : Fin n ↦ q ≤ j) ∪ (univ.filter fun q : Fin n ↦ j < q ∧ q ≤ t) := by
    ext q; simp only [mem_filter, mem_univ, true_and, mem_union, Fin.le_def, Fin.lt_def]
    have := Fin.le_def.mp hjt; omega
  rw [hunion, sum_union hdisj, add_sub_cancel_left]

private lemma eq_zero_of_colSum_eq_one_of_eq_one {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℤ}
    (h01 : M.IsZeroOneValued) {j : Fin n} (hcol : M.colSum j = 1) {p₁ p₂ : Fin m}
    (hp₁ : M p₁ j = 1) (hne : p₂ ≠ p₁) : M p₂ j = 0 := by
  have h01' := isZeroOneValued_iff.mp h01
  have hnn : ∀ p : Fin m, 0 ≤ M p j := fun p ↦ by rcases h01' p j with h | h <;> omega
  refine (h01' p₂ j).resolve_right fun hp₂ ↦ ?_
  have h2 : (2 : ℤ) ≤ M.colSum j := by
    rw [colSum_apply]
    calc (2 : ℤ) = ∑ p ∈ ({p₂, p₁} : Finset (Fin m)), M p j := by
          rw [sum_pair hne, hp₂, hp₁]; norm_num
      _ ≤ ∑ p : Fin m, M p j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ ↦ hnn p
  omega

/-- For distinct `{0, 1}`-matrices `A ≠ C` with `BruhatLE A C`, locate the lexicographically first
entry `(k, l₀)` where `A` and `C` differ; then `A k l₀ = 1`, `C k l₀ = 0`, and
`A.cornerSum k l₀ = C.cornerSum k l₀ + 1`. -/
theorem first_diff_of_bruhatLE_of_ne {m n : ℕ} {A C : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.IsZeroOneValued) (hC : C.IsZeroOneValued) (hle : BruhatLE A C) (hne : A ≠ C) :
    ∃ (k : Fin m) (l₀ : Fin n), (∀ p < k, ∀ q, A p q = C p q) ∧ (∀ q < l₀, A k q = C k q) ∧
      A k l₀ = 1 ∧ C k l₀ = 0 ∧ (cornerSum A) k l₀ = (cornerSum C) k l₀ + 1 := by
  classical
  have hex_row : (univ.filter fun i : Fin m ↦ ∃ j : Fin n, A i j ≠ C i j).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    refine hne (Matrix.ext fun i j ↦ ?_); by_contra hij
    have hmem : i ∈ univ.filter (fun p : Fin m ↦ ∃ q : Fin n, A p q ≠ C p q) :=
      mem_filter.mpr ⟨mem_univ i, j, hij⟩
    rw [hemp] at hmem; simp at hmem
  let Rset := univ.filter fun i : Fin m ↦ ∃ j : Fin n, A i j ≠ C i j
  let k : Fin m := Rset.min' hex_row
  have hk_mem : ∃ j : Fin n, A k j ≠ C k j := (mem_filter.mp (min'_mem Rset hex_row)).2
  have hk_min : ∀ p < k, ∀ q, A p q = C p q := fun p hp q ↦ by
    by_contra hpq; exact not_lt_of_ge (min'_le Rset p (mem_filter.mpr ⟨mem_univ p, q, hpq⟩)) hp
  obtain ⟨j₀, hj₀⟩ := hk_mem
  let Cset := univ.filter fun j : Fin n ↦ A k j ≠ C k j
  have hex_col : Cset.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_univ j₀, hj₀⟩⟩
  let l₀ : Fin n := Cset.min' hex_col
  have hl₀_ne : A k l₀ ≠ C k l₀ := (mem_filter.mp (min'_mem Cset hex_col)).2
  have hl₀_min : ∀ q < l₀, A k q = C k q := fun q hq ↦ by
    by_contra hqk; exact not_lt_of_ge (min'_le Cset q (mem_filter.mpr ⟨mem_univ q, hqk⟩)) hq
  have hcs_diff : (cornerSum A) k l₀ - (cornerSum C) k l₀ = A k l₀ - C k l₀ := by
    simp only [cornerSum_apply, ← sum_sub_distrib]; rw [sum_eq_single k]
    · rw [sum_eq_single l₀]
      · intro q hq hql₀; simp only [mem_filter, mem_univ, true_and] at hq
        rw [hl₀_min q (lt_of_le_of_ne hq hql₀), sub_self]
      · simp
    · intro p hp hpk; simp only [mem_filter, mem_univ, true_and] at hp
      exact sum_eq_zero fun q _ ↦ by rw [hk_min p (lt_of_le_of_ne hp hpk) q, sub_self]
    · simp
  have hge := bruhatLE_iff.mp hle k l₀
  have hA_kl := isZeroOneValued_iff.mp hA k l₀; have hC_kl := isZeroOneValued_iff.mp hC k l₀
  have hA1 : A k l₀ = 1 := by rcases hA_kl with h1 | h1 <;> rcases hC_kl with h2 | h2 <;> omega
  have hC0 : C k l₀ = 0 := by rcases hA_kl with h1 | h1 <;> rcases hC_kl with h2 | h2 <;> omega
  exact ⟨k, l₀, hk_min, hl₀_min, hA1, hC0, by omega⟩

/-- Given `{0, 1}`-matrices `A, C` with unit column sums and `BruhatLE A C` agreeing above row
`k`, if `A k l₀ = 1`, `A.cornerSum k l₀ = C.cornerSum k l₀ + 1`, and some `q > l₀` restores
`A.cornerSum k q = C.cornerSum k q`, then there exists `A'` with `IsBruhatInterchangeStep A' A` and
`BruhatLE A' C`. -/
theorem exists_bruhatInterchangeStep_of_exists_zero_diff {m n : ℕ}
    {A C : Matrix (Fin m) (Fin n) ℤ} (hA : A.IsZeroOneValued) (hC : C.IsZeroOneValued)
    (hcolA : ∀ j, A.colSum j = 1) (hcolC : ∀ j, C.colSum j = 1) (hle : BruhatLE A C)
    {k : Fin m} {l₀ : Fin n} (hk_min : ∀ p < k, ∀ q, A p q = C p q) (hl₀_A : A k l₀ = 1)
    (hl₀_cs : (cornerSum A) k l₀ = (cornerSum C) k l₀ + 1)
    (hex_zero : ∃ q > l₀, (cornerSum A) k q = (cornerSum C) k q) :
    ∃ A' : Matrix (Fin m) (Fin n) ℤ, IsBruhatInterchangeStep A' A ∧ BruhatLE A' C := by
  classical
  have hA01 := isZeroOneValued_iff.mp hA; have hC01 := isZeroOneValued_iff.mp hC
  have hdiff_row (q : Fin n) :
      (cornerSum A) k q - (cornerSum C) k q = (partialRowSum A) k q - (partialRowSum C) k q := by
    simp only [cornerSum_eq_sum_partialRowSum, ← sum_sub_distrib]; rw [sum_eq_single k]
    · intro p hp hpk; simp only [mem_filter, mem_univ, true_and] at hp
      simp only [partialRowSum_apply, hk_min p (lt_of_le_of_ne hp hpk), sub_self]
    · simp
  obtain ⟨q₀, hq₀_gt, hq₀_eq⟩ := hex_zero
  let Tset := univ.filter fun q : Fin n ↦ l₀ < q ∧ (cornerSum A) k q = (cornerSum C) k q
  have hT_ne : Tset.Nonempty := ⟨q₀, mem_filter.mpr ⟨mem_univ q₀, hq₀_gt, hq₀_eq⟩⟩
  let t : Fin n := Tset.min' hT_ne
  have ht_mem := (mem_filter.mp (min'_mem Tset hT_ne)).2
  have hl₀_lt_t : l₀ < t := ht_mem.1; have ht_eq : (cornerSum A) k t = (cornerSum C) k t := ht_mem.2
  have ht_pos : 0 < t.1 := lt_of_le_of_lt (Nat.zero_le l₀.1) hl₀_lt_t
  let t_prev : Fin n := ⟨t.1 - 1, lt_trans (Nat.sub_lt ht_pos zero_lt_one) t.2⟩
  have hl₀_le_prev : l₀ ≤ t_prev := Fin.le_def.mpr (Nat.le_sub_one_of_lt hl₀_lt_t)
  have hprev_lt_t : t_prev < t := Fin.lt_def.mpr (Nat.sub_lt ht_pos zero_lt_one)
  have hprev_pos : 1 ≤ (cornerSum A) k t_prev - (cornerSum C) k t_prev := by
    rcases eq_or_lt_of_le hl₀_le_prev with heq | hgt
    · rw [← heq]; omega
    · have hnot : t_prev ∉ Tset := fun hm ↦ not_lt_of_ge (min'_le Tset t_prev hm) hprev_lt_t
      simp only [Tset, mem_filter, mem_univ, true_and, hgt] at hnot
      have hge0 := bruhatLE_iff.mp hle k t_prev; omega
  have hprs_step (M : Matrix (Fin m) (Fin n) ℤ) :
      (partialRowSum M) k t = (partialRowSum M) k t_prev + M k t := by
    simp only [partialRowSum_apply]
    have hset : univ.filter (fun q : Fin n ↦ q ≤ t) =
        insert t (univ.filter fun q : Fin n ↦ q ≤ t_prev) := by
      ext q; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.le_def, Fin.ext_iff, t_prev]
      omega
    have hnot_mem : t ∉ univ.filter (fun q : Fin n ↦ q ≤ t_prev) := by
      simp only [mem_filter, mem_univ, true_and, Fin.le_def, t_prev]; omega
    rw [hset, sum_insert hnot_mem, add_comm]
  have hAkt_sub_Ckt : A k t - C k t ≤ -1 := by
    have h1 := hdiff_row t; have h2 := hdiff_row t_prev; rw [hprs_step A, hprs_step C] at h1; omega
  have hAkt : A k t = 0 := by
    rcases hA01 k t with h1 | h1 <;> rcases hC01 k t with h2 | h2 <;> omega
  have hCkt : C k t = 1 := by
    rcases hA01 k t with h1 | h1 <;> rcases hC01 k t with h2 | h2 <;> omega
  let Lset := univ.filter fun q : Fin n ↦ q < t ∧ A k q = 1
  have hL_ne : Lset.Nonempty := ⟨l₀, mem_filter.mpr ⟨mem_univ l₀, hl₀_lt_t, hl₀_A⟩⟩
  let l : Fin n := Lset.max' hL_ne
  have hl_mem := (mem_filter.mp (max'_mem Lset hL_ne)).2
  have hl_lt_t : l < t := hl_mem.1; have hAkl : A k l = 1 := hl_mem.2
  have hAk_zero : ∀ q : Fin n, l < q → q ≤ t → A k q = 0 := fun q hql hqt ↦ by
    rcases eq_or_lt_of_le hqt with rfl | hq_lt
    · exact hAkt
    · exact (hA01 k q).resolve_right fun hq1 ↦
        not_lt_of_ge (le_max' Lset q (mem_filter.mpr ⟨mem_univ q, hq_lt, hq1⟩)) hql
  have hex_below : ∃ r : Fin m, k < r ∧ A r t = 1 := by
    have htop0 : ∀ p : Fin m, p ≤ k → A p t = 0 := fun p hpk ↦ by
      rcases eq_or_lt_of_le hpk with rfl | hplt
      · exact hAkt
      · rw [hk_min p hplt t]; exact eq_zero_of_colSum_eq_one_of_eq_one hC (hcolC t) hCkt hplt.ne
    by_contra! hall
    have hall0 : ∀ p : Fin m, A p t = 0 := fun p ↦ by
      rcases le_or_gt p k with hpk | hkp
      · exact htop0 p hpk
      · exact (hA01 p t).resolve_right (hall p hkp)
    have hcs := hcolA t; simp [colSum_apply, hall0] at hcs
  obtain ⟨r₀, hr₀_gt, hAr₀t⟩ := hex_below
  let Kset := univ.filter fun p : Fin m ↦ k < p ∧ ∃ q : Fin n, l < q ∧ q ≤ t ∧ A p q = 1
  have hK_ne : Kset.Nonempty :=
    ⟨r₀, mem_filter.mpr ⟨mem_univ r₀, hr₀_gt, t, hl_lt_t, le_rfl, hAr₀t⟩⟩
  let k' : Fin m := Kset.min' hK_ne
  have hk'_mem := (mem_filter.mp (min'_mem Kset hK_ne)).2
  have hk_lt_k' : k < k' := hk'_mem.1; obtain ⟨l', hl_lt_l', hl'_le_t, hAk'l'⟩ := hk'_mem.2
  have hA_rect_zero : ∀ p : Fin m, k < p → p < k' → ∀ q : Fin n, l < q → q ≤ t → A p q = 0 :=
    fun p hkp hpk' q hql hqt ↦ (hA01 p q).resolve_right fun hpq1 ↦
      not_lt_of_ge (min'_le Kset p (mem_filter.mpr ⟨mem_univ p, hkp, q, hql, hqt, hpq1⟩)) hpk'
  have hAk'l : A k' l = 0 := eq_zero_of_colSum_eq_one_of_eq_one hA (hcolA l) hAkl hk_lt_k'.ne'
  have hAkl' : A k l' = 0 := eq_zero_of_colSum_eq_one_of_eq_one hA (hcolA l') hAk'l' hk_lt_k'.ne
  let A' : Matrix (Fin m) (Fin n) ℤ := A - interchangeDelta k k' l l'
  have hstep : IsBruhatInterchangeStep A' A := by
    refine ⟨k, k', l, l', hk_lt_k', hl_lt_l', ?_, ?_, ?_, ?_, (sub_add_cancel _ _).symm⟩
    · change A k l - interchangeDelta k k' l l' k l = 0
      rw [hAkl, interchangeDelta_apply_fst_fst hk_lt_k'.ne hl_lt_l'.ne, sub_self]
    · change A k l' - interchangeDelta k k' l l' k l' = 1
      rw [hAkl', interchangeDelta_apply_fst_snd hk_lt_k'.ne hl_lt_l'.ne]; norm_num
    · change A k' l - interchangeDelta k k' l l' k' l = 1
      rw [hAk'l, interchangeDelta_apply_snd_fst hk_lt_k'.ne hl_lt_l'.ne]; norm_num
    · change A k' l' - interchangeDelta k k' l l' k' l' = 0
      rw [hAk'l', interchangeDelta_apply_snd_snd hk_lt_k'.ne hl_lt_l'.ne, sub_self]
  refine ⟨A', hstep, bruhatLE_iff.mpr fun i j ↦ ?_⟩
  have hcs_A : (cornerSum A) i j = (cornerSum A') i j +
      if (k ≤ i ∧ i < k') ∧ (l ≤ j ∧ j < l') then 1 else 0 := by
    have heq : A = A' + interchangeDelta k k' l l' := (sub_add_cancel _ _).symm
    conv_lhs => rw [heq]
    exact cornerSum_add_interchangeDelta_of_lt A' hk_lt_k' hl_lt_l' i j
  split_ifs at hcs_A with hbox
  · rcases hbox with ⟨⟨hki, hik'⟩, ⟨hlj, hjl'⟩⟩
    have hjt_lt : j < t := lt_of_lt_of_le hjl' hl'_le_t
    have hdiff_CA :
        ((cornerSum C) i t - (cornerSum C) i j) - ((cornerSum A) i t - (cornerSum A) i j) =
          ∑ p : Fin m with p ≤ i, ∑ q : Fin n with j < q ∧ q ≤ t, (C p q - A p q) := by
      rw [cornerSum_sub_col_of_le C i (le_of_lt hjt_lt),
        cornerSum_sub_col_of_le A i (le_of_lt hjt_lt), ← sum_sub_distrib]
      exact sum_congr rfl fun p _ ↦
        (sum_sub_distrib (f := fun q ↦ C p q) (g := fun q ↦ A p q)).symm
    have hterm_nn : ∀ p ∈ univ.filter (· ≤ i),
        ∀ q ∈ univ.filter (fun q ↦ j < q ∧ q ≤ t), 0 ≤ C p q - A p q := by
      intro p hp q hq; simp only [mem_filter, mem_univ, true_and] at hp hq
      rcases lt_or_ge p k with hpk | hkp
      · rw [hk_min p hpk q, sub_self]
      · have hApq0 : A p q = 0 := by
          rcases eq_or_lt_of_le hkp with rfl | hk_lt_p
          · exact hAk_zero q (lt_of_le_of_lt hlj hq.1) hq.2
          · exact hA_rect_zero p hk_lt_p (lt_of_le_of_lt hp hik') q
              (lt_of_le_of_lt hlj hq.1) hq.2
        rw [hApq0, sub_zero]; rcases hC01 p q with h0 | h1 <;> omega
    have hge1 :
        1 ≤ ((cornerSum C) i t - (cornerSum C) i j) - ((cornerSum A) i t - (cornerSum A) i j) := by
      rw [hdiff_CA]
      calc (1 : ℤ) = C k t - A k t := by rw [hCkt, hAkt]; rfl
        _ ≤ ∑ q : Fin n with j < q ∧ q ≤ t, (C k q - A k q) :=
            single_le_sum (hterm_nn k (mem_filter.mpr ⟨mem_univ k, hki⟩))
              (mem_filter.mpr ⟨mem_univ t, hjt_lt, le_rfl⟩)
        _ ≤ ∑ p : Fin m with p ≤ i, ∑ q : Fin n with j < q ∧ q ≤ t, (C p q - A p q) :=
            single_le_sum (fun p hp ↦ sum_nonneg (hterm_nn p hp))
              (mem_filter.mpr ⟨mem_univ k, hki⟩)
    have hit := bruhatLE_iff.mp hle i t; omega
  · have hij := bruhatLE_iff.mp hle i j; omega

/-- An integer vector `R : Fin m → ℤ` is the row-sum vector of an `m × n` `{0, 1}`-matrix with all
column sums equal to `1` if and only if `R` is nonnegative and `∑ i, R i = n`. -/
theorem exists_isZeroOneValued_rowSum_colSum_const_one {m n : ℕ} (R : Fin m → ℤ) :
    (∃ A : Matrix (Fin m) (Fin n) ℤ,
      A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = fun _ ↦ 1) ↔
      (∀ i, 0 ≤ R i) ∧ ∑ i, R i = n := by
  refine ⟨?_, fun ⟨hR, hsum⟩ ↦ ?_⟩
  · rintro ⟨A, hA01, rfl, hcol⟩; have h01 := isZeroOneValued_iff.mp hA01
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [rowSum_apply]; exact sum_nonneg fun j _ ↦ by rcases h01 i j with h | h <;> omega
    · rw [sum_rowSum_eq_sum_colSum, hcol]; simp
  · have hS01 : ∀ j : Fin n, ((fun _ : Fin n ↦ (1 : ℤ)) j = 0 ∨
        (fun _ : Fin n ↦ (1 : ℤ)) j = 1) := fun _ ↦ Or.inr rfl
    have hRS : ∑ i, R i = ∑ _j : Fin n, (1 : ℤ) := by simpa using hsum
    exact ⟨staircaseSRM R (fun _ ↦ 1),
      (isNonnegSignRestricted_staircaseSRM hR hS01 hRS).isZeroOneValued,
      rowSum_staircaseSRM hR hS01 hRS, colSum_staircaseSRM hR hS01 hRS⟩

/-- **Bruhat Interchange Characterization in `𝒜(R, 1)`**: for `{0, 1}`-matrices `A, C` with the
same row-sum vector `R` and all column sums equal to `1`, `BruhatLE A C` (`Σ(A) ≥ Σ(C)`) holds if
and only if `C` can be transformed into `A` by a finite sequence of Bruhat interchanges. -/
theorem bruhatLE_iff_reflTransGen_isBruhatInterchangeStep {m n : ℕ} {R : Fin m → ℤ}
    {A C : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = fun _ ↦ 1)
    (hC : C.IsZeroOneValued ∧ C.rowSum = R ∧ C.colSum = fun _ ↦ 1) :
    BruhatLE A C ↔ ReflTransGen IsBruhatInterchangeStep C A := by
  refine ⟨fun hle ↦ ?_, fun hchain ↦ ?_⟩
  · suffices h : ∀ (d : ℕ) (B : Matrix (Fin m) (Fin n) ℤ),
        (∑ i, ∑ j, ((cornerSum B) i j - (cornerSum C) i j)).toNat = d →
        B.IsZeroOneValued → B.rowSum = R → B.colSum = (fun _ ↦ 1) → BruhatLE B C →
        ReflTransGen IsBruhatInterchangeStep C B from
      h _ A rfl hA.1 hA.2.1 hA.2.2 hle
    intro d; induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro B hd hB01 hBrow hBcol hBle
      by_cases hBC : B = C
      · subst hBC; exact .refl
      · obtain ⟨k, l₀, hk_min, -, hBkl₀, -, hl₀_cs⟩ :=
          first_diff_of_bruhatLE_of_ne hB01 hC.1 hBle hBC
        have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; exact l₀.elim0
        let j_max : Fin n := ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩
        have hj_max_eq : (cornerSum B) k j_max = (cornerSum C) k j_max := by
          simp only [cornerSum_eq_sum_partialRowSum]; refine sum_congr rfl fun p _ ↦ ?_
          rw [partialRowSum_eq_rowSum_of_forall_le B p
              (fun q ↦ Fin.le_def.mpr (Nat.le_sub_one_of_lt q.2)),
            partialRowSum_eq_rowSum_of_forall_le C p
              (fun q ↦ Fin.le_def.mpr (Nat.le_sub_one_of_lt q.2)), hBrow, hC.2.1]
        have hl₀_lt_max : l₀ < j_max := lt_of_le_of_ne
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt l₀.2)) (fun heq ↦ by rw [heq] at hl₀_cs; omega)
        obtain ⟨B', hstep, hB'le⟩ := exists_bruhatInterchangeStep_of_exists_zero_diff
          hB01 hC.1 (fun j ↦ congrFun hBcol j) (fun j ↦ congrFun hC.2.2 j) hBle hk_min hBkl₀
          hl₀_cs ⟨j_max, hl₀_lt_max, hj_max_eq⟩
        have hsum_nn : 0 ≤ ∑ i, ∑ j, ((cornerSum B') i j - (cornerSum C) i j) :=
          sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ sub_nonneg.mpr (bruhatLE_iff.mp hB'le i j)
        have hsum_lt : (∑ i, ∑ j, ((cornerSum B') i j - (cornerSum C) i j)) <
            ∑ i, ∑ j, ((cornerSum B) i j - (cornerSum C) i j) := by
          simp only [sum_sub_distrib]; have := hstep.sum_cornerSum_lt; omega
        exact (ih _ (by omega) B' rfl (hstep.isZeroOneValued_iff.mp hB01)
          (hstep.rowSum_eq.symm.trans hBrow) (hstep.colSum_eq.symm.trans hBcol) hB'le).tail hstep
  · clear hA hC
    induction hchain with
    | refl => exact BruhatLE.refl C
    | @tail B₁ B₂ _ hstep ih => exact hstep.bruhatLE.trans ih

/-- Combined class-level statement for `𝒜(R, 1)` when `R ≥ 0` and `∑ i, R i = n`: `𝒜(R, 1)` is
nonempty and `BruhatLE` on `𝒜(R, 1)` coincides with Bruhat interchange reachability. -/
theorem nonempty_and_bruhatLE_iff_reflTransGen_isBruhatInterchangeStep {m n : ℕ}
    {R : Fin m → ℤ} (hR : ∀ i, 0 ≤ R i) (hsum : ∑ i, R i = n) :
    (∃ M : Matrix (Fin m) (Fin n) ℤ,
      M.IsZeroOneValued ∧ M.rowSum = R ∧ M.colSum = fun _ ↦ 1) ∧
    ∀ A C : Matrix (Fin m) (Fin n) ℤ,
      (A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = fun _ ↦ 1) →
      (C.IsZeroOneValued ∧ C.rowSum = R ∧ C.colSum = fun _ ↦ 1) →
      (BruhatLE A C ↔ ReflTransGen IsBruhatInterchangeStep C A) :=
  ⟨(exists_isZeroOneValued_rowSum_colSum_const_one R).mpr ⟨hR, hsum⟩,
    fun _ _ hA hC ↦ bruhatLE_iff_reflTransGen_isBruhatInterchangeStep hA hC⟩

/-- Explicit finite-sequence version of Bruhat interchange connectivity in `𝒜(R, 1)`. -/
theorem exists_bruhatInterchange_seq {m n : ℕ} {R : Fin m → ℤ}
    {A C : Matrix (Fin m) (Fin n) ℤ}
    (hA : A.IsZeroOneValued ∧ A.rowSum = R ∧ A.colSum = fun _ ↦ 1)
    (hC : C.IsZeroOneValued ∧ C.rowSum = R ∧ C.colSum = fun _ ↦ 1) (hle : BruhatLE A C) :
    ∃ (k : ℕ) (M : Fin (k + 1) → Matrix (Fin m) (Fin n) ℤ),
      M 0 = C ∧ M (Fin.last k) = A ∧
        (∀ t, (M t).IsZeroOneValued ∧ (M t).rowSum = R ∧ (M t).colSum = fun _ ↦ 1) ∧
        ∀ t : Fin k, IsBruhatInterchangeStep (M t.castSucc) (M t.succ) := by
  have hchain := (bruhatLE_iff_reflTransGen_isBruhatInterchangeStep hA hC).mp hle
  clear hA hle
  induction hchain with
  | refl => exact ⟨0, fun _ ↦ C, rfl, rfl, fun _ ↦ hC, fun t ↦ t.elim0⟩
  | @tail B₁ B₂ _ hstep ih =>
    obtain ⟨k, M, hM0, hMk, hMmem, hMstep⟩ := ih
    have hB₁ := hMk ▸ hMmem (Fin.last k)
    have hB₂ : B₂.IsZeroOneValued ∧ B₂.rowSum = R ∧ B₂.colSum = fun _ ↦ 1 :=
      ⟨hstep.isZeroOneValued hB₁.1, hstep.rowSum_eq.trans hB₁.2.1, hstep.colSum_eq.trans hB₁.2.2⟩
    refine ⟨k + 1, Fin.snoc M B₂, by simp [hM0], by simp, ?_, ?_⟩
    · exact Fin.lastCases (by simpa using hB₂) (fun s ↦ by simpa using hMmem s)
    · exact Fin.lastCases
        (by rw [Fin.snoc_castSucc, hMk, Fin.succ_last, Fin.snoc_last]; exact hstep)
        (fun s ↦ by rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]; exact hMstep s)

/-- Specialization of `bruhatLE_iff_reflTransGen_isBruhatInterchangeStep` to `n × n` integer
permutation matrices `𝒫_n`. -/
theorem IntPermutationMatrix.le_iff_reflTransGen_isBruhatInterchangeStep {n : ℕ}
    (P Q : IntPermutationMatrix n) :
    P ≤ Q ↔ ReflTransGen IsBruhatInterchangeStep Q.toMatrix P.toMatrix := by
  obtain ⟨hP01, hPr, hPc⟩ := isPermutationMatrix_int_iff.mp P.isPermutationMatrix
  obtain ⟨hQ01, hQr, hQc⟩ := isPermutationMatrix_int_iff.mp Q.isPermutationMatrix
  exact bruhatLE_iff_reflTransGen_isBruhatInterchangeStep
    (R := fun _ ↦ 1) ⟨hP01, funext hPr, funext hPc⟩ ⟨hQ01, funext hQr, funext hQc⟩

/-- Non-vacuity witness on `Fin 3 × Fin 3`: the permutation matrix `C = ![![0, 0, 1], ![1, 0, 0],
![0, 1, 0]]` transforms into `I₃` in two Bruhat interchange steps, and not in a single step. -/
theorem exists_bruhatInterchange_two_steps_fin3 :
    ∃ A C : Matrix (Fin 3) (Fin 3) ℤ,
      A.IsZeroOneValued ∧ A.rowSum = (fun _ ↦ 1) ∧ A.colSum = (fun _ ↦ 1) ∧
      C.IsZeroOneValued ∧ C.rowSum = (fun _ ↦ 1) ∧ C.colSum = (fun _ ↦ 1) ∧
      BruhatLE A C ∧ ¬ IsBruhatInterchangeStep C A ∧
      ∃ B : Matrix (Fin 3) (Fin 3) ℤ,
        IsBruhatInterchangeStep C B ∧ IsBruhatInterchangeStep B A := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  let B : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let C : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![0, 0, 1], ![1, 0, 0], ![0, 1, 0]]
  refine ⟨A, C, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, B, ?_, ?_⟩
  · rw [isZeroOneValued_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [A]
  · ext i; rw [rowSum_apply, Fin.sum_univ_three]; fin_cases i <;> simp [A]
  · ext j; rw [colSum_apply, Fin.sum_univ_three]; fin_cases j <;> simp [A]
  · rw [isZeroOneValued_iff]; intro i j; fin_cases i <;> fin_cases j <;> simp [C]
  · ext i; rw [rowSum_apply, Fin.sum_univ_three]; fin_cases i <;> simp [C]
  · ext j; rw [colSum_apply, Fin.sum_univ_three]; fin_cases j <;> simp [C]
  · decide
  · intro hstep; rcases hstep with ⟨i₁, i₂, j₁, j₂, hi, hj, h0, h1, h2, h3, hmat⟩
    have h0' := congrFun (congrFun hmat i₁) j₁; have h1' := congrFun (congrFun hmat i₁) j₂
    have h2' := congrFun (congrFun hmat i₂) j₁; have h3' := congrFun (congrFun hmat i₂) j₂
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [A, C, interchangeDelta_apply] at hi hj h0 h1 h2 h3 h0' h1' h2' h3'
  · refine ⟨0, 1, 0, 2, by decide, by decide, rfl, rfl, rfl, rfl, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, C, interchangeDelta_apply]
  · refine ⟨1, 2, 1, 2, by decide, by decide, rfl, rfl, rfl, rfl, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, interchangeDelta_apply]

end BruhatConnectivityUnitColSum

end Papers.arxiv_2101_04150
