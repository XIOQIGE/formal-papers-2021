module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Mohar, "Min-max theorem for the game
   of Cops and Robber on geodesic spaces", arXiv:2112.03018, https://arxiv.org/abs/2112.03018.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03018.Defs

/-!
# Agility Functions, Subdivisions, and Common Subdivisions

This module formalizes `ℓ¹` distances on finite agility prefixes, elementary subdivisions,
finite and infinite subdivisions, common subdivisions, decreasing subdivisions, and
concatenation/splitting operations for Cops and Robber games on geodesic spaces
(Bojan Mohar, *Min-max theorem for the game of Cops and Robber on geodesic spaces*,
`arXiv:2112.03018`).

All step sequences use 0-based indexing on `ℕ`: `τ 0` is the first step duration,
`shift τ n = τ (n + 1)` is the shifted agility `δτ`, and
`partialSum τ N = ∑ i ∈ Finset.range N, τ i` is the finite-game duration `T_N(τ)`.

## Main declarations

* **`ℓ¹` Prefix Distance**:
  - `Papers.arxiv_2112_03018.agilityL1Dist`: `ℓ¹` distance `∑ i ∈ Finset.range N, |τ i - τ' i|`
    between finite prefixes of two agility functions.
* **Elementary Subdivisions & Subdivision Order**:
  - `Papers.arxiv_2112_03018.elemSubdiv`: elementary subdivision `σ_i^α τ` splitting step `i`
    into `α * τ i` and `(1 - α) * τ i`.
  - `Papers.arxiv_2112_03018.IsSubdivision`, `Papers.arxiv_2112_03018.IsFiniteSubdivision`:
    infinite and finite-prefix subdivision relations with reflexivity, transitivity, duration
    preservation, and the elementary-subdivision induction principle
    `Papers.arxiv_2112_03018.IsFiniteSubdivision.induction`.
* **Common Subdivisions & Decreasing Subdivisions**:
  - `Papers.arxiv_2112_03018.exists_finite_common_subdivision`,
    `Papers.arxiv_2112_03018.exists_finite_common_subdivision_finset`: common subdivisions of two
    or finitely many equal-duration finite positive agilities.
  - `Papers.arxiv_2112_03018.exists_common_subdivision`: any two standard agility functions admit
    a common standard agility subdivision.
  - `Papers.arxiv_2112_03018.exists_decreasing_subdivision`: every standard agility function
    admits a strictly decreasing standard agility subdivision.
* **Concatenation & Duration Splitting**:
  - `Papers.arxiv_2112_03018.concatFinite`: finite-prefix concatenation of two agility
    functions.
  - `Papers.arxiv_2112_03018.exists_subdiv_split_at_duration`: splitting a positive finite
    agility by subdivision at any intermediate duration `0 < T₁ < partialSum τ N`.
  - `Papers.arxiv_2112_03018.blockStart`, `Papers.arxiv_2112_03018.concatSeq`: infinite block
    concatenation of finite positive agilities.

## Source correspondence

* `CR_geodesic_spaces_minmaxthm.tex`:
  - Section 4, Approximation with a finite game (`Papers.arxiv_2112_03018.agilityL1Dist`).
  - Section 5, `\label{eq:subdivide agility}` (`Papers.arxiv_2112_03018.elemSubdiv`,
    `Papers.arxiv_2112_03018.IsSubdivision`, `Papers.arxiv_2112_03018.IsFiniteSubdivision`,
    `Papers.arxiv_2112_03018.IsFiniteSubdivision.induction`).
  - Section 5, `\label{lem:common subdivision}`
    (`Papers.arxiv_2112_03018.exists_finite_common_subdivision`,
    `Papers.arxiv_2112_03018.exists_finite_common_subdivision_finset`,
    `Papers.arxiv_2112_03018.exists_common_subdivision`).
  - Section 5, decreasing agility subdivisions
    (`Papers.arxiv_2112_03018.exists_decreasing_subdivision`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_03018

/-! ### 1. Agility `ℓ¹` Prefix Distance -/

/-- The `ℓ¹` distance `∑ i ∈ Finset.range N, |τ i - τ' i|` between the first `N` entries of two
agility functions. -/
def agilityL1Dist (N : ℕ) (τ τ' : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, |τ i - τ' i|

lemma agilityL1Dist_def (N : ℕ) (τ τ' : ℕ → ℝ) :
    agilityL1Dist N τ τ' = ∑ i ∈ Finset.range N, |τ i - τ' i| :=
  rfl

@[simp]
lemma agilityL1Dist_zero (τ τ' : ℕ → ℝ) : agilityL1Dist 0 τ τ' = 0 := by
  simp [agilityL1Dist_def]

lemma agilityL1Dist_succ (N : ℕ) (τ τ' : ℕ → ℝ) :
    agilityL1Dist (N + 1) τ τ' = agilityL1Dist N τ τ' + |τ N - τ' N| := by
  simp [agilityL1Dist_def, Finset.sum_range_succ]

lemma agilityL1Dist_nonneg (N : ℕ) (τ τ' : ℕ → ℝ) : 0 ≤ agilityL1Dist N τ τ' :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma agilityL1Dist_comm (N : ℕ) (τ τ' : ℕ → ℝ) :
    agilityL1Dist N τ τ' = agilityL1Dist N τ' τ := by
  simp only [agilityL1Dist_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [abs_sub_comm]

@[simp]
lemma agilityL1Dist_self (N : ℕ) (τ : ℕ → ℝ) : agilityL1Dist N τ τ = 0 := by
  simp [agilityL1Dist_def]

/-! ### 2. Elementary Subdivisions and the Subdivision Order -/

/-- The elementary subdivision `σ_i^α τ` of `τ`, splitting step `i` into two consecutive steps of
durations `α * τ i` and `(1 - α) * τ i` while preserving all other step durations in order. -/
def elemSubdiv (τ : ℕ → ℝ) (i : ℕ) (α : ℝ) : ℕ → ℝ :=
  fun j ↦
    if j < i then τ j
    else if j = i then α * τ i
    else if j = i + 1 then (1 - α) * τ i
    else τ (j - 1)

lemma elemSubdiv_def (τ : ℕ → ℝ) (i : ℕ) (α : ℝ) :
    elemSubdiv τ i α =
      fun j ↦
        if j < i then τ j
        else if j = i then α * τ i
        else if j = i + 1 then (1 - α) * τ i
        else τ (j - 1) :=
  rfl

lemma elemSubdiv_of_lt (τ : ℕ → ℝ) {i j : ℕ} (α : ℝ) (h : j < i) :
    elemSubdiv τ i α j = τ j := by
  simp [elemSubdiv_def, h]

@[simp]
lemma elemSubdiv_eq (τ : ℕ → ℝ) (i : ℕ) (α : ℝ) :
    elemSubdiv τ i α i = α * τ i := by
  simp [elemSubdiv_def]

@[simp]
lemma elemSubdiv_succ (τ : ℕ → ℝ) (i : ℕ) (α : ℝ) :
    elemSubdiv τ i α (i + 1) = (1 - α) * τ i := by
  have h1 : ¬ i + 1 < i := by omega
  simp [elemSubdiv_def, h1]

lemma elemSubdiv_of_gt (τ : ℕ → ℝ) {i j : ℕ} (α : ℝ) (h : i + 1 < j) :
    elemSubdiv τ i α j = τ (j - 1) := by
  have h1 : ¬ j < i := by omega
  have h2 : j ≠ i := by omega
  have h3 : j ≠ i + 1 := by omega
  simp [elemSubdiv_def, h1, h2, h3]

lemma shift_elemSubdiv_succ (τ : ℕ → ℝ) (i : ℕ) (α : ℝ) :
    shift (elemSubdiv τ (i + 1) α) = elemSubdiv (shift τ) i α := by
  funext j
  rw [shift_apply]
  by_cases hlt : j < i
  · rw [elemSubdiv_of_lt _ _ (by omega), elemSubdiv_of_lt _ _ hlt, shift_apply]
  · by_cases heq : j = i
    · subst heq
      rw [elemSubdiv_eq, elemSubdiv_eq, shift_apply]
    · by_cases hsucc : j = i + 1
      · subst hsucc
        rw [elemSubdiv_succ, elemSubdiv_succ, shift_apply]
      · have hgt : i + 1 < j := by omega
        rw [elemSubdiv_of_gt _ _ (by omega), elemSubdiv_of_gt _ _ hgt, shift_apply]
        congr 1
        omega

lemma partialSum_elemSubdiv_of_le (τ : ℕ → ℝ) {i N : ℕ} (α : ℝ) (h : i < N) :
    partialSum (elemSubdiv τ i α) (N + 1) = partialSum τ N := by
  have h1 : partialSum (elemSubdiv τ i α) (N + 1) =
      (∑ j ∈ Finset.Ico 0 i, elemSubdiv τ i α j) +
      (∑ j ∈ Finset.Ico i (i + 2), elemSubdiv τ i α j) +
      (∑ j ∈ Finset.Ico (i + 2) (N + 1), elemSubdiv τ i α j) := by
    rw [partialSum_def, ← Nat.Ico_zero_eq_range]
    have hs1 := Finset.sum_Ico_consecutive (elemSubdiv τ i α) (Nat.zero_le i) (by omega : i ≤ N + 1)
    have hs2 := Finset.sum_Ico_consecutive (elemSubdiv τ i α) (by omega : i ≤ i + 2)
      (by omega : i + 2 ≤ N + 1)
    linarith
  have h2 : partialSum τ N =
      (∑ j ∈ Finset.Ico 0 i, τ j) + τ i + (∑ j ∈ Finset.Ico (i + 1) N, τ j) := by
    rw [partialSum_def, ← Nat.Ico_zero_eq_range]
    have hs1 := Finset.sum_Ico_consecutive τ (Nat.zero_le i) (by omega : i ≤ N)
    have hs2 := Finset.sum_Ico_consecutive τ (by omega : i ≤ i + 1) (by omega : i + 1 ≤ N)
    rw [Finset.sum_Ico_succ_top (le_refl i), Finset.Ico_self, Finset.sum_empty, zero_add] at hs2
    linarith
  have hseg1 : ∑ j ∈ Finset.Ico 0 i, elemSubdiv τ i α j = ∑ j ∈ Finset.Ico 0 i, τ j :=
    Finset.sum_congr rfl fun j hj ↦ elemSubdiv_of_lt τ α (Finset.mem_Ico.mp hj).2
  have hseg2 : ∑ j ∈ Finset.Ico i (i + 2), elemSubdiv τ i α j = τ i := by
    rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (le_refl i),
      Finset.Ico_self, Finset.sum_empty, zero_add, elemSubdiv_eq, elemSubdiv_succ]
    ring
  have hseg3 : ∑ j ∈ Finset.Ico (i + 2) (N + 1), elemSubdiv τ i α j =
      ∑ j ∈ Finset.Ico (i + 1) N, τ j := by
    refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
    · intro j₁ hj₁ j₂ hj₂ hEq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro b hb; rw [Finset.mem_Ico] at hb
      exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj; exact elemSubdiv_of_gt τ α (by omega)
  linarith

lemma isPosAgility_elemSubdiv {τ : ℕ → ℝ} (hτ : IsPosAgility τ) (i : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) : IsPosAgility (elemSubdiv τ i α) := by
  intro j
  by_cases hlt : j < i
  · rw [elemSubdiv_of_lt τ α hlt]
    exact hτ j
  · by_cases heq : j = i
    · subst heq
      rw [elemSubdiv_eq]
      exact mul_pos hα0 (hτ j)
    · by_cases hsucc : j = i + 1
      · subst hsucc
        rw [elemSubdiv_succ]
        exact mul_pos (by linarith) (hτ i)
      · rw [elemSubdiv_of_gt τ α (by omega)]
        exact hτ (j - 1)

lemma isNonnegAgility_elemSubdiv {τ : ℕ → ℝ} (hτ : IsNonnegAgility τ) (i : ℕ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : IsNonnegAgility (elemSubdiv τ i α) := by
  intro j
  by_cases hlt : j < i
  · rw [elemSubdiv_of_lt τ α hlt]
    exact hτ j
  · by_cases heq : j = i
    · subst heq
      rw [elemSubdiv_eq]
      exact mul_nonneg hα0 (hτ j)
    · by_cases hsucc : j = i + 1
      · subst hsucc
        rw [elemSubdiv_succ]
        exact mul_nonneg (by linarith) (hτ i)
      · rw [elemSubdiv_of_gt τ α (by omega)]
        exact hτ (j - 1)

/-- An elementary subdivision of a standard agility function with `0 < α < 1` is again a standard
agility function. -/
theorem isAgility_elemSubdiv {τ : ℕ → ℝ} (hτ : IsAgility τ) (i : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) : IsAgility (elemSubdiv τ i α) := by
  rw [isAgility_iff_tendsto_partialSum]
  refine ⟨isPosAgility_elemSubdiv hτ.isPos i hα0 hα1, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hτ.tendsto_partialSum b
  refine ⟨max N₀ (i + 1) + 1, fun n hn ↦ ?_⟩
  have h1 : i < n - 1 := by omega
  have h2 : n = (n - 1) + 1 := by omega
  rw [h2, partialSum_elemSubdiv_of_le τ α h1]
  exact hN₀ (n - 1) (by omega)

/-- `IsSubdivision τ' τ` means that `τ'` is an infinite subdivision of `τ`: there is a strictly
increasing sequence of block endpoints `k : ℕ → ℕ` with `k 0 = 0` such that the substeps of `τ'`
on `[k n, k (n + 1))` sum to `τ n` for every `n`. -/
def IsSubdivision (τ' τ : ℕ → ℝ) : Prop :=
  ∃ k : ℕ → ℕ, k 0 = 0 ∧ StrictMono k ∧ ∀ n, ∑ j ∈ Finset.Ico (k n) (k (n + 1)), τ' j = τ n

lemma isSubdivision_def (τ' τ : ℕ → ℝ) :
    IsSubdivision τ' τ ↔
      ∃ k : ℕ → ℕ, k 0 = 0 ∧ StrictMono k ∧ ∀ n, ∑ j ∈ Finset.Ico (k n) (k (n + 1)), τ' j = τ n :=
  Iff.rfl

/-- `IsFiniteSubdivision N' τ' N τ` means that the `N'`-step prefix of `τ'` is a subdivision of the
`N`-step prefix of `τ`: there are block endpoints `0 = k 0 < k 1 < ... < k N = N'` such that the
substeps of `τ'` on `[k n, k (n + 1))` sum to `τ n` for every `n < N`. -/
def IsFiniteSubdivision (N' : ℕ) (τ' : ℕ → ℝ) (N : ℕ) (τ : ℕ → ℝ) : Prop :=
  ∃ k : ℕ → ℕ,
    k 0 = 0 ∧ k N = N' ∧ StrictMonoOn k (Set.Iic N) ∧
      ∀ n < N, ∑ j ∈ Finset.Ico (k n) (k (n + 1)), τ' j = τ n

lemma isFiniteSubdivision_def (N' : ℕ) (τ' : ℕ → ℝ) (N : ℕ) (τ : ℕ → ℝ) :
    IsFiniteSubdivision N' τ' N τ ↔
      ∃ k : ℕ → ℕ,
        k 0 = 0 ∧ k N = N' ∧ StrictMonoOn k (Set.Iic N) ∧
          ∀ n < N, ∑ j ∈ Finset.Ico (k n) (k (n + 1)), τ' j = τ n :=
  Iff.rfl

private lemma sum_Ico_block_eq_of_le {k : ℕ → ℕ} {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hmono : ∀ x y, a ≤ x → x ≤ y → y ≤ b → k x ≤ k y) :
    ∑ m ∈ Finset.Ico a b, ∑ j ∈ Finset.Ico (k m) (k (m + 1)), f j =
      ∑ j ∈ Finset.Ico (k a) (k b), f j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : a ≤ a + d := Nat.le_add_right a d
    have hih := ih (by omega)
      (fun x y hx hxy hy ↦ hmono x y hx hxy (Nat.le_trans hy (Nat.le_succ _)))
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hle, hih]
    exact Finset.sum_Ico_consecutive f
      (hmono a (a + d) (le_refl a) hle (Nat.le_succ _))
      (hmono (a + d) (a + d + 1) hle (Nat.le_succ _) (le_refl _))

lemma IsSubdivision.refl (τ : ℕ → ℝ) : IsSubdivision τ τ := by
  refine ⟨id, rfl, strictMono_id, fun n ↦ ?_⟩
  simp

lemma IsSubdivision.trans {τ'' τ' τ : ℕ → ℝ} (h1 : IsSubdivision τ'' τ')
    (h2 : IsSubdivision τ' τ) : IsSubdivision τ'' τ := by
  rcases h1 with ⟨k₁, hk₁0, hk₁m, hk₁s⟩
  rcases h2 with ⟨k₂, hk₂0, hk₂m, hk₂s⟩
  refine ⟨k₁ ∘ k₂, by simp [hk₁0, hk₂0], hk₁m.comp hk₂m, fun n ↦ ?_⟩
  have hle : k₂ n ≤ k₂ (n + 1) := (hk₂m (Nat.lt_succ_self n)).le
  calc
    ∑ j ∈ Finset.Ico (k₁ (k₂ n)) (k₁ (k₂ (n + 1))), τ'' j
        = ∑ m ∈ Finset.Ico (k₂ n) (k₂ (n + 1)), ∑ j ∈ Finset.Ico (k₁ m) (k₁ (m + 1)), τ'' j :=
          (sum_Ico_block_eq_of_le hle (fun _ _ _ hxy _ ↦ hk₁m.monotone hxy)).symm
    _ = ∑ m ∈ Finset.Ico (k₂ n) (k₂ (n + 1)), τ' m :=
          Finset.sum_congr rfl fun m _ ↦ hk₁s m
    _ = τ n := hk₂s n

/-- An elementary subdivision `elemSubdiv τ i α` is an infinite subdivision of `τ`. -/
theorem isSubdivision_elemSubdiv (τ : ℕ → ℝ) (i : ℕ) (α : ℝ) :
    IsSubdivision (elemSubdiv τ i α) τ := by
  refine ⟨fun n ↦ if n ≤ i then n else n + 1, by simp, ?_, fun n ↦ ?_⟩
  · intro a b hab
    by_cases ha : a ≤ i <;> by_cases hb : b ≤ i <;> simp [ha, hb] <;> omega
  · by_cases hlt : n < i
    · have h1 : n ≤ i := by omega
      have h2 : n + 1 ≤ i := by omega
      simp [h1, h2, elemSubdiv_of_lt τ α hlt]
    · by_cases heq : n = i
      · subst heq
        have h1 : n ≤ n := le_refl n
        have h2 : ¬ n + 1 ≤ n := by omega
        simp only [h1, h2, ↓reduceIte]
        rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (le_refl n),
          Finset.Ico_self, Finset.sum_empty, zero_add, elemSubdiv_eq, elemSubdiv_succ]
        ring
      · have h1 : ¬ n ≤ i := by omega
        have h2 : ¬ n + 1 ≤ i := by omega
        simp only [h1, h2, ↓reduceIte, Finset.sum_Ico_succ_top (le_refl (n + 1)),
          Finset.Ico_self, Finset.sum_empty, zero_add]
        exact elemSubdiv_of_gt τ α (by omega)

lemma IsFiniteSubdivision.refl (N : ℕ) (τ : ℕ → ℝ) : IsFiniteSubdivision N τ N τ := by
  refine ⟨id, rfl, rfl, strictMono_id.strictMonoOn _, fun n _ ↦ ?_⟩
  simp

lemma IsFiniteSubdivision.le {N' N : ℕ} {τ' τ : ℕ → ℝ}
    (h : IsFiniteSubdivision N' τ' N τ) : N ≤ N' := by
  rcases h with ⟨k, hk0, hkN, hkm, _⟩
  have hle : ∀ n ≤ N, n ≤ k n := by
    intro n
    induction n with
    | zero => intro _; omega
    | succ n ih =>
      intro hn
      have h1 : n ≤ k n := ih (by omega)
      have h2 : k n < k (n + 1) := hkm (by change n ≤ N; omega) hn (Nat.lt_succ_self n)
      omega
  rw [← hkN]
  exact hle N (le_refl N)

lemma IsFiniteSubdivision.trans {N'' N' N : ℕ} {τ'' τ' τ : ℕ → ℝ}
    (h1 : IsFiniteSubdivision N'' τ'' N' τ') (h2 : IsFiniteSubdivision N' τ' N τ) :
    IsFiniteSubdivision N'' τ'' N τ := by
  rcases h1 with ⟨k₁, hk₁0, hk₁N, hk₁m, hk₁s⟩
  rcases h2 with ⟨k₂, hk₂0, hk₂N, hk₂m, hk₂s⟩
  have hk₂le : ∀ x ∈ Set.Iic N, k₂ x ≤ N' := by
    intro x hx
    rw [← hk₂N]
    exact hk₂m.monotoneOn hx (le_refl N) hx
  refine ⟨k₁ ∘ k₂, by simp [hk₁0, hk₂0], by simp [hk₁N, hk₂N], ?_, fun n hn ↦ ?_⟩
  · intro a ha b hb hab
    exact hk₁m (hk₂le a ha) (hk₂le b hb) (hk₂m ha hb hab)
  · have hle : k₂ n ≤ k₂ (n + 1) :=
      (hk₂m (by change n ≤ N; omega) (by change n + 1 ≤ N; omega) (Nat.lt_succ_self n)).le
    have htop : k₂ (n + 1) ≤ N' := hk₂le (n + 1) (by change n + 1 ≤ N; omega)
    calc
      ∑ j ∈ Finset.Ico (k₁ (k₂ n)) (k₁ (k₂ (n + 1))), τ'' j
          = ∑ m ∈ Finset.Ico (k₂ n) (k₂ (n + 1)), ∑ j ∈ Finset.Ico (k₁ m) (k₁ (m + 1)), τ'' j :=
            (sum_Ico_block_eq_of_le hle (fun x y _ hxy hy ↦
              hk₁m.monotoneOn (by change x ≤ N'; omega) (by change y ≤ N'; omega) hxy)).symm
      _ = ∑ m ∈ Finset.Ico (k₂ n) (k₂ (n + 1)), τ' m := by
            refine Finset.sum_congr rfl fun m hm ↦ hk₁s m ?_
            have := (Finset.mem_Ico.mp hm).2
            omega
      _ = τ n := hk₂s n hn

/-- An elementary subdivision of index `i < N` yields a finite subdivision of the `N`-step
prefix. -/
theorem isFiniteSubdivision_elemSubdiv {i N : ℕ} (τ : ℕ → ℝ) (α : ℝ) (hi : i < N) :
    IsFiniteSubdivision (N + 1) (elemSubdiv τ i α) N τ := by
  refine ⟨fun n ↦ if n ≤ i then n else n + 1, by simp, ?_, ?_, fun n _ ↦ ?_⟩
  · have hN : ¬ N ≤ i := by omega
    simp [hN]
  · intro a _ b _ hab
    by_cases ha : a ≤ i <;> by_cases hb : b ≤ i <;> simp [ha, hb] <;> omega
  · by_cases hlt : n < i
    · have h1 : n ≤ i := by omega
      have h2 : n + 1 ≤ i := by omega
      simp [h1, h2, elemSubdiv_of_lt τ α hlt]
    · by_cases heq : n = i
      · subst heq
        have h1 : n ≤ n := le_refl n
        have h2 : ¬ n + 1 ≤ n := by omega
        simp only [h1, h2, ↓reduceIte]
        rw [Finset.sum_Ico_succ_top (by omega), Finset.sum_Ico_succ_top (le_refl n),
          Finset.Ico_self, Finset.sum_empty, zero_add, elemSubdiv_eq, elemSubdiv_succ]
        ring
      · have h1 : ¬ n ≤ i := by omega
        have h2 : ¬ n + 1 ≤ i := by omega
        simp only [h1, h2, ↓reduceIte, Finset.sum_Ico_succ_top (le_refl (n + 1)),
          Finset.Ico_self, Finset.sum_empty, zero_add]
        exact elemSubdiv_of_gt τ α (by omega)

lemma IsSubdivision.isFiniteSubdivision {τ' τ : ℕ → ℝ} (h : IsSubdivision τ' τ) (N : ℕ) :
    ∃ N', N ≤ N' ∧ IsFiniteSubdivision N' τ' N τ := by
  rcases h with ⟨k, hk0, hkm, hks⟩
  refine ⟨k N, hkm.id_le N, k, hk0, rfl, hkm.strictMonoOn _, fun n _ ↦ hks n⟩

/-- A finite subdivision preserves total duration. -/
theorem IsFiniteSubdivision.partialSum_eq {N' N : ℕ} {τ' τ : ℕ → ℝ}
    (h : IsFiniteSubdivision N' τ' N τ) : partialSum τ' N' = partialSum τ N := by
  rcases h with ⟨k, hk0, hkN, hkm, hks⟩
  rw [partialSum_def, partialSum_def, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
  have hblk := sum_Ico_block_eq_of_le (k := k) (f := τ') (Nat.zero_le N)
    (fun x y _ hxy hy ↦ hkm.monotoneOn (by change x ≤ N; omega) hy hxy)
  rw [hk0, hkN] at hblk
  rw [← hblk]
  exact Finset.sum_congr rfl fun n hn ↦ hks n (Finset.mem_Ico.mp hn).2

lemma IsFiniteSubdivision.congr_left {N' N : ℕ} {τ₁' τ₂' τ : ℕ → ℝ}
    (h : IsFiniteSubdivision N' τ₁' N τ) (heq : ∀ j < N', τ₁' j = τ₂' j) :
    IsFiniteSubdivision N' τ₂' N τ := by
  rcases h with ⟨k, hk0, hkN, hkm, hks⟩
  refine ⟨k, hk0, hkN, hkm, fun n hn ↦ ?_⟩
  rw [← hks n hn]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < k (n + 1) := (Finset.mem_Ico.mp hj).2
  have hle : k (n + 1) ≤ k N :=
    hkm.monotoneOn (by change n + 1 ≤ N; omega) (le_refl N) (by omega)
  exact (heq j (by omega)).symm

lemma IsFiniteSubdivision.congr_right {N' N : ℕ} {τ' τ₁ τ₂ : ℕ → ℝ}
    (h : IsFiniteSubdivision N' τ' N τ₁) (heq : ∀ n < N, τ₁ n = τ₂ n) :
    IsFiniteSubdivision N' τ' N τ₂ := by
  rcases h with ⟨k, hk0, hkN, hkm, hks⟩
  refine ⟨k, hk0, hkN, hkm, fun n hn ↦ ?_⟩
  rw [hks n hn, heq n hn]

/-- Every positive subdivision of a standard agility function is again a standard agility
function. -/
theorem IsSubdivision.isAgility_of_pos {τ' τ : ℕ → ℝ} (hsub : IsSubdivision τ' τ)
    (hτ : IsAgility τ) (hpos : IsPosAgility τ') : IsAgility τ' := by
  rw [isAgility_iff_tendsto_partialSum]
  refine ⟨hpos, ?_⟩
  rcases hsub with ⟨k, hk0, hkm, hks⟩
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hτ.tendsto_partialSum b
  refine ⟨k N₀, fun m hm ↦ ?_⟩
  have hsum : partialSum τ' (k N₀) = partialSum τ N₀ :=
    IsFiniteSubdivision.partialSum_eq ⟨k, hk0, rfl, hkm.strictMonoOn _, fun n _ ↦ hks n⟩
  have hmono : partialSum τ' (k N₀) ≤ partialSum τ' m :=
    partialSum_mono hpos.isNonneg hm
  linarith [hN₀ N₀ (le_refl N₀)]

/-- Induction principle for finite subdivisions: any property `P N τ` depending only on the first
`N` entries of `τ` and preserved by elementary subdivisions with `0 < α < 1` is preserved under
arbitrary finite subdivisions between positive agilities. -/
theorem IsFiniteSubdivision.induction {P : ℕ → (ℕ → ℝ) → Prop}
    (hstep : ∀ N τ i α, IsPosAgility τ → i < N → 0 < α → α < 1 →
      P N τ → P (N + 1) (elemSubdiv τ i α))
    (hcongr : ∀ N τ₁ τ₂, (∀ i < N, τ₁ i = τ₂ i) → P N τ₁ → P N τ₂)
    {N' N : ℕ} {τ' τ : ℕ → ℝ}
    (hpos' : IsPosAgility τ') (hpos : IsPosAgility τ)
    (hsub : IsFiniteSubdivision N' τ' N τ) (hP : P N τ) : P N' τ' := by
  have hmain : ∀ d M₀ M₀' σ₀ σ₀', M₀' = M₀ + d → IsPosAgility σ₀' → IsPosAgility σ₀ →
      IsFiniteSubdivision M₀' σ₀' M₀ σ₀ → P M₀ σ₀ → P M₀' σ₀' := by
    intro d
    induction d with
    | zero =>
      intro N₀ N₀' τ₀ τ₀' hEq _ _ hsub₀ hP₀
      have hN₀ : N₀ = N₀' := by omega
      subst hN₀
      rcases hsub₀ with ⟨k, hk0, hkN, hkm, hks⟩
      have hle : ∀ n ≤ N₀, n ≤ k n := by
        intro n
        induction n with
        | zero => intro _; omega
        | succ n ih =>
          intro hn
          have h1 := ih (by omega)
          have h2 := hkm (by change n ≤ N₀; omega) hn (Nat.lt_succ_self n)
          omega
      have hge : ∀ n ≤ N₀, k n ≤ n := by
        intro n hn
        by_contra hlt; push Not at hlt
        have hstep_le : ∀ m, n + m ≤ N₀ → n + m + 1 ≤ k (n + m) := by
          intro m
          induction m with
          | zero => intro _; simpa using hlt
          | succ m ihm =>
            intro hm
            have h1 := ihm (by omega)
            have h2 := hkm (by change n + m ≤ N₀; omega) hm (by omega)
            omega
        have hfinal := hstep_le (N₀ - n) (by omega)
        rw [show n + (N₀ - n) = N₀ by omega, hkN] at hfinal; omega
      have hkid : ∀ n ≤ N₀, k n = n := fun n hn ↦ le_antisymm (hge n hn) (hle n hn)
      refine hcongr N₀ τ₀ τ₀' (fun i hi ↦ ?_) hP₀
      have hsum := hks i hi
      rw [hkid i (by omega), hkid (i + 1) (by omega)] at hsum
      simpa using hsum.symm
    | succ d ih =>
      intro N₀ N₀' τ₀ τ₀' hEq hpos₀' hpos₀ hsub₀ hP₀
      rcases hsub₀ with ⟨k, hk0, hkN, hkm, hks⟩
      have hex : ∃ i < N₀, k i + 1 < k (i + 1) := by
        by_contra hall; push Not at hall
        have hle : ∀ n ≤ N₀, k n ≤ n := by
          intro n
          induction n with
          | zero => intro _; omega
          | succ n ihn => intro hn; have := ihn (by omega); have := hall n (by omega); omega
        have := hle N₀ (le_refl N₀); omega
      rcases hex with ⟨i, hiN, hgap⟩
      let α : ℝ := τ₀' (k i) / τ₀ i
      have hα0 : 0 < α := div_pos (hpos₀' (k i)) (hpos₀ i)
      have hsum_split : τ₀' (k i) + ∑ j ∈ Finset.Ico (k i + 1) (k (i + 1)), τ₀' j = τ₀ i := by
        rw [← hks i hiN]
        have hcon := Finset.sum_Ico_consecutive τ₀' (Nat.le_succ (k i)) hgap.le
        rw [Finset.sum_Ico_succ_top (le_refl (k i)), Finset.Ico_self, Finset.sum_empty, zero_add]
          at hcon
        exact hcon
      have hrem_pos : 0 < ∑ j ∈ Finset.Ico (k i + 1) (k (i + 1)), τ₀' j :=
        Finset.sum_pos (fun j _ ↦ hpos₀' j) ⟨k i + 1, Finset.mem_Ico.mpr ⟨le_refl _, hgap⟩⟩
      have hα1 : α < 1 := by rw [div_lt_one (hpos₀ i)]; linarith
      let k' : ℕ → ℕ := fun n ↦
        if n ≤ i then k n else if n = i + 1 then k i + 1 else k (n - 1)
      have hsub1 : IsFiniteSubdivision N₀' τ₀' (N₀ + 1) (elemSubdiv τ₀ i α) := by
        refine ⟨k', by simp [k', hk0],
          by simp only [k', show ¬ N₀ + 1 ≤ i by omega, show N₀ + 1 ≠ i + 1 by omega,
            ↓reduceIte, Nat.add_sub_cancel, hkN],
          fun a ha b hb hab ↦ ?_, fun n hn ↦ ?_⟩
        · change a ≤ N₀ + 1 at ha; change b ≤ N₀ + 1 at hb
          by_cases ha1 : a ≤ i
          · by_cases hb1 : b ≤ i
            · simp only [k', ha1, hb1, ↓reduceIte]
              exact hkm (by change a ≤ N₀; omega) (by change b ≤ N₀; omega) hab
            · by_cases hb2 : b = i + 1
              · simp only [k', ha1, hb2, show ¬ i + 1 ≤ i by omega, ↓reduceIte]
                exact Nat.lt_succ_of_le (hkm.monotoneOn
                  (by change a ≤ N₀; omega) (by change i ≤ N₀; omega) ha1)
              · simp only [k', ha1, hb1, hb2, ↓reduceIte]
                exact hkm (by change a ≤ N₀; omega) (by change b - 1 ≤ N₀; omega) (by omega)
          · by_cases ha2 : a = i + 1
            · simp only [k', ha2, show ¬ i + 1 ≤ i by omega, show ¬ b ≤ i by omega,
                show b ≠ i + 1 by omega, ↓reduceIte]
              exact lt_of_lt_of_le hgap (hkm.monotoneOn
                (by change i + 1 ≤ N₀; omega) (by change b - 1 ≤ N₀; omega) (by omega))
            · simp only [k', ha1, ha2, show ¬ b ≤ i by omega, show b ≠ i + 1 by omega, ↓reduceIte]
              exact hkm (by change a - 1 ≤ N₀; omega) (by change b - 1 ≤ N₀; omega) (by omega)
        · by_cases hlt : n < i
          · simp only [k', show n ≤ i by omega, show n + 1 ≤ i by omega, ↓reduceIte,
              elemSubdiv_of_lt τ₀ α hlt]
            exact hks n (by omega)
          · by_cases heq : n = i
            · subst heq
              simp only [k', le_refl n, show ¬ n + 1 ≤ n by omega, ↓reduceIte,
                Finset.sum_Ico_succ_top (le_refl (k n)), Finset.Ico_self, Finset.sum_empty,
                zero_add, elemSubdiv_eq, α]
              exact (div_mul_cancel₀ _ (hpos₀ n).ne').symm
            · by_cases hsucc : n = i + 1
              · subst hsucc
                simp only [k', show ¬ i + 1 ≤ i by omega, show ¬ i + 1 + 1 ≤ i by omega,
                  show i + 1 + 1 ≠ i + 1 by omega, ↓reduceIte, Nat.add_sub_cancel,
                  elemSubdiv_succ, α]
                have hval : (1 - τ₀' (k i) / τ₀ i) * τ₀ i = τ₀ i - τ₀' (k i) := by
                  field_simp [(hpos₀ i).ne']
                linarith
              · simp only [k', show ¬ n ≤ i by omega, show n ≠ i + 1 by omega,
                  show ¬ n + 1 ≤ i by omega, show n + 1 ≠ i + 1 by omega, ↓reduceIte]
                rw [elemSubdiv_of_gt τ₀ α (by omega), show n + 1 - 1 = n - 1 + 1 by omega]
                exact hks (n - 1) (by omega)
      exact ih (N₀ + 1) N₀' (elemSubdiv τ₀ i α) τ₀' (by omega) hpos₀'
        (isPosAgility_elemSubdiv hpos₀ i hα0 hα1) hsub1 (hstep N₀ τ₀ i α hpos₀ hiN hα0 hα1 hP₀)
  exact hmain (N' - N) N N' τ τ' (by have := hsub.le; omega) hpos' hpos hsub hP

/-! ### 3. Common Subdivisions (Finite Case) -/

private lemma isFiniteSubdivision_append_step {N' M : ℕ} {τ' σ : ℕ → ℝ} {c : ℝ}
    (hsub : IsFiniteSubdivision N' τ' M σ) (hM : σ M = c) :
    IsFiniteSubdivision (N' + 1) (fun j ↦ if j = N' then c else τ' j) (M + 1) σ := by
  rcases hsub with ⟨k, hk0, hkM, hkm, hks⟩
  refine ⟨fun n ↦ if n ≤ M then k n else N' + 1, by simp [hk0], by simp, ?_, fun n hn ↦ ?_⟩
  · intro a ha b hb hab
    change a ≤ M + 1 at ha; change b ≤ M + 1 at hb
    by_cases ha1 : a ≤ M <;> by_cases hb1 : b ≤ M <;> simp only [ha1, hb1, ↓reduceIte]
    · exact hkm ha1 hb1 hab
    · have hle : k a ≤ N' := hkM ▸ hkm.monotoneOn ha1 (le_refl M) ha1; omega
    · omega
    · omega
  · by_cases hltM : n < M
    · simp only [show n ≤ M by omega, show n + 1 ≤ M by omega, ↓reduceIte]
      rw [← hks n hltM]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < k (n + 1) := (Finset.mem_Ico.mp hj).2
      have hle : k (n + 1) ≤ N' :=
        hkM ▸ hkm.monotoneOn (by change n + 1 ≤ M; omega) (le_refl M) (by omega)
      simp [show j ≠ N' by omega]
    · have hnEq : n = M := by omega
      subst hnEq; simp [hkM, hM]

private lemma exists_finite_common_subdivision_step_case {N₁ N₂ : ℕ} {τ₁ τ₂ : ℕ → ℝ}
    (h₁ : IsPosAgility τ₁) (h₂ : IsPosAgility τ₂)
    (hlt : τ₁ N₁ < τ₂ N₂) (heq : partialSum τ₁ (N₁ + 1) = partialSum τ₂ (N₂ + 1))
    (ih : ∀ M₁ M₂ σ₁ σ₂, M₁ + M₂ < (N₁ + 1) + (N₂ + 1) → IsPosAgility σ₁ →
      IsPosAgility σ₂ → partialSum σ₁ M₁ = partialSum σ₂ M₂ →
      ∃ N' τ', IsPosAgility τ' ∧
        IsFiniteSubdivision N' τ' M₁ σ₁ ∧ IsFiniteSubdivision N' τ' M₂ σ₂) :
    ∃ N' τ', IsPosAgility τ' ∧
      IsFiniteSubdivision N' τ' (N₁ + 1) τ₁ ∧ IsFiniteSubdivision N' τ' (N₂ + 1) τ₂ := by
  let α : ℝ := (τ₂ N₂ - τ₁ N₁) / τ₂ N₂
  have hα0 : 0 < α := div_pos (by linarith) (h₂ N₂)
  let τ₂' : ℕ → ℝ := fun j ↦ if j = N₂ then τ₂ N₂ - τ₁ N₁ else τ₂ j
  have hpos₂' : IsPosAgility τ₂' := fun j ↦ by
    by_cases hj : j = N₂
    · simp only [τ₂', hj, ↓reduceIte]; linarith
    · simp only [τ₂', hj, ↓reduceIte]; exact h₂ j
  have hsum_eq : partialSum τ₁ N₁ = partialSum τ₂' (N₂ + 1) := by
    rw [partialSum_succ, partialSum_succ] at heq; rw [partialSum_succ]
    have hpre : partialSum τ₂' N₂ = partialSum τ₂ N₂ := by
      simp only [partialSum_def]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [τ₂', (Finset.mem_range.mp hj).ne]
    simp only [τ₂', ↓reduceIte, hpre]; linarith
  obtain ⟨N', τ', hpos', hsub₁, hsub₂'⟩ :=
    ih N₁ (N₂ + 1) τ₁ τ₂' (by omega) h₁ hpos₂' hsum_eq
  let τ'' : ℕ → ℝ := fun j ↦ if j = N' then τ₁ N₁ else τ' j
  have hpos'' : IsPosAgility τ'' := fun j ↦ by
    by_cases hj : j = N'
    · simp only [τ'', hj, ↓reduceIte]; exact h₁ N₁
    · simp only [τ'', hj, ↓reduceIte]; exact hpos' j
  have hsub₂'_top : IsFiniteSubdivision (N' + 1) τ'' (N₂ + 2) (elemSubdiv τ₂ N₂ α) := by
    rcases hsub₂' with ⟨k, hk0, hkN, hkm, hks⟩
    refine ⟨fun n ↦ if n ≤ N₂ + 1 then k n else N' + 1, by simp [hk0], by simp, ?_, fun n hn ↦ ?_⟩
    · intro a ha b hb hab
      change a ≤ N₂ + 2 at ha; change b ≤ N₂ + 2 at hb
      by_cases ha1 : a ≤ N₂ + 1 <;> by_cases hb1 : b ≤ N₂ + 1 <;> simp only [ha1, hb1, ↓reduceIte]
      · exact hkm ha1 hb1 hab
      · have hle : k a ≤ N' :=
          hkN ▸ hkm.monotoneOn ha1 (by change N₂ + 1 ≤ N₂ + 1; exact le_refl _) ha1
        omega
      · omega
      · omega
    · by_cases hltN : n < N₂ + 1
      · simp only [show n ≤ N₂ + 1 by omega, show n + 1 ≤ N₂ + 1 by omega, ↓reduceIte]
        have hsum_eq' : ∑ j ∈ Finset.Ico (k n) (k (n + 1)), τ'' j =
            ∑ j ∈ Finset.Ico (k n) (k (n + 1)), τ' j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlt : j < k (n + 1) := (Finset.mem_Ico.mp hj).2
          have hle : k (n + 1) ≤ N' := hkN ▸ hkm.monotoneOn (by change n + 1 ≤ N₂ + 1; omega)
            (by change N₂ + 1 ≤ N₂ + 1; exact le_refl _) (by omega)
          simp [τ'', show j ≠ N' by omega]
        rw [hsum_eq', hks n hltN]
        by_cases hn2 : n < N₂
        · rw [elemSubdiv_of_lt τ₂ α hn2]; simp [τ₂', show n ≠ N₂ by omega]
        · have hnEq : n = N₂ := by omega
          subst hnEq; rw [elemSubdiv_eq]; simp only [τ₂', ↓reduceIte, α]
          exact (div_mul_cancel₀ _ (h₂ n).ne').symm
      · have hnEq : n = N₂ + 1 := by omega
        subst hnEq
        simp only [le_refl, ↓reduceIte, show ¬ N₂ + 1 + 1 ≤ N₂ + 1 by omega, hkN,
          Finset.sum_Ico_succ_top (le_refl N'), Finset.Ico_self, Finset.sum_empty,
          zero_add, τ'', elemSubdiv_succ, α]
        have hval : (1 - (τ₂ N₂ - τ₁ N₁) / τ₂ N₂) * τ₂ N₂ = τ₁ N₁ := by
          field_simp [(h₂ N₂).ne']; ring
        exact hval.symm
  exact ⟨N' + 1, τ'', hpos'', isFiniteSubdivision_append_step hsub₁ rfl,
    hsub₂'_top.trans (isFiniteSubdivision_elemSubdiv τ₂ α (Nat.lt_succ_self N₂))⟩

/-- Any two finite positive agilities of the same total duration admit a common positive finite
subdivision. -/
theorem exists_finite_common_subdivision {N₁ N₂ : ℕ} {τ₁ τ₂ : ℕ → ℝ}
    (h₁ : IsPosAgility τ₁) (h₂ : IsPosAgility τ₂)
    (heq : partialSum τ₁ N₁ = partialSum τ₂ N₂) :
    ∃ N' τ', IsPosAgility τ' ∧
      IsFiniteSubdivision N' τ' N₁ τ₁ ∧ IsFiniteSubdivision N' τ' N₂ τ₂ := by
  have hmain : ∀ s N₁ N₂ τ₁ τ₂, N₁ + N₂ = s → IsPosAgility τ₁ → IsPosAgility τ₂ →
      partialSum τ₁ N₁ = partialSum τ₂ N₂ →
      ∃ N' τ', IsPosAgility τ' ∧
        IsFiniteSubdivision N' τ' N₁ τ₁ ∧ IsFiniteSubdivision N' τ' N₂ τ₂ := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro N₁ N₂ τ₁ τ₂ hs h₁ h₂ heq
      cases N₁ with
      | zero =>
        cases N₂ with
        | zero =>
          exact ⟨0, τ₁, h₁, IsFiniteSubdivision.refl 0 τ₁,
            ⟨id, rfl, rfl, strictMono_id.strictMonoOn _, fun _ hn ↦ by omega⟩⟩
        | succ N₂ =>
          exfalso
          have hpos : 0 < partialSum τ₂ (N₂ + 1) := by
            rw [← partialSum_zero τ₂]; exact partialSum_strictMono h₂ (Nat.succ_pos N₂)
          rw [partialSum_zero] at heq; linarith
      | succ N₁ =>
        cases N₂ with
        | zero =>
          exfalso
          have hpos : 0 < partialSum τ₁ (N₁ + 1) := by
            rw [← partialSum_zero τ₁]; exact partialSum_strictMono h₁ (Nat.succ_pos N₁)
          rw [partialSum_zero] at heq; linarith
        | succ N₂ =>
          have ih' : ∀ M₁ M₂ σ₁ σ₂, M₁ + M₂ < (N₁ + 1) + (N₂ + 1) → IsPosAgility σ₁ →
              IsPosAgility σ₂ → partialSum σ₁ M₁ = partialSum σ₂ M₂ →
              ∃ N' τ', IsPosAgility τ' ∧
                IsFiniteSubdivision N' τ' M₁ σ₁ ∧ IsFiniteSubdivision N' τ' M₂ σ₂ :=
            fun M₁ M₂ σ₁ σ₂ hlt hσ₁ hσ₂ ↦ ih (M₁ + M₂) (by omega) M₁ M₂ σ₁ σ₂ rfl hσ₁ hσ₂
          have ih'' : ∀ M₁ M₂ σ₁ σ₂, M₁ + M₂ < (N₂ + 1) + (N₁ + 1) → IsPosAgility σ₁ →
              IsPosAgility σ₂ → partialSum σ₁ M₁ = partialSum σ₂ M₂ →
              ∃ N' τ', IsPosAgility τ' ∧
                IsFiniteSubdivision N' τ' M₁ σ₁ ∧ IsFiniteSubdivision N' τ' M₂ σ₂ :=
            fun M₁ M₂ σ₁ σ₂ hlt hσ₁ hσ₂ ↦ ih (M₁ + M₂) (by omega) M₁ M₂ σ₁ σ₂ rfl hσ₁ hσ₂
          rcases lt_trichotomy (τ₁ N₁) (τ₂ N₂) with hlt | hlast | hgt
          · exact exists_finite_common_subdivision_step_case h₁ h₂ hlt heq ih'
          · have hsum_eq : partialSum τ₁ N₁ = partialSum τ₂ N₂ := by
              rw [partialSum_succ, partialSum_succ] at heq; linarith
            obtain ⟨N', τ', hpos', hsub₁, hsub₂⟩ := ih' N₁ N₂ τ₁ τ₂ (by omega) h₁ h₂ hsum_eq
            let τ'' : ℕ → ℝ := fun j ↦ if j = N' then τ₁ N₁ else τ' j
            have hpos'' : IsPosAgility τ'' := fun j ↦ by
              by_cases hj : j = N'
              · simp only [τ'', hj, ↓reduceIte]; exact h₁ N₁
              · simp only [τ'', hj, ↓reduceIte]; exact hpos' j
            exact ⟨N' + 1, τ'', hpos'',
              isFiniteSubdivision_append_step hsub₁ rfl,
              isFiniteSubdivision_append_step hsub₂ hlast.symm⟩
          · obtain ⟨N', τ', hpos', hsub₂, hsub₁⟩ :=
              exists_finite_common_subdivision_step_case h₂ h₁ hgt heq.symm ih''
            exact ⟨N', τ', hpos', hsub₁, hsub₂⟩
  exact hmain (N₁ + N₂) N₁ N₂ τ₁ τ₂ rfl h₁ h₂ heq

/-- Any nonempty finite family of finite positive agilities of the same total duration `T` admits
a common positive finite subdivision of duration `T`. -/
theorem exists_finite_common_subdivision_finset {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (N : ι → ℕ) (τ : ι → ℕ → ℝ) (T : ℝ)
    (hpos : ∀ i ∈ s, IsPosAgility (τ i))
    (hdur : ∀ i ∈ s, partialSum (τ i) (N i) = T) :
    ∃ N' τ', IsPosAgility τ' ∧ partialSum τ' N' = T ∧
      ∀ i ∈ s, IsFiniteSubdivision N' τ' (N i) (τ i) := by
  classical
  induction s using Finset.induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a s ha ih =>
    by_cases hsEmpty : s.Nonempty
    · obtain ⟨N_s, τ_s, hpos_s, hdur_s, hsub_s⟩ :=
        ih hsEmpty (fun i hi ↦ hpos i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hdur i (Finset.mem_insert_of_mem hi))
      have ha_dur : partialSum (τ a) (N a) = partialSum τ_s N_s := by
        rw [hdur a (Finset.mem_insert_self a s), hdur_s]
      obtain ⟨N', τ', hpos', hsub_a, hsub_s'⟩ :=
        exists_finite_common_subdivision (hpos a (Finset.mem_insert_self a s)) hpos_s ha_dur
      refine ⟨N', τ', hpos', ?_, fun i hi ↦ ?_⟩
      · rw [hsub_s'.partialSum_eq, hdur_s]
      · rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hsub_a
        · exact hsub_s'.trans (hsub_s i hi')
    · rw [Finset.not_nonempty_iff_eq_empty] at hsEmpty
      subst hsEmpty
      refine ⟨N a, τ a, hpos a (Finset.mem_singleton_self a),
        hdur a (Finset.mem_singleton_self a), fun i hi ↦ ?_⟩
      rw [Finset.mem_singleton.mp hi]
      exact IsFiniteSubdivision.refl (N a) (τ a)

/-! ### 4. Concatenation and Splitting Helpers -/

/-- Concatenation of the first `N` entries of `τ₁` followed by `τ₂`. -/
def concatFinite (N : ℕ) (τ₁ τ₂ : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ if n < N then τ₁ n else τ₂ (n - N)

lemma concatFinite_def (N : ℕ) (τ₁ τ₂ : ℕ → ℝ) :
    concatFinite N τ₁ τ₂ = fun n ↦ if n < N then τ₁ n else τ₂ (n - N) :=
  rfl

lemma concatFinite_lt {N n : ℕ} (τ₁ τ₂ : ℕ → ℝ) (h : n < N) :
    concatFinite N τ₁ τ₂ n = τ₁ n := by
  simp [concatFinite_def, h]

lemma concatFinite_ge {N n : ℕ} (τ₁ τ₂ : ℕ → ℝ) (h : N ≤ n) :
    concatFinite N τ₁ τ₂ n = τ₂ (n - N) := by
  simp [concatFinite_def, Nat.not_lt.mpr h]

@[simp]
lemma shift_iterate_concatFinite (N : ℕ) (τ₁ τ₂ : ℕ → ℝ) :
    shift^[N] (concatFinite N τ₁ τ₂) = τ₂ := by
  funext n
  rw [shift_iterate, concatFinite_ge τ₁ τ₂ (Nat.le_add_left N n), Nat.add_sub_cancel]

lemma partialSum_concatFinite (N M : ℕ) (τ₁ τ₂ : ℕ → ℝ) :
    partialSum (concatFinite N τ₁ τ₂) (N + M) = partialSum τ₁ N + partialSum τ₂ M := by
  rw [partialSum_add, shift_iterate_concatFinite]
  congr 1
  simp only [partialSum_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  exact concatFinite_lt τ₁ τ₂ (Finset.mem_range.mp hi)

lemma isPosAgility_concatFinite {N : ℕ} {τ₁ τ₂ : ℕ → ℝ}
    (h₁ : IsPosAgility τ₁) (h₂ : IsPosAgility τ₂) :
    IsPosAgility (concatFinite N τ₁ τ₂) := by
  intro n
  by_cases hn : n < N
  · rw [concatFinite_lt τ₁ τ₂ hn]
    exact h₁ n
  · rw [concatFinite_ge τ₁ τ₂ (Nat.le_of_not_lt hn)]
    exact h₂ (n - N)

/-- Any finite positive agility `τ` of total duration `partialSum τ N > T₁ > 0` admits a finite
subdivision `(N', τ')` having an exact prefix of duration `T₁`. -/
theorem exists_subdiv_split_at_duration {N : ℕ} {τ : ℕ → ℝ} (hτ : IsPosAgility τ)
    {T₁ : ℝ} (hT₁ : 0 < T₁) (hT₁_lt : T₁ < partialSum τ N) :
    ∃ N' M τ', M < N' ∧ IsPosAgility τ' ∧ IsFiniteSubdivision N' τ' N τ ∧
      partialSum τ' M = T₁ := by
  classical
  have hex : ∃ m ≤ N, T₁ ≤ partialSum τ m := ⟨N, le_refl N, hT₁_lt.le⟩
  let m := Nat.find hex
  have hm : m ≤ N ∧ T₁ ≤ partialSum τ m := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0; have hm0 : m = 0 := by omega
    have hle := hm.2; rw [hm0, partialSum_zero] at hle; linarith
  have hm_prev : partialSum τ (m - 1) < T₁ := by
    by_contra hge; push Not at hge; exact Nat.find_min hex (by omega : m - 1 < m) ⟨by omega, hge⟩
  by_cases heq : partialSum τ m = T₁
  · have hm_lt : m < N := by
      by_contra hge; have hmN : m = N := by omega
      rw [hmN] at heq; linarith
    exact ⟨N, m, τ, hm_lt, hτ, IsFiniteSubdivision.refl N τ, heq⟩
  · have hlt : T₁ < partialSum τ m := lt_of_le_of_ne hm.2 (Ne.symm heq)
    let i := m - 1; have hi_eq : i + 1 = m := by omega
    let α : ℝ := (T₁ - partialSum τ i) / τ i
    have hsum_m : partialSum τ m = partialSum τ i + τ i := by rw [← hi_eq, partialSum_succ]
    have hα0 : 0 < α := div_pos (by linarith) (hτ i)
    have hα1 : α < 1 := by rw [div_lt_one (hτ i)]; linarith
    refine ⟨N + 1, i + 1, elemSubdiv τ i α, by omega,
      isPosAgility_elemSubdiv hτ i hα0 hα1, isFiniteSubdivision_elemSubdiv τ α (by omega), ?_⟩
    rw [partialSum_succ, elemSubdiv_eq]
    have hpre : partialSum (elemSubdiv τ i α) i = partialSum τ i := by
      simp only [partialSum_def]
      exact Finset.sum_congr rfl fun j hj ↦ elemSubdiv_of_lt τ α (Finset.mem_range.mp hj)
    rw [hpre, div_mul_cancel₀ _ (hτ i).ne']; linarith

/-- Starting index `blockStart N m = ∑ j ∈ Finset.range m, N j` of the `m`-th block when
concatenating blocks of lengths `N 0, N 1, ...`. -/
def blockStart (N : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, N j

lemma blockStart_def (N : ℕ → ℕ) (m : ℕ) :
    blockStart N m = ∑ j ∈ Finset.range m, N j := rfl

@[simp]
lemma blockStart_zero (N : ℕ → ℕ) : blockStart N 0 = 0 := by simp [blockStart_def]

lemma blockStart_succ (N : ℕ → ℕ) (m : ℕ) :
    blockStart N (m + 1) = blockStart N m + N m := by
  simp [blockStart_def, Finset.sum_range_succ]

lemma blockStart_strictMono {N : ℕ → ℕ} (hN : ∀ m, 1 ≤ N m) : StrictMono (blockStart N) :=
  strictMono_nat_of_lt_succ fun m ↦ by rw [blockStart_succ]; have := hN m; omega

lemma exists_block_of_ge_one {N : ℕ → ℕ} (hN : ∀ m, 1 ≤ N m) (n : ℕ) :
    ∃ m, blockStart N m ≤ n ∧ n < blockStart N (m + 1) := by
  have hex : ∃ m, n < blockStart N (m + 1) := by
    refine ⟨n, ?_⟩
    have hle : ∀ k, k ≤ blockStart N k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [blockStart_succ]; have := hN k; omega
    have := hle (n + 1); omega
  classical
  let m := Nat.find hex
  refine ⟨m, ?_, Nat.find_spec hex⟩
  cases hm : m with
  | zero => simp
  | succ m' => have hnot := Nat.find_min hex (by omega : m' < Nat.find hex); omega

/-- Infinite block concatenation of finite agility blocks `(N m, σ m)`. For each block `m` with
`1 ≤ N m` and `j < N m`, the entry at `blockStart N m + j` equals `σ m j`. -/
noncomputable def concatSeq (N : ℕ → ℕ) (σ : ℕ → ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦
    let := Classical.propDecidable
    if h : ∃ m, blockStart N m ≤ n ∧ n < blockStart N (m + 1) then
      σ (Nat.find h) (n - blockStart N (Nat.find h))
    else 0

lemma concatSeq_block {N : ℕ → ℕ} (hN : ∀ m, 1 ≤ N m) (σ : ℕ → ℕ → ℝ) (m j : ℕ)
    (hj : j < N m) :
    concatSeq N σ (blockStart N m + j) = σ m j := by
  have hex : ∃ k, blockStart N k ≤ blockStart N m + j ∧
      blockStart N m + j < blockStart N (k + 1) :=
    ⟨m, Nat.le_add_right _ _, by rw [blockStart_succ]; omega⟩
  dsimp only [concatSeq]
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hfind : @Nat.find _ (fun a ↦ Classical.propDecidable _) hex = m := by
    have hspec := @Nat.find_spec _ (fun a ↦ Classical.propDecidable _) hex
    have hmono := blockStart_strictMono hN
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : blockStart N (@Nat.find _ (fun a ↦ Classical.propDecidable _) hex + 1) ≤
          blockStart N m := hmono.monotone (Nat.succ_le_of_lt hlt)
      omega
    · have hle : blockStart N (m + 1) ≤
          blockStart N (@Nat.find _ (fun a ↦ Classical.propDecidable _) hex) :=
        hmono.monotone (Nat.succ_le_of_lt hgt)
      rw [blockStart_succ] at hle; omega
  rw [hfind, Nat.add_sub_cancel_left]

lemma shift_iterate_concatSeq_eq {N : ℕ → ℕ} (hN : ∀ m, 1 ≤ N m) (σ : ℕ → ℕ → ℝ) (m j : ℕ)
    (hj : j < N m) :
    (shift^[blockStart N m] (concatSeq N σ)) j = σ m j := by
  rw [shift_iterate, Nat.add_comm, concatSeq_block hN σ m j hj]

lemma partialSum_concatSeq_blockStart {N : ℕ → ℕ} (hN : ∀ m, 1 ≤ N m) (σ : ℕ → ℕ → ℝ) (M : ℕ) :
    partialSum (concatSeq N σ) (blockStart N M) =
      ∑ m ∈ Finset.range M, partialSum (σ m) (N m) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [blockStart_succ, partialSum_add, ih, Finset.sum_range_succ]
    congr 1; simp only [partialSum_def]
    exact Finset.sum_congr rfl fun j hj ↦
      shift_iterate_concatSeq_eq hN σ M j (Finset.mem_range.mp hj)

lemma isPosAgility_concatSeq {N : ℕ → ℕ} (hN : ∀ m, 1 ≤ N m) {σ : ℕ → ℕ → ℝ}
    (hσ : ∀ m, IsPosAgility (σ m)) : IsPosAgility (concatSeq N σ) := by
  intro n
  obtain ⟨m, hm1, hm2⟩ := exists_block_of_ge_one hN n
  have hn : n = blockStart N m + (n - blockStart N m) := by omega
  have hj : n - blockStart N m < N m := by rw [blockStart_succ] at hm2; omega
  rw [hn, concatSeq_block hN σ m (n - blockStart N m) hj]
  exact hσ m (n - blockStart N m)

/-- Infinite concatenation of positive blocks whose durations are uniformly bounded below by `1`
produces a standard agility function. -/
theorem isAgility_concatSeq {N : ℕ → ℕ} (hN : ∀ m, 1 ≤ N m) {σ : ℕ → ℕ → ℝ}
    (hσ : ∀ m, IsPosAgility (σ m)) (hdur : ∀ m, 1 ≤ partialSum (σ m) (N m)) :
    IsAgility (concatSeq N σ) := by
  rw [isAgility_iff_tendsto_partialSum]
  refine ⟨isPosAgility_concatSeq hN hσ, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro b; obtain ⟨M, hM⟩ := exists_nat_ge b
  refine ⟨blockStart N M, fun n hn ↦ ?_⟩
  have hmono := partialSum_mono (isPosAgility_concatSeq hN hσ).isNonneg hn
  have hsum : (M : ℝ) ≤ partialSum (concatSeq N σ) (blockStart N M) := by
    rw [partialSum_concatSeq_blockStart hN σ M, show (M : ℝ) = ∑ _m ∈ Finset.range M, 1 by simp]
    exact Finset.sum_le_sum fun m _ ↦ hdur m
  linarith

/-! ### 5. Infinite Common Subdivisions (Lemma 4) and Decreasing Subdivisions -/

private noncomputable def mergeNext (a b : ℕ → ℝ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 =>
    let (i, j) := mergeNext a b k
    if a i < b j then (i + 1, j)
    else if b j < a i then (i, j + 1)
    else (i + 1, j + 1)

private noncomputable def mergeSeq (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    let (i, j) := mergeNext a b k
    min (a i) (b j)

private lemma mergeNext_sum_ge (a b : ℕ → ℝ) (k : ℕ) :
    k + 2 ≤ (mergeNext a b k).1 + (mergeNext a b k).2 := by
  induction k with
  | zero => simp [mergeNext]
  | succ k ih =>
    simp only [mergeNext]
    split_ifs <;> dsimp only <;> omega

private lemma mergeSeq_inv {a b : ℕ → ℝ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : StrictMono a) (hb : StrictMono b) (k : ℕ) :
    1 ≤ (mergeNext a b k).1 ∧ 1 ≤ (mergeNext a b k).2 ∧
      (∀ x < (mergeNext a b k).1, a x ≤ mergeSeq a b k ∧ ∃ m ≤ k, mergeSeq a b m = a x) ∧
      (∀ y < (mergeNext a b k).2, b y ≤ mergeSeq a b k ∧ ∃ m ≤ k, mergeSeq a b m = b y) ∧
      mergeSeq a b k < a (mergeNext a b k).1 ∧
      mergeSeq a b k < b (mergeNext a b k).2 := by
  induction k with
  | zero =>
    refine ⟨le_refl 1, le_refl 1, fun x hx ↦ ?_, fun y hy ↦ ?_,
      by simpa [mergeSeq, mergeNext, ha0] using ha Nat.zero_lt_one,
      by simpa [mergeSeq, mergeNext, hb0] using hb Nat.zero_lt_one⟩
    · have : x = 0 := by change x < 1 at hx; omega
      subst this; exact ⟨by simp [mergeSeq, ha0], 0, le_refl 0, by simp [mergeSeq, ha0]⟩
    · have : y = 0 := by change y < 1 at hy; omega
      subst this; exact ⟨by simp [mergeSeq, hb0], 0, le_refl 0, by simp [mergeSeq, hb0]⟩
  | succ k ih =>
    rcases ih with ⟨hi1, hj1, hax, hby, hlta, hltb⟩
    have hlt_step : mergeSeq a b k < mergeSeq a b (k + 1) := lt_min hlta hltb
    by_cases h1 : a (mergeNext a b k).1 < b (mergeNext a b k).2
    · have hnext : mergeNext a b (k + 1) = ((mergeNext a b k).1 + 1, (mergeNext a b k).2) := by
        simp [mergeNext, h1]
      have hseq : mergeSeq a b (k + 1) = a (mergeNext a b k).1 := by
        simp [mergeSeq, min_eq_left h1.le]
      rw [hnext, hseq]
      refine ⟨by omega, hj1, fun x hx ↦ ?_, fun y hy ↦ ?_, ha (Nat.lt_succ_self _), h1⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
        · rcases hax x hlt with ⟨hle, m, hm, hmeq⟩
          exact ⟨le_trans hle (hseq ▸ hlt_step.le), m, Nat.le_succ_of_le hm, hmeq⟩
        · exact ⟨le_refl _, k + 1, le_refl _, hseq⟩
      · rcases hby y hy with ⟨hle, m, hm, hmeq⟩
        exact ⟨le_trans hle (hseq ▸ hlt_step.le), m, Nat.le_succ_of_le hm, hmeq⟩
    · by_cases h2 : b (mergeNext a b k).2 < a (mergeNext a b k).1
      · have hnext : mergeNext a b (k + 1) = ((mergeNext a b k).1, (mergeNext a b k).2 + 1) := by
          simp [mergeNext, h1, h2]
        have hseq : mergeSeq a b (k + 1) = b (mergeNext a b k).2 := by
          simp [mergeSeq, min_eq_right h2.le]
        rw [hnext, hseq]
        refine ⟨hi1, by omega, fun x hx ↦ ?_, fun y hy ↦ ?_, h2, hb (Nat.lt_succ_self _)⟩
        · rcases hax x hx with ⟨hle, m, hm, hmeq⟩
          exact ⟨le_trans hle (hseq ▸ hlt_step.le), m, Nat.le_succ_of_le hm, hmeq⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
          · rcases hby y hlt with ⟨hle, m, hm, hmeq⟩
            exact ⟨le_trans hle (hseq ▸ hlt_step.le), m, Nat.le_succ_of_le hm, hmeq⟩
          · exact ⟨le_refl _, k + 1, le_refl _, hseq⟩
      · have heq : a (mergeNext a b k).1 = b (mergeNext a b k).2 :=
          le_antisymm (not_lt.mp h2) (not_lt.mp h1)
        have hnext : mergeNext a b (k + 1) =
            ((mergeNext a b k).1 + 1, (mergeNext a b k).2 + 1) := by
          simp [mergeNext, h1, h2]
        have hseq : mergeSeq a b (k + 1) = a (mergeNext a b k).1 := by
          simp [mergeSeq, heq]
        rw [hnext, hseq]
        refine ⟨by omega, by omega, fun x hx ↦ ?_, fun y hy ↦ ?_,
          ha (Nat.lt_succ_self _), by rw [heq]; exact hb (Nat.lt_succ_self _)⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
          · rcases hax x hlt with ⟨hle, m, hm, hmeq⟩
            exact ⟨le_trans hle (hseq ▸ hlt_step.le), m, Nat.le_succ_of_le hm, hmeq⟩
          · exact ⟨le_refl _, k + 1, le_refl _, hseq⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hy with hlt | rfl
          · rcases hby y hlt with ⟨hle, m, hm, hmeq⟩
            exact ⟨le_trans hle (hseq ▸ hlt_step.le), m, Nat.le_succ_of_le hm, hmeq⟩
          · exact ⟨heq.symm.le, k + 1, le_refl _, hseq.trans heq⟩

private lemma mergeSeq_strictMono {a b : ℕ → ℝ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : StrictMono a) (hb : StrictMono b) : StrictMono (mergeSeq a b) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hinv := mergeSeq_inv ha0 hb0 ha hb k
  simp only [mergeSeq]
  exact lt_min hinv.2.2.2.2.1 hinv.2.2.2.2.2

private lemma mergeSeq_hits_left {a b : ℕ → ℝ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : StrictMono a) (hb : StrictMono b)
    (htend : Filter.Tendsto b Filter.atTop Filter.atTop) (n : ℕ) :
    ∃ m, mergeSeq a b m = a n := by
  obtain ⟨M, hM⟩ := (htend.eventually (Filter.eventually_gt_atTop (a n))).exists
  let k := n + M
  have hsum := mergeNext_sum_ge a b k
  have hinv := mergeSeq_inv ha0 hb0 ha hb k
  have hlt : n < (mergeNext a b k).1 := by
    by_contra hle
    have hM_lt : M < (mergeNext a b k).2 := by omega
    have hbM := (hinv.2.2.2.1 M hM_lt).1
    have han_ge : a (mergeNext a b k).1 ≤ a n := ha.monotone (Nat.not_lt.mp hle)
    linarith [hinv.2.2.2.2.1]
  rcases hinv.2.2.1 n hlt with ⟨_, m, _, hm⟩
  exact ⟨m, hm⟩

private lemma mergeSeq_hits_right {a b : ℕ → ℝ} (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (ha : StrictMono a) (hb : StrictMono b)
    (htend : Filter.Tendsto a Filter.atTop Filter.atTop) (n : ℕ) :
    ∃ m, mergeSeq a b m = b n := by
  obtain ⟨M, hM⟩ := (htend.eventually (Filter.eventually_gt_atTop (b n))).exists
  let k := M + n
  have hsum := mergeNext_sum_ge a b k
  have hinv := mergeSeq_inv ha0 hb0 ha hb k
  have hlt : n < (mergeNext a b k).2 := by
    by_contra hle
    have hM_lt : M < (mergeNext a b k).1 := by omega
    have haM := (hinv.2.2.1 M hM_lt).1
    have hbn_ge : b (mergeNext a b k).2 ≤ b n := hb.monotone (Nat.not_lt.mp hle)
    linarith [hinv.2.2.2.2.2]
  rcases hinv.2.2.2.1 n hlt with ⟨_, m, _, hm⟩
  exact ⟨m, hm⟩

private lemma isSubdivision_of_partialSum_hits {τ' τ : ℕ → ℝ} {u : ℕ → ℝ}
    (hu : StrictMono u) (hsum : ∀ m, partialSum τ' m = u m)
    (h0 : partialSum τ 0 = 0) (hu0 : u 0 = 0) (hmono : StrictMono (partialSum τ))
    (hhits : ∀ n, ∃ k, u k = partialSum τ n) : IsSubdivision τ' τ := by
  classical
  choose k hk using hhits
  refine ⟨k, hu.injective (by rw [hk 0, h0, hu0]), fun x y hxy ↦ hu.lt_iff_lt.mp ?_, fun n ↦ ?_⟩
  · rw [hk x, hk y]
    exact hmono hxy
  · have hle : k n ≤ k (n + 1) :=
      (hu.lt_iff_lt.mp (by rw [hk n, hk (n + 1)]; exact hmono (Nat.lt_succ_self n))).le
    have hdiff : ∑ j ∈ Finset.Ico (k n) (k (n + 1)), τ' j =
        partialSum τ' (k (n + 1)) - partialSum τ' (k n) := by
      rw [partialSum_def, partialSum_def, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
      have hcon := Finset.sum_Ico_consecutive τ' (Nat.zero_le (k n)) hle
      linarith
    rw [hdiff, hsum, hsum, hk (n + 1), hk n, partialSum_succ]
    ring

/-- **Common subdivision of two standard agility functions**: any two standard agility functions
`τ₁` and `τ₂` admit a common standard agility subdivision `τ'`. -/
theorem exists_common_subdivision {τ₁ τ₂ : ℕ → ℝ} (h₁ : IsAgility τ₁) (h₂ : IsAgility τ₂) :
    ∃ τ', IsAgility τ' ∧ IsSubdivision τ' τ₁ ∧ IsSubdivision τ' τ₂ := by
  let a := partialSum τ₁
  let b := partialSum τ₂
  have ha0 : a 0 = 0 := partialSum_zero τ₁
  have hb0 : b 0 = 0 := partialSum_zero τ₂
  have ha : StrictMono a := partialSum_strictMono h₁.isPos
  have hb : StrictMono b := partialSum_strictMono h₂.isPos
  let u := mergeSeq a b
  have hu : StrictMono u := mergeSeq_strictMono ha0 hb0 ha hb
  let τ' : ℕ → ℝ := fun j ↦ u (j + 1) - u j
  have hpos' : IsPosAgility τ' := fun j ↦ sub_pos.mpr (hu (Nat.lt_succ_self j))
  have hsum_eq : ∀ m, partialSum τ' m = u m := by
    intro m
    induction m with
    | zero => simp [u, mergeSeq]
    | succ m ih => rw [partialSum_succ, ih]; dsimp only [τ']; ring
  have hsub₁ := isSubdivision_of_partialSum_hits hu hsum_eq ha0 rfl ha
    (mergeSeq_hits_left ha0 hb0 ha hb h₂.tendsto_partialSum)
  have hsub₂ := isSubdivision_of_partialSum_hits hu hsum_eq hb0 rfl hb
    (mergeSeq_hits_right ha0 hb0 ha hb h₁.tendsto_partialSum)
  exact ⟨τ', hsub₁.isAgility_of_pos h₁ hpos', hsub₁, hsub₂⟩

private lemma sum_range_sub_nat (L : ℕ) :
    ∑ j ∈ Finset.range L, ((L - j : ℕ) : ℝ) = ((L * (L + 1) : ℕ) : ℝ) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ',
      Finset.sum_congr rfl (fun j _ ↦ by simp : ∀ j ∈ Finset.range L,
        ((L + 1 - (j + 1) : ℕ) : ℝ) = ((L - j : ℕ) : ℝ)),
      ih, Nat.sub_zero]
    push_cast; ring

private noncomputable def decBlock (t : ℝ) (L j : ℕ) : ℝ :=
  if j < L then 2 * t * ((L - j : ℕ) : ℝ) / ((L * (L + 1) : ℕ) : ℝ) else 1

private lemma decBlock_pos {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 1 ≤ L) (j : ℕ) :
    0 < decBlock t L j := by
  dsimp only [decBlock]
  split_ifs with hj
  · have : 0 < ((L - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
    have : 0 < ((L * (L + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hL (Nat.succ_pos L)
    positivity
  · exact one_pos

private lemma decBlock_sum {t : ℝ} {L : ℕ} (hL : 1 ≤ L) :
    ∑ j ∈ Finset.range L, decBlock t L j = t := by
  have hcon : ∀ j ∈ Finset.range L,
      decBlock t L j = (2 * t / ((L * (L + 1) : ℕ) : ℝ)) * ((L - j : ℕ) : ℝ) := fun j hj ↦ by
    simp only [decBlock, Finset.mem_range.mp hj, ↓reduceIte]; ring
  rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum, sum_range_sub_nat]
  have hden : ((L * (L + 1) : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.mul_pos hL (Nat.succ_pos L)).ne'
  field_simp [hden]

private lemma decBlock_strictAntiOn {t : ℝ} (ht : 0 < t) {L : ℕ} (hL : 1 ≤ L)
    {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (h2 : j₂ < L) : decBlock t L j₂ < decBlock t L j₁ := by
  simp only [decBlock, lt_trans h12 h2, h2, ↓reduceIte]
  have hden : 0 < ((L * (L + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hL (Nat.succ_pos L)
  have hlt : ((L - j₂ : ℕ) : ℝ) < ((L - j₁ : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_lt_sub_left (lt_trans h12 h2) h12
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (by positivity)) hden

private lemma decBlock_zero_eq {t : ℝ} {L : ℕ} (hL : 1 ≤ L) :
    decBlock t L 0 = 2 * t / ((L + 1 : ℕ) : ℝ) := by
  simp only [decBlock, Nat.pos_of_ne_zero (by omega : L ≠ 0), ↓reduceIte, Nat.sub_zero]
  push_cast
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  have hL1 : (L : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hL0, hL1]

private lemma exists_decBlock_of_bound {t M : ℝ} (ht : 0 < t) (hM : 0 < M) :
    ∃ L, 1 ≤ L ∧ decBlock t L 0 < M := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * t / M)
  refine ⟨k + 1, Nat.le_add_left 1 k, ?_⟩
  have hden : (0 : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by positivity
  rw [decBlock_zero_eq (Nat.le_add_left 1 k), div_lt_iff₀ hden]
  rw [div_lt_iff₀ hM] at hk
  have hle : (k : ℝ) < ((k + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
  nlinarith

private noncomputable def decBlockLen (t M : ℝ) : ℕ :=
  let := Classical.propDecidable
  if h : 0 < t ∧ 0 < M then Nat.find (exists_decBlock_of_bound h.1 h.2) else 1

private lemma decBlockLen_spec {t M : ℝ} (ht : 0 < t) (hM : 0 < M) :
    1 ≤ decBlockLen t M ∧ decBlock t (decBlockLen t M) 0 < M := by
  dsimp only [decBlockLen]
  split_ifs with h
  · exact @Nat.find_spec _ (fun a ↦ Classical.propDecidable _) (exists_decBlock_of_bound ht hM)
  · exact absurd ⟨ht, hM⟩ h

private noncomputable def decSubdivLen (τ : ℕ → ℝ) : ℕ → ℕ
  | 0 => decBlockLen (τ 0) 1
  | n + 1 =>
    let L_prev := decSubdivLen τ n
    decBlockLen (τ (n + 1)) (decBlock (τ n) L_prev (L_prev - 1))

private lemma decSubdivLen_ge_one {τ : ℕ → ℝ} (hτ : IsAgility τ) (n : ℕ) :
    1 ≤ decSubdivLen τ n := by
  induction n with
  | zero => exact (decBlockLen_spec (hτ.pos 0) one_pos).1
  | succ n ih => exact (decBlockLen_spec (hτ.pos (n + 1)) (decBlock_pos (hτ.pos n) ih _)).1

private lemma decSubdivLen_lt {τ : ℕ → ℝ} (hτ : IsAgility τ) (n : ℕ) :
    decBlock (τ (n + 1)) (decSubdivLen τ (n + 1)) 0 <
      decBlock (τ n) (decSubdivLen τ n) (decSubdivLen τ n - 1) :=
  (decBlockLen_spec (hτ.pos (n + 1)) (decBlock_pos (hτ.pos n) (decSubdivLen_ge_one hτ n) _)).2

/-- Every standard agility function admits a strictly decreasing standard agility subdivision. -/
theorem exists_decreasing_subdivision {τ : ℕ → ℝ} (hτ : IsAgility τ) :
    ∃ τ', IsDecreasingAgility τ' ∧ IsSubdivision τ' τ := by
  let L := decSubdivLen τ
  let σ : ℕ → ℕ → ℝ := fun n ↦ decBlock (τ n) (L n)
  have hL : ∀ n, 1 ≤ L n := decSubdivLen_ge_one hτ
  have hσ_pos : ∀ n, IsPosAgility (σ n) := fun n j ↦ decBlock_pos (hτ.pos n) (hL n) j
  have hσ_sum : ∀ n, partialSum (σ n) (L n) = τ n := by
    intro n
    rw [partialSum_def]
    exact decBlock_sum (hL n)
  let τ' := concatSeq L σ
  have hpos' : IsPosAgility τ' := isPosAgility_concatSeq hL hσ_pos
  have hsub : IsSubdivision τ' τ := by
    refine ⟨blockStart L, blockStart_zero L, blockStart_strictMono hL, fun n ↦ ?_⟩
    rw [blockStart_succ]
    have hbij : ∑ j ∈ Finset.Ico (blockStart L n) (blockStart L n + L n), τ' j =
        ∑ r ∈ Finset.range (L n), τ' (blockStart L n + r) := by
      refine Finset.sum_bij (fun j _ ↦ j - blockStart L n) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ _; rw [Finset.mem_Ico] at hj₁ hj₂; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨blockStart L n + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; rw [Finset.mem_Ico] at hj; congr 1; omega
    rw [hbij, ← hσ_sum n, partialSum_def]
    exact Finset.sum_congr rfl fun r hr ↦ concatSeq_block hL σ n r (Finset.mem_range.mp hr)
  have hanti : StrictAnti τ' := by
    refine strictAnti_nat_of_succ_lt fun j ↦ ?_
    obtain ⟨m, _, hm2⟩ := exists_block_of_ge_one hL j
    rw [blockStart_succ] at hm2
    let r := j - blockStart L m
    have hr : r < L m := by omega
    have hj_eq : j = blockStart L m + r := by omega
    by_cases hr_succ : r + 1 < L m
    · rw [show τ' (j + 1) = σ m (r + 1) by
          rw [show j + 1 = blockStart L m + (r + 1) by omega]
          exact concatSeq_block hL σ m (r + 1) hr_succ,
        show τ' j = σ m r by rw [hj_eq]; exact concatSeq_block hL σ m r hr]
      exact decBlock_strictAntiOn (hτ.pos m) (hL m) (Nat.lt_succ_self r) hr_succ
    · have hr_last : r = L m - 1 := by omega
      rw [show τ' (j + 1) = σ (m + 1) 0 by
          rw [show j + 1 = blockStart L (m + 1) + 0 by rw [blockStart_succ]; omega]
          exact concatSeq_block hL σ (m + 1) 0 (hL (m + 1)),
        show τ' j = σ m (L m - 1) by
          rw [hj_eq, hr_last]; exact concatSeq_block hL σ m (L m - 1) (by have := hL m; omega)]
      exact decSubdivLen_lt hτ m
  exact ⟨τ', ⟨hsub.isAgility_of_pos hτ hpos', hanti⟩, hsub⟩

end Papers.arxiv_2112_03018

end
