module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Yang, Xiao-xiao Li, Meng-yuan Jin, Long
   Li, Hua Wang, Xiao-Dong Zhang, "Subtrees and BC-subtrees of maximum degree no more than k in
   trees", arXiv:2110.03307 (v1), https://arxiv.org/abs/2110.03307. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Weight-Tuple Shift Algebra for Degree-Bounded Tree Enumeration

Algebraic shift identities for `(k + 1)`-tuples of vertex weights `Fin (k + 1) → R` over a
commutative semiring `R`, capturing the truncated sums `∑_{i = 0}^{k - d} w_i`,
`∑_{i = 1}^{k - d} w_i`, shifted entries `w_{j - d}`, and leaf-contraction update steps
`w'_0 = w_0`, `w'_i = w_i + w_{i - 1} c` without natural-number truncated subtraction pitfalls.

## Main declarations

- `sumLe`, `sumPosLe`, `evalShift`, `contractStep` and their `_def` / base simplification lemmas.
- `sumLe_contractStep`, `sumPosLe_contractStep`, `evalShift_contractStep`: universal one-step
  contraction shift identities.
- `sum_evalShift_eq_sumLe`, `sum_pos_evalShift_eq_sumLe_of_pos`, `sum_pos_evalShift_zero`:
  identities connecting shifted root weights to truncated sums in edge-splitting formulas.

## Source correspondence

Supports the weight-vector updates and truncated-sum conventions in Sections 2–5
(`Sec:Terminology`, `sec:theojustifica`, `sec:algoforbcsubtree`) of
`ESandBCsdegk.tex` (`arXiv:2110.03307v1`).
-/

public section

namespace Papers.arxiv_2110_03307

variable {R : Type*} [CommSemiring R]

/-- Truncated sum `∑_{i = 0}^{k - d} w_i` over a `(k + 1)`-tuple `w`, vanishing when `k < d`. -/
def sumLe {k : ℕ} (w : Fin (k + 1) → R) (d : ℕ) : R :=
  ∑ i : Fin (k + 1), if i.1 + d ≤ k then w i else 0

/-- Positive-index truncated sum `∑_{i = 1}^{k - d} w_i` over `w`, vanishing when `k ≤ d`. -/
def sumPosLe {k : ℕ} (w : Fin (k + 1) → R) (d : ℕ) : R :=
  ∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + d ≤ k then w i else 0

/-- Shifted entry `w_{j - d}` of a `(k + 1)`-tuple `w`, equal to `0` when `j < d`. -/
def evalShift {k : ℕ} (w : Fin (k + 1) → R) (j : Fin (k + 1)) (d : ℕ) : R :=
  if h : d ≤ j.1 then w ⟨j.1 - d, by omega⟩ else 0

/-- Contraction update `w'_0 = w_0`, `w'_i = w_i + w_{i - 1} * c` for `1 ≤ i ≤ k`. -/
def contractStep {k : ℕ} (w : Fin (k + 1) → R) (c : R) : Fin (k + 1) → R :=
  fun i ↦ if i.1 = 0 then w i else w i + w ⟨i.1 - 1, by omega⟩ * c

theorem sumLe_def {k : ℕ} (w : Fin (k + 1) → R) (d : ℕ) :
    sumLe w d = ∑ i : Fin (k + 1), if i.1 + d ≤ k then w i else 0 := by rfl

theorem sumPosLe_def {k : ℕ} (w : Fin (k + 1) → R) (d : ℕ) :
    sumPosLe w d = ∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + d ≤ k then w i else 0 := by rfl

theorem evalShift_def {k : ℕ} (w : Fin (k + 1) → R) (j : Fin (k + 1)) (d : ℕ) :
    evalShift w j d = if h : d ≤ j.1 then w ⟨j.1 - d, by omega⟩ else 0 := by rfl

theorem contractStep_def {k : ℕ} (w : Fin (k + 1) → R) (c : R) :
    contractStep w c = fun i ↦ if i.1 = 0 then w i else w i + w ⟨i.1 - 1, by omega⟩ * c := by
  rfl

@[simp]
theorem contractStep_zero {k : ℕ} (w : Fin (k + 1) → R) (c : R) :
    contractStep w c 0 = w 0 := by
  simp [contractStep]

@[simp]
theorem contractStep_succ {k : ℕ} (w : Fin (k + 1) → R) (c : R) (i : Fin k) :
    contractStep w c i.succ = w i.succ + w i.castSucc * c := by
  simp [contractStep]; rfl

@[simp]
theorem sumLe_zero {k : ℕ} (w : Fin (k + 1) → R) :
    sumLe w 0 = ∑ i : Fin (k + 1), w i := by
  rw [sumLe_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
  simp [hi]

@[simp]
theorem sumLe_of_lt {k : ℕ} (w : Fin (k + 1) → R) {d : ℕ} (hd : k < d) :
    sumLe w d = 0 := by
  rw [sumLe_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : ¬ i.1 + d ≤ k := by omega
  simp [hi]

@[simp]
theorem sumPosLe_of_le {k : ℕ} (w : Fin (k + 1) → R) {d : ℕ} (hd : k ≤ d) :
    sumPosLe w d = 0 := by
  rw [sumPosLe_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi : ¬ (1 ≤ i.1 ∧ i.1 + d ≤ k) := by omega
  simp [hi]

@[simp]
theorem evalShift_zero {k : ℕ} (w : Fin (k + 1) → R) (j : Fin (k + 1)) :
    evalShift w j 0 = w j := by
  simp [evalShift]

@[simp]
theorem evalShift_of_gt {k : ℕ} (w : Fin (k + 1) → R) (j : Fin (k + 1)) {d : ℕ} (hd : j.1 < d) :
    evalShift w j d = 0 := by
  have h : ¬ d ≤ j.1 := by omega
  simp [evalShift, h]

/-- Single-entry initial vector `(y, 0, ..., 0)` of length `k + 1`. -/
def initVec (k : ℕ) (y : R) : Fin (k + 1) → R :=
  fun i ↦ if i.1 = 0 then y else 0

theorem initVec_def (k : ℕ) (y : R) :
    initVec k y = fun i ↦ if i.1 = 0 then y else 0 := by rfl

@[simp]
theorem initVec_zero (k : ℕ) (y : R) : initVec k y 0 = y := by
  simp [initVec]

@[simp]
theorem initVec_succ (k : ℕ) (y : R) (i : Fin k) : initVec k y i.succ = 0 := by
  simp [initVec]

@[simp]
theorem sumLe_initVec {k : ℕ} (y : R) {d : ℕ} (hd : d ≤ k) :
    sumLe (initVec k y) d = y := by
  rw [sumLe_def, Fin.sum_univ_succ]
  simp [initVec, hd]

@[simp]
theorem sumPosLe_initVec {k : ℕ} (y : R) (d : ℕ) :
    sumPosLe (initVec k y) d = 0 := by
  rw [sumPosLe_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases h0 : i.1 = 0
  · simp [h0]
  · simp [initVec, h0]

theorem evalShift_initVec {k : ℕ} (y : R) (j : Fin (k + 1)) (d : ℕ) :
    evalShift (initVec k y) j d = if j.1 = d then y else 0 := by
  unfold evalShift initVec
  by_cases h : j.1 = d
  · subst h; simp
  · by_cases hle : d ≤ j.1
    · have hne : j.1 - d ≠ 0 := by omega
      simp [hle, h, hne]
    · simp [hle, h]

/-- Key contraction shift identity for `sumLe`: holds unconditionally for all `k, d : ℕ`. -/
theorem sumLe_contractStep {k : ℕ} (w : Fin (k + 1) → R) (c : R) (d : ℕ) :
    sumLe (contractStep w c) d = sumLe w d + sumLe w (d + 1) * c := by
  unfold sumLe
  rw [Finset.sum_mul]
  have hsplit :
      (∑ i : Fin (k + 1), if i.1 + d ≤ k then contractStep w c i else 0) =
      (∑ i : Fin (k + 1), if i.1 + d ≤ k then w i else 0) +
      (∑ i : Fin (k + 1),
        if h : 1 ≤ i.1 ∧ i.1 + d ≤ k then w ⟨i.1 - 1, by omega⟩ * c else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : i.1 = 0
    · by_cases hd : i.1 + d ≤ k
      · simp [contractStep, h0]
      · simp [hd]
    · have h1 : 1 ≤ i.1 := by omega
      by_cases hd : i.1 + d ≤ k
      · simp [contractStep, h0, h1, hd]
      · simp [hd]
  rw [hsplit]
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (if h : 1 ≤ (0 : Fin (k + 1)).1 ∧ (0 : Fin (k + 1)).1 + d ≤ k
      then w ⟨(0 : Fin (k + 1)).1 - 1, by omega⟩ * c else 0) = 0 := by simp
  have hlast : (if (Fin.last k).1 + (d + 1) ≤ k then w (Fin.last k) else 0) * c = 0 := by
    simp [Fin.val_last]
  rw [h0, zero_add, hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i.1 + (d + 1) ≤ k
  · have h' : i.1 + 1 + d ≤ k := by omega
    simp [h, h']; rfl
  · have h' : ¬ i.1 + 1 + d ≤ k := by omega
    simp [h, h']

/-- Key contraction shift identity for `sumPosLe`: shifting turns a leaf sum into a non-leaf
sum with degree increased by `1`. -/
theorem sumPosLe_contractStep {k : ℕ} (w : Fin (k + 1) → R) (c : R) (d : ℕ) :
    sumPosLe (contractStep w c) d = sumPosLe w d + sumLe w (d + 1) * c := by
  unfold sumPosLe sumLe
  rw [Finset.sum_mul]
  have hsplit :
      (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + d ≤ k then contractStep w c i else 0) =
      (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + d ≤ k then w i else 0) +
      (∑ i : Fin (k + 1),
        if h : 1 ≤ i.1 ∧ i.1 + d ≤ k then w ⟨i.1 - 1, by omega⟩ * c else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : 1 ≤ i.1 ∧ i.1 + d ≤ k
    · have h0 : i.1 ≠ 0 := by omega
      simp [contractStep, h, h0]
    · simp [h]
  rw [hsplit]
  congr 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (if h : 1 ≤ (0 : Fin (k + 1)).1 ∧ (0 : Fin (k + 1)).1 + d ≤ k
      then w ⟨(0 : Fin (k + 1)).1 - 1, by omega⟩ * c else 0) = 0 := by simp
  have hlast : (if (Fin.last k).1 + (d + 1) ≤ k then w (Fin.last k) else 0) * c = 0 := by
    simp [Fin.val_last]
  rw [h0, zero_add, hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : i.1 + (d + 1) ≤ k
  · have h' : i.1 + 1 + d ≤ k := by omega
    simp [h, h']; rfl
  · have h' : ¬ i.1 + 1 + d ≤ k := by omega
    simp [h, h']

/-- Key contraction shift identity for `evalShift`: holds unconditionally for all `j` and `d`. -/
theorem evalShift_contractStep {k : ℕ} (w : Fin (k + 1) → R) (c : R) (j : Fin (k + 1)) (d : ℕ) :
    evalShift (contractStep w c) j d = evalShift w j d + evalShift w j (d + 1) * c := by
  unfold evalShift
  by_cases h1 : d ≤ j.1
  · by_cases h2 : d + 1 ≤ j.1
    · have hne : j.1 - d ≠ 0 := by omega
      have hidx : (⟨j.1 - d - 1, by omega⟩ : Fin (k + 1)) = ⟨j.1 - (d + 1), by omega⟩ := by
        ext; dsimp; omega
      simp [contractStep, h1, h2, hne, hidx]
    · have heq : j.1 - d = 0 := by omega
      simp [contractStep, h1, h2, heq]
  · have h2 : ¬ d + 1 ≤ j.1 := by omega
    simp [h1, h2]

/-- Summing `evalShift w i d` over `0 ≤ i ≤ k - 1` gives `sumLe w (d + 1)`. -/
theorem sum_evalShift_eq_sumLe {k : ℕ} (w : Fin (k + 1) → R) (d : ℕ) :
    (∑ i : Fin (k + 1), if i.1 + 1 ≤ k then evalShift w i d else 0) = sumLe w (d + 1) := by
  unfold evalShift sumLe
  refine Finset.sum_bij_ne_zero
    (fun i _ hi ↦ ⟨i.1 - d, by omega⟩)
    (fun _ _ _ ↦ Finset.mem_univ _)
    (fun i₁ _ hi₁ i₂ _ hi₂ heq ↦ ?_)
    (fun m _ hm ↦ ?_)
    (fun i _ hi ↦ ?_)
  · have h1 : i₁.1 + 1 ≤ k ∧ d ≤ i₁.1 := by
      by_contra hc; apply hi₁; split_ifs with ha hb <;> simp_all
    have h2 : i₂.1 + 1 ≤ k ∧ d ≤ i₂.1 := by
      by_contra hc; apply hi₂; split_ifs with ha hb <;> simp_all
    ext; have := congrArg Fin.val heq; dsimp at this; omega
  · have hmd : m.1 + (d + 1) ≤ k := by
      by_contra hc; exact hm (by simp [hc])
    refine ⟨⟨m.1 + d, by omega⟩, Finset.mem_univ _, ?_, ?_⟩
    · intro h0
      have hlt : m.1 + d + 1 ≤ k := by omega
      have hle : d ≤ m.1 + d := by omega
      have hsub : (⟨m.1 + d - d, by omega⟩ : Fin (k + 1)) = m := by ext; dsimp; omega
      simp only [hlt, ↓reduceIte, hle, ↓reduceDIte, hsub] at h0
      exact hm (by simp [hmd, h0])
    · ext; dsimp; omega
  · have h1 : i.1 + 1 ≤ k ∧ d ≤ i.1 := by
      by_contra hc; apply hi; split_ifs with ha hb <;> simp_all
    have h2 : i.1 - d + (d + 1) ≤ k := by omega
    simp [h1.1, h1.2, h2]

/-- Summing `evalShift w i d` over `1 ≤ i ≤ k - 1` gives `sumLe w (d + 1)` when `1 ≤ d`. -/
theorem sum_pos_evalShift_eq_sumLe_of_pos {k : ℕ} (w : Fin (k + 1) → R) {d : ℕ} (hd : 1 ≤ d) :
    (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then evalShift w i d else 0) =
      sumLe w (d + 1) := by
  rw [← sum_evalShift_eq_sumLe]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h1 : 1 ≤ i.1
  · simp [h1]
  · have hi0 : i.1 < d := by omega
    simp [h1, evalShift_of_gt w i hi0]

/-- Summing `evalShift w i 0` over `1 ≤ i ≤ k - 1` gives `sumPosLe w 1`. -/
theorem sum_pos_evalShift_zero {k : ℕ} (w : Fin (k + 1) → R) :
    (∑ i : Fin (k + 1), if 1 ≤ i.1 ∧ i.1 + 1 ≤ k then evalShift w i 0 else 0) = sumPosLe w 1 := by
  simp [sumPosLe, evalShift]

end Papers.arxiv_2110_03307
