module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Avis, Sergio Hernández-Cuenca, "On
   the foundations and extremal structure of the holographic entropy cone", arXiv:2102.07535,
   https://arxiv.org/abs/2102.07535, DOI: https://doi.org/10.1016/j.dam.2022.11.016. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07535.Defs
public import Papers.arxiv_2102_07535.Polyhedrality

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof by Contraction and Validity of 3-Party MMI

Formalization of Section 4.1 of Avis and Hernández-Cuenca (2021),
*On the foundations and extremal structure of the holographic entropy cone* (`arXiv:2102.07535`),
under standard Lean axioms:
- Bitstrings $Q_m = \{0, 1\}^m$, weighted Hamming distances `weightedHamming` ($d_\gamma$), and
  contraction maps `IsContractionMap`.
- Occurrence vectors `occurVec`, cut atoms `cutAtom` ($W(x)$), and valid atom bitstrings
  `IsValidAtomBitstring` ($A_n(\mathcal{I}_L)$).
- Lemma 1 (`lem:cut`): `cutOfBoolFun_term_iff` and `cutOfBoolFun_isCutFor`.
- Lemma 2 (`lem:edges`): `cutEdges_minimalMinCut_eq_biUnion`,
  `cutWeight_minimalMinCut_eq_sum_sym2`, and the Boolean cut formula
  `cutWeight_cutOfBoolFun_eq_sum_sym2`.
- Theorem 4 (`thm:contraction`): `thm_contraction`, proving validity of candidate inequalities on
  $H_n$ via contraction maps on $A_n(\mathcal{I}_L)$.
- Monogamy of mutual information (MMI) on 3 terminals (`mmi_valid_three`) via Table 1
  (`mmiContraction`).
-/

public section

namespace Papers.arxiv_2102_07535

open scoped BigOperators

/-! ### 1. Bitstrings and weighted Hamming distance (`eq:df`) -/

/-- Binary bitstrings of length $m$, representing the unit $m$-cube $Q_m = \{0, 1\}^m$. -/
abbrev Bitstring (m : ℕ) := Fin m → Bool

/-- Weighted Hamming distance $d_\gamma(x, y) = \sum_{k : x_k \ne y_k} \gamma_k$ on $Q_m$. -/
def weightedHamming {m : ℕ} (γ : Fin m → ℝ) (x y : Bitstring m) : ℝ :=
  ∑ k : Fin m, if x k ≠ y k then γ k else 0

/-- Definitional unfolding of `weightedHamming`. -/
theorem weightedHamming_def {m : ℕ} (γ : Fin m → ℝ) (x y : Bitstring m) :
    weightedHamming γ x y = ∑ k : Fin m, if x k ≠ y k then γ k else 0 := by rfl

/-- Weighted Hamming distance from a bitstring to itself is zero. -/
@[simp] theorem weightedHamming_self {m : ℕ} (γ : Fin m → ℝ) (x : Bitstring m) :
    weightedHamming γ x x = 0 := by
  simp [weightedHamming]

/-- Symmetry of `weightedHamming`. -/
theorem weightedHamming_comm {m : ℕ} (γ : Fin m → ℝ) (x y : Bitstring m) :
    weightedHamming γ x y = weightedHamming γ y x := by
  simp only [weightedHamming, ne_comm]

/-- Nonnegativity of `weightedHamming` for nonnegative weights. -/
theorem weightedHamming_nonneg {m : ℕ} {γ : Fin m → ℝ} (hγ : ∀ k, 0 ≤ γ k)
    (x y : Bitstring m) : 0 ≤ weightedHamming γ x y :=
  Finset.sum_nonneg fun k _ ↦ by split_ifs <;> first | exact hγ k | exact le_refl 0

/-- Absolute-difference representation $\sum_k \gamma_k |x_k - y_k|$ of `weightedHamming`. -/
theorem weightedHamming_eq_abs {m : ℕ} (γ : Fin m → ℝ) (x y : Bitstring m) :
    weightedHamming γ x y =
      ∑ k : Fin m, γ k * |(if x k then (1 : ℝ) else 0) - (if y k then 1 else 0)| := by
  rw [weightedHamming_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  cases x k <;> cases y k <;> norm_num

/-- A map $f : Q_L \to Q_R$ is a $d_\alpha$-$d_\beta$ contraction on $D \subseteq Q_L$ if
$d_\beta(f(x), f(y)) \le d_\alpha(x, y)$ for all $x, y \in D$. -/
def IsContractionMap {L R : ℕ} (α : Fin L → ℝ) (β : Fin R → ℝ)
    (D : Set (Bitstring L)) (f : Bitstring L → Bitstring R) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, weightedHamming β (f x) (f y) ≤ weightedHamming α x y

/-- Definitional unfolding of `IsContractionMap`. -/
theorem isContractionMap_def {L R : ℕ} (α : Fin L → ℝ) (β : Fin R → ℝ)
    (D : Set (Bitstring L)) (f : Bitstring L → Bitstring R) :
    IsContractionMap α β D f =
      (∀ x ∈ D, ∀ y ∈ D, weightedHamming β (f x) (f y) ≤ weightedHamming α x y) := by rfl

/-- Characterization of `IsContractionMap`. -/
theorem isContractionMap_iff {L R : ℕ} (α : Fin L → ℝ) (β : Fin R → ℝ)
    (D : Set (Bitstring L)) (f : Bitstring L → Bitstring R) :
    IsContractionMap α β D f ↔
      ∀ x ∈ D, ∀ y ∈ D, weightedHamming β (f x) (f y) ≤ weightedHamming α x y := by rfl

/-! ### 2. Occurrence vectors, cut atoms $W(x)$, and $A_n(\mathcal{I}_L)$ (`eq:occur`, `eq:Wx`) -/

/-- Occurrence vector $x^{(i)} \in Q_m$ for extended terminal $i \in [n; N]$ relative to a
family of terminal subsets `sets : Fin m → TermSet n` (`eq:occur`). -/
def occurVec {n m : ℕ} (sets : Fin m → TermSet n) (i : Fin (n + 1)) : Bitstring m :=
  fun k ↦ if hi : i.1 < n then decide (⟨i.1, hi⟩ ∈ (sets k).1) else false

/-- Definitional unfolding of `occurVec`. -/
theorem occurVec_def {n m : ℕ} (sets : Fin m → TermSet n) (i : Fin (n + 1)) :
    occurVec sets i =
      fun k ↦ if hi : i.1 < n then decide (⟨i.1, hi⟩ ∈ (sets k).1) else false := by rfl

/-- Evaluation of `occurVec` on a terminal index `i.castSucc`. -/
@[simp] theorem occurVec_castSucc {n m : ℕ} (sets : Fin m → TermSet n) (i : Fin n)
    (k : Fin m) :
    occurVec sets i.castSucc k = decide (i ∈ (sets k).1) := by
  simp [occurVec, i.2]

/-- The occurrence vector of the sink (`Fin.last n`) is the all-false bitstring. -/
@[simp] theorem occurVec_last {n m : ℕ} (sets : Fin m → TermSet n) (k : Fin m) :
    occurVec sets (Fin.last n) k = false := by
  simp [occurVec]

/-- The cut atom $W(x) = \bigcap_{l=1}^L W_{I_l}^{x_l} \subseteq [N]$ indexed by
$x \in Q_L$ (`eq:Wx`). -/
noncomputable def cutAtom {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (x : Bitstring L) : Finset (Fin N) :=
  Finset.univ.filter fun v ↦ ∀ l : Fin L, decide (v ∈ minimalMinCut h hw (lhsSets l)) = x l

/-- Membership characterization for `cutAtom`. -/
@[simp] theorem mem_cutAtom {n N L : ℕ} {h : n < N} {w : Weight N} {hw : ∀ e, 0 ≤ w e}
    {lhsSets : Fin L → TermSet n} {x : Bitstring L} {v : Fin N} :
    v ∈ cutAtom h hw lhsSets x ↔
      ∀ l : Fin L, decide (v ∈ minimalMinCut h hw (lhsSets l)) = x l := by
  simp [cutAtom]

/-- Boolean-value membership characterization for `cutAtom`. -/
theorem mem_cutAtom_iff_mem {n N L : ℕ} {h : n < N} {w : Weight N} {hw : ∀ e, 0 ≤ w e}
    {lhsSets : Fin L → TermSet n} {x : Bitstring L} {v : Fin N} :
    v ∈ cutAtom h hw lhsSets x ↔
      ∀ l : Fin L, (v ∈ minimalMinCut h hw (lhsSets l) ↔ x l = true) := by
  rw [mem_cutAtom]
  refine forall_congr' fun l ↦ ?_
  cases x l <;> simp

/-- Distinct bitstrings index pairwise disjoint cut atoms $W(x) \cap W(y) = \varnothing$. -/
theorem cutAtom_disjoint {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) {x y : Bitstring L} (hxy : x ≠ y) :
    Disjoint (cutAtom h hw lhsSets x) (cutAtom h hw lhsSets y) := by
  refine Finset.disjoint_left.mpr fun v hx hy ↦ hxy (funext fun l ↦ ?_)
  exact ((mem_cutAtom.mp hx l).symm.trans (mem_cutAtom.mp hy l))

/-- Every terminal vertex lies in the cut atom of its occurrence vector. -/
theorem termVert_mem_cutAtom {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (i : Fin n) :
    termVert h i ∈ cutAtom h hw lhsSets (occurVec lhsSets i.castSucc) := by
  rw [mem_cutAtom]
  intro l
  simp [(minimalMinCut_isCutFor h hw (lhsSets l)).2 i]

/-- The sink vertex lies in the cut atom of the all-false occurrence vector. -/
theorem sinkVert_mem_cutAtom {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) :
    sinkVert (by omega) ∈ cutAtom h hw lhsSets (occurVec lhsSets (Fin.last n)) := by
  rw [mem_cutAtom]
  intro l
  simp [(minimalMinCut_isCutFor h hw (lhsSets l)).1]

/-- The unique bitstring $x \in Q_L$ whose cut atom $W(x)$ contains vertex $v \in [N]$. -/
noncomputable def atomBitstring {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (v : Fin N) : Bitstring L :=
  fun l ↦ decide (v ∈ minimalMinCut h hw (lhsSets l))

/-- Evaluation of `atomBitstring`. -/
@[simp] theorem atomBitstring_apply {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (v : Fin N) (l : Fin L) :
    atomBitstring h hw lhsSets v l = decide (v ∈ minimalMinCut h hw (lhsSets l)) := by rfl

/-- Every vertex belongs to `cutAtom` of its `atomBitstring`. -/
theorem mem_cutAtom_atomBitstring {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (v : Fin N) :
    v ∈ cutAtom h hw lhsSets (atomBitstring h hw lhsSets v) := by
  rw [mem_cutAtom]
  intro l
  rfl

/-- Characterization of `v ∈ cutAtom ... x` by equality with `atomBitstring`. -/
theorem mem_cutAtom_iff_eq_atomBitstring {n N L : ℕ} {h : n < N} {w : Weight N}
    {hw : ∀ e, 0 ≤ w e} {lhsSets : Fin L → TermSet n} {x : Bitstring L} {v : Fin N} :
    v ∈ cutAtom h hw lhsSets x ↔ x = atomBitstring h hw lhsSets v := by
  constructor
  · intro hv
    funext l
    exact (mem_cutAtom.mp hv l).symm
  · rintro rfl
    exact mem_cutAtom_atomBitstring h hw lhsSets v

/-- Every vertex $v \in [N]$ belongs to a unique cut atom $W(x)$. -/
theorem mem_cutAtom_unique {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (v : Fin N) :
    ∃! x : Bitstring L, v ∈ cutAtom h hw lhsSets x :=
  ⟨atomBitstring h hw lhsSets v, mem_cutAtom_atomBitstring h hw lhsSets v,
    fun _ hx ↦ mem_cutAtom_iff_eq_atomBitstring.mp hx⟩

/-- The atom bitstring of a terminal vertex is its occurrence vector. -/
@[simp] theorem atomBitstring_termVert {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (i : Fin n) :
    atomBitstring h hw lhsSets (termVert h i) = occurVec lhsSets i.castSucc :=
  (mem_cutAtom_iff_eq_atomBitstring.mp (termVert_mem_cutAtom h hw lhsSets i)).symm

/-- The atom bitstring of the sink vertex is the sink occurrence vector. -/
@[simp] theorem atomBitstring_sinkVert {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) :
    atomBitstring h hw lhsSets (sinkVert (by omega)) = occurVec lhsSets (Fin.last n) :=
  (mem_cutAtom_iff_eq_atomBitstring.mp (sinkVert_mem_cutAtom h hw lhsSets)).symm

/-- Predicate defining $A_n(\mathcal{I}_L) \subseteq Q_L$: bitstrings $x$ whose $1$-coordinates
form a pairwise intersecting upper set in $\mathcal{I}_L$. -/
def IsValidAtomBitstring {n L : ℕ} (lhsSets : Fin L → TermSet n) (x : Bitstring L) : Prop :=
  (∀ l₁ l₂, x l₁ = true → x l₂ = true → ((lhsSets l₁).1 ∩ (lhsSets l₂).1).Nonempty) ∧
    (∀ l₁ l₂, x l₁ = true → (lhsSets l₁).1 ⊆ (lhsSets l₂).1 → x l₂ = true)

/-- Definitional unfolding of `IsValidAtomBitstring`. -/
theorem isValidAtomBitstring_def {n L : ℕ} (lhsSets : Fin L → TermSet n) (x : Bitstring L) :
    IsValidAtomBitstring lhsSets x =
      ((∀ l₁ l₂, x l₁ = true → x l₂ = true → ((lhsSets l₁).1 ∩ (lhsSets l₂).1).Nonempty) ∧
        (∀ l₁ l₂, x l₁ = true → (lhsSets l₁).1 ⊆ (lhsSets l₂).1 → x l₂ = true)) := by rfl

/-- Characterization of `IsValidAtomBitstring`. -/
theorem isValidAtomBitstring_iff {n L : ℕ} (lhsSets : Fin L → TermSet n) (x : Bitstring L) :
    IsValidAtomBitstring lhsSets x ↔
      (∀ l₁ l₂, x l₁ = true → x l₂ = true → ((lhsSets l₁).1 ∩ (lhsSets l₂).1).Nonempty) ∧
        (∀ l₁ l₂, x l₁ = true → (lhsSets l₁).1 ⊆ (lhsSets l₂).1 → x l₂ = true) := by rfl

/-- Computable decidability of `IsValidAtomBitstring`. -/
instance instDecidablePredIsValidAtomBitstring {n L : ℕ} (lhsSets : Fin L → TermSet n) :
    DecidablePred (IsValidAtomBitstring lhsSets) := fun x ↦
  let _ : ∀ l₁ l₂ : Fin L, Decidable (((lhsSets l₁).1 ∩ (lhsSets l₂).1).Nonempty) :=
    fun l₁ l₂ ↦ decidable_of_iff ((lhsSets l₁).1 ∩ (lhsSets l₂).1 ≠ ∅)
      Finset.nonempty_iff_ne_empty.symm
  decidable_of_iff
    ((∀ l₁ l₂ : Fin L, x l₁ = true → x l₂ = true → ((lhsSets l₁).1 ∩ (lhsSets l₂).1).Nonempty) ∧
      (∀ l₁ l₂ : Fin L, x l₁ = true → (lhsSets l₁).1 ⊆ (lhsSets l₂).1 → x l₂ = true))
    (isValidAtomBitstring_iff lhsSets x).symm

/-- If the cut atom $W(x)$ is non-empty, then $x \in A_n(\mathcal{I}_L)$. -/
theorem isValidAtomBitstring_of_cutAtom_nonempty {n N L : ℕ} {h : n < N} {w : Weight N}
    {hw : ∀ e, 0 ≤ w e} {lhsSets : Fin L → TermSet n} {x : Bitstring L}
    (hne : (cutAtom h hw lhsSets x).Nonempty) : IsValidAtomBitstring lhsSets x := by
  obtain ⟨v, hv⟩ := hne
  rw [mem_cutAtom_iff_mem] at hv
  refine ⟨fun l₁ l₂ h1 h2 ↦ ?_, fun l₁ l₂ h1 hsub ↦ ?_⟩
  · have hv₁ : v ∈ minimalMinCut h hw (lhsSets l₁) := (hv l₁).mpr h1
    have hv₂ : v ∈ minimalMinCut h hw (lhsSets l₂) := (hv l₂).mpr h2
    have hnd : ¬ Disjoint (minimalMinCut h hw (lhsSets l₁))
        (minimalMinCut h hw (lhsSets l₂)) :=
      fun hd ↦ Finset.disjoint_left.mp hd hv₁ hv₂
    have hndI : ¬ Disjoint (lhsSets l₁).1 (lhsSets l₂).1 :=
      fun hd ↦ hnd ((minimalMinCut_disjoint_iff h hw (lhsSets l₁) (lhsSets l₂)).mp hd)
    exact Finset.not_disjoint_iff.mp hndI |>.elim fun i hi ↦
      ⟨i, Finset.mem_inter.mpr hi⟩
  · have hv₁ : v ∈ minimalMinCut h hw (lhsSets l₁) := (hv l₁).mpr h1
    have hv₂ : v ∈ minimalMinCut h hw (lhsSets l₂) :=
      (minimalMinCut_subset_iff h hw (lhsSets l₁) (lhsSets l₂)).mp hsub hv₁
    exact (hv l₂).mp hv₂

/-- Every vertex's atom bitstring belongs to $A_n(\mathcal{I}_L)$. -/
theorem atomBitstring_isValidAtomBitstring {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (v : Fin N) :
    IsValidAtomBitstring lhsSets (atomBitstring h hw lhsSets v) :=
  isValidAtomBitstring_of_cutAtom_nonempty ⟨v, mem_cutAtom_atomBitstring h hw lhsSets v⟩

/-- Every occurrence vector $x^{(i)}$ ($i \in [n; N]$) belongs to $A_n(\mathcal{I}_L)$. -/
theorem occurVec_isValidAtomBitstring {n L : ℕ} (lhsSets : Fin L → TermSet n)
    (i : Fin (n + 1)) : IsValidAtomBitstring lhsSets (occurVec lhsSets i) := by
  by_cases hi : i.1 < n
  · let t : Fin n := ⟨i.1, hi⟩
    have ht : occurVec lhsSets i = occurVec lhsSets t.castSucc := rfl
    rw [ht]
    refine ⟨fun l₁ l₂ h1 h2 ↦ ?_, fun l₁ l₂ h1 hsub ↦ ?_⟩
    · simp only [occurVec_castSucc, decide_eq_true_eq] at h1 h2
      exact ⟨t, Finset.mem_inter.mpr ⟨h1, h2⟩⟩
    · simp only [occurVec_castSucc, decide_eq_true_eq] at h1 ⊢
      exact hsub h1
  · have hl : i = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    subst hl
    refine ⟨fun l₁ l₂ h1 ↦ ?_, fun l₁ l₂ h1 ↦ ?_⟩ <;> simp at h1

/-- The finite set $A_n(\mathcal{I}_L)$ of valid atom bitstrings. -/
def validAtomBitstrings {n L : ℕ} (lhsSets : Fin L → TermSet n) : Finset (Bitstring L) :=
  Finset.univ.filter (IsValidAtomBitstring lhsSets)

/-- Membership in `validAtomBitstrings`. -/
@[simp] theorem mem_validAtomBitstrings {n L : ℕ} (lhsSets : Fin L → TermSet n)
    (x : Bitstring L) :
    x ∈ validAtomBitstrings lhsSets ↔ IsValidAtomBitstring lhsSets x := by
  simp [validAtomBitstrings]

/-- Reconstruction of each minimal min-cut $W_{I_l}$ from valid cut atoms (`eq:WIWx`):
$W_{I_l} = \bigcup_{x \in A_n(\mathcal{I}_L),\, x_l = 1} W(x)$. -/
theorem minimalMinCut_eq_biUnion_cutAtom {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (l : Fin L) :
    minimalMinCut h hw (lhsSets l) =
      (Finset.univ.filter fun x : Bitstring L ↦
        IsValidAtomBitstring lhsSets x ∧ x l = true).biUnion (cutAtom h hw lhsSets) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_cutAtom_iff_eq_atomBitstring]
  constructor
  · intro hv
    refine ⟨atomBitstring h hw lhsSets v,
      ⟨atomBitstring_isValidAtomBitstring h hw lhsSets v, ?_⟩, rfl⟩
    simp [hv]
  · rintro ⟨x, ⟨_, hxl⟩, rfl⟩
    simpa [atomBitstring_apply] using hxl

/-! ### 3. Lemma 1 (`lem:cut`) -/

/-- The cut $U^g = \bigcup_{x \in A_n(\mathcal{I}_L),\, g(x) = 1} W(x)$ determined by a Boolean
function $g : Q_L \to \{0, 1\}$. -/
noncomputable def cutOfBoolFun {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (g : Bitstring L → Bool) : Finset (Fin N) :=
  (Finset.univ.filter fun x ↦ IsValidAtomBitstring lhsSets x ∧ g x = true).biUnion
    (cutAtom h hw lhsSets)

/-- Membership characterization for `cutOfBoolFun`. -/
theorem mem_cutOfBoolFun {n N L : ℕ} {h : n < N} {w : Weight N} {hw : ∀ e, 0 ≤ w e}
    {lhsSets : Fin L → TermSet n} {g : Bitstring L → Bool} {v : Fin N} :
    v ∈ cutOfBoolFun h hw lhsSets g ↔
      ∃ x : Bitstring L, IsValidAtomBitstring lhsSets x ∧ g x = true ∧
        v ∈ cutAtom h hw lhsSets x := by
  simp [cutOfBoolFun, and_assoc]

/-- A vertex $v$ belongs to $U^g$ if and only if $g$ evaluates to `true` on `atomBitstring v`. -/
@[simp] theorem mem_cutOfBoolFun_iff_atomBitstring {n N L : ℕ} {h : n < N} {w : Weight N}
    {hw : ∀ e, 0 ≤ w e} {lhsSets : Fin L → TermSet n} {g : Bitstring L → Bool} {v : Fin N} :
    v ∈ cutOfBoolFun h hw lhsSets g ↔ g (atomBitstring h hw lhsSets v) = true := by
  rw [mem_cutOfBoolFun]
  constructor
  · rintro ⟨x, _, hxg, hv⟩
    rwa [← mem_cutAtom_iff_eq_atomBitstring.mp hv]
  · intro hg
    exact ⟨atomBitstring h hw lhsSets v, atomBitstring_isValidAtomBitstring h hw lhsSets v,
      hg, mem_cutAtom_atomBitstring h hw lhsSets v⟩

/-- Projection $g(x) = x_l$ recovers the minimal min-cut $W_{I_l}$. -/
theorem cutOfBoolFun_coord_eq_minimalMinCut {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (l : Fin L) :
    cutOfBoolFun h hw lhsSets (fun x ↦ x l) = minimalMinCut h hw (lhsSets l) :=
  (minimalMinCut_eq_biUnion_cutAtom h hw lhsSets l).symm

/-- **Lemma 1 (`lem:cut`)**: $U^g \cap [n] = J$ if and only if $g(x^{(i)}) = \delta(i \in J)$
for every terminal $i \in [n]$. -/
theorem cutOfBoolFun_term_iff {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (g : Bitstring L → Bool) (J : Finset (Fin n)) :
    (∀ i : Fin n, termVert h i ∈ cutOfBoolFun h hw lhsSets g ↔ i ∈ J) ↔
      (∀ i : Fin n, g (occurVec lhsSets i.castSucc) = decide (i ∈ J)) := by
  refine forall_congr' fun i ↦ ?_
  rw [mem_cutOfBoolFun_iff_atomBitstring, atomBitstring_termVert]
  cases g (occurVec lhsSets i.castSucc) <;> simp

/-- If $g(x^{(N)}) = 0$ and $g(x^{(i)}) = \delta(i \in J)$ for all $i \in [n]$, then $U^g$ is a
cut for $J$. -/
theorem cutOfBoolFun_isCutFor {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (g : Bitstring L → Bool) (J : TermSet n)
    (hsink : g (occurVec lhsSets (Fin.last n)) = false)
    (hterm : ∀ i : Fin n, g (occurVec lhsSets i.castSucc) = decide (i ∈ J.1)) :
    IsCutFor h J (cutOfBoolFun h hw lhsSets g) := by
  refine ⟨?_, (cutOfBoolFun_term_iff h hw lhsSets g J.1).mpr hterm⟩
  rw [mem_cutOfBoolFun_iff_atomBitstring, atomBitstring_sinkVert, hsink]
  decide

/-! ### 4. Lemma 2 (`lem:edges`) and Boolean cut-weight formula -/

/-- The edge set $E(x, y)$ of edges with one endpoint in $W(x)$ and the other in $W(y)$
(`eq:edgexx`). -/
noncomputable def betweenAtomEdges {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (x y : Bitstring L) : Finset (Edge N) :=
  Finset.univ.filter fun e ↦ Sym2.map (atomBitstring h hw lhsSets) e.1 = s(x, y)

/-- Endpoint characterization for `betweenAtomEdges`. -/
theorem mem_betweenAtomEdges {n N L : ℕ} {h : n < N} {w : Weight N} {hw : ∀ e, 0 ≤ w e}
    {lhsSets : Fin L → TermSet n} {x y : Bitstring L} {e : Edge N} :
    e ∈ betweenAtomEdges h hw lhsSets x y ↔
      ∃ u v : Fin N, e.1 = s(u, v) ∧ u ∈ cutAtom h hw lhsSets x ∧ v ∈ cutAtom h hw lhsSets y := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ a b =>
    simp only [betweenAtomEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Sym2.map_mk, mem_cutAtom_iff_eq_atomBitstring]
    constructor
    · intro hxy
      rw [Sym2.eq_iff] at hxy
      rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨a, b, rfl, h1.symm, h2.symm⟩
      · exact ⟨b, a, Sym2.eq_swap, h2.symm, h1.symm⟩
    · rintro ⟨u, v, heq, hu, hv⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [hu, hv]
      · simp [hu, hv, Sym2.eq_swap]

/-- Symmetry $E(x, y) = E(y, x)$. -/
theorem betweenAtomEdges_comm {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (x y : Bitstring L) :
    betweenAtomEdges h hw lhsSets x y = betweenAtomEdges h hw lhsSets y x := by
  ext e
  simp only [betweenAtomEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Sym2.eq_swap]

/-- Edge sets $E(x_1, y_1)$ and $E(x_2, y_2)$ are disjoint for distinct unordered pairs. -/
theorem betweenAtomEdges_disjoint {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) {x₁ y₁ x₂ y₂ : Bitstring L}
    (hne : s(x₁, y₁) ≠ s(x₂, y₂)) :
    Disjoint (betweenAtomEdges h hw lhsSets x₁ y₁) (betweenAtomEdges h hw lhsSets x₂ y₂) := by
  refine Finset.disjoint_left.mpr fun e h1 h2 ↦ hne ?_
  simp only [betweenAtomEdges, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  exact h1.symm.trans h2

/-- Total weight $\|E(x, y)\|$ of the edges between $W(x)$ and $W(y)$. -/
noncomputable def betweenAtomWeight {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (x y : Bitstring L) : ℝ :=
  ∑ e ∈ betweenAtomEdges h hw lhsSets x y, w e

/-- Definitional unfolding of `betweenAtomWeight`. -/
theorem betweenAtomWeight_def {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (x y : Bitstring L) :
    betweenAtomWeight h hw lhsSets x y =
      ∑ e ∈ betweenAtomEdges h hw lhsSets x y, w e := by rfl

/-- Symmetry $\|E(x, y)\| = \|E(y, x)\|$. -/
theorem betweenAtomWeight_comm {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (x y : Bitstring L) :
    betweenAtomWeight h hw lhsSets x y = betweenAtomWeight h hw lhsSets y x := by
  simp only [betweenAtomWeight, betweenAtomEdges_comm]

/-- Nonnegativity of `betweenAtomWeight` for nonnegative edge weights. -/
theorem betweenAtomWeight_nonneg {n N L : ℕ} (h : n < N) {w : Weight N} (hw : ∀ e, 0 ≤ w e)
    (lhsSets : Fin L → TermSet n) (x y : Bitstring L) :
    0 ≤ betweenAtomWeight h hw lhsSets x y :=
  Finset.sum_nonneg fun e _ ↦ hw e

/-- Unordered pairs $\mathrm{Sym}^2(A_n(\mathcal{I}_L))$ of valid atom bitstrings. -/
def validAtomPairs {n L : ℕ} (lhsSets : Fin L → TermSet n) : Finset (Sym2 (Bitstring L)) :=
  (validAtomBitstrings lhsSets).sym2

/-- Membership of `s(x, y)` in `validAtomPairs`. -/
theorem mk_mem_validAtomPairs {n L : ℕ} (lhsSets : Fin L → TermSet n)
    (x y : Bitstring L) :
    s(x, y) ∈ validAtomPairs lhsSets ↔
      IsValidAtomBitstring lhsSets x ∧ IsValidAtomBitstring lhsSets y := by
  simp [validAtomPairs]

/-- General membership characterization for `validAtomPairs`. -/
@[simp] theorem mem_validAtomPairs {n L : ℕ} (lhsSets : Fin L → TermSet n)
    (p : Sym2 (Bitstring L)) :
    p ∈ validAtomPairs lhsSets ↔ ∀ x ∈ p, IsValidAtomBitstring lhsSets x := by
  simp [validAtomPairs]

/-- Edge set $E(x, y)$ lifted to unordered pairs $p \in \mathrm{Sym}^2(Q_L)$. -/
noncomputable def pairBetweenAtomEdges {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (p : Sym2 (Bitstring L)) :
    Finset (Edge N) :=
  Sym2.lift ⟨betweenAtomEdges h hw lhsSets, betweenAtomEdges_comm h hw lhsSets⟩ p

/-- Evaluation of `pairBetweenAtomEdges` on `s(x, y)`. -/
@[simp] theorem pairBetweenAtomEdges_mk {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (x y : Bitstring L) :
    pairBetweenAtomEdges h hw lhsSets s(x, y) = betweenAtomEdges h hw lhsSets x y := by rfl

/-- Distinct unordered pairs yield disjoint edge sets. -/
theorem pairBetweenAtomEdges_disjoint {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) {p q : Sym2 (Bitstring L)}
    (hpq : p ≠ q) :
    Disjoint (pairBetweenAtomEdges h hw lhsSets p) (pairBetweenAtomEdges h hw lhsSets q) := by
  induction p using Sym2.ind with
  | _ x₁ y₁ =>
    induction q using Sym2.ind with
    | _ x₂ y₂ =>
      exact betweenAtomEdges_disjoint h hw lhsSets hpq

/-- Weight $\|E(x, y)\|$ lifted to unordered pairs $p \in \mathrm{Sym}^2(Q_L)$. -/
noncomputable def pairBetweenAtomWeight {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (p : Sym2 (Bitstring L)) : ℝ :=
  Sym2.lift ⟨betweenAtomWeight h hw lhsSets, betweenAtomWeight_comm h hw lhsSets⟩ p

/-- Evaluation of `pairBetweenAtomWeight` on `s(x, y)`. -/
@[simp] theorem pairBetweenAtomWeight_mk {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (x y : Bitstring L) :
    pairBetweenAtomWeight h hw lhsSets s(x, y) = betweenAtomWeight h hw lhsSets x y := by rfl

/-- `pairBetweenAtomWeight` equals the sum of edge weights over `pairBetweenAtomEdges`. -/
theorem pairBetweenAtomWeight_eq_sum {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (p : Sym2 (Bitstring L)) :
    pairBetweenAtomWeight h hw lhsSets p = ∑ e ∈ pairBetweenAtomEdges h hw lhsSets p, w e := by
  induction p using Sym2.ind with
  | _ x y => rfl

/-- Nonnegativity of `pairBetweenAtomWeight`. -/
theorem pairBetweenAtomWeight_nonneg {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (p : Sym2 (Bitstring L)) :
    0 ≤ pairBetweenAtomWeight h hw lhsSets p := by
  induction p using Sym2.ind with
  | _ x y => exact betweenAtomWeight_nonneg h hw lhsSets x y

/-- Predicate asserting $g(x) \ne g(y)$ for an unordered pair $p = \{x, y\}$. -/
def pairBoolNe {m : ℕ} (g : Bitstring m → Bool) (p : Sym2 (Bitstring m)) : Prop :=
  Sym2.lift ⟨fun x y ↦ xor (g x) (g y), fun a b ↦ Bool.xor_comm (g a) (g b)⟩ p = true

/-- Evaluation of `pairBoolNe` on `s(x, y)`. -/
@[simp] theorem pairBoolNe_mk {m : ℕ} (g : Bitstring m → Bool) (x y : Bitstring m) :
    pairBoolNe g s(x, y) ↔ g x ≠ g y := by
  simp only [pairBoolNe, Sym2.lift_mk]
  cases g x <;> cases g y <;> decide

/-- Decidability of `pairBoolNe`. -/
instance instDecidablePredPairBoolNe {m : ℕ} (g : Bitstring m → Bool) :
    DecidablePred (pairBoolNe g) := fun p ↦
  inferInstanceAs (Decidable
    (Sym2.lift ⟨fun x y ↦ xor (g x) (g y), fun a b ↦ Bool.xor_comm (g a) (g b)⟩ p = true))

/-- Numerical indicator difference $|g(x) - g(y)| \in \{0, 1\}$ lifted to unordered pairs. -/
def pairBoolAbsDiff {m : ℕ} (g : Bitstring m → Bool) (p : Sym2 (Bitstring m)) : ℝ :=
  Sym2.lift ⟨fun x y ↦ |(if g x then (1 : ℝ) else 0) - (if g y then 1 else 0)|,
    fun _ _ ↦ abs_sub_comm _ _⟩ p

/-- Evaluation of `pairBoolAbsDiff` on `s(x, y)`. -/
@[simp] theorem pairBoolAbsDiff_mk {m : ℕ} (g : Bitstring m → Bool) (x y : Bitstring m) :
    pairBoolAbsDiff g s(x, y) = |(if g x then (1 : ℝ) else 0) - (if g y then 1 else 0)| := by rfl

/-- Indicator form of `pairBoolAbsDiff`. -/
theorem pairBoolAbsDiff_eq_ite {m : ℕ} (g : Bitstring m → Bool) (p : Sym2 (Bitstring m)) :
    pairBoolAbsDiff g p = if pairBoolNe g p then 1 else 0 := by
  induction p using Sym2.ind with
  | _ x y =>
    simp only [pairBoolAbsDiff_mk, pairBoolNe_mk]
    cases g x <;> cases g y <;> norm_num

/-- Edge-set decomposition for the cut $U^g$ of any Boolean function $g$. -/
theorem cutEdges_cutOfBoolFun_eq_biUnion {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (g : Bitstring L → Bool) :
    cutEdges (cutOfBoolFun h hw lhsSets g) =
      ((validAtomPairs lhsSets).filter (pairBoolNe g)).biUnion
        (pairBetweenAtomEdges h hw lhsSets) := by
  ext e
  simp only [mem_cutEdges, Finset.mem_biUnion, Finset.mem_filter, mem_validAtomPairs]
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    rw [crossesCut_mk]
    simp only [mem_cutOfBoolFun_iff_atomBitstring]
    constructor
    · intro hne
      refine ⟨s(atomBitstring h hw lhsSets u, atomBitstring h hw lhsSets v), ⟨?_, ?_⟩, ?_⟩
      · intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
          exact atomBitstring_isValidAtomBitstring h hw lhsSets _
      · rw [pairBoolNe_mk]
        intro heq
        apply hne
        rw [heq]
      · simp [pairBetweenAtomEdges_mk, betweenAtomEdges]
    · rintro ⟨p, ⟨_, hne⟩, heMem⟩
      induction p using Sym2.ind with
      | _ x y =>
        rw [pairBoolNe_mk] at hne
        rw [pairBetweenAtomEdges_mk] at heMem
        simp only [betweenAtomEdges, Finset.mem_filter, Finset.mem_univ, true_and,
          Sym2.map_mk, Sym2.eq_iff] at heMem
        rcases heMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · intro heq
          apply hne
          cases hu : g (atomBitstring h hw lhsSets u) <;>
            cases hv : g (atomBitstring h hw lhsSets v) <;> simp_all
        · intro heq
          apply hne
          cases hu : g (atomBitstring h hw lhsSets u) <;>
            cases hv : g (atomBitstring h hw lhsSets v) <;> simp_all

/-- Cut-weight formula $\|C(U^g)\| = \sum_{\{x, y\} \subseteq A_n(\mathcal{I}_L)}
|g(x) - g(y)| \cdot \|E(x, y)\|$ for any Boolean function $g$. -/
theorem cutWeight_cutOfBoolFun_eq_sum_sym2 {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (g : Bitstring L → Bool) :
    cutWeight w (cutOfBoolFun h hw lhsSets g) =
      ∑ p ∈ validAtomPairs lhsSets,
        pairBoolAbsDiff g p * pairBetweenAtomWeight h hw lhsSets p := by
  rw [cutWeight_def, cutEdges_cutOfBoolFun_eq_biUnion h hw lhsSets g, Finset.sum_biUnion]
  · simp only [← pairBetweenAtomWeight_eq_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [pairBoolAbsDiff_eq_ite]
    split_ifs <;> ring
  · intro p _ q _ hpq
    exact pairBetweenAtomEdges_disjoint h hw lhsSets hpq

/-- **Lemma 2 (`lem:edges`, edge set)**: $C(W_{I_l}) = \bigcup_{\{x, y\} \in
\mathrm{Sym}^2(A_n(\mathcal{I}_L)),\, x_l \ne y_l} E(x, y)$. -/
theorem cutEdges_minimalMinCut_eq_biUnion {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (l : Fin L) :
    cutEdges (minimalMinCut h hw (lhsSets l)) =
      ((validAtomPairs lhsSets).filter (pairBoolNe fun x ↦ x l)).biUnion
        (pairBetweenAtomEdges h hw lhsSets) := by
  rw [← cutOfBoolFun_coord_eq_minimalMinCut h hw lhsSets l]
  exact cutEdges_cutOfBoolFun_eq_biUnion h hw lhsSets (fun x ↦ x l)

/-- **Lemma 2 (`lem:edges`, total weight)**: $\|C(W_{I_l})\| =
\sum_{\{x, y\} \subseteq A_n(\mathcal{I}_L)} |x_l - y_l| \cdot \|E(x, y)\|$. -/
theorem cutWeight_minimalMinCut_eq_sum_sym2 {n N L : ℕ} (h : n < N) {w : Weight N}
    (hw : ∀ e, 0 ≤ w e) (lhsSets : Fin L → TermSet n) (l : Fin L) :
    cutWeight w (minimalMinCut h hw (lhsSets l)) =
      ∑ p ∈ validAtomPairs lhsSets,
        pairBoolAbsDiff (fun x ↦ x l) p * pairBetweenAtomWeight h hw lhsSets p := by
  rw [← cutOfBoolFun_coord_eq_minimalMinCut h hw lhsSets l]
  exact cutWeight_cutOfBoolFun_eq_sum_sym2 h hw lhsSets (fun x ↦ x l)

/-! ### 5. Theorem 4 (`thm:contraction`) -/

/-- Weighted Hamming distance lifted to unordered pairs $p \in \mathrm{Sym}^2(Q_m)$. -/
def pairWeightedHamming {m : ℕ} (γ : Fin m → ℝ) (p : Sym2 (Bitstring m)) : ℝ :=
  Sym2.lift ⟨weightedHamming γ, weightedHamming_comm γ⟩ p

/-- Evaluation of `pairWeightedHamming` on `s(x, y)`. -/
@[simp] theorem pairWeightedHamming_mk {m : ℕ} (γ : Fin m → ℝ) (x y : Bitstring m) :
    pairWeightedHamming γ s(x, y) = weightedHamming γ x y := by rfl

private lemma pairWeightedHamming_eq_sum_absDiff {m : ℕ} (γ : Fin m → ℝ)
    (p : Sym2 (Bitstring m)) :
    pairWeightedHamming γ p = ∑ k : Fin m, γ k * pairBoolAbsDiff (fun x ↦ x k) p := by
  induction p using Sym2.ind with
  | _ x y => exact weightedHamming_eq_abs γ x y

private lemma pairWeightedHamming_map_eq_sum_absDiff {L R : ℕ} (β : Fin R → ℝ)
    (f : Bitstring L → Bitstring R) (p : Sym2 (Bitstring L)) :
    pairWeightedHamming β (Sym2.map f p) =
      ∑ r : Fin R, β r * pairBoolAbsDiff (fun x ↦ f x r) p := by
  induction p using Sym2.ind with
  | _ x y => exact weightedHamming_eq_abs β (f x) (f y)

/-- **Theorem 4 (`thm:contraction`)**: If $f : A_n(\mathcal{I}_L) \to Q_R$ is a
$d_\alpha$-$d_\beta$ contraction map (with $\beta \ge 0$) sending every extended-terminal
occurrence vector $x^{(i)}$ to $y^{(i)}$, then $\sum_{r=1}^R \beta_r S_{J_r} \le
\sum_{l=1}^L \alpha_l S_{I_l}$ holds for every $S \in H_n$. -/
theorem thm_contraction {n L R : ℕ} {α : Fin L → ℝ} {β : Fin R → ℝ}
    (hβ : ∀ r, 0 ≤ β r) {lhsSets : Fin L → TermSet n} {rhsSets : Fin R → TermSet n}
    {f : Bitstring L → Bitstring R}
    (hf_contr : IsContractionMap α β { x | IsValidAtomBitstring lhsSets x } f)
    (hf_occ : ∀ i : Fin (n + 1), f (occurVec lhsSets i) = occurVec rhsSets i)
    {S : SVec n} (hS : S ∈ hecCone n) :
    ∑ r : Fin R, β r * S (rhsSets r) ≤ ∑ l : Fin L, α l * S (lhsSets l) := by
  obtain ⟨N, h, hR⟩ := mem_hecCone_iff.mp hS
  obtain ⟨w, hwp⟩ := (isRealizableIn_iff h S).mp hR
  obtain ⟨hw, rfl⟩ := (isValidPair_iff h S w).mp hwp
  have hLHS : ∑ l : Fin L, α l * sVecOfWeight h w (lhsSets l) =
      ∑ p ∈ validAtomPairs lhsSets,
        pairWeightedHamming α p * pairBetweenAtomWeight h hw lhsSets p := by
    calc ∑ l : Fin L, α l * sVecOfWeight h w (lhsSets l)
        = ∑ l : Fin L, α l * cutWeight w (minimalMinCut h hw (lhsSets l)) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [sVecOfWeight_apply, cutWeight_minimalMinCut h hw]
      _ = ∑ l : Fin L, ∑ p ∈ validAtomPairs lhsSets,
            α l * (pairBoolAbsDiff (fun x ↦ x l) p * pairBetweenAtomWeight h hw lhsSets p) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [cutWeight_minimalMinCut_eq_sum_sym2 h hw lhsSets l, Finset.mul_sum]
      _ = ∑ p ∈ validAtomPairs lhsSets, ∑ l : Fin L,
            α l * (pairBoolAbsDiff (fun x ↦ x l) p * pairBetweenAtomWeight h hw lhsSets p) :=
            Finset.sum_comm
      _ = ∑ p ∈ validAtomPairs lhsSets,
            pairWeightedHamming α p * pairBetweenAtomWeight h hw lhsSets p := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [← mul_assoc, ← Finset.sum_mul, pairWeightedHamming_eq_sum_absDiff]
  have hcut : ∀ r : Fin R, IsCutFor h (rhsSets r)
      (cutOfBoolFun h hw lhsSets (fun x ↦ f x r)) := by
    intro r
    refine cutOfBoolFun_isCutFor h hw lhsSets (fun x ↦ f x r) (rhsSets r) ?_ fun i ↦ ?_
    · have h0 := congrArg (fun b : Bitstring R ↦ b r) (hf_occ (Fin.last n))
      simpa using h0
    · have hi := congrArg (fun b : Bitstring R ↦ b r) (hf_occ i.castSucc)
      simpa using hi
  have hRHS_le : ∑ r : Fin R, β r * sVecOfWeight h w (rhsSets r) ≤
      ∑ p ∈ validAtomPairs lhsSets,
        pairWeightedHamming β (Sym2.map f p) * pairBetweenAtomWeight h hw lhsSets p := by
    calc ∑ r : Fin R, β r * sVecOfWeight h w (rhsSets r)
        ≤ ∑ r : Fin R, β r * cutWeight w (cutOfBoolFun h hw lhsSets (fun x ↦ f x r)) := by
            refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (hβ r)
            rw [sVecOfWeight_apply]
            exact minCutWeight_le h w (hcut r)
      _ = ∑ r : Fin R, ∑ p ∈ validAtomPairs lhsSets,
            β r * (pairBoolAbsDiff (fun x ↦ f x r) p * pairBetweenAtomWeight h hw lhsSets p) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [cutWeight_cutOfBoolFun_eq_sum_sym2 h hw lhsSets (fun x ↦ f x r), Finset.mul_sum]
      _ = ∑ p ∈ validAtomPairs lhsSets, ∑ r : Fin R,
            β r * (pairBoolAbsDiff (fun x ↦ f x r) p * pairBetweenAtomWeight h hw lhsSets p) :=
            Finset.sum_comm
      _ = ∑ p ∈ validAtomPairs lhsSets,
            pairWeightedHamming β (Sym2.map f p) * pairBetweenAtomWeight h hw lhsSets p := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [← mul_assoc, ← Finset.sum_mul, pairWeightedHamming_map_eq_sum_absDiff]
  refine hRHS_le.trans (le_of_le_of_eq (Finset.sum_le_sum fun p hp ↦ ?_) hLHS.symm)
  refine mul_le_mul_of_nonneg_right ?_ (pairBetweenAtomWeight_nonneg h hw lhsSets p)
  induction p using Sym2.ind with
  | _ x y =>
    rw [mk_mem_validAtomPairs] at hp
    simpa only [Sym2.map_mk, pairWeightedHamming_mk] using hf_contr x hp.1 y hp.2

/-! ### 6. Monogamy of Mutual Information (MMI) via Table 1 (`eq:mmi`, Table 1) -/

/-- Left-hand terminal subsets $(\{0,1\}, \{0,2\}, \{1,2\})$ for the 3-party MMI inequality. -/
def mmiLhs : Fin 3 → TermSet 3
  | 0 => ⟨{0, 1}, Finset.insert_nonempty _ _⟩
  | 1 => ⟨{0, 2}, Finset.insert_nonempty _ _⟩
  | 2 => ⟨{1, 2}, Finset.insert_nonempty _ _⟩

/-- Evaluation of `mmiLhs` at `0`. -/
@[simp] theorem mmiLhs_zero : mmiLhs 0 = ⟨{0, 1}, Finset.insert_nonempty _ _⟩ := by rfl

/-- Evaluation of `mmiLhs` at `1`. -/
@[simp] theorem mmiLhs_one : mmiLhs 1 = ⟨{0, 2}, Finset.insert_nonempty _ _⟩ := by rfl

/-- Evaluation of `mmiLhs` at `2`. -/
@[simp] theorem mmiLhs_two : mmiLhs 2 = ⟨{1, 2}, Finset.insert_nonempty _ _⟩ := by rfl

/-- Right-hand terminal subsets $(\{0\}, \{1\}, \{2\}, \{0,1,2\})$ for 3-party MMI. -/
def mmiRhs : Fin 4 → TermSet 3
  | 0 => ⟨{0}, Finset.singleton_nonempty _⟩
  | 1 => ⟨{1}, Finset.singleton_nonempty _⟩
  | 2 => ⟨{2}, Finset.singleton_nonempty _⟩
  | 3 => ⟨{0, 1, 2}, Finset.insert_nonempty _ _⟩

/-- Evaluation of `mmiRhs` at `0`. -/
@[simp] theorem mmiRhs_zero : mmiRhs 0 = ⟨{0}, Finset.singleton_nonempty _⟩ := by rfl

/-- Evaluation of `mmiRhs` at `1`. -/
@[simp] theorem mmiRhs_one : mmiRhs 1 = ⟨{1}, Finset.singleton_nonempty _⟩ := by rfl

/-- Evaluation of `mmiRhs` at `2`. -/
@[simp] theorem mmiRhs_two : mmiRhs 2 = ⟨{2}, Finset.singleton_nonempty _⟩ := by rfl

/-- Evaluation of `mmiRhs` at `3`. -/
@[simp] theorem mmiRhs_three : mmiRhs 3 = ⟨{0, 1, 2}, Finset.insert_nonempty _ _⟩ := by rfl

/-- Explicit Table 1 contraction map $f : Q_3 \to Q_4$ proving 3-party MMI. -/
def mmiContraction (x : Bitstring 3) : Bitstring 4 := fun r ↦
  match r with
  | 0 => x 0 && x 1 && !x 2
  | 1 => x 0 && !x 1 && x 2
  | 2 => !x 0 && x 1 && x 2
  | 3 => x 0 || x 1 || x 2

/-- Coordinate `0` of `mmiContraction`. -/
@[simp] theorem mmiContraction_zero (x : Bitstring 3) :
    mmiContraction x 0 = (x 0 && x 1 && !x 2) := by rfl

/-- Coordinate `1` of `mmiContraction`. -/
@[simp] theorem mmiContraction_one (x : Bitstring 3) :
    mmiContraction x 1 = (x 0 && !x 1 && x 2) := by rfl

/-- Coordinate `2` of `mmiContraction`. -/
@[simp] theorem mmiContraction_two (x : Bitstring 3) :
    mmiContraction x 2 = (!x 0 && x 1 && x 2) := by rfl

/-- Coordinate `3` of `mmiContraction`. -/
@[simp] theorem mmiContraction_three (x : Bitstring 3) :
    mmiContraction x 3 = (x 0 || x 1 || x 2) := by rfl

private lemma natHamming_mmiContraction_le (x y : Bitstring 3) :
    (∑ r : Fin 4, if mmiContraction x r ≠ mmiContraction y r then (1 : ℕ) else 0) ≤
      ∑ l : Fin 3, if x l ≠ y l then (1 : ℕ) else 0 := by
  revert x y
  decide

/-- `mmiContraction` is a $d_{\mathbf{1}}$-$d_{\mathbf{1}}$ contraction map on $Q_3$
(and hence on $A_3(\mathcal{I}_3)$). -/
theorem mmiContraction_isContraction :
    IsContractionMap (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ : Fin 4 ↦ (1 : ℝ))
      { x | IsValidAtomBitstring mmiLhs x } mmiContraction := by
  intro x _ y _
  have hnat : ((∑ r : Fin 4,
      if mmiContraction x r ≠ mmiContraction y r then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
      ((∑ l : Fin 3, if x l ≠ y l then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    exact_mod_cast natHamming_mmiContraction_le x y
  simpa [weightedHamming] using hnat

/-- `mmiContraction` maps the occurrence vectors of `mmiLhs` to those of `mmiRhs`. -/
theorem mmiContraction_occurVec (i : Fin 4) :
    mmiContraction (occurVec mmiLhs i) = occurVec mmiRhs i := by
  funext r
  revert i r
  decide

/-- **MMI validity for $H_3$ (`eq:mmi`)**: For every $S \in H_3$,
$S_{\{0\}} + S_{\{1\}} + S_{\{2\}} + S_{\{0,1,2\}} \le
S_{\{0,1\}} + S_{\{0,2\}} + S_{\{1,2\}}$. -/
theorem mmi_valid_three {S : SVec 3} (hS : S ∈ hecCone 3) :
    S ⟨{0}, Finset.singleton_nonempty _⟩ + S ⟨{1}, Finset.singleton_nonempty _⟩ +
        S ⟨{2}, Finset.singleton_nonempty _⟩ + S ⟨{0, 1, 2}, Finset.insert_nonempty _ _⟩ ≤
      S ⟨{0, 1}, Finset.insert_nonempty _ _⟩ + S ⟨{0, 2}, Finset.insert_nonempty _ _⟩ +
        S ⟨{1, 2}, Finset.insert_nonempty _ _⟩ := by
  have h := thm_contraction (fun _ ↦ zero_le_one)
    mmiContraction_isContraction mmiContraction_occurVec hS
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, one_mul, mmiRhs_zero, mmiRhs_one,
    mmiRhs_two, mmiRhs_three, mmiLhs_zero, mmiLhs_one, mmiLhs_two] at h
  linarith

end Papers.arxiv_2102_07535
