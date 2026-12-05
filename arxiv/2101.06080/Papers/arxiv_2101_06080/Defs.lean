module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Vershik, N. Tsilevich, "Ergodicity and
   totality of partitions associated with the RSK correspondence", arXiv:2101.06080,
   https://arxiv.org/abs/2101.06080. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.LatticeChain
public import PaperLib.RepresentationTheory.Crystal.Tableau
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Combinatorics.Young.RobinsonSchensted
public import TauCeti.Combinatorics.Young.StandardTableau.LatticeWord
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

/-!
# Core Definitions for RSK Youngization and Associated Partitions

Core definitions and foundational API for A. M. Vershik and N. V. Tsilevich,
*Ergodicity and totality of partitions associated with the RSK correspondence*
(`arXiv:2101.06080`).

## Main declarations

* `Papers.«arxiv-2101.06080».IsMonotoneProbVec`:
  Finite-alphabet probability vector `p : Fin k → ℝ` with `p 0 ≥ ⋯ ≥ p (k - 1) > 0` summing to `1`.
* `Papers.«arxiv-2101.06080».initSeg`, `Papers.«arxiv-2101.06080».wordTail`:
  Initial segment `[x]_n` and `(n + 1)`-tail `{x}_{n+1}` of an infinite word `x : ℕ → Fin k`.
* `Papers.«arxiv-2101.06080».rskP`, `Papers.«arxiv-2101.06080».rskQWord`,
  `Papers.«arxiv-2101.06080».rskShape`, `Papers.«arxiv-2101.06080».rskPTableau`,
  `Papers.«arxiv-2101.06080».rskQTableau`:
  RSK insertion tableau, recording lattice word, Young diagram shape, bounded semistandard Young
  tableau `P(w)`, and standard Young tableau `Q(w)` built on `TauCeti.robinsonSchensted`.
* `Papers.«arxiv-2101.06080».placticClass`, `Papers.«arxiv-2101.06080».coplacticClass`:
  Knuth (plactic) and dual Knuth (coplactic) equivalence classes on `Fin k`-words of length `n`.
* `Papers.«arxiv-2101.06080».youngization`:
  The youngization map `π : (ℕ → Fin k) → YoungDiagram.InfiniteYoungTableau` (`\label{hom}`).
* `Papers.«arxiv-2101.06080».bernoulliSingleMeasure`, `Papers.«arxiv-2101.06080».bernoulliMeasure`:
  Bernoulli product measure `m_p^∞` on `ℕ → Fin k` for a probability vector `p : Fin k → ℝ`.
* `Papers.«arxiv-2101.06080».tableauCylinder`, `Papers.«arxiv-2101.06080».IsCentralMeasure`,
  `Papers.«arxiv-2101.06080».IsThomaCentralMeasure`,
  `Papers.«arxiv-2101.06080».thomaCentralMeasure`:
  Cylinder sets and central (Thoma `(p, 0, 0)`) measures on `YoungDiagram.InfiniteYoungTableau`.
* `Papers.«arxiv-2101.06080».bernoulliCylRel`, `Papers.«arxiv-2101.06080».bernoulliTailRel`,
  `Papers.«arxiv-2101.06080».deFinettiRel`, `Papers.«arxiv-2101.06080».tableauCylRel`,
  `Papers.«arxiv-2101.06080».tableauTailRel`, `Papers.«arxiv-2101.06080».youngCylRel`,
  `Papers.«arxiv-2101.06080».youngTailRel`:
  Bernoulli, de Finetti, Young tableau, and pulled-back Young cylinder/tail partitions
  (`σ_n, τ_n, ζ_n, ξ_n, η_n, \bar{ξ}_n, \bar{η}_n`).
* `Papers.«arxiv-2101.06080».Refines`, `Papers.«arxiv-2101.06080».RefinesModZero`,
  `Papers.«arxiv-2101.06080».IsTotalPartitionSeq`, `Papers.«arxiv-2101.06080».IsErgodicFiltration`:
  Rohlin partition refinement order, totality of an increasing sequence of partitions, and
  ergodicity of a decreasing filtration of partitions.
* `Papers.«arxiv-2101.06080».rowCount`, `Papers.«arxiv-2101.06080».firstRowCount`:
  Multiplicity `m_n^{(r)}(ℓ, x)` of a letter `ℓ` in row `r` (and row `0`) of `P_n(x)`.

## Source correspondence

* Section 2 (`\label{hom}`): `initSeg`, `wordTail`, `rskShape`, `youngization`,
  `bernoulliMeasure`, `IsThomaCentralMeasure`, `thomaCentralMeasure`.
* Section 3 (Definition 2, lines 89–160): `bernoulliCylRel`, `bernoulliTailRel`,
  `deFinettiRel`, `tableauCylRel`, `tableauTailRel`, `youngCylRel`, `youngTailRel`,
  `placticClass`, `coplacticClass`, `RefinesModZero`, `IsTotalPartitionSeq`,
  `IsErgodicFiltration`.
* Section 4.2 (line 223): `firstRowCount`, `rowCount`.

## Formalization notes

None in the definitions themselves.
-/

public section

namespace Papers.arxiv_2101_06080

open MeasureTheory

/-! ### Standing probability-vector assumptions -/

/-- A valid finite-alphabet probability vector `p : Fin k → ℝ` with monotone non-increasing
strictly positive weights `p 0 ≥ p 1 ≥ ⋯ ≥ p (k - 1) > 0` summing to `1`. -/
structure IsMonotoneProbVec {k : ℕ} (p : Fin k → ℝ) : Prop where
  /-- Weights are non-increasing: `p_1 ≥ p_2 ≥ ⋯ ≥ p_k`. -/
  antitone : Antitone p
  /-- Every letter has strictly positive probability. -/
  pos : ∀ i, 0 < p i
  /-- Weights sum to `1`. -/
  sum_eq_one : ∑ i, p i = 1

lemma IsMonotoneProbVec.nonneg {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) (i : Fin k) :
    0 ≤ p i := (hp.pos i).le

lemma IsMonotoneProbVec.le_one {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) (i : Fin k) :
    p i ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.single_le_sum (fun j _ ↦ hp.nonneg j) (Finset.mem_univ i)

lemma IsMonotoneProbVec.lt_one_of_two_le {k : ℕ} (hk : 2 ≤ k) {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) (i : Fin k) : p i < 1 := by
  have hne : ∃ j : Fin k, j ≠ i := by
    by_cases h0 : (⟨0, by omega⟩ : Fin k) = i
    · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
      have hv := congrArg Fin.val (h.trans h0.symm)
      simp at hv
    · exact ⟨⟨0, by omega⟩, h0⟩
  rcases hne with ⟨j, hji⟩
  have hsum : p i + p j ≤ ∑ a, p a := by
    have hsub : ({i, j} : Finset (Fin k)) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ ↦ hp.nonneg a)
    rw [Finset.sum_pair hji.symm] at h1
    exact h1
  linarith [hp.pos j, hp.sum_eq_one]

lemma IsMonotoneProbVec.pos_k {k : ℕ} {p : Fin k → ℝ} (hp : IsMonotoneProbVec p) : 0 < k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  have h := hp.sum_eq_one
  simp at h

/-! ### Initial segments and tails of infinite words -/

/-- The initial segment `[x]_n = (x 0, ..., x (n - 1))` of length `n` of an infinite word `x`. -/
def initSeg {α : Type*} (x : ℕ → α) (n : ℕ) : List α :=
  List.ofFn fun i : Fin n ↦ x i

lemma initSeg_def {α : Type*} (x : ℕ → α) (n : ℕ) :
    initSeg x n = List.ofFn fun i : Fin n ↦ x i := by rfl

@[simp]
lemma initSeg_zero {α : Type*} (x : ℕ → α) : initSeg x 0 = [] := by rfl

@[simp]
lemma length_initSeg {α : Type*} (x : ℕ → α) (n : ℕ) : (initSeg x n).length = n := by
  simp [initSeg]

@[simp]
lemma getElem_initSeg {α : Type*} (x : ℕ → α) (n i : ℕ) (hi : i < (initSeg x n).length) :
    (initSeg x n)[i] = x i := by
  simp [initSeg]

@[simp]
lemma initSeg_succ {α : Type*} (x : ℕ → α) (n : ℕ) :
    initSeg x (n + 1) = initSeg x n ++ [x n] := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [getElem_initSeg, List.getElem_append, length_initSeg]
    split_ifs with hin
    · simp
    · have hi' : i < n + 1 := by simpa using hi
      have hEq : i = n := by omega
      subst hEq
      simp

lemma initSeg_eq_iff {α : Type*} {x y : ℕ → α} {n : ℕ} :
    initSeg x n = initSeg y n ↔ ∀ i < n, x i = y i := by
  constructor
  · intro h i hi
    have h1 := congrArg (fun l : List α ↦ l[i]?) h
    simp only [initSeg, List.getElem?_ofFn, hi, ↓reduceDIte] at h1
    exact Option.some.inj h1
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [getElem_initSeg]
    exact h i (by simpa using hi)

/-- The `(n + 1)`-tail `{x}_{n+1} = (x n, x (n + 1), ...)` of an infinite word `x`. -/
def wordTail {α : Type*} (x : ℕ → α) (n : ℕ) : ℕ → α :=
  fun i ↦ x (n + i)

lemma wordTail_def {α : Type*} (x : ℕ → α) (n : ℕ) :
    wordTail x n = fun i ↦ x (n + i) := by rfl

@[simp]
lemma wordTail_apply {α : Type*} (x : ℕ → α) (n i : ℕ) :
    wordTail x n i = x (n + i) := by rfl

@[simp]
lemma wordTail_zero {α : Type*} (x : ℕ → α) : wordTail x 0 = x := by
  ext i; simp

lemma wordTail_eq_iff {α : Type*} {x y : ℕ → α} {n : ℕ} :
    wordTail x n = wordTail y n ↔ ∀ i ≥ n, x i = y i := by
  constructor
  · intro h i hi
    have := congrFun h (i - n)
    simpa [wordTail, Nat.add_sub_cancel' hi] using this
  · intro h
    ext i
    exact h (n + i) (Nat.le_add_right n i)

/-! ### RSK tableaux, shapes, and plactic / coplactic classes -/

/-- The row-list representation of the RSK insertion tableau `P(w)` for a finite word `w`. -/
def rskP {α : Type*} [LinearOrder α] (w : List α) : List (List α) :=
  (TauCeti.robinsonSchensted w).1

lemma rskP_def {α : Type*} [LinearOrder α] (w : List α) :
    rskP w = (TauCeti.robinsonSchensted w).1 := by rfl

/-- The lattice-word representation of the RSK recording tableau `Q(w)` for a finite word `w`. -/
def rskQWord {α : Type*} [LinearOrder α] (w : List α) : List ℕ :=
  (TauCeti.robinsonSchensted w).2

lemma rskQWord_def {α : Type*} [LinearOrder α] (w : List α) :
    rskQWord w = (TauCeti.robinsonSchensted w).2 := by rfl

@[simp]
lemma rskP_nil {α : Type*} [LinearOrder α] : rskP ([] : List α) = [] := by
  simp [rskP, TauCeti.robinsonSchensted_nil]

@[simp]
lemma rskQWord_nil {α : Type*} [LinearOrder α] : rskQWord ([] : List α) = [] := by
  simp [rskQWord, TauCeti.robinsonSchensted_nil]

@[simp]
lemma rskP_append_singleton {α : Type*} [LinearOrder α] (w : List α) (a : α) :
    rskP (w ++ [a]) = TauCeti.rowInsert a (rskP w) := by
  simp [rskP, TauCeti.robinsonSchensted_append_singleton]

@[simp]
lemma rskQWord_append_singleton {α : Type*} [LinearOrder α] (w : List α) (a : α) :
    rskQWord (w ++ [a]) = rskQWord w ++ [TauCeti.rowInsertIndex a (rskP w)] := by
  simp [rskP, rskQWord, TauCeti.robinsonSchensted_append_singleton]

lemma isTableauRows_rskP {α : Type*} [LinearOrder α] (w : List α) : (rskP w).IsTableauRows :=
  TauCeti.isTableauRows_robinsonSchensted_fst w

lemma isLatticeWord_rskQWord {α : Type*} [LinearOrder α] (w : List α) :
    (rskQWord w).IsLatticeWord :=
  TauCeti.isLatticeWord_robinsonSchensted_snd w

@[simp]
lemma length_rskQWord {α : Type*} [LinearOrder α] (w : List α) :
    (rskQWord w).length = w.length :=
  TauCeti.length_robinsonSchensted_snd w

lemma flatten_rskP_perm {α : Type*} [LinearOrder α] (w : List α) :
    (rskP w).flatten.Perm w :=
  TauCeti.flatten_robinsonSchensted_fst_perm w

lemma length_getD_rskP {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    ((rskP w).getD i []).length = (rskQWord w).count i :=
  TauCeti.length_getD_robinsonSchensted_fst w i

private lemma nil_notMem_of_isTableauRows {α : Type*} [Preorder α] {rows : List (List α)}
    (h : rows.IsTableauRows) : [] ∉ rows := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    rw [List.isTableauRows_cons] at h
    simp [h.1.symm, ih h.2.2.2]

/-- The Young diagram shape `sh(w)` of the RSK tableaux `(P(w), Q(w))`. -/
def rskShape {α : Type*} [LinearOrder α] (w : List α) : YoungDiagram :=
  YoungDiagram.ofRowLens ((rskP w).map List.length) (isTableauRows_rskP w).sortedGE_map_length

lemma rskShape_def {α : Type*} [LinearOrder α] (w : List α) :
    rskShape w = YoungDiagram.ofRowLens ((rskP w).map List.length)
      (isTableauRows_rskP w).sortedGE_map_length := by rfl

lemma rowLen_rskShape {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    (rskShape w).rowLen i = ((rskP w).getD i []).length := by
  rw [rskShape_def]
  by_cases hi : i < (rskP w).length
  · have hmem : ∀ j, (i, j) ∈ YoungDiagram.ofRowLens ((rskP w).map List.length)
        (isTableauRows_rskP w).sortedGE_map_length ↔ j < ((rskP w)[i]'hi).length := by
      intro j
      simp [YoungDiagram.mem_ofRowLens, hi]
    apply le_antisymm
    · by_contra hlt
      push Not at hlt
      have hmem1 : (i, ((rskP w).getD i []).length) ∈
          YoungDiagram.ofRowLens ((rskP w).map List.length)
            (isTableauRows_rskP w).sortedGE_map_length :=
        YoungDiagram.mem_iff_lt_rowLen.mpr hlt
      rw [hmem, List.getD_eq_getElem _ _ hi] at hmem1
      exact lt_irrefl _ hmem1
    · rw [List.getD_eq_getElem _ _ hi]
      by_cases h0 : ((rskP w)[i]'hi).length = 0
      · omega
      · have hlt : ((rskP w)[i]'hi).length - 1 < ((rskP w)[i]'hi).length := by omega
        have hmem1 := (hmem _).mpr hlt
        have hrow := YoungDiagram.mem_iff_lt_rowLen.mp hmem1
        omega
  · have hge : (rskP w).length ≤ i := not_lt.mp hi
    rw [List.getD_eq_default _ _ hge]
    simp only [List.length_nil]
    by_contra hne
    have hpos : 0 < (YoungDiagram.ofRowLens ((rskP w).map List.length)
        (isTableauRows_rskP w).sortedGE_map_length).rowLen i := Nat.pos_of_ne_zero hne
    have hmem1 := YoungDiagram.mem_iff_lt_rowLen.mpr hpos
    rw [YoungDiagram.mem_ofRowLens] at hmem1
    rcases hmem1 with ⟨hlt, _⟩
    simp at hlt
    omega

lemma rowLen_rskShape_eq_count {α : Type*} [LinearOrder α] (w : List α) (i : ℕ) :
    (rskShape w).rowLen i = (rskQWord w).count i := by
  rw [rowLen_rskShape, length_getD_rskP]

lemma rowLens_rskShape {α : Type*} [LinearOrder α] (w : List α) :
    (rskShape w).rowLens = (rskP w).map List.length := by
  rw [rskShape_def]
  apply YoungDiagram.rowLens_ofRowLens_eq_self
  intro x hx
  rcases List.mem_map.mp hx with ⟨row, hrow, rfl⟩
  exact List.length_pos_iff.mpr fun hnil ↦ nil_notMem_of_isTableauRows (isTableauRows_rskP w)
    (hnil ▸ hrow)

@[simp]
lemma rskShape_nil {α : Type*} [LinearOrder α] : rskShape ([] : List α) = ⊥ := by
  ext ⟨i, j⟩
  change (i, j) ∈ rskShape ([] : List α) ↔ (i, j) ∈ (⊥ : YoungDiagram)
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_rskShape]
  simp

lemma rskShape_le_append_singleton {α : Type*} [LinearOrder α] (w : List α) (a : α) :
    rskShape w ≤ rskShape (w ++ [a]) := by
  intro ⟨i, j⟩ h
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_rskShape] at h ⊢
  rw [rskP_append_singleton, TauCeti.length_getD_rowInsert]
  omega

lemma card_rskShape {α : Type*} [LinearOrder α] (w : List α) : (rskShape w).card = w.length := by
  rw [← YoungDiagram.sum_rowLens_eq_card, rowLens_rskShape, ← List.length_flatten]
  exact (flatten_rskP_perm w).length_eq

lemma rskShape_append_singleton_card {α : Type*} [LinearOrder α] (w : List α) (a : α) :
    (rskShape (w ++ [a])).card = (rskShape w).card + 1 := by
  simp [card_rskShape]

lemma colLen_zero_rskShape_le {k : ℕ} (w : List (Fin k)) : (rskShape w).colLen 0 ≤ k := by
  by_contra hlt
  push Not at hlt
  have hmem : (k, 0) ∈ rskShape w := YoungDiagram.mem_iff_lt_colLen.mpr hlt
  have hlen : 0 < ((rskP w).getD k []).length := by
    rwa [← rowLen_rskShape, ← YoungDiagram.mem_iff_lt_rowLen]
  have hrow_ge : ∀ r (hr : r < (rskP w).length), ∀ c ∈ (rskP w)[r]'hr, r ≤ c.val := by
    intro r
    induction r with
    | zero => intro _ c _; exact Nat.zero_le _
    | succ r ih =>
      intro hr c hc
      have hr' : r < (rskP w).length := Nat.lt_of_succ_lt hr
      have habove := (isTableauRows_rskP w).isRowAbove_getD r
      rw [List.getD_eq_getElem _ _ hr', List.getD_eq_getElem _ _ hr] at habove
      rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
      have hj' : j < ((rskP w)[r]'hr').length := lt_of_lt_of_le hj habove.1
      have hlt_entry : ((rskP w)[r]'hr')[j] < ((rskP w)[r + 1]'hr)[j] := habove.2 j hj' hj
      have hge := ih hr' ((rskP w)[r]'hr')[j] (List.getElem_mem hj')
      have hval : ((rskP w)[r]'hr')[j].val < ((rskP w)[r + 1]'hr)[j].val := hlt_entry
      omega
  have hk_lt : k < (rskP w).length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (not_lt.mp hge)] at hlen
    simp at hlen
  have h0_lt : 0 < ((rskP w)[k]'hk_lt).length := by
    rw [List.getD_eq_getElem _ _ hk_lt] at hlen
    exact hlen
  have hget : ((rskP w)[k]'hk_lt)[0]'h0_lt ∈ (rskP w)[k]'hk_lt := List.getElem_mem h0_lt
  have hge := hrow_ge k hk_lt _ hget
  exact absurd hge (not_le_of_gt (((rskP w)[k]'hk_lt)[0]'h0_lt).isLt)

/-- The canonical bounded semistandard Young tableau `P(w) : TauCeti.BoundedSSYT k (rskShape w)`. -/
def rskPTableau {k : ℕ} (w : List (Fin k)) : TauCeti.BoundedSSYT k (rskShape w) :=
  TauCeti.BoundedSSYT.ofRows (isTableauRows_rskP w) (rowLens_rskShape w).symm

lemma toRows_rskPTableau {k : ℕ} (w : List (Fin k)) :
    TauCeti.BoundedSSYT.toRows (rskPTableau w) = rskP w :=
  TauCeti.BoundedSSYT.toRows_ofRows (isTableauRows_rskP w) (rowLens_rskShape w).symm

/-- The canonical standard Young tableau `Q(w) : TauCeti.StandardYoungTableau (rskShape w)`. -/
noncomputable def rskQTableau {α : Type*} [LinearOrder α] (w : List α) :
    TauCeti.StandardYoungTableau (rskShape w) :=
  (TauCeti.StandardYoungTableau.latticeWordEquiv (rskShape w)).symm
    ⟨rskQWord w, isLatticeWord_rskQWord w, fun i ↦ (rowLen_rskShape_eq_count w i).symm⟩

lemma rowWord_rskQTableau {α : Type*} [LinearOrder α] (w : List α) :
    (rskQTableau w).rowWord = rskQWord w :=
  TauCeti.StandardYoungTableau.rowWord_latticeWordEquiv_symm _

/-- The Knuth (plactic) equivalence class `P_t` of words of length `n` with `P(w) = t`. -/
def placticClass {k : ℕ} (t : List (List (Fin k))) (n : ℕ) : Set (List (Fin k)) :=
  {w | w.length = n ∧ rskP w = t}

lemma mem_placticClass_iff {k : ℕ} {t : List (List (Fin k))} {n : ℕ} {w : List (Fin k)} :
    w ∈ placticClass t n ↔ w.length = n ∧ rskP w = t := by rfl

/-- The dual Knuth (coplactic) equivalence class `C_t` of words of length `n` with `Q(w) = t`
(encoded by the lattice word `t.rowWord`). -/
def coplacticClass {k : ℕ} {μ : YoungDiagram} (t : TauCeti.StandardYoungTableau μ) (n : ℕ) :
    Set (List (Fin k)) :=
  {w | w.length = n ∧ rskQWord w = t.rowWord}

lemma mem_coplacticClass_iff {k : ℕ} {μ : YoungDiagram} {t : TauCeti.StandardYoungTableau μ}
    {n : ℕ} {w : List (Fin k)} :
    w ∈ coplacticClass t n ↔ w.length = n ∧ rskQWord w = t.rowWord := by rfl

/-! ### Youngization map and measurable structure on infinite Young tableaux -/

/-- The youngization map `π : (ℕ → α) → YoungDiagram.InfiniteYoungTableau` sending an infinite
word `x` to the infinite path `n ↦ sh([x]_n)` in the Young graph (`\label{hom}`). -/
def youngization {α : Type*} [LinearOrder α] (x : ℕ → α) : YoungDiagram.InfiniteYoungTableau where
  toFun n := rskShape (initSeg x n)
  apply_zero' := by simp
  step_le' n := by
    rw [initSeg_succ]
    exact rskShape_le_append_singleton (initSeg x n) (x n)
  step_card' n := by
    rw [initSeg_succ]
    exact rskShape_append_singleton_card (initSeg x n) (x n)

@[simp]
lemma youngization_apply {α : Type*} [LinearOrder α] (x : ℕ → α) (n : ℕ) :
    youngization x n = rskShape (initSeg x n) := by rfl

lemma youngization_prefixChain_eq_iff {α : Type*} [LinearOrder α] {x y : ℕ → α} {n : ℕ} :
    (∀ m ≤ n, youngization x m = youngization y m) ↔
      rskQWord (initSeg x n) = rskQWord (initSeg y n) := by
  constructor
  · intro h
    induction n with
    | zero => simp
    | succ n ih =>
      have hprev := ih (fun m hm ↦ h m (Nat.le_succ_of_le hm))
      rw [initSeg_succ, initSeg_succ, rskQWord_append_singleton, rskQWord_append_singleton, hprev]
      congr 1
      have hsh_n : rskShape (initSeg x n) = rskShape (initSeg y n) := h n (Nat.le_succ n)
      have hsh_s : rskShape (initSeg x n ++ [x n]) = rskShape (initSeg y n ++ [y n]) := by
        simpa [initSeg_succ] using h (n + 1) le_rfl
      have hdiff : ∀ i, (if i = TauCeti.rowInsertIndex (x n) (rskP (initSeg x n)) then 1 else 0) =
          (if i = TauCeti.rowInsertIndex (y n) (rskP (initSeg y n)) then 1 else 0) := by
        intro i
        have hx := rowLen_rskShape (initSeg x n ++ [x n]) i
        have hy := rowLen_rskShape (initSeg y n ++ [y n]) i
        rw [rskP_append_singleton, TauCeti.length_getD_rowInsert] at hx hy
        have hxn := rowLen_rskShape (initSeg x n) i
        have hyn := rowLen_rskShape (initSeg y n) i
        rw [hsh_n] at hxn
        rw [hsh_s] at hx
        omega
      have h1 := hdiff (TauCeti.rowInsertIndex (x n) (rskP (initSeg x n)))
      simp only [↓reduceIte] at h1
      have hEq : TauCeti.rowInsertIndex (x n) (rskP (initSeg x n)) =
          TauCeti.rowInsertIndex (y n) (rskP (initSeg y n)) := by
        by_contra hne
        simp [hne] at h1
      exact congrArg (fun r ↦ [r]) hEq
  · intro h m hm
    have htake : ∀ z : ℕ → α, (rskQWord (initSeg z n)).take m = rskQWord (initSeg z m) := by
      intro z
      have hpref : rskQWord (initSeg z m) <+: rskQWord (initSeg z n) := by
        have hseg : initSeg z n = initSeg z m ++ List.ofFn (fun i : Fin (n - m) ↦ z (m + i)) := by
          apply List.ext_getElem
          · simp; omega
          · intro i hi _
            simp only [getElem_initSeg, List.getElem_append, length_initSeg]
            split_ifs with him
            · simp
            · simp only [List.getElem_ofFn]; congr 1; omega
        rw [hseg]
        exact TauCeti.robinsonSchensted_snd_prefix_append _ _
      rcases hpref with ⟨t, ht⟩
      rw [← ht, List.take_left' (by simp)]
    have hq : rskQWord (initSeg x m) = rskQWord (initSeg y m) := by
      rw [← htake x, ← htake y, h]
    ext ⟨i, j⟩
    change (i, j) ∈ rskShape (initSeg x m) ↔ (i, j) ∈ rskShape (initSeg y m)
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen,
      rowLen_rskShape_eq_count, rowLen_rskShape_eq_count, hq]

/-- `YoungDiagram` is countable via its injective `cells : YoungDiagram → Finset (ℕ × ℕ)` map. -/
scoped instance instCountableYoungDiagram : Countable YoungDiagram :=
  Function.Injective.countable (f := YoungDiagram.cells) fun μ ν h ↦ by
    ext c
    exact iff_of_eq (congrArg (c ∈ ·) h)

/-- Discrete measurable space on `YoungDiagram`. -/
scoped instance instMeasurableSpaceYoungDiagram : MeasurableSpace YoungDiagram := ⊤

/-- `YoungDiagram` carries the discrete measurable space. -/
scoped instance instDiscreteMeasurableSpaceYoungDiagram :
    DiscreteMeasurableSpace YoungDiagram := ⟨fun _ ↦ trivial⟩

/-- Cylinder (product-induced) measurable space on `YoungDiagram.InfiniteYoungTableau`. -/
scoped instance instMeasurableSpaceInfiniteYoungTableau :
    MeasurableSpace YoungDiagram.InfiniteYoungTableau :=
  MeasurableSpace.comap (fun T n ↦ T n) inferInstance

/-- The cylinder set in `YoungDiagram.InfiniteYoungTableau` of all infinite tableaux whose
initial prefix of length `μ.card` equals the finite lattice chain `γ : LatticeChain μ`. -/
def tableauCylinder {μ : YoungDiagram} (γ : YoungDiagram.LatticeChain μ) :
    Set YoungDiagram.InfiniteYoungTableau :=
  {T | ∀ i : Fin (μ.card + 1), T i.val = γ i}

lemma mem_tableauCylinder_iff {μ : YoungDiagram} {γ : YoungDiagram.LatticeChain μ}
    {T : YoungDiagram.InfiniteYoungTableau} :
    T ∈ tableauCylinder γ ↔ ∀ i : Fin (μ.card + 1), T i.val = γ i := by rfl

/-! ### Bernoulli product measure and Thoma central measure -/

/-- Single-letter probability measure on `Fin k` associated with a vector `p : Fin k → ℝ`. -/
noncomputable def bernoulliSingleMeasure {k : ℕ} (p : Fin k → ℝ) : Measure (Fin k) :=
  Measure.sum fun i : Fin k ↦ ENNReal.ofReal (p i) • Measure.dirac i

lemma bernoulliSingleMeasure_def {k : ℕ} (p : Fin k → ℝ) :
    bernoulliSingleMeasure p =
      Measure.sum fun i : Fin k ↦ ENNReal.ofReal (p i) • Measure.dirac i := by rfl

@[simp]
lemma bernoulliSingleMeasure_singleton {k : ℕ} (p : Fin k → ℝ) (a : Fin k) :
    bernoulliSingleMeasure p {a} = ENNReal.ofReal (p a) := by
  rw [bernoulliSingleMeasure_def, Measure.sum_apply _ (measurableSet_singleton a), tsum_fintype]
  simp [Measure.dirac_apply' _ (measurableSet_singleton a), Pi.single_apply]

lemma isProbabilityMeasure_bernoulliSingleMeasure {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) : IsProbabilityMeasure (bernoulliSingleMeasure p) := by
  constructor
  rw [bernoulliSingleMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hp.nonneg i), hp.sum_eq_one, ENNReal.ofReal_one]

/-- The infinite Bernoulli product measure `m_p^∞` on `ℕ → Fin k`. -/
noncomputable def bernoulliMeasure {k : ℕ} (p : Fin k → ℝ) : Measure (ℕ → Fin k) :=
  Measure.infinitePi fun _ : ℕ ↦ bernoulliSingleMeasure p

lemma bernoulliMeasure_def {k : ℕ} (p : Fin k → ℝ) :
    bernoulliMeasure p = Measure.infinitePi fun _ : ℕ ↦ bernoulliSingleMeasure p := by rfl

lemma isProbabilityMeasure_bernoulliMeasure {k : ℕ} {p : Fin k → ℝ}
    (hp : IsMonotoneProbVec p) : IsProbabilityMeasure (bernoulliMeasure p) := by
  have := isProbabilityMeasure_bernoulliSingleMeasure hp
  rw [bernoulliMeasure_def]
  infer_instance

/-- A probability measure `μ` on infinite Young tableaux is *central* if the measure of a finite
path cylinder `tableauCylinder γ` depends only on the endpoint diagram `λ` of `γ`. -/
def IsCentralMeasure (μ : Measure YoungDiagram.InfiniteYoungTableau) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (lam : YoungDiagram) (γ₁ γ₂ : YoungDiagram.LatticeChain lam),
      μ (tableauCylinder γ₁) = μ (tableauCylinder γ₂)

lemma isCentralMeasure_iff (μ : Measure YoungDiagram.InfiniteYoungTableau) :
    IsCentralMeasure μ ↔ IsProbabilityMeasure μ ∧
      ∀ (lam : YoungDiagram) (γ₁ γ₂ : YoungDiagram.LatticeChain lam),
        μ (tableauCylinder γ₁) = μ (tableauCylinder γ₂) := by rfl

/-- A probability measure `μ` on infinite Young tableaux is the *central measure with Thoma
parameters `(p, 0, 0)`* if for every Young diagram `λ` and every path `γ : LatticeChain λ`, the
cylinder measure equals the Schur polynomial evaluation `s_λ(p_1, ..., p_k)`. -/
def IsThomaCentralMeasure {k : ℕ} (p : Fin k → ℝ)
    (μ : Measure YoungDiagram.InfiniteYoungTableau) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ (lam : YoungDiagram) (γ : YoungDiagram.LatticeChain lam),
      μ (tableauCylinder γ) =
        ENNReal.ofReal (MvPolynomial.eval p (TauCeti.diagramSchurPoly k ℝ lam))

lemma isThomaCentralMeasure_iff {k : ℕ} (p : Fin k → ℝ)
    (μ : Measure YoungDiagram.InfiniteYoungTableau) :
    IsThomaCentralMeasure p μ ↔ IsProbabilityMeasure μ ∧
      ∀ (lam : YoungDiagram) (γ : YoungDiagram.LatticeChain lam),
        μ (tableauCylinder γ) =
          ENNReal.ofReal (MvPolynomial.eval p (TauCeti.diagramSchurPoly k ℝ lam)) := by rfl

lemma IsThomaCentralMeasure.isCentralMeasure {k : ℕ} {p : Fin k → ℝ}
    {μ : Measure YoungDiagram.InfiniteYoungTableau} (h : IsThomaCentralMeasure p μ) :
    IsCentralMeasure μ :=
  ⟨h.1, fun lam γ₁ γ₂ ↦ by rw [h.2 lam γ₁, h.2 lam γ₂]⟩

/-- The central measure `μ_p` on `YoungDiagram.InfiniteYoungTableau` with Thoma parameters
`(p, 0, 0)`, realized as the pushforward of `bernoulliMeasure p` under `youngization` and proved
in `Youngization.lean` to be the unique measure satisfying `IsThomaCentralMeasure p`. -/
noncomputable def thomaCentralMeasure {k : ℕ} (p : Fin k → ℝ) :
    Measure YoungDiagram.InfiniteYoungTableau :=
  Measure.map youngization (bernoulliMeasure p)

lemma thomaCentralMeasure_def {k : ℕ} (p : Fin k → ℝ) :
    thomaCentralMeasure p = Measure.map youngization (bernoulliMeasure p) := by rfl

/-! ### Partitions on Bernoulli space and Young tableau space -/

/-- Bernoulli cylinder partition `σ_n`: sequences sharing the same initial segment of length `n`. -/
def bernoulliCylRel {α : Type*} (n : ℕ) (x y : ℕ → α) : Prop :=
  initSeg x n = initSeg y n

@[simp]
lemma bernoulliCylRel_iff {α : Type*} (n : ℕ) (x y : ℕ → α) :
    bernoulliCylRel n x y ↔ initSeg x n = initSeg y n := by rfl

/-- Bernoulli tail partition `τ_n`: sequences sharing the same `(n + 1)`-tail. -/
def bernoulliTailRel {α : Type*} (n : ℕ) (x y : ℕ → α) : Prop :=
  wordTail x n = wordTail y n

@[simp]
lemma bernoulliTailRel_iff {α : Type*} (n : ℕ) (x y : ℕ → α) :
    bernoulliTailRel n x y ↔ wordTail x n = wordTail y n := by rfl

/-- de Finetti partition `ζ_n`: orbit equivalence of `S_n` acting on the first `n` coordinates
(equivalently, same `(n + 1)`-tail and same letter multiplicities in the initial segment of
length `n`). -/
def deFinettiRel {α : Type*} (n : ℕ) (x y : ℕ → α) : Prop :=
  wordTail x n = wordTail y n ∧ (initSeg x n).Perm (initSeg y n)

@[simp]
lemma deFinettiRel_iff {α : Type*} (n : ℕ) (x y : ℕ → α) :
    deFinettiRel n x y ↔ wordTail x n = wordTail y n ∧ (initSeg x n).Perm (initSeg y n) := by
  rfl

/-- Cylinder partition `ξ_n` on infinite Young tableaux: agreement up to level `n`. -/
def tableauCylRel (n : ℕ) (T₁ T₂ : YoungDiagram.InfiniteYoungTableau) : Prop :=
  ∀ m ≤ n, T₁ m = T₂ m

@[simp]
lemma tableauCylRel_iff (n : ℕ) (T₁ T₂ : YoungDiagram.InfiniteYoungTableau) :
    tableauCylRel n T₁ T₂ ↔ ∀ m ≤ n, T₁ m = T₂ m := by rfl

/-- Tail partition `η_n` on infinite Young tableaux: agreement from level `n` onwards. -/
def tableauTailRel (n : ℕ) (T₁ T₂ : YoungDiagram.InfiniteYoungTableau) : Prop :=
  ∀ N ≥ n, T₁ N = T₂ N

@[simp]
lemma tableauTailRel_iff (n : ℕ) (T₁ T₂ : YoungDiagram.InfiniteYoungTableau) :
    tableauTailRel n T₁ T₂ ↔ ∀ N ≥ n, T₁ N = T₂ N := by rfl

/-- Young cylinder partition `\bar{ξ}_n := π⁻¹ ξ_n` on infinite words. -/
def youngCylRel {α : Type*} [LinearOrder α] (n : ℕ) (x y : ℕ → α) : Prop :=
  tableauCylRel n (youngization x) (youngization y)

@[simp]
lemma youngCylRel_iff {α : Type*} [LinearOrder α] (n : ℕ) (x y : ℕ → α) :
    youngCylRel n x y ↔ ∀ m ≤ n, rskShape (initSeg x m) = rskShape (initSeg y m) := by rfl

lemma youngCylRel_iff_rskQWord {α : Type*} [LinearOrder α] (n : ℕ) (x y : ℕ → α) :
    youngCylRel n x y ↔ rskQWord (initSeg x n) = rskQWord (initSeg y n) :=
  youngization_prefixChain_eq_iff

/-- Young tail partition `\bar{η}_n := π⁻¹ η_n` on infinite words. -/
def youngTailRel {α : Type*} [LinearOrder α] (n : ℕ) (x y : ℕ → α) : Prop :=
  tableauTailRel n (youngization x) (youngization y)

@[simp]
lemma youngTailRel_iff {α : Type*} [LinearOrder α] (n : ℕ) (x y : ℕ → α) :
    youngTailRel n x y ↔ ∀ N ≥ n, rskShape (initSeg x N) = rskShape (initSeg y N) := by rfl

lemma youngTailRel_mono {α : Type*} [LinearOrder α] {n m : ℕ} (hnm : n ≤ m) {x y : ℕ → α}
    (h : youngTailRel n x y) : youngTailRel m x y :=
  fun N hN ↦ h N (le_trans hnm hN)

lemma youngCylRel_anti {α : Type*} [LinearOrder α] {n m : ℕ} (hnm : n ≤ m) {x y : ℕ → α}
    (h : youngCylRel m x y) : youngCylRel n x y :=
  fun j hj ↦ h j (le_trans hj hnm)

/-! ### Partition refinement order, totality, and ergodicity -/

/-- Pointwise Rohlin refinement order `R₁ ≺ R₂` (`R₂` is finer than `R₁`). -/
def Refines {Ω : Type*} (R₁ R₂ : Ω → Ω → Prop) : Prop :=
  ∀ x y, R₂ x y → R₁ x y

lemma refines_iff {Ω : Type*} (R₁ R₂ : Ω → Ω → Prop) :
    Refines R₁ R₂ ↔ ∀ x y, R₂ x y → R₁ x y := by rfl

/-- Mod-0 Rohlin refinement order `R₁ ≺ R₂` on a measure space `(Ω, μ)`: there exists a conull
measurable set `Ω₀` on which `R₂` implies `R₁`. -/
def RefinesModZero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R₁ R₂ : Ω → Ω → Prop) : Prop :=
  ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ μ Ω₀ᶜ = 0 ∧ ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, R₂ x y → R₁ x y

lemma refinesModZero_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R₁ R₂ : Ω → Ω → Prop) :
    RefinesModZero μ R₁ R₂ ↔
      ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ μ Ω₀ᶜ = 0 ∧ ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, R₂ x y → R₁ x y := by
  rfl

lemma Refines.refinesModZero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R₁ R₂ : Ω → Ω → Prop} (h : Refines R₁ R₂) : RefinesModZero μ R₁ R₂ :=
  ⟨Set.univ, MeasurableSet.univ, by simp, fun x _ y _ hxy ↦ h x y hxy⟩

lemma RefinesModZero.trans {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {R₁ R₂ R₃ : Ω → Ω → Prop} (h₁₂ : RefinesModZero μ R₁ R₂) (h₂₃ : RefinesModZero μ R₂ R₃) :
    RefinesModZero μ R₁ R₃ := by
  rcases h₁₂ with ⟨A, hA_m, hA_0, hA⟩
  rcases h₂₃ with ⟨B, hB_m, hB_0, hB⟩
  refine ⟨A ∩ B, hA_m.inter hB_m, ?_, fun x hx y hy hxy ↦ hA x hx.1 y hy.1 (hB x hx.2 y hy.2 hxy)⟩
  rw [Set.compl_inter]
  exact measure_union_null hA_0 hB_0

/-- Totality of an increasing sequence of partitions `{R_n}` on `(Ω, μ)`: there exists a conull
measurable set `Ω₀` on which the limiting intersection relation separates all distinct points
(hence for `(μ ⊗ μ)`-almost every pair of distinct points, they eventually fall into different
elements of `R_n`). -/
def IsTotalPartitionSeq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : ℕ → Ω → Ω → Prop) : Prop :=
  ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ μ Ω₀ᶜ = 0 ∧
    ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, (∀ n, R n x y) → x = y

lemma isTotalPartitionSeq_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : ℕ → Ω → Ω → Prop) :
    IsTotalPartitionSeq μ R ↔
      ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ μ Ω₀ᶜ = 0 ∧
        ∀ x ∈ Ω₀, ∀ y ∈ Ω₀, (∀ n, R n x y) → x = y := by rfl

/-- Ergodicity of a decreasing filtration of partitions `{R_n}` on `(Ω, μ)`: every measurable
set invariant under all `R_n` has measure `0` or full measure `μ Set.univ` (equivalently, every
measurable real-valued function constant on all `R_n`-classes is almost everywhere constant). -/
def IsErgodicFiltration {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : ℕ → Ω → Ω → Prop) : Prop :=
  ∀ A : Set Ω, MeasurableSet A →
    (∀ n x y, R n x y → (x ∈ A ↔ y ∈ A)) → μ A = 0 ∨ μ Aᶜ = 0

lemma isErgodicFiltration_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : ℕ → Ω → Ω → Prop) :
    IsErgodicFiltration μ R ↔
      ∀ A : Set Ω, MeasurableSet A →
        (∀ n x y, R n x y → (x ∈ A ↔ y ∈ A)) → μ A = 0 ∨ μ Aᶜ = 0 := by rfl

/-! ### Row letter multiplicities -/

/-- Number of occurrences of letter `ℓ` in row `r` (0-indexed) of `P(w)`. -/
def rowCount {α : Type*} [LinearOrder α] (r : ℕ) (ℓ : α) (w : List α) : ℕ :=
  ((rskP w).getD r []).count ℓ

lemma rowCount_def {α : Type*} [LinearOrder α] (r : ℕ) (ℓ : α) (w : List α) :
    rowCount r ℓ w = ((rskP w).getD r []).count ℓ := by rfl

/-- Number `m_n(ℓ, x)` of occurrences of letter `ℓ` in the first row (row `0`) of `P(w)`. -/
def firstRowCount {α : Type*} [LinearOrder α] (ℓ : α) (w : List α) : ℕ :=
  rowCount 0 ℓ w

lemma firstRowCount_def {α : Type*} [LinearOrder α] (ℓ : α) (w : List α) :
    firstRowCount ℓ w = ((rskP w).getD 0 []).count ℓ := by rfl

@[simp]
lemma rowCount_nil {α : Type*} [LinearOrder α] (r : ℕ) (ℓ : α) :
    rowCount r ℓ ([] : List α) = 0 := by
  simp [rowCount]

@[simp]
lemma firstRowCount_nil {α : Type*} [LinearOrder α] (ℓ : α) :
    firstRowCount ℓ ([] : List α) = 0 := by
  simp [firstRowCount]

lemma rowCount_le_length {α : Type*} [LinearOrder α] (r : ℕ) (ℓ : α) (w : List α) :
    rowCount r ℓ w ≤ w.length := by
  calc
    rowCount r ℓ w ≤ ((rskP w).getD r []).length := List.count_le_length
    _ = (rskShape w).rowLen r := (rowLen_rskShape w r).symm
    _ ≤ (rskShape w).card := by
      have hsub : (Finset.range ((rskShape w).rowLen r)).image (fun j ↦ (r, j)) ⊆
          (rskShape w).cells := by
        intro c hc
        rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hj)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ by simpa using hab),
        Finset.card_range] at hcard
      exact hcard
    _ = w.length := card_rskShape w

end Papers.arxiv_2101_06080
