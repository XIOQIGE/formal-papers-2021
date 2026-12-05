module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale
public import Papers.arxiv_2112_14416.Defs
public import Papers.arxiv_2112_14416.MeasureVariance

/-!
# Sequential Tuple Game Engine, Approximation Classes, and Basic Game Closures

Core finite sequential game engine between Alice (enumerating finite binary words of fixed length)
and Baby (presenting nondecreasing approximation sequences of supermartingale vectors), together
with approximation-class closure predicates, horizon truncation, and elementary game closures:

1. **Approximation-class predicates and `truncTree`**: `IsNondecreasingList`,
   `IsSupermartingaleClass`, `IsNondecreasingClass`, `IsHomogeneousClass`, `IsScaleClosedClass`,
   `IsSubsequenceClosedClass`, and level-`n` tree truncation `truncTree` preserving
   supermartingales, `IsISided`, `IsOptSided`, and `IsLIBetting`.
2. **Finite sequential tuple game engine**: `GameHistory`, `playedStrings`, `histCoord`,
   `wordListMeasure`, `CanWinFrom`, `Strategy`, `StrategyWinsFrom`, equivalence
   `exists_strategyWinsFrom_iff_canWinFrom`, monotonicity (`canWinFrom_mono`,
   `canWinFrom_mono_invariant`), sequencing (`canWinFrom_bind`), local-domination bridge
   (`canWinFrom_localMono_bridge`), and prefix-shifted subgame simulation (`canWinFrom_shift`,
   `canWinFrom_subgame_force`).
3. **Generic class games and elementary closures**: `ClassCatchWins`, `ClassDynamicWins`,
   `ClassDynamicWinsStrict`, `ClassRestrictedDynamicWins`, and `ClassVarianceWins`, with scaling,
   parameter monotonicity, strict-to-closed cost reduction, and length upward closure.

## Main declarations

- `Papers.arxiv_2112_14416.IsNondecreasingList`,
  `Papers.arxiv_2112_14416.IsSupermartingaleClass`,
  `Papers.arxiv_2112_14416.IsNondecreasingClass`,
  `Papers.arxiv_2112_14416.IsHomogeneousClass`,
  `Papers.arxiv_2112_14416.IsScaleClosedClass`,
  `Papers.arxiv_2112_14416.IsSubsequenceClosedClass`,
  `Papers.arxiv_2112_14416.truncTree`.
- `Papers.arxiv_2112_14416.GameHistory`, `Papers.arxiv_2112_14416.playedStrings`,
  `Papers.arxiv_2112_14416.histCoord`, `Papers.arxiv_2112_14416.wordListMeasure`,
  `Papers.arxiv_2112_14416.CanWinFrom`, `Papers.arxiv_2112_14416.Strategy`,
  `Papers.arxiv_2112_14416.StrategyWinsFrom`,
  `Papers.arxiv_2112_14416.canWinFrom_localMono_bridge`,
  `Papers.arxiv_2112_14416.canWinFrom_shift`.
- `Papers.arxiv_2112_14416.ClassCatchWins`, `Papers.arxiv_2112_14416.ClassDynamicWins`,
  `Papers.arxiv_2112_14416.ClassDynamicWinsStrict`,
  `Papers.arxiv_2112_14416.ClassRestrictedDynamicWins`,
  `Papers.arxiv_2112_14416.ClassVarianceWins`,
  `Papers.arxiv_2112_14416.classCatchWins_scale`,
  `Papers.arxiv_2112_14416.classCatchWins_mono_length`,
  `Papers.arxiv_2112_14416.classDynamicWins_mono_length`.

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `singlesidedcombine.tex`: Definitions `\label{singdef2}`, scaling, and dynamic upward closure
  (Section `\label{singsec10}`).
- `partialsided5.tex`: Definitions `\label{singdef962}`, `\label{singdef965}`.
- `generalizebetting3combine.tex`: approximation-class closure properties (`lines 59-98`),
  Definitions `\label{singdefgen0}`, `\label{singdefgen2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability InformationTheory

/-! ### 1. Approximation Class Predicates and Tree Truncation -/

/-- A finite list of tree functions `List Bool → ℝ` is pointwise nondecreasing in its index. -/
def IsNondecreasingList (L : List (List Bool → ℝ)) : Prop :=
  ∀ i j, i ≤ j → ∀ (hi : i < L.length) (hj : j < L.length) (σ : List Bool), L[i] σ ≤ L[j] σ

lemma isNondecreasingList_def (L : List (List Bool → ℝ)) :
    IsNondecreasingList L =
      ∀ i j, i ≤ j → ∀ (hi : i < L.length) (hj : j < L.length) (σ : List Bool),
        L[i] σ ≤ L[j] σ := by rfl

@[simp, grind =] lemma isNondecreasingList_iff {L : List (List Bool → ℝ)} :
    IsNondecreasingList L ↔
      ∀ i j, i ≤ j → ∀ (hi : i < L.length) (hj : j < L.length) (σ : List Bool),
        L[i] σ ≤ L[j] σ := Iff.rfl

private lemma isNondecreasingList_iff_pairwise {L : List (List Bool → ℝ)} :
    IsNondecreasingList L ↔ L.Pairwise (fun M₁ M₂ ↦ ∀ σ : List Bool, M₁ σ ≤ M₂ σ) := by
  rw [isNondecreasingList_def, List.pairwise_iff_getElem]
  refine ⟨fun h i j hi hj hlt σ ↦ h i j hlt.le hi hj σ, fun h i j hij hi hj σ ↦ ?_⟩
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact h i j hi hj hlt σ

lemma isNondecreasingList_nil : IsNondecreasingList [] := by
  simp [isNondecreasingList_iff]

lemma IsNondecreasingList.singleton (M : List Bool → ℝ) : IsNondecreasingList [M] :=
  isNondecreasingList_iff_pairwise.mpr (List.pairwise_singleton _ _)

lemma IsNondecreasingList.sublist {L₁ L₂ : List (List Bool → ℝ)}
    (h : IsNondecreasingList L₂) (hsub : List.Sublist L₁ L₂) : IsNondecreasingList L₁ :=
  isNondecreasingList_iff_pairwise.mpr ((isNondecreasingList_iff_pairwise.mp h).sublist hsub)

lemma IsNondecreasingList.take {L : List (List Bool → ℝ)}
    (h : IsNondecreasingList L) (k : ℕ) : IsNondecreasingList (L.take k) :=
  h.sublist (List.take_sublist k L)

lemma IsNondecreasingList.shift {L : List (List Bool → ℝ)}
    (h : IsNondecreasingList L) (ρ : List Bool) :
    IsNondecreasingList (L.map (fun M σ ↦ M (ρ ++ σ))) := by
  rw [isNondecreasingList_iff] at h ⊢
  intro i j hij hi hj σ
  rw [List.length_map] at hi hj
  simpa only [List.getElem_map] using h i j hij hi hj (ρ ++ σ)

lemma IsNondecreasingList.const_mul {L : List (List Bool → ℝ)}
    (h : IsNondecreasingList L) {c : ℝ} (hc : 0 ≤ c) :
    IsNondecreasingList (L.map (fun M σ ↦ c * M σ)) := by
  rw [isNondecreasingList_iff] at h ⊢
  intro i j hij hi hj σ
  rw [List.length_map] at hi hj
  simpa only [List.getElem_map] using mul_le_mul_of_nonneg_left (h i j hij hi hj σ) hc

lemma IsNondecreasingList.le_getLast {L : List (List Bool → ℝ)}
    (h : IsNondecreasingList L) (hne : L ≠ []) {i : ℕ} (hi : i < L.length) (σ : List Bool) :
    L[i] σ ≤ L.getLast hne σ := by
  rw [List.getLast_eq_getElem]
  exact (isNondecreasingList_iff.mp h) i (L.length - 1) (by omega) hi (by omega) σ

lemma IsNondecreasingList.mem_le_getLast {L : List (List Bool → ℝ)}
    (h : IsNondecreasingList L) (hne : L ≠ []) {M : List Bool → ℝ} (hM : M ∈ L) (σ : List Bool) :
    M σ ≤ L.getLast hne σ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hM
  exact h.le_getLast hne hi σ

lemma IsNondecreasingList.concat {L : List (List Bool → ℝ)} (h : IsNondecreasingList L)
    {M : List Bool → ℝ} (hle : ∀ (hne : L ≠ []) (σ : List Bool), L.getLast hne σ ≤ M σ) :
    IsNondecreasingList (L ++ [M]) := by
  rw [isNondecreasingList_iff]
  intro i j hij hi hj σ
  rw [List.length_append, List.length_singleton] at hi hj
  by_cases hjL : j < L.length
  · have hiL : i < L.length := lt_of_le_of_lt hij hjL
    simpa [List.getElem_append_left hiL, List.getElem_append_left hjL] using
      (isNondecreasingList_iff.mp h) i j hij hiL hjL σ
  · have hj_eq : j = L.length := by omega
    subst hj_eq
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
      rw [List.getElem_append_left hlt, List.getElem_append_right (le_refl _)]
      simp only [List.getElem_singleton]
      exact (h.le_getLast hne hlt σ).trans (hle hne σ)

/-- A class `𝓜` of finite sequences is a supermartingale class if every `L ∈ 𝓜` is nonempty
and consists entirely of `Computability.IsSupermartingale` functions. -/
def IsSupermartingaleClass (𝓜 : Set (List (List Bool → ℝ))) : Prop :=
  ∀ L ∈ 𝓜, L ≠ [] ∧ ∀ M ∈ L, IsSupermartingale M

lemma isSupermartingaleClass_def (𝓜 : Set (List (List Bool → ℝ))) :
    IsSupermartingaleClass 𝓜 = ∀ L ∈ 𝓜, L ≠ [] ∧ ∀ M ∈ L, IsSupermartingale M := by rfl

@[simp, grind =] lemma isSupermartingaleClass_iff {𝓜 : Set (List (List Bool → ℝ))} :
    IsSupermartingaleClass 𝓜 ↔ ∀ L ∈ 𝓜, L ≠ [] ∧ ∀ M ∈ L, IsSupermartingale M := Iff.rfl

lemma IsSupermartingaleClass.nonempty {𝓜 : Set (List (List Bool → ℝ))}
    (h : IsSupermartingaleClass 𝓜) {L : List (List Bool → ℝ)} (hL : L ∈ 𝓜) : L ≠ [] :=
  (h L hL).1

lemma IsSupermartingaleClass.isSupermartingale {𝓜 : Set (List (List Bool → ℝ))}
    (h : IsSupermartingaleClass 𝓜) {L : List (List Bool → ℝ)} (hL : L ∈ 𝓜)
    {M : List Bool → ℝ} (hM : M ∈ L) : IsSupermartingale M :=
  (h L hL).2 M hM

/-- A class `𝓜` is nondecreasing if every `L ∈ 𝓜` is an `IsNondecreasingList`. -/
def IsNondecreasingClass (𝓜 : Set (List (List Bool → ℝ))) : Prop :=
  ∀ L ∈ 𝓜, IsNondecreasingList L

lemma isNondecreasingClass_def (𝓜 : Set (List (List Bool → ℝ))) :
    IsNondecreasingClass 𝓜 = ∀ L ∈ 𝓜, IsNondecreasingList L := by rfl

@[simp, grind =] lemma isNondecreasingClass_iff {𝓜 : Set (List (List Bool → ℝ))} :
    IsNondecreasingClass 𝓜 ↔ ∀ L ∈ 𝓜, IsNondecreasingList L := Iff.rfl

lemma IsNondecreasingClass.isNondecreasingList {𝓜 : Set (List (List Bool → ℝ))}
    (h : IsNondecreasingClass 𝓜) {L : List (List Bool → ℝ)} (hL : L ∈ 𝓜) :
    IsNondecreasingList L := h L hL

/-- A class `𝓜` is homogeneous if it is closed under shifting every coordinate by a prefix `ρ`. -/
def IsHomogeneousClass (𝓜 : Set (List (List Bool → ℝ))) : Prop :=
  ∀ L ∈ 𝓜, ∀ ρ : List Bool, L.map (fun M σ ↦ M (ρ ++ σ)) ∈ 𝓜

lemma isHomogeneousClass_def (𝓜 : Set (List (List Bool → ℝ))) :
    IsHomogeneousClass 𝓜 =
      ∀ L ∈ 𝓜, ∀ ρ : List Bool, L.map (fun M σ ↦ M (ρ ++ σ)) ∈ 𝓜 := by rfl

@[simp, grind =] lemma isHomogeneousClass_iff {𝓜 : Set (List (List Bool → ℝ))} :
    IsHomogeneousClass 𝓜 ↔
      ∀ L ∈ 𝓜, ∀ ρ : List Bool, L.map (fun M σ ↦ M (ρ ++ σ)) ∈ 𝓜 := Iff.rfl

lemma IsHomogeneousClass.shift {𝓜 : Set (List (List Bool → ℝ))}
    (h : IsHomogeneousClass 𝓜) {L : List (List Bool → ℝ)} (hL : L ∈ 𝓜) (ρ : List Bool) :
    L.map (fun M σ ↦ M (ρ ++ σ)) ∈ 𝓜 := h L hL ρ

/-- A class `𝓜` is scale-closed if it is closed under positive scalar multiplication. -/
def IsScaleClosedClass (𝓜 : Set (List (List Bool → ℝ))) : Prop :=
  ∀ L ∈ 𝓜, ∀ c : ℝ, 0 < c → L.map (fun M σ ↦ c * M σ) ∈ 𝓜

lemma isScaleClosedClass_def (𝓜 : Set (List (List Bool → ℝ))) :
    IsScaleClosedClass 𝓜 = ∀ L ∈ 𝓜, ∀ c : ℝ, 0 < c → L.map (fun M σ ↦ c * M σ) ∈ 𝓜 := by rfl

@[simp, grind =] lemma isScaleClosedClass_iff {𝓜 : Set (List (List Bool → ℝ))} :
    IsScaleClosedClass 𝓜 ↔ ∀ L ∈ 𝓜, ∀ c : ℝ, 0 < c → L.map (fun M σ ↦ c * M σ) ∈ 𝓜 :=
  Iff.rfl

lemma IsScaleClosedClass.const_mul {𝓜 : Set (List (List Bool → ℝ))}
    (h : IsScaleClosedClass 𝓜) {L : List (List Bool → ℝ)} (hL : L ∈ 𝓜)
    {c : ℝ} (hc : 0 < c) : L.map (fun M σ ↦ c * M σ) ∈ 𝓜 := h L hL c hc

/-- A class `𝓜` is subsequence-closed if every nonempty sublist of a member belongs to `𝓜`. -/
def IsSubsequenceClosedClass (𝓜 : Set (List (List Bool → ℝ))) : Prop :=
  ∀ L₁ L₂, L₁ ≠ [] → List.Sublist L₁ L₂ → L₂ ∈ 𝓜 → L₁ ∈ 𝓜

lemma isSubsequenceClosedClass_def (𝓜 : Set (List (List Bool → ℝ))) :
    IsSubsequenceClosedClass 𝓜 =
      ∀ L₁ L₂, L₁ ≠ [] → List.Sublist L₁ L₂ → L₂ ∈ 𝓜 → L₁ ∈ 𝓜 := by rfl

@[simp, grind =] lemma isSubsequenceClosedClass_iff {𝓜 : Set (List (List Bool → ℝ))} :
    IsSubsequenceClosedClass 𝓜 ↔
      ∀ L₁ L₂, L₁ ≠ [] → List.Sublist L₁ L₂ → L₂ ∈ 𝓜 → L₁ ∈ 𝓜 := Iff.rfl

lemma IsSubsequenceClosedClass.mem_of_sublist {𝓜 : Set (List (List Bool → ℝ))}
    (h : IsSubsequenceClosedClass 𝓜) {L₁ L₂ : List (List Bool → ℝ)}
    (hne : L₁ ≠ []) (hsub : List.Sublist L₁ L₂) (hL₂ : L₂ ∈ 𝓜) : L₁ ∈ 𝓜 := h L₁ L₂ hne hsub hL₂

/-- Truncation of `M : List Bool → ℝ` to strings of length at most `n` (zero above `n`). -/
def truncTree (n : ℕ) (M : List Bool → ℝ) (σ : List Bool) : ℝ :=
  if σ.length ≤ n then M σ else 0

lemma truncTree_def (n : ℕ) (M : List Bool → ℝ) (σ : List Bool) :
    truncTree n M σ = if σ.length ≤ n then M σ else 0 := by rfl

@[simp, grind =] lemma truncTree_of_le {n : ℕ} {M : List Bool → ℝ} {σ : List Bool}
    (hσ : σ.length ≤ n) : truncTree n M σ = M σ := by simp [truncTree_def, hσ]

@[simp, grind =] lemma truncTree_of_gt {n : ℕ} {M : List Bool → ℝ} {σ : List Bool}
    (hσ : n < σ.length) : truncTree n M σ = 0 := by simp [truncTree_def, not_le.mpr hσ]

lemma truncTree_nonneg {n : ℕ} {M : List Bool → ℝ} (hnn : ∀ σ : List Bool, 0 ≤ M σ)
    (σ : List Bool) : 0 ≤ truncTree n M σ := by
  by_cases hσ : σ.length ≤ n
  · simp [hσ, hnn σ]
  · simp [not_le.mp hσ]

/-- Truncation preserves `Computability.IsSupermartingale`. -/
theorem isSupermartingale_truncTree {n : ℕ} {M : List Bool → ℝ} (hM : IsSupermartingale M) :
    IsSupermartingale (truncTree n M) := by
  refine isSupermartingale_iff.mpr ⟨truncTree_nonneg hM.nonneg, fun σ ↦ ?_⟩
  by_cases hlt : σ.length < n
  · have h0 : (σ ++ [false]).length ≤ n := by simp; omega
    have h1 : (σ ++ [true]).length ≤ n := by simp; omega
    rw [truncTree_of_le h0, truncTree_of_le h1, truncTree_of_le hlt.le]
    exact hM.step_le σ
  · have h0 : n < (σ ++ [false]).length := by simp; omega
    have h1 : n < (σ ++ [true]).length := by simp; omega
    rw [truncTree_of_gt h0, truncTree_of_gt h1, add_zero]
    linarith [truncTree_nonneg hM.nonneg σ (n := n)]

/-- Local domination on `2^{≤ n}` yields global pointwise domination of `truncTree n`. -/
lemma dominates_truncTree_of_dominatesOn {n : ℕ} {M' M : List Bool → ℝ}
    (h : DominatesOn M' M {σ : List Bool | σ.length ≤ n}) (σ : List Bool) :
    truncTree n M σ ≤ truncTree n M' σ := by
  by_cases hσ : σ.length ≤ n
  · simpa only [truncTree_of_le hσ] using dominatesOn_iff.mp h σ hσ
  · simp only [truncTree_of_gt (not_le.mp hσ), le_rfl]

/-- Truncation preserves everywhere `b`-sidedness (`IsISided`). -/
theorem isISided_truncTree {n : ℕ} {b : Bool} {M : List Bool → ℝ} (h : IsISided b M) :
    IsISided b (truncTree n M) := by
  rw [isISided_iff] at h ⊢
  intro σ
  by_cases hlt : σ.length < n
  · have h0 : (σ ++ [!b]).length ≤ n := by simp; omega
    have h1 : (σ ++ [b]).length ≤ n := by simp; omega
    rw [truncTree_of_le h0, truncTree_of_le h1]
    exact h σ
  · have h0 : n < (σ ++ [!b]).length := by simp; omega
    have h1 : n < (σ ++ [b]).length := by simp; omega
    rw [truncTree_of_gt h0, truncTree_of_gt h1]

/-- Truncation preserves option-sidedness (`IsOptSided`). -/
theorem isOptSided_truncTree {n : ℕ} {p : List Bool → Option Bool} {M : List Bool → ℝ}
    (h : IsOptSided p M) : IsOptSided p (truncTree n M) := by
  rw [isOptSided_iff] at h ⊢
  intro σ
  have hσ := h σ
  by_cases hlt : σ.length < n
  · have hlen (x : Bool) : (σ ++ [x]).length ≤ n := by simp; omega
    cases hp : p σ with
    | some b => simpa [hp, truncTree_of_le (hlen (!b)), truncTree_of_le (hlen b)] using hσ
    | none => simpa [hp, truncTree_of_le (hlen false), truncTree_of_le (hlen true)] using hσ
  · have hlen (x : Bool) : n < (σ ++ [x]).length := by simp; omega
    cases hp : p σ with
    | some b => simp [truncTree_of_gt (hlen (!b)), truncTree_of_gt (hlen b)]
    | none => simp [truncTree_of_gt (hlen false), truncTree_of_gt (hlen true)]

/-- Truncation preserves `(l, i)`-betting (`IsLIBetting`) for nonnegative `M`. -/
theorem isLIBetting_truncTree {n l i : ℕ} {M : List Bool → ℝ}
    (hnn : ∀ σ : List Bool, 0 ≤ M σ) (h : IsLIBetting l i M) :
    IsLIBetting l i (truncTree n M) := by
  rw [isLIBetting_iff] at h ⊢
  intro σ hmod
  by_cases hlt : σ.length < n
  · have hlen (x : Bool) : (σ ++ [x]).length ≤ n := by simp; omega
    rw [truncTree_of_le (hlen false), truncTree_of_le (hlen true), truncTree_of_le hlt.le]
    exact h σ hmod
  · have hlen (x : Bool) : n < (σ ++ [x]).length := by simp; omega
    rw [truncTree_of_gt (hlen false), truncTree_of_gt (hlen true), max_self]
    exact truncTree_nonneg hnn σ

/-! ### 2. Finite Sequential Tuple Game Engine -/

/-- History of a finite `k`-coordinate sequential game: each round records Alice's enumerated
word `σ : List Bool` and Baby's response vector `M : Fin k → List Bool → ℝ`. -/
abbrev GameHistory (k : ℕ) : Type := List (List Bool × (Fin k → List Bool → ℝ))

/-- List of strings enumerated by Alice along a game history `h`. -/
def playedStrings {k : ℕ} (h : GameHistory k) : List (List Bool) :=
  h.map Prod.fst

lemma playedStrings_def {k : ℕ} (h : GameHistory k) : playedStrings h = h.map Prod.fst := by rfl

@[simp, grind =] lemma playedStrings_nil {k : ℕ} :
    playedStrings ([] : GameHistory k) = [] := by rfl

@[simp, grind =] lemma playedStrings_cons {k : ℕ}
    (p : List Bool × (Fin k → List Bool → ℝ)) (h : GameHistory k) :
    playedStrings (p :: h) = p.1 :: playedStrings h := by rfl

@[simp, grind =] lemma playedStrings_append {k : ℕ} (h₁ h₂ : GameHistory k) :
    playedStrings (h₁ ++ h₂) = playedStrings h₁ ++ playedStrings h₂ := by
  simp [playedStrings_def]

lemma mem_playedStrings {k : ℕ} {h : GameHistory k} {σ : List Bool} :
    σ ∈ playedStrings h ↔ ∃ M, (σ, M) ∈ h := by simp [playedStrings_def]

/-- Sequence of coordinate-`j` tree functions along history `h` extended by current move `M`. -/
def histCoord {k : ℕ} (h : GameHistory k) (M : Fin k → List Bool → ℝ) (j : Fin k) :
    List (List Bool → ℝ) :=
  (h.map fun p ↦ p.2 j) ++ [M j]

lemma histCoord_def {k : ℕ} (h : GameHistory k) (M : Fin k → List Bool → ℝ) (j : Fin k) :
    histCoord h M j = (h.map fun p ↦ p.2 j) ++ [M j] := by rfl

@[simp, grind =] lemma histCoord_nil {k : ℕ} (M : Fin k → List Bool → ℝ) (j : Fin k) :
    histCoord ([] : GameHistory k) M j = [M j] := by rfl

@[simp, grind =] lemma histCoord_cons {k : ℕ} (p : List Bool × (Fin k → List Bool → ℝ))
    (h : GameHistory k) (M : Fin k → List Bool → ℝ) (j : Fin k) :
    histCoord (p :: h) M j = p.2 j :: histCoord h M j := by rfl

@[simp, grind =] lemma histCoord_length {k : ℕ} (h : GameHistory k)
    (M : Fin k → List Bool → ℝ) (j : Fin k) :
    (histCoord h M j).length = h.length + 1 := by simp [histCoord_def]

lemma histCoord_ne_nil {k : ℕ} (h : GameHistory k) (M : Fin k → List Bool → ℝ) (j : Fin k) :
    histCoord h M j ≠ [] := by simp [histCoord_def]

lemma histCoord_sublist_of_sublist {k : ℕ} {h₁ h₂ : GameHistory k} (hsub : List.Sublist h₁ h₂)
    (M : Fin k → List Bool → ℝ) (j : Fin k) :
    List.Sublist (histCoord h₁ M j) (histCoord h₂ M j) := by
  simp only [histCoord_def]
  exact (hsub.map _).append (List.Sublist.refl [M j])

lemma histCoord_suffix_append {k : ℕ} (h₁ h₂ : GameHistory k) (M : Fin k → List Bool → ℝ)
    (j : Fin k) :
    List.Sublist (histCoord h₂ M j) (histCoord (h₁ ++ h₂) M j) :=
  histCoord_sublist_of_sublist (List.sublist_append_right h₁ h₂) M j

lemma histCoord_map_shift {k : ℕ} (h : GameHistory k) (M : Fin k → List Bool → ℝ)
    (ρ : List Bool) (j : Fin k) :
    (histCoord h M j).map (fun f τ ↦ f (ρ ++ τ)) =
      histCoord (h.map fun p ↦ (p.1, fun i τ ↦ p.2 i (ρ ++ τ)))
        (fun i τ ↦ M i (ρ ++ τ)) j := by simp [histCoord_def, Function.comp_def]

lemma histCoord_map_const_mul {k : ℕ} (h : GameHistory k) (M : Fin k → List Bool → ℝ)
    (c : ℝ) (j : Fin k) :
    (histCoord h M j).map (fun f τ ↦ c * f τ) =
      histCoord (h.map fun p ↦ (p.1, fun i τ ↦ c * p.2 i τ))
        (fun i τ ↦ c * M i τ) j := by simp [histCoord_def, Function.comp_def]

/-- Truncate every Baby move in a game history `h` at length `n`. -/
def truncHistory (n : ℕ) {k : ℕ} (h : GameHistory k) : GameHistory k :=
  h.map (fun p ↦ (p.1, fun j ↦ truncTree n (p.2 j)))

lemma truncHistory_def (n : ℕ) {k : ℕ} (h : GameHistory k) :
    truncHistory n h = h.map (fun p ↦ (p.1, fun j ↦ truncTree n (p.2 j))) := by rfl

@[simp, grind =] lemma truncHistory_nil (n : ℕ) {k : ℕ} :
    truncHistory n ([] : GameHistory k) = [] := by rfl

@[simp, grind =] lemma truncHistory_cons (n : ℕ) {k : ℕ}
    (p : List Bool × (Fin k → List Bool → ℝ)) (h : GameHistory k) :
    truncHistory n (p :: h) = (p.1, fun j ↦ truncTree n (p.2 j)) :: truncHistory n h := by rfl

@[simp, grind =] lemma truncHistory_append (n : ℕ) {k : ℕ} (h₁ h₂ : GameHistory k) :
    truncHistory n (h₁ ++ h₂) = truncHistory n h₁ ++ truncHistory n h₂ := by
  simp [truncHistory_def]

@[simp, grind =] lemma playedStrings_truncHistory (n : ℕ) {k : ℕ} (h : GameHistory k) :
    playedStrings (truncHistory n h) = playedStrings h := by
  simp [playedStrings_def, truncHistory_def, Function.comp_def]

lemma histCoord_map_truncTree (n : ℕ) {k : ℕ} (h : GameHistory k) (M : Fin k → List Bool → ℝ)
    (j : Fin k) :
    (histCoord h M j).map (truncTree n) =
      histCoord (truncHistory n h) (fun i ↦ truncTree n (M i)) j := by
  simp [histCoord_def, truncHistory_def, Function.comp_def]

/-- Shift every enumerated word and Baby response in a game history `h` by prefix `ρ`. -/
def shiftHistory (ρ : List Bool) {k : ℕ} (h : GameHistory k) : GameHistory k :=
  h.map (fun p ↦ (p.1.drop ρ.length, fun j τ ↦ p.2 j (ρ ++ τ)))

lemma shiftHistory_def (ρ : List Bool) {k : ℕ} (h : GameHistory k) :
    shiftHistory ρ h = h.map (fun p ↦ (p.1.drop ρ.length, fun j τ ↦ p.2 j (ρ ++ τ))) := by rfl

@[simp, grind =] lemma shiftHistory_nil (ρ : List Bool) {k : ℕ} :
    shiftHistory ρ ([] : GameHistory k) = [] := by rfl

@[simp, grind =] lemma shiftHistory_append (ρ : List Bool) {k : ℕ} (h₁ h₂ : GameHistory k) :
    shiftHistory ρ (h₁ ++ h₂) = shiftHistory ρ h₁ ++ shiftHistory ρ h₂ := by
  simp [shiftHistory_def]

lemma histCoord_shiftHistory (ρ : List Bool) {k : ℕ} (h : GameHistory k)
    (M : Fin k → List Bool → ℝ) (j : Fin k) :
    histCoord (shiftHistory ρ h) (fun i τ ↦ M i (ρ ++ τ)) j =
      (histCoord h M j).map (fun f τ ↦ f (ρ ++ τ)) := by
  simp [histCoord_def, shiftHistory_def, Function.comp_def]

lemma playedStrings_shiftHistory_map {k : ℕ} (ρ : List Bool) {h : GameHistory k}
    (hpref : ∀ p ∈ h, ρ <+: p.1) :
    (playedStrings (shiftHistory ρ h)).map (ρ ++ ·) = playedStrings h := by
  induction h with
  | nil => rfl
  | cons p h ih =>
    rw [shiftHistory_def, List.map_cons, playedStrings_cons, List.map_cons, ← shiftHistory_def,
      ih fun q hq ↦ hpref q (List.mem_cons_of_mem _ hq)]
    obtain ⟨t, ht⟩ := hpref p List.mem_cons_self
    congr 1; rw [← ht, List.drop_left' rfl]

/-- Measure `(A.dedup.length : ℝ) * 2⁻¹ ^ n` of a list `A` of length-`n` binary words. -/
noncomputable def wordListMeasure (n : ℕ) (A : List (List Bool)) : ℝ :=
  (A.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ n

lemma wordListMeasure_def (n : ℕ) (A : List (List Bool)) :
    wordListMeasure n A = (A.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ n := by rfl

@[simp, grind =] lemma wordListMeasure_nil (n : ℕ) : wordListMeasure n [] = 0 := by
  simp [wordListMeasure_def]

lemma wordListMeasure_nonneg (n : ℕ) (A : List (List Bool)) : 0 ≤ wordListMeasure n A := by
  rw [wordListMeasure_def]; positivity

private lemma dedup_length_eq_toFinset_card (A : List (List Bool)) :
    A.dedup.length = A.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup A)]; congr 1; ext x; simp

lemma wordListMeasure_dedup (n : ℕ) (A : List (List Bool)) :
    wordListMeasure n A.dedup = wordListMeasure n A := by
  have hset : A.dedup.toFinset = A.toFinset := by ext x; simp
  simp only [wordListMeasure_def, dedup_length_eq_toFinset_card, hset]

lemma wordListMeasure_perm (n : ℕ) {A B : List (List Bool)} (h : List.Perm A B) :
    wordListMeasure n A = wordListMeasure n B := by
  have hset : A.toFinset = B.toFinset := by ext x; simp [h.mem_iff]
  simp only [wordListMeasure_def, dedup_length_eq_toFinset_card, hset]

lemma wordListMeasure_append_singleton (n : ℕ) (A : List (List Bool)) (σ : List Bool) :
    wordListMeasure n (A ++ [σ]) = wordListMeasure n (σ :: A) :=
  wordListMeasure_perm n (List.perm_append_singleton σ A)

lemma wordListMeasure_le_one_of_subset {n : ℕ} {A : List (List Bool)}
    (hA : ∀ σ ∈ A, σ.length = n) : wordListMeasure n A ≤ 1 := by
  have hsub : A.toFinset ⊆ stringsOfLength n := fun σ hσ ↦
    mem_stringsOfLength.mpr (hA σ (List.mem_toFinset.mp hσ))
  have hcard : A.dedup.length ≤ 2 ^ n := by
    rw [dedup_length_eq_toFinset_card]
    exact (Finset.card_le_card hsub).trans_eq (card_stringsOfLength n)
  rw [wordListMeasure_def]
  calc (A.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ n
      ≤ ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 1 := by rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

theorem strSetMeasure_eq_wordListMeasure {n : ℕ} {A : List (List Bool)}
    (hA : ∀ σ ∈ A, σ.length = n) :
    strSetMeasure {σ : List Bool | σ ∈ A} = wordListMeasure n A := by
  have hset : ({σ : List Bool | σ ∈ A} : Set (List Bool)) = (A.toFinset : Set (List Bool)) := by
    ext σ; simp
  have hpf : IsPrefixFree (A.toFinset : Set (List Bool)) :=
    IsPrefixFree.of_length_eq n fun σ hσ ↦ hA σ (List.mem_toFinset.mp hσ)
  rw [hset, strSetMeasure_finset_eq_sum hpf, wordListMeasure_def, dedup_length_eq_toFinset_card]
  have hsum : ∑ σ ∈ A.toFinset, (2 : ℝ)⁻¹ ^ σ.length = ∑ _σ ∈ A.toFinset, (2 : ℝ)⁻¹ ^ n :=
    Finset.sum_congr rfl fun σ hσ ↦ by rw [hA σ (List.mem_toFinset.mp hσ)]
  rw [hsum, Finset.sum_const, nsmul_eq_mul]

lemma strSetMeasure_toFinset_eq_wordListMeasure {n : ℕ} {A : List (List Bool)}
    (hA : ∀ σ ∈ A, σ.length = n) :
    strSetMeasure (A.toFinset : Set (List Bool)) = wordListMeasure n A := by
  have hset : (A.toFinset : Set (List Bool)) = {σ : List Bool | σ ∈ A} := by ext σ; simp
  rw [hset, strSetMeasure_eq_wordListMeasure hA]

lemma wordListMeasure_cons_of_not_mem {n : ℕ} {σ : List Bool} {A : List (List Bool)}
    (hσ : σ ∉ A) :
    wordListMeasure n (σ :: A) = wordListMeasure n A + (2 : ℝ)⁻¹ ^ n := by
  rw [wordListMeasure_def, wordListMeasure_def, dedup_length_eq_toFinset_card,
    dedup_length_eq_toFinset_card, List.toFinset_cons,
    Finset.card_insert_of_notMem (by simp [hσ])]
  push_cast; ring

lemma wordListMeasure_append_disjoint {n : ℕ} {A B : List (List Bool)}
    (hd : List.Disjoint A B) :
    wordListMeasure n (A ++ B) = wordListMeasure n A + wordListMeasure n B := by
  have hfd : Disjoint A.toFinset B.toFinset := Finset.disjoint_left.mpr fun x h1 h2 ↦
    hd (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  simp only [wordListMeasure_def, dedup_length_eq_toFinset_card]
  rw [List.toFinset_append, Finset.card_union_of_disjoint hfd]
  push_cast; ring

lemma wordListMeasure_le_of_subset {n : ℕ} {A B : List (List Bool)} (h : A ⊆ B) :
    wordListMeasure n A ≤ wordListMeasure n B := by
  have hsub : A.toFinset ⊆ B.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (h (List.mem_toFinset.mp hx))
  simp only [wordListMeasure_def, dedup_length_eq_toFinset_card]; gcongr

lemma wordListMeasure_map_append (ρ : List Bool) (n : ℕ) (A : List (List Bool)) :
    wordListMeasure (ρ.length + n) (A.map (ρ ++ ·)) =
      (2 : ℝ)⁻¹ ^ ρ.length * wordListMeasure n A := by
  have hfin : (A.map (ρ ++ ·)).toFinset = A.toFinset.image (ρ ++ ·) := by ext x; simp
  have hcard : (A.map (ρ ++ ·)).toFinset.card = A.toFinset.card := by
    rw [hfin]; exact Finset.card_image_of_injective _ (fun _ _ h ↦ List.append_cancel_left h)
  simp only [wordListMeasure_def, dedup_length_eq_toFinset_card, hcard, pow_add]; ring

lemma wordListMeasure_le_sub_of_lt_one {n : ℕ} {A : List (List Bool)}
    (hlt : wordListMeasure n A < 1) : wordListMeasure n A ≤ 1 - (2 : ℝ)⁻¹ ^ n := by
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := by positivity
  have hpow : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have hlt_real : (A.dedup.length : ℝ) < (2 ^ n : ℕ) := by
    rw [wordListMeasure_def] at hlt
    have hpow' : ((2 ^ n : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ n = 1 := by simp [Nat.cast_pow]
    nlinarith
  have hle_real : (A.dedup.length : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (show A.dedup.length + 1 ≤ 2 ^ n from by exact_mod_cast hlt_real)
  rw [wordListMeasure_def]
  calc (A.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ n
      ≤ ((2 : ℝ) ^ n - 1) * (2 : ℝ)⁻¹ ^ n := mul_le_mul_of_nonneg_right (by linarith) hpos.le
    _ = 1 - (2 : ℝ)⁻¹ ^ n := by linarith [hpow]

/-- Inductive winning judgment for a finite sequential game starting from history `h`. -/
inductive CanWinFrom {k : ℕ}
    (Allowed : List (List Bool) → List Bool → Prop)
    (ValidMove : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop)
    (WinCond : GameHistory k → Prop)
    (CostOK : List (List Bool) → Prop) :
    GameHistory k → Prop
  | win {h : GameHistory k} :
      WinCond h → CostOK (playedStrings h) → CanWinFrom Allowed ValidMove WinCond CostOK h
  | step {h : GameHistory k} (σ : List Bool) :
      Allowed (playedStrings h) σ →
      CostOK (σ :: playedStrings h) →
      (∀ M, ValidMove h σ M → CanWinFrom Allowed ValidMove WinCond CostOK (h ++ [(σ, M)])) →
      CanWinFrom Allowed ValidMove WinCond CostOK h

/-- Deterministic Alice strategy choosing either to stop (`none`) or enumerate a word (`some σ`).
-/
abbrev Strategy (k : ℕ) : Type := GameHistory k → Option (List Bool)

/-- Operational winning judgment for an explicit strategy `S : Strategy k` from history `h`. -/
inductive StrategyWinsFrom {k : ℕ}
    (Allowed : List (List Bool) → List Bool → Prop)
    (ValidMove : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop)
    (WinCond : GameHistory k → Prop)
    (CostOK : List (List Bool) → Prop)
    (S : Strategy k) : GameHistory k → Prop
  | win {h : GameHistory k} :
      S h = none → WinCond h → CostOK (playedStrings h) →
      StrategyWinsFrom Allowed ValidMove WinCond CostOK S h
  | step {h : GameHistory k} {σ : List Bool} :
      S h = some σ →
      Allowed (playedStrings h) σ →
      CostOK (σ :: playedStrings h) →
      (∀ M, ValidMove h σ M →
        StrategyWinsFrom Allowed ValidMove WinCond CostOK S (h ++ [(σ, M)])) →
      StrategyWinsFrom Allowed ValidMove WinCond CostOK S h

/-- Existence of a winning strategy `S : Strategy k` is equivalent to `CanWinFrom`. -/
theorem exists_strategyWinsFrom_iff_canWinFrom {k : ℕ}
    {Allowed : List (List Bool) → List Bool → Prop}
    {ValidMove : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop}
    {WinCond : GameHistory k → Prop} {CostOK : List (List Bool) → Prop} {h : GameHistory k} :
    (∃ S : Strategy k, StrategyWinsFrom Allowed ValidMove WinCond CostOK S h) ↔
      CanWinFrom Allowed ValidMove WinCond CostOK h := by
  classical
  refine ⟨?_, fun hwin ↦ ?_⟩
  · rintro ⟨S, hS⟩
    induction hS with
    | win _ hw hc => exact CanWinFrom.win hw hc
    | step _ ha hc _ ih => exact CanWinFrom.step _ ha hc ih
  · induction hwin with
    | @win h hw hc => exact ⟨fun _ ↦ none, StrategyWinsFrom.win rfl hw hc⟩
    | @step h σ ha hc _ ih =>
      let subStrat : (Fin k → List Bool → ℝ) → Strategy k := fun M' ↦
        if hvm : ValidMove h σ M' then Classical.choose (ih M' hvm) else fun _ ↦ none
      let S : Strategy k := fun h' ↦
        if h' = h then some σ
        else if _ : h.length < h'.length then subStrat (h'[h.length]).2 h' else none
      refine ⟨S, StrategyWinsFrom.step (by simp [S]) ha hc fun M hM ↦ ?_⟩
      let S₁ := Classical.choose (ih M hM)
      have hS₁ : StrategyWinsFrom Allowed ValidMove WinCond CostOK S₁ (h ++ [(σ, M)]) :=
        Classical.choose_spec (ih M hM)
      have hsub_M : subStrat M = S₁ := by simp [subStrat, hM, S₁]
      have hS_eq : ∀ h'', h ++ [(σ, M)] <+: h'' → S h'' = S₁ h'' := fun h'' hpref ↦ by
        have hlen : h.length < h''.length := lt_of_lt_of_le (by simp) hpref.length_le
        have hne : h'' ≠ h := fun heq ↦ by rw [heq] at hlen; exact (lt_irrefl _) hlen
        have hget : h''[h.length] = (σ, M) := by rw [← hpref.getElem (by simp)]; simp
        simp only [S, hne, ↓reduceIte, hlen, dite_true, congr_arg Prod.snd hget, hsub_M]
      suffices ∀ h', h ++ [(σ, M)] <+: h' →
          StrategyWinsFrom Allowed ValidMove WinCond CostOK S₁ h' →
          StrategyWinsFrom Allowed ValidMove WinCond CostOK S h' from
        this (h ++ [(σ, M)]) (List.prefix_refl _) hS₁
      intro h' hpref hS'
      induction hS' with
      | @win h'' hnone hw'' hc'' =>
        exact StrategyWinsFrom.win ((hS_eq h'' hpref).trans hnone) hw'' hc''
      | @step h'' σ'' hsome'' ha'' hc'' _ ih'' =>
        exact StrategyWinsFrom.step ((hS_eq h'' hpref).trans hsome'') ha'' hc'' fun M'' hM'' ↦
          ih'' M'' hM'' (hpref.trans (List.prefix_append _ _))

/-- Invariant-preserving monotonicity for `CanWinFrom`: covariant in `Allowed`, `WinCond`,
`CostOK`, and contravariant in `ValidMove`. -/
theorem canWinFrom_mono_invariant {k : ℕ}
    {Allowed₁ Allowed₂ : List (List Bool) → List Bool → Prop}
    {ValidMove₁ ValidMove₂ : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop}
    {WinCond₁ WinCond₂ : GameHistory k → Prop} {CostOK₁ CostOK₂ : List (List Bool) → Prop}
    (Inv : GameHistory k → Prop) {h : GameHistory k} (hInv₀ : Inv h)
    (hInv_step : ∀ h' σ M, Inv h' → Allowed₁ (playedStrings h') σ →
      CostOK₁ (σ :: playedStrings h') → ValidMove₂ h' σ M → Inv (h' ++ [(σ, M)]))
    (hAllow : ∀ h' σ, Inv h' → Allowed₁ (playedStrings h') σ → Allowed₂ (playedStrings h') σ)
    (hValid : ∀ h' σ M, Inv h' → Allowed₁ (playedStrings h') σ →
      CostOK₁ (σ :: playedStrings h') → ValidMove₂ h' σ M → ValidMove₁ h' σ M)
    (hWin : ∀ h', Inv h' → WinCond₁ h' → CostOK₁ (playedStrings h') → WinCond₂ h')
    (hCost : ∀ h', Inv h' → CostOK₁ (playedStrings h') → CostOK₂ (playedStrings h'))
    (hCost_step : ∀ h' σ, Inv h' → Allowed₁ (playedStrings h') σ →
      CostOK₁ (σ :: playedStrings h') → CostOK₂ (σ :: playedStrings h'))
    (hwin : CanWinFrom Allowed₁ ValidMove₁ WinCond₁ CostOK₁ h) :
    CanWinFrom Allowed₂ ValidMove₂ WinCond₂ CostOK₂ h := by
  induction hwin with
  | @win h' hw hc => exact CanWinFrom.win (hWin h' hInv₀ hw hc) (hCost h' hInv₀ hc)
  | @step h' σ ha hc _ ih =>
    exact CanWinFrom.step σ (hAllow h' σ hInv₀ ha) (hCost_step h' σ hInv₀ ha hc)
      fun M hM ↦ ih M (hValid h' σ M hInv₀ ha hc hM) (hInv_step h' σ M hInv₀ ha hc hM)

/-- Global monotonicity for `CanWinFrom`. -/
theorem canWinFrom_mono {k : ℕ}
    {Allowed₁ Allowed₂ : List (List Bool) → List Bool → Prop}
    {ValidMove₁ ValidMove₂ : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop}
    {WinCond₁ WinCond₂ : GameHistory k → Prop} {CostOK₁ CostOK₂ : List (List Bool) → Prop}
    (hAllow : ∀ A σ, Allowed₁ A σ → Allowed₂ A σ)
    (hValid : ∀ h' σ M, ValidMove₂ h' σ M → ValidMove₁ h' σ M)
    (hWin : ∀ h', WinCond₁ h' → WinCond₂ h') (hCost : ∀ A, CostOK₁ A → CostOK₂ A)
    {h : GameHistory k} (hwin : CanWinFrom Allowed₁ ValidMove₁ WinCond₁ CostOK₁ h) :
    CanWinFrom Allowed₂ ValidMove₂ WinCond₂ CostOK₂ h :=
  canWinFrom_mono_invariant (fun _ ↦ True) trivial (fun _ _ _ _ _ _ _ ↦ trivial)
    (fun _ _ _ ha ↦ hAllow _ _ ha) (fun _ _ _ _ _ _ hm ↦ hValid _ _ _ hm)
    (fun _ _ hw _ ↦ hWin _ hw) (fun _ _ hc ↦ hCost _ hc) (fun _ _ _ _ hc ↦ hCost _ hc) hwin

/-- Invariant-preserving sequential composition (`bind`) for `CanWinFrom`. -/
theorem canWinFrom_bind_invariant {k : ℕ}
    {Allowed : List (List Bool) → List Bool → Prop}
    {ValidMove : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop}
    {WinCond₁ WinCond₂ : GameHistory k → Prop} {CostOK : List (List Bool) → Prop}
    (Inv : GameHistory k → Prop) {h : GameHistory k} (hInv₀ : Inv h)
    (hInv_step : ∀ h' σ M, Inv h' → Allowed (playedStrings h') σ →
      CostOK (σ :: playedStrings h') → ValidMove h' σ M → Inv (h' ++ [(σ, M)]))
    (h1 : CanWinFrom Allowed ValidMove WinCond₁ CostOK h)
    (h2 : ∀ h', Inv h' → WinCond₁ h' → CostOK (playedStrings h') →
      CanWinFrom Allowed ValidMove WinCond₂ CostOK h') :
    CanWinFrom Allowed ValidMove WinCond₂ CostOK h := by
  induction h1 with
  | @win h' hw hc => exact h2 h' hInv₀ hw hc
  | @step h' σ ha hc _ ih =>
    exact CanWinFrom.step σ ha hc fun M hM ↦ ih M hM (hInv_step h' σ M hInv₀ ha hc hM)

/-- Sequential composition (`bind`) for `CanWinFrom`. -/
theorem canWinFrom_bind {k : ℕ}
    {Allowed : List (List Bool) → List Bool → Prop}
    {ValidMove : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop}
    {WinCond₁ WinCond₂ : GameHistory k → Prop} {CostOK : List (List Bool) → Prop}
    {h : GameHistory k} (h1 : CanWinFrom Allowed ValidMove WinCond₁ CostOK h)
    (h2 : ∀ h', WinCond₁ h' → CostOK (playedStrings h') →
      CanWinFrom Allowed ValidMove WinCond₂ CostOK h') :
    CanWinFrom Allowed ValidMove WinCond₂ CostOK h :=
  canWinFrom_bind_invariant (fun _ ↦ True) trivial (fun _ _ _ _ _ _ _ ↦ trivial) h1
    (fun h' _ hw hc ↦ h2 h' hw hc)

/-- Local-domination bridge via `truncTree n`: if Baby is only required to dominate the previous
move on `2^{≤ n}` and satisfy a base class `𝓜₀` preserved by `truncTree n` whenever nondecreasing,
then any winning strategy in the `𝓜`-game lifts to the local-domination game. -/
theorem canWinFrom_localMono_bridge {k : ℕ} (n : ℕ)
    (𝓜₀ 𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (Allowed : List (List Bool) → List Bool → Prop)
    (ExtraValid₁ ExtraValid₂ : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop)
    (WinCond₁ WinCond₂ : GameHistory k → Prop) (CostOK : List (List Bool) → Prop)
    (hPres : ∀ j L, L ∈ 𝓜₀ j → IsNondecreasingList (L.map (truncTree n)) →
      L.map (truncTree n) ∈ 𝓜 j)
    (hExtra : ∀ h σ M, ExtraValid₂ h σ M →
      ExtraValid₁ (truncHistory n h) σ (fun j ↦ truncTree n (M j)))
    (hWin : ∀ h, WinCond₁ (truncHistory n h) → WinCond₂ h)
    (hwin : CanWinFrom Allowed
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧ ExtraValid₁ h σ M) WinCond₁ CostOK []) :
    CanWinFrom Allowed
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜₀ j) ∧
        (∀ j, ∀ (hne : h ≠ []),
          DominatesOn (M j) ((h.getLast hne).2 j) {τ : List Bool | τ.length ≤ n}) ∧
        ExtraValid₂ h σ M)
      WinCond₂ CostOK [] := by
  suffices ∀ h_tr : GameHistory k,
      CanWinFrom Allowed (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧ ExtraValid₁ h σ M)
        WinCond₁ CostOK h_tr →
      ∀ h : GameHistory k, h_tr = truncHistory n h →
        (∀ j, IsNondecreasingList (h_tr.map fun p ↦ p.2 j)) →
        CanWinFrom Allowed
          (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜₀ j) ∧
            (∀ j, ∀ (hne : h ≠ []),
              DominatesOn (M j) ((h.getLast hne).2 j) {τ : List Bool | τ.length ≤ n}) ∧
            ExtraValid₂ h σ M)
          WinCond₂ CostOK h from
    this [] hwin [] rfl (fun _ ↦ isNondecreasingList_nil)
  intro h_tr htr
  induction htr with
  | @win h_tr hw hc =>
    intro h heq _; subst heq; rw [playedStrings_truncHistory] at hc
    exact CanWinFrom.win (hWin h hw) hc
  | @step h_tr σ ha hc _ ih =>
    intro h heq hnd; subst heq; rw [playedStrings_truncHistory] at ha hc
    refine CanWinFrom.step σ ha hc fun M ⟨hM₀, hdom, hEx₂⟩ ↦ ?_
    let M_tr : Fin k → List Bool → ℝ := fun j ↦ truncTree n (M j)
    have hnd_next :
        ∀ j, IsNondecreasingList ((truncHistory n (h ++ [(σ, M)])).map fun p ↦ p.2 j) :=
      fun j ↦ by
        have hmap_eq : (truncHistory n (h ++ [(σ, M)])).map (fun p ↦ p.2 j) =
            ((truncHistory n h).map fun p ↦ p.2 j) ++ [M_tr j] := by simp [truncHistory_def, M_tr]
        rw [hmap_eq]
        refine (hnd j).concat fun hne_map τ ↦ ?_
        have hne : h ≠ [] := fun h0 ↦ by simp [h0] at hne_map
        have hget : ((truncHistory n h).map fun p ↦ p.2 j).getLast hne_map =
            truncTree n ((h.getLast hne).2 j) := by
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem, List.getElem_map]
          simp [truncHistory_def]
        rw [hget]
        exact dominates_truncTree_of_dominatesOn (hdom j hne) τ
    have h𝓜 : ∀ j, histCoord (truncHistory n h) M_tr j ∈ 𝓜 j := fun j ↦ by
      rw [← histCoord_map_truncTree n h M j]
      refine hPres j (histCoord h M j) (hM₀ j) ?_
      simpa [histCoord_def, truncHistory_def, Function.comp_def] using hnd_next j
    exact ih M_tr ⟨h𝓜, hExtra h σ M hEx₂⟩ (h ++ [(σ, M)]) (by simp [M_tr])
      (by simpa [truncHistory_def, M_tr] using hnd_next)

/-- General prefix-shifted subgame simulation (`canWinFrom_shift`). -/
theorem canWinFrom_shift {k : ℕ} (ρ : List Bool)
    {Allowed_in Allowed_out : List (List Bool) → List Bool → Prop}
    {ValidMove_in ValidMove_out : GameHistory k → List Bool → (Fin k → List Bool → ℝ) → Prop}
    {WinCond_in : GameHistory k → Prop} {CostOK_in CostOK_out : List (List Bool) → Prop}
    (Esc : GameHistory k → Prop) (h₀ : GameHistory k)
    (hCost₀ : CostOK_out (playedStrings h₀))
    (hCost_in_perm : ∀ A σ, CostOK_in (σ :: A) → CostOK_in (A ++ [σ]))
    (hCost_out_perm : ∀ A σ, CostOK_out (σ :: A) → CostOK_out (A ++ [σ]))
    (hAllow : ∀ h_sub σ, (∀ p ∈ h_sub, ρ <+: p.1) →
      CostOK_out (playedStrings (h₀ ++ h_sub)) →
      Allowed_in (playedStrings (shiftHistory ρ h_sub)) σ →
      Allowed_out (playedStrings (h₀ ++ h_sub)) (ρ ++ σ))
    (hCost_step : ∀ h_sub σ, (∀ p ∈ h_sub, ρ <+: p.1) →
      CostOK_out (playedStrings (h₀ ++ h_sub)) →
      Allowed_in (playedStrings (shiftHistory ρ h_sub)) σ →
      CostOK_in (σ :: playedStrings (shiftHistory ρ h_sub)) →
      CostOK_out ((ρ ++ σ) :: playedStrings (h₀ ++ h_sub)))
    (hValid : ∀ h_sub σ M, (∀ p ∈ h_sub, ρ <+: p.1) →
      CostOK_out (playedStrings (h₀ ++ h_sub)) →
      Allowed_in (playedStrings (shiftHistory ρ h_sub)) σ →
      ValidMove_out (h₀ ++ h_sub) (ρ ++ σ) M →
      Esc (h₀ ++ h_sub ++ [(ρ ++ σ, M)]) ∨
        ValidMove_in (shiftHistory ρ h_sub) σ (fun j τ ↦ M j (ρ ++ τ)))
    (hwin : CanWinFrom Allowed_in ValidMove_in WinCond_in CostOK_in []) :
    CanWinFrom Allowed_out ValidMove_out
      (fun h' ↦ ∃ h_sub : GameHistory k, h' = h₀ ++ h_sub ∧
        (∀ p ∈ h_sub, ρ <+: p.1) ∧ (Esc h' ∨ WinCond_in (shiftHistory ρ h_sub)) ∧
        CostOK_in (playedStrings (shiftHistory ρ h_sub)))
      CostOK_out h₀ := by
  suffices ∀ h_in : GameHistory k,
      CanWinFrom Allowed_in ValidMove_in WinCond_in CostOK_in h_in →
      ∀ h_sub : GameHistory k, (∀ p ∈ h_sub, ρ <+: p.1) → h_in = shiftHistory ρ h_sub →
        CostOK_out (playedStrings (h₀ ++ h_sub)) →
        CanWinFrom Allowed_out ValidMove_out
          (fun h' ↦ ∃ h_sub' : GameHistory k, h' = h₀ ++ h_sub' ∧
            (∀ p ∈ h_sub', ρ <+: p.1) ∧ (Esc h' ∨ WinCond_in (shiftHistory ρ h_sub')) ∧
            CostOK_in (playedStrings (shiftHistory ρ h_sub')))
          CostOK_out (h₀ ++ h_sub) from
    by simpa only [List.append_nil] using
      this [] hwin [] (fun _ h ↦ False.elim (List.not_mem_nil h)) rfl (by simpa using hCost₀)
  intro h_in hwin_in
  induction hwin_in with
  | @win h_in hw_in hc_in =>
    intro h_sub hpref heq hCost_out; subst heq
    exact CanWinFrom.win ⟨h_sub, rfl, hpref, Or.inr hw_in, hc_in⟩ hCost_out
  | @step h_in σ ha_in hc_in _ ih =>
    intro h_sub hpref heq hCost_out; subst heq
    refine CanWinFrom.step (ρ ++ σ) (hAllow h_sub σ hpref hCost_out ha_in)
      (hCost_step h_sub σ hpref hCost_out ha_in hc_in) fun M hM_out ↦ ?_
    have hCost_out' : CostOK_out (playedStrings ((h₀ ++ h_sub) ++ [(ρ ++ σ, M)])) := by
      rw [playedStrings_append, playedStrings_cons, playedStrings_nil]
      exact hCost_out_perm _ _ (hCost_step h_sub σ hpref hCost_out ha_in hc_in)
    have hpref' : ∀ p ∈ h_sub ++ [(ρ ++ σ, M)], ρ <+: p.1 := fun p hp ↦ by
      rcases List.mem_append.mp hp with hp | hp
      · exact hpref p hp
      · rw [List.mem_singleton] at hp; rw [hp]; exact List.prefix_append _ _
    have hshift_next : shiftHistory ρ h_sub ++ [(σ, fun j τ ↦ M j (ρ ++ τ))] =
        shiftHistory ρ (h_sub ++ [(ρ ++ σ, M)]) := by
      simp [shiftHistory_def, List.drop_left' rfl]
    have hCost_in' : CostOK_in (playedStrings (shiftHistory ρ (h_sub ++ [(ρ ++ σ, M)]))) := by
      rw [← hshift_next, playedStrings_append, playedStrings_cons, playedStrings_nil]
      exact hCost_in_perm _ _ hc_in
    rcases hValid h_sub σ M hpref hCost_out ha_in hM_out with hEsc | hM_in
    · exact CanWinFrom.win
        ⟨h_sub ++ [(ρ ++ σ, M)], List.append_assoc _ _ _, hpref', Or.inl hEsc, hCost_in'⟩
        hCost_out'
    · rw [List.append_assoc]
      exact ih (fun j τ ↦ M j (ρ ++ τ)) hM_in (h_sub ++ [(ρ ++ σ, M)])
        hpref' hshift_next (by simpa [List.append_assoc] using hCost_out')

private lemma prefix_split_of_prefix_append {α : Type*} {ρ u τ : List α}
    (hpref : τ <+: ρ ++ u) : τ <+: ρ ∨ ∃ v, v <+: u ∧ τ = ρ ++ v := by
  by_cases hlen : τ.length ≤ ρ.length
  · left; rw [List.prefix_iff_eq_take] at hpref
    rw [hpref, List.take_append_of_le_length hlen]; exact List.take_prefix _ _
  · right; have hge : ρ.length ≤ τ.length := Nat.le_of_not_ge hlen
    have hρτ : ρ <+: τ := by
      rw [List.prefix_iff_eq_take] at hpref ⊢
      have ht := congr_arg (List.take ρ.length) hpref
      rw [List.take_take, Nat.min_eq_left hge, List.take_append_of_le_length le_rfl,
        List.take_length] at ht
      exact ht.symm
    obtain ⟨v, hv⟩ := hρτ; obtain ⟨w, hw⟩ := hpref
    rw [← hv, List.append_assoc] at hw
    exact ⟨v, ⟨w, List.append_cancel_left hw⟩, hv.symm⟩

/-- Prefix-shifted catching subgame forcing lemma: lifts an inner game on `2^{n₁}` to
`2^{n₀ + n₁}` starting from `h₀`, forcing either a catching point `ρ' <+: ρ` on `ρ` or the
shifted inner winning condition with subgame cost at most `(2 : ℝ)⁻¹ ^ n₀ * ε₁`. -/
theorem canWinFrom_subgame_force {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hHom : ∀ j, IsHomogeneousClass (𝓜 j)) (hSub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    {n₀ n₁ : ℕ} {ρ : List Bool} (hρ : ρ.length = n₀) {d ε₁ : ℝ}
    {WinCond_in : GameHistory k → Prop} {CostOK_out : List (List Bool) → Prop}
    (h₀ : GameHistory k) (hDisj : ∀ τ ∈ playedStrings h₀, ¬ ρ <+: τ)
    (hCost_bound : ∀ A : List (List Bool),
      wordListMeasure (n₀ + n₁) A ≤
        wordListMeasure (n₀ + n₁) (playedStrings h₀) + (2 : ℝ)⁻¹ ^ n₀ * ε₁ →
      CostOK_out A)
    (hwin : CanWinFrom
      (fun A σ ↦ σ.length = n₁ ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
      WinCond_in (fun A ↦ wordListMeasure n₁ A ≤ ε₁) []) :
    CanWinFrom
      (fun A σ ↦ σ.length = n₀ + n₁ ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
      (fun h' ↦ ∃ h_sub : GameHistory k, h' = h₀ ++ h_sub ∧
        (∀ p ∈ h_sub, ρ <+: p.1) ∧
        wordListMeasure (n₀ + n₁) (playedStrings h_sub) ≤ (2 : ℝ)⁻¹ ^ n₀ * ε₁ ∧
        ((∃ hne : h' ≠ [], ∃ ρ', ρ' <+: ρ ∧
            d ≤ vecL1Norm (fun j ↦ (h'.getLast hne).2 j ρ')) ∨
          (WinCond_in (shiftHistory ρ h_sub) ∧
            wordListMeasure n₁ (playedStrings (shiftHistory ρ h_sub)) ≤ ε₁)))
      CostOK_out h₀ := by
  classical
  have hε₁ : 0 ≤ ε₁ := by
    cases hwin with
    | win _ hc => exact (wordListMeasure_nonneg n₁ _).trans hc
    | step _ _ hc _ => exact (wordListMeasure_nonneg n₁ _).trans hc
  let Esc : GameHistory k → Prop := fun h' ↦
    ∃ hne : h' ≠ [], ∃ ρ', ρ' <+: ρ ∧ d ≤ vecL1Norm (fun j ↦ (h'.getLast hne).2 j ρ')
  let CostOK' : List (List Bool) → Prop := fun A ↦
    wordListMeasure (n₀ + n₁) A ≤
      wordListMeasure (n₀ + n₁) (playedStrings h₀) + (2 : ℝ)⁻¹ ^ n₀ * ε₁
  have hCost₀' : CostOK' (playedStrings h₀) :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) hε₁)
  have hshift := canWinFrom_shift (k := k) ρ
    (Allowed_in := fun A σ ↦ σ.length = n₁ ∧ σ ∉ A)
    (Allowed_out := fun A σ ↦ σ.length = n₀ + n₁ ∧ σ ∉ A)
    (ValidMove_in := fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
      ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
    (ValidMove_out := fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
      ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
    (WinCond_in := WinCond_in) (CostOK_in := fun A ↦ wordListMeasure n₁ A ≤ ε₁)
    (CostOK_out := CostOK') Esc h₀ hCost₀'
    (fun A σ hc ↦ by simpa only [wordListMeasure_append_singleton] using hc)
    (fun A σ hc ↦ by simpa only [CostOK', wordListMeasure_append_singleton] using hc)
    (fun h_sub σ hpref _ ⟨hlen, hnot⟩ ↦ by
      refine ⟨by rw [List.length_append, hρ, hlen], fun hmem ↦ ?_⟩
      rw [playedStrings_append, List.mem_append] at hmem
      rcases hmem with h0 | hsub
      · exact hDisj (ρ ++ σ) h0 (List.prefix_append _ _)
      · rw [← playedStrings_shiftHistory_map ρ hpref, List.mem_map] at hsub
        rcases hsub with ⟨τ, hτ, hEq⟩
        exact hnot ((List.append_cancel_left hEq) ▸ hτ))
    (fun h_sub σ hpref _ _ hc_in ↦ by
      have hdisj_sub : List.Disjoint (playedStrings h₀) ((ρ ++ σ) :: playedStrings h_sub) := by
        intro x hx0 hxsub; refine hDisj x hx0 ?_
        rcases List.mem_cons.mp hxsub with rfl | hxsub
        · exact List.prefix_append _ _
        · rw [mem_playedStrings] at hxsub
          rcases hxsub with ⟨M', hM'⟩; exact hpref (x, M') hM'
      have hperm : List.Perm ((ρ ++ σ) :: playedStrings (h₀ ++ h_sub))
          (playedStrings h₀ ++ (ρ ++ σ) :: playedStrings h_sub) := by
        rw [playedStrings_append]; exact List.perm_middle.symm
      have hmap : (ρ ++ σ) :: playedStrings h_sub =
          (σ :: playedStrings (shiftHistory ρ h_sub)).map (ρ ++ ·) := by
        rw [List.map_cons, playedStrings_shiftHistory_map ρ hpref]
      dsimp only [CostOK']
      rw [wordListMeasure_perm _ hperm, wordListMeasure_append_disjoint hdisj_sub,
        hmap, ← hρ, wordListMeasure_map_append, hρ]
      have hmul :
          (2 : ℝ)⁻¹ ^ n₀ * wordListMeasure n₁ (σ :: playedStrings (shiftHistory ρ h_sub)) ≤
            (2 : ℝ)⁻¹ ^ n₀ * ε₁ := mul_le_mul_of_nonneg_left hc_in (by positivity)
      linarith)
    (fun h_sub σ M hpref _ ⟨_, _⟩ ⟨h𝓜, hcatch⟩ ↦ by
      by_cases hEsc : ∃ ρ', ρ' <+: ρ ∧ d ≤ vecL1Norm (fun j ↦ M j ρ')
      · refine Or.inl ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
        simpa [List.getLast_append_singleton] using hEsc
      · refine Or.inr ⟨fun j ↦ ?_, fun τ' hτ' ↦ ?_⟩
        · rw [histCoord_shiftHistory]
          have hsub_mem : histCoord h_sub M j ∈ 𝓜 j :=
            (hSub j).mem_of_sublist (histCoord_ne_nil h_sub M j)
              (histCoord_suffix_append h₀ h_sub M j) (h𝓜 j)
          exact (hHom j).shift hsub_mem ρ
        · have hmem_out : ρ ++ τ' ∈ (ρ ++ σ) :: playedStrings (h₀ ++ h_sub) := by
            rcases List.mem_cons.mp hτ' with rfl | hτ'
            · exact List.mem_cons_self
            · refine List.mem_cons_of_mem _ ?_
              rw [playedStrings_append, List.mem_append, ← playedStrings_shiftHistory_map ρ hpref]
              exact Or.inr (List.mem_map.mpr ⟨τ', hτ', rfl⟩)
          obtain ⟨τ₀, hτ₀_pref, hτ₀_norm⟩ := hcatch (ρ ++ τ') hmem_out
          rcases prefix_split_of_prefix_append hτ₀_pref with hρ' | ⟨u, hu_pref, hu_eq⟩
          · exact False.elim (hEsc ⟨τ₀, hρ', hτ₀_norm⟩)
          · exact ⟨u, hu_pref, by dsimp only; rwa [← hu_eq]⟩)
    hwin
  refine canWinFrom_mono (fun _ _ h ↦ h) (fun _ _ _ h ↦ h) (fun h' hw' ↦ ?_) hCost_bound hshift
  rcases hw' with ⟨h_sub, rfl, hpref, hres, hc_in⟩
  have hsub_meas : wordListMeasure (n₀ + n₁) (playedStrings h_sub) ≤ (2 : ℝ)⁻¹ ^ n₀ * ε₁ := by
    rw [← playedStrings_shiftHistory_map ρ hpref, ← hρ, wordListMeasure_map_append, hρ]
    exact mul_le_mul_of_nonneg_left hc_in (by positivity)
  exact ⟨h_sub, rfl, hpref, hsub_meas, hres.imp (fun h ↦ h) (fun h ↦ ⟨h, hc_in⟩)⟩

/-! ### 3. Generic Class Games and Elementary Closures -/

/-- The `(c, d, n)` catching game relative to approximation classes `𝓜` with cost `≤ ε`. -/
def ClassCatchWins {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (c d : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
    (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
      ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
    (fun h ↦ ∃ hne : h ≠ [], c ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j []))
    (fun A ↦ wordListMeasure n A ≤ ε) []

lemma classCatchWins_def {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (c d : ℝ) (n : ℕ) (ε : ℝ) :
    ClassCatchWins 𝓜 c d n ε = CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
      (fun h ↦ ∃ hne : h ≠ [], c ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j []))
      (fun A ↦ wordListMeasure n A ≤ ε) [] := by rfl

@[simp, grind =] lemma classCatchWins_iff {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))} {c d : ℝ} {n : ℕ} {ε : ℝ} :
    ClassCatchWins 𝓜 c d n ε ↔ CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
      (fun h ↦ ∃ hne : h ≠ [], c ≤ vecL1Norm (fun j ↦ (h.getLast hne).2 j []))
      (fun A ↦ wordListMeasure n A ≤ ε) [] := Iff.rfl

/-- The dynamic `(a, n)` game relative to `𝓜` with measure cost at most `ε`. -/
def ClassDynamicWins {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (a : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
    (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
      ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ'))
    (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
      (1 / a) * (1 - wordListMeasure n (playedStrings h)))
    (fun A ↦ wordListMeasure n A ≤ ε) []

lemma classDynamicWins_def {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (a : ℝ) (n : ℕ) (ε : ℝ) :
    ClassDynamicWins 𝓜 a n ε = CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ'))
      (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
        (1 / a) * (1 - wordListMeasure n (playedStrings h)))
      (fun A ↦ wordListMeasure n A ≤ ε) [] := by rfl

@[simp, grind =] lemma classDynamicWins_iff {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))} {a : ℝ} {n : ℕ} {ε : ℝ} :
    ClassDynamicWins 𝓜 a n ε ↔ CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ'))
      (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
        (1 / a) * (1 - wordListMeasure n (playedStrings h)))
      (fun A ↦ wordListMeasure n A ≤ ε) [] := Iff.rfl

/-- Strict-cost (`< 1`) dynamic `(a, n)` game relative to `𝓜`. -/
def ClassDynamicWinsStrict {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (a : ℝ) (n : ℕ) : Prop :=
  CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
    (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
      ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ'))
    (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
      (1 / a) * (1 - wordListMeasure n (playedStrings h)))
    (fun A ↦ wordListMeasure n A < 1) []

lemma classDynamicWinsStrict_def {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (a : ℝ) (n : ℕ) :
    ClassDynamicWinsStrict 𝓜 a n = CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ'))
      (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
        (1 / a) * (1 - wordListMeasure n (playedStrings h)))
      (fun A ↦ wordListMeasure n A < 1) [] := by rfl

@[simp, grind =] lemma classDynamicWinsStrict_iff {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))} {a : ℝ} {n : ℕ} :
    ClassDynamicWinsStrict 𝓜 a n ↔ CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ 1 ≤ vecL1Norm (fun j ↦ M j τ'))
      (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
        (1 / a) * (1 - wordListMeasure n (playedStrings h)))
      (fun A ↦ wordListMeasure n A < 1) [] := Iff.rfl

/-- Restricted dynamic `(a, δ, n)` game relative to `𝓜` with exact leaf catching and uniform
upper bound `1 + δ` on `2^{≤ n}`. -/
def ClassRestrictedDynamicWins {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (a δ : ℝ) (n : ℕ) : Prop :=
  CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
    (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
      (∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ)) ∧
      (∀ ρ : List Bool, ρ.length ≤ n → vecL1Norm (fun j ↦ M j ρ) ≤ 1 + δ))
    (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
      (1 / a) * (1 - wordListMeasure n (playedStrings h)))
    (fun A ↦ wordListMeasure n A < 1) []

lemma classRestrictedDynamicWins_def {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (a δ : ℝ) (n : ℕ) :
    ClassRestrictedDynamicWins 𝓜 a δ n = CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        (∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ)) ∧
        (∀ ρ : List Bool, ρ.length ≤ n → vecL1Norm (fun j ↦ M j ρ) ≤ 1 + δ))
      (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
        (1 / a) * (1 - wordListMeasure n (playedStrings h)))
      (fun A ↦ wordListMeasure n A < 1) [] := by rfl

@[simp, grind =] lemma classRestrictedDynamicWins_iff {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))} {a δ : ℝ} {n : ℕ} :
    ClassRestrictedDynamicWins 𝓜 a δ n ↔ CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        (∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ)) ∧
        (∀ ρ : List Bool, ρ.length ≤ n → vecL1Norm (fun j ↦ M j ρ) ≤ 1 + δ))
      (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
        (1 / a) * (1 - wordListMeasure n (playedStrings h)))
      (fun A ↦ wordListMeasure n A < 1) [] := Iff.rfl

/-- Variance `(a, Δ, m)` game relative to `𝓜` with exact leaf catching and dynamic-or-variance
winning criterion. -/
def ClassVarianceWins {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (a Δ : ℝ) (m : ℕ) : Prop :=
  CanWinFrom (fun A σ ↦ σ.length = m ∧ σ ∉ A)
    (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
      ∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ))
    (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
        (1 / a) * (1 - wordListMeasure m (playedStrings h)) ∨
      Δ ≤ condVarVec (h.getLast hne).2 (playedStrings h).toFinset)
    (fun A ↦ wordListMeasure m A < 1) []

lemma classVarianceWins_def {k : ℕ} (𝓜 : Fin k → Set (List (List Bool → ℝ)))
    (a Δ : ℝ) (m : ℕ) :
    ClassVarianceWins 𝓜 a Δ m = CanWinFrom (fun A σ ↦ σ.length = m ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ))
      (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
          (1 / a) * (1 - wordListMeasure m (playedStrings h)) ∨
        Δ ≤ condVarVec (h.getLast hne).2 (playedStrings h).toFinset)
      (fun A ↦ wordListMeasure m A < 1) [] := by rfl

@[simp, grind =] lemma classVarianceWins_iff {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))} {a Δ : ℝ} {m : ℕ} :
    ClassVarianceWins 𝓜 a Δ m ↔ CanWinFrom (fun A σ ↦ σ.length = m ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ))
      (fun h ↦ ∃ hne : h ≠ [], 1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
          (1 / a) * (1 - wordListMeasure m (playedStrings h)) ∨
        Δ ≤ condVarVec (h.getLast hne).2 (playedStrings h).toFinset)
      (fun A ↦ wordListMeasure m A < 1) [] := Iff.rfl

private lemma vecL1Norm_const_mul {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (v : Fin k → ℝ) :
    vecL1Norm (fun j ↦ c * v j) = c * vecL1Norm v := by
  simp only [vecL1Norm_def, abs_mul, abs_of_nonneg hc, Finset.mul_sum]

/-- Positive scaling invariance for `ClassCatchWins` when every `𝓜 j` is scale-closed. -/
theorem classCatchWins_scale {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hScale : ∀ j, IsScaleClosedClass (𝓜 j)) {c d s : ℝ} (hs : 0 < s) {n : ℕ} {ε : ℝ}
    (h : ClassCatchWins 𝓜 c d n ε) : ClassCatchWins 𝓜 (c * s) (d * s) n ε := by
  rw [classCatchWins_iff] at h ⊢
  let scaleH : ℝ → GameHistory k → GameHistory k := fun r h' ↦
    h'.map fun p ↦ (p.1, fun j τ ↦ r * p.2 j τ)
  suffices ∀ h₁ : GameHistory k,
      CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
        (fun h' σ M ↦ (∀ j, histCoord h' M j ∈ 𝓜 j) ∧
          ∀ τ ∈ σ :: playedStrings h', ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
        (fun h' ↦ ∃ hne : h' ≠ [], c ≤ vecL1Norm (fun j ↦ (h'.getLast hne).2 j []))
        (fun A ↦ wordListMeasure n A ≤ ε) h₁ →
      ∀ h₂ : GameHistory k, h₁ = scaleH s⁻¹ h₂ →
        CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
          (fun h' σ M ↦ (∀ j, histCoord h' M j ∈ 𝓜 j) ∧
            ∀ τ ∈ σ :: playedStrings h', ∃ τ', τ' <+: τ ∧ d * s ≤ vecL1Norm (fun j ↦ M j τ'))
          (fun h' ↦ ∃ hne : h' ≠ [], c * s ≤ vecL1Norm (fun j ↦ (h'.getLast hne).2 j []))
          (fun A ↦ wordListMeasure n A ≤ ε) h₂ from this [] h [] rfl
  intro h₁ hw₁
  induction hw₁ with
  | @win h₁ hw hc =>
    intro h₂ heq; subst heq
    have hps : playedStrings (scaleH s⁻¹ h₂) = playedStrings h₂ := by
      simp [playedStrings_def, scaleH, Function.comp_def]
    rw [hps] at hc
    rcases hw with ⟨hne₁, hnorm⟩
    have hne₂ : h₂ ≠ [] := fun h0 ↦ by simp [h0, scaleH] at hne₁
    have hlast : (scaleH s⁻¹ h₂).getLast hne₁ =
        ((h₂.getLast hne₂).1, fun j τ ↦ s⁻¹ * (h₂.getLast hne₂).2 j τ) := by
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]; simp [scaleH]
    rw [hlast, vecL1Norm_const_mul (inv_pos.mpr hs).le] at hnorm
    refine CanWinFrom.win ⟨hne₂, ?_⟩ hc
    calc c * s ≤ (s⁻¹ * vecL1Norm fun j ↦ (h₂.getLast hne₂).2 j []) * s :=
          mul_le_mul_of_nonneg_right hnorm hs.le
      _ = vecL1Norm fun j ↦ (h₂.getLast hne₂).2 j [] := by
          rw [mul_comm _ s, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  | @step h₁ σ ha hc _ ih =>
    intro h₂ heq; subst heq
    have hps : playedStrings (scaleH s⁻¹ h₂) = playedStrings h₂ := by
      simp [playedStrings_def, scaleH, Function.comp_def]
    rw [hps] at ha hc
    refine CanWinFrom.step σ ha hc fun M ⟨h𝓜, hcatch⟩ ↦ ?_
    let M' : Fin k → List Bool → ℝ := fun j τ ↦ s⁻¹ * M j τ
    have h𝓜' : ∀ j, histCoord (scaleH s⁻¹ h₂) M' j ∈ 𝓜 j := fun j ↦ by
      simpa [scaleH, M', histCoord_map_const_mul] using
        (hScale j).const_mul (h𝓜 j) (inv_pos.mpr hs)
    have hcatch' : ∀ τ ∈ σ :: playedStrings (scaleH s⁻¹ h₂),
        ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M' j τ') := fun τ hτ ↦ by
      rw [hps] at hτ; obtain ⟨τ', hp, hn⟩ := hcatch τ hτ
      refine ⟨τ', hp, ?_⟩
      dsimp only [M']; rw [vecL1Norm_const_mul (inv_pos.mpr hs).le]
      calc d = (d * s) * s⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hs.ne', mul_one]
        _ ≤ vecL1Norm (fun j ↦ M j τ') * s⁻¹ :=
            mul_le_mul_of_nonneg_right hn (inv_pos.mpr hs).le
        _ = s⁻¹ * vecL1Norm (fun j ↦ M j τ') := mul_comm _ _
    exact ih M' ⟨h𝓜', hcatch'⟩ (h₂ ++ [(σ, M)]) (by simp [scaleH, M'])

/-- Parameter monotonicity for `ClassCatchWins` (`c' ≤ c`, `d ≤ d'`, `ε ≤ ε'`). -/
theorem classCatchWins_mono {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    {c c' d d' ε ε' : ℝ} {n : ℕ}
    (h : ClassCatchWins 𝓜 c d n ε) (hc : c' ≤ c) (hd : d ≤ d') (hε : ε ≤ ε') :
    ClassCatchWins 𝓜 c' d' n ε' := by
  rw [classCatchWins_iff] at h ⊢
  refine canWinFrom_mono (fun _ _ ha ↦ ha) (fun _ _ _ ⟨h𝓜, hc'⟩ ↦ ⟨h𝓜, fun τ hτ ↦ ?_⟩)
    (fun _ ⟨hne, hw⟩ ↦ ⟨hne, hc.trans hw⟩) (fun _ hμ ↦ hμ.trans hε) h
  obtain ⟨τ', hp, hn⟩ := hc' τ hτ; exact ⟨τ', hp, hd.trans hn⟩

/-- Strict-cost (`< 1`) dynamic wins imply closed-cost (`≤ 1 - 2⁻¹ ^ n`) dynamic wins. -/
theorem classDynamicWins_of_strict {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    {a : ℝ} {n : ℕ} (h : ClassDynamicWinsStrict 𝓜 a n) :
    ClassDynamicWins 𝓜 a n (1 - (2 : ℝ)⁻¹ ^ n) := by
  rw [classDynamicWinsStrict_iff] at h; rw [classDynamicWins_iff]
  exact canWinFrom_mono (fun _ _ ha ↦ ha) (fun _ _ _ hm ↦ hm) (fun _ hw ↦ hw)
    (fun _ hc ↦ wordListMeasure_le_sub_of_lt_one hc) h

private lemma wordListMeasure_le_of_take_subset {n m : ℕ} {A_out A_in : List (List Bool)}
    (hA : ∀ τ ∈ A_out, τ.length = n + m ∧ τ.take n ∈ A_in) :
    wordListMeasure (n + m) A_out ≤ wordListMeasure n A_in := by
  let extSet : Finset (List Bool) :=
    A_in.toFinset.biUnion fun σ ↦ (stringsOfLength m).image (σ ++ ·)
  have hsub : A_out.toFinset ⊆ extSet := fun τ hτ ↦ by
    obtain ⟨hlen, htake⟩ := hA τ (List.mem_toFinset.mp hτ)
    refine Finset.mem_biUnion.mpr ⟨τ.take n, List.mem_toFinset.mpr htake,
      Finset.mem_image.mpr ⟨τ.drop n, mem_stringsOfLength.mpr ?_, List.take_append_drop n τ⟩⟩
    rw [List.length_drop, hlen]; omega
  have hcard : A_out.dedup.length ≤ A_in.dedup.length * 2 ^ m := by
    rw [dedup_length_eq_toFinset_card, dedup_length_eq_toFinset_card]
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    exact (Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le).trans_eq
      (by simp [card_stringsOfLength])
  have hpow : (2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  rw [wordListMeasure_def, wordListMeasure_def, pow_add]
  calc (A_out.dedup.length : ℝ) * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ m)
      ≤ ((A_in.dedup.length * 2 ^ m : ℕ) : ℝ) * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ m) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (A_in.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ n := by
        push_cast; linear_combination ((A_in.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ n) * hpow

private lemma supermartingale_catch_lift {k m : ℕ} {M : Fin k → List Bool → ℝ}
    (hsm : ∀ j, IsSupermartingale (M j)) {σ : List Bool} {d : ℝ}
    (hcatch : ∀ r : List Bool, r.length = m →
      ∃ τ', τ' <+: σ ++ r ∧ d ≤ vecL1Norm (fun j ↦ M j τ')) :
    ∃ σ', σ' <+: σ ∧ d ≤ vecL1Norm (fun j ↦ M j σ') := by
  classical
  by_cases hpre : ∃ σ', σ' <+: σ ∧ d ≤ vecL1Norm (fun j ↦ M j σ')
  · exact hpre
  · refine ⟨σ, List.prefix_refl σ, ?_⟩
    let S : Finset (List Bool) :=
      ((Finset.range (m + 1)).biUnion stringsOfLength).filter
        (fun u ↦ d ≤ vecL1Norm (fun j ↦ M j (σ ++ u)))
    let F : Finset (List Bool) := S.filter (fun u ↦ ∀ v ∈ S, v <+: u → v = u)
    have hF_sub : F ⊆ S := Finset.filter_subset _ _
    have hF_pf : IsPrefixFree (F : Set (List Bool)) := fun u hu v hv huv ↦
      (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2 u (hF_sub (Finset.mem_coe.mp hu)) huv
    have hF_cov : (⋃ u ∈ (F : Set (List Bool)), PiNat.wordCylinder u) = Set.univ := by
      ext X
      simp only [Set.mem_univ, iff_true, Set.mem_iUnion, exists_prop, Finset.mem_coe]
      obtain ⟨τ', hτ'_pref, hτ'_norm⟩ := hcatch (prefixWord X m) (length_prefixWord X m)
      rcases prefix_split_of_prefix_append hτ'_pref with hσ' | ⟨u, hu_pref, rfl⟩
      · exact False.elim (hpre ⟨τ', hσ', hτ'_norm⟩)
      · have hu_len : u.length ≤ m := by simpa [length_prefixWord] using hu_pref.length_le
        have huS : u ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨u.length, Finset.mem_range.mpr (Nat.lt_succ_of_le hu_len),
            mem_stringsOfLength.mpr rfl⟩, hτ'_norm⟩
        let Pu := S.filter (fun v ↦ v <+: u)
        obtain ⟨v, hvPu, hv_min⟩ := Pu.exists_min_image List.length
          ⟨u, Finset.mem_filter.mpr ⟨huS, List.prefix_refl u⟩⟩
        obtain ⟨hvS, hvu⟩ := Finset.mem_filter.mp hvPu
        have hvF : v ∈ F := Finset.mem_filter.mpr ⟨hvS, fun w hwS hwv ↦
          hwv.eq_of_length (le_antisymm hwv.length_le (hv_min w (Finset.mem_filter.mpr
            ⟨hwS, hwv.trans hvu⟩)))⟩
        exact ⟨v, hvF, (mem_wordCylinder_iff_isPrefix (hvu.length_le.trans hu_len)).mpr
          (hvu.trans hu_pref)⟩
    have hsum1 : ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length = 1 := by
      rw [← strSetMeasure_finset_eq_sum hF_pf, strSetMeasure_of_biUnion_eq_univ hF_cov]
    have hF_norm : ∀ u ∈ F, d ≤ ∑ j : Fin k, M j (σ ++ u) := fun u hu ↦ by
      have hu_norm := (Finset.mem_filter.mp (hF_sub hu)).2
      rwa [← vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm j).nonneg (σ ++ u)]
    have hsum_le : ∑ j : Fin k, ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length * M j (σ ++ u) ≤
        ∑ j : Fin k, M j σ := Finset.sum_le_sum fun j _ ↦ by
      simpa using (isSupermartingale_shift (hsm j) σ).sum_two_inv_pow_mul_le hF_pf
    calc d = ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length * d := by rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length * ∑ j : Fin k, M j (σ ++ u) :=
          Finset.sum_le_sum fun u hu ↦ mul_le_mul_of_nonneg_left (hF_norm u hu) (by positivity)
      _ = ∑ j : Fin k, ∑ u ∈ F, (2 : ℝ)⁻¹ ^ u.length * M j (σ ++ u) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      _ ≤ ∑ j : Fin k, M j σ := hsum_le
      _ = vecL1Norm (fun j ↦ M j σ) :=
          (vecL1Norm_eq_sum_of_nonneg fun j ↦ (hsm j).nonneg σ).symm

private lemma canWinFrom_catch_lift_length {k : ℕ}
    {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hsub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    (n m : ℕ) (d ε : ℝ) {WinCond₁ WinCond₂ : GameHistory k → Prop}
    (hWin_ne : ∀ h, WinCond₁ h → h ≠ [])
    (hWin_lift : ∀ h_in h_out : GameHistory k, h_in ≠ [] →
      (∃ hne_in : h_in ≠ [], ∃ hne_out : h_out ≠ [],
        (h_in.getLast hne_in).2 = (h_out.getLast hne_out).2) →
      (∀ τ ∈ playedStrings h_out, τ.length = n + m ∧ τ.take n ∈ playedStrings h_in) →
      WinCond₁ h_in → WinCond₂ h_out)
    (hwin : CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
      WinCond₁ (fun A ↦ wordListMeasure n A ≤ ε) []) :
    CanWinFrom (fun A σ ↦ σ.length = n + m ∧ σ ∉ A)
      (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
        ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
      WinCond₂ (fun A ↦ wordListMeasure (n + m) A ≤ ε) [] := by
  let MatchHist (h_in h_out : GameHistory k) : Prop :=
    (∀ σ ∈ playedStrings h_in, σ.length = n ∧ ∀ r, r.length = m → σ ++ r ∈ playedStrings h_out) ∧
    (∀ τ ∈ playedStrings h_out, τ.length = n + m ∧ τ.take n ∈ playedStrings h_in) ∧
    (∀ j, List.Sublist (h_in.map fun p ↦ p.2 j) (h_out.map fun p ↦ p.2 j)) ∧
    (h_in ≠ [] → ∃ hne_in : h_in ≠ [], ∃ hne_out : h_out ≠ [],
      (h_in.getLast hne_in).2 = (h_out.getLast hne_out).2)
  suffices ∀ h_in : GameHistory k,
      CanWinFrom (fun A σ ↦ σ.length = n ∧ σ ∉ A)
        (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
          ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
        WinCond₁ (fun A ↦ wordListMeasure n A ≤ ε) h_in →
      ∀ h_out : GameHistory k, MatchHist h_in h_out →
        CanWinFrom (fun A σ ↦ σ.length = n + m ∧ σ ∉ A)
          (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
            ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
          WinCond₂ (fun A ↦ wordListMeasure (n + m) A ≤ ε) h_out from
    this [] hwin [] ⟨fun _ h ↦ False.elim (List.not_mem_nil h),
      fun _ h ↦ False.elim (List.not_mem_nil h), fun _ ↦ List.Sublist.refl _,
      fun h ↦ False.elim (h rfl)⟩
  intro h_in hwin_in
  induction hwin_in with
  | @win h_in hw hc =>
    intro h_out ⟨_, htake, _, hlast⟩
    have hne_in := hWin_ne h_in hw
    exact CanWinFrom.win (hWin_lift h_in h_out hne_in (hlast hne_in) htake hw)
      ((wordListMeasure_le_of_take_subset htake).trans hc)
  | @step h_in σ ha hc _ ih =>
    intro h_out ⟨hcov_in, htake_out, hsub_out, _⟩
    have hne_w : wordsOfLength m ≠ [] :=
      List.ne_nil_of_mem (mem_wordsOfLength.mpr (List.length_replicate :
        (List.replicate m false).length = m))
    obtain ⟨r₀, rest, hwords⟩ : ∃ r₀ rest, wordsOfLength m = r₀ :: rest := by
      cases hw : wordsOfLength m with
      | nil => exact absurd hw hne_w
      | cons r₀ rest => exact ⟨r₀, rest, rfl⟩
    have hnodup_w : (r₀ :: rest).Nodup := hwords ▸ nodup_wordsOfLength m
    have mkStep : ∀ {r₀' : List Bool} {done : List (List Bool)} {h_cur : GameHistory k},
        r₀'.length = m → r₀' ∉ done →
        (∀ τ ∈ playedStrings h_cur, τ.length = n + m ∧
          (τ.take n ∈ playedStrings h_in ∨ (τ.take n = σ ∧ τ.drop n ∈ done))) →
        ((σ ++ r₀').length = n + m ∧ σ ++ r₀' ∉ playedStrings h_cur) ∧
          wordListMeasure (n + m) ((σ ++ r₀') :: playedStrings h_cur) ≤ ε := by
      intro r₀' done h_cur hr₀ hnot htake
      refine ⟨⟨by rw [List.length_append, ha.1, hr₀], fun hmem ↦ ?_⟩,
        (wordListMeasure_le_of_take_subset fun τ hτ ↦ ?_).trans hc⟩
      · obtain ⟨_, hcase⟩ := htake (σ ++ r₀') hmem
        rw [List.take_left' ha.1, List.drop_left' ha.1] at hcase
        exact hcase.elim ha.2 fun ⟨_, hd⟩ ↦ hnot hd
      · rcases List.mem_cons.mp hτ with rfl | hτ
        · exact ⟨by rw [List.length_append, ha.1, hr₀],
            by rw [List.take_left' ha.1]; exact List.mem_cons_self⟩
        · obtain ⟨hl, hc'⟩ := htake τ hτ
          exact ⟨hl, hc'.elim (fun h ↦ List.mem_cons_of_mem _ h) fun ⟨ht, _⟩ ↦
            ht ▸ List.mem_cons_self⟩
    suffices ∀ rest' : List (List Bool), ∀ (r₀' : List Bool) (done : List (List Bool))
        (h_cur : GameHistory k),
        (r₀' :: rest').Nodup → (∀ r ∈ r₀' :: rest', r.length = m) →
        (∀ r ∈ r₀' :: rest', r ∉ done) →
        (∀ r : List Bool, r.length = m → r ∈ done ∨ r ∈ r₀' :: rest') →
        (∀ τ ∈ playedStrings h_cur, τ.length = n + m ∧
          (τ.take n ∈ playedStrings h_in ∨ (τ.take n = σ ∧ τ.drop n ∈ done))) →
        (∀ σ' ∈ playedStrings h_in, ∀ r, r.length = m → σ' ++ r ∈ playedStrings h_cur) →
        (∀ r ∈ done, σ ++ r ∈ playedStrings h_cur) →
        (∀ j, List.Sublist (h_in.map fun p ↦ p.2 j) (h_cur.map fun p ↦ p.2 j)) →
        CanWinFrom (fun A σ ↦ σ.length = n + m ∧ σ ∉ A)
          (fun h σ M ↦ (∀ j, histCoord h M j ∈ 𝓜 j) ∧
            ∀ τ ∈ σ :: playedStrings h, ∃ τ', τ' <+: τ ∧ d ≤ vecL1Norm (fun j ↦ M j τ'))
          WinCond₂ (fun A ↦ wordListMeasure (n + m) A ≤ ε) h_cur from
      this rest r₀ [] h_out hnodup_w (fun r hr ↦ mem_wordsOfLength.mp (hwords ▸ hr))
        (fun _ _ ↦ List.not_mem_nil) (fun r hr ↦ Or.inr (hwords ▸ mem_wordsOfLength.mpr hr))
        (fun τ hτ ↦ ⟨(htake_out τ hτ).1, Or.inl (htake_out τ hτ).2⟩)
        (fun σ' hσ' ↦ (hcov_in σ' hσ').2) (fun _ h ↦ False.elim (List.not_mem_nil h)) hsub_out
    intro rest'
    induction rest' with
    | nil =>
      intro r₀' done h_cur _ hlen hdisj hAll hcur_take hcur_in hcur_done hcur_sub
      have hr₀ : r₀'.length = m := hlen r₀' List.mem_cons_self
      obtain ⟨hallow, hcost⟩ := mkStep hr₀ (hdisj r₀' List.mem_cons_self) hcur_take
      refine CanWinFrom.step (σ ++ r₀') hallow hcost fun M ⟨h𝓜, hcatch⟩ ↦ ?_
      have h𝓜_in : ∀ j, histCoord h_in M j ∈ 𝓜 j := fun j ↦
        (hsub j).mem_of_sublist (histCoord_ne_nil h_in M j)
          ((hcur_sub j).append (List.Sublist.refl [M j])) (h𝓜 j)
      have hsm_M : ∀ j, IsSupermartingale (M j) := fun j ↦
        (hsm j).isSupermartingale (h𝓜 j) (by simp [histCoord_def])
      have hcatch_in : ∀ τ₀ ∈ σ :: playedStrings h_in,
          ∃ τ', τ' <+: τ₀ ∧ d ≤ vecL1Norm (fun j ↦ M j τ') := fun τ₀ hτ₀ ↦
        supermartingale_catch_lift hsm_M fun r hr ↦ hcatch (τ₀ ++ r) <| by
          rcases List.mem_cons.mp hτ₀ with rfl | hτ₀
          · rcases hAll r hr with hrd | hrr
            · exact List.mem_cons_of_mem _ (hcur_done r hrd)
            · rw [List.mem_singleton] at hrr; rw [hrr]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hcur_in τ₀ hτ₀ r hr)
      refine ih M ⟨h𝓜_in, hcatch_in⟩ (h_cur ++ [(σ ++ r₀', M)]) ⟨?_, ?_, ?_, ?_⟩
      · intro σ' hσ'
        simp only [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
          List.mem_singleton] at hσ'
        rcases hσ' with hσ' | rfl
        · exact ⟨(hcov_in σ' hσ').1, fun r hr ↦ by
            rw [playedStrings_append, List.mem_append]; exact Or.inl (hcur_in σ' hσ' r hr)⟩
        · refine ⟨ha.1, fun r hr ↦ ?_⟩
          simp only [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
            List.mem_singleton]
          rcases hAll r hr with hrd | hrr
          · exact Or.inl (hcur_done r hrd)
          · rw [List.mem_singleton] at hrr; exact Or.inr (by rw [hrr])
      · intro τ hτ
        simp only [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
          List.mem_singleton] at hτ ⊢
        rcases hτ with hτ | rfl
        · obtain ⟨hl, hc'⟩ := hcur_take τ hτ
          exact ⟨hl, hc'.imp (fun h1 ↦ h1) fun ⟨ht, _⟩ ↦ ht⟩
        · exact ⟨by rw [List.length_append, ha.1, hr₀], Or.inr (List.take_left' ha.1)⟩
      · intro j; simp only [List.map_append, List.map_cons, List.map_nil]
        exact (hcur_sub j).append (List.Sublist.refl [M j])
      · intro _; exact ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), by simp⟩
    | cons r₁ rest' ih_loop =>
      intro r₀' done h_cur hnodup hlen hdisj hAll hcur_take hcur_in hcur_done hcur_sub
      have hr₀ : r₀'.length = m := hlen r₀' List.mem_cons_self
      obtain ⟨hallow, hcost⟩ := mkStep hr₀ (hdisj r₀' List.mem_cons_self) hcur_take
      refine CanWinFrom.step (σ ++ r₀') hallow hcost fun M _ ↦ ?_
      refine ih_loop r₁ (r₀' :: done) (h_cur ++ [(σ ++ r₀', M)]) (List.nodup_cons.mp hnodup).2
        (fun r hr ↦ hlen r (List.mem_cons_of_mem _ hr))
        (fun r hr hmem ↦ (List.mem_cons.mp hmem).elim
          (fun h ↦ (List.nodup_cons.mp hnodup).1 (h ▸ hr))
          (fun h ↦ hdisj r (List.mem_cons_of_mem _ hr) h))
        (fun r hr ↦ (hAll r hr).elim (fun h ↦ Or.inl (List.mem_cons_of_mem _ h)) fun h ↦
          (List.mem_cons.mp h).elim (fun h' ↦ Or.inl (h' ▸ List.mem_cons_self)) Or.inr)
        (fun τ hτ ↦ ?_)
        (fun σ' hσ' r hr ↦ by rw [playedStrings_append]; simp [hcur_in σ' hσ' r hr])
        (fun r hr ↦ by
          simp only [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
            List.mem_singleton]
          exact (List.mem_cons.mp hr).elim (fun h ↦ Or.inr (by rw [h]))
            (fun h ↦ Or.inl (hcur_done r h)))
        (fun j ↦ by rw [List.map_append]; exact (hcur_sub j).trans (List.sublist_append_left _ _))
      simp only [playedStrings_append, playedStrings_cons, playedStrings_nil, List.mem_append,
        List.mem_singleton] at hτ
      rcases hτ with hτ | rfl
      · obtain ⟨hl, hc'⟩ := hcur_take τ hτ
        exact ⟨hl, hc'.imp (fun h ↦ h) fun ⟨ht, hd⟩ ↦ ⟨ht, List.mem_cons_of_mem _ hd⟩⟩
      · exact ⟨by rw [List.length_append, ha.1, hr₀],
          Or.inr ⟨List.take_left' ha.1, List.drop_left' ha.1 ▸ List.mem_cons_self⟩⟩

/-- Increasing target word length (`n ≤ n'`) preserves `ClassCatchWins` when every `𝓜 j` is a
subsequence-closed supermartingale class. -/
theorem classCatchWins_mono_length {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hsub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    {c d : ℝ} {n n' : ℕ} (hle : n ≤ n') {ε : ℝ} (h : ClassCatchWins 𝓜 c d n ε) :
    ClassCatchWins 𝓜 c d n' ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [classCatchWins_iff] at h ⊢
  refine canWinFrom_catch_lift_length hsm hsub n m d ε (fun _ ⟨hne, _⟩ ↦ hne)
    (fun h_in h_out _ ⟨hne_in, hne_out, hlast⟩ _ ⟨_, hnorm⟩ ↦ ⟨hne_out, ?_⟩) h
  rwa [← hlast]

/-- Increasing target word length (`n ≤ n'`) preserves `ClassDynamicWins` for `0 ≤ a` when every
`𝓜 j` is a subsequence-closed supermartingale class. -/
theorem classDynamicWins_mono_length {k : ℕ} {𝓜 : Fin k → Set (List (List Bool → ℝ))}
    (hsm : ∀ j, IsSupermartingaleClass (𝓜 j)) (hsub : ∀ j, IsSubsequenceClosedClass (𝓜 j))
    {a : ℝ} (ha : 0 ≤ a) {n n' : ℕ} (hle : n ≤ n') {ε : ℝ} (h : ClassDynamicWins 𝓜 a n ε) :
    ClassDynamicWins 𝓜 a n' ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [classDynamicWins_iff] at h ⊢
  refine canWinFrom_catch_lift_length hsm hsub n m 1 ε (fun _ ⟨hne, _⟩ ↦ hne)
    (fun h_in h_out _ ⟨hne_in, hne_out, hlast⟩ htake ⟨_, hdyn⟩ ↦ ⟨hne_out, ?_⟩) h
  rw [← hlast]
  have hm_le := wordListMeasure_le_of_take_subset htake
  have h1a : 0 ≤ 1 / a := div_nonneg zero_le_one ha
  calc 1 - vecL1Norm (fun j ↦ (h_in.getLast hne_in).2 j [])
      ≤ (1 / a) * (1 - wordListMeasure n (playedStrings h_in)) := hdyn
    _ ≤ (1 / a) * (1 - wordListMeasure (n + m) (playedStrings h_out)) :=
        mul_le_mul_of_nonneg_left (by linarith) h1a

end Papers.arxiv_2112_14416
