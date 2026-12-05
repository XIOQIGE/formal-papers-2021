module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aischa Amrhein, "Characterizing Biautomatic
   Groups", arXiv:2105.07509 (v1), https://arxiv.org/abs/2105.07509. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
public import PaperLib.Combinatorics.SimpleGraph.OneComplex.Metric
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Computability.Language

import Mathlib.Computability.NFA

/-!
# Core Definitions for Biautomatic Groups and Cayley Paths

This module formalizes the conventions, Cayley-graph paths, uniform path metric, automatic
structures, biautomatic structures, two-sided fellow-traveler condition, and Epstein et al.
Lemma 2.5.5 statement from Aischa Amrhein's *Characterizing Biautomatic Groups*
(`arXiv:2105.07509v1`).

## Main declarations

- `wordEval`, `invLetter`, `wordInv`, `langInv`, `isRegular_langInv`.
- `cayleyPathFrom`, `cayleyPath`, `uniformPathDist`, `cayleyPath_lipschitz`, `cayleyPath_wordInv`.
- `FiniteToOne`, `IsAutomaticStructure`, `IsBiautomaticStructure`, `TwoSidedFellowTraveler`,
  `EpsteinLemma255Statement`.

## Source correspondence

- Paper: Aischa Amrhein, *Characterizing Biautomatic Groups*, `arXiv:2105.07509v1`,
  `Characterizing_Biautomatic.tex`:
  - `Convention` (L61-63) — `wordEval`, `cayleyPath`, `uniformPathDist`.
  - `` (L67-70) — `IsAutomaticStructure`.
  - `` (L71-74) — `IsBiautomaticStructure`.
  - `` (L78-81) — `TwoSidedFellowTraveler`, `EpsteinLemma255Statement`.

## Formalization notes

None in the definitions (the inverse-language formula on L95 is addressed in
`Z2Counterexample.lean` and `README.md`).
-/

public section

namespace Papers.arxiv_2105_07509

open SimpleGraph

universe u

section WordAndLanguage

variable {G : Type u} [Group G]

/-- Group element `π(w)` represented by a word `w : List A` over `A : Set G`. -/
def wordEval (A : Set G) (w : List A) : G :=
  (w.map Subtype.val).prod

lemma wordEval_def (A : Set G) (w : List A) :
    wordEval A w = (w.map Subtype.val).prod := by
  unfold wordEval; rfl

@[simp] lemma wordEval_nil (A : Set G) : wordEval A [] = 1 := by
  simp [wordEval]

lemma wordEval_singleton (A : Set G) (a : A) : wordEval A [a] = a.1 := by
  simp [wordEval]

@[simp] lemma wordEval_cons (A : Set G) (a : A) (w : List A) :
    wordEval A (a :: w) = a.1 * wordEval A w := by
  simp [wordEval]

@[simp] lemma wordEval_append (A : Set G) (w₁ w₂ : List A) :
    wordEval A (w₁ ++ w₂) = wordEval A w₁ * wordEval A w₂ := by
  simp [wordEval]

/-- Formal letter inverse on a subset `A : Set G` closed under group inversion. -/
def invLetter {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (a : A) : A :=
  ⟨a.1⁻¹, hA a.1 a.2⟩

@[simp] lemma val_invLetter {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (a : A) :
    (invLetter hA a).1 = a.1⁻¹ := by
  unfold invLetter; rfl

@[simp] lemma invLetter_invLetter {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (a : A) :
    invLetter hA (invLetter hA a) = a := by
  ext; simp

/-- Formal word inverse `(a₁ ⋯ aₙ)⁻¹ = aₙ⁻¹ ⋯ a₁⁻¹` in `(List A)`. -/
def wordInv {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (w : List A) : List A :=
  (w.map (invLetter hA)).reverse

lemma wordInv_def {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (w : List A) :
    wordInv hA w = (w.map (invLetter hA)).reverse := by
  unfold wordInv; rfl

@[simp] lemma wordInv_nil {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) : wordInv hA [] = [] := by
  simp [wordInv]

lemma wordInv_singleton {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (a : A) :
    wordInv hA [a] = [invLetter hA a] := by
  simp [wordInv]

@[simp] lemma wordInv_cons {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (a : A) (w : List A) :
    wordInv hA (a :: w) = wordInv hA w ++ [invLetter hA a] := by
  simp [wordInv]

@[simp] lemma wordInv_append {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (w₁ w₂ : List A) :
    wordInv hA (w₁ ++ w₂) = wordInv hA w₂ ++ wordInv hA w₁ := by
  simp [wordInv]

@[simp] lemma length_wordInv {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (w : List A) :
    (wordInv hA w).length = w.length := by
  simp [wordInv]

@[simp] lemma wordInv_wordInv {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (w : List A) :
    wordInv hA (wordInv hA w) = w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

@[simp] lemma wordEval_wordInv {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (w : List A) :
    wordEval A (wordInv hA w) = (wordEval A w)⁻¹ := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih, mul_inv_rev]

lemma wordInv_option_toList {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (a : Option A) :
    wordInv hA a.toList = (a.map (invLetter hA)).toList := by
  cases a <;> simp

/-- Inverse language `L⁻¹ = {w⁻¹ | w ∈ L}` over an inversion-closed alphabet `A`. -/
def langInv {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (L : Language A) : Language A :=
  Language.map (invLetter hA) L.reverse

lemma langInv_def {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (L : Language A) :
    langInv hA L = Language.map (invLetter hA) L.reverse := by
  unfold langInv; rfl

@[simp] lemma mem_langInv_iff {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (L : Language A)
    (w : List A) :
    w ∈ langInv hA L ↔ wordInv hA w ∈ L := by
  rw [langInv_def, wordInv_def]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hmap : (u.map (invLetter hA)).map (invLetter hA) = u := by
      simp [List.map_map, Function.comp_def]
    rwa [hmap, ← Language.mem_reverse]
  · intro hw
    refine ⟨w.map (invLetter hA), ?_, ?_⟩
    · exact Language.mem_reverse.mpr hw
    · simp [List.map_map, Function.comp_def]

@[simp] lemma langInv_langInv {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (L : Language A) :
    langInv hA (langInv hA L) = L := by
  ext w; simp

/-- Regularity is preserved under passing to the inverse language `L⁻¹`. -/
theorem isRegular_langInv {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) {L : Language A}
    (hL : L.IsRegular) : (langInv hA L).IsRegular := by
  obtain ⟨σ, hfin, M, hM⟩ := hL.reverse
  refine ⟨σ, hfin, M.comap (invLetter hA), ?_⟩
  rw [Language.ext_iff]
  intro w
  rw [DFA.accepts_comap, hM]
  change w.map (invLetter hA) ∈ L.reverse ↔ w ∈ langInv hA L
  rw [Language.mem_reverse, mem_langInv_iff, wordInv_def]

/-- Every semigroup generating subset of a group also generates the group as a subgroup. -/
theorem subgroup_closure_eq_top_of_subsemigroup_closure_eq_top {A : Set G}
    (hA : Subsemigroup.closure A = ⊤) : Subgroup.closure A = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hle : Subsemigroup.closure A ≤ (Subgroup.closure A).toSubsemigroup :=
    Subsemigroup.closure_le.mpr Subgroup.subset_closure
  exact hle (hA ▸ Subsemigroup.mem_top g)

/-- Semigroup generation implies connectedness of `SimpleGraph.mulCayley A`. -/
theorem connected_mulCayley_of_subsemigroup_closure_eq_top {A : Set G}
    (hA : Subsemigroup.closure A = ⊤) : (mulCayley A).Connected :=
  (connected_mulCayley_iff_closure_eq_top A).mpr
    (subgroup_closure_eq_top_of_subsemigroup_closure_eq_top hA)

end WordAndLanguage

section CayleyPaths

variable {G : Type u} [Group G]

/-- Unit-speed path in `(mulCayley A).OneComplex` starting at vertex `g` and reading `w`,
staying permanently at `g * wordEval A w` after time `w.length`. -/
noncomputable def cayleyPathFrom (A : Set G) (g : G) :
    List A → ℝ → (mulCayley A).OneComplex
  | [], _ => (mulCayley A).vertexMap g
  | a :: w, t =>
      if t ≤ 1 then edgeSegment (mulCayley A) g (g * a.1) t
      else cayleyPathFrom A (g * a.1) w (t - 1)

/-- Unit-speed Cayley path `ŵ : ℝ → |Γ(G, A)|` starting at `1 : G`. -/
noncomputable def cayleyPath (A : Set G) (w : List A) (t : ℝ) : (mulCayley A).OneComplex :=
  cayleyPathFrom A 1 w t

lemma cayleyPath_def (A : Set G) (w : List A) (t : ℝ) :
    cayleyPath A w t = cayleyPathFrom A 1 w t := by
  unfold cayleyPath; rfl

private lemma mulCayley_adj_or_eq (A : Set G) (g : G) (a : A) :
    (mulCayley A).Adj g (g * a.1) ∨ g = g * a.1 := by
  by_cases ha : a.1 = 1
  · right; simp [ha]
  · left
    rw [mulCayley_adj]
    refine ⟨fun h ↦ ha (mul_left_cancel (h.symm.trans (mul_one g).symm)), Or.inl ?_⟩
    simp [a.2]

private lemma mulCayley_adj_or_eq_inv (A : Set G) (g : G) (a : A) :
    (mulCayley A).Adj g (g * a.1⁻¹) ∨ g = g * a.1⁻¹ := by
  by_cases ha : a.1 = 1
  · right; simp [ha]
  · left
    rw [mulCayley_adj]
    refine ⟨fun h ↦ ha (inv_eq_one.mp (mul_left_cancel (h.symm.trans (mul_one g).symm))),
      Or.inr ?_⟩
    simp [a.2]

@[simp] lemma cayleyPathFrom_nil (A : Set G) (g : G) (t : ℝ) :
    cayleyPathFrom A g [] t = (mulCayley A).vertexMap g := by
  unfold cayleyPathFrom; rfl

lemma cayleyPathFrom_cons_of_le_one (A : Set G) (g : G) (a : A) (w : List A) {t : ℝ}
    (ht : t ≤ 1) :
    cayleyPathFrom A g (a :: w) t = edgeSegment (mulCayley A) g (g * a.1) t := by
  conv_lhs => unfold cayleyPathFrom
  simp [ht]

lemma cayleyPathFrom_cons_of_not_le_one (A : Set G) (g : G) (a : A) (w : List A) {t : ℝ}
    (ht : ¬ t ≤ 1) :
    cayleyPathFrom A g (a :: w) t = cayleyPathFrom A (g * a.1) w (t - 1) := by
  conv_lhs => unfold cayleyPathFrom
  simp [ht]

lemma cayleyPathFrom_le_zero (A : Set G) (g : G) :
    ∀ (w : List A) {t : ℝ}, t ≤ 0 → cayleyPathFrom A g w t = (mulCayley A).vertexMap g
  | [], _, _ => by simp
  | a :: _, t, ht => by
      have ht1 : t ≤ 1 := ht.trans zero_le_one
      simp [cayleyPathFrom, ht1, edgeSegment_le_zero _ _ _ ht]

@[simp] lemma cayleyPathFrom_zero (A : Set G) (g : G) (w : List A) :
    cayleyPathFrom A g w 0 = (mulCayley A).vertexMap g :=
  cayleyPathFrom_le_zero A g w le_rfl

lemma cayleyPathFrom_length_le (A : Set G) :
    ∀ (g : G) (w : List A) {t : ℝ}, (w.length : ℝ) ≤ t →
      cayleyPathFrom A g w t = (mulCayley A).vertexMap (g * wordEval A w)
  | g, [], _, _ => by simp
  | g, a :: w, t, ht => by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at ht
      have hnonneg : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
      have h1t : 1 ≤ t := by linarith
      by_cases hlt : t ≤ 1
      · have hw0 : w.length = 0 := by
          have : (w.length : ℝ) ≤ 0 := by linarith
          exact Nat.cast_eq_zero.mp (le_antisymm this hnonneg)
        cases w with
        | nil =>
          simp only [cayleyPathFrom, hlt, ↓reduceIte, wordEval_cons, wordEval_nil, mul_one]
          exact edgeSegment_one_le (mulCayley A) (mulCayley_adj_or_eq A g a) h1t
        | cons _ _ => simp at hw0
      · simp only [cayleyPathFrom, hlt, ↓reduceIte, wordEval_cons, ← mul_assoc]
        exact cayleyPathFrom_length_le A (g * a.1) w (by linarith)

lemma cayleyPathFrom_length (A : Set G) (g : G) (w : List A) :
    cayleyPathFrom A g w w.length = (mulCayley A).vertexMap (g * wordEval A w) :=
  cayleyPathFrom_length_le A g w le_rfl

@[simp] lemma cayleyPath_zero (A : Set G) (w : List A) :
    cayleyPath A w 0 = (mulCayley A).vertexMap 1 :=
  cayleyPathFrom_zero A 1 w

lemma cayleyPath_le_zero (A : Set G) (w : List A) {t : ℝ} (ht : t ≤ 0) :
    cayleyPath A w t = (mulCayley A).vertexMap 1 :=
  cayleyPathFrom_le_zero A 1 w ht

lemma cayleyPath_length_le (A : Set G) (w : List A) {t : ℝ} (ht : (w.length : ℝ) ≤ t) :
    cayleyPath A w t = (mulCayley A).vertexMap (wordEval A w) := by
  simpa [cayleyPath_def] using cayleyPathFrom_length_le A 1 w ht

lemma cayleyPath_length (A : Set G) (w : List A) :
    cayleyPath A w w.length = (mulCayley A).vertexMap (wordEval A w) :=
  cayleyPath_length_le A w le_rfl

lemma cayleyPathFrom_append (A : Set G) :
    ∀ (g : G) (u v : List A) (t : ℝ),
      cayleyPathFrom A g (u ++ v) t =
        if t ≤ (u.length : ℝ) then cayleyPathFrom A g u t
        else cayleyPathFrom A (g * wordEval A u) v (t - u.length)
  | g, [], v, t => by
      simp only [List.nil_append, List.length_nil, Nat.cast_zero, wordEval_nil, mul_one,
        sub_zero, cayleyPathFrom_nil]
      split_ifs with ht
      · rw [cayleyPathFrom_le_zero A g v ht]
      · rfl
  | g, a :: u, v, t => by
      simp only [List.cons_append, List.length_cons, Nat.cast_add, Nat.cast_one, wordEval_cons]
      by_cases ht1 : t ≤ 1
      · have htu : t ≤ (u.length : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) u.length]
        simp only [cayleyPathFrom, ht1, ↓reduceIte, htu]
      · simp only [cayleyPathFrom, ht1, ↓reduceIte]
        rw [cayleyPathFrom_append A (g * a.1) u v (t - 1)]
        have hiff : t - 1 ≤ (u.length : ℝ) ↔ t ≤ (u.length : ℝ) + 1 := by
          constructor <;> intro h <;> linarith
        simp only [hiff, mul_assoc]
        split_ifs
        · rfl
        · congr 1; ring

lemma cayleyPathFrom_append_of_le (A : Set G) (g : G) (u v : List A) {t : ℝ}
    (ht : t ≤ (u.length : ℝ)) :
    cayleyPathFrom A g (u ++ v) t = cayleyPathFrom A g u t := by
  simp [cayleyPathFrom_append, ht]

lemma cayleyPathFrom_append_of_ge (A : Set G) (g : G) (u v : List A) {t : ℝ}
    (ht : (u.length : ℝ) ≤ t) :
    cayleyPathFrom A g (u ++ v) t = cayleyPathFrom A (g * wordEval A u) v (t - u.length) := by
  rw [cayleyPathFrom_append]
  split_ifs with hlt
  · have heq : t = (u.length : ℝ) := le_antisymm hlt ht
    subst heq
    simp [cayleyPathFrom_length]
  · rfl

lemma cayleyPath_append_of_le (A : Set G) (u v : List A) {t : ℝ} (ht : t ≤ (u.length : ℝ)) :
    cayleyPath A (u ++ v) t = cayleyPath A u t :=
  cayleyPathFrom_append_of_le A 1 u v ht

lemma cayleyPath_append_of_ge (A : Set G) (u v : List A) {t : ℝ} (ht : (u.length : ℝ) ≤ t) :
    cayleyPath A (u ++ v) t = cayleyPathFrom A (wordEval A u) v (t - u.length) := by
  simpa [cayleyPath_def] using cayleyPathFrom_append_of_ge A 1 u v ht

@[simp] lemma cayleyPathFrom_nat (A : Set G) (g : G) (w : List A) (i : ℕ) :
    cayleyPathFrom A g w i = (mulCayley A).vertexMap (g * wordEval A (w.take i)) := by
  let p := w.take i
  have htake : w = p ++ w.drop i := (List.take_append_drop i w).symm
  conv_lhs => rw [htake]
  by_cases hi : i ≤ w.length
  · have hp : p.length = i := List.length_take_of_le hi
    rw [cayleyPathFrom_append_of_le A g p (w.drop i) (by simp [hp])]
    simpa [hp, p] using cayleyPathFrom_length A g p
  · have hp : p.length ≤ i := List.length_take_le i w
    have hge : (p.length : ℝ) ≤ (i : ℝ) := by exact_mod_cast hp
    rw [cayleyPathFrom_append_of_ge A g p (w.drop i) hge,
      List.drop_of_length_le (Nat.le_of_not_ge hi), cayleyPathFrom_nil]

@[simp] lemma cayleyPath_nat (A : Set G) (w : List A) (i : ℕ) :
    cayleyPath A w i = (mulCayley A).vertexMap (wordEval A (w.take i)) := by
  simp [cayleyPath_def]

lemma cayleyPathFrom_eq_mapOneComplex (A : Set G) (g : G) :
    ∀ (w : List A) (t : ℝ),
      cayleyPathFrom A g w t = (mulCayleyMulLeftIso A g).mapOneComplex (cayleyPath A w t)
  | [], t => by simp [cayleyPath_def]
  | a :: w, t => by
      simp only [cayleyPath_def, cayleyPathFrom]
      split_ifs
      · rw [Iso.mapOneComplex_edgeSegment, mulCayleyMulLeftIso_apply,
          mulCayleyMulLeftIso_apply, mul_one, one_mul]
      · rw [cayleyPathFrom_eq_mapOneComplex A (g * a.1) w (t - 1),
          cayleyPathFrom_eq_mapOneComplex A (1 * a.1) w (t - 1),
          ← Iso.mapOneComplex_comp, ← mulCayleyMulLeftIso_mul, one_mul]

/-- Exact reversal identity: `cayleyPath A (w⁻¹) t` equals left translation by `π(w)⁻¹` applied
to the time-reversed path `cayleyPath A w (|w| - t)` for every `t : ℝ`. -/
theorem cayleyPath_wordInv (A : Set G) (hA : ∀ a ∈ A, a⁻¹ ∈ A) :
    ∀ (w : List A) (t : ℝ),
      cayleyPath A (wordInv hA w) t =
        (mulCayleyMulLeftIso A (wordEval A w)⁻¹).mapOneComplex
          (cayleyPath A w ((w.length : ℝ) - t))
  | [], t => by simp [cayleyPath_def]
  | a :: w, t => by
      rw [wordInv_cons, wordEval_cons, mul_inv_rev, List.length_cons, Nat.cast_add, Nat.cast_one]
      by_cases htw : t ≤ (w.length : ℝ)
      · have hlen : (wordInv hA w).length = w.length := length_wordInv hA w
        rw [cayleyPath_append_of_le A (wordInv hA w) [invLetter hA a] (by simpa [hlen] using htw)]
        rw [cayleyPath_wordInv A hA w t]
        have hstep : cayleyPath A (a :: w) ((w.length : ℝ) + 1 - t) =
            (mulCayleyMulLeftIso A a.1).mapOneComplex
              (cayleyPath A w ((w.length : ℝ) - t)) := by
          rw [cayleyPath_def, cayleyPathFrom]
          by_cases hle1 : (w.length : ℝ) + 1 - t ≤ 1
          · have htw_eq : t = (w.length : ℝ) := by linarith
            subst htw_eq
            have h1 : (w.length : ℝ) + 1 - (w.length : ℝ) = 1 := by ring
            rw [h1]
            simp only [le_refl, ↓reduceIte, one_mul, sub_self, cayleyPath_zero,
              Iso.mapOneComplex_vertexMap, mulCayleyMulLeftIso_apply, mul_one]
            exact edgeSegment_one (mulCayley A) (by simpa using mulCayley_adj_or_eq A 1 a)
          · simp only [hle1, ↓reduceIte, one_mul]
            rw [show (w.length : ℝ) + 1 - t - 1 = (w.length : ℝ) - t by ring,
              cayleyPathFrom_eq_mapOneComplex]
        rw [hstep, ← Iso.mapOneComplex_comp, ← mulCayleyMulLeftIso_mul, mul_assoc, inv_mul_cancel,
          mul_one]
      · have htw' : (w.length : ℝ) ≤ t := le_of_not_ge htw
        have hlen : ((wordInv hA w).length : ℝ) ≤ t := by simpa [length_wordInv] using htw'
        rw [cayleyPath_append_of_ge A (wordInv hA w) [invLetter hA a] hlen, length_wordInv,
          wordEval_wordInv]
        rw [cayleyPathFrom_eq_mapOneComplex]
        have ht1 : (w.length : ℝ) + 1 - t ≤ 1 := by linarith
        have hright : cayleyPath A (a :: w) ((w.length : ℝ) + 1 - t) =
            edgeSegment (mulCayley A) 1 a.1 ((w.length : ℝ) + 1 - t) := by
          rw [cayleyPath_def, cayleyPathFrom]
          simp [ht1]
        rw [hright]
        have hle1 : cayleyPath A [invLetter hA a] (t - w.length) =
            (mulCayleyMulLeftIso A a.1⁻¹).mapOneComplex
              (edgeSegment (mulCayley A) 1 a.1 ((w.length : ℝ) + 1 - t)) := by
          rw [cayleyPath_def, cayleyPathFrom]
          by_cases h1 : t - w.length ≤ 1
          · simp only [h1, ↓reduceIte, one_mul, val_invLetter]
            rw [Iso.mapOneComplex_edgeSegment, mulCayleyMulLeftIso_apply,
              mulCayleyMulLeftIso_apply, mul_one, inv_mul_cancel]
            by_cases ha1 : a.1 = 1
            · simp [edgeSegment_of_not_adj, ha1]
            · have hadj : (mulCayley A).Adj a.1⁻¹ 1 := by
                rw [mulCayley_adj]
                exact ⟨fun h ↦ ha1 (inv_eq_one.mp h), Or.inl (by simp [a.2])⟩
              rw [show (w.length : ℝ) + 1 - t = 1 - (t - w.length) by ring]
              have hsym := edgeSegment_symm (mulCayley A) hadj (1 - (t - w.length))
              simpa [sub_sub_cancel] using hsym
          · have h1' : 1 ≤ t - w.length := le_of_not_ge h1
            have h0 : (w.length : ℝ) + 1 - t ≤ 0 := by linarith
            simp only [h1, ↓reduceIte, cayleyPathFrom_nil, one_mul, val_invLetter]
            rw [edgeSegment_le_zero (mulCayley A) 1 a.1 h0, Iso.mapOneComplex_vertexMap,
              mulCayleyMulLeftIso_apply, mul_one]
        rw [hle1, ← Iso.mapOneComplex_comp, ← mulCayleyMulLeftIso_mul]

/-- When `Subsemigroup.closure A = ⊤`, `cayleyPathFrom A g w` is `1`-Lipschitz. -/
theorem cayleyPathFrom_lipschitz {A : Set G} (hA : Subsemigroup.closure A = ⊤) (g : G) :
    ∀ (w : List A) (t₁ t₂ : ℝ),
      oneComplexDist (mulCayley A) (cayleyPathFrom A g w t₁) (cayleyPathFrom A g w t₂) ≤
        |t₁ - t₂| := by
  have hconn : (mulCayley A).Connected := connected_mulCayley_of_subsemigroup_closure_eq_top hA
  suffices hmono : ∀ (g : G) (w : List A) (t₁ t₂ : ℝ), t₁ ≤ t₂ →
      oneComplexDist (mulCayley A) (cayleyPathFrom A g w t₁) (cayleyPathFrom A g w t₂) ≤
        t₂ - t₁ by
    intro w t₁ t₂
    rcases le_total t₁ t₂ with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hmono g w t₁ t₂ h
    · rw [oneComplexDist_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hmono g w t₂ t₁ h
  intro g w
  induction w generalizing g with
  | nil =>
    intro t₁ t₂ hle
    simp only [cayleyPathFrom_nil, oneComplexDist_self]
    linarith
  | cons a w ih =>
    intro t₁ t₂ hle
    by_cases h2 : t₂ ≤ 1
    · have h1 : t₁ ≤ 1 := hle.trans h2
      simp only [cayleyPathFrom, h1, h2, ↓reduceIte]
      have hed := oneComplexDist_edgeSegment_le (mulCayley A) (mulCayley_adj_or_eq A g a) t₁ t₂
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hed
      exact hed
    · have h2gt : 1 < t₂ := lt_of_not_ge h2
      by_cases h1 : t₁ ≤ 1
      · simp only [cayleyPathFrom, h1, h2, ↓reduceIte]
        have htri := oneComplexDist_triangle (mulCayley A) hconn
          (edgeSegment (mulCayley A) g (g * a.1) t₁)
          ((mulCayley A).vertexMap (g * a.1))
          (cayleyPathFrom A (g * a.1) w (t₂ - 1))
        have hd1 : oneComplexDist (mulCayley A)
            (edgeSegment (mulCayley A) g (g * a.1) t₁)
            ((mulCayley A).vertexMap (g * a.1)) ≤ 1 - t₁ := by
          rw [← edgeSegment_one (mulCayley A) (mulCayley_adj_or_eq A g a)]
          have hed := oneComplexDist_edgeSegment_le (mulCayley A)
            (mulCayley_adj_or_eq A g a) t₁ 1
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1)] at hed
          exact hed
        have hd2 : oneComplexDist (mulCayley A)
            ((mulCayley A).vertexMap (g * a.1))
            (cayleyPathFrom A (g * a.1) w (t₂ - 1)) ≤ t₂ - 1 := by
          rw [← cayleyPathFrom_zero A (g * a.1) w]
          have hih := ih (g * a.1) 0 (t₂ - 1) (by linarith)
          simpa using hih
        linarith
      · simp only [cayleyPathFrom, h1, h2, ↓reduceIte]
        have hih := ih (g * a.1) (t₁ - 1) (t₂ - 1) (by linarith)
        linarith

/-- When `Subsemigroup.closure A = ⊤`, `cayleyPath A w` is `1`-Lipschitz. -/
theorem cayleyPath_lipschitz {A : Set G} (hA : Subsemigroup.closure A = ⊤) (w : List A)
    (t₁ t₂ : ℝ) :
    oneComplexDist (mulCayley A) (cayleyPath A w t₁) (cayleyPath A w t₂) ≤ |t₁ - t₂| :=
  cayleyPathFrom_lipschitz hA 1 w t₁ t₂

/-- Appending an `Option A` letter shifts a Cayley path by at most `1` everywhere. -/
theorem oneComplexDist_cayleyPath_append_option_le_one (A : Set G) (w : List A) (a : Option A)
    (t : ℝ) :
    oneComplexDist (mulCayley A) (cayleyPath A w t) (cayleyPath A (w ++ a.toList) t) ≤ 1 := by
  by_cases htw : t ≤ (w.length : ℝ)
  · rw [cayleyPath_append_of_le A w a.toList htw, oneComplexDist_self]
    exact zero_le_one
  · have hge : (w.length : ℝ) ≤ t := le_of_not_ge htw
    rw [cayleyPath_length_le A w hge, cayleyPath_append_of_ge A w a.toList hge]
    cases a with
    | none => simp
    | some x =>
      simp only [Option.toList_some, cayleyPathFrom]
      by_cases ht1 : t - (w.length : ℝ) ≤ 1
      · simp only [ht1, ↓reduceIte]
        rw [← edgeSegment_zero (mulCayley A) (wordEval A w) (wordEval A w * x.1)]
        have hed := oneComplexDist_edgeSegment_le (mulCayley A)
          (mulCayley_adj_or_eq A (wordEval A w) x) 0 (t - w.length)
        have h0 : 0 ≤ t - (w.length : ℝ) := sub_nonneg.mpr hge
        rw [zero_sub, abs_neg, abs_of_nonneg h0] at hed
        linarith
      · simp only [ht1, ↓reduceIte]
        rw [← edgeSegment_zero (mulCayley A) (wordEval A w) (wordEval A w * x.1),
          ← edgeSegment_one (mulCayley A) (mulCayley_adj_or_eq A (wordEval A w) x)]
        have hed := oneComplexDist_edgeSegment_le (mulCayley A)
          (mulCayley_adj_or_eq A (wordEval A w) x) 0 1
        simpa using hed

private lemma cayleyPathFrom_mem_edgeSegment (A : Set G) :
    ∀ (g : G) (w : List A) (t : ℝ),
      ∃ i ≤ w.length, ∃ v : G, ∃ r : ℝ,
        0 ≤ r ∧ r ≤ 1 ∧
        ((mulCayley A).Adj (g * wordEval A (w.take i)) v ∨
          g * wordEval A (w.take i) = v) ∧
        cayleyPathFrom A g w t =
          edgeSegment (mulCayley A) (g * wordEval A (w.take i)) v r
  | g, [], _ =>
    ⟨0, le_rfl, g, 0, le_rfl, zero_le_one, Or.inr (by simp), by simp⟩
  | g, a :: w, t => by
    by_cases ht0 : t ≤ 0
    · refine ⟨0, Nat.zero_le _, g, 0, le_rfl, zero_le_one, Or.inr (by simp), ?_⟩
      simpa using cayleyPathFrom_le_zero A g (a :: w) ht0
    · have ht0' : 0 ≤ t := (lt_of_not_ge ht0).le
      by_cases ht1 : t ≤ 1
      · refine ⟨0, Nat.zero_le _, g * a.1, t, ht0', ht1, ?_, ?_⟩
        · simpa using mulCayley_adj_or_eq A g a
        · simp [cayleyPathFrom, ht1]
      · obtain ⟨i, hi, v, r, hr0, hr1, hadj, hseg⟩ :=
          cayleyPathFrom_mem_edgeSegment A (g * a.1) w (t - 1)
        refine ⟨i + 1, Nat.succ_le_succ hi, v, r, hr0, hr1, ?_, ?_⟩
        · simpa [List.take_succ_cons, wordEval_cons, mul_assoc] using hadj
        · simp only [cayleyPathFrom, ht1, ↓reduceIte]
          simpa [List.take_succ_cons, wordEval_cons, mul_assoc] using hseg

/-- Synchronous uniform supremum distance `d(ŵ₁, ŵ₂)` between two Cayley paths. -/
noncomputable def uniformPathDist (A : Set G) (w₁ w₂ : List A) : ℝ :=
  ⨆ t : ℝ, oneComplexDist (mulCayley A) (cayleyPath A w₁ t) (cayleyPath A w₂ t)

lemma uniformPathDist_def (A : Set G) (w₁ w₂ : List A) :
    uniformPathDist A w₁ w₂ =
      ⨆ t : ℝ, oneComplexDist (mulCayley A) (cayleyPath A w₁ t) (cayleyPath A w₂ t) := by
  unfold uniformPathDist; rfl

lemma uniformPathDist_bddAbove (A : Set G) (w₁ w₂ : List A) :
    BddAbove
      (Set.range fun t : ℝ ↦
        oneComplexDist (mulCayley A) (cayleyPath A w₁ t) (cayleyPath A w₂ t)) := by
  classical
  let S₁ : Finset G :=
    (Finset.range (w₁.length + 1)).image (fun i ↦ wordEval A (w₁.take i))
  let S₂ : Finset G :=
    (Finset.range (w₂.length + 1)).image (fun j ↦ wordEval A (w₂.take j))
  let dmax : ℕ := (S₁ ×ˢ S₂).sup (fun p : G × G ↦ (mulCayley A).dist p.1 p.2)
  let M : ℝ := 2 + (dmax : ℝ)
  refine ⟨M, ?_⟩
  rintro _ ⟨t, rfl⟩
  dsimp only
  obtain ⟨i, hi, v₁, r₁, hr10, hr11, hadj₁, hseg₁⟩ := cayleyPathFrom_mem_edgeSegment A 1 w₁ t
  obtain ⟨j, hj, v₂, r₂, hr20, hr21, hadj₂, hseg₂⟩ := cayleyPathFrom_mem_edgeSegment A 1 w₂ t
  simp only [one_mul] at hadj₁ hadj₂ hseg₁ hseg₂
  rw [cayleyPath_def, cayleyPath_def, hseg₁, hseg₂]
  have hle := oneComplexDist_edgeSegment_edgeSegment_le (mulCayley A) hadj₁ hadj₂
    hr10 hr11 hr20 hr21
  have h1 : oneComplexDist (mulCayley A)
      (edgeSegment (mulCayley A) (wordEval A (w₁.take i)) v₁ r₁)
      (edgeSegment (mulCayley A) (wordEval A (w₂.take j)) v₂ r₂) ≤
      r₁ + ((mulCayley A).dist (wordEval A (w₁.take i)) (wordEval A (w₂.take j)) : ℝ) + r₂ :=
    hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmem₁ : wordEval A (w₁.take i) ∈ S₁ :=
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
  have hmem₂ : wordEval A (w₂.take j) ∈ S₂ :=
    Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩
  have hsup : (mulCayley A).dist (wordEval A (w₁.take i)) (wordEval A (w₂.take j)) ≤ dmax :=
    Finset.le_sup (f := fun p : G × G ↦ (mulCayley A).dist p.1 p.2)
      (s := S₁ ×ˢ S₂) (b := (wordEval A (w₁.take i), wordEval A (w₂.take j)))
      (Finset.mem_product.mpr ⟨hmem₁, hmem₂⟩)
  have hsupR : ((mulCayley A).dist (wordEval A (w₁.take i)) (wordEval A (w₂.take j)) : ℝ) ≤
      (dmax : ℝ) := by
    exact_mod_cast hsup
  linarith

lemma uniformPathDist_nonneg (A : Set G) (w₁ w₂ : List A) :
    0 ≤ uniformPathDist A w₁ w₂ := by
  have h0 : oneComplexDist (mulCayley A) (cayleyPath A w₁ 0) (cayleyPath A w₂ 0) = 0 := by
    simp
  rw [uniformPathDist_def, ← h0]
  exact le_ciSup (uniformPathDist_bddAbove A w₁ w₂) 0

lemma uniformPathDist_comm (A : Set G) (w₁ w₂ : List A) :
    uniformPathDist A w₁ w₂ = uniformPathDist A w₂ w₁ := by
  simp only [uniformPathDist_def, oneComplexDist_comm]

lemma oneComplexDist_cayleyPath_le_uniformPathDist (A : Set G) (w₁ w₂ : List A) (t : ℝ) :
    oneComplexDist (mulCayley A) (cayleyPath A w₁ t) (cayleyPath A w₂ t) ≤
      uniformPathDist A w₁ w₂ :=
  le_ciSup (uniformPathDist_bddAbove A w₁ w₂) t

lemma uniformPathDist_le_iff (A : Set G) (w₁ w₂ : List A) (k : ℝ) :
    uniformPathDist A w₁ w₂ ≤ k ↔
      ∀ t : ℝ, oneComplexDist (mulCayley A) (cayleyPath A w₁ t) (cayleyPath A w₂ t) ≤ k :=
  ⟨fun h t ↦ (oneComplexDist_cayleyPath_le_uniformPathDist A w₁ w₂ t).trans h,
   fun h ↦ by rw [uniformPathDist_def]; exact ciSup_le h⟩

lemma uniformPathDist_le (A : Set G) (w₁ w₂ : List A) {k : ℝ}
    (h : ∀ t : ℝ, oneComplexDist (mulCayley A) (cayleyPath A w₁ t) (cayleyPath A w₂ t) ≤ k) :
    uniformPathDist A w₁ w₂ ≤ k :=
  (uniformPathDist_le_iff A w₁ w₂ k).mpr h

end CayleyPaths

section AutomaticDefinitions

variable {G : Type u} [Group G]

/-- A language `L` over `A : Set G` is finite-to-one under `wordEval A` if every fiber
`{w ∈ L | wordEval A w = g}` is finite. -/
def FiniteToOne (A : Set G) (L : Language A) : Prop :=
  ∀ g : G, {w : List A | w ∈ L ∧ wordEval A w = g}.Finite

lemma finiteToOne_def (A : Set G) (L : Language A) :
    FiniteToOne A L = ∀ g : G, {w : List A | w ∈ L ∧ wordEval A w = g}.Finite := by
  unfold FiniteToOne; rfl

lemma finiteToOne_langInv_iff {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (L : Language A) :
    FiniteToOne A (langInv hA L) ↔ FiniteToOne A L := by
  have himg : ∀ g : G,
      {w : List A | w ∈ langInv hA L ∧ wordEval A w = g} =
        wordInv hA '' {u : List A | u ∈ L ∧ wordEval A u = g⁻¹} := by
    intro g
    ext w
    simp only [Set.mem_ofPred_eq, mem_langInv_iff, Set.mem_image]
    constructor
    · rintro ⟨hwL, hwval⟩
      exact ⟨wordInv hA w, ⟨hwL, by simp [hwval]⟩, wordInv_wordInv hA w⟩
    · rintro ⟨u, ⟨huL, huval⟩, rfl⟩
      exact ⟨by simpa using huL, by simp [huval]⟩
  constructor
  · intro hinv g
    have hfin := hinv g⁻¹
    rw [himg g⁻¹] at hfin
    refine Set.Finite.of_finite_image (f := wordInv hA) ?_ (fun u _ v _ huv ↦ ?_)
    · simpa [inv_inv] using hfin
    · simpa using congrArg (wordInv hA) huv
  · intro hL g
    rw [himg g]
    exact (hL g⁻¹).image (wordInv hA)

/-- Automatic structure: `A` is finite, generates `G` as a semigroup, `L` is regular and maps onto
`G` via `wordEval`, and `(A, L)` satisfies the synchronous fellow-traveler property with constant
`k`. -/
def IsAutomaticStructure (A : Set G) (L : Language A) : Prop :=
  A.Finite ∧
  Subsemigroup.closure A = ⊤ ∧
  L.IsRegular ∧
  (∀ g : G, ∃ w ∈ L, wordEval A w = g) ∧
  ∃ k : ℝ, ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∀ a : Option A,
    wordEval A (w₁ ++ a.toList) = wordEval A w₂ →
    uniformPathDist A (w₁ ++ a.toList) w₂ ≤ k

lemma isAutomaticStructure_def (A : Set G) (L : Language A) :
    IsAutomaticStructure A L =
      (A.Finite ∧
       Subsemigroup.closure A = ⊤ ∧
       L.IsRegular ∧
       (∀ g : G, ∃ w ∈ L, wordEval A w = g) ∧
       ∃ k : ℝ, ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∀ a : Option A,
         wordEval A (w₁ ++ a.toList) = wordEval A w₂ →
         uniformPathDist A (w₁ ++ a.toList) w₂ ≤ k) := by
  unfold IsAutomaticStructure; rfl

/-- Biautomatic structure: `A` is closed under inversion and both `(A, L)` and `(A, L⁻¹)` are
automatic structures. -/
def IsBiautomaticStructure (A : Set G) (L : Language A) : Prop :=
  ∃ hA : ∀ a ∈ A, a⁻¹ ∈ A, IsAutomaticStructure A L ∧ IsAutomaticStructure A (langInv hA L)

lemma isBiautomaticStructure_def (A : Set G) (L : Language A) :
    IsBiautomaticStructure A L =
      ∃ hA : ∀ a ∈ A, a⁻¹ ∈ A,
        IsAutomaticStructure A L ∧ IsAutomaticStructure A (langInv hA L) := by
  unfold IsBiautomaticStructure; rfl

lemma isBiautomaticStructure_iff {A : Set G} (hA : ∀ a ∈ A, a⁻¹ ∈ A) (L : Language A) :
    IsBiautomaticStructure A L ↔
      IsAutomaticStructure A L ∧ IsAutomaticStructure A (langInv hA L) := by
  unfold IsBiautomaticStructure
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hA, h⟩⟩

/-- Two-sided fellow-traveler condition appearing in Lemma 2.5.5 of Epstein et al. -/
def TwoSidedFellowTraveler (A : Set G) (L : Language A) : Prop :=
  ∃ k : ℝ, ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∀ a b : Option A,
    wordEval A (a.toList ++ w₁ ++ b.toList) = wordEval A w₂ →
    uniformPathDist A (a.toList ++ w₁ ++ b.toList) w₂ ≤ k

lemma twoSidedFellowTraveler_def (A : Set G) (L : Language A) :
    TwoSidedFellowTraveler A L =
      (∃ k : ℝ, ∀ w₁ ∈ L, ∀ w₂ ∈ L, ∀ a b : Option A,
        wordEval A (a.toList ++ w₁ ++ b.toList) = wordEval A w₂ →
        uniformPathDist A (a.toList ++ w₁ ++ b.toList) w₂ ≤ k) := by
  unfold TwoSidedFellowTraveler; rfl

end AutomaticDefinitions

/-- Statement of Lemma 2.5.5 in Epstein et al. (formalized faithfully as an external claim
which is refuted in `Z2Counterexample.lean` via `epsteinLemma255Statement_false`). -/
def EpsteinLemma255Statement : Prop :=
  ∀ {G : Type u} [Group G] (A : Set G) (L : Language A),
    A.Finite →
    Subsemigroup.closure A = ⊤ →
    (∀ a ∈ A, a⁻¹ ∈ A) →
    L.IsRegular →
    (∀ g : G, ∃ w ∈ L, wordEval A w = g) →
    (IsBiautomaticStructure A L ↔ TwoSidedFellowTraveler A L)

lemma epsteinLemma255Statement_def :
    EpsteinLemma255Statement.{u} =
      (∀ {G : Type u} [Group G] (A : Set G) (L : Language A),
        A.Finite →
        Subsemigroup.closure A = ⊤ →
        (∀ a ∈ A, a⁻¹ ∈ A) →
        L.IsRegular →
        (∀ g : G, ∃ w ∈ L, wordEval A w = g) →
        (IsBiautomaticStructure A L ↔ TwoSidedFellowTraveler A L)) := by
  unfold EpsteinLemma255Statement; rfl

end Papers.arxiv_2105_07509

end
