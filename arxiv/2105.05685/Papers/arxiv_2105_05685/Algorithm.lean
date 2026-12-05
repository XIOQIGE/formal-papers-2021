module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Romain Azaïs, "Isomorphic
   unordered labeled trees up to substitution ciphering", arXiv:2105.05685 (v1),
   https://arxiv.org/abs/2105.05685, DOI: https://doi.org/10.1007/978-3-030-79987-8_27. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05685.Pipeline
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic

/-!
# Algorithm Complexity, Search-Space Log-Ratio, and Witnesses

Formalizes the Section 4.2 search-space invariance, initial search-space size, rooted-tree
automorphism bound, base-10 log-ratio criterion, operational collection-splitting counterexample,
and unconditional end-to-end preprocessing completion/refutation witnesses for Florian Ingels and
Romain Azaïs, *"Isomorphic unordered labeled trees up to substitution ciphering"*
(`arXiv:2105.05685v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_05685.searchSpaceCard_perm_bags`,
  `Papers.arxiv_2105_05685.searchSpaceCard_perm_collections`,
  `Papers.arxiv_2105_05685.searchSpaceCard_initAlgoState`
- `Papers.arxiv_2105_05685.nbIsom_le_card_sub_one_factorial`,
  `Papers.arxiv_2105_05685.nbIsom_lt_card_factorial`
- `Papers.arxiv_2105_05685.logRatio`,
  `Papers.arxiv_2105_05685.logRatio_def`,
  `Papers.arxiv_2105_05685.logRatio_lt_zero_iff`,
  `Papers.arxiv_2105_05685.logRatio_eq_zero_iff`,
  `Papers.arxiv_2105_05685.logRatio_pos_iff`,
  `Papers.arxiv_2105_05685.logRatio_perm_bags`,
  `Papers.arxiv_2105_05685.logRatio_perm_collections`,
  `Papers.arxiv_2105_05685.logRatio_init_pos`
- `Papers.arxiv_2105_05685.splitChildrenCollection_L817_counterexample`
- `Papers.arxiv_2105_05685.exists_runPreprocessing_complete_cipherIso`,
  `Papers.arxiv_2105_05685.exists_runPreprocessing_none_not_cipherIso`

## Source correspondence

Corresponds to `article.tex`:
- Section 4.2 (`ss:exp`, lines 810–825): `List.Perm` invariance (`searchSpaceCard_perm_bags`,
  `searchSpaceCard_perm_collections`), initial search-space size (`searchSpaceCard_initAlgoState`),
  rooted-tree automorphism factorial bound (`nbIsom_le_card_sub_one_factorial`,
  `nbIsom_lt_card_factorial`), base-10 log-ratio `r(\mathbb{B}, \mathbb{C})` (`logRatio`,
  `logRatio_lt_zero_iff`, `logRatio_eq_zero_iff`, `logRatio_pos_iff`, `logRatio_perm_bags`,
  `logRatio_perm_collections`), and positivity of the initial log-ratio (`logRatio_init_pos`,
  line 824).
- Section 4.2 (line 817): operational collection-splitting counterexample
  (`splitChildrenCollection_L817_counterexample`).
- Section 3.4 & Section 4.2 (lines 733–769, 824): unconditional completion and refutation witnesses
  (`exists_runPreprocessing_complete_cipherIso`, `exists_runPreprocessing_none_not_cipherIso`).

## Formalization notes

- Section 4.2 (`article.tex:817`, `arXiv:2105.05685v1`): When splitting an element of `C(p + q)`
  into two blocks of sizes `p` and `q`, the paper states the search-space reduction factor
  `\binom{p+q}{p} * #C(p+q) / ((#C(p) + 1) * (#C(q) + 1))`. While valid for `p ≠ q`, for equal
  parts `p = q` both resulting blocks enter level `p`, increasing `#C(p)` by `2` and giving
  denominator `(#C(p) + 1) * (#C(p) + 2)`. Theorem `splitChildrenCollection_L817_counterexample`
  exhibits well-formed collections `C, C' : Collection (Fin 2) (Fin 2)` with
  `splitChildrenCollection {0} {0} C = some C'` at `p = q = 1` whose true ratio is `1` rather
  than `2`, matching the repaired `p = q` formula in
  `splitChildrenCollection_searchCard_eq_div_rat`.
-/

public section

namespace Papers.arxiv_2105_05685

/-! ### 1. Search-Space Permutation Invariance, Initial Size, and `nbIsom` Bounds (§4.2) -/

section SearchSpaceBounds

/-- Search-space cardinality `searchSpaceCard` is invariant under permuting `bags`. -/
theorem searchSpaceCard_perm_bags {V₁ V₂ : Type*} {bags₁ bags₂ : List (Bag V₁ V₂)}
    (h : bags₁.Perm bags₂) (collections : List (Collection V₁ V₂)) :
    searchSpaceCard bags₁ collections = searchSpaceCard bags₂ collections := by
  rw [searchSpaceCard_def, searchSpaceCard_def, (h.map Bag.searchCard).prod_eq]

/-- Search-space cardinality `searchSpaceCard` is invariant under permuting `collections`. -/
theorem searchSpaceCard_perm_collections {V₁ V₂ : Type*} (bags : List (Bag V₁ V₂))
    {cols₁ cols₂ : List (Collection V₁ V₂)} (h : cols₁.Perm cols₂) :
    searchSpaceCard bags cols₁ = searchSpaceCard bags cols₂ := by
  rw [searchSpaceCard_def, searchSpaceCard_def, (h.map Collection.searchCard).prod_eq]

/-- Initial search-space cardinality (`article.tex:824`): starting from `[initAlgoBag hcard]` and
no collections yields `(#V₁)!`. -/
theorem searchSpaceCard_initAlgoState {V₁ V₂ α₁ α₂ : Type*} [Fintype V₁] [Fintype V₂]
    [Nonempty V₁] (hcard : Fintype.card V₁ = Fintype.card V₂) :
    searchSpaceCard (initAlgoState (α₁ := α₁) (α₂ := α₂) hcard).bags
      (initAlgoState (α₁ := α₁) (α₂ := α₂) hcard).collections =
      (Fintype.card V₁).factorial := by
  rw [initAlgoState_bags, initAlgoState_collections, searchSpaceCard_def]
  simp [Bag.searchCard_def, Bag.size_def, initAlgoBag_left]

/-- Any tree automorphism `φ : TreeIsom T T` fixes `T.root` and permutes `{v : V // v ≠ T.root}`,
giving `T.nbIsom ≤ (#V - 1)!`. -/
theorem nbIsom_le_card_sub_one_factorial {V : Type*} [Fintype V] [DecidableEq V]
    (T : RootedTree V) : T.nbIsom ≤ (Fintype.card V - 1).factorial := by
  rw [← card_treeIsom_self_eq_nbIsom T]
  let f : TreeIsom T T → Equiv.Perm {v : V // v ≠ T.root} := fun φ ↦
    { toFun := fun x ↦ ⟨φ x.1, fun h ↦ x.2 (φ.toEquiv.injective (h.trans φ.map_root.symm))⟩
      invFun := fun y ↦ ⟨φ.toEquiv.symm y.1, fun h ↦ y.2 (by
        calc y.1 = φ (φ.toEquiv.symm y.1) := (φ.toEquiv.apply_symm_apply y.1).symm
          _ = φ T.root := congrArg φ h
          _ = T.root := φ.map_root)⟩
      left_inv := fun x ↦ Subtype.ext (φ.toEquiv.left_inv x.1)
      right_inv := fun y ↦ Subtype.ext (φ.toEquiv.right_inv y.1) }
  have hf_inj : Function.Injective f := by
    intro φ₁ φ₂ h
    ext v
    by_cases hv : v = T.root
    · subst hv; exact φ₁.map_root.trans φ₂.map_root.symm
    · exact congrArg Subtype.val (DFunLike.congr_fun h ⟨v, hv⟩)
  have hle := Nat.card_le_card_of_injective f hf_inj
  simp only [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_subtype_compl] at hle
  have hroot : Fintype.card {v : V // v = T.root} = 1 := Fintype.card_subtype_eq T.root
  rw [Nat.card_eq_fintype_card]
  simpa [hroot] using hle

/-- On any rooted tree `T` with `2 ≤ #V`, `N_≡(T) < (#V)!` (`article.tex:824`). -/
theorem nbIsom_lt_card_factorial {V : Type*} [Fintype V] [DecidableEq V] (T : RootedTree V)
    (hV : 2 ≤ Fintype.card V) : T.nbIsom < (Fintype.card V).factorial := by
  have hsub : Fintype.card V = (Fintype.card V - 1) + 1 := by omega
  have hlt : (Fintype.card V - 1).factorial < (Fintype.card V).factorial := by
    conv_rhs => rw [hsub, Nat.factorial_succ]
    nlinarith [Nat.factorial_pos (Fintype.card V - 1)]
  exact lt_of_le_of_lt (nbIsom_le_card_sub_one_factorial T) hlt

end SearchSpaceBounds

/-! ### 2. Base-10 Log-Ratio (`logRatio`, Section 4.2) -/

section LogRatio

variable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]

/-- Base-10 logarithmic search-space ratio `r(B, C) = log_10 (N(B, C) / N_≡(T₁))`. -/
noncomputable def logRatio (T₁ : RootedTree V₁) (bags : List (Bag V₁ V₂))
    (collections : List (Collection V₁ V₂)) : ℝ :=
  Real.logb 10 ((searchSpaceCard bags collections : ℝ) / (T₁.nbIsom : ℝ))

theorem logRatio_def (T₁ : RootedTree V₁) (bags : List (Bag V₁ V₂))
    (collections : List (Collection V₁ V₂)) :
    logRatio T₁ bags collections =
      Real.logb 10 ((searchSpaceCard bags collections : ℝ) / (T₁.nbIsom : ℝ)) := by
  rw [logRatio]

private lemma searchSpaceRatio_real_pos (T₁ : RootedTree V₁) (bags : List (Bag V₁ V₂))
    (collections : List (Collection V₁ V₂)) :
    0 < (searchSpaceCard bags collections : ℝ) / (T₁.nbIsom : ℝ) := by
  have hN : (0 : ℝ) < (searchSpaceCard bags collections : ℝ) := by
    exact_mod_cast searchSpaceCard_pos bags collections
  have hnb : (0 : ℝ) < (T₁.nbIsom : ℝ) := by exact_mod_cast T₁.nbIsom_pos
  exact div_pos hN hnb

/-- `logRatio T₁ bags collections < 0 ↔ searchSpaceCard bags collections < T₁.nbIsom`. -/
theorem logRatio_lt_zero_iff (T₁ : RootedTree V₁) (bags : List (Bag V₁ V₂))
    (collections : List (Collection V₁ V₂)) :
    logRatio T₁ bags collections < 0 ↔ searchSpaceCard bags collections < T₁.nbIsom := by
  rw [logRatio_def, Real.logb]
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hpos := searchSpaceRatio_real_pos T₁ bags collections
  have hnb : (0 : ℝ) < (T₁.nbIsom : ℝ) := by exact_mod_cast T₁.nbIsom_pos
  rw [div_lt_iff₀ hlog10, zero_mul, ← Real.log_one, Real.log_lt_log_iff hpos zero_lt_one,
    div_lt_one hnb]
  exact_mod_cast Iff.rfl

/-- `logRatio T₁ bags collections = 0 ↔ searchSpaceCard bags collections = T₁.nbIsom`. -/
theorem logRatio_eq_zero_iff (T₁ : RootedTree V₁) (bags : List (Bag V₁ V₂))
    (collections : List (Collection V₁ V₂)) :
    logRatio T₁ bags collections = 0 ↔ searchSpaceCard bags collections = T₁.nbIsom := by
  rw [logRatio_def, Real.logb]
  have hlog10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpos := searchSpaceRatio_real_pos T₁ bags collections
  have hnb : (T₁.nbIsom : ℝ) ≠ 0 := by exact_mod_cast T₁.nbIsom_pos.ne'
  rw [div_eq_zero_iff, or_iff_left hlog10, Real.log_eq_zero]
  have hne_neg : (searchSpaceCard bags collections : ℝ) / (T₁.nbIsom : ℝ) ≠ -1 := by linarith
  simp only [hpos.ne', hne_neg, false_or, or_false, div_eq_one_iff_eq hnb]
  exact Nat.cast_inj

/-- `0 < logRatio T₁ bags collections ↔ T₁.nbIsom < searchSpaceCard bags collections`. -/
theorem logRatio_pos_iff (T₁ : RootedTree V₁) (bags : List (Bag V₁ V₂))
    (collections : List (Collection V₁ V₂)) :
    0 < logRatio T₁ bags collections ↔ T₁.nbIsom < searchSpaceCard bags collections := by
  rw [logRatio_def, Real.logb]
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hpos := searchSpaceRatio_real_pos T₁ bags collections
  have hnb : (0 : ℝ) < (T₁.nbIsom : ℝ) := by exact_mod_cast T₁.nbIsom_pos
  rw [div_pos_iff_of_pos_right hlog10, Real.log_pos_iff hpos.le, one_lt_div hnb]
  exact_mod_cast Iff.rfl

/-- Base-10 log-ratio invariance under permuting `bags`. -/
theorem logRatio_perm_bags (T₁ : RootedTree V₁) {bags₁ bags₂ : List (Bag V₁ V₂)}
    (h : bags₁.Perm bags₂) (collections : List (Collection V₁ V₂)) :
    logRatio T₁ bags₁ collections = logRatio T₁ bags₂ collections := by
  rw [logRatio_def, logRatio_def, searchSpaceCard_perm_bags h]

/-- Base-10 log-ratio invariance under permuting `collections`. -/
theorem logRatio_perm_collections (T₁ : RootedTree V₁) (bags : List (Bag V₁ V₂))
    {cols₁ cols₂ : List (Collection V₁ V₂)} (h : cols₁.Perm cols₂) :
    logRatio T₁ bags cols₁ = logRatio T₁ bags cols₂ := by
  rw [logRatio_def, logRatio_def, searchSpaceCard_perm_collections bags h]

/-- Initial log-ratio positivity (`article.tex:824`): when `2 ≤ #V₁`, the initial search-space
cardinality `(#T₁)!` strictly exceeds `N_≡(T₁)`, so `0 < r([initAlgoBag hcard], [])`. -/
theorem logRatio_init_pos {α₁ α₂ : Type*} [Fintype V₂] [DecidableEq α₁]
    (T₁ : LabeledTree V₁ α₁) (hcard : Fintype.card V₁ = Fintype.card V₂)
    (hV : 2 ≤ Fintype.card V₁) :
    let _ : Nonempty V₁ := ⟨T₁.root⟩
    0 < logRatio T₁.toRootedTree (initAlgoState (α₁ := α₁) (α₂ := α₂) hcard).bags
      (initAlgoState (α₁ := α₁) (α₂ := α₂) hcard).collections := by
  let _ : Nonempty V₁ := ⟨T₁.root⟩
  rw [logRatio_pos_iff, searchSpaceCard_initAlgoState]
  exact nbIsom_lt_card_factorial T₁.toRootedTree hV

end LogRatio

/-! ### 3. Operational Collection-Splitting Counterexample (`article.tex:817`) -/

/-- Operational counterexample refuting the unguarded equal-parts collection-splitting ratio at
`article.tex:817`: splitting the single size-`2` block `{0, 1}` in `C : Collection (Fin 2) (Fin 2)`
via `splitChildrenCollection {0} {0} C = some C'` (`p = q = 1`) yields well-formed collections
with `(C.searchCard : ℚ) / (C'.searchCard : ℚ) = 1`, whereas the literal `article.tex:817`
expression evaluates to `2 ≠ 1` and the repaired `p = q` formula evaluates to `1`. -/
theorem splitChildrenCollection_L817_counterexample :
    ∃ C C' : Collection (Fin 2) (Fin 2),
      splitChildrenCollection ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) C = some C' ∧
      C.WellFormed (fun _ : Fin 2 ↦ ()) (fun _ : Fin 2 ↦ ()) ∧
      C'.WellFormed (fun _ : Fin 2 ↦ ()) (fun _ : Fin 2 ↦ ()) ∧
      C.count 2 = 1 ∧ C.count 1 = 0 ∧ C'.count 1 = 2 ∧ C'.count 2 = 0 ∧
      (C.searchCard : ℚ) / (C'.searchCard : ℚ) = 1 ∧
      ((Nat.choose (1 + 1) 1 : ℚ) * (C.count (1 + 1) : ℚ)) /
          (((C.count 1 : ℚ) + 1) * ((C.count 1 : ℚ) + 1)) = 2 ∧
      (C.searchCard : ℚ) / (C'.searchCard : ℚ) ≠
        ((Nat.choose (1 + 1) 1 : ℚ) * (C.count (1 + 1) : ℚ)) /
          (((C.count 1 : ℚ) + 1) * ((C.count 1 : ℚ) + 1)) ∧
      ((Nat.choose (2 * 1) 1 : ℚ) * (C.count (2 * 1) : ℚ)) /
          (((C.count 1 : ℚ) + 1) * ((C.count 1 : ℚ) + 2)) =
        (C.searchCard : ℚ) / (C'.searchCard : ℚ) := by
  let L2 : CollectionLevel (Fin 2) (Fin 2) 2 :=
    ⟨{Finset.univ}, {Finset.univ}, rfl, fun P hP ↦ by rw [Finset.mem_singleton.mp hP]; decide,
      fun Q hQ ↦ by rw [Finset.mem_singleton.mp hQ]; decide⟩
  let L1 : CollectionLevel (Fin 2) (Fin 2) 1 :=
    ⟨{{0}, {1}}, {{0}, {1}}, rfl,
      fun P hP ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl <;> decide,
      fun Q hQ ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with rfl | rfl <;> decide⟩
  let C : Collection (Fin 2) (Fin 2) :=
    ⟨{2}, fun n ↦ if hn : n = 2 then hn ▸ L2 else CollectionLevel.empty n,
      fun n hn ↦ by simp [show n ≠ 2 by simpa using hn]⟩
  let C' : Collection (Fin 2) (Fin 2) :=
    ⟨{1}, fun n ↦ if hn : n = 1 then hn ▸ L1 else CollectionLevel.empty n,
      fun n hn ↦ by simp [show n ≠ 1 by simpa using hn]⟩
  have hCL : C.leftBlocks = {Finset.univ} := by
    rw [Collection.leftBlocks_def]; simp [C, L2]
  have hCR : C.rightBlocks = {Finset.univ} := by
    rw [Collection.rightBlocks_def]; simp [C, L2]
  have hsb : splitBlocks ({0} : Finset (Fin 2)) {Finset.univ} = {{0}, {1}} := by
    rw [splitBlocks_def]; decide
  have hne : splitChildrenCollection ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) C ≠ none := by
    rw [ne_eq, splitChildrenCollection_eq_none_iff, hCL, hCR, hsb]; decide
  obtain ⟨C₀, hC₀⟩ := Option.ne_none_iff_exists'.mp hne
  have hsplit : splitChildrenCollection ({0} : Finset (Fin 2)) ({0} : Finset (Fin 2)) C =
      some C' := by
    suffices C₀ = C' from this ▸ hC₀
    refine Collection.ext ?_ (fun q ↦ CollectionLevel.ext ?_ ?_)
    · rw [splitChildrenCollection_support hC₀, hCL, hCR, hsb]; decide
    · rw [splitChildrenCollection_level_left hC₀ q, hCL, hsb]
      by_cases hq : q = 1
      · subst hq; simp [C', L1]
      · have h0 : (C'.level q).left = ∅ := by simp [C', hq]
        rw [h0, Finset.filter_eq_empty_iff]
        intro P hP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hP
        rcases hP with rfl | rfl <;> simpa using Ne.symm hq
    · rw [splitChildrenCollection_level_right hC₀ q, hCR, hsb]
      by_cases hq : q = 1
      · subst hq; simp [C', L1]
      · have h0 : (C'.level q).right = ∅ := by simp [C', hq]
        rw [h0, Finset.filter_eq_empty_iff]
        intro Q hQ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
        rcases hQ with rfl | rfl <;> simpa using Ne.symm hq
  have hC2 : C.level 2 = L2 := by simp [C]
  have hC'1 : C'.level 1 = L1 := by simp [C']
  have hc2 : C.count 2 = 1 := by rw [Collection.count_def, hC2, CollectionLevel.count_def]; decide
  have hc1 : C.count 1 = 0 := by
    rw [Collection.count_def, show C.level 1 = CollectionLevel.empty 1 by simp [C],
      CollectionLevel.empty_count]
  have hc'1 : C'.count 1 = 2 := by
    rw [Collection.count_def, hC'1, CollectionLevel.count_def]; decide
  have hc'2 : C'.count 2 = 0 := by
    rw [Collection.count_def, show C'.level 2 = CollectionLevel.empty 2 by simp [C'],
      CollectionLevel.empty_count]
  have hC_WL : C.WellLabeled (fun _ : Fin 2 ↦ ()) (fun _ : Fin 2 ↦ ()) :=
    (Collection.wellLabeled_def _ _ C).mpr fun k ↦ (CollectionLevel.wellLabeled_def _ _ _).mpr
      ⟨fun _ _ ↦ ⟨(), fun _ _ ↦ rfl⟩, fun _ _ ↦ ⟨(), fun _ _ ↦ rfl⟩⟩
  have hC_WF : C.WellFormed (fun _ : Fin 2 ↦ ()) (fun _ : Fin 2 ↦ ()) := by
    rw [Collection.wellFormed_def]
    refine ⟨⟨2, by simp [C]⟩, ?_, hC_WL, ?_, ?_⟩
    · intro n hn; simp only [C, Finset.mem_singleton] at hn; subst hn; exact ⟨by decide, by omega⟩
    · rw [hCL, Finset.coe_singleton]; exact Set.pairwise_singleton _ _
    · rw [hCR, Finset.coe_singleton]; exact Set.pairwise_singleton _ _
  have hC'_WF : C'.WellFormed (fun _ : Fin 2 ↦ ()) (fun _ : Fin 2 ↦ ()) :=
    splitChildrenCollection_wellFormed hsplit hC_WF
  have hratio : (C.searchCard : ℚ) / (C'.searchCard : ℚ) = 1 := by
    have h1 : C.searchCard = 2 := by rw [Collection.searchCard_def]; simp [C, hc2]
    have h2 : C'.searchCard = 2 := by rw [Collection.searchCard_def]; simp [C', hc'1]
    rw [h1, h2]; norm_num
  have hlit : ((Nat.choose (1 + 1) 1 : ℚ) * (C.count (1 + 1) : ℚ)) /
      (((C.count 1 : ℚ) + 1) * ((C.count 1 : ℚ) + 1)) = 2 := by
    rw [show 1 + 1 = 2 from rfl, hc2, hc1]; norm_num [Nat.choose]
  have hrep : ((Nat.choose (2 * 1) 1 : ℚ) * (C.count (2 * 1) : ℚ)) /
      (((C.count 1 : ℚ) + 1) * ((C.count 1 : ℚ) + 2)) =
      (C.searchCard : ℚ) / (C'.searchCard : ℚ) := by
    rw [hratio, show 2 * 1 = 2 from rfl, hc2, hc1]; norm_num [Nat.choose]
  exact ⟨C, C', hsplit, hC_WF, hC'_WF, hc2, hc1, hc'1, hc'2, hratio, hlit,
    by rw [hratio, hlit]; norm_num, hrep⟩

/-! ### 4. Unconditional Non-Degenerate Witness Theorems -/

section WitnessTheorems

private def witnessRootedTree2 : RootedTree (Fin 2) :=
  RootedTree.ofParentMap 0 (fun _ ↦ 0) rfl (fun _ ↦ ⟨1, rfl⟩)

private theorem dom_eq_univ_of_fin2_after_depth_rule1
    {α₁ α₂ : Type*} [DecidableEq α₁] [DecidableEq α₂]
    (T₁ : LabeledTree (Fin 2) α₁) (T₂ : LabeledTree (Fin 2) α₂)
    {st : AlgoState (Fin 2) (Fin 2) α₁ α₂}
    (h : runPreprocessing T₁ T₂ rfl = some st) :
    st.nodeBij.dom = Finset.univ := by
  rw [runPreprocessing_def] at h; dsimp only at h
  obtain ⟨st₇, h7, h8⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨st₆, h6, h7⟩ := Option.bind_eq_some_iff.mp h7
  obtain ⟨st₅, h5, h6⟩ := Option.bind_eq_some_iff.mp h6
  obtain ⟨st₄, h4, h5⟩ := Option.bind_eq_some_iff.mp h5
  obtain ⟨st₃, h3, h4⟩ := Option.bind_eq_some_iff.mp h4
  obtain ⟨st₂, h2, h3⟩ := Option.bind_eq_some_iff.mp h3
  obtain ⟨st₁, h1, h2⟩ := Option.bind_eq_some_iff.mp h2
  have hS₁ := applyDepthFilter_structInv (initAlgoState_structInv T₁ T₂ rfl) h1
  have hS₂ := applyRule1Loop_structInv hS₁ h2
  have hcol₁ : st₁.collections = [] :=
    (applyDepthFilter_collections h1).trans (initAlgoState_collections rfl)
  have hcol₂ : st₂.collections = [] := applyRule1Loop_collections_nil h2 hcol₁
  have hB₀ := depthRootBag_mem_applyDepthFilter_init rfl h1
  have hfind_ne : findSingletonBag st₁.bags ≠ none := by
    rw [ne_eq, findSingletonBag_eq_none_iff]; push Not
    exact ⟨_, hB₀, by rw [depthRootBag_left, Finset.card_singleton]⟩
  obtain ⟨B₀, hfind₀⟩ := Option.ne_none_iff_exists'.mp hfind_ne
  have hu₀_mem : Classical.choose B₀.nonempty_left ∈ st₂.nodeBij.dom := by
    rw [applyRule1Loop_def, hfind₀] at h2
    cases hmap : mapNodes T₁ T₂ (Classical.choose B₀.nonempty_left)
        (Classical.choose B₀.nonempty_right) st₁ with
    | none => simp only [hmap] at h2; cases h2
    | some st₁' =>
      simp only [hmap] at h2
      obtain ⟨_, _, ⟨hu₁', _⟩, _, _⟩ := mapNodes_extends hmap
      split_ifs at h2 with hlt
      · exact (applyRule1Loop_nodeBij_extends h2).1 hu₁'
      · cases Option.some.inj h2; exact hu₁'
  have hcard_pos : 0 < st₂.nodeBij.dom.card := Finset.card_pos.mpr ⟨_, hu₀_mem⟩
  have hsdiff_le : (Finset.univ \ st₂.nodeBij.dom : Finset (Fin 2)).card ≤ 1 := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ st₂.nodeBij.dom)
    have huniv : (Finset.univ : Finset (Fin 2)).card = 2 := by simp
    omega
  have hdom₂ : st₂.nodeBij.dom = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]; intro x; by_contra hx
    have hx_un : x ∈ st₂.leftBlocks.biUnion id :=
      hS₂.leftBlocks_biUnion.symm ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    rw [st₂.leftBlocks_biUnion_eq, hcol₂] at hx_un
    simp only [List.foldr_nil, Finset.union_empty, Finset.mem_biUnion, List.mem_toFinset,
      List.mem_map, id_eq] at hx_un
    obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx_un
    have hBsub : B.left ⊆ Finset.univ \ st₂.nodeBij.dom := fun y hy ↦ by
      rw [← hS₂.leftBlocks_biUnion, st₂.leftBlocks_biUnion_eq, Finset.mem_union]
      exact Or.inl (Finset.mem_biUnion.mpr ⟨B.left, List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨B, hB, rfl⟩), hy⟩)
    have hBcard1 : B.left.card = 1 := by
      have h1 := (Finset.card_le_card hBsub).trans hsdiff_le
      have h2 := B.nonempty_left.card_pos
      omega
    exact (findSingletonBag_eq_none_iff.mp (applyRule1Loop_no_singleton hS₁ h2)) B hB hBcard1
  refine Finset.eq_univ_iff_forall.mpr fun x ↦ ?_
  have hx₂ : x ∈ st₂.nodeBij.dom := hdom₂ ▸ Finset.mem_univ x
  have hx₃ : x ∈ st₃.nodeBij.dom := (applyParentSigFilter_nodeBij h3).symm ▸ hx₂
  have hx₄ : x ∈ st₄.nodeBij.dom := (applyRule1Loop_nodeBij_extends h4).1 hx₃
  have hx₅ : x ∈ st₅.nodeBij.dom := (applyAHUFilter_nodeBij h5).symm ▸ hx₄
  have hx₆ : x ∈ st₆.nodeBij.dom := (applyRule1Loop_nodeBij_extends h6).1 hx₅
  have hx₇ : x ∈ st₇.nodeBij.dom := (applyLabelFilter_nodeBij h7).symm ▸ hx₆
  exact (applyDeductionClosure_nodeBij_extends h8).1 hx₇

/-- Unconditional non-degenerate completion witness on `Fin 2`. -/
theorem exists_runPreprocessing_complete_cipherIso :
    ∃ (V₁ V₂ α₁ α₂ : Type) (_ : Fintype V₁) (_ : DecidableEq V₁)
      (_ : Fintype V₂) (_ : DecidableEq V₂) (_ : DecidableEq α₁) (_ : DecidableEq α₂)
      (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
      (hcard : Fintype.card V₁ = Fintype.card V₂) (st : AlgoState V₁ V₂ α₁ α₂),
      2 ≤ Fintype.card V₁ ∧
        runPreprocessing T₁ T₂ hcard = some st ∧
        st.nodeBij.dom = Finset.univ ∧
        CipherIso T₁ T₂ := by
  let T₁ : LabeledTree (Fin 2) Latin3 := ⟨witnessRootedTree2, fun | 0 => .A | 1 => .B⟩
  let T₂ : LabeledTree (Fin 2) Greek3 := ⟨witnessRootedTree2, fun | 0 => .α | 1 => .β⟩
  have hcip : IsTreeCiphering T₁ T₂ (TreeIsom.refl witnessRootedTree2) :=
    isTreeCiphering_iff_label_eq_iff.mpr fun u v ↦ by
      fin_cases u <;> fin_cases v <;> simp [T₁, T₂, TreeIsom.refl_apply]
  have hiso : CipherIso T₁ T₂ := (cipherIso_def T₁ T₂).mpr
    ⟨⟨TreeIsom.refl witnessRootedTree2, hcip⟩⟩
  have hne : runPreprocessing T₁ T₂ rfl ≠ none :=
    fun hnone ↦ not_cipherIso_of_runPreprocessing_eq_none T₁ T₂ rfl hnone hiso
  obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.mp hne
  exact ⟨Fin 2, Fin 2, Latin3, Greek3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, T₁, T₂, rfl, st, by decide, hst,
    dom_eq_univ_of_fin2_after_depth_rule1 T₁ T₂ hst, hiso⟩

/-- Unconditional non-degenerate refutation witness on `Fin 2`. -/
theorem exists_runPreprocessing_none_not_cipherIso :
    ∃ (V₁ V₂ α₁ α₂ : Type) (_ : Fintype V₁) (_ : DecidableEq V₁)
      (_ : Fintype V₂) (_ : DecidableEq V₂) (_ : DecidableEq α₁) (_ : DecidableEq α₂)
      (T₁ : LabeledTree V₁ α₁) (T₂ : LabeledTree V₂ α₂)
      (hcard : Fintype.card V₁ = Fintype.card V₂),
      2 ≤ Fintype.card V₁ ∧
        ¬CipherIso T₁ T₂ ∧
        runPreprocessing T₁ T₂ hcard = none := by
  let T₁ : LabeledTree (Fin 2) Latin3 := ⟨witnessRootedTree2, fun _ ↦ .A⟩
  let T₂ : LabeledTree (Fin 2) Greek3 := ⟨witnessRootedTree2, fun | 0 => .α | 1 => .β⟩
  have hnot : ¬CipherIso T₁ T₂ := by
    intro hiso
    obtain ⟨φ⟩ := (cipherIso_def T₁ T₂).mp hiso
    have hiff := (isTreeCiphering_iff_label_eq_iff.mp φ.isTreeCiphering 0 1).mp rfl
    have hne : φ 0 ≠ φ 1 := φ.toTreeIsom.toEquiv.injective.ne (by decide)
    have h0 : φ 0 = 0 ∨ φ 0 = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
    have h1 : φ 1 = 0 ∨ φ 1 = 1 := by rw [Fin.ext_iff, Fin.ext_iff]; omega
    change T₂.label (φ 0) = T₂.label (φ 1) at hiff
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact hne (h0.trans h1.symm)
    · rw [h0, h1] at hiff; cases hiff
    · rw [h0, h1] at hiff; cases hiff
    · exact hne (h0.trans h1.symm)
  refine ⟨Fin 2, Fin 2, Latin3, Greek3, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, T₁, T₂, rfl, by decide, hnot, ?_⟩
  by_contra hne
  obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.mp hne
  exact hnot (cipherIso_of_runPreprocessing_eq_some_complete T₁ T₂ rfl hst
    (dom_eq_univ_of_fin2_after_depth_rule1 T₁ T₂ hst))

end WitnessTheorems

end Papers.arxiv_2105_05685
