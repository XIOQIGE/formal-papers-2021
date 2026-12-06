module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge L. Arocha, Jorge Fernández-Hidalgo,
   "Reconstructing triangulations of 3-manifolds from their intersection matrix",
   arXiv:2102.13230, https://arxiv.org/abs/2102.13230. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_13230.Shells2D

/-!
# Shell Lifting and Classification of Lifted 3-Dimensional Shells

Formalizes the coning/lifting construction (Definition 3.4) and the classification of lifted
$3$-lineal and $3$-cyclic shells from Section 3 of Arocha and Fernández-Hidalgo (`arXiv:2102.13230`,
`shells.tex`):
- Preservation of `IsLinealShellFacets`, `IsCyclicShellFacets`, and `SpansShell` under coning
  (`liftFacets`), together with verification that `facets3LW` and `facets3CW` are $3$-lineal and
  $3$-cyclic shell facet sequences (`isLinealShellFacets_liftFacets`,
  `isCyclicShellFacets_liftFacets`, `isLinealShellFacets_facets3LW`,
  `isCyclicShellFacets_facets3CW`, `spansShell_liftFacets_of_spansShell`).
- Lifting of $3$-shells whose facets share a common vertex $\alpha$
  (`exists_lift_of_common_vertex_lineal`, `exists_lift_of_common_vertex_cyclic`).
- Classification of lifted $3$-lineal shells (`classification_lifted_threeLinealShell`) and lifted
  $3$-cyclic shells (`classification_lifted_threeCyclicShell`,
  `classification_lifted_threeCyclicShell_of_four_le`), together with the lifted $k = 3$ $3$-page
  book counterexample (`lift_book2D_not_classification`).

## Source correspondence & errata

- `shells.tex` (Section 3, Definition 3.4, Theorems 3.5–3.6 lifts).
- Source discrepancies: `liftFacets book2D` falsifies the unguarded lifted $3$-cyclic shell
  classification
  at $k = 3$; repaired via `hno_book` (`classification_lifted_threeCyclicShell`) and unconditionally
  for $k \ge 4$ (`classification_lifted_threeCyclicShell_of_four_le`). See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2102_13230

open Finset PreAbstractSimplicialComplex AbstractSimplicialComplex
  PaperLib.PreAbstractSimplicialComplex

/-! ### 1. Shell lifting and common-vertex characterization (Definition 3.4) -/

section Lifting

private def equivLiftTop (n : ℕ) : Option (Fin n) ≃ Fin (n + 1) where
  toFun | none => ⟨n, by omega⟩ | some r => ⟨r.1, by omega⟩
  invFun y := if hy : y.1 < n then some ⟨y.1, hy⟩ else none
  left_inv x := by cases x <;> simp
  right_inv y := by
    by_cases hy : y.1 < n
    · simp [hy]
    · ext; simp only [dite_eq_right_iff.mpr fun h ↦ absurd h hy]; have := y.2; omega

private lemma mem_image_equivLiftTop {n : ℕ} (S : Finset (Fin n)) (y : Fin (n + 1)) :
    y ∈ (insert none (S.image Option.some)).image (equivLiftTop n) ↔
      y.1 = n ∨ ∃ r ∈ S, r.1 = y.1 := by
  rw [Finset.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩; cases x with
    | none => exact Or.inl rfl
    | some r =>
      simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq,
        exists_eq_right, false_or] at hx
      exact Or.inr ⟨r, hx, rfl⟩
  · rintro (hy | ⟨r, hr, hry⟩)
    · exact ⟨none, Finset.mem_insert_self _ _, Fin.ext hy.symm⟩
    · exact ⟨some r, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hr), Fin.ext hry⟩

private lemma image_lift_facets2LW (k : ℕ) :
    (fun i ↦ (liftFacets (facets2LW k) i).image (equivLiftTop (k + 2))) = facets3LW k := by
  funext i; ext y; rw [liftFacets_apply, mem_image_equivLiftTop]
  simp only [facets2LW_apply, facets3LW_apply, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  refine ⟨?_, ?_⟩
  · rintro (hy | ⟨r, (hr | hr | hr), hry⟩) <;> omega
  · rintro (hy | hy | hy | hy)
    · exact Or.inr ⟨⟨i.1, by omega⟩, Or.inl rfl, hy.symm⟩
    · exact Or.inr ⟨⟨i.1 + 1, by omega⟩, Or.inr (Or.inl rfl), hy.symm⟩
    · exact Or.inr ⟨⟨k + 1, by omega⟩, Or.inr (Or.inr rfl), hy.symm⟩
    · exact Or.inl hy

private lemma image_lift_facets2CW {k : ℕ} (hk : 0 < k) :
    (fun i ↦ (liftFacets (facets2CW k) i).image (equivLiftTop (k + 1))) = facets3CW k := by
  funext i; ext y; rw [liftFacets_apply, mem_image_equivLiftTop]
  simp only [facets2CW_apply hk, facets3CW_apply hk, Finset.mem_insert, Finset.mem_singleton,
    Fin.ext_iff]
  have hmod := Nat.mod_lt (i.1 + 1) hk; refine ⟨?_, ?_⟩
  · rintro (hy | ⟨r, (hr | hr | hr), hry⟩) <;> omega
  · rintro (hy | hy | hy | hy)
    · exact Or.inr ⟨⟨i.1, by omega⟩, Or.inl rfl, hy.symm⟩
    · exact Or.inr ⟨⟨(i.1 + 1) % k, by omega⟩, Or.inr (Or.inl rfl), hy.symm⟩
    · exact Or.inr ⟨⟨k, by omega⟩, Or.inr (Or.inr rfl), hy.symm⟩
    · exact Or.inl hy

private lemma card_lift_single {V : Type*} [DecidableEq V] (S : Finset V) :
    (insert (none : Option V) (S.image Option.some)).card = S.card + 1 := by
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ (Option.some_injective V)]

private lemma inter_lift_single {V : Type*} [DecidableEq V] (S T : Finset V) :
    insert (none : Option V) (S.image Option.some) ∩
      insert (none : Option V) (T.image Option.some) =
      insert (none : Option V) ((S ∩ T).image Option.some) := by
  ext x; cases x <;> simp

private lemma lift_single_injective {V : Type*} [DecidableEq V] {S T : Finset V}
    (h : insert (none : Option V) (S.image Option.some) =
      insert (none : Option V) (T.image Option.some)) : S = T := by
  ext v; have hv : (some v : Option V) ∈ insert none (S.image Option.some) ↔
    (some v : Option V) ∈ insert none (T.image Option.some) := by rw [h]
  simpa using hv

/-- Lifting a $2$-lineal shell facet sequence produces a $3$-lineal shell facet sequence. -/
theorem isLinealShellFacets_liftFacets {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsLinealShellFacets 2 k H) :
    IsLinealShellFacets 3 k (liftFacets H) := by
  rcases isLinealShellFacets_iff.mp hH with ⟨_, hk, hinj, hcard, hinter⟩
  refine isLinealShellFacets_iff.mpr
    ⟨by omega, hk, fun i j hij ↦ hinj (lift_single_injective hij),
      fun i ↦ by rw [liftFacets_apply, card_lift_single, hcard i], fun i j hij ↦ ?_⟩
  rw [liftFacets_apply, liftFacets_apply, inter_lift_single, card_lift_single, hinter i j hij]
  split_ifs <;> rfl

/-- Lifting a $2$-cyclic shell facet sequence produces a $3$-cyclic shell facet sequence. -/
theorem isCyclicShellFacets_liftFacets {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsCyclicShellFacets 2 k H) :
    IsCyclicShellFacets 3 k (liftFacets H) := by
  rcases isCyclicShellFacets_iff.mp hH with ⟨_, hk, hinj, hcard, hinter⟩
  refine isCyclicShellFacets_iff.mpr
    ⟨by omega, hk, fun i j hij ↦ hinj (lift_single_injective hij),
      fun i ↦ by rw [liftFacets_apply, card_lift_single, hcard i], fun i j hij ↦ ?_⟩
  rw [liftFacets_apply, liftFacets_apply, inter_lift_single, card_lift_single, hinter i j hij]
  split_ifs <;> rfl

/-- `facets3LW k` is a $3$-lineal shell facet sequence for every $k \ge 2$. -/
theorem isLinealShellFacets_facets3LW {k : ℕ} (hk : 2 ≤ k) :
    IsLinealShellFacets 3 k (facets3LW k) :=
  image_lift_facets2LW k ▸
    isLinealShellFacets_map_equiv
      (isLinealShellFacets_liftFacets (isLinealShellFacets_facets2LW hk))
      (equivLiftTop (k + 2))

/-- `facets3CW k` is a $3$-cyclic shell facet sequence for every $k \ge 3$. -/
theorem isCyclicShellFacets_facets3CW {k : ℕ} (hk : 3 ≤ k) :
    IsCyclicShellFacets 3 k (facets3CW k) := by
  have hk0 : 0 < k := by omega
  exact image_lift_facets2CW hk0 ▸
    isCyclicShellFacets_map_equiv
      (isCyclicShellFacets_liftFacets (isCyclicShellFacets_facets2CW hk))
      (equivLiftTop (k + 1))

private def optionCore {V : Type*} [DecidableEq V] (ρ : Finset (Option V)) : Finset V :=
  ρ.biUnion Option.toFinset

private lemma mem_optionCore_iff {V : Type*} [DecidableEq V] {ρ : Finset (Option V)} {v : V} :
    v ∈ optionCore ρ ↔ some v ∈ ρ := by
  simp only [optionCore, Finset.mem_biUnion]
  exact ⟨fun ⟨x, hx, hv⟩ ↦ by cases x <;> simp_all, fun h ↦ ⟨some v, h, by simp⟩⟩

private lemma subset_lift_iff {V : Type*} [DecidableEq V] {ρ : Finset (Option V)} {S : Finset V} :
    ρ ⊆ insert none (S.image Option.some) ↔ optionCore ρ ⊆ S := by
  refine ⟨fun hsub v hv ↦ by simpa using hsub (mem_optionCore_iff.mp hv), fun hsub x hx ↦ ?_⟩
  cases x with
  | none => exact Finset.mem_insert_self none _
  | some v =>
    simp only [Finset.mem_insert, reduceCtorEq, Finset.mem_image, Option.some.injEq,
      exists_eq_right, false_or] at hx ⊢
    exact hsub (mem_optionCore_iff.mpr hx)

private lemma optionCore_image_optionCongr {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (ρ : Finset (Option V)) :
    optionCore (ρ.image e.optionCongr) = (optionCore ρ).image e := by
  ext w; simp only [mem_optionCore_iff, Finset.mem_image]
  refine ⟨fun ⟨x, hx, hxw⟩ ↦ ?_, fun ⟨v, hv, hvw⟩ ↦ ⟨some v, hv, by simp [hvw]⟩⟩
  cases x with
  | none => simp at hxw
  | some v =>
    simp only [Equiv.optionCongr_apply, Option.map_some, Option.some.injEq] at hxw
    exact ⟨v, hx, hxw⟩

private lemma mem_singleton_lift_iff {V : Type*} [DecidableEq V] {k : ℕ}
    (hk : 0 < k) (H : Fin k → Finset V) (x : Option V) :
    ({x} : Finset (Option V)) ∈ ofFacetFinset (Finset.univ.image (liftFacets H)) ↔
      x = none ∨ ∃ v : V, x = some v ∧
        ({v} : Finset V) ∈ ofFacetFinset (Finset.univ.image H) := by
  cases x with
  | none =>
    simp only [mem_ofFacetFinset_iff, Finset.singleton_nonempty, true_and, Finset.mem_image,
      Finset.mem_univ, exists_exists_eq_and, liftFacets_apply, Finset.singleton_subset_iff,
      Finset.mem_insert, true_or, iff_true, reduceCtorEq, false_and, exists_false, or_false]
    exact ⟨⟨0, hk⟩, trivial⟩
  | some v =>
    simp only [mem_ofFacetFinset_iff, Finset.singleton_nonempty, true_and, Finset.mem_image,
      Finset.mem_univ, exists_exists_eq_and, liftFacets_apply, Finset.singleton_subset_iff,
      Finset.mem_insert, reduceCtorEq, Option.some.injEq, exists_eq_right, false_or]
    exact ⟨fun h ↦ ⟨v, rfl, h⟩, fun ⟨_, heq, h⟩ ↦ heq ▸ h⟩

private def equivActLift {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (H : Fin k → Finset V) :
    {x : Option V // ({x} : Finset (Option V)) ∈
        ofFacetFinset (Finset.univ.image (liftFacets H))} ≃
      Option {v : V // ({v} : Finset V) ∈ ofFacetFinset (Finset.univ.image H)} where
  toFun x := match hx : x.1 with
    | none => none
    | some v => some ⟨v, by
        rcases (mem_singleton_lift_iff hk H x.1).mp x.2 with h | ⟨u, hu, huH⟩
        · rw [hx] at h; cases h
        · rw [hx, Option.some.injEq] at hu; exact hu ▸ huH⟩
  invFun
    | none => ⟨none, (mem_singleton_lift_iff hk H none).mpr (Or.inl rfl)⟩
    | some u => ⟨some u.1, (mem_singleton_lift_iff hk H (some u.1)).mpr (Or.inr ⟨u.1, rfl, u.2⟩)⟩
  left_inv x := by rcases x with ⟨_ | v, hx⟩ <;> rfl
  right_inv y := by cases y <;> rfl

private def actCore {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k) (H : Fin k → Finset V)
    (σ : Finset {x : Option V // ({x} : Finset (Option V)) ∈
      ofFacetFinset (Finset.univ.image (liftFacets H))}) :
    Finset {v : V // ({v} : Finset V) ∈ ofFacetFinset (Finset.univ.image H)} :=
  σ.biUnion fun x ↦ (equivActLift hk H x).toFinset

private lemma actCore_map_val {V : Type*} [DecidableEq V] {k : ℕ} (hk : 0 < k)
    (H : Fin k → Finset V)
    (σ : Finset {x : Option V // ({x} : Finset (Option V)) ∈
      ofFacetFinset (Finset.univ.image (liftFacets H))}) :
    (actCore hk H σ).map (Function.Embedding.subtype _) =
      optionCore (σ.map (Function.Embedding.subtype _)) := by
  ext v
  simp only [Finset.mem_map, Function.Embedding.coe_subtype, actCore, Finset.mem_biUnion,
    mem_optionCore_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨⟨⟨_ | v', hx_act⟩, hxσ, hxu⟩, rfl⟩⟩
    · simp [equivActLift] at hxu
    · simp only [equivActLift, Equiv.coe_fn_mk, Option.mem_toFinset, Option.mem_def,
        Option.some.injEq] at hxu
      subst hxu; exact ⟨⟨some v', hx_act⟩, hxσ, rfl⟩
  · rintro ⟨⟨x, hx_act⟩, hxσ, hxv⟩
    cases x with
    | none => cases hxv
    | some v' =>
      obtain rfl : v' = v := Option.some.inj hxv
      have hv_act : ({v'} : Finset V) ∈ ofFacetFinset (Finset.univ.image H) := by
        rcases (mem_singleton_lift_iff hk H (some v')).mp hx_act with h | ⟨u, hu, huH⟩
        · cases h
        · rw [Option.some.inj hu]; exact huH
      exact ⟨⟨v', hv_act⟩, ⟨⟨some v', hx_act⟩, hxσ, by simp [equivActLift]⟩, rfl⟩

/-- Shell equivalence between nonempty facet families lifts to their coned facet families. -/
theorem spansShell_liftFacets_of_spansShell {V W : Type*} [DecidableEq V] [DecidableEq W]
    {k m : ℕ} {H : Fin k → Finset V} {M : Fin m → Finset W}
    (hk : 0 < k) (hm : 0 < m) (h : SpansShell H M) :
    SpansShell (liftFacets H) (liftFacets M) := by
  obtain ⟨e⟩ := spansShell_iff.mp h
  let E := (equivActLift hk H).trans (e.toEquiv.optionCongr.trans (equivActLift hm M).symm)
  refine spansShell_iff.mpr ⟨⟨E, fun σ ↦ ?_⟩⟩
  have hcore_map :
      actCore hm M (σ.map E.toEmbedding) = (actCore hk H σ).map e.toEquiv.toEmbedding := by
    ext u
    simp only [actCore, Finset.mem_biUnion, Finset.mem_map, Equiv.coe_toEmbedding,
      E, Equiv.trans_apply, Equiv.optionCongr_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨x, hxσ, rfl⟩, hu⟩
      rw [Equiv.apply_symm_apply] at hu
      cases hax : equivActLift hk H x with
      | none => simp [hax] at hu
      | some a =>
        simp only [hax, Option.map_some, Option.mem_toFinset, Option.mem_def,
          Option.some.injEq] at hu
        exact ⟨a, ⟨x, hxσ, by simp [hax]⟩, hu⟩
    · rintro ⟨a, ⟨x, hxσ, hxa⟩, rfl⟩
      refine ⟨E x, ⟨x, hxσ, rfl⟩, ?_⟩
      have hx_eq : equivActLift hk H x = some a := Option.mem_toFinset.mp hxa
      simp only [E, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.optionCongr_apply,
        hx_eq, Option.map_some, Option.mem_toFinset, Option.mem_def]
  rw [mem_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex,
    mem_activeComplex_iff, mem_activeComplex_iff, mem_ofFacetFinset_iff, mem_ofFacetFinset_iff]
  simp only [Finset.map_nonempty, Finset.mem_image, Finset.mem_univ, true_and,
    exists_exists_eq_and, liftFacets_apply, subset_lift_iff]
  rw [← actCore_map_val hm M, ← actCore_map_val hk H, hcore_map]
  by_cases hcore : (actCore hk H σ).Nonempty
  · have hiff := e.image_mem_iff (actCore hk H σ)
    rw [mem_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex,
      mem_activeComplex_iff, mem_activeComplex_iff, mem_ofFacetFinset_iff,
      mem_ofFacetFinset_iff] at hiff
    simp only [Finset.map_nonempty, Finset.mem_image, Finset.mem_univ, true_and,
      exists_exists_eq_and, hcore, hcore.image _, true_and, ← SimplicialEquiv.coe_toEquiv] at hiff
    rw [Finset.map_eq_image (f := e.toEquiv.toEmbedding)]
    exact and_congr_right fun _ ↦ hiff
  · rw [Finset.not_nonempty_iff_eq_empty] at hcore
    simp only [hcore, Finset.map_empty, Finset.empty_subset]
    exact and_congr_right fun _ ↦
      ⟨fun _ ↦ ⟨⟨0, hk⟩, trivial⟩, fun _ ↦ ⟨⟨0, hm⟩, trivial⟩⟩

private def equivOptionSubtypeNe {V : Type*} [DecidableEq V] (α : V) :
    V ≃ Option {v : V // v ≠ α} where
  toFun v := if hv : v = α then none else some ⟨v, hv⟩
  invFun x := Option.elim x α Subtype.val
  left_inv v := by by_cases hv : v = α <;> simp [hv]
  right_inv x := by cases x with | none => simp | some u => simp [u.2]

private lemma image_equivOptionSubtypeNe {V : Type*} [DecidableEq V] {α : V} {S : Finset V}
    (hα : α ∈ S) :
    S.image (equivOptionSubtypeNe α) = insert none ((S.subtype (· ≠ α)).image Option.some) := by
  ext x; cases x with
  | none =>
    simp only [Finset.mem_image, equivOptionSubtypeNe, Equiv.coe_fn_mk, dite_eq_left_iff,
      reduceCtorEq, imp_false, not_not, exists_eq_right, Finset.mem_insert, true_or, iff_true]
    exact hα
  | some u =>
    simp only [Finset.mem_image, equivOptionSubtypeNe, Equiv.coe_fn_mk, Finset.mem_insert,
      reduceCtorEq, Finset.mem_subtype, false_or]
    refine ⟨fun ⟨v, hvS, hvu⟩ ↦ ?_, fun ⟨a, haS, hau⟩ ↦ ⟨a.1, haS, by simp [a.2, hau]⟩⟩
    by_cases hva : v = α
    · simp [hva] at hvu
    · simp only [hva, ↓reduceDIte, Option.some.injEq] at hvu
      exact ⟨⟨v, hva⟩, hvS, by simp [hvu]⟩

private lemma unlift_shell_data {V : Type*} [DecidableEq V] {k : ℕ}
    {H' : Fin k → Finset V} (hinj : Function.Injective (liftFacets H'))
    (hcard : ∀ i, (liftFacets H' i).card = 4) :
    Function.Injective H' ∧ ∀ i, (H' i).card = 3 := by
  refine ⟨fun i j hij ↦ hinj (by rw [liftFacets_apply, liftFacets_apply, hij]), fun i ↦ ?_⟩
  have hc := hcard i; rw [liftFacets_apply, card_lift_single] at hc; omega

/-- A $3$-lineal shell whose facets share a common vertex $\alpha$ is isomorphic to the lift of the
$2$-lineal shell obtained by deleting $\alpha$. -/
theorem exists_lift_of_common_vertex_lineal {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsLinealShellFacets 3 k H)
    {α : V} (hα : ∀ i : Fin k, α ∈ H i) :
    IsLinealShellFacets 2 k (fun i ↦ (H i).subtype (· ≠ α)) ∧
      SpansShell H (liftFacets (fun i ↦ (H i).subtype (· ≠ α))) := by
  set H' : Fin k → Finset {v : V // v ≠ α} := fun i ↦ (H i).subtype (· ≠ α)
  have hlift : liftFacets H' = fun i ↦ (H i).image (equivOptionSubtypeNe α) := by
    funext i; rw [liftFacets_apply, image_equivOptionSubtypeNe (hα i)]
  rcases hlift ▸ isLinealShellFacets_map_equiv hH (equivOptionSubtypeNe α) with
    hmap
  rcases isLinealShellFacets_iff.mp hmap with ⟨_, hk, hinj, hcard, hinter⟩
  obtain ⟨hinj', hcard'⟩ := unlift_shell_data hinj hcard
  refine ⟨isLinealShellFacets_iff.mpr ⟨le_rfl, hk, hinj', hcard', fun i j hij ↦ ?_⟩,
    hlift ▸ spansShell_map_equiv H (equivOptionSubtypeNe α)⟩
  have hc := hinter i j hij
  rw [liftFacets_apply, liftFacets_apply, inter_lift_single, card_lift_single] at hc
  split_ifs at hc ⊢ <;> omega

/-- A $3$-cyclic shell whose facets share a common vertex $\alpha$ is isomorphic to the lift of the
$2$-cyclic shell obtained by deleting $\alpha$. -/
theorem exists_lift_of_common_vertex_cyclic {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsCyclicShellFacets 3 k H)
    {α : V} (hα : ∀ i : Fin k, α ∈ H i) :
    IsCyclicShellFacets 2 k (fun i ↦ (H i).subtype (· ≠ α)) ∧
      SpansShell H (liftFacets (fun i ↦ (H i).subtype (· ≠ α))) := by
  set H' : Fin k → Finset {v : V // v ≠ α} := fun i ↦ (H i).subtype (· ≠ α)
  have hlift : liftFacets H' = fun i ↦ (H i).image (equivOptionSubtypeNe α) := by
    funext i; rw [liftFacets_apply, image_equivOptionSubtypeNe (hα i)]
  rcases hlift ▸ isCyclicShellFacets_map_equiv hH (equivOptionSubtypeNe α) with
    hmap
  rcases isCyclicShellFacets_iff.mp hmap with ⟨_, hk, hinj, hcard, hinter⟩
  obtain ⟨hinj', hcard'⟩ := unlift_shell_data hinj hcard
  refine ⟨isCyclicShellFacets_iff.mpr ⟨le_rfl, hk, hinj', hcard', fun i j hij ↦ ?_⟩,
    hlift ▸ spansShell_map_equiv H (equivOptionSubtypeNe α)⟩
  have hc := hinter i j hij
  rw [liftFacets_apply, liftFacets_apply, inter_lift_single, card_lift_single] at hc
  split_ifs at hc ⊢ <;> omega

end Lifting

/-! ### 2. Classification of lifted 3-lineal and 3-cyclic shells -/

section ClassificationLifted3D

private theorem spansShell_lift_facets2LW (k : ℕ) :
    SpansShell (liftFacets (facets2LW k)) (facets3LW k) :=
  image_lift_facets2LW k ▸
    spansShell_map_equiv (liftFacets (facets2LW k)) (equivLiftTop (k + 2))

private theorem spansShell_lift_facets2CW {k : ℕ} (hk : 0 < k) :
    SpansShell (liftFacets (facets2CW k)) (facets3CW k) :=
  image_lift_facets2CW hk ▸
    spansShell_map_equiv (liftFacets (facets2CW k)) (equivLiftTop (k + 1))

private lemma spansShell_of_lift_twoLineal {V : Type*} [DecidableEq V] {k : ℕ} (hk0 : 0 < k)
    {H : Fin k → Finset V} {α : V} {H' : Fin k → Finset {v : V // v ≠ α}}
    (hlift : SpansShell H (liftFacets H'))
    (h2 : SpansShell H' (facets2LW k) ∨ SpansShell H' facetsLE4 ∨
      SpansShell H' facetsLE5 ∨ SpansShell H' facetsLE6) :
    SpansShell H (facets3LW k) ∨ SpansShell H facets3LE4 ∨
      SpansShell H facets3LE5 ∨ SpansShell H facets3LE6 := by
  rcases h2 with h1 | h2 | h3 | h4
  · exact Or.inl (spansShell_trans hlift
      (spansShell_trans (spansShell_liftFacets_of_spansShell hk0 (by omega) h1)
        (spansShell_lift_facets2LW k)))
  · exact Or.inr (Or.inl (spansShell_trans hlift
      (spansShell_liftFacets_of_spansShell hk0 (by decide) h2)))
  · exact Or.inr (Or.inr (Or.inl (spansShell_trans hlift
      (spansShell_liftFacets_of_spansShell hk0 (by decide) h3))))
  · exact Or.inr (Or.inr (Or.inr (spansShell_trans hlift
      (spansShell_liftFacets_of_spansShell hk0 (by decide) h4))))

private lemma spansShell_of_lift_twoCyclic {V : Type*} [DecidableEq V] {k : ℕ} (hk0 : 0 < k)
    {H : Fin k → Finset V} {α : V} {H' : Fin k → Finset {v : V // v ≠ α}}
    (hlift : SpansShell H (liftFacets H'))
    (h2 : SpansShell H' (facets2CW k) ∨ SpansShell H' facetsCE5 ∨ SpansShell H' facetsCE6) :
    SpansShell H (facets3CW k) ∨ SpansShell H facets3CE5 ∨ SpansShell H facets3CE6 := by
  rcases h2 with h1 | h2 | h3
  · exact Or.inl (spansShell_trans hlift
      (spansShell_trans (spansShell_liftFacets_of_spansShell hk0 hk0 h1)
        (spansShell_lift_facets2CW hk0)))
  · exact Or.inr (Or.inl (spansShell_trans hlift
      (spansShell_liftFacets_of_spansShell hk0 (by decide) h2)))
  · exact Or.inr (Or.inr (spansShell_trans hlift
      (spansShell_liftFacets_of_spansShell hk0 (by decide) h3)))

/-- Classification of lifted $3$-lineal shells: every $3$-lineal shell whose facets share a common
vertex $\alpha$ is isomorphic to $3LW_k$, $3LE_4$, $3LE_5$, or $3LE_6$. -/
theorem classification_lifted_threeLinealShell {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsLinealShellFacets 3 k H)
    (hα : ∃ α : V, ∀ i : Fin k, α ∈ H i) :
    SpansShell H (facets3LW k) ∨ SpansShell H facets3LE4 ∨
      SpansShell H facets3LE5 ∨ SpansShell H facets3LE6 := by
  obtain ⟨α, hα⟩ := hα
  obtain ⟨hH'2, hlift⟩ := exists_lift_of_common_vertex_lineal hH hα
  exact spansShell_of_lift_twoLineal (by have := (isLinealShellFacets_iff.mp hH).2.1; omega) hlift
    (classification_twoLinealShell hH'2)

/-- Classification of lifted $3$-cyclic shells: every $3$-cyclic shell whose facets share a common
vertex $\alpha$ (and without a $3$-page book triangle when $k = 3$) is isomorphic to $3CW_k$,
$3CE_5$, or $3CE_6$. -/
theorem classification_lifted_threeCyclicShell {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsCyclicShellFacets 3 k H)
    (hno_book : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l → (H i ∩ H j ∩ H l).card ≤ 2)
    (hα : ∃ α : V, ∀ i : Fin k, α ∈ H i) :
    SpansShell H (facets3CW k) ∨ SpansShell H facets3CE5 ∨ SpansShell H facets3CE6 := by
  obtain ⟨α, hα⟩ := hα
  obtain ⟨hH'2, hlift⟩ := exists_lift_of_common_vertex_cyclic hH hα
  have hno_book' : ∀ i j l : Fin k, i ≠ j → j ≠ l → i ≠ l →
      ((H i).subtype (· ≠ α) ∩ (H j).subtype (· ≠ α) ∩ (H l).subtype (· ≠ α)).card ≤ 1 := by
    intro i j l hij hjl hil
    set S' := (H i).subtype (· ≠ α) ∩ (H j).subtype (· ≠ α) ∩ (H l).subtype (· ≠ α)
    have hcard_eq : (insert α (S'.image Subtype.val)).card ≤ (H i ∩ H j ∩ H l).card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_inter, Finset.mem_subtype,
        S'] at hx ⊢
      rcases hx with rfl | ⟨u, ⟨⟨hi, hj⟩, hl⟩, rfl⟩
      · exact ⟨⟨hα i, hα j⟩, hα l⟩
      · exact ⟨⟨hi, hj⟩, hl⟩
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ Subtype.val_injective] at hcard_eq
    have hb := hno_book i j l hij hjl hil; omega
  exact spansShell_of_lift_twoCyclic (by have := (isCyclicShellFacets_iff.mp hH).2.1; omega) hlift
    (classification_twoCyclicShell hH'2 hno_book')

/-- For $k \ge 4$, every $3$-cyclic shell whose facets share a common vertex $\alpha$ is
isomorphic to $3CW_k$, $3CE_5$, or $3CE_6$ with no extra hypothesis. -/
theorem classification_lifted_threeCyclicShell_of_four_le {V : Type*} [DecidableEq V] {k : ℕ}
    {H : Fin k → Finset V} (hH : IsCyclicShellFacets 3 k H) (hk : 4 ≤ k)
    (hα : ∃ α : V, ∀ i : Fin k, α ∈ H i) :
    SpansShell H (facets3CW k) ∨ SpansShell H facets3CE5 ∨ SpansShell H facets3CE6 := by
  obtain ⟨α, hα⟩ := hα
  obtain ⟨hH'2, hlift⟩ := exists_lift_of_common_vertex_cyclic hH hα
  exact spansShell_of_lift_twoCyclic (by omega) hlift
    (classification_twoCyclicShell_of_four_le hH'2 hk)

/-- The lifted $2$-cyclic $3$-page book `liftFacets book2D` satisfies `IsCyclicShellFacets 3 3`
and covers `Option (Fin 5)`. -/
theorem isCyclicShellFacets_lift_book2D : IsCyclicShellFacets 3 3 (liftFacets book2D) :=
  isCyclicShellFacets_liftFacets isCyclicShellFacets_book2D

/-- `liftFacets book2D` covers every vertex of `Option (Fin 5)`. -/
theorem lift_book2D_covers : ∀ x : Option (Fin 5), ∃ i : Fin 3, x ∈ liftFacets book2D i := by
  rintro (_ | v)
  · exact ⟨0, by simp [liftFacets_apply]⟩
  · obtain ⟨i, hi⟩ := book2D_covers v
    exact ⟨i, by simp [liftFacets_apply, hi]⟩

/-- Lifted $k = 3$ $3$-page book counterexample showing `hno_book` is sharp for lifted $3$-cyclic
shells: `liftFacets book2D` is not isomorphic to $3CW_3$, $3CE_5$, or $3CE_6$. -/
theorem lift_book2D_not_classification :
    ¬ (SpansShell (liftFacets book2D) (facets3CW 3) ∨
      SpansShell (liftFacets book2D) facets3CE5 ∨
      SpansShell (liftFacets book2D) facets3CE6) := by
  rintro (h | h | h)
  · have hc := card_biUnion_eq_of_spansShell h
    have h1 : (Finset.univ.biUnion (liftFacets book2D)).card = 6 := by decide
    have h2 : (Finset.univ.biUnion (facets3CW 3)).card = 5 := by decide
    omega
  · have hc := card_image_eq_of_spansShell (d := 4) (by decide) (by decide) (by decide) h
    have h1 : (Finset.univ.image (liftFacets book2D)).card = 3 := by decide
    have h2 : (Finset.univ.image facets3CE5).card = 5 := by decide
    omega
  · have hc := card_biUnion_eq_of_spansShell h
    have h1 : (Finset.univ.biUnion (liftFacets book2D)).card = 6 := by decide
    have h2 : (Finset.univ.biUnion facets3CE6).card = 7 := by decide
    omega

end ClassificationLifted3D

end Papers.arxiv_2102_13230
