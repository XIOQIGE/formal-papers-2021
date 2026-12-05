module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José C. Rosales, M. B. Branco, Márcio A.
   Traesel, "Numerical semigroups with concentration two", arXiv:2103.16723,
   https://arxiv.org/abs/2103.16723. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_16723.Frobenius

/-!
# Numerical Semigroups with Concentration Two: Class Trees and Enumeration

Formalization of the rooted equivalence-class trees `G([Δ])`, sharp children characterization,
level-by-level algorithmic enumeration of `[Δ]` and `C₂(F)`, and the `F = 9` tree example from
Sections 1 and 5 of José C. Rosales, M. B. Branco, and Márcio A. Traesel,
"Numerical semigroups with concentration two" (`arXiv:2103.16723`), under standard Lean axioms.

## Main declarations

- **Rooted class tree `G([Δ])` and children characterization**:
  `Papers.arxiv_2103_16723.frobClassTreeDigraph` (`_def`, `_adj`, `_adj_iff`),
  `Papers.arxiv_2103_16723.isStrictRootedInTree_frobClassTreeDigraph`,
  `Papers.arxiv_2103_16723.isRootedInTree_frobClassTreeDigraph`,
  `Papers.arxiv_2103_16723.isRootedTree_reverse_frobClassTreeDigraph`,
  `Papers.arxiv_2103_16723.isTree_toSimpleGraphInclusive_frobClassTreeDigraph`,
  `Papers.arxiv_2103_16723.inTreeDepth_frobClassTreeDigraph`,
  `Papers.arxiv_2103_16723.frobClassChildren` (`_def`, `mem_frobClassChildren_iff`),
  `Papers.arxiv_2103_16723.mem_childrenSet_frobClassTreeDigraph_iff`,
  `Papers.arxiv_2103_16723.coe_childrenSet_frobClassTreeDigraph`,
  `Papers.arxiv_2103_16723.coe_childrenSet_frobClassTreeDigraph_eq`.
- **Algorithmic level enumeration of `[Δ]` and `C₂(F)`**:
  `Papers.arxiv_2103_16723.algFrobClassStep` (`_def`, `_zero`, `_succ`),
  `Papers.arxiv_2103_16723.algFrobClassStep_eq_coe_inTreeLevel`,
  `Papers.arxiv_2103_16723.iUnion_algFrobClassStep_eq_concTwoClass`,
  `Papers.arxiv_2103_16723.concTwoFixedFrob_eq_biUnion_iUnion_algFrobClassStep`.
- **Boundary counterexamples and the `F = 9` class tree**:
  `Papers.arxiv_2103_16723.prop_thirty_irred_counterexample`,
  `Papers.arxiv_2103_16723.prop_thirty_delta_counterexample_five`,
  `Papers.arxiv_2103_16723.prop_thirty_delta_counterexample_nine`,
  `Papers.arxiv_2103_16723.concTwoClass_nine_closure_five_to_eight_eq`,
  `Papers.arxiv_2103_16723.example_thirtyone_tree_nine`.

## Source correspondence

- `\label{S1}` (line 145) & `\label{S5}` (lines 537–545): `frobClassChildren`, `algFrobClassStep`,
  `algFrobClassStep_eq_coe_inTreeLevel`, `iUnion_algFrobClassStep_eq_concTwoClass`,
  `concTwoFixedFrob_eq_biUnion_iUnion_algFrobClassStep`.
- `\label{S5}`, `\label{30}` (line 551): `frobClassTreeDigraph`,
  `isStrictRootedInTree_frobClassTreeDigraph`, `isRootedInTree_frobClassTreeDigraph`,
  `isRootedTree_reverse_frobClassTreeDigraph`,
  `isTree_toSimpleGraphInclusive_frobClassTreeDigraph`, `inTreeDepth_frobClassTreeDigraph`,
  `mem_childrenSet_frobClassTreeDigraph_iff`, `coe_childrenSet_frobClassTreeDigraph`,
  `coe_childrenSet_frobClassTreeDigraph_eq`, `prop_thirty_irred_counterexample`,
  `prop_thirty_delta_counterexample_five`, `prop_thirty_delta_counterexample_nine`.
- `\label{S5}`, `\label{31}`: `concTwoClass_nine_closure_five_to_eight_eq`,
  `example_thirtyone_tree_nine`.

## Formalization Notes

- **Proposition 30 (`\label{30}`, lines 551–556)**: The compiled children formula requires
  `α(T) < x` with `α(T) = +∞` when `T` is irreducible (excluding all children of the root `Δ`,
  witnessed by `prop_thirty_irred_counterexample`) and omits excluding
  `T \ {x} = deltaSemigroup F` when `x = m(T)` (witnessed by
  `prop_thirty_delta_counterexample_five` and `prop_thirty_delta_counterexample_nine`). Replacing
  `α(T) < x` by `IsIrreducibleNumerical T ∨ alphaGap T < x` and excluding `deltaSemigroup F` gives
  the sharp characterization `mem_childrenSet_frobClassTreeDigraph_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2103_16723

open AddSubmonoid

section FrobeniusClassTree

/-- Parent-oriented digraph `G([Δ])` on `concTwoClass F Δ`, with arc `S → T` when `S` is not
irreducible and `T = S.insertSpecialGap (alphaGap S)`. -/
def frobClassTreeDigraph (F : ℕ) (Δ : AddSubmonoid ℕ) :
    Digraph {S : AddSubmonoid ℕ // S ∈ concTwoClass F Δ} where
  Adj S T := ¬ IsIrreducibleNumerical S.1 ∧ T.1 = S.1.insertSpecialGap (alphaGap S.1)

/-- Definitional unfolding of `frobClassTreeDigraph`. -/
lemma frobClassTreeDigraph_def (F : ℕ) (Δ : AddSubmonoid ℕ) :
    frobClassTreeDigraph F Δ = ⟨fun S T ↦
      ¬ IsIrreducibleNumerical S.1 ∧ T.1 = S.1.insertSpecialGap (alphaGap S.1)⟩ := rfl

/-- Adjacency characterization of `frobClassTreeDigraph`. -/
@[simp, grind =]
theorem frobClassTreeDigraph_adj {F : ℕ} {Δ : AddSubmonoid ℕ}
    (S T : {S : AddSubmonoid ℕ // S ∈ concTwoClass F Δ}) :
    (frobClassTreeDigraph F Δ).Adj S T ↔
      ¬ IsIrreducibleNumerical S.1 ∧ T.1 = S.1.insertSpecialGap (alphaGap S.1) := .rfl

private lemma eq_delta_iff_isIrreducible_of_mem_concTwoClass {F : ℕ} {Δ : AddSubmonoid ℕ}
    (hΔ : Δ ∈ irredConcTwoFixedFrob F) {S : AddSubmonoid ℕ} (hS : S ∈ concTwoClass F Δ) :
    IsIrreducibleNumerical S ↔ S = Δ := by
  refine ⟨fun hIrr ↦ ?_, fun hEq ↦ hEq ▸ hΔ.2⟩
  have hconc : associatedIrreducible Δ = associatedIrreducible S := hS.2
  rw [associatedIrreducible_eq_self_of_isIrreducible hΔ.2,
    associatedIrreducible_eq_self_of_isIrreducible hIrr] at hconc
  exact hconc.symm

/-- Adjacency in `frobClassTreeDigraph F Δ` when `Δ ∈ irredConcTwoFixedFrob F`: `S → T` iff
`S.1 ≠ Δ` and `T.1 = S.1.insertSpecialGap (alphaGap S.1)`. -/
theorem frobClassTreeDigraph_adj_iff {F : ℕ} {Δ : AddSubmonoid ℕ}
    (hΔ : Δ ∈ irredConcTwoFixedFrob F) {S T : {S : AddSubmonoid ℕ // S ∈ concTwoClass F Δ}} :
    (frobClassTreeDigraph F Δ).Adj S T ↔
      S.1 ≠ Δ ∧ T.1 = S.1.insertSpecialGap (alphaGap S.1) := by
  rw [frobClassTreeDigraph_adj, eq_delta_iff_isIrreducible_of_mem_concTwoClass hΔ S.2]

private lemma alphaIter_one_mem_concTwoClass {F : ℕ} (hF : 2 ≤ F) {Δ S : AddSubmonoid ℕ}
    (hS : S ∈ concTwoClass F Δ) : alphaIter S 1 ∈ concTwoClass F Δ := by
  by_cases hIrr : IsIrreducibleNumerical S
  · rw [alphaIter_succ_of_isIrreducible (by simpa using hIrr), alphaIter_zero]; exact hS
  · rw [alphaIter_succ_of_not_isIrreducible (by simpa using hIrr), alphaIter_zero]
    have hne := Set.nonempty_iff_ne_empty.mpr
      ((isIrreducibleNumerical_iff_frobCompGaps_eq_empty hS.1.1).not.mp hIrr)
    refine ⟨(insertSpecialGap_mem_concTwoFixedFrob_iff hF hS.1
      (alphaGap_mem_specialGaps hS.1.1 hne) (alphaGap_lt_frobenius hS.1.1 hne).ne).mpr
      (by have := sub_one_le_alphaGap_of_mem_concTwoFixedFrob hS.1 hIrr; omega), ?_⟩
    have hconc : associatedIrreducible Δ = associatedIrreducible S := hS.2
    rwa [concTwoEquiv_iff, associatedIrreducible_insertSpecialGap_alphaGap hS.1.1]

private lemma frobClassTreeDigraph_inTree_and_depth {F : ℕ} (hF : 2 ≤ F) {Δ : AddSubmonoid ℕ}
    (hΔ : Δ ∈ irredConcTwoFixedFrob F) :
    let r : {S : AddSubmonoid ℕ // S ∈ concTwoClass F Δ} := ⟨Δ, delta_mem_concTwoClass hΔ⟩
    (frobClassTreeDigraph F Δ).IsStrictRootedInTree r ∧
      ∀ S : {S : AddSubmonoid ℕ // S ∈ concTwoClass F Δ},
        (frobClassTreeDigraph F Δ).inTreeDepth r S = S.1.numericalGenus - Δ.numericalGenus := by
  intro r
  let parent : {S // S ∈ concTwoClass F Δ} → {S // S ∈ concTwoClass F Δ} :=
    fun S ↦ ⟨alphaIter S.1 1, alphaIter_one_mem_concTwoClass hF S.2⟩
  let rank : {S // S ∈ concTwoClass F Δ} → ℕ := fun S ↦ S.1.numericalGenus - Δ.numericalGenus
  have hpar_val : ∀ u : {S // S ∈ concTwoClass F Δ},
      u.1 ≠ Δ → (parent u).1 = u.1.insertSpecialGap (alphaGap u.1) := fun u hne1 ↦ by
    have hnotIrr := (eq_delta_iff_isIrreducible_of_mem_concTwoClass hΔ u.2).not.mpr hne1
    change alphaIter u.1 1 = _
    rw [alphaIter_succ_of_not_isIrreducible (by simpa using hnotIrr), alphaIter_zero]
  have hadj : ∀ u v, (frobClassTreeDigraph F Δ).Adj u v ↔ u ≠ r ∧ parent u = v := by
    intro u v; rw [frobClassTreeDigraph_adj_iff hΔ, Subtype.ext_iff]
    have hne : u ≠ r ↔ u.1 ≠ Δ := not_congr ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    exact ⟨fun ⟨hne1, hv⟩ ↦ ⟨hne.mpr hne1, (hpar_val u hne1).trans hv.symm⟩,
      fun ⟨hne1, hv⟩ ↦ ⟨hne.mp hne1, hv.symm.trans (hpar_val u (hne.mp hne1))⟩⟩
  have hrank : ∀ u, u ≠ r → rank (parent u) + 1 = rank u := by
    intro u hu
    have hne1 : u.1 ≠ Δ := fun h ↦ hu (Subtype.ext h)
    have hnotIrr := (eq_delta_iff_isIrreducible_of_mem_concTwoClass hΔ u.2).not.mpr hne1
    have hne_gaps := Set.nonempty_iff_ne_empty.mpr
      ((isIrreducibleNumerical_iff_frobCompGaps_eq_empty u.2.1.1).not.mp hnotIrr)
    have hgen := numericalGenus_insertSpecialGap u.2.1.1 (alphaGap_mem_specialGaps u.2.1.1 hne_gaps)
    have hge := numericalGenus_le_of_mem_concTwoClass hΔ (parent u).2
    have hge_u := numericalGenus_le_of_mem_concTwoClass hΔ u.2
    dsimp only [rank]; rw [hpar_val u hne1] at hge ⊢; omega
  have hT := Digraph.isStrictRootedInTree_of_parentMap (frobClassTreeDigraph F Δ) r parent rank
    hadj fun u hu ↦ by have := hrank u hu; omega
  refine ⟨hT, fun S ↦ ?_⟩
  have hmain : ∀ n (X : {S // S ∈ concTwoClass F Δ}),
      rank X = n → (frobClassTreeDigraph F Δ).inTreeDepth r X = n := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro X hX; by_cases hXr : X = r
      · subst hXr; rw [Digraph.inTreeDepth_root, ← hX]; dsimp [rank]; exact (Nat.sub_self _).symm
      · have hs := hrank X hXr
        rw [hT.inTreeDepth_eq_succ_of_adj ((hadj X (parent X)).mpr ⟨hXr, rfl⟩),
          ih (rank (parent X)) (by omega) (parent X) rfl]; omega
  exact hmain (rank S) S rfl

/-- For `2 ≤ F` and `Δ ∈ irredConcTwoFixedFrob F`, `frobClassTreeDigraph F Δ` is a strict rooted
in-tree at `Δ`. -/
theorem isStrictRootedInTree_frobClassTreeDigraph {F : ℕ} (hF : 2 ≤ F) {Δ : AddSubmonoid ℕ}
    (hΔ : Δ ∈ irredConcTwoFixedFrob F) :
    (frobClassTreeDigraph F Δ).IsStrictRootedInTree ⟨Δ, delta_mem_concTwoClass hΔ⟩ :=
  (frobClassTreeDigraph_inTree_and_depth hF hΔ).1

/-- For `2 ≤ F` and `Δ ∈ irredConcTwoFixedFrob F`, `frobClassTreeDigraph F Δ` is a rooted in-tree
at `Δ`. -/
theorem isRootedInTree_frobClassTreeDigraph {F : ℕ} (hF : 2 ≤ F) {Δ : AddSubmonoid ℕ}
    (hΔ : Δ ∈ irredConcTwoFixedFrob F) :
    (frobClassTreeDigraph F Δ).IsRootedInTree ⟨Δ, delta_mem_concTwoClass hΔ⟩ :=
  (isStrictRootedInTree_frobClassTreeDigraph hF hΔ).isRootedInTree

/-- Reversing the arcs of `frobClassTreeDigraph F Δ` yields a `Digraph.IsRootedTree`. -/
theorem isRootedTree_reverse_frobClassTreeDigraph {F : ℕ} (hF : 2 ≤ F) {Δ : AddSubmonoid ℕ}
    (hΔ : Δ ∈ irredConcTwoFixedFrob F) :
    (frobClassTreeDigraph F Δ).reverse.IsRootedTree :=
  (isStrictRootedInTree_frobClassTreeDigraph hF hΔ).isRootedTree_reverse

/-- The inclusive underlying simple graph of `frobClassTreeDigraph F Δ` is an undirected tree. -/
theorem isTree_toSimpleGraphInclusive_frobClassTreeDigraph {F : ℕ} (hF : 2 ≤ F)
    {Δ : AddSubmonoid ℕ} (hΔ : Δ ∈ irredConcTwoFixedFrob F) :
    (frobClassTreeDigraph F Δ).toSimpleGraphInclusive.IsTree :=
  (isStrictRootedInTree_frobClassTreeDigraph hF hΔ).isTree_toSimpleGraphInclusive

/-- In `frobClassTreeDigraph F Δ`, the in-tree depth of `S` relative to `Δ` equals
`S.1.numericalGenus - Δ.numericalGenus`. -/
theorem inTreeDepth_frobClassTreeDigraph {F : ℕ} (hF : 2 ≤ F) {Δ : AddSubmonoid ℕ}
    (hΔ : Δ ∈ irredConcTwoFixedFrob F) (S : {S : AddSubmonoid ℕ // S ∈ concTwoClass F Δ}) :
    (frobClassTreeDigraph F Δ).inTreeDepth ⟨Δ, delta_mem_concTwoClass hΔ⟩ S =
      S.1.numericalGenus - Δ.numericalGenus :=
  (frobClassTreeDigraph_inTree_and_depth hF hΔ).2 S

private lemma frobCompGaps_eraseMinGen_subset_of_alphaGap_lt {F : ℕ} {T : AddSubmonoid ℕ}
    (hT : T ∈ concTwoFixedFrob F) {x : ℕ} (hx : x ∈ T.minimalGenerators)
    (h2x : (F : ℤ) < 2 * (x : ℤ)) (hxF : x < F)
    (halpha : IsIrreducibleNumerical T ∨ alphaGap T < x) :
    x ∈ frobCompGaps (T.eraseMinGen x) ∧ alphaGap (T.eraseMinGen x) = x := by
  have hT_ns := hT.1; have hT_F := hT.2.2
  have hS_ns := isNumericalSemigroup_eraseMinGen hT_ns x
  have hS_F : (T.eraseMinGen x).numericalFrobenius = F :=
    (numericalFrobenius_eraseMinGen_of_lt hT_ns hx (by omega)).trans hT_F
  have hT_nat : T.numericalFrobenius.toNat = F := by rw [hT_F]; exact Int.toNat_natCast F
  have hS_nat : (T.eraseMinGen x).numericalFrobenius.toNat = F := by
    rw [hS_F]; exact Int.toNat_natCast F
  have hSne : T.eraseMinGen x ≠ ⊤ := fun htop ↦ by
    have hmem : x ∈ T.eraseMinGen x := by rw [htop]; trivial
    exact ((mem_eraseMinGen_iff hx).mp hmem).2 rfl
  have hTne : T ≠ ⊤ := fun htop ↦ by rw [htop, numericalFrobenius_top] at hT_F; omega
  have hx_mem : x ∈ frobCompGaps (T.eraseMinGen x) := by
    rw [mem_frobCompGaps_iff_nat hS_ns hSne, hS_nat]
    refine ⟨fun hmem ↦ ((mem_eraseMinGen_iff hx).mp hmem).2 rfl, fun hsub ↦ ?_, by omega⟩
    have hsum : x + (F - x) ∈ T :=
      T.add_mem (minimalGenerators_subset T hx) ((mem_eraseMinGen_iff hx).mp hsub).1
    rw [show x + (F - x) = T.numericalFrobenius.toNat by omega] at hsum
    exact numericalFrobenius_toNat_notMem hT_ns hTne hsum
  refine ⟨hx_mem, le_antisymm ?_ (le_alphaGap hS_ns hx_mem)⟩
  by_contra! hlt
  have haS := alphaGap_mem hS_ns ⟨x, hx_mem⟩
  rw [mem_frobCompGaps_iff_nat hS_ns hSne, hS_nat] at haS
  have haS_lt : alphaGap (T.eraseMinGen x) < F := by
    have hltF := alphaGap_lt_frobenius hS_ns ⟨x, hx_mem⟩; omega
  have hy_mem : alphaGap (T.eraseMinGen x) ∈ frobCompGaps T := by
    rw [mem_frobCompGaps_iff_nat hT_ns hTne, hT_nat]
    exact ⟨fun hyT ↦ haS.1 ((mem_eraseMinGen_iff hx).mpr ⟨hyT, by omega⟩),
      fun hsubT ↦ haS.2.1 ((mem_eraseMinGen_iff hx).mpr ⟨hsubT, by omega⟩), by omega⟩
  rcases halpha with hIrr | hlt_a
  · rw [(isIrreducibleNumerical_iff_frobCompGaps_eq_empty hT_ns).mp hIrr] at hy_mem; exact hy_mem
  · have := le_alphaGap hT_ns hy_mem; omega

private lemma eraseMinGen_mem_concTwoClass_of_conds {F : ℕ} (hF : 2 ≤ F) {Δ T : AddSubmonoid ℕ}
    (hT : T ∈ concTwoClass F Δ) {x : ℕ} (hx : x ∈ T.minimalGenerators)
    (h2x : (F : ℤ) < 2 * (x : ℤ)) (hxF : x < F)
    (halpha : IsIrreducibleNumerical T ∨ alphaGap T < x)
    (hlocal : (x - 1 ∈ T ∧ x + 1 ∈ T) ∨ x = T.numericalMultiplicity)
    (hne_delta : T.eraseMinGen x ≠ deltaSemigroup F) :
    T.eraseMinGen x ∈ concTwoClass F Δ ∧ ¬ IsIrreducibleNumerical (T.eraseMinGen x) ∧
      T = (T.eraseMinGen x).insertSpecialGap (alphaGap (T.eraseMinGen x)) := by
  have hT_ns := hT.1.1; have hT_conc := hT.1.2.1; have hT_F := hT.1.2.2
  obtain ⟨hx_mem, ha_eq⟩ := frobCompGaps_eraseMinGen_subset_of_alphaGap_lt hT.1 hx h2x hxF halpha
  have hS_ns := isNumericalSemigroup_eraseMinGen hT_ns x
  have hS_F : (T.eraseMinGen x).numericalFrobenius = F :=
    (numericalFrobenius_eraseMinGen_of_lt hT_ns hx (by omega)).trans hT_F
  have hS_notIrr : ¬ IsIrreducibleNumerical (T.eraseMinGen x) := by
    rw [isIrreducibleNumerical_iff_frobCompGaps_eq_empty hS_ns]
    exact Set.nonempty_iff_ne_empty.mp ⟨x, hx_mem⟩
  have hx_sg := alphaGap_mem_specialGaps hS_ns ⟨x, hx_mem⟩
  rw [ha_eq] at hx_sg
  have hT_eq : T = (T.eraseMinGen x).insertSpecialGap (alphaGap (T.eraseMinGen x)) := by
    rw [ha_eq]; exact (insertSpecialGap_eraseMinGen_self hx hx_sg).symm
  have hS_not_half : ¬ IsHalfLineNumerical (T.eraseMinGen x) := fun hhalf ↦
    hne_delta (eq_deltaSemigroup_of_isHalfLineNumerical hF hS_F hhalf)
  have hne_halfT := not_isHalfLineNumerical_of_concentration_two hT_ns hT_conc
  have hS_conc : numericalConcentration (T.eraseMinGen x) = 2 := by
    rw [numericalConcentration_eq_two_iff_forall_notMem hS_ns hS_not_half]; intro h hh hmh
    by_cases hx_eq_m : x = T.numericalMultiplicity
    · have hmS := (mem_eraseMinGen_iff hx).mp (numericalMultiplicity_mem hS_ns)
      have hle := numericalMultiplicity_le hmS.1 (numericalMultiplicity_pos hS_ns)
      have hhT : h ∉ T := fun hmem ↦ hh ((mem_eraseMinGen_iff hx).mpr ⟨hmem, by omega⟩)
      exact (mem_eraseMinGen_iff hx).mpr
        ⟨(numericalConcentration_eq_two_iff_forall_notMem hT_ns hne_halfT).mp
          hT_conc h hhT (by omega), by omega⟩
    · obtain ⟨hx1m, hx1p⟩ := hlocal.resolve_right hx_eq_m
      rw [numericalMultiplicity_eraseMinGen_of_ne hT_ns hx_eq_m] at hmh
      by_cases hhx : h = x
      · subst hhx; exact (mem_eraseMinGen_iff hx).mpr ⟨hx1p, by omega⟩
      · have hh1T := (numericalConcentration_eq_two_iff_forall_notMem hT_ns hne_halfT).mp
          hT_conc h (fun hmem ↦ hh ((mem_eraseMinGen_iff hx).mpr ⟨hmem, hhx⟩)) hmh
        refine (mem_eraseMinGen_iff hx).mpr ⟨hh1T, fun heq ↦ ?_⟩
        rw [← (by omega : h = x - 1)] at hx1m
        exact hh ((mem_eraseMinGen_iff hx).mpr ⟨hx1m, hhx⟩)
  refine ⟨⟨⟨hS_ns, hS_conc, hS_F⟩, ?_⟩, hS_notIrr, hT_eq⟩
  have hconc : associatedIrreducible Δ = associatedIrreducible T := hT.2
  rw [concTwoEquiv_iff, hconc]; conv_lhs => rw [hT_eq]
  exact associatedIrreducible_insertSpecialGap_alphaGap hS_ns

/-- Generator-erasure children set of a numerical semigroup `T` inside its fixed-Frobenius
concentration-`2` equivalence class at Frobenius number `F`. -/
def frobClassChildren (F : ℕ) (T : AddSubmonoid ℕ) : Set (AddSubmonoid ℕ) :=
  {Q | ∃ x ∈ T.minimalGenerators, (F : ℤ) < 2 * (x : ℤ) ∧ x < F ∧
    (IsIrreducibleNumerical T ∨ alphaGap T < x) ∧
    ((x - 1 ∈ T ∧ x + 1 ∈ T) ∨ x = T.numericalMultiplicity) ∧
    T.eraseMinGen x ≠ deltaSemigroup F ∧ Q = T.eraseMinGen x}

/-- Definitional unfolding of `frobClassChildren`. -/
lemma frobClassChildren_def (F : ℕ) (T : AddSubmonoid ℕ) :
    frobClassChildren F T =
      {Q | ∃ x ∈ T.minimalGenerators, (F : ℤ) < 2 * (x : ℤ) ∧ x < F ∧
        (IsIrreducibleNumerical T ∨ alphaGap T < x) ∧
        ((x - 1 ∈ T ∧ x + 1 ∈ T) ∨ x = T.numericalMultiplicity) ∧
        T.eraseMinGen x ≠ deltaSemigroup F ∧ Q = T.eraseMinGen x} := rfl

/-- Membership characterization of `frobClassChildren`. -/
@[simp, grind =]
theorem mem_frobClassChildren_iff {F : ℕ} {T Q : AddSubmonoid ℕ} :
    Q ∈ frobClassChildren F T ↔
      ∃ x ∈ T.minimalGenerators, (F : ℤ) < 2 * (x : ℤ) ∧ x < F ∧
        (IsIrreducibleNumerical T ∨ alphaGap T < x) ∧
        ((x - 1 ∈ T ∧ x + 1 ∈ T) ∨ x = T.numericalMultiplicity) ∧
        T.eraseMinGen x ≠ deltaSemigroup F ∧ Q = T.eraseMinGen x := .rfl

/-- Sharp characterization of the children of `T` in `frobClassTreeDigraph F Δ` for `2 ≤ F`. -/
theorem mem_childrenSet_frobClassTreeDigraph_iff {F : ℕ} (hF : 2 ≤ F) {Δ : AddSubmonoid ℕ}
    {T Q : {S : AddSubmonoid ℕ // S ∈ concTwoClass F Δ}} :
    Q ∈ (frobClassTreeDigraph F Δ).childrenSet T ↔
      ∃ x ∈ T.1.minimalGenerators, (F : ℤ) < 2 * (x : ℤ) ∧ x < F ∧
        (IsIrreducibleNumerical T.1 ∨ alphaGap T.1 < x) ∧
        ((x - 1 ∈ T.1 ∧ x + 1 ∈ T.1) ∨ x = T.1.numericalMultiplicity) ∧
        T.1.eraseMinGen x ≠ deltaSemigroup F ∧ Q.1 = T.1.eraseMinGen x := by
  rw [Digraph.mem_childrenSet_iff, frobClassTreeDigraph_adj]; constructor
  · rintro ⟨hQ_notIrr, hT_eq⟩
    have hQ_ns := Q.2.1.1; have hQ_conc := Q.2.1.2.1; have hQ_F := Q.2.1.2.2
    have hne_gaps := Set.nonempty_iff_ne_empty.mpr
      ((isIrreducibleNumerical_iff_frobCompGaps_eq_empty hQ_ns).not.mp hQ_notIrr)
    let x := alphaGap Q.1
    have hx_sg : x ∈ Q.1.specialGaps := alphaGap_mem_specialGaps hQ_ns hne_gaps
    have hx_min : x ∈ T.1.minimalGenerators := by
      rw [hT_eq]; exact mem_minimalGenerators_insertSpecialGap_self hx_sg
    have hQ_er : Q.1 = T.1.eraseMinGen x := by
      rw [hT_eq]; exact (eraseMinGen_insertSpecialGap_self hx_sg).symm
    have h2x : (F : ℤ) < 2 * (x : ℤ) := by rw [← hQ_F]; exact two_mul_alphaGap_gt hQ_ns hne_gaps
    have hxF : x < F := by have hlt := alphaGap_lt_frobenius hQ_ns hne_gaps; omega
    have halpha : IsIrreducibleNumerical T.1 ∨ alphaGap T.1 < x := by
      by_cases hIrrT : IsIrreducibleNumerical T.1
      · exact Or.inl hIrrT
      · refine Or.inr ?_
        have hT_ns := T.2.1.1
        have hne_gapsT := Set.nonempty_iff_ne_empty.mpr
          ((isIrreducibleNumerical_iff_frobCompGaps_eq_empty hT_ns).not.mp hIrrT)
        have hsub : frobCompGaps T.1 ⊆ frobCompGaps Q.1 := by
          rw [hT_eq]; exact frobCompGaps_insertSpecialGap_subset hx_sg
            (insertSpecialGap_alphaGap_numericalFrobenius hQ_ns hne_gaps)
        have haT := alphaGap_mem hT_ns hne_gapsT
        have hle := le_alphaGap hQ_ns (hsub haT)
        have hne_ax : alphaGap T.1 ≠ x := fun heq ↦ by
          have hmem : x ∈ T.1 := by
            rw [hT_eq]; exact (mem_insertSpecialGap_iff hx_sg).mpr (.inl rfl)
          rw [← heq] at hmem; exact haT.1 hmem
        omega
    have hlocal : (x - 1 ∈ T.1 ∧ x + 1 ∈ T.1) ∨ x = T.1.numericalMultiplicity := by
      have hle_m := sub_one_le_alphaGap_of_mem_concTwoFixedFrob Q.2.1 hQ_notIrr
      have hne_xm : x ≠ Q.1.numericalMultiplicity := fun heq ↦ by
        have hmem := numericalMultiplicity_mem hQ_ns; rw [← heq] at hmem; exact hx_sg.1 hmem
      have hne_halfQ := not_isHalfLineNumerical_of_concentration_two hQ_ns hQ_conc
      rcases lt_or_gt_of_ne hne_xm with hlt_m | hgt_m
      · refine Or.inr ?_; rw [hT_eq]
        exact (numericalMultiplicity_insertSpecialGap_of_lt hQ_ns hx_sg hlt_m).symm
      · refine Or.inl ⟨?_, ?_⟩
        · have hx1Q : x - 1 ∈ Q.1 := by
            rcases eq_or_lt_of_le (show Q.1.numericalMultiplicity ≤ x - 1 by omega) with heq | hlt
            · rw [← heq]; exact numericalMultiplicity_mem hQ_ns
            · by_contra hx1_not
              have hx_in := (numericalConcentration_eq_two_iff_forall_notMem hQ_ns hne_halfQ).mp
                hQ_conc (x - 1) hx1_not hlt
              rw [show x - 1 + 1 = x by omega] at hx_in; exact hx_sg.1 hx_in
          rw [hT_eq]; exact (mem_insertSpecialGap_iff hx_sg).mpr (Or.inr hx1Q)
        · rw [hT_eq]; exact (mem_insertSpecialGap_iff hx_sg).mpr (Or.inr
            ((numericalConcentration_eq_two_iff_forall_notMem hQ_ns hne_halfQ).mp
              hQ_conc x hx_sg.1 hgt_m))
    have hne_delta : T.1.eraseMinGen x ≠ deltaSemigroup F := fun hEq ↦ by
      have hconc1 : numericalConcentration Q.1 = 1 := by
        rw [hQ_er, hEq, deltaSemigroup_eq_halfLineSemigroup]
        exact numericalConcentration_halfLineSemigroup (F + 1)
      omega
    exact ⟨x, hx_min, h2x, hxF, halpha, hlocal, hne_delta, hQ_er⟩
  · rintro ⟨x, hx, h2x, hxF, halpha, hlocal, hne_delta, hQ_er⟩
    obtain ⟨_, hnotIrr, hT_eq⟩ :=
      eraseMinGen_mem_concTwoClass_of_conds hF T.2 hx h2x hxF halpha hlocal hne_delta
    rw [hQ_er]; exact ⟨hnotIrr, hT_eq⟩

/-- Equality identifying the coerced `childrenSet T` in `frobClassTreeDigraph F Δ` with
`frobClassChildren F T.1`. -/
theorem coe_childrenSet_frobClassTreeDigraph_eq {F : ℕ} (hF : 2 ≤ F) {Δ : AddSubmonoid ℕ}
    (T : {S : AddSubmonoid ℕ // S ∈ concTwoClass F Δ}) :
    Subtype.val '' (frobClassTreeDigraph F Δ).childrenSet T = frobClassChildren F T.1 := by
  ext Q; simp only [Set.mem_image, mem_frobClassChildren_iff, Subtype.exists]; constructor
  · rintro ⟨S, hS, hch, rfl⟩
    exact (mem_childrenSet_frobClassTreeDigraph_iff hF (Q := ⟨S, hS⟩)).mp hch
  · rintro ⟨x, hx, h2x, hxF, halpha, hlocal, hne_delta, rfl⟩
    have hmem := (eraseMinGen_mem_concTwoClass_of_conds hF T.2 hx h2x hxF halpha hlocal
      hne_delta).1
    exact ⟨T.1.eraseMinGen x, hmem,
      (mem_childrenSet_frobClassTreeDigraph_iff hF (Q := ⟨_, hmem⟩)).mpr
        ⟨x, hx, h2x, hxF, halpha, hlocal, hne_delta, rfl⟩, rfl⟩

/-- Image of `childrenSet T` in `frobClassTreeDigraph F Δ` as submonoids of `ℕ`. -/
theorem coe_childrenSet_frobClassTreeDigraph {F : ℕ} (hF : 2 ≤ F) {Δ : AddSubmonoid ℕ}
    (T : {S : AddSubmonoid ℕ // S ∈ concTwoClass F Δ}) :
    Subtype.val '' (frobClassTreeDigraph F Δ).childrenSet T =
      {Q | ∃ x ∈ T.1.minimalGenerators, (F : ℤ) < 2 * (x : ℤ) ∧ x < F ∧
        (IsIrreducibleNumerical T.1 ∨ alphaGap T.1 < x) ∧
        ((x - 1 ∈ T.1 ∧ x + 1 ∈ T.1) ∨ x = T.1.numericalMultiplicity) ∧
        T.1.eraseMinGen x ≠ deltaSemigroup F ∧ Q = T.1.eraseMinGen x} :=
  coe_childrenSet_frobClassTreeDigraph_eq hF T

end FrobeniusClassTree

section AlgorithmicEnumeration

/-- Recursive level-`k` breadth-first expansion of `concTwoClass F Δ` starting from `{Δ}` via
`frobClassChildren F`. -/
def algFrobClassStep (F : ℕ) (Δ : AddSubmonoid ℕ) (k : ℕ) : Set (AddSubmonoid ℕ) :=
  Nat.rec {Δ} (fun _ A ↦ ⋃ T ∈ A, frobClassChildren F T) k

/-- Definitional unfolding of `algFrobClassStep`. -/
lemma algFrobClassStep_def (F : ℕ) (Δ : AddSubmonoid ℕ) (k : ℕ) :
    algFrobClassStep F Δ k = Nat.rec {Δ} (fun _ A ↦ ⋃ T ∈ A, frobClassChildren F T) k := rfl

/-- Base level `k = 0` of `algFrobClassStep`. -/
@[simp, grind =]
theorem algFrobClassStep_zero (F : ℕ) (Δ : AddSubmonoid ℕ) : algFrobClassStep F Δ 0 = {Δ} := rfl

/-- Successor level `k + 1` of `algFrobClassStep`. -/
@[simp, grind =]
theorem algFrobClassStep_succ (F : ℕ) (Δ : AddSubmonoid ℕ) (k : ℕ) :
    algFrobClassStep F Δ (k + 1) = ⋃ T ∈ algFrobClassStep F Δ k, frobClassChildren F T := rfl

/-- For `2 ≤ F` and `Δ ∈ irredConcTwoFixedFrob F`, `algFrobClassStep F Δ k` coincides with the
coerced depth-`k` level of `frobClassTreeDigraph F Δ` rooted at `Δ`. -/
theorem algFrobClassStep_eq_coe_inTreeLevel {F : ℕ} (hF : 2 ≤ F) {Δ : AddSubmonoid ℕ}
    (hΔ : Δ ∈ irredConcTwoFixedFrob F) (k : ℕ) :
    algFrobClassStep F Δ k =
      Subtype.val '' (frobClassTreeDigraph F Δ).inTreeLevel ⟨Δ, delta_mem_concTwoClass hΔ⟩ k := by
  let r : {S // S ∈ concTwoClass F Δ} := ⟨Δ, delta_mem_concTwoClass hΔ⟩
  have hT := isStrictRootedInTree_frobClassTreeDigraph hF hΔ
  induction k with
  | zero =>
    rw [algFrobClassStep_zero, Digraph.inTreeLevel_zero hT.isRootedInTree, Set.image_singleton]
  | succ k ih =>
    rw [algFrobClassStep_succ, ih, hT.inTreeLevel_succ k]
    ext Q; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, exists_prop]; constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, hQ⟩
      rw [← coe_childrenSet_frobClassTreeDigraph_eq hF v, Set.mem_image] at hQ
      obtain ⟨u, hu, rfl⟩ := hQ; exact ⟨u, ⟨v, hv, Digraph.mem_childrenSet_iff.mp hu⟩, rfl⟩
    · rintro ⟨u, ⟨v, hv, huv⟩, rfl⟩
      refine ⟨v.1, ⟨v, hv, rfl⟩, ?_⟩
      rw [← coe_childrenSet_frobClassTreeDigraph_eq hF v]
      exact ⟨u, Digraph.mem_childrenSet_iff.mpr huv, rfl⟩

/-- Union of all algorithmic breadth-first levels `algFrobClassStep F Δ k` equals the equivalence
class `concTwoClass F Δ` whenever `2 ≤ F` and `Δ ∈ irredConcTwoFixedFrob F`. -/
theorem iUnion_algFrobClassStep_eq_concTwoClass {F : ℕ} (hF : 2 ≤ F) {Δ : AddSubmonoid ℕ}
    (hΔ : Δ ∈ irredConcTwoFixedFrob F) :
    (⋃ k : ℕ, algFrobClassStep F Δ k) = concTwoClass F Δ := by
  ext S; simp only [Set.mem_iUnion]; constructor
  · rintro ⟨k, hS⟩
    rw [algFrobClassStep_eq_coe_inTreeLevel hF hΔ k] at hS; obtain ⟨u, _, rfl⟩ := hS; exact u.2
  · intro hS
    refine ⟨(frobClassTreeDigraph F Δ).inTreeDepth ⟨Δ, delta_mem_concTwoClass hΔ⟩ ⟨S, hS⟩, ?_⟩
    rw [algFrobClassStep_eq_coe_inTreeLevel hF hΔ]; exact ⟨⟨S, hS⟩, rfl, rfl⟩

/-- Whole-set algorithmic reconstruction of `concTwoFixedFrob F` for `2 ≤ F` by ranging over
`Δ ∈ irredConcTwoFixedFrob F` and expanding each class `[Δ]` via `algFrobClassStep F Δ k`. -/
theorem concTwoFixedFrob_eq_biUnion_iUnion_algFrobClassStep {F : ℕ} (hF : 2 ≤ F) :
    concTwoFixedFrob F = ⋃ Δ ∈ irredConcTwoFixedFrob F, ⋃ k : ℕ, algFrobClassStep F Δ k := by
  rw [← biUnion_concTwoClass_eq_concTwoFixedFrob F]
  ext S; simp only [Set.mem_iUnion, exists_prop]
  refine exists_congr fun Δ ↦ and_congr_right fun hΔ ↦ ?_
  rw [← iUnion_algFrobClassStep_eq_concTwoClass hF hΔ, Set.mem_iUnion]

end AlgorithmicEnumeration

section CounterexamplesAndExampleNine

private abbrev SemigrpEvalBaseCond (A B : Finset ℕ) (a c F m : ℕ) : Prop :=
  0 ∈ B ∧ (∀ x ∈ A, x ∈ B ∨ c ≤ x) ∧ (∀ x ∈ B, ∀ y ∈ B, x + y ∈ B ∨ c ≤ x + y) ∧
    a ∈ A ∧ 0 < a ∧ (∀ k ∈ B, k = 0 ∨ k ∈ A ∨ ∃ x ∈ A, ∃ y ∈ A, k = x + y) ∧
    (∀ k ∈ Finset.Ico c (c + a), k = 0 ∨ k ∈ A ∨ ∃ x ∈ A, ∃ y ∈ A, k = x + y) ∧
    F < c ∧ F ∉ B ∧ (∀ k ∈ Finset.Ico (F + 1) c, k ∈ B) ∧ 0 < m ∧ (m ∈ B ∨ c ≤ m) ∧
    (∀ x ∈ B, 0 < x → m ≤ x) ∧ (∃ k ∈ Finset.Ico m c, k ∉ B) ∧
    (∀ k ∈ Finset.Ico (m + 1) c, k ∉ B → k + 1 ∈ B ∨ c ≤ k + 1) ∧
    (∀ x ∈ A, 0 < x ∧ ∀ y ∈ Finset.Ico 1 x,
      (y ∈ B ∨ c ≤ y) → (x - y ∈ B ∨ c ≤ x - y) → False)

private lemma semigrp_eval_base (A B : Finset ℕ) (a c F m : ℕ)
    (hdec : SemigrpEvalBaseCond A B a c F m) :
    let S := AddSubmonoid.closure (A : Set ℕ)
    (∀ n, n ∈ S ↔ n ∈ B ∨ c ≤ n) ∧ S ∈ concTwoFixedFrob F ∧
      S.numericalMultiplicity = m ∧ S.minimalGenerators = (A : Set ℕ) := by
  intro S
  rcases hdec with ⟨h0, hA_sub, hB_add, ha, hapos, hB_cov, hIco_cov, hFc, hF_not, hF_above,
    hm_pos, hm_mem, hm_min, hnot_half, hconc_above, hA_min⟩
  have hS_mem := mem_closure_finset_iff A B a c h0 hA_sub hB_add ha hapos hB_cov hIco_cov
  obtain ⟨hSF, hm⟩ := mem_concTwoFixedFrob_of_finset B c F m hS_mem hFc hF_not hF_above
    hm_pos hm_mem hm_min hnot_half hconc_above
  refine ⟨hS_mem, hSF, hm, ?_⟩
  rw [minimalGenerators_eq_of_closure_finset (S := S) (A := A) rfl hS_mem]
  congr 1; ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact hA_min x

private lemma semigrp_eval_irred (A B : Finset ℕ) (a c F m : ℕ)
    (hdec : SemigrpEvalBaseCond A B a c F m := by decide) (hFpos : 0 < F := by decide)
    (hemp : (Finset.range F).filter (fun x ↦
      (x ∉ B ∧ x < c) ∧ (F - x ∉ B ∧ F - x < c) ∧ 2 * x ≠ F) = ∅ := by decide) :
    let S := AddSubmonoid.closure (A : Set ℕ)
    (∀ n, n ∈ S ↔ n ∈ B ∨ c ≤ n) ∧ S ∈ irredConcTwoFixedFrob F ∧
      S.numericalMultiplicity = m ∧ S.minimalGenerators = (A : Set ℕ) := by
  have h := semigrp_eval_base A B a c F m hdec
  have hIrr : IsIrreducibleNumerical (AddSubmonoid.closure (A : Set ℕ)) := by
    rw [isIrreducibleNumerical_iff_frobCompGaps_eq_empty h.2.1.1,
      frobCompGaps_eq_filter_range B c F h.1 h.2.1.1 h.2.1.2.2 hFpos, hemp, Finset.coe_empty]
  exact ⟨h.1, ⟨h.2.1, hIrr⟩, h.2.2.1, h.2.2.2⟩

private lemma semigrp_eval_alpha (A B : Finset ℕ) (a c F m alpha : ℕ)
    (hdec : SemigrpEvalBaseCond A B a c F m := by decide) (hFpos : 0 < F := by decide)
    (ha_mem : alpha ∈ (Finset.range F).filter (fun x ↦
      (x ∉ B ∧ x < c) ∧ (F - x ∉ B ∧ F - x < c) ∧ 2 * x ≠ F) := by decide)
    (ha_max : ∀ x ∈ (Finset.range F).filter (fun x ↦
      (x ∉ B ∧ x < c) ∧ (F - x ∉ B ∧ F - x < c) ∧ 2 * x ≠ F), x ≤ alpha := by decide) :
    let S := AddSubmonoid.closure (A : Set ℕ)
    (∀ n, n ∈ S ↔ n ∈ B ∨ c ≤ n) ∧ S ∈ concTwoFixedFrob F ∧
      S.numericalMultiplicity = m ∧ S.minimalGenerators = (A : Set ℕ) ∧
      ¬ IsIrreducibleNumerical S ∧ alphaGap S = alpha := by
  have h := semigrp_eval_base A B a c F m hdec
  have hG := frobCompGaps_eq_filter_range B c F h.1 h.2.1.1 h.2.1.2.2 hFpos
  have ha' : alpha ∈ frobCompGaps (AddSubmonoid.closure (A : Set ℕ)) := by
    rw [hG]; exact Finset.mem_coe.mpr ha_mem
  have hnot : ¬ IsIrreducibleNumerical (AddSubmonoid.closure (A : Set ℕ)) := by
    rw [isIrreducibleNumerical_iff_frobCompGaps_eq_empty h.2.1.1]
    exact Set.nonempty_iff_ne_empty.mp ⟨alpha, ha'⟩
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hnot, le_antisymm ?_ (le_alphaGap h.2.1.1 ha')⟩
  rw [alphaGap_def, hG]
  exact csSup_le ⟨alpha, Finset.mem_coe.mpr ha_mem⟩ fun x hx ↦ ha_max x (Finset.mem_coe.mp hx)

private abbrev ex31V0 : AddSubmonoid ℕ := AddSubmonoid.closure ({5, 6, 7, 8} : Set ℕ)
private abbrev ex31V1 : AddSubmonoid ℕ := AddSubmonoid.closure ({6, 7, 8, 10, 11} : Set ℕ)
private abbrev ex31V2 : AddSubmonoid ℕ := AddSubmonoid.closure ({5, 7, 8, 11} : Set ℕ)
private abbrev ex31V3 : AddSubmonoid ℕ := AddSubmonoid.closure ({5, 6, 8} : Set ℕ)
private abbrev ex31V4 : AddSubmonoid ℕ := AddSubmonoid.closure ({7, 8, 10, 11, 12, 13} : Set ℕ)
private abbrev ex31V5 : AddSubmonoid ℕ := AddSubmonoid.closure ({6, 8, 10, 11, 13, 15} : Set ℕ)
private abbrev ex31V6 : AddSubmonoid ℕ :=
  AddSubmonoid.closure ({8, 10, 11, 12, 13, 14, 15, 17} : Set ℕ)

private lemma v0_facts :
    (∀ n, n ∈ ex31V0 ↔ n ∈ ({0, 5, 6, 7, 8} : Finset ℕ) ∨ 10 ≤ n) ∧
      ex31V0 ∈ irredConcTwoFixedFrob 9 ∧ ex31V0.numericalMultiplicity = 5 ∧
      ex31V0.minimalGenerators = ({5, 6, 7, 8} : Set ℕ) := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    semigrp_eval_irred {5, 6, 7, 8} {0, 5, 6, 7, 8} 5 10 9 5

private lemma v1_facts :
    (∀ n, n ∈ ex31V1 ↔ n ∈ ({0, 6, 7, 8} : Finset ℕ) ∨ 10 ≤ n) ∧ ex31V1 ∈ concTwoFixedFrob 9 ∧
      ex31V1.numericalMultiplicity = 6 ∧ ex31V1.minimalGenerators = ({6, 7, 8, 10, 11} : Set ℕ) ∧
      ¬ IsIrreducibleNumerical ex31V1 ∧ alphaGap ex31V1 = 5 := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    semigrp_eval_alpha {6, 7, 8, 10, 11} {0, 6, 7, 8} 6 10 9 6 5

private lemma v2_facts :
    (∀ n, n ∈ ex31V2 ↔ n ∈ ({0, 5, 7, 8} : Finset ℕ) ∨ 10 ≤ n) ∧ ex31V2 ∈ concTwoFixedFrob 9 ∧
      ex31V2.numericalMultiplicity = 5 ∧ ex31V2.minimalGenerators = ({5, 7, 8, 11} : Set ℕ) ∧
      ¬ IsIrreducibleNumerical ex31V2 ∧ alphaGap ex31V2 = 6 := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    semigrp_eval_alpha {5, 7, 8, 11} {0, 5, 7, 8} 5 10 9 5 6

private lemma v3_facts :
    (∀ n, n ∈ ex31V3 ↔ n ∈ ({0, 5, 6, 8} : Finset ℕ) ∨ 10 ≤ n) ∧ ex31V3 ∈ concTwoFixedFrob 9 ∧
      ex31V3.numericalMultiplicity = 5 ∧ ex31V3.minimalGenerators = ({5, 6, 8} : Set ℕ) ∧
      ¬ IsIrreducibleNumerical ex31V3 ∧ alphaGap ex31V3 = 7 := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    semigrp_eval_alpha {5, 6, 8} {0, 5, 6, 8} 5 10 9 5 7

private lemma v4_facts :
    (∀ n, n ∈ ex31V4 ↔ n ∈ ({0, 7, 8} : Finset ℕ) ∨ 10 ≤ n) ∧ ex31V4 ∈ concTwoFixedFrob 9 ∧
      ex31V4.numericalMultiplicity = 7 ∧
      ex31V4.minimalGenerators = ({7, 8, 10, 11, 12, 13} : Set ℕ) ∧
      ¬ IsIrreducibleNumerical ex31V4 ∧ alphaGap ex31V4 = 6 := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    semigrp_eval_alpha {7, 8, 10, 11, 12, 13} {0, 7, 8} 7 10 9 7 6

private lemma v5_facts :
    (∀ n, n ∈ ex31V5 ↔ n ∈ ({0, 6, 8} : Finset ℕ) ∨ 10 ≤ n) ∧ ex31V5 ∈ concTwoFixedFrob 9 ∧
      ex31V5.numericalMultiplicity = 6 ∧
      ex31V5.minimalGenerators = ({6, 8, 10, 11, 13, 15} : Set ℕ) ∧
      ¬ IsIrreducibleNumerical ex31V5 ∧ alphaGap ex31V5 = 7 := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    semigrp_eval_alpha {6, 8, 10, 11, 13, 15} {0, 6, 8} 6 10 9 6 7

private lemma v6_facts :
    (∀ n, n ∈ ex31V6 ↔ n ∈ ({0, 8} : Finset ℕ) ∨ 10 ≤ n) ∧ ex31V6 ∈ concTwoFixedFrob 9 ∧
      ex31V6.numericalMultiplicity = 8 ∧
      ex31V6.minimalGenerators = ({8, 10, 11, 12, 13, 14, 15, 17} : Set ℕ) ∧
      ¬ IsIrreducibleNumerical ex31V6 ∧ alphaGap ex31V6 = 7 := by
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    semigrp_eval_alpha {8, 10, 11, 12, 13, 14, 15, 17} {0, 8} 8 10 9 8 7

private lemma erase_eq_of_mem {S T : AddSubmonoid ℕ} {x : ℕ}
    (hx : x ∈ S.minimalGenerators) (hiff : ∀ n, n ∈ T ↔ n ∈ S ∧ n ≠ x) :
    S.eraseMinGen x = T := by
  apply SetLike.coe_injective; ext n
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_eraseMinGen_iff hx, hiff]

private lemma ex31_erases :
    ex31V0.eraseMinGen 5 = ex31V1 ∧ ex31V0.eraseMinGen 6 = ex31V2 ∧
      ex31V0.eraseMinGen 7 = ex31V3 ∧ ex31V1.eraseMinGen 6 = ex31V4 ∧
      ex31V1.eraseMinGen 7 = ex31V5 ∧ ex31V4.eraseMinGen 7 = ex31V6 := by
  have f0 := v0_facts; have f1 := v1_facts; have f2 := v2_facts; have f3 := v3_facts
  have f4 := v4_facts; have f5 := v5_facts; have f6 := v6_facts
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact erase_eq_of_mem (by rw [f0.2.2.2]; simp) fun n ↦ by rw [f0.1, f1.1]; simp; omega
  · exact erase_eq_of_mem (by rw [f0.2.2.2]; simp) fun n ↦ by rw [f0.1, f2.1]; simp; omega
  · exact erase_eq_of_mem (by rw [f0.2.2.2]; simp) fun n ↦ by rw [f0.1, f3.1]; simp; omega
  · exact erase_eq_of_mem (by rw [f1.2.2.2.1]; simp) fun n ↦ by rw [f1.1, f4.1]; simp; omega
  · exact erase_eq_of_mem (by rw [f1.2.2.2.1]; simp) fun n ↦ by rw [f1.1, f5.1]; simp; omega
  · exact erase_eq_of_mem (by rw [f4.2.2.2.1]; simp) fun n ↦ by rw [f4.1, f6.1]; simp; omega

private lemma ex31_ne_delta_nine {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S)
    (hb : 0 < x ∧ x ≤ 9 := by decide) : S ≠ deltaSemigroup 9 := fun hEq ↦ by
  rw [hEq, mem_deltaSemigroup_iff] at hx; omega

private lemma frobClassChildren_nine_eq {T : AddSubmonoid ℕ} (A B C : Finset ℕ) (m a : ℕ)
    (hmem : ∀ n, n ∈ T ↔ n ∈ B ∨ 10 ≤ n) (hm : T.numericalMultiplicity = m)
    (hmin : T.minimalGenerators = (A : Set ℕ))
    (ha : ∀ x : ℕ, 9 < 2 * x → (IsIrreducibleNumerical T ∨ alphaGap T < x ↔ a < x))
    (hC : A.filter (fun x ↦ 9 < 2 * x ∧ x < 9 ∧ a < x ∧
      (((x - 1 ∈ B ∨ 10 ≤ x - 1) ∧ (x + 1 ∈ B ∨ 10 ≤ x + 1)) ∨ x = m)) = C)
    (hnd : ∀ x ∈ C, T.eraseMinGen x ≠ deltaSemigroup 9) :
    frobClassChildren 9 T = (fun x ↦ T.eraseMinGen x) '' (C : Set ℕ) := by
  ext Q; simp only [mem_frobClassChildren_iff, Set.mem_image, Finset.mem_coe, ← hC,
    Finset.mem_filter]; constructor
  · rintro ⟨x, hx, h2x, hx9, hal, hloc, _, rfl⟩
    rw [hmin, Finset.mem_coe] at hx; have h2x' : 9 < 2 * x := by omega
    rw [ha x h2x'] at hal; rw [hm, hmem, hmem] at hloc; exact ⟨x, ⟨hx, h2x', hx9, hal, hloc⟩, rfl⟩
  · rintro ⟨x, ⟨hx, h2x, hx9, hal, hloc⟩, rfl⟩
    have hxC : x ∈ C := hC ▸ Finset.mem_filter.mpr ⟨hx, h2x, hx9, hal, hloc⟩
    refine ⟨x, ?_, by omega, hx9, (ha x h2x).mpr hal, ?_, hnd x hxC, rfl⟩
    · rw [hmin]; exact Finset.mem_coe.mpr hx
    · rwa [hm, hmem, hmem]

private lemma frobClassChildren_nine_nonirred {T : AddSubmonoid ℕ} (A B C : Finset ℕ) (m a : ℕ)
    (hf : (∀ n, n ∈ T ↔ n ∈ B ∨ 10 ≤ n) ∧ T ∈ concTwoFixedFrob 9 ∧
      T.numericalMultiplicity = m ∧ T.minimalGenerators = ((A : Finset ℕ) : Set ℕ) ∧
      ¬ IsIrreducibleNumerical T ∧ alphaGap T = a)
    (hC : A.filter (fun x ↦ 9 < 2 * x ∧ x < 9 ∧ a < x ∧
      (((x - 1 ∈ B ∨ 10 ≤ x - 1) ∧ (x + 1 ∈ B ∨ 10 ≤ x + 1)) ∨ x = m)) = C := by decide)
    (hnd : ∀ x ∈ C, T.eraseMinGen x ≠ deltaSemigroup 9 := by simp) :
    frobClassChildren 9 T = (fun x ↦ T.eraseMinGen x) '' (C : Set ℕ) :=
  frobClassChildren_nine_eq A B C m a hf.1 hf.2.2.1 hf.2.2.2.1
    (fun x _ ↦ by rw [hf.2.2.2.2.2]; exact ⟨fun h ↦ h.resolve_left hf.2.2.2.2.1, Or.inr⟩) hC hnd

private lemma ex31_frobClassChildren_facts :
    frobClassChildren 9 ex31V0 = {ex31V1, ex31V2, ex31V3} ∧
      frobClassChildren 9 ex31V1 = {ex31V4, ex31V5} ∧ frobClassChildren 9 ex31V2 = ∅ ∧
      frobClassChildren 9 ex31V3 = ∅ ∧ frobClassChildren 9 ex31V4 = {ex31V6} ∧
      frobClassChildren 9 ex31V5 = ∅ ∧ frobClassChildren 9 ex31V6 = ∅ := by
  have f0 := v0_facts; have f1 := v1_facts; have f2 := v2_facts; have f3 := v3_facts
  have f4 := v4_facts; have f5 := v5_facts; have f6 := v6_facts; have her := ex31_erases
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [frobClassChildren_nine_eq {5, 6, 7, 8} {0, 5, 6, 7, 8} {5, 6, 7} 5 0 f0.1 f0.2.2.1
      (by simpa only [Finset.coe_insert, Finset.coe_singleton] using f0.2.2.2)
      (fun x hx ↦ ⟨fun _ ↦ by omega, fun _ ↦ Or.inl f0.2.1.2⟩) (by decide) ?_]
    · simp [her.1, her.2.1, her.2.2.1]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl | rfl)
      · rw [her.1]; exact ex31_ne_delta_nine ((f1.1 6).mpr (by decide))
      · rw [her.2.1]; exact ex31_ne_delta_nine ((f2.1 5).mpr (by decide))
      · rw [her.2.2.1]; exact ex31_ne_delta_nine ((f3.1 5).mpr (by decide))
  · rw [frobClassChildren_nine_nonirred {6, 7, 8, 10, 11} {0, 6, 7, 8} {6, 7} 6 5
      (by simpa only [Finset.coe_insert, Finset.coe_singleton] using f1) (hnd := ?_)]
    · simp [her.2.2.2.1, her.2.2.2.2.1]
    · simp only [Finset.mem_insert, Finset.mem_singleton]; rintro x (rfl | rfl)
      · rw [her.2.2.2.1]; exact ex31_ne_delta_nine ((f4.1 7).mpr (by decide))
      · rw [her.2.2.2.2.1]; exact ex31_ne_delta_nine ((f5.1 6).mpr (by decide))
  · rw [frobClassChildren_nine_nonirred {5, 7, 8, 11} {0, 5, 7, 8} ∅ 5 6
      (by simpa only [Finset.coe_insert, Finset.coe_singleton] using f2)]; simp
  · rw [frobClassChildren_nine_nonirred {5, 6, 8} {0, 5, 6, 8} ∅ 5 7
      (by simpa only [Finset.coe_insert, Finset.coe_singleton] using f3)]; simp
  · rw [frobClassChildren_nine_nonirred {7, 8, 10, 11, 12, 13} {0, 7, 8} {7} 7 6
      (by simpa only [Finset.coe_insert, Finset.coe_singleton] using f4) (hnd := ?_)]
    · simp [her.2.2.2.2.2]
    · simp only [Finset.mem_singleton]; rintro x rfl
      rw [her.2.2.2.2.2]; exact ex31_ne_delta_nine ((f6.1 8).mpr (by decide))
  · rw [frobClassChildren_nine_nonirred {6, 8, 10, 11, 13, 15} {0, 6, 8} ∅ 6 7
      (by simpa only [Finset.coe_insert, Finset.coe_singleton] using f5)]; simp
  · ext Q; rw [mem_frobClassChildren_iff]
    simp only [Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x hx _ hx9 ha _ hnd _
    rcases ha with hIrr | hlt
    · exact f6.2.2.2.2.1 hIrr
    · rw [f6.2.2.2.2.2] at hlt; rw [f6.2.2.2.1] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try omega
      exact hnd (erase_eq_of_mem (by rw [f6.2.2.2.1]; simp) fun n ↦ by
        rw [f6.1, mem_deltaSemigroup_iff]; simp; omega)

/-- Explicit enumeration of the equivalence class `concTwoClass 9 ⟨5, 6, 7, 8⟩` as a `7`-element
set of numerical semigroups of concentration `2` and Frobenius number `9`. -/
theorem concTwoClass_nine_closure_five_to_eight_eq :
    concTwoClass 9 (AddSubmonoid.closure ({5, 6, 7, 8} : Set ℕ)) =
      {AddSubmonoid.closure ({5, 6, 7, 8} : Set ℕ),
       AddSubmonoid.closure ({6, 7, 8, 10, 11} : Set ℕ),
       AddSubmonoid.closure ({5, 7, 8, 11} : Set ℕ), AddSubmonoid.closure ({5, 6, 8} : Set ℕ),
       AddSubmonoid.closure ({7, 8, 10, 11, 12, 13} : Set ℕ),
       AddSubmonoid.closure ({6, 8, 10, 11, 13, 15} : Set ℕ),
       AddSubmonoid.closure ({8, 10, 11, 12, 13, 14, 15, 17} : Set ℕ)} := by
  change concTwoClass 9 ex31V0 = {ex31V0, ex31V1, ex31V2, ex31V3, ex31V4, ex31V5, ex31V6}
  obtain ⟨hch0, hch1, hch2, hch3, hch4, hch5, hch6⟩ := ex31_frobClassChildren_facts
  have hl0 : algFrobClassStep 9 ex31V0 0 = {ex31V0} := rfl
  have hl1 : algFrobClassStep 9 ex31V0 1 = {ex31V1, ex31V2, ex31V3} := by
    rw [algFrobClassStep_succ, hl0, Set.biUnion_singleton, hch0]
  have hl2 : algFrobClassStep 9 ex31V0 2 = {ex31V4, ex31V5} := by
    rw [algFrobClassStep_succ, hl1]
    simp only [Set.biUnion_insert, Set.biUnion_singleton, hch1, hch2, hch3, Set.union_empty]
  have hl3 : algFrobClassStep 9 ex31V0 3 = {ex31V6} := by
    rw [algFrobClassStep_succ, hl2]
    simp only [Set.biUnion_insert, Set.biUnion_singleton, hch4, hch5, Set.union_empty]
  have hl4 : ∀ m, algFrobClassStep 9 ex31V0 (m + 4) = ∅ := fun m ↦ by
    induction m with
    | zero => rw [algFrobClassStep_succ, hl3, Set.biUnion_singleton, hch6]
    | succ m ih =>
      change algFrobClassStep 9 ex31V0 ((m + 4) + 1) = ∅
      rw [algFrobClassStep_succ, ih, Set.biUnion_empty]
  rw [← iUnion_algFrobClassStep_eq_concTwoClass (by decide) v0_facts.2.1]
  ext S; simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨(_ | _ | _ | _ | m), hS⟩
    · rw [hl0] at hS; simp [Set.mem_singleton_iff.mp hS]
    · rw [hl1] at hS; rcases hS with rfl | rfl | rfl <;> simp
    · rw [hl2] at hS; rcases hS with rfl | rfl <;> simp
    · rw [hl3] at hS; simp [Set.mem_singleton_iff.mp hS]
    · rw [hl4 m] at hS; exact absurd hS (Set.notMem_empty S)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, by rw [hl0]; simp⟩, ⟨1, by rw [hl1]; simp⟩, ⟨1, by rw [hl1]; simp⟩,
      ⟨1, by rw [hl1]; simp⟩, ⟨2, by rw [hl2]; simp⟩, ⟨2, by rw [hl2]; simp⟩,
      ⟨3, by rw [hl3]; simp⟩]

private lemma ex31_vertices_mem :
    ex31V0 ∈ concTwoClass 9 ex31V0 ∧ ex31V1 ∈ concTwoClass 9 ex31V0 ∧
      ex31V2 ∈ concTwoClass 9 ex31V0 ∧ ex31V3 ∈ concTwoClass 9 ex31V0 ∧
      ex31V4 ∈ concTwoClass 9 ex31V0 ∧ ex31V5 ∈ concTwoClass 9 ex31V0 ∧
      ex31V6 ∈ concTwoClass 9 ex31V0 := by
  have hEq : concTwoClass 9 ex31V0 = {ex31V0, ex31V1, ex31V2, ex31V3, ex31V4, ex31V5, ex31V6} :=
    concTwoClass_nine_closure_five_to_eight_eq
  rw [hEq]; simp

/-- Witness at `F = 9` (`Δ = ⟨5, 6, 7, 8⟩`) showing that an irreducible root
`Δ ∈ irredConcTwoFixedFrob 9` has `frobCompGaps Δ = ∅` yet admits a child `Δ.eraseMinGen 5` in
`frobClassTreeDigraph 9 Δ`, so the child condition must allow `IsIrreducibleNumerical T` alongside
`alphaGap T < x`. -/
theorem prop_thirty_irred_counterexample :
    let Δ := AddSubmonoid.closure ({5, 6, 7, 8} : Set ℕ)
    ∃ (hΔ : Δ ∈ irredConcTwoFixedFrob 9) (hch : Δ.eraseMinGen 5 ∈ concTwoClass 9 Δ),
      IsIrreducibleNumerical Δ ∧ frobCompGaps Δ = ∅ ∧
        ⟨Δ.eraseMinGen 5, hch⟩ ∈
          (frobClassTreeDigraph 9 Δ).childrenSet ⟨Δ, delta_mem_concTwoClass hΔ⟩ := by
  intro Δ; have hΔ := v0_facts.2.1; have hv := ex31_vertices_mem; have her := ex31_erases.1
  have hch : Δ.eraseMinGen 5 ∈ concTwoClass 9 Δ := by
    change ex31V0.eraseMinGen 5 ∈ _; rw [her]; exact hv.2.1
  refine ⟨hΔ, hch, hΔ.2, (isIrreducibleNumerical_iff_frobCompGaps_eq_empty hΔ.1.1).mp hΔ.2, ?_⟩
  rw [mem_childrenSet_frobClassTreeDigraph_iff (by decide)]
  exact ⟨5, by rw [v0_facts.2.2.2]; simp, by decide, by decide, Or.inl hΔ.2,
    Or.inr v0_facts.2.2.1.symm,
    by change ex31V0.eraseMinGen 5 ≠ _; rw [her]
       exact ex31_ne_delta_nine ((v1_facts.1 6).mpr (by decide)), rfl⟩

/-- Counterexample at `F = 5` (`T = ⟨4, 6, 7, 9⟩`, `x = 4`) showing that erasing
`x = T.numericalMultiplicity` from `T ∈ concTwoFixedFrob 5` with `alphaGap T < x < 5` and
`5 < 2 * x` can yield `T.eraseMinGen x = deltaSemigroup 5` of concentration `1 ≠ 2`. -/
theorem prop_thirty_delta_counterexample_five :
    let T := AddSubmonoid.closure ({4, 6, 7, 9} : Set ℕ)
    T ∈ concTwoFixedFrob 5 ∧ ¬ IsIrreducibleNumerical T ∧ alphaGap T = 3 ∧
      (3 : ℤ) < 4 ∧ (5 : ℤ) < 2 * (4 : ℤ) ∧ 4 < 5 ∧ 4 ∈ T.minimalGenerators ∧
      4 = T.numericalMultiplicity ∧ T.eraseMinGen 4 = deltaSemigroup 5 ∧
      numericalConcentration (T.eraseMinGen 4) = 1 ∧
      numericalConcentration (T.eraseMinGen 4) ≠ 2 := by
  intro T
  have h : (∀ n, n ∈ T ↔ n ∈ ({0, 4} : Finset ℕ) ∨ 6 ≤ n) ∧ T ∈ concTwoFixedFrob 5 ∧
      T.numericalMultiplicity = 4 ∧ T.minimalGenerators = ({4, 6, 7, 9} : Set ℕ) ∧
      ¬ IsIrreducibleNumerical T ∧ alphaGap T = 3 := by
    simpa only [Finset.coe_insert, Finset.coe_singleton] using
      semigrp_eval_alpha {4, 6, 7, 9} {0, 4} 4 6 5 4 3
  have her : T.eraseMinGen 4 = deltaSemigroup 5 := erase_eq_of_mem (by rw [h.2.2.2.1]; simp)
    fun n ↦ by rw [h.1, mem_deltaSemigroup_iff]; simp; omega
  have hconc1 : numericalConcentration (T.eraseMinGen 4) = 1 := by
    rw [her, deltaSemigroup_eq_halfLineSemigroup]; exact numericalConcentration_halfLineSemigroup 6
  exact ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2, by decide, by decide, by decide,
    by rw [h.2.2.2.1]; simp, h.2.2.1.symm, her, hconc1, by rw [hconc1]; decide⟩

/-- Counterexample at `F = 9` (`T = ⟨8, 10, 11, 12, 13, 14, 15, 17⟩`, `x = 8`) showing that
erasing `x = T.numericalMultiplicity` from `T ∈ concTwoFixedFrob 9` with `alphaGap T < x < 9` and
`9 < 2 * x` yields `T.eraseMinGen 8 = deltaSemigroup 9` of concentration `1 ≠ 2`. -/
theorem prop_thirty_delta_counterexample_nine :
    let T := AddSubmonoid.closure ({8, 10, 11, 12, 13, 14, 15, 17} : Set ℕ)
    T ∈ concTwoFixedFrob 9 ∧ ¬ IsIrreducibleNumerical T ∧ alphaGap T = 7 ∧
      (7 : ℤ) < 8 ∧ (9 : ℤ) < 2 * (8 : ℤ) ∧ 8 < 9 ∧ 8 ∈ T.minimalGenerators ∧
      8 = T.numericalMultiplicity ∧ T.eraseMinGen 8 = deltaSemigroup 9 ∧
      numericalConcentration (T.eraseMinGen 8) = 1 ∧
      numericalConcentration (T.eraseMinGen 8) ≠ 2 := by
  intro T; have f6 := v6_facts
  have her : T.eraseMinGen 8 = deltaSemigroup 9 := erase_eq_of_mem (by rw [f6.2.2.2.1]; simp)
    fun n ↦ by rw [f6.1, mem_deltaSemigroup_iff]; simp; omega
  have hconc1 : numericalConcentration (T.eraseMinGen 8) = 1 := by
    rw [her, deltaSemigroup_eq_halfLineSemigroup]; exact numericalConcentration_halfLineSemigroup 10
  exact ⟨f6.2.1, f6.2.2.2.2.1, f6.2.2.2.2.2, by decide, by decide, by decide,
    by rw [f6.2.2.2.1]; simp, f6.2.2.1.symm, her, hconc1, by rw [hconc1]; decide⟩

private lemma ne_of_mem_finset_ten {S T : AddSubmonoid ℕ} {B₁ B₂ : Finset ℕ}
    (h1 : ∀ n, n ∈ S ↔ n ∈ B₁ ∨ 10 ≤ n) (h2 : ∀ n, n ∈ T ↔ n ∈ B₂ ∨ 10 ≤ n)
    (hb1 : ∀ x ∈ B₁, x < 10) (hb2 : ∀ x ∈ B₂, x < 10) (hne : B₁ ≠ B₂) : S ≠ T := by
  rintro rfl; apply hne; ext x; constructor <;> intro hx
  · exact ((h2 x).mp ((h1 x).mpr (Or.inl hx))).resolve_right (not_le_of_gt (hb1 x hx))
  · exact ((h1 x).mp ((h2 x).mpr (Or.inl hx))).resolve_right (not_le_of_gt (hb2 x hx))

private lemma mem_of_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → ∀ a ∈ as, ∃ b ∈ bs, R a b
  | _, _, .nil, _, ha => nomatch ha
  | _, _, .cons hr htl, _, ha => (List.mem_cons.mp ha).elim
      (fun h ↦ ⟨_, List.mem_cons_self, h ▸ hr⟩)
      fun hm ↦ let ⟨b, hb, hrb⟩ := mem_of_forall₂ htl _ hm; ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

private lemma pairwise_ne_of_forall₂ {α β : Type*} {R : α → β → Prop}
    (hsep : ∀ {a₁ a₂ b₁ b₂}, R a₁ b₁ → R a₂ b₂ → b₁ ≠ b₂ → a₁ ≠ a₂) :
    ∀ {as : List α} {bs : List β}, List.Forall₂ R as bs → bs.Nodup → List.Pairwise (· ≠ ·) as
  | _, _, .nil, _ => .nil
  | _, _, .cons hr htl, hnd => .cons (fun a' ha' ↦
      let ⟨_, hb', hr'⟩ := mem_of_forall₂ htl a' ha'
      hsep hr hr' fun hEq ↦ (List.nodup_cons.mp hnd).1 (hEq ▸ hb'))
      (pairwise_ne_of_forall₂ hsep htl (List.nodup_cons.mp hnd).2)

/-- Complete verification of the rooted tree `frobClassTreeDigraph 9 ⟨5, 6, 7, 8⟩`: root
irreducibility, all `7` vertices, all `6` parent arcs and corresponding generator erasures, all `7`
children sets, and pairwise distinctness. -/
theorem example_thirtyone_tree_nine :
    let Δ := AddSubmonoid.closure ({5, 6, 7, 8} : Set ℕ)
    Δ ∈ irredConcTwoFixedFrob 9 ∧
    ∃ (h0 : Δ ∈ concTwoClass 9 Δ)
      (h1 : AddSubmonoid.closure ({6, 7, 8, 10, 11} : Set ℕ) ∈ concTwoClass 9 Δ)
      (h2 : AddSubmonoid.closure ({5, 7, 8, 11} : Set ℕ) ∈ concTwoClass 9 Δ)
      (h3 : AddSubmonoid.closure ({5, 6, 8} : Set ℕ) ∈ concTwoClass 9 Δ)
      (h4 : AddSubmonoid.closure ({7, 8, 10, 11, 12, 13} : Set ℕ) ∈ concTwoClass 9 Δ)
      (h5 : AddSubmonoid.closure ({6, 8, 10, 11, 13, 15} : Set ℕ) ∈ concTwoClass 9 Δ)
      (h6 : AddSubmonoid.closure ({8, 10, 11, 12, 13, 14, 15, 17} : Set ℕ) ∈ concTwoClass 9 Δ),
      let V := {S // S ∈ concTwoClass 9 Δ}
      let v0 : V := ⟨_, h0⟩; let v1 : V := ⟨_, h1⟩; let v2 : V := ⟨_, h2⟩; let v3 : V := ⟨_, h3⟩
      let v4 : V := ⟨_, h4⟩; let v5 : V := ⟨_, h5⟩; let v6 : V := ⟨_, h6⟩
      (frobClassTreeDigraph 9 Δ).Adj v1 v0 ∧ (frobClassTreeDigraph 9 Δ).Adj v2 v0 ∧
      (frobClassTreeDigraph 9 Δ).Adj v3 v0 ∧ (frobClassTreeDigraph 9 Δ).Adj v4 v1 ∧
      (frobClassTreeDigraph 9 Δ).Adj v5 v1 ∧ (frobClassTreeDigraph 9 Δ).Adj v6 v4 ∧
      v1.1 = v0.1.eraseMinGen 5 ∧ v2.1 = v0.1.eraseMinGen 6 ∧ v3.1 = v0.1.eraseMinGen 7 ∧
      v4.1 = v1.1.eraseMinGen 6 ∧ v5.1 = v1.1.eraseMinGen 7 ∧ v6.1 = v4.1.eraseMinGen 7 ∧
      Subtype.val '' (frobClassTreeDigraph 9 Δ).childrenSet v0 = {v1.1, v2.1, v3.1} ∧
      Subtype.val '' (frobClassTreeDigraph 9 Δ).childrenSet v1 = {v4.1, v5.1} ∧
      (frobClassTreeDigraph 9 Δ).childrenSet v2 = ∅ ∧
      (frobClassTreeDigraph 9 Δ).childrenSet v3 = ∅ ∧
      Subtype.val '' (frobClassTreeDigraph 9 Δ).childrenSet v4 = {v6.1} ∧
      (frobClassTreeDigraph 9 Δ).childrenSet v5 = ∅ ∧
      (frobClassTreeDigraph 9 Δ).childrenSet v6 = ∅ ∧
      List.Pairwise (· ≠ ·) [v0.1, v1.1, v2.1, v3.1, v4.1, v5.1, v6.1] := by
  intro Δ; have hΔ := v0_facts.2.1; have her := ex31_erases
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := ex31_vertices_mem
  obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hf6⟩ := ex31_frobClassChildren_facts
  refine ⟨hΔ, h0, h1, h2, h3, h4, h5, h6, ?_⟩; dsimp only
  have hch0 : Subtype.val '' (frobClassTreeDigraph 9 ex31V0).childrenSet ⟨ex31V0, h0⟩ =
      {ex31V1, ex31V2, ex31V3} := (coe_childrenSet_frobClassTreeDigraph_eq (by decide) _).trans hf0
  have hch1 : Subtype.val '' (frobClassTreeDigraph 9 ex31V0).childrenSet ⟨ex31V1, h1⟩ =
      {ex31V4, ex31V5} := (coe_childrenSet_frobClassTreeDigraph_eq (by decide) _).trans hf1
  have hch4 : Subtype.val '' (frobClassTreeDigraph 9 ex31V0).childrenSet ⟨ex31V4, h4⟩ =
      {ex31V6} := (coe_childrenSet_frobClassTreeDigraph_eq (by decide) _).trans hf4
  have emp_of_coe : ∀ (w : {S // S ∈ concTwoClass 9 ex31V0}),
      frobClassChildren 9 w.1 = ∅ → (frobClassTreeDigraph 9 ex31V0).childrenSet w = ∅ := by
    intro w hw; apply Set.image_eq_empty.mp
    rw [coe_childrenSet_frobClassTreeDigraph_eq (by decide) w, hw]
  have adj_of_ch : ∀ {U V : {S // S ∈ concTwoClass 9 ex31V0}} {X : Set (AddSubmonoid ℕ)},
      Subtype.val '' (frobClassTreeDigraph 9 ex31V0).childrenSet V = X →
      U.1 ∈ X → (frobClassTreeDigraph 9 ex31V0).Adj U V := by
    intro U V X hX hU; rw [← hX] at hU; obtain ⟨w, hw, hweq⟩ := hU
    rw [← (Subtype.ext hweq : w = U)]; exact Digraph.mem_childrenSet_iff.mp hw
  have hdist : List.Pairwise (· ≠ ·) [ex31V0, ex31V1, ex31V2, ex31V3, ex31V4, ex31V5, ex31V6] :=
    pairwise_ne_of_forall₂
      (R := fun S (B : Finset ℕ) ↦ (∀ n, n ∈ S ↔ n ∈ B ∨ 10 ≤ n) ∧ ∀ x ∈ B, x < 10)
      (fun hS hT hne ↦ ne_of_mem_finset_ten hS.1 hT.1 hS.2 hT.2 hne)
      (bs := [{0, 5, 6, 7, 8}, {0, 6, 7, 8}, {0, 5, 7, 8}, {0, 5, 6, 8}, {0, 7, 8},
        {0, 6, 8}, {0, 8}])
      (.cons ⟨v0_facts.1, by decide⟩ (.cons ⟨v1_facts.1, by decide⟩
        (.cons ⟨v2_facts.1, by decide⟩ (.cons ⟨v3_facts.1, by decide⟩
        (.cons ⟨v4_facts.1, by decide⟩ (.cons ⟨v5_facts.1, by decide⟩
        (.cons ⟨v6_facts.1, by decide⟩ .nil))))))) (by decide)
  exact ⟨adj_of_ch hch0 (Set.mem_insert _ _),
    adj_of_ch hch0 (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
    adj_of_ch hch0 (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)),
    adj_of_ch hch1 (Set.mem_insert _ _), adj_of_ch hch1 (Set.mem_insert_of_mem _ rfl),
    adj_of_ch hch4 rfl, her.1.symm, her.2.1.symm, her.2.2.1.symm, her.2.2.2.1.symm,
    her.2.2.2.2.1.symm, her.2.2.2.2.2.symm, hch0, hch1, emp_of_coe _ hf2, emp_of_coe _ hf3,
    hch4, emp_of_coe _ hf5, emp_of_coe _ hf6, hdist⟩

end CounterexamplesAndExampleNine

end Papers.arxiv_2103_16723
