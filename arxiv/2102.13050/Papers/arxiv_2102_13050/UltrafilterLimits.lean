module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Machiel van Frankenhuijsen, Clayton Moore
   Williams, "The Fractal Dimension of Product Sets", arXiv:2102.13050 (v2),
   https://arxiv.org/abs/2102.13050. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.BoundedUltralimit
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.Zorn
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Filters, Ultrafilters, and Non-standard Real Limits

This module formalizes Section 3.1 ("Filters and Ultrafilters") and Section 3.2 ("Using
Ultrafilters to Define Limits") of Machiel van Frankenhuijsen and Clayton Moore Williams,
*The Fractal Dimension of Product Sets* (arXiv:2102.13050v2).

## Main declarations

* `isFree_iff_sdiff_finite`: equivalence between `Ultrafilter.IsFree` and closure under
  subtraction of finite sets.
* `mem_or_mem_of_union_mem`: ultrafilter dichotomy on binary unions.
* `sUnionChainFilter`, `mem_sUnionChainFilter_iff`, `sUnionChainFilter_le`,
  `sUnionChainFilter_neBot`, `sUnionChainFilter_le_cofinite`: union of a nonempty chain of filters
  ordered by set-family inclusion, preserving properness and refinement of `Filter.cofinite`.
* `exists_nonprincipal_ultrafilter`: Zorn's-lemma existence of a free ultrafilter on every infinite
  type, proved via `sUnionChainFilter`.
* `IsNestedIntervalConvergingTo`, `IsUltrafilterNestedLimit`: nested bounded-set specification of
  the algorithmic ultrafilter limit of a real sequence.
* `bisectionBounds`, `bisectionInterval`, `bisectionInterval_preimage_mem`, `bisectionBounds_width`,
  `isUltrafilterNestedLimit_bisection`, `isUltrafilterNestedLimit_bisection_of_Ioo`: explicit
  midpoint-bisection construction producing a nested sequence of half-open intervals converging to
  `(Q : Filter ℕ).limUnder a` (with open-interval initialization corollary).
* `isUltrafilterNestedLimit_unique`, `IsUltrafilterNestedLimit.eq_limUnder`: uniqueness of
  nested-interval ultrafilter limits and identification with `Filter.limUnder`.
* `limUnder_eq_iff_forall_Ioo_mem`, `limUnder_eq_iff_forall_open_interval`: open-interval
  neighborhood characterizations of the ultrafilter limit of a bounded real sequence (over bounded
  open intervals `(u, v)` and over all open intervals `U` containing `l`).
* `limUnder_closed_interval_counterexample`: counterexample demonstrating why the inverse-image
  characterization of nonstandard limits requires open intervals rather than closed or half-open
  intervals containing `l`.
* `limUnder_add_eq_of_isBounded`: additivity of `Filter.limUnder` for bounded real sequences.
* `nonstdFunLimit`, `nonstdFunLimitMap`, `nonstdFunLimitMap_eq_nonstdFunLimit`,
  `tendsto_nonstdFunLimitMap_of_isBounded`: ultrafilter limits of functions along a sequence (both
  real-valued and general proper-metric-valued), with eventual-boundedness convergence, algebraic
  homomorphism laws, compatibility with right-hand limits at `0`, and `liminf`/`limsup` comparison
  inequalities.

## Source correspondence

* `main.tex` (arXiv:2102.13050v2):
  - Section 3.1, Definition 3.2 (`\label{defintion nonprinc uf}`, property 5):
    `isFree_iff_sdiff_finite`
  - Section 3.1, Lemma 3.3: `mem_or_mem_of_union_mem`
  - Section 3.1, Lemma 3.4: `sUnionChainFilter`, `mem_sUnionChainFilter_iff`,
    `sUnionChainFilter_le`, `sUnionChainFilter_neBot`, `sUnionChainFilter_le_cofinite`
  - Section 3.1, Lemma 3.5: `exists_nonprincipal_ultrafilter`
  - Section 3.2, Algorithm 3.1 (`\label{algorithm defn of nonstd limit}`, lines 341–346):
    `IsNestedIntervalConvergingTo`, `IsUltrafilterNestedLimit`, `bisectionBounds`,
    `bisectionInterval`, `bisectionInterval_preimage_mem`, `bisectionBounds_width`,
    `isUltrafilterNestedLimit_bisection`, `isUltrafilterNestedLimit_bisection_of_Ioo`,
    `isUltrafilterNestedLimit_unique`, `IsUltrafilterNestedLimit.eq_limUnder`
  - Section 3.2, Theorem 3.6 (`\label{inverse image characterization of nonstandard limits}`,
    lines 351–359): `limUnder_eq_iff_forall_Ioo_mem`, `limUnder_eq_iff_forall_open_interval`,
    `limUnder_closed_interval_counterexample`
  - Section 3.2, Lemma 3.7 (`\label{algebra homomorphism}`, lines 361–368):
    `limUnder_add_eq_of_isBounded`, `tendsto_limUnder_of_eventually_bounded`,
    `limUnder_add_of_eventually_bounded`, `limUnder_mul_of_eventually_bounded`,
    `limUnder_max_of_eventually_bounded`, `limUnder_le_of_eventually_bounded`,
    `limUnder_congr_eventually`, `nonstdFunLimit_add`
  - Section 3.2, Definition 3.8 (lines 372–374) and right-hand limit/extrema comparisons:
    `nonstdFunLimit`, `nonstdFunLimitMap`, `nonstdFunLimitMap_def`,
    `nonstdFunLimitMap_eq_nonstdFunLimit`, `tendsto_nonstdFunLimitMap_of_isBounded`,
    `nonstdFunLimit_eq_of_tendsto_nhdsGT`, `liminf_le_nonstdFunLimit`, `nonstdFunLimit_le_limsup`
-/

@[expose] public section

namespace Papers.arxiv_2102_13050

open Filter Set Topology

section FiltersAndUltrafilters

/-- An ultrafilter `Q` on `X` is free if and only if removing any finite subset from a member set
of `Q` leaves a set in `Q`. -/
theorem isFree_iff_sdiff_finite {X : Type*} (Q : Ultrafilter X) :
    Q.IsFree ↔ ∀ A B : Set X, A ∈ Q → B.Finite → A \ B ∈ Q := by
  rw [Ultrafilter.isFree_iff_compl_mem_of_finite]
  refine ⟨fun h A B hA hB ↦ ?_, fun h B hB ↦ ?_⟩
  · exact Filter.inter_mem hA (h B hB)
  · have hmem : Set.univ \ B ∈ Q := h Set.univ B Filter.univ_mem hB
    rwa [Set.compl_eq_univ_sdiff]

/-- If the union of two sets belongs to an ultrafilter `Q`, then at least one of the two sets
belongs to `Q`. -/
theorem mem_or_mem_of_union_mem {X : Type*} (Q : Ultrafilter X) {A B : Set X}
    (h : A ∪ B ∈ Q) : A ∈ Q ∨ B ∈ Q :=
  (Ultrafilter.union_mem_iff (f := Q)).mp h

/-- The filter whose member sets are the union of the member sets of a nonempty chain of filters
ordered by set-family inclusion (`C.Nonempty` ensures `Set.univ` belongs to the union). -/
def sUnionChainFilter {X : Type*} (C : Set (Filter X)) (hC : C.Nonempty)
    (hchain : IsChain (fun F G : Filter X ↦ F.sets ⊆ G.sets) C) : Filter X where
  sets := ⋃ F ∈ C, F.sets
  univ_sets := by
    obtain ⟨F, hF⟩ := hC
    exact Set.mem_biUnion hF F.univ_sets
  sets_of_superset := by
    intro A B hA hAB
    obtain ⟨F, hF, hAF⟩ := Set.mem_iUnion₂.mp hA
    exact Set.mem_biUnion hF (F.sets_of_superset hAF hAB)
  inter_sets := by
    intro A B hA hB
    obtain ⟨F, hF, hAF⟩ := Set.mem_iUnion₂.mp hA
    obtain ⟨G, hG, hBG⟩ := Set.mem_iUnion₂.mp hB
    rcases hchain.total hF hG with hFG | hGF
    · exact Set.mem_biUnion hG (G.inter_sets (hFG hAF) hBG)
    · exact Set.mem_biUnion hF (F.inter_sets hAF (hGF hBG))

/-- Membership characterization for `sUnionChainFilter`. -/
@[simp, grind =]
theorem mem_sUnionChainFilter_iff {X : Type*} {C : Set (Filter X)} (hC : C.Nonempty)
    (hchain : IsChain (fun F G : Filter X ↦ F.sets ⊆ G.sets) C) {A : Set X} :
    A ∈ sUnionChainFilter C hC hchain ↔ ∃ F ∈ C, A ∈ F := by
  change A ∈ ⋃ F ∈ C, F.sets ↔ ∃ F ∈ C, A ∈ F
  simp

/-- The union filter `sUnionChainFilter` is refined by (hence `≤`) every filter in the chain
`C`. -/
theorem sUnionChainFilter_le {X : Type*} {C : Set (Filter X)} (hC : C.Nonempty)
    (hchain : IsChain (fun F G : Filter X ↦ F.sets ⊆ G.sets) C) :
    ∀ F ∈ C, sUnionChainFilter C hC hchain ≤ F := by
  intro F hF A hA
  exact (mem_sUnionChainFilter_iff hC hchain).mpr ⟨F, hF, hA⟩

/-- The union of a nonempty chain of proper (`NeBot`) filters is proper (`NeBot`). -/
theorem sUnionChainFilter_neBot {X : Type*} {C : Set (Filter X)} (hC : C.Nonempty)
    (hchain : IsChain (fun F G : Filter X ↦ F.sets ⊆ G.sets) C)
    (hne : ∀ F ∈ C, F.NeBot) :
    (sUnionChainFilter C hC hchain).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hempty : (∅ : Set X) ∈ sUnionChainFilter C hC hchain := by
    rw [hbot]
    exact Filter.mem_bot
  obtain ⟨F, hF, hFempty⟩ := (mem_sUnionChainFilter_iff hC hchain).mp hempty
  exact (hne F hF).ne (Filter.empty_mem_iff_bot.mp hFempty)

/-- If every filter in a nonempty chain refines `Filter.cofinite`, then so does their union filter.
-/
theorem sUnionChainFilter_le_cofinite {X : Type*} {C : Set (Filter X)} (hC : C.Nonempty)
    (hchain : IsChain (fun F G : Filter X ↦ F.sets ⊆ G.sets) C)
    (hcof : ∀ F ∈ C, F ≤ Filter.cofinite) :
    sUnionChainFilter C hC hchain ≤ Filter.cofinite := by
  have ⟨F, hF⟩ := hC
  exact (sUnionChainFilter_le hC hchain F hF).trans (hcof F hF)

/-- Every infinite type admits a non-principal (free) proper ultrafilter, proved via Zorn's lemma
applied to proper filters refining `Filter.cofinite` using `sUnionChainFilter`. -/
theorem exists_nonprincipal_ultrafilter (X : Type*) [Infinite X] :
    ∃ Q : Ultrafilter X, Q.IsFree := by
  let S : Set (Filter X) := {F : Filter X | F.NeBot ∧ F ≤ Filter.cofinite}
  have hS_cof : (Filter.cofinite : Filter X) ∈ S := ⟨Filter.cofinite_neBot, le_rfl⟩
  have hchain_lb : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ F ∈ C,
      ∃ lb ∈ S, ∀ G ∈ C, lb ≤ G := by
    intro C hCS hchain F₀ hF₀
    have hC : C.Nonempty := ⟨F₀, hF₀⟩
    have hchain_sub : IsChain (fun F G : Filter X ↦ F.sets ⊆ G.sets) C := by
      intro F hF G hG hFG
      rcases hchain hF hG hFG with hle | hge
      · exact Or.inr fun A hA ↦ hle hA
      · exact Or.inl fun A hA ↦ hge hA
    refine ⟨sUnionChainFilter C hC hchain_sub, ?_, ?_⟩
    · exact ⟨sUnionChainFilter_neBot hC hchain_sub fun F hF ↦ (hCS hF).1,
        sUnionChainFilter_le_cofinite hC hchain_sub fun F hF ↦ (hCS hF).2⟩
    · exact sUnionChainFilter_le hC hchain_sub
  obtain ⟨M, _, hMS, hMmin⟩ :=
    zorn_ge_nonempty₀ S (fun C hCS hchain F hF ↦
      hchain_lb C hCS hchain.symm F hF) Filter.cofinite hS_cof
  have hM_ne : M.NeBot := hMS.1
  have hM_cof : M ≤ Filter.cofinite := hMS.2
  have hM_dich : ∀ A : Set X, A ∈ M ∨ Aᶜ ∈ M := by
    intro A
    by_contra h
    push Not at h
    obtain ⟨hA, hAc⟩ := h
    let T : Filter X :=
      { sets := {U : Set X | A ∪ U ∈ M}
        univ_sets := by
          change A ∪ Set.univ ∈ M
          rw [Set.union_univ]
          exact Filter.univ_mem
        sets_of_superset := fun {U V} hU hUV ↦
          M.sets_of_superset hU (Set.union_subset_union_right A hUV)
        inter_sets := fun {U V} hU hV ↦ by
          change A ∪ (U ∩ V) ∈ M
          rw [Set.union_inter_distrib_left]
          exact M.inter_sets hU hV }
    have hT_le_M : T ≤ M := fun U hU ↦
      M.sets_of_superset hU Set.subset_union_right
    have hT_ne : T.NeBot := by
      rw [Filter.neBot_iff]
      intro hbot
      have hempty : (∅ : Set X) ∈ T := by
        rw [hbot]
        exact Filter.mem_bot
      have hA_mem : A ∈ M := by
        simpa [T] using hempty
      exact hA hA_mem
    have hT_cof : T ≤ Filter.cofinite := hT_le_M.trans hM_cof
    have hT_in_S : T ∈ S := ⟨hT_ne, hT_cof⟩
    have hM_le_T : M ≤ T := hMmin hT_in_S hT_le_M
    have hAc_in_T : Aᶜ ∈ T := by
      change A ∪ Aᶜ ∈ M
      rw [Set.union_compl_self]
      exact Filter.univ_mem
    exact hAc (hM_le_T hAc_in_T)
  have hcompl_iff : ∀ s : Set X, sᶜ ∉ M ↔ s ∈ M := by
    intro s
    refine ⟨fun hsc ↦ (hM_dich s).resolve_right hsc, fun hs hsc ↦ ?_⟩
    have hempty : (∅ : Set X) ∈ M := by
      simpa [Set.inter_compl_self] using M.inter_sets hs hsc
    exact hM_ne.ne (Filter.empty_mem_iff_bot.mp hempty)
  refine ⟨Ultrafilter.ofComplNotMemIff M hcompl_iff, ?_⟩
  rw [Ultrafilter.isFree_iff]
  exact hM_cof

end FiltersAndUltrafilters

section AlgorithmicUltrafilterLimits

/-- A sequence `U : ℕ → Set ℝ` of subsets of `ℝ` is a nested family converging to `l : ℝ` if it is
antitone, consists of bounded sets whose closures all contain `l`, and has diameters tending to `0`.
-/
def IsNestedIntervalConvergingTo (U : ℕ → Set ℝ) (l : ℝ) : Prop :=
  Antitone U ∧ (∀ i, Bornology.IsBounded (U i)) ∧ (∀ i, l ∈ closure (U i)) ∧
    Filter.Tendsto (fun i ↦ Metric.diam (U i)) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsNestedIntervalConvergingTo`. -/
theorem isNestedIntervalConvergingTo_def (U : ℕ → Set ℝ) (l : ℝ) :
    IsNestedIntervalConvergingTo U l =
      (Antitone U ∧ (∀ i, Bornology.IsBounded (U i)) ∧ (∀ i, l ∈ closure (U i)) ∧
        Filter.Tendsto (fun i ↦ Metric.diam (U i)) Filter.atTop (𝓝 0)) :=
  rfl

/-- Logical equivalence unfolding `IsNestedIntervalConvergingTo`. -/
@[simp, grind =]
theorem isNestedIntervalConvergingTo_iff (U : ℕ → Set ℝ) (l : ℝ) :
    IsNestedIntervalConvergingTo U l ↔
      Antitone U ∧ (∀ i, Bornology.IsBounded (U i)) ∧ (∀ i, l ∈ closure (U i)) ∧
        Filter.Tendsto (fun i ↦ Metric.diam (U i)) Filter.atTop (𝓝 0) :=
  Iff.rfl

/-- A real number `l` is realized as a nested-interval `Q`-limit of a sequence `a : ℕ → ℝ` via a
nested family `U : ℕ → Set ℝ` if `U` converges to `l` in the sense of
`IsNestedIntervalConvergingTo` and `a ⁻¹' U i ∈ Q` for every `i`. -/
def IsUltrafilterNestedLimit (Q : Ultrafilter ℕ) (a : ℕ → ℝ) (U : ℕ → Set ℝ) (l : ℝ) : Prop :=
  IsNestedIntervalConvergingTo U l ∧ ∀ i, a ⁻¹' U i ∈ Q

/-- Definitional unfolding of `IsUltrafilterNestedLimit`. -/
theorem isUltrafilterNestedLimit_def (Q : Ultrafilter ℕ) (a : ℕ → ℝ) (U : ℕ → Set ℝ) (l : ℝ) :
    IsUltrafilterNestedLimit Q a U l =
      (IsNestedIntervalConvergingTo U l ∧ ∀ i, a ⁻¹' U i ∈ Q) :=
  rfl

/-- Logical equivalence unfolding `IsUltrafilterNestedLimit`. -/
@[simp, grind =]
theorem isUltrafilterNestedLimit_iff (Q : Ultrafilter ℕ) (a : ℕ → ℝ) (U : ℕ → Set ℝ) (l : ℝ) :
    IsUltrafilterNestedLimit Q a U l ↔
      IsNestedIntervalConvergingTo U l ∧ ∀ i, a ⁻¹' U i ∈ Q :=
  Iff.rfl

/-- Recursive endpoint pair `(xₙ, zₙ)` produced by midpoint bisection of `[x₀, z₀)` according to
which half has `a`-preimage in the ultrafilter `Q`. -/
noncomputable def bisectionBounds (Q : Ultrafilter ℕ) (a : ℕ → ℝ) (x₀ z₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, z₀)
  | n + 1 =>
      let p := bisectionBounds Q a x₀ z₀ n
      let m := (p.1 + p.2) / 2
      @ite (ℝ × ℝ) (a ⁻¹' Set.Ico p.1 m ∈ Q) (Classical.dec _) (p.1, m) (m, p.2)

/-- The `n`-th half-open bisection interval `[xₙ, zₙ)` associated to `bisectionBounds`. -/
noncomputable def bisectionInterval (Q : Ultrafilter ℕ) (a : ℕ → ℝ) (x₀ z₀ : ℝ) (n : ℕ) :
    Set ℝ :=
  Set.Ico (bisectionBounds Q a x₀ z₀ n).1 (bisectionBounds Q a x₀ z₀ n).2

/-- Definitional unfolding of `bisectionInterval`. -/
theorem bisectionInterval_def (Q : Ultrafilter ℕ) (a : ℕ → ℝ) (x₀ z₀ : ℝ) (n : ℕ) :
    bisectionInterval Q a x₀ z₀ n =
      Set.Ico (bisectionBounds Q a x₀ z₀ n).1 (bisectionBounds Q a x₀ z₀ n).2 :=
  rfl

/-- Base step of `bisectionBounds`. -/
@[simp, grind =]
theorem bisectionBounds_zero (Q : Ultrafilter ℕ) (a : ℕ → ℝ) (x₀ z₀ : ℝ) :
    bisectionBounds Q a x₀ z₀ 0 = (x₀, z₀) :=
  rfl

/-- Recursive step of `bisectionBounds`. -/
theorem bisectionBounds_succ (Q : Ultrafilter ℕ) (a : ℕ → ℝ) (x₀ z₀ : ℝ) (n : ℕ) :
    bisectionBounds Q a x₀ z₀ (n + 1) =
      let p := bisectionBounds Q a x₀ z₀ n
      let m := (p.1 + p.2) / 2
      @ite (ℝ × ℝ) (a ⁻¹' Set.Ico p.1 m ∈ Q) (Classical.dec _) (p.1, m) (m, p.2) :=
  rfl

/-- Width formula for the `n`-th bisection interval: `zₙ - xₙ = (z₀ - x₀) / 2 ^ n`. -/
theorem bisectionBounds_width (Q : Ultrafilter ℕ) (a : ℕ → ℝ) (x₀ z₀ : ℝ) (n : ℕ) :
    (bisectionBounds Q a x₀ z₀ n).2 - (bisectionBounds Q a x₀ z₀ n).1 =
      (z₀ - x₀) / (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [bisectionBounds_succ]
      dsimp only
      split_ifs <;>
        · dsimp only
          rw [pow_succ, ← div_div]
          linarith

private lemma bisectionBounds_lt (Q : Ultrafilter ℕ) (a : ℕ → ℝ) {x₀ z₀ : ℝ}
    (hxz : x₀ < z₀) (n : ℕ) :
    (bisectionBounds Q a x₀ z₀ n).1 < (bisectionBounds Q a x₀ z₀ n).2 := by
  have hw := bisectionBounds_width Q a x₀ z₀ n
  have hpos : 0 < (z₀ - x₀) / (2 : ℝ) ^ n := div_pos (sub_pos.mpr hxz) (by positivity)
  linarith

private lemma bisectionInterval_antitone (Q : Ultrafilter ℕ) (a : ℕ → ℝ) {x₀ z₀ : ℝ}
    (hxz : x₀ < z₀) : Antitone (bisectionInterval Q a x₀ z₀) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hlt := bisectionBounds_lt Q a hxz n
  rw [bisectionInterval_def, bisectionInterval_def, bisectionBounds_succ]
  dsimp only
  split_ifs
  · exact Set.Ico_subset_Ico le_rfl (by linarith)
  · exact Set.Ico_subset_Ico (by linarith) le_rfl

/-- If `x₀ < z₀` and `a ⁻¹' Set.Ico x₀ z₀ ∈ Q`, then every bisection interval has `a`-preimage
in `Q`. -/
theorem bisectionInterval_preimage_mem (Q : Ultrafilter ℕ) (a : ℕ → ℝ) {x₀ z₀ : ℝ}
    (hxz : x₀ < z₀) (h0 : a ⁻¹' Set.Ico x₀ z₀ ∈ Q) :
    ∀ n, a ⁻¹' bisectionInterval Q a x₀ z₀ n ∈ Q := by
  intro n
  induction n with
  | zero => simpa [bisectionInterval_def] using h0
  | succ n ih =>
      have hlt := bisectionBounds_lt Q a hxz n
      set p := bisectionBounds Q a x₀ z₀ n with hp
      set m := (p.1 + p.2) / 2 with hm
      have h1m : p.1 ≤ m := by rw [hm]; linarith
      have hm2 : m ≤ p.2 := by rw [hm]; linarith
      have hsplit : Set.Ico p.1 p.2 = Set.Ico p.1 m ∪ Set.Ico m p.2 :=
        (Set.Ico_union_Ico_eq_Ico h1m hm2).symm
      have hunion : a ⁻¹' Set.Ico p.1 m ∪ a ⁻¹' Set.Ico m p.2 ∈ Q := by
        rw [← Set.preimage_union, ← hsplit]
        simpa [bisectionInterval_def, hp] using ih
      rw [bisectionInterval_def, bisectionBounds_succ]
      dsimp only
      split_ifs with hleft
      · exact hleft
      · exact (mem_or_mem_of_union_mem Q hunion).resolve_left hleft

/-- Any nested-interval `Q`-limit of a sequence `a : ℕ → ℝ` equals `(Q : Filter ℕ).limUnder a`. -/
theorem IsUltrafilterNestedLimit.eq_limUnder {Q : Ultrafilter ℕ} {a : ℕ → ℝ} {U : ℕ → Set ℝ}
    {l : ℝ} (hU : IsUltrafilterNestedLimit Q a U l) :
    (Q : Filter ℕ).limUnder a = l := by
  obtain ⟨⟨_, hbdd, hl_cl, hdiam⟩, hmem⟩ := hU
  refine Ultrafilter.limUnder_eq_of_forall_dist_le fun ε hε ↦ ?_
  have hev : ∀ᶠ i in Filter.atTop, Metric.diam (U i) < ε / 2 :=
    hdiam.eventually (Iio_mem_nhds (half_pos hε))
  obtain ⟨i, hi⟩ := hev.exists
  filter_upwards [hmem i] with n hn
  have hdist_le : dist (a n) l ≤ Metric.diam (U i) := by
    have hcl_mem : a n ∈ closure (U i) := subset_closure hn
    have hcl_diam : dist (a n) l ≤ Metric.diam (closure (U i)) :=
      Metric.dist_le_diam_of_mem (hbdd i).closure hcl_mem (hl_cl i)
    rwa [Metric.diam_closure] at hcl_diam
  linarith

/-- Uniqueness of the nested-interval `Q`-limit: any two nested families of bounded sets with
`a`-preimages in `Q` converge to the same real limit. -/
theorem isUltrafilterNestedLimit_unique {Q : Ultrafilter ℕ} {a : ℕ → ℝ} {U V : ℕ → Set ℝ}
    {l l' : ℝ} (hU : IsUltrafilterNestedLimit Q a U l)
    (hV : IsUltrafilterNestedLimit Q a V l') : l = l' :=
  hU.eq_limUnder.symm.trans hV.eq_limUnder

/-- If `x₀ < z₀` and `a ⁻¹' Set.Ico x₀ z₀ ∈ Q`, then the bisection intervals
`bisectionInterval Q a x₀ z₀` witness `(Q : Filter ℕ).limUnder a` as a nested-interval `Q`-limit
of `a`. -/
theorem isUltrafilterNestedLimit_bisection (Q : Ultrafilter ℕ) (a : ℕ → ℝ) {x₀ z₀ : ℝ}
    (hxz : x₀ < z₀) (h0 : a ⁻¹' Set.Ico x₀ z₀ ∈ Q) :
    IsUltrafilterNestedLimit Q a (bisectionInterval Q a x₀ z₀) ((Q : Filter ℕ).limUnder a) := by
  have hpre : ∀ n, a ⁻¹' bisectionInterval Q a x₀ z₀ n ∈ Q :=
    bisectionInterval_preimage_mem Q a hxz h0
  have hmem_map : Set.Icc x₀ z₀ ∈ Q.map a := by
    refine Filter.mem_map.mpr ?_
    exact Filter.mem_of_superset h0 fun n hn ↦ Set.Ico_subset_Icc_self hn
  obtain ⟨l, _, hl_le⟩ :=
    (isCompact_Icc (a := x₀) (b := z₀)).ultrafilter_le_nhds' (Q.map a) hmem_map
  have htend : Filter.Tendsto a (Q : Filter ℕ) (𝓝 l) := hl_le
  have hlim : (Q : Filter ℕ).limUnder a = l := htend.limUnder_eq
  rw [hlim]
  refine ⟨⟨bisectionInterval_antitone Q a hxz, ?_, ?_, ?_⟩, hpre⟩
  · intro i
    rw [bisectionInterval_def]
    exact Metric.isBounded_Ico _ _
  · intro i
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hball : a ⁻¹' Metric.ball l ε ∈ Q := htend (Metric.ball_mem_nhds l hε)
    have hinter : a ⁻¹' bisectionInterval Q a x₀ z₀ i ∩ a ⁻¹' Metric.ball l ε ∈ Q :=
      Filter.inter_mem (hpre i) hball
    obtain ⟨n, hnU, hnb⟩ := Ultrafilter.nonempty_of_mem hinter
    exact ⟨a n, hnU, by simpa [Metric.mem_ball, dist_comm] using hnb⟩
  · have hdiam_eq : (fun i ↦ Metric.diam (bisectionInterval Q a x₀ z₀ i)) =
        fun i ↦ (z₀ - x₀) * ((1 / 2 : ℝ) ^ i) := by
      funext i
      have hlt := bisectionBounds_lt Q a hxz i
      rw [bisectionInterval_def, Real.diam_Ico hlt.le, bisectionBounds_width]
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hdiam_eq]
    have hpow : Filter.Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) ^ i) Filter.atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa using hpow.const_mul (z₀ - x₀)

/-- Open-interval initialization corollary for the midpoint-bisection limit construction:
if `x₀ < z₀` and `a n ∈ Set.Ioo x₀ z₀` for all `n`, then `bisectionInterval Q a x₀ z₀` witnesses
`(Q : Filter ℕ).limUnder a` as a nested-interval `Q`-limit of `a`. -/
theorem isUltrafilterNestedLimit_bisection_of_Ioo (Q : Ultrafilter ℕ) (a : ℕ → ℝ)
    {x₀ z₀ : ℝ} (hxz : x₀ < z₀) (h0 : ∀ n, a n ∈ Set.Ioo x₀ z₀) :
    IsUltrafilterNestedLimit Q a (bisectionInterval Q a x₀ z₀) ((Q : Filter ℕ).limUnder a) :=
  isUltrafilterNestedLimit_bisection Q a hxz
    (Filter.Eventually.of_forall fun n ↦ Set.Ioo_subset_Ico_self (h0 n))

/-- Open-interval characterization of the ultrafilter limit of a bounded real sequence:
`(Q : Filter ℕ).limUnder a = l` if and only if `a ⁻¹' Set.Ioo u v ∈ Q` for every open interval
`(u, v)` containing `l`. -/
theorem limUnder_eq_iff_forall_Ioo_mem {Q : Ultrafilter ℕ} {a : ℕ → ℝ}
    (ha : Bornology.IsBounded (Set.range a)) (l : ℝ) :
    (Q : Filter ℕ).limUnder a = l ↔ ∀ u v : ℝ, u < l → l < v → a ⁻¹' Set.Ioo u v ∈ Q := by
  refine ⟨fun hl u v hul hlv ↦ ?_, fun hIoo ↦ ?_⟩
  · have htend : Filter.Tendsto a (Q : Filter ℕ) (𝓝 l) := by
      simpa [hl] using ha.tendsto_limUnder_ultrafilter Q
    exact htend (Ioo_mem_nhds hul hlv)
  · refine Ultrafilter.limUnder_eq_of_forall_dist_le fun ε hε ↦ ?_
    filter_upwards [hIoo (l - ε) (l + ε) (by linarith) (by linarith)] with n hn
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [hn.1], by linarith [hn.2]⟩

/-- Full open-interval inverse-image characterization of the ultrafilter limit of a bounded real
sequence: `(Q : Filter ℕ).limUnder a = l` if and only if `a ⁻¹' U ∈ Q` for every open interval `U`
(bounded or unbounded, i.e., `IsOpen U ∧ U.OrdConnected`) containing `l`. -/
theorem limUnder_eq_iff_forall_open_interval {Q : Ultrafilter ℕ} {a : ℕ → ℝ}
    (ha : Bornology.IsBounded (Set.range a)) (l : ℝ) :
    (Q : Filter ℕ).limUnder a = l ↔
      ∀ U : Set ℝ, IsOpen U → U.OrdConnected → l ∈ U → a ⁻¹' U ∈ Q := by
  refine ⟨fun hl U hU_open _ hlU ↦ ?_, fun hU ↦ ?_⟩
  · have htend : Filter.Tendsto a (Q : Filter ℕ) (𝓝 l) :=
      hl ▸ ha.tendsto_limUnder_ultrafilter Q
    exact htend (hU_open.mem_nhds hlU)
  · exact (limUnder_eq_iff_forall_Ioo_mem ha l).mpr fun u v hul hlv ↦
      hU (Set.Ioo u v) isOpen_Ioo Set.ordConnected_Ioo ⟨hul, hlv⟩

/-- Counterexample demonstrating why the inverse-image characterization of ultrafilter limits
requires open intervals rather than closed or half-open intervals containing `l`: for
`a n = -(1 / (n + 1))` and any free ultrafilter `Q` on `ℕ`, `a` is bounded with `Q`-limit
`0 ∈ [0, 1]`, yet `a ⁻¹' [0, 1] ∉ Q`. -/
theorem limUnder_closed_interval_counterexample {Q : Ultrafilter ℕ} (hQ : Q.IsFree) :
    let a : ℕ → ℝ := fun n ↦ -(1 / ((n : ℝ) + 1))
    Bornology.IsBounded (Set.range a) ∧
      (Q : Filter ℕ).limUnder a = 0 ∧
      (0 : ℝ) ∈ Set.Icc 0 1 ∧
      a ⁻¹' Set.Icc (0 : ℝ) 1 ∉ Q := by
  intro a
  have htend : Filter.Tendsto a Filter.atTop (𝓝 (0 : ℝ)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [a] using h0.neg
  have hbdd : Bornology.IsBounded (Set.range a) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hpos : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hpos (by linarith)
    have hnonneg : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg hnonneg]
    exact hdiv
  have hlim : (Q : Filter ℕ).limUnder a = 0 := hQ.limUnder_eq_of_tendsto_atTop htend
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hpre_empty : a ⁻¹' Set.Icc (0 : ℝ) 1 = ∅ := by
    ext n
    simp only [Set.mem_preimage, Set.mem_Icc, Set.mem_empty_iff_false, iff_false, not_and]
    intro h0_le
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith [h0_le]
  have hnotmem : a ⁻¹' Set.Icc (0 : ℝ) 1 ∉ Q := by
    rw [hpre_empty]
    exact Ultrafilter.empty_notMem
  exact ⟨hbdd, hlim, h0_mem, hnotmem⟩

end AlgorithmicUltrafilterLimits

section NonstandardFunctionLimits

/-- The non-standard `Q`-limit of a real-valued function `f : α → ℝ` along a sequence `a : ℕ → α`,
defined as the ultrafilter limit `(Q : Filter ℕ).limUnder (fun n ↦ f (a n))`. -/
noncomputable def nonstdFunLimit {α : Type*} (Q : Ultrafilter ℕ) (a : ℕ → α) (f : α → ℝ) : ℝ :=
  (Q : Filter ℕ).limUnder (fun n ↦ f (a n))

/-- Definitional unfolding of `nonstdFunLimit`. -/
theorem nonstdFunLimit_def {α : Type*} (Q : Ultrafilter ℕ) (a : ℕ → α) (f : α → ℝ) :
    nonstdFunLimit Q a f = (Q : Filter ℕ).limUnder (fun n ↦ f (a n)) :=
  rfl

/-- The non-standard `Q`-limit of a general map `f : α → β` along a sequence `a : ℕ → α`, defined
as the ultrafilter limit `(Q : Filter ℕ).limUnder (fun n ↦ f (a n))`. -/
noncomputable def nonstdFunLimitMap {α β : Type*} [TopologicalSpace β] [Nonempty β]
    (Q : Ultrafilter ℕ) (a : ℕ → α) (f : α → β) : β :=
  (Q : Filter ℕ).limUnder (fun n ↦ f (a n))

/-- Definitional unfolding of `nonstdFunLimitMap`. -/
theorem nonstdFunLimitMap_def {α β : Type*} [TopologicalSpace β] [Nonempty β]
    (Q : Ultrafilter ℕ) (a : ℕ → α) (f : α → β) :
    nonstdFunLimitMap Q a f = (Q : Filter ℕ).limUnder (fun n ↦ f (a n)) :=
  rfl

/-- For real-valued functions, `nonstdFunLimitMap` agrees definitionally with `nonstdFunLimit`.
-/
theorem nonstdFunLimitMap_eq_nonstdFunLimit {α : Type*} (Q : Ultrafilter ℕ) (a : ℕ → α)
    (f : α → ℝ) : nonstdFunLimitMap Q a f = nonstdFunLimit Q a f :=
  rfl

/-- If `n ↦ f (a n)` has bounded range in a nonempty proper metric space `β`, then `f (a n)`
converges along `Q` to `nonstdFunLimitMap Q a f`. -/
theorem tendsto_nonstdFunLimitMap_of_isBounded {α β : Type*} [MetricSpace β] [ProperSpace β]
    [Nonempty β] (Q : Ultrafilter ℕ) {a : ℕ → α} {f : α → β}
    (hf : Bornology.IsBounded (Set.range fun n ↦ f (a n))) :
    Filter.Tendsto (fun n ↦ f (a n)) (Q : Filter ℕ) (𝓝 (nonstdFunLimitMap Q a f)) := by
  rw [nonstdFunLimitMap_def]
  exact hf.tendsto_limUnder_ultrafilter Q

/-- If a real sequence `f : ℕ → ℝ` is eventually bounded along an ultrafilter `Q`, then `f`
converges along `Q` to `(Q : Filter ℕ).limUnder f`. -/
theorem tendsto_limUnder_of_eventually_bounded {Q : Ultrafilter ℕ} {f : ℕ → ℝ}
    (hf : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |f n| ≤ M) :
    Filter.Tendsto f (Q : Filter ℕ) (𝓝 ((Q : Filter ℕ).limUnder f)) := by
  obtain ⟨M, hM⟩ := hf
  have hmem : Metric.closedBall (0 : ℝ) M ∈ Q.map f := by
    refine Filter.mem_map.mpr ?_
    filter_upwards [hM] with n hn
    simpa [Metric.mem_closedBall, Real.dist_eq] using hn
  obtain ⟨l, _, hl⟩ :=
    (isCompact_closedBall (0 : ℝ) M).ultrafilter_le_nhds' (Q.map f) hmem
  have htend : Filter.Tendsto f (Q : Filter ℕ) (𝓝 l) := hl
  rwa [htend.limUnder_eq]

/-- Additivity of `Filter.limUnder` along an ultrafilter for bounded real sequences with given
limits (additive homomorphism property of ultrafilter limits). -/
theorem limUnder_add_eq_of_isBounded {Q : Ultrafilter ℕ} {a b : ℕ → ℝ}
    (ha : Bornology.IsBounded (Set.range a)) (hb : Bornology.IsBounded (Set.range b))
    {l l' : ℝ} (hla : (Q : Filter ℕ).limUnder a = l) (hlb : (Q : Filter ℕ).limUnder b = l') :
    (Q : Filter ℕ).limUnder (fun n ↦ a n + b n) = l + l' := by
  have hta : Filter.Tendsto a (Q : Filter ℕ) (𝓝 l) :=
    hla ▸ ha.tendsto_limUnder_ultrafilter Q
  have htb : Filter.Tendsto b (Q : Filter ℕ) (𝓝 l') :=
    hlb ▸ hb.tendsto_limUnder_ultrafilter Q
  exact (hta.add htb).limUnder_eq

/-- Additivity of `Filter.limUnder` along an ultrafilter for eventually bounded real sequences. -/
theorem limUnder_add_of_eventually_bounded {Q : Ultrafilter ℕ} {f g : ℕ → ℝ}
    (hf : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |f n| ≤ M)
    (hg : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |g n| ≤ M) :
    (Q : Filter ℕ).limUnder (fun n ↦ f n + g n) =
      (Q : Filter ℕ).limUnder f + (Q : Filter ℕ).limUnder g :=
  ((tendsto_limUnder_of_eventually_bounded hf).add
    (tendsto_limUnder_of_eventually_bounded hg)).limUnder_eq

/-- Multiplicativity of `Filter.limUnder` along an ultrafilter for eventually bounded real
sequences. -/
theorem limUnder_mul_of_eventually_bounded {Q : Ultrafilter ℕ} {f g : ℕ → ℝ}
    (hf : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |f n| ≤ M)
    (hg : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |g n| ≤ M) :
    (Q : Filter ℕ).limUnder (fun n ↦ f n * g n) =
      (Q : Filter ℕ).limUnder f * (Q : Filter ℕ).limUnder g :=
  ((tendsto_limUnder_of_eventually_bounded hf).mul
    (tendsto_limUnder_of_eventually_bounded hg)).limUnder_eq

/-- Preservation of binary `max` by `Filter.limUnder` along an ultrafilter for eventually bounded
real sequences. -/
theorem limUnder_max_of_eventually_bounded {Q : Ultrafilter ℕ} {f g : ℕ → ℝ}
    (hf : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |f n| ≤ M)
    (hg : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |g n| ≤ M) :
    (Q : Filter ℕ).limUnder (fun n ↦ max (f n) (g n)) =
      max ((Q : Filter ℕ).limUnder f) ((Q : Filter ℕ).limUnder g) :=
  ((tendsto_limUnder_of_eventually_bounded hf).max
    (tendsto_limUnder_of_eventually_bounded hg)).limUnder_eq

/-- Eventual monotonicity of `Filter.limUnder` along an ultrafilter for eventually bounded real
sequences. -/
theorem limUnder_le_of_eventually_bounded {Q : Ultrafilter ℕ} {f g : ℕ → ℝ}
    (hf : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |f n| ≤ M)
    (hg : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |g n| ≤ M)
    (hfg : ∀ᶠ n in (Q : Filter ℕ), f n ≤ g n) :
    (Q : Filter ℕ).limUnder f ≤ (Q : Filter ℕ).limUnder g :=
  le_of_tendsto_of_tendsto (tendsto_limUnder_of_eventually_bounded hf)
    (tendsto_limUnder_of_eventually_bounded hg) hfg

/-- Eventual congruence of `Filter.limUnder` along an ultrafilter on `ℕ`. -/
theorem limUnder_congr_eventually {Q : Ultrafilter ℕ} {f g : ℕ → ℝ}
    (hfg : ∀ᶠ n in (Q : Filter ℕ), f n = g n) :
    (Q : Filter ℕ).limUnder f = (Q : Filter ℕ).limUnder g :=
  Ultrafilter.limUnder_congr_sets hfg

/-- Additivity of `nonstdFunLimit` for functions eventually bounded along `a` with respect to `Q`.
-/
theorem nonstdFunLimit_add {α : Type*} {Q : Ultrafilter ℕ} {a : ℕ → α} {f g : α → ℝ}
    (hf : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |f (a n)| ≤ M)
    (hg : ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |g (a n)| ≤ M) :
    nonstdFunLimit Q a (fun x ↦ f x + g x) = nonstdFunLimit Q a f + nonstdFunLimit Q a g :=
  limUnder_add_of_eventually_bounded hf hg

private lemma tendsto_nhdsGT_of_isFree {Q : Ultrafilter ℕ} (hQ : Q.IsFree) {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_zero : Filter.Tendsto a Filter.atTop (𝓝 0)) :
    Filter.Tendsto a (Q : Filter ℕ) (𝓝[>] 0) := by
  have ha_gt : Filter.Tendsto a Filter.atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_zero
      (Filter.Eventually.of_forall ha_pos)
  exact ha_gt.mono_left hQ.le_atTop

/-- Compatibility with right-hand limits at `0`: along a free ultrafilter `Q` and a positive
sequence `a → 0`, if `f x → l` as `x → 0⁺`, then `nonstdFunLimit Q a f = l`. -/
theorem nonstdFunLimit_eq_of_tendsto_nhdsGT {Q : Ultrafilter ℕ} (hQ : Q.IsFree) {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_zero : Filter.Tendsto a Filter.atTop (𝓝 0))
    {f : ℝ → ℝ} {l : ℝ} (hf : Filter.Tendsto f (𝓝[>] 0) (𝓝 l)) :
    nonstdFunLimit Q a f = l :=
  (hf.comp (tendsto_nhdsGT_of_isFree hQ ha_pos ha_zero)).limUnder_eq

private lemma eventually_bounded_comp_of_Ioo_bound {Q : Ultrafilter ℕ} (hQ : Q.IsFree)
    {a : ℕ → ℝ} (ha_pos : ∀ n, 0 < a n) (ha_zero : Filter.Tendsto a Filter.atTop (𝓝 0))
    {f : ℝ → ℝ} (hbdd : ∃ M δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo (0 : ℝ) δ, |f x| ≤ M) :
    ∃ M : ℝ, ∀ᶠ n in (Q : Filter ℕ), |f (a n)| ≤ M := by
  obtain ⟨M, δ, hδ, hM⟩ := hbdd
  refine ⟨M, ?_⟩
  have hlt : ∀ᶠ n in (Q : Filter ℕ), a n < δ :=
    (ha_zero.mono_left hQ.le_atTop).eventually (Iio_mem_nhds hδ)
  filter_upwards [hlt] with n hn
  exact hM (a n) ⟨ha_pos n, hn⟩

/-- Along a free ultrafilter `Q` and a positive sequence `a → 0`, if `f` is bounded on some open
interval `(0, δ)`, then `Filter.liminf f (𝓝[>] 0) ≤ nonstdFunLimit Q a f`. -/
theorem liminf_le_nonstdFunLimit {Q : Ultrafilter ℕ} (hQ : Q.IsFree) {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_zero : Filter.Tendsto a Filter.atTop (𝓝 0))
    {f : ℝ → ℝ} (hbdd : ∃ M δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo (0 : ℝ) δ, |f x| ≤ M) :
    Filter.liminf f (𝓝[>] 0) ≤ nonstdFunLimit Q a f := by
  obtain ⟨M, δ, hδ, hM⟩ := hbdd
  have hIoo_mem : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
  have h_bdd : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) f := by
    refine ⟨-M, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hIoo_mem] with x hx
    exact neg_le_of_abs_le (hM x hx)
  have htend_a : Filter.Tendsto a (Q : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsGT_of_isFree hQ ha_pos ha_zero
  have htend_fa : Filter.Tendsto (fun n ↦ f (a n)) (Q : Filter ℕ) (𝓝 (nonstdFunLimit Q a f)) :=
    tendsto_limUnder_of_eventually_bounded
      (eventually_bounded_comp_of_Ioo_bound hQ ha_pos ha_zero ⟨M, δ, hδ, hM⟩)
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  have hev_gt : ∀ᶠ x in 𝓝[>] (0 : ℝ), y < f x :=
    Filter.eventually_lt_of_lt_liminf hy h_bdd
  have hev_Q : ∀ᶠ n in (Q : Filter ℕ), y ≤ f (a n) :=
    (htend_a.eventually hev_gt).mono fun _ h ↦ h.le
  exact ge_of_tendsto htend_fa hev_Q

/-- Along a free ultrafilter `Q` and a positive sequence `a → 0`, if `f` is bounded on some open
interval `(0, δ)`, then `nonstdFunLimit Q a f ≤ Filter.limsup f (𝓝[>] 0)`. -/
theorem nonstdFunLimit_le_limsup {Q : Ultrafilter ℕ} (hQ : Q.IsFree) {a : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a n) (ha_zero : Filter.Tendsto a Filter.atTop (𝓝 0))
    {f : ℝ → ℝ} (hbdd : ∃ M δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo (0 : ℝ) δ, |f x| ≤ M) :
    nonstdFunLimit Q a f ≤ Filter.limsup f (𝓝[>] 0) := by
  obtain ⟨M, δ, hδ, hM⟩ := hbdd
  have hIoo_mem : Set.Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
  have h_bdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) f := by
    refine ⟨M, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hIoo_mem] with x hx
    exact (le_abs_self (f x)).trans (hM x hx)
  have htend_a : Filter.Tendsto a (Q : Filter ℕ) (𝓝[>] 0) :=
    tendsto_nhdsGT_of_isFree hQ ha_pos ha_zero
  have htend_fa : Filter.Tendsto (fun n ↦ f (a n)) (Q : Filter ℕ) (𝓝 (nonstdFunLimit Q a f)) :=
    tendsto_limUnder_of_eventually_bounded
      (eventually_bounded_comp_of_Ioo_bound hQ ha_pos ha_zero ⟨M, δ, hδ, hM⟩)
  refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
  have hev_lt : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < y :=
    Filter.eventually_lt_of_limsup_lt hy h_bdd
  have hev_Q : ∀ᶠ n in (Q : Filter ℕ), f (a n) ≤ y :=
    (htend_a.eventually hev_lt).mono fun _ h ↦ h.le
  exact le_of_tendsto htend_fa hev_Q

end NonstandardFunctionLimits

end Papers.arxiv_2102_13050

end
