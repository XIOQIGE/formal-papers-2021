module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Danilov, Gleb A. Koshevoy,
   "Stable sets of contracts in two-sided markets", arXiv:2108.06786,
   https://arxiv.org/abs/2108.06786. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.CompleteLattice.Chain
public import Mathlib.Order.Minimal
public import Papers.arxiv_2108_06786.PlottFunctions
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Zorn

/-!
# Market Stability, Polarization of Interests, and Zorn Existence of Stable Sets

This module formalizes bilateral contract markets, reduction from many-to-many multi-agent markets
to two-agent choice models, concrete finite examples, structural properties of stable contract
systems (including the Blair partial order and Roth's polarization of interests), Fleiner's stable
pairs, the poset of semi-stable pairs, the Gale–Shapley one-step improvement operator, and Zorn's
lemma existence of stable pairs and stable sets under standard Lean axioms, following
Vladimir I. Danilov and Gleb A. Koshevoy, *"Stable sets of contracts in two-sided markets"*,
`arXiv:2108.06786v1`.

## Main declarations

* `Papers.arxiv_2108_06786.IsIndividuallyRational`,
  `Papers.arxiv_2108_06786.HasNoBlockingContract`,
  `Papers.arxiv_2108_06786.IsStableSet`,
  `Papers.arxiv_2108_06786.StableSet`: two-agent individual rationality (`S1`), absence of
  blocking contracts (`S2`), stable contract sets, and the subtype `ST` of stable sets.
* `Papers.arxiv_2108_06786.FirmContract`, `Papers.arxiv_2108_06786.WorkerContract`,
  `Papers.arxiv_2108_06786.TotalContract`, `Papers.arxiv_2108_06786.IsMultiAgentStable`,
  `Papers.arxiv_2108_06786.aggregateFirms`, `Papers.arxiv_2108_06786.aggregateWorkers`,
  `Papers.arxiv_2108_06786.isMultiAgentStable_iff_isStableSet`,
  `Papers.arxiv_2108_06786.isPlott_aggregateFirms`,
  `Papers.arxiv_2108_06786.isPlott_aggregateWorkers`: multi-agent bilateral contract markets,
  aggregation into two collective choice functions, stability equivalence, and preservation of the
  Plott property under aggregation.
* `Papers.arxiv_2108_06786.Example1Contract`,
  `Papers.arxiv_2108_06786.isStableSet_example1_iff`,
  `Papers.arxiv_2108_06786.example2Worker`, `Papers.arxiv_2108_06786.example2Firm`,
  `Papers.arxiv_2108_06786.not_isStableSet_example2`: the six-contract utility-maximization
  benchmark with three singleton stable sets, and the two-contract non-hereditary benchmark with no
  stable sets.
* `Papers.arxiv_2108_06786.hasNoBlockingContract_iff_closureSet_union_eq_univ`,
  `Papers.arxiv_2108_06786.blairLE_antisymm_of_isStableSet`,
  `Papers.arxiv_2108_06786.stableSetPartialOrder`,
  `Papers.arxiv_2108_06786.apply_blairLE_of_isStableSet`,
  `Papers.arxiv_2108_06786.blairLE_iff_blairLE_swap_of_isStableSet`: the closure reformulation
  `S2'` ($F^*(S) \cup G^*(S) = C$), antisymmetry of the Blair preorder on `ST`, and polarization of
  interests between the two sides.
* `Papers.arxiv_2108_06786.IsStablePair`, `Papers.arxiv_2108_06786.IsSemiStablePair`,
  `Papers.arxiv_2108_06786.SemiStablePair`, `Papers.arxiv_2108_06786.improveRaw`,
  `Papers.arxiv_2108_06786.improvePair`, `Papers.arxiv_2108_06786.isStablePair_of_isMax`,
  `Papers.arxiv_2108_06786.isSemiStablePair_iUnion_iInter`,
  `Papers.arxiv_2108_06786.exists_isMax_semiStablePair_ge`,
  `Papers.arxiv_2108_06786.exists_isStableSet`: stable and semi-stable pairs, the improvement
  operator $\Phi$, closure under arbitrary componentwise union–intersection, and Zorn existence of
  maximal semi-stable pairs, stable pairs, and stable sets.

## Source correspondence

* Section 2 (`main.tex` lines 112–143) and Section 3.1 (`main.tex` line 223):
  `IsIndividuallyRational`, `HasNoBlockingContract`, `IsStableSet`, `StableSet`, `FirmContract`,
  `WorkerContract`, `TotalContract`, `firmEmbed`, `workerEmbed`, `IsMultiAgentStable`,
  `aggregateWorkers`, `aggregateFirms`, `isMultiAgentStable_iff_isStableSet`,
  `isPlott_aggregateFirms`, `isPlott_aggregateWorkers`.
* Section 2 Examples 1 and 2 (`main.tex` lines 147–175): `Example1Contract`, `example1U1`,
  `example1U2`, `example1Worker`, `example1Firm`, `isPlott_example1Worker`, `isPlott_example1Firm`,
  `isStableSet_example1_iff`, `example1Firm_closure_interval_counterexample`, `example2Worker`,
  `example2Firm`, `not_isHereditary_example2Worker`, `not_isPlott_example2Worker`,
  `isPlott_example2Firm`, `not_isStableSet_example2`.
* Section 4 (`main.tex` lines 352–404, Proposition 4.1 ``, Lemma 4.2 ``):
  `hasNoBlockingContract_iff_closureSet_union_eq_univ`,
  `isStableSet_iff_closureSet_union_eq_univ`, `blairLE_antisymm_of_isStableSet`,
  `blairLE_antisymm_left_of_isStableSet`, `stableSetPartialOrder`,
  `apply_blairLE_of_isStableSet`, `apply_blairLE_of_isStableSet_symm`,
  `blairLE_iff_blairLE_swap_of_isStableSet`.
* Section 5 (`main.tex` lines 405–484, Lemma 5.1 ``, equation ``,
  Lemma 5.2 ``, Corollary 5.3 ``, Lemma 5.4 ``) and Section 6 Remark
  (`main.tex` lines 496–500): `IsStablePair`, `IsStablePair.isStableSet_fst`,
  `IsStablePair.isStableSet_snd`, `IsStableSet.isStablePair_closureSet`, `IsSemiStablePair`,
  `SemiStablePair`, `improveRaw`, `improveRaw_snd_eq_diff`, `IsSemiStablePair.improveRaw`,
  `improvePair`, `le_improvePair`, `isStablePair_iff_improvePair_eq_self`, `isStablePair_of_isMax`,
  `isSemiStablePair_iUnion_iInter`, `semiStableSup`, `exists_le_of_isChain`,
  `exists_isMax_semiStablePair_ge`, `exists_isStablePair_ge`, `exists_isStableSet`.

## Formalization Notes

None in Sections 2, 4, and 5. In addition, `example1Firm_closure_interval_counterexample` exhibits
subsets `X` and `Y` of the six-contract Example 1 market with `example1Firm Y = example1Firm X`
and `¬ X ⊆ Y`, illustrating on a market benchmark from Section 2 the Section 3.3 closure-interval
refinement recorded in `Papers.arxiv_2108_06786.PlottFunctions`.
-/

public section

namespace Papers.arxiv_2108_06786

/-! ### Two-Agent Stability Definitions -/

section TwoAgentStability

variable {C : Type*}

/-- Individual rationality (`S1`): neither agent wishes to abandon any contract from `S`, i.e.,
`F S = S` and `G S = S`. -/
def IsIndividuallyRational (F G : ChoiceFunction C) (S : Set C) : Prop :=
  F S = S ∧ G S = S

/-- Unfolding lemma for `IsIndividuallyRational`. -/
theorem isIndividuallyRational_def {F G : ChoiceFunction C} {S : Set C} :
    IsIndividuallyRational F G S ↔ F S = S ∧ G S = S := by rfl

/-- Symmetry of individual rationality with respect to swapping `F` and `G`. -/
theorem IsIndividuallyRational.symm {F G : ChoiceFunction C} {S : Set C}
    (h : IsIndividuallyRational F G S) : IsIndividuallyRational G F S :=
  ⟨h.2, h.1⟩

/-- Absence of blocking contracts (`S2`): for every contract `c ∉ S`, at least one agent declines
`c` when offered alongside `S`. -/
def HasNoBlockingContract (F G : ChoiceFunction C) (S : Set C) : Prop :=
  ∀ c : C, c ∉ S → c ∉ F (S ∪ {c}) ∨ c ∉ G (S ∪ {c})

/-- Unfolding lemma for `HasNoBlockingContract`. -/
theorem hasNoBlockingContract_def {F G : ChoiceFunction C} {S : Set C} :
    HasNoBlockingContract F G S ↔ ∀ c : C, c ∉ S → c ∉ F (S ∪ {c}) ∨ c ∉ G (S ∪ {c}) := by rfl

/-- Symmetry of the absence of blocking contracts with respect to swapping `F` and `G`. -/
theorem HasNoBlockingContract.symm {F G : ChoiceFunction C} {S : Set C}
    (h : HasNoBlockingContract F G S) : HasNoBlockingContract G F S :=
  fun c hc ↦ (h c hc).symm

/-- A subset `S ⊆ C` is a stable set of contracts for choice functions `F` and `G` if it satisfies
individual rationality (`S1`) and has no blocking contract (`S2`). -/
def IsStableSet (F G : ChoiceFunction C) (S : Set C) : Prop :=
  IsIndividuallyRational F G S ∧ HasNoBlockingContract F G S

/-- Unfolding lemma for `IsStableSet`. -/
theorem isStableSet_def {F G : ChoiceFunction C} {S : Set C} :
    IsStableSet F G S ↔ IsIndividuallyRational F G S ∧ HasNoBlockingContract F G S := by rfl

/-- Symmetry of stability with respect to swapping the two agents' choice functions. -/
theorem IsStableSet.symm {F G : ChoiceFunction C} {S : Set C} (h : IsStableSet F G S) :
    IsStableSet G F S :=
  ⟨h.1.symm, h.2.symm⟩

/-- Equivalence of stability under swapping the two agents' choice functions. -/
theorem isStableSet_comm {F G : ChoiceFunction C} {S : Set C} :
    IsStableSet F G S ↔ IsStableSet G F S :=
  ⟨IsStableSet.symm, IsStableSet.symm⟩

/-- The `F`-agent keeps all contracts in a stable set `S`. -/
theorem IsStableSet.apply_left {F G : ChoiceFunction C} {S : Set C} (h : IsStableSet F G S) :
    F S = S :=
  h.1.1

/-- The `G`-agent keeps all contracts in a stable set `S`. -/
theorem IsStableSet.apply_right {F G : ChoiceFunction C} {S : Set C} (h : IsStableSet F G S) :
    G S = S :=
  h.1.2

/-- The subtype `ST` of stable sets of contracts with respect to `F` and `G`. -/
abbrev StableSet (F G : ChoiceFunction C) : Type _ :=
  {S : Set C // IsStableSet F G S}

end TwoAgentStability

/-! ### Multi-Agent Bilateral Contract Markets and Aggregation -/

section MultiAgentMarkets

variable {F_ag W_ag : Type*}

/-- The set $C(f) = \coprod_{w} C(f, w)$ of contracts available to firm `f`. -/
abbrev FirmContract (Contract : F_ag → W_ag → Type*) (f : F_ag) :=
  Σ w : W_ag, Contract f w

/-- The set $C(w) = \coprod_{f} C(f, w)$ of contracts available to worker `w`. -/
abbrev WorkerContract (Contract : F_ag → W_ag → Type*) (w : W_ag) :=
  Σ f : F_ag, Contract f w

/-- The total set $C = \coprod_{f, w} C(f, w)$ of all bilateral contracts in the market. -/
abbrev TotalContract (Contract : F_ag → W_ag → Type*) :=
  Σ (f : F_ag) (w : W_ag), Contract f w

/-- Canonical embedding of firm `f`'s contract set `FirmContract Contract f` into
`TotalContract Contract`. -/
def firmEmbed {Contract : F_ag → W_ag → Type*} (f : F_ag) :
    FirmContract Contract f → TotalContract Contract :=
  fun ⟨w, c⟩ ↦ ⟨f, w, c⟩

/-- Canonical embedding of worker `w`'s contract set `WorkerContract Contract w` into
`TotalContract Contract`. -/
def workerEmbed {Contract : F_ag → W_ag → Type*} (w : W_ag) :
    WorkerContract Contract w → TotalContract Contract :=
  fun ⟨f, c⟩ ↦ ⟨f, w, c⟩

/-- Evaluation of `firmEmbed f` on a dependent pair `⟨w, c⟩`. -/
@[simp]
theorem firmEmbed_apply {Contract : F_ag → W_ag → Type*} (f : F_ag)
    (x : FirmContract Contract f) : firmEmbed f x = ⟨f, x.1, x.2⟩ := by rfl

/-- Evaluation of `workerEmbed w` on a dependent pair `⟨f, c⟩`. -/
@[simp]
theorem workerEmbed_apply {Contract : F_ag → W_ag → Type*} (w : W_ag)
    (x : WorkerContract Contract w) : workerEmbed w x = ⟨x.1, w, x.2⟩ := by rfl

/-- For each firm `f`, `firmEmbed f` is injective. -/
theorem firmEmbed_injective {Contract : F_ag → W_ag → Type*} (f : F_ag) :
    Function.Injective (firmEmbed (Contract := Contract) f) := by
  rintro ⟨w₁, c₁⟩ ⟨w₂, c₂⟩ h
  have hinj := Sigma.mk.inj h
  exact eq_of_heq hinj.2

/-- For each worker `w`, `workerEmbed w` is injective. -/
theorem workerEmbed_injective {Contract : F_ag → W_ag → Type*} (w : W_ag) :
    Function.Injective (workerEmbed (Contract := Contract) w) := by
  rintro ⟨f₁, c₁⟩ ⟨f₂, c₂⟩ h
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj h
  obtain ⟨_, h₃⟩ := Sigma.mk.inj (eq_of_heq h₂)
  exact congrArg (Sigma.mk f₁) (eq_of_heq h₃)

/-- The images of `firmEmbed f` over all firms `f` cover `TotalContract Contract`. -/
theorem iUnion_range_firmEmbed {Contract : F_ag → W_ag → Type*} :
    (⋃ f : F_ag, Set.range (firmEmbed (Contract := Contract) f)) = Set.univ := by
  ext ⟨f, w, c⟩
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨f, ⟨w, c⟩, rfl⟩

/-- The images of `workerEmbed w` over all workers `w` cover `TotalContract Contract`. -/
theorem iUnion_range_workerEmbed {Contract : F_ag → W_ag → Type*} :
    (⋃ w : W_ag, Set.range (workerEmbed (Contract := Contract) w)) = Set.univ := by
  ext ⟨f, w, c⟩
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨w, ⟨f, c⟩, rfl⟩

/-- Multi-agent Gale–Shapley stability of a contract set `S ⊆ TotalContract Contract` with respect
to individual firm choice functions `Gf` and worker choice functions `Fw`. -/
def IsMultiAgentStable {Contract : F_ag → W_ag → Type*}
    (Gf : ∀ f, ChoiceFunction (FirmContract Contract f))
    (Fw : ∀ w, ChoiceFunction (WorkerContract Contract w))
    (S : Set (TotalContract Contract)) : Prop :=
  ((∀ f, Gf f (firmEmbed f ⁻¹' S) = firmEmbed f ⁻¹' S) ∧
    (∀ w, Fw w (workerEmbed w ⁻¹' S) = workerEmbed w ⁻¹' S)) ∧
  ∀ (f : F_ag) (w : W_ag) (c : Contract f w), ⟨f, w, c⟩ ∉ S →
    ⟨w, c⟩ ∉ Gf f (firmEmbed f ⁻¹' (S ∪ {⟨f, w, c⟩})) ∨
      ⟨f, c⟩ ∉ Fw w (workerEmbed w ⁻¹' (S ∪ {⟨f, w, c⟩}))

/-- Unfolding lemma for `IsMultiAgentStable`. -/
theorem isMultiAgentStable_def {Contract : F_ag → W_ag → Type*}
    {Gf : ∀ f, ChoiceFunction (FirmContract Contract f)}
    {Fw : ∀ w, ChoiceFunction (WorkerContract Contract w)}
    {S : Set (TotalContract Contract)} :
    IsMultiAgentStable Gf Fw S ↔
      ((∀ f, Gf f (firmEmbed f ⁻¹' S) = firmEmbed f ⁻¹' S) ∧
        (∀ w, Fw w (workerEmbed w ⁻¹' S) = workerEmbed w ⁻¹' S)) ∧
      ∀ (f : F_ag) (w : W_ag) (c : Contract f w), ⟨f, w, c⟩ ∉ S →
        ⟨w, c⟩ ∉ Gf f (firmEmbed f ⁻¹' (S ∪ {⟨f, w, c⟩})) ∨
          ⟨f, c⟩ ∉ Fw w (workerEmbed w ⁻¹' (S ∪ {⟨f, w, c⟩})) := by rfl

/-- Aggregated collective Worker choice function $F(X) = \coprod_w F_w(X \cap C(w))$. -/
def aggregateWorkers {Contract : F_ag → W_ag → Type*}
    (Fw : ∀ w, ChoiceFunction (WorkerContract Contract w)) :
    ChoiceFunction (TotalContract Contract) where
  toFun X := ⋃ w, workerEmbed w '' Fw w (workerEmbed w ⁻¹' X)
  apply_subset' X z hz := by
    obtain ⟨w, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
    exact (Fw w).apply_subset (workerEmbed w ⁻¹' X) hy

/-- Aggregated collective Firm choice function $G(X) = \coprod_f G_f(X \cap C(f))$. -/
def aggregateFirms {Contract : F_ag → W_ag → Type*}
    (Gf : ∀ f, ChoiceFunction (FirmContract Contract f)) :
    ChoiceFunction (TotalContract Contract) where
  toFun X := ⋃ f, firmEmbed f '' Gf f (firmEmbed f ⁻¹' X)
  apply_subset' X z hz := by
    obtain ⟨f, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
    exact (Gf f).apply_subset (firmEmbed f ⁻¹' X) hy

/-- Evaluation of `aggregateWorkers Fw` on a contract subset `X`. -/
theorem aggregateWorkers_apply {Contract : F_ag → W_ag → Type*}
    (Fw : ∀ w, ChoiceFunction (WorkerContract Contract w))
    (X : Set (TotalContract Contract)) :
    aggregateWorkers Fw X = ⋃ w, workerEmbed w '' Fw w (workerEmbed w ⁻¹' X) := by rfl

/-- Evaluation of `aggregateFirms Gf` on a contract subset `X`. -/
theorem aggregateFirms_apply {Contract : F_ag → W_ag → Type*}
    (Gf : ∀ f, ChoiceFunction (FirmContract Contract f))
    (X : Set (TotalContract Contract)) :
    aggregateFirms Gf X = ⋃ f, firmEmbed f '' Gf f (firmEmbed f ⁻¹' X) := by rfl

/-- Membership of `⟨f, w, c⟩` in `aggregateWorkers Fw X` reduces to worker `w`'s choice on fiber
`w`. -/
@[simp]
theorem mem_aggregateWorkers_iff {Contract : F_ag → W_ag → Type*}
    {Fw : ∀ w, ChoiceFunction (WorkerContract Contract w)}
    {X : Set (TotalContract Contract)} {f : F_ag} {w : W_ag} {c : Contract f w} :
    ⟨f, w, c⟩ ∈ aggregateWorkers Fw X ↔ ⟨f, c⟩ ∈ Fw w (workerEmbed w ⁻¹' X) := by
  rw [aggregateWorkers_apply]
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨w', ⟨f', c'⟩, hy, heq⟩
    obtain ⟨rfl, h₂⟩ := Sigma.mk.inj heq
    obtain ⟨rfl, h₃⟩ := Sigma.mk.inj (eq_of_heq h₂)
    cases eq_of_heq h₃
    exact hy
  · intro h
    exact ⟨w, ⟨f, c⟩, h, rfl⟩

/-- Membership of `⟨f, w, c⟩` in `aggregateFirms Gf X` reduces to firm `f`'s choice on fiber `f`. -/
@[simp]
theorem mem_aggregateFirms_iff {Contract : F_ag → W_ag → Type*}
    {Gf : ∀ f, ChoiceFunction (FirmContract Contract f)}
    {X : Set (TotalContract Contract)} {f : F_ag} {w : W_ag} {c : Contract f w} :
    ⟨f, w, c⟩ ∈ aggregateFirms Gf X ↔ ⟨w, c⟩ ∈ Gf f (firmEmbed f ⁻¹' X) := by
  rw [aggregateFirms_apply]
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨f', ⟨w', c'⟩, hy, heq⟩
    obtain ⟨rfl, h₂⟩ := Sigma.mk.inj heq
    cases eq_of_heq h₂
    exact hy
  · intro h
    exact ⟨f, ⟨w, c⟩, h, rfl⟩

/-- Pulling back `aggregateWorkers Fw X` along `workerEmbed w` recovers `Fw w` on the fiber. -/
@[simp]
theorem preimage_workerEmbed_aggregateWorkers {Contract : F_ag → W_ag → Type*}
    (Fw : ∀ w, ChoiceFunction (WorkerContract Contract w))
    (w : W_ag) (X : Set (TotalContract Contract)) :
    workerEmbed w ⁻¹' aggregateWorkers Fw X = Fw w (workerEmbed w ⁻¹' X) := by
  ext ⟨f, c⟩
  exact mem_aggregateWorkers_iff

/-- Pulling back `aggregateFirms Gf X` along `firmEmbed f` recovers `Gf f` on the fiber. -/
@[simp]
theorem preimage_firmEmbed_aggregateFirms {Contract : F_ag → W_ag → Type*}
    (Gf : ∀ f, ChoiceFunction (FirmContract Contract f))
    (f : F_ag) (X : Set (TotalContract Contract)) :
    firmEmbed f ⁻¹' aggregateFirms Gf X = Gf f (firmEmbed f ⁻¹' X) := by
  ext ⟨w, c⟩
  exact mem_aggregateFirms_iff

/-- Equivalence between multi-agent market stability and two-agent stability for the aggregated
Worker and Firm choice functions. -/
theorem isMultiAgentStable_iff_isStableSet {Contract : F_ag → W_ag → Type*}
    {Gf : ∀ f, ChoiceFunction (FirmContract Contract f)}
    {Fw : ∀ w, ChoiceFunction (WorkerContract Contract w)}
    {S : Set (TotalContract Contract)} :
    IsMultiAgentStable Gf Fw S ↔ IsStableSet (aggregateWorkers Fw) (aggregateFirms Gf) S := by
  rw [isMultiAgentStable_def, isStableSet_def, isIndividuallyRational_def,
    hasNoBlockingContract_def]
  refine and_congr ?_ ?_
  · constructor
    · rintro ⟨hG, hF⟩
      refine ⟨?_, ?_⟩
      · ext ⟨f, w, c⟩
        simpa [mem_aggregateWorkers_iff] using Set.ext_iff.mp (hF w) ⟨f, c⟩
      · ext ⟨f, w, c⟩
        simpa [mem_aggregateFirms_iff] using Set.ext_iff.mp (hG f) ⟨w, c⟩
    · rintro ⟨hF, hG⟩
      refine ⟨fun f ↦ ?_, fun w ↦ ?_⟩
      · ext ⟨w, c⟩
        simpa [mem_aggregateFirms_iff] using Set.ext_iff.mp hG ⟨f, w, c⟩
      · ext ⟨f, c⟩
        simpa [mem_aggregateWorkers_iff] using Set.ext_iff.mp hF ⟨f, w, c⟩
  · constructor
    · intro h ⟨f, w, c⟩ hcS
      simpa only [mem_aggregateWorkers_iff, mem_aggregateFirms_iff, or_comm] using h f w c hcS
    · intro h f w c hcS
      simpa only [mem_aggregateWorkers_iff, mem_aggregateFirms_iff, or_comm] using h ⟨f, w, c⟩ hcS

/-- Aggregating individual Plott firm choice functions yields a Plott choice function. -/
theorem isPlott_aggregateFirms {Contract : F_ag → W_ag → Type*}
    {Gf : ∀ f, ChoiceFunction (FirmContract Contract f)}
    (hGf : ∀ f, (Gf f).IsPlott) : (aggregateFirms Gf).IsPlott := by
  rw [ChoiceFunction.isPlott_def]
  intro X Y
  ext ⟨f, w, c⟩
  simp only [mem_aggregateFirms_iff, Set.preimage_union, preimage_firmEmbed_aggregateFirms]
  rw [← ChoiceFunction.isPlott_def.mp (hGf f) (firmEmbed f ⁻¹' X) (firmEmbed f ⁻¹' Y)]

/-- Aggregating individual Plott worker choice functions yields a Plott choice function. -/
theorem isPlott_aggregateWorkers {Contract : F_ag → W_ag → Type*}
    {Fw : ∀ w, ChoiceFunction (WorkerContract Contract w)}
    (hFw : ∀ w, (Fw w).IsPlott) : (aggregateWorkers Fw).IsPlott := by
  rw [ChoiceFunction.isPlott_def]
  intro X Y
  ext ⟨f, w, c⟩
  simp only [mem_aggregateWorkers_iff, Set.preimage_union, preimage_workerEmbed_aggregateWorkers]
  rw [← ChoiceFunction.isPlott_def.mp (hFw w) (workerEmbed w ⁻¹' X) (workerEmbed w ⁻¹' Y)]

end MultiAgentMarkets

/-! ### Concrete Market Examples -/

section Examples

/-- The six contracts of the utility-maximization market example, indexed by their utility pairs
`(u₁, u₂)` relative to the origin `(50, 10)` of the diagram: black circles `(0, 20)`, `(10, 10)`,
`(20, 0)` and white circles `(-10, 30)`, `(30, -10)`, `(5, 5)`. -/
inductive Example1Contract
  | c0_20
  | c10_10
  | c20_0
  | cm10_30
  | c30_m10
  | c5_5
  deriving DecidableEq, Repr

/-- Finite enumeration of the six contracts in `Example1Contract`. -/
instance instFintypeExample1Contract : Fintype Example1Contract where
  elems := ⟨([.c0_20, .c10_10, .c20_0, .cm10_30, .c30_m10, .c5_5] : List Example1Contract),
    by decide⟩
  complete := by
    rintro (_ | _ | _ | _ | _ | _) <;> decide

/-- Worker utility `u₁` on `Example1Contract` relative to the diagram origin `(50, 10)`. -/
def example1U1 : Example1Contract → ℤ
  | .c0_20 => 0
  | .c10_10 => 10
  | .c20_0 => 20
  | .cm10_30 => -10
  | .c30_m10 => 30
  | .c5_5 => 5

/-- Firm utility `u₂` on `Example1Contract` relative to the diagram origin `(50, 10)`. -/
def example1U2 : Example1Contract → ℤ
  | .c0_20 => 20
  | .c10_10 => 10
  | .c20_0 => 0
  | .cm10_30 => 30
  | .c30_m10 => -10
  | .c5_5 => 5

/-- Worker choice function on `Example1Contract`: selects contracts in `X` maximizing `example1U1`
subject to `0 ≤ example1U1`. -/
def example1Worker : ChoiceFunction Example1Contract where
  toFun X := {c ∈ X | 0 ≤ example1U1 c ∧ ∀ d ∈ X, 0 ≤ example1U1 d → example1U1 d ≤ example1U1 c}
  apply_subset' _ _ hc := hc.1

/-- Firm choice function on `Example1Contract`: selects contracts in `X` maximizing `example1U2`
subject to `0 ≤ example1U2`. -/
def example1Firm : ChoiceFunction Example1Contract where
  toFun X := {c ∈ X | 0 ≤ example1U2 c ∧ ∀ d ∈ X, 0 ≤ example1U2 d → example1U2 d ≤ example1U2 c}
  apply_subset' _ _ hc := hc.1

/-- Membership characterization for `example1Worker X`. -/
@[simp]
theorem mem_example1Worker_iff {X : Set Example1Contract} {c : Example1Contract} :
    c ∈ example1Worker X ↔
      c ∈ X ∧ 0 ≤ example1U1 c ∧ ∀ d ∈ X, 0 ≤ example1U1 d → example1U1 d ≤ example1U1 c := by rfl

/-- Membership characterization for `example1Firm X`. -/
@[simp]
theorem mem_example1Firm_iff {X : Set Example1Contract} {c : Example1Contract} :
    c ∈ example1Firm X ↔
      c ∈ X ∧ 0 ≤ example1U2 c ∧ ∀ d ∈ X, 0 ≤ example1U2 d → example1U2 d ≤ example1U2 c := by rfl

private theorem isPlott_nonnegMaxChoice {C : Type*} [Finite C] (u : C → ℤ) :
    (ChoiceFunction.mk
      (fun X : Set C ↦ {c ∈ X | 0 ≤ u c ∧ ∀ d ∈ X, 0 ≤ u d → u d ≤ u c})
      (fun _ _ hc ↦ hc.1)).IsPlott := by
  let G : ChoiceFunction C :=
    ChoiceFunction.mk
      (fun X : Set C ↦ {c ∈ X | 0 ≤ u c ∧ ∀ d ∈ X, 0 ≤ u d → u d ≤ u c})
      (fun _ _ hc ↦ hc.1)
  have hHer : G.IsHereditary := by
    rw [ChoiceFunction.isHereditary_def]
    intro A B hAB c ⟨hcB, hcA⟩
    exact ⟨hcA, hcB.2.1, fun d hdA hd0 ↦ hcB.2.2 d (hAB hdA) hd0⟩
  refine ChoiceFunction.isPlott_iff_isHereditary_and_isOutcast.mpr ⟨hHer, ?_⟩
  rw [ChoiceFunction.isOutcast_def]
  intro X Y hGXY hYX
  refine Set.Subset.antisymm ?_ ?_
  · intro c hcY
    refine ⟨hYX hcY.1, hcY.2.1, fun d hdX hd0 ↦ ?_⟩
    let P : Set C := {x ∈ X | 0 ≤ u x}
    have hPfin : (u '' P).Finite := (Set.toFinite P).image u
    have hPne : hPfin.toFinset.Nonempty :=
      hPfin.toFinset_nonempty.mpr ⟨u d, ⟨d, ⟨hdX, hd0⟩, rfl⟩⟩
    let val : ℤ := hPfin.toFinset.max' hPne
    have hval_mem : val ∈ u '' P := hPfin.mem_toFinset.mp (Finset.max'_mem _ hPne)
    obtain ⟨m, ⟨hmX, hm0⟩, hmu⟩ := hval_mem
    have hmGX : m ∈ G X := by
      refine ⟨hmX, hm0, fun e heX he0 ↦ ?_⟩
      rw [hmu]
      exact Finset.le_max' _ (u e) (hPfin.mem_toFinset.mpr ⟨e, ⟨heX, he0⟩, rfl⟩)
    have hmY : m ∈ Y := hGXY hmGX
    exact (hmGX.2.2 d hdX hd0).trans (hcY.2.2 m hmY hm0)
  · intro c hcX
    exact ChoiceFunction.isHereditary_def.mp hHer hYX ⟨hcX, hGXY hcX⟩

/-- `example1Worker` is a Plott choice function. -/
theorem isPlott_example1Worker : example1Worker.IsPlott :=
  isPlott_nonnegMaxChoice example1U1

/-- `example1Firm` is a Plott choice function. -/
theorem isPlott_example1Firm : example1Firm.IsPlott :=
  isPlott_nonnegMaxChoice example1U2

private theorem example1U1_injective : Function.Injective example1U1 := by
  rintro (_ | _ | _ | _ | _ | _) (_ | _ | _ | _ | _ | _) h <;>
    simp [example1U1] at h ⊢

/-- Exact classification of stable sets in `Example1Contract`: a subset `S` is stable if and only if
it is one of the three black-circle singletons `{.c0_20}`, `{.c10_10}`, or `{.c20_0}`. -/
theorem isStableSet_example1_iff {S : Set Example1Contract} :
    IsStableSet example1Worker example1Firm S ↔
      S = {.c0_20} ∨ S = {.c10_10} ∨ S = {.c20_0} := by
  constructor
  · intro ⟨⟨hW, hF⟩, hNoBlock⟩
    have hSub : S.Subsingleton := by
      intro a ha b hb
      have haW : a ∈ example1Worker S := hW.symm ▸ ha
      have hbW : b ∈ example1Worker S := hW.symm ▸ hb
      exact example1U1_injective
        (le_antisymm (hbW.2.2 a ha haW.2.1) (haW.2.2 b hb hbW.2.1))
    rcases S.eq_empty_or_nonempty with rfl | ⟨c, hcS⟩
    · exfalso
      have hnb := hNoBlock .c10_10 (Set.notMem_empty _)
      rcases hnb with h1 | h2
      · apply h1
        simp [example1U1]
      · apply h2
        simp [example1U2]
    · obtain rfl : S = {c} := Set.eq_singleton_iff_unique_mem.mpr ⟨hcS, fun x hx ↦ hSub hx hcS⟩
      have hcW : c ∈ example1Worker {c} := hW.symm ▸ Set.mem_singleton c
      have hcF : c ∈ example1Firm {c} := hF.symm ▸ Set.mem_singleton c
      cases c with
      | c0_20 => exact Or.inl rfl
      | c10_10 => exact Or.inr (Or.inl rfl)
      | c20_0 => exact Or.inr (Or.inr rfl)
      | cm10_30 =>
        have h0 := hcW.2.1
        simp [example1U1] at h0
      | c30_m10 =>
        have h0 := hcF.2.1
        simp [example1U2] at h0
      | c5_5 =>
        exfalso
        have hnb := hNoBlock .c10_10 (by simp)
        rcases hnb with h1 | h2
        · apply h1
          simp only [mem_example1Worker_iff, Set.mem_union, Set.mem_singleton_iff, or_true,
            true_and]
          refine ⟨by decide, ?_⟩
          rintro d (rfl | rfl) _ <;> decide
        · apply h2
          simp only [mem_example1Firm_iff, Set.mem_union, Set.mem_singleton_iff, or_true,
            true_and]
          refine ⟨by decide, ?_⟩
          rintro d (rfl | rfl) _ <;> decide
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨?_, ?_⟩, fun c hc ↦ ?_⟩
      · ext x; simp only [mem_example1Worker_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, by decide, by rintro _ rfl _; decide⟩⟩
      · ext x; simp only [mem_example1Firm_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, by decide, by rintro _ rfl _; decide⟩⟩
      · cases c with
        | c0_20 => exact (hc (Set.mem_singleton _)).elim
        | cm10_30 =>
          refine Or.inl fun h ↦ ?_
          have h0 := h.2.1
          simp [example1U1] at h0
        | c10_10 | c20_0 | c30_m10 | c5_5 =>
          refine Or.inr fun h ↦ ?_
          have hle := h.2.2 .c0_20 (Set.mem_union_left _ (Set.mem_singleton _)) (by decide)
          revert hle; decide
    · refine ⟨⟨?_, ?_⟩, fun c hc ↦ ?_⟩
      · ext x; simp only [mem_example1Worker_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, by decide, by rintro _ rfl _; decide⟩⟩
      · ext x; simp only [mem_example1Firm_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, by decide, by rintro _ rfl _; decide⟩⟩
      · cases c with
        | c10_10 => exact (hc (Set.mem_singleton _)).elim
        | c0_20 | cm10_30 | c5_5 =>
          refine Or.inl fun h ↦ ?_
          have hle := h.2.2 .c10_10 (Set.mem_union_left _ (Set.mem_singleton _)) (by decide)
          revert hle; decide
        | c20_0 | c30_m10 =>
          refine Or.inr fun h ↦ ?_
          have hle := h.2.2 .c10_10 (Set.mem_union_left _ (Set.mem_singleton _)) (by decide)
          revert hle; decide
    · refine ⟨⟨?_, ?_⟩, fun c hc ↦ ?_⟩
      · ext x; simp only [mem_example1Worker_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, by decide, by rintro _ rfl _; decide⟩⟩
      · ext x; simp only [mem_example1Firm_iff, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, by decide, by rintro _ rfl _; decide⟩⟩
      · cases c with
        | c20_0 => exact (hc (Set.mem_singleton _)).elim
        | c30_m10 =>
          refine Or.inr fun h ↦ ?_
          have h0 := h.2.1
          simp [example1U2] at h0
        | c0_20 | c10_10 | cm10_30 | c5_5 =>
          refine Or.inl fun h ↦ ?_
          have hle := h.2.2 .c20_0 (Set.mem_union_left _ (Set.mem_singleton _)) (by decide)
          revert hle; decide

/-- On `example1Firm`, the subsets `X = {.c0_20, .c10_10}` and `Y = {.c0_20}` satisfy
`example1Firm Y = example1Firm X` while `¬ X ⊆ Y`. -/
theorem example1Firm_closure_interval_counterexample :
    example1Firm {.c0_20} = example1Firm {.c0_20, .c10_10} ∧
      ¬ ({.c0_20, .c10_10} : Set Example1Contract) ⊆ {.c0_20} := by
  refine ⟨?_, fun hsub ↦ ?_⟩
  · ext c
    simp only [mem_example1Firm_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
    constructor
    · rintro ⟨rfl, _, _⟩
      refine ⟨Or.inl rfl, by decide, ?_⟩
      rintro d (rfl | rfl) _ <;> decide
    · rintro ⟨rfl | rfl, _, hmax⟩
      · exact ⟨rfl, by decide, by rintro _ rfl _; decide⟩
      · exfalso
        have hle := hmax .c0_20 (Or.inl rfl) (by decide)
        revert hle; decide
  · have hmem : Example1Contract.c10_10 ∈ ({.c0_20} : Set Example1Contract) := hsub (by simp)
    simp at hmem

/-- Worker choice function in the two-contract market on `Bool` (`false` = contract $a$,
`true` = contract $b$): $F(\emptyset) = \emptyset$, $F(\{\mathrm{false}\}) = \{\mathrm{false}\}$,
$F(\{\mathrm{true}\}) = \emptyset$, and $F(\{\mathrm{false}, \mathrm{true}\}) =
\{\mathrm{false}, \mathrm{true}\}$. -/
def example2Worker : ChoiceFunction Bool where
  toFun X := {x ∈ X | false ∈ X}
  apply_subset' _ _ hx := hx.1

/-- Firm choice function in the two-contract market on `Bool` (`false` = contract $a$,
`true` = contract $b$): $G(\emptyset) = \emptyset$, $G(\{\mathrm{false}\}) = \{\mathrm{false}\}$,
$G(\{\mathrm{true}\}) = \{\mathrm{true}\}$, and
$G(\{\mathrm{false}, \mathrm{true}\}) = \{\mathrm{true}\}$. -/
def example2Firm : ChoiceFunction Bool :=
  maxChoice (· < ·)

/-- Membership in `example2Worker X` holds if and only if `x ∈ X` and `false ∈ X`. -/
@[simp]
theorem mem_example2Worker_iff {X : Set Bool} {x : Bool} :
    x ∈ example2Worker X ↔ x ∈ X ∧ false ∈ X := by rfl

/-- Evaluation of `example2Worker` on `{false}`. -/
@[simp]
theorem example2Worker_singleton_false : example2Worker {false} = {false} := by
  ext x; simp

/-- Evaluation of `example2Worker` on `{true}`. -/
@[simp]
theorem example2Worker_singleton_true : example2Worker {true} = ∅ := by
  ext x; simp

/-- Evaluation of `example2Worker` on `{false, true}`. -/
@[simp]
theorem example2Worker_pair : example2Worker {false, true} = {false, true} := by
  ext x; simp

/-- Evaluation of `example2Firm` on `{false}`. -/
@[simp]
theorem example2Firm_singleton_false : example2Firm {false} = {false} := by
  ext b; cases b <;> simp [example2Firm]

/-- Evaluation of `example2Firm` on `{true}`. -/
@[simp]
theorem example2Firm_singleton_true : example2Firm {true} = {true} := by
  ext b; cases b <;> simp [example2Firm]

/-- Evaluation of `example2Firm` on `{false, true}`. -/
@[simp]
theorem example2Firm_pair : example2Firm {false, true} = {true} := by
  ext b; cases b <;> simp [example2Firm]

/-- `example2Worker` violates heredity because `true` is chosen from `{false, true}` but rejected
from `{true}`. -/
theorem not_isHereditary_example2Worker : ¬ example2Worker.IsHereditary := by
  rw [ChoiceFunction.isHereditary_def]
  intro hHer
  have hmem : true ∈ example2Worker {true} :=
    hHer (A := {true}) (B := {false, true}) (by simp) ⟨by simp, by simp⟩
  simp at hmem

/-- `example2Worker` is not a Plott choice function. -/
theorem not_isPlott_example2Worker : ¬ example2Worker.IsPlott :=
  fun hP ↦ not_isHereditary_example2Worker hP.isHereditary

/-- `example2Firm` is a Plott choice function. -/
theorem isPlott_example2Firm : example2Firm.IsPlott := by
  have hNoeth : IsNoetherianOrder (· < · : Bool → Bool → Prop) :=
    isNoetherianOrder_lt_iff_wellFoundedGT.mpr inferInstance
  exact hNoeth.isPlott_maxChoice

/-- The two-contract market `(example2Worker, example2Firm)` admits no stable set. -/
theorem not_isStableSet_example2 (S : Set Bool) :
    ¬ IsStableSet example2Worker example2Firm S := by
  rintro ⟨⟨hW, hF⟩, hNoBlock⟩
  by_cases hfalse : false ∈ S <;> by_cases htrue : true ∈ S
  · have hS : S = {false, true} := by
      ext b; cases b <;> simp [hfalse, htrue]
    rw [hS, example2Firm_pair] at hF
    have hmem : false ∈ ({true} : Set Bool) :=
      hF.symm ▸ (by simp : false ∈ ({false, true} : Set Bool))
    simp at hmem
  · have hSu : S ∪ {true} = {false, true} := by
      ext b; cases b <;> simp [hfalse, htrue]
    rcases hNoBlock true htrue with h1 | h2
    · rw [hSu, example2Worker_pair] at h1
      exact h1 (by simp)
    · rw [hSu, example2Firm_pair] at h2
      exact h2 (by simp)
  · have hmem : true ∈ example2Worker S := hW.symm ▸ htrue
    exact hfalse hmem.2
  · have hS : S = ∅ := by
      ext b; cases b <;> simp [hfalse, htrue]
    subst hS
    rcases hNoBlock false (Set.notMem_empty false) with h1 | h2
    · simp at h1
    · simp at h2

end Examples

/-! ### Structural Properties of Stable Contract Systems -/

section PropertiesOfStableSets

variable {C : Type*}

/-- Closure characterization (`S2'`) of the absence of blocking contracts for Plott choice
functions: `HasNoBlockingContract F G S` holds if and only if
`F.closureSet S ∪ G.closureSet S = Set.univ`. -/
theorem hasNoBlockingContract_iff_closureSet_union_eq_univ {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) {S : Set C} :
    HasNoBlockingContract F G S ↔ F.closureSet S ∪ G.closureSet S = Set.univ := by
  rw [hasNoBlockingContract_def]
  constructor
  · intro h
    ext c
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hcS : c ∈ S
    · exact Or.inl (F.subset_closureSet S hcS)
    · rcases h c hcS with hcF | hcG
      · refine Or.inl (hF.mem_closureSet_iff.mpr ?_)
        refine (ChoiceFunction.isOutcast_def.mp hF.isOutcast ?_ Set.subset_union_left).symm
        intro x hx
        rcases F.apply_subset (S ∪ {c}) hx with hxS | hxc
        · exact hxS
        · exact (hcF (Set.mem_singleton_iff.mp hxc ▸ hx)).elim
      · refine Or.inr (hG.mem_closureSet_iff.mpr ?_)
        refine (ChoiceFunction.isOutcast_def.mp hG.isOutcast ?_ Set.subset_union_left).symm
        intro x hx
        rcases G.apply_subset (S ∪ {c}) hx with hxS | hxc
        · exact hxS
        · exact (hcG (Set.mem_singleton_iff.mp hxc ▸ hx)).elim
  · intro huniv c hcS
    have hmem : c ∈ F.closureSet S ∪ G.closureSet S := huniv ▸ Set.mem_univ c
    rcases hmem with hcF | hcG
    · refine Or.inl ?_
      rw [hF.mem_closureSet_iff.mp hcF]
      exact fun h ↦ hcS (F.apply_subset S h)
    · refine Or.inr ?_
      rw [hG.mem_closureSet_iff.mp hcG]
      exact fun h ↦ hcS (G.apply_subset S h)

/-- Closure characterization of stability for Plott choice functions: `S` is stable if and only if
`S` is individually rational and `F.closureSet S ∪ G.closureSet S = Set.univ`. -/
theorem isStableSet_iff_closureSet_union_eq_univ {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) {S : Set C} :
    IsStableSet F G S ↔
      IsIndividuallyRational F G S ∧ F.closureSet S ∪ G.closureSet S = Set.univ := by
  rw [isStableSet_def, hasNoBlockingContract_iff_closureSet_union_eq_univ hF hG]

/-- Antisymmetry of the Blair preorder `G.blairLE` restricted to stable sets. -/
theorem blairLE_antisymm_of_isStableSet {F G : ChoiceFunction C} (hG : G.IsPlott)
    {S T : Set C} (hS : IsStableSet F G S) (hT : IsStableSet F G T)
    (hST : G.blairLE S T) (hTS : G.blairLE T S) : S = T := by
  have h1 : G (S ∪ T) = T := (hG.blairLE_iff_apply_union_eq.mp hST).trans hT.apply_right
  have h2 : G (T ∪ S) = S := (hG.blairLE_iff_apply_union_eq.mp hTS).trans hS.apply_right
  rw [← h2, Set.union_comm, h1]

/-- Antisymmetry of the Blair preorder `F.blairLE` restricted to stable sets. -/
theorem blairLE_antisymm_left_of_isStableSet {F G : ChoiceFunction C} (hF : F.IsPlott)
    {S T : Set C} (hS : IsStableSet F G S) (hT : IsStableSet F G T)
    (hST : F.blairLE S T) (hTS : F.blairLE T S) : S = T :=
  blairLE_antisymm_of_isStableSet hF hS.symm hT.symm hST hTS

/-- The Blair partial order on `StableSet F G` induced by `G.blairLE` when `G` is a Plott
function. -/
@[instance_reducible]
def stableSetPartialOrder {F G : ChoiceFunction C} (hG : G.IsPlott) :
    PartialOrder (StableSet F G) where
  le S T := G.blairLE S.1 T.1
  lt S T := G.blairLE S.1 T.1 ∧ ¬ G.blairLE T.1 S.1
  le_refl S := G.blairLE_refl S.1
  le_trans _ _ _ hST hTU := hG.blairLE_trans hST hTU
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm S T hST hTS := Subtype.ext (blairLE_antisymm_of_isStableSet hG S.2 T.2 hST hTS)

/-- Characterization of the order relation in `stableSetPartialOrder hG`. -/
@[simp]
theorem stableSetPartialOrder_le_def {F G : ChoiceFunction C} (hG : G.IsPlott)
    (S T : StableSet F G) : (stableSetPartialOrder hG).le S T ↔ G.blairLE S.1 T.1 := by rfl

/-- If `S` is a stable set and `G.blairLE S T` for an arbitrary subset `T ⊆ C`, then
`F.blairLE (G T) S`. -/
theorem apply_blairLE_of_isStableSet {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    {S T : Set C} (hS : IsStableSet F G S) (hST : G.blairLE S T) :
    F.blairLE (G T) S := by
  rw [hF.blairLE_iff_subset_closureSet]
  have hGST : G (S ∪ T) = G T := hG.blairLE_iff_apply_union_eq.mp hST
  intro x hxGT
  by_cases hxS : x ∈ S
  · exact F.subset_closureSet S hxS
  · rw [hF.mem_closureSet_iff]
    refine (ChoiceFunction.isOutcast_def.mp hF.isOutcast ?_ Set.subset_union_left).symm
    intro y hy
    rcases F.apply_subset (S ∪ {x}) hy with hyS | hyx
    · exact hyS
    · obtain rfl : y = x := Set.mem_singleton_iff.mp hyx
      rcases hS.2 y hxS with hyF | hyG
      · exact (hyF hy).elim
      · have hyT : y ∈ T := G.apply_subset T hxGT
        have hyGSx : y ∈ G (S ∪ {y}) :=
          ChoiceFunction.isHereditary_def.mp hG.isHereditary
            (Set.union_subset_union_right S (Set.singleton_subset_iff.mpr hyT))
            ⟨hGST.symm ▸ hxGT, Set.mem_union_right S (Set.mem_singleton y)⟩
        exact (hyG hyGSx).elim

/-- Symmetric version: if `S` is stable and `F.blairLE S T`, then `G.blairLE (F T) S`. -/
theorem apply_blairLE_of_isStableSet_symm {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) {S T : Set C} (hS : IsStableSet F G S)
    (hST : F.blairLE S T) : G.blairLE (F T) S :=
  apply_blairLE_of_isStableSet hG hF hS.symm hST

/-- Roth's polarization of interests on stable sets: for any two stable sets `S` and `T`,
`G.blairLE T S` holds if and only if `F.blairLE S T` holds. -/
theorem blairLE_iff_blairLE_swap_of_isStableSet {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) {S T : Set C}
    (hS : IsStableSet F G S) (hT : IsStableSet F G T) :
    G.blairLE T S ↔ F.blairLE S T := by
  constructor
  · intro hTS
    have h := apply_blairLE_of_isStableSet hF hG hT hTS
    rwa [hS.apply_right] at h
  · intro hST
    have h := apply_blairLE_of_isStableSet_symm hF hG hS hST
    rwa [hT.apply_left] at h

end PropertiesOfStableSets

/-! ### Stable Pairs, Semi-Stable Pairs, Improvement Operator, and Zorn Existence -/

section StableAndSemiStablePairs

variable {C : Type*}

/-- A pair `P = (Y, Z)` of subsets of `C` is a stable pair for `F` and `G` if `Y ∪ Z = Set.univ`
(`SP1`) and `G Y = F Z` (`SP2`). -/
def IsStablePair (F G : ChoiceFunction C) (P : Set C × Set C) : Prop :=
  P.1 ∪ P.2 = Set.univ ∧ G P.1 = F P.2

/-- Unfolding lemma for `IsStablePair`. -/
theorem isStablePair_def {F G : ChoiceFunction C} {P : Set C × Set C} :
    IsStablePair F G P ↔ P.1 ∪ P.2 = Set.univ ∧ G P.1 = F P.2 := by rfl

/-- If `P = (Y, Z)` is a stable pair for Plott functions `F` and `G`, then `G Y` is a stable set. -/
theorem IsStablePair.isStableSet_fst {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) {P : Set C × Set C} (hP : IsStablePair F G P) :
    IsStableSet F G (G P.1) := by
  rw [isStableSet_iff_closureSet_union_eq_univ hF hG, isIndividuallyRational_def]
  have hFG : F (G P.1) = G P.1 := by rw [hP.2, hF.idem P.2]
  have hGG : G (G P.1) = G P.1 := hG.idem P.1
  refine ⟨⟨hFG, hGG⟩, ?_⟩
  have hYcl : P.1 ⊆ G.closureSet (G P.1) :=
    (hG.apply_eq_iff_subset_closureSet.mp hGG.symm).2
  have hZcl : P.2 ⊆ F.closureSet (G P.1) :=
    (hF.apply_eq_iff_subset_closureSet.mp (hP.2.symm.trans hFG.symm)).2
  refine Set.univ_subset_iff.mp ?_
  rw [← hP.1, Set.union_comm]
  exact Set.union_subset_union hZcl hYcl

/-- If `P = (Y, Z)` is a stable pair for Plott functions `F` and `G`, then `F Z` is a stable set. -/
theorem IsStablePair.isStableSet_snd {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) {P : Set C × Set C} (hP : IsStablePair F G P) :
    IsStableSet F G (F P.2) :=
  hP.2 ▸ hP.isStableSet_fst hF hG

/-- For a stable set `S` and Plott function `G`, `G (G.closureSet S) = S`. -/
theorem IsStableSet.apply_closureSet_right {F G : ChoiceFunction C}
    (hG : G.IsPlott) {S : Set C} (hS : IsStableSet F G S) :
    G (G.closureSet S) = S :=
  (hG.apply_closureSet S).trans hS.apply_right

/-- For a stable set `S` and Plott function `F`, `F (F.closureSet S) = S`. -/
theorem IsStableSet.apply_closureSet_left {F G : ChoiceFunction C}
    (hF : F.IsPlott) {S : Set C} (hS : IsStableSet F G S) :
    F (F.closureSet S) = S :=
  (hF.apply_closureSet S).trans hS.apply_left

/-- Conversely, if `S` is a stable set for Plott functions `F` and `G`, then
`(G.closureSet S, F.closureSet S)` is a stable pair. -/
theorem IsStableSet.isStablePair_closureSet {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) {S : Set C} (hS : IsStableSet F G S) :
    IsStablePair F G (G.closureSet S, F.closureSet S) := by
  rw [isStablePair_def]
  refine ⟨?_, ?_⟩
  · rw [Set.union_comm]
    exact ((isStableSet_iff_closureSet_union_eq_univ hF hG).mp hS).2
  · rw [hS.apply_closureSet_right hG, hS.apply_closureSet_left hF]

/-- A pair `P = (Y, Z)` of subsets of `C` is a semi-stable pair for `F` and `G` if
`Y ∪ Z = Set.univ` (`SSP1`) and `G Y ⊆ F Z` (`SSP2`). -/
def IsSemiStablePair (F G : ChoiceFunction C) (P : Set C × Set C) : Prop :=
  P.1 ∪ P.2 = Set.univ ∧ G P.1 ⊆ F P.2

/-- Unfolding lemma for `IsSemiStablePair`. -/
theorem isSemiStablePair_def {F G : ChoiceFunction C} {P : Set C × Set C} :
    IsSemiStablePair F G P ↔ P.1 ∪ P.2 = Set.univ ∧ G P.1 ⊆ F P.2 := by rfl

/-- Every stable pair is a semi-stable pair. -/
theorem IsStablePair.isSemiStablePair {F G : ChoiceFunction C} {P : Set C × Set C}
    (hP : IsStablePair F G P) : IsSemiStablePair F G P :=
  ⟨hP.1, hP.2.subset⟩

/-- The pair `(∅, Set.univ)` is always semi-stable for any choice functions `F` and `G`. -/
theorem isSemiStablePair_empty_univ (F G : ChoiceFunction C) :
    IsSemiStablePair F G (∅, Set.univ) := by
  rw [isSemiStablePair_def]
  simp

/-- The subtype `SSP` of semi-stable pairs for choice functions `F` and `G`, defined as a distinct
type synonym of `{P : Set C × Set C // IsSemiStablePair F G P}` so its bespoke order
(`Y ⊆ Y' ∧ Z' ⊆ Z`) does not collide with `Subtype.instLE`. -/
@[expose]
def SemiStablePair (F G : ChoiceFunction C) : Type _ :=
  {P : Set C × Set C // IsSemiStablePair F G P}

/-- Componentwise extensionality for `SemiStablePair F G`. -/
@[ext]
theorem SemiStablePair.ext {F G : ChoiceFunction C} {P P' : SemiStablePair F G}
    (h₁ : P.1.1 = P'.1.1) (h₂ : P.1.2 = P'.1.2) : P = P' :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- Partial order on `SemiStablePair F G` where the first component increases and the second
component decreases: `P ≤ P' ↔ P.1.1 ⊆ P'.1.1 ∧ P'.1.2 ⊆ P.1.2`. -/
instance instPartialOrderSemiStablePair {F G : ChoiceFunction C} :
    PartialOrder (SemiStablePair F G) where
  le P P' := P.1.1 ⊆ P'.1.1 ∧ P'.1.2 ⊆ P.1.2
  le_refl _ := ⟨Set.Subset.rfl, Set.Subset.rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩
  le_antisymm _ _ h₁ h₂ := SemiStablePair.ext (h₁.1.antisymm h₂.1) (h₂.2.antisymm h₁.2)

/-- Characterization of the partial order on `SemiStablePair F G`. -/
@[simp]
theorem SemiStablePair.le_def {F G : ChoiceFunction C} {P P' : SemiStablePair F G} :
    P ≤ P' ↔ P.1.1 ⊆ P'.1.1 ∧ P'.1.2 ⊆ P.1.2 := by rfl

/-- Bottom element `(∅, Set.univ)` of the poset `SemiStablePair F G`. -/
instance instOrderBotSemiStablePair {F G : ChoiceFunction C} :
    OrderBot (SemiStablePair F G) where
  bot := ⟨(∅, Set.univ), isSemiStablePair_empty_univ F G⟩
  bot_le P := ⟨Set.empty_subset P.1.1, Set.subset_univ P.1.2⟩

/-- Underlying pair of `⊥ : SemiStablePair F G`. -/
@[simp]
theorem SemiStablePair.coe_bot (F G : ChoiceFunction C) :
    (⊥ : SemiStablePair F G).1 = (∅, Set.univ) := by rfl

/-- One-step Gale–Shapley improvement map $\Phi(Y, Z) = (Y \cup F(Z), (Z \setminus F(Z)) \cup
G(F(Z)))$ on raw subset pairs. -/
def improveRaw (F G : ChoiceFunction C) (P : Set C × Set C) : Set C × Set C :=
  (P.1 ∪ F P.2, (P.2 \ F P.2) ∪ G (F P.2))

/-- First component of `improveRaw F G P`. -/
@[simp]
theorem improveRaw_fst (F G : ChoiceFunction C) (P : Set C × Set C) :
    (improveRaw F G P).1 = P.1 ∪ F P.2 := by rfl

/-- Second component of `improveRaw F G P`. -/
@[simp]
theorem improveRaw_snd (F G : ChoiceFunction C) (P : Set C × Set C) :
    (improveRaw F G P).2 = (P.2 \ F P.2) ∪ G (F P.2) := by rfl

/-- Lehmann's formula for the second component of the improvement operator:
`(improveRaw F G P).2 = P.2 \ (F P.2 \ G (F P.2))`. -/
theorem improveRaw_snd_eq_diff (F G : ChoiceFunction C) (P : Set C × Set C) :
    (improveRaw F G P).2 = P.2 \ (F P.2 \ G (F P.2)) := by
  ext x
  simp only [improveRaw_snd, Set.mem_union, Set.mem_sdiff]
  constructor
  · rintro (⟨hxZ, hxFZ⟩ | hxGFZ)
    · exact ⟨hxZ, fun h ↦ hxFZ h.1⟩
    · have hxFZ : x ∈ F P.2 := G.apply_subset (F P.2) hxGFZ
      exact ⟨F.apply_subset P.2 hxFZ, fun h ↦ h.2 hxGFZ⟩
  · rintro ⟨hxZ, hnot⟩
    by_cases hxFZ : x ∈ F P.2
    · exact Or.inr (by_contra fun hxGFZ ↦ hnot ⟨hxFZ, hxGFZ⟩)
    · exact Or.inl ⟨hxZ, hxFZ⟩

/-- `improveRaw F G` preserves semi-stability when `F` and `G` are Plott functions. -/
theorem IsSemiStablePair.improveRaw {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) {P : Set C × Set C} (hP : IsSemiStablePair F G P) :
    IsSemiStablePair F G (Papers.arxiv_2108_06786.improveRaw F G P) := by
  rw [isSemiStablePair_def]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [improveRaw_fst, improveRaw_snd, Set.mem_union, Set.mem_sdiff, Set.mem_univ,
      iff_true]
    have hx : x ∈ P.1 ∪ P.2 := hP.1 ▸ Set.mem_univ x
    rcases hx with hxY | hxZ
    · exact Or.inl (Or.inl hxY)
    · by_cases hxFZ : x ∈ F P.2
      · exact Or.inl (Or.inr hxFZ)
      · exact Or.inr (Or.inl ⟨hxZ, hxFZ⟩)
  · have hGY' : G (P.1 ∪ F P.2) = G (F P.2) := by
      rw [ChoiceFunction.isPlott_def.mp hG P.1 (F P.2),
        Set.union_eq_self_of_subset_left hP.2]
    have hZ'sub : (Papers.arxiv_2108_06786.improveRaw F G P).2 ⊆ P.2 := by
      rw [improveRaw_snd_eq_diff]
      exact Set.sdiff_subset
    rw [improveRaw_fst, hGY']
    intro x hxGFZ
    exact ChoiceFunction.isHereditary_def.mp hF.isHereditary hZ'sub
      ⟨G.apply_subset (F P.2) hxGFZ, Set.mem_union_right _ hxGFZ⟩

/-- Bundled improvement operator $\Phi : \mathrm{SSP} \to \mathrm{SSP}$ on `SemiStablePair F G` for
Plott choice functions `F` and `G`. -/
def improvePair {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P : SemiStablePair F G) : SemiStablePair F G :=
  ⟨improveRaw F G P.1, P.2.improveRaw hF hG⟩

/-- Underlying raw pair of `improvePair hF hG P`. -/
@[simp]
theorem coe_improvePair {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P : SemiStablePair F G) : (improvePair hF hG P).1 = improveRaw F G P.1 := by rfl

/-- The improvement operator progresses upward in the semi-stable pair order:
`P ≤ improvePair hF hG P`. -/
theorem le_improvePair {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P : SemiStablePair F G) : P ≤ improvePair hF hG P := by
  rw [SemiStablePair.le_def, coe_improvePair, improveRaw_fst, improveRaw_snd_eq_diff]
  exact ⟨Set.subset_union_left, Set.sdiff_subset⟩

/-- A semi-stable pair `P` is a stable pair if and only if it is a fixed point of `improvePair`. -/
theorem isStablePair_iff_improvePair_eq_self {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P : SemiStablePair F G) :
    IsStablePair F G P.1 ↔ improvePair hF hG P = P := by
  constructor
  · intro hSP
    refine SemiStablePair.ext ?_ ?_
    · change P.1.1 ∪ F P.1.2 = P.1.1
      rw [← hSP.2]
      exact Set.union_eq_self_of_subset_right (G.apply_subset P.1.1)
    · change (improveRaw F G P.1).2 = P.1.2
      rw [improveRaw_snd_eq_diff, ← hSP.2, hG.idem P.1.1, Set.sdiff_self, Set.sdiff_empty]
  · intro hEq
    have hY : P.1.1 ∪ F P.1.2 = P.1.1 := congrArg (fun Q : SemiStablePair F G ↦ Q.1.1) hEq
    have hZ : (improveRaw F G P.1).2 = P.1.2 := congrArg (fun Q : SemiStablePair F G ↦ Q.1.2) hEq
    rw [improveRaw_snd_eq_diff] at hZ
    have hFZY : F P.1.2 ⊆ P.1.1 := Set.subset_union_right.trans hY.subset
    have hGFZ_eq : G (F P.1.2) = F P.1.2 := by
      refine (G.apply_subset (F P.1.2)).antisymm fun x hxFZ ↦ ?_
      by_contra hxGFZ
      have hxZ : x ∈ P.1.2 := F.apply_subset P.1.2 hxFZ
      have hxZ' : x ∈ P.1.2 \ (F P.1.2 \ G (F P.1.2)) := hZ.symm ▸ hxZ
      exact hxZ'.2 ⟨hxFZ, hxGFZ⟩
    have hGY_eq : G (F P.1.2) = G P.1.1 :=
      ChoiceFunction.isOutcast_def.mp hG.isOutcast P.2.2 hFZY
    exact ⟨P.2.1, hGY_eq.symm.trans hGFZ_eq⟩

/-- Every maximal element of the poset `SemiStablePair F G` is a stable pair. -/
theorem isStablePair_of_isMax {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott)
    (P : SemiStablePair F G) (hMax : IsMax P) : IsStablePair F G P.1 :=
  (isStablePair_iff_improvePair_eq_self hF hG P).mpr
    (le_antisymm (hMax (le_improvePair hF hG P)) (le_improvePair hF hG P))

/-- Componentwise union–intersection of any indexed family of semi-stable pairs (including over an
empty index type) is semi-stable when `F` and `G` are Plott functions. -/
theorem isSemiStablePair_iUnion_iInter {ι : Sort*} {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P : ι → SemiStablePair F G) :
    IsSemiStablePair F G (⋃ i, (P i).1.1, ⋂ i, (P i).1.2) := by
  rw [isSemiStablePair_def]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_iInter, Set.mem_univ, iff_true]
    by_cases hx : ∃ i, x ∈ (P i).1.1
    · exact Or.inl hx
    · push Not at hx
      refine Or.inr fun i ↦ ?_
      have hi : x ∈ (P i).1.1 ∪ (P i).1.2 := (P i).2.1 ▸ Set.mem_univ x
      exact hi.resolve_left (hx i)
  · intro y hyGY
    obtain ⟨i₀, hyGi₀⟩ := Set.mem_iUnion.mp (hG.apply_iUnion_subset (fun i ↦ (P i).1.1) hyGY)
    have hyZ : y ∈ ⋂ i, (P i).1.2 := by
      refine Set.mem_iInter.mpr fun i ↦ ?_
      by_contra hyZi
      have hyYi : y ∈ (P i).1.1 :=
        ((P i).2.1 ▸ Set.mem_univ y : y ∈ (P i).1.1 ∪ (P i).1.2).resolve_right hyZi
      have hyGYi : y ∈ G (P i).1.1 :=
        ChoiceFunction.isHereditary_def.mp hG.isHereditary
          (Set.subset_iUnion (fun j ↦ (P j).1.1) i) ⟨hyGY, hyYi⟩
      exact hyZi (F.apply_subset (P i).1.2 ((P i).2.2 hyGYi))
    exact ChoiceFunction.isHereditary_def.mp hF.isHereditary
      (Set.iInter_subset (fun j ↦ (P j).1.2) i₀) ⟨(P i₀).2.2 hyGi₀, hyZ⟩

/-- Indexed supremum `(⋃ i, (P i).1.1, ⋂ i, (P i).1.2)` in `SemiStablePair F G` for Plott choice
functions `F` and `G`. -/
def semiStableSup {ι : Sort*} {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P : ι → SemiStablePair F G) : SemiStablePair F G :=
  ⟨(⋃ i, (P i).1.1, ⋂ i, (P i).1.2), isSemiStablePair_iUnion_iInter hF hG P⟩

/-- First component of `semiStableSup hF hG P`. -/
@[simp]
theorem semiStableSup_fst {ι : Sort*} {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P : ι → SemiStablePair F G) :
    (semiStableSup hF hG P).1.1 = ⋃ i, (P i).1.1 := by rfl

/-- Second component of `semiStableSup hF hG P`. -/
@[simp]
theorem semiStableSup_snd {ι : Sort*} {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P : ι → SemiStablePair F G) :
    (semiStableSup hF hG P).1.2 = ⋂ i, (P i).1.2 := by rfl

/-- Each `P i` is bounded above by `semiStableSup hF hG P`. -/
theorem le_semiStableSup {ι : Sort*} {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P : ι → SemiStablePair F G) (i : ι) :
    P i ≤ semiStableSup hF hG P :=
  ⟨Set.subset_iUnion (fun j ↦ (P j).1.1) i, Set.iInter_subset (fun j ↦ (P j).1.2) i⟩

/-- `semiStableSup hF hG P` is the least upper bound of the family `P`. -/
theorem semiStableSup_le {ι : Sort*} {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) {P : ι → SemiStablePair F G} {Q : SemiStablePair F G}
    (hQ : ∀ i, P i ≤ Q) : semiStableSup hF hG P ≤ Q :=
  ⟨Set.iUnion_subset fun i ↦ (hQ i).1, Set.subset_iInter fun i ↦ (hQ i).2⟩

/-- Every chain (and in fact every subset) in `SemiStablePair F G` admits an upper bound when `F`
and `G` are Plott functions. -/
theorem exists_le_of_isChain {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott) :
    ∀ c : Set (SemiStablePair F G), IsChain (· ≤ ·) c →
      ∃ ub : SemiStablePair F G, ∀ P ∈ c, P ≤ ub :=
  fun c _ ↦
    ⟨semiStableSup hF hG (fun P : c ↦ P.1),
      fun P hP ↦ le_semiStableSup hF hG (fun Q : c ↦ Q.1) ⟨P, hP⟩⟩

/-- Zorn's lemma existence of a maximal semi-stable pair dominating any given semi-stable pair
`P₀` when `F` and `G` are Plott functions. -/
theorem exists_isMax_semiStablePair_ge {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P₀ : SemiStablePair F G) :
    ∃ P : SemiStablePair F G, P₀ ≤ P ∧ IsMax P :=
  zorn_le_nonempty_Ici₀ P₀
    (fun c _ hc _ _ ↦ exists_le_of_isChain hF hG c hc)
    P₀ le_rfl

/-- Every semi-stable pair `P₀` is dominated by a stable pair when `F` and `G` are Plott
functions. -/
theorem exists_isStablePair_ge {F G : ChoiceFunction C}
    (hF : F.IsPlott) (hG : G.IsPlott) (P₀ : SemiStablePair F G) :
    ∃ P : SemiStablePair F G, P₀ ≤ P ∧ IsStablePair F G P.1 := by
  obtain ⟨P, hP₀P, hMax⟩ := exists_isMax_semiStablePair_ge hF hG P₀
  exact ⟨P, hP₀P, isStablePair_of_isMax hF hG P hMax⟩

/-- Existence of a stable set of contracts for any pair of Plott choice functions `F` and `G`. -/
theorem exists_isStableSet {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott) :
    ∃ S : Set C, IsStableSet F G S := by
  obtain ⟨P, _, hSP⟩ := exists_isStablePair_ge hF hG ⊥
  exact ⟨G P.1.1, hSP.isStableSet_fst hF hG⟩

/-- The subtype `StableSet F G` of stable contract sets is nonempty whenever `F` and `G` are Plott
functions. -/
theorem nonempty_stableSet {F G : ChoiceFunction C} (hF : F.IsPlott) (hG : G.IsPlott) :
    Nonempty (StableSet F G) :=
  let ⟨S, hS⟩ := exists_isStableSet hF hG
  ⟨⟨S, hS⟩⟩

end StableAndSemiStablePairs

end Papers.arxiv_2108_06786
