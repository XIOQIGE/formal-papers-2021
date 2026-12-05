module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Krupski, "On the descriptive
   complexity of homogeneous continua", arXiv:2103.01202, https://arxiv.org/abs/2103.01202, DOI:
   https://doi.org/10.1016/j.topol.2021.107794. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.PartialMap
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Papers.arxiv_2103_01202.Cube

import PaperLib.Topology.Homeomorph.Effros

/-!
# Partial Autohomeomorphisms, Effros Compact-Covering, and Pointwise Lifting

This module formalizes the Polish subspace $Aut_p(I^n)$ of continuum-domain partial
autohomeomorphisms of the $n$-cube $I^n$ (`n : ℕ∞`), the closed topological embeddings of
homeomorphism groups $H(X)$ into $H_p(I^n, I^n)$ (for $X \in 2^{I^n}$) and into $Aut_p(I^n)$
(for $X \in C(I^n)$), the disconnected two-point compactum counterexample for $1 \le n \le \omega$,
the Effros open-mapping and compact-covering evaluation properties on any homogeneous compactum,
and the compact-covering characterization `\eqref{F}` of the incidence locus
$\mathcal{F} = \{(X, a) \in C(I^n) \times I^n : a \in X,\ X \in \mathcal{H}(I^n)\}$
from Paweł Krupski, *On the descriptive complexity of homogeneous continua* (`arXiv:2103.01202`).

## Main declarations

- `Papers.arxiv_2103_01202.partialAutSet`,
  `Papers.arxiv_2103_01202.PartialAut`,
  `Papers.arxiv_2103_01202.isClosed_partialAutSet`,
  `Papers.arxiv_2103_01202.instPolishSpacePartialAut`,
  `Papers.arxiv_2103_01202.polishSpace_nonemptyCompacts_partialAut`:
  closedness and Polishness of $Aut_p(I^n)$ inside $H_p(I^n, I^n)$ and Polishness of its
  Vietoris compact hyperspace $2^{Aut_p(I^n)}$.
- `Papers.arxiv_2103_01202.compactsHomeoEmbed`,
  `Papers.arxiv_2103_01202.isClosedEmbedding_compactsHomeoEmbed`,
  `Papers.arxiv_2103_01202.range_compactsHomeoEmbed`:
  closed embedding of $H(X)$ into $H_p(I^n, I^n)$ for any $X \in 2^{I^n}$.
- `Papers.arxiv_2103_01202.autoHomeoEmbed`,
  `Papers.arxiv_2103_01202.dom_autoHomeoEmbed`,
  `Papers.arxiv_2103_01202.cod_autoHomeoEmbed`,
  `Papers.arxiv_2103_01202.coe_autoHomeoEmbed_apply`,
  `Papers.arxiv_2103_01202.mem_graph_autoHomeoEmbed_iff`,
  `Papers.arxiv_2103_01202.range_autoHomeoEmbed`,
  `Papers.arxiv_2103_01202.isClosed_range_autoHomeoEmbed`,
  `Papers.arxiv_2103_01202.isClosedEmbedding_autoHomeoEmbed`,
  `Papers.arxiv_2103_01202.tendsto_homeomorph_iff_tendstoUniformly`:
  closed embedding of $H(X)$ into $Aut_p(I^n)$ for any continuum $X \in C(I^n)$, and
  equivalence of the `X ≃ₜ X` topology with uniform convergence.
- `Papers.arxiv_2103_01202.disconnectedTwoPointCompact`,
  `Papers.arxiv_2103_01202.not_isConnected_disconnectedTwoPointCompact`,
  `Papers.arxiv_2103_01202.refl_disconnectedTwoPointCompact_notMem_partialAutSet`:
  explicit disconnected compactum counterexample for every $1 \le n \le \omega$ (in particular
  all $2 \le n \le \omega$).
- `Papers.arxiv_2103_01202.homogeneousCompactum_eval_isOpenMap_and_surjective`,
  `Papers.arxiv_2103_01202.homogeneousCompactum_eval_exists_isCompact_eq`:
  Effros open-mapping surjection and closed-set compact-covering theorem for evaluation on any
  homogeneous compactum.
- `Papers.arxiv_2103_01202.homPointPairs`,
  `Papers.arxiv_2103_01202.partialEvalImage`,
  `Papers.arxiv_2103_01202.mem_homPointPairs_iff_exists_compacts_partialAut`,
  `Papers.arxiv_2103_01202.homPointPairs_eq_lifting`,
  `Papers.arxiv_2103_01202.homPointPairs_fst_image`:
  the incidence set $\mathcal{F}$, its compact-covering characterization `\eqref{F}`, and its
  first projection $\mathcal{H}(I^n)$.

## Source correspondence

- `main.tex` (`arXiv:2103.01202`):
  - Subspace $Aut_p(I^n)$ and closed embeddings of $H(X)$ (lines 88–92):
    `Papers.arxiv_2103_01202.partialAutSet`,
    `Papers.arxiv_2103_01202.PartialAut`,
    `Papers.arxiv_2103_01202.compactsHomeoEmbed`,
    `Papers.arxiv_2103_01202.isClosedEmbedding_compactsHomeoEmbed`,
    `Papers.arxiv_2103_01202.range_compactsHomeoEmbed`,
    `Papers.arxiv_2103_01202.autoHomeoEmbed`,
    `Papers.arxiv_2103_01202.range_autoHomeoEmbed`,
    `Papers.arxiv_2103_01202.isClosed_range_autoHomeoEmbed`,
    `Papers.arxiv_2103_01202.isClosedEmbedding_autoHomeoEmbed`,
    `Papers.arxiv_2103_01202.tendsto_homeomorph_iff_tendstoUniformly`.
  - Lemma `` (lines 97–99):
    `Papers.arxiv_2103_01202.isClosed_partialAutSet`,
    `Papers.arxiv_2103_01202.instPolishSpacePartialAut`,
    `Papers.arxiv_2103_01202.polishSpace_nonemptyCompacts_partialAut`.
  - Lemma `` (lines 102–109):
    `Papers.arxiv_2103_01202.homogeneousCompactum_eval_isOpenMap_and_surjective`,
    `Papers.arxiv_2103_01202.homogeneousCompactum_eval_exists_isCompact_eq`.
  - Definition of $\mathcal{F}$ and equation `\eqref{F}` (lines 111–115):
    `Papers.arxiv_2103_01202.homPointPairs`,
    `Papers.arxiv_2103_01202.homPointPairs_def`,
    `Papers.arxiv_2103_01202.mem_homPointPairs_iff`,
    `Papers.arxiv_2103_01202.partialEvalImage`,
    `Papers.arxiv_2103_01202.partialEvalImage_def`,
    `Papers.arxiv_2103_01202.mem_partialEvalImage_iff`,
    `Papers.arxiv_2103_01202.mem_homPointPairs_iff_exists_compacts_partialAut`,
    `Papers.arxiv_2103_01202.homPointPairs_eq_lifting`,
    `Papers.arxiv_2103_01202.homPointPairs_fst_image`.

## Source discrepancy notes

- Line 88 of `main.tex` states that for any $X \in 2^{I^n}$, the
  autohomeomorphism space $H(X)$ (under uniform convergence) is a closed subspace of $Aut_p(I^n)$.
  When $X \in 2^{I^n}$ is disconnected, its elements are not connected domains, so $H(X)$ does not
  embed into $Aut_p(I^n)$: specifically, for every $1 \le n \le \omega$ (in particular all
  $2 \le n \le \omega$), the two-point compactum `disconnectedTwoPointCompact` has identity
  autohomeomorphism in $H_p(I^n, I^n)$ outside `partialAutSet n`
  (`refl_disconnectedTwoPointCompact_notMem_partialAutSet`). The repaired statements are that $H(X)$
  embeds as a closed subspace of $H_p(I^n, I^n)$ for every $X \in 2^{I^n}$
  (`isClosedEmbedding_compactsHomeoEmbed`) and embeds as a closed subspace of $Aut_p(I^n)$
  when $X \in C(I^n)$ (`isClosedEmbedding_autoHomeoEmbed`).
-/

@[expose] public section

namespace Papers.arxiv_2103_01202

open Filter Function Set Topology TopologicalSpace

/-! ### Part 1: The Polish Subspace $Aut_p(I^n)$ -/

/-- The subset $Aut_p(I^n) \subseteq H_p(I^n, I^n)$ of partial autohomeomorphisms of `Cube n`
whose domain equals their codomain and is connected. -/
def partialAutSet (n : ℕ∞) : Set (CompactPartialHomeo (Cube n) (Cube n)) :=
  {h | h.dom = h.cod ∧ IsConnected (h.dom : Set (Cube n))}

/-- Definitional unfolding of `partialAutSet`. -/
lemma partialAutSet_def (n : ℕ∞) :
    partialAutSet n =
      {h : CompactPartialHomeo (Cube n) (Cube n) |
        h.dom = h.cod ∧ IsConnected (h.dom : Set (Cube n))} :=
  rfl

/-- Membership characterization for `partialAutSet`. -/
@[simp, grind =]
theorem mem_partialAutSet_iff {n : ℕ∞} {h : CompactPartialHomeo (Cube n) (Cube n)} :
    h ∈ partialAutSet n ↔ h.dom = h.cod ∧ IsConnected (h.dom : Set (Cube n)) :=
  Iff.rfl

/-- The subspace $Aut_p(I^n)$ of `CompactPartialHomeo (Cube n) (Cube n)` consisting of all partial
autohomeomorphisms whose domain equals their codomain and is connected. -/
abbrev PartialAut (n : ℕ∞) : Type := partialAutSet n

/-- `partialAutSet n` is closed in `CompactPartialHomeo (Cube n) (Cube n)`. -/
theorem isClosed_partialAutSet (n : ℕ∞) : IsClosed (partialAutSet n) := by
  have h_eq : partialAutSet n =
      {h : CompactPartialHomeo (Cube n) (Cube n) |
        h.dom = h.cod ∧
          h.dom ∈ {K : NonemptyCompacts (Cube n) | IsConnected (K : Set (Cube n))}} := by
    ext h
    simp only [mem_partialAutSet_iff, Set.mem_ofPred_eq]
  rw [h_eq]
  exact CompactPartialHomeo.isClosed_setOf_dom_eq_cod_and_mem
    (isClosed_setOf_isConnected_cube n)

/-- `PartialAut n` is a Polish space as a closed subspace of
`CompactPartialHomeo (Cube n) (Cube n)`. -/
instance instPolishSpacePartialAut (n : ℕ∞) : PolishSpace (PartialAut n) :=
  (isClosed_partialAutSet n).polishSpace

/-- `NonemptyCompacts (PartialAut n)` ($2^{Aut_p(I^n)}$) is a Polish space. -/
theorem polishSpace_nonemptyCompacts_partialAut (n : ℕ∞) :
    PolishSpace (NonemptyCompacts (PartialAut n)) :=
  inferInstance

/-- `PartialAut n` is nonempty for every `n : ℕ∞`. -/
instance instNonemptyPartialAut (n : ℕ∞) : Nonempty (PartialAut n) :=
  ⟨⟨CompactPartialHomeo.ofHomeomorph (Homeomorph.refl ({cubeZero n} : NonemptyCompacts (Cube n))),
    by
      rw [mem_partialAutSet_iff, CompactPartialHomeo.dom_ofHomeomorph,
        CompactPartialHomeo.cod_ofHomeomorph]
      exact ⟨rfl, isConnected_singleton⟩⟩⟩

/-! ### Part 2: Closed Embeddings of $H(X)$ and Line-88 Counterexample -/

/-- Canonical map embedding `X ≃ₜ X` into `CompactPartialHomeo (Cube n) (Cube n)` for any
nonempty compact subset `X : NonemptyCompacts (Cube n)`. -/
def compactsHomeoEmbed {n : ℕ∞} (X : NonemptyCompacts (Cube n)) :
    (X ≃ₜ X) → CompactPartialHomeo (Cube n) (Cube n) :=
  CompactPartialHomeo.ofHomeomorph

/-- Definitional unfolding of `compactsHomeoEmbed`. -/
lemma compactsHomeoEmbed_def {n : ℕ∞} (X : NonemptyCompacts (Cube n)) (h : X ≃ₜ X) :
    compactsHomeoEmbed X h = CompactPartialHomeo.ofHomeomorph h :=
  rfl

/-- The domain of `compactsHomeoEmbed X h` equals `X`. -/
@[simp, grind =]
theorem dom_compactsHomeoEmbed {n : ℕ∞} (X : NonemptyCompacts (Cube n)) (h : X ≃ₜ X) :
    (compactsHomeoEmbed X h).dom = X :=
  CompactPartialHomeo.dom_ofHomeomorph h

/-- The codomain of `compactsHomeoEmbed X h` equals `X`. -/
@[simp, grind =]
theorem cod_compactsHomeoEmbed {n : ℕ∞} (X : NonemptyCompacts (Cube n)) (h : X ≃ₜ X) :
    (compactsHomeoEmbed X h).cod = X :=
  CompactPartialHomeo.cod_ofHomeomorph h

/-- For every `X : NonemptyCompacts (Cube n)`, `compactsHomeoEmbed X` is a closed topological
embedding of `X ≃ₜ X` into `CompactPartialHomeo (Cube n) (Cube n)`. -/
theorem isClosedEmbedding_compactsHomeoEmbed {n : ℕ∞} (X : NonemptyCompacts (Cube n)) :
    Topology.IsClosedEmbedding (compactsHomeoEmbed X) :=
  CompactPartialHomeo.isClosedEmbedding_ofHomeomorph

/-- Exact range of `compactsHomeoEmbed X` in `CompactPartialHomeo (Cube n) (Cube n)`. -/
theorem range_compactsHomeoEmbed {n : ℕ∞} (X : NonemptyCompacts (Cube n)) :
    Set.range (compactsHomeoEmbed X) =
      {h : CompactPartialHomeo (Cube n) (Cube n) | h.dom = X ∧ h.cod = X} :=
  CompactPartialHomeo.range_ofHomeomorph

/-- Canonical map embedding `X.1 ≃ₜ X.1` into `PartialAut n` for any subcontinuum
`X : ContinuumSpace n`. -/
def autoHomeoEmbed {n : ℕ∞} (X : ContinuumSpace n) (h : X.1 ≃ₜ X.1) : PartialAut n :=
  ⟨CompactPartialHomeo.ofHomeomorph h, by
    rw [mem_partialAutSet_iff, CompactPartialHomeo.dom_ofHomeomorph,
      CompactPartialHomeo.cod_ofHomeomorph]
    exact ⟨rfl, X.2⟩⟩

/-- Definitional characterization of the underlying partial homeomorphism of `autoHomeoEmbed`. -/
lemma coe_autoHomeoEmbed {n : ℕ∞} (X : ContinuumSpace n) (h : X.1 ≃ₜ X.1) :
    (autoHomeoEmbed X h).1 = CompactPartialHomeo.ofHomeomorph h :=
  rfl

/-- The domain of `(autoHomeoEmbed X h).1` equals `X.1`. -/
@[simp, grind =]
theorem dom_autoHomeoEmbed {n : ℕ∞} (X : ContinuumSpace n) (h : X.1 ≃ₜ X.1) :
    (autoHomeoEmbed X h).1.dom = X.1 :=
  CompactPartialHomeo.dom_ofHomeomorph h

/-- The codomain of `(autoHomeoEmbed X h).1` equals `X.1`. -/
@[simp, grind =]
theorem cod_autoHomeoEmbed {n : ℕ∞} (X : ContinuumSpace n) (h : X.1 ≃ₜ X.1) :
    (autoHomeoEmbed X h).1.cod = X.1 :=
  CompactPartialHomeo.cod_ofHomeomorph h

/-- Evaluating `(autoHomeoEmbed X h).1.apply` agrees with `h` in `Cube n`. -/
@[simp, grind =]
theorem coe_autoHomeoEmbed_apply {n : ℕ∞} (X : ContinuumSpace n) (h : X.1 ≃ₜ X.1)
    (x : (autoHomeoEmbed X h).1.dom) :
    (autoHomeoEmbed X h).1.apply x = (h ⟨x.1, (dom_autoHomeoEmbed X h) ▸ x.2⟩ : Cube n) := by
  rw [← CompactPartialHomeo.coe_toHomeomorph_apply]
  exact CompactPartialHomeo.coe_toHomeomorph_ofHomeomorph h x.2 ((dom_autoHomeoEmbed X h) ▸ x.2)

/-- Graph membership characterization for `autoHomeoEmbed X h`. -/
@[simp, grind =]
theorem mem_graph_autoHomeoEmbed_iff {n : ℕ∞} (X : ContinuumSpace n) (h : X.1 ≃ₜ X.1)
    {x y : Cube n} :
    (x, y) ∈ (autoHomeoEmbed X h).1.graph ↔ ∃ hx : x ∈ X.1, (h ⟨x, hx⟩ : Cube n) = y := by
  rw [CompactPartialHomeo.mem_graph_iff]
  constructor
  · rintro ⟨hx, hy⟩
    refine ⟨(dom_autoHomeoEmbed X h) ▸ hx, ?_⟩
    simpa [coe_autoHomeoEmbed_apply] using hy
  · rintro ⟨hx, rfl⟩
    refine ⟨(dom_autoHomeoEmbed X h).symm ▸ hx, ?_⟩
    simp

/-- Exact range of `autoHomeoEmbed X` inside `PartialAut n`: partial autohomeomorphisms with
domain `X.1`. -/
theorem range_autoHomeoEmbed {n : ℕ∞} (X : ContinuumSpace n) :
    Set.range (autoHomeoEmbed X) = {h : PartialAut n | h.1.dom = X.1} := by
  ext h
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e, rfl⟩
    exact dom_autoHomeoEmbed X e
  · intro hdom
    have hcod : h.1.cod = X.1 := hdom ▸ (mem_partialAutSet_iff.mp h.2).1.symm
    have hmem : h.1 ∈ Set.range (CompactPartialHomeo.ofHomeomorph :
        (X.1 ≃ₜ X.1) → CompactPartialHomeo (Cube n) (Cube n)) := by
      rw [CompactPartialHomeo.range_ofHomeomorph]
      exact ⟨hdom, hcod⟩
    rcases hmem with ⟨e, he⟩
    exact ⟨e, Subtype.ext he⟩

/-- The range of `autoHomeoEmbed X` is closed in `PartialAut n`. -/
theorem isClosed_range_autoHomeoEmbed {n : ℕ∞} (X : ContinuumSpace n) :
    IsClosed (Set.range (autoHomeoEmbed X)) := by
  rw [range_autoHomeoEmbed]
  change IsClosed ((CompactPartialHomeo.dom ∘ Subtype.val) ⁻¹' {X.1})
  exact isClosed_singleton.preimage (CompactPartialHomeo.continuous_dom.comp continuous_subtype_val)

/-- For every continuum `X : ContinuumSpace n`, `autoHomeoEmbed X` is a closed topological
embedding of `X.1 ≃ₜ X.1` into `PartialAut n`. -/
theorem isClosedEmbedding_autoHomeoEmbed {n : ℕ∞} (X : ContinuumSpace n) :
    Topology.IsClosedEmbedding (autoHomeoEmbed X) :=
  (isClosed_partialAutSet n).isClosedEmbedding_subtypeVal.of_comp_iff.mp
    CompactPartialHomeo.isClosedEmbedding_ofHomeomorph

/-- For any compact Hausdorff uniform space `X` (in particular any `X : NonemptyCompacts (Cube n)`),
convergence in `X ≃ₜ X` agrees with uniform convergence on `X`. -/
theorem tendsto_homeomorph_iff_tendstoUniformly {X : Type*} [UniformSpace X] [CompactSpace X]
    [T2Space X] {ι : Type*} {l : Filter ι} {h : ι → (X ≃ₜ X)} {h₀ : X ≃ₜ X} :
    Tendsto h l (𝓝 h₀) ↔ TendstoUniformly (fun i x ↦ h i x) h₀ l := by
  have htop : (Homeomorph.bilateralCompactOpen : TopologicalSpace (X ≃ₜ X)) =
      Homeomorph.forwardCompactOpen :=
    Homeomorph.bilateralCompactOpen_eq_forwardCompactOpen_of_compact_t2
  have hind : @Topology.IsInducing (X ≃ₜ X) C(X, X) Homeomorph.forwardCompactOpen _
      Homeomorph.toContinuousMap :=
    Homeomorph.isInducing_toContinuousMap_forwardCompactOpen
  have hcont : Tendsto h l (𝓝 h₀) ↔
      Tendsto (fun i ↦ (h i).toContinuousMap) l (𝓝 h₀.toContinuousMap) := by
    change @Tendsto ι (X ≃ₜ X) h l (@nhds (X ≃ₜ X) Homeomorph.bilateralCompactOpen h₀) ↔ _
    rw [htop]
    exact @Topology.IsInducing.tendsto_nhds_iff (X ≃ₜ X) C(X, X) ι
      Homeomorph.toContinuousMap Homeomorph.forwardCompactOpen _ h l h₀ hind
  rw [hcont, ContinuousMap.tendsto_iff_tendstoUniformly]
  simp_rw [Homeomorph.coe_toContinuousMap]

/-- The two-point compact subset `{cubeZero n, cubeOne n}` in `CompactSubsets n` for `1 ≤ n`. -/
def disconnectedTwoPointCompact {n : ℕ∞} (_hn : 1 ≤ n) : CompactSubsets n :=
  ({cubeZero n} : NonemptyCompacts (Cube n)) ⊔ {cubeOne n}

/-- For every `1 ≤ n`, `disconnectedTwoPointCompact hn` is not connected in `Cube n`. -/
theorem not_isConnected_disconnectedTwoPointCompact {n : ℕ∞} (hn : 1 ≤ n) :
    ¬ IsConnected
        ((disconnectedTwoPointCompact hn : NonemptyCompacts (Cube n)) : Set (Cube n)) := by
  intro hconn
  let k₀ : CubeIndex n := ⟨0, lt_of_lt_of_le (by norm_num) hn⟩
  let U : Set (Cube n) := {x | (x k₀ : ℝ) < 1 / 2}
  let V : Set (Cube n) := {x | 1 / 2 < (x k₀ : ℝ)}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_subtype_val.comp (continuous_apply k₀)) continuous_const
  have hV_open : IsOpen V :=
    isOpen_lt continuous_const (continuous_subtype_val.comp (continuous_apply k₀))
  have hcov : ((disconnectedTwoPointCompact hn : NonemptyCompacts (Cube n)) : Set (Cube n)) ⊆
      U ∪ V := by
    intro x hx
    change x ∈ ({cubeZero n} : Set (Cube n)) ∪ {cubeOne n} at hx
    rcases hx with rfl | rfl
    · exact Or.inl (by simp [U])
    · exact Or.inr (by simp [V]; norm_num)
  have h0U : cubeZero n ∈ ((disconnectedTwoPointCompact hn : NonemptyCompacts (Cube n)) :
      Set (Cube n)) ∩ U :=
    ⟨Or.inl rfl, by simp [U]⟩
  have h1V : cubeOne n ∈ ((disconnectedTwoPointCompact hn : NonemptyCompacts (Cube n)) :
      Set (Cube n)) ∩ V :=
    ⟨Or.inr rfl, by simp [V]; norm_num⟩
  obtain ⟨x, -, hxU, hxV⟩ := hconn.isPreconnected U V hU_open hV_open hcov ⟨_, h0U⟩ ⟨_, h1V⟩
  have hx1 : (x k₀ : ℝ) < 1 / 2 := hxU
  have hx2 : 1 / 2 < (x k₀ : ℝ) := hxV
  linarith

/-- For every `1 ≤ n` (in particular all `2 ≤ n`), the identity homeomorphism on
`disconnectedTwoPointCompact hn` embeds into `CompactPartialHomeo (Cube n) (Cube n)` outside
`partialAutSet n`. -/
theorem refl_disconnectedTwoPointCompact_notMem_partialAutSet {n : ℕ∞} (hn : 1 ≤ n) :
    CompactPartialHomeo.ofHomeomorph (Homeomorph.refl (disconnectedTwoPointCompact hn)) ∉
      partialAutSet n := by
  intro hmem
  rw [mem_partialAutSet_iff, CompactPartialHomeo.dom_ofHomeomorph] at hmem
  exact not_isConnected_disconnectedTwoPointCompact hn hmem.2

/-! ### Part 3: Effros Open-Mapping and Compact-Covering on Homogeneous Compacta -/

private lemma polishSpace_of_compact_metrizable (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] : PolishSpace X := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have : SeparableSpace X := inferInstance
  have : SecondCountableTopology X := TopologicalSpace.secondCountable_of_separable_metrizable X
  exact TopologicalSpace.polishSpace_of_compact_t2_secondCountable X

/-- For any compact metrizable topologically homogeneous space `X` and `a : X`, the evaluation map
`h ↦ h a` on `X ≃ₜ X` is an open surjection. -/
theorem homogeneousCompactum_eval_isOpenMap_and_surjective {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [TopologicalSpace.IsTopologicallyHomogeneous X]
    (a : X) :
    IsOpenMap (fun h : X ≃ₜ X ↦ h a) ∧ Function.Surjective (fun h : X ≃ₜ X ↦ h a) := by
  have : PolishSpace X := polishSpace_of_compact_metrizable X
  refine ⟨Homeomorph.isOpenMap_eval_of_isTopologicallyHomogeneous a, fun y ↦ ?_⟩
  exact TopologicalSpace.IsTopologicallyHomogeneous.exists_homeomorph_apply_eq a y

/-- For any compact metrizable topologically homogeneous space `X`, point `a : X`, and closed
subset `K ⊆ X`, there exists a compact set `C ⊆ X ≃ₜ X` whose evaluation image at `a` equals `K`.
-/
theorem homogeneousCompactum_eval_exists_isCompact_eq {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MetrizableSpace X] [TopologicalSpace.IsTopologicallyHomogeneous X]
    (a : X) {K : Set X} (hK : IsClosed K) :
    ∃ C : Set (X ≃ₜ X), IsCompact C ∧ (fun h : X ≃ₜ X ↦ h a) '' C = K := by
  have : PolishSpace X := polishSpace_of_compact_metrizable X
  exact Homeomorph.exists_isCompact_image_eval_eq_of_isClosed a hK

/-! ### Part 4: The Incidence Locus $\mathcal{F}$ and Compact-Covering Characterization -/

/-- The incidence locus $\mathcal{F} = \{(X, a) \in C(I^n) \times I^n : a \in X,\ X \in
\mathcal{H}(I^n)\}$. -/
def homPointPairs (n : ℕ∞) : Set (ContinuumSpace n × Cube n) :=
  {p | p.2 ∈ p.1.1 ∧ p.1 ∈ homogeneousContinua n}

/-- Definitional unfolding of `homPointPairs`. -/
lemma homPointPairs_def (n : ℕ∞) :
    homPointPairs n = {p : ContinuumSpace n × Cube n | p.2 ∈ p.1.1 ∧ p.1 ∈ homogeneousContinua n} :=
  rfl

/-- Membership characterization for `homPointPairs`. -/
@[simp, grind =]
theorem mem_homPointPairs_iff {n : ℕ∞} {p : ContinuumSpace n × Cube n} :
    p ∈ homPointPairs n ↔ p.2 ∈ p.1.1 ∧ p.1 ∈ homogeneousContinua n :=
  Iff.rfl

/-- The evaluation image `{h(a) : h ∈ C, a ∈ dom h}` of a compact family
`C : NonemptyCompacts (PartialAut n)` at a point `a : Cube n`. -/
def partialEvalImage {n : ℕ∞} (C : NonemptyCompacts (PartialAut n)) (a : Cube n) : Set (Cube n) :=
  {x : Cube n | ∃ h ∈ C, (a, x) ∈ h.1.graph}

/-- Definitional unfolding of `partialEvalImage`. -/
lemma partialEvalImage_def {n : ℕ∞} (C : NonemptyCompacts (PartialAut n)) (a : Cube n) :
    partialEvalImage C a = {x : Cube n | ∃ h ∈ C, (a, x) ∈ h.1.graph} :=
  rfl

/-- Membership characterization for `partialEvalImage`. -/
@[simp, grind =]
theorem mem_partialEvalImage_iff {n : ℕ∞} {C : NonemptyCompacts (PartialAut n)} {a x : Cube n} :
    x ∈ partialEvalImage C a ↔ ∃ h ∈ C, (a, x) ∈ h.1.graph :=
  Iff.rfl

/-- Element-wise compact-covering characterization of `homPointPairs n`: `(X, a) ∈ homPointPairs n`
if and only if `a ∈ X.1` and there exists `C : NonemptyCompacts (PartialAut n)` supported on `X.1`
whose evaluation image at `a` equals `(X.1 : Set (Cube n))`. -/
theorem mem_homPointPairs_iff_exists_compacts_partialAut {n : ℕ∞}
    {X : ContinuumSpace n} {a : Cube n} :
    (X, a) ∈ homPointPairs n ↔
      a ∈ X.1 ∧
        ∃ C : NonemptyCompacts (PartialAut n),
          (∀ h ∈ C, h.1.dom = X.1) ∧ partialEvalImage C a = (X.1 : Set (Cube n)) := by
  constructor
  · intro hp
    rw [mem_homPointPairs_iff] at hp
    rcases hp with ⟨ha, hX_hom⟩
    have : TopologicalSpace.IsTopologicallyHomogeneous X.1 :=
      mem_homogeneousContinua_iff_isTopologicallyHomogeneous.mp hX_hom
    have : CompactSpace X.1 := isCompact_iff_compactSpace.mp X.1.isCompact
    have : MetrizableSpace X.1 := Topology.IsEmbedding.subtypeVal.metrizableSpace
    obtain ⟨L, hL_comp, hL_img⟩ :=
      homogeneousCompactum_eval_exists_isCompact_eq (⟨a, ha⟩ : X.1) isClosed_univ
    have hL_ne : L.Nonempty := by
      have ha_univ : (⟨a, ha⟩ : X.1) ∈ (fun e : X.1 ≃ₜ X.1 ↦ e ⟨a, ha⟩) '' L := by
        rw [hL_img]
        exact Set.mem_univ _
      rcases ha_univ with ⟨e, heL, -⟩
      exact ⟨e, heL⟩
    let C : NonemptyCompacts (PartialAut n) :=
      ⟨⟨autoHomeoEmbed X '' L,
          hL_comp.image (isClosedEmbedding_autoHomeoEmbed X).continuous⟩,
        hL_ne.image (autoHomeoEmbed X)⟩
    refine ⟨ha, C, fun h hh ↦ ?_, ?_⟩
    · rcases hh with ⟨e, -, rfl⟩
      exact dom_autoHomeoEmbed X e
    · ext x
      rw [mem_partialEvalImage_iff]
      constructor
      · rintro ⟨h, ⟨e, -, rfl⟩, hax⟩
        rw [mem_graph_autoHomeoEmbed_iff] at hax
        rcases hax with ⟨ha', rfl⟩
        exact (e ⟨a, ha'⟩).2
      · intro hx
        have hx_img : (⟨x, hx⟩ : X.1) ∈ (fun e : X.1 ≃ₜ X.1 ↦ e ⟨a, ha⟩) '' L := by
          rw [hL_img]
          exact Set.mem_univ _
        rcases hx_img with ⟨e, heL, heq⟩
        refine ⟨autoHomeoEmbed X e, ⟨e, heL, rfl⟩, ?_⟩
        rw [mem_graph_autoHomeoEmbed_iff]
        exact ⟨ha, congrArg Subtype.val heq⟩
  · rintro ⟨ha, C, hdom, himg⟩
    rw [mem_homPointPairs_iff, mem_homogeneousContinua_iff]
    refine ⟨ha, fun x y ↦ ?_⟩
    have hx_mem : (x : Cube n) ∈ partialEvalImage C a := by
      rw [himg]
      exact x.2
    have hy_mem : (y : Cube n) ∈ partialEvalImage C a := by
      rw [himg]
      exact y.2
    rcases mem_partialEvalImage_iff.mp hx_mem with ⟨h₁, hh₁C, hh₁_gr⟩
    rcases mem_partialEvalImage_iff.mp hy_mem with ⟨h₂, hh₂C, hh₂_gr⟩
    have hh₁_rng : h₁ ∈ Set.range (autoHomeoEmbed X) := by
      rw [range_autoHomeoEmbed]
      exact hdom h₁ hh₁C
    have hh₂_rng : h₂ ∈ Set.range (autoHomeoEmbed X) := by
      rw [range_autoHomeoEmbed]
      exact hdom h₂ hh₂C
    rcases hh₁_rng with ⟨e₁, rfl⟩
    rcases hh₂_rng with ⟨e₂, rfl⟩
    rw [mem_graph_autoHomeoEmbed_iff] at hh₁_gr hh₂_gr
    rcases hh₁_gr with ⟨ha₁, he₁⟩
    rcases hh₂_gr with ⟨ha₂, he₂⟩
    refine ⟨e₁.symm.trans e₂, ?_⟩
    have hx_eq : e₁ ⟨a, ha₁⟩ = x := Subtype.ext he₁
    have hy_eq : e₂ ⟨a, ha₂⟩ = y := Subtype.ext he₂
    have ha_eq : (⟨a, ha₁⟩ : X.1) = ⟨a, ha₂⟩ := rfl
    rw [Homeomorph.trans_apply, ← hx_eq, e₁.symm_apply_apply, ha_eq, hy_eq]

/-- Compact-covering lifting characterization of $\mathcal{F}$:
`homPointPairs n` equals the set of pairs `(X, a)` with `a ∈ X` admitting a nonempty compact
subset `C` of `PartialAut n` supported on `X` with evaluation image `X`. -/
theorem homPointPairs_eq_lifting (n : ℕ∞) :
    homPointPairs n =
      {p : ContinuumSpace n × Cube n |
        p.2 ∈ p.1.1 ∧
          ∃ C : NonemptyCompacts (PartialAut n),
            (∀ h ∈ C, h.1.dom = p.1.1) ∧ partialEvalImage C p.2 = (p.1.1 : Set (Cube n))} := by
  ext ⟨X, a⟩
  exact mem_homPointPairs_iff_exists_compacts_partialAut

/-- The first projection of `homPointPairs n` equals `homogeneousContinua n`. -/
theorem homPointPairs_fst_image (n : ℕ∞) :
    Prod.fst '' homPointPairs n = homogeneousContinua n := by
  ext X
  simp only [Set.mem_image, Prod.exists, mem_homPointPairs_iff]
  constructor
  · rintro ⟨Y, a, ⟨-, hY⟩, rfl⟩
    exact hY
  · intro hX
    obtain ⟨a, ha⟩ := X.1.nonempty
    exact ⟨X, a, ⟨ha, hX⟩, rfl⟩

end Papers.arxiv_2103_01202
