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

public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import Papers.arxiv_2103_01202.PartialAut

import PaperLib.Topology.Hyperspace.Vietoris

/-!
# Analytic ($\boldsymbol{\Sigma}^1_1$) Complexity of Homogeneous Continua

This module formalizes the closedness of the lifting relations and the $\boldsymbol{\Sigma}^1_1$
(analytic) complexity upper bound for the incidence locus $\mathcal{F}$ and the subspace
$\mathcal{H}(I^n)$ of homogeneous continua inside both the continuum hyperspace $C(I^n)$ and the
Vietoris compact hyperspace $2^{I^n}$, following Paweł Krupski, *On the descriptive complexity of
homogeneous continua* (`arXiv:2103.01202`, lines 117–145).

## Main declarations

- `Papers.arxiv_2103_01202.compactsSubsetAutoHomeoSet`,
  `Papers.arxiv_2103_01202.compactsSubsetAutoHomeoSet_def`,
  `Papers.arxiv_2103_01202.mem_compactsSubsetAutoHomeoSet_iff`,
  `Papers.arxiv_2103_01202.mem_compactsSubsetAutoHomeoSet_iff_subset_range_autoHomeoEmbed`,
  `Papers.arxiv_2103_01202.isClosed_compactsSubsetAutoHomeoSet`:
  closedness of $\{(C, X) \in 2^{Aut_p(I^n)} \times C(I^n) : C \subseteq H(X)\}$ in
  $2^{Aut_p(I^n)} \times C(I^n)$.
- `Papers.arxiv_2103_01202.liftingTripleSet`,
  `Papers.arxiv_2103_01202.liftingTripleSet_def`,
  `Papers.arxiv_2103_01202.mem_liftingTripleSet_iff`,
  `Papers.arxiv_2103_01202.isClosed_liftingTripleSet`:
  closedness of the compact-covering lifting relation
  $\{(C, X, a) \in 2^{Aut_p(I^n)} \times C(I^n) \times I^n : a \in X,\ C \subseteq H(X),\
  \phi_a(C) = X\}$.
- `Papers.arxiv_2103_01202.isProjectiveSigma_one_homPointPairs`,
  `Papers.arxiv_2103_01202.analyticSet_homPointPairs`:
  $\boldsymbol{\Sigma}^1_1$ and analyticity of the incidence locus $\mathcal{F}$ in
  $C(I^n) \times I^n$.
- `Papers.arxiv_2103_01202.isProjectiveSigma_one_homogeneousContinua`,
  `Papers.arxiv_2103_01202.analyticSet_homogeneousContinua`,
  `Papers.arxiv_2103_01202.homogeneousContinuaInHyperspace`,
  `Papers.arxiv_2103_01202.homogeneousContinuaInHyperspace_def`,
  `Papers.arxiv_2103_01202.mem_homogeneousContinuaInHyperspace_iff`,
  `Papers.arxiv_2103_01202.isProjectiveSigma_one_homogeneousContinuaInHyperspace`,
  `Papers.arxiv_2103_01202.analyticSet_homogeneousContinuaInHyperspace`:
  $\boldsymbol{\Sigma}^1_1$ and analyticity of $\mathcal{H}(I^n)$ inside $C(I^n)$ and inside the
  ambient Vietoris hyperspace $2^{I^n}$.
- `Papers.arxiv_2103_01202.circleContinuum_mem_homPointPairs`,
  `Papers.arxiv_2103_01202.segmentContinuum_notMem_homogeneousContinuaInHyperspace`:
  domain-authentic positive and negative witnesses for $2 \le n \le \omega$.

## Source correspondence

- `main.tex` (`arXiv:2103.01202`):
  - Lemma `` (lines 117–122):
    `Papers.arxiv_2103_01202.compactsSubsetAutoHomeoSet`,
    `Papers.arxiv_2103_01202.compactsSubsetAutoHomeoSet_def`,
    `Papers.arxiv_2103_01202.mem_compactsSubsetAutoHomeoSet_iff`,
    `Papers.arxiv_2103_01202.isClosed_compactsSubsetAutoHomeoSet`.
  - Lemma `` (lines 123–132):
    `Papers.arxiv_2103_01202.liftingTripleSet`,
    `Papers.arxiv_2103_01202.liftingTripleSet_def`,
    `Papers.arxiv_2103_01202.mem_liftingTripleSet_iff`,
    `Papers.arxiv_2103_01202.isClosed_liftingTripleSet`.
  - Lemma `` (lines 134–139):
    `Papers.arxiv_2103_01202.isProjectiveSigma_one_homPointPairs`,
    `Papers.arxiv_2103_01202.analyticSet_homPointPairs`.
  - Main Theorem, $\boldsymbol{\Sigma}^1_1$ part (lines 141–145):
    `Papers.arxiv_2103_01202.isProjectiveSigma_one_homogeneousContinua`,
    `Papers.arxiv_2103_01202.analyticSet_homogeneousContinua`,
    `Papers.arxiv_2103_01202.homogeneousContinuaInHyperspace`,
    `Papers.arxiv_2103_01202.isProjectiveSigma_one_homogeneousContinuaInHyperspace`,
    `Papers.arxiv_2103_01202.analyticSet_homogeneousContinuaInHyperspace`.

## Formalization Notes

- Line 127 of `main.tex` contains a minor subscript typo
  `\phi_a(C_k) = X_k` for `\phi_{a_k}(C_k) = X_k` in the proof of ``.
-/

@[expose] public section

namespace Papers.arxiv_2103_01202

open Filter Function MeasureTheory Set Topology TopologicalSpace

/-! ### Part 1: Closedness of the Support Alignment Locus -/

/-- The subset $\{(C, X) \in 2^{Aut_p(I^n)} \times C(I^n) : C \subseteq H(X)\}$ of pairs where
every partial autohomeomorphism in `C` has domain `X.1`. -/
def compactsSubsetAutoHomeoSet (n : ℕ∞) :
    Set (NonemptyCompacts (PartialAut n) × ContinuumSpace n) :=
  {p | ∀ h ∈ p.1, h.1.dom = p.2.1}

/-- Definitional unfolding of `compactsSubsetAutoHomeoSet`. -/
lemma compactsSubsetAutoHomeoSet_def (n : ℕ∞) :
    compactsSubsetAutoHomeoSet n =
      {p : NonemptyCompacts (PartialAut n) × ContinuumSpace n | ∀ h ∈ p.1, h.1.dom = p.2.1} :=
  rfl

/-- Membership characterization for `compactsSubsetAutoHomeoSet`. -/
@[simp, grind =]
theorem mem_compactsSubsetAutoHomeoSet_iff {n : ℕ∞}
    {p : NonemptyCompacts (PartialAut n) × ContinuumSpace n} :
    p ∈ compactsSubsetAutoHomeoSet n ↔ ∀ h ∈ p.1, h.1.dom = p.2.1 :=
  Iff.rfl

/-- Equivalence with subset inclusion `C ⊆ H(X)` via `autoHomeoEmbed`. -/
theorem mem_compactsSubsetAutoHomeoSet_iff_subset_range_autoHomeoEmbed {n : ℕ∞}
    {p : NonemptyCompacts (PartialAut n) × ContinuumSpace n} :
    p ∈ compactsSubsetAutoHomeoSet n ↔
      (p.1 : Set (PartialAut n)) ⊆ Set.range (autoHomeoEmbed p.2) := by
  rw [mem_compactsSubsetAutoHomeoSet_iff, range_autoHomeoEmbed]
  rfl

/-- `compactsSubsetAutoHomeoSet n` is closed in
`NonemptyCompacts (PartialAut n) × ContinuumSpace n`. -/
theorem isClosed_compactsSubsetAutoHomeoSet (n : ℕ∞) :
    IsClosed (compactsSubsetAutoHomeoSet n) := by
  let domMap : PartialAut n → NonemptyCompacts (Cube n) := fun h ↦ h.1.dom
  have hdom_cont : Continuous domMap :=
    CompactPartialHomeo.continuous_dom.comp continuous_subtype_val
  let lhs : NonemptyCompacts (PartialAut n) × ContinuumSpace n →
      NonemptyCompacts (NonemptyCompacts (Cube n)) :=
    fun p ↦ p.1.map domMap hdom_cont
  let rhs : NonemptyCompacts (PartialAut n) × ContinuumSpace n →
      NonemptyCompacts (NonemptyCompacts (Cube n)) :=
    fun p ↦ ({p.2.1} : NonemptyCompacts (NonemptyCompacts (Cube n)))
  have hlhs_cont : Continuous lhs := hdom_cont.nonemptyCompacts_map.comp continuous_fst
  have hrhs_cont : Continuous rhs :=
    NonemptyCompacts.continuous_singleton.comp (continuous_subtype_val.comp continuous_snd)
  have h_eq : compactsSubsetAutoHomeoSet n = {p | lhs p = rhs p} := by
    ext p
    rw [mem_compactsSubsetAutoHomeoSet_iff, mem_ofPred_eq]
    constructor
    · intro hp
      apply NonemptyCompacts.ext
      ext K
      change K ∈ domMap '' (p.1 : Set (PartialAut n)) ↔ K = p.2.1
      refine ⟨?_, fun hK ↦ ?_⟩
      · rintro ⟨h, hh, rfl⟩
        exact hp h hh
      · obtain ⟨h₀, hh₀⟩ := p.1.nonempty
        exact ⟨h₀, hh₀, (hp h₀ hh₀).trans hK.symm⟩
    · intro hpeq h hh
      have hmem : domMap h ∈ (rhs p : Set (NonemptyCompacts (Cube n))) := by
        rw [← hpeq]
        exact ⟨h, hh, rfl⟩
      exact hmem
  rw [h_eq]
  exact isClosed_eq hlhs_cont hrhs_cont

/-! ### Part 2: Closedness of the Compact-Covering Lifting Relation -/

/-- The lifting relation $\{(C, X, a) \in 2^{Aut_p(I^n)} \times C(I^n) \times I^n : a \in X,\
C \subseteq H(X),\ \phi_a(C) = X\}$. -/
def liftingTripleSet (n : ℕ∞) :
    Set (NonemptyCompacts (PartialAut n) × ContinuumSpace n × Cube n) :=
  {q | q.2.2 ∈ q.2.1.1 ∧ (∀ h ∈ q.1, h.1.dom = q.2.1.1) ∧
    partialEvalImage q.1 q.2.2 = (q.2.1.1 : Set (Cube n))}

/-- Definitional unfolding of `liftingTripleSet`. -/
lemma liftingTripleSet_def (n : ℕ∞) :
    liftingTripleSet n =
      {q : NonemptyCompacts (PartialAut n) × ContinuumSpace n × Cube n |
        q.2.2 ∈ q.2.1.1 ∧ (∀ h ∈ q.1, h.1.dom = q.2.1.1) ∧
          partialEvalImage q.1 q.2.2 = (q.2.1.1 : Set (Cube n))} :=
  rfl

/-- Membership characterization for `liftingTripleSet`. -/
@[simp, grind =]
theorem mem_liftingTripleSet_iff {n : ℕ∞}
    {q : NonemptyCompacts (PartialAut n) × ContinuumSpace n × Cube n} :
    q ∈ liftingTripleSet n ↔
      q.2.2 ∈ q.2.1.1 ∧ (∀ h ∈ q.1, h.1.dom = q.2.1.1) ∧
        partialEvalImage q.1 q.2.2 = (q.2.1.1 : Set (Cube n)) :=
  Iff.rfl

/-- `liftingTripleSet n` is closed in `NonemptyCompacts (PartialAut n) × ContinuumSpace n × Cube n`.
-/
theorem isClosed_liftingTripleSet (n : ℕ∞) : IsClosed (liftingTripleSet n) := by
  classical
  refine IsSeqClosed.isClosed fun q q₀ hq_mem hq_tend ↦ ?_
  let C : ℕ → NonemptyCompacts (PartialAut n) := fun k ↦ (q k).1
  let X : ℕ → ContinuumSpace n := fun k ↦ (q k).2.1
  let a : ℕ → Cube n := fun k ↦ (q k).2.2
  let C₀ : NonemptyCompacts (PartialAut n) := q₀.1
  let X₀ : ContinuumSpace n := q₀.2.1
  let a₀ : Cube n := q₀.2.2
  have hC : Tendsto C atTop (𝓝 C₀) := continuous_fst.continuousAt.tendsto.comp hq_tend
  have hX : Tendsto X atTop (𝓝 X₀) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hq_tend
  have ha : Tendsto a atTop (𝓝 a₀) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hq_tend
  have ha_mem : ∀ k, a k ∈ (X k).1 := fun k ↦ (mem_liftingTripleSet_iff.mp (hq_mem k)).1
  have hdom : ∀ k, ∀ h ∈ C k, h.1.dom = (X k).1 :=
    fun k ↦ (mem_liftingTripleSet_iff.mp (hq_mem k)).2.1
  have heval : ∀ k, partialEvalImage (C k) (a k) = ((X k).1 : Set (Cube n)) :=
    fun k ↦ (mem_liftingTripleSet_iff.mp (hq_mem k)).2.2
  have hX_val : Tendsto (fun k ↦ (X k).1) atTop (𝓝 X₀.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hX
  have ha₀ : a₀ ∈ X₀.1 := by
    have h_inc : Tendsto (fun k ↦ ((X k).1, a k)) atTop (𝓝 (X₀.1, a₀)) :=
      hX_val.prodMk_nhds ha
    exact NonemptyCompacts.mem_incidenceSet_iff.mp
      (NonemptyCompacts.isClosed_incidenceSet.mem_of_tendsto h_inc
        (Eventually.of_forall fun k ↦ NonemptyCompacts.mem_incidenceSet_iff.mpr (ha_mem k)))
  have hdom₀ : ∀ h ∈ C₀, h.1.dom = X₀.1 := by
    have hCX : Tendsto (fun k ↦ (C k, X k)) atTop (𝓝 (C₀, X₀)) := hC.prodMk_nhds hX
    exact mem_compactsSubsetAutoHomeoSet_iff.mp
      ((isClosed_compactsSubsetAutoHomeoSet n).mem_of_tendsto hCX
        (Eventually.of_forall fun k ↦ mem_compactsSubsetAutoHomeoSet_iff.mpr (hdom k)))
  refine mem_liftingTripleSet_iff.mpr ⟨ha₀, hdom₀, Set.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨h, hhC₀, hax⟩ := mem_partialEvalImage_iff.mp hx
    have hxcod : x ∈ h.1.cod := CompactPartialHomeo.mem_cod_iff.mpr ⟨a₀, hax⟩
    have hdom_cod : h.1.dom = h.1.cod := (mem_partialAutSet_iff.mp h.2).1
    rwa [← hdom₀ h hhC₀, hdom_cod]
  · intro x hx
    have hX_c : Tendsto (fun k ↦ (X k).1.toCompacts) atTop (𝓝 X₀.1.toCompacts) :=
      NonemptyCompacts.continuous_toCompacts.continuousAt.tendsto.comp hX_val
    have hx_liminf : x ∈ seqSetLiminf (fun k ↦ ((X k).1 : Set (Cube n))) := by
      rw [show (fun k ↦ ((X k).1 : Set (Cube n))) = fun k ↦ ((X k).1.toCompacts : Set (Cube n))
            from rfl,
        Compacts.seqSetLiminf_eq_of_tendsto hX_c]
      exact hx
    obtain ⟨u, hu_tend, hu_ev⟩ := mem_seqSetLiminf_iff_exists_tendsto.mp hx_liminf
    let h : ℕ → PartialAut n := fun k ↦
      if hk : u k ∈ ((X k).1 : Set (Cube n)) then
        (mem_partialEvalImage_iff.mp (heval k ▸ hk)).choose
      else (C k).nonempty.some
    have hhC : ∀ k, h k ∈ C k := fun k ↦ by
      dsimp only [h]
      split_ifs with hk
      · exact (mem_partialEvalImage_iff.mp (heval k ▸ hk)).choose_spec.1
      · exact (C k).nonempty.some_mem
    have hh_gr : ∀ᶠ k in atTop, (a k, u k) ∈ (h k).1.graph := hu_ev.mono fun k hk ↦ by
      dsimp only [h]
      split_ifs
      exact (mem_partialEvalImage_iff.mp (heval k ▸ hk)).choose_spec.2
    have hC_c : Tendsto (fun k ↦ (C k).toCompacts) atTop (𝓝 C₀.toCompacts) :=
      NonemptyCompacts.continuous_toCompacts.continuousAt.tendsto.comp hC
    have htail_comp : IsCompact (C₀.toCompacts.tailUnion (fun k ↦ (C k).toCompacts) 0) :=
      Compacts.isCompact_tailUnion hC_c 0
    have h_in_tail : ∀ k, h k ∈ C₀.toCompacts.tailUnion (fun k ↦ (C k).toCompacts) 0 :=
      fun k ↦ Compacts.subset_tailUnion_of_le _ _ (Nat.zero_le k) (hhC k)
    obtain ⟨h₀, -, φ, hφ_mono, hh_tend⟩ := htail_comp.isSeqCompact h_in_tail
    have hh₀C₀ : h₀ ∈ C₀ :=
      NonemptyCompacts.mem_of_clusterPt_of_tendsto
        (ClusterPt.of_le_nhds (hC.comp hφ_mono.tendsto_atTop))
        (Eventually.of_forall fun i ↦ hhC (φ i)) hh_tend
    have hf_tend :
        Tendsto (fun i ↦ (h (φ i)).1.toCompactPartialMap) atTop
          (𝓝 h₀.1.toCompactPartialMap) :=
      (CompactPartialHomeo.continuous_toCompactPartialMap.comp
        continuous_subtype_val).continuousAt.tendsto.comp hh_tend
    have ha_dom : ∀ i, a (φ i) ∈ (h (φ i)).1.toCompactPartialMap.dom := fun i ↦ by
      rw [← CompactPartialHomeo.dom_def, hdom (φ i) (h (φ i)) (hhC (φ i))]
      exact ha_mem (φ i)
    have ha₀_dom : a₀ ∈ h₀.1.toCompactPartialMap.dom := by
      rw [← CompactPartialHomeo.dom_def, hdom₀ h₀ hh₀C₀]
      exact ha₀
    have happ_tend :
        Tendsto (fun i ↦ (h (φ i)).1.toCompactPartialMap.apply ⟨a (φ i), ha_dom i⟩) atTop
          (𝓝 (h₀.1.toCompactPartialMap.apply ⟨a₀, ha₀_dom⟩)) :=
      CompactPartialMap.tendsto_apply_of_tendsto hf_tend ha_dom
        (ha.comp hφ_mono.tendsto_atTop) ha₀_dom
    have happ_eq :
        ∀ᶠ i in atTop,
          (h (φ i)).1.toCompactPartialMap.apply ⟨a (φ i), ha_dom i⟩ = u (φ i) :=
      (hφ_mono.tendsto_atTop.eventually hh_gr).mono fun i hi ↦
        CompactPartialMap.apply_eq_of_mem_graph (by rwa [← CompactPartialHomeo.graph_def])
    have hfx : h₀.1.toCompactPartialMap.apply ⟨a₀, ha₀_dom⟩ = x :=
      tendsto_nhds_unique (happ_tend.congr' happ_eq) (hu_tend.comp hφ_mono.tendsto_atTop)
    have hgr₀ : (a₀, x) ∈ h₀.1.graph := by
      rw [CompactPartialHomeo.graph_def, ← hfx]
      exact h₀.1.toCompactPartialMap.mem_graph_apply ⟨a₀, ha₀_dom⟩
    exact mem_partialEvalImage_iff.mpr ⟨h₀, hh₀C₀, hgr₀⟩

/-! ### Part 3: $\boldsymbol{\Sigma}^1_1$ Complexity of $\mathcal{F}$ and $\mathcal{H}(I^n)$ -/

/-- The incidence locus `homPointPairs n` ($\mathcal{F}$) belongs to $\boldsymbol{\Sigma}^1_1$ in
`ContinuumSpace n × Cube n`. -/
theorem isProjectiveSigma_one_homPointPairs (n : ℕ∞) :
    Descriptive.IsProjectiveSigma 1 (homPointPairs n) := by
  let B : Set ((ContinuumSpace n × Cube n) × NonemptyCompacts (PartialAut n)) :=
    Prod.swap ⁻¹' liftingTripleSet n
  have hB_closed : IsClosed B := (isClosed_liftingTripleSet n).preimage continuous_swap
  have h_eq : homPointPairs n = Prod.fst '' B := by
    rw [homPointPairs_eq_lifting]
    ext ⟨X, a⟩
    simp only [B, mem_ofPred_eq, mem_image, Prod.exists, mem_preimage, Prod.swap_prod_mk,
      mem_liftingTripleSet_iff, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨ha, C, hdom, heval⟩ ↦ ⟨C, ha, hdom, heval⟩,
      fun ⟨C, ha, hdom, heval⟩ ↦ ⟨ha, C, hdom, heval⟩⟩
  rw [h_eq]
  have : PolishSpace (NonemptyCompacts (PartialAut n)) := polishSpace_nonemptyCompacts_partialAut n
  exact hB_closed.isProjectiveSigma_one.fst_image_of_polish

/-- The incidence locus `homPointPairs n` ($\mathcal{F}$) is an analytic subset of
`ContinuumSpace n × Cube n`. -/
theorem analyticSet_homPointPairs (n : ℕ∞) :
    MeasureTheory.AnalyticSet (homPointPairs n) :=
  (Descriptive.isProjectiveSigma_one_iff_analyticSet).mp (isProjectiveSigma_one_homPointPairs n)

/-- The subspace `homogeneousContinua n` ($\mathcal{H}(I^n)$) belongs to $\boldsymbol{\Sigma}^1_1$
in `ContinuumSpace n`. -/
theorem isProjectiveSigma_one_homogeneousContinua (n : ℕ∞) :
    Descriptive.IsProjectiveSigma 1 (homogeneousContinua n) := by
  rw [← homPointPairs_fst_image]
  exact (isProjectiveSigma_one_homPointPairs n).fst_image_of_polish

/-- The subspace `homogeneousContinua n` ($\mathcal{H}(I^n)$) is an analytic subset of
`ContinuumSpace n`. -/
theorem analyticSet_homogeneousContinua (n : ℕ∞) :
    MeasureTheory.AnalyticSet (homogeneousContinua n) :=
  (Descriptive.isProjectiveSigma_one_iff_analyticSet).mp
    (isProjectiveSigma_one_homogeneousContinua n)

/-- The family $\mathcal{H}(I^n)$ of all homogeneous subcontinua viewed inside the ambient
Vietoris hyperspace `CompactSubsets n` ($2^{I^n}$). -/
def homogeneousContinuaInHyperspace (n : ℕ∞) : Set (CompactSubsets n) :=
  Subtype.val '' homogeneousContinua n

/-- Definitional unfolding of `homogeneousContinuaInHyperspace`. -/
lemma homogeneousContinuaInHyperspace_def (n : ℕ∞) :
    homogeneousContinuaInHyperspace n = Subtype.val '' homogeneousContinua n :=
  rfl

/-- Membership characterization for `homogeneousContinuaInHyperspace`. -/
@[simp, grind =]
theorem mem_homogeneousContinuaInHyperspace_iff {n : ℕ∞} {K : CompactSubsets n} :
    K ∈ homogeneousContinuaInHyperspace n ↔
      IsConnected (K : Set (Cube n)) ∧ TopologicalSpace.IsTopologicallyHomogeneous K := by
  rw [homogeneousContinuaInHyperspace_def]
  constructor
  · rintro ⟨L, hL, rfl⟩
    exact ⟨L.2, mem_homogeneousContinua_iff_isTopologicallyHomogeneous.mp hL⟩
  · rintro ⟨hconn, hhom⟩
    exact ⟨⟨K, hconn⟩, mem_homogeneousContinua_iff_isTopologicallyHomogeneous.mpr hhom, rfl⟩

/-- The family `homogeneousContinuaInHyperspace n` ($\mathcal{H}(I^n)$ inside $2^{I^n}$) is an
analytic subset of `CompactSubsets n`. -/
theorem analyticSet_homogeneousContinuaInHyperspace (n : ℕ∞) :
    MeasureTheory.AnalyticSet (homogeneousContinuaInHyperspace n) := by
  rw [homogeneousContinuaInHyperspace_def]
  exact (analyticSet_homogeneousContinua n).image_of_continuous continuous_subtype_val

/-- The family `homogeneousContinuaInHyperspace n` ($\mathcal{H}(I^n)$ inside $2^{I^n}$) belongs
to $\boldsymbol{\Sigma}^1_1$ in `CompactSubsets n`. -/
theorem isProjectiveSigma_one_homogeneousContinuaInHyperspace (n : ℕ∞) :
    Descriptive.IsProjectiveSigma 1 (homogeneousContinuaInHyperspace n) :=
  (Descriptive.isProjectiveSigma_one_iff_analyticSet).mpr
    (analyticSet_homogeneousContinuaInHyperspace n)

/-! ### Part 4: Domain-Authentic Witnesses ($2 \le n \le \omega$) -/

/-- Positive non-vacuity check: for every `2 ≤ n`, the embedded circle `circleContinuum n hn`
paired with its basepoint lies in `homPointPairs n`, lifts to `liftingTripleSet n`, projects to
`circleContinuum n hn ∈ homogeneousContinua n`, and embeds into
`homogeneousContinuaInHyperspace n`. -/
theorem circleContinuum_mem_homPointPairs {n : ℕ∞} (hn : 2 ≤ n) :
    let a : Cube n := (circleHomeomorphCircleContinuum n hn 1 : Cube n)
    (circleContinuum n hn, a) ∈ homPointPairs n ∧
      (∃ C : NonemptyCompacts (PartialAut n), (C, circleContinuum n hn, a) ∈ liftingTripleSet n) ∧
      Prod.fst (circleContinuum n hn, a) ∈ homogeneousContinua n ∧
      (circleContinuum n hn).1 ∈ homogeneousContinuaInHyperspace n := by
  intro a
  have ha : a ∈ (circleContinuum n hn).1 := (circleHomeomorphCircleContinuum n hn 1).2
  have hp : (circleContinuum n hn, a) ∈ homPointPairs n :=
    mem_homPointPairs_iff.mpr ⟨ha, circleContinuum_mem_homogeneousContinua hn⟩
  obtain ⟨-, C, hdom, heval⟩ := mem_homPointPairs_iff_exists_compacts_partialAut.mp hp
  refine ⟨hp, ⟨C, mem_liftingTripleSet_iff.mpr ⟨ha, hdom, heval⟩⟩, ?_, ?_⟩
  · rw [← homPointPairs_fst_image]
    exact ⟨(circleContinuum n hn, a), hp, rfl⟩
  · exact mem_homogeneousContinuaInHyperspace_iff.mpr
      ⟨(circleContinuum n hn).2,
        mem_homogeneousContinua_iff_isTopologicallyHomogeneous.mp
          (circleContinuum_mem_homogeneousContinua hn)⟩

/-- Negative non-tautology check: for every `2 ≤ n`, `segmentContinuum n hn` admits no point `a`
with `(segmentContinuum n hn, a) ∈ homPointPairs n` and does not lie in
`homogeneousContinuaInHyperspace n`. -/
theorem segmentContinuum_notMem_homogeneousContinuaInHyperspace {n : ℕ∞} (hn : 2 ≤ n) :
    (∀ a : Cube n, (segmentContinuum n hn, a) ∉ homPointPairs n) ∧
      (segmentContinuum n hn).1 ∉ homogeneousContinuaInHyperspace n := by
  refine ⟨fun a hp ↦ ?_, fun hmem ↦ ?_⟩
  · exact segmentContinuum_notMem_homogeneousContinua hn (mem_homPointPairs_iff.mp hp).2
  · exact segmentContinuum_notMem_homogeneousContinua hn
      (mem_homogeneousContinua_iff_isTopologicallyHomogeneous.mpr
        (mem_homogeneousContinuaInHyperspace_iff.mp hmem).2)

end Papers.arxiv_2103_01202
