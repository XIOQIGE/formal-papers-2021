module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin J. Evans, "Dependency in DAG models
   with Hidden Variables", arXiv:2106.07523v1, https://arxiv.org/abs/2106.07523. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Probability.Kernel.Chentsov
public import Mathlib.Data.ZMod.Basic

/-!
# Tree-Cut XOR Bijections, Predecessor-Sum Independence, and Discrete Extensions

This module formalizes the probabilistic tree-cut algebra of Appendix A (`Lemma A.1`,
``) and its Cantor-space and modulo-$m$ discrete extensions (`Remark 6.5`
and Section 6.1) in Robin J. Evans, *Dependency in DAG models with Hidden Variables*
(`arXiv:2106.07523v1`):

1. **Tree incidence and cut-space bijections (`Bool` and Cantor space `ℕ → Bool`)**:
   every simple-graph edge contains two distinct vertices, so vertexwise XOR sums cancel globally;
   for a tree `T` (`T.IsTree`) and held-out root `r`, restricting to `{v : V // v ≠ r}` gives
   bijections `(T.edgeFinset → Bool) ≃ ({v : V // v ≠ r} → Bool)` and
   `(T.edgeFinset → (ℕ → Bool)) ≃ ({v : V // v ≠ r} → (ℕ → Bool))` preserving product fair-coin
   laws.
2. **Unitriangular predecessor-sum systems (``)**:
   - **Part 1 (unconditional)**: for every predecessor family `S`, the first `k - 1` variables (and
     any subset thereof, or all variables outside any sink `w`) are mutually independent
     `fairCoinBit` / `fairCoinMeasure` random variables.
   - **Part 2 (sharp parity repair and converging forests)**: the deterministic cancellation set is
     `evenOutDegSet S`, which always contains `k - 1` and equals `Finset.univ` iff the full XOR sum
     vanishes for all edge realizations; on converging forests with root set `B`, `evenOutDegSet S =
     B`, giving `X_v = X_w` pointwise when `B = {v, w}` (`v ≠ w`).
   - **Counterexample**: for `k = 2`, `T = ⊤`, `S 0 = ∅`, `S 1 = {0}`, all hypotheses of Lemma A.1
     hold, yet `X 1 = false` everywhere and `P(X 0 ⊕ X 1 = false) = 2⁻¹ ≠ 1`.
3. **Signed `ZMod m` tree-cut algebra (`Remark 6.5`)**:
   orienting edges away from `r` with opposite signs `(1, -1)` within each root component and `(1,
   1)` across distinct components yields component sum equality and a `unifZMod m`-preserving
   bijection onto `{u // u ≠ r}` for every `[NeZero m]`.

## Main declarations

- `Papers.arxiv_2106_07523.incidentEdges`, `Papers.arxiv_2106_07523.treeEdgeBoolXor`,
  `Papers.arxiv_2106_07523.treeEdgeCantorXor`, `Papers.arxiv_2106_07523.treeCutBoolBijective`,
  `Papers.arxiv_2106_07523.treeCutBoolEquiv`, `Papers.arxiv_2106_07523.treeCutCantorBijective`,
  `Papers.arxiv_2106_07523.treeCutCantorEquiv`
- `Papers.arxiv_2106_07523.treePredSeq`, `Papers.arxiv_2106_07523.treePredCantorSeq`,
  `Papers.arxiv_2106_07523.iIndepFun_treePredSeq_init`,
  `Papers.arxiv_2106_07523.iIndepFun_treePredSeq_subset`,
  `Papers.arxiv_2106_07523.iIndepFun_treePredCantorSeq_init`
- `Papers.arxiv_2106_07523.evenOutDegSet`,
  `Papers.arxiv_2106_07523.fold_evenOutDegSet_treePredSeq`,
  `Papers.arxiv_2106_07523.forall_fold_univ_treePredSeq_iff_evenOutDegSet_eq_univ`,
  `Papers.arxiv_2106_07523.evenOutDegSet_eq_of_convergingForest`,
  `Papers.arxiv_2106_07523.treePredSeq_eq_of_twoRootConvergingForest`,
  `Papers.arxiv_2106_07523.counterexample_lemma_sumtozero2`
- `Papers.arxiv_2106_07523.unifZMod`, `Papers.arxiv_2106_07523.treeEdgeSign`,
  `Papers.arxiv_2106_07523.treeEdgeZModSum`, `Papers.arxiv_2106_07523.treeCutZModBijective`,
  `Papers.arxiv_2106_07523.treePredZModSeq`,
  `Papers.arxiv_2106_07523.iIndepFun_treePredZModSeq_ne`,
  `Papers.arxiv_2106_07523.treePredZModSeq_eq_of_twoRootConvergingForest`

## Source correspondence

`uai2021_final.tex` (`arXiv:2106.07523v1`):
- Appendix A, Lemma A.1 (``, lines 2040–2084):
  `treePredSeq`, `iIndepFun_treePredSeq_init`, `map_treePredSeq_eq_fairCoinBit`,
  `iIndepFun_treePredSeq_subset`, `fold_evenOutDegSet_treePredSeq`,
  `forall_fold_univ_treePredSeq_iff_evenOutDegSet_eq_univ`,
  `evenOutDegSet_eq_of_convergingForest`, `counterexample_lemma_sumtozero2`.
- Section 6, Remark 6.5 (lines 1296–1306) and Section 6.1 (lines 1308–1320):
  `treePredCantorSeq`, `iIndepFun_treePredCantorSeq_init`,
  `treePredCantorSeq_eq_of_twoRootConvergingForest`, `unifZMod`, `treeEdgeSign`, `treeEdgeZModSum`,
  `sum_side_false_treeEdgeZModSum_eq_sum_side_true`, `treeCutZModBijective`, `treePredZModSeq`,
  `iIndepFun_treePredZModSeq_ne`, `treePredZModSeq_eq_of_twoRootConvergingForest`.

## Formalization Notes

In Appendix A, Lemma A.1 (``, `arXiv:2106.07523v1`, lines 2050–2055), Part 1
holds unconditionally for all predecessor families `S`, whereas `∑_{i=1}^k X_i = 0 mod 2` holds for
all edge realizations iff `evenOutDegSet S = Finset.univ` (in general `∑_{i ∈ evenOutDegSet S} X_i =
0 mod 2`, which reduces to `∑_{b ∈ B} X_b = 0 mod 2` on converging forests with root set `B`). A
two-vertex counterexample (`k = 2`, `S 0 = ∅`, `S 1 = {0}`) is proved in
`counterexample_lemma_sumtozero2`.
-/

public section

namespace Papers.arxiv_2106_07523

open Finset Function MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal

/-- Scoped commutativity of `xor` for `Finset.fold xor false` within this paper's namespace. -/
scoped instance instStdCommutativeXor : Std.Commutative xor := ⟨Bool.xor_comm⟩

/-- Scoped associativity of `xor` for `Finset.fold xor false` within this paper's namespace. -/
scoped instance instStdAssociativeXor : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-! ### Internal Algebraic, Tree-Parent, and Product-Measure Helpers -/

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma boolToZMod2_injective : Function.Injective boolToZMod2 := by
  intro a b h; cases a <;> cases b <;> revert h <;> decide

private lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (xor a b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private lemma xor_cancel_left (a b : Bool) : xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

private lemma boolToZMod2_fold_xor {α : Type*} (s : Finset α) (f : α → Bool) :
    boolToZMod2 (s.fold xor false f) = ∑ x ∈ s, boolToZMod2 (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => rw [Finset.fold_insert ha, boolToZMod2_xor, ih, Finset.sum_insert ha]

private lemma cantorXorFinset_apply {E : Type*} (s : Finset E) (x : E → (ℕ → Bool)) (n : ℕ) :
    cantorXorFinset s x n = s.fold xor false (fun e ↦ x e n) := by
  classical
  rw [cantorXorFinset_def]
  induction s using Finset.induction_on with
  | empty => simp [cantorZero_apply]
  | @insert e s he ih => rw [Finset.fold_insert he, Finset.fold_insert he, cantorXor_apply, ih]

private noncomputable def parentEdge {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (v : {v : V // v ≠ r}) : T.edgeFinset :=
  ⟨s(hT.treeParent r v.1, v.1), T.mem_edgeFinset.mpr (T.mem_edgeSet.mpr (hT.adj_treeParent v.2))⟩

private lemma parentEdge_bijective {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) : Function.Bijective (parentEdge hT r) := by
  refine ⟨fun u v huv ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
  · rcases Sym2.eq_iff.mp (Subtype.mk.inj huv) with ⟨_, huv'⟩ | ⟨hpv, hcv⟩
    · exact Subtype.ext huv'
    · have hc1 := (hT.isChild_iff_adj_and_dist_eq).mp (hT.isChild_treeParent u.2)
      have hc2 := (hT.isChild_iff_adj_and_dist_eq).mp (hT.isChild_treeParent v.2)
      rw [hpv] at hc1; rw [← hcv] at hc2; omega
  · rw [T.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ a b =>
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp (T.mem_edgeSet.mp he) with hab | hba
      · refine ⟨⟨b, fun hbr ↦ by
          have hd := (hT.isChild_iff_adj_and_dist_eq).mp (hbr ▸ hab)
          simp [SimpleGraph.dist_self] at hd⟩, Subtype.ext ?_⟩
        dsimp only [parentEdge]; rw [hT.isAncestor_treeParent_of_isChild hab]
      · refine ⟨⟨a, fun har ↦ by
          have hd := (hT.isChild_iff_adj_and_dist_eq).mp (har ▸ hba)
          simp [SimpleGraph.dist_self] at hd⟩, Subtype.ext ?_⟩
        dsimp only [parentEdge]; rw [hT.isAncestor_treeParent_of_isChild hba, Sym2.eq_swap]

private noncomputable def parentEdgeEquiv {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) : {v : V // v ≠ r} ≃ T.edgeFinset :=
  Equiv.ofBijective (parentEdge hT r) (parentEdge_bijective hT r)

private lemma measurePreserving_pi_of_equiv_uniform {E I β : Type*} [Fintype E] [Fintype I]
    [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure β} [IsProbabilityMeasure μ] {c : ℝ≥0∞} (hc : ∀ b : β, μ {b} = c)
    (hcard : Fintype.card E = Fintype.card I) (ψ : (E → β) ≃ (I → β)) :
    MeasurePreserving ψ (Measure.pi fun _ : E ↦ μ) (Measure.pi fun _ : I ↦ μ) := by
  classical
  cases nonempty_fintype β
  have hm : Measurable ψ := Measurable.of_discrete
  refine ⟨hm, Measure.ext fun A _ ↦ ?_⟩
  have hdecomp : ∀ ν : Measure (I → β), ν A = ∑ y ∈ Finset.univ.filter (· ∈ A), ν {y} := fun ν ↦ by
    conv_lhs => rw [show A = ⋃ y ∈ Finset.univ.filter (· ∈ A), ({y} : Set (I → β)) by ext; simp]
    exact measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun y _ ↦ measurableSet_singleton y)
  rw [hdecomp ((Measure.pi fun _ : E ↦ μ).map ψ), hdecomp (Measure.pi fun _ : I ↦ μ)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Measure.map_apply hm (measurableSet_singleton y),
    show ψ ⁻¹' ({y} : Set (I → β)) = {ψ.symm y} by ext; simp [ψ.eq_symm_apply],
    ← Measure.infinitePi_eq_pi, ← Measure.infinitePi_eq_pi,
    Measure.infinitePi_singleton_of_fintype, Measure.infinitePi_singleton_of_fintype]
  simp [hc, hcard]

private noncomputable def flipCantorEquiv (E : Type*) : (E → ℕ → Bool) ≃ᵐ (ℕ → E → Bool) :=
  ((MeasurableEquiv.curry E ℕ Bool).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (Equiv.prodComm E ℕ))).trans
    (MeasurableEquiv.curry ℕ E Bool)

private lemma map_flipCantorEquiv_fairCoinMeasure (E : Type*) [Fintype E] :
    (Measure.pi fun _ : E ↦ fairCoinMeasure).map (flipCantorEquiv E) =
      Measure.infinitePi (fun _ : ℕ ↦ Measure.pi fun _ : E ↦ fairCoinBit) := by
  dsimp only [flipCantorEquiv]
  rw [← Measure.infinitePi_eq_pi]
  simp_rw [fairCoinMeasure_def]
  have hm1 := (MeasurableEquiv.curry E ℕ Bool).symm.measurable
  have hm2 := (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (Equiv.prodComm E ℕ)).measurable
  have hm3 := (MeasurableEquiv.curry ℕ E Bool).measurable
  change Measure.map ((MeasurableEquiv.curry ℕ E Bool) ∘
    (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) (Equiv.prodComm E ℕ)) ∘
    (MeasurableEquiv.curry E ℕ Bool).symm)
    (Measure.infinitePi fun _ : E ↦ Measure.infinitePi fun _ : ℕ ↦ fairCoinBit) = _
  rw [← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1,
    Measure.infinitePi_map_curry_symm,
    Measure.infinitePi_map_piCongrLeft (fun _ : ℕ × E ↦ fairCoinBit) (Equiv.prodComm E ℕ),
    Measure.infinitePi_map_curry (fun _ _ ↦ fairCoinBit)]
  simp_rw [Measure.infinitePi_eq_pi]

private lemma measurePreserving_cantor_pi_of_bool_equiv {E I : Type*} [Fintype E] [Fintype I]
    (hcard : Fintype.card E = Fintype.card I) (ψ : (E → Bool) ≃ (I → Bool)) :
    MeasurePreserving (fun (z : E → ℕ → Bool) (i : I) (n : ℕ) ↦ ψ (fun e ↦ z e n) i)
      (Measure.pi fun _ : E ↦ fairCoinMeasure) (Measure.pi fun _ : I ↦ fairCoinMeasure) := by
  have hψ := measurePreserving_pi_of_equiv_uniform fairCoinBit_singleton hcard ψ
  let post : (ℕ → E → Bool) → (ℕ → I → Bool) := fun g n ↦ ψ (g n)
  have hpost_m : Measurable post :=
    measurable_pi_iff.mpr fun n ↦ hψ.measurable.comp (measurable_pi_apply n)
  have hf : (fun (z : E → ℕ → Bool) (i : I) (n : ℕ) ↦ ψ (fun e ↦ z e n) i) =
      (flipCantorEquiv I).symm ∘ post ∘ (flipCantorEquiv E) := rfl
  refine ⟨hf ▸ (flipCantorEquiv I).symm.measurable.comp
    (hpost_m.comp (flipCantorEquiv E).measurable), ?_⟩
  rw [hf, ← Measure.map_map (flipCantorEquiv I).symm.measurable
    (hpost_m.comp (flipCantorEquiv E).measurable),
    ← Measure.map_map hpost_m (flipCantorEquiv E).measurable,
    map_flipCantorEquiv_fairCoinMeasure E]
  have hpost_map : (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : E ↦ fairCoinBit).map post =
      Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : I ↦ fairCoinBit := by
    simpa [post, hψ.map_eq] using
      Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ Measure.pi fun _ : E ↦ fairCoinBit)
        (f := fun _ : ℕ ↦ (ψ : (E → Bool) → (I → Bool))) (fun _ ↦ hψ.measurable)
  rw [hpost_map, ← map_flipCantorEquiv_fairCoinMeasure I,
    Measure.map_map (flipCantorEquiv I).symm.measurable (flipCantorEquiv I).measurable]
  simp

private lemma iIndepFun_and_map_of_measurePreserving_pi {Ω E I β : Type*} [MeasurableSpace Ω]
    [Fintype E] [Fintype I] [MeasurableSpace β] {P : Measure Ω} {μ : Measure β}
    [IsProbabilityMeasure μ] {Z : E → Ω → β} (hZ_ind : iIndepFun Z P)
    (hZ_meas : ∀ e, Measurable (Z e)) (hZ_law : ∀ e, P.map (Z e) = μ)
    {Φ : (E → β) → (I → β)}
    (hΦ : MeasurePreserving Φ (Measure.pi fun _ : E ↦ μ) (Measure.pi fun _ : I ↦ μ)) :
    iIndepFun (fun i ω ↦ Φ (fun e ↦ Z e ω) i) P ∧
      ∀ i : I, P.map (fun ω ↦ Φ (fun e ↦ Z e ω) i) = μ := by
  classical
  have hprob : IsProbabilityMeasure P := hZ_ind.isProbabilityMeasure
  have hZ_m : Measurable (fun ω e ↦ Z e ω) := measurable_pi_iff.mpr hZ_meas
  have hZ_pi : P.map (fun ω e ↦ Z e ω) = Measure.pi (fun _ : E ↦ μ) := by
    rw [hZ_ind.map_fun_eq_pi_map (fun e ↦ (hZ_meas e).aemeasurable)]; simp_rw [hZ_law]
  have hX_m : ∀ i : I, Measurable (fun ω ↦ Φ (fun e ↦ Z e ω) i) := fun i ↦
    (measurable_pi_apply i).comp (hΦ.measurable.comp hZ_m)
  have hX_pi : P.map (fun ω i ↦ Φ (fun e ↦ Z e ω) i) = Measure.pi (fun _ : I ↦ μ) := by
    change P.map (Φ ∘ fun ω e ↦ Z e ω) = _
    rw [← Measure.map_map hΦ.measurable hZ_m, hZ_pi, hΦ.map_eq]
  have hX_law : ∀ i : I, P.map (fun ω ↦ Φ (fun e ↦ Z e ω) i) = μ := fun i ↦ by
    change P.map (Function.eval i ∘ fun ω j ↦ Φ (fun e ↦ Z e ω) j) = μ
    rw [← Measure.map_map (measurable_pi_apply i) (measurable_pi_iff.mpr hX_m), hX_pi,
      Measure.pi_map_eval]
    simp
  refine ⟨?_, hX_law⟩
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX_m i).aemeasurable), hX_pi]
  simp_rw [hX_law]

/-! ### 1. Tree Incidence and Cut-Space Bijection over `Bool` and Cantor Space -/

section TreeCutDefs

variable {V : Type*} [DecidableEq V]

/-- The finset of edges in `T.edgeFinset` incident to vertex `v : V`. -/
def incidentEdges (T : SimpleGraph V) [Fintype T.edgeSet] (v : V) : Finset T.edgeFinset :=
  T.edgeFinset.attach.filter (fun e ↦ v ∈ e.1)

/-- Definitional formula for `incidentEdges`. -/
theorem incidentEdges_def (T : SimpleGraph V) [Fintype T.edgeSet] (v : V) :
    incidentEdges T v = T.edgeFinset.attach.filter (fun e ↦ v ∈ e.1) := by rfl

@[simp]
theorem mem_incidentEdges {T : SimpleGraph V} [Fintype T.edgeSet] {v : V} {e : T.edgeFinset} :
    e ∈ incidentEdges T v ↔ v ∈ e.1 := by simp [incidentEdges_def]

/-- Unshifted vertexwise XOR sum on `Bool` of edge variables incident to `v` in `T`. -/
def treeEdgeBoolXor (T : SimpleGraph V) [Fintype T.edgeSet] (z : T.edgeFinset → Bool) (v : V) :
    Bool :=
  (incidentEdges T v).fold xor false z

/-- Definitional formula for `treeEdgeBoolXor`. -/
theorem treeEdgeBoolXor_def (T : SimpleGraph V) [Fintype T.edgeSet] (z : T.edgeFinset → Bool)
    (v : V) :
    treeEdgeBoolXor T z v = (incidentEdges T v).fold xor false z := by rfl

/-- Unshifted vertexwise XOR sum on Cantor space `ℕ → Bool` of edge variables incident to `v`. -/
def treeEdgeCantorXor (T : SimpleGraph V) [Fintype T.edgeSet]
    (z : T.edgeFinset → (ℕ → Bool)) (v : V) : ℕ → Bool :=
  cantorXorFinset (incidentEdges T v) z

/-- Definitional formula for `treeEdgeCantorXor`. -/
theorem treeEdgeCantorXor_def (T : SimpleGraph V) [Fintype T.edgeSet]
    (z : T.edgeFinset → (ℕ → Bool)) (v : V) :
    treeEdgeCantorXor T z v = cantorXorFinset (incidentEdges T v) z := by rfl

@[simp]
theorem treeEdgeCantorXor_apply (T : SimpleGraph V) [Fintype T.edgeSet]
    (z : T.edgeFinset → (ℕ → Bool)) (v : V) (n : ℕ) :
    treeEdgeCantorXor T z v n = treeEdgeBoolXor T (fun e ↦ z e n) v := by
  rw [treeEdgeCantorXor_def, treeEdgeBoolXor_def, cantorXorFinset_apply]

end TreeCutDefs

section TreeCutCancellation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Double-counting XOR cancellation over all vertices `v : V`: every simple-graph edge contains
exactly two distinct vertices, so the global `Bool` XOR sum vanishes identically. -/
theorem fold_univ_treeEdgeBoolXor (T : SimpleGraph V) [Fintype T.edgeSet]
    (z : T.edgeFinset → Bool) :
    Finset.univ.fold xor false (treeEdgeBoolXor T z) = false := by
  apply boolToZMod2_injective
  rw [boolToZMod2_fold_xor]
  simp_rw [treeEdgeBoolXor_def, boolToZMod2_fold_xor]
  have hinc : ∀ v : V, incidentEdges T v = Finset.univ.filter (fun e : T.edgeFinset ↦ v ∈ e.1) :=
    fun v ↦ by ext e; simp
  simp_rw [hinc, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ⟨e, he⟩ _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const]
  rw [T.mem_edgeFinset] at he
  induction e using Sym2.ind with
  | _ u w =>
    have hset : Finset.univ.filter (fun v : V ↦ v ∈ s(u, w)) = {u, w} := by
      ext v; simp [Sym2.mem_iff]
    rw [hset, Finset.card_pair (T.mem_edgeSet.mp he).ne]
    exact CharTwo.two_nsmul _

/-- Double-counting XOR cancellation over all vertices `v : V` in Cantor space `ℕ → Bool`. -/
theorem cantorXorFinset_univ_treeEdgeCantorXor (T : SimpleGraph V) [Fintype T.edgeSet]
    (z : T.edgeFinset → (ℕ → Bool)) :
    cantorXorFinset Finset.univ (treeEdgeCantorXor T z) = cantorZero := by
  funext n
  rw [cantorXorFinset_apply, cantorZero_apply]
  refine (Finset.fold_congr (op := xor) fun v _ ↦ treeEdgeCantorXor_apply T z v n).trans ?_
  exact fold_univ_treeEdgeBoolXor T (fun e ↦ z e n)

/-- For any held-out vertex `r : V`, the edge-XOR sum at `r` equals the XOR sum over
`{v : V // v ≠ r}`. -/
theorem treeEdgeBoolXor_eq_fold_ne (T : SimpleGraph V) [Fintype T.edgeSet]
    (z : T.edgeFinset → Bool) (r : V) :
    treeEdgeBoolXor T z r =
      (Finset.univ : Finset {v : V // v ≠ r}).fold xor false
        (fun v ↦ treeEdgeBoolXor T z v.1) := by
  apply boolToZMod2_injective
  rw [boolToZMod2_fold_xor]
  have hfull : ∑ v : V, boolToZMod2 (treeEdgeBoolXor T z v) = 0 := by
    rw [← boolToZMod2_fold_xor, fold_univ_treeEdgeBoolXor]; rfl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)] at hfull
  have hsub : ∑ v ∈ Finset.univ.erase r, boolToZMod2 (treeEdgeBoolXor T z v) =
      ∑ v : {v : V // v ≠ r}, boolToZMod2 (treeEdgeBoolXor T z v.1) :=
    Finset.sum_subtype (Finset.univ.erase r) (by simp) _
  rw [hsub] at hfull
  exact CharTwo.add_eq_zero.mp hfull

end TreeCutCancellation

section TreeCutBijection

variable {V : Type*} [Finite V] [DecidableEq V]

/-- **Tree cut-space `Bool` bijection**: for any finite tree `T` (`hT : T.IsTree`) and held-out root
`r : V`, restricting `treeEdgeBoolXor T z` to non-root vertices `{v : V // v ≠ r}` is bijective. -/
theorem treeCutBoolBijective {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) :
    Function.Bijective (fun (z : T.edgeFinset → Bool) (v : {v : V // v ≠ r}) ↦
      treeEdgeBoolXor T z v.1) := by
  cases nonempty_fintype V
  have hcard : Fintype.card (T.edgeFinset → Bool) = Fintype.card ({v : V // v ≠ r} → Bool) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_congr (parentEdgeEquiv hT r).symm]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun z₁ z₂ h ↦ ?_, hcard⟩
  by_contra hne
  let z : T.edgeFinset → Bool := fun e ↦ xor (z₁ e) (z₂ e)
  have hz_ne_r : ∀ v : {v : V // v ≠ r}, treeEdgeBoolXor T z v.1 = false := fun v ↦ by
    apply boolToZMod2_injective
    rw [treeEdgeBoolXor_def, boolToZMod2_fold_xor]
    simp_rw [z, boolToZMod2_xor]
    have hv : treeEdgeBoolXor T z₁ v.1 = treeEdgeBoolXor T z₂ v.1 := congr_fun h v
    rw [Finset.sum_add_distrib, ← boolToZMod2_fold_xor, ← boolToZMod2_fold_xor,
      ← treeEdgeBoolXor_def, ← treeEdgeBoolXor_def, hv, CharTwo.add_self_eq_zero]
    rfl
  let act : Finset {v : V // v ≠ r} := Finset.univ.filter (fun v ↦ z (parentEdge hT r v) = true)
  have hact_ne : act.Nonempty := by
    have hex : ∃ e : T.edgeFinset, z e = true := by
      by_contra hall; push Not at hall; apply hne; funext e
      exact bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr (hall e))
    rcases hex with ⟨e, he⟩
    obtain ⟨v, hv⟩ := (parentEdge_bijective hT r).2 e
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.symm ▸ he⟩⟩
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := act.exists_max_image (fun v ↦ T.vertexLength r v.1) hact_ne
  have hsum : boolToZMod2 (treeEdgeBoolXor T z v₀.1) = 1 := by
    rw [treeEdgeBoolXor_def, boolToZMod2_fold_xor]
    have hmem₀ : parentEdge hT r v₀ ∈ incidentEdges T v₀.1 := by simp [parentEdge]
    rw [← Finset.add_sum_erase _ _ hmem₀]
    have hrest :
        ∑ e ∈ (incidentEdges T v₀.1).erase (parentEdge hT r v₀), boolToZMod2 (z e) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      obtain ⟨he_ne, he_inc⟩ := Finset.mem_erase.mp he
      obtain ⟨c, rfl⟩ := (parentEdge_bijective hT r).2 e
      have hc_ne : v₀.1 ≠ c.1 := fun hvc ↦ he_ne (congrArg (parentEdge hT r) (Subtype.ext hvc.symm))
      have hvp : v₀.1 = hT.treeParent r c.1 := by
        rcases Sym2.mem_iff.mp (mem_incidentEdges.mp he_inc) with h1 | h2
        · exact h1
        · exact absurd h2 hc_ne
      have hlt : T.vertexLength r v₀.1 < T.vertexLength r c.1 := by
        have hlen := hT.vertexLength_treeParent_add_one c.2; rw [← hvp] at hlen; omega
      have hzc : z (parentEdge hT r c) = false := by
        simpa [act] using fun hc_act ↦ Nat.not_lt.mpr (hv₀_max c hc_act) hlt
      rw [hzc]; rfl
    rw [hrest, add_zero, (Finset.mem_filter.mp hv₀_mem).2]; rfl
  rw [hz_ne_r v₀] at hsum
  exact absurd hsum (by decide)

/-- Bundled `Bool` cut-space equivalence `(T.edgeFinset → Bool) ≃ ({v : V // v ≠ r} → Bool)`. -/
noncomputable def treeCutBoolEquiv {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) : (T.edgeFinset → Bool) ≃ ({v : V // v ≠ r} → Bool) :=
  Equiv.ofBijective _ (treeCutBoolBijective hT r)

@[simp]
theorem treeCutBoolEquiv_apply {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (z : T.edgeFinset → Bool) (v : {v : V // v ≠ r}) :
    treeCutBoolEquiv hT r z v = treeEdgeBoolXor T z v.1 := by rfl

/-- Bundled Cantor-space cut equivalence
`(T.edgeFinset → (ℕ → Bool)) ≃ ({v : V // v ≠ r} → (ℕ → Bool))` obtained coordinatewise in `n`. -/
noncomputable def treeCutCantorEquiv {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) :
    (T.edgeFinset → (ℕ → Bool)) ≃ ({v : V // v ≠ r} → (ℕ → Bool)) where
  toFun z v := treeEdgeCantorXor T z v.1
  invFun y e n := (treeCutBoolEquiv hT r).symm (fun v ↦ y v n) e
  left_inv z := by
    funext e n; dsimp only
    have hf : (fun v : {v : V // v ≠ r} ↦ treeEdgeCantorXor T z v.1 n) =
        treeCutBoolEquiv hT r (fun e' ↦ z e' n) := by
      funext v; exact treeEdgeCantorXor_apply T z v.1 n
    rw [hf]
    exact congr_fun ((treeCutBoolEquiv hT r).symm_apply_apply _) e
  right_inv y := by
    funext v n; dsimp only; rw [treeEdgeCantorXor_apply]
    exact congr_fun ((treeCutBoolEquiv hT r).apply_symm_apply _) v

@[simp]
theorem treeCutCantorEquiv_apply {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (z : T.edgeFinset → (ℕ → Bool)) (v : {v : V // v ≠ r}) :
    treeCutCantorEquiv hT r z v = treeEdgeCantorXor T z v.1 := by rfl

/-- **Tree cut-space Cantor bijection**: restricting `treeEdgeCantorXor T z` to `{v : V // v ≠ r}`
is bijective. -/
theorem treeCutCantorBijective {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) :
    Function.Bijective (fun (z : T.edgeFinset → (ℕ → Bool)) (v : {v : V // v ≠ r}) ↦
      treeEdgeCantorXor T z v.1) :=
  (treeCutCantorEquiv hT r).bijective

/-- Under independent `fairCoinBit` edge variables on a tree `T`, the non-root vertex XOR sums
`(treeEdgeBoolXor T · v)_{v ≠ r}` are mutually independent `fairCoinBit` random variables. -/
theorem iIndepFun_treeEdgeBoolXor_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V)
    {Z : T.edgeFinset → Ω → Bool} (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ e, Measurable (Z e))
    (hZ_law : ∀ e, P.map (Z e) = fairCoinBit) :
    iIndepFun (fun (v : {v : V // v ≠ r}) ω ↦ treeEdgeBoolXor T (fun e ↦ Z e ω) v.1) P ∧
      ∀ v : {v : V // v ≠ r},
        P.map (fun ω ↦ treeEdgeBoolXor T (fun e ↦ Z e ω) v.1) = fairCoinBit := by
  cases nonempty_fintype V
  exact iIndepFun_and_map_of_measurePreserving_pi hZ_ind hZ_meas hZ_law
    (measurePreserving_pi_of_equiv_uniform fairCoinBit_singleton
      (Fintype.card_congr (parentEdgeEquiv hT r).symm) (treeCutBoolEquiv hT r))

/-- Under independent `fairCoinMeasure` edge variables on a tree `T`, the non-root Cantor XOR sums
`(treeEdgeCantorXor T · v)_{v ≠ r}` are mutually independent `fairCoinMeasure` random variables. -/
theorem iIndepFun_treeEdgeCantorXor_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V)
    {Z : T.edgeFinset → Ω → (ℕ → Bool)} (hZ_ind : iIndepFun Z P)
    (hZ_meas : ∀ e, Measurable (Z e)) (hZ_law : ∀ e, P.map (Z e) = fairCoinMeasure) :
    iIndepFun (fun (v : {v : V // v ≠ r}) ω ↦ treeEdgeCantorXor T (fun e ↦ Z e ω) v.1) P ∧
      ∀ v : {v : V // v ≠ r},
        P.map (fun ω ↦ treeEdgeCantorXor T (fun e ↦ Z e ω) v.1) = fairCoinMeasure := by
  cases nonempty_fintype V
  have hmp := measurePreserving_cantor_pi_of_bool_equiv
    (Fintype.card_congr (parentEdgeEquiv hT r).symm) (treeCutBoolEquiv hT r)
  have hfn : (fun (z : T.edgeFinset → ℕ → Bool) (v : {v : V // v ≠ r}) (n : ℕ) ↦
      treeCutBoolEquiv hT r (fun e ↦ z e n) v) = fun z v ↦ treeEdgeCantorXor T z v.1 := by
    funext z v n; simp [treeEdgeCantorXor_apply]
  rw [hfn] at hmp
  exact iIndepFun_and_map_of_measurePreserving_pi hZ_ind hZ_meas hZ_law hmp

end TreeCutBijection

/-! ### 2. Unitriangular Predecessor-Sum System (``) -/

section PredecessorSum

/-- Recursive `Bool` predecessor-and-tree-edge XOR sequence (`Lemma A.1` / `lem:sumtozero2`). -/
def treePredSeq {k : ℕ} (T : SimpleGraph (Fin k)) [Fintype T.edgeSet]
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    (z : T.edgeFinset → Bool) (i : Fin k) : Bool :=
  xor ((S i).attach.fold xor false (fun j ↦ treePredSeq T S z j.1.1)) (treeEdgeBoolXor T z i)
termination_by i.1
decreasing_by exact j.1.2

/-- Recursive equation for `treePredSeq`. -/
theorem treePredSeq_def {k : ℕ} (T : SimpleGraph (Fin k)) [Fintype T.edgeSet]
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    (z : T.edgeFinset → Bool) (i : Fin k) :
    treePredSeq T S z i =
      xor ((S i).attach.fold xor false (fun j ↦ treePredSeq T S z j.1.1))
        (treeEdgeBoolXor T z i) := by rw [treePredSeq]

/-- Recursive Cantor-space (`ℕ → Bool`) predecessor-and-tree-edge XOR sequence. -/
def treePredCantorSeq {k : ℕ} (T : SimpleGraph (Fin k)) [Fintype T.edgeSet]
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    (z : T.edgeFinset → (ℕ → Bool)) (i : Fin k) : ℕ → Bool :=
  cantorXor (cantorXorFinset (S i).attach (fun j ↦ treePredCantorSeq T S z j.1.1))
    (treeEdgeCantorXor T z i)
termination_by i.1
decreasing_by exact j.1.2

/-- Recursive equation for `treePredCantorSeq`. -/
theorem treePredCantorSeq_def {k : ℕ} (T : SimpleGraph (Fin k)) [Fintype T.edgeSet]
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    (z : T.edgeFinset → (ℕ → Bool)) (i : Fin k) :
    treePredCantorSeq T S z i =
      cantorXor (cantorXorFinset (S i).attach (fun j ↦ treePredCantorSeq T S z j.1.1))
        (treeEdgeCantorXor T z i) := by rw [treePredCantorSeq]

@[simp]
theorem treePredCantorSeq_apply {k : ℕ} (T : SimpleGraph (Fin k)) [Fintype T.edgeSet]
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    (z : T.edgeFinset → (ℕ → Bool)) (i : Fin k) (n : ℕ) :
    treePredCantorSeq T S z i n = treePredSeq T S (fun e ↦ z e n) i := by
  rcases i with ⟨m, hm⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [treePredCantorSeq_def, cantorXor_apply, cantorXorFinset_apply, treeEdgeCantorXor_apply,
      treePredSeq_def]
    exact congrArg (xor · _) (Finset.fold_congr fun j _ ↦ ih j.1.1.1 j.1.2 j.1.1.2)

/-- Finset of strict successors `ℓ > j` whose predecessor finset `S ℓ` includes `j`. -/
def outNeighborSet {k : ℕ} (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) (j : Fin k) :
    Finset (Fin k) :=
  Finset.univ.filter (fun i : Fin k ↦ ∃ h : j < i, ⟨j, h⟩ ∈ S i)

/-- Definitional formula for `outNeighborSet`. -/
theorem outNeighborSet_def {k : ℕ} (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) (j : Fin k) :
    outNeighborSet S j = Finset.univ.filter (fun i : Fin k ↦ ∃ h : j < i, ⟨j, h⟩ ∈ S i) := by
  rfl

@[simp]
theorem mem_outNeighborSet {k : ℕ} {S : ∀ i : Fin k, Finset {j : Fin k // j < i}} {j i : Fin k} :
    i ∈ outNeighborSet S j ↔ ∃ h : j < i, ⟨j, h⟩ ∈ S i := by simp [outNeighborSet_def]

/-- Subset of indices `j : Fin k` appearing in an even number of later predecessor sets `S i`. -/
def evenOutDegSet {k : ℕ} (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) : Finset (Fin k) :=
  Finset.univ.filter (fun j ↦
    Even (Finset.univ.filter (fun i : Fin k ↦ ∃ h : j < i, ⟨j, h⟩ ∈ S i)).card)

/-- Definitional formula for `evenOutDegSet`. -/
theorem evenOutDegSet_def {k : ℕ} (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) :
    evenOutDegSet S = Finset.univ.filter (fun j ↦
      Even (Finset.univ.filter (fun i : Fin k ↦ ∃ h : j < i, ⟨j, h⟩ ∈ S i)).card) := by rfl

@[simp]
theorem mem_evenOutDegSet {k : ℕ} {S : ∀ i : Fin k, Finset {j : Fin k // j < i}} {j : Fin k} :
    j ∈ evenOutDegSet S ↔ Even (outNeighborSet S j).card := by
  simp [evenOutDegSet_def, outNeighborSet_def]

private lemma pred_ne_of_outNeighborSet_eq_empty {k : ℕ}
    {S : ∀ i : Fin k, Finset {j : Fin k // j < i}} {w i : Fin k}
    (hw : outNeighborSet S w = ∅) {j : {j : Fin k // j < i}} (hj : j ∈ S i) : j.1 ≠ w := by
  rintro rfl
  exact Finset.notMem_empty i (hw ▸ mem_outNeighborSet.mpr ⟨j.2, hj⟩)

private def solveSinkBool {k : ℕ} (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    {w : Fin k} (hw : outNeighborSet S w = ∅)
    (y : {u : Fin k // u ≠ w} → Bool) (u : {u : Fin k // u ≠ w}) : Bool :=
  xor ((S u.1).attach.fold xor false (fun j ↦
    solveSinkBool S hw y ⟨j.1.1, pred_ne_of_outNeighborSet_eq_empty hw j.2⟩)) (y u)
termination_by u.1.1
decreasing_by exact j.1.2

private def unitriangularSinkBoolEquiv {k : ℕ} (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    {w : Fin k} (hw : outNeighborSet S w = ∅) :
    ({u : Fin k // u ≠ w} → Bool) ≃ ({u : Fin k // u ≠ w} → Bool) where
  toFun := solveSinkBool S hw
  invFun x u := xor ((S u.1).attach.fold xor false (fun j ↦
    x ⟨j.1.1, pred_ne_of_outNeighborSet_eq_empty hw j.2⟩)) (x u)
  left_inv y := by
    funext u; dsimp only
    conv_lhs => arg 2; rw [solveSinkBool]
    exact xor_cancel_left _ _
  right_inv x := by
    let y : {u : Fin k // u ≠ w} → Bool := fun u ↦ xor ((S u.1).attach.fold xor false (fun j ↦
      x ⟨j.1.1, pred_ne_of_outNeighborSet_eq_empty hw j.2⟩)) (x u)
    funext ⟨⟨m, hm⟩, hmw⟩
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      dsimp only
      conv_lhs => rw [solveSinkBool]
      rw [Finset.fold_congr (fun j _ ↦ ih j.1.1.1 j.1.2 j.1.1.2
        (pred_ne_of_outNeighborSet_eq_empty hw j.2))]
      exact xor_cancel_left _ _

/-- Bijection `(T.edgeFinset → Bool) ≃ ({u : Fin k // u ≠ w} → Bool)` at any sink `w` of `S`. -/
noncomputable def treePredSinkBoolEquiv {k : ℕ} {T : SimpleGraph (Fin k)} [Fintype T.edgeSet]
    (hT : T.IsTree) (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    {w : Fin k} (hw : outNeighborSet S w = ∅) :
    (T.edgeFinset → Bool) ≃ ({u : Fin k // u ≠ w} → Bool) :=
  (treeCutBoolEquiv hT w).trans (unitriangularSinkBoolEquiv S hw)

@[simp]
theorem treePredSinkBoolEquiv_apply {k : ℕ} {T : SimpleGraph (Fin k)} [Fintype T.edgeSet]
    (hT : T.IsTree) (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    {w : Fin k} (hw : outNeighborSet S w = ∅) (z : T.edgeFinset → Bool)
    (u : {u : Fin k // u ≠ w}) :
    treePredSinkBoolEquiv hT S hw z u = treePredSeq T S z u.1 := by
  rcases u with ⟨⟨m, hm⟩, hmw⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    change solveSinkBool S hw (treeCutBoolEquiv hT w z) ⟨⟨m, hm⟩, hmw⟩ = _
    rw [solveSinkBool, treePredSeq_def, treeCutBoolEquiv_apply]
    exact congrArg (xor · _) (Finset.fold_congr (op := xor) fun j _ ↦
      ih j.1.1.1 j.1.2 j.1.1.2 (pred_ne_of_outNeighborSet_eq_empty hw j.2))

/-- Mutual independence and `fairCoinBit` laws outside any sink `w` (`outNeighborSet S w = ∅`). -/
theorem iIndepFun_treePredSeq_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) {w : Fin k} (hw : outNeighborSet S w = ∅)
    {Z : T.edgeFinset → Ω → Bool} (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ e, Measurable (Z e))
    (hZ_law : ∀ e, P.map (Z e) = fairCoinBit) :
    iIndepFun (fun (u : {u : Fin k // u ≠ w}) ω ↦ treePredSeq T S (fun e ↦ Z e ω) u.1) P ∧
      ∀ u : {u : Fin k // u ≠ w},
        P.map (fun ω ↦ treePredSeq T S (fun e ↦ Z e ω) u.1) = fairCoinBit := by
  obtain ⟨hind, hlaw⟩ := iIndepFun_and_map_of_measurePreserving_pi hZ_ind hZ_meas hZ_law
    (measurePreserving_pi_of_equiv_uniform fairCoinBit_singleton
      (Fintype.card_congr (parentEdgeEquiv hT w).symm) (treePredSinkBoolEquiv hT S hw))
  simp_rw [treePredSinkBoolEquiv_apply] at hind hlaw
  exact ⟨hind, hlaw⟩

/-- Mutual independence and `fairCoinMeasure` laws outside any sink `w` of `S`. -/
theorem iIndepFun_treePredCantorSeq_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) {w : Fin k} (hw : outNeighborSet S w = ∅)
    {Z : T.edgeFinset → Ω → (ℕ → Bool)} (hZ_ind : iIndepFun Z P)
    (hZ_meas : ∀ e, Measurable (Z e)) (hZ_law : ∀ e, P.map (Z e) = fairCoinMeasure) :
    iIndepFun (fun (u : {u : Fin k // u ≠ w}) ω ↦ treePredCantorSeq T S (fun e ↦ Z e ω) u.1) P ∧
      ∀ u : {u : Fin k // u ≠ w},
        P.map (fun ω ↦ treePredCantorSeq T S (fun e ↦ Z e ω) u.1) = fairCoinMeasure := by
  have hmp := measurePreserving_cantor_pi_of_bool_equiv
    (Fintype.card_congr (parentEdgeEquiv hT w).symm) (treePredSinkBoolEquiv hT S hw)
  have hfn : (fun (z : T.edgeFinset → ℕ → Bool) (u : {u : Fin k // u ≠ w}) (n : ℕ) ↦
      treePredSinkBoolEquiv hT S hw (fun e ↦ z e n) u) =
      fun z u ↦ treePredCantorSeq T S z u.1 := by funext z u n; simp
  rw [hfn] at hmp
  exact iIndepFun_and_map_of_measurePreserving_pi hZ_ind hZ_meas hZ_law hmp

/-- The final index `⟨k - 1, _⟩` in `Fin k` (`0 < k`) has empty `outNeighborSet` for all `S`. -/
theorem outNeighborSet_last_eq_empty {k : ℕ} (hk : 0 < k)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) :
    outNeighborSet S ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = ∅ := by
  ext i
  simp only [mem_outNeighborSet, Finset.notMem_empty, iff_false, not_exists]
  intro hlt; have hi := i.2; have hval : k - 1 < i.1 := hlt; omega

/-- For `0 < k`, the final index `⟨k - 1, _⟩` always belongs to `evenOutDegSet S`. -/
theorem last_mem_evenOutDegSet {k : ℕ} (hk : 0 < k)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) :
    ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ ∈ evenOutDegSet S := by
  rw [mem_evenOutDegSet, outNeighborSet_last_eq_empty hk S]; simp

private def ltPredLastEquivNeLast {k : ℕ} (hk : 0 < k) :
    {i : Fin k // i.1 < k - 1} ≃ {u : Fin k // u ≠ ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩} where
  toFun i := ⟨i.1, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
  invFun u := ⟨u.1, by
    have := u.1.2; have : u.1.1 ≠ k - 1 := fun h ↦ u.2 (Fin.ext h); omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Unconditional unitriangular-and-cut bijection (`Lemma A.1`, Part 1)**: for any tree `T` on
`Fin k` and any `S`, `z ↦ (treePredSeq T S z i)_{i < k - 1}` is bijective. -/
noncomputable def treePredBoolEquiv {k : ℕ} {T : SimpleGraph (Fin k)} [Fintype T.edgeSet]
    (hT : T.IsTree) (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) :
    (T.edgeFinset → Bool) ≃ ({i : Fin k // i.1 < k - 1} → Bool) := by
  have hk : 0 < k := Fin.pos_iff_nonempty.mpr hT.connected.nonempty
  exact (treePredSinkBoolEquiv hT S (outNeighborSet_last_eq_empty hk S)).trans
    (Equiv.piCongrLeft' (fun _ ↦ Bool) (ltPredLastEquivNeLast hk).symm)

@[simp]
theorem treePredBoolEquiv_apply {k : ℕ} {T : SimpleGraph (Fin k)} [Fintype T.edgeSet]
    (hT : T.IsTree) (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    (z : T.edgeFinset → Bool) (i : {i : Fin k // i.1 < k - 1}) :
    treePredBoolEquiv hT S z i = treePredSeq T S z i.1 := by
  have hk : 0 < k := Fin.pos_iff_nonempty.mpr hT.connected.nonempty
  change treePredSinkBoolEquiv hT S (outNeighborSet_last_eq_empty hk S) z
    (ltPredLastEquivNeLast hk i) = _
  rw [treePredSinkBoolEquiv_apply]; rfl

/-- **Lemma A.1, Part 1 (``, `Bool` version)**: for EVERY predecessor family
`S`, the first `k - 1` variables `(treePredSeq T S · i)_{i < k - 1}` are mutually independent
`fairCoinBit` random variables. -/
theorem iIndepFun_treePredSeq_init {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    {Z : T.edgeFinset → Ω → Bool} (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ e, Measurable (Z e))
    (hZ_law : ∀ e, P.map (Z e) = fairCoinBit) :
    iIndepFun (fun (i : {i : Fin k // i.1 < k - 1}) ω ↦
        treePredSeq T S (fun e ↦ Z e ω) i.1) P ∧
      ∀ i : {i : Fin k // i.1 < k - 1},
        P.map (fun ω ↦ treePredSeq T S (fun e ↦ Z e ω) i.1) = fairCoinBit := by
  have hk : 0 < k := Fin.pos_iff_nonempty.mpr hT.connected.nonempty
  obtain ⟨hind, hlaw⟩ := iIndepFun_treePredSeq_ne hT S (outNeighborSet_last_eq_empty hk S)
    hZ_ind hZ_meas hZ_law
  exact ⟨hind.precomp (ltPredLastEquivNeLast hk).injective,
    fun i ↦ hlaw (ltPredLastEquivNeLast hk i)⟩

/-- Marginal `fairCoinBit` law of each of the first `k - 1` variables in `Lemma A.1`. -/
theorem map_treePredSeq_eq_fairCoinBit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    {Z : T.edgeFinset → Ω → Bool} (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ e, Measurable (Z e))
    (hZ_law : ∀ e, P.map (Z e) = fairCoinBit) (i : {i : Fin k // i.1 < k - 1}) :
    P.map (fun ω ↦ treePredSeq T S (fun e ↦ Z e ω) i.1) = fairCoinBit :=
  (iIndepFun_treePredSeq_init hT S hZ_ind hZ_meas hZ_law).2 i

/-- **Subset form of Lemma A.1, Part 1 (``)**: any subset `I` of the first
`k - 1` variables consists of mutually independent `fairCoinBit` random variables. -/
theorem iIndepFun_treePredSeq_subset {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    {Z : T.edgeFinset → Ω → Bool} (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ e, Measurable (Z e))
    (hZ_law : ∀ e, P.map (Z e) = fairCoinBit)
    (I : Finset {i : Fin k // i.1 < k - 1}) :
    iIndepFun (fun (i : I) ω ↦ treePredSeq T S (fun e ↦ Z e ω) i.1.1) P ∧
      ∀ i : I, P.map (fun ω ↦ treePredSeq T S (fun e ↦ Z e ω) i.1.1) = fairCoinBit := by
  obtain ⟨hind, hlaw⟩ := iIndepFun_treePredSeq_init hT S hZ_ind hZ_meas hZ_law
  exact ⟨hind.precomp Subtype.val_injective, fun i ↦ hlaw i.1⟩

/-- **Lemma A.1, Part 1 (Cantor-space `fairCoinMeasure` version)**: for EVERY predecessor family
`S`, the first `k - 1` Cantor variables are mutually independent `fairCoinMeasure` variables. -/
theorem iIndepFun_treePredCantorSeq_init {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {k : ℕ}
    {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    {Z : T.edgeFinset → Ω → (ℕ → Bool)} (hZ_ind : iIndepFun Z P)
    (hZ_meas : ∀ e, Measurable (Z e)) (hZ_law : ∀ e, P.map (Z e) = fairCoinMeasure) :
    iIndepFun (fun (i : {i : Fin k // i.1 < k - 1}) ω ↦
        treePredCantorSeq T S (fun e ↦ Z e ω) i.1) P ∧
      ∀ i : {i : Fin k // i.1 < k - 1},
        P.map (fun ω ↦ treePredCantorSeq T S (fun e ↦ Z e ω) i.1) = fairCoinMeasure := by
  have hk : 0 < k := Fin.pos_iff_nonempty.mpr hT.connected.nonempty
  obtain ⟨hind, hlaw⟩ := iIndepFun_treePredCantorSeq_ne hT S (outNeighborSet_last_eq_empty hk S)
    hZ_ind hZ_meas hZ_law
  exact ⟨hind.precomp (ltPredLastEquivNeLast hk).injective,
    fun i ↦ hlaw (ltPredLastEquivNeLast hk i)⟩

/-! ### Sharp Repaired Part 2 of Lemma A.1, Converging Forests, and Counterexample -/

/-- **Repaired Part 2(a) of Lemma A.1 (``)**: for EVERY `S` and EVERY `z`,
the XOR sum of `treePredSeq T S z` over `evenOutDegSet S` vanishes identically (`= false`). -/
theorem fold_evenOutDegSet_treePredSeq {k : ℕ} (T : SimpleGraph (Fin k)) [Fintype T.edgeSet]
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) (z : T.edgeFinset → Bool) :
    (evenOutDegSet S).fold xor false (treePredSeq T S z) = false := by
  apply boolToZMod2_injective
  rw [boolToZMod2_fold_xor]
  let x : Fin k → ZMod 2 := fun i ↦ boolToZMod2 (treePredSeq T S z i)
  have hy : ∀ i : Fin k,
      boolToZMod2 (treeEdgeBoolXor T z i) = x i + ∑ j ∈ (S i).attach, x j.1.1 := fun i ↦ by
    have hrec := congrArg boolToZMod2 (treePredSeq_def T S z i)
    rw [boolToZMod2_xor, boolToZMod2_fold_xor] at hrec
    have hc : (∑ j ∈ (S i).attach, x j.1.1) +
        ((∑ j ∈ (S i).attach, x j.1.1) + boolToZMod2 (treeEdgeBoolXor T z i)) =
        boolToZMod2 (treeEdgeBoolXor T z i) := by
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [← hrec, add_comm] at hc; exact hc.symm
  have hsum_y : ∑ i : Fin k, boolToZMod2 (treeEdgeBoolXor T z i) = 0 := by
    rw [← boolToZMod2_fold_xor, fold_univ_treeEdgeBoolXor]; rfl
  simp_rw [hy, Finset.sum_add_distrib] at hsum_y
  have hdouble : ∑ i : Fin k, ∑ j ∈ (S i).attach, x j.1.1 =
      ∑ j : Fin k, (outNeighborSet S j).card • x j := by
    have hinner : ∀ i : Fin k, ∑ j ∈ (S i).attach, x j.1.1 =
        ∑ j : Fin k, if (∃ h : j < i, ⟨j, h⟩ ∈ S i) then x j else 0 := fun i ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun j _ ↦ j.1.1)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j.1.2, j.2⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
        (fun j hj ↦ let ⟨_, hlt, hmem⟩ := Finset.mem_filter.mp hj;
          ⟨⟨⟨j, hlt⟩, hmem⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ ↦ rfl)
    simp_rw [hinner]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_filter, Finset.sum_const]; rfl
  rw [hdouble, ← Finset.sum_add_distrib] at hsum_y
  have hev_eq : evenOutDegSet S = Finset.univ.filter (fun j ↦ Even (outNeighborSet S j).card) := by
    ext j; simp
  rw [hev_eq, Finset.sum_filter]
  refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum_y
  by_cases hev : Even (outNeighborSet S j).card
  · simp only [hev, ↓reduceIte]
    rcases hev with ⟨m, hm⟩
    rw [hm, ← two_mul, mul_nsmul', CharTwo.two_nsmul, add_zero]
  · simp only [hev, ↓reduceIte]
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hev
    rw [hm, add_nsmul, one_nsmul, mul_nsmul', CharTwo.two_nsmul, zero_add,
      CharTwo.add_self_eq_zero]

/-- Cantor-space analogue of `fold_evenOutDegSet_treePredSeq`. -/
theorem cantorXorFinset_evenOutDegSet_treePredCantorSeq {k : ℕ} (T : SimpleGraph (Fin k))
    [Fintype T.edgeSet] (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    (z : T.edgeFinset → (ℕ → Bool)) :
    cantorXorFinset (evenOutDegSet S) (treePredCantorSeq T S z) = cantorZero := by
  funext n
  rw [cantorXorFinset_apply, cantorZero_apply]
  refine (Finset.fold_congr (op := xor) fun j _ ↦ treePredCantorSeq_apply T S z j n).trans ?_
  exact fold_evenOutDegSet_treePredSeq T S (fun e ↦ z e n)

/-- **Exact characterization (`Repaired Part 2(b)` of `Lemma A.1`)**: on any tree `T` over `Fin k`,
`Finset.univ.fold xor false (treePredSeq T S z) = false` holds for all `z` **if and only if**
`evenOutDegSet S = Finset.univ`. -/
theorem forall_fold_univ_treePredSeq_iff_evenOutDegSet_eq_univ {k : ℕ}
    {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) :
    (∀ z : T.edgeFinset → Bool,
      Finset.univ.fold xor false (treePredSeq T S z) = false) ↔
      evenOutDegSet S = Finset.univ := by
  refine ⟨fun hall ↦ ?_, fun hev z ↦ hev ▸ fold_evenOutDegSet_treePredSeq T S z⟩
  by_contra hne
  have hk : 0 < k := Fin.pos_iff_nonempty.mpr hT.connected.nonempty
  obtain ⟨j₀, hj₀_not⟩ : ∃ j₀ : Fin k, j₀ ∉ evenOutDegSet S := by
    by_contra h; push Not at h; exact hne (Finset.ext fun j ↦ by simp [h j])
  have hj₀_lt : j₀.1 < k - 1 := by
    have := j₀.2
    have : j₀.1 ≠ k - 1 := fun h ↦ by
      have hlast : j₀ = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := Fin.ext h
      exact hj₀_not (hlast ▸ last_mem_evenOutDegSet hk S)
    omega
  let target : {i : Fin k // i.1 < k - 1} → Bool := fun i ↦ if i.1 = j₀ then true else false
  let z : T.edgeFinset → Bool := (treePredBoolEquiv hT S).symm target
  have hz_val : ∀ i : {i : Fin k // i.1 < k - 1}, treePredSeq T S z i.1 = target i := fun i ↦ by
    rw [← treePredBoolEquiv_apply hT S z i, (treePredBoolEquiv hT S).apply_symm_apply]
  have hdiff : ∑ j ∈ Finset.univ \ evenOutDegSet S, boolToZMod2 (treePredSeq T S z j) = 0 := by
    have hsplit := Finset.sum_sdiff (s₁ := evenOutDegSet S) (s₂ := Finset.univ)
      (Finset.subset_univ _) (f := fun j ↦ boolToZMod2 (treePredSeq T S z j))
    have h1 : ∑ j ∈ evenOutDegSet S, boolToZMod2 (treePredSeq T S z j) = 0 := by
      rw [← boolToZMod2_fold_xor, fold_evenOutDegSet_treePredSeq T S z]; rfl
    have h2 : ∑ j : Fin k, boolToZMod2 (treePredSeq T S z j) = 0 := by
      rw [← boolToZMod2_fold_xor, hall z]; rfl
    rw [h1, add_zero] at hsplit; exact hsplit.trans h2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₀, hj₀_not⟩)] at hdiff
  have hj₀_one : boolToZMod2 (treePredSeq T S z j₀) = 1 := by
    have := hz_val ⟨j₀, hj₀_lt⟩; simp only [target, ↓reduceIte] at this; rw [this]; rfl
  have hrest : ∑ j ∈ (Finset.univ \ evenOutDegSet S).erase j₀,
      boolToZMod2 (treePredSeq T S z j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    obtain ⟨hj_ne, hj_mem⟩ := Finset.mem_erase.mp hj
    have hj_lt : j.1 < k - 1 := by
      have := j.2
      have : j.1 ≠ k - 1 := fun h ↦ by
        have hlast : j = ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ := Fin.ext h
        exact (Finset.mem_sdiff.mp hj_mem).2 (hlast ▸ last_mem_evenOutDegSet hk S)
      omega
    have hj_val := hz_val ⟨j, hj_lt⟩
    simp only [target, hj_ne, ↓reduceIte] at hj_val; rw [hj_val]; rfl
  rw [hj₀_one, hrest, add_zero] at hdiff
  exact absurd hdiff (by decide)

/-- **Converging-forest specialization (`Part 2(c)`)**: if roots `b ∈ B` have out-degree `0` and
non-roots `i ∉ B` have out-degree `1`, then `evenOutDegSet S = B`. -/
theorem evenOutDegSet_eq_of_convergingForest {k : ℕ}
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) (B : Finset (Fin k))
    (hB_zero : ∀ b ∈ B, (outNeighborSet S b).card = 0)
    (h_nonroot_one : ∀ i ∉ B, (outNeighborSet S i).card = 1) :
    evenOutDegSet S = B := by
  ext j; rw [mem_evenOutDegSet]
  by_cases hj : j ∈ B <;> simp [hj, hB_zero, h_nonroot_one]

/-- On a converging forest with root set `B`, the `Bool` XOR sum over `B` vanishes identically. -/
theorem fold_treePredSeq_eq_false_of_convergingForest {k : ℕ}
    (T : SimpleGraph (Fin k)) [Fintype T.edgeSet]
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) (B : Finset (Fin k))
    (hB_zero : ∀ b ∈ B, (outNeighborSet S b).card = 0)
    (h_nonroot_one : ∀ i ∉ B, (outNeighborSet S i).card = 1) (z : T.edgeFinset → Bool) :
    B.fold xor false (treePredSeq T S z) = false := by
  rw [← evenOutDegSet_eq_of_convergingForest S B hB_zero h_nonroot_one]
  exact fold_evenOutDegSet_treePredSeq T S z

/-- On a converging forest with root set `B`, the Cantor XOR sum over `B` vanishes identically. -/
theorem cantorXorFinset_treePredCantorSeq_eq_zero_of_convergingForest {k : ℕ}
    (T : SimpleGraph (Fin k)) [Fintype T.edgeSet]
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) (B : Finset (Fin k))
    (hB_zero : ∀ b ∈ B, (outNeighborSet S b).card = 0)
    (h_nonroot_one : ∀ i ∉ B, (outNeighborSet S i).card = 1) (z : T.edgeFinset → (ℕ → Bool)) :
    cantorXorFinset B (treePredCantorSeq T S z) = cantorZero := by
  rw [← evenOutDegSet_eq_of_convergingForest S B hB_zero h_nonroot_one]
  exact cantorXorFinset_evenOutDegSet_treePredCantorSeq T S z

/-- **Two-root converging-forest identity (`Bool`, Proposition 6.3 core)**: when `B = {v, w}`
(`v ≠ w`), `X_v = X_w` pointwise while `(X_u)_{u ≠ w}` are mutually independent `fairCoinBit`
random variables. -/
theorem treePredSeq_eq_of_twoRootConvergingForest {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) {v w : Fin k} (hvw : v ≠ w)
    (hB_zero : ∀ b ∈ ({v, w} : Finset (Fin k)), (outNeighborSet S b).card = 0)
    (h_nonroot_one : ∀ i ∉ ({v, w} : Finset (Fin k)), (outNeighborSet S i).card = 1)
    {Z : T.edgeFinset → Ω → Bool} (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ e, Measurable (Z e))
    (hZ_law : ∀ e, P.map (Z e) = fairCoinBit) :
    (∀ ω, treePredSeq T S (fun e ↦ Z e ω) v = treePredSeq T S (fun e ↦ Z e ω) w) ∧
      iIndepFun (fun (u : {u : Fin k // u ≠ w}) ω ↦ treePredSeq T S (fun e ↦ Z e ω) u.1) P ∧
      ∀ u : {u : Fin k // u ≠ w},
        P.map (fun ω ↦ treePredSeq T S (fun e ↦ Z e ω) u.1) = fairCoinBit := by
  refine ⟨fun ω ↦ ?_, iIndepFun_treePredSeq_ne hT S
    (Finset.card_eq_zero.mp (hB_zero w (by simp))) hZ_ind hZ_meas hZ_law⟩
  have hfold := fold_treePredSeq_eq_false_of_convergingForest T S {v, w} hB_zero h_nonroot_one
    (fun e ↦ Z e ω)
  rw [Finset.fold_insert (Finset.notMem_singleton.mpr hvw), Finset.fold_singleton,
    Bool.xor_false] at hfold
  exact bne_eq_false_iff_eq.mp hfold

/-- **Two-root converging-forest identity (Cantor space `ℕ → Bool`, Section 6.1 core)**: when
`B = {v, w}` (`v ≠ w`), `X_v = X_w` pointwise while `(X_u)_{u ≠ w}` are mutually independent
`fairCoinMeasure` random variables. -/
theorem treePredCantorSeq_eq_of_twoRootConvergingForest {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : ℕ} {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) {v w : Fin k} (hvw : v ≠ w)
    (hB_zero : ∀ b ∈ ({v, w} : Finset (Fin k)), (outNeighborSet S b).card = 0)
    (h_nonroot_one : ∀ i ∉ ({v, w} : Finset (Fin k)), (outNeighborSet S i).card = 1)
    {Z : T.edgeFinset → Ω → (ℕ → Bool)} (hZ_ind : iIndepFun Z P)
    (hZ_meas : ∀ e, Measurable (Z e)) (hZ_law : ∀ e, P.map (Z e) = fairCoinMeasure) :
    (∀ ω, treePredCantorSeq T S (fun e ↦ Z e ω) v = treePredCantorSeq T S (fun e ↦ Z e ω) w) ∧
      iIndepFun (fun (u : {u : Fin k // u ≠ w}) ω ↦
        treePredCantorSeq T S (fun e ↦ Z e ω) u.1) P ∧
      ∀ u : {u : Fin k // u ≠ w},
        P.map (fun ω ↦ treePredCantorSeq T S (fun e ↦ Z e ω) u.1) = fairCoinMeasure := by
  refine ⟨fun ω ↦ ?_, iIndepFun_treePredCantorSeq_ne hT S
    (Finset.card_eq_zero.mp (hB_zero w (by simp))) hZ_ind hZ_meas hZ_law⟩
  have hfold := cantorXorFinset_treePredCantorSeq_eq_zero_of_convergingForest T S {v, w}
    hB_zero h_nonroot_one (fun e ↦ Z e ω)
  rw [cantorXorFinset_insert (Finset.notMem_singleton.mpr hvw), cantorXorFinset_singleton] at hfold
  funext n
  have hn := congr_fun hfold n
  rw [cantorXor_apply, cantorZero_apply] at hn
  exact bne_eq_false_iff_eq.mp hn

/-- Two-vertex predecessor family `S 0 = ∅`, `S 1 = {0}` witnessing the omission in `Lemma A.1`. -/
def counterexamplePred (i : Fin 2) : Finset {j : Fin 2 // j < i} :=
  if h : (0 : Fin 2) < i then {⟨0, h⟩} else ∅

/-- Definitional formula for `counterexamplePred`. -/
theorem counterexamplePred_def (i : Fin 2) :
    counterexamplePred i = if h : (0 : Fin 2) < i then {⟨0, h⟩} else ∅ := by rfl

private lemma isTree_top_fin2 : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  refine ⟨⟨fun u v ↦ if huv : u = v then huv ▸ Reachable.refl u else Adj.reachable huv⟩, ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rw [isBridge_iff]
  have hbot : (⊤ : SimpleGraph (Fin 2)).deleteEdges {s(u, v)} = ⊥ := by
    ext a b; fin_cases a <;> fin_cases b <;> fin_cases u <;> fin_cases v <;> simp_all
  rw [hbot, reachable_bot]
  exact huv.ne

/-- **Genuine-carrier counterexample to unrepaired Part 2 of Lemma A.1 (``)**:
on `k = 2`, `T = ⊤ : SimpleGraph (Fin 2)`, `S 0 = ∅`, `S 1 = {0}`, and `P = Measure.pi (fun _ ↦
fairCoinBit)`, all hypotheses of Lemma A.1 hold, `X 0` has law `fairCoinBit`, `X 1 = false`
identically, and `P {ω | (X 0 ω ^^ X 1 ω) = false} = 2⁻¹ ≠ 1`. -/
theorem counterexample_lemma_sumtozero2 :
    let T : SimpleGraph (Fin 2) := ⊤
    let P : Measure (T.edgeFinset → Bool) := Measure.pi (fun _ ↦ fairCoinBit)
    let Z : T.edgeFinset → (T.edgeFinset → Bool) → Bool := fun e ω ↦ ω e
    let X : Fin 2 → (T.edgeFinset → Bool) → Bool :=
      fun i ω ↦ treePredSeq T counterexamplePred (fun e ↦ Z e ω) i
    T.IsTree ∧
      iIndepFun Z P ∧
      (∀ e, Measurable (Z e)) ∧
      (∀ e, P.map (Z e) = fairCoinBit) ∧
      P.map (X 0) = fairCoinBit ∧
      (∀ ω, X 1 ω = false) ∧
      P {ω | Finset.univ.fold xor false (fun i : Fin 2 ↦ X i ω) = false} = (2 : ℝ≥0∞)⁻¹ ∧
      P {ω | Finset.univ.fold xor false (fun i : Fin 2 ↦ X i ω) = false} ≠ 1 := by
  intro T P Z X
  have hT : T.IsTree := isTree_top_fin2
  have hZ_meas : ∀ e : T.edgeFinset, Measurable (Z e) := fun e ↦ measurable_pi_apply e
  have hZ_law : ∀ e : T.edgeFinset, P.map (Z e) = fairCoinBit := fun e ↦
    (measurePreserving_eval (fun _ : T.edgeFinset ↦ fairCoinBit) e).map_eq
  have hZ_ind : iIndepFun Z P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun e ↦ (hZ_meas e).aemeasurable)]
    simp_rw [hZ_law]; exact Measure.map_id
  have hX0_law : P.map (X 0) = fairCoinBit :=
    map_treePredSeq_eq_fairCoinBit hT counterexamplePred hZ_ind hZ_meas hZ_law ⟨0, by decide⟩
  have hev_eq : evenOutDegSet counterexamplePred = {1} := by
    ext i; rw [mem_evenOutDegSet]
    fin_cases i
    · have hout : outNeighborSet counterexamplePred 0 = {1} := by
        ext ℓ; rw [mem_outNeighborSet]; fin_cases ℓ <;> simp [counterexamplePred_def]
      simp [hout]
    · have hout : outNeighborSet counterexamplePred 1 = ∅ := by
        ext ℓ; rw [mem_outNeighborSet]; fin_cases ℓ <;> simp
      simp [hout]
  have hX1_zero : ∀ ω, X 1 ω = false := fun ω ↦ by
    have hfold := fold_evenOutDegSet_treePredSeq T counterexamplePred (fun e ↦ Z e ω)
    rw [hev_eq, Finset.fold_singleton, Bool.xor_false] at hfold; exact hfold
  have hsum_eq_X0 : ∀ ω, Finset.univ.fold xor false (fun i : Fin 2 ↦ X i ω) = X 0 ω := fun ω ↦ by
    rw [show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide, Finset.fold_insert (by decide),
      Finset.fold_singleton, Bool.xor_false, hX1_zero ω, Bool.xor_false]
  have hprob_half :
      P {ω | Finset.univ.fold xor false (fun i : Fin 2 ↦ X i ω) = false} = (2 : ℝ≥0∞)⁻¹ := by
    simp_rw [hsum_eq_X0]
    rw [show {ω | X 0 ω = false} = (X 0) ⁻¹' ({false} : Set Bool) from rfl,
      ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton false), hX0_law,
      fairCoinBit_singleton]
  exact ⟨hT, hZ_ind, hZ_meas, hZ_law, hX0_law, hX1_zero, hprob_half,
    hprob_half ▸ (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 1)⟩

end PredecessorSum

/-! ### 3. Signed `ZMod m` Tree-Cut Cancellation and Bijection (`Remark 6.5`) -/

section ZModTreeCut

private lemma measure_sum_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (ν : ι → Measure α) (A : Set α) : (∑ i ∈ s, ν i) A = ∑ i ∈ s, ν i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, add_apply, ih, Finset.sum_insert hi]

/-- Uniform probability measure on `ZMod m` (`[NeZero m]`), assigning mass `m⁻¹` to each state. -/
noncomputable def unifZMod (m : ℕ) [NeZero m] : Measure (ZMod m) :=
  (m : ℝ≥0∞)⁻¹ • ∑ a : ZMod m, Measure.dirac a

/-- Definitional formula for `unifZMod`. -/
theorem unifZMod_def (m : ℕ) [NeZero m] :
    unifZMod m = (m : ℝ≥0∞)⁻¹ • ∑ a : ZMod m, Measure.dirac a := by rfl

@[simp]
theorem unifZMod_singleton (m : ℕ) [NeZero m] (b : ZMod m) :
    unifZMod m {b} = (m : ℝ≥0∞)⁻¹ := by
  rw [unifZMod_def, smul_apply, measure_sum_apply]
  have hsum : (∑ a : ZMod m, Measure.dirac a {b}) = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
      Measure.dirac_apply' b (measurableSet_singleton b)]
    have hrest : ∑ a ∈ Finset.univ.erase b, Measure.dirac a {b} = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by
        rw [Measure.dirac_apply' a (measurableSet_singleton b)]; simp [(Finset.mem_erase.mp ha).1]
    rw [hrest, add_zero]
    simp
  rw [hsum, smul_eq_mul, mul_one]

/-- `unifZMod m` is a probability measure on `ZMod m` whenever `[NeZero m]`. -/
instance instIsProbabilityMeasureUnifZMod (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (unifZMod m) where
  measure_univ := by
    rw [unifZMod_def, smul_apply, measure_sum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne m)) (ENNReal.natCast_ne_top m)

/-- Unique endpoint of `e ∈ T.edgeFinset` strictly further from the root `r` in `(T, r)`. -/
noncomputable def treeEdgeChild {V : Type*} {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (e : T.edgeFinset) : {v : V // v ≠ r} :=
  (parentEdgeEquiv hT r).symm e

/-- Signed incidence coefficient in `ZMod m` for `Remark 6.5`: child receives `+1`, parent receives
`-1` within the same component (`side p = side c`) and `+1` across distinct components. -/
noncomputable def treeEdgeSign (m : ℕ) {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (side : V → Bool)
    (e : T.edgeFinset) (u : V) : ZMod m :=
  let c := (treeEdgeChild hT r e).1
  let p := hT.treeParent r c
  if u = c then 1 else if u = p then (if side p = side c then -1 else 1) else 0

/-- Definitional formula for `treeEdgeSign`. -/
theorem treeEdgeSign_def (m : ℕ) {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (side : V → Bool)
    (e : T.edgeFinset) (u : V) :
    treeEdgeSign m hT r side e u =
      let c := (treeEdgeChild hT r e).1
      let p := hT.treeParent r c
      if u = c then 1 else if u = p then (if side p = side c then -1 else 1) else 0 := by rfl

/-- `treeEdgeSign` vanishes whenever `u` is not an endpoint of `e`. -/
theorem treeEdgeSign_eq_zero_of_notMem (m : ℕ) {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (side : V → Bool)
    {e : T.edgeFinset} {u : V} (hu : u ∉ e.1) :
    treeEdgeSign m hT r side e u = 0 := by
  let c := treeEdgeChild hT r e
  have he_eq : e = parentEdge hT r c := ((parentEdgeEquiv hT r).apply_symm_apply e).symm
  have hc_ne : u ≠ c.1 := fun h ↦ hu (by rw [he_eq, h]; simp [parentEdge])
  have hp_ne : u ≠ hT.treeParent r c.1 := fun h ↦ hu (by rw [he_eq, h]; simp [parentEdge])
  simp [treeEdgeSign_def, c, hc_ne, hp_ne]

/-- Signed vertexwise `ZMod m` sum of edge variables incident to `u : V` (`Remark 6.5`). -/
noncomputable def treeEdgeZModSum (m : ℕ) {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (side : V → Bool)
    (z : T.edgeFinset → ZMod m) (u : V) : ZMod m :=
  ∑ e : T.edgeFinset, treeEdgeSign m hT r side e u * z e

/-- Definitional formula for `treeEdgeZModSum`. -/
theorem treeEdgeZModSum_def (m : ℕ) {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (side : V → Bool)
    (z : T.edgeFinset → ZMod m) (u : V) :
    treeEdgeZModSum m hT r side z u =
      ∑ e : T.edgeFinset, treeEdgeSign m hT r side e u * z e := by rfl

/-- **Signed `ZMod m` component cancellation (`Remark 6.5`)**: the total signed sums over
`{u | side u = false}` and `{u | side u = true}` coincide identically in `ZMod m`. -/
theorem sum_side_false_treeEdgeZModSum_eq_sum_side_true (m : ℕ) {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V)
    (side : V → Bool) (z : T.edgeFinset → ZMod m) :
    ∑ u ∈ Finset.univ.filter (fun u ↦ side u = false), treeEdgeZModSum m hT r side z u =
      ∑ u ∈ Finset.univ.filter (fun u ↦ side u = true), treeEdgeZModSum m hT r side z u := by
  have hweighted : ∑ u : V,
      (if side u = false then (1 : ZMod m) else -1) * treeEdgeZModSum m hT r side z u = 0 := by
    simp_rw [treeEdgeZModSum_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    let g : V → ZMod m := fun u ↦
      (if side u = false then (1 : ZMod m) else -1) * treeEdgeSign m hT r side e u
    have hpull : ∑ u : V,
        (if side u = false then (1 : ZMod m) else -1) * (treeEdgeSign m hT r side e u * z e) =
        (∑ u : V, g u) * z e := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ (mul_assoc _ _ _).symm
    rw [hpull]
    let c := (treeEdgeChild hT r e).1
    let p := hT.treeParent r c
    have hpc : p ≠ c := (hT.adj_treeParent (treeEdgeChild hT r e).2).ne
    have hpair : ∑ u : V, g u = g c + g p := by
      rw [← Finset.sum_pair hpc.symm]
      refine (Finset.sum_subset (Finset.subset_univ {c, p}) fun u _ hu ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      simp [g, treeEdgeSign_def, c, p, hu.1, hu.2]
    have hgc : g c = if side c = false then 1 else -1 := by simp [g, treeEdgeSign_def, c]
    have hgp : g p = (if side p = false then 1 else -1) * (if side p = side c then -1 else 1) := by
      simp [g, treeEdgeSign_def, c, p, hpc]
    have hzero : g c + g p = 0 := by
      rw [hgc, hgp]; cases side p <;> cases side c <;> simp
    rw [hpair, hzero, zero_mul]
  have hcompl : Finset.univ.filter (fun u : V ↦ ¬ side u = false) =
      Finset.univ.filter (fun u : V ↦ side u = true) := by ext u; cases side u <;> simp
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : V ↦ side u = false), hcompl]
    at hweighted
  have h0 : ∑ u ∈ Finset.univ.filter (fun u ↦ side u = false),
      (if side u = false then (1 : ZMod m) else -1) * treeEdgeZModSum m hT r side z u =
      ∑ u ∈ Finset.univ.filter (fun u ↦ side u = false), treeEdgeZModSum m hT r side z u :=
    Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]; simp
  have h1 : ∑ u ∈ Finset.univ.filter (fun u ↦ side u = true),
      (if side u = false then (1 : ZMod m) else -1) * treeEdgeZModSum m hT r side z u =
      -(∑ u ∈ Finset.univ.filter (fun u ↦ side u = true), treeEdgeZModSum m hT r side z u) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]; simp
  rw [h0, h1, ← sub_eq_add_neg] at hweighted
  exact sub_eq_zero.mp hweighted

/-- **Signed `ZMod m` cut-space bijection (`Remark 6.5`)**: restricting `treeEdgeZModSum` to
`{u : V // u ≠ r}` is bijective for every `[NeZero m]`. -/
theorem treeCutZModBijective (m : ℕ) [NeZero m] {V : Type*} [Finite V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (side : V → Bool) :
    Function.Bijective (fun (z : T.edgeFinset → ZMod m) (u : {u : V // u ≠ r}) ↦
      treeEdgeZModSum m hT r side z u.1) := by
  cases nonempty_fintype V
  have hcard : Fintype.card (T.edgeFinset → ZMod m) = Fintype.card ({u : V // u ≠ r} → ZMod m) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_congr (parentEdgeEquiv hT r).symm]
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun z₁ z₂ h ↦ ?_, hcard⟩
  by_contra hne
  let z : T.edgeFinset → ZMod m := fun e ↦ z₁ e - z₂ e
  have hz_ne_r : ∀ u : {u : V // u ≠ r}, treeEdgeZModSum m hT r side z u.1 = 0 := fun u ↦ by
    simp_rw [treeEdgeZModSum_def, z, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congr_fun h u)
  let act : Finset {u : V // u ≠ r} := Finset.univ.filter (fun v ↦ z (parentEdge hT r v) ≠ 0)
  have hact_ne : act.Nonempty := by
    have hex : ∃ e : T.edgeFinset, z e ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext fun e ↦ sub_eq_zero.mp (hall e))
    rcases hex with ⟨e, he⟩
    obtain ⟨v, hv⟩ := (parentEdge_bijective hT r).2 e
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv.symm ▸ he⟩⟩
  obtain ⟨v₀, hv₀_mem, hv₀_max⟩ := act.exists_max_image (fun v ↦ T.vertexLength r v.1) hact_ne
  have hval : treeEdgeZModSum m hT r side z v₀.1 = z (parentEdge hT r v₀) := by
    rw [treeEdgeZModSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ (parentEdge hT r v₀))]
    have hdiag : treeEdgeSign m hT r side (parentEdge hT r v₀) v₀.1 = 1 := by
      have hchild : treeEdgeChild hT r (parentEdge hT r v₀) = v₀ :=
        (parentEdgeEquiv hT r).symm_apply_apply v₀
      simp [treeEdgeSign_def, hchild]
    have hrest : ∑ e ∈ Finset.univ.erase (parentEdge hT r v₀),
        treeEdgeSign m hT r side e v₀.1 * z e = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      let c : {u : V // u ≠ r} := treeEdgeChild hT r e
      have hc_edge : parentEdge hT r c = e := (parentEdgeEquiv hT r).apply_symm_apply e
      have hc_ne : v₀.1 ≠ c.1 := fun hvc ↦ (Finset.mem_erase.mp he).1
        (hc_edge.symm.trans (congrArg (parentEdge hT r) (Subtype.ext hvc.symm)))
      by_cases hvp : v₀.1 = hT.treeParent r c.1
      · have hlt : T.vertexLength r v₀.1 < T.vertexLength r c.1 := by
          have hlen := hT.vertexLength_treeParent_add_one c.2; rw [← hvp] at hlen; omega
        have hze : z e = 0 := by
          have : ¬ z (parentEdge hT r c) ≠ 0 := by
            simpa [act] using fun hc_act ↦ Nat.not_lt.mpr (hv₀_max c hc_act) hlt
          exact hc_edge ▸ not_not.mp this
        rw [hze, mul_zero]
      · simp [treeEdgeSign_def, c, hc_ne, hvp]
    rw [hdiag, one_mul, hrest, add_zero]
  exact (Finset.mem_filter.mp hv₀_mem).2 (hval.symm.trans (hz_ne_r v₀))

/-- Bundled signed `ZMod m` cut-space equivalence
`(T.edgeFinset → ZMod m) ≃ ({u : V // u ≠ r} → ZMod m)`. -/
noncomputable def treeCutZModEquiv (m : ℕ) [NeZero m] {V : Type*} [Finite V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (side : V → Bool) :
    (T.edgeFinset → ZMod m) ≃ ({u : V // u ≠ r} → ZMod m) :=
  Equiv.ofBijective _ (treeCutZModBijective m hT r side)

@[simp]
theorem treeCutZModEquiv_apply (m : ℕ) [NeZero m] {V : Type*} [Finite V] [DecidableEq V]
    {T : SimpleGraph V} [Fintype T.edgeSet] (hT : T.IsTree) (r : V) (side : V → Bool)
    (z : T.edgeFinset → ZMod m) (u : {u : V // u ≠ r}) :
    treeCutZModEquiv m hT r side z u = treeEdgeZModSum m hT r side z u.1 := by rfl

/-- Recursive `ZMod m` predecessor-and-signed-tree-edge sequence (`Remark 6.5`). -/
noncomputable def treePredZModSeq (m : ℕ) {k : ℕ} {T : SimpleGraph (Fin k)} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : Fin k) (side : Fin k → Bool)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    (z : T.edgeFinset → ZMod m) (i : Fin k) : ZMod m :=
  (∑ j ∈ (S i).attach, treePredZModSeq m hT r side S z j.1.1) + treeEdgeZModSum m hT r side z i
termination_by i.1
decreasing_by exact j.1.2

/-- Recursive equation for `treePredZModSeq`. -/
theorem treePredZModSeq_def (m : ℕ) {k : ℕ} {T : SimpleGraph (Fin k)} [Fintype T.edgeSet]
    (hT : T.IsTree) (r : Fin k) (side : Fin k → Bool)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    (z : T.edgeFinset → ZMod m) (i : Fin k) :
    treePredZModSeq m hT r side S z i =
      (∑ j ∈ (S i).attach, treePredZModSeq m hT r side S z j.1.1) +
        treeEdgeZModSum m hT r side z i := by rw [treePredZModSeq]

private def solveSinkZMod (m : ℕ) {k : ℕ} (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    {w : Fin k} (hw : outNeighborSet S w = ∅)
    (y : {u : Fin k // u ≠ w} → ZMod m) (u : {u : Fin k // u ≠ w}) : ZMod m :=
  (∑ j ∈ (S u.1).attach,
    solveSinkZMod m S hw y ⟨j.1.1, pred_ne_of_outNeighborSet_eq_empty hw j.2⟩) + y u
termination_by u.1.1
decreasing_by exact j.1.2

private def unitriangularSinkZModEquiv (m : ℕ) {k : ℕ}
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    {w : Fin k} (hw : outNeighborSet S w = ∅) :
    ({u : Fin k // u ≠ w} → ZMod m) ≃ ({u : Fin k // u ≠ w} → ZMod m) where
  toFun := solveSinkZMod m S hw
  invFun x u := x u - ∑ j ∈ (S u.1).attach,
    x ⟨j.1.1, pred_ne_of_outNeighborSet_eq_empty hw j.2⟩
  left_inv y := by
    funext u; dsimp only
    conv_lhs => arg 1; rw [solveSinkZMod]
    exact add_sub_cancel_left _ _
  right_inv x := by
    let y : {u : Fin k // u ≠ w} → ZMod m := fun u ↦ x u - ∑ j ∈ (S u.1).attach,
      x ⟨j.1.1, pred_ne_of_outNeighborSet_eq_empty hw j.2⟩
    funext ⟨⟨n, hn⟩, hnw⟩
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      dsimp only
      conv_lhs => rw [solveSinkZMod]
      rw [Finset.sum_congr rfl (fun j _ ↦ ih j.1.1.1 j.1.2 j.1.1.2
        (pred_ne_of_outNeighborSet_eq_empty hw j.2))]
      exact add_sub_cancel _ _

/-- Bundled `ZMod m` bijection `(T.edgeFinset → ZMod m) ≃ ({u : Fin k // u ≠ w} → ZMod m)` at any
sink `w` of `S` (`Remark 6.5`). -/
noncomputable def treePredZModSinkEquiv (m : ℕ) [NeZero m] {k : ℕ}
    {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree) (side : Fin k → Bool)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) {w : Fin k} (hw : outNeighborSet S w = ∅) :
    (T.edgeFinset → ZMod m) ≃ ({u : Fin k // u ≠ w} → ZMod m) :=
  (treeCutZModEquiv m hT w side).trans (unitriangularSinkZModEquiv m S hw)

@[simp]
theorem treePredZModSinkEquiv_apply (m : ℕ) [NeZero m] {k : ℕ}
    {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree) (side : Fin k → Bool)
    (S : ∀ i : Fin k, Finset {j : Fin k // j < i}) {w : Fin k} (hw : outNeighborSet S w = ∅)
    (z : T.edgeFinset → ZMod m) (u : {u : Fin k // u ≠ w}) :
    treePredZModSinkEquiv m hT side S hw z u = treePredZModSeq m hT w side S z u.1 := by
  rcases u with ⟨⟨n, hn⟩, hnw⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    change solveSinkZMod m S hw (treeCutZModEquiv m hT w side z) ⟨⟨n, hn⟩, hnw⟩ = _
    rw [solveSinkZMod, treePredZModSeq_def, treeCutZModEquiv_apply]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦
      ih j.1.1.1 j.1.2 j.1.1.2 (pred_ne_of_outNeighborSet_eq_empty hw j.2))

/-- **Uniform `ZMod m` independence under signed tree-cut and predecessor sums (`Remark 6.5`)**:
for any `[NeZero m]` and sink `w`, i.i.d. `unifZMod m` edge variables yield mutually independent
`unifZMod m` variables `(treePredZModSeq m hT w side S · u)_{u ≠ w}`. -/
theorem iIndepFun_treePredZModSeq_ne {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (m : ℕ) [NeZero m] {k : ℕ} {T : SimpleGraph (Fin k)} [Fintype T.edgeSet]
    (hT : T.IsTree) (side : Fin k → Bool) (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    {w : Fin k} (hw : outNeighborSet S w = ∅)
    {Z : T.edgeFinset → Ω → ZMod m} (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ e, Measurable (Z e))
    (hZ_law : ∀ e, P.map (Z e) = unifZMod m) :
    iIndepFun (fun (u : {u : Fin k // u ≠ w}) ω ↦
        treePredZModSeq m hT w side S (fun e ↦ Z e ω) u.1) P ∧
      ∀ u : {u : Fin k // u ≠ w},
        P.map (fun ω ↦ treePredZModSeq m hT w side S (fun e ↦ Z e ω) u.1) = unifZMod m := by
  obtain ⟨hind, hlaw⟩ := iIndepFun_and_map_of_measurePreserving_pi hZ_ind hZ_meas hZ_law
    (measurePreserving_pi_of_equiv_uniform (unifZMod_singleton m)
      (Fintype.card_congr (parentEdgeEquiv hT w).symm) (treePredZModSinkEquiv m hT side S hw))
  simp_rw [treePredZModSinkEquiv_apply] at hind hlaw
  exact ⟨hind, hlaw⟩

private lemma component_sum_treeEdgeZModSum_eq_root (m : ℕ) {k : ℕ}
    {T : SimpleGraph (Fin k)} [Fintype T.edgeSet] (hT : T.IsTree) (r : Fin k)
    (side : Fin k → Bool) (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    (h_side_edge : ∀ (i : Fin k) (j : {j : Fin k // j < i}), j ∈ S i → side j.1 = side i)
    (b : Bool) (root_b : Fin k) (hroot_side : side root_b = b)
    (hroot_zero : (outNeighborSet S root_b).card = 0)
    (hnonroot_one : ∀ j : Fin k, side j = b → j ≠ root_b → (outNeighborSet S j).card = 1)
    (z : T.edgeFinset → ZMod m) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ side i = b), treeEdgeZModSum m hT r side z i =
      treePredZModSeq m hT r side S z root_b := by
  let x : Fin k → ZMod m := treePredZModSeq m hT r side S z
  let A : Finset (Fin k) := Finset.univ.filter (fun i ↦ side i = b)
  have hy : ∀ i : Fin k, treeEdgeZModSum m hT r side z i =
      x i - ∑ j ∈ (S i).attach, x j.1.1 := fun i ↦
    eq_sub_of_add_eq' (treePredZModSeq_def m hT r side S z i).symm
  simp_rw [hy]; rw [Finset.sum_sub_distrib]
  have hdouble : ∑ i ∈ A, ∑ j ∈ (S i).attach, x j.1.1 =
      ∑ j ∈ A, (outNeighborSet S j).card • x j := by
    have hinner : ∀ i ∈ A, ∑ j ∈ (S i).attach, x j.1.1 =
        ∑ j ∈ A, if (∃ h : j < i, ⟨j, h⟩ ∈ S i) then x j else 0 := fun i hi ↦ by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_bij (fun j _ ↦ j.1.1)
        (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (h_side_edge i j.1 j.2).trans (Finset.mem_filter.mp hi).2⟩, ⟨j.1.2, j.2⟩⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h))
        (fun j hj ↦ let ⟨_, hlt, hmem⟩ := Finset.mem_filter.mp hj;
          ⟨⟨⟨j, hlt⟩, hmem⟩, Finset.mem_attach _ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const]
    have hout_eq : A.filter (fun i ↦ ∃ h : j < i, ⟨j, h⟩ ∈ S i) = outNeighborSet S j := by
      ext i; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, mem_outNeighborSet]
      exact ⟨fun h ↦ h.2, fun ⟨hlt, hmem⟩ ↦
        ⟨(h_side_edge i ⟨j, hlt⟩ hmem).symm.trans (Finset.mem_filter.mp hj).2, ⟨hlt, hmem⟩⟩⟩
    rw [hout_eq]
  have hroot_mem : root_b ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hroot_side⟩
  change ∑ i ∈ A, x i - ∑ i ∈ A, ∑ j ∈ (S i).attach, x j.1.1 = x root_b
  rw [hdouble, ← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hroot_mem,
    hroot_zero, zero_nsmul, sub_zero]
  have hrest : ∑ j ∈ A.erase root_b, (x j - (outNeighborSet S j).card • x j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      obtain ⟨hj_ne, hj_A⟩ := Finset.mem_erase.mp hj
      rw [hnonroot_one j (Finset.mem_filter.mp hj_A).2 hj_ne, one_nsmul, sub_self]
  rw [hrest, add_zero]

/-- **Two-root `ZMod m` converging-forest theorem (`Remark 6.5`)**: when `B = {v, w}` with
`side v = false`, `side w = true`, directed edges preserving `side`, out-degree `0` on `{v, w}`,
and out-degree `1` outside `{v, w}`, `X_v = X_w` deterministically in `ZMod m` while
`(X_u)_{u ≠ w}` are mutually independent `unifZMod m` random variables. -/
theorem treePredZModSeq_eq_of_twoRootConvergingForest {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (m : ℕ) [NeZero m] {k : ℕ} {T : SimpleGraph (Fin k)} [Fintype T.edgeSet]
    (hT : T.IsTree) (side : Fin k → Bool) (S : ∀ i : Fin k, Finset {j : Fin k // j < i})
    {v w : Fin k} (hv_side : side v = false) (hw_side : side w = true)
    (h_side_edge : ∀ (i : Fin k) (j : {j : Fin k // j < i}), j ∈ S i → side j.1 = side i)
    (hB_zero : ∀ b ∈ ({v, w} : Finset (Fin k)), (outNeighborSet S b).card = 0)
    (h_nonroot_one : ∀ i ∉ ({v, w} : Finset (Fin k)), (outNeighborSet S i).card = 1)
    {Z : T.edgeFinset → Ω → ZMod m} (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ e, Measurable (Z e))
    (hZ_law : ∀ e, P.map (Z e) = unifZMod m) :
    (∀ ω, treePredZModSeq m hT w side S (fun e ↦ Z e ω) v =
        treePredZModSeq m hT w side S (fun e ↦ Z e ω) w) ∧
      iIndepFun (fun (u : {u : Fin k // u ≠ w}) ω ↦
        treePredZModSeq m hT w side S (fun e ↦ Z e ω) u.1) P ∧
      ∀ u : {u : Fin k // u ≠ w},
        P.map (fun ω ↦ treePredZModSeq m hT w side S (fun e ↦ Z e ω) u.1) = unifZMod m := by
  refine ⟨fun ω ↦ ?_, iIndepFun_treePredZModSeq_ne m hT side S
    (Finset.card_eq_zero.mp (hB_zero w (by simp))) hZ_ind hZ_meas hZ_law⟩
  have hv_eq := component_sum_treeEdgeZModSum_eq_root m hT w side S h_side_edge false v hv_side
    (hB_zero v (by simp))
    (fun j hj hjv ↦ h_nonroot_one j (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hjv, fun hjw ↦ by rw [hjw, hw_side] at hj; exact Bool.noConfusion hj⟩))
    (fun e ↦ Z e ω)
  have hw_eq := component_sum_treeEdgeZModSum_eq_root m hT w side S h_side_edge true w hw_side
    (hB_zero w (by simp))
    (fun j hj hjw ↦ h_nonroot_one j (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun hjv ↦ by rw [hjv, hv_side] at hj; exact Bool.noConfusion hj, hjw⟩))
    (fun e ↦ Z e ω)
  exact hv_eq.symm.trans ((sum_side_false_treeEdgeZModSum_eq_sum_side_true m hT w side
    (fun e ↦ Z e ω)).trans hw_eq)

end ZModTreeCut

end Papers.arxiv_2106_07523
