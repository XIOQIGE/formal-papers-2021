module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Berghout, Evgeny Verbitskiy, "On
   regularity of functions of Markov chains", arXiv:2101.00608,
   https://arxiv.org/abs/2101.00608, DOI: https://doi.org/10.1016/j.spa.2020.12.006. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.SlidingBlock
public import PaperLib.Dynamics.SymbolicDynamics.TopologicalMarkov
public import Papers.arxiv_2101_00608.GMeasure
public import Papers.arxiv_2101_00608.Lumpability

import TauCeti.Probability.Kernel.Matrix.Invariance
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Higher-Block Presentation and 1-Block Factor Reduction of Markov Shifts

This module formalizes §1.2, Remark `\label{remhigher}` (`main.tex`, lines 188–196) of S. Berghout
and E. Verbitskiy, *On regularity of functions of Markov chains*
(`main.tex`).

1. **Higher-block words & transition relations**: `Dynamics.HigherBlockWord`,
   `Dynamics.higherBlockRel`, `Dynamics.higherBlockAdj`, and
   `Dynamics.higherBlockAdj_iff_higherBlockRel_of_pos`.
2. **Higher-block Markov chain**: `Dynamics.higherBlockTransition`,
   `Dynamics.higherBlockTransition_supportRel`, `Dynamics.higherBlockStationaryPMF`,
   `Dynamics.invariant_higherBlockStationaryPMF`,
   `Dynamics.nonempty_higherBlockWord`,
   `Dynamics.IsIrreducible.higherBlockTransition`, and
   `Dynamics.higherBlockStationaryPMF_eq_stationaryPMF`.
3. **Topological & measure-preserving conjugacies**: `Dynamics.higherBlockMarkovHomeomorph`,
   `Dynamics.higherBlockSubshiftEquiv`, `Dynamics.higherBlockSubshiftEquiv_higherBlockHomeomorph`,
   `Dynamics.higherBlockMarkovChainHomeomorph`,
   `Dynamics.sftMarkovMeasure_higherBlockTransition_eq_map`,
   `Dynamics.measurePreserving_higherBlockMarkovChainHomeomorph`, and
   `Dynamics.measurePreserving_higherBlockMarkovHomeomorph`.
4. **Curtis–Hedlund–Lyndon 1-block reduction**:
   `Dynamics.exists_oneSidedFactorMap_comp_higherBlockMarkovHomeomorph`,
   `Dynamics.map_eq_map_oneSidedFactorMap_higherBlockTransition`, and
   `Dynamics.map_eq_map_oneSidedFactorMap_higherBlockTransition_stationaryPMF`.

## Source correspondence

- `§1.2`, Remark `\label{remhigher}` (`main.tex`, lines 188–196): passage from a continuous
  shift-equivariant map $\pi : \Omega \to \widetilde{\Omega}$ between one-sided SFTs to a
  $1$-block factor map $\pi^{[k]} : \Omega^{[k]} \to \widetilde{\Omega}$ on the higher-block
  representation, together with the induced higher-block Markov transition matrix, stationary
  distribution, and measure-preserving conjugacy $\mu^{[k]}$.

## Formalization notes

None.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic

namespace Dynamics

/-! ### 1. Higher-Block Alphabet, Overlap Compatibility, and Adjacency -/

section HigherBlockWords

/-- An admissible `(k + 1)`-block `w : Fin (k + 1) → A` for the transition relation `T`. -/
@[ext]
structure HigherBlockWord {A : Type*} (T : A → A → Prop) (k : ℕ) where
  /-- The underlying `(k + 1)`-letter word. -/
  val : Fin (k + 1) → A
  /-- Admissibility under `T` at every consecutive step. -/
  property : IsMarkovWord T val

theorem HigherBlockWord.val_injective {A : Type*} {T : A → A → Prop} {k : ℕ} :
    Function.Injective (HigherBlockWord.val (T := T) (k := k)) :=
  fun _ _ h ↦ HigherBlockWord.ext h

/-- Equivalence between `HigherBlockWord T k` and `{w : Fin (k + 1) → A // IsMarkovWord T w}`. -/
@[expose]
def HigherBlockWord.equivSubtype {A : Type*} (T : A → A → Prop) (k : ℕ) :
    HigherBlockWord T k ≃ {w : Fin (k + 1) → A // IsMarkovWord T w} where
  toFun u := ⟨u.val, u.property⟩
  invFun u := ⟨u.1, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem HigherBlockWord.equivSubtype_apply {A : Type*} (T : A → A → Prop) (k : ℕ)
    (u : HigherBlockWord T k) : (HigherBlockWord.equivSubtype T k u).1 = u.val := rfl

@[simp, grind =]
theorem HigherBlockWord.equivSubtype_symm_apply {A : Type*} (T : A → A → Prop) (k : ℕ)
    (u : {w : Fin (k + 1) → A // IsMarkovWord T w}) :
    ((HigherBlockWord.equivSubtype T k).symm u).val = u.1 := rfl

instance instDecidableEqHigherBlockWord {A : Type*} [DecidableEq A]
    (T : A → A → Prop) (k : ℕ) : DecidableEq (HigherBlockWord T k) := fun u v ↦
  if h : u.val = v.val then isTrue (HigherBlockWord.ext h)
  else isFalse fun e ↦ h (congrArg HigherBlockWord.val e)

noncomputable instance instFintypeHigherBlockWord {A : Type*} [Finite A]
    (T : A → A → Prop) (k : ℕ) : Fintype (HigherBlockWord T k) :=
  have : Finite (HigherBlockWord T k) :=
    Finite.of_injective HigherBlockWord.val HigherBlockWord.val_injective
  Fintype.ofFinite _

instance instCountableHigherBlockWord {A : Type*} [Countable A]
    (T : A → A → Prop) (k : ℕ) : Countable (HigherBlockWord T k) :=
  HigherBlockWord.val_injective.countable

instance instTopologicalSpaceHigherBlockWord {A : Type*} [TopologicalSpace A]
    (T : A → A → Prop) (k : ℕ) : TopologicalSpace (HigherBlockWord T k) :=
  TopologicalSpace.induced HigherBlockWord.val inferInstance

theorem isInducing_higherBlockWord_val {A : Type*} [TopologicalSpace A]
    (T : A → A → Prop) (k : ℕ) : IsInducing (HigherBlockWord.val (T := T) (k := k)) := ⟨rfl⟩

@[fun_prop]
theorem continuous_higherBlockWord_val {A : Type*} [TopologicalSpace A]
    (T : A → A → Prop) (k : ℕ) : Continuous (HigherBlockWord.val (T := T) (k := k)) :=
  (isInducing_higherBlockWord_val T k).continuous

instance instDiscreteTopologyHigherBlockWord {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    (T : A → A → Prop) (k : ℕ) : DiscreteTopology (HigherBlockWord T k) :=
  IsEmbedding.discreteTopology
    ⟨isInducing_higherBlockWord_val T k, HigherBlockWord.val_injective⟩

instance instMeasurableSpaceHigherBlockWord {A : Type*} [MeasurableSpace A]
    (T : A → A → Prop) (k : ℕ) : MeasurableSpace (HigherBlockWord T k) :=
  MeasurableSpace.comap HigherBlockWord.val inferInstance

@[fun_prop]
theorem measurable_higherBlockWord_val {A : Type*} [MeasurableSpace A]
    (T : A → A → Prop) (k : ℕ) : Measurable (HigherBlockWord.val (T := T) (k := k)) :=
  comap_measurable _

theorem measurable_higherBlockWord_mk {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    {T : A → A → Prop} {k : ℕ} {f : X → Fin (k + 1) → A}
    (hf : Measurable f) (hprop : ∀ x, IsMarkovWord T (f x)) :
    Measurable fun x ↦ HigherBlockWord.mk (f x) (hprop x) :=
  measurable_iff_comap_le.mpr <| by
    change MeasurableSpace.comap (fun x ↦ HigherBlockWord.mk (f x) (hprop x))
      (MeasurableSpace.comap HigherBlockWord.val inferInstance) ≤ _
    rw [MeasurableSpace.comap_comp]; exact measurable_iff_comap_le.mp hf

instance instMeasurableSingletonClassHigherBlockWord {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] (T : A → A → Prop) (k : ℕ) :
    MeasurableSingletonClass (HigherBlockWord T k) where
  measurableSet_singleton u := by
    have hpre : HigherBlockWord.val ⁻¹' ({u.val} : Set (Fin (k + 1) → A)) = {u} := by
      ext v; simp [HigherBlockWord.ext_iff]
    exact hpre ▸ (measurableSet_singleton u.val).preimage (measurable_higherBlockWord_val T k)

instance instBorelSpaceHigherBlockWord {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (T : A → A → Prop) (k : ℕ) : BorelSpace (HigherBlockWord T k) :=
  ⟨MeasurableSpace.ext fun s ↦
    ⟨fun _ ↦ MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s), fun _ ↦ by
      rw [← Set.biUnion_of_singleton s]
      exact MeasurableSet.biUnion s.to_countable fun u _ ↦ measurableSet_singleton u⟩⟩

end HigherBlockWords

section HigherBlockRelations

variable {A : Type*} (T : A → A → Prop)

/-- Overlap compatibility between `(k + 1)`-blocks `u` and `v`:
`u (j + 1) = v j` for all `j : Fin k`. -/
def higherBlockRel (k : ℕ) (u v : HigherBlockWord T k) : Prop :=
  ∀ j : Fin k, u.1 j.succ = v.1 j.castSucc

theorem higherBlockRel_def (k : ℕ) (u v : HigherBlockWord T k) :
    higherBlockRel T k u v = ∀ j : Fin k, u.1 j.succ = v.1 j.castSucc := by rfl

@[simp, grind =]
theorem higherBlockRel_iff {k : ℕ} {u v : HigherBlockWord T k} :
    higherBlockRel T k u v ↔ ∀ j : Fin k, u.1 j.succ = v.1 j.castSucc := by rfl

theorem higherBlockRel_zero (u v : HigherBlockWord T 0) : higherBlockRel T 0 u v :=
  fun j ↦ Fin.elim0 j

/-- Higher-block transition relation on `HigherBlockWord T k`: overlap compatibility together
with `T (u_k) (v_k)` (redundant for `k ≥ 1`, essential for `k = 0`). -/
def higherBlockAdj (k : ℕ) (u v : HigherBlockWord T k) : Prop :=
  higherBlockRel T k u v ∧ T (u.1 (Fin.last k)) (v.1 (Fin.last k))

theorem higherBlockAdj_def (k : ℕ) (u v : HigherBlockWord T k) :
    higherBlockAdj T k u v =
      (higherBlockRel T k u v ∧ T (u.1 (Fin.last k)) (v.1 (Fin.last k))) := by rfl

@[simp, grind =]
theorem higherBlockAdj_iff {k : ℕ} {u v : HigherBlockWord T k} :
    higherBlockAdj T k u v ↔
      higherBlockRel T k u v ∧ T (u.1 (Fin.last k)) (v.1 (Fin.last k)) := by rfl

theorem higherBlockAdj_zero_iff {u v : HigherBlockWord T 0} :
    higherBlockAdj T 0 u v ↔ T (u.1 0) (v.1 0) := by simp [higherBlockAdj_iff]

/-- For `k ≥ 1` (`0 < k`), overlap compatibility `higherBlockRel T k u v` automatically
implies `T (u_k, v_k)` since `u_k = v_{k-1}` and `v` is `T`-admissible. -/
theorem higherBlockAdj_iff_higherBlockRel_of_pos {k : ℕ} (hk : 0 < k)
    {u v : HigherBlockWord T k} : higherBlockAdj T k u v ↔ higherBlockRel T k u v := by
  refine ⟨fun h ↦ h.1, fun hrel ↦ ⟨hrel, ?_⟩⟩
  let j₀ : Fin k := ⟨k - 1, Nat.sub_lt hk one_pos⟩
  have hlast : j₀.succ = Fin.last k := Fin.ext (by dsimp [j₀]; omega)
  rw [show u.1 (Fin.last k) = v.1 j₀.castSucc from hlast ▸ hrel j₀, ← hlast]; exact v.2 j₀

end HigherBlockRelations

/-! ### 2. Higher-Block Markov Chain, Stationary PMF, and Irreducibility -/

section HigherBlockMarkovChain

variable {A : Type*}

private def snocHigherBlock {T : A → A → Prop} {k : ℕ} (u : HigherBlockWord T k)
    {b : A} (hb : T (u.1 (Fin.last k)) b) : HigherBlockWord T k where
  val := Fin.snoc (Fin.tail u.1) b
  property j := by
    by_cases hj : j.1 + 1 < k
    · rw [Fin.snoc_castSucc, show j.succ = (⟨j.1 + 1, hj⟩ : Fin k).castSucc from rfl,
        Fin.snoc_castSucc]
      exact u.2 ⟨j.1 + 1, hj⟩
    · have hj_last : j.succ = Fin.last k := Fin.ext (by dsimp; omega)
      rw [Fin.snoc_castSucc, hj_last, Fin.snoc_last]; change T (u.1 j.succ) b; rwa [hj_last]

private lemma snocHigherBlock_last {T : A → A → Prop} {k : ℕ} (u : HigherBlockWord T k)
    {b : A} (hb : T (u.1 (Fin.last k)) b) : (snocHigherBlock u hb).1 (Fin.last k) = b := by
  dsimp [snocHigherBlock]; exact Fin.snoc_last _ _

private lemma higherBlockRel_snocHigherBlock {T : A → A → Prop} {k : ℕ}
    (u : HigherBlockWord T k) {b : A} (hb : T (u.1 (Fin.last k)) b) :
    higherBlockRel T k u (snocHigherBlock u hb) := fun j ↦ by
  dsimp [snocHigherBlock]; rw [Fin.snoc_castSucc]; rfl

private lemma sum_higherBlockWord_eq_sum_filter_adj {R : Type*} [AddCommMonoid R]
    [Fintype A] {T : A → A → Prop} {k : ℕ} (u : HigherBlockWord T k)
    (f : HigherBlockWord T k → R) (g : A → R)
    (hf0 : ∀ v, ¬ higherBlockAdj T k u v → f v = 0)
    (hg_eq : ∀ v, higherBlockAdj T k u v → f v = g (v.1 (Fin.last k)))
    (hg0 : ∀ b, ¬ T (u.1 (Fin.last k)) b → g b = 0) :
    ∑ v : HigherBlockWord T k, f v = ∑ b : A, g b := by
  classical
  rw [← Finset.sum_filter_of_ne (p := fun v ↦ higherBlockAdj T k u v)
      fun v _ hv ↦ not_not.mp fun hn ↦ hv (hf0 v hn),
    ← Finset.sum_filter_of_ne (p := fun b ↦ T (u.1 (Fin.last k)) b)
      fun b _ hb ↦ not_not.mp fun hn ↦ hb (hg0 b hn)]
  refine Finset.sum_bij (fun v _ ↦ v.1 (Fin.last k))
    (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩)
    (fun v₁ hv₁ v₂ hv₂ heq ↦ HigherBlockWord.ext <| funext <| Fin.lastCases heq fun j ↦
      ((Finset.mem_filter.mp hv₁).2.1 j).symm.trans ((Finset.mem_filter.mp hv₂).2.1 j))
    (fun b hb ↦ have hTb : T (u.1 (Fin.last k)) b := (Finset.mem_filter.mp hb).2
      ⟨snocHigherBlock u hTb, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        higherBlockRel_snocHigherBlock u hTb, (snocHigherBlock_last u hTb).symm ▸ hTb⟩,
        snocHigherBlock_last u hTb⟩)
    fun v hv ↦ hg_eq v (Finset.mem_filter.mp hv).2

section HigherBlockTransition
variable [Fintype A] [DecidableEq A]

/-- The **higher-block transition matrix** $P^{[k]}$ on `HigherBlockWord P.val.supportRel k`,
with entries `P (u_k, v_k)` when `u` and `v` overlap (`higherBlockRel`) and `0` otherwise. -/
noncomputable def higherBlockTransition (P : _root_.Matrix.rowStochastic ℝ≥0 A) (k : ℕ) :
    _root_.Matrix.rowStochastic ℝ≥0 (HigherBlockWord P.val.supportRel k) := by
  classical
  refine ⟨_root_.Matrix.of fun u v ↦
    if higherBlockRel P.val.supportRel k u v then
      P.val (u.1 (Fin.last k)) (v.1 (Fin.last k))
    else 0, _root_.Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun u ↦ ?_⟩⟩
  simp only [_root_.Matrix.of_apply]
  rw [sum_higherBlockWord_eq_sum_filter_adj u _ (fun b ↦ P.val (u.1 (Fin.last k)) b)
    (fun v hv ↦ by
      split_ifs with hrel
      · exact not_ne_iff.mp (by simpa [_root_.Matrix.supportRel_iff] using fun hs ↦ hv ⟨hrel, hs⟩)
      · rfl)
    (fun v hv ↦ ite_eq_left_iff.mpr fun h ↦ absurd hv.1 h)
    fun b hb ↦ not_ne_iff.mp (by simpa [_root_.Matrix.supportRel_iff] using hb)]
  exact _root_.Matrix.sum_row_of_mem_rowStochastic P.property _

theorem higherBlockTransition_def (P : _root_.Matrix.rowStochastic ℝ≥0 A) (k : ℕ) :
    (higherBlockTransition P k).val = _root_.Matrix.of fun u v ↦
      @ite ℝ≥0 (higherBlockRel P.val.supportRel k u v) (Classical.propDecidable _)
        (P.val (u.1 (Fin.last k)) (v.1 (Fin.last k))) 0 := by rfl

@[simp, grind =]
theorem higherBlockTransition_val_apply (P : _root_.Matrix.rowStochastic ℝ≥0 A) (k : ℕ)
    (u v : HigherBlockWord P.val.supportRel k)
    [Decidable (higherBlockRel P.val.supportRel k u v)] :
    (higherBlockTransition P k).val u v =
      if higherBlockRel P.val.supportRel k u v then
        P.val (u.1 (Fin.last k)) (v.1 (Fin.last k))
      else 0 := by
  rw [higherBlockTransition_def, _root_.Matrix.of_apply]
  split_ifs <;> rfl

theorem higherBlockTransition_val_apply_of (P : _root_.Matrix.rowStochastic ℝ≥0 A) {k : ℕ}
    {u v : HigherBlockWord P.val.supportRel k} (h : higherBlockRel P.val.supportRel k u v) :
    (higherBlockTransition P k).val u v = P.val (u.1 (Fin.last k)) (v.1 (Fin.last k)) := by
  classical
  rw [higherBlockTransition_val_apply]; split_ifs; rfl

theorem higherBlockTransition_val_apply_of_not (P : _root_.Matrix.rowStochastic ℝ≥0 A) {k : ℕ}
    {u v : HigherBlockWord P.val.supportRel k} (h : ¬ higherBlockRel P.val.supportRel k u v) :
    (higherBlockTransition P k).val u v = 0 := by
  classical
  rw [higherBlockTransition_val_apply]; split_ifs; rfl

@[simp]
theorem higherBlockTransition_supportRel (P : _root_.Matrix.rowStochastic ℝ≥0 A) (k : ℕ) :
    (higherBlockTransition P k).val.supportRel = higherBlockAdj P.val.supportRel k := by
  classical
  ext u v
  rw [_root_.Matrix.supportRel_iff, higherBlockAdj_iff, higherBlockTransition_val_apply]
  split_ifs with hrel
  · simp only [_root_.Matrix.supportRel_iff, hrel, true_and]
  · simp only [hrel, false_and, ne_eq, not_true_eq_false]

end HigherBlockTransition

section HigherBlockWordSuccHelpers

private def snocWord {A : Type*} {T : A → A → Prop} {k : ℕ} (u : HigherBlockWord T k) {b : A}
    (hb : T (u.1 (Fin.last k)) b) : HigherBlockWord T (k + 1) where
  val := Fin.snoc u.1 b
  property := Fin.lastCases
    (by rw [Fin.snoc_castSucc, show (Fin.last k).succ = Fin.last (k + 1) from rfl, Fin.snoc_last]
        exact hb)
    fun j₀ ↦ by
      rw [Fin.snoc_castSucc, show j₀.castSucc.succ = j₀.succ.castSucc from rfl, Fin.snoc_castSucc]
      exact u.2 j₀

private def initWord {A : Type*} {T : A → A → Prop} {k : ℕ} (w : HigherBlockWord T (k + 1)) :
    HigherBlockWord T k where
  val := Fin.init w.1
  property j := w.2 j.castSucc

private def higherBlockWordSuccEquiv {A : Type*} (T : A → A → Prop) (k : ℕ) :
    HigherBlockWord T (k + 1) ≃
      Σ u : HigherBlockWord T k, {b : A // T (u.1 (Fin.last k)) b} where
  toFun w := ⟨initWord w, ⟨w.1 (Fin.last (k + 1)), w.2 (Fin.last k)⟩⟩
  invFun p := snocWord p.1 p.2.2
  left_inv w := HigherBlockWord.ext <| funext <| Fin.lastCases (by simp [snocWord])
    fun _ ↦ by simp [snocWord, initWord]
  right_inv p := by
    rcases p with ⟨u, ⟨b, hb⟩⟩
    have h1 : initWord (snocWord u hb) = u := by ext j; simp [initWord, snocWord]
    exact Sigma.ext h1
      ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp [h1])).mpr (by simp [snocWord]))

private def consHigherBlock {A : Type*} {T : A → A → Prop} {m : ℕ} {a : A}
    (v : HigherBlockWord T (m + 1)) (ha : T a (v.1 0)) : HigherBlockWord T (m + 1) where
  val := Fin.cons a (Fin.init v.1)
  property j := Fin.cases ha (fun j₀ ↦ v.2 j₀.castSucc) j

end HigherBlockWordSuccHelpers

section HigherBlockStationary
variable [Fintype A] [DecidableEq A]

/-- Higher-block path weight `p(w₀) * ∏ j, P(w_j, w_{j+1})` on
`HigherBlockWord P.val.supportRel k`. -/
noncomputable def higherBlockWeight (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (k : ℕ) (w : HigherBlockWord P.val.supportRel k) : ℝ≥0∞ :=
  p (w.1 0) * ∏ j : Fin k, (P.val (w.1 j.castSucc) (w.1 j.succ) : ℝ≥0∞)

theorem higherBlockWeight_def (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (k : ℕ)
    (w : HigherBlockWord P.val.supportRel k) :
    higherBlockWeight P p k w =
      p (w.1 0) * ∏ j : Fin k, (P.val (w.1 j.castSucc) (w.1 j.succ) : ℝ≥0∞) := by rfl

@[simp, grind =]
theorem higherBlockWeight_apply (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (k : ℕ)
    (w : HigherBlockWord P.val.supportRel k) :
    higherBlockWeight P p k w =
      p (w.1 0) * ∏ j : Fin k, (P.val (w.1 j.castSucc) (w.1 j.succ) : ℝ≥0∞) := by rfl

/-- The higher-block weights `higherBlockWeight P p k` always sum to `1`. -/
theorem sum_higherBlockWeight_eq_one (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) :
    ∀ k : ℕ, ∑ w : HigherBlockWord P.val.supportRel k, higherBlockWeight P p k w = 1
  | 0 => by
    let e : HigherBlockWord P.val.supportRel 0 ≃ A :=
      { toFun := fun w ↦ w.1 0, invFun := fun a ↦ ⟨fun _ ↦ a, fun j ↦ Fin.elim0 j⟩
        left_inv := fun w ↦ by ext i; fin_cases i; rfl, right_inv := fun _ ↦ rfl }
    rw [Fintype.sum_equiv e _ (fun a ↦ p a) fun w ↦ by simp [higherBlockWeight_apply, e]]
    simpa [tsum_fintype] using p.tsum_coe
  | k + 1 => by
    classical
    rw [Fintype.sum_equiv (higherBlockWordSuccEquiv P.val.supportRel k) _
      (fun q ↦ higherBlockWeight P p k q.1 * (P.val (q.1.1 (Fin.last k)) q.2.1 : ℝ≥0∞))
      (fun w ↦ by
        simp only [higherBlockWeight_apply, higherBlockWordSuccEquiv, Equiv.coe_fn_mk]
        rw [Fin.prod_univ_castSucc, mul_assoc]; rfl),
      Fintype.sum_sigma]
    have hinner (u : HigherBlockWord P.val.supportRel k) :
        ∑ b : {b : A // P.val.supportRel (u.1 (Fin.last k)) b},
          higherBlockWeight P p k u * (P.val (u.1 (Fin.last k)) b.1 : ℝ≥0∞) =
          higherBlockWeight P p k u := by
      rw [← Finset.mul_sum, ← Finset.sum_subtype
          (Finset.univ.filter fun b ↦ P.val.supportRel (u.1 (Fin.last k)) b)
          (fun _ ↦ by simp) (fun b ↦ (P.val (u.1 (Fin.last k)) b : ℝ≥0∞)),
        Finset.sum_filter_of_ne (fun b _ hb ↦ by simpa [_root_.Matrix.supportRel_iff] using hb),
        show ∑ b : A, (P.val (u.1 (Fin.last k)) b : ℝ≥0∞) = 1 from
          mod_cast _root_.Matrix.sum_row_of_mem_rowStochastic P.property (u.1 (Fin.last k)),
        mul_one]
    simp_rw [hinner]; exact sum_higherBlockWeight_eq_one P p k

/-- The **induced higher-block distribution** `p^[k]` on `HigherBlockWord P.val.supportRel k`
with probability mass `p(w₀) * ∏ j, P(w_j, w_{j+1})`. -/
noncomputable def higherBlockStationaryPMF (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (k : ℕ) : PMF (HigherBlockWord P.val.supportRel k) :=
  PMF.ofFintype (higherBlockWeight P p k) (sum_higherBlockWeight_eq_one P p k)

theorem higherBlockStationaryPMF_def (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (k : ℕ) :
    higherBlockStationaryPMF P p k =
      PMF.ofFintype (higherBlockWeight P p k) (sum_higherBlockWeight_eq_one P p k) := by rfl

@[simp, grind =]
theorem higherBlockStationaryPMF_apply (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A)
    (k : ℕ) (w : HigherBlockWord P.val.supportRel k) :
    higherBlockStationaryPMF P p k w = higherBlockWeight P p k w := by
  simp [higherBlockStationaryPMF_def]

private lemma higherBlockStationaryPMF_toNNReal (P : _root_.Matrix.rowStochastic ℝ≥0 A)
    (p : PMF A) (k : ℕ) (w : HigherBlockWord P.val.supportRel k) :
    (higherBlockStationaryPMF P p k w).toNNReal =
      (p (w.1 0)).toNNReal * ∏ j : Fin k, P.val (w.1 j.castSucc) (w.1 j.succ) := by
  simp [higherBlockStationaryPMF_apply, higherBlockWeight_apply, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_prod]

/-- If `p` is stationary for `toKernel P`, then `higherBlockStationaryPMF P p k` is stationary
for `toKernel (higherBlockTransition P k)`. -/
theorem invariant_higherBlockStationaryPMF [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) {p : PMF A}
    (hp : (toKernel P).Invariant p.toMeasure) (k : ℕ) :
    (toKernel (higherBlockTransition P k)).Invariant
      (higherBlockStationaryPMF P p k).toMeasure := by
  classical
  rw [invariant_toKernel_toMeasure_iff_vecMul]
  have hinv := (invariant_toKernel_toMeasure_iff_vecMul P p).mp hp
  refine funext fun v ↦ ?_
  simp only [_root_.Matrix.vecMul, dotProduct, higherBlockStationaryPMF_toNNReal]
  cases k with
  | zero =>
    let e : HigherBlockWord P.val.supportRel 0 ≃ A :=
      { toFun := fun u ↦ u.1 0, invFun := fun a ↦ ⟨fun _ ↦ a, fun j ↦ Fin.elim0 j⟩
        left_inv := fun u ↦ by ext i; fin_cases i; rfl, right_inv := fun _ ↦ rfl }
    rw [Fin.prod_univ_zero, mul_one,
      Fintype.sum_equiv e _ (fun a ↦ (p a).toNNReal * P.val a (v.1 0)) fun u ↦ by
        simp [e, higherBlockTransition_val_apply]]
    simpa [_root_.Matrix.vecMul, dotProduct] using congrFun hinv (v.1 0)
  | succ m =>
    let s := Finset.univ.filter fun u : HigherBlockWord P.val.supportRel (m + 1) ↦
      higherBlockRel P.val.supportRel (m + 1) u v
    let t := Finset.univ.filter fun a : A ↦ P.val.supportRel a (v.1 0)
    let wgt (u : HigherBlockWord P.val.supportRel (m + 1)) : ℝ≥0 :=
      (p (u.1 0)).toNNReal * ∏ j : Fin (m + 1), P.val (u.1 j.castSucc) (u.1 j.succ)
    let C : ℝ≥0 := ∏ j : Fin (m + 1), P.val (v.1 j.castSucc) (v.1 j.succ)
    have hs : ∑ u, wgt u * (higherBlockTransition P (m + 1)).val u v =
        ∑ u ∈ s, wgt u * P.val (u.1 (Fin.last (m + 1))) (v.1 (Fin.last (m + 1))) := by
      rw [← Finset.sum_filter_of_ne (p := fun u ↦ higherBlockRel P.val.supportRel (m + 1) u v)
        fun u _ hu ↦ by_contra fun hn ↦
          hu (by rw [higherBlockTransition_val_apply_of_not P hn, mul_zero])]
      exact Finset.sum_congr rfl fun u hu ↦ by
        rw [higherBlockTransition_val_apply_of P (Finset.mem_filter.mp hu).2]
    have hbij : ∑ u ∈ s, wgt u * P.val (u.1 (Fin.last (m + 1))) (v.1 (Fin.last (m + 1))) =
        ∑ a ∈ t, ((p a).toNNReal * P.val a (v.1 0)) * C := by
      refine Finset.sum_bij (fun u _ ↦ u.1 0)
        (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((higherBlockRel_iff P.val.supportRel).mp (Finset.mem_filter.mp hu).2 0).symm ▸ u.2 0⟩)
        (fun u₁ hu₁ u₂ hu₂ heq ↦ HigherBlockWord.ext <| funext <| Fin.cases heq fun j ↦
          (((higherBlockRel_iff P.val.supportRel).mp (Finset.mem_filter.mp hu₁).2 j).trans
            ((higherBlockRel_iff P.val.supportRel).mp (Finset.mem_filter.mp hu₂).2 j).symm))
        (fun a ha ↦ ⟨consHigherBlock v (Finset.mem_filter.mp ha).2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ rfl⟩, rfl⟩)
        fun u hu ↦ ?_
      have hrel := (higherBlockRel_iff P.val.supportRel).mp (Finset.mem_filter.mp hu).2
      have hprod_u : ∏ j : Fin (m + 1), P.val (u.1 j.castSucc) (u.1 j.succ) =
          P.val (u.1 0) (v.1 0) *
            ∏ j : Fin m, P.val (v.1 j.castSucc.castSucc) (v.1 j.castSucc.succ) := by
        rw [Fin.prod_univ_succ, show u.1 (0 : Fin (m + 1)).castSucc = u.1 0 from rfl,
          show u.1 (0 : Fin (m + 1)).succ = v.1 0 from hrel 0]
        refine congrArg _ (Finset.prod_congr rfl fun j _ ↦ ?_)
        change P.val (u.1 j.castSucc.succ) (u.1 j.succ.succ) = _
        rw [hrel j.castSucc, hrel j.succ]; rfl
      have hlast_u : u.1 (Fin.last (m + 1)) = v.1 (Fin.last m).castSucc :=
        Fin.succ_last m ▸ hrel (Fin.last m)
      have hC_eq : C = (∏ j : Fin m, P.val (v.1 j.castSucc.castSucc) (v.1 j.castSucc.succ)) *
          P.val (v.1 (Fin.last m).castSucc) (v.1 (Fin.last (m + 1))) :=
        Fin.prod_univ_castSucc _
      dsimp only [wgt]
      rw [hprod_u, hlast_u, hC_eq]
      ring
    have htsum : ∑ a ∈ t, (p a).toNNReal * P.val a (v.1 0) = (p (v.1 0)).toNNReal := by
      rw [Finset.sum_filter_of_ne fun a _ ha ↦ by_contra fun hn ↦
        ha (by rw [_root_.Matrix.supportRel_iff, not_not] at hn; simp [hn])]
      simpa [_root_.Matrix.vecMul, dotProduct] using congrFun hinv (v.1 0)
    change ∑ u : HigherBlockWord P.val.supportRel (m + 1),
      wgt u * (higherBlockTransition P (m + 1)).val u v = _
    rw [hs, hbij, ← Finset.sum_mul, htsum]

private lemma exists_next_of_rowStochastic (P : _root_.Matrix.rowStochastic ℝ≥0 A) (a : A) :
    ∃ b : A, P.val.supportRel a b := by
  by_contra! h
  have hsum : ∑ b : A, P.val a b = 0 := Finset.sum_eq_zero fun b _ ↦ by
    have hb := h b; rwa [_root_.Matrix.supportRel_iff, not_not] at hb
  exact zero_ne_one (hsum ▸ _root_.Matrix.sum_row_of_mem_rowStochastic P.property a)

/-- Over a nonempty finite alphabet, `HigherBlockWord P.val.supportRel k` is nonempty for any
row-stochastic matrix `P`. -/
theorem nonempty_higherBlockWord [Nonempty A] (P : _root_.Matrix.rowStochastic ℝ≥0 A) (k : ℕ) :
    Nonempty (HigherBlockWord P.val.supportRel k) := by
  induction k with
  | zero => obtain ⟨a⟩ := ‹Nonempty A›; exact ⟨⟨fun _ ↦ a, fun j ↦ Fin.elim0 j⟩⟩
  | succ m ih =>
    obtain ⟨u⟩ := ih
    obtain ⟨b, hb⟩ := exists_next_of_rowStochastic P (u.1 (Fin.last m))
    exact ⟨snocWord u hb⟩

private lemma exists_markovWord_of_pow_pos {M : _root_.Matrix A A ℝ}
    (hM : ∀ a b, 0 ≤ M a b) {T : A → A → Prop} (hsupp : ∀ a b, 0 < M a b → T a b) :
    ∀ {m : ℕ} {a b : A}, 0 < (M ^ m) a b →
      ∃ w : Fin (m + 1) → A, IsMarkovWord T w ∧ w 0 = a ∧ w (Fin.last m) = b
  | 0, a, b, h => by
    have hab : a = b := by_contra fun hne ↦ by simp [hne] at h
    subst hab; exact ⟨fun _ ↦ a, fun j ↦ Fin.elim0 j, rfl, rfl⟩
  | m + 1, a, b, h => by
    rw [pow_succ, _root_.Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
      (fun c _ ↦ mul_nonneg (_root_.Matrix.pow_apply_nonneg hM m a c) (hM c b))] at h
    obtain ⟨c, _, hc⟩ := h
    obtain ⟨w, hw, hw0, hwlast⟩ :=
      exists_markovWord_of_pow_pos hM hsupp (pos_of_mul_pos_left hc (hM c b))
    refine ⟨Fin.snoc w b, Fin.lastCases ?_ (fun j₀ ↦ ?_),
      by simpa [Fin.snoc_castSucc] using hw0, Fin.snoc_last (α := fun _ ↦ A) b w⟩
    · rw [Fin.snoc_castSucc, show (Fin.last m).succ = Fin.last (m + 1) from rfl, Fin.snoc_last,
        hwlast]
      exact hsupp c b (pos_of_mul_pos_right hc (_root_.Matrix.pow_apply_nonneg hM m a c))
    · rw [Fin.snoc_castSucc, show j₀.castSucc.succ = j₀.succ.castSucc from rfl, Fin.snoc_castSucc]
      exact hw j₀

private lemma pow_pos_of_path {ι : Type*} [Fintype ι] [DecidableEq ι] {M : _root_.Matrix ι ι ℝ}
    (hM : ∀ x y, 0 ≤ M x y) {R : ι → ι → Prop} (hpos : ∀ x y, R x y → 0 < M x y) :
    ∀ {n : ℕ} (γ : Fin (n + 1) → ι),
      (∀ j : Fin n, R (γ j.castSucc) (γ j.succ)) → 0 < (M ^ n) (γ 0) (γ (Fin.last n))
  | 0, γ, _ => by
    rw [pow_zero, show (0 : Fin 1) = Fin.last 0 from rfl, _root_.Matrix.one_apply_eq]
    exact zero_lt_one
  | n + 1, γ, hγ => by
    rw [pow_succ, _root_.Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos (pow_pos_of_path hM hpos (Fin.init γ) fun j ↦ hγ j.castSucc)
      (hpos _ _ (hγ (Fin.last n)))) (Finset.single_le_sum (fun z _ ↦
        mul_nonneg (_root_.Matrix.pow_apply_nonneg hM n _ z) (hM z _))
        (Finset.mem_univ (γ (Fin.last n).castSucc)))

/-- Irreducibility of `P` transfers to the higher-block Markov matrix
`higherBlockTransition P k`. -/
theorem IsIrreducible.higherBlockTransition {P : _root_.Matrix.rowStochastic ℝ≥0 A}
    (hP : Matrix.rowStochastic.IsIrreducible P) (k : ℕ) :
    Matrix.rowStochastic.IsIrreducible (Dynamics.higherBlockTransition P k) := by
  classical
  let M : _root_.Matrix A A ℝ := P.val.map (↑· : ℝ≥0 → ℝ)
  let M' := (Dynamics.higherBlockTransition P k).val.map (↑· : ℝ≥0 → ℝ)
  have hM_nn (a b) : 0 ≤ M a b := NNReal.coe_nonneg _
  have hM'_nn (u v) : 0 ≤ M' u v := NNReal.coe_nonneg _
  have hsupp (a b) (h : 0 < M a b) : P.val.supportRel a b := by
    rw [_root_.Matrix.supportRel_iff]; exact (NNReal.coe_pos.mp h).ne'
  have hpos' (u v) (h : higherBlockAdj P.val.supportRel k u v) : 0 < M' u v := by
    rw [← higherBlockTransition_supportRel P k, _root_.Matrix.supportRel_iff] at h
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h)
  rw [Matrix.rowStochastic.isIrreducible_iff]; change M'.IsIrreducible
  rw [_root_.Matrix.isIrreducible_iff_exists_pow_pos hM'_nn]; intro u v
  obtain ⟨m, hm_pos, hm⟩ :=
    (_root_.Matrix.isIrreducible_iff_exists_pow_pos hM_nn).mp hP (u.1 (Fin.last k)) (v.1 0)
  obtain ⟨w, hw, hw0, hwlast⟩ := exists_markovWord_of_pow_pos hM_nn hsupp hm
  let path : ℕ → A := fun t ↦
    if h1 : t ≤ k then u.1 ⟨t, by omega⟩
    else if h2 : t ≤ k + m then w ⟨t - k, by omega⟩
    else if h3 : t ≤ m + 2 * k then v.1 ⟨t - (k + m), by omega⟩
    else v.1 (Fin.last k)
  have hpath_le (t r) (ht : t ≤ k) (hr : t = r) (hlt : r < k + 1) :
      path t = u.1 ⟨r, hlt⟩ := by subst hr; exact dite_eq_left ht
  have hpath_mid (t r) (ht1 : k ≤ t) (ht2 : t ≤ k + m) (hr : t = k + r) (hlt : r < m + 1) :
      path t = w ⟨r, hlt⟩ := by
    dsimp only [path]; split_ifs
    · rw [show (⟨t, _⟩ : Fin (k + 1)) = Fin.last k from Fin.ext (by dsimp; omega), ← hw0]
      exact congrArg w (Fin.ext (by dsimp; omega))
    · exact congrArg w (Fin.ext (by dsimp; omega))
  have hpath_hi (t r) (ht1 : k + m ≤ t) (ht2 : t ≤ m + 2 * k) (hr : t = k + m + r)
      (hlt : r < k + 1) : path t = v.1 ⟨r, hlt⟩ := by
    dsimp only [path]; split_ifs
    · omega
    · rw [show (⟨t - k, _⟩ : Fin (m + 1)) = Fin.last m from Fin.ext (by dsimp; omega), hwlast]
      exact congrArg v.1 (Fin.ext (by dsimp; omega))
    · exact congrArg v.1 (Fin.ext (by dsimp; omega))
  have hpath_step (t) (ht : t + 1 ≤ m + 2 * k) : P.val.supportRel (path t) (path (t + 1)) := by
    by_cases h1 : t < k
    · rw [hpath_le t t h1.le rfl (by omega), hpath_le (t + 1) (t + 1) h1 rfl (by omega)]
      exact u.2 ⟨t, h1⟩
    · by_cases h2 : t < k + m
      · rw [hpath_mid t (t - k) (by omega) h2.le (by omega) (by omega),
          hpath_mid (t + 1) (t - k + 1) (by omega) h2 (by omega) (by omega)]
        exact hw ⟨t - k, by omega⟩
      · rw [hpath_hi t (t - (k + m)) (by omega) (by omega) (by omega) (by omega),
          hpath_hi (t + 1) (t - (k + m) + 1) (by omega) ht (by omega) (by omega)]
        exact v.2 ⟨t - (k + m), by omega⟩
  let γ : Fin (m + k + 1) → HigherBlockWord P.val.supportRel k := fun i ↦
    ⟨fun j ↦ path (i.1 + j.1), fun j ↦ hpath_step (i.1 + j.1) (by omega)⟩
  refine ⟨m + k, by omega, ?_⟩
  rw [← show γ 0 = u from HigherBlockWord.ext <| funext fun j ↦
      hpath_le (0 + j.1) j.1 (by omega) (zero_add j.1) j.2,
    ← show γ (Fin.last (m + k)) = v from HigherBlockWord.ext <| funext fun j ↦
      hpath_hi (m + k + j.1) j.1 (by omega) (by omega) (by omega) j.2]
  exact pow_pos_of_path hM'_nn hpos' γ fun j ↦
    ⟨fun r ↦ by simp only [γ, Fin.val_castSucc, Fin.val_succ]; congr 1; omega,
     by simp only [γ, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
        rw [show j.1 + 1 + k = (j.1 + k) + 1 by omega]; exact hpath_step (j.1 + k) (by omega)⟩

/-- For an irreducible stochastic matrix `P`, `higherBlockStationaryPMF P (stationaryPMF P hP) k`
equals `stationaryPMF (higherBlockTransition P k) (IsIrreducible.higherBlockTransition hP k)`. -/
theorem higherBlockStationaryPMF_eq_stationaryPMF [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {P : _root_.Matrix.rowStochastic ℝ≥0 A}
    (hP : Matrix.rowStochastic.IsIrreducible P) (k : ℕ) :
    have : Nonempty (HigherBlockWord P.val.supportRel k) := nonempty_higherBlockWord P k
    higherBlockStationaryPMF P (Matrix.rowStochastic.stationaryPMF P hP) k =
      Matrix.rowStochastic.stationaryPMF (higherBlockTransition P k)
        (IsIrreducible.higherBlockTransition hP k) := by
  have : Nonempty (HigherBlockWord P.val.supportRel k) := nonempty_higherBlockWord P k
  exact Matrix.rowStochastic.stationaryPMF_unique (IsIrreducible.higherBlockTransition hP k)
    (invariant_higherBlockStationaryPMF P (Matrix.rowStochastic.invariant_stationaryPMF P hP) k)

end HigherBlockStationary

end HigherBlockMarkovChain

/-! ### 3. Topological and Measure-Preserving Higher-Block Conjugacies -/

section HigherBlockHomeomorphs

/-- The `(k + 1)`-block `(x_n, x_{n+1}, ..., x_{n+k})` at index `n` of `x`. -/
def higherBlockAt {A : Type*} {T : A → A → Prop} (k : ℕ) (x : OneSidedMarkovSpace T)
    (n : ℕ) : HigherBlockWord T k where
  val i := x.1 (n + i.1)
  property j := by simpa [add_assoc] using x.2 (n + j.1)

theorem higherBlockAt_def {A : Type*} {T : A → A → Prop} (k : ℕ) (x : OneSidedMarkovSpace T)
    (n : ℕ) : higherBlockAt k x n = ⟨fun i ↦ x.1 (n + i.1), fun j ↦
      by simpa [add_assoc] using x.2 (n + j.1)⟩ := by rfl

@[simp, grind =]
theorem higherBlockAt_val_apply {A : Type*} {T : A → A → Prop} (k : ℕ)
    (x : OneSidedMarkovSpace T) (n : ℕ) (i : Fin (k + 1)) :
    (higherBlockAt k x n).val i = x.1 (n + i.1) := by rfl

/-- The **higher-block topological conjugacy** `Σ_T^+ ≃ₜ Σ_{T^{[k]}}^+` sending
`x ↦ (n ↦ (x_n, ..., x_{n+k}))`. -/
def higherBlockMarkovHomeomorph {A : Type*} [TopologicalSpace A] (T : A → A → Prop) (k : ℕ) :
    OneSidedMarkovSpace T ≃ₜ OneSidedMarkovSpace (higherBlockAdj T k) where
  toFun x := ⟨fun n ↦ higherBlockAt k x n, fun n ↦ ⟨fun j ↦ by
    simp only [higherBlockAt_val_apply, Fin.val_succ, Fin.val_castSucc, add_assoc, add_comm 1],
    by simp only [higherBlockAt_val_apply, Fin.val_last]
       rw [show n + 1 + k = (n + k) + 1 by omega]; exact x.2 (n + k)⟩⟩
  invFun w := ⟨fun n ↦ (w.1 n).1 0, fun n ↦ by
    cases k with
    | zero => exact (higherBlockAdj_zero_iff T).mp (w.2 n)
    | succ m =>
      have hrel : (w.1 n).1 (0 : Fin (m + 1)).succ = (w.1 (n + 1)).1 0 := (w.2 n).1 0
      change T ((w.1 n).1 0) ((w.1 (n + 1)).1 0)
      rw [← hrel]; exact (w.1 n).2 (0 : Fin (m + 1))⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv w :=
    have hrec : ∀ (r : ℕ) (hr : r < k + 1) (n : ℕ), (w.1 (n + r)).1 0 = (w.1 n).1 ⟨r, hr⟩ :=
      Nat.rec (fun _ _ ↦ rfl) fun r ih hr n ↦ by
        have hrk : r < k := Nat.lt_of_succ_lt_succ hr
        rw [show n + (r + 1) = (n + 1) + r by omega, ih (Nat.lt_succ_of_lt hrk) (n + 1)]
        exact ((w.2 n).1 ⟨r, hrk⟩).symm
    Subtype.ext (funext fun n ↦ HigherBlockWord.ext (funext fun i ↦ hrec i.1 i.2 n))
  continuous_toFun := continuous_induced_rng.mpr (continuous_pi fun n ↦
    continuous_induced_rng.mpr (continuous_pi fun i ↦
      (continuous_apply (n + i.1)).comp continuous_subtype_val))
  continuous_invFun := continuous_induced_rng.mpr (continuous_pi fun n ↦
    (continuous_apply 0).comp ((continuous_higherBlockWord_val T k).comp
      ((continuous_apply n).comp continuous_subtype_val)))

theorem higherBlockMarkovHomeomorph_def {A : Type*} [TopologicalSpace A] (T : A → A → Prop)
    (k : ℕ) (x : OneSidedMarkovSpace T) :
    (higherBlockMarkovHomeomorph T k x).1 = fun n ↦ higherBlockAt k x n := by rfl

@[simp, grind =]
theorem higherBlockMarkovHomeomorph_val_apply {A : Type*} [TopologicalSpace A] (T : A → A → Prop)
    (k : ℕ) (x : OneSidedMarkovSpace T) (n : ℕ) :
    (higherBlockMarkovHomeomorph T k x).1 n = higherBlockAt k x n := by rfl

@[simp, grind =]
theorem higherBlockMarkovHomeomorph_symm_val_apply {A : Type*} [TopologicalSpace A]
    (T : A → A → Prop) (k : ℕ) (w : OneSidedMarkovSpace (higherBlockAdj T k)) (n : ℕ) :
    ((higherBlockMarkovHomeomorph T k).symm w).1 n = (w.1 n).1 0 := by rfl

/-- Shift equivariance of `higherBlockMarkovHomeomorph`. -/
@[simp]
theorem oneSidedMarkovShift_higherBlockMarkovHomeomorph {A : Type*} [TopologicalSpace A]
    (T : A → A → Prop) (k : ℕ) (x : OneSidedMarkovSpace T) :
    oneSidedMarkovShift (higherBlockAdj T k) (higherBlockMarkovHomeomorph T k x) =
      higherBlockMarkovHomeomorph T k (oneSidedMarkovShift T x) :=
  Subtype.ext (funext fun _ ↦ HigherBlockWord.ext (funext fun _ ↦ by
    simp [oneSidedMarkovShift_val_apply, add_right_comm]))

@[simp]
theorem oneSidedMarkovShift_higherBlockMarkovHomeomorph_symm {A : Type*} [TopologicalSpace A]
    (T : A → A → Prop) (k : ℕ) (w : OneSidedMarkovSpace (higherBlockAdj T k)) :
    oneSidedMarkovShift T ((higherBlockMarkovHomeomorph T k).symm w) =
      (higherBlockMarkovHomeomorph T k).symm (oneSidedMarkovShift (higherBlockAdj T k) w) :=
  Subtype.ext (funext fun _ ↦ rfl)

@[fun_prop]
theorem measurable_higherBlockMarkovHomeomorph {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] (T : A → A → Prop) (k : ℕ) :
    Measurable (higherBlockMarkovHomeomorph T k) :=
  Measurable.subtype_mk (Measurable.of_eval fun n ↦ measurable_higherBlockWord_mk
    (Measurable.of_eval fun i ↦ measurable_val_apply_oneSided T (n + i.1))
    fun x ↦ (higherBlockAt k x n).2)

@[fun_prop]
theorem measurable_higherBlockMarkovHomeomorph_symm {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] (T : A → A → Prop) (k : ℕ) :
    Measurable (higherBlockMarkovHomeomorph T k).symm :=
  Measurable.subtype_mk (Measurable.of_eval fun n ↦ (measurable_pi_apply 0).comp
    ((measurable_higherBlockWord_val T k).comp (measurable_val_apply_oneSided _ n)))

/-- Topological conjugacy identifying `SymbolicDynamics.FullShift.Subshift.higherBlock` of a
one-sided topological Markov shift with `OneSidedMarkovSpace (higherBlockAdj M.supportRel k)`. -/
def higherBlockSubshiftEquiv {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {M : _root_.Matrix A A ℕ} (hM : M.IsZeroOne) (k : ℕ) :
    ↥((SymbolicDynamics.FullShift.oneSidedMarkovShift M).higherBlock (Nat.succ_pos k)) ≃ₜ
      OneSidedMarkovSpace (higherBlockAdj M.supportRel k) where
  toFun w := ⟨fun n ↦ ⟨w.1 n, fun j ↦ by
    obtain ⟨x, hx, hxw⟩ := (SymbolicDynamics.FullShift.Subshift.mem_higherBlock_iff).mp w.2
    rw [← SetLike.mem_coe, coe_oneSidedMarkovShift_eq_oneSidedMarkovSet hM] at hx
    simpa [← hxw, SymbolicDynamics.FullShift.higherBlockMap_apply, add_assoc] using hx (n + j.1)⟩,
    fun n ↦ by
    obtain ⟨x, hx, hxw⟩ := (SymbolicDynamics.FullShift.Subshift.mem_higherBlock_iff).mp w.2
    rw [← SetLike.mem_coe, coe_oneSidedMarkovShift_eq_oneSidedMarkovSet hM] at hx
    refine ⟨fun j ↦ ?_, ?_⟩
    · simp only [← hxw, SymbolicDynamics.FullShift.higherBlockMap_apply, Fin.val_succ,
        Fin.val_castSucc]; exact congrArg x (by omega)
    · simpa [← hxw, SymbolicDynamics.FullShift.higherBlockMap_apply,
        show n + 1 + k = n + k + 1 by omega] using hx (n + k)⟩
  invFun z := ⟨fun n ↦ (z.1 n).1, by
    let x := (higherBlockMarkovHomeomorph M.supportRel k).symm z
    refine ⟨x.1, ?_, ?_⟩
    · rw [coe_oneSidedMarkovShift_eq_oneSidedMarkovSet hM]; exact x.2
    · ext n i; exact congrArg (fun u : OneSidedMarkovSpace (higherBlockAdj M.supportRel k) ↦
        (u.1 n).1 i) ((higherBlockMarkovHomeomorph M.supportRel k).right_inv z)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := continuous_induced_rng.mpr (continuous_pi fun n ↦
    continuous_induced_rng.mpr (continuous_pi fun i ↦
      (continuous_apply i).comp ((continuous_apply n).comp continuous_subtype_val)))
  continuous_invFun := continuous_induced_rng.mpr (continuous_pi fun n ↦ continuous_pi fun i ↦
    (continuous_apply i).comp ((continuous_higherBlockWord_val M.supportRel k).comp
      ((continuous_apply n).comp continuous_subtype_val)))

theorem higherBlockSubshiftEquiv_def {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {M : _root_.Matrix A A ℕ} (hM : M.IsZeroOne) (k : ℕ)
    (w : ↥((SymbolicDynamics.FullShift.oneSidedMarkovShift M).higherBlock (Nat.succ_pos k)))
    (n : ℕ) : ((higherBlockSubshiftEquiv hM k w).1 n).1 = w.1 n := by rfl

@[simp, grind =]
theorem higherBlockSubshiftEquiv_val_apply {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {M : _root_.Matrix A A ℕ} (hM : M.IsZeroOne) (k : ℕ)
    (w : ↥((SymbolicDynamics.FullShift.oneSidedMarkovShift M).higherBlock (Nat.succ_pos k)))
    (n : ℕ) (i : Fin (k + 1)) :
    ((higherBlockSubshiftEquiv hM k w).1 n).1 i = w.1 n i := by rfl

@[simp, grind =]
theorem higherBlockSubshiftEquiv_symm_val_apply {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {M : _root_.Matrix A A ℕ} (hM : M.IsZeroOne) (k : ℕ)
    (z : OneSidedMarkovSpace (higherBlockAdj M.supportRel k)) (n : ℕ) :
    ((higherBlockSubshiftEquiv hM k).symm z).1 n = (z.1 n).1 := by rfl

/-- Compatibility of `higherBlockSubshiftEquiv` with `Subshift.higherBlockHomeomorph` and
`higherBlockMarkovHomeomorph`. -/
theorem higherBlockSubshiftEquiv_higherBlockHomeomorph {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {M : _root_.Matrix A A ℕ} (hM : M.IsZeroOne) (k : ℕ)
    (x : ↥(SymbolicDynamics.FullShift.oneSidedMarkovShift M)) :
    higherBlockSubshiftEquiv hM k
        ((SymbolicDynamics.FullShift.oneSidedMarkovShift M).higherBlockHomeomorph
          (Nat.succ_pos k) x) =
      higherBlockMarkovHomeomorph M.supportRel k (oneSidedMarkovShiftHomeomorph hM x) :=
  Subtype.ext (funext fun _ ↦ HigherBlockWord.ext (funext fun _ ↦ rfl))

/-- Shift equivariance of `higherBlockSubshiftEquiv`. -/
theorem oneSidedMarkovShift_higherBlockSubshiftEquiv {A : Type*} [TopologicalSpace A]
    [DiscreteTopology A] {M : _root_.Matrix A A ℕ} (hM : M.IsZeroOne) (k : ℕ)
    (w : ↥((SymbolicDynamics.FullShift.oneSidedMarkovShift M).higherBlock (Nat.succ_pos k))) :
    oneSidedMarkovShift (higherBlockAdj M.supportRel k) (higherBlockSubshiftEquiv hM k w) =
      higherBlockSubshiftEquiv hM k
        (((SymbolicDynamics.FullShift.oneSidedMarkovShift M).higherBlock
          (Nat.succ_pos k)).restrictShift 1 w) :=
  Subtype.ext (funext fun n ↦ HigherBlockWord.ext (funext fun _ ↦ by
    simp [SymbolicDynamics.FullShift.shift_apply, add_comm 1 n]))

/-- Higher-block homeomorphism targeting
`OneSidedMarkovSpace (higherBlockTransition P k).val.supportRel`. -/
def higherBlockMarkovChainHomeomorph {A : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (k : ℕ) :
    OneSidedMarkovSpace P.val.supportRel ≃ₜ
      OneSidedMarkovSpace (higherBlockTransition P k).val.supportRel where
  toFun x := ⟨(higherBlockMarkovHomeomorph P.val.supportRel k x).1, by
    rw [higherBlockTransition_supportRel P k]; exact (higherBlockMarkovHomeomorph _ k x).2⟩
  invFun w := (higherBlockMarkovHomeomorph P.val.supportRel k).symm ⟨w.1, by
    rw [← higherBlockTransition_supportRel P k]; exact w.2⟩
  left_inv x := Subtype.ext (congrArg Subtype.val
    ((higherBlockMarkovHomeomorph P.val.supportRel k).symm_apply_apply x))
  right_inv w := Subtype.ext (by
    dsimp only; rw [(higherBlockMarkovHomeomorph P.val.supportRel k).apply_symm_apply])
  continuous_toFun := (continuous_subtype_val.comp
    (higherBlockMarkovHomeomorph P.val.supportRel k).continuous).subtype_mk _
  continuous_invFun := (higherBlockMarkovHomeomorph P.val.supportRel k).symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)

theorem higherBlockMarkovChainHomeomorph_def {A : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] (P : _root_.Matrix.rowStochastic ℝ≥0 A) (k : ℕ)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    (higherBlockMarkovChainHomeomorph P k x).1 = fun n ↦ higherBlockAt k x n := by rfl

@[simp, grind =]
theorem higherBlockMarkovChainHomeomorph_val_apply {A : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] (P : _root_.Matrix.rowStochastic ℝ≥0 A) (k : ℕ)
    (x : OneSidedMarkovSpace P.val.supportRel) (n : ℕ) :
    (higherBlockMarkovChainHomeomorph P k x).1 n = higherBlockAt k x n := by rfl

@[simp, grind =]
theorem higherBlockMarkovChainHomeomorph_symm_val_apply {A : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] (P : _root_.Matrix.rowStochastic ℝ≥0 A) (k : ℕ)
    (w : OneSidedMarkovSpace (higherBlockTransition P k).val.supportRel) (n : ℕ) :
    ((higherBlockMarkovChainHomeomorph P k).symm w).1 n = (w.1 n).1 0 := by rfl

@[simp]
theorem oneSidedMarkovShift_higherBlockMarkovChainHomeomorph {A : Type*} [Fintype A]
    [DecidableEq A] [TopologicalSpace A] (P : _root_.Matrix.rowStochastic ℝ≥0 A) (k : ℕ)
    (x : OneSidedMarkovSpace P.val.supportRel) :
    oneSidedMarkovShift (higherBlockTransition P k).val.supportRel
        (higherBlockMarkovChainHomeomorph P k x) =
      higherBlockMarkovChainHomeomorph P k (oneSidedMarkovShift P.val.supportRel x) :=
  Subtype.ext (funext fun _ ↦ HigherBlockWord.ext (funext fun _ ↦ by
    simp [oneSidedMarkovShift_val_apply, add_right_comm]))

@[fun_prop]
theorem measurable_higherBlockMarkovChainHomeomorph {A : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [MeasurableSpace A] (P : _root_.Matrix.rowStochastic ℝ≥0 A) (k : ℕ) :
    Measurable (higherBlockMarkovChainHomeomorph P k) :=
  Measurable.subtype_mk (measurable_subtype_coe.comp
    (measurable_higherBlockMarkovHomeomorph P.val.supportRel k))

@[fun_prop]
theorem measurable_higherBlockMarkovChainHomeomorph_symm {A : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [MeasurableSpace A] (P : _root_.Matrix.rowStochastic ℝ≥0 A) (k : ℕ) :
    Measurable (higherBlockMarkovChainHomeomorph P k).symm :=
  (measurable_higherBlockMarkovHomeomorph_symm P.val.supportRel k).comp
    (Measurable.subtype_mk measurable_subtype_coe
      (h := fun w ↦ by rw [← higherBlockTransition_supportRel P k]; exact w.2))

end HigherBlockHomeomorphs

section HigherBlockMeasurePreserving

private lemma higherBlockCylinder_glue_val {A : Type*} {T : A → A → Prop} {m k : ℕ}
    (w : Fin (m + 1) → HigherBlockWord T k)
    (hrel : ∀ j : Fin m, higherBlockRel T k (w j.castSucc) (w j.succ)) :
    let v : Fin (m + k + 1) → A := fun t ↦
      if ht : t.1 ≤ k then (w 0).1 ⟨t.1, Nat.lt_succ_of_le ht⟩
      else (w ⟨t.1 - k, by omega⟩).1 (Fin.last k)
    ∀ (d j r : ℕ) (hj : j ≤ m) (hr : r ≤ k), k - r = d →
      v ⟨j + r, by omega⟩ = (w ⟨j, Nat.lt_succ_of_le hj⟩).1 ⟨r, Nat.lt_succ_of_le hr⟩ := by
  intro v d; induction d with
  | zero =>
    intro j r hj hr hdr; have hrk : r = k := by omega
    subst hrk
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp [v]
    · dsimp only [v]; rw [dite_eq_right (by omega : ¬ j + r ≤ r)]
      exact congrArg (fun u : HigherBlockWord T r ↦ u.1 (Fin.last r))
        (congrArg w (Fin.ext (by simp)))
  | succ d ih =>
    intro j r hj hr hdr; have hrk : r < k := by omega
    cases j with
    | zero => dsimp only [v]; rw [dite_eq_left (by omega : 0 + r ≤ k)]; congr 1; ext; dsimp; omega
    | succ j' =>
      have hstep := ih j' (r + 1) (Nat.le_of_succ_le hj) hrk (by omega)
      rw [show (⟨j' + 1 + r, by omega⟩ : Fin (m + k + 1)) = ⟨j' + (r + 1), by omega⟩ from
        Fin.ext (by dsimp; omega), hstep]
      exact (higherBlockRel_iff T).mp (hrel ⟨j', by omega⟩) ⟨r, hrk⟩

/-- Pushing `sftMarkovMeasure P p.toMeasure` forward along `higherBlockMarkovChainHomeomorph P k`
yields `sftMarkovMeasure (higherBlockTransition P k) (higherBlockStationaryPMF P p k).toMeasure`. -/
theorem sftMarkovMeasure_higherBlockTransition_eq_map {A : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (k : ℕ) :
    sftMarkovMeasure (higherBlockTransition P k) (higherBlockStationaryPMF P p k).toMeasure =
      (sftMarkovMeasure P p.toMeasure).map (higherBlockMarkovChainHomeomorph P k) := by
  classical
  refine MeasureTheory.ext_of_generate_finite
    (oneSidedCylinders (higherBlockTransition P k).val.supportRel)
    generateFrom_oneSidedCylinders (isPiSystem_oneSidedCylinders _) ?_ ?_
  · rintro _ ⟨n, w, rfl⟩
    rw [Measure.map_apply (measurable_higherBlockMarkovChainHomeomorph P k)
      (measurableSet_oneSidedCylinder _ w)]
    cases n with
    | zero =>
      rw [show oneSidedCylinder (higherBlockTransition P k).val.supportRel w = Set.univ from
        Set.eq_univ_of_forall fun _ ↦ by simp [mem_oneSidedCylinder_iff],
        Set.preimage_univ, measure_univ, measure_univ]
    | succ m =>
      rw [← Fin.cons_self_tail w, sftMarkovMeasure_oneSidedCylinder_cons, Fin.cons_self_tail,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        higherBlockStationaryPMF_apply, higherBlockWeight_apply]
      by_cases hrel : ∀ j : Fin m, higherBlockRel P.val.supportRel k (w j.castSucc) (w j.succ)
      · let v : Fin (m + k + 1) → A := fun t ↦
          if ht : t.1 ≤ k then (w 0).1 ⟨t.1, Nat.lt_succ_of_le ht⟩
          else (w ⟨t.1 - k, by omega⟩).1 (Fin.last k)
        have hv_eq := higherBlockCylinder_glue_val w hrel
        have hpre : higherBlockMarkovChainHomeomorph P k ⁻¹'
            oneSidedCylinder (higherBlockTransition P k).val.supportRel w =
            oneSidedCylinder P.val.supportRel v := by
          ext x; simp only [Set.mem_preimage, mem_oneSidedCylinder_iff,
            higherBlockMarkovChainHomeomorph_val_apply]
          refine ⟨fun hx t ↦ ?_, fun hx j ↦ HigherBlockWord.ext (funext fun r ↦ ?_)⟩
          · by_cases ht : t.1 ≤ k
            · simpa [v, ht] using congrArg
                (fun u : HigherBlockWord P.val.supportRel k ↦ u.1 ⟨t.1, by omega⟩) (hx 0)
            · have hxj := congrArg
                (fun u : HigherBlockWord P.val.supportRel k ↦ u.1 (Fin.last k))
                (hx ⟨t.1 - k, by omega⟩)
              simp only [higherBlockAt_val_apply, Fin.val_last] at hxj
              rw [show t.1 - k + k = t.1 by omega] at hxj; simpa [v, ht] using hxj
          · rw [higherBlockAt_val_apply, hx ⟨j.1 + r.1, by omega⟩]
            exact hv_eq (k - r.1) j.1 r.1 (Nat.le_of_lt_succ j.2) (Nat.le_of_lt_succ r.2) rfl
        rw [hpre, ← Fin.cons_self_tail v, sftMarkovMeasure_oneSidedCylinder_cons,
          Fin.cons_self_tail, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          show v 0 = (w 0).1 0 from dite_eq_left (Nat.zero_le k)]
        let e : Fin (m + k) ≃ Fin (k + m) := finCongr (Nat.add_comm m k)
        have hprod_split :
            ∏ t : Fin (m + k), (P.val (v t.castSucc) (v t.succ) : ℝ≥0∞) =
              (∏ r : Fin k, (P.val ((w 0).1 r.castSucc) ((w 0).1 r.succ) : ℝ≥0∞)) *
                ∏ j : Fin m, ((higherBlockTransition P k).val (w j.castSucc) (w j.succ) :
                  ℝ≥0∞) := by
          rw [Fintype.prod_equiv e _ (fun t : Fin (k + m) ↦
              (P.val (v (e.symm t).castSucc) (v (e.symm t).succ) : ℝ≥0∞)) fun t ↦ by simp,
            Fin.prod_univ_add]
          refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ ↦ ?_)
            (Finset.prod_congr rfl fun j _ ↦ ?_)
          · have hr := r.isLt
            dsimp only [v]
            rw [dite_eq_left (by dsimp [e]; omega), dite_eq_left (by dsimp [e]; omega)]; rfl
          · rw [higherBlockTransition_val_apply_of P (hrel j)]
            have h1 : v (e.symm (Fin.natAdd k j)).castSucc = (w j.castSucc).1 (Fin.last k) := by
              rw [show (e.symm (Fin.natAdd k j)).castSucc = ⟨j.1 + k, by omega⟩ from
                Fin.ext (by dsimp [e]; omega)]
              exact hv_eq 0 j.1 k (Nat.le_of_lt j.2) le_rfl (Nat.sub_self k)
            have h2 : v (e.symm (Fin.natAdd k j)).succ = (w j.succ).1 (Fin.last k) := by
              rw [show (e.symm (Fin.natAdd k j)).succ = ⟨(j.1 + 1) + k, by omega⟩ from
                Fin.ext (by dsimp [e]; omega)]
              exact hv_eq 0 (j.1 + 1) k j.2 le_rfl (Nat.sub_self k)
            rw [h1, h2]
        rw [hprod_split, mul_assoc]
      · push Not at hrel; obtain ⟨j₀, hj₀⟩ := hrel
        have hzero_lhs : ∏ j : Fin m,
            ((higherBlockTransition P k).val (w j.castSucc) (w j.succ) : ℝ≥0∞) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j₀)
            (by rw [higherBlockTransition_val_apply_of_not P hj₀, ENNReal.coe_zero])
        have hpre_empty : higherBlockMarkovChainHomeomorph P k ⁻¹'
            oneSidedCylinder (higherBlockTransition P k).val.supportRel w = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
            simp only [Set.mem_preimage, mem_oneSidedCylinder_iff,
              higherBlockMarkovChainHomeomorph_val_apply] at hx
            exact hj₀ ((higherBlockRel_iff _).mpr fun r ↦ by
              have h1 := congrArg (fun u : HigherBlockWord P.val.supportRel k ↦ u.1 r.succ)
                (hx j₀.castSucc)
              have h2 := congrArg (fun u : HigherBlockWord P.val.supportRel k ↦ u.1 r.castSucc)
                (hx j₀.succ)
              simp only [higherBlockAt_val_apply, Fin.val_succ, Fin.val_castSucc] at h1 h2
              rw [← h1, ← h2]; exact congrArg x.1 (by omega))
        rw [hzero_lhs, mul_zero, hpre_empty, measure_empty]
  · rw [Measure.map_apply (measurable_higherBlockMarkovChainHomeomorph P k) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, measure_univ]

/-- `higherBlockMarkovChainHomeomorph P k` is measure-preserving between `sftMarkovMeasure`s. -/
theorem measurePreserving_higherBlockMarkovChainHomeomorph {A : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (k : ℕ) :
    MeasurePreserving (higherBlockMarkovChainHomeomorph P k)
      (sftMarkovMeasure P p.toMeasure)
      (sftMarkovMeasure (higherBlockTransition P k) (higherBlockStationaryPMF P p k).toMeasure) :=
  ⟨measurable_higherBlockMarkovChainHomeomorph P k,
    (sftMarkovMeasure_higherBlockTransition_eq_map P p k).symm⟩

private lemma eq_rec_measurePreserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {T₁ T₂ : X → X → Prop} (hT : T₁ = T₂) {μ : Measure Y}
    {ν : Measure (OneSidedMarkovSpace T₁)} {f : Y → OneSidedMarkovSpace T₁}
    (hf : MeasurePreserving f μ ν) :
    MeasurePreserving (fun y ↦ ⟨(f y).1, hT ▸ (f y).2⟩ : Y → OneSidedMarkovSpace T₂) μ
      (hT ▸ ν) := by subst hT; exact hf

/-- `higherBlockMarkovHomeomorph P.val.supportRel k` is measure-preserving for
`sftMarkovMeasure`. -/
theorem measurePreserving_higherBlockMarkovHomeomorph {A : Type*} [Fintype A] [DecidableEq A]
    [TopologicalSpace A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) (k : ℕ) :
    MeasurePreserving (higherBlockMarkovHomeomorph P.val.supportRel k)
      (sftMarkovMeasure P p.toMeasure)
      (higherBlockTransition_supportRel P k ▸
        sftMarkovMeasure (higherBlockTransition P k)
          (higherBlockStationaryPMF P p k).toMeasure) := by
  have hmp := eq_rec_measurePreserving (higherBlockTransition_supportRel P k)
    (measurePreserving_higherBlockMarkovChainHomeomorph P p k)
  rwa [show (fun y ↦ ⟨((higherBlockMarkovChainHomeomorph P k) y).1,
      higherBlockTransition_supportRel P k ▸ ((higherBlockMarkovChainHomeomorph P k) y).2⟩ :
      OneSidedMarkovSpace P.val.supportRel →
        OneSidedMarkovSpace (higherBlockAdj P.val.supportRel k)) =
      higherBlockMarkovHomeomorph P.val.supportRel k from funext fun _ ↦ Subtype.ext rfl] at hmp

end HigherBlockMeasurePreserving

/-! ### 4. Curtis–Hedlund–Lyndon 1-Block Factor Reduction (`\label{remhigher}`) -/

section CurtisHedlundLyndonOneBlockReduction

private lemma extendHigherBlockWord {A : Type*} [Fintype A] {T : A → A → Prop} {m n : ℕ}
    (hn : Fintype.card A = n) (u : HigherBlockWord T (m + n + 1)) :
    ∃ x : OneSidedMarkovSpace T, ∀ (t : ℕ) (ht : t ≤ m + 1), x.1 t = u.1 ⟨t, by omega⟩ := by
  classical
  have hlt : Fintype.card A < Fintype.card (Fin (n + 1)) := by rw [hn, Fintype.card_fin]; omega
  obtain ⟨r₁, r₂, hrne, hreq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun r : Fin (n + 1) ↦ u.1 ⟨m + 1 + r.1, by omega⟩) hlt
  have hpair : ∃ s p : ℕ, ∃ (_ : m + 1 ≤ s) (_ : 0 < p) (hsp : s + p ≤ m + n + 1),
      u.1 ⟨s, by omega⟩ = u.1 ⟨s + p, by omega⟩ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrne) with h12 | h21
    · exact ⟨m + 1 + r₁.1, r₂.1 - r₁.1, by omega, by omega, by omega, by
        simpa [show m + 1 + r₁.1 + (r₂.1 - r₁.1) = m + 1 + r₂.1 by omega] using hreq⟩
    · exact ⟨m + 1 + r₂.1, r₁.1 - r₂.1, by omega, by omega, by omega, by
        simpa [show m + 1 + r₂.1 + (r₁.1 - r₂.1) = m + 1 + r₁.1 by omega] using hreq.symm⟩
  obtain ⟨s, p, hs_ge, hp_pos, hsp_le, hloop⟩ := hpair
  let idx : ℕ → ℕ := fun t ↦ if t < s then t else s + (t - s) % p
  have hidx_le (t) : idx t ≤ s + p - 1 := by
    dsimp only [idx]; split_ifs
    · omega
    · have := Nat.mod_lt (t - s) hp_pos; omega
  have hidx_lt (t) : idx t < m + n + 2 := lt_of_le_of_lt (hidx_le t) (by omega)
  have hidx_le_s (t) (ht : t ≤ s) : idx t = t := by
    dsimp only [idx]; split_ifs
    · rfl
    · simp [show t = s by omega]
  have heq (a b : ℕ) (ha : a < m + n + 2) (hb : b < m + n + 2) (hab : a = b) :
      (⟨a, ha⟩ : Fin (m + n + 2)) = ⟨b, hb⟩ := Fin.ext hab
  have hx_adm (t) : T (u.1 ⟨idx t, hidx_lt t⟩) (u.1 ⟨idx (t + 1), hidx_lt (t + 1)⟩) := by
    by_cases ht : t < s
    · rw [heq _ _ _ (by omega) (hidx_le_s t ht.le), heq _ _ _ (by omega) (hidx_le_s (t + 1) ht)]
      exact u.2 ⟨t, by omega⟩
    · let q := (t - s) % p
      have hq : q < p := Nat.mod_lt (t - s) hp_pos
      have hidx_t : idx t = s + q := by dsimp only [idx]; split_ifs; rfl
      have hidx_succ : idx (t + 1) = s + (q + 1) % p := by
        dsimp only [idx]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          show t + 1 - s = (t - s) + 1 by omega, ← Nat.mod_add_mod]
      by_cases hq1 : q + 1 < p
      · have hsucc_eq : idx (t + 1) = s + q + 1 := by
          rw [hidx_succ, Nat.mod_eq_of_lt hq1]; omega
        rw [heq _ _ _ (by omega) hidx_t, heq _ _ _ (by omega) hsucc_eq]
        exact u.2 ⟨s + q, by omega⟩
      · have hsucc_eq : idx (t + 1) = s := by
          rw [hidx_succ, show q + 1 = p by omega, Nat.mod_self, add_zero]
        rw [heq _ _ _ (by omega) hidx_t, heq _ _ _ (by omega) hsucc_eq, hloop,
          heq (s + p) (s + q + 1) _ (by omega) (by omega)]
        exact u.2 ⟨s + q, by omega⟩
  exact ⟨⟨fun t ↦ u.1 ⟨idx t, hidx_lt t⟩, hx_adm⟩,
    fun t ht ↦ congrArg u.1 (Fin.ext (hidx_le_s t (by omega)))⟩

private lemma iterate_shift_equiv {A B : Type*} {T : A → A → Prop} {T' : B → B → Prop}
    (Φ : OneSidedMarkovSpace T → OneSidedMarkovSpace T')
    (hΦ_equiv : ∀ x, Φ (oneSidedMarkovShift T x) = oneSidedMarkovShift T' (Φ x)) :
    ∀ (r : ℕ) (x : OneSidedMarkovSpace T),
      Φ ((oneSidedMarkovShift T)^[r] x) = (oneSidedMarkovShift T')^[r] (Φ x)
  | 0, _ => rfl
  | r + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hΦ_equiv,
      iterate_shift_equiv Φ hΦ_equiv r x]

/-- **Curtis–Hedlund–Lyndon 1-block factor reduction (`\label{remhigher}`, `main.tex:188-196`)**:
every continuous shift-equivariant map `Φ : OneSidedMarkovSpace T → OneSidedMarkovSpace T'`
between finite-alphabet one-sided SFTs factors through `higherBlockMarkovHomeomorph T k` via a
`1`-block factor map `oneSidedFactorMap π hπ` for some `k : ℕ`. -/
theorem exists_oneSidedFactorMap_comp_higherBlockMarkovHomeomorph
    {A B : Type*} [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B]
    {T : A → A → Prop} {T' : B → B → Prop}
    (Φ : OneSidedMarkovSpace T → OneSidedMarkovSpace T')
    (hΦ_cont : Continuous Φ)
    (hΦ_equiv : ∀ x, Φ (oneSidedMarkovShift T x) = oneSidedMarkovShift T' (Φ x)) :
    ∃ (k : ℕ) (π : HigherBlockWord T k → B)
      (hπ : ∀ u v, higherBlockAdj T k u v → T' (π u) (π v)),
      ∀ x, Φ x = oneSidedFactorMap π hπ (higherBlockMarkovHomeomorph T k x) := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let X := SymbolicDynamics.FullShift.oneSidedMarkovShift (_root_.Matrix.transitionMatrix ℕ T)
  have hM_mem (ω : ℕ → A) : ω ∈ X ↔ ω ∈ oneSidedMarkovSet T := by
    simp [X, SymbolicDynamics.FullShift.mem_oneSidedMarkovShift_iff, mem_oneSidedMarkovSet_iff,
      isOneSidedMarkovAdmissible_iff]
  let eT : ↥X ≃ₜ OneSidedMarkovSpace T :=
    { toFun := fun ω ↦ ⟨ω.1, (hM_mem ω.1).mp ω.2⟩
      invFun := fun x ↦ ⟨x.1, (hM_mem x.1).mpr x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := continuous_subtype_val.subtype_mk _ }
  let Ψ : ↥X → ℕ → B := fun ω ↦ (Φ (eT ω)).1
  have hΨ_equiv : SymbolicDynamics.FullShift.IsShiftEquivariant X Ψ :=
    (SymbolicDynamics.FullShift.isShiftEquivariant_iff).mpr fun g ω ↦ by
      have heT_shift : eT (X.restrictShift g ω) = (oneSidedMarkovShift T)^[g] (eT ω) := by
        ext r; simp [eT, SymbolicDynamics.FullShift.shift_apply,
          oneSidedMarkovShift_iterate_val_apply, add_comm g r]
      simp only [Ψ, heT_shift, iterate_shift_equiv Φ hΦ_equiv g (eT ω)]
      ext r; simp [SymbolicDynamics.FullShift.shift_apply,
        oneSidedMarkovShift_iterate_val_apply, add_comm g r]
  obtain ⟨U, f₀, hΨ_eq⟩ :=
    (SymbolicDynamics.FullShift.continuous_and_isShiftEquivariant_iff_restricted X Ψ).mp
      ⟨continuous_subtype_val.comp (hΦ_cont.comp eT.continuous), hΨ_equiv⟩
  have hΦ_local (x₁ x₂ : OneSidedMarkovSpace T) (hagree : ∀ t ∈ U, x₁.1 t = x₂.1 t) :
      (Φ x₁).1 0 = (Φ x₂).1 0 := by
    change Ψ (eT.symm x₁) 0 = Ψ (eT.symm x₂) 0
    rw [hΨ_eq, SymbolicDynamics.FullShift.Subshift.restrictedSlidingBlockCode_apply,
      SymbolicDynamics.FullShift.Subshift.restrictedSlidingBlockCode_apply]
    congr 1; exact Subtype.ext (funext fun u ↦ by simpa [eT] using hagree u.1 u.2)
  let m : ℕ := U.sup id; let n : ℕ := Fintype.card A; let k : ℕ := m + n + 1
  let extW : HigherBlockWord T k → OneSidedMarkovSpace T := fun u ↦
    (extendHigherBlockWord (m := m) (n := n) rfl u).choose
  have hextW (u t) (ht : t ≤ m + 1) : (extW u).1 t = u.1 ⟨t, by omega⟩ :=
    (extendHigherBlockWord (m := m) (n := n) rfl u).choose_spec t ht
  let π : HigherBlockWord T k → B := fun u ↦ (Φ (extW u)).1 0
  have hπ (u v) (huv : higherBlockAdj T k u v) : T' (π u) (π v) := by
    have heqv := hΦ_local (oneSidedMarkovShift T (extW u)) (extW v) fun t ht ↦ by
      have htm : t ≤ m := Finset.le_sup (f := id) ht
      rw [oneSidedMarkovShift_val_apply, hextW u (t + 1) (by omega), hextW v t (by omega)]
      exact (higherBlockRel_iff T).mp huv.1 ⟨t, by omega⟩
    have hstep := (Φ (extW u)).2 0
    rwa [zero_add, ← show (Φ (oneSidedMarkovShift T (extW u))).1 0 = (Φ (extW u)).1 1 by
      rw [hΦ_equiv]; rfl, heqv] at hstep
  refine ⟨k, π, hπ, fun x ↦ Subtype.ext (funext fun r ↦ ?_)⟩
  have hagree : ∀ t ∈ U, ((oneSidedMarkovShift T)^[r] x).1 t =
      (extW (higherBlockAt k x r)).1 t := fun t ht ↦ by
    have htm : t ≤ m := Finset.le_sup (f := id) ht
    rw [oneSidedMarkovShift_iterate_val_apply, hextW (higherBlockAt k x r) t (by omega),
      higherBlockAt_val_apply, add_comm t r]
  rw [show (Φ x).1 r = (Φ ((oneSidedMarkovShift T)^[r] x)).1 0 by
    rw [iterate_shift_equiv Φ hΦ_equiv r x, oneSidedMarkovShift_iterate_val_apply, zero_add],
    hΦ_local _ _ hagree]; rfl

/-- **Measure-theoretic 1-block factor reduction for SFT Markov measures**: every continuous
shift-equivariant map `Φ` out of `sftMarkovMeasure P p.toMeasure` pushes the Markov measure forward
to the `1`-block factor of the higher-block Markov measure `higherBlockTransition P k`. -/
theorem map_eq_map_oneSidedFactorMap_higherBlockTransition
    {A B : Type*} [Fintype A] [DecidableEq A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B]
    (P : _root_.Matrix.rowStochastic ℝ≥0 A) (p : PMF A) {T' : B → B → Prop}
    (Φ : OneSidedMarkovSpace P.val.supportRel → OneSidedMarkovSpace T')
    (hΦ_cont : Continuous Φ)
    (hΦ_equiv : ∀ x, Φ (oneSidedMarkovShift P.val.supportRel x) = oneSidedMarkovShift T' (Φ x)) :
    ∃ (k : ℕ) (π : HigherBlockWord P.val.supportRel k → B)
      (hπ : ∀ u v, (higherBlockTransition P k).val.supportRel u v → T' (π u) (π v)),
      (∀ x, Φ x = oneSidedFactorMap π hπ (higherBlockMarkovChainHomeomorph P k x)) ∧
      (sftMarkovMeasure P p.toMeasure).map Φ =
        (sftMarkovMeasure (higherBlockTransition P k)
          (higherBlockStationaryPMF P p k).toMeasure).map (oneSidedFactorMap π hπ) := by
  obtain ⟨k, π, hπ₀, hΦ⟩ :=
    exists_oneSidedFactorMap_comp_higherBlockMarkovHomeomorph Φ hΦ_cont hΦ_equiv
  let hπ : ∀ u v, (higherBlockTransition P k).val.supportRel u v → T' (π u) (π v) :=
    fun u v h ↦ hπ₀ u v (higherBlockTransition_supportRel P k ▸ h)
  have hfac : Φ = oneSidedFactorMap π hπ ∘ higherBlockMarkovChainHomeomorph P k :=
    funext fun x ↦ hΦ x ▸ Subtype.ext (funext fun _ ↦ rfl)
  refine ⟨k, π, hπ, fun x ↦ congrFun hfac x, ?_⟩
  rw [hfac, ← Measure.map_map (measurable_oneSidedFactorMap π hπ)
    (measurable_higherBlockMarkovChainHomeomorph P k),
    ← sftMarkovMeasure_higherBlockTransition_eq_map P p k]

/-- **Stationary irreducible 1-block factor reduction**: specialization of
`map_eq_map_oneSidedFactorMap_higherBlockTransition` to `stationaryPMF P hP`. -/
theorem map_eq_map_oneSidedFactorMap_higherBlockTransition_stationaryPMF
    {A B : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace B] [DiscreteTopology B] [MeasurableSpace B]
    {P : _root_.Matrix.rowStochastic ℝ≥0 A} (hP : Matrix.rowStochastic.IsIrreducible P)
    {T' : B → B → Prop}
    (Φ : OneSidedMarkovSpace P.val.supportRel → OneSidedMarkovSpace T')
    (hΦ_cont : Continuous Φ)
    (hΦ_equiv : ∀ x, Φ (oneSidedMarkovShift P.val.supportRel x) = oneSidedMarkovShift T' (Φ x)) :
    ∃ (k : ℕ) (π : HigherBlockWord P.val.supportRel k → B)
      (hπ : ∀ u v, (higherBlockTransition P k).val.supportRel u v → T' (π u) (π v)),
      have : Nonempty (HigherBlockWord P.val.supportRel k) := nonempty_higherBlockWord P k
      (∀ x, Φ x = oneSidedFactorMap π hπ (higherBlockMarkovChainHomeomorph P k x)) ∧
      (sftMarkovMeasure P (Matrix.rowStochastic.stationaryPMF P hP).toMeasure).map Φ =
        (sftMarkovMeasure (higherBlockTransition P k)
          (Matrix.rowStochastic.stationaryPMF (higherBlockTransition P k)
            (IsIrreducible.higherBlockTransition hP k)).toMeasure).map
          (oneSidedFactorMap π hπ) := by
  obtain ⟨k, π, hπ, hfac, hmap⟩ :=
    map_eq_map_oneSidedFactorMap_higherBlockTransition P
      (Matrix.rowStochastic.stationaryPMF P hP) Φ hΦ_cont hΦ_equiv
  have : Nonempty (HigherBlockWord P.val.supportRel k) := nonempty_higherBlockWord P k
  refine ⟨k, π, hπ, hfac, ?_⟩
  rw [hmap, higherBlockStationaryPMF_eq_stationaryPMF hP k]

end CurtisHedlundLyndonOneBlockReduction

end Dynamics

end Papers.arxiv_2101_00608
