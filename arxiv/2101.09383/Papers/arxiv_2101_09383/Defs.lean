module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
James T. Campbell, Alexandra Deane, and Anthony Quas, "The Lightning Model", arXiv:2101.09383,
https://arxiv.org/abs/2101.09383. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith

/-!
# The Lightning Model: Core Definitions, Paths, Clusters, and Basic Symmetries

Formalization of Section 2 (and the $\epsilon = 1$ strong-percolation observation in the abstract)
of James T. Campbell, Alexandra Deane, and Anthony Quas, *The Lightning Model*
(`Lightning_Model_revise_jtp.tex`, `arXiv:2101.09383`).

## Main declarations

- **Base lattice and directed edges**: `Vertex`, `baseGraph`, `baseDigraph`, `DirEdge`,
  `flipEdge` (in `namespace Papers.arxiv_2101_09383`).
- **Vertex configurations and Lebesgue product measure**: `VertexConfig`, `unitLebesgue`,
  `map_coe_unitLebesgue`, `measurePreserving_symm_unitLebesgue`, `integral_unitLebesgue`,
  `vertexMeasure`, `iIndepFun_eval_vertexMeasure`.
- **Edge configurations, potential-to-edge map, and lightning measure**: `EdgeConfig`, `edgeMap`,
  `measurable_edgeMap`, `edgeMap_mono`, `lightningMeasure`.
- **Paths, reachability, clusters, percolation events, König characterization, and measurability**:
  `toDigraph`, `Reaches`, `IsSimpleDirPath`, `reaches_iff_exists_isSimpleDirPath`, `BiConnected`,
  `strongCluster`, `strongCluster_eq_scc_carrier`, `outSet`, `inSet`, `weakPercEvent`,
  `strongPercEvent`, `attractInfEvent`, `mem_weakPercEvent_iff_exists_infPath`,
  `measurableSet_reaches`, `measurableSet_biConnected`, `measurableSet_weakPercEvent`,
  `measurableSet_strongPercEvent`, `measurableSet_attractInfEvent`.
- **Monotonicity, mirror symmetry, and $\epsilon = 1$ strong percolation**:
  `lightningMeasure_mono_of_isUpperSet`, `weakPercProb_mono`, `weakPercProb_real_mono`,
  `strongPercProb_mono`, `strongPercProb_real_mono`, `mirrorEdgeConfig`, `vertexInvolution`,
  `edgeMap_vertexInvolution`, `measurePreserving_vertexInvolution`,
  `measurePreserving_mirrorEdgeConfig`, `mirrorEdgeConfig_preimage_weakPercEvent`,
  `lightningMeasure_weakPercEvent_eq_attractInfEvent`,
  `lightningMeasure_real_weakPercEvent_eq_attractInfEvent`,
  `lightningMeasure_one_strongPercEvent`, `lightningMeasure_one_weakPercEvent`.

## Source correspondence

- `Lightning_Model_revise_jtp.tex` (``):
  - ``: `Vertex`, `baseGraph`, `baseDigraph`, `DirEdge`, `flipEdge`,
    `VertexConfig`, `unitLebesgue`, `vertexMeasure`, `EdgeConfig`, `edgeMap`, `lightningMeasure`,
    `toDigraph`, `Reaches`, `IsSimpleDirPath`, `reaches_iff_exists_isSimpleDirPath`, `BiConnected`,
    `strongCluster`, `strongCluster_eq_scc_carrier`, `outSet`, `inSet`, `weakPercEvent`,
    `strongPercEvent`, `attractInfEvent`, `mem_weakPercEvent_iff_exists_infPath`, and
    measurability theorems (``).
  - ``: `` (`edgeMap_mono`), ``
    (`weakPercProb_mono`, `weakPercProb_real_mono`, `strongPercProb_mono`,
    `strongPercProb_real_mono`), and ``
    (`mirrorEdgeConfig`, `vertexInvolution`, `edgeMap_vertexInvolution`,
    `measurePreserving_vertexInvolution`, `measurePreserving_mirrorEdgeConfig`,
    `mirrorEdgeConfig_preimage_weakPercEvent`, `lightningMeasure_weakPercEvent_eq_attractInfEvent`,
    `lightningMeasure_real_weakPercEvent_eq_attractInfEvent`).
  - Abstract ($\epsilon = 1$ a.s. strong percolation): `lightningMeasure_one_strongPercEvent`,
    `lightningMeasure_one_weakPercEvent`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Relation
open scoped ENNReal

namespace Papers.arxiv_2101_09383

/-! ### Base Lattice and Directed Edges -/

section BaseLattice

/-- Vertex set $\mathbb{Z}^2$ of the two-dimensional integer lattice. -/
abbrev Vertex : Type := Fin 2 → ℤ

/-- Underlying undirected nearest-neighbor graph on $\mathbb{Z}^2$. -/
def baseGraph : SimpleGraph Vertex := SimpleGraph.intLatticeGraph 2
lemma baseGraph_def : baseGraph = SimpleGraph.intLatticeGraph 2 := rfl

/-- Adjacency in `baseGraph` is unit $\ell_1$ distance on $\mathbb{Z}^2$. -/
@[grind =]
theorem baseGraph_adj (a b : Vertex) : baseGraph.Adj a b ↔ ∑ i : Fin 2, |a i - b i| = 1 :=
  SimpleGraph.intLatticeGraph_adj

/-- Decidable adjacency on `baseGraph`. -/
instance instDecidableRelBaseGraphAdj : DecidableRel baseGraph.Adj :=
  SimpleGraph.instDecidableRelIntLatticeGraphAdj 2

/-- Finite neighbor set instance on `baseGraph` inherited from `SimpleGraph.intLatticeGraph 2`. -/
instance instFintypeBaseGraphNeighborSet (a : Vertex) : Fintype (baseGraph.neighborSet a) :=
  SimpleGraph.instFintypeIntLatticeGraphNeighborSet 2 a

/-- `baseGraph` is connected. -/
theorem baseGraph_connected : baseGraph.Connected := SimpleGraph.connected_intLatticeGraph 2

/-- Underlying bidirectional nearest-neighbor digraph $\overrightarrow{G}$ on $\mathbb{Z}^2$. -/
def baseDigraph : Digraph Vertex := baseGraph.toDigraph
lemma baseDigraph_def : baseDigraph = baseGraph.toDigraph := rfl

/-- Adjacency in `baseDigraph` coincides with adjacency in `baseGraph`. -/
@[simp, grind =]
theorem baseDigraph_adj (a b : Vertex) : baseDigraph.Adj a b ↔ baseGraph.Adj a b :=
  SimpleGraph.toDigraph_adj baseGraph a b

/-- Nearest-neighbor directed edge set
$E = \{(a, a \pm e_i) : a \in \mathbb{Z}^2, i \in \{0, 1\}\}$. -/
abbrev DirEdge : Type := {e : Vertex × Vertex // baseGraph.Adj e.1 e.2}

/-- Reversal of a directed nearest-neighbor edge $(a, b) \mapsto (b, a)$. -/
def flipEdge (e : DirEdge) : DirEdge := ⟨(e.1.2, e.1.1), e.2.symm⟩
lemma flipEdge_def (e : DirEdge) : flipEdge e = ⟨(e.1.2, e.1.1), e.2.symm⟩ := rfl

/-- Underlying vertex pair of a flipped directed edge. -/
@[simp, grind =] theorem flipEdge_val (e : DirEdge) : (flipEdge e).1 = (e.1.2, e.1.1) := rfl

/-- Flipping a directed edge twice returns the original edge. -/
@[simp, grind =] theorem flipEdge_flipEdge (e : DirEdge) : flipEdge (flipEdge e) = e :=
  Subtype.ext rfl

/-- `flipEdge` is an involution on `DirEdge`. -/
theorem flipEdge_involutive : Function.Involutive flipEdge := flipEdge_flipEdge

/-- `flipEdge` is injective on `DirEdge`. -/
theorem flipEdge_injective : Function.Injective flipEdge := flipEdge_involutive.injective

/-- `flipEdge` is bijective on `DirEdge`. -/
theorem flipEdge_bijective : Function.Bijective flipEdge := flipEdge_involutive.bijective

/-- Two directed edges have equal reversals if and only if they are equal. -/
@[simp] theorem flipEdge_inj {e₁ e₂ : DirEdge} : flipEdge e₁ = flipEdge e₂ ↔ e₁ = e₂ :=
  flipEdge_injective.eq_iff

end BaseLattice

/-! ### Vertex Configurations and Product Lebesgue Measure -/

section VertexSpace

/-- Vertex configuration space $\mathbb{V} = [0, 1]^{\mathbb{Z}^2}$. -/
abbrev VertexConfig : Type := Vertex → unitInterval

/-- Canonical Lebesgue probability measure on the unit interval $[0, 1]$. -/
noncomputable def unitLebesgue : Measure unitInterval := Measure.comap Subtype.val volume
theorem unitLebesgue_def : unitLebesgue = Measure.comap Subtype.val volume := rfl

/-- `unitLebesgue` coincides with the canonical subtype `volume` measure on `unitInterval`. -/
theorem unitLebesgue_eq_volume : unitLebesgue = volume := unitInterval.volume_def.symm

/-- `unitLebesgue` is a probability measure on `unitInterval`. -/
instance instIsProbabilityMeasureUnitLebesgue : IsProbabilityMeasure unitLebesgue := by
  rw [unitLebesgue_eq_volume]; infer_instance

/-- Every singleton has zero measure under `unitLebesgue`. -/
instance instNullSingletonClassUnitLebesgue : NullSingletonClass unitLebesgue := by
  rw [unitLebesgue_eq_volume]; infer_instance

/-- Pushing `unitLebesgue` forward along the inclusion $[0, 1] \hookrightarrow \mathbb{R}$ gives
Lebesgue measure restricted to $[0, 1]$. -/
theorem map_coe_unitLebesgue :
    unitLebesgue.map Subtype.val = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [unitLebesgue_eq_volume]; exact unitInterval.measurePreserving_coe.map_eq

/-- Central reflection $t \mapsto 1 - t$ preserves `unitLebesgue`. -/
theorem measurePreserving_symm_unitLebesgue :
    MeasurePreserving unitInterval.symm unitLebesgue unitLebesgue := by
  rw [unitLebesgue_eq_volume]; exact unitInterval.measurePreserving_symm

/-- Integration against `unitLebesgue` equals the interval integral over $[0, 1]$. -/
theorem integral_unitLebesgue (f : ℝ → ℝ) :
    ∫ x : unitInterval, f x ∂unitLebesgue = ∫ x in (0 : ℝ)..1, f x := by
  rw [unitLebesgue_def, integral_subtype_comap measurableSet_Icc f, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- Lebesgue product probability measure $\lambda$ on $\mathbb{V} = [0, 1]^{\mathbb{Z}^2}$. -/
noncomputable def vertexMeasure : Measure VertexConfig :=
  Measure.infinitePi (fun _ : Vertex ↦ unitLebesgue)
theorem vertexMeasure_def :
    vertexMeasure = Measure.infinitePi (fun _ : Vertex ↦ unitLebesgue) := rfl

/-- `vertexMeasure` is a probability measure on `VertexConfig`. -/
instance instIsProbabilityMeasureVertexMeasure : IsProbabilityMeasure vertexMeasure := by
  rw [vertexMeasure_def]; infer_instance

/-- Each coordinate evaluation $\phi \mapsto \phi_a$ has distribution `unitLebesgue` under
`vertexMeasure`. -/
@[simp]
theorem map_eval_vertexMeasure (a : Vertex) :
    vertexMeasure.map (fun φ : VertexConfig ↦ φ a) = unitLebesgue := by
  rw [vertexMeasure_def]; exact Measure.infinitePi_map_eval (fun _ : Vertex ↦ unitLebesgue) a

/-- The vertex potentials $(\phi_a)_{a \in \mathbb{Z}^2}$ are mutually independent under
`vertexMeasure`. -/
theorem iIndepFun_eval_vertexMeasure :
    iIndepFun (fun a (φ : VertexConfig) ↦ φ a) vertexMeasure := by
  rw [vertexMeasure_def]
  exact iIndepFun_infinitePi (P := fun _ : Vertex ↦ unitLebesgue) (X := fun _ x ↦ x)
    (fun _ ↦ measurable_id)

end VertexSpace

/-! ### Edge Configurations, Potential-to-Edge Map, and Lightning Measure -/

section EdgeSpace

/-- Edge configuration space $\mathbb{E} = \{\bullet, \to\}^E$, where `true` represents an open
directed edge and `false` represents a closed edge, ordered pointwise with `false < true`. -/
abbrev EdgeConfig : Type := DirEdge → Bool

/-- Pointwise order characterization on `EdgeConfig`: `ω₁ ≤ ω₂` holds if and only if every open
edge of `ω₁` is open in `ω₂`. -/
theorem edgeConfig_le_iff {ω₁ ω₂ : EdgeConfig} :
    ω₁ ≤ ω₂ ↔ ∀ e : DirEdge, ω₁ e = true → ω₂ e = true :=
  ⟨fun h e he ↦ Bool.le_iff_imp.mp (h e) he, fun h e ↦ Bool.le_iff_imp.mpr (h e)⟩

/-- Potential-to-edge map $f_\epsilon : \mathbb{V} \to \mathbb{E}$, opening directed edge
$(a, b)$ when $\phi_b < \phi_a + \epsilon$. -/
noncomputable def edgeMap (ε : ℝ) (φ : VertexConfig) : EdgeConfig := by
  classical
  exact fun e ↦ decide ((φ e.1.2 : ℝ) < (φ e.1.1 : ℝ) + ε)

/-- Definitional unfolding of `edgeMap`. -/
theorem edgeMap_def (ε : ℝ) (φ : VertexConfig) :
    edgeMap ε φ = fun e ↦ @decide ((φ e.1.2 : ℝ) < (φ e.1.1 : ℝ) + ε) (Classical.propDecidable _) :=
  rfl

/-- An edge $e = (a, b)$ is open in `edgeMap ε φ` if and only if $\phi_b < \phi_a + \epsilon$. -/
@[simp, grind =]
theorem edgeMap_apply_eq_true (ε : ℝ) (φ : VertexConfig) (e : DirEdge) :
    edgeMap ε φ e = true ↔ (φ e.1.2 : ℝ) < (φ e.1.1 : ℝ) + ε := by
  classical simp [edgeMap]

/-- An edge $e = (a, b)$ is closed in `edgeMap ε φ` if and only if $\phi_a + \epsilon \le \phi_b$.
-/
@[simp, grind =]
theorem edgeMap_apply_eq_false (ε : ℝ) (φ : VertexConfig) (e : DirEdge) :
    edgeMap ε φ e = false ↔ (φ e.1.1 : ℝ) + ε ≤ (φ e.1.2 : ℝ) := by
  classical simp [edgeMap]

/-- The potential-to-edge map `edgeMap ε : VertexConfig → EdgeConfig` is measurable for every
$\epsilon \in \mathbb{R}$. -/
theorem measurable_edgeMap (ε : ℝ) : Measurable (edgeMap ε) := by
  classical
  refine measurable_pi_iff.mpr fun e ↦ ?_
  have hset : MeasurableSet {φ : VertexConfig | (φ e.1.2 : ℝ) < (φ e.1.1 : ℝ) + ε} :=
    measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply e.1.2))
      ((measurable_subtype_coe.comp (measurable_pi_apply e.1.1)).add_const ε)
  have heq : (fun φ : VertexConfig ↦ edgeMap ε φ e) =
      fun φ ↦ if (φ e.1.2 : ℝ) < (φ e.1.1 : ℝ) + ε then true else false := by
    ext φ
    split_ifs with h
    · exact (edgeMap_apply_eq_true ε φ e).mpr h
    · exact (edgeMap_apply_eq_false ε φ e).mpr (not_lt.mp h)
  rw [heq]
  exact Measurable.ite hset measurable_const measurable_const

/-- Monotonicity of `edgeMap`: increasing $\epsilon$ can only open additional directed edges. -/
theorem edgeMap_mono {ε ε' : ℝ} (h : ε ≤ ε') (φ : VertexConfig) :
    edgeMap ε φ ≤ edgeMap ε' φ := by
  rw [edgeConfig_le_iff]
  intro e he
  rw [edgeMap_apply_eq_true] at he ⊢
  linarith

/-- The Lightning Model probability measure $\mathbb{P}_\epsilon = \lambda \circ f_\epsilon^{-1}$
on `EdgeConfig`. -/
noncomputable def lightningMeasure (ε : ℝ) : Measure EdgeConfig :=
  vertexMeasure.map (edgeMap ε)

/-- Definitional unfolding of `lightningMeasure`. -/
theorem lightningMeasure_def (ε : ℝ) :
    lightningMeasure ε = vertexMeasure.map (edgeMap ε) := rfl

/-- `lightningMeasure ε` is a probability measure on `EdgeConfig` for every
$\epsilon \in \mathbb{R}$. -/
instance instIsProbabilityMeasureLightningMeasure (ε : ℝ) :
    IsProbabilityMeasure (lightningMeasure ε) := by
  rw [lightningMeasure_def]; infer_instance

end EdgeSpace

/-! ### Open Directed Subgraph, Paths, Clusters, and Percolation Events -/

section PathsAndClusters

/-- The open directed subgraph of $\overrightarrow{G}$ determined by an edge configuration
$\omega \in \mathbb{E}$. -/
def toDigraph (ω : EdgeConfig) : Digraph Vertex where
  Adj a b := ∃ h : baseGraph.Adj a b, ω ⟨(a, b), h⟩ = true

/-- Definitional unfolding of `toDigraph`. -/
lemma toDigraph_def (ω : EdgeConfig) :
    toDigraph ω = ⟨fun a b ↦ ∃ h : baseGraph.Adj a b, ω ⟨(a, b), h⟩ = true⟩ := rfl

/-- Adjacency characterization in `toDigraph ω`. -/
@[simp, grind =]
theorem toDigraph_adj (ω : EdgeConfig) (a b : Vertex) :
    (toDigraph ω).Adj a b ↔ ∃ h : baseGraph.Adj a b, ω ⟨(a, b), h⟩ = true := Iff.rfl

/-- Every open directed subgraph `toDigraph ω` is a subdigraph of `baseDigraph`. -/
theorem toDigraph_le_baseDigraph (ω : EdgeConfig) : toDigraph ω ≤ baseDigraph :=
  fun _ _ ⟨h, _⟩ ↦ (baseDigraph_adj _ _).mpr h

/-- `toDigraph` is monotone with respect to pointwise edge inclusion. -/
theorem toDigraph_mono : Monotone toDigraph :=
  fun _ _ hle _ _ ⟨h, hω⟩ ↦ ⟨h, edgeConfig_le_iff.mp hle _ hω⟩

/-- Directed reachability from `a` to `b` in `toDigraph ω`. -/
def Reaches (ω : EdgeConfig) (a b : Vertex) : Prop :=
  ReflTransGen (toDigraph ω).Adj a b

/-- Definitional unfolding of `Reaches`. -/
lemma reaches_def (ω : EdgeConfig) (a b : Vertex) :
    Reaches ω a b = ReflTransGen (toDigraph ω).Adj a b := rfl

/-- Every vertex reaches itself. -/
theorem reaches_refl (ω : EdgeConfig) (a : Vertex) : Reaches ω a a := ReflTransGen.refl

/-- Transitivity of directed reachability. -/
theorem reaches_trans {ω : EdgeConfig} {a b c : Vertex} (hab : Reaches ω a b)
    (hbc : Reaches ω b c) : Reaches ω a c := hab.trans hbc

/-- Single-step reachability from an open directed edge. -/
theorem reaches_of_adj {ω : EdgeConfig} {a b : Vertex} (h : (toDigraph ω).Adj a b) :
    Reaches ω a b := ReflTransGen.single h

/-- Reachability is monotone with respect to edge inclusion. -/
theorem reaches_mono {ω₁ ω₂ : EdgeConfig} (h : ω₁ ≤ ω₂) {a b : Vertex}
    (hr : Reaches ω₁ a b) : Reaches ω₂ a b :=
  ReflTransGen.mono (fun _ _ hadj ↦ toDigraph_mono h hadj) a b hr

/-- A finite simple directed path in `ω`: a duplicate-free list of vertices consecutive along open
directed edges of `toDigraph ω`. -/
def IsSimpleDirPath (ω : EdgeConfig) (p : List Vertex) : Prop :=
  p.Nodup ∧ p.IsChain (toDigraph ω).Adj

/-- Definitional unfolding of `IsSimpleDirPath`. -/
lemma isSimpleDirPath_def (ω : EdgeConfig) (p : List Vertex) :
    IsSimpleDirPath ω p = (p.Nodup ∧ p.IsChain (toDigraph ω).Adj) := rfl

/-- Characterization of `IsSimpleDirPath`. -/
@[simp, grind =]
theorem isSimpleDirPath_iff {ω : EdgeConfig} {p : List Vertex} :
    IsSimpleDirPath ω p ↔ p.Nodup ∧ p.IsChain (toDigraph ω).Adj := Iff.rfl

/-- Simple directed paths are preserved under adding open edges. -/
theorem isSimpleDirPath_mono {ω₁ ω₂ : EdgeConfig} (h : ω₁ ≤ ω₂) {p : List Vertex}
    (hp : IsSimpleDirPath ω₁ p) : IsSimpleDirPath ω₂ p :=
  ⟨hp.1, hp.2.imp fun _ _ hadj ↦ toDigraph_mono h hadj⟩

private lemma exists_prefix_split_of_mem {α : Type*} {l : List α} {x : α}
    (hx : x ∈ l) : ∃ A B : List α, l = A ++ x :: B ∧ x ∉ A := by
  classical
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    by_cases hax : a = x
    · exact hax ▸ ⟨[], t, rfl, by simp⟩
    · obtain ⟨A, B, hEq, hxA⟩ := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm hax))
      exact ⟨a :: A, B, by rw [hEq]; rfl, by simp [Ne.symm hax, hxA]⟩

private lemma reaches_of_isChain {ω : EdgeConfig} :
    ∀ {p : List Vertex} {a b : Vertex}, p.IsChain (toDigraph ω).Adj →
      p.head? = some a → p.getLast? = some b → Reaches ω a b
  | [], _, _, _, hhead, _ => by simp at hhead
  | [x], a, b, _, hhead, hlast => by
    have ha : x = a := by simpa using hhead
    have hb : x = b := by simpa using hlast
    rw [← ha, ← hb]; exact reaches_refl ω x
  | x :: y :: rest, a, b, hchain, hhead, hlast => by
    have ha : x = a := by simpa using hhead
    obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hchain
    have hlast' : (y :: rest).getLast? = some b := by
      simpa [List.getLast?_cons_cons] using hlast
    rw [← ha]
    exact (reaches_of_adj hxy).trans (reaches_of_isChain hrest rfl hlast')

/-- Reachability `Reaches ω a b` holds if and only if there is a simple directed path from `a` to
`b` in `toDigraph ω`. -/
theorem reaches_iff_exists_isSimpleDirPath (ω : EdgeConfig) (a b : Vertex) :
    Reaches ω a b ↔
      ∃ p : List Vertex, IsSimpleDirPath ω p ∧ p.head? = some a ∧ p.getLast? = some b := by
  classical
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[a], ⟨List.nodup_singleton a, List.isChain_singleton a⟩, rfl, rfl⟩
    | @tail c d _ hcd ih =>
      obtain ⟨p, hp, hhead, hlast⟩ := ih
      by_cases hd : d ∈ p
      · obtain ⟨A, B, hEq, _⟩ := exists_prefix_split_of_mem hd
        have hsub : List.Sublist (A ++ [d]) p := by
          rw [hEq]
          exact (List.Sublist.refl A).append (List.Sublist.cons_cons d (List.nil_sublist B))
        have hpref : A ++ [d] <+: p := ⟨B, by rw [hEq]; simp [List.append_assoc]⟩
        have hhead' : (A ++ [d]).head? = some a := by cases A <;> simp_all
        exact ⟨A ++ [d], ⟨hp.1.sublist hsub, hp.2.prefix hpref⟩, hhead', List.getLast?_concat⟩
      · refine ⟨p ++ [d], ⟨List.nodup_append.mpr
          ⟨hp.1, List.nodup_singleton d, fun x hx y hy hxy ↦ ?_⟩, ?_⟩, ?_,
          List.getLast?_concat⟩
        · rw [hxy, List.mem_singleton.mp hy] at hx; exact hd hx
        · rw [List.isChain_append]
          refine ⟨hp.2, List.isChain_singleton d, fun x hx y hy ↦ ?_⟩
          have hx' : c = x := by simpa [hlast] using hx
          have hy' : d = y := by simpa using hy
          rw [← hx', ← hy']; exact hcd
        · have hpne : p ≠ [] := by intro hnil; simp [hnil] at hhead
          rw [List.head?_append_of_ne_nil _ hpne, hhead]
  · rintro ⟨p, hp, hhead, hlast⟩
    exact reaches_of_isChain hp.2 hhead hlast

/-- Bidirectional connectivity $a \leftrightarrow b$: both `Reaches ω a b` and `Reaches ω b a`. -/
def BiConnected (ω : EdgeConfig) (a b : Vertex) : Prop := Reaches ω a b ∧ Reaches ω b a
lemma biConnected_def (ω : EdgeConfig) (a b : Vertex) :
    BiConnected ω a b = (Reaches ω a b ∧ Reaches ω b a) := rfl
@[simp, grind =] theorem biConnected_iff {ω : EdgeConfig} {a b : Vertex} :
    BiConnected ω a b ↔ Reaches ω a b ∧ Reaches ω b a := Iff.rfl

/-- Bidirectional connectivity is reflexive. -/
theorem biConnected_refl (ω : EdgeConfig) (a : Vertex) : BiConnected ω a a :=
  ⟨reaches_refl ω a, reaches_refl ω a⟩

/-- Bidirectional connectivity is symmetric. -/
theorem biConnected_symm {ω : EdgeConfig} {a b : Vertex} (h : BiConnected ω a b) :
    BiConnected ω b a := ⟨h.2, h.1⟩

/-- Bidirectional connectivity is transitive. -/
theorem biConnected_trans {ω : EdgeConfig} {a b c : Vertex} (hab : BiConnected ω a b)
    (hbc : BiConnected ω b c) : BiConnected ω a c :=
  ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- Bidirectional connectivity is monotone with respect to edge inclusion. -/
theorem biConnected_mono {ω₁ ω₂ : EdgeConfig} (h : ω₁ ≤ ω₂) {a b : Vertex}
    (hab : BiConnected ω₁ a b) : BiConnected ω₂ a b :=
  ⟨reaches_mono h hab.1, reaches_mono h hab.2⟩

/-- The strongly connected cluster $\{b \in \mathbb{Z}^2 : a \leftrightarrow b\}$ of $a$ in
$\omega$. -/
def strongCluster (ω : EdgeConfig) (a : Vertex) : Set Vertex := {b | BiConnected ω a b}
lemma strongCluster_def (ω : EdgeConfig) (a : Vertex) :
    strongCluster ω a = {b | BiConnected ω a b} := rfl
@[simp, grind =] theorem mem_strongCluster (ω : EdgeConfig) (a b : Vertex) :
    b ∈ strongCluster ω a ↔ BiConnected ω a b := Iff.rfl

/-- Every vertex belongs to its own strongly connected cluster. -/
theorem self_mem_strongCluster (ω : EdgeConfig) (a : Vertex) : a ∈ strongCluster ω a :=
  biConnected_refl ω a

/-- Strongly connected clusters grow monotonically with the edge configuration. -/
theorem strongCluster_mono (a : Vertex) : Monotone (fun ω ↦ strongCluster ω a) :=
  fun _ _ hle _ hb ↦ biConnected_mono hle hb

/-- `strongCluster ω a` coincides with the carrier of the strongly connected component of `a` in
`toDigraph ω`. -/
theorem strongCluster_eq_scc_carrier (ω : EdgeConfig) (a : Vertex) :
    strongCluster ω a = ((toDigraph ω).toSCC a).carrier := by
  ext b
  rw [mem_strongCluster, biConnected_iff, Digraph.SCC.mem_carrier, eq_comm, Digraph.toSCC_eq_iff]
  rfl

/-- The outward reachable set $\{b \in \mathbb{Z}^2 : a \to b\}$ of $a$ in $\omega$. -/
def outSet (ω : EdgeConfig) (a : Vertex) : Set Vertex := {b | Reaches ω a b}
lemma outSet_def (ω : EdgeConfig) (a : Vertex) : outSet ω a = {b | Reaches ω a b} := rfl
@[simp, grind =] theorem mem_outSet (ω : EdgeConfig) (a b : Vertex) :
    b ∈ outSet ω a ↔ Reaches ω a b := Iff.rfl

/-- Every vertex belongs to its own outward reachable set. -/
theorem self_mem_outSet (ω : EdgeConfig) (a : Vertex) : a ∈ outSet ω a := reaches_refl ω a

/-- Outward reachable sets grow monotonically with the edge configuration. -/
theorem outSet_mono (a : Vertex) : Monotone (fun ω ↦ outSet ω a) :=
  fun _ _ hle _ hb ↦ reaches_mono hle hb

/-- The strongly connected cluster of `a` is contained in its outward reachable set. -/
theorem strongCluster_subset_outSet (ω : EdgeConfig) (a : Vertex) :
    strongCluster ω a ⊆ outSet ω a := fun _ hb ↦ hb.1

/-- The attracting set $\{b \in \mathbb{Z}^2 : b \to a\}$ of $a$ in $\omega$. -/
def inSet (ω : EdgeConfig) (a : Vertex) : Set Vertex := {b | Reaches ω b a}
lemma inSet_def (ω : EdgeConfig) (a : Vertex) : inSet ω a = {b | Reaches ω b a} := rfl
@[simp, grind =] theorem mem_inSet (ω : EdgeConfig) (a b : Vertex) :
    b ∈ inSet ω a ↔ Reaches ω b a := Iff.rfl

/-- Every vertex belongs to its own attracting set. -/
theorem self_mem_inSet (ω : EdgeConfig) (a : Vertex) : a ∈ inSet ω a := reaches_refl ω a

/-- Attracting sets grow monotonically with the edge configuration. -/
theorem inSet_mono (a : Vertex) : Monotone (fun ω ↦ inSet ω a) :=
  fun _ _ hle _ hb ↦ reaches_mono hle hb

/-- The weak percolation event at $a \in \mathbb{Z}^2$: $\{a \to \infty\}$. -/
def weakPercEvent (a : Vertex) : Set EdgeConfig := {ω | (outSet ω a).Infinite}
lemma weakPercEvent_def (a : Vertex) : weakPercEvent a = {ω | (outSet ω a).Infinite} := rfl
@[simp, grind =] theorem mem_weakPercEvent (a : Vertex) (ω : EdgeConfig) :
    ω ∈ weakPercEvent a ↔ (outSet ω a).Infinite := Iff.rfl

/-- `weakPercEvent a` is an upper set in `EdgeConfig`. -/
theorem isUpperSet_weakPercEvent (a : Vertex) : IsUpperSet (weakPercEvent a) :=
  fun _ _ hle hω ↦ hω.mono (outSet_mono a hle)

/-- The strong percolation event at $a \in \mathbb{Z}^2$: $\{a \leftrightarrow \infty\}$. -/
def strongPercEvent (a : Vertex) : Set EdgeConfig := {ω | (strongCluster ω a).Infinite}
lemma strongPercEvent_def (a : Vertex) :
    strongPercEvent a = {ω | (strongCluster ω a).Infinite} := rfl
@[simp, grind =] theorem mem_strongPercEvent (a : Vertex) (ω : EdgeConfig) :
    ω ∈ strongPercEvent a ↔ (strongCluster ω a).Infinite := Iff.rfl

/-- `strongPercEvent a` is an upper set in `EdgeConfig`. -/
theorem isUpperSet_strongPercEvent (a : Vertex) : IsUpperSet (strongPercEvent a) :=
  fun _ _ hle hω ↦ hω.mono (strongCluster_mono a hle)

/-- Strong percolation implies weak percolation. -/
theorem strongPercEvent_subset_weakPercEvent (a : Vertex) :
    strongPercEvent a ⊆ weakPercEvent a :=
  fun ω hω ↦ hω.mono (strongCluster_subset_outSet ω a)

/-- The infinite attracting-set event at $a \in \mathbb{Z}^2$: $\{\infty \to a\}$. -/
def attractInfEvent (a : Vertex) : Set EdgeConfig := {ω | (inSet ω a).Infinite}
lemma attractInfEvent_def (a : Vertex) : attractInfEvent a = {ω | (inSet ω a).Infinite} := rfl
@[simp, grind =] theorem mem_attractInfEvent (a : Vertex) (ω : EdgeConfig) :
    ω ∈ attractInfEvent a ↔ (inSet ω a).Infinite := Iff.rfl

/-- `attractInfEvent a` is an upper set in `EdgeConfig`. -/
theorem isUpperSet_attractInfEvent (a : Vertex) : IsUpperSet (attractInfEvent a) :=
  fun _ _ hle hω ↦ hω.mono (inSet_mono a hle)

/-! #### König's Lemma Characterization of Weak Percolation -/

private lemma extSet_infinite_step (ω : EdgeConfig) {l : List Vertex} (hne : l ≠ [])
    (hinf : {y : Vertex | ∃ l' : List Vertex, l <+: l' ∧ IsSimpleDirPath ω l' ∧
      l'.getLast? = some y}.Infinite) :
    ∃ u : Vertex, (toDigraph ω).Adj (l.getLast hne) u ∧
      IsSimpleDirPath ω (l ++ [u]) ∧
      {y : Vertex | ∃ l' : List Vertex, (l ++ [u]) <+: l' ∧ IsSimpleDirPath ω l' ∧
        l'.getLast? = some y}.Infinite := by
  let v := l.getLast hne
  let Ext : List Vertex → Set Vertex := fun q ↦
    {y : Vertex | ∃ l' : List Vertex, q <+: l' ∧ IsSimpleDirPath ω l' ∧ l'.getLast? = some y}
  have hdiff : (Ext l \ {v}).Infinite := hinf.sdiff (Set.finite_singleton v)
  have hsub : Ext l \ {v} ⊆
      ⋃ u : {u : Vertex // (toDigraph ω).Adj v u}, Ext (l ++ [u.1]) := by
    rintro y ⟨⟨l', ⟨r, rfl⟩, hl', hlast'⟩, hyv⟩
    cases r with
    | nil =>
      rw [List.append_nil, List.getLast?_eq_some_getLast hne] at hlast'
      exact absurd (Option.some.inj hlast').symm hyv
    | cons u r' =>
      have hadj : (toDigraph ω).Adj v u :=
        (List.isChain_append.mp hl'.2).2.2 v (List.getLast?_eq_some_getLast hne) u rfl
      refine Set.mem_iUnion.mpr ⟨⟨u, hadj⟩, ⟨l ++ u :: r', ⟨r', by simp⟩, hl', hlast'⟩⟩
  have hfin_out : Finite {u : Vertex // (toDigraph ω).Adj v u} :=
    Finite.of_injective (fun u : {u : Vertex // (toDigraph ω).Adj v u} ↦
      (⟨u.1, (baseGraph.mem_neighborSet v u.1).mpr u.2.1⟩ : baseGraph.neighborSet v))
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : baseGraph.neighborSet v → Vertex) h)
  have hunion_inf : (⋃ u : {u : Vertex // (toDigraph ω).Adj v u}, Ext (l ++ [u.1])).Infinite :=
    hdiff.mono hsub
  obtain ⟨⟨u, hadj⟩, hu_inf⟩ :
      ∃ u : {u : Vertex // (toDigraph ω).Adj v u}, (Ext (l ++ [u.1])).Infinite := by
    by_contra! hall
    exact hunion_inf (Set.finite_iUnion hall)
  obtain ⟨_, l', hpref, hl', _⟩ := hu_inf.nonempty
  exact ⟨u, hadj, ⟨hl'.1.sublist hpref.sublist, hl'.2.prefix hpref⟩, hu_inf⟩

/-- **König's Lemma characterization of weak percolation**: `outSet ω a` is infinite if and only if
there exists an infinite simple directed path `(p n)` starting at `a` in `toDigraph ω`. -/
theorem mem_weakPercEvent_iff_exists_infPath (ω : EdgeConfig) (a : Vertex) :
    ω ∈ weakPercEvent a ↔
      ∃ p : ℕ → Vertex, p 0 = a ∧ Function.Injective p ∧
        ∀ n, (toDigraph ω).Adj (p n) (p (n + 1)) := by
  constructor
  · intro hinf
    let Ext : List Vertex → Set Vertex := fun l ↦
      {y : Vertex | ∃ l' : List Vertex, l <+: l' ∧ IsSimpleDirPath ω l' ∧ l'.getLast? = some y}
    have hbase : (Ext [a]).Infinite := by
      refine hinf.mono fun y hy ↦ ?_
      obtain ⟨l', hl', hhead, hlast⟩ := (reaches_iff_exists_isSimpleDirPath ω a y).mp hy
      have hpref : [a] <+: l' := by
        cases l' with
        | nil => simp at hhead
        | cons x xs =>
          have hxa : x = a := by simpa using hhead
          exact ⟨xs, by simp [hxa]⟩
      exact ⟨l', hpref, hl', hlast⟩
    let State := {l : List Vertex // l ≠ [] ∧ IsSimpleDirPath ω l ∧ (Ext l).Infinite}
    let step (s : State) : State :=
      let h := extSet_infinite_step ω s.2.1 s.2.2.2
      ⟨s.1 ++ [h.choose], List.append_ne_nil_of_right_ne_nil s.1 (List.cons_ne_nil _ _),
        h.choose_spec.2.1, h.choose_spec.2.2⟩
    let seq : ℕ → State :=
      Nat.rec ⟨[a], List.cons_ne_nil _ _,
        ⟨List.nodup_singleton a, List.isChain_singleton a⟩, hbase⟩ fun _ s ↦ step s
    have hlen : ∀ n : ℕ, (seq n).1.length = n + 1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        change ((seq n).1 ++ [_]).length = n + 2
        rw [List.length_append, ih]; rfl
    let p : ℕ → Vertex := fun n ↦ (seq n).1[n]'(by rw [hlen n]; exact Nat.lt_succ_self n)
    have hpref_seq : ∀ {m n : ℕ}, m ≤ n → (seq m).1 <+: (seq n).1 := by
      intro m n hmn
      induction n with
      | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn; exact List.prefix_refl _
      | succ n ih =>
        rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
        · exact List.prefix_refl _
        · exact (ih (Nat.lt_succ_iff.mp hlt)).trans ⟨[_], rfl⟩
    have hp_getElem : ∀ {m n : ℕ} (hmn : m ≤ n),
        p m = (seq n).1[m]'(by rw [hlen n]; exact Nat.lt_of_le_of_lt hmn (Nat.lt_succ_self n)) := by
      intro m n hmn
      change (seq m).1[m]'(by rw [hlen m]; exact Nat.lt_succ_self m) = _
      exact List.IsPrefix.getElem (hpref_seq hmn) (by rw [hlen m]; exact Nat.lt_succ_self m)
    refine ⟨p, rfl, fun m n hmn ↦ ?_, fun n ↦ ?_⟩
    · let k := max m n
      rw [hp_getElem (le_max_left m n), hp_getElem (le_max_right m n)] at hmn
      exact (List.Nodup.getElem_inj_iff (seq k).2.2.1.1).mp hmn
    · rw [hp_getElem (Nat.le_succ n)]
      exact List.isChain_iff_getElem.mp (seq (n + 1)).2.2.1.2 n (by rw [hlen (n + 1)]; omega)
  · rintro ⟨p, hp0, hp_inj, hpadj⟩
    have hreach : ∀ n : ℕ, Reaches ω a (p n) := by
      intro n
      induction n with
      | zero => rw [hp0]; exact reaches_refl ω a
      | succ n ih => exact ih.trans (reaches_of_adj (hpadj n))
    exact (Set.infinite_range_of_injective hp_inj).mono (by rintro _ ⟨n, rfl⟩; exact hreach n)

/-! #### Measurability of Reachability and Percolation Events -/

/-- For fixed `a, b : Vertex`, the event that `(a, b)` is open in `toDigraph ω` is measurable. -/
theorem measurableSet_toDigraph_adj (a b : Vertex) :
    MeasurableSet {ω : EdgeConfig | (toDigraph ω).Adj a b} := by
  by_cases h : baseGraph.Adj a b
  · have heq : {ω : EdgeConfig | (toDigraph ω).Adj a b} =
        (fun ω : EdgeConfig ↦ ω ⟨(a, b), h⟩) ⁻¹' {true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, toDigraph_adj, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hω⟩ ↦ hω, fun hω ↦ ⟨h, hω⟩⟩
    rw [heq]
    exact (measurableSet_singleton true).preimage (measurable_pi_apply (⟨(a, b), h⟩ : DirEdge))
  · have heq : {ω : EdgeConfig | (toDigraph ω).Adj a b} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, toDigraph_adj, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨hadj, _⟩ ↦ h hadj
    rw [heq]
    exact MeasurableSet.empty

private lemma reaches_of_fin_tuple (ω : EdgeConfig) :
    ∀ (k : ℕ) {a b : Vertex} (w : Fin (k + 1) → Vertex),
      w 0 = a → w (Fin.last k) = b →
      (∀ j : Fin k, (toDigraph ω).Adj (w j.castSucc) (w j.succ)) → Reaches ω a b
  | 0, _, _, w, h0, hlast, _ => h0 ▸ hlast ▸ reaches_refl ω (w 0)
  | k + 1, _, _, w, h0, hlast, hadj =>
    (h0 ▸ reaches_of_adj (hadj 0)).trans
      (reaches_of_fin_tuple ω k (fun i ↦ w i.succ) rfl hlast fun j ↦ by
        simpa only [Fin.succ_castSucc] using hadj j.succ)

private lemma reaches_iff_exists_fin_tuple (ω : EdgeConfig) (a b : Vertex) :
    Reaches ω a b ↔ ∃ (k : ℕ) (w : Fin (k + 1) → Vertex),
      w 0 = a ∧ w (Fin.last k) = b ∧
        ∀ j : Fin k, (toDigraph ω).Adj (w j.castSucc) (w j.succ) := by
  constructor
  · intro h
    obtain ⟨p, hp, hhead, hlast⟩ := (reaches_iff_exists_isSimpleDirPath ω a b).mp h
    have hpne : p ≠ [] := by intro hnil; simp [hnil] at hhead
    have hplen : 0 < p.length := List.length_pos_iff.mpr hpne
    refine ⟨p.length - 1, fun i ↦ p[i.1]'(by omega), ?_, ?_, fun j ↦ ?_⟩
    · have : p[0]'hplen = a := by
        rw [← List.head_eq_getElem hpne, ← Option.some_inj,
          ← List.head?_eq_some_head hpne, hhead]
      exact this
    · simp only [Fin.val_last]
      rw [← List.getLast_eq_getElem hpne, ← Option.some_inj,
        ← List.getLast?_eq_some_getLast hpne, hlast]
    · exact List.isChain_iff_getElem.mp hp.2 j.1 (by omega)
  · rintro ⟨k, w, h0, hlast, hadj⟩
    exact reaches_of_fin_tuple ω k w h0 hlast hadj

/-- The two-point directed reachability event `{ω | Reaches ω a b}` is measurable. -/
theorem measurableSet_reaches (a b : Vertex) :
    MeasurableSet {ω : EdgeConfig | Reaches ω a b} := by
  rw [show {ω : EdgeConfig | Reaches ω a b} =
      ⋃ (k : ℕ) (w : Fin (k + 1) → Vertex) (_ : w 0 = a) (_ : w (Fin.last k) = b),
        ⋂ j : Fin k, {ω : EdgeConfig | (toDigraph ω).Adj (w j.castSucc) (w j.succ)} by
    ext ω
    simp only [Set.mem_ofPred_eq, reaches_iff_exists_fin_tuple, Set.mem_iUnion,
      Set.mem_iInter, exists_prop]]
  exact .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦ .iUnion fun _ ↦
    .iInter fun _ ↦ measurableSet_toDigraph_adj _ _

/-- The two-point bidirectional connectivity event `{ω | BiConnected ω a b}` is measurable. -/
theorem measurableSet_biConnected (a b : Vertex) :
    MeasurableSet {ω : EdgeConfig | BiConnected ω a b} :=
  (measurableSet_reaches a b).inter (measurableSet_reaches b a)

private theorem measurableSet_infinite_of_forall_mem {C : EdgeConfig → Set Vertex}
    (hC : ∀ b : Vertex, MeasurableSet {ω : EdgeConfig | b ∈ C ω}) :
    MeasurableSet {ω : EdgeConfig | (C ω).Infinite} := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := Vertex)
  rw [show {ω : EdgeConfig | (C ω).Infinite} =
      ⋂ N : ℕ, ⋃ (m : ℕ) (_ : N ≤ m), {ω : EdgeConfig | e m ∈ C ω} by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    refine ⟨fun h N ↦ ?_, fun h hfinC ↦ ?_⟩
    · by_contra! hn
      have hs : e ⁻¹' C ω ⊆ ↑(Finset.range N) := fun m hm ↦ by
        simpa using not_le.mp fun hNm ↦ hn m hNm hm
      exact h (((Finset.finite_toSet _).subset hs).image e |>.subset
        (by simp [e.surjective.image_preimage]))
    · classical
      let S : Finset ℕ := (hfinC.preimage e.injective.injOn).toFinset
      obtain ⟨m, hSm, hm⟩ := h (S.sup id + 1)
      exact (Nat.not_succ_le_self _)
        (hSm.trans (Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr hm)))]
  exact .iInter fun _ ↦ .iUnion fun m ↦ .iUnion fun _ ↦ hC (e m)

/-- The weak percolation event `weakPercEvent a` is measurable. -/
theorem measurableSet_weakPercEvent (a : Vertex) : MeasurableSet (weakPercEvent a) :=
  measurableSet_infinite_of_forall_mem fun b ↦ measurableSet_reaches a b

/-- The strong percolation event `strongPercEvent a` is measurable. -/
theorem measurableSet_strongPercEvent (a : Vertex) : MeasurableSet (strongPercEvent a) :=
  measurableSet_infinite_of_forall_mem fun b ↦ measurableSet_biConnected a b

/-- The infinite attracting-set event `attractInfEvent a` is measurable. -/
theorem measurableSet_attractInfEvent (a : Vertex) : MeasurableSet (attractInfEvent a) :=
  measurableSet_infinite_of_forall_mem fun b ↦ measurableSet_reaches b a

end PathsAndClusters

/-! ### Basic Results: Monotonicity, Mirror Symmetry, and $\epsilon = 1$ -/

section BasicResults

/-- Increasing $\epsilon$ increases the `lightningMeasure` probability of any measurable upper set.
-/
theorem lightningMeasure_mono_of_isUpperSet {A : Set EdgeConfig}
    (hup : IsUpperSet A) (hm : MeasurableSet A) {ε ε' : ℝ} (hε : ε ≤ ε') :
    lightningMeasure ε A ≤ lightningMeasure ε' A := by
  rw [lightningMeasure_def, lightningMeasure_def,
    Measure.map_apply (measurable_edgeMap ε) hm,
    Measure.map_apply (measurable_edgeMap ε') hm]
  exact measure_mono fun φ hφ ↦ hup (edgeMap_mono hε φ) hφ

/-- **Monotonicity of weak percolation probability** ($\mathbb{R}_{\ge 0}^\infty$-valued). -/
theorem weakPercProb_mono :
    Monotone (fun ε : ℝ ↦ lightningMeasure ε (weakPercEvent 0)) :=
  fun _ _ hε ↦
    lightningMeasure_mono_of_isUpperSet (isUpperSet_weakPercEvent 0)
      (measurableSet_weakPercEvent 0) hε

/-- **Monotonicity of weak percolation probability** (real-valued). -/
theorem weakPercProb_real_mono :
    Monotone (fun ε : ℝ ↦ (lightningMeasure ε).real (weakPercEvent 0)) :=
  fun _ _ hε ↦ ENNReal.toReal_mono (measure_ne_top _ _) (weakPercProb_mono hε)

/-- **Monotonicity of strong percolation probability** ($\mathbb{R}_{\ge 0}^\infty$-valued). -/
theorem strongPercProb_mono :
    Monotone (fun ε : ℝ ↦ lightningMeasure ε (strongPercEvent 0)) :=
  fun _ _ hε ↦
    lightningMeasure_mono_of_isUpperSet (isUpperSet_strongPercEvent 0)
      (measurableSet_strongPercEvent 0) hε

/-- **Monotonicity of strong percolation probability** (real-valued). -/
theorem strongPercProb_real_mono :
    Monotone (fun ε : ℝ ↦ (lightningMeasure ε).real (strongPercEvent 0)) :=
  fun _ _ hε ↦ ENNReal.toReal_mono (measure_ne_top _ _) (strongPercProb_mono hε)

/-- Mirror transformation $M : \mathbb{E} \to \mathbb{E}$ reversing every directed edge. -/
def mirrorEdgeConfig (ω : EdgeConfig) : EdgeConfig := fun e ↦ ω (flipEdge e)
lemma mirrorEdgeConfig_def (ω : EdgeConfig) :
    mirrorEdgeConfig ω = fun e ↦ ω (flipEdge e) := rfl
@[simp, grind =] theorem mirrorEdgeConfig_apply (ω : EdgeConfig) (e : DirEdge) :
    mirrorEdgeConfig ω e = ω (flipEdge e) := rfl
@[simp, grind =] theorem mirrorEdgeConfig_mirrorEdgeConfig (ω : EdgeConfig) :
    mirrorEdgeConfig (mirrorEdgeConfig ω) = ω := by ext e; simp

/-- The mirror transformation `mirrorEdgeConfig` is measurable. -/
theorem measurable_mirrorEdgeConfig : Measurable mirrorEdgeConfig :=
  measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (flipEdge e)

/-- Potential involution $I : \mathbb{V} \to \mathbb{V}$ sending $\phi_a \mapsto 1 - \phi_a$. -/
def vertexInvolution (φ : VertexConfig) : VertexConfig := fun a ↦ unitInterval.symm (φ a)
lemma vertexInvolution_def (φ : VertexConfig) :
    vertexInvolution φ = fun a ↦ unitInterval.symm (φ a) := rfl
@[simp, grind =] theorem vertexInvolution_apply (φ : VertexConfig) (a : Vertex) :
    vertexInvolution φ a = unitInterval.symm (φ a) := rfl
@[simp, grind =] theorem vertexInvolution_vertexInvolution (φ : VertexConfig) :
    vertexInvolution (vertexInvolution φ) = φ := by ext a; simp

/-- The vertex involution `vertexInvolution` is measurable. -/
theorem measurable_vertexInvolution : Measurable vertexInvolution :=
  measurable_pi_iff.mpr fun a ↦ unitInterval.measurable_symm.comp (measurable_pi_apply a)

/-- Intertwining identity $f_\epsilon(I(\phi)) = M(f_\epsilon(\phi))$. -/
theorem edgeMap_vertexInvolution (ε : ℝ) (φ : VertexConfig) :
    edgeMap ε (vertexInvolution φ) = mirrorEdgeConfig (edgeMap ε φ) := by
  ext e
  refine Bool.eq_iff_iff.mpr ?_
  rw [mirrorEdgeConfig_apply, edgeMap_apply_eq_true, edgeMap_apply_eq_true]
  simp only [vertexInvolution_apply, unitInterval.coe_symm_eq, flipEdge_val]
  constructor <;> intro h <;> linarith

/-- The vertex involution `vertexInvolution` preserves `vertexMeasure`. -/
theorem measurePreserving_vertexInvolution :
    MeasurePreserving vertexInvolution vertexMeasure vertexMeasure := by
  refine ⟨measurable_vertexInvolution, ?_⟩
  rw [vertexMeasure_def, show vertexInvolution = fun φ a ↦ unitInterval.symm (φ a) from rfl,
    Measure.infinitePi_map_pi (fun _ : Vertex ↦ unitLebesgue)
      (f := fun _ : Vertex ↦ unitInterval.symm) (fun _ ↦ unitInterval.measurable_symm)]
  congr 1; ext1 _; exact measurePreserving_symm_unitLebesgue.map_eq

/-- The mirror transformation `mirrorEdgeConfig` preserves `lightningMeasure ε`. -/
theorem measurePreserving_mirrorEdgeConfig (ε : ℝ) :
    MeasurePreserving mirrorEdgeConfig (lightningMeasure ε) (lightningMeasure ε) := by
  refine ⟨measurable_mirrorEdgeConfig, ?_⟩
  rw [lightningMeasure_def, Measure.map_map measurable_mirrorEdgeConfig (measurable_edgeMap ε)]
  have hcomp : mirrorEdgeConfig ∘ edgeMap ε = edgeMap ε ∘ vertexInvolution := by
    ext1 φ; exact (edgeMap_vertexInvolution ε φ).symm
  rw [hcomp, ← Measure.map_map (measurable_edgeMap ε) measurable_vertexInvolution,
    measurePreserving_vertexInvolution.map_eq]

/-- Taking the mirror configuration reverses all directed edges of `toDigraph ω`. -/
theorem toDigraph_mirrorEdgeConfig (ω : EdgeConfig) :
    toDigraph (mirrorEdgeConfig ω) = (toDigraph ω).reverse := by
  ext a b
  simp only [toDigraph_adj, Digraph.reverse_adj, mirrorEdgeConfig_apply]
  exact ⟨fun ⟨h, hω⟩ ↦ ⟨h.symm, hω⟩, fun ⟨h, hω⟩ ↦ ⟨h.symm, hω⟩⟩

/-- Directed reachability in `mirrorEdgeConfig ω` reverses endpoints in `ω`. -/
theorem reaches_mirrorEdgeConfig_iff (ω : EdgeConfig) (a b : Vertex) :
    Reaches (mirrorEdgeConfig ω) a b ↔ Reaches ω b a := by
  rw [reaches_def, reaches_def, toDigraph_mirrorEdgeConfig, Digraph.reflTransGen_reverse_iff]

/-- The outward reachable set of `a` in `mirrorEdgeConfig ω` equals the attracting set of `a` in
`ω`. -/
theorem outSet_mirrorEdgeConfig (ω : EdgeConfig) (a : Vertex) :
    outSet (mirrorEdgeConfig ω) a = inSet ω a := by
  ext b; rw [mem_outSet, mem_inSet, reaches_mirrorEdgeConfig_iff]

/-- The mirror preimage of the weak percolation event at `a` is the infinite attracting-set event
at `a`. -/
theorem mirrorEdgeConfig_preimage_weakPercEvent (a : Vertex) :
    mirrorEdgeConfig ⁻¹' weakPercEvent a = attractInfEvent a := by
  ext ω; simp [outSet_mirrorEdgeConfig]

/-- **Symmetry of outward and inward percolation probabilities**
($\mathbb{R}_{\ge 0}^\infty$-valued):
$\mathbb{P}_\epsilon(a \to \infty) = \mathbb{P}_\epsilon(\infty \to a)$. -/
theorem lightningMeasure_weakPercEvent_eq_attractInfEvent (ε : ℝ) (a : Vertex) :
    lightningMeasure ε (weakPercEvent a) = lightningMeasure ε (attractInfEvent a) := by
  rw [← mirrorEdgeConfig_preimage_weakPercEvent a,
    (measurePreserving_mirrorEdgeConfig ε).measure_preimage
      (measurableSet_weakPercEvent a).nullMeasurableSet]

/-- **Symmetry of outward and inward percolation probabilities** (real-valued):
$\mathbb{P}_\epsilon(a \to \infty) = \mathbb{P}_\epsilon(\infty \to a)$. -/
theorem lightningMeasure_real_weakPercEvent_eq_attractInfEvent (ε : ℝ) (a : Vertex) :
    (lightningMeasure ε).real (weakPercEvent a) =
      (lightningMeasure ε).real (attractInfEvent a) := by
  simp only [measureReal_def, lightningMeasure_weakPercEvent_eq_attractInfEvent]

private lemma reaches_of_baseGraph_walk {ω : EdgeConfig} (hω : ω = fun _ ↦ true) :
    ∀ {a b : Vertex}, baseGraph.Walk a b → Reaches ω a b
  | _, _, .nil => reaches_refl ω _
  | a, _, .cons hadj w =>
    (reaches_of_adj ⟨hadj, by simp [hω]⟩).trans (reaches_of_baseGraph_walk hω w)

/-- For $\epsilon = 1$, the Lightning Model percolates strongly almost surely. -/
theorem lightningMeasure_one_strongPercEvent :
    lightningMeasure 1 (strongPercEvent 0) = 1 := by
  have hm : MeasurableSet ((edgeMap 1) ⁻¹' strongPercEvent 0) :=
    measurable_edgeMap 1 (measurableSet_strongPercEvent 0)
  rw [lightningMeasure_def,
    Measure.map_apply (measurable_edgeMap 1) (measurableSet_strongPercEvent 0)]
  have hnull_sing : ∀ a : Vertex, vertexMeasure {φ : VertexConfig | φ a = 1} = 0 := by
    intro a
    have hpre :
        {φ : VertexConfig | φ a = 1} = (fun φ : VertexConfig ↦ φ a) ⁻¹' ({1} : Set unitInterval) :=
      rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply a) (measurableSet_singleton 1),
      map_eval_vertexMeasure, measure_singleton]
  have hnull_union : vertexMeasure (⋃ a : Vertex, {φ : VertexConfig | φ a = 1}) = 0 :=
    measure_iUnion_null hnull_sing
  have hinf_vertex : (Set.univ : Set Vertex).Infinite := by
    have hinj : Function.Injective (fun n : ℤ ↦ (fun _ : Fin 2 ↦ n : Vertex)) :=
      fun _ _ h ↦ congr_fun h 0
    exact Set.infinite_univ_iff.mpr (Infinite.of_injective _ hinj)
  have hall_true_mem : (fun _ : DirEdge ↦ true) ∈ strongPercEvent 0 := by
    rw [mem_strongPercEvent]
    have hfull : strongCluster (fun _ : DirEdge ↦ true) 0 = Set.univ := by
      ext b
      simp only [mem_strongCluster, biConnected_iff, Set.mem_univ, iff_true]
      obtain ⟨w⟩ := baseGraph_connected 0 b
      exact ⟨reaches_of_baseGraph_walk rfl w, reaches_of_baseGraph_walk rfl w.reverse⟩
    rw [hfull]; exact hinf_vertex
  have hsub : ((edgeMap 1) ⁻¹' strongPercEvent 0)ᶜ ⊆
      ⋃ a : Vertex, {φ : VertexConfig | φ a = 1} := by
    intro φ hφ
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hnot
    have hlt1 : ∀ a : Vertex, (φ a : ℝ) < 1 := fun a ↦
      lt_of_le_of_ne (φ a).2.2 (fun heq ↦ hnot a (Subtype.ext heq))
    have hedge : edgeMap 1 φ = fun _ ↦ true := by
      ext e
      rw [edgeMap_apply_eq_true]
      linarith [(φ e.1.1).2.1, hlt1 e.1.2]
    exact hφ (by simp [hedge, hall_true_mem])
  have hcompl_zero : vertexMeasure (((edgeMap 1) ⁻¹' strongPercEvent 0)ᶜ) = 0 :=
    measure_mono_null hsub hnull_union
  have hcompl := measure_compl hm (measure_ne_top vertexMeasure _)
  rw [hcompl_zero, measure_univ] at hcompl
  exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hcompl.symm)

/-- For $\epsilon = 1$, the real-valued strong percolation probability equals $1$. -/
theorem lightningMeasure_one_real_strongPercEvent :
    (lightningMeasure 1).real (strongPercEvent 0) = 1 := by
  simp [measureReal_def, lightningMeasure_one_strongPercEvent]

/-- For $\epsilon = 1$, the Lightning Model percolates weakly almost surely. -/
theorem lightningMeasure_one_weakPercEvent :
    lightningMeasure 1 (weakPercEvent 0) = 1 :=
  le_antisymm prob_le_one
    (lightningMeasure_one_strongPercEvent ▸ measure_mono (strongPercEvent_subset_weakPercEvent 0))

end BasicResults

end Papers.arxiv_2101_09383
