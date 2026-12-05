module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeid Alikhani, Mohammad Hadi Shekarriz,
   "The number of distinguishing colorings of a Cartesian product graph", arXiv:2108.00635,
   https://arxiv.org/abs/2108.00635, DOI: https://doi.org/10.2989/16073606.2023.2274580.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistinguishingColoring.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Order.Lattice.Nat

/-!
# Distinguishing Numbers, Coloring Orbits, and Threshold Preliminaries

Foundational definitions and preliminary theorems under standard Lean axioms for vertex
distinguishing colorings, automorphism-orbit counts $\Phi_k(G)$ and $\varphi_k(G)$, the
distinguishing threshold $\theta(G)$, automorphism cycle counts $|\alpha|$, graph motion $m(G)$,
complete-graph benchmarks, and the characterization of finite graphs with distinguishing threshold
equal to $2$.

## Main declarations

- **Exact distinguishing colorings and distinguishing number $D(G)$**:
  `Papers.arxiv_2108_00635.IsExactDistinguishingColoring`,
  `Papers.arxiv_2108_00635.IsDistinguishable`,
  `Papers.arxiv_2108_00635.distinguishingNumber`,
  `Papers.arxiv_2108_00635.isDistinguishable_distinguishingNumber`,
  `Papers.arxiv_2108_00635.distinguishingNumber_le_iff`,
  `Papers.arxiv_2108_00635.one_le_distinguishingNumber`,
  `Papers.arxiv_2108_00635.distinguishingNumber_eq_one_iff`,
  `Papers.arxiv_2108_00635.Iso.distinguishingNumber_eq`,
  `Papers.arxiv_2108_00635.natCast_distinguishingNumber_eq_vertexDistinguishingNumber`.
- **Coloring equivalence, orbit counts $\Phi_k(G)$ and $\varphi_k(G)$, and binomial identities**:
  `Papers.arxiv_2108_00635.ColoringsEquiv`,
  `Papers.arxiv_2108_00635.coloringsEquivSetoid`,
  `Papers.arxiv_2108_00635.distColoringOrbitCount`,
  `Papers.arxiv_2108_00635.exactDistColoringOrbitCount`,
  `Papers.arxiv_2108_00635.card_aut_mul_distColoringOrbitCount`,
  `Papers.arxiv_2108_00635.card_aut_mul_exactDistColoringOrbitCount`,
  `Papers.arxiv_2108_00635.distColoringOrbitCount_eq_sum_choose_mul`,
  `Papers.arxiv_2108_00635.exactDistColoringOrbitCount_eq_sub_sum`.
- **Distinguishing threshold $\theta(G)$, Stirling formula, cycle count $|\alpha|$, and motion**:
  `Papers.arxiv_2108_00635.distinguishingThreshold`,
  `Papers.arxiv_2108_00635.distinguishingThreshold_eq_one_iff`,
  `Papers.arxiv_2108_00635.card_surjective_eq_factorial_mul_stirlingSecond`,
  `Papers.arxiv_2108_00635.exactDistColoringOrbitCount_eq_div_card_aut`,
  `Papers.arxiv_2108_00635.exactDistColoringOrbitCount_rat_eq_div_card_aut`,
  `Papers.arxiv_2108_00635.autCycleCount`,
  `Papers.arxiv_2108_00635.autCycleCount_five_example`,
  `Papers.arxiv_2108_00635.distinguishingThreshold_eq_sSup_autCycleCount_add_one`,
  `Papers.arxiv_2108_00635.autMotion`,
  `Papers.arxiv_2108_00635.graphMotion`,
  `Papers.arxiv_2108_00635.card_sub_graphMotion_add_two_le_distinguishingThreshold`.
- **Complete-graph benchmarks and threshold-$2$ characterization**:
  `Papers.arxiv_2108_00635.distinguishingNumber_completeGraph`,
  `Papers.arxiv_2108_00635.distColoringOrbitCount_completeGraph`,
  `Papers.arxiv_2108_00635.distinguishingThreshold_eq_two_iff`.

## Source correspondence

Corresponds to `arXiv:2108.00635` (`main.tex`, Sections 1, 2.1,
and 5):
- Section 1 (lines 162–165, 170): `IsExactDistinguishingColoring`, `IsDistinguishable`,
  `distinguishingNumber`, `distinguishingNumber_completeGraph`, `ColoringsEquiv`,
  `distColoringOrbitCount`, `exactDistColoringOrbitCount`,
  `exactDistColoringOrbitCount_eq_zero_of_not_exists`, `distinguishingThreshold`.
- Section 2.1, `\label{Phi-phi}` (lines 180–185): `distColoringOrbitCount_eq_sum_choose_mul`,
  `distColoringOrbitCount_completeGraph`.
- Section 2.1, `\label{Aut(G)}` (lines 187–190): `exactDistColoringOrbitCount_eq_div_card_aut`,
  `exactDistColoringOrbitCount_rat_eq_div_card_aut`.
- Section 2.1, `\label{max-lem}` (lines 194–199): `autCycleCount`, `autCycleCount_five_example`,
  `distinguishingThreshold_eq_sSup_autCycleCount_add_one`.
- Section 2.1, `\label{motion}` and threshold-$2$ classification (lines 201–209): `autMotion`,
  `graphMotion`, `card_sub_graphMotion_add_two_le_distinguishingThreshold`,
  `distinguishingThreshold_eq_two_iff`.
- Section 5, recursive formula (lines 482–485): `exactDistColoringOrbitCount_eq_sub_sum`.

## Formalization Notes

None.
-/

public section

namespace SimpleGraph
export PaperLib.SimpleGraph (
  IsDistinguishingVertexColoring
  isDistinguishingVertexColoring_def
  IsVertexDistinguishable
  isVertexDistinguishable_def
  vertexDistinguishingNumber
  vertexDistinguishingNumber_def
  IsAsymmetric
  isAsymmetric_def
  isAsymmetric_iff_forall_eq_one
)
end SimpleGraph

namespace SimpleGraph.EdgeLabeling
export PaperLib.SimpleGraph.EdgeLabeling (
  PreservedBy
  preservedBy_def
  preservedBy_iff_get
  IsDistinguishing
  isDistinguishing_def
)
end SimpleGraph.EdgeLabeling

open SimpleGraph
open scoped Cardinal

universe u

namespace Papers.arxiv_2108_00635

/-! ### 1. Exact Distinguishing Colorings, Distinguishability, and Distinguishing Number $D(G)$ -/

section DistinguishingNumber

/-- A vertex coloring `c : V → Fin k` of `G` is an **exact $k$-distinguishing coloring** if it is
surjective onto `Fin k` and breaks all non-identity automorphisms of `G`. -/
def IsExactDistinguishingColoring {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (c : V → Fin k) : Prop :=
  Function.Surjective c ∧ G.IsDistinguishingVertexColoring c

/-- Definitional unfolding of `IsExactDistinguishingColoring`. -/
lemma isExactDistinguishingColoring_def {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (c : V → Fin k) :
    IsExactDistinguishingColoring G k c =
      (Function.Surjective c ∧ G.IsDistinguishingVertexColoring c) := by rfl

/-- Characterization of `IsExactDistinguishingColoring` as surjectivity together with
`SimpleGraph.IsDistinguishingVertexColoring`. -/
@[simp, grind =]
theorem isExactDistinguishingColoring_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {c : V → Fin k} :
    IsExactDistinguishingColoring G k c ↔
      Function.Surjective c ∧ G.IsDistinguishingVertexColoring c := by rfl

/-- Pre-composing a vertex coloring with a graph isomorphism preserves
`SimpleGraph.IsDistinguishingVertexColoring`. -/
theorem Iso.isDistinguishingVertexColoring_comp_iff {V W K : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {c : W → K} :
    G.IsDistinguishingVertexColoring (c ∘ e) ↔ H.IsDistinguishingVertexColoring c := by
  refine ⟨fun hc ψ hψ ↦ ?_, fun hc φ hφ ↦ ?_⟩
  · let φ : G ≃g G := (e.trans ψ).trans e.symm
    have hφ : (c ∘ e) ∘ φ = c ∘ e := funext fun v ↦ by
      simpa [φ, Function.comp_apply] using congrFun hψ (e v)
    have h1 : φ = 1 := hc φ hφ
    ext w
    have hw := DFunLike.congr_fun h1 (e.symm w)
    simpa [φ] using congrArg e hw
  · let ψ : H ≃g H := (e.symm.trans φ).trans e
    have hψ : c ∘ ψ = c := funext fun w ↦ by
      simpa [ψ, Function.comp_apply] using congrFun hφ (e.symm w)
    have h1 : ψ = 1 := hc ψ hψ
    ext v
    have hv := DFunLike.congr_fun h1 (e v)
    simpa [ψ] using congrArg e.symm hv

/-- Pre-composing a `Fin k`-coloring with a graph isomorphism preserves
`IsExactDistinguishingColoring`. -/
theorem Iso.isExactDistinguishingColoring_comp_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} {c : W → Fin k} :
    IsExactDistinguishingColoring G k (c ∘ e) ↔ IsExactDistinguishingColoring H k c := by
  simp only [isExactDistinguishingColoring_iff, Iso.isDistinguishingVertexColoring_comp_iff e]
  exact and_congr_left' (e.surjective.of_comp_iff c)

/-- Graph isomorphisms preserve the existence of an exact $k$-distinguishing coloring. -/
theorem Iso.exists_isExactDistinguishingColoring_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    (∃ c : V → Fin k, IsExactDistinguishingColoring G k c) ↔
      (∃ c' : W → Fin k, IsExactDistinguishingColoring H k c') := by
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, (Iso.isExactDistinguishingColoring_comp_iff e.symm).mpr
    (by simpa [Function.comp_def] using hc)⟩,
    fun ⟨c', hc'⟩ ↦ ⟨c' ∘ e, (Iso.isExactDistinguishingColoring_comp_iff e).mpr hc'⟩⟩

/-- A simple graph `G` is **$d$-distinguishable** if it admits a distinguishing vertex coloring
into `Fin d`. -/
def IsDistinguishable {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ c : V → Fin d, G.IsDistinguishingVertexColoring c

/-- Definitional unfolding of `IsDistinguishable`. -/
lemma isDistinguishable_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    IsDistinguishable G d = ∃ c : V → Fin d, G.IsDistinguishingVertexColoring c := by rfl

/-- Characterization of `IsDistinguishable` via a distinguishing vertex coloring into `Fin d`. -/
@[simp, grind =]
theorem isDistinguishable_iff {V : Type*} {G : SimpleGraph V} {d : ℕ} :
    IsDistinguishable G d ↔ ∃ c : V → Fin d, G.IsDistinguishingVertexColoring c := by rfl

/-- Monotonicity of `IsDistinguishable` in the palette size `d`. -/
theorem IsDistinguishable.mono {V : Type*} {G : SimpleGraph V} {d₁ d₂ : ℕ}
    (h : IsDistinguishable G d₁) (hle : d₁ ≤ d₂) : IsDistinguishable G d₂ := by
  obtain ⟨c, hc⟩ := h
  exact ⟨Fin.castLE hle ∘ c, hc.comp_of_injective (Fin.castLE_injective hle)⟩

/-- Graph isomorphisms preserve `IsDistinguishable`. -/
theorem Iso.isDistinguishable_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {d : ℕ} :
    IsDistinguishable G d ↔ IsDistinguishable H d := by
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, (Iso.isDistinguishingVertexColoring_comp_iff e.symm).mpr
    (by simpa [Function.comp_def] using hc)⟩,
    fun ⟨c', hc'⟩ ↦ ⟨c' ∘ e, (Iso.isDistinguishingVertexColoring_comp_iff e).mpr hc'⟩⟩

/-- Every finite graph `G` on `V` is `(Fintype.card V)`-distinguishable via a bijection
`V ≃ Fin (Fintype.card V)`. -/
theorem isDistinguishable_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsDistinguishable G (Fintype.card V) := by
  let e := Fintype.equivFin V
  refine ⟨e, fun φ hφ ↦ ?_⟩
  ext v
  exact e.injective (congrFun hφ v)

/-- The **distinguishing number** $D(G)$ of a simple graph `G`, defined as the smallest
palette size `d : ℕ` for which `G` is $d$-distinguishable (`0` if none exists). -/
noncomputable def distinguishingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | IsDistinguishable G d}

/-- Definitional unfolding of `distinguishingNumber`. -/
lemma distinguishingNumber_def {V : Type*} (G : SimpleGraph V) :
    distinguishingNumber G = sInf {d : ℕ | IsDistinguishable G d} := by rfl

/-- Every finite simple graph `G` is `(distinguishingNumber G)`-distinguishable. -/
theorem isDistinguishable_distinguishingNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsDistinguishable G (distinguishingNumber G) := by
  cases nonempty_fintype V
  exact Nat.sInf_mem (s := {d : ℕ | IsDistinguishable G d})
    ⟨Fintype.card V, isDistinguishable_card G⟩

/-- For a finite simple graph `G`, the distinguishing number $D(G)$ is at most `d` if and only if
`G` is $d$-distinguishable. -/
theorem distinguishingNumber_le_iff {V : Type*} [Finite V] (G : SimpleGraph V) {d : ℕ} :
    distinguishingNumber G ≤ d ↔ IsDistinguishable G d := by
  exact ⟨fun hle ↦ (isDistinguishable_distinguishingNumber G).mono hle,
    fun hd ↦ Nat.sInf_le (s := {m : ℕ | IsDistinguishable G m}) hd⟩

/-- The distinguishing number of a finite graph never exceeds the number of vertices. -/
theorem distinguishingNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    distinguishingNumber G ≤ Fintype.card V := by
  exact (distinguishingNumber_le_iff G).mpr (isDistinguishable_card G)

/-- Every nonempty finite simple graph has distinguishing number at least `1`. -/
theorem one_le_distinguishingNumber {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ distinguishingNumber G := by
  by_contra! hlt
  have hz : distinguishingNumber G = 0 := Nat.lt_one_iff.mp hlt
  obtain ⟨c, _⟩ := hz ▸ isDistinguishable_distinguishingNumber G
  exact Fin.elim0 (c (Classical.arbitrary V))

/-- On a nonempty finite vertex type, $D(G) = 1$ if and only if `G` is asymmetric. -/
theorem distinguishingNumber_eq_one_iff {V : Type*} [Finite V] [Nonempty V]
    (G : SimpleGraph V) :
    distinguishingNumber G = 1 ↔ G.IsAsymmetric := by
  rw [le_antisymm_iff, and_iff_left (one_le_distinguishingNumber G), distinguishingNumber_le_iff,
    isDistinguishable_iff, G.isAsymmetric_iff_forall_eq_one]
  refine ⟨fun ⟨c, hc⟩ φ ↦ hc φ (funext fun v ↦ Subsingleton.elim _ _),
    fun h ↦ ⟨fun _ ↦ 0, fun φ _ ↦ h φ⟩⟩

/-- Graph isomorphisms preserve `distinguishingNumber`. -/
theorem Iso.distinguishingNumber_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    distinguishingNumber G = distinguishingNumber H := by
  simp only [distinguishingNumber_def, Iso.isDistinguishable_iff e]

/-- On any finite simple graph, the natural-number distinguishing number `distinguishingNumber G`
coincides with the cardinal-valued `SimpleGraph.vertexDistinguishingNumber`. -/
theorem natCast_distinguishingNumber_eq_vertexDistinguishingNumber {V : Type u} [Finite V]
    (G : SimpleGraph V) :
    (distinguishingNumber G : Cardinal.{u}) = G.vertexDistinguishingNumber := by
  have hex : ∀ d : ℕ, IsDistinguishable G d → G.IsVertexDistinguishable (d : Cardinal.{u}) := by
    rintro d ⟨c, hc⟩
    exact ⟨ULift.{u} (Fin d), ULift.up ∘ c, by simp, hc.comp_of_injective ULift.up_injective⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, hex _ (isDistinguishable_distinguishingNumber G)⟩ ?_
    rintro κ ⟨K, c, rfl, hc⟩
    rcases lt_or_ge (#K) Cardinal.aleph0 with hfin | hinf
    · obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.mp hfin
      have heq : #K = #(ULift.{u} (Fin m)) := by simp [hm]
      obtain ⟨e⟩ := Cardinal.eq.mp heq
      have hdist : IsDistinguishable G m :=
        ⟨ULift.down ∘ e ∘ c,
          hc.comp_of_injective (Equiv.ulift.injective.comp e.injective)⟩
      rw [hm]
      exact Nat.cast_le.mpr ((distinguishingNumber_le_iff G).mpr hdist)
    · exact (Cardinal.natCast_lt_aleph0 (n := distinguishingNumber G)).le.trans hinf
  · exact csInf_le (OrderBot.bddBelow _) (hex _ (isDistinguishable_distinguishingNumber G))

end DistinguishingNumber

/-! ### 2. Coloring Equivalence, Orbit Counts $\Phi_k(G)$ and $\varphi_k(G)$, and Binomial Sum -/

section OrbitCounts

/-- Two vertex colorings `c₁, c₂ : V → K` of `G` are **equivalent** if there exists a graph
automorphism `α : G ≃g G` such that `c₁ v = c₂ (α v)` for every vertex `v : V`. -/
def ColoringsEquiv {V K : Type*} (G : SimpleGraph V) (c₁ c₂ : V → K) : Prop :=
  ∃ α : G ≃g G, ∀ v : V, c₁ v = c₂ (α v)

/-- Definitional unfolding of `ColoringsEquiv`. -/
lemma coloringsEquiv_def {V K : Type*} (G : SimpleGraph V) (c₁ c₂ : V → K) :
    ColoringsEquiv G c₁ c₂ = (∃ α : G ≃g G, ∀ v : V, c₁ v = c₂ (α v)) := by rfl

/-- Characterization of `ColoringsEquiv` via pullbacks along `G ≃g G`. -/
@[simp, grind =]
theorem coloringsEquiv_iff {V K : Type*} {G : SimpleGraph V} {c₁ c₂ : V → K} :
    ColoringsEquiv G c₁ c₂ ↔ ∃ α : G ≃g G, ∀ v : V, c₁ v = c₂ (α v) := by rfl

/-- Reflexivity of `ColoringsEquiv`. -/
@[refl]
theorem ColoringsEquiv.refl {V K : Type*} (G : SimpleGraph V) (c : V → K) :
    ColoringsEquiv G c c := by
  exact ⟨1, fun _ ↦ rfl⟩

/-- Symmetry of `ColoringsEquiv`. -/
@[symm]
theorem ColoringsEquiv.symm {V K : Type*} {G : SimpleGraph V} {c₁ c₂ : V → K}
    (h : ColoringsEquiv G c₁ c₂) : ColoringsEquiv G c₂ c₁ := by
  obtain ⟨α, hα⟩ := h
  exact ⟨α.symm, fun v ↦ by simpa using (hα (α.symm v)).symm⟩

/-- Transitivity of `ColoringsEquiv`. -/
@[trans]
theorem ColoringsEquiv.trans {V K : Type*} {G : SimpleGraph V} {c₁ c₂ c₃ : V → K}
    (h₁₂ : ColoringsEquiv G c₁ c₂) (h₂₃ : ColoringsEquiv G c₂ c₃) :
    ColoringsEquiv G c₁ c₃ := by
  obtain ⟨α, hα⟩ := h₁₂
  obtain ⟨β, hβ⟩ := h₂₃
  exact ⟨α.trans β, fun v ↦ (hα v).trans (hβ (α v))⟩

/-- The `Setoid` on vertex colorings `V → K` induced by `ColoringsEquiv G`. -/
def coloringsEquivSetoid {V : Type*} (G : SimpleGraph V) (K : Type*) : Setoid (V → K) where
  r := ColoringsEquiv G
  iseqv := by exact ⟨ColoringsEquiv.refl G, ColoringsEquiv.symm, ColoringsEquiv.trans⟩

/-- Equivalent colorings use the exact same set of colors (`Set.range`). -/
theorem ColoringsEquiv.range_eq {V K : Type*} {G : SimpleGraph V} {c₁ c₂ : V → K}
    (h : ColoringsEquiv G c₁ c₂) : Set.range c₁ = Set.range c₂ := by
  obtain ⟨α, hα⟩ := h
  have hc : c₁ = c₂ ∘ α := funext hα
  rw [hc, α.surjective.range_comp]

/-- Equivalence of colorings preserves surjectivity. -/
theorem ColoringsEquiv.surjective_iff {V K : Type*} {G : SimpleGraph V} {c₁ c₂ : V → K}
    (h : ColoringsEquiv G c₁ c₂) : Function.Surjective c₁ ↔ Function.Surjective c₂ := by
  rw [← Set.range_eq_univ, h.range_eq, Set.range_eq_univ]

/-- Equivalence of colorings preserves `SimpleGraph.IsDistinguishingVertexColoring`. -/
theorem ColoringsEquiv.isDistinguishingVertexColoring_iff {V K : Type*} {G : SimpleGraph V}
    {c₁ c₂ : V → K} (h : ColoringsEquiv G c₁ c₂) :
    G.IsDistinguishingVertexColoring c₁ ↔ G.IsDistinguishingVertexColoring c₂ := by
  obtain ⟨α, hα⟩ := h
  have hc : c₁ = c₂ ∘ α := funext hα
  rw [hc]
  exact Iso.isDistinguishingVertexColoring_comp_iff α

/-- Equivalence of `Fin k`-colorings preserves `IsExactDistinguishingColoring`. -/
theorem ColoringsEquiv.isExactDistinguishingColoring_iff {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {c₁ c₂ : V → Fin k} (h : ColoringsEquiv G c₁ c₂) :
    IsExactDistinguishingColoring G k c₁ ↔ IsExactDistinguishingColoring G k c₂ := by
  exact and_congr h.surjective_iff h.isDistinguishingVertexColoring_iff

/-- The number $\Phi_k(G)$ of non-equivalent distinguishing vertex colorings of `G` with palette
`Fin k` (`0` if infinitely many). -/
noncomputable def distColoringOrbitCount {V : Type*} (G : SimpleGraph V)
    (k : ℕ) : ℕ :=
  Nat.card (Quotient ((coloringsEquivSetoid G (Fin k)).comap
    (Subtype.val : {c : V → Fin k // G.IsDistinguishingVertexColoring c} → V → Fin k)))

/-- Definitional unfolding of `distColoringOrbitCount`. -/
lemma distColoringOrbitCount_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    distColoringOrbitCount G k =
      Nat.card (Quotient ((coloringsEquivSetoid G (Fin k)).comap
        (Subtype.val : {c : V → Fin k // G.IsDistinguishingVertexColoring c} → V → Fin k))) := by
  rfl

/-- The number $\varphi_k(G)$ of non-equivalent exact $k$-distinguishing vertex colorings of `G`
with palette `Fin k` (`0` if infinitely many or none). -/
noncomputable def exactDistColoringOrbitCount {V : Type*} (G : SimpleGraph V)
    (k : ℕ) : ℕ :=
  Nat.card (Quotient ((coloringsEquivSetoid G (Fin k)).comap
    (Subtype.val : {c : V → Fin k // IsExactDistinguishingColoring G k c} → V → Fin k)))

/-- Definitional unfolding of `exactDistColoringOrbitCount`. -/
lemma exactDistColoringOrbitCount_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    exactDistColoringOrbitCount G k =
      Nat.card (Quotient ((coloringsEquivSetoid G (Fin k)).comap
        (Subtype.val : {c : V → Fin k // IsExactDistinguishingColoring G k c} → V → Fin k))) := by
  rfl

private instance instFiniteAut {V : Type*} [Finite V] (G : SimpleGraph V) : Finite (G ≃g G) :=
  Finite.of_injective (fun α : G ≃g G ↦ (α : V → V)) DFunLike.coe_injective

private lemma card_aut_pos {V : Type*} [Finite V] (G : SimpleGraph V) :
    0 < Nat.card (G ≃g G) :=
  @Nat.card_pos (G ≃g G) ⟨1⟩ (instFiniteAut G)

/-- Free orbit-counting bijection: for any `ColoringsEquiv`-invariant subset of distinguishing
colorings, `(G ≃g G) × Quotient` bijects with the raw subtype of colorings. -/
private noncomputable def autProdQuotientEquivSubtype {V K : Type*} (G : SimpleGraph V)
    {p : (V → K) → Prop}
    (hp_equiv : ∀ {c₁ c₂ : V → K}, ColoringsEquiv G c₁ c₂ → p c₁ → p c₂)
    (hp_dist : ∀ {c : V → K}, p c → G.IsDistinguishingVertexColoring c) :
    (G ≃g G) × Quotient ((coloringsEquivSetoid G K).comap (Subtype.val : Subtype p → V → K)) ≃
      Subtype p := by
  let S := (coloringsEquivSetoid G K).comap (Subtype.val : Subtype p → V → K)
  let f : (G ≃g G) × Quotient S → Subtype p := fun ⟨α, q⟩ ↦
    ⟨q.out.val ∘ α, hp_equiv ⟨α.symm, fun v ↦ by simp⟩ q.out.property⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨α₁, q₁⟩ ⟨α₂, q₂⟩ h
    have hval : q₁.out.val ∘ α₁ = q₂.out.val ∘ α₂ := congrArg Subtype.val h
    have hq₁ : Quotient.mk S (f (α₁, q₁)) = q₁ := by
      have heq : S (f (α₁, q₁)) q₁.out := ⟨α₁, fun _ ↦ rfl⟩
      exact (Quotient.sound heq).trans (Quotient.out_eq q₁)
    have hq₂ : Quotient.mk S (f (α₂, q₂)) = q₂ := by
      have heq : S (f (α₂, q₂)) q₂.out := ⟨α₂, fun _ ↦ rfl⟩
      exact (Quotient.sound heq).trans (Quotient.out_eq q₂)
    have hqq : q₁ = q₂ := hq₁.symm.trans ((congrArg (Quotient.mk S) h).trans hq₂)
    subst hqq
    let φ : G ≃g G := α₂.symm.trans α₁
    have hφ : q₁.out.val ∘ φ = q₁.out.val := funext fun v ↦ by
      simpa [φ, Function.comp_apply] using congrFun hval (α₂.symm v)
    have hφ1 : φ = 1 := hp_dist q₁.out.property φ hφ
    have hα : α₁ = α₂ := by
      ext v
      have hv := DFunLike.congr_fun hφ1 (α₂ v)
      simpa [φ] using hv
    exact Prod.ext hα rfl
  · intro x
    let q : Quotient S := Quotient.mk S x
    have hx : S x q.out := Quotient.exact (Quotient.out_eq q).symm
    obtain ⟨α, hα⟩ := hx
    refine ⟨(α, q), Subtype.ext (funext fun v ↦ (hα v).symm)⟩

/-- Free orbit-counting identity for distinguishing colorings:
$|\mathrm{Aut}(G)| \cdot \Phi_k(G)$ equals the total number (`Nat.card`) of distinguishing
`Fin k`-colorings of `G`. -/
theorem card_aut_mul_distColoringOrbitCount {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Nat.card (G ≃g G) * distColoringOrbitCount G k =
      Nat.card {c : V → Fin k // G.IsDistinguishingVertexColoring c} := by
  rw [distColoringOrbitCount_def, ← Nat.card_prod]
  exact Nat.card_congr (autProdQuotientEquivSubtype G
    (fun h hc ↦ h.isDistinguishingVertexColoring_iff.mp hc) (fun hc ↦ hc))

/-- Free orbit-counting identity for exact distinguishing colorings:
$|\mathrm{Aut}(G)| \cdot \varphi_k(G)$ equals the total number (`Nat.card`) of exact
$k$-distinguishing colorings of `G`. -/
theorem card_aut_mul_exactDistColoringOrbitCount {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Nat.card (G ≃g G) * exactDistColoringOrbitCount G k =
      Nat.card {c : V → Fin k // IsExactDistinguishingColoring G k c} := by
  rw [exactDistColoringOrbitCount_def, ← Nat.card_prod]
  exact Nat.card_congr (autProdQuotientEquivSubtype G
    (fun h hc ↦ h.isExactDistinguishingColoring_iff.mp hc) (fun hc ↦ hc.2))

private def Iso.autCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (G ≃g G) ≃ (H ≃g H) where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv φ := by ext v; simp
  right_inv ψ := by ext w; simp

private def Iso.quotientColoringsEquiv {V W K : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {p : (V → K) → Prop} {q : (W → K) → Prop}
    (hpq : ∀ c : W → K, p (c ∘ e) ↔ q c) :
    Quotient ((coloringsEquivSetoid G K).comap (Subtype.val : Subtype p → V → K)) ≃
      Quotient ((coloringsEquivSetoid H K).comap (Subtype.val : Subtype q → W → K)) := by
  let SG := (coloringsEquivSetoid G K).comap (Subtype.val : Subtype p → V → K)
  let SH := (coloringsEquivSetoid H K).comap (Subtype.val : Subtype q → W → K)
  have hqp : ∀ c : V → K, q (c ∘ e.symm) ↔ p c := fun c ↦ by
    rw [← hpq (c ∘ e.symm)]
    have hcomp : (c ∘ e.symm) ∘ e = c := funext fun v ↦ by simp
    rw [hcomp]
  exact
    { toFun := Quotient.lift (fun c ↦ Quotient.mk SH ⟨c.1 ∘ e.symm, (hqp c.1).mpr c.2⟩)
        fun a b ⟨α, hα⟩ ↦ Quotient.sound
          ⟨Iso.autCongr e α, fun w ↦ by simpa [Iso.autCongr] using hα (e.symm w)⟩
      invFun := Quotient.lift (fun c ↦ Quotient.mk SG ⟨c.1 ∘ e, (hpq c.1).mpr c.2⟩)
        fun a b ⟨β, hβ⟩ ↦ Quotient.sound
          ⟨Iso.autCongr e.symm β, fun v ↦ by simpa [Iso.autCongr] using hβ (e v)⟩
      left_inv := Quotient.ind fun c ↦ Quotient.sound ⟨1, fun v ↦ by simp⟩
      right_inv := Quotient.ind fun c ↦ Quotient.sound ⟨1, fun w ↦ by simp⟩ }

/-- Graph isomorphisms preserve $\Phi_k(G)$. -/
theorem Iso.distColoringOrbitCount_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    distColoringOrbitCount G k = distColoringOrbitCount H k := by
  exact Nat.card_congr
    (Iso.quotientColoringsEquiv e fun _ ↦ Iso.isDistinguishingVertexColoring_comp_iff e)

/-- Graph isomorphisms preserve $\varphi_k(G)$. -/
theorem Iso.exactDistColoringOrbitCount_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) :
    exactDistColoringOrbitCount G k = exactDistColoringOrbitCount H k := by
  exact Nat.card_congr
    (Iso.quotientColoringsEquiv e fun _ ↦ Iso.isExactDistinguishingColoring_comp_iff e)

/-- When `G` admits no exact $k$-distinguishing coloring, $\varphi_k(G) = 0$. -/
theorem exactDistColoringOrbitCount_eq_zero_of_not_exists {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (h : ¬∃ c : V → Fin k, IsExactDistinguishingColoring G k c) :
    exactDistColoringOrbitCount G k = 0 := by
  rw [exactDistColoringOrbitCount_def]
  have hempty : IsEmpty (Quotient ((coloringsEquivSetoid G (Fin k)).comap
      (Subtype.val : {c : V → Fin k // IsExactDistinguishingColoring G k c} → V → Fin k))) :=
    ⟨Quotient.ind fun ⟨c, hc⟩ ↦ h ⟨c, hc⟩⟩
  exact @Nat.card_of_isEmpty _ hempty

/-- Whenever $k < D(G)$, $\varphi_k(G) = 0$. -/
theorem exactDistColoringOrbitCount_eq_zero_of_lt {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hk : k < distinguishingNumber G) :
    exactDistColoringOrbitCount G k = 0 := by
  refine exactDistColoringOrbitCount_eq_zero_of_not_exists G ?_
  rintro ⟨c, _, hc⟩
  exact hk.not_ge (Nat.sInf_le (s := {m : ℕ | IsDistinguishable G m}) ⟨c, hc⟩)

/-- Partition of `Fin k`-valued maps satisfying an injection-invariant property `P` according to
the cardinality `i` of their image `S : Finset (Fin k)`. -/
private lemma card_subtype_eq_sum_choose_mul_surjective {V : Type*} [Finite V]
    (P : ∀ {m : ℕ}, (V → Fin m) → Prop)
    (hP : ∀ {m₁ m₂ : ℕ} (f : Fin m₁ ↪ Fin m₂) (c : V → Fin m₁), P (f ∘ c) ↔ P c) (k : ℕ) :
    Nat.card {c : V → Fin k // P c} =
      ∑ i ∈ Finset.range (k + 1),
        k.choose i * Nat.card {c : V → Fin i // Function.Surjective c ∧ P c} := by
  classical
  cases nonempty_fintype V
  let fiberEquiv : ∀ S : Finset (Fin k),
      {c : V → Fin k // Finset.univ.image c = S ∧ P c} ≃
        {c' : V → Fin S.card // Function.Surjective c' ∧ P c'} := fun S ↦ by
    let eS := S.orderIsoOfFin rfl
    let emb : Fin S.card ↪ Fin k :=
      ⟨fun j ↦ (eS j).val, fun j₁ j₂ hj ↦ eS.injective (Subtype.ext hj)⟩
    have hemb : ∀ j : Fin S.card, emb j = (eS j).val := fun _ ↦ rfl
    refine
      { toFun := fun ⟨c, hS, hcP⟩ ↦
          ⟨fun v ↦ eS.symm ⟨c v, hS ▸ Finset.mem_image_of_mem c (Finset.mem_univ v)⟩, ?_, ?_⟩
        invFun := fun ⟨c', hc'surj, hc'P⟩ ↦ ⟨emb ∘ c', ?_, (hP emb c').mpr hc'P⟩
        left_inv := fun ⟨c, _, _⟩ ↦ Subtype.ext (funext fun v ↦ by simp [hemb])
        right_inv := fun ⟨c', _, _⟩ ↦ Subtype.ext (funext fun v ↦ by simp [hemb]) }
    · intro j
      have hj : (eS j).val ∈ Finset.univ.image c := hS.symm ▸ (eS j).property
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hj
      refine ⟨v, ?_⟩
      dsimp only
      have heq : (⟨c v, hS ▸ Finset.mem_image_of_mem c (Finset.mem_univ v)⟩ : S) = eS j :=
        Subtype.ext hv
      rw [heq, eS.symm_apply_apply]
    · have hcomp : (emb ∘ fun v ↦ eS.symm ⟨c v,
          hS ▸ Finset.mem_image_of_mem c (Finset.mem_univ v)⟩) = c :=
        funext fun v ↦ by simp [hemb]
      exact (hP emb _).mp (hcomp.symm ▸ hcP)
    · ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, hemb]
      refine ⟨fun ⟨v, hv⟩ ↦ hv ▸ (eS (c' v)).property, fun hx ↦ ?_⟩
      obtain ⟨v, hv⟩ := hc'surj (eS.symm ⟨x, hx⟩)
      exact ⟨v, by simp [hv]⟩
  let sigmaEquiv : {c : V → Fin k // P c} ≃
      Σ S : Finset (Fin k), {c : V → Fin k // Finset.univ.image c = S ∧ P c} :=
    { toFun := fun ⟨c, hcP⟩ ↦ ⟨Finset.univ.image c, ⟨c, rfl, hcP⟩⟩
      invFun := fun ⟨_, ⟨c, _, hcP⟩⟩ ↦ ⟨c, hcP⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, rfl, _⟩⟩ ↦ rfl }
  let g : ℕ → ℕ := fun i ↦ Nat.card {c' : V → Fin i // Function.Surjective c' ∧ P c'}
  have htot : Nat.card {c : V → Fin k // P c} = ∑ S : Finset (Fin k), g S.card := by
    rw [Nat.card_congr sigmaEquiv, Nat.card_sigma]
    exact Finset.sum_congr rfl fun S _ ↦ Nat.card_congr (fiberEquiv S)
  rw [htot]
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin k))),
      S.card ∈ Finset.range (k + 1) := fun S _ ↦
    Finset.mem_range_succ_iff.mpr (S.card_le_univ.trans_eq (Fintype.card_fin k))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfilt : Finset.filter (fun S : Finset (Fin k) ↦ S.card = i) Finset.univ =
      (Finset.univ : Finset (Fin k)).powersetCard i := by
    ext S
    simp [Finset.mem_powersetCard]
  have hsum : ∑ S ∈ Finset.filter (fun S : Finset (Fin k) ↦ S.card = i) Finset.univ, g S.card =
      ∑ _S ∈ (Finset.univ : Finset (Fin k)).powersetCard i, g i := by
    rw [hfilt]
    exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Binomial relation between $\Phi_k(G)$ and $\varphi_i(G)$ for a finite simple graph `G`:
$\Phi_k(G) = \sum_{i = D(G)}^k \binom{k}{i} \varphi_i(G)$. -/
theorem distColoringOrbitCount_eq_sum_choose_mul {V : Type*} [Finite V] (G : SimpleGraph V)
    (k : ℕ) :
    distColoringOrbitCount G k =
      ∑ i ∈ Finset.Icc (distinguishingNumber G) k,
        k.choose i * exactDistColoringOrbitCount G i := by
  have hpart := card_subtype_eq_sum_choose_mul_surjective
    (V := V) (P := fun c ↦ G.IsDistinguishingVertexColoring c)
    (fun f c ↦ ⟨fun h φ hφ ↦ h φ (by rw [Function.comp_assoc, hφ]),
      fun h ↦ h.comp_of_injective f.injective⟩) k
  apply Nat.mul_left_cancel (card_aut_pos G)
  rw [card_aut_mul_distColoringOrbitCount, hpart, Finset.mul_sum]
  have hrhs : ∑ i ∈ Finset.Icc (distinguishingNumber G) k,
      Nat.card (G ≃g G) * (k.choose i * exactDistColoringOrbitCount G i) =
      ∑ i ∈ Finset.Icc (distinguishingNumber G) k,
        k.choose i * Nat.card {c : V → Fin i //
          Function.Surjective c ∧ G.IsDistinguishingVertexColoring c} := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_comm (Nat.card (G ≃g G)) (k.choose i), mul_assoc,
      card_aut_mul_exactDistColoringOrbitCount]
    rfl
  rw [hrhs]
  have hzero : ∀ i : ℕ, i < distinguishingNumber G →
      k.choose i * Nat.card {c : V → Fin i //
        Function.Surjective c ∧ G.IsDistinguishingVertexColoring c} = 0 := by
    intro i hi
    have hempty : IsEmpty {c : V → Fin i //
        Function.Surjective c ∧ G.IsDistinguishingVertexColoring c} :=
      ⟨fun ⟨c, _, hc⟩ ↦ hi.not_ge ((distinguishingNumber_le_iff G).mpr ⟨c, hc⟩)⟩
    rw [@Nat.card_of_isEmpty _ hempty, mul_zero]
  rcases le_or_gt (distinguishingNumber G) k with hle | hgt
  · refine (Finset.sum_subset ?_ ?_).symm
    · intro i hi
      exact Finset.mem_range_succ_iff.mpr (Finset.mem_Icc.mp hi).2
    · intro i hi hnot
      have hlt : i < distinguishingNumber G := by
        have hik : i ≤ k := Finset.mem_range_succ_iff.mp hi
        by_contra! hge
        exact hnot (Finset.mem_Icc.mpr ⟨hge, hik⟩)
      exact hzero i hlt
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    exact hzero i ((Finset.mem_range_succ_iff.mp hi).trans_lt hgt)

/-- Recursive inversion expressing $\varphi_k(G)$ in terms of $\Phi_k(G)$ and lower
$\varphi_i(G)$ values for a finite simple graph `G` and $k \ge D(G)$:
$\varphi_k(G) = \Phi_k(G) - \sum_{i = D(G)}^{k - 1} \binom{k}{i} \varphi_i(G)$. -/
theorem exactDistColoringOrbitCount_eq_sub_sum {V : Type*} [Finite V] (G : SimpleGraph V)
    {k : ℕ} (hk : distinguishingNumber G ≤ k) :
    exactDistColoringOrbitCount G k =
      distColoringOrbitCount G k -
        ∑ i ∈ Finset.Ico (distinguishingNumber G) k,
          k.choose i * exactDistColoringOrbitCount G i := by
  have hins : Finset.Icc (distinguishingNumber G) k =
      insert k (Finset.Ico (distinguishingNumber G) k) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [distColoringOrbitCount_eq_sum_choose_mul, hins,
    Finset.sum_insert (by simp), Nat.choose_self, one_mul, Nat.add_sub_cancel]

end OrbitCounts

/-! ### 3. Distinguishing Threshold $\theta(G)$, Stirling Formula, Cycle Count, and Motion -/

section ThresholdAndCycles

/-- The **distinguishing threshold** $\theta(G)$ of a simple graph `G`: the minimum positive
integer `t` such that for every `k ≥ t`, every surjective coloring `c : V → Fin k` is
distinguishing (`0` if no such `t` exists). -/
noncomputable def distinguishingThreshold {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ c : V → Fin k, Function.Surjective c →
    G.IsDistinguishingVertexColoring c}

/-- Definitional unfolding of `distinguishingThreshold`. -/
lemma distinguishingThreshold_def {V : Type*} (G : SimpleGraph V) :
    distinguishingThreshold G =
      sInf {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ c : V → Fin k, Function.Surjective c →
        G.IsDistinguishingVertexColoring c} := by rfl

private lemma max_one_card_mem_thresholdSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    max 1 (Fintype.card V) ∈
      {t : ℕ | 1 ≤ t ∧ ∀ k ≥ t, ∀ c : V → Fin k, Function.Surjective c →
        G.IsDistinguishingVertexColoring c} := by
  refine ⟨le_max_left 1 _, fun k hk c hc φ hφ ↦ ?_⟩
  have hle : k ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_surjective c hc
  have hcard : Fintype.card V = Fintype.card (Fin k) := by
    simp only [Fintype.card_fin]
    exact le_antisymm ((le_max_right 1 (Fintype.card V)).trans hk) hle
  have hbij : Function.Bijective c :=
    (Fintype.bijective_iff_surjective_and_card c).mpr ⟨hc, hcard⟩
  ext v
  exact hbij.injective (congrFun hφ v)

/-- The distinguishing threshold of every finite graph satisfies `1 ≤ distinguishingThreshold G`. -/
theorem one_le_distinguishingThreshold {V : Type*} [Finite V] (G : SimpleGraph V) :
    1 ≤ distinguishingThreshold G := by
  cases nonempty_fintype V
  exact (Nat.sInf_mem ⟨max 1 (Fintype.card V), max_one_card_mem_thresholdSet G⟩).1

/-- For a finite simple graph `G`, every surjective `Fin k`-coloring with
`k ≥ distinguishingThreshold G` is distinguishing. -/
theorem distinguishingThreshold_spec {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∀ k ≥ distinguishingThreshold G, ∀ c : V → Fin k, Function.Surjective c →
      G.IsDistinguishingVertexColoring c := by
  cases nonempty_fintype V
  exact (Nat.sInf_mem ⟨max 1 (Fintype.card V), max_one_card_mem_thresholdSet G⟩).2

/-- Characterization of upper bounds `distinguishingThreshold G ≤ t` for positive integers `t` on a
finite simple graph `G`. -/
theorem distinguishingThreshold_le_iff {V : Type*} [Finite V] (G : SimpleGraph V) {t : ℕ}
    (ht : 1 ≤ t) :
    distinguishingThreshold G ≤ t ↔
      ∀ k ≥ t, ∀ c : V → Fin k, Function.Surjective c →
        G.IsDistinguishingVertexColoring c := by
  exact ⟨fun hle k hk ↦ distinguishingThreshold_spec G k (hle.trans hk),
    fun h ↦ Nat.sInf_le ⟨ht, h⟩⟩

/-- The distinguishing threshold never exceeds `max 1 (Fintype.card V)`. -/
theorem distinguishingThreshold_le_max_one_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    distinguishingThreshold G ≤ max 1 (Fintype.card V) := by
  exact Nat.sInf_le (max_one_card_mem_thresholdSet G)

/-- A finite simple graph has distinguishing threshold `1` if and only if it is asymmetric. -/
theorem distinguishingThreshold_eq_one_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    distinguishingThreshold G = 1 ↔ G.IsAsymmetric := by
  rw [le_antisymm_iff, and_iff_left (one_le_distinguishingThreshold G),
    distinguishingThreshold_le_iff G le_rfl, G.isAsymmetric_iff_forall_eq_one]
  refine ⟨fun h φ ↦ ?_, fun h k _ c _ φ _ ↦ h φ⟩
  rcases isEmpty_or_nonempty V with hE | hNE
  · exact RelIso.ext isEmptyElim
  · have hsurj : Function.Surjective (fun _ : V ↦ (0 : Fin 1)) := fun y ↦
      ⟨Classical.arbitrary V, Subsingleton.elim _ _⟩
    exact h 1 le_rfl (fun _ ↦ 0) hsurj φ (funext fun _ ↦ Subsingleton.elim _ _)

/-- Graph isomorphisms preserve `distinguishingThreshold`. -/
theorem Iso.distinguishingThreshold_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    distinguishingThreshold G = distinguishingThreshold H := by
  have hiff : ∀ t : ℕ,
      (∀ k ≥ t, ∀ c : V → Fin k, Function.Surjective c → G.IsDistinguishingVertexColoring c) ↔
        (∀ k ≥ t, ∀ c' : W → Fin k, Function.Surjective c' →
          H.IsDistinguishingVertexColoring c') := by
    intro t
    refine ⟨fun h k hk c' hc' ↦ ?_, fun h k hk c hc ↦ ?_⟩
    · exact (Iso.isDistinguishingVertexColoring_comp_iff e).mp
        (h k hk (c' ∘ e) (hc'.comp e.surjective))
    · have hcomp := h k hk (c ∘ e.symm) (hc.comp e.symm.surjective)
      exact (Iso.isDistinguishingVertexColoring_comp_iff e.symm).mp hcomp
        |> fun hd ↦ by simpa [Function.comp_def] using hd
  simp only [distinguishingThreshold_def, hiff]

/-- The number of surjective maps `V → Fin k` on a finite type `V` equals
$k! \cdot S(|V|, k)$, where `Nat.stirlingSecond` is the Stirling number of the second kind. -/
theorem card_surjective_eq_factorial_mul_stirlingSecond {V : Type*} [Fintype V] (k : ℕ) :
    Nat.card {c : V → Fin k // Function.Surjective c} =
      k.factorial * Nat.stirlingSecond (Fintype.card V) k := by
  refine Nat.strong_induction_on k fun k ih ↦ ?_
  let n := Fintype.card V
  have hpow_surj : k ^ n = ∑ j ∈ Finset.range (k + 1),
      k.choose j * Nat.card {c : V → Fin j // Function.Surjective c} := by
    have hpart := card_subtype_eq_sum_choose_mul_surjective
      (V := V) (P := fun _ ↦ True) (fun _ _ ↦ Iff.rfl) k
    rw [Nat.card_subtype_true, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card] at hpart
    rw [hpart]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (k.choose j * ·) ?_
    exact Nat.card_congr
      { toFun := fun c ↦ ⟨c.1, c.2.1⟩
        invFun := fun c ↦ ⟨c.1, c.2, trivial⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hpow_stirl : k ^ n = ∑ j ∈ Finset.range (k + 1),
      k.choose j * (j.factorial * Nat.stirlingSecond n j) := by
    rw [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial k n]
    have hterm : ∀ j : ℕ, Nat.stirlingSecond n j * k.descFactorial j =
        k.choose j * (j.factorial * Nat.stirlingSecond n j) := fun j ↦ by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ring
    simp_rw [hterm]
    rcases le_or_gt n k with hnk | hkn
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_
      have hgt : n < j := by
        simp only [Finset.mem_range] at hj hnot
        omega
      simp [Nat.stirlingSecond_eq_zero_of_lt hgt]
    · refine (Finset.sum_subset (Finset.range_mono (by omega)) fun j hj hnot ↦ ?_).symm
      have hgt : k < j := by
        simp only [Finset.mem_range] at hj hnot
        omega
      simp [Nat.choose_eq_zero_of_lt hgt]
  rw [Finset.sum_range_succ, Nat.choose_self, one_mul] at hpow_surj hpow_stirl
  have hprev : ∑ j ∈ Finset.range k,
        k.choose j * Nat.card {c : V → Fin j // Function.Surjective c} =
      ∑ j ∈ Finset.range k, k.choose j * (j.factorial * Nat.stirlingSecond n j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]
  have heq := hpow_surj.symm.trans hpow_stirl
  rw [hprev] at heq
  exact Nat.add_left_cancel heq

/-- Above the distinguishing threshold (`k ≥ distinguishingThreshold G`), the number of
non-equivalent exact $k$-distinguishing colorings satisfies
$\varphi_k(G) = (k! \cdot S(|V|, k)) / |\mathrm{Aut}(G)|$ in exact natural-number division. -/
theorem exactDistColoringOrbitCount_eq_div_card_aut {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : ℕ} (hk : distinguishingThreshold G ≤ k) :
    exactDistColoringOrbitCount G k =
      (k.factorial * Nat.stirlingSecond (Fintype.card V) k) / Nat.card (G ≃g G) := by
  have hexact : Nat.card {c : V → Fin k // IsExactDistinguishingColoring G k c} =
      Nat.card {c : V → Fin k // Function.Surjective c} :=
    Nat.card_congr
      { toFun := fun c ↦ ⟨c.1, c.2.1⟩
        invFun := fun c ↦ ⟨c.1, c.2, distinguishingThreshold_spec G k hk c.1 c.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hmul := card_aut_mul_exactDistColoringOrbitCount G k
  rw [hexact, card_surjective_eq_factorial_mul_stirlingSecond] at hmul
  rw [← hmul, mul_comm]
  exact (Nat.mul_div_cancel _ (card_aut_pos G)).symm

/-- Rational-valued form of the formula for $\varphi_k(G)$ when `k ≥ distinguishingThreshold G`:
$(\varphi_k(G) : \mathbb{Q}) = (k! \cdot S(|V|, k)) / |\mathrm{Aut}(G)|$. -/
theorem exactDistColoringOrbitCount_rat_eq_div_card_aut {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : ℕ} (hk : distinguishingThreshold G ≤ k) :
    (exactDistColoringOrbitCount G k : ℚ) =
      (k.factorial * Nat.stirlingSecond (Fintype.card V) k : ℚ) / Nat.card (G ≃g G) := by
  have hexact : Nat.card {c : V → Fin k // IsExactDistinguishingColoring G k c} =
      k.factorial * Nat.stirlingSecond (Fintype.card V) k := by
    rw [← card_surjective_eq_factorial_mul_stirlingSecond (V := V) k]
    exact Nat.card_congr
      { toFun := fun c ↦ ⟨c.1, c.2.1⟩
        invFun := fun c ↦ ⟨c.1, c.2, distinguishingThreshold_spec G k hk c.1 c.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hmul : (Nat.card (G ≃g G) : ℚ) * (exactDistColoringOrbitCount G k : ℚ) =
      (k.factorial * Nat.stirlingSecond (Fintype.card V) k : ℚ) := by
    exact_mod_cast (card_aut_mul_exactDistColoringOrbitCount G k).trans hexact
  have hne : (Nat.card (G ≃g G) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (card_aut_pos G).ne'
  exact eq_div_of_mul_eq hne (by simpa [mul_comm] using hmul)

/-- The **cycle count** $|\alpha|$ of a graph automorphism `α : G ≃g G` on `V`, defined as the
number `Nat.card` of cycle-orbits of `α.toEquiv` on `V` (including fixed points as $1$-cycles;
`0` if infinitely many). -/
noncomputable def autCycleCount {V : Type*} {G : SimpleGraph V}
    (α : G ≃g G) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid α.toEquiv))

/-- Definitional unfolding of `autCycleCount`. -/
lemma autCycleCount_def {V : Type*} {G : SimpleGraph V} (α : G ≃g G) :
    autCycleCount α = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid α.toEquiv)) := by rfl

/-- Two vertices lie in the same cycle of `α` if and only if they lie in the same orbit of
`Subgroup.zpowers α.toEquiv`. -/
theorem sameCycle_iff_orbitRel {V : Type*} {G : SimpleGraph V} (α : G ≃g G) (u v : V) :
    Equiv.Perm.SameCycle α.toEquiv u v ↔
      (MulAction.orbitRel (Subgroup.zpowers α.toEquiv) V).r u v := by
  unfold Equiv.Perm.SameCycle
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subgroup.exists_zpowers]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨-i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨-i, ?_⟩⟩
  · change (α.toEquiv ^ (-i)) v = u
    simp [zpow_neg, ← hi]
  · change (α.toEquiv ^ i) v = u at hi
    simp [zpow_neg, ← hi]

/-- An automorphism `α` preserves a coloring `c` if and only if `c` is constant on every cycle of
`α`. -/
theorem comp_aut_eq_self_iff_sameCycle {V K : Type*} {G : SimpleGraph V} (α : G ≃g G)
    (c : V → K) :
    c ∘ α = c ↔ ∀ u v : V, Equiv.Perm.SameCycle α.toEquiv u v → c u = c v := by
  refine ⟨?_, fun h ↦ funext fun v ↦ ?_⟩
  · rintro hc u _ ⟨i, rfl⟩
    have hstep : ∀ n : ℕ, ∀ x : V, c ((α.toEquiv ^ n) x) = c x := by
      intro n
      induction n with
      | zero => intro x; rfl
      | succ n ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact (congrFun hc ((α.toEquiv ^ n) x)).trans (ih x)
    rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
    · exact (hstep n u).symm
    · simpa [zpow_neg] using hstep n ((α.toEquiv ^ n)⁻¹ u)
  · exact h (α v) v (Equiv.Perm.sameCycle_apply_left.mpr .rfl)

/-- Orbit-relation formulation of automorphism invariance: `c ∘ α = c` if and only if `c` is
constant on `Subgroup.zpowers α.toEquiv` orbits. -/
theorem comp_aut_eq_self_iff_orbitRel {V K : Type*} {G : SimpleGraph V} (α : G ≃g G)
    (c : V → K) :
    c ∘ α = c ↔
      ∀ u v : V, (MulAction.orbitRel (Subgroup.zpowers α.toEquiv) V).r u v → c u = c v := by
  simp_rw [← sameCycle_iff_orbitRel]
  exact comp_aut_eq_self_iff_sameCycle α c

/-- Every automorphism has at most `Fintype.card V` cycles. -/
theorem autCycleCount_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} (α : G ≃g G) :
    autCycleCount α ≤ Fintype.card V := by
  rw [autCycleCount_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective
    (Quotient.mk (Equiv.Perm.SameCycle.setoid α.toEquiv)) Quotient.mk_surjective

/-- The identity automorphism decomposes `V` into `Fintype.card V` singleton cycles. -/
@[simp]
theorem autCycleCount_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    autCycleCount (1 : G ≃g G) = Fintype.card V := by
  rw [autCycleCount_def]
  have hbot : Equiv.Perm.SameCycle.setoid (1 : G ≃g G).toEquiv = (⊥ : Setoid V) := by
    ext u v
    exact Equiv.Perm.sameCycle_one
  rw [hbot, Nat.card_congr Setoid.quotientBotEquiv, Nat.card_eq_fintype_card]

/-- An automorphism has `Fintype.card V` cycles if and only if it is the identity automorphism. -/
@[simp]
theorem autCycleCount_eq_card_iff {V : Type*} [Fintype V] {G : SimpleGraph V} (α : G ≃g G) :
    autCycleCount α = Fintype.card V ↔ α = 1 := by
  refine ⟨fun hcard ↦ ?_, fun h1 ↦ h1 ▸ autCycleCount_one G⟩
  let mkQ := Quotient.mk (Equiv.Perm.SameCycle.setoid α.toEquiv)
  have hbij : Function.Bijective mkQ :=
    Quotient.mk_surjective.bijective_of_nat_card_le
      (by rw [Nat.card_eq_fintype_card, ← hcard, autCycleCount_def])
  ext v
  have hsame : Equiv.Perm.SameCycle α.toEquiv (α v) v :=
    Equiv.Perm.sameCycle_apply_left.mpr .rfl
  exact hbij.injective (Quotient.sound hsame)

/-- On a nonempty finite vertex set, every automorphism has at least `1` cycle. -/
theorem one_le_autCycleCount {V : Type*} [Finite V] [Nonempty V] {G : SimpleGraph V}
    (α : G ≃g G) :
    1 ≤ autCycleCount α := by
  rw [autCycleCount_def]
  have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid α.toEquiv)) :=
    ⟨Quotient.mk _ (Classical.arbitrary V)⟩
  exact Nat.card_pos

/-- Concrete 5-vertex cycle-count check: an automorphism whose underlying permutation on `Fin 5`
is `(0, 2)(1)(3, 4)` (corresponding to `(1, 3)(2)(4, 5)` on `{1, 2, 3, 4, 5}`) has `3` cycles. -/
theorem autCycleCount_five_example :
    autCycleCount (Iso.completeGraph (Equiv.swap (0 : Fin 5) 2 * Equiv.swap 3 4)) = 3 := by
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 3 4
  let f : Fin 5 → Fin 3 := ![0, 1, 0, 2, 2]
  have hf_inv : f ∘ σ = f := by
    ext x
    fin_cases x <;> decide
  have hker : Equiv.Perm.SameCycle.setoid σ = Setoid.ker f := by
    ext x y
    change σ.SameCycle x y ↔ f x = f y
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · exact (comp_aut_eq_self_iff_sameCycle (Iso.completeGraph σ) f).mp hf_inv x y h
    · revert h
      fin_cases x <;> fin_cases y <;> intro h
      all_goals first
        | exact absurd h (by decide)
        | exact ⟨0, rfl⟩
        | exact ⟨1, by decide⟩
  have hsurj : Function.Surjective f := by
    intro y
    fin_cases y
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨3, by decide⟩
  rw [autCycleCount_def]
  change Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) = 3
  rw [hker, Nat.card_congr (Setoid.quotientKerEquivOfSurjective f hsurj), Nat.card_fin]

private lemma bddAbove_autCycleCount_image {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove (autCycleCount '' {α : G ≃g G | α ≠ 1}) := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, by rintro _ ⟨α, _, rfl⟩; exact autCycleCount_le_card α⟩

/-- Cycle-count formula for the distinguishing threshold: for every finite simple graph `G`,
$\theta(G) = \sup \{|\alpha| : \alpha \in \mathrm{Aut}(G) \setminus \{1\}\} + 1$. -/
theorem distinguishingThreshold_eq_sSup_autCycleCount_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    distinguishingThreshold G = sSup (autCycleCount '' {α : G ≃g G | α ≠ 1}) + 1 := by
  by_cases hasym : G.IsAsymmetric
  · have hempty : {α : G ≃g G | α ≠ 1} = ∅ := by
      ext α
      simp [G.isAsymmetric_iff_forall_eq_one.mp hasym α]
    rw [(distinguishingThreshold_eq_one_iff G).mpr hasym, hempty, Set.image_empty, csSup_empty]
    rfl
  · have hex : ∃ α : G ≃g G, α ≠ 1 := by
      by_contra! hall
      exact hasym (G.isAsymmetric_iff_forall_eq_one.mpr hall)
    obtain ⟨α₀, hα₀⟩ := hex
    have : Nonempty V := by
      by_contra hE
      rw [not_nonempty_iff] at hE
      exact hα₀ (RelIso.ext isEmptyElim)
    let S := autCycleCount '' {α : G ≃g G | α ≠ 1}
    let M := sSup S
    have hbdd : BddAbove S := bddAbove_autCycleCount_image G
    refine le_antisymm ?_ ?_
    · rw [distinguishingThreshold_le_iff G (Nat.le_add_left 1 M)]
      intro k hk c hc α hcα
      by_contra hα
      have hconst := (comp_aut_eq_self_iff_sameCycle α c).mp hcα
      let cBar : Quotient (Equiv.Perm.SameCycle.setoid α.toEquiv) → Fin k :=
        Quotient.lift c hconst
      have hcBar_surj : Function.Surjective cBar := fun y ↦ by
        obtain ⟨v, hv⟩ := hc y
        exact ⟨Quotient.mk _ v, hv⟩
      have hk_le : k ≤ autCycleCount α := by
        simpa [autCycleCount_def] using Nat.card_le_card_of_surjective cBar hcBar_surj
      have hα_le : autCycleCount α ≤ M := le_csSup hbdd ⟨α, hα, rfl⟩
      omega
    · have hmem : M ∈ S := Nat.sSup_mem ⟨autCycleCount α₀, ⟨α₀, hα₀, rfl⟩⟩ hbdd
      obtain ⟨α, hα, hM⟩ := hmem
      have hM_pos : 0 < M := hM ▸ one_le_autCycleCount α
      let Q := Quotient (Equiv.Perm.SameCycle.setoid α.toEquiv)
      have hQ_ne : Nat.card Q ≠ 0 := by
        rw [← autCycleCount_def]
        omega
      let eQ : Q ≃ Fin M := hM ▸ Nat.equivFinOfCardPos hQ_ne
      let c : V → Fin M := fun v ↦ eQ (Quotient.mk (Equiv.Perm.SameCycle.setoid α.toEquiv) v)
      have hc_surj : Function.Surjective c :=
        eQ.surjective.comp Quotient.mk_surjective
      have hc_pres : c ∘ α = c := by
        refine (comp_aut_eq_self_iff_sameCycle α c).mpr fun u v huv ↦ ?_
        exact congrArg eQ (Quotient.sound huv)
      by_contra! hlt
      have hle : distinguishingThreshold G ≤ M := Nat.lt_succ_iff.mp hlt
      exact hα (distinguishingThreshold_spec G M hle c hc_surj α hc_pres)

/-- Every non-identity automorphism `α` of a finite simple graph `G` satisfies
`autCycleCount α < distinguishingThreshold G`. -/
theorem autCycleCount_lt_distinguishingThreshold {V : Type*} [Finite V] {G : SimpleGraph V}
    {α : G ≃g G} (hα : α ≠ 1) :
    autCycleCount α < distinguishingThreshold G := by
  rw [distinguishingThreshold_eq_sSup_autCycleCount_add_one]
  exact Nat.lt_succ_of_le (le_csSup (bddAbove_autCycleCount_image G) ⟨α, hα, rfl⟩)

/-- The **motion** $m(\alpha)$ of a graph automorphism `α : G ≃g G` on `V`, defined as the number
`Nat.card` of vertices not fixed by `α` (`0` if infinitely many). -/
noncomputable def autMotion {V : Type*} {G : SimpleGraph V} (α : G ≃g G) : ℕ :=
  Nat.card {v : V // α v ≠ v}

/-- Definitional unfolding of `autMotion`. -/
lemma autMotion_def {V : Type*} {G : SimpleGraph V} (α : G ≃g G) :
    autMotion α = Nat.card {v : V // α v ≠ v} := by rfl

/-- The **motion** $m(G)$ of a simple graph `G`, defined as the infimum of $m(\alpha)$ over all
non-identity automorphisms `α ≠ 1` (`0` if `G` is asymmetric). -/
noncomputable def graphMotion {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf (autMotion '' {α : G ≃g G | α ≠ 1})

/-- Definitional unfolding of `graphMotion`. -/
lemma graphMotion_def {V : Type*} (G : SimpleGraph V) :
    graphMotion G = sInf (autMotion '' {α : G ≃g G | α ≠ 1}) := by rfl

private lemma Iso.autMotion_autCongr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (α : G ≃g G) :
    autMotion (Iso.autCongr e α) = autMotion α :=
  Nat.card_congr
    { toFun := fun w ↦ ⟨e.symm w.1, fun hfix ↦ w.2 (by simp [Iso.autCongr, hfix])⟩
      invFun := fun v ↦ ⟨e v.1, fun hfix ↦ v.2 (e.injective (by simpa [Iso.autCongr] using hfix))⟩
      left_inv := fun w ↦ Subtype.ext (by simp)
      right_inv := fun v ↦ Subtype.ext (by simp) }

/-- Graph isomorphisms preserve `graphMotion`. -/
theorem Iso.graphMotion_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    graphMotion G = graphMotion H := by
  rw [graphMotion_def, graphMotion_def]
  congr 1
  ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨α, hα, hm⟩ ↦ ⟨Iso.autCongr e α, ?_, (Iso.autMotion_autCongr e α).trans hm⟩,
    fun ⟨β, hβ, hm⟩ ↦ ⟨Iso.autCongr e.symm β, ?_, (Iso.autMotion_autCongr e.symm β).trans hm⟩⟩
  · intro h1
    exact hα ((Iso.autCongr e).injective (h1.trans (RelIso.ext fun w ↦ by simp [Iso.autCongr])))
  · intro h1
    exact hβ ((Iso.autCongr e.symm).injective
      (h1.trans (RelIso.ext fun v ↦ by simp [Iso.autCongr])))

/-- The motion of any automorphism is at most `Fintype.card V`. -/
theorem autMotion_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} (α : G ≃g G) :
    autMotion α ≤ Fintype.card V := by
  rw [autMotion_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

/-- On a finite vertex set, every non-identity automorphism moves at least `2` vertices. -/
theorem two_le_autMotion_of_ne_one {V : Type*} [Finite V] {G : SimpleGraph V} {α : G ≃g G}
    (hα : α ≠ 1) : 2 ≤ autMotion α := by
  have hex : ∃ v : V, α v ≠ v := by
    by_contra! hfix
    exact hα (RelIso.ext hfix)
  obtain ⟨v, hv⟩ := hex
  have hαv : α (α v) ≠ α v := α.injective.ne hv
  let f : Fin 2 → {w : V // α w ≠ w} := ![⟨v, hv⟩, ⟨α v, hαv⟩]
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (congrArg Subtype.val hij) hv.symm
    · exact absurd (congrArg Subtype.val hij) hv
    · rfl
  simpa [autMotion_def] using Nat.card_le_card_of_injective f hf

/-- Every non-identity automorphism `α` has at least `Fintype.card V - autMotion α + 1` cycles:
its `Fintype.card V - autMotion α` fixed points form singleton cycles, and its non-fixed vertices
contribute at least one additional cycle. -/
theorem card_sub_autMotion_add_one_le_autCycleCount {V : Type*} [Fintype V] {G : SimpleGraph V}
    {α : G ≃g G} (hα : α ≠ 1) :
    Fintype.card V - autMotion α + 1 ≤ autCycleCount α := by
  classical
  have hsum : Nat.card {v : V // α v = v} + autMotion α = Fintype.card V := by
    rw [autMotion_def, ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl (fun v : V ↦ α v = v)),
      Nat.card_eq_fintype_card]
  have hfix_card : Fintype.card V - autMotion α = Nat.card {v : V // α v = v} := by omega
  have hex : ∃ v₀ : V, α v₀ ≠ v₀ := by
    by_contra! hall
    exact hα (RelIso.ext hall)
  obtain ⟨v₀, hv₀⟩ := hex
  let Q := Quotient (Equiv.Perm.SameCycle.setoid α.toEquiv)
  let g : {v : V // α v = v} ⊕ Unit → Q :=
    Sum.elim (fun v ↦ Quotient.mk _ v.1) (fun _ ↦ Quotient.mk _ v₀)
  have hg : Function.Injective g := by
    rintro (⟨v₁, hv₁⟩ | ⟨⟩) (⟨v₂, hv₂⟩ | ⟨⟩) heq
    · have hsc : Equiv.Perm.SameCycle α.toEquiv v₁ v₂ := Quotient.exact heq
      exact congrArg Sum.inl (Subtype.ext (hsc.eq_of_left hv₁))
    · have hsc : Equiv.Perm.SameCycle α.toEquiv v₁ v₀ := Quotient.exact heq
      have heq₀ : v₁ = v₀ := hsc.eq_of_left hv₁
      exact absurd (heq₀ ▸ hv₁) hv₀
    · have hsc : Equiv.Perm.SameCycle α.toEquiv v₀ v₂ := Quotient.exact heq
      have heq₀ : v₀ = v₂ := hsc.eq_of_right hv₂
      exact absurd (heq₀.symm ▸ hv₂) hv₀
    · rfl
  have hle := Nat.card_le_card_of_injective g hg
  rw [Nat.card_sum, @Nat.card_unique Unit _ _, ← hfix_card] at hle
  rwa [autCycleCount_def]

/-- The motion of any finite graph is at most `Fintype.card V`. -/
theorem graphMotion_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphMotion G ≤ Fintype.card V := by
  rw [graphMotion_def]
  by_cases h : ∃ α : G ≃g G, α ≠ 1
  · obtain ⟨α, hα⟩ := h
    exact (Nat.sInf_le (s := autMotion '' {β : G ≃g G | β ≠ 1}) ⟨α, hα, rfl⟩).trans
      (autMotion_le_card α)
  · push Not at h
    have hempty : {α : G ≃g G | α ≠ 1} = ∅ := by ext α; simp [h α]
    simp [hempty]

/-- Every finite graph with a nontrivial automorphism group has motion at least `2`. -/
theorem two_le_graphMotion {V : Type*} [Finite V] (G : SimpleGraph V) [Nontrivial (G ≃g G)] :
    2 ≤ graphMotion G := by
  rw [graphMotion_def]
  obtain ⟨α₀, hα₀⟩ := exists_ne (1 : G ≃g G)
  obtain ⟨α, hα, hm⟩ :=
    Nat.sInf_mem (s := autMotion '' {β : G ≃g G | β ≠ 1}) ⟨autMotion α₀, ⟨α₀, hα₀, rfl⟩⟩
  exact hm ▸ two_le_autMotion_of_ne_one hα

/-- Motion lower bound for the distinguishing threshold: for every finite graph `G` with a
nontrivial automorphism group,
`|V| - graphMotion G + 2 ≤ distinguishingThreshold G`. -/
theorem card_sub_graphMotion_add_two_le_distinguishingThreshold {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Nontrivial (G ≃g G)] :
    Fintype.card V - graphMotion G + 2 ≤ distinguishingThreshold G := by
  obtain ⟨α₀, hα₀⟩ := exists_ne (1 : G ≃g G)
  obtain ⟨α, hα, hm⟩ :=
    Nat.sInf_mem (s := autMotion '' {β : G ≃g G | β ≠ 1}) ⟨autMotion α₀, ⟨α₀, hα₀, rfl⟩⟩
  rw [← graphMotion_def] at hm
  have hbd := autMotion_le_card α
  have hcyc := card_sub_autMotion_add_one_le_autCycleCount hα
  have hlt := autCycleCount_lt_distinguishingThreshold hα
  omega

end ThresholdAndCycles

/-! ### 4. Complete-Graph Benchmarks and Threshold-$2$ Characterization -/

section CompleteAndThresholdTwo

private lemma completeGraph_isDistinguishingVertexColoring_iff {V K : Type*}
    (c : V → K) :
    (completeGraph V).IsDistinguishingVertexColoring c ↔ Function.Injective c := by
  classical
  refine ⟨fun hc u v huv ↦ ?_, fun hinj φ hφ ↦ ?_⟩
  · by_contra hne
    let α : completeGraph V ≃g completeGraph V := Iso.completeGraph (Equiv.swap u v)
    have hpres : c ∘ α = c := funext fun x ↦ by
      change c (Equiv.swap u v x) = c x
      by_cases hxu : x = u
      · rw [hxu, Equiv.swap_apply_left, huv.symm]
      · by_cases hxv : x = v
        · rw [hxv, Equiv.swap_apply_right, huv]
        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
    have h1 : α = 1 := hc α hpres
    have h1u : α u = u := DFunLike.congr_fun h1 u
    change Equiv.swap u v u = u at h1u
    rw [Equiv.swap_apply_left] at h1u
    exact hne h1u.symm
  · ext v
    exact hinj (congrFun hφ v)

/-- The distinguishing number of the complete graph $K_n$ on `Fin n` equals `n`. -/
@[simp]
theorem distinguishingNumber_completeGraph (n : ℕ) :
    distinguishingNumber (completeGraph (Fin n)) = n := by
  refine le_antisymm ?_ ?_
  · simpa using distinguishingNumber_le_card (completeGraph (Fin n))
  · obtain ⟨c, hc⟩ := isDistinguishable_distinguishingNumber (completeGraph (Fin n))
    have hinj := (completeGraph_isDistinguishingVertexColoring_iff c).mp hc
    simpa using Fintype.card_le_of_injective c hinj

/-- The number of non-equivalent distinguishing `Fin k`-colorings of $K_n$ equals $\binom{k}{n}$:
$\Phi_k(K_n) = \binom{k}{n}$. -/
@[simp]
theorem distColoringOrbitCount_completeGraph (n k : ℕ) :
    distColoringOrbitCount (completeGraph (Fin n)) k = k.choose n := by
  have haut : Nat.card (completeGraph (Fin n) ≃g completeGraph (Fin n)) = n.factorial := by
    have heqv : Equiv.Perm (Fin n) ≃ (completeGraph (Fin n) ≃g completeGraph (Fin n)) :=
      { toFun := Iso.completeGraph
        invFun := fun α ↦ α.toEquiv
        left_inv := fun _ ↦ rfl
        right_inv := fun α ↦ by ext x; rfl }
    rw [← Nat.card_congr heqv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hraw : Nat.card {c : Fin n → Fin k //
        (completeGraph (Fin n)).IsDistinguishingVertexColoring c} =
      n.factorial * k.choose n := by
    have hemb : {c : Fin n → Fin k //
        (completeGraph (Fin n)).IsDistinguishingVertexColoring c} ≃ (Fin n ↪ Fin k) :=
      { toFun := fun c ↦ ⟨c.1, (completeGraph_isDistinguishingVertexColoring_iff c.1).mp c.2⟩
        invFun := fun f ↦ ⟨f, (completeGraph_isDistinguishingVertexColoring_iff f).mpr f.injective⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hemb, Nat.card_eq_fintype_card, Fintype.card_embedding_eq,
      Fintype.card_fin, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose]
  apply Nat.mul_left_cancel (Nat.factorial_pos n)
  rw [← haut, card_aut_mul_distColoringOrbitCount, hraw, haut]

private lemma distinguishingThreshold_completeGraph_two :
    distinguishingThreshold (completeGraph (Fin 2)) = 2 := by
  have hle : distinguishingThreshold (completeGraph (Fin 2)) ≤ 2 := by
    simpa using distinguishingThreshold_le_max_one_card (completeGraph (Fin 2))
  have hge := one_le_distinguishingThreshold (completeGraph (Fin 2))
  have hne1 : distinguishingThreshold (completeGraph (Fin 2)) ≠ 1 := by
    rw [ne_eq, distinguishingThreshold_eq_one_iff]
    intro hasym
    let α : completeGraph (Fin 2) ≃g completeGraph (Fin 2) :=
      Iso.completeGraph (Equiv.swap 0 1)
    have h1 : α = 1 := (completeGraph (Fin 2)).isAsymmetric_iff_forall_eq_one.mp hasym α
    have h0 : α 0 = 0 := DFunLike.congr_fun h1 0
    exact absurd h0 (by decide)
  omega

private lemma distinguishingThreshold_bot_fin_two :
    distinguishingThreshold (⊥ : SimpleGraph (Fin 2)) = 2 := by
  have hle : distinguishingThreshold (⊥ : SimpleGraph (Fin 2)) ≤ 2 := by
    simpa using distinguishingThreshold_le_max_one_card (⊥ : SimpleGraph (Fin 2))
  have hge := one_le_distinguishingThreshold (⊥ : SimpleGraph (Fin 2))
  have hne1 : distinguishingThreshold (⊥ : SimpleGraph (Fin 2)) ≠ 1 := by
    rw [ne_eq, distinguishingThreshold_eq_one_iff]
    intro hasym
    let α : (⊥ : SimpleGraph (Fin 2)) ≃g (⊥ : SimpleGraph (Fin 2)) :=
      { toEquiv := Equiv.swap 0 1
        map_rel_iff' := by simp }
    have h1 : α = 1 := (⊥ : SimpleGraph (Fin 2)).isAsymmetric_iff_forall_eq_one.mp hasym α
    have h0 : α 0 = 0 := DFunLike.congr_fun h1 0
    exact absurd h0 (by decide)
  omega

/-- A finite simple graph `G` has distinguishing threshold `2` if and only if `G` is isomorphic to
$K_2$ (`completeGraph (Fin 2)`) or $\overline{K}_2$ (`⊥ : SimpleGraph (Fin 2)`). -/
theorem distinguishingThreshold_eq_two_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    distinguishingThreshold G = 2 ↔
      Nonempty (G ≃g completeGraph (Fin 2)) ∨ Nonempty (G ≃g (⊥ : SimpleGraph (Fin 2))) := by
  refine ⟨fun hθ ↦ ?_, ?_⟩
  · cases nonempty_fintype V
    have hnot_asym : ¬G.IsAsymmetric := by
      intro hasym
      have h1 := (distinguishingThreshold_eq_one_iff G).mpr hasym
      omega
    have hex : ∃ α : G ≃g G, α ≠ 1 := by
      by_contra! hall
      exact hnot_asym (G.isAsymmetric_iff_forall_eq_one.mpr hall)
    obtain ⟨α, hα⟩ := hex
    have hv₀_ex : ∃ v₀ : V, α v₀ ≠ v₀ := by
      by_contra! hfix
      exact hα (RelIso.ext hfix)
    obtain ⟨v₀, hv₀⟩ := hv₀_ex
    have : Nonempty V := ⟨v₀⟩
    have hsup : sSup (autCycleCount '' {β : G ≃g G | β ≠ 1}) = 1 := by
      have hform := distinguishingThreshold_eq_sSup_autCycleCount_add_one G
      omega
    have hsingle : ∀ {β : G ≃g G}, β ≠ 1 → ∀ u w : V, Equiv.Perm.SameCycle β.toEquiv u w := by
      intro β hβ u w
      have hle1 : autCycleCount β ≤ 1 :=
        hsup ▸ le_csSup (bddAbove_autCycleCount_image G) ⟨β, hβ, rfl⟩
      have hcard1 : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid β.toEquiv)) = 1 :=
        le_antisymm (by rwa [← autCycleCount_def]) (one_le_autCycleCount β)
      obtain ⟨hsub, _⟩ := Nat.card_eq_one_iff_unique.mp hcard1
      exact Quotient.exact (@Subsingleton.elim _ hsub (Quotient.mk _ u) (Quotient.mk _ w))
    let n := Fintype.card V
    have hn2 : 2 ≤ n := by
      have : Nontrivial V := ⟨⟨v₀, α v₀, hv₀.symm⟩⟩
      exact Fintype.one_lt_card
    have : NeZero n := ⟨by omega⟩
    let g : Fin n → V := fun i ↦ (α.toEquiv ^ (i : ℕ)) v₀
    have hg_inj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have hwlog : ∀ {a b : Fin n}, a.val < b.val → g a = g b → False := by
        intro a b hab heq
        let d := b.val - a.val
        have hd_pos : 0 < d := by omega
        have hd_lt : d < n := by omega
        have hpow_d : (α.toEquiv ^ d) v₀ = v₀ := by
          have hba : b.val = a.val + d := by omega
          have heq' : (α.toEquiv ^ a.val) ((α.toEquiv ^ d) v₀) = (α.toEquiv ^ a.val) v₀ := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, ← hba]
            exact heq.symm
          exact (α.toEquiv ^ a.val).injective heq'
        have hmod : ∀ k : ℕ, (α.toEquiv ^ k) v₀ = (α.toEquiv ^ (k % d)) v₀ := by
          intro k
          have hk : k = k % d + d * (k / d) := (Nat.mod_add_div k d).symm
          have hiter : ∀ q : ℕ, (α.toEquiv ^ (d * q)) v₀ = v₀ := by
            intro q
            induction q with
            | zero => simp
            | succ q ih =>
              rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hpow_d, ih]
          conv_lhs => rw [hk, pow_add, Equiv.Perm.mul_apply, hiter]
        let rMap : Fin d → V := fun r ↦ (α.toEquiv ^ (r : ℕ)) v₀
        have hr_surj : Function.Surjective rMap := by
          intro w
          obtain ⟨k, hk⟩ := (hsingle hα v₀ w).exists_nat_pow_eq
          refine ⟨⟨k % d, Nat.mod_lt k hd_pos⟩, ?_⟩
          exact (hmod k).symm.trans hk
        have hcard_le : n ≤ d := by
          simpa [n] using Fintype.card_le_of_surjective rMap hr_surj
        omega
      rcases lt_trichotomy i.val j.val with hlt | heq_val | hgt
      · exact hwlog hlt hij
      · exact hne (Fin.ext heq_val)
      · exact hwlog hgt hij.symm
    have hg_bij : Function.Bijective g :=
      (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp [n]⟩
    let e : Fin n ≃ V := Equiv.ofBijective g hg_bij
    have hpow_n : (α.toEquiv ^ n) v₀ = v₀ := by
      obtain ⟨r, hr⟩ := hg_bij.surjective ((α.toEquiv ^ n) v₀)
      by_cases hr0 : r.val = 0
      · simpa [g, hr0] using hr.symm
      · have hd_pos : 0 < n - r.val := by omega
        have hd_lt : n - r.val < n := by omega
        have hn_eq : n = r.val + (n - r.val) := by omega
        have heq' : (α.toEquiv ^ r.val) ((α.toEquiv ^ (n - r.val)) v₀) =
            (α.toEquiv ^ r.val) v₀ := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, ← hn_eq]
          exact hr.symm
        have hfix_d : g ⟨n - r.val, hd_lt⟩ = g ⟨0, by omega⟩ := by
          simpa [g] using (α.toEquiv ^ r.val).injective heq'
        have hidx := congrArg Fin.val (hg_inj hfix_d)
        dsimp only at hidx
        omega
    have h1_val : (1 : Fin n).val = 1 := Fin.val_one' _ |>.trans (Nat.mod_eq_of_lt hn2)
    have hstep : ∀ x : Fin n, α (e x) = e (x + 1) := by
      intro x
      change α ((α.toEquiv ^ x.val) v₀) = (α.toEquiv ^ (x + 1 : Fin n).val) v₀
      have hsucc : α ((α.toEquiv ^ x.val) v₀) = (α.toEquiv ^ (x.val + 1)) v₀ := by
        rw [pow_succ', Equiv.Perm.mul_apply]
        rfl
      rw [hsucc, Fin.val_add, h1_val]
      by_cases hlt : x.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt]
      · have heqn : x.val + 1 = n := by omega
        rw [heqn, Nat.mod_self, pow_zero, Equiv.Perm.one_apply, hpow_n]
    have hshift : ∀ (k : ℕ) (x y : Fin n),
        G.Adj (e (x + k • (1 : Fin n))) (e (y + k • (1 : Fin n))) ↔ G.Adj (e x) (e y) := by
      intro k
      induction k with
      | zero => intro x y; simp
      | succ k ih =>
        intro x y
        have hx : x + (k + 1) • (1 : Fin n) = (x + k • (1 : Fin n)) + 1 := by
          rw [succ_nsmul, add_assoc]
        have hy : y + (k + 1) • (1 : Fin n) = (y + k • (1 : Fin n)) + 1 := by
          rw [succ_nsmul, add_assoc]
        rw [hx, hy, ← hstep, ← hstep, α.map_adj_iff, ih]
    have hnsmul_val : ∀ m : ℕ, m < n → (m • (1 : Fin n)).val = m := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [succ_nsmul, Fin.val_add, ih (by omega), h1_val, Nat.mod_eq_of_lt hm]
    have hshift_fin : ∀ (c x y : Fin n),
        G.Adj (e (x + c)) (e (y + c)) ↔ G.Adj (e x) (e y) := by
      intro c x y
      have hc : c.val • (1 : Fin n) = c := Fin.ext (hnsmul_val c.val c.isLt)
      rw [← hc]
      exact hshift c.val x y
    have hn_eq_two : n = 2 := by
      by_contra hne2
      have hn3 : 3 ≤ n := by omega
      let ρ : G ≃g G :=
        { toEquiv := e.symm.trans ((Equiv.neg (Fin n)).trans e)
          map_rel_iff' := fun {u w} ↦ by
            let x := e.symm u
            let y := e.symm w
            change G.Adj (e (-x)) (e (-y)) ↔ G.Adj u w
            have hu : e x = u := e.apply_symm_apply u
            have hw : e y = w := e.apply_symm_apply w
            rw [← hu, ← hw, ← hshift_fin (x + y) (-x) (-y)]
            have hx_eq : -x + (x + y) = y := by abel
            have hy_eq : -y + (x + y) = x := by abel
            rw [hx_eq, hy_eq, G.adj_comm] }
      have hρ0 : ρ (e 0) = e 0 := by simp [ρ]
      have hneg1_ne : (-1 : Fin n) ≠ 1 := by
        intro heq
        have h2 : (1 + 1 : Fin n) = 0 := by
          calc (1 + 1 : Fin n) = -1 + 1 := by rw [heq]
            _ = 0 := neg_add_cancel 1
        have hv2 : (1 + 1 : Fin n).val = 2 := by
          rw [Fin.val_add, h1_val, Nat.mod_eq_of_lt hn3]
        rw [h2, Fin.val_zero] at hv2
        omega
      have hρ1_eq : ρ (e 1) = e (-1) := by simp [ρ]
      have hρ1 : ρ (e 1) ≠ e 1 := by
        rw [hρ1_eq]
        exact e.injective.ne hneg1_ne
      have hρ_ne : ρ ≠ 1 := fun h1 ↦ hρ1 (DFunLike.congr_fun h1 (e 1))
      have hsc : Equiv.Perm.SameCycle ρ.toEquiv (e 0) (e 1) := hsingle hρ_ne (e 0) (e 1)
      have he01 : e 0 = e 1 := hsc.eq_of_left hρ0
      have h01 : (0 : Fin n).val = (1 : Fin n).val := congrArg Fin.val (e.injective he01)
      simp only [Fin.val_zero, h1_val] at h01
      omega
    let e₂ : Fin 2 ≃ V := (Fin.castOrderIso hn_eq_two.symm).toEquiv.trans e
    let φ : G.comap e₂ ≃g G := Iso.comap e₂ G
    by_cases hadj : (G.comap e₂).Adj 0 1
    · left
      have htop : G.comap e₂ = completeGraph (Fin 2) := by
        ext x y
        fin_cases x <;> fin_cases y
        · simp
        · simpa using hadj
        · simpa using hadj.symm
        · simp
      exact ⟨htop ▸ φ.symm⟩
    · right
      have hbot : G.comap e₂ = (⊥ : SimpleGraph (Fin 2)) := by
        ext x y
        fin_cases x <;> fin_cases y
        · simp
        · simpa using hadj
        · rw [(G.comap e₂).adj_comm]
          simpa using hadj
        · simp
      exact ⟨hbot ▸ φ.symm⟩
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      exact (Iso.distinguishingThreshold_eq e).trans distinguishingThreshold_completeGraph_two
    · obtain ⟨e⟩ := h
      exact (Iso.distinguishingThreshold_eq e).trans distinguishingThreshold_bot_fin_two

end CompleteAndThresholdTwo

end Papers.arxiv_2108_00635
