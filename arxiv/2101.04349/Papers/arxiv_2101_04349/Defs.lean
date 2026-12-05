module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michitaka Furuya, "A continuous
   generalization of domination-like invariants", arXiv:2101.04349 (v1),
   https://arxiv.org/abs/2101.04349. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Basic.ENNReal.Real

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous Generalization of Domination-Like Invariants: Core Definitions and Foundations

Foundational definitions, clamping reductions, classical invariant specializations, parameter
interval partitions, and general upper bounds for $c$-self-domination on finite simple graphs,
proved under standard Lean axioms. For a finite simple graph $G = (V, E)$ and $c \in [0, \infty]$,
a function $f : V \to [0, \infty]$ is a **$c$-self-dominating function** ($c$-SDF) if every vertex
$u \in V$ satisfies $f(u) \ge c$ or has a neighbor $v \in N_G(u)$ with $f(v) \ge 1$; its minimum
weight $\gamma^c(G) = \min_f \sum_{u \in V} f(u)$ interpolates continuously among $\gamma(G)$,
$\gamma_t(G)$, and $\frac{1}{2}\gamma_R(G)$.

## Main declarations

- **Weights & Classical Domination**: `weight`, `extTotalDominationNumber`,
  `extTotalDominationNumber_eq_coe`, `extTotalDominationNumber_eq_top`, `IsRomanDominating`,
  `romanDominationNumber`, `exists_isRomanDominating_sum_eq`, `romanDominationNumber_le_card`.
- **$c$-Self-Domination**: `IsSelfDominating`, `isSelfDominating_iff_iSup_neighborSet`,
  `selfDominationNumber`, `selfDominationNumber_mono_param`, `selfDominationNumber_anti_graph`,
  `selfDominationNumber_sum`, `selfDominationNumber_sigmaGraph`,
  `selfDominationNumber_induce_le_sum_of_isSelfDominating`,
  `selfDominationNumber_le_induce_add_induce_of_disjoint_cover`,
  `selfDominationNumber_top_of_card_two`, `IsMinSelfDominating`.
- **Clamping & Specializations**: `clampParam`, `exists_isMinSelfDominating_range_subset`,
  `exists_isMinSelfDominating`, `IsMinSelfDominating.mem_zero_one_param`,
  `exists_isMinSelfDominating_top_not_mem`, `selfDominationNumber_one`, `selfDominationNumber_top`,
  `selfDominationNumber_half`, `two_mul_selfDominationNumber_half`,
  `selfDominationNumber_one_and_top_and_half`.
- **Interval Partitions & General Bound**: `existsUnique_sub_one_interval`,
  `existsUnique_sub_one_interval_real`, `sub_one_interval_left_lt_midpoint`,
  `sub_one_interval_left_lt_midpoint_real`, `sub_one_interval_midpoint_lt_right`,
  `sub_one_interval_midpoint_lt_right_real`, `existsUnique_one_to_two_interval`,
  `existsUnique_one_to_two_interval_real`, `one_to_two_interval_left_lt_midpoint`,
  `one_to_two_interval_left_lt_midpoint_real`, `one_to_two_interval_midpoint_lt_right`,
  `one_to_two_interval_midpoint_lt_right_real`, `selfDominationNumber_le_mul_card`,
  `selfDominationNumber_ofReal_le_mul_card`.

## Source correspondence

Corresponds to Michitaka Furuya, *A continuous generalization of domination-like invariants*,
`arXiv:2101.04349v1`: Section 1.1 (`\label{sec1.1}`), Remark 1 (`\label{remark1}`) and Eq. (1.1)
(`\label{01c}`), Proposition 1.1 (`\label{prop1.1}`), Section 1.2 (`\label{sec1.2}`, Remark 2), and
Section 7 (`\label{sec-cm}`, Proposition 7.1 `\label{prop-remark1}`).

## Formalization notes

In Remark 1 (`\label{remark1}`) and Eq. (1.1) (`\label{01c}`) of `arXiv:2101.04349v1` (pp. 2–3),
clamping a $\gamma^c$-function $f$ at $x$ with $f(x) \notin \{0, 1, c\}$ yields $w(f') < w(f)$
whenever $\gamma^c(G) < \infty$ (all finite $c$, and $c = \infty$ when $G$ has no isolated
vertices), and a $\{0, 1, c\}$-valued $\gamma^c$-function always exists
(`exists_isMinSelfDominating_range_subset`). When $c = \infty$ and $G$ has an isolated vertex
($\gamma^\infty(G) = \infty$), $\infty + 1 = \infty + f(x)$ in $[0, \infty]$: on
$K_1 \sqcup K_2$, assigning $\infty$ on $K_1$ and $2$ on $K_2$ gives a $\gamma^\infty$-function
taking value $2 \notin \{0, 1, \infty\}$ (`exists_isMinSelfDominating_top_not_mem`). Requiring
`selfDominationNumber G c ≠ ⊤` repairs Eq. (1.1) (`IsMinSelfDominating.mem_zero_one_param`).
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2101_04349

/-! ### 0. Total Domination Preliminaries -/

section TotalDomination

/-- A set `S : Set V` is a **total dominating set** of `G` if every vertex `u : V` is adjacent
to some vertex `v ∈ S`. -/
def IsTotalDominatingSet {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u : V, ∃ v ∈ S, G.Adj u v

lemma IsTotalDominatingSet.hasNoIsolatedVertices {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hS : IsTotalDominatingSet G S) : G.HasNoIsolatedVertices :=
  fun u ↦ let ⟨v, _, hadj⟩ := hS u; ⟨v, hadj⟩

/-- The **total domination number** `γ_t(G)` of a finite simple graph `G`. -/
noncomputable def totalDominationNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset V, IsTotalDominatingSet G (S : Set V) ∧ S.card = k}

lemma totalDominationNumber_le_of_isTotalDominatingSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : IsTotalDominatingSet G (S : Set V)) :
    totalDominationNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, hS, rfl⟩

lemma exists_isTotalDominatingSet_card_eq_totalDominationNumber {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    ∃ S : Finset V, IsTotalDominatingSet G (S : Set V) ∧ S.card = totalDominationNumber G :=
  Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset V, IsTotalDominatingSet G (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, fun u ↦ let ⟨v, hadj⟩ := hG u;
      ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v), hadj⟩, Finset.card_univ⟩

lemma Iso.totalDominationNumber_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    totalDominationNumber G = totalDominationNumber H := by
  classical
  rw [totalDominationNumber, totalDominationNumber]
  congr 1; ext k
  constructor
  · rintro ⟨S, hS, rfl⟩
    refine ⟨S.image e, fun w ↦ ?_, Finset.card_image_of_injective S e.injective⟩
    obtain ⟨u, huS, hadj⟩ := hS (e.symm w)
    exact ⟨e u, Finset.mem_coe.mpr (Finset.mem_image_of_mem e (Finset.mem_coe.mp huS)),
      by simpa using e.map_adj_iff.mpr hadj⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨T.image e.symm, fun u ↦ ?_, Finset.card_image_of_injective T e.symm.injective⟩
    obtain ⟨w, hwT, hadj⟩ := hT (e u)
    exact ⟨e.symm w, Finset.mem_coe.mpr (Finset.mem_image_of_mem e.symm (Finset.mem_coe.mp hwT)),
      e.map_adj_iff.mp (by simpa using hadj)⟩

end TotalDomination

/-! ### 1. Vertex Weights -/

section Weight

variable {V W : Type*}

/-- The total **weight** $w(f) = \sum_{u \in V} f(u)$ of $f : V \to [0, \infty]$. -/
noncomputable def weight [Fintype V] (f : V → ℝ≥0∞) : ℝ≥0∞ := ∑ u : V, f u

lemma weight_def [Fintype V] (f : V → ℝ≥0∞) : weight f = ∑ u : V, f u := rfl

@[simp] lemma weight_zero [Fintype V] : weight (0 : V → ℝ≥0∞) = 0 := by simp [weight]

@[simp] lemma weight_const [Fintype V] (a : ℝ≥0∞) :
    weight (fun _ : V ↦ a) = (Fintype.card V : ℝ≥0∞) * a := by simp [weight]

@[simp] lemma weight_add [Fintype V] (f g : V → ℝ≥0∞) : weight (f + g) = weight f + weight g := by
  simp [weight, Finset.sum_add_distrib]

lemma weight_fun_add [Fintype V] (f g : V → ℝ≥0∞) :
    weight (fun u ↦ f u + g u) = weight f + weight g := weight_add f g

lemma weight_mul_left [Fintype V] (a : ℝ≥0∞) (f : V → ℝ≥0∞) :
    weight (fun u ↦ a * f u) = a * weight f := by simp [weight, Finset.mul_sum]

lemma weight_mono [Fintype V] {f g : V → ℝ≥0∞} (h : ∀ u, f u ≤ g u) : weight f ≤ weight g :=
  Finset.sum_le_sum fun u _ ↦ h u

@[simp] lemma weight_comp_equiv [Fintype V] [Fintype W] (e : V ≃ W) (f : W → ℝ≥0∞) :
    weight (f ∘ e) = weight f := Equiv.sum_comp e f

lemma weight_sum_type [Fintype V] [Fintype W] (f : V ⊕ W → ℝ≥0∞) :
    weight f = weight (f ∘ Sum.inl) + weight (f ∘ Sum.inr) := by simp [weight, Fintype.sum_sum_type]

@[simp] lemma weight_sumElim [Fintype V] [Fintype W] (f : V → ℝ≥0∞) (g : W → ℝ≥0∞) :
    weight (Sum.elim f g) = weight f + weight g := by rw [weight_sum_type]; rfl

lemma weight_sigma {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, Fintype (U i)]
    (f : (Σ i, U i) → ℝ≥0∞) : weight f = ∑ i : ι, weight (fun u ↦ f ⟨i, u⟩) := by
  simp [weight, Fintype.sum_sigma]

lemma weight_ne_top_iff [Fintype V] {f : V → ℝ≥0∞} : weight f ≠ ⊤ ↔ ∀ u : V, f u ≠ ⊤ := by
  simp [weight, ENNReal.sum_eq_top]

end Weight

/-! ### 2. Extended Total Domination Number -/

section ExtTotalDomination

variable {V W : Type*}

/-- The **extended total domination number** $\gamma_t(G) \in [0, \infty]$ of a graph `G`,
equal to `⊤` when `G` has an isolated vertex. -/
noncomputable def extTotalDominationNumber (G : SimpleGraph V) : ℝ≥0∞ :=
  ⨅ (S : Finset V) (_ : IsTotalDominatingSet G (S : Set V)), (S.card : ℝ≥0∞)

lemma extTotalDominationNumber_def (G : SimpleGraph V) :
    extTotalDominationNumber G =
      ⨅ (S : Finset V) (_ : IsTotalDominatingSet G (S : Set V)), (S.card : ℝ≥0∞) := rfl

lemma extTotalDominationNumber_le_of_isTotalDominatingSet {G : SimpleGraph V}
    {S : Finset V} (hS : IsTotalDominatingSet G (S : Set V)) :
    extTotalDominationNumber G ≤ (S.card : ℝ≥0∞) := iInf₂_le S hS

/-- On a finite graph without isolated vertices, `extTotalDominationNumber` coincides with the
coerced natural-valued `totalDominationNumber`. -/
theorem extTotalDominationNumber_eq_coe [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) :
    extTotalDominationNumber G = (totalDominationNumber G : ℝ≥0∞) := by
  refine le_antisymm ?_ (le_iInf₂ fun S hS ↦
    Nat.cast_le.mpr (totalDominationNumber_le_of_isTotalDominatingSet hS))
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
  exact (extTotalDominationNumber_le_of_isTotalDominatingSet hS).trans_eq (by rw [hcard])

/-- On a graph with at least one isolated vertex, `extTotalDominationNumber` equals `⊤`. -/
theorem extTotalDominationNumber_eq_top {G : SimpleGraph V}
    (hG : ¬ G.HasNoIsolatedVertices) : extTotalDominationNumber G = ⊤ := by
  rw [extTotalDominationNumber_def, iInf_eq_top]
  exact fun _ ↦ iInf_eq_top.mpr fun hS ↦ absurd hS.hasNoIsolatedVertices hG

@[simp] lemma extTotalDominationNumber_eq_top_iff [Finite V] (G : SimpleGraph V) :
    extTotalDominationNumber G = ⊤ ↔ ¬ G.HasNoIsolatedVertices := by
  let _ := Fintype.ofFinite V
  exact ⟨fun htop hG ↦ ENNReal.natCast_ne_top _ ((extTotalDominationNumber_eq_coe hG).symm.trans
    htop), extTotalDominationNumber_eq_top⟩

lemma extTotalDominationNumber_ne_top_iff [Finite V] (G : SimpleGraph V) :
    extTotalDominationNumber G ≠ ⊤ ↔ G.HasNoIsolatedVertices := by
  rw [Ne, extTotalDominationNumber_eq_top_iff, Classical.not_not]

/-- Graph isomorphism preserves `extTotalDominationNumber`. -/
theorem Iso.extTotalDominationNumber_eq [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    extTotalDominationNumber G = extTotalDominationNumber H := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  have hiff : G.HasNoIsolatedVertices ↔ H.HasNoIsolatedVertices := by
    rw [SimpleGraph.hasNoIsolatedVertices_iff, SimpleGraph.hasNoIsolatedVertices_iff]
    refine ⟨fun hG w ↦ ?_, fun hH u ↦ ?_⟩
    · obtain ⟨v, hadj⟩ := hG (e.symm w)
      exact ⟨e v, by simpa using e.map_adj_iff.mpr hadj⟩
    · obtain ⟨w, hadj⟩ := hH (e u)
      exact ⟨e.symm w, e.map_adj_iff.mp (by simpa using hadj)⟩
  by_cases hG : G.HasNoIsolatedVertices
  · rw [extTotalDominationNumber_eq_coe hG,
      extTotalDominationNumber_eq_coe (hiff.mp hG),
      Iso.totalDominationNumber_eq e]
  · rw [extTotalDominationNumber_eq_top hG,
      extTotalDominationNumber_eq_top (mt hiff.mpr hG)]

end ExtTotalDomination

/-! ### 3. Roman Domination -/

section RomanDomination

variable {V W : Type*}

/-- A function `f : V → ℕ` is a **Roman dominating function** of `G` if `f u ≤ 2` everywhere and
every vertex `u` with `f u = 0` is adjacent to some `v` with `f v = 2`. -/
def IsRomanDominating (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ u : V, f u ≤ 2) ∧ ∀ u : V, f u = 0 → ∃ v : V, G.Adj u v ∧ f v = 2

lemma isRomanDominating_def (G : SimpleGraph V) (f : V → ℕ) :
    IsRomanDominating G f =
      ((∀ u : V, f u ≤ 2) ∧ ∀ u : V, f u = 0 → ∃ v : V, G.Adj u v ∧ f v = 2) := rfl

@[simp, grind =] lemma isRomanDominating_iff (G : SimpleGraph V) (f : V → ℕ) :
    IsRomanDominating G f ↔
      (∀ u : V, f u ≤ 2) ∧ ∀ u : V, f u = 0 → ∃ v : V, G.Adj u v ∧ f v = 2 := Iff.rfl

lemma IsRomanDominating.le_two {G : SimpleGraph V} {f : V → ℕ} (hf : IsRomanDominating G f)
    (u : V) : f u ≤ 2 := hf.1 u

lemma IsRomanDominating.exists_adj_eq_two {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsRomanDominating G f) {u : V} (hu : f u = 0) : ∃ v : V, G.Adj u v ∧ f v = 2 :=
  hf.2 u hu

lemma isRomanDominating_const_one (G : SimpleGraph V) : IsRomanDominating G (fun _ ↦ 1) :=
  ⟨fun _ ↦ Nat.one_le_ofNat, fun _ h ↦ absurd h Nat.one_ne_zero⟩

lemma IsRomanDominating.of_le {G H : SimpleGraph V} {f : V → ℕ} (hf : IsRomanDominating G f)
    (hle : G ≤ H) : IsRomanDominating H f :=
  ⟨hf.1, fun u hu ↦ let ⟨v, hadj, hv⟩ := hf.2 u hu; ⟨v, hle hadj, hv⟩⟩

lemma Iso.isRomanDominating_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (f : W → ℕ) : IsRomanDominating G (f ∘ e) ↔ IsRomanDominating H f := by
  refine ⟨fun ⟨hle, hadj⟩ ↦ ⟨fun w ↦ by simpa using hle (e.symm w), fun w hw ↦ ?_⟩,
    fun ⟨hle, hadj⟩ ↦ ⟨fun u ↦ hle (e u), fun u hu ↦ ?_⟩⟩
  · obtain ⟨u, huadj, hfu⟩ := hadj (e.symm w) (by simpa using hw)
    exact ⟨e u, by simpa using e.map_adj_iff.mpr huadj, hfu⟩
  · obtain ⟨w, hwadj, hfw⟩ := hadj (e u) hu
    exact ⟨e.symm w, e.map_adj_iff.mp (by simpa using hwadj), by simpa using hfw⟩

/-- The **Roman domination number** $\gamma_R(G)$ of a finite simple graph `G`. -/
noncomputable def romanDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ f : V → ℕ, IsRomanDominating G f ∧ ∑ u : V, f u = k}

lemma romanDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    romanDominationNumber G =
      sInf {k : ℕ | ∃ f : V → ℕ, IsRomanDominating G f ∧ ∑ u : V, f u = k} := rfl

/-- Every finite graph admits a Roman dominating function achieving `romanDominationNumber G`. -/
theorem exists_isRomanDominating_sum_eq [Fintype V] (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsRomanDominating G f ∧ ∑ u : V, f u = romanDominationNumber G :=
  Nat.sInf_mem (s := {k : ℕ | ∃ f : V → ℕ, IsRomanDominating G f ∧ ∑ u : V, f u = k})
    ⟨Fintype.card V, fun _ ↦ 1, isRomanDominating_const_one G, by simp⟩

lemma romanDominationNumber_le_of_isRomanDominating [Fintype V] {G : SimpleGraph V} {f : V → ℕ}
    (hf : IsRomanDominating G f) : romanDominationNumber G ≤ ∑ u : V, f u :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- For every finite graph `G`, the Roman domination number is at most `|V(G)|`. -/
theorem romanDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    romanDominationNumber G ≤ Fintype.card V :=
  (romanDominationNumber_le_of_isRomanDominating (isRomanDominating_const_one G)).trans_eq (by simp)

lemma romanDominationNumber_anti_graph [Fintype V] {G H : SimpleGraph V} (hle : H ≤ G) :
    romanDominationNumber G ≤ romanDominationNumber H :=
  let ⟨_, hf, hsum⟩ := exists_isRomanDominating_sum_eq H
  (romanDominationNumber_le_of_isRomanDominating (hf.of_le hle)).trans_eq hsum

/-- Graph isomorphism preserves `romanDominationNumber`. -/
theorem Iso.romanDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    romanDominationNumber G = romanDominationNumber H := by
  rw [romanDominationNumber_def, romanDominationNumber_def]; congr 1; ext k
  exact ⟨fun ⟨f, hf, hsum⟩ ↦ ⟨f ∘ e.symm, (Iso.isRomanDominating_comp_iff e.symm f).mpr hf,
      (Equiv.sum_comp e.symm.toEquiv f).trans hsum⟩,
    fun ⟨g, hg, hsum⟩ ↦ ⟨g ∘ e, (Iso.isRomanDominating_comp_iff e g).mpr hg,
      (Equiv.sum_comp e.toEquiv g).trans hsum⟩⟩

end RomanDomination

/-! ### 4. $c$-Self-Dominating Functions and $c$-Self-Domination Number -/

section SelfDomination

variable {V W : Type*}

/-- A function `f : V → ℝ≥0∞` is a **$c$-self-dominating function** ($c$-SDF) of `G` if every
vertex `u` either satisfies `c ≤ f u` or is adjacent to a neighbor `v` with `1 ≤ f v`. -/
def IsSelfDominating (G : SimpleGraph V) (c : ℝ≥0∞) (f : V → ℝ≥0∞) : Prop :=
  ∀ u : V, c ≤ f u ∨ ∃ v : V, G.Adj u v ∧ 1 ≤ f v

lemma isSelfDominating_def (G : SimpleGraph V) (c : ℝ≥0∞) (f : V → ℝ≥0∞) :
    IsSelfDominating G c f = ∀ u : V, c ≤ f u ∨ ∃ v : V, G.Adj u v ∧ 1 ≤ f v := rfl

@[simp, grind =] lemma isSelfDominating_iff (G : SimpleGraph V) (c : ℝ≥0∞) (f : V → ℝ≥0∞) :
    IsSelfDominating G c f ↔ ∀ u : V, c ≤ f u ∨ ∃ v : V, G.Adj u v ∧ 1 ≤ f v := Iff.rfl

/-- On a finite graph, `IsSelfDominating G c f` is equivalent to requiring for every vertex `u`
that `c ≤ f u` or `1 ≤ ⨆ v ∈ G.neighborSet u, f v`. -/
theorem isSelfDominating_iff_iSup_neighborSet [Finite V] (G : SimpleGraph V) (c : ℝ≥0∞)
    (f : V → ℝ≥0∞) :
    IsSelfDominating G c f ↔ ∀ u : V, c ≤ f u ∨ 1 ≤ ⨆ v ∈ G.neighborSet u, f v := by
  classical
  cases nonempty_fintype V
  refine forall_congr' fun u ↦ or_congr_right ⟨fun ⟨v, hadj, hfv⟩ ↦ hfv.trans (le_biSup f hadj), ?_⟩
  intro hsup
  let N : Finset V := (G.neighborSet u).toFinset
  have heq : (⨆ v ∈ G.neighborSet u, f v) = N.sup f := by
    rw [Finset.sup_eq_iSup]
    exact iSup_congr fun v ↦ iSup_congr_Prop Set.mem_toFinset.symm fun _ ↦ rfl
  rw [heq] at hsup
  by_cases hN : N.Nonempty
  · obtain ⟨v, hvN, hfv⟩ := Finset.exists_mem_eq_sup N hN f
    exact ⟨v, Set.mem_toFinset.mp hvN, hfv ▸ hsup⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hN, Finset.sup_empty] at hsup
    exact absurd hsup (by simp)

lemma IsSelfDominating.anti_param {G : SimpleGraph V} {c₁ c₂ : ℝ≥0∞} {f : V → ℝ≥0∞}
    (hf : IsSelfDominating G c₂ f) (hc : c₁ ≤ c₂) : IsSelfDominating G c₁ f :=
  fun u ↦ (hf u).imp (le_trans hc) id

lemma IsSelfDominating.mono_fun {G : SimpleGraph V} {c : ℝ≥0∞} {f g : V → ℝ≥0∞}
    (hf : IsSelfDominating G c f) (hfg : ∀ u, f u ≤ g u) : IsSelfDominating G c g :=
  fun u ↦ (hf u).imp (fun h ↦ h.trans (hfg u)) fun ⟨v, hadj, hv⟩ ↦ ⟨v, hadj, hv.trans (hfg v)⟩

lemma IsSelfDominating.of_le {G H : SimpleGraph V} {c : ℝ≥0∞} {f : V → ℝ≥0∞}
    (hf : IsSelfDominating H c f) (hle : H ≤ G) : IsSelfDominating G c f :=
  fun u ↦ (hf u).imp id fun ⟨v, hadj, hv⟩ ↦ ⟨v, hle hadj, hv⟩

lemma isSelfDominating_const {G : SimpleGraph V} {c a : ℝ≥0∞} (hca : c ≤ a) :
    IsSelfDominating G c (fun _ ↦ a) := fun _ ↦ Or.inl hca

lemma isSelfDominating_const_self (G : SimpleGraph V) (c : ℝ≥0∞) :
    IsSelfDominating G c (fun _ ↦ c) := isSelfDominating_const le_rfl

lemma isSelfDominating_const_one_of_hasNoIsolatedVertices {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) (c : ℝ≥0∞) : IsSelfDominating G c (fun _ ↦ 1) :=
  fun u ↦ let ⟨v, hadj⟩ := hG u; Or.inr ⟨v, hadj, le_rfl⟩

lemma Iso.isSelfDominating_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : ℝ≥0∞) (f : W → ℝ≥0∞) :
    IsSelfDominating G c (f ∘ e) ↔ IsSelfDominating H c f := by
  refine ⟨fun h w ↦ ?_, fun h u ↦ ?_⟩
  · exact (h (e.symm w)).imp (fun hfw ↦ by simpa using hfw)
      fun ⟨u, hadj, hfu⟩ ↦ ⟨e u, by simpa using e.map_adj_iff.mpr hadj, hfu⟩
  · exact (h (e u)).imp id fun ⟨w, hadj, hfw⟩ ↦
      ⟨e.symm w, e.map_adj_iff.mp (by simpa using hadj), by simpa using hfw⟩

/-- On a binary disjoint sum `G ⊕g H`, `f` is $c$-self-dominating iff its left and right
components are $c$-self-dominating on `G` and `H`. -/
theorem isSelfDominating_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (c : ℝ≥0∞)
    (f : V ⊕ W → ℝ≥0∞) :
    IsSelfDominating (G ⊕g H) c f ↔
      IsSelfDominating G c (f ∘ Sum.inl) ∧ IsSelfDominating H c (f ∘ Sum.inr) := by
  refine ⟨fun h ↦ ⟨fun u ↦ ?_, fun w ↦ ?_⟩, fun ⟨hG, hH⟩ x ↦ ?_⟩
  · rcases h (.inl u) with hfu | ⟨v | v, hadj, hfy⟩
    · exact Or.inl hfu
    · exact Or.inr ⟨v, SimpleGraph.sum_adj_inl.mp hadj, hfy⟩
    · simp at hadj
  · rcases h (.inr w) with hfw | ⟨v | v, hadj, hfy⟩
    · exact Or.inl hfw
    · simp at hadj
    · exact Or.inr ⟨v, SimpleGraph.sum_adj_inr.mp hadj, hfy⟩
  · rcases x with u | w
    · exact (hG u).imp id fun ⟨v, hadj, hfv⟩ ↦ ⟨.inl v, SimpleGraph.sum_adj_inl.mpr hadj, hfv⟩
    · exact (hH w).imp id fun ⟨v, hadj, hfv⟩ ↦ ⟨.inr v, SimpleGraph.sum_adj_inr.mpr hadj, hfv⟩

theorem isSelfDominating_sumElim_iff (G : SimpleGraph V) (H : SimpleGraph W) (c : ℝ≥0∞)
    (f : V → ℝ≥0∞) (g : W → ℝ≥0∞) :
    IsSelfDominating (G ⊕g H) c (Sum.elim f g) ↔
      IsSelfDominating G c f ∧ IsSelfDominating H c g :=
  isSelfDominating_sum_iff G H c (Sum.elim f g)

/-- On an indexed disjoint union `SimpleGraph.sigmaGraph G`, `f` is $c$-self-dominating iff each
component restriction is $c$-self-dominating. -/
theorem isSelfDominating_sigmaGraph_iff {ι : Type*} {U : ι → Type*}
    (G : ∀ i, SimpleGraph (U i)) (c : ℝ≥0∞) (f : (Σ i, U i) → ℝ≥0∞) :
    IsSelfDominating (SimpleGraph.sigmaGraph G) c f ↔
      ∀ i, IsSelfDominating (G i) c (fun u ↦ f ⟨i, u⟩) := by
  refine ⟨fun h i u ↦ ?_, fun h ⟨i, u⟩ ↦ ?_⟩
  · rcases h ⟨i, u⟩ with hfu | ⟨⟨j, v⟩, hadj, hfv⟩
    · exact Or.inl hfu
    · obtain ⟨rfl, hadj'⟩ := (SimpleGraph.sigmaGraph_adj_mk G u v).mp hadj
      exact Or.inr ⟨v, hadj', hfv⟩
  · exact (h i u).imp id fun ⟨v, hadj, hfv⟩ ↦ ⟨⟨i, v⟩, ⟨rfl, hadj⟩, hfv⟩

/-- Restricting a $c$-SDF `f` of `G` to `U` yields a $c$-SDF of `G.induce U` whenever every
neighbor outside `U` of any vertex in `U` has weight `< 1`. -/
lemma IsSelfDominating.induce_of_forall_adj_lt_one {G : SimpleGraph V} {c : ℝ≥0∞}
    {f : V → ℝ≥0∞} (hf : IsSelfDominating G c f) (U : Set V)
    (hb : ∀ u ∈ U, ∀ v ∉ U, G.Adj u v → f v < 1) :
    IsSelfDominating (G.induce U) c (fun u : U ↦ f u.1) := by
  rintro ⟨u, hu⟩
  refine (hf u).imp id fun ⟨v, hadj, hfv⟩ ↦ ?_
  by_cases hv : v ∈ U
  · exact ⟨⟨v, hv⟩, hadj, hfv⟩
  · exact absurd hfv (not_le_of_gt (hb u hu v hv hadj))

/-- The **$c$-self-domination number** $\gamma^c(G) \in [0, \infty]$ of a finite simple graph `G`.
-/
noncomputable def selfDominationNumber [Fintype V] (G : SimpleGraph V) (c : ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (f : V → ℝ≥0∞) (_ : IsSelfDominating G c f), weight f

lemma selfDominationNumber_def [Fintype V] (G : SimpleGraph V) (c : ℝ≥0∞) :
    selfDominationNumber G c = ⨅ (f : V → ℝ≥0∞) (_ : IsSelfDominating G c f), weight f := rfl

lemma selfDominationNumber_le_of_isSelfDominating [Fintype V] {G : SimpleGraph V} {c : ℝ≥0∞}
    {f : V → ℝ≥0∞} (hf : IsSelfDominating G c f) :
    selfDominationNumber G c ≤ weight f := iInf₂_le f hf

/-- Monotonicity of $\gamma^c(G)$ in the parameter $c$: if $c_1 \le c_2$, then
$\gamma^{c_1}(G) \le \gamma^{c_2}(G)$. -/
theorem selfDominationNumber_mono_param [Fintype V] (G : SimpleGraph V) {c₁ c₂ : ℝ≥0∞}
    (hc : c₁ ≤ c₂) : selfDominationNumber G c₁ ≤ selfDominationNumber G c₂ :=
  le_iInf₂ fun _ hf ↦ selfDominationNumber_le_of_isSelfDominating (hf.anti_param hc)

/-- Deleting edges cannot decrease $\gamma^c$: if $H \le G$, then
$\gamma^c(G) \le \gamma^c(H)$. -/
theorem selfDominationNumber_anti_graph [Fintype V] {G H : SimpleGraph V} (hle : H ≤ G)
    (c : ℝ≥0∞) : selfDominationNumber G c ≤ selfDominationNumber H c :=
  le_iInf₂ fun _ hf ↦ selfDominationNumber_le_of_isSelfDominating (hf.of_le hle)

/-- Graph isomorphism preserves `selfDominationNumber`. -/
theorem Iso.selfDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (c : ℝ≥0∞) :
    selfDominationNumber G c = selfDominationNumber H c := by
  refine le_antisymm (le_iInf₂ fun g hg ↦ ?_) (le_iInf₂ fun f hf ↦ ?_)
  · rw [← weight_comp_equiv e.toEquiv g]
    exact selfDominationNumber_le_of_isSelfDominating ((Iso.isSelfDominating_comp_iff e c g).mpr hg)
  · rw [← weight_comp_equiv e.symm.toEquiv f]
    exact selfDominationNumber_le_of_isSelfDominating
      ((Iso.isSelfDominating_comp_iff e.symm c f).mpr hf)

/-- Whenever `c ≠ ⊤`, the $c$-self-domination number of any finite graph is finite (`≠ ⊤`). -/
theorem selfDominationNumber_ne_top_of_ne_top [Fintype V] (G : SimpleGraph V) {c : ℝ≥0∞}
    (hc : c ≠ ⊤) : selfDominationNumber G c ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_
    (selfDominationNumber_le_of_isSelfDominating (isSelfDominating_const_self G c))
  rw [weight_const]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hc

/-- On a finite graph without isolated vertices, $\gamma^c(G) \ne \top$ for all $c \in [0, \infty]$.
-/
theorem selfDominationNumber_ne_top_of_hasNoIsolatedVertices [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) (c : ℝ≥0∞) : selfDominationNumber G c ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (selfDominationNumber_le_of_isSelfDominating
    (isSelfDominating_const_one_of_hasNoIsolatedVertices hG c))
  rw [weight_const, mul_one]; exact ENNReal.natCast_ne_top _

/-- On a finite graph having at least one isolated vertex, $\gamma^\top(G) = \top$. -/
theorem selfDominationNumber_top_eq_top_of_not_hasNoIsolatedVertices [Fintype V]
    {G : SimpleGraph V} (hG : ¬ G.HasNoIsolatedVertices) : selfDominationNumber G ⊤ = ⊤ := by
  rw [SimpleGraph.hasNoIsolatedVertices_iff] at hG; push Not at hG
  obtain ⟨u₀, hu₀⟩ := hG
  rw [selfDominationNumber_def, iInf_eq_top]
  refine fun f ↦ iInf_eq_top.mpr fun hf ↦ (hf u₀).elim ?_ fun ⟨v, hadj, _⟩ ↦ absurd hadj (hu₀ v)
  exact fun htop ↦ top_unique (htop.trans (Finset.single_le_sum (fun _ _ ↦ zero_le)
    (Finset.mem_univ u₀)))

/-- A function `f : V → ℝ≥0∞` is a **$\gamma^c$-function** (`IsMinSelfDominating`) of `G` if it is
a $c$-SDF achieving minimum weight `weight f = selfDominationNumber G c`. -/
def IsMinSelfDominating [Fintype V] (G : SimpleGraph V) (c : ℝ≥0∞) (f : V → ℝ≥0∞) : Prop :=
  IsSelfDominating G c f ∧ weight f = selfDominationNumber G c

lemma isMinSelfDominating_def [Fintype V] (G : SimpleGraph V) (c : ℝ≥0∞) (f : V → ℝ≥0∞) :
    IsMinSelfDominating G c f = (IsSelfDominating G c f ∧ weight f = selfDominationNumber G c) :=
  rfl

@[simp, grind =] lemma isMinSelfDominating_iff [Fintype V] (G : SimpleGraph V) (c : ℝ≥0∞)
    (f : V → ℝ≥0∞) :
    IsMinSelfDominating G c f ↔ IsSelfDominating G c f ∧ weight f = selfDominationNumber G c :=
  Iff.rfl

end SelfDomination

/-! ### 5. Clamping into `{0, 1, c}`, Attainment, and Infinite-Weight Counterexample -/

section Clamping

variable {V : Type*}

/-- Clamps `t : ℝ≥0∞` downward into `{0, 1, c}` while preserving `1 ≤ ·` and `c ≤ ·`. -/
noncomputable def clampParam (c t : ℝ≥0∞) : ℝ≥0∞ := by
  classical exact if max 1 c ≤ t then max 1 c else if min 1 c ≤ t then min 1 c else 0

lemma clampParam_mem (c t : ℝ≥0∞) :
    clampParam c t = 0 ∨ clampParam c t = 1 ∨ clampParam c t = c := by
  unfold clampParam; split_ifs
  · rcases max_choice 1 c with h | h <;> simp [h]
  · rcases min_choice 1 c with h | h <;> simp [h]
  · exact Or.inl rfl

lemma clampParam_le (c t : ℝ≥0∞) : clampParam c t ≤ t := by
  unfold clampParam; split_ifs with h₁ h₂; exacts [h₁, h₂, zero_le]

lemma one_le_clampParam {c t : ℝ≥0∞} (ht : 1 ≤ t) : 1 ≤ clampParam c t := by
  unfold clampParam; split_ifs with h₁ h₂
  · exact le_max_left 1 c
  · rcases not_and_or.mp (mt max_le_iff.mpr h₁) with h₁ | hc
    · exact absurd ht h₁
    · simp [min_eq_left (ht.trans (lt_of_not_ge hc).le)]
  · exact absurd (min_le_of_left_le ht) h₂

lemma param_le_clampParam {c t : ℝ≥0∞} (ht : c ≤ t) : c ≤ clampParam c t := by
  unfold clampParam; split_ifs with h₁ h₂
  · exact le_max_right 1 c
  · rcases not_and_or.mp (mt max_le_iff.mpr h₁) with h1 | h₁
    · simp [min_eq_right (ht.trans (lt_of_not_ge h1).le)]
    · exact absurd ht h₁
  · exact absurd (min_le_of_right_le ht) h₂

lemma clampParam_lt_of_not_mem {c t : ℝ≥0∞} (ht : ¬ (t = 0 ∨ t = 1 ∨ t = c)) :
    clampParam c t < t :=
  lt_of_le_of_ne (clampParam_le c t) fun heq ↦ ht (heq ▸ clampParam_mem c t)

lemma IsSelfDominating.comp_clampParam {G : SimpleGraph V} {c : ℝ≥0∞} {f : V → ℝ≥0∞}
    (hf : IsSelfDominating G c f) : IsSelfDominating G c (fun u ↦ clampParam c (f u)) :=
  fun u ↦ (hf u).imp param_le_clampParam fun ⟨v, hadj, hfv⟩ ↦ ⟨v, hadj, one_le_clampParam hfv⟩

private lemma isSelfDominating_update_clampParam {G : SimpleGraph V} [DecidableEq V] {c : ℝ≥0∞}
    {f : V → ℝ≥0∞} (hf : IsSelfDominating G c f) (x : V) :
    IsSelfDominating G c (Function.update f x (clampParam c (f x))) := by
  intro u
  by_cases hux : u = x
  · subst hux
    exact (hf u).imp (fun hfu ↦ by simpa using param_le_clampParam hfu)
      fun ⟨v, hadj, hfv⟩ ↦ ⟨v, hadj, by simpa [hadj.ne'] using hfv⟩
  · rcases hf u with hfu | ⟨v, hadj, hfv⟩
    · exact Or.inl (by simpa [hux] using hfu)
    · by_cases hvx : v = x
      · subst hvx; exact Or.inr ⟨v, hadj, by simpa using one_le_clampParam hfv⟩
      · exact Or.inr ⟨v, hadj, by simpa [hvx] using hfv⟩

/-- For every finite simple graph `G` and every parameter `c : ℝ≥0∞`, there exists a
$\gamma^c$-function of `G` taking values exclusively in `{0, 1, c}`. -/
theorem exists_isMinSelfDominating_range_subset [Fintype V] (G : SimpleGraph V) (c : ℝ≥0∞) :
    ∃ f : V → ℝ≥0∞, IsMinSelfDominating G c f ∧ ∀ u : V, f u = 0 ∨ f u = 1 ∨ f u = c := by
  classical
  let A : Finset ℝ≥0∞ := {0, 1, c}
  let toFun : (V → A) → V → ℝ≥0∞ := fun g u ↦ (g u).1
  let ℱ : Finset (V → A) := Finset.univ.filter fun g ↦ IsSelfDominating G c (toFun g)
  have hne : ℱ.Nonempty := ⟨fun _ ↦ ⟨c, by simp [A]⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, isSelfDominating_const_self G c⟩⟩
  obtain ⟨g₀, hg₀mem, hg₀min⟩ := Finset.exists_min_image ℱ (fun g ↦ weight (toFun g)) hne
  have hg₀sdf : IsSelfDominating G c (toFun g₀) := (Finset.mem_filter.mp hg₀mem).2
  refine ⟨toFun g₀, ⟨hg₀sdf, le_antisymm ?_ (selfDominationNumber_le_of_isSelfDominating hg₀sdf)⟩,
    fun u ↦ by simpa only [A, Finset.mem_insert, Finset.mem_singleton] using (g₀ u).2⟩
  refine le_iInf₂ fun f hf ↦ ?_
  have hmem : ∀ u, clampParam c (f u) ∈ A := fun u ↦ by
    rcases clampParam_mem c (f u) with h | h | h <;> simp [A, h]
  have hg' : (fun u ↦ ⟨clampParam c (f u), hmem u⟩ : V → A) ∈ ℱ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf.comp_clampParam⟩
  exact (hg₀min _ hg').trans (weight_mono fun u ↦ clampParam_le c (f u))

/-- Every finite simple graph `G` and parameter `c : ℝ≥0∞` admits a $\gamma^c$-function achieving
`selfDominationNumber G c`. -/
theorem exists_isMinSelfDominating [Fintype V] (G : SimpleGraph V) (c : ℝ≥0∞) :
    ∃ f : V → ℝ≥0∞, IsMinSelfDominating G c f :=
  let ⟨f, hf, _⟩ := exists_isMinSelfDominating_range_subset G c; ⟨f, hf⟩

/-- Whenever `selfDominationNumber G c ≠ ⊤`, every $\gamma^c$-function `f` of `G` takes values in
`{0, 1, c}`. -/
theorem IsMinSelfDominating.mem_zero_one_param [Fintype V] {G : SimpleGraph V} {c : ℝ≥0∞}
    {f : V → ℝ≥0∞} (hf : IsMinSelfDominating G c f) (hfin : selfDominationNumber G c ≠ ⊤)
    (u : V) : f u = 0 ∨ f u = 1 ∨ f u = c := by
  classical
  by_contra hnot
  let f' : V → ℝ≥0∞ := Function.update f u (clampParam c (f u))
  have hf'sdf : IsSelfDominating G c f' := isSelfDominating_update_clampParam hf.1 u
  have hw_ne_top : ∑ v : V, f v ≠ ⊤ := by rw [← weight_def, hf.2]; exact hfin
  have hrest_ne_top : ∑ v ∈ Finset.univ.erase u, f v ≠ ⊤ :=
    ne_top_of_le_ne_top hw_ne_top (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le)
  have hw_lt : weight f' < weight f := by
    rw [weight_def, weight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ f (Finset.mem_univ u)]
    have heq : ∑ v ∈ Finset.univ.erase u, f' v = ∑ v ∈ Finset.univ.erase u, f v :=
      Finset.sum_congr rfl fun v hv ↦ Function.update_of_ne (Finset.ne_of_mem_erase hv) _ f
    rw [heq]; dsimp only [f']; rw [Function.update_self]
    exact ENNReal.add_lt_add_right hrest_ne_top (clampParam_lt_of_not_mem hnot)
  exact ((selfDominationNumber_le_of_isSelfDominating hf'sdf).trans_lt (hw_lt.trans_eq hf.2)).false

/-- For any finite parameter `c ≠ ⊤`, every $\gamma^c$-function of `G` takes values in `{0, 1, c}`.
-/
theorem IsMinSelfDominating.mem_zero_one_param_of_ne_top [Fintype V] {G : SimpleGraph V}
    {c : ℝ≥0∞} {f : V → ℝ≥0∞} (hf : IsMinSelfDominating G c f) (hc : c ≠ ⊤) (u : V) :
    f u = 0 ∨ f u = 1 ∨ f u = c :=
  hf.mem_zero_one_param (selfDominationNumber_ne_top_of_ne_top G hc) u

/-- On a finite graph without isolated vertices, every $\gamma^c$-function takes values in
`{0, 1, c}` for all `c : ℝ≥0∞` (including `c = ⊤`). -/
theorem IsMinSelfDominating.mem_zero_one_param_of_hasNoIsolatedVertices [Fintype V]
    {G : SimpleGraph V} {c : ℝ≥0∞} {f : V → ℝ≥0∞} (hf : IsMinSelfDominating G c f)
    (hG : G.HasNoIsolatedVertices) (u : V) : f u = 0 ∨ f u = 1 ∨ f u = c :=
  hf.mem_zero_one_param (selfDominationNumber_ne_top_of_hasNoIsolatedVertices hG c) u

/-- Counterexample when `c = ⊤` and `selfDominationNumber G ⊤ = ⊤`: on the 3-vertex simple graph
$K_1 \sqcup K_2$, assigning `⊤` to the isolated vertex and `2` to both vertices of $K_2$ yields a
$\gamma^\top$-function taking the value `2 ∉ {0, 1, ⊤}`. -/
theorem exists_isMinSelfDominating_top_not_mem :
    ∃ f : Unit ⊕ Fin 2 → ℝ≥0∞,
      IsMinSelfDominating ((⊥ : SimpleGraph Unit) ⊕g (⊤ : SimpleGraph (Fin 2))) ⊤ f ∧
        ∃ u : Unit ⊕ Fin 2, ¬ (f u = 0 ∨ f u = 1 ∨ f u = ⊤) := by
  let G : SimpleGraph (Unit ⊕ Fin 2) := (⊥ : SimpleGraph Unit) ⊕g (⊤ : SimpleGraph (Fin 2))
  let f : Unit ⊕ Fin 2 → ℝ≥0∞ := Sum.elim (fun _ ↦ ⊤) (fun _ ↦ 2)
  have hnot_iso : ¬ G.HasNoIsolatedVertices := fun hG ↦ by
    obtain ⟨⟨⟩ | j, hadj⟩ := hG (.inl ()) <;> simp [G] at hadj
  have hsdf : IsSelfDominating G ⊤ f := (isSelfDominating_sumElim_iff _ _ ⊤ _ _).mpr
    ⟨fun _ ↦ Or.inl le_rfl, fun i ↦ by
      fin_cases i
      · exact Or.inr ⟨1, by decide, by norm_num⟩
      · exact Or.inr ⟨0, by decide, by norm_num⟩⟩
  have hw : weight f = ⊤ := by rw [weight_sumElim]; simp
  exact ⟨f, ⟨hsdf, hw.trans (selfDominationNumber_top_eq_top_of_not_hasNoIsolatedVertices
    hnot_iso).symm⟩, .inr 0, by simp [f]⟩

end Clamping

/-! ### 6. Disjoint Unions, Partitions, and Exact Evaluations of $\gamma^c$ -/

section DisjointAndInduce

variable {V W : Type*}

/-- Additivity of $\gamma^c$ over binary disjoint sums:
$\gamma^c(G \oplus H) = \gamma^c(G) + \gamma^c(H)$. -/
theorem selfDominationNumber_sum [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (c : ℝ≥0∞) :
    selfDominationNumber (G ⊕g H) c = selfDominationNumber G c + selfDominationNumber H c := by
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf⟩ := exists_isMinSelfDominating G c
    obtain ⟨g, hg⟩ := exists_isMinSelfDominating H c
    exact (selfDominationNumber_le_of_isSelfDominating
      ((isSelfDominating_sumElim_iff G H c f g).mpr ⟨hf.1, hg.1⟩)).trans_eq
      (by rw [weight_sumElim, hf.2, hg.2])
  · obtain ⟨h, hh⟩ := exists_isMinSelfDominating (G ⊕g H) c
    obtain ⟨hG, hH⟩ := (isSelfDominating_sum_iff G H c h).mp hh.1
    rw [← hh.2, weight_sum_type]
    exact add_le_add (selfDominationNumber_le_of_isSelfDominating hG)
      (selfDominationNumber_le_of_isSelfDominating hH)

/-- Additivity of $\gamma^c$ over finite indexed disjoint unions:
$\gamma^c(\bigsqcup_i G_i) = \sum_i \gamma^c(G_i)$. -/
theorem selfDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] (G : ∀ i, SimpleGraph (U i)) (c : ℝ≥0∞) :
    selfDominationNumber (SimpleGraph.sigmaGraph G) c =
      ∑ i : ι, selfDominationNumber (G i) c := by
  refine le_antisymm ?_ ?_
  · choose f hf using fun i ↦ exists_isMinSelfDominating (G i) c
    exact (selfDominationNumber_le_of_isSelfDominating
      ((isSelfDominating_sigmaGraph_iff G c (fun x ↦ f x.1 x.2)).mpr fun i ↦ (hf i).1)).trans_eq
      ((weight_sigma _).trans (Finset.sum_congr rfl fun i _ ↦ (hf i).2))
  · obtain ⟨h, hh⟩ := exists_isMinSelfDominating (SimpleGraph.sigmaGraph G) c
    rw [← hh.2, weight_sigma]
    exact Finset.sum_le_sum fun i _ ↦ selfDominationNumber_le_of_isSelfDominating
      (((isSelfDominating_sigmaGraph_iff G c h).mp hh.1) i)

/-- If `f` is a $c$-SDF of `G` and every neighbor outside `S` of any vertex in `S` has weight `< 1`,
then $\gamma^c(G[S]) \le \sum_{u \in S} f(u)$. -/
theorem selfDominationNumber_induce_le_sum_of_isSelfDominating {G : SimpleGraph V}
    {c : ℝ≥0∞} {f : V → ℝ≥0∞} (hf : IsSelfDominating G c f) (S : Finset V)
    (hb : ∀ u ∈ S, ∀ v ∉ S, G.Adj u v → f v < 1) :
    selfDominationNumber (G.induce (S : Set V)) c ≤ ∑ u ∈ S, f u :=
  (selfDominationNumber_le_of_isSelfDominating
    (hf.induce_of_forall_adj_lt_one (S : Set V) hb)).trans_eq
    (by simp [weight, Finset.univ_eq_attach, Finset.sum_attach])

/-- Subadditivity of $\gamma^c$ across any vertex bipartition $V = U \sqcup U^c$:
$\gamma^c(G) \le \gamma^c(G[U]) + \gamma^c(G[U^c])$. -/
theorem selfDominationNumber_le_induce_add_induce_compl [Fintype V] (G : SimpleGraph V)
    (c : ℝ≥0∞) (U : Set V) [Fintype U] [Fintype ↑Uᶜ] :
    selfDominationNumber G c ≤
      selfDominationNumber (G.induce U) c + selfDominationNumber (G.induce Uᶜ) c := by
  classical
  obtain ⟨f₁, hf₁⟩ := exists_isMinSelfDominating (G.induce U) c
  obtain ⟨f₂, hf₂⟩ := exists_isMinSelfDominating (G.induce Uᶜ) c
  let f : V → ℝ≥0∞ := fun u ↦ if hu : u ∈ U then f₁ ⟨u, hu⟩ else f₂ ⟨u, hu⟩
  have hsdf : IsSelfDominating G c f := fun u ↦ by
    by_cases hu : u ∈ U
    · exact (hf₁.1 ⟨u, hu⟩).imp (fun hfu ↦ by dsimp only [f]; split_ifs; exact hfu)
        fun ⟨⟨v, hv⟩, hadj, hfv⟩ ↦ ⟨v, hadj, by dsimp only [f]; split_ifs; exact hfv⟩
    · exact (hf₂.1 ⟨u, hu⟩).imp (fun hfu ↦ by dsimp only [f]; split_ifs; exact hfu)
        fun ⟨⟨v, hv⟩, hadj, hfv⟩ ↦
          have hv' : v ∉ U := hv
          ⟨v, hadj, by dsimp only [f]; split_ifs; exact hfv⟩
  refine (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq ?_
  rw [← hf₁.2, ← hf₂.2, weight_def, weight_def, weight_def,
    ← Equiv.sum_comp (Equiv.Set.sumCompl U) f, Fintype.sum_sum_type]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ ↦ ?_
  · simp [f, x.2]
  · simp [f, show x.1 ∉ U from x.2]

/-- Subadditivity of $\gamma^c$ across two disjoint finsets covering `V`. -/
theorem selfDominationNumber_le_induce_add_induce_of_disjoint_cover [Fintype V]
    (G : SimpleGraph V) (c : ℝ≥0∞) {S₁ S₂ : Finset V} (hdisj : Disjoint S₁ S₂)
    (hcov : ∀ u : V, u ∈ S₁ ∨ u ∈ S₂) :
    selfDominationNumber G c ≤
      selfDominationNumber (G.induce (S₁ : Set V)) c +
        selfDominationNumber (G.induce (S₂ : Set V)) c := by
  classical
  have hmem : ∀ u : V, u ∈ (S₂ : Set V) ↔ u ∈ (S₁ : Set V)ᶜ := fun u ↦ by
    simp only [Finset.mem_coe, Set.mem_compl_iff]
    exact ⟨fun h₂ h₁ ↦ Finset.disjoint_left.mp hdisj h₁ h₂, fun hn₁ ↦ (hcov u).resolve_left hn₁⟩
  let e : G.induce ((S₁ : Set V)ᶜ) ≃g G.induce (S₂ : Set V) :=
    { toFun := fun x ↦ ⟨x.1, (hmem x.1).mpr x.2⟩, invFun := fun x ↦ ⟨x.1, (hmem x.1).mp x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact (selfDominationNumber_le_induce_add_induce_compl G c (S₁ : Set V)).trans_eq
    (by rw [Iso.selfDominationNumber_eq e c])

/-- Exact $c$-self-domination number of any complete graph of order `2` ($P_2 \cong K_2$):
$\gamma^c(K_2) = \min(\max(1, c), 2 \min(1, c))$. -/
theorem selfDominationNumber_top_of_card_two [Fintype V] (hcard : Fintype.card V = 2)
    (c : ℝ≥0∞) :
    selfDominationNumber (⊤ : SimpleGraph V) c = min (max 1 c) (2 * min 1 c) := by
  classical
  let eG : (⊤ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph V) :=
    { toEquiv := (Fintype.equivFinOfCardEq hcard).symm, map_rel_iff' := by simp }
  rw [← Iso.selfDominationNumber_eq eG c]
  refine le_antisymm (le_min ?_ ?_) (le_iInf₂ fun f hf ↦ ?_)
  · have hsdf₁ : IsSelfDominating (⊤ : SimpleGraph (Fin 2)) c ![max 1 c, 0] := fun i ↦ by
      fin_cases i
      · exact Or.inl (le_max_right 1 c)
      · exact Or.inr ⟨0, by decide, le_max_left 1 c⟩
    exact (selfDominationNumber_le_of_isSelfDominating hsdf₁).trans_eq
      (by simp [weight, Fin.sum_univ_two])
  · rcases le_total c 1 with hc1 | h1c
    · rw [min_eq_right hc1]
      exact (selfDominationNumber_le_of_isSelfDominating
        (isSelfDominating_const_self _ c)).trans_eq (by simp [weight, two_mul])
    · rw [min_eq_left h1c, mul_one]
      have htop_no_iso : (⊤ : SimpleGraph (Fin 2)).HasNoIsolatedVertices :=
        SimpleGraph.hasNoIsolatedVertices_iff.mpr fun i ↦ by
          fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩]
      exact (selfDominationNumber_le_of_isSelfDominating
        (isSelfDominating_const_one_of_hasNoIsolatedVertices htop_no_iso c)).trans_eq
        (by simp [weight])
  · rw [show weight f = f 0 + f 1 by simp [weight, Fin.sum_univ_two]]
    by_cases h0 : 1 ≤ f 0
    · by_cases h1 : 1 ≤ f 1
      · exact (min_le_right _ _).trans
          ((by gcongr; exact min_le_left 1 c : 2 * min 1 c ≤ 2 * 1).trans
            ((two_mul 1).trans_le (add_le_add h0 h1)))
      · rcases hf 0 with hc0 | ⟨j, hadj, hj⟩
        · exact (min_le_left _ _).trans ((max_le h0 hc0).trans le_self_add)
        · fin_cases j <;> [exact absurd rfl hadj; exact absurd hj h1]
    · by_cases h1 : 1 ≤ f 1
      · rcases hf 1 with hc1 | ⟨j, hadj, hj⟩
        · exact (min_le_left _ _).trans ((max_le h1 hc1).trans le_add_self)
        · fin_cases j <;> [exact absurd hj h0; exact absurd rfl hadj]
      · have hc0 : c ≤ f 0 := (hf 0).resolve_right fun ⟨j, hadj, hj⟩ ↦ by
          fin_cases j <;> [exact hadj rfl; exact h1 hj]
        have hc1 : c ≤ f 1 := (hf 1).resolve_right fun ⟨j, hadj, hj⟩ ↦ by
          fin_cases j <;> [exact h0 hj; exact hadj rfl]
        exact (min_le_right _ _).trans
          ((by gcongr; exact min_le_right 1 c : 2 * min 1 c ≤ 2 * c).trans
            ((two_mul c).trans_le (add_le_add hc0 hc1)))

/-- Exact $c$-self-domination number on `⊤ : SimpleGraph (Fin 2)`. -/
theorem selfDominationNumber_top_fin_two (c : ℝ≥0∞) :
    selfDominationNumber (⊤ : SimpleGraph (Fin 2)) c = min (max 1 c) (2 * min 1 c) :=
  selfDominationNumber_top_of_card_two (Fintype.card_fin 2) c

end DisjointAndInduce

/-! ### 7. Specialization to Classical Domination Invariants -/

section ClassicalSpecializations

variable {V : Type*}

/-- At $c = 1$, the $1$-self-domination number coincides with the domination number:
$\gamma^1(G) = \gamma(G)$. -/
theorem selfDominationNumber_one [Fintype V] (G : SimpleGraph V) :
    selfDominationNumber G 1 = (G.dominationNumber : ℝ≥0∞) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    let f₁ : V → ℝ≥0∞ := fun u ↦ if u ∈ S then 1 else 0
    have hsdf : IsSelfDominating G 1 f₁ := fun u ↦ by
      by_cases hu : u ∈ S
      · exact Or.inl (by simp [f₁, hu])
      · obtain ⟨v, hvS, hadj⟩ := hS u hu
        have hvS' : v ∈ S := Finset.mem_coe.mp hvS
        exact Or.inr ⟨v, hadj, by simp [f₁, hvS']⟩
    exact (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq (by simp [weight, f₁, hcard])
  · obtain ⟨f, hf, hrange⟩ := exists_isMinSelfDominating_range_subset G 1
    let S₁ : Finset V := Finset.univ.filter fun u ↦ f u = 1
    have hdom : G.IsDominatingSet (S₁ : Set V) := fun u hu ↦ by
      have hne1 : f u ≠ 1 := fun h1 ↦ hu (Finset.mem_coe.mpr (by simp [S₁, h1]))
      have hfu0 : f u = 0 := by
        rcases hrange u with h | h | h <;> [exact h; exact absurd h hne1; exact absurd h hne1]
      rcases hf.1 u with h1 | ⟨v, hadj, hfv⟩
      · rw [hfu0] at h1; exact absurd h1 (by simp)
      · have hfv1 : f v = 1 := by
          rcases hrange v with h | h | h <;> [exact absurd (h ▸ hfv) (by simp); exact h; exact h]
        exact ⟨v, Finset.mem_coe.mpr (by simp [S₁, hfv1]), hadj⟩
    have hfeq : ∀ u : V, f u = if u ∈ S₁ then 1 else 0 := fun u ↦ by
      rcases hrange u with h | h | h <;> simp [S₁, h]
    have hcard_eq : (S₁.card : ℝ≥0∞) = weight f := by
      rw [weight_def, Finset.sum_congr rfl fun u _ ↦ hfeq u]; simp
    rw [← hf.2, ← hcard_eq]
    exact Nat.cast_le.mpr (G.dominationNumber_le_of_isDominatingSet hdom)

/-- At $c = \top$, the $\top$-self-domination number coincides with the extended total domination
number: $\gamma^\infty(G) = \gamma_t(G)$. -/
theorem selfDominationNumber_top [Fintype V] (G : SimpleGraph V) :
    selfDominationNumber G ⊤ = extTotalDominationNumber G := by
  classical
  by_cases hG : G.HasNoIsolatedVertices
  · rw [extTotalDominationNumber_eq_coe hG]
    refine le_antisymm ?_ ?_
    · obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
      let f₂ : V → ℝ≥0∞ := fun u ↦ if u ∈ S then 1 else 0
      have hsdf : IsSelfDominating G ⊤ f₂ := fun u ↦ by
        obtain ⟨v, hvS, hadj⟩ := hS u
        have hvS' : v ∈ S := Finset.mem_coe.mp hvS
        exact Or.inr ⟨v, hadj, by simp [f₂, hvS']⟩
      exact (selfDominationNumber_le_of_isSelfDominating hsdf).trans_eq
        (by simp [weight, f₂, hcard])
    · obtain ⟨f, hf⟩ := exists_isMinSelfDominating G ⊤
      have hfin := selfDominationNumber_ne_top_of_hasNoIsolatedVertices hG ⊤
      have hne_top : ∀ u : V, f u ≠ ⊤ := weight_ne_top_iff.mp (hf.2.symm ▸ hfin)
      have h01 : ∀ u : V, f u = 0 ∨ f u = 1 := fun u ↦ by
        rcases hf.mem_zero_one_param hfin u with h0 | h1 | htop
        · exact Or.inl h0
        · exact Or.inr h1
        · exact absurd htop (hne_top u)
      let S₂ : Finset V := Finset.univ.filter fun u ↦ f u = 1
      have htdom : IsTotalDominatingSet G (S₂ : Set V) := fun u ↦ by
        rcases hf.1 u with htop | ⟨v, hadj, hfv⟩
        · exact absurd (top_unique htop) (hne_top u)
        · rcases h01 v with hv0 | hv1
          · exact absurd (hv0 ▸ hfv) (by simp)
          · exact ⟨v, Finset.mem_coe.mpr (by simp [S₂, hv1]), hadj⟩
      have hfeq : ∀ u : V, f u = if u ∈ S₂ then 1 else 0 := fun u ↦ by
        rcases h01 u with h | h <;> simp [S₂, h]
      have hcard_eq : (S₂.card : ℝ≥0∞) = weight f := by
        rw [weight_def, Finset.sum_congr rfl fun u _ ↦ hfeq u]; simp
      rw [← hf.2, ← hcard_eq]
      exact Nat.cast_le.mpr (totalDominationNumber_le_of_isTotalDominatingSet htdom)
  · rw [selfDominationNumber_top_eq_top_of_not_hasNoIsolatedVertices hG,
      extTotalDominationNumber_eq_top hG]

/-- On a finite graph without isolated vertices, $\gamma^\top(G) = \gamma_t(G)$ as a coerced
natural number. -/
theorem selfDominationNumber_top_of_hasNoIsolatedVertices [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) :
    selfDominationNumber G ⊤ = (totalDominationNumber G : ℝ≥0∞) := by
  rw [selfDominationNumber_top, extTotalDominationNumber_eq_coe hG]

/-- Twice the $\frac{1}{2}$-self-domination number equals the Roman domination number:
$2 \gamma^{1/2}(G) = \gamma_R(G)$. -/
theorem two_mul_selfDominationNumber_half [Fintype V] (G : SimpleGraph V) :
    2 * selfDominationNumber G (1 / 2) = (romanDominationNumber G : ℝ≥0∞) := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨f, hf, hsum⟩ := exists_isRomanDominating_sum_eq G
    let f₃ : V → ℝ≥0∞ := fun u ↦ (f u : ℝ≥0∞) / 2
    have hsdf : IsSelfDominating G (1 / 2) f₃ := fun u ↦ by
      by_cases hu0 : f u = 0
      · obtain ⟨v, hadj, hv2⟩ := hf.2 u hu0
        exact Or.inr ⟨v, hadj, by simp [f₃, hv2, ENNReal.div_self]⟩
      · exact Or.inl (ENNReal.div_le_div_right (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hu0)) 2)
    calc 2 * selfDominationNumber G (1 / 2)
        ≤ 2 * weight f₃ := by gcongr; exact selfDominationNumber_le_of_isSelfDominating hsdf
      _ = ∑ u : V, 2 * ((f u : ℝ≥0∞) / 2) := by rw [← weight_mul_left, weight_def]
      _ = ∑ u : V, (f u : ℝ≥0∞) := Finset.sum_congr rfl fun u _ ↦
          ENNReal.mul_div_cancel (by norm_num) (by simp)
      _ = (romanDominationNumber G : ℝ≥0∞) := by rw [← Nat.cast_sum, hsum]
  · obtain ⟨f', hf', hrange⟩ := exists_isMinSelfDominating_range_subset G (1 / 2)
    let g : V → ℕ := fun u ↦ if f' u = 0 then 0 else if f' u = 1 / 2 then 1 else 2
    have hge : ∀ u : V, (g u : ℝ≥0∞) = 2 * f' u := fun u ↦ by
      dsimp only [g]; split_ifs with h0 hhalf
      · simp [h0]
      · rw [hhalf, ENNReal.mul_div_cancel (by norm_num) (by simp)]; exact Nat.cast_one
      · rcases hrange u with hu | hu | hu <;>
          [exact absurd hu h0; simp [hu]; exact absurd hu hhalf]
    have hrom : IsRomanDominating G g := by
      refine ⟨fun u ↦ by dsimp [g]; split_ifs <;> omega, fun u hgu0 ↦ ?_⟩
      have h0 : 2 * f' u = 0 := by rw [← hge u, hgu0, Nat.cast_zero]
      have hfu0 : f' u = 0 := (mul_eq_zero.mp h0).resolve_left (by norm_num)
      rcases hf'.1 u with hle | ⟨v, hadj, hfv⟩
      · rw [hfu0] at hle; exact absurd hle (not_le.mpr (by norm_num))
      · have hfv1 : f' v = 1 := by
          rcases hrange v with hv0 | hv1 | hvhalf
          · exact absurd (hv0 ▸ hfv) (by simp)
          · exact hv1
          · rw [hvhalf] at hfv
            have h2 : (2 : ℝ≥0∞) * 1 ≤ 2 * (1 / 2) := by gcongr
            rw [mul_one, ENNReal.mul_div_cancel (by norm_num) (by simp)] at h2; norm_num at h2
        have hgv2 : (g v : ℝ≥0∞) = (2 : ℕ) := by rw [hge v, hfv1, mul_one]; norm_num
        exact ⟨v, hadj, Nat.cast_inj.mp hgv2⟩
    calc (romanDominationNumber G : ℝ≥0∞)
        ≤ (∑ u : V, g u : ℕ) := Nat.cast_le.mpr (romanDominationNumber_le_of_isRomanDominating hrom)
      _ = ∑ u : V, 2 * f' u := by rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun u _ ↦ hge u
      _ = 2 * selfDominationNumber G (1 / 2) := by rw [← Finset.mul_sum, ← weight_def, hf'.2]

/-- At $c = \frac{1}{2}$, the $\frac{1}{2}$-self-domination number equals half the Roman domination
number: $\gamma^{1/2}(G) = \frac{1}{2}\gamma_R(G)$. -/
theorem selfDominationNumber_half [Fintype V] (G : SimpleGraph V) :
    selfDominationNumber G (1 / 2) = (romanDominationNumber G : ℝ≥0∞) / 2 := by
  rw [← two_mul_selfDominationNumber_half G, mul_comm,
    ENNReal.mul_div_cancel_right (by norm_num) (by simp)]

/-- Combined specialization of $\gamma^c(G)$ at $c = 1$, $c = \top$, and $c = \frac{1}{2}$ to
domination, extended total domination, and Roman domination. -/
theorem selfDominationNumber_one_and_top_and_half [Fintype V] (G : SimpleGraph V) :
    selfDominationNumber G 1 = (G.dominationNumber : ℝ≥0∞) ∧
      selfDominationNumber G ⊤ = extTotalDominationNumber G ∧
      selfDominationNumber G (1 / 2) = (romanDominationNumber G : ℝ≥0∞) / 2 :=
  ⟨selfDominationNumber_one G, selfDominationNumber_top G, selfDominationNumber_half G⟩

end ClassicalSpecializations

/-! ### 8. Parameter Interval Partitions -/

section IntervalPartitions

private lemma existsUnique_nat_le_lt_succ {x : ℝ} (hx : 1 ≤ x) :
    ∃! m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ x ∧ x < (m : ℝ) + 1 := by
  have hx0 : 0 ≤ x := by linarith
  refine ⟨⌊x⌋₊, ⟨(Nat.one_le_floor_iff x).mpr hx, Nat.floor_le hx0, Nat.lt_floor_add_one x⟩,
    fun m ⟨_, hle, hlt⟩ ↦ ?_⟩
  have hm1 : m ≤ ⌊x⌋₊ := Nat.le_floor hle
  have hm2 : ⌊x⌋₊ < m + 1 := by
    rw [← @Nat.cast_lt ℝ]; push_cast; exact (Nat.floor_le hx0).trans_lt hlt
  omega

private lemma ofReal_nat_div {a b : ℕ} (hb : 0 < b) :
    ENNReal.ofReal ((a : ℝ) / (b : ℝ)) = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hb), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

private lemma nat_div_lt_nat_div_of_real {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hlt : (a : ℝ) / (b : ℝ) < (c : ℝ) / (d : ℝ)) :
    (a : ℝ≥0∞) / (b : ℝ≥0∞) < (c : ℝ≥0∞) / (d : ℝ≥0∞) := by
  rw [← ofReal_nat_div hb, ← ofReal_nat_div hd,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
  exact hlt

/-- Every real parameter $c \in [\frac{1}{2}, 1)$ lies in $[\frac{m}{m+1}, \frac{m+1}{m+2})$ for a
unique integer $m \ge 1$. -/
theorem existsUnique_sub_one_interval_real {c : ℝ} (hc₁ : 1 / 2 ≤ c) (hc₂ : c < 1) :
    ∃! m : ℕ, 1 ≤ m ∧ (m : ℝ) / (m + 1) ≤ c ∧ c < (m + 1 : ℝ) / (m + 2) := by
  have h1mc : 0 < 1 - c := by linarith
  have hcongr : ∀ m : ℕ,
      (1 ≤ m ∧ (m : ℝ) / (m + 1) ≤ c ∧ c < (m + 1 : ℝ) / (m + 2)) ↔
        (1 ≤ m ∧ (m : ℝ) ≤ c / (1 - c) ∧ c / (1 - c) < (m : ℝ) + 1) := fun m ↦ by
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · rw [div_le_iff₀ (by positivity), le_div_iff₀ h1mc]; constructor <;> intro <;> linarith
    · rw [lt_div_iff₀ (by positivity), div_lt_iff₀ h1mc]; constructor <;> intro <;> linarith
  simpa only [hcongr] using existsUnique_nat_le_lt_succ ((one_le_div h1mc).mpr (by linarith))

/-- Every parameter $c \in [\frac{1}{2}, 1)$ in `ℝ≥0∞` lies in $[\frac{m}{m+1}, \frac{m+1}{m+2})$
for a unique integer $m \ge 1$. -/
theorem existsUnique_sub_one_interval {c : ℝ≥0∞} (hc₁ : 1 / 2 ≤ c) (hc₂ : c < 1) :
    ∃! m : ℕ, 1 ≤ m ∧ (m : ℝ≥0∞) / (m + 1) ≤ c ∧ c < (m + 1 : ℝ≥0∞) / (m + 2) := by
  have hc_eq : c = ENNReal.ofReal c.toReal :=
    (ENNReal.ofReal_toReal (ne_top_of_lt (hc₂.trans_le le_top))).symm
  have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using
      (ofReal_nat_div (a := 1) (b := 2) (by omega)).symm
  have hcR₁ : 1 / 2 ≤ c.toReal := by
    rw [hc_eq, hhalf_eq, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hc₁; exact hc₁
  have hcR₂ : c.toReal < 1 := by
    rw [hc_eq, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg] at hc₂; exact hc₂
  have hcongr : ∀ m : ℕ,
      (1 ≤ m ∧ (m : ℝ≥0∞) / (m + 1) ≤ c ∧ c < (m + 1 : ℝ≥0∞) / (m + 2)) ↔
        (1 ≤ m ∧ (m : ℝ) / (m + 1) ≤ c.toReal ∧ c.toReal < (m + 1 : ℝ) / (m + 2)) := fun m ↦ by
    have hL : (m : ℝ≥0∞) / (m + 1) = ENNReal.ofReal ((m : ℝ) / (m + 1)) := by
      simpa [Nat.cast_add] using (ofReal_nat_div (a := m) (b := m + 1) (by omega)).symm
    have hR : (m + 1 : ℝ≥0∞) / (m + 2) = ENNReal.ofReal ((m + 1 : ℝ) / (m + 2)) := by
      simpa [Nat.cast_add] using (ofReal_nat_div (a := m + 1) (b := m + 2) (by omega)).symm
    refine and_congr_right fun _ ↦ and_congr ?_ ?_
    · conv_lhs => rw [hc_eq, hL]
      exact ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg
    · conv_lhs => rw [hc_eq, hR]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg
  simpa only [hcongr] using existsUnique_sub_one_interval_real hcR₁ hcR₂

/-- Strict inequality $\frac{m}{m+1} < \frac{2m+1}{2m+3}$ in `ℝ`. -/
theorem sub_one_interval_left_lt_midpoint_real (m : ℕ) :
    (m : ℝ) / (m + 1) < (2 * m + 1) / (2 * m + 3) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Strict inequality $\frac{2m+1}{2m+3} < \frac{m+1}{m+2}$ in `ℝ`. -/
theorem sub_one_interval_midpoint_lt_right_real (m : ℕ) :
    (2 * m + 1 : ℝ) / (2 * m + 3) < (m + 1) / (m + 2) := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

/-- Strict inequality $\frac{m}{m+1} < \frac{2m+1}{2m+3}$ in `ℝ≥0∞`. -/
theorem sub_one_interval_left_lt_midpoint (m : ℕ) :
    (m : ℝ≥0∞) / (m + 1) < (2 * m + 1) / (2 * m + 3) := by
  simpa [Nat.cast_add, Nat.cast_mul] using nat_div_lt_nat_div_of_real (a := m) (b := m + 1)
    (c := 2 * m + 1) (d := 2 * m + 3) (by omega) (by omega)
    (by simpa [Nat.cast_add, Nat.cast_mul] using sub_one_interval_left_lt_midpoint_real m)

/-- Strict inequality $\frac{2m+1}{2m+3} < \frac{m+1}{m+2}$ in `ℝ≥0∞`. -/
theorem sub_one_interval_midpoint_lt_right (m : ℕ) :
    (2 * m + 1 : ℝ≥0∞) / (2 * m + 3) < (m + 1) / (m + 2) := by
  simpa [Nat.cast_add, Nat.cast_mul] using nat_div_lt_nat_div_of_real (a := 2 * m + 1)
    (b := 2 * m + 3) (c := m + 1) (d := m + 2) (by omega) (by omega)
    (by simpa [Nat.cast_add, Nat.cast_mul] using sub_one_interval_midpoint_lt_right_real m)

/-- Every real parameter $c \in (1, 2]$ lies in $(\frac{m+2}{m+1}, \frac{m+1}{m}]$ for a unique
integer $m \ge 1$. -/
theorem existsUnique_one_to_two_interval_real {c : ℝ} (hc₁ : 1 < c) (hc₂ : c ≤ 2) :
    ∃! m : ℕ, 1 ≤ m ∧ (m + 2 : ℝ) / (m + 1) < c ∧ c ≤ (m + 1 : ℝ) / m := by
  have hc1 : 0 < c - 1 := by linarith
  have hcongr : ∀ m : ℕ,
      (1 ≤ m ∧ (m + 2 : ℝ) / (m + 1) < c ∧ c ≤ (m + 1 : ℝ) / m) ↔
        (1 ≤ m ∧ (m : ℝ) ≤ 1 / (c - 1) ∧ 1 / (c - 1) < (m : ℝ) + 1) := fun m ↦ by
    refine and_congr_right fun hm ↦ ?_
    rw [div_lt_iff₀ (by positivity), le_div_iff₀ (Nat.cast_pos.mpr hm), le_div_iff₀ hc1,
      div_lt_iff₀ hc1, and_comm]
    exact and_congr ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  simpa only [hcongr] using existsUnique_nat_le_lt_succ ((one_le_div hc1).mpr (by linarith))

/-- Every parameter $c \in (1, 2]$ in `ℝ≥0∞` lies in $(\frac{m+2}{m+1}, \frac{m+1}{m}]$ for a
unique integer $m \ge 1$. -/
theorem existsUnique_one_to_two_interval {c : ℝ≥0∞} (hc₁ : 1 < c) (hc₂ : c ≤ 2) :
    ∃! m : ℕ, 1 ≤ m ∧ (m + 2 : ℝ≥0∞) / (m + 1) < c ∧ c ≤ (m + 1 : ℝ≥0∞) / m := by
  have hc_eq : c = ENNReal.ofReal c.toReal :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by simp) hc₂)).symm
  have hcR₁ : 1 < c.toReal := by
    rw [hc_eq, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at hc₁; exact hc₁
  have hcR₂ : c.toReal ≤ 2 := by
    rw [hc_eq, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hc₂; exact hc₂
  have hcongr : ∀ m : ℕ,
      (1 ≤ m ∧ (m + 2 : ℝ≥0∞) / (m + 1) < c ∧ c ≤ (m + 1 : ℝ≥0∞) / m) ↔
        (1 ≤ m ∧ (m + 2 : ℝ) / (m + 1) < c.toReal ∧ c.toReal ≤ (m + 1 : ℝ) / m) := fun m ↦ by
    refine and_congr_right fun hm ↦ ?_
    have hL : (m + 2 : ℝ≥0∞) / (m + 1) = ENNReal.ofReal ((m + 2 : ℝ) / (m + 1)) := by
      simpa [Nat.cast_add] using (ofReal_nat_div (a := m + 2) (b := m + 1) (by omega)).symm
    have hR : (m + 1 : ℝ≥0∞) / m = ENNReal.ofReal ((m + 1 : ℝ) / m) := by
      simpa [Nat.cast_add] using (ofReal_nat_div (a := m + 1) (b := m) hm).symm
    have hposR : (0 : ℝ) ≤ (m + 1 : ℝ) / m := by
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity
    refine and_congr ?_ ?_
    · conv_lhs => rw [hc_eq, hL]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)
    · conv_lhs => rw [hc_eq, hR]
      exact ENNReal.ofReal_le_ofReal_iff hposR
  simpa only [hcongr] using existsUnique_one_to_two_interval_real hcR₁ hcR₂

/-- Strict inequality $\frac{m+2}{m+1} < \frac{(2m+1)(m+2)}{(2m+3)m}$ in `ℝ` for $m \ge 1$. -/
theorem one_to_two_interval_left_lt_midpoint_real {m : ℕ} (hm : 1 ≤ m) :
    (m + 2 : ℝ) / (m + 1) < ((2 * m + 1) * (m + 2)) / ((2 * m + 3) * m) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hdiff : ((2 * (m : ℝ) + 1) * (m + 2)) * (m + 1) - (m + 2) * ((2 * m + 3) * m) = m + 2 := by
    ring
  linarith

/-- Strict inequality $\frac{(2m+1)(m+2)}{(2m+3)m} < \frac{m+1}{m}$ in `ℝ` for $m \ge 1$. -/
theorem one_to_two_interval_midpoint_lt_right_real {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m + 1) * (m + 2) : ℝ) / ((2 * m + 3) * m) < (m + 1) / m := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [div_lt_div_iff₀ (by positivity) hm0]
  have hdiff : ((m : ℝ) + 1) * ((2 * m + 3) * m) - ((2 * m + 1) * (m + 2)) * m = m := by ring
  linarith

/-- Strict inequality $\frac{m+2}{m+1} < \frac{(2m+1)(m+2)}{(2m+3)m}$ in `ℝ≥0∞` for $m \ge 1$. -/
theorem one_to_two_interval_left_lt_midpoint {m : ℕ} (hm : 1 ≤ m) :
    (m + 2 : ℝ≥0∞) / (m + 1) < ((2 * m + 1) * (m + 2)) / ((2 * m + 3) * m) := by
  simpa [Nat.cast_add, Nat.cast_mul] using nat_div_lt_nat_div_of_real (a := m + 2) (b := m + 1)
    (c := (2 * m + 1) * (m + 2)) (d := (2 * m + 3) * m) (by omega) (Nat.mul_pos (by omega) hm)
    (by simpa [Nat.cast_add, Nat.cast_mul] using one_to_two_interval_left_lt_midpoint_real hm)

/-- Strict inequality $\frac{(2m+1)(m+2)}{(2m+3)m} < \frac{m+1}{m}$ in `ℝ≥0∞` for $m \ge 1$. -/
theorem one_to_two_interval_midpoint_lt_right {m : ℕ} (hm : 1 ≤ m) :
    ((2 * m + 1) * (m + 2) : ℝ≥0∞) / ((2 * m + 3) * m) < (m + 1) / m := by
  simpa [Nat.cast_add, Nat.cast_mul] using nat_div_lt_nat_div_of_real
    (a := (2 * m + 1) * (m + 2)) (b := (2 * m + 3) * m) (c := m + 1) (d := m)
    (Nat.mul_pos (by omega) hm) hm
    (by simpa [Nat.cast_add, Nat.cast_mul] using one_to_two_interval_midpoint_lt_right_real hm)

end IntervalPartitions

/-! ### 9. General Linear Upper Bound -/

section GeneralUpperBound

variable {V : Type*}

/-- For every finite simple graph `G` of order `n = Fintype.card V` and every parameter
`c : ℝ≥0∞`, $\gamma^c(G) \le c n$. -/
theorem selfDominationNumber_le_mul_card [Fintype V] (G : SimpleGraph V) (c : ℝ≥0∞) :
    selfDominationNumber G c ≤ c * (Fintype.card V : ℝ≥0∞) :=
  (selfDominationNumber_le_of_isSelfDominating (isSelfDominating_const_self G c)).trans_eq
    (by rw [weight_const, mul_comm])

/-- Real-parameter form of the general linear upper bound: for every finite simple graph `G` and
every real parameter $c \ge 0$, $\gamma^c(G) \le c |V(G)|$. -/
theorem selfDominationNumber_ofReal_le_mul_card [Fintype V] (G : SimpleGraph V) {c : ℝ}
    (hc : 0 ≤ c) :
    selfDominationNumber G (ENNReal.ofReal c) ≤ ENNReal.ofReal (c * Fintype.card V) := by
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_natCast]
  exact selfDominationNumber_le_mul_card G (ENNReal.ofReal c)

end GeneralUpperBound

end Papers.arxiv_2101_04349
