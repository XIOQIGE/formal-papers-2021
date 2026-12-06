module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devin C. Jean, Suk J. Seo, "Fault-tolerant
   Identifying Codes in Special Classes of Graphs", arXiv:2112.01685,
   https://arxiv.org/abs/2112.01685. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_01685.Defs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Data.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Metric-Ball Density, Slow Growth, and Discharging for Redundant Identifying Codes

Metric-ball asymptotic density $\mathrm{RED:IC\%}(G)$ for finite and infinite graphs, slow-growth
basepoint invariance, finite-range bounded discharging lower bounds, and exact density computation
via bounded-diameter tile partitions.

## Main definitions

* `closedBallSet`, `ballDensityRatio`, `vertexDensity`, `codeDensity`, `minRedIcDensity`:
  asymptotic density of vertex subsets and optimal RED:IC density $\mathrm{RED:IC\%}(G)$.
* `HasSlowGrowth`: connected graphs with $|B_{r+1}[s]| / |B_r[s]| \to 1$.

## Main results

* `codeDensity_of_finite`: on any finite connected graph, `codeDensity G S = |S| / |V|`.
* `HasSlowGrowth.vertexDensity_eq`, `HasSlowGrowth.codeDensity_eq_vertexDensity`: basepoint
  invariance of density on slow-growth graphs.
* `HasSlowGrowth.div_le_codeDensity_of_scaled_discharging`: scaled discharging lower bound on
  slow-growth graphs of bounded degree.
* `HasSlowGrowth.codeDensity_eq_of_tile_partition`: exact density `a / m` from a bounded-diameter
  partition into tiles of size `m` each containing `a` detectors.
-/

public section

namespace Papers.arxiv_2112_01685

open Filter Topology

variable {V W : Type*}

/-! ### 1. Closed Metric Balls and Asymptotic Density -/

/-- The closed metric ball $B_r[w] = \{v \in V \mid \mathrm{edist}(w, v) \le r\}$. -/
def closedBallSet (G : SimpleGraph V) (w : V) (r : ℕ) : Set V :=
  {v : V | G.edist w v ≤ r}

/-- Membership in `closedBallSet G w r`. -/
@[simp]
theorem mem_closedBallSet {G : SimpleGraph V} {w v : V} {r : ℕ} :
    v ∈ closedBallSet G w r ↔ G.edist w v ≤ r :=
  Iff.rfl

/-- Every vertex lies in its own closed ball of any radius. -/
theorem self_mem_closedBallSet (G : SimpleGraph V) (w : V) (r : ℕ) :
    w ∈ closedBallSet G w r := by
  simp [closedBallSet]

/-- Closed balls are monotone in the radius. -/
theorem closedBallSet_mono (G : SimpleGraph V) (w : V) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    closedBallSet G w r₁ ⊆ closedBallSet G w r₂ :=
  fun _ hv ↦ mem_closedBallSet.mpr ((mem_closedBallSet.mp hv).trans (Nat.cast_le.mpr h))

/-- Radius-$0$ closed ball is a singleton. -/
@[simp]
theorem closedBallSet_zero (G : SimpleGraph V) (w : V) : closedBallSet G w 0 = {w} := by
  ext v
  simp [closedBallSet, SimpleGraph.edist_eq_zero_iff]

/-- Radius-$1$ closed ball equals the closed neighborhood. -/
@[simp]
theorem closedBallSet_one (G : SimpleGraph V) (w : V) :
    closedBallSet G w 1 = closedNeighborSet G w := by
  ext v
  rw [mem_closedBallSet, Nat.cast_one, SimpleGraph.edist_le_one_iff_adj_or_eq,
    mem_closedNeighborSet, or_comm, eq_comm]

/-- On a connected graph, `v ∈ closedBallSet G w r` iff `G.dist w v ≤ r`. -/
theorem mem_closedBallSet_iff_dist_le {G : SimpleGraph V} (hconn : G.Connected)
    (w v : V) (r : ℕ) : v ∈ closedBallSet G w r ↔ G.dist w v ≤ r := by
  rw [mem_closedBallSet, ← (hconn w v).coe_dist_eq_edist, Nat.cast_le]

/-- Triangle inclusion for closed balls: `B_r[u] ⊆ B_{r + d}[w]` when `edist w u ≤ d`. -/
theorem closedBallSet_subset_add {G : SimpleGraph V} {w u : V} {r d : ℕ}
    (h : G.edist w u ≤ d) : closedBallSet G u r ⊆ closedBallSet G w (r + d) := fun v hv ↦ by
  rw [mem_closedBallSet] at hv ⊢
  calc G.edist w v ≤ G.edist w u + G.edist u v := G.edist_triangle
    _ ≤ (d : ℕ∞) + (r : ℕ∞) := add_le_add h hv
    _ = ((r + d : ℕ) : ℕ∞) := by rw [Nat.cast_add, add_comm]

/-- On a bounded-degree graph, every closed metric ball is finite. -/
theorem finite_closedBallSet_of_degree_le {G : SimpleGraph V} {Δ : ℕ}
    (hΔ : ∀ v : V, (G.neighborSet v).encard ≤ Δ) (w : V) :
    ∀ r : ℕ, (closedBallSet G w r).Finite
  | 0 => by rw [closedBallSet_zero]; exact Set.finite_singleton w
  | r + 1 => by
    have ih := finite_closedBallSet_of_degree_le hΔ w r
    have hsub : closedBallSet G w (r + 1) ⊆
        closedBallSet G w r ∪ ⋃ u ∈ closedBallSet G w r, G.neighborSet u := by
      intro v hv
      rw [mem_closedBallSet] at hv
      by_cases hr : G.edist w v ≤ r
      · exact Or.inl hr
      · right
        have hlt : G.edist w v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hv
        obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hlt
        have hle_len : p.length ≤ r + 1 := by
          have : (p.length : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := by simpa [hp] using hv
          exact Nat.cast_le.mp this
        cases hq : p.reverse with
        | nil => exact absurd (by simp) hr
        | @cons _ u _ hadj tail =>
          have hlen_tail : tail.length + 1 = p.length := by
            have := congrArg SimpleGraph.Walk.length hq
            simpa using this.symm
          have hed_u : G.edist w u ≤ r := by
            have hw : G.edist w u ≤ (tail.reverse.length : ℕ∞) := SimpleGraph.edist_le _
            have hlen_le : tail.reverse.length ≤ r := by
              rw [SimpleGraph.Walk.length_reverse]; omega
            exact hw.trans (Nat.cast_le.mpr hlen_le)
          exact Set.mem_biUnion hed_u hadj.symm
    refine (ih.union (ih.biUnion fun u _ ↦ ?_)).subset hsub
    exact Set.finite_of_encard_le_coe (hΔ u)

/-- The finite-ball density ratio `|S ∩ B_r[w]| / |B_r[w]|`. -/
@[expose]
noncomputable def ballDensityRatio (G : SimpleGraph V) (S : Set V) (w : V) (r : ℕ) : ℝ :=
  ((S ∩ closedBallSet G w r).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ)

/-- Ratio formula for `ballDensityRatio`. -/
theorem ballDensityRatio_eq_div (G : SimpleGraph V) (S : Set V) (w : V) (r : ℕ) :
    ballDensityRatio G S w r =
      ((S ∩ closedBallSet G w r).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ) :=
  rfl

/-- Every finite-ball density ratio is nonnegative. -/
theorem ballDensityRatio_nonneg (G : SimpleGraph V) (S : Set V) (w : V) (r : ℕ) :
    0 ≤ ballDensityRatio G S w r := by
  unfold ballDensityRatio
  positivity

/-- Every finite-ball density ratio is at most `1`. -/
theorem ballDensityRatio_le_one (G : SimpleGraph V) (S : Set V) (w : V) (r : ℕ) :
    ballDensityRatio G S w r ≤ 1 := by
  unfold ballDensityRatio
  by_cases hfin : (closedBallSet G w r).Finite
  · exact div_le_one_of_le₀
      (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_right hfin)) (Nat.cast_nonneg _)
  · simp [Set.Infinite.ncard hfin]

/-- `ballDensityRatio G S w` is bounded above along `atTop`. -/
theorem isBoundedUnder_ballDensityRatio (G : SimpleGraph V) (S : Set V) (w : V) :
    IsBoundedUnder (· ≤ ·) atTop (ballDensityRatio G S w) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall (ballDensityRatio_le_one G S w))⟩

/-- `ballDensityRatio G S w` is cobounded under `(· ≤ ·)` along `atTop`. -/
theorem isCoboundedUnder_ballDensityRatio (G : SimpleGraph V) (S : Set V) (w : V) :
    IsCoboundedUnder (· ≤ ·) atTop (ballDensityRatio G S w) :=
  ⟨0, fun _ ha ↦ let ⟨r, hr⟩ := (eventually_map.mp ha).exists
    (ballDensityRatio_nonneg G S w r).trans hr⟩

/-- The **vertex density** $\limsup_{r \to \infty} |S \cap B_r[w]| / |B_r[w]|$ at `w`. -/
@[expose]
noncomputable def vertexDensity (G : SimpleGraph V) (S : Set V) (w : V) : ℝ :=
  limsup (ballDensityRatio G S w) atTop

/-- `limsup` characterization of `vertexDensity`. -/
theorem vertexDensity_eq_limsup (G : SimpleGraph V) (S : Set V) (w : V) :
    vertexDensity G S w = limsup (ballDensityRatio G S w) atTop :=
  rfl

/-- Vertex density is nonnegative. -/
theorem vertexDensity_nonneg (G : SimpleGraph V) (S : Set V) (w : V) :
    0 ≤ vertexDensity G S w :=
  le_limsup_of_frequently_le
    (Eventually.of_forall (ballDensityRatio_nonneg G S w)).frequently
    (isBoundedUnder_ballDensityRatio G S w)

/-- Vertex density is at most `1`. -/
theorem vertexDensity_le_one (G : SimpleGraph V) (S : Set V) (w : V) :
    vertexDensity G S w ≤ 1 :=
  limsup_le_of_le (isCoboundedUnder_ballDensityRatio G S w)
    (Eventually.of_forall (ballDensityRatio_le_one G S w))

/-- The **code density** $\inf_{w \in V} \mathrm{d}_w(S)$ of `S` in `G`. -/
@[expose]
noncomputable def codeDensity (G : SimpleGraph V) (S : Set V) : ℝ :=
  sInf (Set.range (vertexDensity G S))

/-- `sInf` characterization of `codeDensity`. -/
theorem codeDensity_eq_sInf (G : SimpleGraph V) (S : Set V) :
    codeDensity G S = sInf (Set.range (vertexDensity G S)) :=
  rfl

/-- Code density is nonnegative. -/
theorem codeDensity_nonneg (G : SimpleGraph V) (S : Set V) : 0 ≤ codeDensity G S :=
  Real.sInf_nonneg fun _ ⟨w, hw⟩ ↦ hw ▸ vertexDensity_nonneg G S w

/-- Code density is bounded above by the vertex density at any vertex. -/
theorem codeDensity_le_vertexDensity (G : SimpleGraph V) (S : Set V) (w : V) :
    codeDensity G S ≤ vertexDensity G S w :=
  csInf_le ⟨0, fun _ ⟨u, hu⟩ ↦ hu ▸ vertexDensity_nonneg G S u⟩ ⟨w, rfl⟩

/-- On a nonempty vertex set, `codeDensity G S ≤ 1`. -/
theorem codeDensity_le_one [Nonempty V] (G : SimpleGraph V) (S : Set V) :
    codeDensity G S ≤ 1 :=
  let ⟨w⟩ := ‹Nonempty V›
  (codeDensity_le_vertexDensity G S w).trans (vertexDensity_le_one G S w)

/-- The **minimum redundant identifying-code density** $\mathrm{RED:IC\%}(G)$. -/
@[expose]
noncomputable def minRedIcDensity (G : SimpleGraph V) : ℝ :=
  sInf (codeDensity G '' {S : Set V | IsRedundantIdentifyingCode G S})

/-- Every redundant identifying code upper-bounds `minRedIcDensity G`. -/
theorem minRedIcDensity_le_of_isRedIC {G : SimpleGraph V} {S : Set V}
    (hS : IsRedundantIdentifyingCode G S) : minRedIcDensity G ≤ codeDensity G S :=
  csInf_le ⟨0, fun _ ⟨T, _, hT⟩ ↦ hT ▸ codeDensity_nonneg G T⟩ ⟨S, hS, rfl⟩

/-- A uniform lower bound on all redundant identifying codes lower-bounds `minRedIcDensity G`. -/
theorem le_minRedIcDensity_of_forall {G : SimpleGraph V} (h : HasRedundantIdentifyingCode G)
    {q : ℝ} (hle : ∀ S : Set V, IsRedundantIdentifyingCode G S → q ≤ codeDensity G S) :
    q ≤ minRedIcDensity G := by
  have hS₀ : IsRedundantIdentifyingCode G Set.univ := hasRedundantIdentifyingCode_iff_univ.mp h
  exact le_csInf ⟨codeDensity G Set.univ, Set.univ, hS₀, rfl⟩ fun _ ⟨S, hS, hEq⟩ ↦ hEq ▸ hle S hS

/-- On a finite connected graph, `vertexDensity G S w = |S| / |V|`. -/
theorem vertexDensity_of_finite [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (S : Set V) (w : V) :
    vertexDensity G S w = (S.ncard : ℝ) / ((Set.univ : Set V).ncard : ℝ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let M := Finset.univ.sup fun v : V ↦ G.dist w v
  have hev : ∀ᶠ r in atTop,
      ballDensityRatio G S w r = (S.ncard : ℝ) / ((Set.univ : Set V).ncard : ℝ) := by
    rw [eventually_atTop]
    refine ⟨M, fun r hr ↦ ?_⟩
    have hball : closedBallSet G w r = Set.univ := by
      ext v
      simp only [Set.mem_univ, iff_true, mem_closedBallSet_iff_dist_le hconn]
      exact (Finset.le_sup (f := fun v : V ↦ G.dist w v) (Finset.mem_univ v)).trans hr
    simp [ballDensityRatio, hball]
  exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limsup_eq

/-- On a finite connected graph, `codeDensity G S = |S| / |V|`. -/
theorem codeDensity_of_finite [Finite V] {G : SimpleGraph V} (hconn : G.Connected) (S : Set V) :
    codeDensity G S = (S.ncard : ℝ) / ((Set.univ : Set V).ncard : ℝ) := by
  obtain ⟨w₀⟩ := hconn.nonempty
  have : Nonempty V := ⟨w₀⟩
  unfold codeDensity
  have hrange : Set.range (vertexDensity G S) =
      {(S.ncard : ℝ) / ((Set.univ : Set V).ncard : ℝ)} := by
    ext x
    simp [vertexDensity_of_finite hconn, eq_comm]
  rw [hrange, csInf_singleton]

/-- On a finite connected graph admitting a RED:IC, `minRedIcDensity G = RED:IC(G) / |V|`. -/
theorem minRedIcDensity_of_finite [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (h : HasRedundantIdentifyingCode G) :
    minRedIcDensity G = (redIcNum G : ℝ) / (Fintype.card V : ℝ) := by
  classical
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have := hconn.nonempty
    exact Nat.cast_pos.mpr Fintype.card_pos
  have huniv : ((Set.univ : Set V).ncard : ℝ) = (Fintype.card V : ℝ) := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := exists_isRedIC_card_eq_redIcNum h
    have hle := minRedIcDensity_le_of_isRedIC hS
    rw [codeDensity_of_finite hconn, Set.ncard_coe_finset, hcard, huniv] at hle
    exact hle
  · refine le_minRedIcDensity_of_forall h fun S hS ↦ ?_
    rw [codeDensity_of_finite hconn, huniv]
    have hSfin : IsRedundantIdentifyingCode G (S.toFinset : Set V) := by simpa using hS
    have hcard : redIcNum G ≤ S.ncard := by
      rw [Set.ncard_eq_toFinset_card' S]
      exact redIcNum_le_of_isRedIC hSfin
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard) hpos.le

/-! ### 2. Slow Growth, Basepoint Invariance, and Discharging -/

/-- A simple graph `G` has **slow growth** if it is connected and for some basepoint `s`,
$|B_{r+1}[s]| / |B_r[s]| \to 1$ as $r \to \infty$. -/
@[expose]
def HasSlowGrowth (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ∃ s : V,
    Tendsto
      (fun r : ℕ ↦ ((closedBallSet G s (r + 1)).ncard : ℝ) / ((closedBallSet G s r).ncard : ℝ))
      atTop (𝓝 1)

/-- Slow-growth graphs are connected. -/
theorem HasSlowGrowth.connected {G : SimpleGraph V} (h : HasSlowGrowth G) : G.Connected := h.1

/-- On a slow-growth graph, every closed ball is finite and nonempty. -/
theorem HasSlowGrowth.finite_closedBallSet {G : SimpleGraph V} (h : HasSlowGrowth G)
    (w : V) (r : ℕ) : (closedBallSet G w r).Finite := by
  obtain ⟨hconn, s, htend⟩ := h
  have hev : ∀ᶠ n in atTop,
      (0 : ℝ) < ((closedBallSet G s (n + 1)).ncard : ℝ) / ((closedBallSet G s n).ncard : ℝ) :=
    htend.eventually (lt_mem_nhds zero_lt_one)
  rw [eventually_atTop] at hev
  obtain ⟨r₀, hr₀⟩ := hev
  let R := max r₀ (r + G.dist s w)
  have hpos := hr₀ R (le_max_left _ _)
  have hne : (closedBallSet G s R).ncard ≠ 0 := fun hz ↦ by simp [hz] at hpos
  have hfinR : (closedBallSet G s R).Finite := by
    by_contra hinf
    exact hne (Set.Infinite.ncard hinf)
  refine hfinR.subset ?_
  have hsub := closedBallSet_subset_add (G := G) (w := s) (u := w) (r := r) (d := G.dist s w)
    (by rw [(hconn s w).coe_dist_eq_edist])
  exact hsub.trans (closedBallSet_mono G s (le_max_right _ _))

/-- On a slow-growth graph, every closed ball has positive `ncard`. -/
theorem HasSlowGrowth.ncard_closedBallSet_pos {G : SimpleGraph V} (h : HasSlowGrowth G)
    (w : V) (r : ℕ) : 0 < (closedBallSet G w r).ncard :=
  Set.ncard_pos (h.finite_closedBallSet w r) |>.mpr ⟨w, self_mem_closedBallSet G w r⟩

/-- Slow-growth ball-ratio limit at the witness basepoint shifted by any `t : ℕ`. -/
private theorem hasSlowGrowth_base_add_nat {G : SimpleGraph V} (h : HasSlowGrowth G)
    {s : V} (hs : Tendsto (fun r : ℕ ↦
      ((closedBallSet G s (r + 1)).ncard : ℝ) / ((closedBallSet G s r).ncard : ℝ))
      atTop (𝓝 1)) :
    ∀ t : ℕ, Tendsto (fun r : ℕ ↦
      ((closedBallSet G s (r + t)).ncard : ℝ) / ((closedBallSet G s r).ncard : ℝ))
      atTop (𝓝 1)
  | 0 => by
    refine tendsto_const_nhds.congr fun r ↦ ?_
    have hpos : ((closedBallSet G s r).ncard : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (h.ncard_closedBallSet_pos s r).ne'
    simp [div_self hpos]
  | t + 1 => by
    have ih := hasSlowGrowth_base_add_nat h hs t
    have hshift : Tendsto (fun r : ℕ ↦
        ((closedBallSet G s ((r + t) + 1)).ncard : ℝ) /
          ((closedBallSet G s (r + t)).ncard : ℝ)) atTop (𝓝 1) :=
      hs.comp (tendsto_add_atTop_nat t)
    have hmul := hshift.mul ih
    rw [one_mul] at hmul
    refine hmul.congr fun r ↦ ?_
    have hpos : ((closedBallSet G s (r + t)).ncard : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (h.ncard_closedBallSet_pos s (r + t)).ne'
    rw [div_mul_div_cancel₀ hpos, add_assoc]

/-- On a slow-growth graph, `|B_{r + t}[w]| / |B_r[w]| → 1` at EVERY vertex `w` and shift `t`. -/
theorem HasSlowGrowth.tendsto_closedBallSet_add_nat {G : SimpleGraph V} (h : HasSlowGrowth G)
    (w : V) (t : ℕ) :
    Tendsto
      (fun r : ℕ ↦ ((closedBallSet G w (r + t)).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ))
      atTop (𝓝 1) := by
  have ⟨hconn, s, hs⟩ := h
  let d := G.dist s w
  have h1 : ∀ r : ℕ, (1 : ℝ) ≤
      ((closedBallSet G w (r + t)).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ) := fun r ↦ by
    have hpos : (0 : ℝ) < ((closedBallSet G w r).ncard : ℝ) :=
      Nat.cast_pos.mpr (h.ncard_closedBallSet_pos w r)
    rw [one_le_div hpos]
    exact Nat.cast_le.mpr (Set.ncard_le_ncard (closedBallSet_mono G w (Nat.le_add_right r t))
      (h.finite_closedBallSet w (r + t)))
  have h2 : ∀ᶠ r in atTop,
      ((closedBallSet G w (r + t)).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ) ≤
        ((closedBallSet G s ((r - d) + (t + 2 * d))).ncard : ℝ) /
          ((closedBallSet G s (r - d)).ncard : ℝ) := by
    rw [eventually_atTop]
    refine ⟨d, fun r hr ↦ ?_⟩
    have hnum_sub : closedBallSet G w (r + t) ⊆ closedBallSet G s ((r - d) + (t + 2 * d)) := by
      have hsub := closedBallSet_subset_add (G := G) (w := s) (u := w) (r := r + t) (d := d)
        (by rw [← (hconn s w).coe_dist_eq_edist])
      refine hsub.trans (closedBallSet_mono G s (by omega))
    have hden_sub : closedBallSet G s (r - d) ⊆ closedBallSet G w r := by
      have hsub := closedBallSet_subset_add (G := G) (w := w) (u := s) (r := r - d) (d := d)
        (by rw [← (hconn w s).coe_dist_eq_edist, SimpleGraph.dist_comm])
      refine hsub.trans (closedBallSet_mono G w (by omega))
    have hpos_s : (0 : ℝ) < ((closedBallSet G s (r - d)).ncard : ℝ) :=
      Nat.cast_pos.mpr (h.ncard_closedBallSet_pos s (r - d))
    have hnum_le : ((closedBallSet G w (r + t)).ncard : ℝ) ≤
        ((closedBallSet G s ((r - d) + (t + 2 * d))).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hnum_sub (h.finite_closedBallSet s _))
    have hden_le : ((closedBallSet G s (r - d)).ncard : ℝ) ≤
        ((closedBallSet G w r).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hden_sub (h.finite_closedBallSet w r))
    exact div_le_div₀ (Nat.cast_nonneg _) hnum_le hpos_s hden_le
  have htend_hi : Tendsto (fun r : ℕ ↦
      ((closedBallSet G s ((r - d) + (t + 2 * d))).ncard : ℝ) /
        ((closedBallSet G s (r - d)).ncard : ℝ)) atTop (𝓝 1) :=
    (hasSlowGrowth_base_add_nat h hs (t + 2 * d)).comp (tendsto_sub_atTop_nat d)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_hi
    (Eventually.of_forall h1) h2

/-- On a slow-growth graph, `|B_{r - d}[w]| / |B_r[w]| → 1`. -/
theorem HasSlowGrowth.tendsto_closedBallSet_sub_nat {G : SimpleGraph V} (h : HasSlowGrowth G)
    (w : V) (d : ℕ) :
    Tendsto
      (fun r : ℕ ↦ ((closedBallSet G w (r - d)).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ))
      atTop (𝓝 1) := by
  have hinv :=
    ((h.tendsto_closedBallSet_add_nat w d).comp (tendsto_sub_atTop_nat d)).inv₀ one_ne_zero
  rw [inv_one] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop d] with r hr
  simp [Nat.sub_add_cancel hr, inv_div]

/-- Basepoint invariance of `vertexDensity` on slow-growth graphs. -/
theorem HasSlowGrowth.vertexDensity_eq {G : SimpleGraph V} (h : HasSlowGrowth G)
    (S : Set V) (u v : V) : vertexDensity G S u = vertexDensity G S v := by
  have hle : ∀ a b : V, vertexDensity G S a ≤ vertexDensity G S b := fun a b ↦ by
    let d := G.dist b a
    have hbound : ∀ r : ℕ, ballDensityRatio G S a r ≤
        ballDensityRatio G S b (r + d) *
          (((closedBallSet G b (r + d)).ncard : ℝ) / ((closedBallSet G a r).ncard : ℝ)) := by
      intro r
      unfold ballDensityRatio
      have hsub : closedBallSet G a r ⊆ closedBallSet G b (r + d) :=
        closedBallSet_subset_add (by rw [← (h.connected b a).coe_dist_eq_edist])
      have hpos_b : ((closedBallSet G b (r + d)).ncard : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (h.ncard_closedBallSet_pos b (r + d)).ne'
      rw [div_mul_div_cancel₀ hpos_b]
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.inter_subset_inter_right S hsub)
          ((h.finite_closedBallSet b (r + d)).subset Set.inter_subset_right)))
        (Nat.cast_nonneg _)
    have hratio : Tendsto (fun r : ℕ ↦
        ((closedBallSet G b (r + d)).ncard : ℝ) / ((closedBallSet G a r).ncard : ℝ))
        atTop (𝓝 1) := by
      have h1 : ∀ r : ℕ, (1 : ℝ) ≤
          ((closedBallSet G b (r + d)).ncard : ℝ) / ((closedBallSet G a r).ncard : ℝ) := by
        intro r
        have hpos_a : (0 : ℝ) < ((closedBallSet G a r).ncard : ℝ) :=
          Nat.cast_pos.mpr (h.ncard_closedBallSet_pos a r)
        rw [one_le_div hpos_a]
        have hsub : closedBallSet G a r ⊆ closedBallSet G b (r + d) :=
          closedBallSet_subset_add (by rw [← (h.connected b a).coe_dist_eq_edist])
        exact Nat.cast_le.mpr (Set.ncard_le_ncard hsub (h.finite_closedBallSet b (r + d)))
      have h2 : ∀ r : ℕ,
          ((closedBallSet G b (r + d)).ncard : ℝ) / ((closedBallSet G a r).ncard : ℝ) ≤
            ((closedBallSet G a (r + 2 * d)).ncard : ℝ) / ((closedBallSet G a r).ncard : ℝ) := by
        intro r
        have hsub : closedBallSet G b (r + d) ⊆ closedBallSet G a (r + 2 * d) := by
          have hs := closedBallSet_subset_add (G := G) (w := a) (u := b) (r := r + d) (d := d)
            (by rw [← (h.connected a b).coe_dist_eq_edist, SimpleGraph.dist_comm])
          exact hs.trans (closedBallSet_mono G a (by omega))
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (Set.ncard_le_ncard hsub (h.finite_closedBallSet a _)))
          (Nat.cast_nonneg _)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h.tendsto_closedBallSet_add_nat a (2 * d)) h1 h2
    have hlim_shift : limsup (fun r ↦ ballDensityRatio G S b (r + d)) atTop =
        vertexDensity G S b := by
      unfold vertexDensity
      exact limsup_nat_add (ballDensityRatio G S b) d
    have hlim_le : vertexDensity G S a ≤
        limsup (fun r ↦ ballDensityRatio G S b (r + d) *
          (((closedBallSet G b (r + d)).ncard : ℝ) / ((closedBallSet G a r).ncard : ℝ)))
          atTop := by
      refine limsup_le_limsup (Eventually.of_forall hbound)
        (isCoboundedUnder_ballDensityRatio G S a) ?_
      have hev_le : ∀ᶠ r in atTop,
          ballDensityRatio G S b (r + d) *
            (((closedBallSet G b (r + d)).ncard : ℝ) / ((closedBallSet G a r).ncard : ℝ)) ≤ 2 := by
        filter_upwards [hratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with r hr
        have h0 := ballDensityRatio_nonneg G S b (r + d)
        have hle1 := ballDensityRatio_le_one G S b (r + d)
        nlinarith
      exact ⟨2, eventually_map.mpr hev_le⟩
    have hmul_le : limsup (fun r ↦ ballDensityRatio G S b (r + d) *
        (((closedBallSet G b (r + d)).ncard : ℝ) / ((closedBallSet G a r).ncard : ℝ))) atTop ≤
        vertexDensity G S b := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev : ∀ᶠ r in atTop,
          ballDensityRatio G S b (r + d) *
            (((closedBallSet G b (r + d)).ncard : ℝ) / ((closedBallSet G a r).ncard : ℝ)) ≤
          ballDensityRatio G S b (r + d) + ε := by
        filter_upwards [hratio.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with r hr
        have h0 := ballDensityRatio_nonneg G S b (r + d)
        have hle1 := ballDensityRatio_le_one G S b (r + d)
        nlinarith
      have hcb : IsCoboundedUnder (· ≤ ·) atTop
          (fun r ↦ ballDensityRatio G S b (r + d) *
            (((closedBallSet G b (r + d)).ncard : ℝ) / ((closedBallSet G a r).ncard : ℝ))) :=
        ⟨0, fun _ ha ↦ let ⟨r, hr⟩ := (eventually_map.mp ha).exists
          (mul_nonneg (ballDensityRatio_nonneg G S b (r + d)) (by positivity)).trans hr⟩
      have hbd : IsBoundedUnder (· ≤ ·) atTop (fun r ↦ ballDensityRatio G S b (r + d) + ε) :=
        ⟨1 + ε, eventually_map.mpr (Eventually.of_forall fun r ↦ by
          linarith [ballDensityRatio_le_one G S b (r + d)])⟩
      have hbd0 : IsBoundedUnder (· ≤ ·) atTop (fun r ↦ ballDensityRatio G S b (r + d)) :=
        ⟨1, eventually_map.mpr (Eventually.of_forall fun r ↦ ballDensityRatio_le_one G S b (r + d))⟩
      have hcb0 : IsCoboundedUnder (· ≤ ·) atTop (fun r ↦ ballDensityRatio G S b (r + d)) :=
        ⟨0, fun _ ha ↦ let ⟨r, hr⟩ := (eventually_map.mp ha).exists
          (ballDensityRatio_nonneg G S b (r + d)).trans hr⟩
      calc limsup (fun r ↦ ballDensityRatio G S b (r + d) *
              (((closedBallSet G b (r + d)).ncard : ℝ) / ((closedBallSet G a r).ncard : ℝ)))
              atTop
          ≤ limsup (fun r ↦ ballDensityRatio G S b (r + d) + ε) atTop :=
            limsup_le_limsup hev hcb hbd
        _ = limsup (fun r ↦ ballDensityRatio G S b (r + d)) atTop + ε := by
            rw [limsup_add_const]
            · exact hbd0
            · exact hcb0
        _ = vertexDensity G S b + ε := by rw [hlim_shift]
    exact hlim_le.trans hmul_le
  exact le_antisymm (hle u v) (hle v u)

/-- On a slow-growth graph, `codeDensity G S` equals `vertexDensity G S w` at any vertex `w`. -/
theorem HasSlowGrowth.codeDensity_eq_vertexDensity {G : SimpleGraph V} (h : HasSlowGrowth G)
    (S : Set V) (w : V) : codeDensity G S = vertexDensity G S w := by
  have : Nonempty V := ⟨w⟩
  unfold codeDensity
  have hrange : Set.range (vertexDensity G S) = {vertexDensity G S w} := by
    ext x
    simp [h.vertexDensity_eq S _ w, eq_comm]
  rw [hrange, csInf_singleton]

private theorem dist_triangle_of_connected {G : SimpleGraph V} (hconn : G.Connected)
    (u v w : V) : G.dist u w ≤ G.dist u v + G.dist v w := by
  have h := G.edist_triangle (u := u) (v := v) (w := w)
  rw [← (hconn u w).coe_dist_eq_edist, ← (hconn u v).coe_dist_eq_edist,
    ← (hconn v w).coe_dist_eq_edist, ← Nat.cast_add] at h
  exact Nat.cast_le.mp h

/-- Core discharging bound on a slow-growth graph: if a finite-range bounded transfer `f` sends
charge between vertices at distance `≤ d`, and every vertex has final charge `≥ q` starting from
initial charge `c₀ > 0` on `S` and `0` outside `S`, then `q / c₀ ≤ codeDensity G S`. -/
theorem HasSlowGrowth.div_le_codeDensity_of_scaled_discharging {G : SimpleGraph V}
    (hsg : HasSlowGrowth G) {Δ : ℕ} (hΔ : ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {S : Set V} {c₀ : ℝ} (hc₀ : 0 < c₀) {f : V → V → ℝ} {d : ℕ}
    (hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0)
    {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ u v : V, |f u v| ≤ M)
    {q : ℝ}
    (hchg : ∀ v : V,
      q ≤ Set.indicator S (fun _ ↦ c₀) v +
        ∑ u ∈ (hsg.finite_closedBallSet v d).toFinset, (f u v - f v u)) :
    q / c₀ ≤ codeDensity G S := by
  classical
  obtain ⟨w⟩ := hsg.connected.nonempty
  rw [hsg.codeDensity_eq_vertexDensity S w]
  -- Bound ball-size growth inside each d-neighborhood
  have hball_bound : ∃ K : ℕ, ∀ v : V, (closedBallSet G v d).ncard ≤ K := by
    refine ⟨(Δ + 1) ^ d, fun v ↦ ?_⟩
    clear hchg hM hf_bdd hf_dist hc₀ q c₀ M f S w
    induction d with
    | zero =>
      rw [closedBallSet_zero, Set.ncard_singleton, pow_zero]
    | succ k ih =>
      have hsub : closedBallSet G v (k + 1) ⊆
          ⋃ u ∈ closedBallSet G v k, closedNeighborSet G u := by
        intro x hx
        rw [mem_closedBallSet_iff_dist_le hsg.connected] at hx
        by_cases hk : G.dist v x ≤ k
        · exact Set.mem_biUnion ((mem_closedBallSet_iff_dist_le hsg.connected v x k).mpr hk)
            (self_mem_closedNeighborSet G x)
        · have hpos : 0 < G.dist v x := by omega
          obtain ⟨p, hp⟩ := (hsg.connected v x).exists_walk_length_eq_dist
          cases hq : p.reverse with
          | nil =>
            have h0 : p.length = 0 := by
              have := congrArg SimpleGraph.Walk.length hq
              simpa using this
            omega
          | @cons _ u _ hadj tail =>
            have hlen_tail : tail.length + 1 = G.dist v x := by
              have := congrArg SimpleGraph.Walk.length hq
              simpa [hp] using this.symm
            have hdu : G.dist v u ≤ k := by
              have hd := SimpleGraph.dist_le tail.reverse
              rw [SimpleGraph.Walk.length_reverse] at hd
              omega
            exact Set.mem_biUnion ((mem_closedBallSet_iff_dist_le hsg.connected v u k).mpr hdu)
              (mem_closedNeighborSet.mpr (Or.inr hadj.symm))
      have hfin_k := hsg.finite_closedBallSet v k
      have hfin_nb : ∀ u : V, (closedNeighborSet G u).Finite := fun u ↦ by
        rw [← closedBallSet_one]; exact hsg.finite_closedBallSet u 1
      have hcard_nb : ∀ u : V, (closedNeighborSet G u).ncard ≤ Δ + 1 := fun u ↦ by
        have henc : (closedNeighborSet G u).encard ≤ ((Δ + 1 : ℕ) : ℕ∞) := by
          rw [encard_closedNeighborSet, Nat.cast_add, Nat.cast_one]
          exact add_le_add_left (hΔ u) 1
        rw [← (hfin_nb u).cast_ncard_eq] at henc
        exact Nat.cast_le.mp henc
      have hbi : (⋃ u ∈ closedBallSet G v k, closedNeighborSet G u).ncard ≤
          (closedBallSet G v k).ncard * (Δ + 1) := by
        let F := hfin_k.toFinset
        have hEq : (⋃ u ∈ closedBallSet G v k, closedNeighborSet G u) =
            ((F.biUnion fun u ↦ (hfin_nb u).toFinset : Finset V) : Set V) := by
          ext x
          simp [F]
        rw [hEq, Set.ncard_coe_finset]
        calc (F.biUnion fun u ↦ (hfin_nb u).toFinset).card
            ≤ ∑ u ∈ F, (hfin_nb u).toFinset.card := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ F, (Δ + 1) := by
              refine Finset.sum_le_sum fun u _ ↦ ?_
              rw [← Set.ncard_eq_toFinset_card _ (hfin_nb u)]
              exact hcard_nb u
          _ = F.card * (Δ + 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ = (closedBallSet G v k).ncard * (Δ + 1) := by
              rw [← Set.ncard_eq_toFinset_card _ hfin_k]
      have hfin_uni : (⋃ u ∈ closedBallSet G v k, closedNeighborSet G u).Finite :=
        hfin_k.biUnion fun u _ ↦ hfin_nb u
      calc (closedBallSet G v (k + 1)).ncard
          ≤ (⋃ u ∈ closedBallSet G v k, closedNeighborSet G u).ncard :=
            Set.ncard_le_ncard hsub hfin_uni
        _ ≤ (closedBallSet G v k).ncard * (Δ + 1) := hbi
        _ ≤ (Δ + 1) ^ k * (Δ + 1) := Nat.mul_le_mul_right _ ih
        _ = (Δ + 1) ^ (k + 1) := by rw [pow_succ]
  obtain ⟨K, hK⟩ := hball_bound
  -- For each radius r ≥ d, sum final charges over B_r[w]: internal transfers cancel!
  have hmain : ∀ r : ℕ, d ≤ r →
      (q / c₀) * (((closedBallSet G w r).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ)) -
        (2 * (K : ℝ) * M / c₀) *
          (1 - ((closedBallSet G w (r - d)).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ)) ≤
        ballDensityRatio G S w r := by
    intro r hr
    let Br := (hsg.finite_closedBallSet w r).toFinset
    let Bin := (hsg.finite_closedBallSet w (r - d)).toFinset
    have hBin_sub : Bin ⊆ Br := fun x hx ↦ by
      rw [Set.Finite.mem_toFinset] at hx ⊢
      exact closedBallSet_mono G w (Nat.sub_le r d) hx
    have hsum_q : (Br.card : ℝ) * q ≤
        ∑ v ∈ Br, (Set.indicator S (fun _ ↦ c₀) v +
          ∑ u ∈ (hsg.finite_closedBallSet v d).toFinset, (f u v - f v u)) := by
      calc (Br.card : ℝ) * q = ∑ _v ∈ Br, q := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun v _ ↦ hchg v
    -- Rewrite the double sum over B_{r+d}[w] so internal (Br × Br) transfers cancel!
    let Bout := (hsg.finite_closedBallSet w (r + d)).toFinset
    have hBr_sub_Bout : Br ⊆ Bout := fun x hx ↦ by
      rw [Set.Finite.mem_toFinset] at hx ⊢
      exact closedBallSet_mono G w (Nat.le_add_right r d) hx
    have hinner_eq : ∀ v ∈ Br,
        ∑ u ∈ (hsg.finite_closedBallSet v d).toFinset, (f u v - f v u) =
          ∑ u ∈ Bout, (f u v - f v u) := fun v hv ↦ by
      have hsub : (hsg.finite_closedBallSet v d).toFinset ⊆ Bout := fun u hu ↦ by
        rw [Set.Finite.mem_toFinset] at hv hu ⊢
        have htri := closedBallSet_subset_add (G := G) (w := w) (u := v) (r := d) (d := r) hv
        have := htri hu
        simpa [add_comm] using this
      refine Finset.sum_subset hsub fun u _ hu_not ↦ ?_
      rw [Set.Finite.mem_toFinset, mem_closedBallSet_iff_dist_le hsg.connected, not_le] at hu_not
      have h1 : f u v = 0 := hf_dist u v (by rwa [SimpleGraph.dist_comm])
      have h2 : f v u = 0 := hf_dist v u hu_not
      simp [h1, h2]
    have hsplit : ∑ v ∈ Br, ∑ u ∈ Bout, (f u v - f v u) =
        ∑ v ∈ Br, ∑ u ∈ Bout \ Br, (f u v - f v u) := by
      have hpart : ∀ v ∈ Br, ∑ u ∈ Bout, (f u v - f v u) =
          (∑ u ∈ Br, (f u v - f v u)) + ∑ u ∈ Bout \ Br, (f u v - f v u) := fun v _ ↦ by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBr_sub_Bout]
      rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib]
      have hcancel : ∑ v ∈ Br, ∑ u ∈ Br, (f u v - f v u) = 0 := by
        simp_rw [Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
        exact sub_self _
      rw [hcancel, zero_add]
    have hzero_in : ∀ v ∈ Bin, ∑ u ∈ Bout \ Br, (f u v - f v u) = 0 := fun v hv ↦ by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hv_in : G.dist w v ≤ r - d :=
        (mem_closedBallSet_iff_dist_le hsg.connected w v (r - d)).mp
          ((Set.Finite.mem_toFinset _).mp hv)
      have hu_out : r < G.dist w u := by
        have hnot := (Finset.mem_sdiff.mp hu).2
        rw [Set.Finite.mem_toFinset, mem_closedBallSet_iff_dist_le hsg.connected, not_le] at hnot
        exact hnot
      have htri : G.dist w u ≤ G.dist w v + G.dist v u :=
        dist_triangle_of_connected hsg.connected w v u
      have hgt : d < G.dist v u := by omega
      have h1 : f u v = 0 := hf_dist u v (by rwa [SimpleGraph.dist_comm])
      have h2 : f v u = 0 := hf_dist v u hgt
      simp [h1, h2]
    have hbdry_le : ∑ v ∈ Br, ∑ u ∈ Bout \ Br, (f u v - f v u) ≤
        ((Br \ Bin).card : ℝ) * (2 * (K : ℝ) * M) := by
      have hsub_sum : ∑ v ∈ Br, ∑ u ∈ Bout \ Br, (f u v - f v u) =
          ∑ v ∈ Br \ Bin, ∑ u ∈ Bout \ Br, (f u v - f v u) := by
        have h1 := Finset.sum_sdiff hBin_sub (f := fun v ↦ ∑ u ∈ Bout \ Br, (f u v - f v u))
        rw [Finset.sum_eq_zero hzero_in, add_zero] at h1
        exact h1.symm
      rw [hsub_sum]
      calc ∑ v ∈ Br \ Bin, ∑ u ∈ Bout \ Br, (f u v - f v u)
          ≤ ∑ _v ∈ Br \ Bin, (2 * (K : ℝ) * M) := by
            refine Finset.sum_le_sum fun v _ ↦ ?_
            let Bv := (hsg.finite_closedBallSet v d).toFinset
            have hfilt : ∑ u ∈ Bout \ Br, (f u v - f v u) =
                ∑ u ∈ (Bout \ Br) ∩ Bv, (f u v - f v u) := by
              refine (Finset.sum_subset Finset.inter_subset_left fun u _ hunot ↦ ?_).symm
              have huBv : u ∉ Bv := fun hmem ↦ hunot (Finset.mem_inter.mpr ⟨‹_›, hmem⟩)
              rw [Set.Finite.mem_toFinset, mem_closedBallSet_iff_dist_le hsg.connected,
                not_le] at huBv
              simp [hf_dist u v (by rwa [SimpleGraph.dist_comm]), hf_dist v u huBv]
            rw [hfilt]
            calc ∑ u ∈ (Bout \ Br) ∩ Bv, (f u v - f v u)
                ≤ ∑ _u ∈ (Bout \ Br) ∩ Bv, (2 * M) := by
                  refine Finset.sum_le_sum fun u _ ↦ ?_
                  have h1 := (abs_le.mp (hf_bdd u v)).2
                  have h2 := (abs_le.mp (hf_bdd v u)).1
                  linarith
              _ = (((Bout \ Br) ∩ Bv).card : ℝ) * (2 * M) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (K : ℝ) * (2 * M) := by
                  have hleK : ((Bout \ Br) ∩ Bv).card ≤ K := by
                    calc ((Bout \ Br) ∩ Bv).card ≤ Bv.card :=
                          Finset.card_le_card Finset.inter_subset_right
                      _ = (closedBallSet G v d).ncard :=
                          (Set.ncard_eq_toFinset_card _ (hsg.finite_closedBallSet v d)).symm
                      _ ≤ K := hK v
                  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hleK) (by linarith)
              _ = 2 * (K : ℝ) * M := by ring
        _ = ((Br \ Bin).card : ℝ) * (2 * (K : ℝ) * M) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hind_sum : ∑ v ∈ Br, Set.indicator S (fun _ ↦ c₀) v =
        ((S ∩ closedBallSet G w r).ncard : ℝ) * c₀ := by
      have hfin_int : (S ∩ closedBallSet G w r).Finite :=
        (hsg.finite_closedBallSet w r).subset Set.inter_subset_right
      have hfilt : (Br.filter (· ∈ S)) = hfin_int.toFinset := by
        ext x
        simp [Br, and_comm]
      calc ∑ v ∈ Br, Set.indicator S (fun _ ↦ c₀) v
          = ∑ v ∈ Br.filter (· ∈ S), c₀ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              by_cases hv : v ∈ S <;> simp [hv]
        _ = ((hfin_int.toFinset).card : ℝ) * c₀ := by
              rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        _ = ((S ∩ closedBallSet G w r).ncard : ℝ) * c₀ := by
              rw [← Set.ncard_eq_toFinset_card _ hfin_int]
    have htotal : (Br.card : ℝ) * q ≤
        ((S ∩ closedBallSet G w r).ncard : ℝ) * c₀ +
          ((Br \ Bin).card : ℝ) * (2 * (K : ℝ) * M) := by
      have h1 : ∑ v ∈ Br, (Set.indicator S (fun _ ↦ c₀) v +
          ∑ u ∈ (hsg.finite_closedBallSet v d).toFinset, (f u v - f v u)) =
          ((S ∩ closedBallSet G w r).ncard : ℝ) * c₀ +
            ∑ v ∈ Br, ∑ u ∈ Bout \ Br, (f u v - f v u) := by
        rw [Finset.sum_add_distrib, hind_sum, Finset.sum_congr rfl hinner_eq, hsplit]
      linarith
    have hBr_card : (Br.card : ℝ) = ((closedBallSet G w r).ncard : ℝ) := by
      rw [← Set.ncard_eq_toFinset_card _ (hsg.finite_closedBallSet w r)]
    have hBin_card : (Bin.card : ℝ) = ((closedBallSet G w (r - d)).ncard : ℝ) := by
      rw [← Set.ncard_eq_toFinset_card _ (hsg.finite_closedBallSet w (r - d))]
    have hsdiff_card : ((Br \ Bin).card : ℝ) = (Br.card : ℝ) - (Bin.card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hBin_sub, Nat.cast_sub (Finset.card_le_card hBin_sub)]
    have hpos_r : (0 : ℝ) < ((closedBallSet G w r).ncard : ℝ) :=
      Nat.cast_pos.mpr (hsg.ncard_closedBallSet_pos w r)
    rw [hsdiff_card, hBr_card, hBin_card] at htotal
    unfold ballDensityRatio
    rw [div_self hpos_r.ne', mul_one]
    have hdiv := div_le_div_of_nonneg_right htotal (mul_pos hpos_r hc₀).le
    have hlhs : ((closedBallSet G w r).ncard : ℝ) * q /
        (((closedBallSet G w r).ncard : ℝ) * c₀) = q / c₀ :=
      mul_div_mul_left q c₀ hpos_r.ne'
    have hrhs : (((S ∩ closedBallSet G w r).ncard : ℝ) * c₀ +
        (((closedBallSet G w r).ncard : ℝ) - ((closedBallSet G w (r - d)).ncard : ℝ)) *
          (2 * (K : ℝ) * M)) / (((closedBallSet G w r).ncard : ℝ) * c₀) =
        ((S ∩ closedBallSet G w r).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ) +
        (2 * (K : ℝ) * M / c₀) *
          (1 - ((closedBallSet G w (r - d)).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ)) := by
      field_simp [hpos_r.ne', hc₀.ne']
    linarith
  have htend_lhs : Tendsto (fun r : ℕ ↦
      (q / c₀) * (((closedBallSet G w r).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ)) -
        (2 * (K : ℝ) * M / c₀) *
          (1 - ((closedBallSet G w (r - d)).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ)))
      atTop (𝓝 (q / c₀)) := by
    have h1 : Tendsto (fun r : ℕ ↦
        ((closedBallSet G w r).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr fun r ↦ ?_
      rw [div_self (Nat.cast_ne_zero.mpr (hsg.ncard_closedBallSet_pos w r).ne')]
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hsg.tendsto_closedBallSet_sub_nat w d)
    have htot := ((tendsto_const_nhds (x := q / c₀)).mul h1).sub
      ((tendsto_const_nhds (x := 2 * (K : ℝ) * M / c₀)).mul hsub)
    simpa using htot
  have hlim_le : q / c₀ ≤ limsup (ballDensityRatio G S w) atTop := by
    rw [← htend_lhs.limsup_eq]
    refine limsup_le_limsup (eventually_atTop.mpr ⟨d, hmain⟩) ?_
      (isBoundedUnder_ballDensityRatio G S w)
    exact htend_lhs.isCoboundedUnder_le
  exact hlim_le

/-- Exact density from a bounded-diameter tile partition on a slow-growth bounded-degree graph:
if `(T i)` partitions `V` into pairwise disjoint finite tiles of diameter `≤ d`, size `m ≥ 1`,
each containing `a` vertices of `S`, then `codeDensity G S = a / m`. -/
theorem HasSlowGrowth.codeDensity_eq_of_tile_partition {G : SimpleGraph V}
    (hsg : HasSlowGrowth G) {Δ : ℕ} (hΔ : ∀ v : V, (G.neighborSet v).encard ≤ Δ)
    {S : Set V} {I : Type*} {T : I → Set V}
    (hdisj : Pairwise (Function.onFun Disjoint T)) (hcov : (⋃ i, T i) = Set.univ)
    {d m a : ℕ} (hm : 1 ≤ m)
    (hdiam : ∀ i, ∀ u ∈ T i, ∀ v ∈ T i, G.dist u v ≤ d)
    (hcard : ∀ i, (T i).Finite ∧ (T i).ncard = m)
    (hinter : ∀ i, (S ∩ T i).ncard = a) :
    codeDensity G S = (a : ℝ) / (m : ℝ) := by
  classical
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let idx : V → I := fun x ↦ (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)).choose
  have hidx_mem : ∀ x : V, x ∈ T (idx x) := fun x ↦
    (Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ x)).choose_spec
  have hidx_eq : ∀ {x : V} {i : I}, x ∈ T i → idx x = i := fun hx ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hidx_mem _) hx
  -- Lower bound via discharging on S, upper bound via discharging on Sᶜ!
  have hbound_dir : ∀ (A : Set V) (k : ℕ), (∀ i, (A ∩ T i).ncard = k) →
      (k : ℝ) / (m : ℝ) ≤ codeDensity G A := fun A k hk ↦ by
    let f : V → V → ℝ := fun u v ↦ if u ∈ A ∧ v ∈ T (idx u) then (1 : ℝ) else 0
    have hf_dist : ∀ u v : V, d < G.dist u v → f u v = 0 := fun u v huv ↦ by
      simp only [f]
      split_ifs with h
      · exact absurd (hdiam (idx u) u (hidx_mem u) v h.2) (not_le.mpr huv)
      · rfl
    have hf_bdd : ∀ u v : V, |f u v| ≤ 1 := fun u v ↦ by
      simp only [f]; split_ifs <;> norm_num
    refine hsg.div_le_codeDensity_of_scaled_discharging hΔ hm_pos hf_dist zero_le_one hf_bdd
      fun v ↦ ?_
    let i := idx v
    let Bv := (hsg.finite_closedBallSet v d).toFinset
    have hTi_sub : (hcard i).1.toFinset ⊆ Bv := fun u hu ↦ by
      rw [Set.Finite.mem_toFinset] at hu ⊢
      exact (mem_closedBallSet_iff_dist_le hsg.connected v u d).mpr (hdiam i v (hidx_mem v) u hu)
    rw [Finset.sum_sub_distrib]
    have hin : ∑ u ∈ Bv, f u v = (k : ℝ) := by
      have hfin_int : (A ∩ T i).Finite := (hcard i).1.subset Set.inter_subset_right
      have hsub_int : hfin_int.toFinset ⊆ Bv := fun u hu ↦
        hTi_sub ((hcard i).1.mem_toFinset.mpr (hfin_int.mem_toFinset.mp hu).2)
      rw [← Finset.sum_subset hsub_int fun u _ hunot ↦ by
        simp only [f]
        split_ifs with h
        · have hi : idx u = i := (hidx_eq h.2).symm
          exact absurd (hfin_int.mem_toFinset.mpr ⟨h.1, hi ▸ hidx_mem u⟩) hunot
        · rfl]
      calc ∑ u ∈ hfin_int.toFinset, f u v
          = ∑ _u ∈ hfin_int.toFinset, (1 : ℝ) := Finset.sum_congr rfl fun u hu ↦ by
              rcases hfin_int.mem_toFinset.mp hu with ⟨huA, huT⟩
              have hvT : v ∈ T (idx u) := (hidx_eq huT).symm ▸ hidx_mem v
              simp only [f, huA, hvT, and_self, ↓reduceIte]
        _ = (k : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one,
                ← Set.ncard_eq_toFinset_card _ hfin_int, hk i]
    have hout : ∑ u ∈ Bv, f v u = Set.indicator A (fun _ ↦ (m : ℝ)) v := by
      by_cases hvA : v ∈ A
      · rw [← Finset.sum_subset hTi_sub fun u _ hunot ↦ by
          simp only [f]
          split_ifs with h
          · exact absurd ((hcard i).1.mem_toFinset.mpr h.2) hunot
          · rfl]
        calc ∑ u ∈ (hcard i).1.toFinset, f v u
            = ∑ _u ∈ (hcard i).1.toFinset, (1 : ℝ) := Finset.sum_congr rfl fun u hu ↦ by
                have huT : u ∈ T (idx v) := (hcard i).1.mem_toFinset.mp hu
                simp only [f, hvA, huT, and_self, ↓reduceIte]
          _ = Set.indicator A (fun _ ↦ (m : ℝ)) v := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_one,
                  ← Set.ncard_eq_toFinset_card _ (hcard i).1, (hcard i).2,
                  Set.indicator_of_mem hvA]
      · rw [Set.indicator_of_notMem hvA]
        exact Finset.sum_eq_zero fun u _ ↦ by simp [f, hvA]
    linarith
  have hlo := hbound_dir S a hinter
  -- Upper bound: sum of ballDensityRatio for S and Sᶜ is 1, and codeDensity Sᶜ ≥ (m - a) / m!
  have hcompl_inter : ∀ i, (Sᶜ ∩ T i).ncard = m - a := fun i ↦ by
    have hdisj_i : Disjoint (S ∩ T i) (Sᶜ ∩ T i) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ h2.1 h1.1
    have huni : (S ∩ T i) ∪ (Sᶜ ∩ T i) = T i := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have hadd := Set.ncard_union_eq hdisj_i
      ((hcard i).1.subset Set.inter_subset_right) ((hcard i).1.subset Set.inter_subset_right)
    rw [huni, (hcard i).2, hinter i] at hadd
    omega
  have ha_le_m : a ≤ m := by
    obtain ⟨w₀⟩ := hsg.connected.nonempty
    rw [← hinter (idx w₀), ← (hcard (idx w₀)).2]
    exact Set.ncard_le_ncard Set.inter_subset_right (hcard (idx w₀)).1
  have hlo_c := hbound_dir Sᶜ (m - a) hcompl_inter
  obtain ⟨w⟩ := hsg.connected.nonempty
  rw [hsg.codeDensity_eq_vertexDensity S w] at hlo ⊢
  rw [hsg.codeDensity_eq_vertexDensity Sᶜ w] at hlo_c
  -- Directly bound ballDensityRatio G S w r from above using tile-based upper bound:
  -- Actually `1 - ballDensityRatio G S w r = ballDensityRatio G Sᶜ w r`!
  -- Wait: limsup(1 - x) = 1 - liminf(x) ≥ 1 - limsup(x) doesn't give limsup(x) ≤ a/m unless
  -- we show ballDensityRatio G S w r ≤ a/m + o(1) directly!
  -- Let us prove ballDensityRatio G S w r ≤ a/m + o(1) directly by summing `1 - indicator S`!
  -- Even cleaner: the exact same discharging argument with reversed signs gives
  -- `ballDensityRatio G S w r ≤ a/m + O(boundary)`!
  have hhi : vertexDensity G S w ≤ (a : ℝ) / (m : ℝ) := by
    -- Every ball B_r[w] is covered by tiles intersecting B_r[w], all contained in B_{r+d}[w]!
    -- Wait: let J_r = {i | (T i ∩ B_r[w]).Nonempty}!
    -- All tiles in J_r are contained in B_{r+d}[w] (by hdiam), so |⋃_{i∈J_r} T i| ≤ |B_{r+d}[w]|!
    -- Meanwhile |S ∩ B_r[w]| ≤ ∑_{i ∈ J_r} |S ∩ T i| = |J_r| * a = (a/m) * |⋃_{i∈J_r} T i|
    --   ≤ (a/m) * |B_{r+d}[w]|!
    -- Divide by |B_r[w]| and take r → ∞!! THAT IS 15 LINES!!
    have hbr_le : ∀ r : ℕ, ballDensityRatio G S w r ≤
        ((a : ℝ) / (m : ℝ)) *
          (((closedBallSet G w (r + d)).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ)) := by
      intro r
      let Br := (hsg.finite_closedBallSet w r).toFinset
      let J := Br.image idx
      have hS_le : (S ∩ closedBallSet G w r).ncard ≤ J.card * a := by
        have hfin_int : (S ∩ closedBallSet G w r).Finite :=
          (hsg.finite_closedBallSet w r).subset Set.inter_subset_right
        have hsub : hfin_int.toFinset ⊆
            J.biUnion fun i ↦ ((hcard i).1.subset (Set.inter_subset_right (s := S))).toFinset := by
          intro x hx
          rcases hfin_int.mem_toFinset.mp hx with ⟨hxS, hxB⟩
          refine Finset.mem_biUnion.mpr ⟨idx x, Finset.mem_image_of_mem idx
            ((Set.Finite.mem_toFinset _).mpr hxB), ?_⟩
          exact ((hcard (idx x)).1.subset (Set.inter_subset_right (s := S))).mem_toFinset.mpr
            ⟨hxS, hidx_mem x⟩
        rw [Set.ncard_eq_toFinset_card _ hfin_int]
        calc hfin_int.toFinset.card
            ≤ (J.biUnion fun i ↦
                ((hcard i).1.subset (Set.inter_subset_right (s := S))).toFinset).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ i ∈ J, ((hcard i).1.subset (Set.inter_subset_right (s := S))).toFinset.card :=
              Finset.card_biUnion_le
          _ = ∑ _i ∈ J, a := Finset.sum_congr rfl fun i _ ↦ by
              rw [← Set.ncard_eq_toFinset_card _
                ((hcard i).1.subset (Set.inter_subset_right (s := S))), hinter i]
          _ = J.card * a := by rw [Finset.sum_const, smul_eq_mul]
      have hJ_le : J.card * m ≤ (closedBallSet G w (r + d)).ncard := by
        let Bout := (hsg.finite_closedBallSet w (r + d)).toFinset
        have hsub : (J.biUnion fun i ↦ (hcard i).1.toFinset) ⊆ Bout := by
          intro x hx
          obtain ⟨i, hiJ, hxi⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨y, hyBr, rfl⟩ := Finset.mem_image.mp hiJ
          rw [Set.Finite.mem_toFinset] at hyBr hxi ⊢
          have hdy : G.dist w y ≤ r :=
            (mem_closedBallSet_iff_dist_le hsg.connected w y r).mp hyBr
          have hxy : G.dist y x ≤ d := hdiam (idx y) y (hidx_mem y) x hxi
          rw [mem_closedBallSet_iff_dist_le hsg.connected]
          exact (dist_triangle_of_connected hsg.connected w y x).trans (add_le_add hdy hxy)
        have hdisj_fin : (J : Set I).PairwiseDisjoint fun i ↦ (hcard i).1.toFinset := by
          intro i _ j _ hij
          change Disjoint _ _
          rw [Finset.disjoint_iff_ne]
          intro x hx y hy hxy
          subst hxy
          exact Set.disjoint_left.mp (hdisj hij) ((hcard i).1.mem_toFinset.mp hx)
            ((hcard j).1.mem_toFinset.mp hy)
        rw [Set.ncard_eq_toFinset_card _ (hsg.finite_closedBallSet w (r + d))]
        calc J.card * m = ∑ _i ∈ J, m := by rw [Finset.sum_const, smul_eq_mul]
          _ = ∑ i ∈ J, (hcard i).1.toFinset.card := Finset.sum_congr rfl fun i _ ↦ by
                rw [← Set.ncard_eq_toFinset_card _ (hcard i).1, (hcard i).2]
          _ = (J.biUnion fun i ↦ (hcard i).1.toFinset).card :=
                (Finset.card_biUnion hdisj_fin).symm
          _ ≤ Bout.card := Finset.card_le_card hsub
      have hpos_r : (0 : ℝ) < ((closedBallSet G w r).ncard : ℝ) :=
        Nat.cast_pos.mpr (hsg.ncard_closedBallSet_pos w r)
      unfold ballDensityRatio
      have hS_r : ((S ∩ closedBallSet G w r).ncard : ℝ) ≤ (J.card : ℝ) * (a : ℝ) := by
        exact_mod_cast hS_le
      have hJ_r : (J.card : ℝ) * (m : ℝ) ≤ ((closedBallSet G w (r + d)).ncard : ℝ) := by
        exact_mod_cast hJ_le
      have h1 : ((S ∩ closedBallSet G w r).ncard : ℝ) ≤
          ((a : ℝ) / (m : ℝ)) * ((closedBallSet G w (r + d)).ncard : ℝ) := by
        have hJm : (J.card : ℝ) ≤ ((closedBallSet G w (r + d)).ncard : ℝ) / (m : ℝ) :=
          (le_div_iff₀ hm_pos).mpr hJ_r
        calc ((S ∩ closedBallSet G w r).ncard : ℝ) ≤ (J.card : ℝ) * (a : ℝ) := hS_r
          _ ≤ (((closedBallSet G w (r + d)).ncard : ℝ) / (m : ℝ)) * (a : ℝ) :=
              mul_le_mul_of_nonneg_right hJm (Nat.cast_nonneg _)
          _ = ((a : ℝ) / (m : ℝ)) * ((closedBallSet G w (r + d)).ncard : ℝ) := by ring
      calc ((S ∩ closedBallSet G w r).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ)
          ≤ (((a : ℝ) / (m : ℝ)) * ((closedBallSet G w (r + d)).ncard : ℝ)) /
              ((closedBallSet G w r).ncard : ℝ) := div_le_div_of_nonneg_right h1 hpos_r.le
        _ = ((a : ℝ) / (m : ℝ)) *
              (((closedBallSet G w (r + d)).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ)) := by
            ring
    have htend : Tendsto (fun r : ℕ ↦ ((a : ℝ) / (m : ℝ)) *
        (((closedBallSet G w (r + d)).ncard : ℝ) / ((closedBallSet G w r).ncard : ℝ)))
        atTop (𝓝 ((a : ℝ) / (m : ℝ))) := by
      simpa using tendsto_const_nhds.mul (hsg.tendsto_closedBallSet_add_nat w d)
    rw [← htend.limsup_eq]
    exact limsup_le_limsup (Eventually.of_forall hbr_le)
      (isCoboundedUnder_ballDensityRatio G S w) htend.isBoundedUnder_le
  exact le_antisymm hhi hlo

end Papers.arxiv_2112_01685
