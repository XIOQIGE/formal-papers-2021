module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Truncated Metric Dimension: Core Definitions and Basic Properties

This module formalizes Sections 1 and 2 (through Lemma 2.1) of Richard C. Tillquist,
Rafael M. Frongillo, and Manuel E. Lladser, *Truncated Metric Dimension for Finite Graphs*
(`arXiv:2106.14314v1`):

1. **Truncated distances**: `Papers.arxiv_2106_14314.truncatedEDist` and
   `Papers.arxiv_2106_14314.truncatedDist`, realizing $d_k(u, v) = \min\{d(u, v), k + 1\}$,
   the adjacency distance identity at $k = 1$, connectedness cast bridges, and isomorphism
   invariance.
2. **Truncated resolving sets and metric dimension**:
   `Papers.arxiv_2106_14314.IsTruncatedResolving` and
   `Papers.arxiv_2106_14314.truncatedMetricDim` ($\beta_k(G)$), together with
   `Papers.arxiv_2106_14314.nonemptyMetricDim` (matching `SimpleGraph.metricDim` on all
   nontrivial graphs and taking value $1$ on $P_1$).
3. **Monotonicity and diameter stabilization**: $\beta_0(G) = n - 1$ for $n \ge 2$,
   $\beta_{k + 1}(G) \le \beta_k(G)$, and $\beta_k(G) = \beta(G)$ for $k \ge \mathrm{diam}(G)$.

## Main declarations

* `Papers.arxiv_2106_14314.truncatedEDist`, `Papers.arxiv_2106_14314.truncatedDist`,
  `Papers.arxiv_2106_14314.IsTruncatedResolving`,
  `Papers.arxiv_2106_14314.truncatedMetricDim`,
  `Papers.arxiv_2106_14314.nonemptyMetricDim`.
* `Papers.arxiv_2106_14314.truncatedMetricDim_zero_eq_card_sub_one`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_succ_le`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_antitone`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_eq_nonemptyMetricDim_of_diam_le`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_eq_metricDim_of_diam_le`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Eq. `` & Section 1 adjacency distance:
    `Papers.arxiv_2106_14314.truncatedEDist`, `Papers.arxiv_2106_14314.truncatedDist`,
    `Papers.arxiv_2106_14314.truncatedDist_one_eq_adj`.
  * Section 2 Definitions 2.1–2.2 & $\beta_0(G) = n - 1$:
    `Papers.arxiv_2106_14314.IsTruncatedResolving`,
    `Papers.arxiv_2106_14314.truncatedMetricDim`,
    `Papers.arxiv_2106_14314.truncatedMetricDim_zero_eq_card_sub_one`.
  * Lemma 2.1 (``): `Papers.arxiv_2106_14314.truncatedMetricDim_succ_le`,
    `Papers.arxiv_2106_14314.truncatedMetricDim_antitone`,
    `Papers.arxiv_2106_14314.truncatedMetricDim_eq_nonemptyMetricDim_of_diam_le`,
    `Papers.arxiv_2106_14314.truncatedMetricDim_eq_metricDim_of_diam_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

/-! ### Truncated Distances -/

section TruncatedDist

variable {V W : Type*}

/-- The extended $k$-truncated distance in `G`, defined as `min (G.edist u v) ((k + 1 : ℕ) : ℕ∞)`.
-/
noncomputable def truncatedEDist (G : SimpleGraph V) (k : ℕ) (u v : V) : ℕ∞ :=
  min (G.edist u v) ((k + 1 : ℕ) : ℕ∞)

/-- Definitional expansion of `Papers.arxiv_2106_14314.truncatedEDist`. -/
theorem truncatedEDist_def (G : SimpleGraph V) (k : ℕ) (u v : V) :
    truncatedEDist G k u v = min (G.edist u v) ((k + 1 : ℕ) : ℕ∞) := by rfl

/-- The natural-number $k$-truncated distance in `G`, defined as `min (G.dist u v) (k + 1)`. -/
noncomputable def truncatedDist (G : SimpleGraph V) (k : ℕ) (u v : V) : ℕ :=
  min (G.dist u v) (k + 1)

/-- Definitional expansion of `Papers.arxiv_2106_14314.truncatedDist`. -/
theorem truncatedDist_def (G : SimpleGraph V) (k : ℕ) (u v : V) :
    truncatedDist G k u v = min (G.dist u v) (k + 1) := by rfl

@[simp, grind =] theorem truncatedEDist_self (G : SimpleGraph V) (k : ℕ) (u : V) :
    truncatedEDist G k u u = 0 := by
  simp [truncatedEDist_def]

@[simp, grind =] theorem truncatedDist_self (G : SimpleGraph V) (k : ℕ) (u : V) :
    truncatedDist G k u u = 0 := by
  simp [truncatedDist_def]

/-- Symmetry of extended $k$-truncated distance. -/
theorem truncatedEDist_comm (G : SimpleGraph V) (k : ℕ) (u v : V) :
    truncatedEDist G k u v = truncatedEDist G k v u := by
  simp only [truncatedEDist_def, edist_comm]

/-- Symmetry of natural-number $k$-truncated distance. -/
theorem truncatedDist_comm (G : SimpleGraph V) (k : ℕ) (u v : V) :
    truncatedDist G k u v = truncatedDist G k v u := by
  simp only [truncatedDist_def, dist_comm]

/-- Upper bound `truncatedDist G k u v ≤ k + 1`. -/
theorem truncatedDist_le (G : SimpleGraph V) (k : ℕ) (u v : V) :
    truncatedDist G k u v ≤ k + 1 :=
  min_le_right _ _

/-- Upper bound `truncatedEDist G k u v ≤ k + 1`. -/
theorem truncatedEDist_le (G : SimpleGraph V) (k : ℕ) (u v : V) :
    truncatedEDist G k u v ≤ ((k + 1 : ℕ) : ℕ∞) :=
  min_le_right _ _

/-- Extended $k$-truncated distance is zero if and only if the vertices coincide. -/
@[simp] theorem truncatedEDist_eq_zero_iff (G : SimpleGraph V) (k : ℕ) (u v : V) :
    truncatedEDist G k u v = 0 ↔ u = v := by
  rw [truncatedEDist_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have hle : min (G.edist u v) ((k + 1 : ℕ) : ℕ∞) ≤ 0 := h.le
  rcases min_le_iff.mp hle with h1 | h2
  · exact edist_eq_zero_iff.mp (le_antisymm h1 bot_le)
  · exact absurd h2 (by simp)

/-- On a connected graph, casting `truncatedDist G k u v` to `ℕ∞` yields
`truncatedEDist G k u v`. -/
theorem coe_truncatedDist_eq_truncatedEDist {G : SimpleGraph V} (hconn : G.Connected)
    (k : ℕ) (u v : V) : (truncatedDist G k u v : ℕ∞) = truncatedEDist G k u v := by
  rw [truncatedDist_def, truncatedEDist_def, ← (hconn u v).coe_dist_eq_edist]
  rcases le_total (G.dist u v) (k + 1) with h | h
  · rw [min_eq_left h, min_eq_left (Nat.cast_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (Nat.cast_le.mpr h)]

/-- On a connected graph, `truncatedDist G k u v = 0` if and only if `u = v`. -/
theorem truncatedDist_eq_zero_iff {G : SimpleGraph V} (hconn : G.Connected) (k : ℕ)
    {u v : V} : truncatedDist G k u v = 0 ↔ u = v := by
  rw [← Nat.cast_inj (R := ℕ∞), Nat.cast_zero, coe_truncatedDist_eq_truncatedEDist hconn,
    truncatedEDist_eq_zero_iff]

/-- If `G.dist u v ≤ k + 1`, then `truncatedDist G k u v = G.dist u v`. -/
theorem truncatedDist_eq_dist_of_le {G : SimpleGraph V} {k : ℕ} {u v : V}
    (h : G.dist u v ≤ k + 1) : truncatedDist G k u v = G.dist u v :=
  min_eq_left h

/-- Characterization of when the $k$-truncated distance reaches the threshold `k + 1`. -/
theorem truncatedDist_eq_succ_iff (G : SimpleGraph V) (k : ℕ) (u v : V) :
    truncatedDist G k u v = k + 1 ↔ k + 1 ≤ G.dist u v := by
  rw [truncatedDist_def]
  exact min_eq_right_iff

/-- Characterization of when the $k$-truncated distance is at most `k`. -/
theorem truncatedDist_le_self_iff (G : SimpleGraph V) (k : ℕ) (u v : V) :
    truncatedDist G k u v ≤ k ↔ G.dist u v ≤ k := by
  rw [truncatedDist_def]
  omega

/-- On a connected graph, `truncatedDist G 0 u v` is `0` when `u = v` and `1` otherwise. -/
theorem truncatedDist_zero {G : SimpleGraph V} (hconn : G.Connected) [DecidableEq V]
    (u v : V) : truncatedDist G 0 u v = if u = v then 0 else 1 := by
  split_ifs with h
  · subst h; simp
  · rw [truncatedDist_def]
    have hpos : 0 < G.dist u v := (hconn u v).pos_dist_of_ne h
    omega

/-- Extended $0$-truncated distance is `0` when `u = v` and `1` when `u ≠ v` on any graph. -/
theorem truncatedEDist_zero (G : SimpleGraph V) [DecidableEq V] (u v : V) :
    truncatedEDist G 0 u v = if u = v then 0 else 1 := by
  split_ifs with h
  · subst h; simp
  · rw [truncatedEDist_def]
    have h1 : (1 : ℕ∞) ≤ G.edist u v := Order.one_le_iff_pos.mpr (edist_pos_of_ne h)
    simpa using min_eq_right h1

/-- When $k = 1$, the $1$-truncated distance on a connected graph agrees with the adjacency
distance: $0$ if $u = v$, $1$ if $u \sim v$, and $2$ otherwise. -/
theorem truncatedDist_one_eq_adj {G : SimpleGraph V} (hconn : G.Connected)
    [DecidableEq V] [DecidableRel G.Adj] (u v : V) :
    truncatedDist G 1 u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  split_ifs with h1 h2
  · subst h1; simp
  · rw [truncatedDist_def, dist_eq_one_iff_adj.mpr h2]; rfl
  · rw [truncatedDist_def]
    have hgt : 1 < G.dist u v := hconn.one_lt_dist_of_ne_of_not_adj h1 h2
    omega

/-- Graph isomorphisms preserve extended $k$-truncated distances. -/
@[simp] theorem iso_truncatedEDist_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (k : ℕ) (u v : V) : truncatedEDist H k (f u) (f v) = truncatedEDist G k u v := by
  simp [truncatedEDist_def]

/-- Graph isomorphisms preserve natural-number $k$-truncated distances. -/
@[simp] theorem iso_truncatedDist_map {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    (k : ℕ) (u v : V) : truncatedDist H k (f u) (f v) = truncatedDist G k u v := by
  simp [truncatedDist_def]

end TruncatedDist

/-! ### Truncated Resolving Sets and Truncated Metric Dimension -/

section TruncatedMetricDim

variable {V W : Type*}

/-- A subset `R : Set V` is a *$k$-truncated resolving set* of `G` if `R` is nonempty and every
pair of vertices with identical $k$-truncated extended distances to all `r ∈ R` must coincide. -/
def IsTruncatedResolving (G : SimpleGraph V) (k : ℕ) (R : Set V) : Prop :=
  R.Nonempty ∧
    ∀ ⦃u v : V⦄, (∀ r ∈ R, truncatedEDist G k u r = truncatedEDist G k v r) → u = v

/-- Definitional expansion of `Papers.arxiv_2106_14314.IsTruncatedResolving`. -/
theorem isTruncatedResolving_def (G : SimpleGraph V) (k : ℕ) (R : Set V) :
    IsTruncatedResolving G k R ↔
      R.Nonempty ∧
        ∀ ⦃u v : V⦄, (∀ r ∈ R, truncatedEDist G k u r = truncatedEDist G k v r) → u = v :=
  Iff.rfl

/-- Existential characterization of `IsTruncatedResolving`: `R` is nonempty and every
pair of distinct vertices is distinguished by some `r ∈ R`. -/
theorem isTruncatedResolving_iff_exists (G : SimpleGraph V) (k : ℕ) (R : Set V) :
    IsTruncatedResolving G k R ↔
      R.Nonempty ∧
        ∀ ⦃u v : V⦄, u ≠ v → ∃ r ∈ R, truncatedEDist G k u r ≠ truncatedEDist G k v r := by
  refine and_congr_right fun _ ↦ ⟨fun h u v huv ↦ by_contra fun hn ↦ ?_,
    fun h u v heq ↦ by_contra fun huv ↦ let ⟨r, hr, hne⟩ := h huv; hne (heq r hr)⟩
  push Not at hn
  exact huv (h hn)

/-- On a connected graph, `IsTruncatedResolving` can be verified using natural-number
`truncatedDist G`. -/
theorem isTruncatedResolving_iff_dist {G : SimpleGraph V} (hconn : G.Connected)
    (k : ℕ) (R : Set V) :
    IsTruncatedResolving G k R ↔
      R.Nonempty ∧
        ∀ ⦃u v : V⦄, (∀ r ∈ R, truncatedDist G k u r = truncatedDist G k v r) → u = v := by
  refine and_congr_right fun _ ↦ forall₂_congr fun u v ↦ imp_congr_left ?_
  refine forall₂_congr fun r _ ↦ ?_
  rw [← coe_truncatedDist_eq_truncatedEDist hconn, ← coe_truncatedDist_eq_truncatedEDist hconn,
    Nat.cast_inj]

/-- Existential `dist` characterization of `IsTruncatedResolving` on a connected graph. -/
theorem isTruncatedResolving_iff_exists_dist {G : SimpleGraph V} (hconn : G.Connected)
    (k : ℕ) (R : Set V) :
    IsTruncatedResolving G k R ↔
      R.Nonempty ∧
        ∀ ⦃u v : V⦄, u ≠ v → ∃ r ∈ R, truncatedDist G k u r ≠ truncatedDist G k v r := by
  rw [isTruncatedResolving_iff_dist hconn]
  refine and_congr_right fun _ ↦ ⟨fun h u v huv ↦ by_contra fun hn ↦ ?_,
    fun h u v heq ↦ by_contra fun huv ↦ let ⟨r, hr, hne⟩ := h huv; hne (heq r hr)⟩
  push Not at hn
  exact huv (h hn)

/-- Any superset of a $k$-truncated resolving set is a $k$-truncated resolving set. -/
theorem IsTruncatedResolving.mono {G : SimpleGraph V} {k : ℕ} {R S : Set V} (hRS : R ⊆ S)
    (hR : IsTruncatedResolving G k R) : IsTruncatedResolving G k S :=
  ⟨hR.1.mono hRS, fun _ _ h ↦ hR.2 fun r hr ↦ h r (hRS hr)⟩

/-- On any nonempty vertex type, `Set.univ` is a $k$-truncated resolving set. -/
theorem isTruncatedResolving_univ [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    IsTruncatedResolving G k (Set.univ : Set V) :=
  ⟨Set.univ_nonempty, fun u _ h ↦ by
    have hu := h u (Set.mem_univ u)
    rw [truncatedEDist_self, eq_comm, truncatedEDist_eq_zero_iff] at hu
    exact hu.symm⟩

/-- Every $k$-truncated resolving set is a metric generator (traditional resolving set). -/
theorem IsTruncatedResolving.isMetricGenerator {G : SimpleGraph V} {k : ℕ} {R : Set V}
    (hR : IsTruncatedResolving G k R) : G.IsMetricGenerator R := by
  rw [isMetricGenerator_iff]
  intro u v h
  refine hR.2 fun r hr ↦ ?_
  rw [truncatedEDist_def, truncatedEDist_def, edist_comm, edist_comm (u := v), h r hr]

/-- Every $k$-truncated resolving set is also a $(k + 1)$-truncated resolving set. -/
theorem IsTruncatedResolving.step {G : SimpleGraph V} {k : ℕ} {R : Set V}
    (hR : IsTruncatedResolving G k R) : IsTruncatedResolving G (k + 1) R := by
  rw [isTruncatedResolving_iff_exists] at hR ⊢
  refine ⟨hR.1, fun u v huv ↦ ?_⟩
  obtain ⟨r, hr, hne⟩ := hR.2 huv
  refine ⟨r, hr, fun heq ↦ hne ?_⟩
  have h1 : truncatedEDist G k u r =
      min (truncatedEDist G (k + 1) u r) ((k + 1 : ℕ) : ℕ∞) := by
    simp only [truncatedEDist_def, min_assoc]
    congr 1
    exact (min_eq_right (Nat.cast_le.mpr (Nat.le_succ (k + 1)))).symm
  have h2 : truncatedEDist G k v r =
      min (truncatedEDist G (k + 1) v r) ((k + 1 : ℕ) : ℕ∞) := by
    simp only [truncatedEDist_def, min_assoc]
    congr 1
    exact (min_eq_right (Nat.cast_le.mpr (Nat.le_succ (k + 1)))).symm
  rw [h1, h2, heq]

/-- Monotonicity of `IsTruncatedResolving` in the truncation threshold `k`. -/
theorem IsTruncatedResolving.mono_threshold {G : SimpleGraph V} {k₁ k₂ : ℕ} {R : Set V}
    (hk : k₁ ≤ k₂) (hR : IsTruncatedResolving G k₁ R) : IsTruncatedResolving G k₂ R := by
  induction hk with
  | refl => exact hR
  | step _ ih => exact ih.step

/-- Graph isomorphisms preserve $k$-truncated resolving sets. -/
theorem iso_isTruncatedResolving_iff {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H)
    {k : ℕ} {R : Set V} : IsTruncatedResolving H k (f '' R) ↔ IsTruncatedResolving G k R := by
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne.of_image, fun u v heq ↦ f.injective (h fun w hw ↦ ?_)⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne.image f, fun u v heq ↦ ?_⟩⟩
  · rcases hw with ⟨r, hr, rfl⟩
    rw [iso_truncatedEDist_map f, iso_truncatedEDist_map f]
    exact heq r hr
  · have hEq : f.symm u = f.symm v := h fun r hr ↦ by
      have h1 := heq (f r) (Set.mem_image_of_mem f hr)
      rw [← f.apply_symm_apply u, ← f.apply_symm_apply v,
        iso_truncatedEDist_map f, iso_truncatedEDist_map f] at h1
      exact h1
    exact f.symm.injective hEq

/-- The *$k$-truncated metric dimension* $\beta_k(G)$ of a simple graph `G`, defined as the minimum
cardinality of a finite $k$-truncated resolving set of `G`. -/
noncomputable def truncatedMetricDim (G : SimpleGraph V) (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ R : Finset V, R.card = d ∧ IsTruncatedResolving G k (R : Set V)}

/-- Definitional expansion of `Papers.arxiv_2106_14314.truncatedMetricDim`. -/
theorem truncatedMetricDim_def (G : SimpleGraph V) (k : ℕ) :
    truncatedMetricDim G k =
      sInf {d : ℕ | ∃ R : Finset V, R.card = d ∧ IsTruncatedResolving G k (R : Set V)} := by
  rfl

/-- The nonempty-resolving-set traditional metric dimension $\beta(G)$ of `G`, agreeing with
`SimpleGraph.metricDim` on every nontrivial graph and taking value `1` on $P_1$. -/
noncomputable def nonemptyMetricDim (G : SimpleGraph V) : ℕ :=
  sInf {d : ℕ | ∃ R : Finset V, R.card = d ∧ (R : Set V).Nonempty ∧
    G.IsMetricGenerator (R : Set V)}

/-- Definitional expansion of `Papers.arxiv_2106_14314.nonemptyMetricDim`. -/
theorem nonemptyMetricDim_def (G : SimpleGraph V) :
    nonemptyMetricDim G =
      sInf {d : ℕ | ∃ R : Finset V, R.card = d ∧ (R : Set V).Nonempty ∧
        G.IsMetricGenerator (R : Set V)} := by rfl

/-- On any nontrivial graph, `nonemptyMetricDim` coincides with `SimpleGraph.metricDim`. -/
theorem nonemptyMetricDim_eq_metricDim [Nontrivial V] (G : SimpleGraph V) :
    nonemptyMetricDim G = G.metricDim := by
  rw [nonemptyMetricDim_def, metricDim_def]
  congr 1
  ext d
  refine exists_congr fun R ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨r, hr, -⟩ := h huv
  exact ⟨r, hr⟩

/-- Every finite nonempty graph admits a finite $k$-truncated resolving set of cardinality
`truncatedMetricDim G k`. -/
theorem exists_finset_card_eq_truncatedMetricDim [Finite V] [Nonempty V] (G : SimpleGraph V)
    (k : ℕ) :
    ∃ R : Finset V, R.card = truncatedMetricDim G k ∧ IsTruncatedResolving G k (R : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact show truncatedMetricDim G k ∈
      {d : ℕ | ∃ R : Finset V, R.card = d ∧ IsTruncatedResolving G k (R : Set V)} from
    Nat.sInf_mem ⟨Fintype.card V, Finset.univ, Finset.card_univ,
      by simpa using isTruncatedResolving_univ G k⟩

/-- Every finite nonempty graph admits a finite nonempty metric generator of cardinality
`nonemptyMetricDim G`. -/
theorem exists_finset_card_eq_nonemptyMetricDim [Finite V] [Nonempty V] (G : SimpleGraph V) :
    ∃ R : Finset V, R.card = nonemptyMetricDim G ∧ (R : Set V).Nonempty ∧
      G.IsMetricGenerator (R : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact show nonemptyMetricDim G ∈
      {d : ℕ | ∃ R : Finset V, R.card = d ∧ (R : Set V).Nonempty ∧
        G.IsMetricGenerator (R : Set V)} from
    Nat.sInf_mem ⟨Fintype.card V, Finset.univ, Finset.card_univ,
      by simp, by simpa using G.isMetricGenerator_univ⟩

/-- Any finite $k$-truncated resolving set `R` gives the upper bound
`truncatedMetricDim G k ≤ R.card`. -/
theorem truncatedMetricDim_le_of_isTruncatedResolving {G : SimpleGraph V} {k : ℕ} {R : Finset V}
    (hR : IsTruncatedResolving G k (R : Set V)) : truncatedMetricDim G k ≤ R.card :=
  Nat.sInf_le ⟨R, rfl, hR⟩

/-- Any finite nonempty metric generator `R` gives `nonemptyMetricDim G ≤ R.card`. -/
theorem nonemptyMetricDim_le_of_isMetricGenerator {G : SimpleGraph V} {R : Finset V}
    (hne : (R : Set V).Nonempty) (hR : G.IsMetricGenerator (R : Set V)) :
    nonemptyMetricDim G ≤ R.card :=
  Nat.sInf_le ⟨R, rfl, hne, hR⟩

/-- Lower-bound principle for `truncatedMetricDim G k`. -/
theorem le_truncatedMetricDim_of_forall [Finite V] [Nonempty V] {G : SimpleGraph V} {k m : ℕ}
    (h : ∀ R : Finset V, IsTruncatedResolving G k (R : Set V) → m ≤ R.card) :
    m ≤ truncatedMetricDim G k := by
  obtain ⟨R, hcard, hR⟩ := exists_finset_card_eq_truncatedMetricDim G k
  exact hcard ▸ h R hR

/-- Every finite nonempty graph has $k$-truncated metric dimension at least `1`. -/
theorem one_le_truncatedMetricDim [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    1 ≤ truncatedMetricDim G k := by
  refine le_truncatedMetricDim_of_forall fun R hR ↦ ?_
  exact Finset.card_pos.mpr (Finset.coe_nonempty.mp hR.1)

/-- Every finite nonempty graph has `truncatedMetricDim G k ≤ Fintype.card V`. -/
theorem truncatedMetricDim_le_card [Fintype V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    truncatedMetricDim G k ≤ Fintype.card V :=
  (truncatedMetricDim_le_of_isTruncatedResolving (R := Finset.univ)
    (by simpa using isTruncatedResolving_univ G k)).trans_eq Finset.card_univ

/-- On a 1-vertex graph, `truncatedMetricDim G k = 1`. -/
theorem truncatedMetricDim_subsingleton [Finite V] [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) (k : ℕ) : truncatedMetricDim G k = 1 := by
  have : Fintype V := Fintype.ofFinite V
  have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcard : Fintype.card V = 1 := le_antisymm hle1 h1
  exact le_antisymm (hcard ▸ truncatedMetricDim_le_card G k) (one_le_truncatedMetricDim G k)

/-- On a 1-vertex graph, `nonemptyMetricDim G = 1`. -/
theorem nonemptyMetricDim_subsingleton [Finite V] [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) : nonemptyMetricDim G = 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have h1 : 1 ≤ nonemptyMetricDim G := by
    obtain ⟨R, hcard, hne, -⟩ := exists_finset_card_eq_nonemptyMetricDim G
    exact hcard ▸ Finset.card_pos.mpr (Finset.coe_nonempty.mp hne)
  have h2 : nonemptyMetricDim G ≤ 1 := by
    have hle1 : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    have hcard : (Finset.univ : Finset V).card = 1 := by
      rw [Finset.card_univ]
      exact le_antisymm hle1 Fintype.card_pos
    exact (nonemptyMetricDim_le_of_isMetricGenerator (R := Finset.univ)
      (by simp) (by rw [Finset.coe_univ]; exact G.isMetricGenerator_univ)).trans_eq hcard
  exact le_antisymm h2 h1

/-- Graph isomorphisms preserve $k$-truncated metric dimension. -/
theorem iso_truncatedMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (k : ℕ) :
    truncatedMetricDim G k = truncatedMetricDim H k := by
  classical
  refine congrArg sInf (Set.ext fun d ↦ ⟨?_, ?_⟩)
  · rintro ⟨R, rfl, hR⟩
    exact ⟨R.image f, Finset.card_image_of_injective R f.injective,
      by rw [Finset.coe_image]; exact (iso_isTruncatedResolving_iff f).mpr hR⟩
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image f.symm, Finset.card_image_of_injective S f.symm.injective,
      by rw [Finset.coe_image]; exact (iso_isTruncatedResolving_iff f.symm).mpr hS⟩

/-- Graph isomorphisms preserve `nonemptyMetricDim`. -/
theorem iso_nonemptyMetricDim_eq {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) :
    nonemptyMetricDim G = nonemptyMetricDim H := by
  classical
  refine congrArg sInf (Set.ext fun d ↦ ⟨?_, ?_⟩)
  · rintro ⟨R, rfl, hne, hR⟩
    exact ⟨R.image f, Finset.card_image_of_injective R f.injective,
      by rw [Finset.coe_image]; exact hne.image f,
      by rw [Finset.coe_image]; exact f.isMetricGenerator_iff.mpr hR⟩
  · rintro ⟨S, rfl, hne, hS⟩
    exact ⟨S.image f.symm, Finset.card_image_of_injective S f.symm.injective,
      by rw [Finset.coe_image]; exact hne.image f.symm,
      by rw [Finset.coe_image]; exact f.symm.isMetricGenerator_iff.mpr hS⟩

/-- For any finite graph on $n \ge 2$ vertices, $\beta_0(G) = n - 1$. -/
theorem truncatedMetricDim_zero_eq_card_sub_one [Fintype V] [Nontrivial V] (G : SimpleGraph V) :
    truncatedMetricDim G 0 = Fintype.card V - 1 := by
  classical
  apply le_antisymm
  · obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    let R : Finset V := Finset.univ.erase v₀
    have hcard : R.card = Fintype.card V - 1 := by
      simp [R, Finset.card_erase_of_mem (Finset.mem_univ v₀)]
    have hR : IsTruncatedResolving G 0 (R : Set V) := by
      obtain ⟨v₁, hv₁⟩ := exists_ne v₀
      refine ⟨⟨v₁, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hv₁, Finset.mem_univ _⟩)⟩, ?_⟩
      intro u v h
      by_cases hu : u = v₀
      · subst hu
        by_contra hne
        have hvR : v ∈ (R : Set V) :=
          Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩)
        have hEq := h v hvR
        rw [truncatedEDist_self, truncatedEDist_eq_zero_iff] at hEq
        exact hne hEq
      · have huR : u ∈ (R : Set V) :=
          Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hu, Finset.mem_univ _⟩)
        have hEq := h u huR
        rw [truncatedEDist_self, eq_comm, truncatedEDist_eq_zero_iff] at hEq
        exact hEq.symm
    exact (truncatedMetricDim_le_of_isTruncatedResolving hR).trans_eq hcard
  · refine le_truncatedMetricDim_of_forall fun R hR ↦ ?_
    by_contra hlt
    have hlt' : 2 ≤ (Finset.univ \ R).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ R).card)
    have huR : u ∉ R := (Finset.mem_sdiff.mp hu).2
    have hvR : v ∉ R := (Finset.mem_sdiff.mp hv).2
    have heq : u = v := hR.2 fun r hr ↦ by
      have hr' : r ∈ R := Finset.mem_coe.mp hr
      have hur : u ≠ r := fun h ↦ huR (h ▸ hr')
      have hvr : v ≠ r := fun h ↦ hvR (h ▸ hr')
      simp [truncatedEDist_zero, hur, hvr]
    exact huv heq

/-- **Lemma 2.1 (first part)**: for any finite nonempty graph $G$, $\beta_{k + 1}(G) \le \beta_k(G)$
for all $k \in \mathbb{N}$. -/
theorem truncatedMetricDim_succ_le [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    truncatedMetricDim G (k + 1) ≤ truncatedMetricDim G k := by
  obtain ⟨R, hcard, hR⟩ := exists_finset_card_eq_truncatedMetricDim G k
  exact (truncatedMetricDim_le_of_isTruncatedResolving hR.step).trans_eq hcard

/-- **Lemma 2.1 (antitonicity)**: $\beta_k(G)$ is a decreasing function of $k$. -/
theorem truncatedMetricDim_antitone [Finite V] [Nonempty V] (G : SimpleGraph V) :
    Antitone (truncatedMetricDim G) :=
  antitone_nat_of_succ_le (truncatedMetricDim_succ_le G)

/-- For any finite nontrivial graph $G$ and any $k$, $\beta_k(G) \le |V| - 1$. -/
theorem truncatedMetricDim_le_card_sub_one [Fintype V] [Nontrivial V] (G : SimpleGraph V)
    (k : ℕ) : truncatedMetricDim G k ≤ Fintype.card V - 1 :=
  (truncatedMetricDim_antitone G (Nat.zero_le k)).trans_eq
    (truncatedMetricDim_zero_eq_card_sub_one G)

/-- For any finite nonempty graph, $\beta(G) \le \beta_k(G)$. -/
theorem nonemptyMetricDim_le_truncatedMetricDim [Finite V] [Nonempty V] (G : SimpleGraph V)
    (k : ℕ) : nonemptyMetricDim G ≤ truncatedMetricDim G k := by
  obtain ⟨R, hcard, hR⟩ := exists_finset_card_eq_truncatedMetricDim G k
  exact (nonemptyMetricDim_le_of_isMetricGenerator hR.1 hR.isMetricGenerator).trans_eq hcard

/-- For any finite nonempty graph, `G.metricDim ≤ truncatedMetricDim G k`. -/
theorem metricDim_le_truncatedMetricDim [Finite V] [Nonempty V] (G : SimpleGraph V) (k : ℕ) :
    G.metricDim ≤ truncatedMetricDim G k := by
  obtain ⟨R, hcard, hR⟩ := exists_finset_card_eq_truncatedMetricDim G k
  exact (metricDim_le_of_isMetricGenerator hR.isMetricGenerator).trans_eq hcard

/-- On any finite connected graph, `G.ediam ≠ ⊤`. -/
theorem connected_ediam_ne_top [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.ediam ≠ ⊤ := by
  have hF : Fintype V := Fintype.ofFinite V
  have hlt : G.ediam < ⊤ := by
    have hsup : G.ediam = Finset.univ.sup fun p : V × V ↦ G.edist p.1 p.2 := by
      rw [ediam_def, Finset.sup_eq_iSup]
      simp
    rw [hsup, Finset.sup_lt_iff (ENat.natCast_lt_top 0)]
    intro p _
    rw [← (hconn p.1 p.2).coe_dist_eq_edist]
    exact ENat.natCast_lt_top _
  exact hlt.ne

/-- **Lemma 2.1 (second part)**: if $G$ is finite and connected and $k \ge \mathrm{diam}(G)$, then
$\beta_k(G) = \beta(G)$ (with the nonempty-resolving-set convention). -/
theorem truncatedMetricDim_eq_nonemptyMetricDim_of_diam_le [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : G.diam ≤ k) :
    truncatedMetricDim G k = nonemptyMetricDim G := by
  have : Nonempty V := hconn.nonempty
  apply le_antisymm _ (nonemptyMetricDim_le_truncatedMetricDim G k)
  obtain ⟨R, hcard, hne, hR⟩ := exists_finset_card_eq_nonemptyMetricDim G
  have hdiam_ne_top : G.ediam ≠ ⊤ := connected_ediam_ne_top hconn
  have htr : IsTruncatedResolving G k (R : Set V) := by
    rw [isTruncatedResolving_iff_dist hconn]
    refine ⟨hne, fun u v heq ↦ ?_⟩
    rw [isMetricGenerator_iff] at hR
    apply hR
    intro r hr
    rw [← (hconn r u).coe_dist_eq_edist, ← (hconn r v).coe_dist_eq_edist, Nat.cast_inj,
      dist_comm (u := r), dist_comm (u := r)]
    have hdu : G.dist u r ≤ G.diam := dist_le_diam hdiam_ne_top
    have hdv : G.dist v r ≤ G.diam := dist_le_diam hdiam_ne_top
    have hEq := heq r hr
    rw [truncatedDist_eq_dist_of_le (by omega), truncatedDist_eq_dist_of_le (by omega)] at hEq
    exact hEq
  exact (truncatedMetricDim_le_of_isTruncatedResolving htr).trans_eq hcard

/-- **Lemma 2.1 (nontrivial specialization to `SimpleGraph.metricDim`)**: if $G$ is finite,
nontrivial, connected, and $k \ge \mathrm{diam}(G)$, then $\beta_k(G) = \mathrm{metricDim}(G)$. -/
theorem truncatedMetricDim_eq_metricDim_of_diam_le [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) {k : ℕ} (hk : G.diam ≤ k) :
    truncatedMetricDim G k = G.metricDim :=
  (truncatedMetricDim_eq_nonemptyMetricDim_of_diam_le hconn hk).trans
    (nonemptyMetricDim_eq_metricDim G)

end TruncatedMetricDim

end Papers.arxiv_2106_14314
