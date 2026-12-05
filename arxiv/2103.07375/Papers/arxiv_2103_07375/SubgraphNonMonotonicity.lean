module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunjeong Yi, "On the edge dimension and
   fractional edge dimension of graphs", arXiv:2103.07375, https://arxiv.org/abs/2103.07375.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07375.ExtremalBounds
public import PaperLib.Combinatorics.SimpleGraph.MetricDimensionExtremal
public import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Subgraph Non-Monotonicity for Metric and Edge Metric Dimensions

This module formalizes the subgraph non-monotonicity constructions from Section 2 of Eunjeong Yi,
*On the edge dimension and fractional edge dimension of graphs* (`arXiv:2103.07375`):

1. **Unbounded subgraph-to-supergraph ratios for $\dim$ and $\dim_f$ (Figure 3)**:
   explicit family `broadcastSubH m` ($K_{m(m+1)/2}$) induced inside `broadcastSuperG m`, proving
   `exists_isContained_metricDim_ratio_gt` and `exists_isContained_fractionalMetricDim_ratio_gt`.
2. **Strict non-monotonicity of $\mathrm{edim}$ (`\label{edim_subgraph}`, Figure 4)**:
   explicit $11$-vertex supergraph `fig4Graph` of $K_{4,2}$ with $\mathrm{edim}(G) \le 3 < 4 =
   \mathrm{edim}(K_{4,2})$, proving `exists_isContained_edgeMetricDim_lt`.
3. **Unbounded subgraph-to-supergraph differences for $\mathrm{edim}$ and $\mathrm{edim}_f$
   (Figure 5)**: explicit infinite family `edimDiffSubH k` induced inside `edimDiffSuperG k`
   ($k \ge 2$) with $\mathrm{edim}(H_k) = \mathrm{edim}_f(H_k) = 3k$ and
   $\mathrm{edim}_f(G_k) \le \mathrm{edim}(G_k) \le 2k + 1$, proving
   `exists_isContained_edim_and_edim_frac_diff_gt`.

## Main declarations

* `Papers.«arxiv-2103.07375».TriIdx`, `Papers.«arxiv-2103.07375».broadcastSubH`,
  `Papers.«arxiv-2103.07375».broadcastSuperG`, `Papers.«arxiv-2103.07375».broadcastSubH_emb`,
  `Papers.«arxiv-2103.07375».exists_isContained_metricDim_ratio_gt`,
  `Papers.«arxiv-2103.07375».exists_isContained_fractionalMetricDim_ratio_gt`.
* `Papers.«arxiv-2103.07375».fig4Graph`, `Papers.«arxiv-2103.07375».fig4SubK42Emb`,
  `Papers.«arxiv-2103.07375».exists_isContained_edgeMetricDim_lt`.
* `Papers.«arxiv-2103.07375».edimDiffSubH`, `Papers.«arxiv-2103.07375».edimDiffSuperG`,
  `Papers.«arxiv-2103.07375».edimDiffSubH_emb`,
  `Papers.«arxiv-2103.07375».edimDiffSubH_edim_and_edim_frac_eq`,
  `Papers.«arxiv-2103.07375».edimDiffSuperG_edgeMetricDim_le`,
  `Papers.«arxiv-2103.07375».exists_isContained_edim_and_edim_frac_diff_gt`.

## Source correspondence

* Section 2 (`main.tex:358-422`, `\label{fig_subgraph}`): `broadcastSubH`, `broadcastSuperG`,
  `exists_isContained_metricDim_ratio_gt`, `exists_isContained_fractionalMetricDim_ratio_gt`.
* Section 2 (`main.tex:426-586`, `\label{edim_subgraph}`, `\label{fig_subgraph_edim}`,
  `\label{fig_subgraph_edim_large}`): `fig4Graph`, `exists_isContained_edgeMetricDim_lt`,
  `edimDiffSubH`, `edimDiffSuperG`, `exists_isContained_edim_and_edim_frac_diff_gt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_07375

open SimpleGraph

/-! ### 2. Unbounded Subgraph-to-Supergraph Ratios for $\dim$ and $\dim_f$ -/

section BroadcastSubgraphRatio

/-- Lower-triangular index type $\{(r, c) \in \mathrm{Fin}\,m \times \mathrm{Fin}\,m \mid c \le r\}$
of cardinality $m(m + 1)/2$, indexing $V(H_m) = \bigcup_{i=1}^m V_i$. -/
abbrev TriIdx (m : ℕ) : Type := {p : Fin m × Fin m // p.2 ≤ p.1}

private lemma card_triIdx (m : ℕ) : Fintype.card (TriIdx m) = m * (m + 1) / 2 := by
  induction m with
  | zero =>
    have : IsEmpty (TriIdx 0) := ⟨fun p ↦ Fin.elim0 p.1.1⟩
    simp
  | succ m ih =>
    let e : TriIdx (m + 1) ≃ TriIdx m ⊕ Fin (m + 1) :=
      { toFun := fun ⟨(r, c), hrc⟩ ↦
          if hr : r.1 < m then
            .inl ⟨(⟨r.1, hr⟩, ⟨c.1, lt_of_le_of_lt hrc hr⟩), hrc⟩
          else
            .inr c
        invFun := Sum.elim
          (fun ⟨(r, c), hrc⟩ ↦ ⟨(⟨r.1, by omega⟩, ⟨c.1, by omega⟩), hrc⟩)
          (fun c ↦ ⟨(⟨m, by omega⟩, c), Nat.le_of_lt_succ c.2⟩)
        left_inv := fun ⟨(r, c), hrc⟩ ↦ by
          dsimp
          split_ifs with hr
          · rfl
          · have hrm : r.1 = m := by omega
            exact Subtype.ext (Prod.ext (Fin.ext hrm.symm) rfl)
        right_inv := by
          rintro (⟨⟨r, c⟩, hrc⟩ | c)
          · simp [r.2]
          · simp }
    rw [Fintype.card_congr e, Fintype.card_sum, ih, Fintype.card_fin]
    have heven : Even (m * (m + 1)) := Nat.even_mul_succ_self m
    obtain ⟨t, ht⟩ := heven
    rw [ht]
    have hmul : (m + 1) * (m + 2) = 2 * (t + m + 1) := by linarith
    rw [hmul]
    omega

/-- The complete graph $H_m = K_{m(m+1)/2}$ on `TriIdx m`. -/
def broadcastSubH (m : ℕ) : SimpleGraph (TriIdx m) := completeGraph (TriIdx m)

/-- The supergraph $G_m$ on `TriIdx m ⊕ Fin m`: `TriIdx m` induces the clique $H_m$, `Fin m` is an
independent set $\{u_0, \dots, u_{m-1}\}$, and $u_i$ is adjacent to $w_{r, c}$ iff
$r = i \lor c = i$. -/
def broadcastSuperG (m : ℕ) : SimpleGraph (TriIdx m ⊕ Fin m) where
  Adj x y :=
    match x, y with
    | .inl p, .inl q => p ≠ q
    | .inr _, .inr _ => False
    | .inl p, .inr i => p.1.1 = i ∨ p.1.2 = i
    | .inr i, .inl p => p.1.1 = i ∨ p.1.2 = i
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact Ne.symm h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> [exact h rfl; exact h]⟩

/-- Canonical induced graph embedding `broadcastSubH m ↪g broadcastSuperG m`. -/
def broadcastSubH_emb (m : ℕ) : broadcastSubH m ↪g broadcastSuperG m where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

private lemma connected_broadcastSuperG {m : ℕ} (hm : 1 ≤ m) :
    (broadcastSuperG m).Connected := by
  let diag0 : TriIdx m := ⟨(⟨0, hm⟩, ⟨0, hm⟩), le_rfl⟩
  refine { preconnected := fun x y ↦ ?_, nonempty := ⟨.inl diag0⟩ }
  have reach0 : ∀ v : TriIdx m ⊕ Fin m, (broadcastSuperG m).Reachable v (.inl diag0) := by
    rintro (p | i)
    · by_cases hp : p = diag0
      · subst hp; exact Reachable.refl _
      · exact Adj.reachable (by simpa [broadcastSuperG] using hp)
    · let diagi : TriIdx m := ⟨(i, i), le_rfl⟩
      have h1 : (broadcastSuperG m).Reachable (.inr i) (.inl diagi) :=
        Adj.reachable (by simp [broadcastSuperG, diagi])
      by_cases hi0 : diagi = diag0
      · exact hi0 ▸ h1
      · exact h1.trans (Adj.reachable (by simpa [broadcastSuperG] using hi0))
  exact (reach0 x).trans (reach0 y).symm

private lemma dist_broadcastSuperG_inr_inl {m : ℕ} (i : Fin m) (p : TriIdx m) :
    (broadcastSuperG m).dist (.inr i) (.inl p) =
      if p.1.1 = i ∨ p.1.2 = i then 1 else 2 := by
  have hm : 1 ≤ m := Nat.one_le_of_lt i.2
  have hconn := connected_broadcastSuperG hm
  split_ifs with h
  · exact dist_eq_one_iff_adj.mpr (by simpa [broadcastSuperG] using h)
  · apply le_antisymm
    · let diagi : TriIdx m := ⟨(i, i), le_rfl⟩
      have hp_ne : diagi ≠ p := fun heq ↦ h (Or.inl (congrArg (fun q : TriIdx m ↦ q.1.1) heq).symm)
      have ha1 : (broadcastSuperG m).Adj (.inr i) (.inl diagi) := by simp [broadcastSuperG, diagi]
      have ha2 : (broadcastSuperG m).Adj (.inl diagi) (.inl p) := hp_ne
      exact (broadcastSuperG m).dist_le (Walk.cons ha1 (Walk.cons ha2 Walk.nil))
    · by_contra hlt
      rcases Nat.eq_zero_or_pos ((broadcastSuperG m).dist (.inr i) (.inl p)) with h0 | _
      · exact absurd ((hconn _ _).dist_eq_zero_iff.mp h0) (by simp)
      · have h1 : (broadcastSuperG m).dist (.inr i) (.inl p) = 1 := by omega
        exact h (by simpa [broadcastSuperG] using dist_eq_one_iff_adj.mp h1)

private lemma dist_broadcastSuperG_inr_inr {m : ℕ} (i j : Fin m) :
    (broadcastSuperG m).dist (.inr i) (.inr j) = if i = j then 0 else 2 := by
  have hm : 1 ≤ m := Nat.one_le_of_lt i.2
  have hconn := connected_broadcastSuperG hm
  split_ifs with hij
  · subst hij; simp
  · apply le_antisymm
    · let p : TriIdx m := ⟨(max i j, min i j), min_le_max⟩
      have ha1 : (broadcastSuperG m).Adj (.inr i) (.inl p) := by
        simp only [broadcastSuperG, p]
        rcases le_total i j with hle | hle
        · exact Or.inr (min_eq_left hle)
        · exact Or.inl (max_eq_left hle)
      have ha2 : (broadcastSuperG m).Adj (.inl p) (.inr j) := by
        simp only [broadcastSuperG, p]
        rcases le_total i j with hle | hle
        · exact Or.inl (max_eq_right hle)
        · exact Or.inr (min_eq_right hle)
      exact (broadcastSuperG m).dist_le (Walk.cons ha1 (Walk.cons ha2 Walk.nil))
    · by_contra hlt
      rcases Nat.eq_zero_or_pos ((broadcastSuperG m).dist (.inr i) (.inr j)) with h0 | _
      · exact hij (Sum.inr_injective ((hconn _ _).dist_eq_zero_iff.mp h0))
      · have h1 : (broadcastSuperG m).dist (.inr i) (.inr j) = 1 := by omega
        exact absurd (dist_eq_one_iff_adj.mp h1) (by simp [broadcastSuperG])

private lemma broadcastSuperG_metricDim_le {m : ℕ} (hm : 2 ≤ m) :
    (broadcastSuperG m).metricDim ≤ m := by
  classical
  have hconn := connected_broadcastSuperG (by omega : 1 ≤ m)
  let U : Finset (TriIdx m ⊕ Fin m) := Finset.univ.image Sum.inr
  have hU_card : U.card = m := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
  have hgen : (broadcastSuperG m).IsMetricGenerator (U : Set (TriIdx m ⊕ Fin m)) := by
    rw [hconn.isMetricGenerator_iff_dist]
    intro x y hxy
    rcases x with p | i <;> rcases y with q | j
    · have hpq : p ≠ q := fun h ↦ hxy (congrArg Sum.inl h)
      have hex_i : ∃ k : Fin m, ¬ ((p.1.1 = k ∨ p.1.2 = k) ↔ (q.1.1 = k ∨ q.1.2 = k)) := by
        by_contra hsame
        push Not at hsame
        have hr_le1 : p.1.2.1 ≤ p.1.1.1 := p.2
        have hr_le2 : q.1.2.1 ≤ q.1.1.1 := q.2
        have hp1_in := (hsame p.1.1).mp (Or.inl rfl)
        have hq1_in := (hsame q.1.1).mpr (Or.inl rfl)
        have hp2_in := (hsame p.1.2).mp (Or.inr rfl)
        have hq2_in := (hsame q.1.2).mpr (Or.inr rfl)
        simp only [Fin.ext_iff] at hp1_in hq1_in hp2_in hq2_in
        exact hpq (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
      obtain ⟨k, hk⟩ := hex_i
      refine ⟨.inr k, by simp [U], ?_⟩
      rw [dist_broadcastSuperG_inr_inl, dist_broadcastSuperG_inr_inl]
      by_cases hpk : p.1.1 = k ∨ p.1.2 = k
      · have hqk : ¬ (q.1.1 = k ∨ q.1.2 = k) := fun h ↦ hk ⟨fun _ ↦ h, fun _ ↦ hpk⟩
        simp [hpk, hqk]
      · have hqk : q.1.1 = k ∨ q.1.2 = k := by_contra fun h ↦
          hk ⟨fun h1 ↦ (hpk h1).elim, fun h2 ↦ (h h2).elim⟩
        simp [hpk, hqk]
    · refine ⟨.inr j, by simp [U], ?_⟩
      rw [dist_broadcastSuperG_inr_inl, dist_broadcastSuperG_inr_inr]
      split_ifs <;> omega
    · refine ⟨.inr i, by simp [U], ?_⟩
      rw [dist_broadcastSuperG_inr_inr, dist_broadcastSuperG_inr_inl]
      split_ifs <;> omega
    · have hij : i ≠ j := fun h ↦ hxy (congrArg Sum.inr h)
      refine ⟨.inr i, by simp [U], ?_⟩
      rw [dist_broadcastSuperG_inr_inr, dist_broadcastSuperG_inr_inr]
      simp [hij]
  exact ((broadcastSuperG m).metricDim_le_of_isMetricGenerator hgen).trans_eq hU_card

private lemma broadcastSubH_metric_and_frac_eq {m : ℕ} (hm : 3 ≤ m) :
    (broadcastSubH m).Connected ∧
      (broadcastSubH m).metricDim = m * (m + 1) / 2 - 1 ∧
      (broadcastSubH m).fractionalMetricDim = ((m * (m + 1) / 2 : ℕ) : ℝ) / 2 := by
  have hcard_ge : 6 ≤ Fintype.card (TriIdx m) := by
    rw [card_triIdx]
    have : 12 ≤ m * (m + 1) := by nlinarith
    omega
  have : Nonempty (TriIdx m) := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial (TriIdx m) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨connected_top, ?_, ?_⟩
  · simpa [broadcastSubH, card_triIdx] using (metricDim_top (V := TriIdx m))
  · have htw : ∀ p : TriIdx m, (broadcastSubH m).IsTwinVertex p := fun p ↦ by
      obtain ⟨q, hpq⟩ := exists_ne p
      refine ⟨q, ((broadcastSubH m).isTwin_iff_forall_adj_of_ne p q).mpr ⟨hpq.symm, ?_⟩⟩
      intro w hwp hwq
      simp [broadcastSubH, hwp.symm, hwq.symm]
    have heq : (broadcastSubH m).fractionalMetricDim = (Fintype.card (TriIdx m) : ℝ) / 2 := by
        apply le_antisymm (broadcastSubH m).fractionalMetricDim_le_half_card
        refine (broadcastSubH m).le_fractionalMetricDim_of_forall fun g hg ↦ ?_
        have hp : ∀ x ∈ (Finset.univ : Finset (TriIdx m)),
            ∀ y ∈ (Finset.univ : Finset (TriIdx m)), x ≠ y → 1 ≤ g x + g y :=
          fun x _ y _ hxy ↦ hg.one_le_add_of_isTwin
            (((broadcastSubH m).isTwin_iff_forall_adj_of_ne x y).mpr
              ⟨hxy, fun w hwx hwy ↦ by simp [broadcastSubH, hwx.symm, hwy.symm]⟩)
        simpa using half_card_le_sum_of_forall_one_le_add (by simp; omega) hp
    rw [heq, card_triIdx]

/-- There exist finite connected graphs $G$ and $H$ with $H \sqsubseteq G$ such that the ratio
$\dim(H) / \dim(G)$ is arbitrarily large. -/
theorem exists_isContained_metricDim_ratio_gt (M : ℝ) :
    ∃ (W V : Type) (_ : Fintype W) (_ : Fintype V) (H : SimpleGraph W) (G : SimpleGraph V),
      H.Connected ∧ G.Connected ∧ (H ⊑ G) ∧ 0 < G.metricDim ∧
      M < (H.metricDim : ℝ) / (G.metricDim : ℝ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 1)
  let m := 4 * k + 3
  have hm : 3 ≤ m := by omega
  obtain ⟨hH_conn, hH_dim, -⟩ := broadcastSubH_metric_and_frac_eq hm
  have hG_conn := connected_broadcastSuperG (m := m) (by omega)
  have hG_le := broadcastSuperG_metricDim_le (m := m) (by omega)
  have hG_pos : 0 < (broadcastSuperG m).metricDim := by
    have hcard : 2 ≤ Fintype.card (TriIdx m ⊕ Fin m) := by simp; omega
    have h1 := (fracdim_bounds (broadcastSuperG m) hcard).1
    have hle := (broadcastSuperG m).fractionalMetricDim_le_metricDim
    have : (1 : ℝ) ≤ ((broadcastSuperG m).metricDim : ℝ) := h1.trans hle
    exact_mod_cast this
  refine ⟨TriIdx m, TriIdx m ⊕ Fin m, inferInstance, inferInstance, broadcastSubH m,
    broadcastSuperG m, hH_conn, hG_conn, ⟨(broadcastSubH_emb m).toCopy⟩, hG_pos, ?_⟩
  rw [hH_dim]
  have hM_lt : M < (k : ℝ) := (le_max_left M 1).trans_lt hk
  have hG_posR : (0 : ℝ) < ((broadcastSuperG m).metricDim : ℝ) := by exact_mod_cast hG_pos
  have hG_leR : ((broadcastSuperG m).metricDim : ℝ) ≤ (m : ℝ) := by exact_mod_cast hG_le
  have hH_ge_nat : m * k + m ≤ m * (m + 1) / 2 - 1 := by
    have hev : Even (m * (m + 1)) := Nat.even_mul_succ_self m
    obtain ⟨t, ht⟩ := hev
    have h1 : m * (m + 1) / 2 = t := by rw [ht]; omega
    rw [h1]
    have h2 : 2 * (m * k + m + 1) ≤ m * (m + 1) := by dsimp [m]; nlinarith
    omega
  have hH_geR : (m : ℝ) * (k : ℝ) + (m : ℝ) ≤ ((m * (m + 1) / 2 - 1 : ℕ) : ℝ) := by
    exact_mod_cast hH_ge_nat
  rw [lt_div_iff₀ hG_posR]
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  nlinarith

/-- There exist finite connected graphs $G$ and $H$ with $H \sqsubseteq G$ such that the ratio
$\dim_f(H) / \dim_f(G)$ is arbitrarily large. -/
theorem exists_isContained_fractionalMetricDim_ratio_gt (M : ℝ) :
    ∃ (W V : Type) (_ : Fintype W) (_ : Fintype V) (H : SimpleGraph W) (G : SimpleGraph V),
      H.Connected ∧ G.Connected ∧ (H ⊑ G) ∧ 0 < G.fractionalMetricDim ∧
      M < H.fractionalMetricDim / G.fractionalMetricDim := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max M 1)
  let m := 4 * k + 3
  have hm : 3 ≤ m := by omega
  obtain ⟨hH_conn, -, hH_fdim⟩ := broadcastSubH_metric_and_frac_eq hm
  have hG_conn := connected_broadcastSuperG (m := m) (by omega)
  have hG_le : (broadcastSuperG m).fractionalMetricDim ≤ (m : ℝ) :=
    (obs_frac_a (broadcastSuperG m)).trans
      (by exact_mod_cast broadcastSuperG_metricDim_le (by omega))
  have hG_ge1 : 1 ≤ (broadcastSuperG m).fractionalMetricDim :=
    (fracdim_bounds (broadcastSuperG m) (by simp; omega)).1
  have hG_pos : 0 < (broadcastSuperG m).fractionalMetricDim := by linarith
  refine ⟨TriIdx m, TriIdx m ⊕ Fin m, inferInstance, inferInstance, broadcastSubH m,
    broadcastSuperG m, hH_conn, hG_conn, ⟨(broadcastSubH_emb m).toCopy⟩, hG_pos, ?_⟩
  rw [hH_fdim, lt_div_iff₀ hG_pos]
  have hM_lt : M < (k : ℝ) := (le_max_left M 1).trans_lt hk
  have hev : Even (m * (m + 1)) := Nat.even_mul_succ_self m
  obtain ⟨t, ht⟩ := hev
  have hdiv : m * (m + 1) / 2 = t := by rw [ht]; omega
  have htR : (2 : ℝ) * (t : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
    have : 2 * t = m * (m + 1) := by omega
    exact_mod_cast this
  rw [hdiv]
  have hm_eq : (m : ℝ) = 4 * (k : ℝ) + 3 := by dsimp [m]; push_cast; ring
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

end BroadcastSubgraphRatio

/-! ### 3. Strict Subgraph Non-Monotonicity and Unbounded Differences for $\mathrm{edim}$ and
$\mathrm{edim}_f$ -/

section EdgeDimSubgraphNonMonotonicity

/-- The $11$-vertex graph $G$ on `Fin 11` containing $K_{4,2}$ induced on `{0..5}` (`{0..3}` and
`{4, 5}`) with $\mathrm{edim}(G) \le 3 < 4 = \mathrm{edim}(K_{4,2})$. -/
@[expose] def fig4Graph : SimpleGraph (Fin 11) where
  Adj u v :=
    ((u == 4 && v == 0) || (u == 0 && v == 4) ||
     (u == 0 && v == 5) || (u == 5 && v == 0) ||
     (u == 4 && v == 1) || (u == 1 && v == 4) ||
     (u == 1 && v == 5) || (u == 5 && v == 1) ||
     (u == 4 && v == 2) || (u == 2 && v == 4) ||
     (u == 2 && v == 5) || (u == 5 && v == 2) ||
     (u == 4 && v == 3) || (u == 3 && v == 4) ||
     (u == 3 && v == 5) || (u == 5 && v == 3) ||
     (u == 2 && v == 6) || (u == 6 && v == 2) ||
     (u == 6 && v == 3) || (u == 3 && v == 6) ||
     (u == 1 && v == 10) || (u == 10 && v == 1) ||
     (u == 10 && v == 9) || (u == 9 && v == 10) ||
     (u == 9 && v == 7) || (u == 7 && v == 9) ||
     (u == 7 && v == 8) || (u == 8 && v == 7) ||
     (u == 8 && v == 5) || (u == 5 && v == 8) ||
     (u == 7 && v == 3) || (u == 3 && v == 7)) = true
  symm.symm u v := by revert u v; decide
  loopless.irrefl u := by revert u; decide

/-- Decidable adjacency instance for `fig4Graph`. -/
instance instDecidableRelFig4GraphAdj : DecidableRel fig4Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = true))

private def fig4Dist : Fin 11 → Fin 11 → ℕ
  | 0 => ![0, 2, 2, 2, 1, 1, 3, 3, 2, 4, 3]
  | 1 => ![2, 0, 2, 2, 1, 1, 3, 3, 2, 2, 1]
  | 2 => ![2, 2, 0, 2, 1, 1, 1, 3, 2, 4, 3]
  | 3 => ![2, 2, 2, 0, 1, 1, 1, 1, 2, 2, 3]
  | 4 => ![1, 1, 1, 1, 0, 2, 2, 2, 3, 3, 2]
  | 5 => ![1, 1, 1, 1, 2, 0, 2, 2, 1, 3, 2]
  | 6 => ![3, 3, 1, 1, 2, 2, 0, 2, 3, 3, 4]
  | 7 => ![3, 3, 3, 1, 2, 2, 2, 0, 1, 1, 2]
  | 8 => ![2, 2, 2, 2, 3, 1, 3, 1, 0, 2, 3]
  | 9 => ![4, 2, 4, 2, 3, 3, 3, 1, 2, 0, 1]
  | 10 => ![3, 1, 3, 3, 2, 2, 4, 2, 3, 1, 0]

private lemma fig4Graph_connected_and_dist :
    fig4Graph.Connected ∧ ∀ u v : Fin 11, fig4Graph.dist u v = fig4Dist u v :=
  connected_and_dist_eq_of_step fig4Graph fig4Dist (by decide)
    (fun u v huv ↦ by revert u v huv; decide)
    (fun u w v hadj ↦ by revert u w v hadj; decide)

/-- Induced embedding of $K_{4,2}$ onto `{0..5}` inside `fig4Graph`. -/
def fig4SubK42Emb : completeBipartiteGraph (Fin 4) (Fin 2) ↪g fig4Graph where
  toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨j.1 + 4, by omega⟩)
  inj' := by
    rintro (i₁ | j₁) (i₂ | j₂) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  map_rel_iff' := by
    rintro (i₁ | j₁) (i₂ | j₂)
    · have hnot : ¬ (completeBipartiteGraph (Fin 4) (Fin 2)).Adj (.inl i₁) (.inl i₂) := by simp
      change fig4Graph.Adj ⟨i₁.1, _⟩ ⟨i₂.1, _⟩ ↔ _
      simp only [hnot, iff_false]
      fin_cases i₁ <;> fin_cases i₂ <;> decide
    · have hadj : (completeBipartiteGraph (Fin 4) (Fin 2)).Adj (.inl i₁) (.inr j₂) :=
        Or.inl ⟨rfl, rfl⟩
      change fig4Graph.Adj ⟨i₁.1, _⟩ ⟨j₂.1 + 4, _⟩ ↔ _
      simp only [hadj, iff_true]
      fin_cases i₁ <;> fin_cases j₂ <;> decide
    · have hadj : (completeBipartiteGraph (Fin 4) (Fin 2)).Adj (.inr j₁) (.inl i₂) :=
        Or.inr ⟨rfl, rfl⟩
      change fig4Graph.Adj ⟨j₁.1 + 4, _⟩ ⟨i₂.1, _⟩ ↔ _
      simp only [hadj, iff_true]
      fin_cases j₁ <;> fin_cases i₂ <;> decide
    · have hnot : ¬ (completeBipartiteGraph (Fin 4) (Fin 2)).Adj (.inr j₁) (.inr j₂) := by simp
      change fig4Graph.Adj ⟨j₁.1 + 4, _⟩ ⟨j₂.1 + 4, _⟩ ↔ _
      simp only [hnot, iff_false]
      fin_cases j₁ <;> fin_cases j₂ <;> decide

private def fig4EdgeVec : Fin 16 → Fin 11 × Fin 11 :=
  ![(4, 0), (0, 5), (4, 1), (1, 5), (4, 2), (2, 5), (4, 3), (3, 5),
    (2, 6), (6, 3), (1, 10), (10, 9), (9, 7), (7, 8), (8, 5), (7, 3)]

private lemma fig4Graph_edgeMetricDim_le_three : fig4Graph.edgeMetricDim ≤ 3 := by
  obtain ⟨hconn, hdist⟩ := fig4Graph_connected_and_dist
  let S : Finset (Fin 11) := {9, 6, 8}
  have hcard : S.card = 3 := by decide
  have hedge_idx : ∀ a b : Fin 11, fig4Graph.Adj a b →
      ∃ k : Fin 16, s(a, b) = s((fig4EdgeVec k).1, (fig4EdgeVec k).2) := by
    intro a b hab
    have hcases : ∃ k : Fin 16, (a = (fig4EdgeVec k).1 ∧ b = (fig4EdgeVec k).2) ∨
        (a = (fig4EdgeVec k).2 ∧ b = (fig4EdgeVec k).1) := by
      revert a b hab; decide
    obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hcases
    · exact ⟨k, rfl⟩
    · exact ⟨k, Sym2.eq_swap⟩
  let code16 : Fin 16 → ℕ × ℕ × ℕ := fun k ↦
    (min (fig4Dist 9 (fig4EdgeVec k).1) (fig4Dist 9 (fig4EdgeVec k).2),
     min (fig4Dist 6 (fig4EdgeVec k).1) (fig4Dist 6 (fig4EdgeVec k).2),
     min (fig4Dist 8 (fig4EdgeVec k).1) (fig4Dist 8 (fig4EdgeVec k).2))
  have hinj16 : Function.Injective code16 := by intro k₁ k₂ h; revert k₁ k₂ h; decide
  have hgen : fig4Graph.IsEdgeMetricGenerator (S : Set (Fin 11)) := by
    rw [hconn.isEdgeMetricGenerator_iff_dist]
    rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hne
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        obtain ⟨k₁, hk₁⟩ := hedge_idx a₁ b₁ he₁
        obtain ⟨k₂, hk₂⟩ := hedge_idx a₂ b₂ he₂
        have hk_ne : k₁ ≠ k₂ := fun hEq ↦ hne (Subtype.ext (by dsimp only; rw [hk₁, hk₂, hEq]))
        have hc_ne := hinj16.ne hk_ne
        have htri_ne :
            (fig4Graph.edgeDist 9 s(a₁, b₁), fig4Graph.edgeDist 6 s(a₁, b₁),
             fig4Graph.edgeDist 8 s(a₁, b₁)) ≠
            (fig4Graph.edgeDist 9 s(a₂, b₂), fig4Graph.edgeDist 6 s(a₂, b₂),
             fig4Graph.edgeDist 8 s(a₂, b₂)) := by
          rw [hk₁, hk₂]
          simpa [SimpleGraph.edgeDist_def, Sym2.lift_mk, hdist, code16] using hc_ne
        by_cases h9 : fig4Graph.edgeDist 9 s(a₁, b₁) = fig4Graph.edgeDist 9 s(a₂, b₂)
        · by_cases h6 : fig4Graph.edgeDist 6 s(a₁, b₁) = fig4Graph.edgeDist 6 s(a₂, b₂)
          · exact ⟨8, by simp [S], fun h8 ↦ htri_ne (Prod.ext h9 (Prod.ext h6 h8))⟩
          · exact ⟨6, by simp [S], h6⟩
        · exact ⟨9, by simp [S], h9⟩
  exact (fig4Graph.edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans_eq hcard

private lemma connected_k42 : (completeBipartiteGraph (Fin 4) (Fin 2)).Connected :=
  { preconnected := fun x y ↦ by
      let H := completeBipartiteGraph (Fin 4) (Fin 2)
      rcases x with i | j <;> rcases y with k | l
      · exact (Adj.reachable (show H.Adj (.inl i) (.inr 0) from Or.inl ⟨rfl, rfl⟩)).trans
          (Adj.reachable (show H.Adj (.inr 0) (.inl k) from Or.inr ⟨rfl, rfl⟩))
      · exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)
      · exact Adj.reachable (Or.inr ⟨rfl, rfl⟩)
      · exact (Adj.reachable (show H.Adj (.inr j) (.inl 0) from Or.inr ⟨rfl, rfl⟩)).trans
          (Adj.reachable (show H.Adj (.inl 0) (.inr l) from Or.inl ⟨rfl, rfl⟩))
    nonempty := ⟨.inl 0⟩ }

private lemma four_le_edgeMetricDim_k42 :
    4 ≤ (completeBipartiteGraph (Fin 4) (Fin 2)).edgeMetricDim := by
  classical
  let H := completeBipartiteGraph (Fin 4) (Fin 2)
  have hH_conn : H.Connected := connected_k42
  have hcard_H : 3 ≤ Fintype.card (Fin 4 ⊕ Fin 2) := by decide
  obtain ⟨S, hcardS, hS⟩ := H.exists_finset_card_eq_edgeMetricDim
  rw [← hcardS]
  let A : Finset (Fin 4 ⊕ Fin 2) := Finset.univ.image Sum.inl
  let B : Finset (Fin 4 ⊕ Fin 2) := Finset.univ.image Sum.inr
  have hA_sdiff : (A \ S).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx).1
    obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hy).1
    have htw : H.IsTwin (.inl i₁) (.inl i₂) :=
      (H.isTwin_iff_forall_adj_of_ne _ _).mpr ⟨hne, fun w _ _ ↦ by
        rcases w with k | l <;> simp [H]⟩
    obtain ⟨u, huS, hu_pair⟩ := obs_twin_b hH_conn hcard_H htw hS
    rcases hu_pair with rfl | rfl
    · exact (Finset.mem_sdiff.mp hx).2 huS
    · exact (Finset.mem_sdiff.mp hy).2 huS
  have hB_sdiff : (B \ S).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    by_contra hne
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx).1
    obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hy).1
    have htw : H.IsTwin (.inr j₁) (.inr j₂) :=
      (H.isTwin_iff_forall_adj_of_ne _ _).mpr ⟨hne, fun w _ _ ↦ by
        rcases w with k | l <;> simp [H]⟩
    obtain ⟨u, huS, hu_pair⟩ := obs_twin_b hH_conn hcard_H htw hS
    rcases hu_pair with rfl | rfl
    · exact (Finset.mem_sdiff.mp hx).2 huS
    · exact (Finset.mem_sdiff.mp hy).2 huS
  have hA_card : A.card = 4 := by decide
  have hB_card : B.card = 2 := by decide
  have hdisj : Disjoint (A ∩ S) (B ∩ S) := by
    refine Finset.disjoint_left.mpr fun u huA huB ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp huA).1
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finset.mem_inter.mp huB).1
    cases hj
  have hAS : 3 ≤ (A ∩ S).card := by
    have := Finset.card_sdiff_add_card_inter A S; omega
  have hBS : 1 ≤ (B ∩ S).card := by
    have := Finset.card_sdiff_add_card_inter B S; omega
  have hsub : (A ∩ S) ∪ (B ∩ S) ⊆ S :=
    Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hle
  omega

/-- Edge metric dimension is not monotone with respect to subgraph containment: there exist finite
connected graphs $G$ and $H$ with $H \sqsubseteq G$ and $\mathrm{edim}(G) < \mathrm{edim}(H)$. -/
theorem exists_isContained_edgeMetricDim_lt :
    ∃ (W V : Type) (_ : Fintype W) (_ : Fintype V) (H : SimpleGraph W) (G : SimpleGraph V),
      H.Connected ∧ G.Connected ∧ (H ⊑ G) ∧ G.edgeMetricDim < H.edgeMetricDim :=
  ⟨Fin 4 ⊕ Fin 2, Fin 11, inferInstance, inferInstance, completeBipartiteGraph (Fin 4) (Fin 2),
    fig4Graph, connected_k42, fig4Graph_connected_and_dist.1,
    ⟨fig4SubK42Emb.toCopy⟩, lt_of_le_of_lt fig4Graph_edgeMetricDim_le_three
      (lt_of_lt_of_le (by omega : 3 < 4) four_le_edgeMetricDim_k42)⟩

/-! #### Infinite Family Separating $\mathrm{edim}(H_k) - \mathrm{edim}(G_k)$ and
$\mathrm{edim}_f(H_k) - \mathrm{edim}_f(G_k)$ -/

private lemma dist_eq_of_source_step {α : Type*} (G : SimpleGraph α) (s : α) (d : α → ℕ)
    (hzero : d s = 0)
    (hstep : ∀ v : α, v ≠ s → ∃ w : α, G.Adj w v ∧ d v = d w + 1)
    (hlip : ∀ u v : α, G.Adj u v → d v ≤ d u + 1) :
    G.Connected ∧ ∀ v : α, G.dist s v = d v := by
  have hwalk : ∀ m : ℕ, ∀ v : α, d v = m → ∃ p : G.Walk s v, p.length = m := by
    intro m
    induction m with
    | zero =>
      intro v hv0
      by_cases hvs : v = s
      · subst hvs; exact ⟨Walk.nil, rfl⟩
      · obtain ⟨w, -, hEq⟩ := hstep v hvs; omega
    | succ m ih =>
      intro v hvm
      have hvs : v ≠ s := fun h ↦ by subst h; omega
      obtain ⟨w, hwv, hEq⟩ := hstep v hvs
      obtain ⟨p, hp⟩ := ih w (by omega)
      exact ⟨p.append hwv.toWalk, by simp [hp]⟩
  have hconn : G.Connected :=
    { preconnected := fun x y ↦
        let ⟨px, _⟩ := hwalk (d x) x rfl
        let ⟨py, _⟩ := hwalk (d y) y rfl
        px.reachable.symm.trans py.reachable
      nonempty := ⟨s⟩ }
  refine ⟨hconn, fun v ↦ le_antisymm ?_ ?_⟩
  · obtain ⟨p, hp⟩ := hwalk (d v) v rfl
    exact hp ▸ G.dist_le p
  · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist s v
    rw [← hp]
    clear hp
    have hind : ∀ {x y : α} (q : G.Walk x y), d y ≤ d x + q.length := by
      intro x y q
      induction q with
      | nil => simp
      | @cons a b c hadj r ihr =>
        have hab := hlip a b hadj
        simp only [Walk.length_cons]
        omega
    simpa [hzero] using hind p

/-- The blowup-path graph $H_k$ on `Fin (3 * k) × Bool` ($x_r = (r, \mathrm{false})$,
$y_r = (r, \mathrm{true})$), with edges between consecutive columns $|r - s| = 1$. -/
def edimDiffSubH (k : ℕ) : SimpleGraph (Fin (3 * k) × Bool) where
  Adj u v := u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by omega⟩

private lemma edimDiffSubH_connected_and_dist {k : ℕ} (hk : 1 ≤ k) (s : Fin (3 * k) × Bool) :
    (edimDiffSubH k).Connected ∧
      ∀ v : Fin (3 * k) × Bool, (edimDiffSubH k).dist s v =
        if v.1 = s.1 then (if v.2 = s.2 then 0 else 2)
        else max v.1.1 s.1.1 - min v.1.1 s.1.1 := by
  let d : Fin (3 * k) × Bool → ℕ := fun v ↦
    if v.1 = s.1 then (if v.2 = s.2 then 0 else 2)
    else max v.1.1 s.1.1 - min v.1.1 s.1.1
  refine dist_eq_of_source_step (edimDiffSubH k) s d (by simp [d]) ?_ ?_
  · intro v hvs
    by_cases hr : v.1 = s.1
    · have hb : v.2 ≠ s.2 := fun hb_eq ↦ hvs (Prod.ext hr hb_eq)
      by_cases hs0 : s.1.1 = 0
      · let w : Fin (3 * k) × Bool := (⟨1, by omega⟩, s.2)
        have hws : w.1 ≠ s.1 := fun h ↦ by have := congrArg Fin.val h; dsimp [w] at this; omega
        refine ⟨w, Or.inr (by dsimp [w]; omega), ?_⟩
        simp only [d, hr, hb, ↓reduceIte, hws]
        dsimp [w]; omega
      · let w : Fin (3 * k) × Bool := (⟨s.1.1 - 1, by omega⟩, s.2)
        have hws : w.1 ≠ s.1 := fun h ↦ by have := congrArg Fin.val h; dsimp [w] at this; omega
        refine ⟨w, Or.inl (by dsimp [w]; rw [hr]; omega), ?_⟩
        simp only [d, hr, hb, ↓reduceIte, hws]
        dsimp [w]; omega
    · have hr_val : v.1.1 ≠ s.1.1 := Fin.val_ne_of_ne hr
      by_cases hlt : v.1.1 < s.1.1
      · let w : Fin (3 * k) × Bool := (⟨v.1.1 + 1, by omega⟩, s.2)
        refine ⟨w, Or.inr rfl, ?_⟩
        simp only [d, hr, ↓reduceIte]
        have hs_lt := s.1.2
        have hv_lt := v.1.2
        by_cases hws : w.1 = s.1
        · have hwv : v.1.1 + 1 = s.1.1 := congrArg Fin.val hws
          simp only [hws, ↓reduceIte]; dsimp [w]; simp only [↓reduceIte]; omega
        · have hwv : v.1.1 + 1 ≠ s.1.1 := Fin.val_ne_of_ne hws
          simp only [hws, ↓reduceIte]; dsimp [w]; omega
      · let w : Fin (3 * k) × Bool := (⟨v.1.1 - 1, by omega⟩, s.2)
        refine ⟨w, Or.inl (by dsimp [w]; omega), ?_⟩
        simp only [d, hr, ↓reduceIte]
        have hs_lt := s.1.2
        have hv_lt := v.1.2
        by_cases hws : w.1 = s.1
        · have hwv : v.1.1 - 1 = s.1.1 := congrArg Fin.val hws
          simp only [hws, ↓reduceIte]; dsimp [w]; simp only [↓reduceIte]; omega
        · have hwv : v.1.1 - 1 ≠ s.1.1 := Fin.val_ne_of_ne hws
          simp only [hws, ↓reduceIte]; dsimp [w]; omega
  · intro u v hadj
    change u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1 at hadj
    dsimp only [d]
    simp only [Fin.ext_iff]
    split_ifs <;> omega

/-- For every $k \ge 2$, $\mathrm{edim}(H_k) = 3k$ and $\mathrm{edim}_f(H_k) = 3k$. -/
theorem edimDiffSubH_edim_and_edim_frac_eq {k : ℕ} (hk : 2 ≤ k) :
    (edimDiffSubH k).Connected ∧
      (edimDiffSubH k).edgeMetricDim = 3 * k ∧
      (edimDiffSubH k).fractionalEdgeMetricDim = (3 * k : ℝ) := by
  classical
  have hconn := (edimDiffSubH_connected_and_dist (k := k) (by omega) (⟨0, by omega⟩, false)).1
  have hdist : ∀ (r : Fin (3 * k)) (v : Fin (3 * k) × Bool),
      (edimDiffSubH k).dist (r, false) v =
        if v.1 = r then (if v.2 = false then 0 else 2)
        else max v.1.1 r.1 - min v.1.1 r.1 :=
    fun r v ↦ (edimDiffSubH_connected_and_dist (by omega) (r, false)).2 v
  -- Lower bound 3k ≤ edim_f(H_k) via twins (r, false), (r, true)
  have hcard_H : 3 ≤ Fintype.card (Fin (3 * k) × Bool) := by simp; omega
  have hfrac_ge : (3 * k : ℝ) ≤ (edimDiffSubH k).fractionalEdgeMetricDim := by
    refine (edimDiffSubH k).le_fractionalEdgeMetricDim_of_forall fun h hh ↦ ?_
    have htw_pair : ∀ r : Fin (3 * k), 1 ≤ h (r, false) + h (r, true) := fun r ↦ by
      have htw : (edimDiffSubH k).IsTwin (r, false) (r, true) :=
        ((edimDiffSubH k).isTwin_iff_forall_adj_of_ne _ _).mpr
          ⟨by simp, fun w _ _ ↦ Iff.rfl⟩
      exact obs_twin_d hconn hcard_H htw hh
    have hsum_univ : ∑ v : Fin (3 * k) × Bool, h v =
        ∑ r : Fin (3 * k), (h (r, false) + h (r, true)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [add_comm]
    have hge : (3 * k : ℝ) ≤ ∑ r : Fin (3 * k), (h (r, false) + h (r, true)) := by
      calc (3 * k : ℝ) = ∑ _r : Fin (3 * k), (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun r _ ↦ htw_pair r
    linarith
  -- Upper bound edim(H_k) ≤ 3k via S = {(r, false) | r : Fin (3*k)}
  let S : Finset (Fin (3 * k) × Bool) := Finset.univ.image (fun r : Fin (3 * k) ↦ (r, false))
  have hS_card : S.card = 3 * k := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Finset.card_univ,
      Fintype.card_fin]
  have edge_canon : ∀ e : (edimDiffSubH k).edgeSet,
      ∃ (r : ℕ) (hr : r + 1 < 3 * k) (b₁ b₂ : Bool),
        e.1 = s((⟨r, by omega⟩, b₁), (⟨r + 1, hr⟩, b₂)) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      dsimp only
      rcases he with huv | hvu
      · have hr : u.1.1 + 1 < 3 * k := huv ▸ v.1.2
        have hu : u = (⟨u.1.1, by omega⟩, u.2) := rfl
        have hv : v = (⟨u.1.1 + 1, hr⟩, v.2) := Prod.ext (Fin.ext huv.symm) rfl
        exact ⟨u.1.1, hr, u.2, v.2, congrArg₂ (fun a b ↦ s(a, b)) hu hv⟩
      · have hr : v.1.1 + 1 < 3 * k := hvu ▸ u.1.2
        have hv : v = (⟨v.1.1, by omega⟩, v.2) := rfl
        have hu : u = (⟨v.1.1 + 1, hr⟩, u.2) := Prod.ext (Fin.ext hvu.symm) rfl
        exact ⟨v.1.1, hr, v.2, u.2,
          Sym2.eq_swap.trans (congrArg₂ (fun a b ↦ s(a, b)) hv hu)⟩
  have hgenS : (edimDiffSubH k).IsEdgeMetricGenerator (S : Set (Fin (3 * k) × Bool)) := by
    rw [hconn.isEdgeMetricGenerator_iff_dist]
    intro e₁ e₂ hne
    obtain ⟨r₁, hr₁, b₁, b₂, he1⟩ := edge_canon e₁
    obtain ⟨r₂, hr₂, c₁, c₂, he2⟩ := edge_canon e₂
    have eval_left : ∀ (s r : ℕ) (hs : s < 3 * k) (hr : r + 1 < 3 * k) (p q : Bool), s < r →
        (edimDiffSubH k).edgeDist (⟨s, hs⟩, false)
          s((⟨r, by omega⟩, p), (⟨r + 1, hr⟩, q)) = r - s := by
      intro s r hs hr p q hsr
      simp only [SimpleGraph.edgeDist_def, Sym2.lift_mk, hdist]
      have hne1 : (⟨r, by omega⟩ : Fin (3 * k)) ≠ ⟨s, hs⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hne2 : (⟨r + 1, hr⟩ : Fin (3 * k)) ≠ ⟨s, hs⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hne1, hne2, ↓reduceIte]
      omega
    have eval_right : ∀ (s r : ℕ) (hs : s < 3 * k) (hr : r + 1 < 3 * k) (p q : Bool), r + 1 < s →
        (edimDiffSubH k).edgeDist (⟨s, hs⟩, false)
          s((⟨r, by omega⟩, p), (⟨r + 1, hr⟩, q)) = s - (r + 1) := by
      intro s r hs hr p q hrs
      simp only [SimpleGraph.edgeDist_def, Sym2.lift_mk, hdist]
      have hne1 : (⟨r, by omega⟩ : Fin (3 * k)) ≠ ⟨s, hs⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hne2 : (⟨r + 1, hr⟩ : Fin (3 * k)) ≠ ⟨s, hs⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hne1, hne2, ↓reduceIte]
      omega
    by_cases hr_eq : r₁ = r₂
    · subst hr_eq
      have hbc_ne : (b₁, b₂) ≠ (c₁, c₂) := fun h ↦ by
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        exact hne (Subtype.ext (he1.trans he2.symm))
      by_cases hb1 : b₁ = c₁
      · subst hb1
        have hb2 : b₂ ≠ c₂ := fun h ↦ hbc_ne (congrArg _ h)
        refine ⟨(⟨r₁ + 1, hr₁⟩, false), by simp [S], ?_⟩
        rw [he1, he2]
        simp only [SimpleGraph.edgeDist_def, Sym2.lift_mk, hdist]
        have hne_r : (⟨r₁, by omega⟩ : Fin (3 * k)) ≠ ⟨r₁ + 1, hr₁⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        simp only [hne_r, ↓reduceIte]
        cases b₂ <;> cases c₂ <;>
          first | exact (hb2 rfl).elim | (dsimp; omega)
      · refine ⟨(⟨r₁, by omega⟩, false), by simp [S], ?_⟩
        rw [he1, he2]
        simp only [SimpleGraph.edgeDist_def, Sym2.lift_mk, hdist]
        have hne_r : (⟨r₁ + 1, hr₁⟩ : Fin (3 * k)) ≠ ⟨r₁, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        simp only [hne_r, ↓reduceIte]
        cases b₁ <;> cases c₁ <;>
          first | exact (hb1 rfl).elim | (dsimp; omega)
    · -- Distinct columns r₁ ≠ r₂: check s = 0, s = 3k - 1, or s = 2
      by_cases h0 : 0 < min r₁ r₂
      · refine ⟨(⟨0, by omega⟩, false), by simp [S], ?_⟩
        rw [he1, he2, eval_left 0 r₁ (by omega) hr₁ b₁ b₂ (by omega),
          eval_left 0 r₂ (by omega) hr₂ c₁ c₂ (by omega)]
        omega
      · by_cases htop : max r₁ r₂ + 1 < 3 * k - 1
        · refine ⟨(⟨3 * k - 1, by omega⟩, false), by simp [S], ?_⟩
          rw [he1, he2, eval_right (3 * k - 1) r₁ (by omega) hr₁ b₁ b₂ (by omega),
            eval_right (3 * k - 1) r₂ (by omega) hr₂ c₁ c₂ (by omega)]
          omega
        · -- {r₁, r₂} = {0, 3k - 2}, separate with s = 2
          refine ⟨(⟨2, by omega⟩, false), by simp [S], ?_⟩
          rw [he1, he2]
          rcases lt_or_gt_of_ne hr_eq with hlt | hgt
          · have hr1_0 : r₁ = 0 := by omega
            have hr2_top : r₂ = 3 * k - 2 := by omega
            rw [eval_right 2 r₁ (by omega) hr₁ b₁ b₂ (by omega),
              eval_left 2 r₂ (by omega) hr₂ c₁ c₂ (by omega)]
            omega
          · have hr2_0 : r₂ = 0 := by omega
            have hr1_top : r₁ = 3 * k - 2 := by omega
            rw [eval_left 2 r₁ (by omega) hr₁ b₁ b₂ (by omega),
              eval_right 2 r₂ (by omega) hr₂ c₁ c₂ (by omega)]
            omega
  have hedim_le : (edimDiffSubH k).edgeMetricDim ≤ 3 * k :=
    ((edimDiffSubH k).edgeMetricDim_le_of_isEdgeMetricGenerator hgenS).trans_eq hS_card
  have hchain := obs_frac_b (edimDiffSubH k)
  have hedim_ge : 3 * k ≤ (edimDiffSubH k).edgeMetricDim := by
    have : (3 * k : ℝ) ≤ ((edimDiffSubH k).edgeMetricDim : ℝ) := hfrac_ge.trans hchain
    exact_mod_cast this
  have hedim_eq : (edimDiffSubH k).edgeMetricDim = 3 * k := le_antisymm hedim_le hedim_ge
  have hfrac_le : (edimDiffSubH k).fractionalEdgeMetricDim ≤ (3 * k : ℝ) := by
    calc (edimDiffSubH k).fractionalEdgeMetricDim ≤ ((edimDiffSubH k).edgeMetricDim : ℝ) := hchain
      _ = (3 * k : ℝ) := by exact_mod_cast hedim_eq
  exact ⟨hconn, hedim_eq, le_antisymm hfrac_le hfrac_ge⟩

/-- Vertex type `(Fin (3 * k) × Bool) ⊕ Unit ⊕ (Fin k × Fin 4)` of the supergraph $G_k$:
`.inl (r, b)` for $H_k$, `.inr (.inl ())` for $z$, and `.inr (.inr (j, t))` for $a_j, b_j, c_j, d_j$
($t = 0, 1, 2, 3$). -/
abbrev EdimDiffVert (k : ℕ) : Type := (Fin (3 * k) × Bool) ⊕ Unit ⊕ (Fin k × Fin 4)

private def edimAttachPred (r : ℕ) (j : ℕ) (t : Fin 4) : Prop :=
  (t.1 = 1 ∧ r = 3 * j) ∨ (t.1 = 0 ∧ r = 3 * j + 1) ∨ (t.1 = 3 ∧ r = 3 * j + 2)

/-- The supergraph $G_k$ obtained from $H_k$, $z$, and $k$ copies of $P_4$. -/
def edimDiffSuperG (k : ℕ) : SimpleGraph (EdimDiffVert k) where
  Adj u v :=
    match u, v with
    | .inl p, .inl q => p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1
    | .inr (.inl ()), .inl p => p.1.1 = 0
    | .inl p, .inr (.inl ()) => p.1.1 = 0
    | .inr (.inr (j₁, t₁)), .inr (.inr (j₂, t₂)) =>
        j₁ = j₂ ∧ (t₁.1 + 1 = t₂.1 ∨ t₂.1 + 1 = t₁.1)
    | .inl (r, true), .inr (.inr (j, t)) => edimAttachPred r.1 j.1 t
    | .inr (.inr (j, t)), .inl (r, true) => edimAttachPred r.1 j.1 t
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with (⟨r₁, b₁⟩ | ⟨⟨⟩⟩ | ⟨j₁, t₁⟩) <;>
      rcases v with (⟨r₂, b₂⟩ | ⟨⟨⟩⟩ | ⟨j₂, t₂⟩)
    · exact h.symm
    · exact h
    · cases b₁ <;> exact h
    · exact h
    · exact h
    · exact h
    · cases b₂ <;> exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases u with (⟨r, b⟩ | ⟨⟨⟩⟩ | ⟨j, t⟩)
    · change r.1 + 1 = r.1 ∨ r.1 + 1 = r.1 at h; omega
    · exact h
    · change j = j ∧ (t.1 + 1 = t.1 ∨ t.1 + 1 = t.1) at h; omega⟩

/-- Canonical induced graph embedding `edimDiffSubH k ↪g edimDiffSuperG k`. -/
def edimDiffSubH_emb (k : ℕ) : edimDiffSubH k ↪g edimDiffSuperG k where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

private def dzEdim {k : ℕ} : EdimDiffVert k → ℕ
  | .inr (.inl ()) => 0
  | .inl (r, _) => r.1 + 1
  | .inr (.inr (j, t)) =>
      if t.1 = 1 then 3 * j.1 + 2
      else if t.1 = 0 ∨ t.1 = 2 then 3 * j.1 + 3
      else 3 * j.1 + 4

private def daEdim {k : ℕ} (i : Fin k) : EdimDiffVert k → ℕ
  | .inr (.inl ()) => 3 * i.1 + 3
  | .inl (r, b) =>
      if r.1 < 3 * i.1 then 3 * i.1 + 2 - r.1
      else if r.1 = 3 * i.1 then 2
      else if r.1 = 3 * i.1 + 1 then (if b then 1 else 3)
      else if r.1 = 3 * i.1 + 2 then 2
      else r.1 - 3 * i.1
  | .inr (.inr (j, t)) =>
      if j = i then t.1
      else if j.1 < i.1 then
        let base := 3 * (i.1 - j.1)
        if t.1 = 3 then base + 1 else if t.1 = 1 then base + 3 else base + 2
      else
        let base := 3 * (j.1 - i.1)
        if t.1 = 1 then base + 1 else if t.1 = 3 then base + 3 else base + 2

private def dcEdim {k : ℕ} (i : Fin k) : EdimDiffVert k → ℕ
  | .inr (.inl ()) => 3 * i.1 + 3
  | .inl (r, b) =>
      if r.1 < 3 * i.1 then 3 * i.1 + 2 - r.1
      else if r.1 = 3 * i.1 then (if b then 2 else 4)
      else if r.1 = 3 * i.1 + 1 then 3
      else if r.1 = 3 * i.1 + 2 then (if b then 2 else 4)
      else r.1 - 3 * i.1
  | .inr (.inr (j, t)) =>
      if j = i then (if t.1 = 2 then 0 else if t.1 = 0 then 2 else 1)
      else if j.1 < i.1 then
        let base := 3 * (i.1 - j.1)
        if t.1 = 3 then base + 1 else if t.1 = 1 then base + 3 else base + 2
      else
        let base := 3 * (j.1 - i.1)
        if t.1 = 1 then base + 1 else if t.1 = 3 then base + 3 else base + 2

private lemma edimDiffSuperG_dist_z (k : ℕ) :
    (edimDiffSuperG k).Connected ∧
      ∀ v : EdimDiffVert k, (edimDiffSuperG k).dist (.inr (.inl ())) v = dzEdim v := by
  refine dist_eq_of_source_step (edimDiffSuperG k) (.inr (.inl ())) dzEdim rfl ?_ ?_
  · rintro (⟨r, b⟩ | ⟨⟨⟩⟩ | ⟨j, t⟩) hv
    · by_cases hr0 : r.1 = 0
      · exact ⟨.inr (.inl ()), hr0, by simp [dzEdim, hr0]⟩
      · exact ⟨.inl (⟨r.1 - 1, by omega⟩, false), Or.inl (by dsimp; omega),
          by dsimp [dzEdim]; omega⟩
    · exact (hv rfl).elim
    · fin_cases t
      · exact ⟨.inl (⟨3 * j.1 + 1, by omega⟩, true), Or.inr (Or.inl ⟨rfl, rfl⟩),
          by simp [dzEdim]⟩
      · exact ⟨.inl (⟨3 * j.1, by omega⟩, true), Or.inl ⟨rfl, rfl⟩,
          by simp [dzEdim]⟩
      · exact ⟨.inr (.inr (j, 1)), ⟨rfl, Or.inl rfl⟩, by simp [dzEdim]⟩
      · exact ⟨.inl (⟨3 * j.1 + 2, by omega⟩, true), Or.inr (Or.inr ⟨rfl, rfl⟩),
          by simp [dzEdim]⟩
  · rintro (⟨r₁, b₁⟩ | ⟨⟨⟩⟩ | ⟨j₁, t₁⟩) (⟨r₂, b₂⟩ | ⟨⟨⟩⟩ | ⟨j₂, t₂⟩) hadj
    · change r₁.1 + 1 = r₂.1 ∨ r₂.1 + 1 = r₁.1 at hadj; dsimp [dzEdim]; omega
    · change r₁.1 = 0 at hadj; dsimp [dzEdim]; omega
    · cases b₁
      · exact hadj.elim
      · change edimAttachPred r₁.1 j₂.1 t₂ at hadj
        dsimp [edimAttachPred, dzEdim] at hadj ⊢
        split_ifs <;> omega
    · change r₂.1 = 0 at hadj; dsimp [dzEdim]; omega
    · exact hadj.elim
    · exact hadj.elim
    · cases b₂
      · exact hadj.elim
      · change edimAttachPred r₂.1 j₁.1 t₁ at hadj
        dsimp [edimAttachPred, dzEdim] at hadj ⊢
        split_ifs <;> omega
    · exact hadj.elim
    · change j₁ = j₂ ∧ (t₁.1 + 1 = t₂.1 ∨ t₂.1 + 1 = t₁.1) at hadj
      rcases hadj with ⟨rfl, ht⟩
      have := t₁.2; have := t₂.2
      dsimp [dzEdim]; split_ifs <;> omega

private lemma edimDiffSuperG_dist_a {k : ℕ} (i : Fin k) :
    ∀ v : EdimDiffVert k, (edimDiffSuperG k).dist (.inr (.inr (i, 0))) v = daEdim i v := by
  have hk : 1 ≤ k := Nat.one_le_of_lt i.2
  refine (dist_eq_of_source_step (edimDiffSuperG k) (.inr (.inr (i, 0))) (daEdim i)
    (by simp [daEdim]) ?_ ?_).2
  · rintro (⟨r, b⟩ | ⟨⟨⟩⟩ | ⟨j, t⟩) hv
    · by_cases hr_lt : r.1 < 3 * i.1
      · refine ⟨.inl (⟨r.1 + 1, by omega⟩, true), Or.inr rfl, ?_⟩
        dsimp [daEdim]; split_ifs <;> omega
      · by_cases hr0 : r.1 = 3 * i.1
        · refine ⟨.inl (⟨3 * i.1 + 1, by omega⟩, true), Or.inr (by dsimp; omega), ?_⟩
          dsimp [daEdim]; split_ifs <;> omega
        · by_cases hr1 : r.1 = 3 * i.1 + 1
          · cases b
            · refine ⟨.inl (⟨3 * i.1, by omega⟩, true), Or.inl (by dsimp; omega), ?_⟩
              dsimp [daEdim]; split_ifs <;> omega
            · refine ⟨.inr (.inr (i, 0)), Or.inr (Or.inl ⟨rfl, hr1⟩), ?_⟩
              simp [daEdim, hr1]
          · refine ⟨.inl (⟨r.1 - 1, by omega⟩, true), Or.inl (by dsimp; omega), ?_⟩
            dsimp [daEdim]; split_ifs <;> omega
    · refine ⟨.inl (⟨0, by omega⟩, true), rfl, ?_⟩
      dsimp [daEdim]; split_ifs <;> omega
    · by_cases hji : j = i
      · subst hji
        have ht0 : t ≠ 0 := fun h ↦ hv (by subst h; rfl)
        fin_cases t
        · exact (ht0 rfl).elim
        · exact ⟨.inr (.inr (j, 0)), ⟨rfl, Or.inl rfl⟩, by simp [daEdim]⟩
        · exact ⟨.inr (.inr (j, 1)), ⟨rfl, Or.inl rfl⟩, by simp [daEdim]⟩
        · exact ⟨.inr (.inr (j, 2)), ⟨rfl, Or.inl rfl⟩, by simp [daEdim]⟩
      · have hj_ne : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
        by_cases hj_lt : j.1 < i.1
        · fin_cases t
          · refine ⟨.inl (⟨3 * j.1 + 1, by omega⟩, true), Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
            dsimp [daEdim]; split_ifs <;> omega
          · refine ⟨.inr (.inr (j, 2)), ⟨rfl, Or.inr rfl⟩, ?_⟩
            simp [daEdim, hji, hj_lt]
          · refine ⟨.inr (.inr (j, 3)), ⟨rfl, Or.inr rfl⟩, ?_⟩
            simp [daEdim, hji, hj_lt]
          · refine ⟨.inl (⟨3 * j.1 + 2, by omega⟩, true), Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
            dsimp [daEdim]; split_ifs <;> omega
        · fin_cases t
          · refine ⟨.inr (.inr (j, 1)), ⟨rfl, Or.inr rfl⟩, ?_⟩
            simp [daEdim, hji, hj_lt]
          · refine ⟨.inl (⟨3 * j.1, by omega⟩, true), Or.inl ⟨rfl, rfl⟩, ?_⟩
            dsimp [daEdim]; split_ifs <;> omega
          · refine ⟨.inr (.inr (j, 1)), ⟨rfl, Or.inl rfl⟩, ?_⟩
            simp [daEdim, hji, hj_lt]
          · refine ⟨.inr (.inr (j, 2)), ⟨rfl, Or.inl rfl⟩, ?_⟩
            simp [daEdim, hji, hj_lt]
  · rintro (⟨r₁, b₁⟩ | ⟨⟨⟩⟩ | ⟨j₁, t₁⟩) (⟨r₂, b₂⟩ | ⟨⟨⟩⟩ | ⟨j₂, t₂⟩) hadj
    · change r₁.1 + 1 = r₂.1 ∨ r₂.1 + 1 = r₁.1 at hadj
      cases b₁ <;> cases b₂ <;> (dsimp [daEdim]; split_ifs <;> omega)
    · change r₁.1 = 0 at hadj; cases b₁ <;> (dsimp [daEdim]; split_ifs <;> omega)
    · cases b₁
      · exact hadj.elim
      · change edimAttachPred r₁.1 j₂.1 t₂ at hadj
        dsimp [edimAttachPred, daEdim] at hadj ⊢
        simp only [Fin.ext_iff]
        split_ifs <;> omega
    · change r₂.1 = 0 at hadj; cases b₂ <;> (dsimp [daEdim]; split_ifs <;> omega)
    · exact hadj.elim
    · exact hadj.elim
    · cases b₂
      · exact hadj.elim
      · change edimAttachPred r₂.1 j₁.1 t₁ at hadj
        dsimp [edimAttachPred, daEdim] at hadj ⊢
        simp only [Fin.ext_iff]
        split_ifs <;> omega
    · exact hadj.elim
    · change j₁ = j₂ ∧ (t₁.1 + 1 = t₂.1 ∨ t₂.1 + 1 = t₁.1) at hadj
      rcases hadj with ⟨rfl, ht⟩
      have := t₁.2; have := t₂.2
      dsimp [daEdim]; split_ifs <;> omega

private lemma edimDiffSuperG_dist_c {k : ℕ} (i : Fin k) :
    ∀ v : EdimDiffVert k, (edimDiffSuperG k).dist (.inr (.inr (i, 2))) v = dcEdim i v := by
  have hk : 1 ≤ k := Nat.one_le_of_lt i.2
  refine (dist_eq_of_source_step (edimDiffSuperG k) (.inr (.inr (i, 2))) (dcEdim i)
    (by simp [dcEdim]) ?_ ?_).2
  · rintro (⟨r, b⟩ | ⟨⟨⟩⟩ | ⟨j, t⟩) hv
    · by_cases hr_lt : r.1 < 3 * i.1
      · refine ⟨.inl (⟨r.1 + 1, by omega⟩, true), Or.inr rfl, ?_⟩
        dsimp [dcEdim]; split_ifs <;> omega
      · by_cases hr0 : r.1 = 3 * i.1
        · cases b
          · refine ⟨.inl (⟨3 * i.1 + 1, by omega⟩, true), Or.inr (by dsimp; omega), ?_⟩
            dsimp [dcEdim]; split_ifs <;> omega
          · refine ⟨.inr (.inr (i, 1)), Or.inl ⟨rfl, hr0⟩, ?_⟩
            simp [dcEdim, hr0]
        · by_cases hr1 : r.1 = 3 * i.1 + 1
          · refine ⟨.inl (⟨3 * i.1, by omega⟩, true), Or.inl (by dsimp; omega), ?_⟩
            dsimp [dcEdim]; split_ifs <;> omega
          · by_cases hr2 : r.1 = 3 * i.1 + 2
            · cases b
              · refine ⟨.inl (⟨3 * i.1 + 1, by omega⟩, true), Or.inl (by dsimp; omega), ?_⟩
                dsimp [dcEdim]; split_ifs <;> omega
              · refine ⟨.inr (.inr (i, 3)), Or.inr (Or.inr ⟨rfl, hr2⟩), ?_⟩
                simp [dcEdim, hr2]
            · refine ⟨.inl (⟨r.1 - 1, by omega⟩, true), Or.inl (by dsimp; omega), ?_⟩
              dsimp [dcEdim]; split_ifs <;> omega
    · refine ⟨.inl (⟨0, by omega⟩, true), rfl, ?_⟩
      dsimp [dcEdim]; split_ifs <;> omega
    · by_cases hji : j = i
      · subst hji
        have ht2 : t ≠ 2 := fun h ↦ hv (by subst h; rfl)
        fin_cases t
        · exact ⟨.inr (.inr (j, 1)), ⟨rfl, Or.inr rfl⟩, by simp [dcEdim]⟩
        · exact ⟨.inr (.inr (j, 2)), ⟨rfl, Or.inr rfl⟩, by simp [dcEdim]⟩
        · exact (ht2 rfl).elim
        · exact ⟨.inr (.inr (j, 2)), ⟨rfl, Or.inl rfl⟩, by simp [dcEdim]⟩
      · have hj_ne : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
        by_cases hj_lt : j.1 < i.1
        · fin_cases t
          · refine ⟨.inl (⟨3 * j.1 + 1, by omega⟩, true), Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
            dsimp [dcEdim]; split_ifs <;> omega
          · refine ⟨.inr (.inr (j, 2)), ⟨rfl, Or.inr rfl⟩, ?_⟩
            simp [dcEdim, hji, hj_lt]
          · refine ⟨.inr (.inr (j, 3)), ⟨rfl, Or.inr rfl⟩, ?_⟩
            simp [dcEdim, hji, hj_lt]
          · refine ⟨.inl (⟨3 * j.1 + 2, by omega⟩, true), Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
            dsimp [dcEdim]; split_ifs <;> omega
        · fin_cases t
          · refine ⟨.inr (.inr (j, 1)), ⟨rfl, Or.inr rfl⟩, ?_⟩
            simp [dcEdim, hji, hj_lt]
          · refine ⟨.inl (⟨3 * j.1, by omega⟩, true), Or.inl ⟨rfl, rfl⟩, ?_⟩
            dsimp [dcEdim]; split_ifs <;> omega
          · refine ⟨.inr (.inr (j, 1)), ⟨rfl, Or.inl rfl⟩, ?_⟩
            simp [dcEdim, hji, hj_lt]
          · refine ⟨.inr (.inr (j, 2)), ⟨rfl, Or.inl rfl⟩, ?_⟩
            simp [dcEdim, hji, hj_lt]
  · rintro (⟨r₁, b₁⟩ | ⟨⟨⟩⟩ | ⟨j₁, t₁⟩) (⟨r₂, b₂⟩ | ⟨⟨⟩⟩ | ⟨j₂, t₂⟩) hadj
    · change r₁.1 + 1 = r₂.1 ∨ r₂.1 + 1 = r₁.1 at hadj
      cases b₁ <;> cases b₂ <;> (dsimp [dcEdim]; split_ifs <;> omega)
    · change r₁.1 = 0 at hadj; cases b₁ <;> (dsimp [dcEdim]; split_ifs <;> omega)
    · cases b₁
      · exact hadj.elim
      · change edimAttachPred r₁.1 j₂.1 t₂ at hadj
        dsimp [edimAttachPred, dcEdim] at hadj ⊢
        simp only [Fin.ext_iff]
        split_ifs <;> omega
    · change r₂.1 = 0 at hadj; cases b₂ <;> (dsimp [dcEdim]; split_ifs <;> omega)
    · exact hadj.elim
    · exact hadj.elim
    · cases b₂
      · exact hadj.elim
      · change edimAttachPred r₂.1 j₁.1 t₁ at hadj
        dsimp [edimAttachPred, dcEdim] at hadj ⊢
        simp only [Fin.ext_iff]
        split_ifs <;> omega
    · exact hadj.elim
    · change j₁ = j₂ ∧ (t₁.1 + 1 = t₂.1 ∨ t₂.1 + 1 = t₁.1) at hadj
      rcases hadj with ⟨rfl, ht⟩
      have := t₁.2; have := t₂.2
      dsimp [dcEdim]; split_ifs <;> omega

/-- Canonical classification of unordered edges of `edimDiffSuperG k` together with their exact
`z`-distance `edgeDist z e`:
- `0`: `{z, x_0}` or `{z, y_0}`;
- `r + 1` ($0 \le r < 3k$): either a horizontal $H_k$-edge between column $r$ and column $r + 1$
  (when $r + 1 < 3k$), or a gadget/attachment edge at level $r + 1$. -/
private inductive SuperGEdgeTag (k : ℕ) : Type
  | root (b : Bool)
  | horiz (r : ℕ) (hr : r + 1 < 3 * k) (b₁ b₂ : Bool)
  | attB (j : Fin k)
  | attA (j : Fin k)
  | gadAB (j : Fin k)
  | gadBC (j : Fin k)
  | attD (j : Fin k)
  | gadCD (j : Fin k)

private def superGEdgeSym {k : ℕ} (hk : 1 ≤ k) : SuperGEdgeTag k → Sym2 (EdimDiffVert k)
  | .root b => s(.inr (.inl ()), .inl (⟨0, by omega⟩, b))
  | .horiz r hr b₁ b₂ => s(.inl (⟨r, by omega⟩, b₁), .inl (⟨r + 1, hr⟩, b₂))
  | .attB j => s(.inl (⟨3 * j.1, by omega⟩, true), .inr (.inr (j, 1)))
  | .attA j => s(.inl (⟨3 * j.1 + 1, by omega⟩, true), .inr (.inr (j, 0)))
  | .gadAB j => s(.inr (.inr (j, 0)), .inr (.inr (j, 1)))
  | .gadBC j => s(.inr (.inr (j, 1)), .inr (.inr (j, 2)))
  | .attD j => s(.inl (⟨3 * j.1 + 2, by omega⟩, true), .inr (.inr (j, 3)))
  | .gadCD j => s(.inr (.inr (j, 2)), .inr (.inr (j, 3)))

private lemma exists_superGEdgeTag {k : ℕ} (hk : 1 ≤ k) (e : (edimDiffSuperG k).edgeSet) :
    ∃ tag : SuperGEdgeTag k, e.1 = superGEdgeSym hk tag := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    dsimp only
    rcases u with (⟨r₁, b₁⟩ | ⟨⟨⟩⟩ | ⟨j₁, t₁⟩) <;>
      rcases v with (⟨r₂, b₂⟩ | ⟨⟨⟩⟩ | ⟨j₂, t₂⟩)
    · rcases he with h | h
      · have hr : r₁.1 + 1 < 3 * k := h ▸ r₂.2
        refine ⟨.horiz r₁.1 hr b₁ b₂, ?_⟩
        dsimp only [superGEdgeSym]
        rw [show r₂ = ⟨r₁.1 + 1, hr⟩ from Fin.ext h.symm]
      · have hr : r₂.1 + 1 < 3 * k := h ▸ r₁.2
        refine ⟨.horiz r₂.1 hr b₂ b₁, ?_⟩
        dsimp only [superGEdgeSym]
        rw [Sym2.eq_swap, show r₁ = ⟨r₂.1 + 1, hr⟩ from Fin.ext h.symm]
    · change r₁.1 = 0 at he
      refine ⟨.root b₁, ?_⟩
      dsimp only [superGEdgeSym]
      rw [Sym2.eq_swap, show r₁ = ⟨0, by omega⟩ from Fin.ext he]
    · cases b₁
      · exact he.elim
      · rcases he with ⟨ht, hr⟩ | ⟨ht, hr⟩ | ⟨ht, hr⟩
        · refine ⟨.attB j₂, ?_⟩
          dsimp only [superGEdgeSym]
          rw [show r₁ = ⟨3 * j₂.1, by omega⟩ from Fin.ext hr, show t₂ = 1 from Fin.ext ht]
        · refine ⟨.attA j₂, ?_⟩
          dsimp only [superGEdgeSym]
          rw [show r₁ = ⟨3 * j₂.1 + 1, by omega⟩ from Fin.ext hr, show t₂ = 0 from Fin.ext ht]
        · refine ⟨.attD j₂, ?_⟩
          dsimp only [superGEdgeSym]
          rw [show r₁ = ⟨3 * j₂.1 + 2, by omega⟩ from Fin.ext hr, show t₂ = 3 from Fin.ext ht]
    · change r₂.1 = 0 at he
      refine ⟨.root b₂, ?_⟩
      dsimp only [superGEdgeSym]
      rw [show r₂ = ⟨0, by omega⟩ from Fin.ext he]
    · exact he.elim
    · exact he.elim
    · cases b₂
      · exact he.elim
      · rcases he with ⟨ht, hr⟩ | ⟨ht, hr⟩ | ⟨ht, hr⟩
        · refine ⟨.attB j₁, ?_⟩
          dsimp only [superGEdgeSym]
          rw [Sym2.eq_swap, show r₂ = ⟨3 * j₁.1, by omega⟩ from Fin.ext hr,
            show t₁ = 1 from Fin.ext ht]
        · refine ⟨.attA j₁, ?_⟩
          dsimp only [superGEdgeSym]
          rw [Sym2.eq_swap, show r₂ = ⟨3 * j₁.1 + 1, by omega⟩ from Fin.ext hr,
            show t₁ = 0 from Fin.ext ht]
        · refine ⟨.attD j₁, ?_⟩
          dsimp only [superGEdgeSym]
          rw [Sym2.eq_swap, show r₂ = ⟨3 * j₁.1 + 2, by omega⟩ from Fin.ext hr,
            show t₁ = 3 from Fin.ext ht]
    · exact he.elim
    · rcases he with ⟨rfl, h | h⟩
      · fin_cases t₁ <;> fin_cases t₂ <;> try (dsimp at h; omega)
        · exact ⟨.gadAB j₁, rfl⟩
        · exact ⟨.gadBC j₁, rfl⟩
        · exact ⟨.gadCD j₁, rfl⟩
      · fin_cases t₂ <;> fin_cases t₁ <;> try (dsimp at h; omega)
        · exact ⟨.gadAB j₁, Sym2.eq_swap⟩
        · exact ⟨.gadBC j₁, Sym2.eq_swap⟩
        · exact ⟨.gadCD j₁, Sym2.eq_swap⟩

private def superGZCode {k : ℕ} : SuperGEdgeTag k → ℕ
  | .root _ => 0
  | .horiz r _ _ _ => r + 1
  | .attB j => 3 * j.1 + 1
  | .attA j | .gadAB j | .gadBC j => 3 * j.1 + 2
  | .attD j | .gadCD j => 3 * j.1 + 3

private def superGACLocal {k : ℕ} : SuperGEdgeTag k → ℕ × ℕ
  | .root _ => (0, 0)
  | .attB _ => (1, 1)
  | .attA _ => (0, 2)
  | .gadAB _ => (0, 1)
  | .gadBC _ => (1, 0)
  | .attD _ => (2, 1)
  | .gadCD _ => (2, 0)
  | .horiz r _ b₁ b₂ =>
      if r % 3 = 0 then (if b₂ then 1 else 2, if b₁ then 2 else 3)
      else if r % 3 = 1 then (if b₁ then 1 else 2, if b₂ then 2 else 3)
      else (2, if b₁ then 2 else 3)

private lemma superGEdge_z_eval {k : ℕ} (hk1 : 1 ≤ k) (tag : SuperGEdgeTag k) :
    (edimDiffSuperG k).edgeDist (.inr (.inl ())) (superGEdgeSym hk1 tag) = superGZCode tag := by
  have hdz := (edimDiffSuperG_dist_z k).2
  rcases tag with (b | ⟨r, hr, b₁, b₂⟩ | j | j | j | j | j | j) <;>
    (simp only [superGEdgeSym, SimpleGraph.edgeDist_def, Sym2.lift_mk, hdz];
      dsimp [dzEdim, superGZCode]; omega)

private lemma superGEdge_ac_eval {k : ℕ} (hk1 : 1 ≤ k) (j : Fin k) {q : ℕ} (hq_lt : q < 3)
    (tag : SuperGEdgeTag k) (hzt : superGZCode tag = 3 * j.1 + q + 1) :
    ((edimDiffSuperG k).edgeDist (.inr (.inr (j, 0))) (superGEdgeSym hk1 tag),
     (edimDiffSuperG k).edgeDist (.inr (.inr (j, 2))) (superGEdgeSym hk1 tag)) =
      superGACLocal tag := by
  have hda := edimDiffSuperG_dist_a j
  have hdc := edimDiffSuperG_dist_c j
  rcases tag with (b | ⟨r, hr, b₁, b₂⟩ | j' | j' | j' | j' | j' | j')
  · simp [superGZCode] at hzt
  · simp only [superGZCode] at hzt
    have hrm : r = 3 * j.1 + q := by omega
    have hrmod : r % 3 = q := by omega
    apply Prod.ext
    · simp only [superGEdgeSym, SimpleGraph.edgeDist_def, Sym2.lift_mk, hda]
      dsimp only [daEdim, superGACLocal]
      rw [hrmod]
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
        cases b₁ <;> cases b₂ <;> (dsimp; split_ifs <;> omega)
    · simp only [superGEdgeSym, SimpleGraph.edgeDist_def, Sym2.lift_mk, hdc]
      dsimp only [dcEdim, superGACLocal]
      rw [hrmod]
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
        cases b₁ <;> cases b₂ <;> (dsimp; split_ifs <;> omega)
  all_goals
    simp only [superGZCode] at hzt
    have hj' : j' = j := Fin.ext (by omega)
    subst hj'
    apply Prod.ext
    · simp only [superGEdgeSym, SimpleGraph.edgeDist_def, Sym2.lift_mk, hda]
      dsimp [daEdim, superGACLocal]
      simp only [↓reduceIte]
      first | omega | (split_ifs <;> omega)
    · simp only [superGEdgeSym, SimpleGraph.edgeDist_def, Sym2.lift_mk, hdc]
      dsimp [dcEdim, superGACLocal]
      simp only [↓reduceIte]
      first | omega | (split_ifs <;> omega)

private lemma superGEdge_same_z_ac_imp {k : ℕ} (hk1 : 1 ≤ k) (j : Fin k) {q : ℕ} (hq_lt : q < 3)
    {t₁ t₂ : SuperGEdgeTag k} (ht_ne : superGEdgeSym hk1 t₁ ≠ superGEdgeSym hk1 t₂)
    (hm1 : superGZCode t₁ = 3 * j.1 + q + 1) (hm2 : superGZCode t₂ = 3 * j.1 + q + 1)
    (hpair_eq : superGACLocal t₁ = superGACLocal t₂) :
    ∃ (hr : 3 * j.1 + 3 < 3 * k) (b₁ d₁ d₂ : Bool),
      d₁ ≠ d₂ ∧
      superGEdgeSym hk1 t₁ = superGEdgeSym hk1 (.horiz (3 * j.1 + 2) hr b₁ d₁) ∧
      superGEdgeSym hk1 t₂ = superGEdgeSym hk1 (.horiz (3 * j.1 + 2) hr b₁ d₂) := by
  have is_horiz : ∀ tag : SuperGEdgeTag k, superGZCode tag = 3 * j.1 + q + 1 →
      (superGACLocal tag ∈ ({(2, 3), (1, 3), (2, 2), (1, 2)} : Set (ℕ × ℕ)) ↔
        ∃ r hr b₁ b₂, tag = .horiz r hr b₁ b₂) := by
    rintro (b | ⟨r, hr, b₁, b₂⟩ | j' | j' | j' | j' | j' | j') hzt
    · simp [superGZCode] at hzt
    · refine ⟨fun _ ↦ ⟨r, hr, b₁, b₂, rfl⟩, fun _ ↦ ?_⟩
      dsimp [superGACLocal]
      cases b₁ <;> cases b₂ <;> split_ifs <;> simp
    all_goals
      simp [superGACLocal]
  have ht1_h : ∃ r₁ hr₁ p₁ p₂, t₁ = .horiz r₁ hr₁ p₁ p₂ := by
    rcases t₁ with (b | ⟨r₁, hr₁, p₁, p₂⟩ | j₁ | j₁ | j₁ | j₁ | j₁ | j₁)
    · simp [superGZCode] at hm1
    · exact ⟨r₁, hr₁, p₁, p₂, rfl⟩
    all_goals
      exfalso
      rcases t₂ with (b' | ⟨r₂, hr₂, q₁, q₂⟩ | j₂ | j₂ | j₂ | j₂ | j₂ | j₂)
      · simp [superGZCode] at hm2
      · have hmem : superGACLocal (.horiz r₂ hr₂ q₁ q₂) ∈
            ({(2, 3), (1, 3), (2, 2), (1, 2)} : Set (ℕ × ℕ)) :=
          (is_horiz _ hm2).mpr ⟨r₂, hr₂, q₁, q₂, rfl⟩
        rw [← hpair_eq] at hmem
        simp [superGACLocal] at hmem
      all_goals
        simp only [superGZCode] at hm1 hm2
        have h12 : j₁ = j₂ := Fin.ext (by omega)
        subst h12
        first | exact ht_ne rfl | simp [superGACLocal] at hpair_eq
  have ht2_h : ∃ r₂ hr₂ q₁ q₂, t₂ = .horiz r₂ hr₂ q₁ q₂ := by
    obtain ⟨r₁, hr₁, p₁, p₂, h1⟩ := ht1_h
    refine (is_horiz t₂ hm2).mp ?_
    rw [← hpair_eq]
    exact (is_horiz t₁ hm1).mpr ⟨r₁, hr₁, p₁, p₂, h1⟩
  obtain ⟨r₁, hr₁, p₁, p₂, h1⟩ := ht1_h
  obtain ⟨r₂, hr₂, q₁, q₂, h2⟩ := ht2_h
  rw [h1] at hm1 hpair_eq ht_ne ⊢
  rw [h2] at hm2 hpair_eq ht_ne ⊢
  simp only [superGZCode] at hm1 hm2
  have hr1_eq : r₁ = 3 * j.1 + q := by omega
  have hr2_eq : r₂ = 3 * j.1 + q := by omega
  have hmod1 : r₁ % 3 = q := by omega
  have hmod2 : r₂ % 3 = q := by omega
  dsimp only [superGACLocal] at hpair_eq
  rw [hmod1, hmod2] at hpair_eq
  rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with hq | hq | hq
  · exfalso
    rw [hq] at hpair_eq
    have hpeq : p₁ = q₁ ∧ p₂ = q₂ := by
      cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;> simp at hpair_eq <;> trivial
    rcases hpeq with ⟨rfl, rfl⟩
    have hr12 : r₁ = r₂ := by omega
    subst hr12
    exact ht_ne rfl
  · exfalso
    rw [hq] at hpair_eq
    have hpeq : p₁ = q₁ ∧ p₂ = q₂ := by
      cases p₁ <;> cases p₂ <;> cases q₁ <;> cases q₂ <;> simp at hpair_eq <;> trivial
    rcases hpeq with ⟨rfl, rfl⟩
    have hr12 : r₁ = r₂ := by omega
    subst hr12
    exact ht_ne rfl
  · rw [hq] at hr1_eq hr2_eq hpair_eq
    have hp1 : p₁ = q₁ := by
      cases p₁ <;> cases q₁ <;> simp at hpair_eq <;> rfl
    subst hp1
    have hr_lt : 3 * j.1 + 3 < 3 * k := by omega
    have hp2_ne : p₂ ≠ q₂ := fun hp2 ↦ by
      subst hp2
      have hr12 : r₁ = r₂ := by omega
      subst hr12
      exact ht_ne rfl
    refine ⟨hr_lt, p₁, p₂, q₂, hp2_ne, ?_, ?_⟩
    · dsimp only [superGEdgeSym]
      rw [show (⟨r₁, by omega⟩ : Fin (3 * k)) = ⟨3 * j.1 + 2, by omega⟩ from Fin.ext hr1_eq,
        show (⟨r₁ + 1, hr₁⟩ : Fin (3 * k)) = ⟨3 * j.1 + 3, hr_lt⟩ from Fin.ext (by dsimp; omega)]
    · dsimp only [superGEdgeSym]
      rw [show (⟨r₂, by omega⟩ : Fin (3 * k)) = ⟨3 * j.1 + 2, by omega⟩ from Fin.ext hr2_eq,
        show (⟨r₂ + 1, hr₂⟩ : Fin (3 * k)) = ⟨3 * j.1 + 3, hr_lt⟩ from Fin.ext (by dsimp; omega)]

private lemma superGEdge_root_dist_c_zero {k : ℕ} (hk1 : 1 ≤ k) (b : Bool) :
    (edimDiffSuperG k).edgeDist (.inr (.inr (⟨0, hk1⟩, 2))) (superGEdgeSym hk1 (.root b)) =
      if b then 2 else 3 := by
  simp only [superGEdgeSym, SimpleGraph.edgeDist_def, Sym2.lift_mk,
    edimDiffSuperG_dist_c ⟨0, hk1⟩]
  cases b <;> (dsimp [dcEdim]; omega)

private lemma superGEdge_horiz_dist_c_next {k : ℕ} (hk1 : 1 ≤ k) (j : Fin k)
    (hr : 3 * j.1 + 3 < 3 * k) (b₁ d : Bool) :
    (edimDiffSuperG k).edgeDist (.inr (.inr (⟨j.1 + 1, by omega⟩, 2)))
      (superGEdgeSym hk1 (.horiz (3 * j.1 + 2) hr b₁ d)) = if d then 2 else 3 := by
  let j_next : Fin k := ⟨j.1 + 1, by omega⟩
  change (edimDiffSuperG k).edgeDist (.inr (.inr (j_next, 2))) _ = _
  simp only [superGEdgeSym, SimpleGraph.edgeDist_def, Sym2.lift_mk,
    edimDiffSuperG_dist_c j_next]
  cases b₁ <;> cases d <;> (dsimp [dcEdim, j_next]; split_ifs <;> omega)

/-- For every $k \ge 2$, the set $\{z\} \cup \bigcup_{j=0}^{k-1} \{a_j, c_j\}$ of cardinality
$2k + 1$ is an edge resolving set of `edimDiffSuperG k`, so $\mathrm{edim}(G_k) \le 2k + 1$. -/
theorem edimDiffSuperG_edgeMetricDim_le {k : ℕ} (hk : 2 ≤ k) :
    (edimDiffSuperG k).Connected ∧ (edimDiffSuperG k).edgeMetricDim ≤ 2 * k + 1 := by
  classical
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hconn, _⟩ := edimDiffSuperG_dist_z k
  refine ⟨hconn, ?_⟩
  let AU : Finset (EdimDiffVert k) :=
    Finset.univ.image fun j : Fin k ↦ (.inr (.inr (j, 0)) : EdimDiffVert k)
  let CU : Finset (EdimDiffVert k) :=
    Finset.univ.image fun j : Fin k ↦ (.inr (.inr (j, 2)) : EdimDiffVert k)
  let S : Finset (EdimDiffVert k) := insert (.inr (.inl ())) (AU ∪ CU)
  have hS_card : S.card ≤ 2 * k + 1 := by
    have h1 : AU.card ≤ k := Finset.card_image_le.trans (by simp)
    have h2 : CU.card ≤ k := Finset.card_image_le.trans (by simp)
    have h3 := Finset.card_insert_le (.inr (.inl ()) : EdimDiffVert k) (AU ∪ CU)
    have h4 := Finset.card_union_le AU CU
    dsimp only [S]
    omega
  have hzS : (.inr (.inl ()) : EdimDiffVert k) ∈ S := Finset.mem_insert_self _ _
  have haS : ∀ j : Fin k, (.inr (.inr (j, 0)) : EdimDiffVert k) ∈ S := fun j ↦
    Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hcS : ∀ j : Fin k, (.inr (.inr (j, 2)) : EdimDiffVert k) ∈ S := fun j ↦
    Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have hgen : (edimDiffSuperG k).IsEdgeMetricGenerator (S : Set (EdimDiffVert k)) := by
    rw [hconn.isEdgeMetricGenerator_iff_dist]
    intro e₁ e₂ hne
    obtain ⟨t₁, ht₁⟩ := exists_superGEdgeTag hk1 e₁
    obtain ⟨t₂, ht₂⟩ := exists_superGEdgeTag hk1 e₂
    have ht_ne : superGEdgeSym hk1 t₁ ≠ superGEdgeSym hk1 t₂ := fun hEq ↦
      hne (Subtype.ext (ht₁.trans (hEq.trans ht₂.symm)))
    by_cases hz_eq : superGZCode t₁ = superGZCode t₂
    · by_cases hz0 : superGZCode t₁ = 0
      · have hroot1 : ∃ b₁, t₁ = .root b₁ := by
          cases t₁ <;> simp [superGZCode] at hz0; exact ⟨_, rfl⟩
        have hz0' : superGZCode t₂ = 0 := hz_eq ▸ hz0
        have hroot2 : ∃ b₂, t₂ = .root b₂ := by
          cases t₂ <;> simp [superGZCode] at hz0'; exact ⟨_, rfl⟩
        obtain ⟨b₁, rfl⟩ := hroot1
        obtain ⟨b₂, rfl⟩ := hroot2
        have hb : b₁ ≠ b₂ := fun h ↦ ht_ne (by subst h; rfl)
        refine ⟨.inr (.inr (⟨0, hk1⟩, 2)), hcS ⟨0, hk1⟩, ?_⟩
        rw [ht₁, ht₂, superGEdge_root_dist_c_zero, superGEdge_root_dist_c_zero]
        cases b₁ <;> cases b₂ <;> first | exact (hb rfl).elim | decide
      · obtain ⟨m, hm1⟩ : ∃ m : ℕ, superGZCode t₁ = m + 1 := ⟨superGZCode t₁ - 1, by omega⟩
        have hm2 : superGZCode t₂ = m + 1 := hz_eq.symm.trans hm1
        have hm_lt : m < 3 * k := by
          cases t₁ <;> simp only [superGZCode] at hm1 <;> omega
        let j : Fin k := ⟨m / 3, by omega⟩
        let q := m % 3
        have hmq : m = 3 * j.1 + q := by dsimp [j, q]; omega
        have hq_lt : q < 3 := Nat.mod_lt m (by omega)
        by_cases haj :
            (edimDiffSuperG k).edgeDist (.inr (.inr (j, 0))) e₁.1 ≠
            (edimDiffSuperG k).edgeDist (.inr (.inr (j, 0))) e₂.1
        · exact ⟨.inr (.inr (j, 0)), haS j, haj⟩
        · push Not at haj
          by_cases hcj :
              (edimDiffSuperG k).edgeDist (.inr (.inr (j, 2))) e₁.1 ≠
              (edimDiffSuperG k).edgeDist (.inr (.inr (j, 2))) e₂.1
          · exact ⟨.inr (.inr (j, 2)), hcS j, hcj⟩
          · push Not at hcj
            have hm1' : superGZCode t₁ = 3 * j.1 + q + 1 := by omega
            have hm2' : superGZCode t₂ = 3 * j.1 + q + 1 := by omega
            have hpair_eq : superGACLocal t₁ = superGACLocal t₂ := by
              rw [ht₁, ht₂] at haj hcj
              have e1 := superGEdge_ac_eval hk1 j hq_lt t₁ hm1'
              have e2 := superGEdge_ac_eval hk1 j hq_lt t₂ hm2'
              rw [haj, hcj] at e1
              exact e1.symm.trans e2
            clear haj hcj
            obtain ⟨hr, b₁, d₁, d₂, hd_ne, hsym1, hsym2⟩ :=
              superGEdge_same_z_ac_imp hk1 j hq_lt ht_ne hm1' hm2' hpair_eq
            let j_next : Fin k := ⟨j.1 + 1, by omega⟩
            refine ⟨.inr (.inr (j_next, 2)), hcS j_next, ?_⟩
            rw [ht₁, ht₂, hsym1, hsym2]
            change (edimDiffSuperG k).edgeDist (.inr (.inr (⟨j.1 + 1, _⟩, 2))) _ ≠
              (edimDiffSuperG k).edgeDist (.inr (.inr (⟨j.1 + 1, _⟩, 2))) _
            rw [superGEdge_horiz_dist_c_next, superGEdge_horiz_dist_c_next]
            cases d₁ <;> cases d₂ <;> first | exact (hd_ne rfl).elim | decide
    · exact ⟨.inr (.inl ()), hzS,
        by rw [ht₁, ht₂, superGEdge_z_eval, superGEdge_z_eval]; exact hz_eq⟩
  exact ((edimDiffSuperG k).edgeMetricDim_le_of_isEdgeMetricGenerator hgen).trans hS_card

/-- There exist finite connected graphs $G$ and $H$ with $H \sqsubseteq G$ such that both
$\mathrm{edim}(H) - \mathrm{edim}(G)$ and $\mathrm{edim}_f(H) - \mathrm{edim}_f(G)$ are arbitrarily
large. -/
theorem exists_isContained_edim_and_edim_frac_diff_gt (M : ℝ) :
    ∃ (W V : Type) (_ : Fintype W) (_ : Fintype V) (H : SimpleGraph W) (G : SimpleGraph V),
      H.Connected ∧ G.Connected ∧ (H ⊑ G) ∧
      M < (H.edgeMetricDim : ℝ) - (G.edgeMetricDim : ℝ) ∧
      M < H.fractionalEdgeMetricDim - G.fractionalEdgeMetricDim := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max M 1)
  let k := m + 2
  have hk : 2 ≤ k := by omega
  obtain ⟨hH_conn, hH_edim, hH_fedim⟩ := edimDiffSubH_edim_and_edim_frac_eq hk
  obtain ⟨hG_conn, hG_edim_le⟩ := edimDiffSuperG_edgeMetricDim_le hk
  have hG_fedim_le : (edimDiffSuperG k).fractionalEdgeMetricDim ≤ (2 * k + 1 : ℝ) :=
    (obs_frac_b (edimDiffSuperG k)).trans (by exact_mod_cast hG_edim_le)
  have hG_edim_leR : ((edimDiffSuperG k).edgeMetricDim : ℝ) ≤ (2 * k + 1 : ℝ) := by
    exact_mod_cast hG_edim_le
  refine ⟨Fin (3 * k) × Bool, EdimDiffVert k, inferInstance, inferInstance, edimDiffSubH k,
    edimDiffSuperG k, hH_conn, hG_conn, ⟨(edimDiffSubH_emb k).toCopy⟩, ?_, ?_⟩
  · rw [hH_edim]
    push_cast
    have hM_lt : M < (m : ℝ) := (le_max_left M 1).trans_lt hm
    have hkR : (k : ℝ) = (m : ℝ) + 2 := by dsimp [k]; push_cast; ring
    linarith
  · rw [hH_fedim]
    have hM_lt : M < (m : ℝ) := (le_max_left M 1).trans_lt hm
    have hkR : (k : ℝ) = (m : ℝ) + 2 := by dsimp [k]; push_cast; ring
    linarith

end EdgeDimSubgraphNonMonotonicity

end Papers.arxiv_2103_07375
