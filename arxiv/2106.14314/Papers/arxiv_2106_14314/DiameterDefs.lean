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

public import Papers.arxiv_2106_14314.Paths

/-!
# Diameter Bounds and the Lollipop Family $U_{n, \delta}$

This module formalizes the order and diameter bounds (Corollary 4.2 and Lemma 4.3) and sets up the
lollipop family $U_{n, \delta}$ from Section 4.2 of Richard C. Tillquist, Rafael M. Frongillo, and
Manuel E. Lladser, *Truncated Metric Dimension for Finite Graphs* (`arXiv:2106.14314v1`):

1. **Corollary 4.2 (``)**:
   `Papers.arxiv_2106_14314.card_le_pow_add_truncatedMetricDim` —
   $|V| \le (k + 1)^{\beta_k(G)} + \beta_k(G)$.
2. **Lemma 4.3 (``)**:
   `Papers.arxiv_2106_14314.truncatedMetricDim_le_pathGraph_diam_add` —
   $\beta_k(G) \le \beta_k(P_{\delta + 1}) + (n - (\delta + 1))$ where $\delta = \mathrm{diam}(G)$.
3. **Lollipop family $U_{n, \delta}$**:
   `Papers.arxiv_2106_14314.lollipopGraph`, `Papers.arxiv_2106_14314.lollipopGraph_adj`,
   `Papers.arxiv_2106_14314.connected_lollipopGraph`,
   `Papers.arxiv_2106_14314.dist_lollipopGraph`,
   `Papers.arxiv_2106_14314.diam_lollipopGraph`, and exact casewise distance helpers.

## Main declarations

* `Papers.arxiv_2106_14314.card_le_pow_add_truncatedMetricDim`,
  `Papers.arxiv_2106_14314.truncatedMetricDim_le_pathGraph_diam_add`.
* `Papers.arxiv_2106_14314.lollipopGraph`, `Papers.arxiv_2106_14314.lollipopGraph_adj`,
  `Papers.arxiv_2106_14314.connected_lollipopGraph`,
  `Papers.arxiv_2106_14314.dist_lollipopGraph`,
  `Papers.arxiv_2106_14314.dist_lollipopGraph_path`,
  `Papers.arxiv_2106_14314.dist_lollipopGraph_path_clique`,
  `Papers.arxiv_2106_14314.dist_lollipopGraph_clique_path`,
  `Papers.arxiv_2106_14314.dist_lollipopGraph_clique_ne`,
  `Papers.arxiv_2106_14314.diam_lollipopGraph`,
  `Papers.arxiv_2106_14314.card_filter_ge_fin`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Corollary 4.2 (``):
    `Papers.arxiv_2106_14314.card_le_pow_add_truncatedMetricDim`.
  * Lemma 4.3 (``):
    `Papers.arxiv_2106_14314.truncatedMetricDim_le_pathGraph_diam_add`.
  * Section 4.2 lollipop family $U_{n, \delta}$:
    `Papers.arxiv_2106_14314.lollipopGraph`, `Papers.arxiv_2106_14314.dist_lollipopGraph`,
    `Papers.arxiv_2106_14314.diam_lollipopGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

section OrderAndDiameterBounds

variable {V : Type*}

/-! ### Order Bound and Diameter Upper Bound (Corollary 4.2 and Lemma 4.3) -/

/-- **Corollary 4.2 (``)**: for any finite connected graph $G = (V, E)$
and any $k \in \mathbb{N}$, $|V| \le (k + 1)^{\beta_k(G)} + \beta_k(G)$. -/
theorem card_le_pow_add_truncatedMetricDim [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (k : ℕ) :
    Fintype.card V ≤ (k + 1) ^ (truncatedMetricDim G k) + truncatedMetricDim G k := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨R, hcard, hR⟩ := exists_finset_card_eq_truncatedMetricDim G k
  rw [isTruncatedResolving_iff_dist hconn] at hR
  let φ : {v : V // v ∉ R} → ({r : V // r ∈ R} → Fin (k + 1)) := fun v r ↦
    ⟨truncatedDist G k v.1 r.1 - 1, by
      have hle : truncatedDist G k v.1 r.1 ≤ k + 1 := truncatedDist_le G k v.1 r.1
      have hne : v.1 ≠ r.1 := fun h ↦ v.2 (h ▸ r.2)
      have h0 : truncatedDist G k v.1 r.1 ≠ 0 := by
        rw [ne_eq, truncatedDist_eq_zero_iff hconn k]; exact hne
      omega⟩
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    apply Subtype.ext
    apply hR.2
    intro r hr
    have hr' : r ∈ R := Finset.mem_coe.mp hr
    have hval := congrArg Fin.val (congrFun huv ⟨r, hr'⟩)
    simp only [φ] at hval
    have hpu : truncatedDist G k u.1 r ≠ 0 := by
      rw [ne_eq, truncatedDist_eq_zero_iff hconn k]; exact fun h ↦ u.2 (h ▸ hr')
    have hpv : truncatedDist G k v.1 r ≠ 0 := by
      rw [ne_eq, truncatedDist_eq_zero_iff hconn k]; exact fun h ↦ v.2 (h ▸ hr')
    omega
  have hcard_compl : Fintype.card {v : V // v ∉ R} ≤ (k + 1) ^ R.card := by
    calc Fintype.card {v : V // v ∉ R}
        ≤ Fintype.card ({r : V // r ∈ R} → Fin (k + 1)) := Fintype.card_le_of_injective φ hφ_inj
      _ = (k + 1) ^ R.card := by simp
  have hsum : Fintype.card {v : V // v ∉ R} + R.card = Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hle : R.card ≤ Fintype.card V := Finset.card_le_univ R
    omega
  rw [hcard] at hcard_compl hsum
  omega

/-- **Lemma 4.3 (``)**: for any finite connected graph $G = (V, E)$ with
$n = |V|$ and $\delta = \mathrm{diam}(G)$,
$\beta_k(G) \le \beta_k(P_{\delta + 1}) + (n - (\delta + 1))$. -/
theorem truncatedMetricDim_le_pathGraph_diam_add [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (k : ℕ) :
    truncatedMetricDim G k ≤
      truncatedMetricDim (pathGraph (G.diam + 1)) k + (Fintype.card V - (G.diam + 1)) := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨u, w, huw⟩ := @exists_edist_eq_ediam_of_finite V G _ _
  have hduw : G.dist u w = G.diam := by
    rw [diam, ← huw, ← (hconn u w).coe_dist_eq_edist, ENat.toNat_natCast]
  obtain ⟨p, hp⟩ := (hconn u w).exists_walk_length_eq_dist
  rw [hduw] at hp
  let δ := G.diam
  let v : Fin (δ + 1) → V := fun i ↦ p.getVert i.val
  have hdist_v :
      ∀ i j : Fin (δ + 1), G.dist (v i) (v j) = (i.val - j.val) + (j.val - i.val) := by
    suffices hle : ∀ a b : ℕ, a ≤ b → b ≤ δ → G.dist (p.getVert a) (p.getVert b) = b - a by
      intro i j
      rcases le_total i.val j.val with h | h
      · rw [hle i.val j.val h (by omega)]; omega
      · rw [dist_comm, hle j.val i.val h (by omega)]; omega
    intro a b hab hb
    have hstep_le :
        ∀ x y : ℕ, x ≤ y → y ≤ δ → G.dist (p.getVert x) (p.getVert y) ≤ y - x := by
      intro x y hxy hy
      induction y, hxy using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hadj : G.Adj (p.getVert m) (p.getVert (m + 1)) := p.adj_getVert_succ (by omega)
        have h1 : G.dist (p.getVert m) (p.getVert (m + 1)) = 1 := dist_eq_one_iff_adj.mpr hadj
        have htri : G.dist (p.getVert x) (p.getVert (m + 1)) ≤
            G.dist (p.getVert x) (p.getVert m) + G.dist (p.getVert m) (p.getVert (m + 1)) :=
          hconn.dist_triangle
        have := ih (by omega)
        omega
    have h0a := hstep_le 0 a (Nat.zero_le a) (by omega)
    have hab' := hstep_le a b hab hb
    have hbδ := hstep_le b δ hb le_rfl
    have htri1 : G.dist (p.getVert 0) (p.getVert δ) ≤
        G.dist (p.getVert 0) (p.getVert a) + G.dist (p.getVert a) (p.getVert δ) :=
      hconn.dist_triangle
    have htri2 : G.dist (p.getVert a) (p.getVert δ) ≤
        G.dist (p.getVert a) (p.getVert b) + G.dist (p.getVert b) (p.getVert δ) :=
      hconn.dist_triangle
    have h0 : p.getVert 0 = u := p.getVert_zero
    have hδ : p.getVert δ = w := by
      have hp' : p.length = δ := hp
      simpa only [← hp'] using p.getVert_length
    rw [h0] at h0a
    rw [hδ] at hbδ htri2
    rw [h0, hδ, hduw] at htri1
    omega
  have hv_inj : Function.Injective v := by
    intro i j hij
    have h0 : G.dist (v i) (v j) = 0 := by rw [hij, dist_self]
    rw [hdist_v i j] at h0
    exact Fin.ext (by omega)
  let Pset : Finset V := Finset.univ.image v
  have hPcard : Pset.card = δ + 1 := by
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin]
  have : Nonempty (Fin (δ + 1)) := ⟨0⟩
  obtain ⟨RP, hRPcard, hRP⟩ := exists_finset_card_eq_truncatedMetricDim (pathGraph (δ + 1)) k
  have hpath_conn : (pathGraph (δ + 1)).Connected := connected_pathGraph_add_one δ
  rw [isTruncatedResolving_iff_dist hpath_conn] at hRP
  let R : Finset V := (Finset.univ \ Pset) ∪ RP.image v
  have hR_disj : Disjoint (Finset.univ \ Pset) (RP.image v) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨i, -, rfl⟩
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hR_card :
      R.card = truncatedMetricDim (pathGraph (δ + 1)) k + (Fintype.card V - (δ + 1)) := by
    rw [Finset.card_union_of_disjoint hR_disj,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hPcard, Finset.card_image_of_injective _ hv_inj, hRPcard, add_comm]
  have hR : IsTruncatedResolving G k (R : Set V) := by
    rw [isTruncatedResolving_iff_dist hconn]
    obtain ⟨r₀, hr₀⟩ := hRP.1
    refine ⟨⟨v r₀, Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨r₀, Finset.mem_coe.mp hr₀, rfl⟩))⟩, fun x y heq ↦ ?_⟩
    by_cases hx : x ∈ Finset.univ \ Pset
    · have hEq := heq x (Finset.mem_coe.mpr (Finset.mem_union_left _ hx))
      rw [truncatedDist_self, eq_comm, truncatedDist_eq_zero_iff hconn] at hEq
      exact hEq.symm
    · by_cases hy : y ∈ Finset.univ \ Pset
      · have hEq := heq y (Finset.mem_coe.mpr (Finset.mem_union_left _ hy))
        rw [truncatedDist_self, truncatedDist_eq_zero_iff hconn] at hEq
        exact hEq
      · have hxP : x ∈ Pset := by simpa using hx
        have hyP : y ∈ Pset := by simpa using hy
        rcases Finset.mem_image.mp hxP with ⟨i, -, rfl⟩
        rcases Finset.mem_image.mp hyP with ⟨j, -, rfl⟩
        congr 1
        refine hRP.2 fun r hr ↦ ?_
        have hEq := heq (v r) (Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r, Finset.mem_coe.mp hr, rfl⟩)))
        simp only [truncatedDist_def, dist_pathGraph, hdist_v] at hEq ⊢
        exact hEq
  exact (truncatedMetricDim_le_of_isTruncatedResolving hR).trans_eq hR_card

end OrderAndDiameterBounds

/-! ### The Lollipop Graph $U_{n, \delta}$ -/

section LollipopGraph

/-- The lollipop graph $U_{n, \delta}$ on `Fin n` (for $1 \le \delta \le n$): vertices
$0, \dots, \delta - 1$ form a path $P_\delta$ sharing endpoint $c = \delta - 1$ with the complete
graph $K_{n - \delta + 1}$ on $\{\delta - 1, \dots, n - 1\}$. -/
def lollipopGraph (n δ : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
      ((u.val < δ ∧ v.val < δ ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
        (δ - 1 ≤ u.val ∧ δ - 1 ≤ v.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, h3.symm⟩
    · exact Or.inr ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Definitional adjacency characterization of
`Papers.arxiv_2106_14314.lollipopGraph`. -/
theorem lollipopGraph_adj {n δ : ℕ} (u v : Fin n) :
    (lollipopGraph n δ).Adj u v ↔
      u ≠ v ∧
        ((u.val < δ ∧ v.val < δ ∧ (u.val + 1 = v.val ∨ v.val + 1 = u.val)) ∨
          (δ - 1 ≤ u.val ∧ δ - 1 ≤ v.val)) :=
  Iff.rfl

/-- `lollipopGraph n δ` is connected for `1 ≤ δ ≤ n`. -/
theorem connected_lollipopGraph {n δ : ℕ} (hδ : 1 ≤ δ) (hn : δ ≤ n) :
    (lollipopGraph n δ).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  let c : Fin n := ⟨δ - 1, by omega⟩
  have hreach_c : ∀ x : Fin n, (lollipopGraph n δ).Reachable x c := by
    intro x
    by_cases hx : x.val < δ - 1
    · suffices h : ∀ d : ℕ, ∀ y : Fin n, y.val + d = δ - 1 →
          (lollipopGraph n δ).Reachable y c by
        exact h (δ - 1 - x.val) x (by omega)
      intro d
      induction d with
      | zero =>
        intro y hy
        have : y = c := Fin.ext (by simp [c]; omega)
        subst this
        exact .refl _
      | succ d ih =>
        intro y hy
        let z : Fin n := ⟨y.val + 1, by omega⟩
        have hadj : (lollipopGraph n δ).Adj y z := by
          rw [lollipopGraph_adj]
          exact ⟨by simp [Fin.ext_iff, z], Or.inl ⟨by omega, by simp [z]; omega, Or.inl rfl⟩⟩
        exact hadj.reachable.trans (ih z (by simp [z]; omega))
    · by_cases hxc : x = c
      · subst hxc; exact .refl _
      · exact Adj.reachable (by
          rw [lollipopGraph_adj]; exact ⟨hxc, Or.inr ⟨by omega, by simp [c]⟩⟩)
  exact (hreach_c a).trans (hreach_c b).symm

/-- Exact shortest-path distance in `lollipopGraph n δ` for `1 ≤ δ ≤ n`. -/
theorem dist_lollipopGraph {n δ : ℕ} (hδ : 1 ≤ δ) (hn : δ ≤ n) (u v : Fin n) :
    (lollipopGraph n δ).dist u v =
      if u = v then 0
      else if u.val < δ ∧ v.val < δ then (u.val - v.val) + (v.val - u.val)
      else if δ - 1 ≤ u.val ∧ δ - 1 ≤ v.val then 1
      else if u.val < δ then (δ - 1 - u.val) + 1
      else (δ - 1 - v.val) + 1 := by
  classical
  have hconn := connected_lollipopGraph hδ hn
  have hconn_step : ∀ a b : Fin n, a.val < b.val → b.val < δ →
      (lollipopGraph n δ).dist a b ≤ b.val - a.val := by
    suffices h : ∀ d : ℕ, ∀ a b : Fin n, a.val + d = b.val → b.val < δ →
        (lollipopGraph n δ).dist a b ≤ d by
      intro a b hab hb; exact h (b.val - a.val) a b (by omega) hb
    intro d
    induction d with
    | zero =>
      intro a b hab _
      have : a = b := Fin.ext (by omega); subst this; simp
    | succ d ih =>
      intro a b hab hb
      let c : Fin n := ⟨a.val + 1, by omega⟩
      have hadj : (lollipopGraph n δ).Adj a c := by
        rw [lollipopGraph_adj]
        exact ⟨by simp [Fin.ext_iff, c], Or.inl ⟨by omega, by simp [c]; omega, Or.inl rfl⟩⟩
      have h1 : (lollipopGraph n δ).dist a c = 1 := dist_eq_one_iff_adj.mpr hadj
      have h2 : (lollipopGraph n δ).dist c b ≤ d := ih c b (by simp [c]; omega) hb
      have htri := hadj.reachable.dist_triangle_left b
      omega
  apply le_antisymm
  · split_ifs with h1 h2 h3 h4
    · subst h1; simp
    · rcases le_total u.val v.val with huv | hvu
      · have := hconn_step u v (by omega) h2.2; omega
      · rw [dist_comm]; have := hconn_step v u (by omega) h2.1; omega
    · rw [dist_eq_one_iff_adj.mpr (by rw [lollipopGraph_adj]; exact ⟨h1, Or.inr h3⟩)]
    · let c : Fin n := ⟨δ - 1, by omega⟩
      have huc : (lollipopGraph n δ).dist u c ≤ δ - 1 - u.val := by
        rcases eq_or_lt_of_le (show u.val ≤ δ - 1 by omega) with he | hlt
        · have huc_eq : u = c := Fin.ext (by simp [c]; omega)
          rw [huc_eq, dist_self]; omega
        · exact hconn_step u c hlt (by simp [c]; omega)
      have hcv_ne : c ≠ v := by intro h; have := congrArg Fin.val h; simp [c] at this; omega
      have hcv : (lollipopGraph n δ).dist c v = 1 :=
        dist_eq_one_iff_adj.mpr (by
          rw [lollipopGraph_adj]; exact ⟨hcv_ne, Or.inr ⟨by simp [c], by omega⟩⟩)
      have htri : (lollipopGraph n δ).dist u v ≤
          (lollipopGraph n δ).dist u c + (lollipopGraph n δ).dist c v := hconn.dist_triangle
      omega
    · let c : Fin n := ⟨δ - 1, by omega⟩
      have hvc : (lollipopGraph n δ).dist v c ≤ δ - 1 - v.val := by
        rcases eq_or_lt_of_le (show v.val ≤ δ - 1 by omega) with he | hlt
        · have hvc_eq : v = c := Fin.ext (by simp [c]; omega)
          rw [hvc_eq, dist_self]; omega
        · exact hconn_step v c hlt (by simp [c]; omega)
      have hcu_ne : c ≠ u := by intro h; have := congrArg Fin.val h; simp [c] at this; omega
      have hcu : (lollipopGraph n δ).dist c u = 1 :=
        dist_eq_one_iff_adj.mpr (by
          rw [lollipopGraph_adj]; exact ⟨hcu_ne, Or.inr ⟨by simp [c], by omega⟩⟩)
      have htri : (lollipopGraph n δ).dist u v ≤
          (lollipopGraph n δ).dist u c + (lollipopGraph n δ).dist c v := hconn.dist_triangle
      rw [dist_comm (u := u) (v := c), dist_comm (u := c) (v := v), hcu] at htri
      omega
  · obtain ⟨p, hp⟩ := (hconn u v).exists_walk_length_eq_dist
    rw [← hp]; clear hp
    induction p with
    | nil => simp
    | @cons a b c hadj q ih =>
      rw [Walk.length_cons]
      rw [lollipopGraph_adj] at hadj
      split_ifs at ih ⊢ <;> omega

/-- Distance between two path-stem vertices (`u.val < δ` and `v.val < δ`) in
`lollipopGraph n δ`. -/
theorem dist_lollipopGraph_path {n δ : ℕ} (hδ : 1 ≤ δ) (hn : δ ≤ n) {u v : Fin n}
    (hu : u.val < δ) (hv : v.val < δ) :
    (lollipopGraph n δ).dist u v = (u.val - v.val) + (v.val - u.val) := by
  rw [dist_lollipopGraph hδ hn]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, hu, hv]

/-- Distance from a path-stem vertex (`u.val < δ`) to a strict clique vertex (`δ ≤ v.val`) in
`lollipopGraph n δ`. -/
theorem dist_lollipopGraph_path_clique {n δ : ℕ} (hδ : 1 ≤ δ) (hn : δ ≤ n) {u v : Fin n}
    (hu : u.val < δ) (hv : δ ≤ v.val) :
    (lollipopGraph n δ).dist u v = δ - u.val := by
  rw [dist_lollipopGraph hδ hn]
  have huv : u ≠ v := fun h ↦ by subst h; omega
  have hnot_v : ¬ v.val < δ := by omega
  have hvu1 : δ - 1 ≤ v.val := by omega
  by_cases hu1 : δ - 1 ≤ u.val
  · have hu_eq : u.val = δ - 1 := by omega
    simp only [huv, hnot_v, and_false, hu1, hvu1, and_self, ↓reduceIte]
    omega
  · simp only [huv, hnot_v, and_false, hu1, false_and, hu, ↓reduceIte]
    omega

/-- Distance from a strict clique vertex (`δ ≤ u.val`) to a path-stem vertex (`v.val < δ`) in
`lollipopGraph n δ`. -/
theorem dist_lollipopGraph_clique_path {n δ : ℕ} (hδ : 1 ≤ δ) (hn : δ ≤ n) {u v : Fin n}
    (hu : δ ≤ u.val) (hv : v.val < δ) :
    (lollipopGraph n δ).dist u v = δ - v.val := by
  rw [dist_comm]
  exact dist_lollipopGraph_path_clique hδ hn hv hu

/-- Distance between two distinct clique vertices (`δ - 1 ≤ u.val`, `δ - 1 ≤ v.val`, `u ≠ v`) in
`lollipopGraph n δ` is `1`. -/
theorem dist_lollipopGraph_clique_ne {n δ : ℕ} {u v : Fin n}
    (hu : δ - 1 ≤ u.val) (hv : δ - 1 ≤ v.val) (hne : u ≠ v) :
    (lollipopGraph n δ).dist u v = 1 :=
  dist_eq_one_iff_adj.mpr (by rw [lollipopGraph_adj]; exact ⟨hne, Or.inr ⟨hu, hv⟩⟩)

/-- For $1 \le \delta < n$, `lollipopGraph n δ` has diameter $\delta$. -/
theorem diam_lollipopGraph {n δ : ℕ} (hδ : 1 ≤ δ) (hn : δ < n) :
    (lollipopGraph n δ).diam = δ := by
  have hconn := connected_lollipopGraph (n := n) hδ (by omega)
  have hed_ne : (lollipopGraph n δ).ediam ≠ ⊤ := connected_ediam_ne_top hconn
  apply le_antisymm
  · have hed : (lollipopGraph n δ).ediam ≤ δ := ediam_le_of_edist_le fun u v ↦ by
      rw [← (hconn u v).coe_dist_eq_edist]
      refine Nat.cast_le.mpr ?_
      rw [dist_lollipopGraph hδ (by omega)]
      split_ifs <;> omega
    exact ENat.toNat_le_of_le_natCast hed
  · let u0 : Fin n := ⟨0, by omega⟩
    let vn : Fin n := ⟨n - 1, by omega⟩
    have hdist : (lollipopGraph n δ).dist u0 vn = δ := by
      rw [dist_lollipopGraph_path_clique hδ (by omega) (by simp [u0]; omega)
        (by simp [vn]; omega)]
      simp [u0]
    have hle := dist_le_diam hed_ne (u := u0) (v := vn)
    omega

/-- Cardinality of `{v : Fin n | δ ≤ v.val}` equals `n - δ` when `δ ≤ n`. -/
theorem card_filter_ge_fin {n δ : ℕ} (hn : δ ≤ n) :
    (Finset.univ.filter fun v : Fin n ↦ δ ≤ v.val).card = n - δ := by
  let f : Fin (n - δ) → Fin n := fun i ↦ ⟨δ + i.val, by omega⟩
  have hfinj : Function.Injective f := fun i j h ↦ Fin.ext (by
    have := congrArg Fin.val h; simp [f] at this; omega)
  have heq : Finset.univ.filter (fun v : Fin n ↦ δ ≤ v.val) = Finset.univ.image f := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h ↦ ⟨⟨x.val - δ, by omega⟩, Fin.ext (by simp [f]; omega)⟩,
      fun ⟨i, hi⟩ ↦ by rw [← hi]; simp [f]⟩
  rw [heq, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]

end LollipopGraph

end Papers.arxiv_2106_14314
