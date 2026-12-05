module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Mattiolo, Giuseppe Mazzuoccolo,
   Vahan Mkrtchyan, "On sublinear approximations for the Petersen coloring conjecture",
   arXiv:2104.09241 (v1), https://arxiv.org/abs/2104.09241. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2104_09241.Basic
public import Papers.arxiv_2104_09241.CyclicConstructions
public import Papers.arxiv_2104_09241.CyclicFourConnected

/-!
# Sublinear Approximations for the Petersen Coloring Conjecture

This module formalizes the definition of sublinear functions, the main equivalence theorems for
bridgeless, $2$-connected ($2$-edge-connected), $3$-connected ($3$-edge-connected), and cyclically
$4$-edge-connected cubic multigraphs from Section 2, and the general sublinear equivalence
conjecture (Conjecture 3 and Table 1) from Section 1 of Davide Mattiolo, Giuseppe Mazzuoccolo, and
Vahan Mkrtchyan, *On sublinear approximations for the Petersen coloring conjecture*
(`arXiv:2104.09241v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_09241.IsSublinear`, `Papers.arxiv_2104_09241.isSublinear_zero`,
  `Papers.arxiv_2104_09241.isSublinear_const`, `Papers.arxiv_2104_09241.IsSublinear.mono`,
  `Papers.arxiv_2104_09241.IsSublinear.exists_lt_of_pos`,
  `Papers.arxiv_2104_09241.IsSublinear.exists_two_mul_lt_of_pos`: sublinear functions
  $f : \mathbb{N} \to \mathbb{N}$ ($\lim_{n \to \infty} f(n)/n = 0$) and their asymptotic growth
  properties.
* `Papers.arxiv_2104_09241.exists_index_not_isAbnormalEdge`: pigeonhole principle for abnormal
  edges across pairwise-disjoint edge subsets indexed by a finite type.
* `Papers.arxiv_2104_09241.petersenColoringConjecture_iff_exists_isSublinear_bridgeless`:
  Jaeger's Petersen Coloring Conjecture holds if and only if there exists a sublinear function $f$
  such that every finite loopless bridgeless cubic multigraph $G$ admits a proper $5$-edge-coloring
  $c$ with $|N_G(c)| \le f(|V(G)|)$.
* `Papers.arxiv_2104_09241.exists_edgeColoring_abnormal_le_five_of_cyclicOneEdgeJoin`,
  `Papers.arxiv_2104_09241.forall_twoVertexConnected_abnormal_le_five_iff_exists_isSublinear`,
  `Papers.arxiv_2104_09241.forall_twoEdgeConnected_abnormal_le_five_iff_exists_isSublinear`:
  recoloring a single deleted edge from an abnormal-free copy of `cyclicOneEdgeJoin` with at most
  $5$ abnormal edges, and the equivalence between a sublinear abnormal-edge bound and the uniform
  bound $|N_G(c)| \le 5$ on $2$-connected ($2$-edge-connected) cubic multigraphs.
* `Papers.arxiv_2104_09241.exists_edgeColoring_abnormal_le_seven_of_vertexReplacementGraph`,
  `Papers.arxiv_2104_09241.forall_threeVertexConnected_abnormal_le_seven_iff_exists_isSublinear`,
  `Papers.arxiv_2104_09241.forall_threeEdgeConnected_abnormal_le_seven_iff_exists_isSublinear`:
  recoloring the three edges incident to a deleted vertex from an abnormal-free copy of
  `vertexReplacementGraph` with at most $7$ abnormal edges, and the equivalence between a sublinear
  abnormal-edge bound and the uniform bound $|N_G(c)| \le 7$ on $3$-connected ($3$-edge-connected)
  cubic multigraphs.
* `exists_edgeColoring_abnormal_le_nine_of_cyclicTwoEdgeJoin`,
  `forall_cyclicallyFourEdgeConnected_abnormal_le_nine_iff_exists_isSublinear`:
  recoloring two independent deleted edges at distance $1$ from an abnormal-free copy of
  `cyclicTwoEdgeJoin` with at most $9$ abnormal edges, and the equivalence between a sublinear
  abnormal-edge bound and the uniform bound $|N_G(c)| \le 9$ on cyclically $4$-edge-connected cubic
  multigraphs.
* `SublinearBridgelessBound`, `SublinearTwoConnectedBound`, `SublinearThreeConnectedBound`,
  `SublinearCyclicallyFourEdgeConnectedBound`, `PetersenSublinearEquivalenceConjecture`,
  `petersenColoringConjecture_iff_sublinearBridgelessBound`,
  `sublinearBridgelessBound_imp_sublinearTwoConnectedBound`,
  `sublinearTwoConnectedBound_imp_sublinearThreeConnectedBound`,
  `sublinearThreeConnectedBound_imp_sublinearCyclicallyFourEdgeConnectedBound`:
  Conjecture 3 (``), Table 1 (``), and the
  unconditional downward implication chain among its five statements (a)--(e).

## Source correspondence

* Abstract (line 162) and Section 1 (lines 247--248): `IsSublinear`, `isSublinear_def`,
  `isSublinear_iff`, `isSublinear_zero`, `isSublinear_const`, `IsSublinear.mono`,
  `IsSublinear.exists_lt_of_pos`, `IsSublinear.exists_two_mul_lt_of_pos`.
* Section 1, Conjecture 3 (``, lines 251--263) and Table 1
  (``, lines 266--282): `SublinearBridgelessBound`, `SublinearTwoConnectedBound`,
  `SublinearThreeConnectedBound`, `SublinearCyclicallyFourEdgeConnectedBound`,
  `PetersenSublinearEquivalenceConjecture`,
  `petersenColoringConjecture_iff_sublinearBridgelessBound`,
  `sublinearBridgelessBound_imp_sublinearTwoConnectedBound`,
  `sublinearTwoConnectedBound_imp_sublinearThreeConnectedBound`,
  `sublinearThreeConnectedBound_imp_sublinearCyclicallyFourEdgeConnectedBound`.
* Section 2, Theorem 1 (``, lines 293--308):
  `petersenColoringConjecture_iff_exists_isSublinear_bridgeless`.
* Section 2, Theorem 2 (``, lines 312--328):
  `exists_edgeColoring_abnormal_le_five_of_cyclicOneEdgeJoin`,
  `forall_twoVertexConnected_abnormal_le_five_iff_exists_isSublinear`,
  `forall_twoEdgeConnected_abnormal_le_five_iff_exists_isSublinear`.
* Section 2, Theorem 3 (``, lines 333--352):
  `exists_edgeColoring_abnormal_le_seven_of_vertexReplacementGraph`,
  `forall_threeVertexConnected_abnormal_le_seven_iff_exists_isSublinear`,
  `forall_threeEdgeConnected_abnormal_le_seven_iff_exists_isSublinear`.
* Section 2, Theorem 4 (``, lines 481--496):
  `exists_edgeColoring_abnormal_le_nine_of_cyclicTwoEdgeJoin`,
  `forall_cyclicallyFourEdgeConnected_abnormal_le_nine_iff_exists_isSublinear`.

## Formalization Notes

None.
-/

public section

open Set Filter
open scoped Graph Topology

namespace Papers.arxiv_2104_09241

universe u v w

variable {α : Type u} {β : Type v} {C : Type w}

/-! ### Part 1: Sublinear functions $f : \mathbb{N} \to \mathbb{N}$ -/

/-- A function $f : \mathbb{N} \to \mathbb{N}$ is **sublinear** if
$\lim_{n \to +\infty} f(n) / n = 0$ in $\mathbb{R}$. -/
def IsSublinear (f : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) atTop (nhds 0)

/-- Definitional expansion of `IsSublinear`. -/
theorem isSublinear_def (f : ℕ → ℕ) :
    IsSublinear f = Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) atTop (nhds 0) := by rfl

/-- Characterization of `IsSublinear f`. -/
@[simp, grind =]
theorem isSublinear_iff {f : ℕ → ℕ} :
    IsSublinear f ↔ Tendsto (fun n : ℕ ↦ (f n : ℝ) / (n : ℝ)) atTop (nhds 0) := Iff.rfl

/-- The identically zero function $n \mapsto 0$ is sublinear. -/
theorem isSublinear_zero : IsSublinear (fun _ ↦ 0) := by
  rw [isSublinear_iff]
  simp

/-- Any constant function $n \mapsto c$ is sublinear. -/
theorem isSublinear_const (c : ℕ) : IsSublinear (fun _ ↦ c) := by
  rw [isSublinear_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((c : ℝ) / ε)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_max_le_right hn)
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one hn1
  have hnN : (c : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast (le_of_max_le_left hn))
  have hdiv_nonneg : 0 ≤ (c : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg c) hn0.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiv_nonneg, div_lt_iff₀ hn0]
  have hlt := (div_lt_iff₀ hε).mp hnN
  linarith

/-- Any function $g : \mathbb{N} \to \mathbb{N}$ bounded pointwise by a sublinear function $f$ is
sublinear. -/
theorem IsSublinear.mono {f g : ℕ → ℕ} (hf : IsSublinear f) (hfg : ∀ n, g n ≤ f n) :
    IsSublinear g := by
  rw [isSublinear_iff, Metric.tendsto_atTop] at hf ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hgn : 0 ≤ (g n : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfn : 0 ≤ (f n : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hle : (g n : ℝ) / (n : ℝ) ≤ (f n : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hfg n) (Nat.cast_nonneg _)
  have hdist := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hfn] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hgn]
  exact lt_of_le_of_lt hle hdist

/-- If $f : \mathbb{N} \to \mathbb{N}$ is sublinear and $m > 0$, then for every $t_0 \in \mathbb{N}$
there exists $t \ge t_0$ such that $f(t m) < t$. -/
theorem IsSublinear.exists_lt_of_pos {f : ℕ → ℕ} (hf : IsSublinear f) {m : ℕ} (hm : 0 < m)
    (t₀ : ℕ) : ∃ t ≥ t₀, f (t * m) < t := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf (1 / (m : ℝ)) (one_div_pos.mpr hmR)
  let t := max (max t₀ 1) N
  have ht₀ : t₀ ≤ t := le_trans (le_max_left t₀ 1) (le_max_left _ N)
  have ht1 : 1 ≤ t := le_trans (le_max_right t₀ 1) (le_max_left _ N)
  have htN : N ≤ t := le_max_right _ N
  have htm_ge : N ≤ t * m := le_trans htN (Nat.le_mul_of_pos_right t hm)
  have htR : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ht1)
  have htmR : (0 : ℝ) < ((t * m : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; exact mul_pos htR hmR
  have hdist := hN (t * m) htm_ge
  have hnonneg : 0 ≤ (f (t * m) : ℝ) / ((t * m : ℕ) : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) htmR.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, div_lt_iff₀ htmR, Nat.cast_mul] at hdist
  have hmul : (1 / (m : ℝ)) * ((t : ℝ) * (m : ℝ)) = (t : ℝ) := by
    rw [one_div, mul_comm (t : ℝ) (m : ℝ), inv_mul_cancel_left₀ hmR.ne']
  rw [hmul] at hdist
  exact ⟨t, ht₀, Nat.cast_lt.mp hdist⟩

/-- If $f : \mathbb{N} \to \mathbb{N}$ is sublinear and $m > 0$, then for every $t_0 \in \mathbb{N}$
there exists $t \ge t_0$ such that $f(2 t m) < t$. -/
theorem IsSublinear.exists_two_mul_lt_of_pos {f : ℕ → ℕ} (hf : IsSublinear f) {m : ℕ}
    (hm : 0 < m) (t₀ : ℕ) : ∃ t ≥ t₀, f (2 * t * m) < t := by
  obtain ⟨t, ht₀, ht⟩ := hf.exists_lt_of_pos (m := 2 * m) (by omega) t₀
  exact ⟨t, ht₀, by simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using ht⟩

/-! ### Part 2: Pigeonhole principle and small-order helpers -/

/-- Any subset `F : Set (Fin k)` with `F.ncard < k` misses at least one color `a : Fin k`. -/
private theorem exists_fin_notMem_of_ncard_lt {k : ℕ} {F : Set (Fin k)} (hF : F.ncard < k) :
    ∃ a : Fin k, a ∉ F := by
  by_contra! hall
  have huniv : F = Set.univ := Set.eq_univ_of_forall hall
  rw [huniv, Set.ncard_univ, Nat.card_fin] at hF
  exact lt_irrefl k hF

/-- Pigeonhole principle for abnormal edges across a family of pairwise-disjoint edge subsets
indexed by a finite type `ι`: if `(abnormalEdgeSet H c).ncard < Fintype.card ι`, then some fiber
`S i` contains no abnormal edges of `H`. -/
theorem exists_index_not_isAbnormalEdge {α_H β_H ι : Type*} [Fintype ι]
    (H : Graph α_H β_H) [Finite E(H)] (c : H.EdgeColoring C) (S : ι → Set E(H))
    (hdisj : ∀ ⦃i j : ι⦄ ⦃e : E(H)⦄, e ∈ S i → e ∈ S j → i = j)
    (hcard : (abnormalEdgeSet H c).ncard < Fintype.card ι) :
    ∃ i : ι, ∀ e ∈ S i, ¬ IsAbnormalEdge H c e := by
  by_contra! hall
  choose f hfS hfabn using hall
  have hfinj : Function.Injective f := fun i j hij ↦ hdisj (hfS i) (hij ▸ hfS j)
  have hsub : f '' Set.univ ⊆ abnormalEdgeSet H c := by
    rintro _ ⟨i, -, rfl⟩; exact mem_abnormalEdgeSet.mpr (hfabn i)
  have hle : Fintype.card ι ≤ (abnormalEdgeSet H c).ncard := by
    have h1 : (f '' Set.univ).ncard = Fintype.card ι := by
      rw [Set.ncard_image_of_injective Set.univ hfinj, Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [← h1]
    exact Set.ncard_le_ncard hsub (Set.toFinite _)
  exact not_lt_of_ge hle hcard

/-- Every loopless cubic multigraph `G` with `V(G).ncard ≤ 2` admits a normal $5$-edge-coloring
(and hence a proper $5$-edge-coloring with $0$ abnormal edges). -/
private theorem admitsNormalEdgeColoring_five_of_ncard_vertexSet_le_two {G : Graph α β}
    [G.Loopless] [Finite V(G)] (hG : G.IsRegularOfDegree 3) (hV : V(G).ncard ≤ 2) :
    AdmitsNormalEdgeColoring G 5 := by
  have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
  have hE_le : Nat.card E(G) ≤ 3 := by
    rw [Nat.card_coe_set_eq]
    by_cases hne : V(G).Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      have hsub : (Set.univ : Set E(G)) ⊆ incidentEdgeSet G v₀ := by
        intro e _
        obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
        have hpair_sub : ({x, y} : Set α) ⊆ V(G) := by
          rintro z (rfl | rfl); exacts [hxy.left_mem, hxy.right_mem]
        have hpair_eq : ({x, y} : Set α) = V(G) :=
          Set.eq_of_subset_of_ncard_le hpair_sub
            (by rw [Set.ncard_pair hxy.ne]; exact hV) (Set.toFinite V(G))
        have hv₀_pair : v₀ ∈ ({x, y} : Set α) := hpair_eq.symm ▸ hv₀
        rcases hv₀_pair with rfl | rfl
        · exact mem_incidentEdgeSet.mpr hxy.inc_left
        · exact mem_incidentEdgeSet.mpr hxy.inc_right
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_univ, Nat.card_coe_set_eq,
        ncard_incidentEdgeSet_of_isRegularOfDegree hG hv₀] at hle
      exact hle
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hE_emp : E(G) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
        exact Set.notMem_empty x (hne ▸ hxy.left_mem)
      rw [hE_emp, Set.ncard_empty]
      decide
  let emb : E(G) ↪ Fin 3 := (Finite.equivFin E(G)).toEmbedding.trans (Fin.castLEEmb hE_le)
  let c₃ : G.EdgeColoring (Fin 3) := G.lineGraph.recolorOfEmbedding emb G.lineGraph.selfColoring
  exact AdmitsNormalEdgeColoring.mono (by decide : 3 ≤ 5)
    (admitsNormalEdgeColoring_iff.mpr ⟨c₃, isNormalEdgeColoring_of_fin_three hG c₃⟩)

/-! ### Part 3: Sublinear abnormal-edge characterization of the Petersen Coloring Conjecture -/

/-- Restricting a proper edge-coloring `c` of `disjointCopies t G` to the `i`-th copy of `G`
preserves incident color sets and abnormal edges. -/
private theorem exists_normalEdgeColoring_of_disjointCopies {t : ℕ} {G : Graph α β}
    (c : (disjointCopies t G).EdgeColoring C) (i : Fin t)
    (hi : ∀ e' : E(disjointCopies t G), e'.1.1 = i → ¬ IsAbnormalEdge (disjointCopies t G) c e') :
    ∃ c' : G.EdgeColoring C, IsNormalEdgeColoring G c' := by
  let H := disjointCopies t G
  let emb : E(G) → E(H) := fun e ↦ ⟨(i, e.1), mem_edgeSet_disjointCopies.mpr e.2⟩
  have hinc_emb {e : E(G)} {v : α} (he : G.Inc e.1 v) : H.Inc (emb e).1 (i, v) :=
    (disjointCopies_inc (e := (i, e.1)) (p := (i, v))).mpr ⟨rfl, he⟩
  have hvalid : ∀ ⦃e f : E(G)⦄ ⦃v : α⦄, e ≠ f → G.Inc e.1 v → G.Inc f.1 v →
      c (emb e) ≠ c (emb f) := by
    intro e f v hef he hf
    have hemb_ne : emb e ≠ emb f := fun h ↦
      hef (Subtype.ext (Prod.mk.inj (Subtype.mk.inj h)).2)
    exact c.ne_of_inc hemb_ne (hinc_emb he) (hinc_emb hf)
  let c' : G.EdgeColoring C := Graph.EdgeColoring.mk (fun e ↦ c (emb e)) hvalid
  have hc'_apply (e : E(G)) : c' e = c (emb e) := congrFun (Graph.EdgeColoring.coe_mk _ _) e
  have hcol_set (v : α) : incidentColorSet G c' v = incidentColorSet H c (i, v) := by
    ext a
    simp only [mem_incidentColorSet, hc'_apply]
    refine ⟨fun ⟨e, he, ha⟩ ↦ ⟨emb e, hinc_emb he, ha⟩, ?_⟩
    rintro ⟨⟨⟨j, e₁⟩, he₁⟩, hinc, ha⟩
    obtain ⟨rfl, hincG⟩ := disjointCopies_inc.mp hinc
    exact ⟨⟨e₁, mem_edgeSet_disjointCopies.mp he₁⟩, hincG, ha⟩
  refine ⟨c', isNormalEdgeColoring_iff.mpr fun e ↦ ?_⟩
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet e.2
  have huv_H : H.IsLink (emb e).1 (i, u) (i, v) :=
    (disjointCopies_isLink (e := (i, e.1)) (p := (i, u)) (q := (i, v))).mpr ⟨rfl, rfl, huv⟩
  have hunion : edgeColorUnion G c' e = edgeColorUnion H c (emb e) := by
    rw [edgeColorUnion_eq_of_isLink c' huv, edgeColorUnion_eq_of_isLink c huv_H,
      hcol_set u, hcol_set v]
  have hnot_abn : ¬ IsAbnormalEdge G c' e := by
    rw [isAbnormalEdge_iff, isPoorEdge_iff, isRichEdge_iff, hunion,
      ← isPoorEdge_iff, ← isRichEdge_iff, ← isAbnormalEdge_iff]
    exact hi (emb e) rfl
  rw [isAbnormalEdge_iff] at hnot_abn
  tauto

/-- Jaeger's Petersen Coloring Conjecture is equivalent to the existence of a sublinear function
$f : \mathbb{N} \to \mathbb{N}$ such that every finite loopless bridgeless cubic multigraph $G$
admits a proper $5$-edge-coloring $c$ with at most $f(|V(G)|)$ abnormal edges. -/
theorem petersenColoringConjecture_iff_exists_isSublinear_bridgeless :
    PetersenColoringConjecture ↔
      ∃ f : ℕ → ℕ, IsSublinear f ∧
        ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
          G.IsRegularOfDegree 3 → IsBridgeless G →
          ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ f V(G).ncard := by
  rw [petersenColoringConjecture_def]
  refine ⟨fun hPCC ↦ ⟨fun _ ↦ 0, isSublinear_zero, ?_⟩, fun ⟨f, hf, hsub⟩ ↦ ?_⟩
  · intro α β G _ _ hG hbr
    have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
    obtain ⟨c, hc⟩ := admitsNormalEdgeColoring_iff.mp
      ((colorableBy_petersenMultigraph_iff_admitsNormalEdgeColoring_five hG).mp (hPCC G hG hbr))
    exact ⟨c, by rw [isNormalEdgeColoring_iff_ncard_abnormalEdgeSet_eq_zero.mp hc]⟩
  · intro α β G _ _ hG hbr
    rw [colorableBy_petersenMultigraph_iff_admitsNormalEdgeColoring_five hG]
    by_cases hV : V(G).ncard ≤ 2
    · exact admitsNormalEdgeColoring_five_of_ncard_vertexSet_le_two hG hV
    · obtain ⟨t, ht1, hft⟩ := hf.exists_lt_of_pos (m := V(G).ncard) (by omega) 1
      have : NeZero t := ⟨by omega⟩
      let H := disjointCopies t G
      have hH_reg : H.IsRegularOfDegree 3 := isRegularOfDegree_disjointCopies hG
      have hH_br : IsBridgeless H :=
        isBridgeless_iff.mpr (not_isBridge_disjointCopies (isBridgeless_iff.mp hbr))
      have : Finite E(H) := finite_edgeSet_of_isRegularOfDegree hH_reg
      obtain ⟨c, hc⟩ := hsub H hH_reg hH_br
      rw [ncard_vertexSet_disjointCopies] at hc
      have hlt : (abnormalEdgeSet H c).ncard < Fintype.card (Fin t) := by
        rw [Fintype.card_fin]; exact lt_of_le_of_lt hc hft
      obtain ⟨i, hi⟩ := exists_index_not_isAbnormalEdge H c
        (fun i : Fin t ↦ {e' : E(H) | e'.1.1 = i})
        (fun _ _ _ h1 h2 ↦ h1.symm.trans h2) hlt
      exact admitsNormalEdgeColoring_iff.mpr (exists_normalEdgeColoring_of_disjointCopies c i hi)

/-! ### Part 4: Single-edge recoloring and sublinear equivalence for $2$-connected cubic graphs -/

/-- Any edge `e ∈ E(G)` distinct from `e₀` embeds into copy `i` of `cyclicOneEdgeJoin`. -/
private theorem inl_mem_edgeSet_cyclicOneEdgeJoin {t : ℕ} [NeZero t] {G : Graph α β}
    {e₀ : β} {u v : α} (hlink : G.IsLink e₀ u v) (i : Fin t) {e : β}
    (he : e ∈ E(G)) (hne : e ≠ e₀) :
    (.inl (i, e) : (Fin t × β) ⊕ Fin t) ∈ E(cyclicOneEdgeJoin t G e₀ u v hlink) := by
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  exact ((cyclicOneEdgeJoin_isLink_inl (ie := (i, e)) (p := (i, x)) (q := (i, y))).mpr
    ⟨hne, rfl, rfl, hxy⟩).edge_mem

/-- If `cyclicOneEdgeJoin t G e₀ u v hlink` admits a proper $5$-edge-coloring `c` having no
abnormal internal edges in copy `i`, then `G` admits a proper $5$-edge-coloring `c'` with at most
$5$ abnormal edges. -/
theorem exists_edgeColoring_abnormal_le_five_of_cyclicOneEdgeJoin {t : ℕ} [NeZero t]
    {G : Graph α β} [Finite V(G)] (hG : G.IsRegularOfDegree 3)
    {e₀ : β} {u v : α} (hlink : G.IsLink e₀ u v)
    (c : (cyclicOneEdgeJoin t G e₀ u v hlink).EdgeColoring (Fin 5)) (i : Fin t)
    (hi : ∀ e' : E(cyclicOneEdgeJoin t G e₀ u v hlink),
      (∃ e : β, e'.1 = .inl (i, e)) →
        ¬ IsAbnormalEdge (cyclicOneEdgeJoin t G e₀ u v hlink) c e') :
    ∃ c' : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c').ncard ≤ 5 := by
  classical
  have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
  let H := cyclicOneEdgeJoin t G e₀ u v hlink
  let e₀' : E(G) := ⟨e₀, hlink.edge_mem⟩
  have he₀_inc (w : α) : G.Inc e₀ w ↔ w = u ∨ w = v :=
    ⟨fun hw ↦ hw.eq_or_eq_of_isLink hlink,
      fun h ↦ h.elim (fun h ↦ h.symm ▸ hlink.inc_left) (fun h ↦ h.symm ▸ hlink.inc_right)⟩
  let emb (e : E(G)) (he : e ≠ e₀') : E(H) :=
    ⟨.inl (i, e.1),
      inl_mem_edgeSet_cyclicOneEdgeJoin hlink i e.2 (fun h ↦ he (Subtype.ext h))⟩
  have hinc_emb {e : E(G)} (he : e ≠ e₀') {w : α} (hew : G.Inc e.1 w) :
      H.Inc (emb e he).1 (i, w) :=
    (cyclicOneEdgeJoin_inc_inl (ie := (i, e.1)) (p := (i, w))).mpr
      ⟨fun h ↦ he (Subtype.ext h), rfl, hew⟩
  let c₀ (e : E(G)) : Fin 5 := if he : e = e₀' then 0 else c (emb e he)
  let N_uv : Set E(G) := (incidentEdgeSet G u \ {e₀'}) ∪ (incidentEdgeSet G v \ {e₀'})
  have hcard_u : (incidentEdgeSet G u \ {e₀'}).ncard = 2 := by
    have h1 := Set.ncard_sdiff_singleton_add_one (s := incidentEdgeSet G u)
      ((mem_incidentEdgeSet (e := e₀')).mpr hlink.inc_left) (Set.toFinite _)
    have h2 := ncard_incidentEdgeSet_of_isRegularOfDegree hG hlink.left_mem
    omega
  have hcard_v : (incidentEdgeSet G v \ {e₀'}).ncard = 2 := by
    have h1 := Set.ncard_sdiff_singleton_add_one (s := incidentEdgeSet G v)
      ((mem_incidentEdgeSet (e := e₀')).mpr hlink.inc_right) (Set.toFinite _)
    have h2 := ncard_incidentEdgeSet_of_isRegularOfDegree hG hlink.right_mem
    omega
  have hN_uv_le : N_uv.ncard ≤ 4 :=
    (Set.ncard_union_le _ _).trans (by rw [hcard_u, hcard_v])
  have hF_lt : (c₀ '' N_uv).ncard < 5 :=
    lt_of_le_of_lt ((Set.ncard_image_le (Set.toFinite _)).trans hN_uv_le) (by decide)
  obtain ⟨a₀, ha₀⟩ := exists_fin_notMem_of_ncard_lt hF_lt
  let col (e : E(G)) : Fin 5 := if he : e = e₀' then a₀ else c (emb e he)
  have hcol_ne {e : E(G)} (he : e ≠ e₀') : col e = c (emb e he) := by
    dsimp [col]; exact dite_eq_right he
  have hc₀_eq {e : E(G)} (he : e ≠ e₀') : c₀ e = col e := by
    rw [hcol_ne he]; dsimp [c₀]; exact dite_eq_right he
  have hcol_e₀ : col e₀' = a₀ := by dsimp [col]; exact dite_eq_left rfl
  have hne_of_inc_e₀ {f : E(G)} {w : α} (hf : f ≠ e₀') (hw : G.Inc e₀ w)
      (hfw : G.Inc f.1 w) : col e₀' ≠ col f := by
    rw [hcol_e₀, ← hc₀_eq hf]
    intro heq
    apply ha₀
    refine ⟨f, ?_, heq.symm⟩
    rcases (he₀_inc w).mp hw with rfl | rfl
    · exact .inl ⟨mem_incidentEdgeSet.mpr hfw, hf⟩
    · exact .inr ⟨mem_incidentEdgeSet.mpr hfw, hf⟩
  have hvalid : ∀ ⦃e f : E(G)⦄ ⦃w : α⦄, e ≠ f → G.Inc e.1 w → G.Inc f.1 w →
      col e ≠ col f := by
    intro e f w hef he hf
    by_cases he₀ : e = e₀'
    · subst he₀; exact hne_of_inc_e₀ hef.symm he hf
    · by_cases hf₀ : f = e₀'
      · subst hf₀; exact (hne_of_inc_e₀ hef hf he).symm
      · rw [hcol_ne he₀, hcol_ne hf₀]
        have hemb_ne : emb e he₀ ≠ emb f hf₀ := fun h ↦
          hef (Subtype.ext (Prod.mk.inj (Sum.inl.inj (Subtype.mk.inj h))).2)
        exact c.ne_of_inc hemb_ne (hinc_emb he₀ he) (hinc_emb hf₀ hf)
  let c' : G.EdgeColoring (Fin 5) := Graph.EdgeColoring.mk col hvalid
  have hc'_apply (e : E(G)) : c' e = col e := congrFun (Graph.EdgeColoring.coe_mk _ _) e
  have hcol_set {x : α} (hxu : x ≠ u) (hxv : x ≠ v) :
      incidentColorSet G c' x = incidentColorSet H c (i, x) := by
    ext a
    simp only [mem_incidentColorSet, hc'_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, hex, rfl⟩
      have he₀ : e ≠ e₀' := fun h ↦ by
        have hex₀ : G.Inc e₀ x := by rw [← show e.1 = e₀ from congrArg Subtype.val h]; exact hex
        rcases (he₀_inc x).mp hex₀ with rfl | rfl <;> tauto
      exact ⟨emb e he₀, hinc_emb he₀ hex, (hcol_ne he₀).symm⟩
    · rintro ⟨⟨e_H, he_H⟩, hinc_H, rfl⟩
      rcases e_H with ⟨j, e₁⟩ | j
      · obtain ⟨hne₀, rfl, hincG⟩ := cyclicOneEdgeJoin_inc_inl.mp hinc_H
        let e : E(G) := ⟨e₁, hincG.edge_mem⟩
        have he₀ : e ≠ e₀' := fun h ↦ hne₀ (congrArg Subtype.val h)
        exact ⟨e, hincG, hcol_ne he₀⟩
      · rcases cyclicOneEdgeJoin_inc_inr.mp hinc_H with h | h
        · exact (hxv (Prod.mk.inj h).2).elim
        · exact (hxu (Prod.mk.inj h).2).elim
  have habn_sub : abnormalEdgeSet G c' ⊆ incidentEdgeSet G u ∪ incidentEdgeSet G v := by
    intro e he_abn
    by_contra hnot_inc
    rw [Set.mem_union, mem_incidentEdgeSet, mem_incidentEdgeSet, not_or] at hnot_inc
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have hxu : x ≠ u := fun h ↦ hnot_inc.1 (h ▸ hxy.inc_left)
    have hxv : x ≠ v := fun h ↦ hnot_inc.2 (h ▸ hxy.inc_left)
    have hyu : y ≠ u := fun h ↦ hnot_inc.1 (h ▸ hxy.inc_right)
    have hyv : y ≠ v := fun h ↦ hnot_inc.2 (h ▸ hxy.inc_right)
    have he₀ : e ≠ e₀' := fun h ↦ hnot_inc.1 (by
      rw [show e.1 = e₀ from congrArg Subtype.val h]; exact hlink.inc_left)
    have hxy_H : H.IsLink (emb e he₀).1 (i, x) (i, y) :=
      (cyclicOneEdgeJoin_isLink_inl (ie := (i, e.1)) (p := (i, x)) (q := (i, y))).mpr
        ⟨fun h ↦ he₀ (Subtype.ext h), rfl, rfl, hxy⟩
    have hunion : edgeColorUnion G c' e = edgeColorUnion H c (emb e he₀) := by
      rw [edgeColorUnion_eq_of_isLink c' hxy, edgeColorUnion_eq_of_isLink c hxy_H,
        hcol_set hxu hxv, hcol_set hyu hyv]
    have hH_abn : IsAbnormalEdge H c (emb e he₀) := by
      rw [isAbnormalEdge_iff, isPoorEdge_iff, isRichEdge_iff, ← hunion,
        ← isPoorEdge_iff, ← isRichEdge_iff, ← isAbnormalEdge_iff]
      exact mem_abnormalEdgeSet.mp he_abn
    exact hi (emb e he₀) ⟨e.1, rfl⟩ hH_abn
  have hunion_eq : incidentEdgeSet G u ∪ incidentEdgeSet G v = insert e₀' N_uv := by
    ext e
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      mem_incidentEdgeSet, N_uv]
    by_cases he : e = e₀'
    · subst he; exact ⟨fun _ ↦ .inl rfl, fun _ ↦ .inl hlink.inc_left⟩
    · simp [he]
  refine ⟨c', (Set.ncard_le_ncard habn_sub (Set.toFinite _)).trans ?_⟩
  rw [hunion_eq]
  exact (Set.ncard_insert_le e₀' N_uv).trans (by omega)

/-- Every finite loopless $2$-vertex-connected cubic multigraph $G$ admits a proper
$5$-edge-coloring with at most $5$ abnormal edges if and only if there exists a sublinear function
$f : \mathbb{N} \to \mathbb{N}$ such that every finite loopless $2$-vertex-connected cubic
multigraph $G$ admits a proper $5$-edge-coloring with at most $f(|V(G)|)$ abnormal edges. -/
theorem forall_twoVertexConnected_abnormal_le_five_iff_exists_isSublinear :
    (∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
      G.IsRegularOfDegree 3 → G.IsVertexConnected 2 →
      ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ 5) ↔
    (∃ f : ℕ → ℕ, IsSublinear f ∧
      ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
        G.IsRegularOfDegree 3 → G.IsVertexConnected 2 →
        ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ f V(G).ncard) := by
  refine ⟨fun h ↦ ⟨fun _ ↦ 5, isSublinear_const 5, fun α β G _ _ hG hvc ↦ h G hG hvc⟩,
    fun ⟨f, hf, hsub⟩ ↦ ?_⟩
  intro α β G _ _ hG hvc
  have ⟨hcard, _⟩ := (isVertexConnected_two_iff_ncard_and_isEdgeConnected_two hG).mp hvc
  obtain ⟨u, hu⟩ : V(G).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨e₀, he₀⟩ : (G.incidenceSet u).Nonempty :=
    Set.encard_pos.mp (by rw [Graph.isRegularOfDegree_def.mp hG u hu]; decide)
  obtain ⟨v, hlink⟩ := he₀
  obtain ⟨t, ht1, hft⟩ := hf.exists_lt_of_pos (m := V(G).ncard) (by omega) 1
  have : NeZero t := ⟨by omega⟩
  let H := cyclicOneEdgeJoin t G e₀ u v hlink
  have hH_reg : H.IsRegularOfDegree 3 := isRegularOfDegree_cyclicOneEdgeJoin hG
  have hH_vc : H.IsVertexConnected 2 := isVertexConnected_two_cyclicOneEdgeJoin hG hlink hvc
  have : Finite E(H) := finite_edgeSet_of_isRegularOfDegree hH_reg
  obtain ⟨c, hc⟩ := hsub H hH_reg hH_vc
  rw [ncard_vertexSet_cyclicOneEdgeJoin] at hc
  have hlt : (abnormalEdgeSet H c).ncard < Fintype.card (Fin t) := by
    rw [Fintype.card_fin]; exact lt_of_le_of_lt hc hft
  obtain ⟨i, hi⟩ := exists_index_not_isAbnormalEdge H c
    (fun i : Fin t ↦ {e' : E(H) | ∃ e : β, e'.1 = .inl (i, e)})
    (fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ (Prod.mk.inj (Sum.inl.inj (h1.symm.trans h2))).1) hlt
  exact exists_edgeColoring_abnormal_le_five_of_cyclicOneEdgeJoin hG hlink c i hi

/-- Every finite loopless $2$-edge-connected cubic multigraph $G$ admits a proper $5$-edge-coloring
with at most $5$ abnormal edges if and only if there exists a sublinear function
$f : \mathbb{N} \to \mathbb{N}$ such that every finite loopless $2$-edge-connected cubic multigraph
$G$ admits a proper $5$-edge-coloring with at most $f(|V(G)|)$ abnormal edges. -/
theorem forall_twoEdgeConnected_abnormal_le_five_iff_exists_isSublinear :
    (∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
      G.IsRegularOfDegree 3 → G.IsEdgeConnected 2 →
      ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ 5) ↔
    (∃ f : ℕ → ℕ, IsSublinear f ∧
      ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
        G.IsRegularOfDegree 3 → G.IsEdgeConnected 2 →
        ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ f V(G).ncard) := by
  refine ⟨fun h ↦ ⟨fun _ ↦ 5, isSublinear_const 5, fun α β G _ _ hG hec ↦ h G hG hec⟩,
    fun ⟨f, hf, hsub⟩ ↦ ?_⟩
  have hvc_all := forall_twoVertexConnected_abnormal_le_five_iff_exists_isSublinear.mpr
    ⟨f, hf, fun α β G _ _ hG hvc ↦ hsub G hG hvc.isEdgeConnected⟩
  intro α β G _ _ hG hec
  by_cases hV : V(G).ncard ≤ 2
  · have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
    obtain ⟨c, hc⟩ := admitsNormalEdgeColoring_iff.mp
      (admitsNormalEdgeColoring_five_of_ncard_vertexSet_le_two hG hV)
    exact ⟨c, by rw [isNormalEdgeColoring_iff_ncard_abnormalEdgeSet_eq_zero.mp hc]; decide⟩
  · exact hvc_all G hG
      ((isVertexConnected_two_iff_ncard_and_isEdgeConnected_two hG).mpr ⟨by omega, hec⟩)

/-! ### Part 5: Vertex-replacement recoloring and sublinear equivalence for $3$-connected cubic
graphs -/

/-- Any edge `e ∈ E(G)` not incident to `v₀` embeds into copy `cb` of `vertexReplacementGraph`. -/
private theorem inl_mem_edgeSet_vertexReplacementGraph {t : ℕ} [NeZero t] {G : Graph α β}
    [G.Loopless] {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β}
    (hlink₁ : G.IsLink e₁ v₀ v₁) (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃)
    (cb : Fin t × Bool) {e : β} (he : e ∈ E(G)) (hnot : ¬ G.Inc e v₀) :
    (.inl (cb, e) : ((Fin t × Bool) × β) ⊕ ((Fin t × Bool) ⊕ Fin t)) ∈
      E(vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃) := by
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  have hx : x ∉ ({v₀} : Set α) := fun h ↦ hnot (Set.mem_singleton_iff.mp h ▸ hxy.inc_left)
  have hy : y ∉ ({v₀} : Set α) := fun h ↦ hnot (Set.mem_singleton_iff.mp h ▸ hxy.inc_right)
  exact ((vertexReplacementGraph_isLink_inl (ce := (cb, e)) (p := (cb, x)) (q := (cb, y))).mpr
    ⟨rfl, rfl, (Graph.deleteVerts_isLink ..).mpr ⟨hxy, hx, hy⟩⟩).edge_mem

/-- If `vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃` admits a proper
$5$-edge-coloring `c` having no abnormal internal edges in copy `cb`, then `G` admits a proper
$5$-edge-coloring `c'` with at most $7$ abnormal edges. -/
theorem exists_edgeColoring_abnormal_le_seven_of_vertexReplacementGraph {t : ℕ} [NeZero t]
    {G : Graph α β} [G.Simple] [Finite V(G)] (hG : G.IsRegularOfDegree 3)
    {v₀ v₁ v₂ v₃ : α} {e₁ e₂ e₃ : β}
    (hlink₁ : G.IsLink e₁ v₀ v₁) (hlink₂ : G.IsLink e₂ v₀ v₂) (hlink₃ : G.IsLink e₃ v₀ v₃)
    (hv₁₂ : v₁ ≠ v₂) (hv₁₃ : v₁ ≠ v₃) (hv₂₃ : v₂ ≠ v₃)
    (hinc : G.incidenceSet v₀ = {e₁, e₂, e₃})
    (c : (vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃).EdgeColoring (Fin 5))
    (cb : Fin t × Bool)
    (hcb : ∀ e' : E(vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃),
      (∃ e : β, e'.1 = .inl (cb, e)) →
        ¬ IsAbnormalEdge (vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃) c e') :
    ∃ c' : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c').ncard ≤ 7 := by
  classical
  have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
  let H := vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃
  let e₁' : E(G) := ⟨e₁, hlink₁.edge_mem⟩
  let e₂' : E(G) := ⟨e₂, hlink₂.edge_mem⟩
  let e₃' : E(G) := ⟨e₃, hlink₃.edge_mem⟩
  have he₁₂ : e₁' ≠ e₂' := fun h ↦ hv₁₂ (hlink₁.right_unique (Subtype.mk.inj h ▸ hlink₂))
  have he₁₃ : e₁' ≠ e₃' := fun h ↦ hv₁₃ (hlink₁.right_unique (Subtype.mk.inj h ▸ hlink₃))
  have he₂₃ : e₂' ≠ e₃' := fun h ↦ hv₂₃ (hlink₂.right_unique (Subtype.mk.inj h ▸ hlink₃))
  have hinc_v₀ (e : E(G)) : G.Inc e.1 v₀ ↔ e = e₁' ∨ e = e₂' ∨ e = e₃' := by
    change e.1 ∈ G.incidenceSet v₀ ↔ _
    rw [hinc, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Subtype.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  have hlink_v₀ {e : E(G)} {w : α} (hev₀ : G.Inc e.1 v₀) (hew : G.Inc e.1 w) (hw : w ≠ v₀) :
      (e = e₁' ∧ w = v₁) ∨ (e = e₂' ∧ w = v₂) ∨ (e = e₃' ∧ w = v₃) := by
    rcases (hinc_v₀ e).mp hev₀ with rfl | rfl | rfl
    · exact .inl ⟨rfl, (hew.eq_or_eq_of_isLink hlink₁).resolve_left hw⟩
    · exact .inr (.inl ⟨rfl, (hew.eq_or_eq_of_isLink hlink₂).resolve_left hw⟩)
    · exact .inr (.inr ⟨rfl, (hew.eq_or_eq_of_isLink hlink₃).resolve_left hw⟩)
  let b₁ : E(H) :=
    ⟨.inr (.inl cb), (vertexReplacementGraph_isLink_inr_inl.mpr (.inl ⟨rfl, rfl⟩)).edge_mem⟩
  let a₁ : Fin 5 := c b₁
  let emb (e : E(G)) (he : ¬ G.Inc e.1 v₀) : E(H) :=
    ⟨.inl (cb, e.1),
      inl_mem_edgeSet_vertexReplacementGraph hlink₁ hlink₂ hlink₃ cb e.2 he⟩
  let c_int (e : E(G)) : Fin 5 := if he : G.Inc e.1 v₀ then a₁ else c (emb e he)
  have hcard_sdiff {w : α} {ew : E(G)} (hw : w ∈ V(G)) (hew : G.Inc ew.1 w) :
      (incidentEdgeSet G w \ {ew}).ncard = 2 := by
    have h1 := Set.ncard_sdiff_singleton_add_one (s := incidentEdgeSet G w)
      (mem_incidentEdgeSet.mpr hew) (Set.toFinite _)
    have h2 := ncard_incidentEdgeSet_of_isRegularOfDegree hG hw
    omega
  have hcard_v₂ : (incidentEdgeSet G v₂ \ {e₂'}).ncard = 2 :=
    hcard_sdiff hlink₂.right_mem hlink₂.inc_right
  have hcard_v₃ : (incidentEdgeSet G v₃ \ {e₃'}).ncard = 2 :=
    hcard_sdiff hlink₃.right_mem hlink₃.inc_right
  have hF₂_lt : (insert a₁ (c_int '' (incidentEdgeSet G v₂ \ {e₂'}))).ncard < 5 := by
    have h1 := Set.ncard_insert_le a₁ (c_int '' (incidentEdgeSet G v₂ \ {e₂'}))
    have h2 := Set.ncard_image_le (f := c_int) (Set.toFinite (incidentEdgeSet G v₂ \ {e₂'}))
    omega
  obtain ⟨a₂, ha₂⟩ := exists_fin_notMem_of_ncard_lt hF₂_lt
  have hF₃_lt : (insert a₁ (insert a₂ (c_int '' (incidentEdgeSet G v₃ \ {e₃'})))).ncard < 5 := by
    have h1 := Set.ncard_insert_le a₁ (insert a₂ (c_int '' (incidentEdgeSet G v₃ \ {e₃'})))
    have h2 := Set.ncard_insert_le a₂ (c_int '' (incidentEdgeSet G v₃ \ {e₃'}))
    have h3 := Set.ncard_image_le (f := c_int) (Set.toFinite (incidentEdgeSet G v₃ \ {e₃'}))
    omega
  obtain ⟨a₃, ha₃⟩ := exists_fin_notMem_of_ncard_lt hF₃_lt
  rw [Set.mem_insert_iff, not_or] at ha₂
  rw [Set.mem_insert_iff, Set.mem_insert_iff, not_or, not_or] at ha₃
  let col (e : E(G)) : Fin 5 := if e = e₂' then a₂ else if e = e₃' then a₃ else c_int e
  have hcol_e₁ : col e₁' = a₁ := by
    dsimp [col, c_int]
    rw [ite_eq_right_iff.mpr fun h ↦ (he₁₂ h).elim,
      ite_eq_right_iff.mpr fun h ↦ (he₁₃ h).elim, dite_eq_left hlink₁.inc_left]
  have hcol_e₂ : col e₂' = a₂ := by dsimp [col]; exact ite_eq_left rfl
  have hcol_e₃ : col e₃' = a₃ := by
    dsimp [col]
    rw [ite_eq_right_iff.mpr fun h ↦ (he₂₃ h.symm).elim, ite_eq_left rfl]
  have hcol_not_v₀ {e : E(G)} (he : ¬ G.Inc e.1 v₀) : col e = c (emb e he) := by
    have he₂ : e ≠ e₂' := fun h ↦ he (by
      rw [show e.1 = e₂ from congrArg Subtype.val h]; exact hlink₂.inc_left)
    have he₃ : e ≠ e₃' := fun h ↦ he (by
      rw [show e.1 = e₃ from congrArg Subtype.val h]; exact hlink₃.inc_left)
    dsimp [col, c_int]
    rw [ite_eq_right_iff.mpr fun h ↦ (he₂ h).elim,
      ite_eq_right_iff.mpr fun h ↦ (he₃ h).elim]
    exact dite_eq_right he
  have hc_int_eq_col {e : E(G)} (he : ¬ G.Inc e.1 v₀) : c_int e = col e := by
    rw [hcol_not_v₀ he]; dsimp [c_int]; exact dite_eq_right he
  have hnot_inc_v₀_of_inc {f : E(G)} {w : α} (hfw : G.Inc f.1 w) (hw : w ≠ v₀)
      (h1 : w = v₁ → f ≠ e₁') (h2 : w = v₂ → f ≠ e₂') (h3 : w = v₃ → f ≠ e₃') :
      ¬ G.Inc f.1 v₀ := fun hfv₀ ↦ by
    rcases hlink_v₀ hfv₀ hfw hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h1 rfl rfl
    · exact h2 rfl rfl
    · exact h3 rfl rfl
  have hinc_emb {f : E(G)} {w : α} (hf : ¬ G.Inc f.1 v₀) (hfw : G.Inc f.1 w) :
      H.Inc (emb f hf).1 (cb, w) := by
    obtain ⟨z, hfz⟩ := hfw
    have hw₀ : w ∉ ({v₀} : Set α) := fun h ↦ hf (Set.mem_singleton_iff.mp h ▸ hfz.inc_left)
    have hz₀ : z ∉ ({v₀} : Set α) := fun h ↦ hf (Set.mem_singleton_iff.mp h ▸ hfz.inc_right)
    exact ⟨(cb, z), (vertexReplacementGraph_isLink_inl (ce := (cb, f.1))
      (p := (cb, w)) (q := (cb, z))).mpr
      ⟨rfl, rfl, (Graph.deleteVerts_isLink ..).mpr ⟨hfz, hw₀, hz₀⟩⟩⟩
  have hne_of_inc_v₀ {e f : E(G)} {w : α} (hef : e ≠ f) (hev₀ : G.Inc e.1 v₀)
      (hew : G.Inc e.1 w) (hfw : G.Inc f.1 w) : col e ≠ col f := by
    by_cases hw₀ : w = v₀
    · subst hw₀
      rcases (hinc_v₀ e).mp hew with rfl | rfl | rfl <;>
        rcases (hinc_v₀ f).mp hfw with rfl | rfl | rfl
      · exact (hef rfl).elim
      · rw [hcol_e₁, hcol_e₂]; exact Ne.symm ha₂.1
      · rw [hcol_e₁, hcol_e₃]; exact Ne.symm ha₃.1
      · rw [hcol_e₂, hcol_e₁]; exact ha₂.1
      · exact (hef rfl).elim
      · rw [hcol_e₂, hcol_e₃]; exact Ne.symm ha₃.2.1
      · rw [hcol_e₃, hcol_e₁]; exact ha₃.1
      · rw [hcol_e₃, hcol_e₂]; exact ha₃.2.1
      · exact (hef rfl).elim
    · rcases hlink_v₀ hev₀ hew hw₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hfv₀ : ¬ G.Inc f.1 v₀ := hnot_inc_v₀_of_inc hfw hw₀ (fun _ ↦ hef.symm)
          (fun h ↦ (hv₁₂ h).elim) (fun h ↦ (hv₁₃ h).elim)
        rw [hcol_e₁, hcol_not_v₀ hfv₀]
        have hb₁_inc : H.Inc b₁.1 (cb, w) :=
          ⟨((cyclicNext t cb.1, cb.2), v₂),
            vertexReplacementGraph_isLink_inr_inl.mpr (.inl ⟨rfl, rfl⟩)⟩
        have hb₁_ne : b₁ ≠ emb f hfv₀ := fun h ↦ Sum.inr_ne_inl (Subtype.mk.inj h)
        exact c.ne_of_inc hb₁_ne hb₁_inc (hinc_emb hfv₀ hfw)
      · have hfv₀ : ¬ G.Inc f.1 v₀ := hnot_inc_v₀_of_inc hfw hw₀
          (fun h ↦ (hv₁₂ h.symm).elim) (fun _ ↦ hef.symm) (fun h ↦ (hv₂₃ h).elim)
        rw [hcol_e₂, ← hc_int_eq_col hfv₀]
        exact fun h ↦ ha₂.2 ⟨f, ⟨mem_incidentEdgeSet.mpr hfw, hef.symm⟩, h.symm⟩
      · have hfv₀ : ¬ G.Inc f.1 v₀ := hnot_inc_v₀_of_inc hfw hw₀
          (fun h ↦ (hv₁₃ h.symm).elim) (fun h ↦ (hv₂₃ h.symm).elim) (fun _ ↦ hef.symm)
        rw [hcol_e₃, ← hc_int_eq_col hfv₀]
        exact fun h ↦ ha₃.2.2 ⟨f, ⟨mem_incidentEdgeSet.mpr hfw, hef.symm⟩, h.symm⟩
  have hvalid : ∀ ⦃e f : E(G)⦄ ⦃w : α⦄, e ≠ f → G.Inc e.1 w → G.Inc f.1 w →
      col e ≠ col f := by
    intro e f w hef hew hfw
    by_cases hev₀ : G.Inc e.1 v₀
    · exact hne_of_inc_v₀ hef hev₀ hew hfw
    · by_cases hfv₀ : G.Inc f.1 v₀
      · exact (hne_of_inc_v₀ hef.symm hfv₀ hfw hew).symm
      · rw [hcol_not_v₀ hev₀, hcol_not_v₀ hfv₀]
        have hemb_ne : emb e hev₀ ≠ emb f hfv₀ := fun h ↦
          hef (Subtype.ext (Prod.mk.inj (Sum.inl.inj (Subtype.mk.inj h))).2)
        exact c.ne_of_inc hemb_ne (hinc_emb hev₀ hew) (hinc_emb hfv₀ hfw)
  let c' : G.EdgeColoring (Fin 5) := Graph.EdgeColoring.mk col hvalid
  have hc'_apply (e : E(G)) : c' e = col e := congrFun (Graph.EdgeColoring.coe_mk _ _) e
  have hcol_set {x : α} (hx₀ : x ≠ v₀) (hx₂ : x ≠ v₂) (hx₃ : x ≠ v₃) :
      incidentColorSet G c' x = incidentColorSet H c (cb, x) := by
    ext a
    simp only [mem_incidentColorSet, hc'_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, hex, rfl⟩
      by_cases hev₀ : G.Inc e.1 v₀
      · rcases hlink_v₀ hev₀ hex hx₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨b₁, ⟨((cyclicNext t cb.1, cb.2), v₂),
            vertexReplacementGraph_isLink_inr_inl.mpr (.inl ⟨rfl, rfl⟩)⟩, hcol_e₁.symm⟩
        · exact (hx₂ rfl).elim
        · exact (hx₃ rfl).elim
      · exact ⟨emb e hev₀, hinc_emb hev₀ hex, (hcol_not_v₀ hev₀).symm⟩
    · rintro ⟨⟨e_H, he_H⟩, ⟨q, hlink_H⟩, rfl⟩
      rcases e_H with ⟨cb', e₀⟩ | (cb' | i)
      · obtain ⟨rfl, _, hdel⟩ := vertexReplacementGraph_isLink_inl.mp hlink_H
        obtain ⟨hlinkG, _, hqv₀⟩ := (Graph.deleteVerts_isLink ..).mp hdel
        let e : E(G) := ⟨e₀, hlinkG.edge_mem⟩
        have hev₀ : ¬ G.Inc e.1 v₀ := fun hv₀ ↦ by
          rcases hv₀.eq_or_eq_of_isLink hlinkG with rfl | rfl <;> tauto
        exact ⟨e, ⟨q.2, hlinkG⟩, hcol_not_v₀ hev₀⟩
      · rcases vertexReplacementGraph_isLink_inr_inl.mp hlink_H with ⟨h1, _⟩ | ⟨h1, _⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
          exact ⟨e₁', hlink₁.inc_right, hcol_e₁⟩
        · exact (hx₂ (Prod.mk.inj h1).2).elim
      · rcases vertexReplacementGraph_isLink_inr_inr.mp hlink_H with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          exact (hx₃ (Prod.mk.inj h1).2).elim
  have habn_sub : abnormalEdgeSet G c' ⊆
      incidentEdgeSet G v₀ ∪ incidentEdgeSet G v₂ ∪ incidentEdgeSet G v₃ := by
    intro e he_abn
    by_contra hnot_inc
    simp only [Set.mem_union, mem_incidentEdgeSet, not_or] at hnot_inc
    obtain ⟨⟨hnot₀, hnot₂⟩, hnot₃⟩ := hnot_inc
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have hx₀ : x ≠ v₀ := fun h ↦ hnot₀ (h ▸ hxy.inc_left)
    have hx₂ : x ≠ v₂ := fun h ↦ hnot₂ (h ▸ hxy.inc_left)
    have hx₃ : x ≠ v₃ := fun h ↦ hnot₃ (h ▸ hxy.inc_left)
    have hy₀ : y ≠ v₀ := fun h ↦ hnot₀ (h ▸ hxy.inc_right)
    have hy₂ : y ≠ v₂ := fun h ↦ hnot₂ (h ▸ hxy.inc_right)
    have hy₃ : y ≠ v₃ := fun h ↦ hnot₃ (h ▸ hxy.inc_right)
    have hxy_H : H.IsLink (emb e hnot₀).1 (cb, x) (cb, y) :=
      (vertexReplacementGraph_isLink_inl (ce := (cb, e.1)) (p := (cb, x)) (q := (cb, y))).mpr
        ⟨rfl, rfl, (Graph.deleteVerts_isLink ..).mpr
          ⟨hxy, Set.notMem_singleton_iff.mpr hx₀, Set.notMem_singleton_iff.mpr hy₀⟩⟩
    have hunion : edgeColorUnion G c' e = edgeColorUnion H c (emb e hnot₀) := by
      rw [edgeColorUnion_eq_of_isLink c' hxy, edgeColorUnion_eq_of_isLink c hxy_H,
        hcol_set hx₀ hx₂ hx₃, hcol_set hy₀ hy₂ hy₃]
    have hH_abn : IsAbnormalEdge H c (emb e hnot₀) := by
      rw [isAbnormalEdge_iff, isPoorEdge_iff, isRichEdge_iff, ← hunion,
        ← isPoorEdge_iff, ← isRichEdge_iff, ← isAbnormalEdge_iff]
      exact mem_abnormalEdgeSet.mp he_abn
    exact hcb (emb e hnot₀) ⟨e.1, rfl⟩ hH_abn
  have hunion_sub : incidentEdgeSet G v₀ ∪ incidentEdgeSet G v₂ ∪ incidentEdgeSet G v₃ ⊆
      incidentEdgeSet G v₀ ∪ (incidentEdgeSet G v₂ \ {e₂'}) ∪
        (incidentEdgeSet G v₃ \ {e₃'}) := by
    rintro e ((he₀ | he₂) | he₃)
    · exact .inl (.inl he₀)
    · by_cases h : e = e₂'
      · subst h; exact .inl (.inl ((mem_incidentEdgeSet (e := e₂')).mpr hlink₂.inc_left))
      · exact .inl (.inr ⟨he₂, h⟩)
    · by_cases h : e = e₃'
      · subst h; exact .inl (.inl ((mem_incidentEdgeSet (e := e₃')).mpr hlink₃.inc_left))
      · exact .inr ⟨he₃, h⟩
  have hcard_v₀ : (incidentEdgeSet G v₀).ncard = 3 :=
    ncard_incidentEdgeSet_of_isRegularOfDegree hG hlink₁.left_mem
  have hle7 : (incidentEdgeSet G v₀ ∪ (incidentEdgeSet G v₂ \ {e₂'}) ∪
      (incidentEdgeSet G v₃ \ {e₃'})).ncard ≤ 7 := by
    have h1 := Set.ncard_union_le
      (incidentEdgeSet G v₀ ∪ (incidentEdgeSet G v₂ \ {e₂'}))
      (incidentEdgeSet G v₃ \ {e₃'})
    have h2 := Set.ncard_union_le (incidentEdgeSet G v₀) (incidentEdgeSet G v₂ \ {e₂'})
    omega
  refine ⟨c', (Set.ncard_le_ncard (habn_sub.trans hunion_sub) (Set.toFinite _)).trans hle7⟩

/-- Every finite loopless $3$-vertex-connected cubic multigraph $G$ admits a proper
$5$-edge-coloring with at most $7$ abnormal edges if and only if there exists a sublinear function
$f : \mathbb{N} \to \mathbb{N}$ such that every finite loopless $3$-vertex-connected cubic
multigraph $G$ admits a proper $5$-edge-coloring with at most $f(|V(G)|)$ abnormal edges. -/
theorem forall_threeVertexConnected_abnormal_le_seven_iff_exists_isSublinear :
    (∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
      G.IsRegularOfDegree 3 → G.IsVertexConnected 3 →
      ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ 7) ↔
    (∃ f : ℕ → ℕ, IsSublinear f ∧
      ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
        G.IsRegularOfDegree 3 → G.IsVertexConnected 3 →
        ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ f V(G).ncard) := by
  refine ⟨fun h ↦ ⟨fun _ ↦ 7, isSublinear_const 7, fun α β G _ _ hG hvc ↦ h G hG hvc⟩,
    fun ⟨f, hf, hsub⟩ ↦ ?_⟩
  intro α β G _ _ hG hvc
  have ⟨hcard3, hec⟩ := (isVertexConnected_three_iff_isEdgeConnected_three hG).mp hvc
  have ⟨hgt2, _⟩ := (isVertexConnected_three_iff_ncard_and_isEdgeConnected_three hG).mp hvc
  let _ : G.Simple := simple_of_isEdgeConnected_three hG hcard3 hec
  obtain ⟨v₀, hv₀⟩ : V(G).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨v₁, v₂, v₃, e₁, e₂, e₃, hlink₁, hlink₂, hlink₃, hv₁₂, hv₁₃, hv₂₃, _, _, _, hinc⟩ :=
    exists_three_neighbors_of_simple_cubic hG hv₀
  obtain ⟨t, ht3, hft⟩ := hf.exists_two_mul_lt_of_pos (m := V(G).ncard - 1) (by omega) 3
  have : NeZero t := ⟨by omega⟩
  let H := vertexReplacementGraph t G v₀ v₁ v₂ v₃ hlink₁ hlink₂ hlink₃
  let _ : H.Loopless := loopless_vertexReplacementGraph hlink₁ hlink₂ hlink₃ hv₁₂
  have hH_reg : H.IsRegularOfDegree 3 :=
    isRegularOfDegree_three_vertexReplacementGraph hG hlink₁ hlink₂ hlink₃ hv₁₂ hv₁₃ hv₂₃ hinc
  have hH_vc : H.IsVertexConnected 3 :=
    isVertexConnected_three_vertexReplacementGraph hG hlink₁ hlink₂ hlink₃
      hv₁₂ hv₁₃ hv₂₃ hinc hvc ht3
  have : Finite E(H) := finite_edgeSet_of_isRegularOfDegree hH_reg
  obtain ⟨c, hc⟩ := hsub H hH_reg hH_vc
  rw [ncard_vertexSet_vertexReplacementGraph] at hc
  have hlt : (abnormalEdgeSet H c).ncard < Fintype.card (Fin t × Bool) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have h1 := lt_of_le_of_lt hc hft
    omega
  obtain ⟨cb, hcb⟩ := exists_index_not_isAbnormalEdge H c
    (fun cb : Fin t × Bool ↦ {e' : E(H) | ∃ e : β, e'.1 = .inl (cb, e)})
    (fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ (Prod.mk.inj (Sum.inl.inj (h1.symm.trans h2))).1) hlt
  exact exists_edgeColoring_abnormal_le_seven_of_vertexReplacementGraph hG
    hlink₁ hlink₂ hlink₃ hv₁₂ hv₁₃ hv₂₃ hinc c cb hcb

/-- Every finite loopless $3$-edge-connected cubic multigraph $G$ admits a proper $5$-edge-coloring
with at most $7$ abnormal edges if and only if there exists a sublinear function
$f : \mathbb{N} \to \mathbb{N}$ such that every finite loopless $3$-edge-connected cubic multigraph
$G$ admits a proper $5$-edge-coloring with at most $f(|V(G)|)$ abnormal edges. -/
theorem forall_threeEdgeConnected_abnormal_le_seven_iff_exists_isSublinear :
    (∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
      G.IsRegularOfDegree 3 → G.IsEdgeConnected 3 →
      ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ 7) ↔
    (∃ f : ℕ → ℕ, IsSublinear f ∧
      ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
        G.IsRegularOfDegree 3 → G.IsEdgeConnected 3 →
        ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ f V(G).ncard) := by
  refine ⟨fun h ↦ ⟨fun _ ↦ 7, isSublinear_const 7, fun α β G _ _ hG hec ↦ h G hG hec⟩,
    fun ⟨f, hf, hsub⟩ ↦ ?_⟩
  have hvc_all := forall_threeVertexConnected_abnormal_le_seven_iff_exists_isSublinear.mpr
    ⟨f, hf, fun α β G _ _ hG hvc ↦ hsub G hG hvc.isEdgeConnected⟩
  intro α β G _ _ hG hec
  by_cases hV : V(G).ncard ≤ 2
  · have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
    obtain ⟨c, hc⟩ := admitsNormalEdgeColoring_iff.mp
      (admitsNormalEdgeColoring_five_of_ncard_vertexSet_le_two hG hV)
    exact ⟨c, by rw [isNormalEdgeColoring_iff_ncard_abnormalEdgeSet_eq_zero.mp hc]; decide⟩
  · exact hvc_all G hG
      ((isVertexConnected_three_iff_ncard_and_isEdgeConnected_three hG).mpr ⟨by omega, hec⟩)

/-! ### Part 6: Two-edge recoloring and sublinear equivalence for cyclically $4$-edge-connected
cubic graphs -/

/-- Any edge `e ∈ E(G)` distinct from `e₁` and `e₂` embeds into copy `i` of `cyclicTwoEdgeJoin`. -/
private theorem inl_mem_edgeSet_cyclicTwoEdgeJoin {t : ℕ} [NeZero t] {G : Graph α β}
    {e₁ e₂ : β} (a b c d : α) (i : Fin t) {e : β}
    (he : e ∈ E(G)) (hne₁ : e ≠ e₁) (hne₂ : e ≠ e₂) :
    (.inl (i, e) : (Fin t × β) ⊕ (Fin t × Bool)) ∈
      E(cyclicTwoEdgeJoin t G e₁ e₂ a b c d) := by
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
  exact ((cyclicTwoEdgeJoin_isLink_inl (t := t) (G := G) (e₁ := e₁) (e₂ := e₂)
    (a := a) (b := b) (c := c) (d := d) (i := i) (f := e) (u := (i, x)) (v := (i, y))).mpr
    ⟨rfl, rfl, hne₁, hne₂, hxy⟩).edge_mem

/-- A finite loopless $3$-edge-connected cubic multigraph on fewer than $4$ vertices has at most $2$
vertices. -/
private theorem ncard_vertexSet_le_two_of_isEdgeConnected_three_of_lt_four {G : Graph α β}
    [G.Loopless] [Finite V(G)] (hG : G.IsRegularOfDegree 3) (hec : G.IsEdgeConnected 3)
    (hlt : V(G).ncard < 4) : V(G).ncard ≤ 2 := by
  by_contra! hgt2
  have hcard3 : 3 ≤ ENat.card V(G) := by
    rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq]
    exact_mod_cast (by omega : 3 ≤ V(G).ncard)
  let _ : G.Simple := simple_of_isEdgeConnected_three hG hcard3 hec
  have hcard4 : 4 ≤ ENat.card V(G) :=
    four_le_card_of_simple_cubic hG (Set.nonempty_of_ncard_ne_zero (by omega))
  rw [ENat.card_eq_coe_natCard, Nat.card_coe_set_eq] at hcard4
  have h4 : 4 ≤ V(G).ncard := by exact_mod_cast hcard4
  omega

/-- If `cyclicTwoEdgeJoin t G e₁ e₂ a b c d` (where `e₁ = ab`, `e₀ = bc`, `e₂ = cd` form a path of
length $3$ with `{a, b}` disjoint from `{c, d}`) admits a proper $5$-edge-coloring `colH` having no
abnormal internal edges in copy `i`, then `G` admits a proper $5$-edge-coloring `c'` with at most
$9$ abnormal edges. -/
theorem exists_edgeColoring_abnormal_le_nine_of_cyclicTwoEdgeJoin {t : ℕ} [NeZero t]
    {G : Graph α β} [Finite V(G)] (hG : G.IsRegularOfDegree 3)
    {a b c d : α} {e₁ e₀ e₂ : β}
    (h₁ : G.IsLink e₁ a b) (h₀ : G.IsLink e₀ b c) (h₂ : G.IsLink e₂ c d)
    (hdisj : Disjoint ({a, b} : Set α) {c, d})
    (colH : (cyclicTwoEdgeJoin t G e₁ e₂ a b c d).EdgeColoring (Fin 5)) (i : Fin t)
    (hi : ∀ e' : E(cyclicTwoEdgeJoin t G e₁ e₂ a b c d),
      (∃ e : β, e'.1 = .inl (i, e)) →
        ¬ IsAbnormalEdge (cyclicTwoEdgeJoin t G e₁ e₂ a b c d) colH e') :
    ∃ c' : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c').ncard ≤ 9 := by
  classical
  have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
  let H := cyclicTwoEdgeJoin t G e₁ e₂ a b c d
  let e₁' : E(G) := ⟨e₁, h₁.edge_mem⟩
  let e₀' : E(G) := ⟨e₀, h₀.edge_mem⟩
  let e₂' : E(G) := ⟨e₂, h₂.edge_mem⟩
  have he₁_inc (w : α) : G.Inc e₁ w ↔ w = a ∨ w = b :=
    ⟨fun hw ↦ hw.eq_or_eq_of_isLink h₁,
      fun h ↦ h.elim (fun h ↦ h.symm ▸ h₁.inc_left) (fun h ↦ h.symm ▸ h₁.inc_right)⟩
  have he₂_inc (w : α) : G.Inc e₂ w ↔ w = c ∨ w = d :=
    ⟨fun hw ↦ hw.eq_or_eq_of_isLink h₂,
      fun h ↦ h.elim (fun h ↦ h.symm ▸ h₂.inc_left) (fun h ↦ h.symm ▸ h₂.inc_right)⟩
  have hnot_inc_both (w : α) : ¬ (G.Inc e₁ w ∧ G.Inc e₂ w) := by
    rintro ⟨hw₁, hw₂⟩
    have hw_ab : w ∈ ({a, b} : Set α) := by
      rcases (he₁_inc w).mp hw₁ with rfl | rfl <;> simp
    have hw_cd : w ∈ ({c, d} : Set α) := by
      rcases (he₂_inc w).mp hw₂ with rfl | rfl <;> simp
    exact Set.disjoint_left.mp hdisj hw_ab hw_cd
  have he₁₂ : e₁' ≠ e₂' := fun h ↦
    hnot_inc_both a ⟨h₁.inc_left,
      by rw [← show e₁ = e₂ from congrArg Subtype.val h]; exact h₁.inc_left⟩
  have he₀₁ : e₀' ≠ e₁' := fun h ↦
    hnot_inc_both c ⟨by rw [← show e₀ = e₁ from congrArg Subtype.val h]; exact h₀.inc_right,
      h₂.inc_left⟩
  have he₀₂ : e₀' ≠ e₂' := fun h ↦
    hnot_inc_both b ⟨h₁.inc_right,
      by rw [← show e₀ = e₂ from congrArg Subtype.val h]; exact h₀.inc_left⟩
  let emb (e : E(G)) (he : e ≠ e₁' ∧ e ≠ e₂') : E(H) :=
    ⟨.inl (i, e.1), inl_mem_edgeSet_cyclicTwoEdgeJoin a b c d i e.2
      (fun h ↦ he.1 (Subtype.ext h)) (fun h ↦ he.2 (Subtype.ext h))⟩
  have hinc_emb {e : E(G)} (he : e ≠ e₁' ∧ e ≠ e₂') {w : α} (hew : G.Inc e.1 w) :
      H.Inc (emb e he).1 (i, w) := by
    obtain ⟨z, hez⟩ := hew
    exact ⟨(i, z), (cyclicTwoEdgeJoin_isLink_inl (t := t) (G := G) (e₁ := e₁) (e₂ := e₂)
      (a := a) (b := b) (c := c) (d := d) (i := i) (f := e.1) (u := (i, w)) (v := (i, z))).mpr
      ⟨rfl, rfl, fun h ↦ he.1 (Subtype.ext h), fun h ↦ he.2 (Subtype.ext h), hez⟩⟩
  let c₀ (e : E(G)) : Fin 5 := if he : e ≠ e₁' ∧ e ≠ e₂' then colH (emb e he) else 0
  have hcard_sdiff {w : α} {ew : E(G)} (hw : w ∈ V(G)) (hew : G.Inc ew.1 w) :
      (incidentEdgeSet G w \ {ew}).ncard = 2 := by
    have h1 := Set.ncard_sdiff_singleton_add_one (s := incidentEdgeSet G w)
      ((mem_incidentEdgeSet (e := ew)).mpr hew) (Set.toFinite _)
    have h2 := ncard_incidentEdgeSet_of_isRegularOfDegree hG hw
    omega
  let N_ab : Set E(G) := (incidentEdgeSet G a \ {e₁'}) ∪ (incidentEdgeSet G b \ {e₁'})
  let N_cd : Set E(G) := (incidentEdgeSet G c \ {e₂'}) ∪ (incidentEdgeSet G d \ {e₂'})
  have hcard_a : (incidentEdgeSet G a \ {e₁'}).ncard = 2 := hcard_sdiff h₁.left_mem h₁.inc_left
  have hcard_b : (incidentEdgeSet G b \ {e₁'}).ncard = 2 := hcard_sdiff h₁.right_mem h₁.inc_right
  have hcard_c : (incidentEdgeSet G c \ {e₂'}).ncard = 2 := hcard_sdiff h₂.left_mem h₂.inc_left
  have hcard_d : (incidentEdgeSet G d \ {e₂'}).ncard = 2 := hcard_sdiff h₂.right_mem h₂.inc_right
  have hN_ab_le : N_ab.ncard ≤ 4 := (Set.ncard_union_le _ _).trans (by rw [hcard_a, hcard_b])
  have hN_cd_le : N_cd.ncard ≤ 4 := (Set.ncard_union_le _ _).trans (by rw [hcard_c, hcard_d])
  have hF₁_lt : (c₀ '' N_ab).ncard < 5 :=
    lt_of_le_of_lt ((Set.ncard_image_le (Set.toFinite _)).trans hN_ab_le) (by decide)
  have hF₂_lt : (c₀ '' N_cd).ncard < 5 :=
    lt_of_le_of_lt ((Set.ncard_image_le (Set.toFinite _)).trans hN_cd_le) (by decide)
  obtain ⟨a₁, ha₁⟩ := exists_fin_notMem_of_ncard_lt hF₁_lt
  obtain ⟨a₂, ha₂⟩ := exists_fin_notMem_of_ncard_lt hF₂_lt
  let col (e : E(G)) : Fin 5 := if e = e₁' then a₁ else if e = e₂' then a₂ else c₀ e
  have hcol_e₁ : col e₁' = a₁ := by dsimp [col]; exact ite_eq_left rfl
  have hcol_e₂ : col e₂' = a₂ := by
    dsimp [col]
    rw [ite_eq_right_iff.mpr fun h ↦ (he₁₂ h.symm).elim, ite_eq_left rfl]
  have hcol_ne {e : E(G)} (he : e ≠ e₁' ∧ e ≠ e₂') : col e = colH (emb e he) := by
    dsimp [col, c₀]
    rw [ite_eq_right_iff.mpr fun h ↦ (he.1 h).elim,
      ite_eq_right_iff.mpr fun h ↦ (he.2 h).elim, dite_eq_left he]
  have hc₀_eq_col {e : E(G)} (he : e ≠ e₁' ∧ e ≠ e₂') : c₀ e = col e := by
    rw [hcol_ne he]; dsimp [c₀]; exact dite_eq_left he
  have hne_of_inc_e₁ {f : E(G)} {w : α} (hf₁ : f ≠ e₁') (hw : G.Inc e₁ w)
      (hfw : G.Inc f.1 w) : col e₁' ≠ col f := by
    have hf₂ : f ≠ e₂' := fun h ↦ hnot_inc_both w
      ⟨hw, by rw [← show f.1 = e₂ from congrArg Subtype.val h]; exact hfw⟩
    rw [hcol_e₁, ← hc₀_eq_col ⟨hf₁, hf₂⟩]
    intro heq
    apply ha₁
    refine ⟨f, ?_, heq.symm⟩
    rcases (he₁_inc w).mp hw with rfl | rfl
    · exact .inl ⟨mem_incidentEdgeSet.mpr hfw, hf₁⟩
    · exact .inr ⟨mem_incidentEdgeSet.mpr hfw, hf₁⟩
  have hne_of_inc_e₂ {f : E(G)} {w : α} (hf₂ : f ≠ e₂') (hw : G.Inc e₂ w)
      (hfw : G.Inc f.1 w) : col e₂' ≠ col f := by
    have hf₁ : f ≠ e₁' := fun h ↦ hnot_inc_both w
      ⟨by rw [← show f.1 = e₁ from congrArg Subtype.val h]; exact hfw, hw⟩
    rw [hcol_e₂, ← hc₀_eq_col ⟨hf₁, hf₂⟩]
    intro heq
    apply ha₂
    refine ⟨f, ?_, heq.symm⟩
    rcases (he₂_inc w).mp hw with rfl | rfl
    · exact .inl ⟨mem_incidentEdgeSet.mpr hfw, hf₂⟩
    · exact .inr ⟨mem_incidentEdgeSet.mpr hfw, hf₂⟩
  have hvalid : ∀ ⦃e f : E(G)⦄ ⦃w : α⦄, e ≠ f → G.Inc e.1 w → G.Inc f.1 w →
      col e ≠ col f := by
    intro e f w hef hew hfw
    by_cases he₁ : e = e₁'
    · subst he₁; exact hne_of_inc_e₁ hef.symm hew hfw
    · by_cases hf₁ : f = e₁'
      · subst hf₁; exact (hne_of_inc_e₁ hef hfw hew).symm
      · by_cases he₂ : e = e₂'
        · subst he₂; exact hne_of_inc_e₂ hef.symm hew hfw
        · by_cases hf₂ : f = e₂'
          · subst hf₂; exact (hne_of_inc_e₂ hef hfw hew).symm
          · rw [hcol_ne ⟨he₁, he₂⟩, hcol_ne ⟨hf₁, hf₂⟩]
            have hemb_ne : emb e ⟨he₁, he₂⟩ ≠ emb f ⟨hf₁, hf₂⟩ := fun h ↦
              hef (Subtype.ext (Prod.mk.inj (Sum.inl.inj (Subtype.mk.inj h))).2)
            exact colH.ne_of_inc hemb_ne (hinc_emb ⟨he₁, he₂⟩ hew) (hinc_emb ⟨hf₁, hf₂⟩ hfw)
  let c' : G.EdgeColoring (Fin 5) := Graph.EdgeColoring.mk col hvalid
  have hc'_apply (e : E(G)) : c' e = col e := congrFun (Graph.EdgeColoring.coe_mk _ _) e
  have hcol_set {x : α} (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) (hxd : x ≠ d) :
      incidentColorSet G c' x = incidentColorSet H colH (i, x) := by
    ext a_col
    simp only [mem_incidentColorSet, hc'_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, hex, rfl⟩
      have he₁ : e ≠ e₁' := fun h ↦ by
        have hex₁ : G.Inc e₁ x := by rw [← show e.1 = e₁ from congrArg Subtype.val h]; exact hex
        rcases (he₁_inc x).mp hex₁ with rfl | rfl <;> tauto
      have he₂ : e ≠ e₂' := fun h ↦ by
        have hex₂ : G.Inc e₂ x := by rw [← show e.1 = e₂ from congrArg Subtype.val h]; exact hex
        rcases (he₂_inc x).mp hex₂ with rfl | rfl <;> tauto
      exact ⟨emb e ⟨he₁, he₂⟩, hinc_emb ⟨he₁, he₂⟩ hex, (hcol_ne ⟨he₁, he₂⟩).symm⟩
    · rintro ⟨⟨e_H, he_H⟩, ⟨q, hlink_H⟩, rfl⟩
      rcases e_H with ⟨j, f⟩ | ⟨j, _ | _⟩
      · obtain ⟨rfl, _, hf₁, hf₂, hlinkG⟩ := cyclicTwoEdgeJoin_isLink_inl.mp hlink_H
        let e : E(G) := ⟨f, hlinkG.edge_mem⟩
        have he₁ : e ≠ e₁' := fun h ↦ hf₁ (congrArg Subtype.val h)
        have he₂ : e ≠ e₂' := fun h ↦ hf₂ (congrArg Subtype.val h)
        exact ⟨e, ⟨q.2, hlinkG⟩, hcol_ne ⟨he₁, he₂⟩⟩
      · rcases (cyclicTwoEdgeJoin_isLink_inr_false.mp hlink_H).2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hxd (Prod.mk.inj h1).2).elim
        · exact (hxa (Prod.mk.inj h1).2).elim
      · rcases (cyclicTwoEdgeJoin_isLink_inr_true.mp hlink_H).2.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (hxc (Prod.mk.inj h1).2).elim
        · exact (hxb (Prod.mk.inj h1).2).elim
  have habn_sub : abnormalEdgeSet G c' ⊆
      (incidentEdgeSet G a ∪ incidentEdgeSet G b) ∪
        (incidentEdgeSet G c ∪ incidentEdgeSet G d) := by
    intro e he_abn
    by_contra hnot_inc
    simp only [Set.mem_union, mem_incidentEdgeSet, not_or] at hnot_inc
    obtain ⟨⟨hnota, hnotb⟩, ⟨hnotc, hnotd⟩⟩ := hnot_inc
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have hxa : x ≠ a := fun h ↦ hnota (h ▸ hxy.inc_left)
    have hxb : x ≠ b := fun h ↦ hnotb (h ▸ hxy.inc_left)
    have hxc : x ≠ c := fun h ↦ hnotc (h ▸ hxy.inc_left)
    have hxd : x ≠ d := fun h ↦ hnotd (h ▸ hxy.inc_left)
    have hya : y ≠ a := fun h ↦ hnota (h ▸ hxy.inc_right)
    have hyb : y ≠ b := fun h ↦ hnotb (h ▸ hxy.inc_right)
    have hyc : y ≠ c := fun h ↦ hnotc (h ▸ hxy.inc_right)
    have hyd : y ≠ d := fun h ↦ hnotd (h ▸ hxy.inc_right)
    have he₁ : e ≠ e₁' := fun h ↦ hnota (by
      rw [show e.1 = e₁ from congrArg Subtype.val h]; exact h₁.inc_left)
    have he₂ : e ≠ e₂' := fun h ↦ hnotc (by
      rw [show e.1 = e₂ from congrArg Subtype.val h]; exact h₂.inc_left)
    have hxy_H : H.IsLink (emb e ⟨he₁, he₂⟩).1 (i, x) (i, y) :=
      (cyclicTwoEdgeJoin_isLink_inl (t := t) (G := G) (e₁ := e₁) (e₂ := e₂)
        (a := a) (b := b) (c := c) (d := d) (i := i) (f := e.1)
        (u := (i, x)) (v := (i, y))).mpr
        ⟨rfl, rfl, fun h ↦ he₁ (Subtype.ext h), fun h ↦ he₂ (Subtype.ext h), hxy⟩
    have hunion : edgeColorUnion G c' e = edgeColorUnion H colH (emb e ⟨he₁, he₂⟩) := by
      rw [edgeColorUnion_eq_of_isLink c' hxy, edgeColorUnion_eq_of_isLink colH hxy_H,
        hcol_set hxa hxb hxc hxd, hcol_set hya hyb hyc hyd]
    have hH_abn : IsAbnormalEdge H colH (emb e ⟨he₁, he₂⟩) := by
      rw [isAbnormalEdge_iff, isPoorEdge_iff, isRichEdge_iff, ← hunion,
        ← isPoorEdge_iff, ← isRichEdge_iff, ← isAbnormalEdge_iff]
      exact mem_abnormalEdgeSet.mp he_abn
    exact hi (emb e ⟨he₁, he₂⟩) ⟨e.1, rfl⟩ hH_abn
  let R_cd : Set E(G) :=
    ((incidentEdgeSet G c \ {e₂'}) \ {e₀'}) ∪ (incidentEdgeSet G d \ {e₂'})
  have hunion_sub :
      (incidentEdgeSet G a ∪ incidentEdgeSet G b) ∪
          (incidentEdgeSet G c ∪ incidentEdgeSet G d) ⊆
        insert e₁' N_ab ∪ insert e₂' R_cd := by
    rintro e ((hea | heb) | (hec | hed))
    · by_cases h : e = e₁'
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl ⟨hea, h⟩))
    · by_cases h : e = e₁'
      · exact .inl (.inl h)
      · exact .inl (.inr (.inr ⟨heb, h⟩))
    · by_cases h₂' : e = e₂'
      · exact .inr (.inl h₂')
      · by_cases h₀' : e = e₀'
        · subst h₀'
          exact .inl (.inr (.inr ⟨(mem_incidentEdgeSet (e := e₀')).mpr h₀.inc_left, he₀₁⟩))
        · exact .inr (.inr (.inl ⟨⟨hec, h₂'⟩, h₀'⟩))
    · by_cases h₂' : e = e₂'
      · exact .inr (.inl h₂')
      · exact .inr (.inr (.inr ⟨hed, h₂'⟩))
  have hcard_c_sdiff : ((incidentEdgeSet G c \ {e₂'}) \ {e₀'}).ncard = 1 := by
    have he₀_mem : e₀' ∈ incidentEdgeSet G c \ {e₂'} :=
      ⟨(mem_incidentEdgeSet (e := e₀')).mpr h₀.inc_right, he₀₂⟩
    have h1 := Set.ncard_sdiff_singleton_add_one he₀_mem (Set.toFinite _)
    omega
  have hR_le : R_cd.ncard ≤ 3 :=
    (Set.ncard_union_le _ _).trans (by rw [hcard_c_sdiff, hcard_d])
  have hle9 : (insert e₁' N_ab ∪ insert e₂' R_cd).ncard ≤ 9 := by
    have h1 := Set.ncard_union_le (insert e₁' N_ab) (insert e₂' R_cd)
    have h2 := Set.ncard_insert_le e₁' N_ab
    have h3 := Set.ncard_insert_le e₂' R_cd
    omega
  refine ⟨c', (Set.ncard_le_ncard (habn_sub.trans hunion_sub) (Set.toFinite _)).trans hle9⟩

/-- Every finite loopless cyclically $4$-edge-connected cubic multigraph $G$ admits a proper
$5$-edge-coloring with at most $9$ abnormal edges if and only if there exists a sublinear function
$f : \mathbb{N} \to \mathbb{N}$ such that every finite loopless cyclically $4$-edge-connected cubic
multigraph $G$ admits a proper $5$-edge-coloring with at most $f(|V(G)|)$ abnormal edges. -/
theorem forall_cyclicallyFourEdgeConnected_abnormal_le_nine_iff_exists_isSublinear :
    (∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
      G.IsRegularOfDegree 3 → IsCyclicallyEdgeConnected G 4 →
      ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ 9) ↔
    (∃ f : ℕ → ℕ, IsSublinear f ∧
      ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
        G.IsRegularOfDegree 3 → IsCyclicallyEdgeConnected G 4 →
        ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ f V(G).ncard) := by
  refine ⟨fun h ↦ ⟨fun _ ↦ 9, isSublinear_const 9, fun α β G _ _ hG hcyc ↦ h G hG hcyc⟩,
    fun ⟨f, hf, hsub⟩ ↦ ?_⟩
  intro α β G _ _ hG hcyc
  by_cases hV : V(G).ncard < 4
  · have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
    have hle2 : V(G).ncard ≤ 2 :=
      ncard_vertexSet_le_two_of_isEdgeConnected_three_of_lt_four hG
        (isEdgeConnected_three_of_cyclicallyFourEdgeConnected hG hcyc) hV
    obtain ⟨c, hc⟩ := admitsNormalEdgeColoring_iff.mp
      (admitsNormalEdgeColoring_five_of_ncard_vertexSet_le_two hG hle2)
    exact ⟨c, by rw [isNormalEdgeColoring_iff_ncard_abnormalEdgeSet_eq_zero.mp hc]; decide⟩
  · obtain ⟨a, b, c, d, e₁, e₀, e₂, h₁, h₀, h₂, hdisj⟩ :=
      exists_path_length_three_of_cyclicallyFourEdgeConnected hG hcyc (by omega)
    obtain ⟨t, ht2, hft⟩ := hf.exists_lt_of_pos (m := V(G).ncard) (by omega) 2
    have : NeZero t := ⟨by omega⟩
    let H := cyclicTwoEdgeJoin t G e₁ e₂ a b c d
    let _ : H.Loopless := loopless_cyclicTwoEdgeJoin t G e₁ e₂ hdisj
    have hH_reg : H.IsRegularOfDegree 3 :=
      isRegularOfDegree_three_cyclicTwoEdgeJoin t hG h₁ h₂ hdisj
    have hH_cyc : IsCyclicallyEdgeConnected H 4 :=
      isCyclicallyEdgeConnected_four_cyclicTwoEdgeJoin ht2 hG hcyc h₁ h₂ hdisj
    have : Finite E(H) := finite_edgeSet_of_isRegularOfDegree hH_reg
    obtain ⟨colH, hcolH⟩ := hsub H hH_reg hH_cyc
    rw [ncard_vertexSet_cyclicTwoEdgeJoin] at hcolH
    have hlt : (abnormalEdgeSet H colH).ncard < Fintype.card (Fin t) := by
      rw [Fintype.card_fin]; exact lt_of_le_of_lt hcolH hft
    obtain ⟨i, hi⟩ := exists_index_not_isAbnormalEdge H colH
      (fun i : Fin t ↦ {e' : E(H) | ∃ e : β, e'.1 = .inl (i, e)})
      (fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ (Prod.mk.inj (Sum.inl.inj (h1.symm.trans h2))).1) hlt
    exact exists_edgeColoring_abnormal_le_nine_of_cyclicTwoEdgeJoin hG h₁ h₀ h₂ hdisj colH i hi

/-! ### Part 7: Conjecture 3 (Sublinear Equivalence Conjecture) and unconditional implications -/

/-- Statement (b) of Conjecture 3: there exists a sublinear function $f : \mathbb{N} \to \mathbb{N}$
such that every finite loopless bridgeless cubic multigraph $G$ admits a proper $5$-edge-coloring
with at most $f(|V(G)|)$ abnormal edges. -/
def SublinearBridgelessBound : Prop :=
  ∃ f : ℕ → ℕ, IsSublinear f ∧
    ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
      G.IsRegularOfDegree 3 → IsBridgeless G →
      ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ f V(G).ncard

/-- Definitional expansion of `SublinearBridgelessBound`. -/
theorem sublinearBridgelessBound_def :
    SublinearBridgelessBound =
      (∃ f : ℕ → ℕ, IsSublinear f ∧
        ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
          G.IsRegularOfDegree 3 → IsBridgeless G →
          ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ f V(G).ncard) := by rfl

/-- Statement (c) of Conjecture 3: there exists a sublinear function $g : \mathbb{N} \to \mathbb{N}$
such that every finite loopless $2$-connected cubic multigraph $G$ admits a proper $5$-edge-coloring
with at most $g(|V(G)|)$ abnormal edges. -/
def SublinearTwoConnectedBound : Prop :=
  ∃ g : ℕ → ℕ, IsSublinear g ∧
    ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
      G.IsRegularOfDegree 3 → G.IsVertexConnected 2 →
      ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ g V(G).ncard

/-- Definitional expansion of `SublinearTwoConnectedBound`. -/
theorem sublinearTwoConnectedBound_def :
    SublinearTwoConnectedBound =
      (∃ g : ℕ → ℕ, IsSublinear g ∧
        ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
          G.IsRegularOfDegree 3 → G.IsVertexConnected 2 →
          ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ g V(G).ncard) := by rfl

/-- Statement (d) of Conjecture 3: there exists a sublinear function $h : \mathbb{N} \to \mathbb{N}$
such that every finite loopless $3$-connected cubic multigraph $G$ admits a proper $5$-edge-coloring
with at most $h(|V(G)|)$ abnormal edges. -/
def SublinearThreeConnectedBound : Prop :=
  ∃ h : ℕ → ℕ, IsSublinear h ∧
    ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
      G.IsRegularOfDegree 3 → G.IsVertexConnected 3 →
      ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ h V(G).ncard

/-- Definitional expansion of `SublinearThreeConnectedBound`. -/
theorem sublinearThreeConnectedBound_def :
    SublinearThreeConnectedBound =
      (∃ h : ℕ → ℕ, IsSublinear h ∧
        ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
          G.IsRegularOfDegree 3 → G.IsVertexConnected 3 →
          ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ h V(G).ncard) := by rfl

/-- Statement (e) of Conjecture 3: there exists a sublinear function $k : \mathbb{N} \to \mathbb{N}$
such that every finite loopless cyclically $4$-edge-connected cubic multigraph $G$ admits a proper
$5$-edge-coloring with at most $k(|V(G)|)$ abnormal edges. -/
def SublinearCyclicallyFourEdgeConnectedBound : Prop :=
  ∃ k : ℕ → ℕ, IsSublinear k ∧
    ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
      G.IsRegularOfDegree 3 → IsCyclicallyEdgeConnected G 4 →
      ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ k V(G).ncard

/-- Definitional expansion of `SublinearCyclicallyFourEdgeConnectedBound`. -/
theorem sublinearCyclicallyFourEdgeConnectedBound_def :
    SublinearCyclicallyFourEdgeConnectedBound =
      (∃ k : ℕ → ℕ, IsSublinear k ∧
        ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
          G.IsRegularOfDegree 3 → IsCyclicallyEdgeConnected G 4 →
          ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ k V(G).ncard) := by rfl

/-- **Sublinear Equivalence Conjecture for the Petersen Coloring Conjecture**: the equivalence of
(a) `PetersenColoringConjecture`, (b) `SublinearBridgelessBound`, (c) `SublinearTwoConnectedBound`,
(d) `SublinearThreeConnectedBound`, and (e) `SublinearCyclicallyFourEdgeConnectedBound`. -/
def PetersenSublinearEquivalenceConjecture : Prop :=
  (PetersenColoringConjecture ↔ SublinearBridgelessBound) ∧
    (SublinearBridgelessBound ↔ SublinearTwoConnectedBound) ∧
    (SublinearTwoConnectedBound ↔ SublinearThreeConnectedBound) ∧
    (SublinearThreeConnectedBound ↔ SublinearCyclicallyFourEdgeConnectedBound)

/-- Definitional expansion of `PetersenSublinearEquivalenceConjecture`. -/
theorem petersenSublinearEquivalenceConjecture_def :
    PetersenSublinearEquivalenceConjecture =
      ((PetersenColoringConjecture ↔ SublinearBridgelessBound) ∧
        (SublinearBridgelessBound ↔ SublinearTwoConnectedBound) ∧
        (SublinearTwoConnectedBound ↔ SublinearThreeConnectedBound) ∧
        (SublinearThreeConnectedBound ↔ SublinearCyclicallyFourEdgeConnectedBound)) := by rfl

/-- Equivalence of statements (a) and (b) of Conjecture 3. -/
theorem petersenColoringConjecture_iff_sublinearBridgelessBound :
    PetersenColoringConjecture ↔ SublinearBridgelessBound :=
  petersenColoringConjecture_iff_exists_isSublinear_bridgeless

/-- Every $2$-edge-connected multigraph is bridgeless. -/
private theorem isBridgeless_of_isEdgeConnected_two {G : Graph α β} (hec : G.IsEdgeConnected 2) :
    IsBridgeless G := by
  rw [isBridgeless_iff]
  intro e he
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet he.mem_edgeSet
  exact he.not_reachable_deleteEdges hxy
    (Graph.isEdgeReachable_def.mp (hec.isEdgeReachable hxy.left_mem hxy.right_mem) (by simp))

/-- Statement (b) of Conjecture 3 implies statement (c). -/
theorem sublinearBridgelessBound_imp_sublinearTwoConnectedBound :
    SublinearBridgelessBound → SublinearTwoConnectedBound := by
  rintro ⟨f, hf, hsub⟩
  exact ⟨f, hf, fun α β G _ _ hG hvc ↦
    hsub G hG (isBridgeless_of_isEdgeConnected_two hvc.isEdgeConnected)⟩

/-- Statement (c) of Conjecture 3 implies statement (d). -/
theorem sublinearTwoConnectedBound_imp_sublinearThreeConnectedBound :
    SublinearTwoConnectedBound → SublinearThreeConnectedBound := by
  rintro ⟨g, hg, hsub⟩
  refine ⟨g, hg, fun α β G _ _ hG hvc ↦ ?_⟩
  have ⟨hcard, hec⟩ := (isVertexConnected_three_iff_isEdgeConnected_three hG).mp hvc
  exact hsub G hG
    ((isVertexConnected_two_iff_isEdgeConnected_two hG).mpr ⟨hcard, hec.anti (by decide)⟩)

/-- Statement (d) of Conjecture 3 implies statement (e). -/
theorem sublinearThreeConnectedBound_imp_sublinearCyclicallyFourEdgeConnectedBound :
    SublinearThreeConnectedBound → SublinearCyclicallyFourEdgeConnectedBound := by
  rintro ⟨h, hh, hsub⟩
  refine ⟨h, hh, fun α β G _ _ hG hcyc ↦ ?_⟩
  by_cases hV : V(G).ncard ≤ 2
  · have : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
    obtain ⟨c, hc⟩ := admitsNormalEdgeColoring_iff.mp
      (admitsNormalEdgeColoring_five_of_ncard_vertexSet_le_two hG hV)
    exact ⟨c, by rw [isNormalEdgeColoring_iff_ncard_abnormalEdgeSet_eq_zero.mp hc]; omega⟩
  · have hec := isEdgeConnected_three_of_cyclicallyFourEdgeConnected hG hcyc
    exact hsub G hG
      ((isVertexConnected_three_iff_ncard_and_isEdgeConnected_three hG).mpr ⟨by omega, hec⟩)

end Papers.arxiv_2104_09241
