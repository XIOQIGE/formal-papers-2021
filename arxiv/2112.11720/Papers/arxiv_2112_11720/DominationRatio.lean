module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eun-Kyung Cho, Ilkyoo Choi, Hyemin Kwon,
   Boram Park, "Tight bound for independent domination of cubic graphs without $4$-cycles",
   arXiv:2112.11720, https://arxiv.org/abs/2112.11720, DOI: https://doi.org/10.1002/jgt.22968.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Conjectures
public import Papers.arxiv_2112_11720.Discharging
public import Papers.arxiv_2112_11720.NearIndepDomination
public import Papers.arxiv_2112_11720.NoDegreeOne
public import Papers.arxiv_2112_11720.TightnessExamples

import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Main Theorems: Independent Domination and Domination Ratio for $C_4$-Free Subcubic Graphs

Assembles the main results of Cho, Choi, Kwon, and Park (`arXiv:2112.11720`):

## Main declarations

- **Theorem 1.6**:
  `Papers.arxiv_2112_11720.fourteen_mul_indepDominationNumber_le_graphWeight`,
  `Papers.arxiv_2112_11720.fourteen_mul_indepDominationNumber_le_countDegree`:
  every finite subcubic $C_4$-free graph $G$ satisfies
  $14 i(G) \le 14 n_0(G) + 9 n_1(G) + 6 n_2(G) + 5 n_3(G)$.
- **Theorem 1.5**:
  `Papers.arxiv_2112_11720.fourteen_mul_indepDominationNumber_le_five_mul_card`,
  `Papers.arxiv_2112_11720.indepDominationNumber_le_five_fourteenths_mul_card`:
  every finite cubic $C_4$-free graph $G$ satisfies $i(G) \le \frac{5}{14} |V(G)|$.
- **Theorem 1.4 (Abrishami–Henning 2018, strengthened by Theorem 1.5)**:
  `Papers.arxiv_2112_11720.isC4Free_of_six_le_egirth`,
  `Papers.arxiv_2112_11720.isC4Free_of_six_le_girth`,
  `Papers.arxiv_2112_11720.eleven_mul_indepDominationNumber_le_four_mul_card_of_girth_ge_six`,
  `Papers.arxiv_2112_11720.indepDominationNumber_le_four_elevenths_mul_card_of_girth_ge_six`:
  every finite cubic graph $G$ with girth at least $6$ satisfies $i(G) \le \frac{4}{11} |V(G)|$.
- **Theorem 1.8**:
  `Papers.arxiv_2112_11720.four_mul_indepDominationNumber_le_five_mul_dominationNumber`,
  `Papers.arxiv_2112_11720.indepDominationNumber_div_dominationNumber_le_five_fourths`:
  every finite cubic $C_4$-free graph $G$ satisfies $4 i(G) \le 5 \gamma(G)$ (and
  $i(G) / \gamma(G) \le 5/4$ when $V(G)$ is nonempty).
- **$C_4$-exclusion sharpness and prism tightness (`C_5 \square K_2` and `K_{3,3}`)**:
  `Papers.arxiv_2112_11720.pentagonalPrismGraph`,
  `Papers.arxiv_2112_11720.pentagonalPrismGraph_isCubic`,
  `Papers.arxiv_2112_11720.pentagonalPrismGraph_not_isC4Free`,
  `Papers.arxiv_2112_11720.pentagonalPrismGraph_indepDominationNumber`,
  `Papers.arxiv_2112_11720.pentagonalPrismGraph_exceeds_five_fourteenths`,
  `Papers.arxiv_2112_11720.pentagonalPrismGraph_choChoiPark_tight`,
  `Papers.arxiv_2112_11720.k33_exceeds_five_fourteenths`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.11720`):
- Section 1 (`\section{Introduction}`): Theorems 1.4,
  1.5, 1.6, and 1.8,
  together with the $C_5 \square K_2$ and $K_{3,3}$ sharpness remarks (lines 109 and 173).
- Sections 2 and 3: assembly of minimal-counterexample elimination and the domination ratio proof.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_11720

open SimpleGraph

/-! ### 1. Main Theorems 1.6 and 1.5 -/

section MainTheorems

private lemma fourteen_mul_indepDominationNumber_le_graphWeight_fin :
    ∀ N : ℕ, ∀ {W : Type} [Fintype W] (H : SimpleGraph W) [H.LocallyFinite],
      IsSubcubic H → IsC4Free H → Fintype.card W + H.edgeSet.ncard = N →
      14 * H.indepDominationNumber ≤ graphWeight H := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro W _ H _ hsub hfree hN
    by_contra hgt
    have hlt : graphWeight H < 14 * H.indepDominationNumber := by omega
    have hmin : IsMinimalCounterexample H := by
      rw [isMinimalCounterexample_def]
      refine ⟨hsub, hfree, hlt, fun {W'} _ H' _ hsub' hfree' hlt' ↦ ?_⟩
      exact ih (Fintype.card W' + H'.edgeSet.ncard) (by omega) H' hsub' hfree' rfl
    exact hmin.false_of_no_deg_one hmin.degree_ne_one

/-- **Theorem 1.6** (weight form): Every finite subcubic $C_4$-free
graph $G$ satisfies $14 i(G) \le w(G)$. -/
theorem fourteen_mul_indepDominationNumber_le_graphWeight {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hsub : IsSubcubic G) (hfree : IsC4Free G) :
    14 * G.indepDominationNumber ≤ graphWeight G := by
  classical
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
  let iso : G ≃g G' := G.overFinIso rfl
  have hsub' : IsSubcubic G' := (isSubcubic_iff_of_iso iso).mp hsub
  have hfree' : IsC4Free G' := (isC4Free_iff_of_iso iso).mp hfree
  have hbound := fourteen_mul_indepDominationNumber_le_graphWeight_fin
    (Fintype.card (Fin (Fintype.card V)) + G'.edgeSet.ncard) G' hsub' hfree' rfl
  rwa [iso.indepDominationNumber_eq, graphWeight_eq_of_iso iso]

/-- **Theorem 1.6** (degree-count form): Every finite subcubic
$C_4$-free graph $G$ satisfies
$14 i(G) \le 14 n_0(G) + 9 n_1(G) + 6 n_2(G) + 5 n_3(G)$. -/
theorem fourteen_mul_indepDominationNumber_le_countDegree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hsub : IsSubcubic G) (hfree : IsC4Free G) :
    14 * G.indepDominationNumber ≤
      14 * G.countDegree 0 + 9 * G.countDegree 1 + 6 * G.countDegree 2 + 5 * G.countDegree 3 := by
  rw [← graphWeight_eq_sum_countDegree G hsub]
  exact fourteen_mul_indepDominationNumber_le_graphWeight G hsub hfree

/-- **Theorem 1.5** (integer form): Every finite cubic $C_4$-free graph
$G$ satisfies $14 i(G) \le 5 |V(G)|$. -/
theorem fourteen_mul_indepDominationNumber_le_five_mul_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hcubic : IsCubic G) (hfree : IsC4Free G) :
    14 * G.indepDominationNumber ≤ 5 * Fintype.card V := by
  rw [← graphWeight_eq_five_mul_card_of_isCubic G hcubic]
  exact fourteen_mul_indepDominationNumber_le_graphWeight G hcubic.isSubcubic hfree

/-- **Theorem 1.5** (rational form): Every finite cubic $C_4$-free graph
$G$ satisfies $i(G) \le \frac{5}{14} |V(G)|$. -/
theorem indepDominationNumber_le_five_fourteenths_mul_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hcubic : IsCubic G) (hfree : IsC4Free G) :
    (G.indepDominationNumber : ℚ) ≤ (5 / 14 : ℚ) * (Fintype.card V : ℚ) := by
  have hnat := fourteen_mul_indepDominationNumber_le_five_mul_card G hcubic hfree
  have hq : (14 * G.indepDominationNumber : ℚ) ≤ (5 * Fintype.card V : ℚ) := by
    exact_mod_cast hnat
  linarith

end MainTheorems

/-! ### 2. Girth-6 Corollary (Theorem 1.4) and Domination Ratio (Theorem 1.8) -/

section Corollaries

/-- Every graph with extended girth at least `5` (in particular at least `6`) is $C_4$-free. -/
theorem isC4Free_of_five_le_egirth {V : Type*} {G : SimpleGraph V}
    (hg : (5 : ℕ∞) ≤ G.egirth) : IsC4Free G := by
  rintro ⟨c⟩
  have h01 : G.Adj (c.toHom 0) (c.toHom 1) := c.toHom.map_rel (by decide)
  have h12 : G.Adj (c.toHom 1) (c.toHom 2) := c.toHom.map_rel (by decide)
  have h23 : G.Adj (c.toHom 2) (c.toHom 3) := c.toHom.map_rel (by decide)
  have h30 : G.Adj (c.toHom 3) (c.toHom 0) := c.toHom.map_rel (by decide)
  let w : G.Walk (c.toHom 0) (c.toHom 0) :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))
  have hcyc : w.IsCycle := by
    rw [Walk.isCycle_def]
    have hinj : Function.Injective c := c.injective
    refine ⟨?_, by simp [w], ?_⟩
    · rw [Walk.isTrail_def]
      simp [w, hinj.eq_iff]
    · simp [w, hinj.eq_iff]
  have hle : G.egirth ≤ 4 := by
    have := hcyc.egirth_le_length
    simpa [w] using this
  have h54 : (5 : ℕ∞) ≤ (4 : ℕ∞) := hg.trans hle
  norm_cast at h54

/-- Every graph with extended girth at least `6` is $C_4$-free. -/
theorem isC4Free_of_six_le_egirth {V : Type*} {G : SimpleGraph V}
    (hg : (6 : ℕ∞) ≤ G.egirth) : IsC4Free G :=
  isC4Free_of_five_le_egirth ((by norm_cast : (5 : ℕ∞) ≤ 6).trans hg)

/-- Every graph with finite girth at least `6` is $C_4$-free. -/
theorem isC4Free_of_six_le_girth {V : Type*} {G : SimpleGraph V} (hg : 6 ≤ G.girth) :
    IsC4Free G := by
  apply isC4Free_of_six_le_egirth
  rw [SimpleGraph.girth] at hg
  cases h : G.egirth with
  | top => exact le_top
  | coe n =>
    rw [h] at hg
    simp only [ENat.toNat_natCast] at hg
    exact_mod_cast hg

/-- **Theorem 1.4 (Abrishami–Henning 2018)** as a direct corollary of
Theorem 1.5 (integer form): Every finite cubic graph with girth at least `6` satisfies
$11 i(G) \le 4 |V(G)|$. -/
theorem eleven_mul_indepDominationNumber_le_four_mul_card_of_girth_ge_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hcubic : IsCubic G) (hg : 6 ≤ G.girth) :
    11 * G.indepDominationNumber ≤ 4 * Fintype.card V := by
  have h5 := fourteen_mul_indepDominationNumber_le_five_mul_card G hcubic
    (isC4Free_of_six_le_girth hg)
  omega

/-- **Theorem 1.4 (Abrishami–Henning 2018)** as a direct corollary of
Theorem 1.5 (rational form): Every finite cubic graph with girth at least `6` satisfies
$i(G) \le \frac{4}{11} |V(G)|$. -/
theorem indepDominationNumber_le_four_elevenths_mul_card_of_girth_ge_six {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hcubic : IsCubic G) (hg : 6 ≤ G.girth) :
    (G.indepDominationNumber : ℚ) ≤ (4 / 11 : ℚ) * (Fintype.card V : ℚ) := by
  have hnat := eleven_mul_indepDominationNumber_le_four_mul_card_of_girth_ge_six G hcubic hg
  have hq : (11 * G.indepDominationNumber : ℚ) ≤ (4 * Fintype.card V : ℚ) := by
    exact_mod_cast hnat
  linarith

/-- **Theorem 1.8** (integer form): Every finite cubic $C_4$-free graph $G$
satisfies $4 i(G) \le 5 \gamma(G)$. -/
theorem four_mul_indepDominationNumber_le_five_mul_dominationNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (hcubic : IsCubic G) (hfree : IsC4Free G) :
    4 * G.indepDominationNumber ≤ 5 * G.dominationNumber :=
  four_mul_indepDominationNumber_le_five_mul_dominationNumber_of_bound G hcubic
    (fourteen_mul_indepDominationNumber_le_five_mul_card G hcubic hfree)

/-- **Theorem 1.8** (rational form): Every finite nonempty cubic $C_4$-free
graph $G$ satisfies $\frac{i(G)}{\gamma(G)} \le \frac{5}{4}$. -/
theorem indepDominationNumber_div_dominationNumber_le_five_fourths {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite] (hcubic : IsCubic G) (hfree : IsC4Free G) :
    (G.indepDominationNumber : ℚ) / (G.dominationNumber : ℚ) ≤ 5 / 4 :=
  indepDominationNumber_div_dominationNumber_le_of_bound G hcubic
    (fourteen_mul_indepDominationNumber_le_five_mul_card G hcubic hfree)

end Corollaries

/-! ### 3. Sharpness of $C_4$-Exclusion ($C_5 \square K_2$ and $K_{3,3}$) -/

section PrismSharpness

/-- The pentagonal prism graph $C_5 \square K_2$ on `Fin 5 × Fin 2` (10 vertices, cubic,
connected, containing $4$-cycles), illustrating both tightness of Theorem 1.1 for $k = 3$
($i(C_5 \square K_2) = 4 = \frac{2}{5} \cdot 10$) and necessity of $C_4$-exclusion in
Theorem 1.5 (`main.tex:109, 173`). -/
def pentagonalPrismGraph : SimpleGraph (Fin 5 × Fin 2) :=
  cycleGraph 5 □ (⊤ : SimpleGraph (Fin 2))

lemma pentagonalPrismGraph_def :
    pentagonalPrismGraph = cycleGraph 5 □ (⊤ : SimpleGraph (Fin 2)) := by rfl

@[simp, grind =]
lemma pentagonalPrismGraph_adj (u v : Fin 5 × Fin 2) :
    pentagonalPrismGraph.Adj u v ↔
      ((cycleGraph 5).Adj u.1 v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 ≠ v.2) := by
  simp [pentagonalPrismGraph, SimpleGraph.boxProd_adj, and_comm]

instance instDecidableRelPentagonalPrismGraphAdj : DecidableRel pentagonalPrismGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (pentagonalPrismGraph_adj u v).symm

/-- $C_5 \square K_2$ is connected. -/
theorem pentagonalPrismGraph_connected : pentagonalPrismGraph.Connected := by
  have hreach : ∀ v : Fin 5 × Fin 2, pentagonalPrismGraph.Reachable (0, 0) v := by
    intro ⟨a, b⟩
    have hc : (cycleGraph 5).Reachable 0 a := preconnected_cycleGraph 0 a
    obtain ⟨w⟩ := hc
    let emb : cycleGraph 5 →g pentagonalPrismGraph :=
      { toFun := fun x ↦ (x, 0)
        map_rel' := fun h ↦ by simp [h] }
    have h1 : pentagonalPrismGraph.Reachable (0, 0) (a, 0) := ⟨w.map emb⟩
    fin_cases b
    · exact h1
    · exact h1.trans (Adj.reachable (by simp))
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- $C_5 \square K_2$ is cubic ($3$-regular). -/
theorem pentagonalPrismGraph_isCubic : IsCubic pentagonalPrismGraph := by
  rw [isCubic_def]
  intro v
  rw [← card_neighborFinset_eq_degree]
  revert v
  decide

/-- $C_5 \square K_2$ contains a $4$-cycle (so it is not $C_4$-free). -/
theorem pentagonalPrismGraph_not_isC4Free : ¬ IsC4Free pentagonalPrismGraph := by
  rw [isC4Free_iff_card_commonNeighbors_le_one]
  decide

private def prismMask (u : Fin 5 × Fin 2) : ℕ :=
  match u.1.val, u.2.val with
  | 0, 0 => 2 ^ 0 + 2 ^ 2 + 2 ^ 8 + 2 ^ 1
  | 0, _ => 2 ^ 1 + 2 ^ 3 + 2 ^ 9 + 2 ^ 0
  | 1, 0 => 2 ^ 2 + 2 ^ 0 + 2 ^ 4 + 2 ^ 3
  | 1, _ => 2 ^ 3 + 2 ^ 1 + 2 ^ 5 + 2 ^ 2
  | 2, 0 => 2 ^ 4 + 2 ^ 2 + 2 ^ 6 + 2 ^ 5
  | 2, _ => 2 ^ 5 + 2 ^ 3 + 2 ^ 7 + 2 ^ 4
  | 3, 0 => 2 ^ 6 + 2 ^ 4 + 2 ^ 8 + 2 ^ 7
  | 3, _ => 2 ^ 7 + 2 ^ 5 + 2 ^ 9 + 2 ^ 6
  | _, 0 => 2 ^ 8 + 2 ^ 6 + 2 ^ 0 + 2 ^ 9
  | _, _ => 2 ^ 9 + 2 ^ 7 + 2 ^ 1 + 2 ^ 8

private lemma prismMask_testBit (u v : Fin 5 × Fin 2)
    (h : v = u ∨ pentagonalPrismGraph.Adj v u) :
    (prismMask u).testBit (v.1.val * 2 + v.2.val) = true := by
  revert u v h
  decide

private lemma four_le_card_of_isIndepDominatingSet_prism {S : Finset (Fin 5 × Fin 2)}
    (hids : pentagonalPrismGraph.IsIndepDominatingSet (S : Set (Fin 5 × Fin 2))) :
    4 ≤ S.card := by
  by_contra hlt
  have hle3 : S.card ≤ 3 := by omega
  have hex : ∃ a b c : Fin 5 × Fin 2, S ⊆ {a, b, c} ∧
      ¬ pentagonalPrismGraph.Adj a b ∧ ¬ pentagonalPrismGraph.Adj a c ∧
      ¬ pentagonalPrismGraph.Adj b c := by
    obtain ⟨l, hl⟩ := Finset.exists_list_nodup_eq S
    have hlen : l.length ≤ 3 := by
      rw [← hl.2, List.toFinset_card_of_nodup hl.1] at hle3
      exact hle3
    have hind : ∀ u ∈ l, ∀ v ∈ l, ¬ pentagonalPrismGraph.Adj u v := fun u hu v hv hadj ↦
      hids.isIndepSet (by rw [← hl.2]; exact List.mem_toFinset.mpr hu)
        (by rw [← hl.2]; exact List.mem_toFinset.mpr hv) hadj.ne hadj
    match l with
    | [] =>
      refine ⟨(0, 0), (0, 0), (0, 0), ?_, by simp, by simp, by simp⟩
      rw [← hl.2]; simp
    | [a] =>
      refine ⟨a, a, a, ?_, by simp, by simp, by simp⟩
      rw [← hl.2]; intro x hx; simpa using hx
    | [a, b] =>
      have hab : ¬ pentagonalPrismGraph.Adj a b := hind a (by simp) b (by simp)
      refine ⟨a, b, b, ?_, hab, hab, by simp⟩
      rw [← hl.2]; intro x hx
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    | [a, b, c] =>
      refine ⟨a, b, c, ?_, hind a (by simp) b (by simp),
        hind a (by simp) c (by simp), hind b (by simp) c (by simp)⟩
      rw [← hl.2]; intro x hx
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto
    | _ :: _ :: _ :: _ :: _ =>
      simp only [List.length_cons] at hlen
      omega
  obtain ⟨a, b, c, hsub, hab, hac, hbc⟩ := hex
  have hdom3 : pentagonalPrismGraph.IsDominatingSet
      (({a, b, c} : Finset (Fin 5 × Fin 2)) : Set (Fin 5 × Fin 2)) :=
    hids.isDominatingSet.mono (Finset.coe_subset.mpr hsub)
  have hbit : ∀ v : Fin 5 × Fin 2,
      (prismMask a ||| prismMask b ||| prismMask c).testBit (v.1.val * 2 + v.2.val) = true := by
    intro v
    simp only [Nat.testBit_or, Bool.or_eq_true]
    by_cases hv : v ∈ ({a, b, c} : Finset (Fin 5 × Fin 2))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl (Or.inl (prismMask_testBit _ _ (Or.inl rfl)))
      · exact Or.inl (Or.inr (prismMask_testBit _ _ (Or.inl rfl)))
      · exact Or.inr (prismMask_testBit _ _ (Or.inl rfl))
    · obtain ⟨u, hu, hadj⟩ := hdom3 v hv
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact Or.inl (Or.inl (prismMask_testBit _ _ (Or.inr hadj)))
      · exact Or.inl (Or.inr (prismMask_testBit _ _ (Or.inr hadj)))
      · exact Or.inr (prismMask_testBit _ _ (Or.inr hadj))
  have hall : (prismMask a ||| prismMask b ||| prismMask c) &&& 1023 = 1023 := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and]
    by_cases hi : i < 10
    · have hidx : (⟨i / 2, by omega⟩ : Fin 5).val * 2 + (⟨i % 2, by omega⟩ : Fin 2).val = i := by
        dsimp only; omega
      have hb := hbit (⟨i / 2, by omega⟩, ⟨i % 2, by omega⟩)
      rw [hidx] at hb
      rw [hb, Bool.true_and]
    · have h10 : (1023 : ℕ).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num : 1023 < 2 ^ 10)
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h10, Bool.and_false]
  have hnot : ∀ x y z : Fin 5 × Fin 2,
      ¬ pentagonalPrismGraph.Adj x y → ¬ pentagonalPrismGraph.Adj x z →
      ¬ pentagonalPrismGraph.Adj y z →
      (prismMask x ||| prismMask y ||| prismMask z) &&& 1023 ≠ 1023 := by
    decide
  exact hnot a b c hab hac hbc hall

/-- The independent domination number of $C_5 \square K_2$ is `4`. -/
theorem pentagonalPrismGraph_indepDominationNumber :
    pentagonalPrismGraph.indepDominationNumber = 4 := by
  refine le_antisymm ?_ ?_
  · have hids : pentagonalPrismGraph.IsIndepDominatingSet
        (({(0, 0), (2, 0), (1, 1), (3, 1)} : Finset (Fin 5 × Fin 2)) : Set (Fin 5 × Fin 2)) := by
      decide
    exact (pentagonalPrismGraph.indepDominationNumber_le_of_isIndepDominatingSet hids).trans_eq
      (by decide)
  · obtain ⟨S, hS, hcard⟩ :=
      pentagonalPrismGraph.exists_isIndepDominatingSet_card_eq_indepDominationNumber
    rw [← hcard]
    exact four_le_card_of_isIndepDominatingSet_prism hS

/-- $C_5 \square K_2$ strictly exceeds the $\frac{5}{14}$ bound of Theorem 1.5
($14 \cdot 4 = 56 > 50 = 5 \cdot 10$), demonstrating that $C_4$-exclusion cannot be dropped
(`main.tex:173`). -/
theorem pentagonalPrismGraph_exceeds_five_fourteenths :
    5 * Fintype.card (Fin 5 × Fin 2) < 14 * pentagonalPrismGraph.indepDominationNumber := by
  rw [pentagonalPrismGraph_indepDominationNumber]
  simp

/-- $C_5 \square K_2$ achieves exact equality in Theorem 1.1 for $k = 3$:
$i(C_5 \square K_2) = 4 = \frac{2}{5} \cdot 10$ (`main.tex:109`). -/
theorem pentagonalPrismGraph_choChoiPark_tight :
    5 * pentagonalPrismGraph.indepDominationNumber = 2 * Fintype.card (Fin 5 × Fin 2) := by
  rw [pentagonalPrismGraph_indepDominationNumber]
  simp

/-- $K_{3,3}$ strictly exceeds the $\frac{5}{14}$ bound of Theorem 1.5
($14 \cdot 3 = 42 > 30 = 5 \cdot 6$), demonstrating that $C_4$-exclusion cannot be dropped
(`main.tex:173`). -/
theorem k33_exceeds_five_fourteenths :
    5 * Fintype.card (Fin 3 ⊕ Fin 3) <
      14 * (completeBipartiteGraph (Fin 3) (Fin 3)).indepDominationNumber := by
  rw [indepDominationNumber_completeBipartiteGraph_eq]
  simp

end PrismSharpness

end Papers.arxiv_2112_11720
