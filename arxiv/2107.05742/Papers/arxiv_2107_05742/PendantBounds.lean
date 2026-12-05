module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Wang, Yaping Mao, Kinkar Chandra Das,
   Yilun Shang, "Nordhaus-Guddum type results for the Steiner Gutman index of graphs",
   arXiv:2107.05742, https://arxiv.org/abs/2107.05742. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2107_05742.Defs
public import Papers.arxiv_2107_05742.ExactFamilies

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Pendant-Vertex Lower Bounds for the Steiner $k$-Gutman Index ($\delta = 1$)

Formalization of the $\delta = 1$ pendant-vertex lower bound and equality characterization of
Proposition 2.1 (``) in `arXiv:2107.05742`
(`main.tex`), under standard Lean axioms inside
`Papers.arxiv_2107_05742`:

1. `pendant_bound_le_steinerGutmanIndex_of_minDegree_eq_one`: lower bound in terms of the pendant
   count $p$, $q = \max\{k - p, 1\}$, and $n$, together with numeric relaxation
   `card_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one`.
2. `steinerGutmanIndex_eq_pendant_bound_iff_of_minDegree_eq_one`: repaired equality criterion
   ($G \cong P_n$ with either $k = n$ for any $n \ge 3$ or $(n, k) = (3, 2)$), together with the
   $P_3$ ($k = n = 3$) counterexample `steinerGutmanIndex_pathGraph_three_three_eq_pendant_bound`
   showing $n > 3$ is unnecessary.

## Main declarations

- `pendant_bound_le_steinerGutmanIndex_of_minDegree_eq_one`
- `card_mul_choose_le_pendant_bound`, `card_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one`
- `steinerGutmanIndex_pathGraph_three_three_eq_pendant_bound`
- `steinerGutmanIndex_eq_pendant_bound_iff_of_minDegree_eq_one`

## Source correspondence

Corresponds to `main.tex`, Section 2 Proposition 2.1
(``, `lines 313–333, 418–449`).

## Formalization Notes

3a. Printed `Proposition 2.1` restricts the $\delta = 1$ lower equality case to $k = n > 3$ or
    $P_3, k = 2$, whereas $P_3$ with $k = 3$ also attains equality
    (`steinerGutmanIndex_pathGraph_three_three_eq_pendant_bound`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2107_05742

open SimpleGraph

section PendantBounds

variable {V : Type*}

private lemma not_adj_of_degree_eq_one [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {u w : V}
    (hu : G.degree u = 1) (hw : G.degree w = 1) : ¬ G.Adj u w := by
  classical
  intro hadj
  have hne : ({u, w} : Finset V).card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    exact Finset.card_le_two.trans_lt (by omega)
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hne
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  obtain ⟨p⟩ := hG.preconnected u z
  have hrec : ∀ {a b : V} (q : G.Walk a b), (a = u ∨ a = w) →
      ∀ x ∈ q.support, x = u ∨ x = w := by
    intro a b q
    induction q with
    | nil => intro ha x hx; simp only [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ ha
    | @cons a b c hab q ih =>
      intro ha x hx
      rw [Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact ha
      · refine ih ?_ x hx'
        rcases ha with rfl | rfl
        · right
          obtain ⟨_, _, hyu⟩ := degree_eq_one_iff_existsUnique_adj.mp hu
          exact (hyu b hab).trans (hyu w hadj).symm
        · left
          obtain ⟨_, _, hyu⟩ := degree_eq_one_iff_existsUnique_adj.mp hw
          exact (hyu b hab).trans (hyu u hadj.symm).symm
  rcases hrec p (Or.inl rfl) z p.end_mem_support with hzu | hzw
  · exact hz.1 hzu
  · exact hz.2 hzw

private lemma steinerDist_ge_card_of_forall_degree_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {S : Finset V}
    (hS2 : 2 ≤ S.card) (hdeg : ∀ v ∈ S, G.degree v = 1) : S.card ≤ steinerDist G S := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hge := card_sub_one_le_steinerDist hG S
  by_contra! hlt
  have hconnS := (steinerDist_eq_card_sub_one_iff hG hSne).mp (by omega)
  obtain ⟨u, hu, _, _, huw⟩ := Finset.one_lt_card.mp hS2
  obtain ⟨p⟩ := hconnS ⟨u, hu⟩ ⟨_, ‹_›⟩
  exact not_adj_of_degree_eq_one hG hn (hdeg u hu) (hdeg p.snd.1 p.snd.2)
    (p.adj_snd fun h ↦ huw (congrArg Subtype.val h.eq))

private lemma pendant_partition_bounds [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    (hδ1 : ∀ v : V, 1 ≤ G.degree v) {k : ℕ} (hk2 : 2 ≤ k) {P : Finset V}
    (hP : P = Finset.univ.filter fun v ↦ G.degree v = 1) :
    ((Finset.univ : Finset V).powersetCard k |>.filter (fun S ↦ S ⊆ P)).card =
      (pendantCount G).choose k ∧
    ((Finset.univ : Finset V).powersetCard k |>.filter (fun S ↦ ¬ S ⊆ P)).card =
      (Fintype.card V).choose k - (pendantCount G).choose k ∧
    (∀ S ∈ (Finset.univ : Finset V).powersetCard k |>.filter (fun S ↦ S ⊆ P),
      k ≤ (∏ v ∈ S, G.degree v) * steinerDist G S) ∧
    (∀ S ∈ (Finset.univ : Finset V).powersetCard k |>.filter (fun S ↦ ¬ S ⊆ P),
      2 ^ max (k - pendantCount G) 1 ≤ ∏ v ∈ S, G.degree v ∧ k - 1 ≤ steinerDist G S) := by
  classical
  have hPcard : P.card = pendantCount G := by rw [hP, pendantCount_def]
  let A := (Finset.univ : Finset V).powersetCard k
  have hA₁ : A.filter (fun S ↦ S ⊆ P) = P.powersetCard k := by
    ext S
    simp [A, Finset.mem_powersetCard, Finset.subset_univ, and_comm]
  have hA₁card : (A.filter (fun S ↦ S ⊆ P)).card = (pendantCount G).choose k := by
    rw [hA₁, Finset.card_powersetCard, hPcard]
  have hA₂card : (A.filter (fun S ↦ ¬ S ⊆ P)).card =
      (Fintype.card V).choose k - (pendantCount G).choose k := by
    have hadd := Finset.card_filter_add_card_filter_not (s := A) (fun S ↦ S ⊆ P)
    rw [hA₁card, Finset.card_powersetCard, Finset.card_univ] at hadd
    omega
  refine ⟨hA₁card, hA₂card, fun S hS ↦ ?_, fun S hS ↦ ?_⟩
  · rw [Finset.mem_filter] at hS
    have hSk := (Finset.mem_powersetCard.mp hS.1).2
    have hdeg1 : ∀ v ∈ S, G.degree v = 1 := fun v hv ↦ by
      have hvP := hS.2 hv
      rw [hP] at hvP
      exact (Finset.mem_filter.mp hvP).2
    rw [Finset.prod_eq_one hdeg1, one_mul]
    exact hSk ▸ steinerDist_ge_card_of_forall_degree_eq_one hG hn (hSk ▸ hk2) hdeg1
  · rw [Finset.mem_filter] at hS
    have hSk := (Finset.mem_powersetCard.mp hS.1).2
    have hsdiff_ne : (S \ P).Nonempty := Finset.sdiff_nonempty.mpr hS.2
    have hinter_le : (S ∩ P).card ≤ pendantCount G :=
      hPcard ▸ Finset.card_le_card Finset.inter_subset_right
    have hcard_add : (S ∩ P).card + (S \ P).card = k := by
      rw [Finset.card_inter_add_card_sdiff, hSk]
    have hmax_le : max (k - pendantCount G) 1 ≤ (S \ P).card :=
      max_le (by omega) (Finset.card_pos.mpr hsdiff_ne)
    refine ⟨?_, hSk ▸ card_sub_one_le_steinerDist hG S⟩
    rw [← Finset.prod_inter_mul_prod_sdiff S P (fun v ↦ G.degree v),
      Finset.prod_eq_one (fun v hv ↦ by
        have := (Finset.mem_inter.mp hv).2
        rw [hP] at this
        exact (Finset.mem_filter.mp this).2),
      one_mul]
    calc 2 ^ max (k - pendantCount G) 1 ≤ 2 ^ (S \ P).card :=
          Nat.pow_le_pow_right (by omega) hmax_le
      _ = ∏ _v ∈ S \ P, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ v ∈ S \ P, G.degree v := Finset.prod_le_prod fun v hv ↦ by
          have hvP := (Finset.mem_sdiff.mp hv).2
          rw [hP] at hvP
          have hne1 : G.degree v ≠ 1 := fun h ↦ hvP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hdv := hδ1 v
          omega

/-- Lower bound on `steinerGutmanIndex G k` in terms of `pendantCount G` when `G.minDegree = 1`. -/
theorem pendant_bound_le_steinerGutmanIndex_of_minDegree_eq_one [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V) {k : ℕ}
    (hk2 : 2 ≤ k) (hδ : G.minDegree = 1) :
    k * (pendantCount G).choose k +
        2 ^ max (k - pendantCount G) 1 * (k - 1) *
          ((Fintype.card V).choose k - (pendantCount G).choose k) ≤
      steinerGutmanIndex G k := by
  classical
  let P : Finset V := Finset.univ.filter fun v ↦ G.degree v = 1
  obtain ⟨hA₁card, hA₂card, ht1, ht2⟩ :=
    pendant_partition_bounds hG hn (fun v ↦ hδ ▸ G.minDegree_le_degree v) hk2 (P := P) rfl
  rw [steinerGutmanIndex_def, ← Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset V).powersetCard k) (fun S ↦ S ⊆ P)]
  refine Nat.add_le_add ?_ ?_
  · calc k * (pendantCount G).choose k = ∑ _S ∈ _, k := by
          rw [Finset.sum_const, hA₁card, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum ht1
  · calc 2 ^ max (k - pendantCount G) 1 * (k - 1) *
          ((Fintype.card V).choose k - (pendantCount G).choose k)
        = ∑ _S ∈ _, (2 ^ max (k - pendantCount G) 1 * (k - 1)) := by
          rw [Finset.sum_const, hA₂card, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun S hS ↦ Nat.mul_le_mul (ht2 S hS).1 (ht2 S hS).2

/-- Numeric relaxation of the pendant lower bound to `k * n.choose k`. -/
theorem card_mul_choose_le_pendant_bound {p n k : ℕ} (hpn : p ≤ n) (hk2 : 2 ≤ k) :
    k * n.choose k ≤
      k * p.choose k + 2 ^ max (k - p) 1 * (k - 1) * (n.choose k - p.choose k) := by
  have h2pow : 2 ≤ 2 ^ max (k - p) 1 :=
    (show 2 = 2 ^ 1 by ring) ▸ Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hk_le : k ≤ 2 ^ max (k - p) 1 * (k - 1) :=
    (by omega : k ≤ 2 * (k - 1)).trans (Nat.mul_le_mul_right _ h2pow)
  calc k * n.choose k
      = k * p.choose k + k * (n.choose k - p.choose k) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' (Nat.choose_le_choose k hpn)]
    _ ≤ k * p.choose k + 2 ^ max (k - p) 1 * (k - 1) * (n.choose k - p.choose k) := by gcongr

/-- Corollary of the pendant lower bound when `G.minDegree = 1`:
`k * (Fintype.card V).choose k ≤ steinerGutmanIndex G k`. -/
theorem card_mul_choose_le_steinerGutmanIndex_of_minDegree_eq_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk2 : 2 ≤ k) (hδ : G.minDegree = 1) :
    k * (Fintype.card V).choose k ≤ steinerGutmanIndex G k := by
  have hp : pendantCount G ≤ Fintype.card V := by
    rw [pendantCount_def, ← Finset.card_univ]
    exact Finset.card_filter_le _ _
  exact (card_mul_choose_le_pendant_bound hp hk2).trans
    (pendant_bound_le_steinerGutmanIndex_of_minDegree_eq_one hG hn hk2 hδ)

/-- Witness on $P_3$ with $k = n = 3$ showing that the $n > 3$ restriction in the
$k = n$ equality case of the $\delta = 1$ lower bound is unnecessary. -/
theorem steinerGutmanIndex_pathGraph_three_three_eq_pendant_bound :
    (SimpleGraph.pathGraph 3).minDegree = 1 ∧
      pendantCount (SimpleGraph.pathGraph 3) = 2 ∧
      steinerGutmanIndex (SimpleGraph.pathGraph 3) 3 =
        3 * (pendantCount (SimpleGraph.pathGraph 3)).choose 3 +
          2 ^ max (3 - pendantCount (SimpleGraph.pathGraph 3)) 1 * (3 - 1) *
            ((3 : ℕ).choose 3 - (pendantCount (SimpleGraph.pathGraph 3)).choose 3) := by
  have hmin : (SimpleGraph.pathGraph 3).minDegree = 1 :=
    le_antisymm (((SimpleGraph.pathGraph 3).minDegree_le_degree ⟨0, by decide⟩).trans_eq
      (degree_pathGraph_zero (by decide)))
      (minDegree_pos_of_connected (connected_pathGraph_add_one 2) (by decide))
  have hp : pendantCount (SimpleGraph.pathGraph 3) = 2 := pendantCount_pathGraph (by decide)
  refine ⟨hmin, hp, ?_⟩
  rw [hp, steinerGutmanIndex_pathGraph_three_three_ne_paper.1]
  norm_num

private lemma prod_eq_two_of_le_pow {α : Type*} (T : Finset α) (f : α → ℕ)
    (hf2 : ∀ x ∈ T, 2 ≤ f x) (hle : ∏ x ∈ T, f x ≤ 2 ^ T.card) :
    ∀ x ∈ T, f x = 2 := by
  classical
  by_contra! hne
  obtain ⟨x, hx, hxne⟩ := hne
  have hx3 : 3 ≤ f x := by have := hf2 x hx; omega
  have hrest : ∏ y ∈ T.erase x, 2 ≤ ∏ y ∈ T.erase x, f y :=
    Finset.prod_le_prod fun y hy ↦ hf2 y (Finset.erase_subset _ _ hy)
  have hpos : 0 < ∏ y ∈ T.erase x, 2 := Finset.prod_pos fun _ _ ↦ by omega
  have hbig : ∏ y ∈ T, 2 < ∏ y ∈ T, f y := by
    rw [← Finset.mul_prod_erase T _ hx, ← Finset.mul_prod_erase T f hx]
    nlinarith
  rw [Finset.prod_const] at hbig
  omega

/-- Repaired equality criterion for the pendant lower bound when `G.minDegree = 1`:
equality holds if and only if $G \cong P_n$ and either $k = n$ (for any $n \ge 3$) or
$(n, k) = (3, 2)$. -/
theorem steinerGutmanIndex_eq_pendant_bound_iff_of_minDegree_eq_one [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hn : 3 ≤ Fintype.card V)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) (hδ : G.minDegree = 1) :
    steinerGutmanIndex G k =
        k * (pendantCount G).choose k +
          2 ^ max (k - pendantCount G) 1 * (k - 1) *
            ((Fintype.card V).choose k - (pendantCount G).choose k) ↔
      Nonempty (G ≃g SimpleGraph.pathGraph (Fintype.card V)) ∧
        (k = Fintype.card V ∨ (Fintype.card V = 3 ∧ k = 2)) := by
  classical
  let n := Fintype.card V
  have hδ1 : ∀ v : V, 1 ≤ G.degree v := fun v ↦ hδ ▸ G.minDegree_le_degree v
  constructor
  · intro heq
    let P : Finset V := Finset.univ.filter fun v ↦ G.degree v = 1
    have hPcard : P.card = pendantCount G := by rw [pendantCount_def]
    let A : Finset (Finset V) := (Finset.univ : Finset V).powersetCard k
    let A₁ := A.filter fun S ↦ S ⊆ P
    let A₂ := A.filter fun S ↦ ¬ S ⊆ P
    obtain ⟨hA₁card, hA₂card, hterm1, hterm2_parts⟩ :=
      pendant_partition_bounds hG hn hδ1 hk2 (P := P) rfl
    have hterm2 : ∀ S ∈ A₂,
        2 ^ max (k - pendantCount G) 1 * (k - 1) ≤ (∏ v ∈ S, G.degree v) * steinerDist G S :=
      fun S hS ↦ Nat.mul_le_mul (hterm2_parts S hS).1 (hterm2_parts S hS).2
    have hsum1_ge : k * (pendantCount G).choose k ≤
        ∑ S ∈ A₁, (∏ v ∈ S, G.degree v) * steinerDist G S :=
      (by rw [Finset.sum_const, hA₁card, smul_eq_mul, mul_comm] :
        k * (pendantCount G).choose k = ∑ _S ∈ A₁, k).trans_le (Finset.sum_le_sum hterm1)
    have hsum2_ge : 2 ^ max (k - pendantCount G) 1 * (k - 1) *
          (n.choose k - (pendantCount G).choose k) ≤
        ∑ S ∈ A₂, (∏ v ∈ S, G.degree v) * steinerDist G S :=
      (by rw [Finset.sum_const, hA₂card, smul_eq_mul, mul_comm] :
        2 ^ max (k - pendantCount G) 1 * (k - 1) * (n.choose k - (pendantCount G).choose k) =
          ∑ _S ∈ A₂, (2 ^ max (k - pendantCount G) 1 * (k - 1))).trans_le
        (Finset.sum_le_sum hterm2)
    have hsplit : steinerGutmanIndex G k =
        (∑ S ∈ A₁, (∏ v ∈ S, G.degree v) * steinerDist G S) +
          ∑ S ∈ A₂, (∏ v ∈ S, G.degree v) * steinerDist G S := by
      rw [steinerGutmanIndex_def]
      exact (Finset.sum_filter_add_sum_filter_not A (fun S ↦ S ⊆ P)
        (f := fun S ↦ (∏ v ∈ S, G.degree v) * steinerDist G S)).symm
    have hsum2_eq : ∑ S ∈ A₂, (∏ v ∈ S, G.degree v) * steinerDist G S =
        2 ^ max (k - pendantCount G) 1 * (k - 1) * (n.choose k - (pendantCount G).choose k) := by
      dsimp [n] at *
      omega
    have hall2 : ∀ S ∈ A₂,
        (∏ v ∈ S, G.degree v) * steinerDist G S = 2 ^ max (k - pendantCount G) 1 * (k - 1) :=
      fun S hS ↦ ((Finset.sum_eq_sum_iff_of_le hterm2).mp
        ((by rw [hsum2_eq, Finset.sum_const, hA₂card, smul_eq_mul, mul_comm] :
          ∑ S ∈ A₂, (∏ v ∈ S, G.degree v) * steinerDist G S =
            ∑ _S ∈ A₂, (2 ^ max (k - pendantCount G) 1 * (k - 1))).symm) S hS).symm
    have hA₂_eq : ∀ S ∈ A₂,
        ∏ v ∈ S, G.degree v = 2 ^ max (k - pendantCount G) 1 ∧ steinerDist G S = k - 1 := by
      intro S hS
      have hp := hterm2_parts S hS
      have hm := hall2 S hS
      have hle1 : ∏ v ∈ S, G.degree v ≤ 2 ^ max (k - pendantCount G) 1 := by
        by_contra! hgt
        have := Nat.mul_lt_mul_of_lt_of_le' hgt hp.2 (by omega : 0 < k - 1)
        omega
      have hle2 : steinerDist G S ≤ k - 1 := by
        by_contra! hgt
        have := Nat.mul_lt_mul_of_le_of_lt' hp.1 hgt
          (by positivity : 0 < 2 ^ max (k - pendantCount G) 1)
        omega
      exact ⟨le_antisymm hle1 hp.1, le_antisymm hle2 hp.2⟩
    have hdeg_le2 : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
      by_cases hvP : v ∈ P
      · have := (Finset.mem_filter.mp hvP).2
        omega
      · obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase v)
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega :
            k - 1 ≤ _)
        let S := insert v T
        have hvT : v ∉ T := fun h ↦ (Finset.mem_erase.mp (hTsub h)).1 rfl
        have hSk : S.card = k := by rw [Finset.card_insert_of_notMem hvT, hTcard]; omega
        have hprod_eq := (hA₂_eq S (Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSk⟩,
            fun hsub ↦ hvP (hsub (Finset.mem_insert_self v T))⟩)).1
        rw [← Finset.prod_inter_mul_prod_sdiff S P (fun x ↦ G.degree x),
          Finset.prod_eq_one (fun x hx ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2),
          one_mul] at hprod_eq
        have hvSdiff : v ∈ S \ P := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self v T, hvP⟩
        have hinter_le : (S ∩ P).card ≤ pendantCount G :=
          hPcard ▸ Finset.card_le_card Finset.inter_subset_right
        have hcard_add : (S ∩ P).card + (S \ P).card = k := by
          rw [Finset.card_inter_add_card_sdiff, hSk]
        have hmax_le : max (k - pendantCount G) 1 ≤ (S \ P).card :=
          max_le (by omega) (Finset.card_pos.mpr ⟨v, hvSdiff⟩)
        exact (prod_eq_two_of_le_pow (S \ P) (fun x ↦ G.degree x) (fun x hx ↦ by
            have hxP := (Finset.mem_sdiff.mp hx).2
            have hne1 : G.degree x ≠ 1 := fun h ↦ hxP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hdx := hδ1 x
            omega)
          (hprod_eq.trans_le (Nat.pow_le_pow_right (by omega) hmax_le)) v hvSdiff).le
    have hsum_deg : 2 * #G.edgeFinset = 2 * n - pendantCount G := by
      rw [← G.sum_degrees_eq_twice_card_edges,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ v ∈ P)]
      have hf : Finset.univ.filter (fun v ↦ v ∈ P) = P := by ext v; simp
      have hP1 : ∑ v ∈ Finset.univ.filter (fun v ↦ v ∈ P), G.degree v = pendantCount G := by
        rw [hf]
        exact (Finset.sum_congr rfl fun v hv ↦ (Finset.mem_filter.mp hv).2).trans
          (by rw [Finset.sum_const, hPcard, smul_eq_mul, mul_one])
      have hP2 : ∑ v ∈ Finset.univ.filter (fun v ↦ v ∉ P), G.degree v =
          2 * (n - pendantCount G) := by
        have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (fun v ↦ v ∈ P)
        rw [hf, hPcard, Finset.card_univ] at hadd
        have hfilt_card : (Finset.univ.filter (fun v ↦ v ∉ P)).card = n - pendantCount G := by
          dsimp [n]
          omega
        exact (Finset.sum_congr rfl fun v hv ↦ by
            have hvP := (Finset.mem_filter.mp hv).2
            have hne1 : G.degree v ≠ 1 := fun h ↦ hvP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hd1 : 1 ≤ G.degree v := hδ1 v
            have hd2 : G.degree v ≤ 2 := hdeg_le2 v
            exact Nat.le_antisymm hd2 (Nat.lt_of_le_of_ne hd1 hne1.symm)).trans
          (by rw [Finset.sum_const, hfilt_card, smul_eq_mul, mul_comm])
      have hp_le_n : pendantCount G ≤ n := by
        dsimp [n]
        rw [← hPcard, ← Finset.card_univ]
        exact Finset.card_filter_le _ _
      rw [hP1, hP2]
      omega
    have hconn_e : n - 1 ≤ #G.edgeFinset := by
      have hcv := hG.card_vert_le_card_edgeSet_add_one
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at hcv
      dsimp [n]
      omega
    have hp_pos : 1 ≤ pendantCount G := by
      have : Nonempty V := hG.nonempty
      obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      rw [← hPcard]
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hv, hδ]⟩⟩
    have hp_eq2 : pendantCount G = 2 := by
      rcases (by omega : pendantCount G = 1 ∨ pendantCount G = 2) with h1 | h2
      · rw [h1] at hsum_deg; omega
      · exact h2
    have htree : G.IsTree := by
      rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        ← edgeFinset_card]
      exact ⟨hG, by dsimp [n] at *; omega⟩
    obtain ⟨e⟩ := htree.nonempty_iso_pathGraph_of_degree_le_two hdeg_le2
    refine ⟨⟨e⟩, ?_⟩
    by_contra! hbad
    obtain ⟨hk_ne_n, hnot32⟩ := hbad
    have hk_lt_n : k < n := lt_of_le_of_ne hkn hk_ne_n
    have hA₂_path : ∀ S' : Finset (Fin n), S'.card = k →
        (∃ x ∈ S', (SimpleGraph.pathGraph n).degree x ≠ 1) →
        steinerDist (SimpleGraph.pathGraph n) S' = k - 1 := fun S' hS'card ⟨x, hxS', hxdeg⟩ ↦ by
      let S : Finset V := S'.map e.symm.toEquiv.toEmbedding
      have hex_notP : ¬ (S ⊆ P) := fun hsub ↦ by
        have hd : G.degree (e.symm x) = 1 :=
          (Finset.mem_filter.mp (hsub (Finset.mem_map.mpr ⟨x, hxS', rfl⟩))).2
        rw [e.symm.degree_eq x] at hd
        exact hxdeg hd
      have hd := (hA₂_eq S (Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, hS'card]⟩,
          hex_notP⟩)).2
      have hS_iso : S' = S.map e.toEquiv.toEmbedding := by
        ext y
        simp only [S, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
        refine ⟨fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩,
          fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ ↦ (by rw [← hy, e.apply_symm_apply] : z = y) ▸ hz⟩
      rw [hS_iso, steinerDist_iso e S, hd]
    rcases eq_or_lt_of_le hk2 with rfl | hk3
    · have hn4 : 4 ≤ n := by by_contra! hlt; exact hnot32 (by dsimp [n] at *; omega) rfl
      let v0' : Fin n := ⟨0, by omega⟩
      let v2' : Fin n := ⟨2, by omega⟩
      have hne02 : v0' ≠ v2' := fun h ↦ by
        have := congrArg Fin.val h
        dsimp [v0', v2'] at this
        omega
      have hdeg2 := degree_pathGraph_interior (n := n) v2'
        (by dsimp [v2']; omega) (by dsimp [v2']; omega)
      have hdist := hA₂_path {v0', v2'} (Finset.card_pair hne02) ⟨v2', by simp, by omega⟩
      have hdist2 := steinerDist_pathGraph_endpoints (n := n) (m := 2) (by omega)
        (Finset.mem_insert_self v0' {v2'})
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self v2'))
        (fun y hy ↦ by
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · dsimp [v0']; omega
          · rw [Finset.mem_singleton.mp hy'])
      have hcontra := hdist.symm.trans hdist2
      omega
    · let v0' : Fin n := ⟨0, by omega⟩
      let v1' : Fin n := ⟨1, by omega⟩
      let vn' : Fin n := ⟨n - 1, by omega⟩
      let S' : Finset (Fin n) := insert vn' (Finset.univ.filter fun x : Fin n ↦ x.1 < k - 1)
      have hnotmem : vn' ∉ Finset.univ.filter fun x : Fin n ↦ x.1 < k - 1 := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, vn']
        omega
      have hfilt_card : (Finset.univ.filter fun x : Fin n ↦ x.1 < k - 1).card = k - 1 := by
        have hbij := Finset.card_bij (s := Finset.univ.filter fun x : Fin n ↦ x.1 < k - 1)
          (t := Finset.range (k - 1)) (fun x _ ↦ x.1)
          (fun x hx ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun i hi ↦ ⟨⟨i, by have := Finset.mem_range.mp hi; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have h1mem : v1' ∈ S' := by
        simp only [S', v1', Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        right
        omega
      have h0mem : v0' ∈ S' := by
        simp only [S', v0', Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        right
        omega
      have hdeg1 := degree_pathGraph_interior (n := n) v1'
        (by dsimp [v1']; omega) (by dsimp [v1']; omega)
      have hdist := hA₂_path S' (by rw [Finset.card_insert_of_notMem hnotmem, hfilt_card]; omega)
        ⟨v1', h1mem, by omega⟩
      have hdist2 := steinerDist_pathGraph_endpoints (n := n) (m := n - 1) (by omega) h0mem
        (Finset.mem_insert_self vn' _) (fun y _ ↦ by dsimp [n]; omega)
      have hcontra := hdist.symm.trans hdist2
      dsimp [n] at hk_lt_n
      omega
  · rintro ⟨⟨e⟩, hcase⟩
    rw [steinerGutmanIndex_iso e k, pendantCount_iso e, pendantCount_pathGraph hn]
    rcases hcase with rfl | ⟨hn3, hk2eq⟩
    · rw [steinerGutmanIndex_pathGraph hk2 le_rfl, Nat.choose_self,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self _),
        Nat.choose_eq_zero_of_lt (by omega : 2 < Fintype.card V), Nat.choose_self,
        show max (Fintype.card V - 2) 1 = Fintype.card V - 2 by omega]
      ring
    · rw [hn3, hk2eq, steinerGutmanIndex_pathGraph_three_two_ne_paper.1]
      norm_num

end PendantBounds

end Papers.arxiv_2107_05742

end
