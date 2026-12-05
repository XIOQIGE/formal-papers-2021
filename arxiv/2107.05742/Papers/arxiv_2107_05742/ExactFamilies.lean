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
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2107_05742.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Exact Steiner $k$-Gutman Index Formulas for Complete, Star, and Path Graphs

Formalization of Section 2 Lemma 2.1 (``) of `arXiv:2107.05742`
(`main.tex`), under standard Lean axioms inside
`Papers.arxiv_2107_05742`:

1. Exact formula for $\mathrm{SGut}_k(K_n)$ (`steinerGutmanIndex_top`) and the $K_3$ ($k = 2$)
   counterexample showing the exponent of $n - 1$ is $k$ rather than $n$
   (`steinerGutmanIndex_top_fin3_two_ne_paper`).
2. Exact formula for $\mathrm{SGut}_k(S_n)$ (`steinerGutmanIndex_starGraph`).
3. Exact Steiner distance and degree lemmas on `SimpleGraph.pathGraph n`, the repaired formula
   for $\mathrm{SGut}_k(P_n)$ (`steinerGutmanIndex_pathGraph`), and $P_3$ ($k = 2, 3$)
   counterexamples showing the boundary term $2^{k - 2}(n - 1)\binom{n - 2}{k - 2}$ cannot be
   omitted.

## Main declarations

- `steinerGutmanIndex_top`, `steinerGutmanIndex_top_fin3_two_ne_paper`
- `steinerGutmanIndex_starGraph`
- `degree_pathGraph_zero`, `degree_pathGraph_last`, `degree_pathGraph_interior`,
  `pendantCount_pathGraph`, `steinerDist_pathGraph`, `steinerDist_pathGraph_endpoints`,
  `steinerGutmanIndex_pathGraph`, `steinerGutmanIndex_pathGraph_three_two_ne_paper`,
  `steinerGutmanIndex_pathGraph_three_three_ne_paper`

## Source correspondence

Corresponds to `main.tex`, Section 2 Lemma 2.1 (``,
`lines 279–289`).

## Formalization Notes

1. Printed `Lemma 2.1 (1)` states `(n - 1)^n` instead of `(n - 1)^k`, refuted at `n = 3, k = 2`
   (`steinerGutmanIndex_top_fin3_two_ne_paper`).
2. Printed `Lemma 2.1 (3)` omits `2^(k - 2) * (n - 1) * (n - 2).choose (k - 2)`, refuted at
   `(n, k) = (3, 2)` and `(3, 3)` (`steinerGutmanIndex_pathGraph_three_two_ne_paper`,
   `steinerGutmanIndex_pathGraph_three_three_ne_paper`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2107_05742

open SimpleGraph

section ExactFamilies

variable {V : Type*}

/-- Repaired exact formula for the Steiner $k$-Gutman index of the complete graph $K_n$:
for $2 \le k \le |V|$,
$\mathrm{SGut}_k(K_n) = \binom{n}{k} (n - 1)^k (k - 1)$. -/
theorem steinerGutmanIndex_top [Fintype V] {k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    steinerGutmanIndex (⊤ : SimpleGraph V) k =
      (Fintype.card V).choose k * (Fintype.card V - 1) ^ k * (k - 1) := by
  classical
  have hn : 2 ≤ Fintype.card V := hk2.trans hkn
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hconn : (⊤ : SimpleGraph V).Connected := SimpleGraph.connected_top
  have hvc : (⊤ : SimpleGraph V).IsVertexConnected ((Fintype.card V - k + 1 : ℕ) : ℕ∞) := by
    rw [isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card]
    norm_cast
    omega
  have hdist := (forall_steinerDist_eq_iff_isVertexConnected hconn hk2 hkn).mpr hvc
  rw [steinerGutmanIndex_def]
  have hsum :
      ∑ S ∈ (Finset.univ : Finset V).powersetCard k,
        (∏ v ∈ S, (⊤ : SimpleGraph V).degree v) * steinerDist (⊤ : SimpleGraph V) S =
      ∑ _S ∈ (Finset.univ : Finset V).powersetCard k, (Fintype.card V - 1) ^ k * (k - 1) :=
    Finset.sum_congr rfl fun S hS ↦ by
      have hdeg_top : ∀ v : V, (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := fun v ↦ by
        rw [← card_neighborFinset_eq_degree,
          show (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v from by
            ext w; simp [ne_comm],
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have hprod : ∏ v ∈ S, (⊤ : SimpleGraph V).degree v = (Fintype.card V - 1) ^ k :=
        (Finset.prod_congr rfl fun v _ ↦ hdeg_top v).trans
          (by rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2])
      rw [hprod, hdist S hS]
  rw [hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
  ring

/-- Counterexample on $K_3$ with $k = 2$ showing that the exponent of $n - 1$ in
$\mathrm{SGut}_k(K_n)$ is $k$ rather than $n$. -/
theorem steinerGutmanIndex_top_fin3_two_ne_paper :
    steinerGutmanIndex (⊤ : SimpleGraph (Fin 3)) 2 = 12 ∧
      steinerGutmanIndex (⊤ : SimpleGraph (Fin 3)) 2 ≠
        (3 : ℕ).choose 2 * (3 - 1) ^ 3 * (2 - 1) := by
  have h := steinerGutmanIndex_top (V := Fin 3) (k := 2) (by decide) (by simp)
  simp only [Fintype.card_fin] at h
  norm_num at h
  exact ⟨h, by omega⟩

private lemma starGraph_steinerDist_of_mem [Fintype V] {r : V} {S : Finset V} (hr : r ∈ S) :
    steinerDist (SimpleGraph.starGraph r) S = S.card - 1 := by
  classical
  have : Nonempty S := ⟨⟨r, hr⟩⟩
  refine (steinerDist_eq_card_sub_one_iff (connected_starGraph r) ⟨r, hr⟩).mpr ?_
  have hreach : ∀ x (hx : x ∈ S),
      ((SimpleGraph.starGraph r).induce (S : Set V)).Reachable ⟨r, hr⟩ ⟨x, hx⟩ := fun x hx ↦ by
    by_cases hxr : x = r
    · subst hxr; exact Reachable.rfl
    · exact Adj.reachable (by
        change (starGraph r).Adj r x
        exact starGraph_adj.mpr ⟨Ne.symm hxr, Or.inl rfl⟩)
  exact { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ (hreach u hu).symm.trans (hreach v hv) }

private lemma starGraph_steinerDist_of_notMem [Fintype V] {r : V}
    {S : Finset V} (hr : r ∉ S) (hS2 : 2 ≤ S.card) :
    steinerDist (SimpleGraph.starGraph r) S = S.card := by
  classical
  refine le_antisymm ?_ ?_
  · let Tverts : Set V := (insert r S : Finset V)
    let H : (SimpleGraph.starGraph r).Subgraph :=
      (⊤ : (SimpleGraph.starGraph r).Subgraph).induce Tverts
    have hrH : r ∈ H.verts := by simp [H, Tverts]
    have : Nonempty H.verts := ⟨⟨r, hrH⟩⟩
    have hHconn : H.Connected := ⟨{
      preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
        have hreach : ∀ x (hx : x ∈ H.verts), H.coe.Reachable ⟨r, hrH⟩ ⟨x, hx⟩ := fun x hx ↦ by
          by_cases hxr : x = r
          · subst hxr; exact Reachable.rfl
          · exact Adj.reachable (by
              rw [Subgraph.coe_adj]
              exact ⟨hrH, hx, starGraph_adj.mpr ⟨Ne.symm hxr, Or.inl rfl⟩⟩)
        exact (hreach u hu).symm.trans (hreach v hv) }⟩
    have hsub : H.edgeFinset' ⊆ S.image (fun v ↦ s(r, v)) := by
      intro e he
      rw [Subgraph.mem_edgeFinset'] at he
      induction e using Sym2.ind with | _ u v =>
      have hadj : H.Adj u v := Subgraph.mem_edgeSet.mp he
      simp only [H, Subgraph.induce_adj, Subgraph.top_adj, starGraph_adj, Tverts, Finset.mem_coe,
        Finset.mem_insert] at hadj
      rcases hadj with ⟨hu, hv, huv, hur | hvr⟩
      · subst hur
        exact Finset.mem_image.mpr ⟨v, hv.resolve_left huv.symm, rfl⟩
      · subst hvr
        exact Finset.mem_image.mpr ⟨u, hu.resolve_left huv, Sym2.eq_swap⟩
    calc steinerDist (SimpleGraph.starGraph r) S
        ≤ H.edgeFinset'.card := steinerDist_le_card_edgeFinset' hHconn
            (fun v hv ↦ by simp [H, Tverts, hv])
      _ ≤ (S.image (fun v ↦ s(r, v))).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
  · rw [steinerDist_def]
    refine le_csInf ⟨(⊤ : (SimpleGraph.starGraph r).Subgraph).edgeFinset'.card, ⊤,
        ⟨Subgraph.topIso.connected_iff.mpr (connected_starGraph r)⟩, Set.subset_univ _, rfl⟩ ?_
    rintro m ⟨H, hH, hSH, rfl⟩
    obtain ⟨u, hu, _, _, huv⟩ := Finset.one_lt_card.mp hS2
    obtain ⟨w⟩ := hH.coe ⟨u, hSH hu⟩ ⟨_, hSH ‹_›⟩
    have hadjG : (SimpleGraph.starGraph r).Adj u w.snd.1 :=
      H.adj_sub (w.adj_snd fun h ↦ huv (congrArg Subtype.val h.eq))
    rw [starGraph_adj] at hadjG
    have hrH : r ∈ H.verts :=
      (congrArg (· ∈ H.verts) (hadjG.2.resolve_left fun h ↦ hr (h ▸ hu))).mp w.snd.2
    have hins : ((insert r S : Finset V) : Set V) ⊆ H.verts := fun x hx ↦ by
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
      rcases hx with rfl | hxS
      · exact hrH
      · exact hSH hxS
    calc S.card
        = (insert r S).card - 1 := by rw [Finset.card_insert_of_notMem hr]; omega
      _ ≤ steinerDist (SimpleGraph.starGraph r) (insert r S) :=
          card_sub_one_le_steinerDist (connected_starGraph r) (insert r S)
      _ ≤ H.edgeFinset'.card := steinerDist_le_card_edgeFinset' hH hins

/-- Exact formula for the Steiner $k$-Gutman index of the star graph $S_n$:
for $2 \le k \le |V|$,
$\mathrm{SGut}_k(S_n) = (kn - 2k + 1)\binom{n - 1}{k - 1}$. -/
theorem steinerGutmanIndex_starGraph [Fintype V] (r : V) {k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ Fintype.card V) :
    steinerGutmanIndex (SimpleGraph.starGraph r) k =
      (k * Fintype.card V - 2 * k + 1) * (Fintype.card V - 1).choose (k - 1) := by
  classical
  let n := Fintype.card V
  let A := (Finset.univ : Finset V).powersetCard k
  rw [steinerGutmanIndex_def, ← Finset.sum_filter_add_sum_filter_not A (fun S ↦ r ∈ S)]
  have h1 :
      ∑ S ∈ A.filter (fun S ↦ r ∈ S),
        (∏ v ∈ S, (SimpleGraph.starGraph r).degree v) * steinerDist (SimpleGraph.starGraph r) S =
      (n - 1).choose (k - 1) * ((n - 1) * (k - 1)) := by
    have hterm : ∀ S ∈ A.filter (fun S ↦ r ∈ S),
        (∏ v ∈ S, (SimpleGraph.starGraph r).degree v) *
          steinerDist (SimpleGraph.starGraph r) S = (n - 1) * (k - 1) := fun S hS ↦ by
      rw [Finset.mem_filter] at hS
      have hprod : ∏ v ∈ S, (SimpleGraph.starGraph r).degree v = n - 1 := by
        rw [← Finset.mul_prod_erase S _ hS.2, degree_starGraph_center,
          Finset.prod_eq_one fun v hv ↦ degree_starGraph_of_ne_center (Finset.mem_erase.mp hv).1,
          mul_one]
      rw [hprod, starGraph_steinerDist_of_mem hS.2, (Finset.mem_powersetCard.mp hS.1).2]
    have hfilt : A.filter (fun S ↦ r ∈ S) = A.filter ({r} ⊆ ·) := by
      ext S
      simp [Finset.singleton_subset_iff]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hfilt,
      Finset.card_filter_powersetCard_subset {r} Finset.univ k (Finset.subset_univ _)
        (by simpa using (by omega : 1 ≤ k)),
      Finset.card_univ, Finset.card_singleton, smul_eq_mul]
  have h2 :
      ∑ S ∈ A.filter (fun S ↦ r ∉ S),
        (∏ v ∈ S, (SimpleGraph.starGraph r).degree v) * steinerDist (SimpleGraph.starGraph r) S =
      (n - 1).choose k * k := by
    have hterm : ∀ S ∈ A.filter (fun S ↦ r ∉ S),
        (∏ v ∈ S, (SimpleGraph.starGraph r).degree v) *
          steinerDist (SimpleGraph.starGraph r) S = k := fun S hS ↦ by
      rw [Finset.mem_filter] at hS
      have hSk := (Finset.mem_powersetCard.mp hS.1).2
      have hprod : ∏ v ∈ S, (SimpleGraph.starGraph r).degree v = 1 :=
        Finset.prod_eq_one fun v hv ↦ degree_starGraph_of_ne_center fun hvr ↦ hS.2 (hvr ▸ hv)
      rw [hprod, one_mul, starGraph_steinerDist_of_notMem hS.2 (hSk ▸ hk2), hSk]
    have hfilt : A.filter (fun S ↦ r ∉ S) = (Finset.univ.erase r).powersetCard k := by
      ext S
      simp only [A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨fun ⟨hk, hrS⟩ ↦ ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hrS (h ▸ hx),
          Finset.mem_univ _⟩, hk⟩,
        fun ⟨hsub, hk⟩ ↦ ⟨hk, fun hrS ↦ (Finset.mem_erase.mp (hsub hrS)).1 rfl⟩⟩
    rw [Finset.sum_congr rfl hterm, hfilt, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, smul_eq_mul]
  rw [h1, h2]
  have hchoose : (n - 1).choose k * k = (n - 1).choose (k - 1) * (n - k) := by
    have h := Nat.choose_succ_right_eq (n - 1) (k - 1)
    rwa [show k - 1 + 1 = k by omega, show n - 1 - (k - 1) = n - k by omega] at h
  rw [hchoose, ← mul_add]
  have hle : 2 * k ≤ k * n := by nlinarith
  have h1n : 1 ≤ n := by omega
  have h1k : 1 ≤ k := by omega
  have hkn' : k ≤ n := hkn
  have halg : (n - 1) * (k - 1) + (n - k) = k * n - 2 * k + 1 := by
    zify [hle, h1n, h1k, hkn']
    ring
  rw [halg, mul_comm]

/-- Degree of endpoint `0` in `SimpleGraph.pathGraph n` for `2 ≤ n`. -/
theorem degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext x
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.card_singleton]

/-- Degree of endpoint `n - 1` in `SimpleGraph.pathGraph n` for `2 ≤ n`. -/
theorem degree_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph n).neighborFinset ⟨n - 1, by omega⟩ =
      {⟨n - 2, by omega⟩} := by
    ext x
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [hset, Finset.card_singleton]

/-- Degree of an interior vertex `v` in `SimpleGraph.pathGraph n`. -/
theorem degree_pathGraph_interior {n : ℕ} (v : Fin n) (hv0 : 0 < v.1) (hv1 : v.1 + 1 < n) :
    (SimpleGraph.pathGraph n).degree v = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (SimpleGraph.pathGraph n).neighborFinset v =
      {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
    ext x
    simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff]
    omega
  rw [hset, Finset.card_pair (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]

/-- Pendant count of `SimpleGraph.pathGraph n` for `3 ≤ n`. -/
theorem pendantCount_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    pendantCount (SimpleGraph.pathGraph n) = 2 := by
  classical
  rw [pendantCount_def]
  have hfilt : (Finset.univ : Finset (Fin n)).filter
      (fun v ↦ (SimpleGraph.pathGraph n).degree v = 1) =
      {⟨0, by omega⟩, ⟨n - 1, by omega⟩} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hd
      by_cases hv0 : v.1 = 0
      · exact Or.inl (Fin.ext hv0)
      · by_cases hv1 : v.1 = n - 1
        · exact Or.inr (Fin.ext hv1)
        · have := degree_pathGraph_interior v (Nat.pos_of_ne_zero hv0) (by omega)
          omega
    · rintro (rfl | rfl)
      · exact degree_pathGraph_zero (n := n) (by omega)
      · exact degree_pathGraph_last (n := n) (by omega)
  rw [hfilt]
  exact Finset.card_pair fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega

/-- Exact Steiner distance of any nonempty subset `S` in the path graph `P_n`:
$d_{P_n}(S) = \max(S) - \min(S)$. -/
theorem steinerDist_pathGraph {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    steinerDist (SimpleGraph.pathGraph n) S = (S.max' hS : ℕ) - (S.min' hS : ℕ) := by
  have hn0 : n ≠ 0 := by
    obtain ⟨x, _⟩ := hS
    exact (Fin.pos x).ne'
  have hconn : (SimpleGraph.pathGraph n).Connected := connected_pathGraph.mpr hn0
  let a := S.min' hS
  let b := S.max' hS
  have hab : a ≤ b := Finset.min'_le S b (Finset.max'_mem S hS)
  refine le_antisymm ?_ ?_
  · let I : Finset (Fin n) := Finset.Icc a b
    let H : (SimpleGraph.pathGraph n).Subgraph :=
      (⊤ : (SimpleGraph.pathGraph n).Subgraph).induce (I : Set (Fin n))
    have haI : a ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hab⟩
    have : Nonempty H.verts := ⟨⟨a, haI⟩⟩
    have hHconn : H.Connected := by
      have hreach : ∀ d (x : Fin n) (hxI : x ∈ I), x.1 - a.1 = d →
          H.coe.Reachable ⟨a, haI⟩ ⟨x, hxI⟩ := by
        intro d
        induction d with
        | zero =>
          intro x hxI hd
          have hxa : x = a := Fin.ext (by
            have hax := (Finset.mem_Icc.mp hxI).1
            change a.1 ≤ x.1 at hax
            omega)
          subst hxa
          exact Reachable.rfl
        | succ d ih =>
          intro x hxI hd
          obtain ⟨hax, hxb⟩ := Finset.mem_Icc.mp hxI
          let x' : Fin n := ⟨x.1 - 1, by omega⟩
          have hx'I : x' ∈ I := Finset.mem_Icc.mpr
            ⟨by change a.1 ≤ x.1 - 1; omega, le_trans (by change x.1 - 1 ≤ x.1; omega) hxb⟩
          have hadj : H.coe.Adj ⟨x', hx'I⟩ ⟨x, hxI⟩ := by
            rw [Subgraph.coe_adj]
            exact ⟨hx'I, hxI, pathGraph_adj.mpr (Or.inl (by change x.1 - 1 + 1 = x.1; omega))⟩
          exact (ih x' hx'I (by change x.1 - 1 - a.1 = d; omega)).trans hadj.reachable
      exact ⟨{ preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦
        (hreach _ u hu rfl).symm.trans (hreach _ v hv rfl) }⟩
    let f : Sym2 (Fin n) → ℕ := Sym2.lift ⟨fun u v ↦ min u.1 v.1, fun _ _ ↦ min_comm _ _⟩
    have hmaps : ∀ e ∈ H.edgeFinset', f e ∈ Finset.Ico a.1 b.1 := fun e he ↦ by
      rw [Subgraph.mem_edgeFinset'] at he
      induction e using Sym2.ind with | _ u v =>
      have hadj : H.Adj u v := Subgraph.mem_edgeSet.mp he
      dsimp [H, I] at hadj
      simp only [Subgraph.induce_adj, Subgraph.top_adj, pathGraph_adj, Finset.mem_coe,
        Finset.mem_Icc, Fin.le_def] at hadj
      simp only [f, Sym2.lift_mk, Finset.mem_Ico]
      omega
    have hinj : Set.InjOn f H.edgeFinset' := fun e₁ he₁ e₂ he₂ heq ↦ by
      rw [Finset.mem_coe, Subgraph.mem_edgeFinset'] at he₁ he₂
      induction e₁ using Sym2.ind with | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with | _ u₂ v₂ =>
      have h1 : H.Adj u₁ v₁ := Subgraph.mem_edgeSet.mp he₁
      have h2 : H.Adj u₂ v₂ := Subgraph.mem_edgeSet.mp he₂
      simp only [H, Subgraph.induce_adj, Subgraph.top_adj, pathGraph_adj] at h1 h2
      simp only [f, Sym2.lift_mk] at heq
      rcases h1.2.2 with _ | _ <;> rcases h2.2.2 with _ | _ <;> rw [Sym2.eq_iff]
      · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
    calc steinerDist (SimpleGraph.pathGraph n) S
        ≤ H.edgeFinset'.card := steinerDist_le_card_edgeFinset' hHconn
            (fun x hx ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx, Finset.le_max' S x hx⟩)
      _ ≤ (Finset.Ico a.1 b.1).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = b.1 - a.1 := Nat.card_Ico a.1 b.1
  · rw [steinerDist_def]
    refine le_csInf ⟨(⊤ : (SimpleGraph.pathGraph n).Subgraph).edgeFinset'.card, ⊤,
        ⟨Subgraph.topIso.connected_iff.mpr hconn⟩, Set.subset_univ _, rfl⟩ ?_
    rintro m ⟨H, hH, hSH, rfl⟩
    obtain ⟨w⟩ := hH.coe ⟨a, hSH (Finset.min'_mem S hS)⟩ ⟨b, hSH (Finset.max'_mem S hS)⟩
    have hIcc : ((Finset.Icc a b : Finset (Fin n)) : Set (Fin n)) ⊆ H.verts := fun x hx ↦ by
      obtain ⟨hax, hxb⟩ := Finset.mem_Icc.mp hx
      have hxw : x ∈ (w.map H.hom).support :=
        Walk.mem_support_hasse_of_ge_of_le (α := Fin n) (w.map H.hom) hax hxb
      rw [Walk.support_map, List.mem_map] at hxw
      obtain ⟨y, _, rfl⟩ := hxw
      exact y.2
    have hcardIcc : (Finset.Icc a b : Finset (Fin n)).card = b.1 + 1 - a.1 := by
      have hbij := Finset.card_bij (s := Finset.Icc a b) (t := Finset.Icc a.1 b.1) (fun x _ ↦ x.1)
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2⟩)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun i hi ↦ ⟨⟨i, by have := (Finset.mem_Icc.mp hi).2; omega⟩,
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2⟩, rfl⟩)
      rw [hbij, Nat.card_Icc]
    calc b.1 - a.1
        = (Finset.Icc a b : Finset (Fin n)).card - 1 := by rw [hcardIcc]; omega
      _ ≤ steinerDist (SimpleGraph.pathGraph n) (Finset.Icc a b) :=
          card_sub_one_le_steinerDist hconn (Finset.Icc a b)
      _ ≤ H.edgeFinset'.card := steinerDist_le_card_edgeFinset' hH hIcc

/-- Steiner distance in `SimpleGraph.pathGraph n` of any subset containing `0` and bounded above
by `m` (with `m ∈ S`). -/
theorem steinerDist_pathGraph_endpoints {n m : ℕ} {S : Finset (Fin n)} (hm : m < n)
    (h0 : (⟨0, by omega⟩ : Fin n) ∈ S) (hmS : ⟨m, hm⟩ ∈ S) (hle : ∀ x ∈ S, x.1 ≤ m) :
    steinerDist (SimpleGraph.pathGraph n) S = m := by
  have : NeZero n := ⟨by omega⟩
  have hSne : S.Nonempty := ⟨⟨0, by omega⟩, h0⟩
  have hmin : S.min' hSne = ⟨0, by omega⟩ :=
    le_antisymm (Finset.min'_le S _ h0) (Finset.le_min' S hSne _ fun x _ ↦ Fin.zero_le x)
  have hmax : S.max' hSne = ⟨m, hm⟩ :=
    le_antisymm (Finset.max'_le S hSne _ fun x hx ↦ hle x hx) (Finset.le_max' S _ hmS)
  rw [steinerDist_pathGraph hSne, hmin, hmax]
  change m - 0 = m
  omega

private lemma sum_powersetCard_Icc_insert_split (m r : ℕ) (f : Finset ℕ → ℕ) :
    ∑ S ∈ (Finset.Icc 1 (m + 1)).powersetCard (r + 1), f S =
      (∑ S ∈ (Finset.Icc 1 m).powersetCard (r + 1), f S) +
        ∑ T ∈ (Finset.Icc 1 m).powersetCard r, f (insert (m + 1) T) := by
  have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hIcc, Finset.powersetCard_succ_insert hnot]
  have hdisj : Disjoint ((Finset.Icc 1 m).powersetCard (r + 1))
      (((Finset.Icc 1 m).powersetCard r).image (insert (m + 1))) := by
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hT2
    exact hnot ((Finset.mem_powersetCard.mp hT1).1 (Finset.mem_insert_self _ _))
  have hinj :
      Set.InjOn (insert (m + 1)) (((Finset.Icc 1 m).powersetCard r) : Set (Finset ℕ)) :=
    fun U₁ hU₁ U₂ hU₂ heq ↦ by
      have h1 : m + 1 ∉ U₁ :=
        fun hm ↦ hnot ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU₁)).1 hm)
      have h2 : m + 1 ∉ U₂ :=
        fun hm ↦ hnot ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hU₂)).1 hm)
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
        congrArg (fun s ↦ Finset.erase s (m + 1)) heq
  rw [Finset.sum_union hdisj, Finset.sum_image hinj]

private lemma sum_powersetCard_Icc_sup (r : ℕ) (hr : 1 ≤ r) :
    ∀ m : ℕ, ∑ T ∈ (Finset.Icc 1 m).powersetCard r, T.sup id = r * (m + 1).choose (r + 1)
  | 0 => by
    have h0 : (Finset.Icc 1 0).powersetCard r = ∅ := by
      simp [Finset.powersetCard_eq_empty]
      omega
    rw [h0, Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  | m + 1 => by
    obtain ⟨r₀, rfl⟩ : ∃ r₀, r = r₀ + 1 := ⟨r - 1, by omega⟩
    rw [sum_powersetCard_Icc_insert_split, sum_powersetCard_Icc_sup (r₀ + 1) hr m]
    have hterm : ∀ T ∈ (Finset.Icc 1 m).powersetCard r₀, (insert (m + 1) T).sup id = m + 1 := by
      intro T hT
      have hle : T.sup id ≤ m := Finset.sup_le fun x hx ↦
        (Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hT).1 hx)).2
      rw [Finset.sup_insert, id_eq, max_eq_left (hle.trans (Nat.le_succ m))]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Nat.card_Icc, show m + 1 - 1 = m by omega, smul_eq_mul]
    calc (r₀ + 1) * (m + 1).choose (r₀ + 1 + 1) + m.choose r₀ * (m + 1)
        = (r₀ + 1) * (m + 1).choose (r₀ + 2) + (m + 1) * m.choose r₀ := by ring
      _ = (r₀ + 1) * (m + 1).choose (r₀ + 2) + (r₀ + 1) * (m + 1).choose (r₀ + 1) := by
          rw [Nat.add_one_mul_choose_eq]; ring
      _ = (r₀ + 1) * ((m + 1).choose (r₀ + 1) + (m + 1).choose (r₀ + 2)) := by ring
      _ = (r₀ + 1) * (m + 1 + 1).choose (r₀ + 1 + 1) := by
          rw [← Nat.choose_succ_succ' (m + 1) (r₀ + 1)]

private lemma sup_id_eq_max' {S : Finset ℕ} (hS : S.Nonempty) : S.sup id = S.max' hS :=
  le_antisymm (Finset.sup_le fun x hx ↦ Finset.le_max' S x hx)
    (Finset.le_sup (f := id) (Finset.max'_mem S hS))

private lemma sum_powersetCard_Icc_span (k m : ℕ) (hk : 2 ≤ k) :
    ∑ S ∈ (Finset.Icc 1 m).powersetCard k,
        (S.sup id - (if h : S.Nonempty then S.min' h else 0)) =
      (k - 1) * (m + 1).choose (k + 1) := by
  let rev : ℕ → ℕ := fun x ↦ m + 1 - x
  have hrev_ok : ∀ S ∈ (Finset.Icc 1 m).powersetCard k,
      S.image rev ∈ (Finset.Icc 1 m).powersetCard k := fun S hS ↦ by
    rw [Finset.mem_powersetCard] at hS ⊢
    have hinj : Set.InjOn rev S := fun x hx y hy hxy ↦ by
      have hx' := Finset.mem_Icc.mp (hS.1 hx)
      have hy' := Finset.mem_Icc.mp (hS.1 hy)
      dsimp [rev] at hxy
      omega
    refine ⟨fun y hy ↦ ?_, by rw [Finset.card_image_of_injOn hinj, hS.2]⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hx' := Finset.mem_Icc.mp (hS.1 hx)
    exact Finset.mem_Icc.mpr ⟨by dsimp [rev]; omega, by dsimp [rev]; omega⟩
  have hrev_inv : ∀ S ∈ (Finset.Icc 1 m).powersetCard k, (S.image rev).image rev = S :=
    fun S hS ↦ by
      ext x
      simp only [Finset.mem_image]
      refine ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
      · have hz' := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS).1 hz)
        have hzz : rev (rev z) = z := by dsimp [rev]; omega
        rw [← hx, ← hy, hzz]
        exact hz
      · have hx' := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS).1 hx)
        exact ⟨rev x, ⟨x, hx, rfl⟩, by dsimp [rev]; omega⟩
  have hmin_eq : ∀ S ∈ (Finset.Icc 1 m).powersetCard k, ∀ hS : S.Nonempty,
      (S.image rev).sup id = m + 1 - S.min' hS := fun S hS hSne ↦
    le_antisymm (Finset.sup_le fun y hy ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have := Finset.min'_le S x hx
        have hx' := Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS).1 hx)
        dsimp [rev]
        omega)
      (Finset.le_sup (f := id) (Finset.mem_image_of_mem rev (Finset.min'_mem S hSne)))
  have hadd :
      (∑ S ∈ (Finset.Icc 1 m).powersetCard k,
          (S.sup id - if h : S.Nonempty then S.min' h else 0)) +
        (m + 1) * m.choose k =
      (∑ S ∈ (Finset.Icc 1 m).powersetCard k, S.sup id) +
        ∑ S ∈ (Finset.Icc 1 m).powersetCard k, (S.image rev).sup id := by
    have hconst : (m + 1) * m.choose k =
        ∑ _S ∈ (Finset.Icc 1 m).powersetCard k, (m + 1) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Nat.card_Icc,
        show m + 1 - 1 = m by omega, smul_eq_mul, mul_comm]
    rw [hconst, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSne : S.Nonempty := Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS).2]; omega)
    rw [dite_eq_left hSne, hmin_eq S hS hSne, sup_id_eq_max' hSne]
    have hle1 : S.min' hSne ≤ S.max' hSne := Finset.min'_le S _ (Finset.max'_mem S hSne)
    have hle2 : S.min' hSne ≤ m + 1 :=
      ((Finset.mem_Icc.mp ((Finset.mem_powersetCard.mp hS).1 (Finset.min'_mem S hSne))).2).trans
        (Nat.le_succ m)
    omega
  have hrev_sum :
      ∑ S ∈ (Finset.Icc 1 m).powersetCard k, (S.image rev).sup id =
        ∑ S ∈ (Finset.Icc 1 m).powersetCard k, S.sup id :=
    Finset.sum_bij (fun S _ ↦ S.image rev) hrev_ok
      (fun S₁ hS₁ S₂ hS₂ heq ↦ by rw [← hrev_inv S₁ hS₁, ← hrev_inv S₂ hS₂, heq])
      (fun U hU ↦ ⟨U.image rev, hrev_ok U hU, hrev_inv U hU⟩) (fun _ _ ↦ rfl)
  rw [hrev_sum, sum_powersetCard_Icc_sup k (by omega) m] at hadd
  have hch : (m + 1) * m.choose k = (k + 1) * (m + 1).choose (k + 1) := by
    rw [Nat.add_one_mul_choose_eq, mul_comm]
  rw [hch] at hadd
  have hmul : (k - 1) * (m + 1).choose (k + 1) + (k + 1) * (m + 1).choose (k + 1) =
      k * (m + 1).choose (k + 1) + k * (m + 1).choose (k + 1) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    congr 1
    omega
  omega

private noncomputable def liftIccFin (n : ℕ) (T : Finset ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦ x.1 ∈ T

private lemma liftIccFin_props {n r : ℕ} (hn : 3 ≤ n) {T : Finset ℕ}
    (hT : T ∈ (Finset.Icc 1 (n - 2)).powersetCard r) :
    (liftIccFin n T).map Fin.valEmbedding = T ∧
      (liftIccFin n T).card = r ∧
      (⟨0, by omega⟩ : Fin n) ∉ liftIccFin n T ∧
      (⟨n - 1, by omega⟩ : Fin n) ∉ liftIccFin n T := by
  rw [Finset.mem_powersetCard] at hT
  have hmap : (liftIccFin n T).map Fin.valEmbedding = T := by
    ext i
    simp only [liftIccFin, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    exact ⟨fun ⟨_, hx, heq⟩ ↦ heq ▸ hx, fun hi ↦
      ⟨⟨i, by have := (Finset.mem_Icc.mp (hT.1 hi)).2; omega⟩, hi, rfl⟩⟩
  refine ⟨hmap, by rw [← Finset.card_map Fin.valEmbedding, hmap, hT.2], fun h ↦ ?_, fun h ↦ ?_⟩
  · have := (Finset.mem_Icc.mp (hT.1 (Finset.mem_filter.mp h).2)).1
    change 1 ≤ (0 : ℕ) at this
    omega
  · have := (Finset.mem_Icc.mp (hT.1 (Finset.mem_filter.mp h).2)).2
    change n - 1 ≤ n - 2 at this
    omega

/-- Repaired exact formula for the Steiner $k$-Gutman index of the path graph $P_n$:
for $2 \le k \le n$,
$\mathrm{SGut}_k(P_n) = 2^{k - 2}(n - 1)\binom{n - 2}{k - 2} + 2^k (k - 1)\binom{n}{k + 1}$. -/
theorem steinerGutmanIndex_pathGraph {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) :
    steinerGutmanIndex (SimpleGraph.pathGraph n) k =
      2 ^ (k - 2) * (n - 1) * (n - 2).choose (k - 2) +
        2 ^ k * (k - 1) * n.choose (k + 1) := by
  classical
  have hn2 : 2 ≤ n := hk2.trans hkn
  rcases eq_or_lt_of_le hn2 with rfl | hn3
  · have : k = 2 := by omega
    subst this
    rw [pathGraph_two_eq_top, steinerGutmanIndex_top (by decide) (by simp)]
    simp
  have hn : 3 ≤ n := hn3
  have : NeZero n := ⟨by omega⟩
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨n - 1, by omega⟩
  have hv01 : v0 ≠ v1 := fun h ↦ by have := congrArg Fin.val h; dsimp [v0, v1] at this; omega
  let A := (Finset.univ : Finset (Fin n)).powersetCard k
  let f : Finset (Fin n) → ℕ := fun S ↦
    (∏ v ∈ S, (SimpleGraph.pathGraph n).degree v) * steinerDist (SimpleGraph.pathGraph n) S
  rw [steinerGutmanIndex_def]
  change ∑ S ∈ A, f S = _
  rw [← Finset.sum_filter_add_sum_filter_not A (fun S ↦ v0 ∈ S),
    ← Finset.sum_filter_add_sum_filter_not (A.filter (fun S ↦ v0 ∈ S)) (fun S ↦ v1 ∈ S),
    ← Finset.sum_filter_add_sum_filter_not (A.filter (fun S ↦ v0 ∉ S)) (fun S ↦ v1 ∈ S)]
  have hdeg_of_ne : ∀ v : Fin n, v ≠ v0 → v ≠ v1 → (SimpleGraph.pathGraph n).degree v = 2 :=
    fun v hv0 hv1 ↦ degree_pathGraph_interior v (Nat.pos_of_ne_zero fun h ↦ hv0 (Fin.ext h))
      (by have : v.1 ≠ n - 1 := fun h ↦ hv1 (Fin.ext h); omega)
  have hsum_ab :
      ∑ S ∈ (A.filter (fun S ↦ v0 ∈ S)).filter (fun S ↦ v1 ∈ S), f S =
        2 ^ (k - 2) * (n - 1) * (n - 2).choose (k - 2) := by
    have hterm : ∀ S ∈ (A.filter (fun S ↦ v0 ∈ S)).filter (fun S ↦ v1 ∈ S),
        f S = 2 ^ (k - 2) * (n - 1) := fun S hS ↦ by
      simp only [Finset.mem_filter, A, Finset.mem_powersetCard] at hS
      obtain ⟨⟨⟨-, hSk⟩, hv0S⟩, hv1S⟩ := hS
      have hdist := steinerDist_pathGraph_endpoints (by omega : n - 1 < n) hv0S hv1S
        (fun x _ ↦ by omega)
      have hv1e : v1 ∈ S.erase v0 := Finset.mem_erase.mpr ⟨hv01.symm, hv1S⟩
      have hprod : ∏ v ∈ S, (SimpleGraph.pathGraph n).degree v = 2 ^ (k - 2) := by
        rw [← Finset.mul_prod_erase S _ hv0S, ← Finset.mul_prod_erase (S.erase v0) _ hv1e,
          degree_pathGraph_zero hn2, degree_pathGraph_last hn2, one_mul, one_mul]
        trans ∏ _v ∈ (S.erase v0).erase v1, 2
        · exact Finset.prod_congr rfl fun v hv ↦ hdeg_of_ne v
            (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1 (Finset.mem_erase.mp hv).1
        · rw [Finset.prod_const, Finset.card_erase_of_mem hv1e, Finset.card_erase_of_mem hv0S,
            hSk, congrArg (2 ^ ·) (by omega : k - 1 - 1 = k - 2)]
      dsimp [f]
      rw [hprod, hdist]
    have hfilt : (A.filter (fun S ↦ v0 ∈ S)).filter (fun S ↦ v1 ∈ S) = A.filter ({v0, v1} ⊆ ·) := by
      ext S
      simp [Finset.insert_subset_iff, and_assoc]
    rw [Finset.sum_congr rfl hterm, hfilt, Finset.sum_const,
      Finset.card_filter_powersetCard_subset {v0, v1} Finset.univ k (Finset.subset_univ _)
        (by rw [Finset.card_pair hv01]; exact hk2),
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hv01, smul_eq_mul]
    ring
  have hsum_a :
      ∑ S ∈ (A.filter (fun S ↦ v0 ∈ S)).filter (fun S ↦ v1 ∉ S), f S =
        2 ^ (k - 1) * (k - 1) * (n - 1).choose k := by
    have hbij :
        ∑ S ∈ (A.filter (fun S ↦ v0 ∈ S)).filter (fun S ↦ v1 ∉ S), f S =
        ∑ T ∈ (Finset.Icc 1 (n - 2)).powersetCard (k - 1), 2 ^ (k - 1) * T.sup id := by
      refine Finset.sum_bij (fun S _ ↦ (S.erase v0).map Fin.valEmbedding) ?_ ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, A, Finset.mem_powersetCard] at hS
        obtain ⟨⟨⟨-, hSk⟩, hv0S⟩, hv1S⟩ := hS
        rw [Finset.mem_powersetCard]
        refine ⟨fun i hi ↦ ?_, by rw [Finset.card_map, Finset.card_erase_of_mem hv0S, hSk]⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
        have hx0 : x.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hx).1 (Fin.ext h)
        have hx1 : x.1 ≠ n - 1 := fun h ↦ hv1S ((Fin.ext h : x = v1) ▸ (Finset.mem_erase.mp hx).2)
        exact Finset.mem_Icc.mpr ⟨by simp; omega, by simp; omega⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter] at hS₁ hS₂
        rw [← Finset.insert_erase hS₁.1.2, ← Finset.insert_erase hS₂.1.2,
          Finset.map_injective Fin.valEmbedding heq]
      · intro T hT
        obtain ⟨hmap, hcard, hv0T, hv1T⟩ := liftIccFin_props hn hT
        refine ⟨insert v0 (liftIccFin n T), ?_, by rw [Finset.erase_insert hv0T, hmap]⟩
        simp only [Finset.mem_filter, A, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          Finset.mem_insert, true_or, and_true]
        exact ⟨by rw [Finset.card_insert_of_notMem hv0T, hcard]; omega,
          fun h ↦ by rcases h with heq | hmem; exacts [hv01 heq.symm, hv1T hmem]⟩
      · intro S hS
        simp only [Finset.mem_filter, A, Finset.mem_powersetCard] at hS
        obtain ⟨⟨⟨-, hSk⟩, hv0S⟩, hv1S⟩ := hS
        let T := (S.erase v0).map Fin.valEmbedding
        have hTne : T.Nonempty := Finset.map_nonempty.mpr
          (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv0S, hSk]; omega))
        have hSne : S.Nonempty := ⟨v0, hv0S⟩
        have hmin : S.min' hSne = v0 := le_antisymm (Finset.min'_le S v0 hv0S)
          (Finset.le_min' S hSne _ fun x _ ↦ Fin.zero_le x)
        have hmax : (S.max' hSne : ℕ) = T.sup id := by
          rw [sup_id_eq_max' hTne]
          refine le_antisymm ?_ (Finset.max'_le T hTne _ fun _ hi ↦ by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
            exact Finset.le_max' S x (Finset.erase_subset _ _ hx))
          rcases eq_or_ne (S.max' hSne) v0 with heq | hne
          · obtain ⟨i, hi⟩ := hTne
            exact heq ▸ (Nat.zero_le _).trans (Finset.le_max' T i hi)
          · exact Finset.le_max' T _ (Finset.mem_map.mpr
              ⟨S.max' hSne, Finset.mem_erase.mpr ⟨hne, Finset.max'_mem S hSne⟩, rfl⟩)
        have hprod : ∏ v ∈ S, (SimpleGraph.pathGraph n).degree v = 2 ^ (k - 1) := by
          rw [← Finset.mul_prod_erase S _ hv0S, degree_pathGraph_zero hn2, one_mul]
          trans ∏ _v ∈ S.erase v0, 2
          · exact Finset.prod_congr rfl fun v hv ↦ hdeg_of_ne v (Finset.mem_erase.mp hv).1
              (fun h ↦ hv1S (h ▸ (Finset.mem_erase.mp hv).2))
          · rw [Finset.prod_const, Finset.card_erase_of_mem hv0S, hSk]
        dsimp [f]
        rw [hprod, steinerDist_pathGraph hSne, hmin, hmax]
        change 2 ^ (k - 1) * (T.sup id - 0) = _
        simp [T]
    rw [hbij, ← Finset.mul_sum, sum_powersetCard_Icc_sup (k - 1) (by omega) (n - 2),
      show n - 2 + 1 = n - 1 by omega, show k - 1 + 1 = k by omega]
    ring
  have hsum_b :
      ∑ S ∈ (A.filter (fun S ↦ v0 ∉ S)).filter (fun S ↦ v1 ∈ S), f S =
        ∑ S ∈ (A.filter (fun S ↦ v0 ∈ S)).filter (fun S ↦ v1 ∉ S), f S := by
    let revEmb := (TauCeti.pathGraphRevIso n).toEquiv.toEmbedding
    have hrev_apply : ∀ x : Fin n, revEmb x = x.rev := fun x ↦
      TauCeti.pathGraphRevIso_apply x
    have hv0rev : revEmb v1 = v0 := Fin.ext (by
      rw [hrev_apply, Fin.val_rev]
      dsimp [v0, v1]
      omega)
    have hv1rev : revEmb v0 = v1 := Fin.ext (by
      rw [hrev_apply, Fin.val_rev])
    have hrev_idem : ∀ x : Fin n, revEmb (revEmb x) = x := fun x ↦ by
      rw [hrev_apply, hrev_apply, Fin.rev_rev]
    have hrev2 : ∀ S : Finset (Fin n), (S.map revEmb).map revEmb = S := fun S ↦ by
      ext x
      simp only [Finset.mem_map]
      exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hx⟩ ↦ (by rw [← hx, ← hy, hrev_idem] : z = x) ▸ hz,
        fun hx ↦ ⟨revEmb x, ⟨x, hx, rfl⟩, hrev_idem x⟩⟩
    refine Finset.sum_bij (fun S _ ↦ S.map revEmb) ?_
      (fun _ _ _ _ h ↦ Finset.map_injective revEmb h) ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, A, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        at hS ⊢
      refine ⟨⟨by rw [Finset.card_map, hS.1.1], Finset.mem_map.mpr ⟨v1, hS.2, hv0rev⟩⟩, fun h ↦ ?_⟩
      obtain ⟨x, hx, hx1⟩ := Finset.mem_map.mp h
      exact hS.1.2 (revEmb.injective (hx1.trans hv1rev.symm) ▸ hx)
    · intro T hT
      simp only [Finset.mem_filter, A, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
      refine ⟨T.map revEmb, ?_, hrev2 T⟩
      simp only [Finset.mem_filter, A, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨⟨by rw [Finset.card_map, hT.1.1], fun h ↦ ?_⟩,
        Finset.mem_map.mpr ⟨v0, hT.1.2, hv1rev⟩⟩
      obtain ⟨x, hx, hx0⟩ := Finset.mem_map.mp h
      exact hT.2 (revEmb.injective (hx0.trans hv0rev.symm) ▸ hx)
    · intro S _
      dsimp [f]
      rw [Finset.prod_map, steinerDist_iso (TauCeti.pathGraphRevIso n) S]
      congr 1
      exact Finset.prod_congr rfl fun v _ ↦ ((TauCeti.pathGraphRevIso n).degree_eq v).symm
  have hsum_none :
      ∑ S ∈ (A.filter (fun S ↦ v0 ∉ S)).filter (fun S ↦ v1 ∉ S), f S =
        2 ^ k * (k - 1) * (n - 1).choose (k + 1) := by
    have hbij :
        ∑ S ∈ (A.filter (fun S ↦ v0 ∉ S)).filter (fun S ↦ v1 ∉ S), f S =
        ∑ T ∈ (Finset.Icc 1 (n - 2)).powersetCard k,
          2 ^ k * (T.sup id - if h : T.Nonempty then T.min' h else 0) := by
      refine Finset.sum_bij (fun S _ ↦ S.map Fin.valEmbedding) ?_
        (fun _ _ _ _ heq ↦ Finset.map_injective Fin.valEmbedding heq) ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, A, Finset.mem_powersetCard] at hS
        obtain ⟨⟨⟨-, hSk⟩, hv0S⟩, hv1S⟩ := hS
        rw [Finset.mem_powersetCard]
        refine ⟨fun i hi ↦ ?_, by rw [Finset.card_map, hSk]⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
        have hx0 : x.1 ≠ 0 := fun h ↦ hv0S ((Fin.ext h : x = v0) ▸ hx)
        have hx1 : x.1 ≠ n - 1 := fun h ↦ hv1S ((Fin.ext h : x = v1) ▸ hx)
        exact Finset.mem_Icc.mpr ⟨by simp; omega, by simp; omega⟩
      · intro T hT
        obtain ⟨hmap, hcard, hv0T, hv1T⟩ := liftIccFin_props hn hT
        refine ⟨liftIccFin n T, ?_, hmap⟩
        simp only [Finset.mem_filter, A, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨⟨hcard, hv0T⟩, hv1T⟩
      · intro S hS
        simp only [Finset.mem_filter, A, Finset.mem_powersetCard] at hS
        obtain ⟨⟨⟨-, hSk⟩, hv0S⟩, hv1S⟩ := hS
        let T := S.map Fin.valEmbedding
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        have hTne : T.Nonempty := Finset.map_nonempty.mpr hSne
        have hmax : T.sup id = (S.max' hSne : ℕ) := by
          rw [sup_id_eq_max' hTne]
          exact le_antisymm
            (Finset.max'_le T hTne _ fun _ hi ↦ by
              obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
              exact Finset.le_max' S x hx)
            (Finset.le_max' T _ (Finset.mem_map.mpr ⟨_, Finset.max'_mem S hSne, rfl⟩))
        have hmin : T.min' hTne = (S.min' hSne : ℕ) := le_antisymm
          (Finset.min'_le T _ (Finset.mem_map.mpr ⟨_, Finset.min'_mem S hSne, rfl⟩))
          (Finset.le_min' T hTne _ fun _ hi ↦ by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hi
            exact Finset.min'_le S x hx)
        have hprod : ∏ v ∈ S, (SimpleGraph.pathGraph n).degree v = 2 ^ k := by
          trans ∏ _v ∈ S, 2
          · exact Finset.prod_congr rfl fun v hv ↦
              hdeg_of_ne v (fun h ↦ hv0S (h ▸ hv)) (fun h ↦ hv1S (h ▸ hv))
          · rw [Finset.prod_const, hSk]
        dsimp [f]
        rw [hprod, steinerDist_pathGraph hSne, dite_eq_left hTne, hmax, hmin]
    rw [hbij, ← Finset.mul_sum, sum_powersetCard_Icc_span k (n - 2) hk2,
      show n - 2 + 1 = n - 1 by omega]
    ring
  rw [hsum_ab, hsum_b, hsum_a, hsum_none]
  have h2k : 2 * 2 ^ (k - 1) = 2 ^ k := by
    rw [← pow_succ', congrArg (2 ^ ·) (by omega : k - 1 + 1 = k)]
  have hch : (n - 1).choose k + (n - 1).choose (k + 1) = n.choose (k + 1) := by
    have h := Nat.choose_succ_succ' (n - 1) k
    rw [show n - 1 + 1 = n by omega] at h
    exact h.symm
  calc 2 ^ (k - 2) * (n - 1) * (n - 2).choose (k - 2) +
          2 ^ (k - 1) * (k - 1) * (n - 1).choose k +
          (2 ^ (k - 1) * (k - 1) * (n - 1).choose k +
            2 ^ k * (k - 1) * (n - 1).choose (k + 1))
      = 2 ^ (k - 2) * (n - 1) * (n - 2).choose (k - 2) +
          (2 * 2 ^ (k - 1)) * (k - 1) * (n - 1).choose k +
          2 ^ k * (k - 1) * (n - 1).choose (k + 1) := by ring
    _ = 2 ^ (k - 2) * (n - 1) * (n - 2).choose (k - 2) +
          2 ^ k * (k - 1) * ((n - 1).choose k + (n - 1).choose (k + 1)) := by rw [h2k]; ring
    _ = 2 ^ (k - 2) * (n - 1) * (n - 2).choose (k - 2) + 2 ^ k * (k - 1) * n.choose (k + 1) := by
        rw [hch]

/-- Counterexample on $P_3$ with $k = 2$ showing that the boundary term
$2^{k - 2}(n - 1)\binom{n - 2}{k - 2}$ cannot be omitted from $\mathrm{SGut}_k(P_n)$. -/
theorem steinerGutmanIndex_pathGraph_three_two_ne_paper :
    steinerGutmanIndex (SimpleGraph.pathGraph 3) 2 = 6 ∧
      steinerGutmanIndex (SimpleGraph.pathGraph 3) 2 ≠
        2 ^ 2 * (2 - 1) * (3 : ℕ).choose (2 + 1) := by
  have h := steinerGutmanIndex_pathGraph (n := 3) (k := 2) (by decide) (by decide)
  norm_num at h
  exact ⟨h, by omega⟩

/-- Counterexample on $P_3$ with $k = 3$ showing that the boundary term
$2^{k - 2}(n - 1)\binom{n - 2}{k - 2}$ cannot be omitted from $\mathrm{SGut}_k(P_n)$. -/
theorem steinerGutmanIndex_pathGraph_three_three_ne_paper :
    steinerGutmanIndex (SimpleGraph.pathGraph 3) 3 = 4 ∧
      steinerGutmanIndex (SimpleGraph.pathGraph 3) 3 ≠
        2 ^ 3 * (3 - 1) * (3 : ℕ).choose (3 + 1) := by
  have h := steinerGutmanIndex_pathGraph (n := 3) (k := 3) (by decide) (by decide)
  norm_num at h
  exact ⟨h, by omega⟩

end ExactFamilies

end Papers.arxiv_2107_05742

end
