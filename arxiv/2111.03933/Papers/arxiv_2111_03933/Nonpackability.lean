module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, and Alexandra Wesolek, "On Asymptotic Packing
of Geometric Graphs", arXiv:2111.03933, https://arxiv.org/abs/2111.03933. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_03933.ConvexPacking

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Sequences

/-!
# Convex-Nonpackability Conditions and Plane CGG Edge Bound

This module formalizes Section 2 (`sec:notpackable`) of Cranston, Nie, Verstraëte, and Wesolek
(*On Asymptotic Packing of Geometric Graphs*, `arXiv:2111.03933`), together with the `2k - 3`
edge bound for plane convex geometric graphs:

- **Lemma 5 (`lem:notpackability`)**: `exists_weight_of_isConvexPackable` — every convex-packable
  CGG `G` admits a positive edge weighting `f : E(G) → ℝ` satisfying
  `∑_{e ∈ S} f(e) ≥ |S|^2 / (4 e(G))` for all edge subsets `S` and `∑_{e ∈ A} f(e) ≤ 1` for
  all convex edge sets `A`.
- **Proposition 6 (`prop:MaximalConvexSet`)**: `not_isConvexPackable_of_card_sq_gt` — if `G` has
  a convex edge set `A` with `e(G) < |A|^2 / 4`, then `G` is not convex-packable.
- **Proposition 7 (`prop:Theta5`, nonpackability of `Θ₅`)**: `not_isConvexPackable_theta5` —
  the 6-vertex 9-edge plane CGG `Θ₅` is not convex-packable.
- **Plane CGG edge bound**: `cggEdgeCount_le_two_mul_sub_three_of_isPlaneCGG` — every plane
  CGG on `k ≥ 3` vertices has at most `2k - 3` edges.

## Main declarations

- `Papers.arxiv_2111_03933.exists_weight_of_isConvexPackable` (Lemma 5).
- `Papers.arxiv_2111_03933.not_isConvexPackable_of_card_sq_gt` (Proposition 6).
- `Papers.arxiv_2111_03933.not_isConvexPackable_theta5` (Proposition 7, part 2).
- `Papers.arxiv_2111_03933.cggEdgeCount_le_two_mul_sub_three_of_isPlaneCGG`.

## Source correspondence

- Section 2.1 (`lem:notpackability`) and Section 2.2 (`prop:MaximalConvexSet`, `prop:Theta5`) of
  `On_Asymptotic_Packing_of_Geometric_Graphs.tex`
  (`arXiv:2111.03933`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

open Filter Topology

/-! ### Section 2.1: Necessary Condition for Convex-Packability (Lemma 5) -/

section NotPackabilityLemma

/-- In `K_n`, for any length `r`, there are at most `n` edges of cyclic length `r`. -/
private lemma card_filter_edgeCyclicLen_eq_le (n r : ℕ) :
    ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e ↦ edgeCyclicLen e = r)).card ≤ n := by
  classical
  have hsub : ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e ↦ edgeCyclicLen e = r)) ⊆
      Finset.univ.image (fun u : Fin n ↦ s(u, finShift r u)) := by
    intro e he
    rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    rcases he with ⟨_, hlen⟩
    rw [Finset.mem_image]
    induction e using Sym2.ind with
    | _ u v =>
      rw [edgeCyclicLen_mk] at hlen
      rw [cyclicLen_def] at hlen
      rcases min_cases (cwDist u v) (cwDist v u) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin] at hlen
        refine ⟨u, Finset.mem_univ _, ?_⟩
        have hv : finShift r u = v := by rw [← hlen, finShift_cwDist]
        simp [hv]
      · rw [hmin] at hlen
        refine ⟨v, Finset.mem_univ _, ?_⟩
        have hu : finShift r v = u := by rw [← hlen, finShift_cwDist]
        simp [hu, Sym2.eq_swap]
  calc
    ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e ↦ edgeCyclicLen e = r)).card
      ≤ (Finset.univ.image (fun u : Fin n ↦ s(u, finShift r u))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := Fintype.card_fin n

/-- Exact discrete lower bound for the cyclic length sum of any `M`-element edge set in `K_n`:
`2n * ∑_{e ∈ E} ℓ(e) + n^2 ≥ M^2`. -/
private lemma sq_le_two_mul_sum_edgeCyclicLen_add_sq {n : ℕ}
    {E : Finset (Sym2 (Fin n))} (hE : E ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset) :
    E.card ^ 2 ≤ 2 * n * (∑ e ∈ E, edgeCyclicLen e) + n ^ 2 := by
  classical
  set M := E.card
  set q := M / n
  by_cases hn0 : n = 0
  · subst hn0
    have hE0 : E = ∅ := by
      ext e
      induction e using Sym2.ind with
      | _ u _ => exact Fin.elim0 u
    simp [M, hE0]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hlayer : ∀ r ∈ Finset.Icc 1 q,
      M - (r - 1) * n ≤ (E.filter (fun e ↦ r ≤ edgeCyclicLen e)).card := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hlt_le : (E.filter (fun e ↦ edgeCyclicLen e < r)).card ≤ (r - 1) * n := by
      have hdecomp : E.filter (fun e ↦ edgeCyclicLen e < r) ⊆
          (Finset.Icc 1 (r - 1)).biUnion (fun t ↦
            (⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e ↦ edgeCyclicLen e = t)) := by
        intro e he
        rw [Finset.mem_filter] at he
        rw [Finset.mem_biUnion]
        have hpos : 0 < edgeCyclicLen e := by
          have hadj := SimpleGraph.mem_edgeFinset.mp (hE he.1)
          induction e using Sym2.ind with
          | _ u v =>
            change (⊤ : SimpleGraph (Fin n)).Adj u v at hadj
            exact (edgeCyclicLen_pos_iff s(u, v)).mpr hadj.ne
        refine ⟨edgeCyclicLen e, Finset.mem_Icc.mpr ⟨hpos, by omega⟩, ?_⟩
        exact Finset.mem_filter.mpr ⟨hE he.1, rfl⟩
      calc
        (E.filter (fun e ↦ edgeCyclicLen e < r)).card
          ≤ ((Finset.Icc 1 (r - 1)).biUnion
              (fun t ↦ (⊤ : SimpleGraph (Fin n)).edgeFinset.filter
                (fun e ↦ edgeCyclicLen e = t))).card := Finset.card_le_card hdecomp
        _ ≤ ∑ t ∈ Finset.Icc 1 (r - 1),
              ((⊤ : SimpleGraph (Fin n)).edgeFinset.filter (fun e ↦ edgeCyclicLen e = t)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ Finset.Icc 1 (r - 1), n :=
            Finset.sum_le_sum fun _ _ ↦ card_filter_edgeCyclicLen_eq_le n _
        _ = (r - 1) * n := by simp
    have hdisj_f :
        Disjoint (E.filter (fun e ↦ r ≤ edgeCyclicLen e))
          (E.filter (fun e ↦ edgeCyclicLen e < r)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ Nat.not_lt.mpr h1 h2
    have hunion_f :
        E.filter (fun e ↦ r ≤ edgeCyclicLen e) ∪
          E.filter (fun e ↦ edgeCyclicLen e < r) = E := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun he ↦ (le_or_gt r (edgeCyclicLen e)).imp (fun h ↦ ⟨he, h⟩) (fun h ↦ ⟨he, h⟩)⟩
    have hpart : (E.filter (fun e ↦ r ≤ edgeCyclicLen e)).card +
        (E.filter (fun e ↦ edgeCyclicLen e < r)).card = M := by
      rw [← Finset.card_union_of_disjoint hdisj_f, hunion_f]
    omega
  have hsum_ge : ∑ r ∈ Finset.Icc 1 q, (M - (r - 1) * n) ≤ ∑ e ∈ E, edgeCyclicLen e := by
    calc
      ∑ r ∈ Finset.Icc 1 q, (M - (r - 1) * n)
        ≤ ∑ r ∈ Finset.Icc 1 q, (E.filter (fun e ↦ r ≤ edgeCyclicLen e)).card :=
          Finset.sum_le_sum hlayer
      _ = ∑ r ∈ Finset.Icc 1 q, ∑ e ∈ E, (if r ≤ edgeCyclicLen e then 1 else 0) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.card_filter]
      _ = ∑ e ∈ E, ∑ r ∈ Finset.Icc 1 q, (if r ≤ edgeCyclicLen e then 1 else 0) :=
          Finset.sum_comm
      _ ≤ ∑ e ∈ E, edgeCyclicLen e := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hsub : (Finset.Icc 1 q).filter (fun r ↦ r ≤ edgeCyclicLen e) ⊆
              Finset.Icc 1 (edgeCyclicLen e) := by
            intro r hr
            rw [Finset.mem_filter, Finset.mem_Icc] at hr
            exact Finset.mem_Icc.mpr ⟨hr.1.1, hr.2⟩
          rw [← Finset.card_filter]
          calc
            ((Finset.Icc 1 q).filter (fun r ↦ r ≤ edgeCyclicLen e)).card
              ≤ (Finset.Icc 1 (edgeCyclicLen e)).card := Finset.card_le_card hsub
            _ = edgeCyclicLen e := by simp
  have hsub_le : ∀ r ∈ Finset.Icc 1 q, (r - 1) * n ≤ M := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    calc
      (r - 1) * n ≤ q * n := Nat.mul_le_mul_right n (by omega)
      _ ≤ M := Nat.div_mul_le_self M n
  have hsum_arith :
      2 * (∑ r ∈ Finset.Icc 1 q, (M - (r - 1) * n)) + q * (q - 1) * n = 2 * q * M := by
    have h1 : ∑ r ∈ Finset.Icc 1 q, ((M - (r - 1) * n) + (r - 1) * n) =
        ∑ _ ∈ Finset.Icc 1 q, M :=
      Finset.sum_congr rfl fun r hr ↦ Nat.sub_add_cancel (hsub_le r hr)
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
      at h1
    have h2 : 2 * (∑ r ∈ Finset.Icc 1 q, (r - 1)) = q * (q - 1) := by
      induction q with
      | zero => simp
      | succ d ih =>
        have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel, mul_add, ih]
        cases d with
        | zero => simp
        | succ e => simp only [Nat.add_sub_cancel]; ring
    have h3 : ∑ r ∈ Finset.Icc 1 q, (r - 1) * n = (∑ r ∈ Finset.Icc 1 q, (r - 1)) * n :=
      (Finset.sum_mul _ _ _).symm
    rw [h3] at h1
    nlinarith
  have hmod : M = n * q + M % n := (Nat.div_add_mod M n).symm
  have hrem : M % n < n := Nat.mod_lt M hn
  by_cases hq0 : q = 0
  · have hnq0 : n * q = 0 := by simp [hq0]
    have hMn : M ≤ n := by omega
    have hsq_le : M ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hMn 2
    omega
  · have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
    have hsub_q : q * (q - 1) * n + q * n = q ^ 2 * n := by
      cases q with
      | zero => omega
      | succ d => simp; ring
    have h1_nat : n * (2 * ∑ r ∈ Finset.Icc 1 q, (M - (r - 1) * n)) + q ^ 2 * n ^ 2 =
        2 * n * q * M + q * n ^ 2 := by
      have ha1 := congrArg (n * ·) hsum_arith
      have ha2 := congrArg (n * ·) hsub_q
      zify at ha1 ha2 ⊢
      linarith
    have h2_nat : M ^ 2 + q ^ 2 * n ^ 2 ≤ 2 * n * q * M + q * n ^ 2 + n ^ 2 := by
      have hmod_z : (M : ℤ) = (n : ℤ) * (q : ℤ) + ((M % n : ℕ) : ℤ) := by exact_mod_cast hmod
      have hrem_z : ((M % n : ℕ) : ℤ) ≤ (n : ℤ) := by exact_mod_cast hrem.le
      have hrem_nn : (0 : ℤ) ≤ ((M % n : ℕ) : ℤ) := Nat.cast_nonneg _
      have hq1_z : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq1
      have hn_nn : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg _
      zify
      nlinarith [sq_nonneg ((n : ℤ) - ((M % n : ℕ) : ℤ)),
        mul_nonneg (sub_nonneg.mpr hq1_z) (sq_nonneg (n : ℤ))]
    have hmul_le :
        n * (2 * ∑ r ∈ Finset.Icc 1 q, (M - (r - 1) * n)) ≤
          2 * n * (∑ e ∈ E, edgeCyclicLen e) := by
      nlinarith
    omega

private theorem tendsto_finset_sum_real {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ) (l : ι → ℝ)
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (nhds (l i))) :
    Tendsto (fun j ↦ ∑ i ∈ s, u i j) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha' : Tendsto (u a) atTop (nhds (l a)) := hu a (Finset.mem_insert_self a s)
    have hs' : Tendsto (fun j ↦ ∑ i ∈ s, u i j) atTop (nhds (∑ i ∈ s, l i)) :=
      ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using ha'.add hs'

/-- **Lemma 5** (`lem:notpackability`): If a CGG `G` is convex-packable, then there exists a
positive weight function `f : E(G) → ℝ` such that
1. every edge subset `S ⊆ E(G)` satisfies `∑_{e ∈ S} f(e) ≥ |S|^2 / (4 e(G))`, and
2. every convex edge set `A ⊆ E(G)` satisfies `∑_{e ∈ A} f(e) ≤ 1`. -/
theorem exists_weight_of_isConvexPackable {m : ℕ} {G : SimpleGraph (Fin m)}
    (hpack : IsConvexPackable G) :
    ∃ f : Sym2 (Fin m) → ℝ,
      (∀ e ∈ G.edgeSet, 0 < f e) ∧
      (∀ S : Finset (Sym2 (Fin m)), (∀ e ∈ S, e ∈ G.edgeSet) →
        ((S.card : ℝ) ^ 2) / (4 * (cggEdgeCount G : ℝ)) ≤ ∑ e ∈ S, f e) ∧
      (∀ A : Finset (Sym2 (Fin m)), IsConvexEdgeSet G A →
        ∑ e ∈ A, f e ≤ 1) := by
  classical
  rcases hpack with ⟨hG_pos, htend_pack⟩
  have hG_pos_real : (0 : ℝ) < (cggEdgeCount G : ℝ) := Nat.cast_pos.mpr hG_pos
  have hpack_copies : ∀ n : ℕ, ∃ copies : Fin (cggPackingNum G n) → CGGCopy G n,
      Pairwise (fun i j ↦ Disjoint (copies i).edgeFinset (copies j).edgeFinset) :=
    fun n ↦ isCGGPackingSize_cggPackingNum hG_pos n
  let copies : (n : ℕ) → Fin (cggPackingNum G n) → CGGCopy G n :=
    fun n ↦ Classical.choose (hpack_copies n)
  have hcopies_disj : ∀ n : ℕ,
      Pairwise (fun i j ↦ Disjoint (copies n i).edgeFinset (copies n j).edgeFinset) :=
    fun n ↦ Classical.choose_spec (hpack_copies n)
  let fn : ℕ → Sym2 (Fin m) → ℝ := fun n e ↦
    if cggPackingNum G n = 0 then 0
    else (∑ i : Fin (cggPackingNum G n),
      (edgeCyclicLen (Sym2.map (copies n i).emb e) : ℝ)) /
      ((n : ℝ) * (cggPackingNum G n : ℝ))
  have hfn_bounds : ∀ n e, 0 ≤ fn n e ∧ fn n e ≤ 1 / 2 := by
    intro n e
    dsimp only [fn]
    split_ifs with hk0
    · norm_num
    · have hk_pos : (0 : ℝ) < (cggPackingNum G n : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      by_cases hn0 : n = 0
      · subst hn0; simp
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hden_pos : 0 < (n : ℝ) * (cggPackingNum G n : ℝ) := mul_pos hn_pos hk_pos
      refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hden_pos.le, ?_⟩
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]
      have hhalf_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
        have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
        have h2r : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
        linarith
      have hsum_le :
          (∑ i : Fin (cggPackingNum G n),
            (edgeCyclicLen (Sym2.map (copies n i).emb e) : ℝ)) ≤
            (cggPackingNum G n : ℝ) * ((n : ℝ) / 2) := by
        calc
          (∑ i : Fin (cggPackingNum G n),
              (edgeCyclicLen (Sym2.map (copies n i).emb e) : ℝ))
            ≤ ∑ _ : Fin (cggPackingNum G n), ((n / 2 : ℕ) : ℝ) := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                exact_mod_cast edgeCyclicLen_le_half (Sym2.map (copies n i).emb e)
          _ = (cggPackingNum G n : ℝ) * ((n / 2 : ℕ) : ℝ) := by simp
          _ ≤ (cggPackingNum G n : ℝ) * ((n : ℝ) / 2) :=
                mul_le_mul_of_nonneg_left hhalf_le hk_pos.le
      nlinarith
  let x : ℕ → (G.edgeFinset → Set.Icc (0 : ℝ) (1 / 2)) :=
    fun n e ↦ ⟨fn n e.1, hfn_bounds n e.1⟩
  obtain ⟨a, φ, hφ_mono, hφ_lim⟩ := CompactSpace.tendsto_subseq x
  let f : Sym2 (Fin m) → ℝ := fun e ↦ if he : e ∈ G.edgeFinset then (a ⟨e, he⟩).1 else 0
  have hf_lim : ∀ e ∈ G.edgeFinset, Tendsto (fun j ↦ fn (φ j) e) atTop (nhds (f e)) := by
    intro e he
    have hcoord : Tendsto (fun j ↦ x (φ j) ⟨e, he⟩) atTop (nhds (a ⟨e, he⟩)) :=
      tendsto_pi_nhds.mp hφ_lim ⟨e, he⟩
    have hval := continuous_subtype_val.continuousAt.tendsto.comp hcoord
    simp only [f, he, ↓reduceDIte]
    exact hval
  have hnat_top : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro C
    obtain ⟨N, hN⟩ := exists_nat_ge C
    exact eventually_atTop.mpr ⟨N, fun n hn ↦ hN.trans (Nat.cast_le.mpr hn)⟩
  have hk_tendsto :
      Tendsto (fun n : ℕ ↦ ((cggPackingNum G n : ℝ) / ((n : ℝ) ^ 2 / 2)))
        atTop (nhds (1 / (cggEdgeCount G : ℝ))) := by
    have hratio : Tendsto (fun n : ℕ ↦ (((Nat.choose n 2 : ℕ) : ℝ) / ((n : ℝ) ^ 2 / 2)))
        atTop (nhds 1) := by
      have hev : ∀ᶠ n in atTop,
          (((Nat.choose n 2 : ℕ) : ℝ) / ((n : ℝ) ^ 2 / 2)) = 1 - 1 / (n : ℝ) := by
        rw [eventually_atTop]
        refine ⟨2, fun n hn ↦ ?_⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmul : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
          Nat.mul_div_cancel' (Even.two_dvd (Nat.even_mul_pred_self n))
        have hmul_r : (2 : ℝ) * ((n * (n - 1) / 2 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast hmul
        rw [Nat.choose_two_right]
        push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at hmul_r ⊢
        have hdiv_r : ((n * (n - 1) / 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by linarith
        rw [hdiv_r]
        field_simp [hn_pos.ne']
      have hlim_sub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / (n : ℝ)) atTop (nhds 1) := by
        have hzero : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop hnat_top
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
      exact hlim_sub.congr' (hev.mono fun _ h ↦ h.symm)
    have hprod := (htend_pack.div_const (cggEdgeCount G : ℝ)).mul hratio
    have hlim_val : (1 / (cggEdgeCount G : ℝ)) * 1 = 1 / (cggEdgeCount G : ℝ) := mul_one _
    rw [hlim_val] at hprod
    refine hprod.congr' (eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩)
    have hch_pos : (0 : ℝ) < ((Nat.choose n 2 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    push_cast
    field_simp [hG_pos_real.ne', hch_pos.ne']
  have hhalf : ∀ᶠ n in atTop,
      (1 / (2 * (cggEdgeCount G : ℝ))) < (cggPackingNum G n : ℝ) / ((n : ℝ) ^ 2 / 2) := by
    have hlt_lim : (1 / (2 * (cggEdgeCount G : ℝ))) < 1 / (cggEdgeCount G : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    exact hk_tendsto.eventually (eventually_gt_nhds hlt_lim)
  have hk_ev_pos : ∀ᶠ n in atTop, 0 < cggPackingNum G n := by
    filter_upwards [hhalf] with n hn
    by_contra hk0
    simp only [not_lt, Nat.le_zero] at hk0
    rw [hk0] at hn
    simp only [CharP.cast_eq_zero, zero_div] at hn
    linarith [show (0 : ℝ) < 1 / (2 * (cggEdgeCount G : ℝ)) by positivity]
  have hk_top : Tendsto (fun n : ℕ ↦ (cggPackingNum G n : ℝ)) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    have hsq : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2 / 2)) atTop atTop := by
      refine Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) ?_
      exact (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp hnat_top
    have hlarge : ∀ᶠ n : ℕ in atTop,
        max 0 B * (2 * (cggEdgeCount G : ℝ)) < ((n : ℝ) ^ 2 / 2) :=
      (tendsto_atTop.mp hsq (max 0 B * (2 * (cggEdgeCount G : ℝ)) + 1)).mono fun n hn ↦
        by linarith
    filter_upwards [hhalf, hlarge] with n hn1 hn2
    have hn_sq_pos : (0 : ℝ) < (n : ℝ) ^ 2 / 2 := by
      have : 0 ≤ max 0 B * (2 * (cggEdgeCount G : ℝ)) := by positivity
      linarith
    have h1 : ((n : ℝ) ^ 2 / 2) * (1 / (2 * (cggEdgeCount G : ℝ))) < (cggPackingNum G n : ℝ) := by
      rwa [lt_div_iff₀ hn_sq_pos, mul_comm] at hn1
    have h2 : max 0 B < ((n : ℝ) ^ 2 / 2) * (1 / (2 * (cggEdgeCount G : ℝ))) := by
      rw [mul_one_div, lt_div_iff₀ (by positivity)]
      exact hn2
    exact le_trans (le_max_right 0 B) (le_of_lt (lt_trans h2 h1))
  have hlower_bound :
      ∀ S : Finset (Sym2 (Fin m)), (∀ e ∈ S, e ∈ G.edgeSet) →
        ((S.card : ℝ) ^ 2) / (4 * (cggEdgeCount G : ℝ)) ≤ ∑ e ∈ S, f e := by
    intro S hS
    have hS_sub : S ⊆ G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hS e he)
    have hlim_sum : Tendsto (fun j ↦ ∑ e ∈ S, fn (φ j) e) atTop (nhds (∑ e ∈ S, f e)) :=
      tendsto_finset_sum_real S (fun e j ↦ fn (φ j) e) f fun e he ↦ hf_lim e (hS_sub he)
    have hlower : ∀ᶠ j in atTop,
        ((cggPackingNum G (φ j) : ℝ) / ((φ j : ℝ) ^ 2 / 2)) * ((S.card : ℝ) ^ 2 / 4) -
          1 / (2 * (cggPackingNum G (φ j) : ℝ)) ≤ ∑ e ∈ S, fn (φ j) e := by
      have hev_k := hφ_mono.tendsto_atTop.eventually hk_ev_pos
      have hev_n := hφ_mono.tendsto_atTop.eventually (eventually_gt_atTop 0)
      filter_upwards [hev_k, hev_n] with j hk_pos hn_pos
      set n := φ j
      set k := cggPackingNum G n
      have hk0' : cggPackingNum G n ≠ 0 := Nat.ne_of_gt hk_pos
      have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      let imgEdge : Fin k × S → Sym2 (Fin n) := fun p ↦ Sym2.map (copies n p.1).emb p.2.1
      have himg_inj : Function.Injective imgEdge := by
        rintro ⟨i₁, ⟨e₁, he₁⟩⟩ ⟨i₂, ⟨e₂, he₂⟩⟩ hmap
        dsimp only [imgEdge] at hmap
        have hmem₁ : Sym2.map (copies n i₁).emb e₁ ∈ (copies n i₁).edgeFinset :=
          Finset.mem_image.mpr ⟨e₁, hS_sub he₁, rfl⟩
        have hmem₂ : Sym2.map (copies n i₂).emb e₂ ∈ (copies n i₂).edgeFinset :=
          Finset.mem_image.mpr ⟨e₂, hS_sub he₂, rfl⟩
        have hi : i₁ = i₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (hcopies_disj n hne) hmem₁ (hmap ▸ hmem₂)
        subst hi
        have heq : e₁ = e₂ := Sym2.map.injective (copies n i₁).emb.injective hmap
        subst heq
        rfl
      let E_S : Finset (Sym2 (Fin n)) := Finset.univ.image imgEdge
      have hE_card : E_S.card = k * S.card := by
        rw [Finset.card_image_of_injective _ himg_inj, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_coe]
      have hE_sub : E_S ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
        intro edge hedge
        rcases Finset.mem_image.mp hedge with ⟨⟨i, ⟨e, he⟩⟩, _, rfl⟩
        rw [SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ u v =>
          exact (copies n i).not_isDiag_of_mem_edgeFinset
            (Finset.mem_image.mpr ⟨s(u, v), hS_sub he, rfl⟩)
      have hsum_len :
          ∑ e ∈ E_S, edgeCyclicLen e =
            ∑ e ∈ S, ∑ i : Fin k, edgeCyclicLen (Sym2.map (copies n i).emb e) := by
        rw [Finset.sum_image (fun x _ y _ h ↦ himg_inj h), Fintype.sum_prod_type_right]
        exact Finset.sum_coe_sort S fun e ↦
          ∑ i : Fin k, edgeCyclicLen (Sym2.map (copies n i).emb e)
      have hdisc := sq_le_two_mul_sum_edgeCyclicLen_add_sq hE_sub
      rw [hE_card, hsum_len] at hdisc
      set tot : ℝ :=
        ∑ e ∈ S, ∑ i : Fin k, (edgeCyclicLen (Sym2.map (copies n i).emb e) : ℝ)
      have hdisc_r :
          ((k : ℝ) * (S.card : ℝ)) ^ 2 ≤ 2 * (n : ℝ) * tot + (n : ℝ) ^ 2 := by
        dsimp only [tot]
        exact_mod_cast hdisc
      have hfn_eq : ∀ e : Sym2 (Fin m),
          fn n e =
            (∑ i : Fin k, (edgeCyclicLen (Sym2.map (copies n i).emb e) : ℝ)) *
              ((n : ℝ) * (k : ℝ))⁻¹ := by
        intro e
        dsimp only [fn]
        simp only [hk0', ↓reduceIte, div_eq_mul_inv, k]
      have hsum_fn : ∑ e ∈ S, fn n e = tot / ((n : ℝ) * (k : ℝ)) := by
        rw [Finset.sum_congr rfl (fun e _ ↦ hfn_eq e), ← Finset.sum_mul, ← div_eq_mul_inv]
      rw [hsum_fn]
      have h_alg :
          ((k : ℝ) / ((n : ℝ) ^ 2 / 2)) * ((S.card : ℝ) ^ 2 / 4) - 1 / (2 * (k : ℝ)) =
            (((k : ℝ) * (S.card : ℝ)) ^ 2 - (n : ℝ) ^ 2) / (2 * (n : ℝ) * ((n : ℝ) * (k : ℝ))) := by
        field_simp [hn_r.ne', hk_r.ne']
        ring
      rw [h_alg, div_le_div_iff₀ (by positivity) (by positivity)]
      have hlhs_eq :
          (((k : ℝ) * (S.card : ℝ)) ^ 2 - (n : ℝ) ^ 2) * ((n : ℝ) * (k : ℝ)) =
            (((k : ℝ) * (S.card : ℝ)) ^ 2 - (n : ℝ) ^ 2) * (k : ℝ) * (n : ℝ) := by
        ring
      have hrhs_eq :
          tot * (2 * (n : ℝ) * ((n : ℝ) * (k : ℝ))) =
            (2 * (n : ℝ) * tot) * (k : ℝ) * (n : ℝ) := by
        ring
      have hmid :
          (((k : ℝ) * (S.card : ℝ)) ^ 2 - (n : ℝ) ^ 2) * (k : ℝ) ≤
            (2 * (n : ℝ) * tot) * (k : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hk_r.le
        linarith
      rw [hlhs_eq, hrhs_eq]
      exact mul_le_mul_of_nonneg_right hmid hn_r.le
    have hlim_rhs :
        Tendsto
          (fun j ↦ ((cggPackingNum G (φ j) : ℝ) / ((φ j : ℝ) ^ 2 / 2)) * ((S.card : ℝ) ^ 2 / 4) -
            1 / (2 * (cggPackingNum G (φ j) : ℝ)))
          atTop (nhds (((S.card : ℝ) ^ 2) / (4 * (cggEdgeCount G : ℝ)))) := by
      have h1 := (hk_tendsto.comp hφ_mono.tendsto_atTop).mul_const ((S.card : ℝ) ^ 2 / 4)
      have h2 : Tendsto (fun j ↦ 1 / (2 * (cggPackingNum G (φ j) : ℝ))) atTop (nhds 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
          (hk_top.comp hφ_mono.tendsto_atTop)
      have h3 := h1.sub h2
      have hval :
          (1 / (cggEdgeCount G : ℝ)) * ((S.card : ℝ) ^ 2 / 4) - 0 =
            ((S.card : ℝ) ^ 2) / (4 * (cggEdgeCount G : ℝ)) := by
        ring
      rwa [hval] at h3
    exact le_of_tendsto_of_tendsto hlim_rhs hlim_sum hlower
  refine ⟨f, ?_, hlower_bound, ?_⟩
  · intro e he
    have h1 := hlower_bound {e} (fun e' he' ↦ by rwa [Finset.mem_singleton.mp he'])
    simp only [Finset.card_singleton, Nat.cast_one, one_pow, Finset.sum_singleton] at h1
    have hpos : (0 : ℝ) < 1 / (4 * (cggEdgeCount G : ℝ)) := by positivity
    exact lt_of_lt_of_le hpos h1
  · intro A hA
    have hA_sub : A ⊆ G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hA.1 e he)
    have hlim_sum : Tendsto (fun j ↦ ∑ e ∈ A, fn (φ j) e) atTop (nhds (∑ e ∈ A, f e)) :=
      tendsto_finset_sum_real A (fun e j ↦ fn (φ j) e) f fun e he ↦ hf_lim e (hA_sub he)
    have hupper : ∀ᶠ j in atTop, ∑ e ∈ A, fn (φ j) e ≤ 1 := by
      have hev_k := hφ_mono.tendsto_atTop.eventually hk_ev_pos
      have hev_n := hφ_mono.tendsto_atTop.eventually (eventually_gt_atTop 0)
      filter_upwards [hev_k, hev_n] with j hk_pos hn_pos
      set n := φ j
      set k := cggPackingNum G n
      have hk0' : cggPackingNum G n ≠ 0 := Nat.ne_of_gt hk_pos
      have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hfn_eq : ∀ e : Sym2 (Fin m),
          fn n e =
            (∑ i : Fin k, (edgeCyclicLen (Sym2.map (copies n i).emb e) : ℝ)) *
              ((n : ℝ) * (k : ℝ))⁻¹ := by
        intro e
        dsimp only [fn]
        simp only [hk0', ↓reduceIte, div_eq_mul_inv, k]
      have hsum_fn :
          ∑ e ∈ A, fn n e =
            (∑ e ∈ A, ∑ i : Fin k, (edgeCyclicLen (Sym2.map (copies n i).emb e) : ℝ)) /
              ((n : ℝ) * (k : ℝ)) := by
        rw [Finset.sum_congr rfl (fun e _ ↦ hfn_eq e), ← Finset.sum_mul, ← div_eq_mul_inv]
      rw [hsum_fn, div_le_one (by positivity), Finset.sum_comm]
      calc
        ∑ i : Fin k, ∑ e ∈ A, (edgeCyclicLen (Sym2.map (copies n i).emb e) : ℝ)
          ≤ ∑ _ : Fin k, (n : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact_mod_cast sum_edgeCyclicLen_le_of_isConvexEdgeSet hA (copies n i)
        _ = (k : ℝ) * (n : ℝ) := by simp
        _ = (n : ℝ) * (k : ℝ) := mul_comm _ _
    exact le_of_tendsto hlim_sum hupper

end NotPackabilityLemma

/-! ### Section 2.2: Applications of Lemma 5 (Propositions 6 and 7) -/

section NotPackabilityApps

/-- **Proposition 6** (`prop:MaximalConvexSet`): Let `G` be a CGG and `A` be a convex set of edges
of `G`. If `e(G) < |A|^2 / 4` (equivalently `4 * e(G) < |A|^2`), then `G` is not
convex-packable. -/
theorem not_isConvexPackable_of_card_sq_gt {m : ℕ} {G : SimpleGraph (Fin m)}
    {A : Finset (Sym2 (Fin m))} (hA : IsConvexEdgeSet G A)
    (hlt : 4 * cggEdgeCount G < A.card ^ 2) :
    ¬ IsConvexPackable G := by
  intro hpack
  obtain ⟨f, _, hlower, hupper⟩ := exists_weight_of_isConvexPackable hpack
  have h1 : ((A.card : ℝ) ^ 2) / (4 * (cggEdgeCount G : ℝ)) ≤ ∑ e ∈ A, f e :=
    hlower A hA.1
  have h2 : ∑ e ∈ A, f e ≤ 1 := hupper A hA
  have hG_pos : (0 : ℝ) < 4 * (cggEdgeCount G : ℝ) := by
    have : 0 < cggEdgeCount G := hpack.1
    positivity
  have h3 : (A.card : ℝ) ^ 2 ≤ 4 * (cggEdgeCount G : ℝ) :=
    (div_le_one hG_pos).mp (h1.trans h2)
  have h4 : A.card ^ 2 ≤ 4 * cggEdgeCount G := by exact_mod_cast h3
  omega

/-- **Proposition 7 (`prop:Theta5`, part 2)**: `Θ₅` is not convex-packable. -/
theorem not_isConvexPackable_theta5 : ¬ IsConvexPackable theta5 := by
  classical
  intro hpack
  obtain ⟨f, _, hlower, hupper⟩ := exists_weight_of_isConvexPackable hpack
  let A₁ : Finset (Sym2 (Fin 6)) := (convexCycle 6).edgeFinset
  let A₂ : Finset (Sym2 (Fin 6)) := theta5Chords
  have hA₁ : IsConvexEdgeSet theta5 A₁ := isConvexEdgeSet_theta5_outer
  have hA₂ : IsConvexEdgeSet theta5 A₂ := isConvexEdgeSet_theta5Chords
  have hdisj : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [SimpleGraph.mem_edgeFinset] at he₁
    have h1 : edgeCyclicLen e = 1 := by
      induction e using Sym2.ind with
      | _ u v => exact he₁.2.2
    have hne : edgeCyclicLen e ≠ 1 := by
      simp only [A₂, theta5Chords_def, Finset.mem_insert, Finset.mem_singleton] at he₂
      rcases he₂ with rfl | rfl | rfl <;> decide
    exact hne h1
  have hunion_sub : ∀ e ∈ A₁ ∪ A₂, e ∈ theta5.edgeSet := by
    intro e he
    rcases Finset.mem_union.mp he with he₁ | he₂
    · exact hA₁.1 e he₁
    · exact hA₂.1 e he₂
  have hunion_card : (A₁ ∪ A₂).card = 9 := by
    rw [Finset.card_union_of_disjoint hdisj]
    have hc₁ : A₁.card = 6 := cggEdgeCount_convexCycle (by omega)
    have hc₂ : A₂.card = 3 := by decide
    omega
  have hsum_union : ∑ e ∈ A₁ ∪ A₂, f e = ∑ e ∈ A₁, f e + ∑ e ∈ A₂, f e :=
    Finset.sum_union hdisj
  have hlo : (9 : ℝ) / 4 ≤ ∑ e ∈ A₁ ∪ A₂, f e := by
    have h := hlower (A₁ ∪ A₂) hunion_sub
    rw [hunion_card, cggEdgeCount_theta5] at h
    norm_num at h ⊢
    exact h
  have hhi₁ : ∑ e ∈ A₁, f e ≤ 1 := hupper A₁ hA₁
  have hhi₂ : ∑ e ∈ A₂, f e ≤ 1 := hupper A₂ hA₂
  linarith

/-- Any plane CGG on `k ≥ 3` vertices has at most `2k - 3` edges. -/
theorem cggEdgeCount_le_two_mul_sub_three_of_isPlaneCGG :
    ∀ {k : ℕ}, 3 ≤ k → ∀ {G : SimpleGraph (Fin k)}, IsPlaneCGG G →
      cggEdgeCount G ≤ 2 * k - 3 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk G hplane
    classical
    by_cases hchord : ∃ u v : Fin k, G.Adj u v ∧ ¬ IsExtremalPair u v
    · rcases hchord with ⟨u, v, huv, hnot_ext⟩
      have huv_ne : u ≠ v := huv.ne
      have hsum_ab := cwDist_add_cwDist_eq huv_ne
      have ha_ge : 2 ≤ cwDist u v := by
        have hpos : 0 < cwDist u v := cwDist_pos_iff.mpr huv_ne
        have hne1 : cwDist u v ≠ 1 := by
          intro h1
          apply hnot_ext
          rw [IsExtremalPair_def, cyclicLen_def]
          rw [Nat.min_def]
          split_ifs <;> omega
        omega
      have hb_ge : 2 ≤ cwDist v u := by
        have hpos : 0 < cwDist v u := cwDist_pos_iff.mpr huv_ne.symm
        have hne1 : cwDist v u ≠ 1 := by
          intro h1
          apply hnot_ext
          rw [IsExtremalPair_def, cyclicLen_def]
          rw [Nat.min_def]
          split_ifs <;> omega
        omega
      set a := cwDist u v
      set b := cwDist v u
      let emb₁ : Fin (a + 1) ↪ Fin k :=
        ⟨fun t ↦ finShift t.val u, fun t₁ t₂ h ↦ by
          have hd := congrArg (cwDist u) h
          rw [cwDist_finShift_right, cwDist_finShift_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hd
          exact Fin.ext hd⟩
      let emb₂ : Fin (b + 1) ↪ Fin k :=
        ⟨fun t ↦ finShift t.val v, fun t₁ t₂ h ↦ by
          have hd := congrArg (cwDist v) h
          rw [cwDist_finShift_right, cwDist_finShift_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hd
          exact Fin.ext hd⟩
      have hmono₁ : IsCyclicCw (fun t : Fin (a + 1) ↦ (⟨t.val, by omega⟩ : Fin k)) :=
        StrictMono.isCyclicCw (fun _ _ h ↦ h)
      have hmono₂ : IsCyclicCw (fun t : Fin (b + 1) ↦ (⟨t.val, by omega⟩ : Fin k)) :=
        StrictMono.isCyclicCw (fun _ _ h ↦ h)
      have hemb₁_eq : (emb₁ : Fin (a + 1) → Fin k) =
          finShift u.val ∘ (fun t : Fin (a + 1) ↦ (⟨t.val, by omega⟩ : Fin k)) := by
        funext t
        ext
        simp [emb₁, finShift_def, Nat.add_comm]
      have hemb₂_eq : (emb₂ : Fin (b + 1) → Fin k) =
          finShift v.val ∘ (fun t : Fin (b + 1) ↦ (⟨t.val, by omega⟩ : Fin k)) := by
        funext t
        ext
        simp [emb₂, finShift_def, Nat.add_comm]
      have hemb₁_cw : IsCyclicCw emb₁ := by
        rw [hemb₁_eq]
        exact hmono₁.finShift_comp u.val
      have hemb₂_cw : IsCyclicCw emb₂ := by
        rw [hemb₂_eq]
        exact hmono₂.finShift_comp v.val
      let G₁ : SimpleGraph (Fin (a + 1)) := G.comap emb₁
      let G₂ : SimpleGraph (Fin (b + 1)) := G.comap emb₂
      have hplane₁ : IsPlaneCGG G₁ := by
        intro x₁ y₁ x₂ y₂ h1 h2 hc
        rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hplane h1 h2 (Or.inl ⟨hemb₁_cw.2 _ _ _ ha, hemb₁_cw.2 _ _ _ hb⟩)
        · exact hplane h1 h2 (Or.inr ⟨hemb₁_cw.2 _ _ _ ha, hemb₁_cw.2 _ _ _ hb⟩)
      have hplane₂ : IsPlaneCGG G₂ := by
        intro x₁ y₁ x₂ y₂ h1 h2 hc
        rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact hplane h1 h2 (Or.inl ⟨hemb₂_cw.2 _ _ _ ha, hemb₂_cw.2 _ _ _ hb⟩)
        · exact hplane h1 h2 (Or.inr ⟨hemb₂_cw.2 _ _ _ ha, hemb₂_cw.2 _ _ _ hb⟩)
      have hih₁ : cggEdgeCount G₁ ≤ 2 * (a + 1) - 3 :=
        ih (a + 1) (by omega) (by omega) hplane₁
      have hih₂ : cggEdgeCount G₂ ≤ 2 * (b + 1) - 3 :=
        ih (b + 1) (by omega) (by omega) hplane₂
      have hcov_all : G.edgeFinset ⊆
          G₁.edgeFinset.image (Sym2.map emb₁) ∪ G₂.edgeFinset.image (Sym2.map emb₂) := by
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ x y =>
          have hdx_le : cwDist u x ≤ a ∨ cwDist v x ≤ b := by
            by_cases hxu : x = u
            · subst hxu; left; simp
            by_cases hxv : x = v
            · subst hxv; right; simp
            have h1 := cwDist_add_cwDist_eq huv_ne
            have h2 := cwDist_add_cwDist_eq hxu
            by_cases hle : cwDist u x ≤ a
            · exact Or.inl hle
            · right
              have hadd := cwDist_add_cwDist_of_le (show a ≤ cwDist u x by omega)
              omega
          have hdy_le : cwDist u y ≤ a ∨ cwDist v y ≤ b := by
            by_cases hyu : y = u
            · subst hyu; left; simp
            by_cases hyv : y = v
            · subst hyv; right; simp
            have h1 := cwDist_add_cwDist_eq huv_ne
            have h2 := cwDist_add_cwDist_eq hyu
            by_cases hle : cwDist u y ≤ a
            · exact Or.inl hle
            · right
              have hadd := cwDist_add_cwDist_of_le (show a ≤ cwDist u y by omega)
              omega
          have hmem₁ : ∀ z : Fin k, cwDist u z ≤ a → ∃ t : Fin (a + 1), emb₁ t = z := by
            intro z hz
            exact ⟨⟨cwDist u z, by omega⟩, finShift_cwDist u z⟩
          have hmem₂ : ∀ z : Fin k, cwDist v z ≤ b → ∃ t : Fin (b + 1), emb₂ t = z := by
            intro z hz
            exact ⟨⟨cwDist v z, by omega⟩, finShift_cwDist v z⟩
          rcases hdx_le with hx1 | hx2 <;> rcases hdy_le with hy1 | hy2
          · obtain ⟨tx, rfl⟩ := hmem₁ x hx1
            obtain ⟨ty, rfl⟩ := hmem₁ y hy1
            exact Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨s(tx, ty), SimpleGraph.mem_edgeFinset.mpr he, rfl⟩)
          · by_cases hxu : x = u
            · obtain ⟨tx, htx⟩ := hmem₂ u (by simp [b])
              obtain ⟨ty, hty⟩ := hmem₂ y hy2
              refine Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨s(tx, ty), SimpleGraph.mem_edgeFinset.mpr ?_,
                  by simp [htx, hty, hxu]⟩)
              change G.Adj (emb₂ tx) (emb₂ ty)
              rw [htx, hty, ← hxu]
              exact he
            by_cases hxv : x = v
            · obtain ⟨tx, htx⟩ := hmem₂ v (by simp)
              obtain ⟨ty, hty⟩ := hmem₂ y hy2
              refine Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨s(tx, ty), SimpleGraph.mem_edgeFinset.mpr ?_,
                  by simp [htx, hty, hxv]⟩)
              change G.Adj (emb₂ tx) (emb₂ ty)
              rw [htx, hty, ← hxv]
              exact he
            by_cases hyu : y = u
            · obtain ⟨tx, htx⟩ := hmem₁ x hx1
              obtain ⟨ty, hty⟩ := hmem₁ u (by simp)
              refine Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨s(tx, ty), SimpleGraph.mem_edgeFinset.mpr ?_,
                  by simp [htx, hty, hyu]⟩)
              change G.Adj (emb₁ tx) (emb₁ ty)
              rw [htx, hty, ← hyu]
              exact he
            by_cases hyv : y = v
            · obtain ⟨tx, htx⟩ := hmem₁ x hx1
              obtain ⟨ty, hty⟩ := hmem₁ v (by simp [a])
              refine Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨s(tx, ty), SimpleGraph.mem_edgeFinset.mpr ?_,
                  by simp [htx, hty, hyv]⟩)
              change G.Adj (emb₁ tx) (emb₁ ty)
              rw [htx, hty, ← hyv]
              exact he
            exfalso
            have hx_open : InOpenCwArc u v x :=
              ⟨cwDist_pos_iff.mpr (Ne.symm hxu), by
                by_contra hge
                have heq : cwDist u x = a := by omega
                exact hxv (by rw [← finShift_cwDist u x, heq, finShift_cwDist u v])⟩
            have hy_open : InOpenCwArc v u y :=
              ⟨cwDist_pos_iff.mpr (Ne.symm hyv), by
                by_contra hge
                have heq : cwDist v y = b := by omega
                exact hyu (by rw [← finShift_cwDist v y, heq, finShift_cwDist v u])⟩
            exact hplane huv he (Or.inl ⟨hx_open, hy_open⟩)
          · by_cases hyu : y = u
            · obtain ⟨tx, htx⟩ := hmem₂ x hx2
              obtain ⟨ty, hty⟩ := hmem₂ u (by simp [b])
              refine Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨s(tx, ty), SimpleGraph.mem_edgeFinset.mpr ?_,
                  by simp [htx, hty, hyu]⟩)
              change G.Adj (emb₂ tx) (emb₂ ty)
              rw [htx, hty, ← hyu]
              exact he
            by_cases hyv : y = v
            · obtain ⟨tx, htx⟩ := hmem₂ x hx2
              obtain ⟨ty, hty⟩ := hmem₂ v (by simp)
              refine Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨s(tx, ty), SimpleGraph.mem_edgeFinset.mpr ?_,
                  by simp [htx, hty, hyv]⟩)
              change G.Adj (emb₂ tx) (emb₂ ty)
              rw [htx, hty, ← hyv]
              exact he
            by_cases hxu : x = u
            · obtain ⟨tx, htx⟩ := hmem₁ u (by simp)
              obtain ⟨ty, hty⟩ := hmem₁ y hy1
              refine Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨s(tx, ty), SimpleGraph.mem_edgeFinset.mpr ?_,
                  by simp [htx, hty, hxu]⟩)
              change G.Adj (emb₁ tx) (emb₁ ty)
              rw [htx, hty, ← hxu]
              exact he
            by_cases hxv : x = v
            · obtain ⟨tx, htx⟩ := hmem₁ v (by simp [a])
              obtain ⟨ty, hty⟩ := hmem₁ y hy1
              refine Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨s(tx, ty), SimpleGraph.mem_edgeFinset.mpr ?_,
                  by simp [htx, hty, hxv]⟩)
              change G.Adj (emb₁ tx) (emb₁ ty)
              rw [htx, hty, ← hxv]
              exact he
            exfalso
            have hy_open : InOpenCwArc u v y :=
              ⟨cwDist_pos_iff.mpr (Ne.symm hyu), by
                by_contra hge
                have heq : cwDist u y = a := by omega
                exact hyv (by rw [← finShift_cwDist u y, heq, finShift_cwDist u v])⟩
            have hx_open : InOpenCwArc v u x :=
              ⟨cwDist_pos_iff.mpr (Ne.symm hxv), by
                by_contra hge
                have heq : cwDist v x = b := by omega
                exact hxu (by rw [← finShift_cwDist v x, heq, finShift_cwDist v u])⟩
            exact hplane huv he.symm (Or.inl ⟨hy_open, hx_open⟩)
          · obtain ⟨tx, rfl⟩ := hmem₂ x hx2
            obtain ⟨ty, rfl⟩ := hmem₂ y hy2
            exact Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨s(tx, ty), SimpleGraph.mem_edgeFinset.mpr he, rfl⟩)
      have huv_in_inter :
          s(u, v) ∈ G₁.edgeFinset.image (Sym2.map emb₁) ∩ G₂.edgeFinset.image (Sym2.map emb₂) := by
        rw [Finset.mem_inter]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_image]
          refine ⟨s(⟨0, by omega⟩, ⟨a, by omega⟩), ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset]
            change G.Adj (finShift 0 u) (finShift a u)
            rwa [finShift_zero, finShift_cwDist]
          · have h0 : emb₁ ⟨0, by omega⟩ = u := finShift_zero u
            have ha : emb₁ ⟨a, by omega⟩ = v := finShift_cwDist u v
            change s(emb₁ ⟨0, by omega⟩, emb₁ ⟨a, by omega⟩) = s(u, v)
            rw [h0, ha]
        · rw [Finset.mem_image]
          refine ⟨s(⟨0, by omega⟩, ⟨b, by omega⟩), ?_, ?_⟩
          · rw [SimpleGraph.mem_edgeFinset]
            change G.Adj (finShift 0 v) (finShift b v)
            rw [finShift_zero, finShift_cwDist]
            exact huv.symm
          · have h0 : emb₂ ⟨0, by omega⟩ = v := finShift_zero v
            have hb : emb₂ ⟨b, by omega⟩ = u := finShift_cwDist v u
            change s(emb₂ ⟨0, by omega⟩, emb₂ ⟨b, by omega⟩) = s(u, v)
            rw [h0, hb, Sym2.eq_swap]
      have hcard_union :
          (G₁.edgeFinset.image (Sym2.map emb₁) ∪ G₂.edgeFinset.image (Sym2.map emb₂)).card + 1 ≤
            cggEdgeCount G₁ + cggEdgeCount G₂ := by
        have hiu := Finset.card_union_add_card_inter
          (G₁.edgeFinset.image (Sym2.map emb₁)) (G₂.edgeFinset.image (Sym2.map emb₂))
        have hpos_inter :
            1 ≤ (G₁.edgeFinset.image (Sym2.map emb₁) ∩
              G₂.edgeFinset.image (Sym2.map emb₂)).card :=
          Finset.one_le_card.mpr ⟨s(u, v), huv_in_inter⟩
        have hc1 : (G₁.edgeFinset.image (Sym2.map emb₁)).card = cggEdgeCount G₁ :=
          Finset.card_image_of_injective _ (Sym2.map.injective emb₁.injective)
        have hc2 : (G₂.edgeFinset.image (Sym2.map emb₂)).card = cggEdgeCount G₂ :=
          Finset.card_image_of_injective _ (Sym2.map.injective emb₂.injective)
        omega
      have hle_union : cggEdgeCount G ≤
          (G₁.edgeFinset.image (Sym2.map emb₁) ∪ G₂.edgeFinset.image (Sym2.map emb₂)).card :=
        Finset.card_le_card hcov_all
      omega
    · push Not at hchord
      have hle_cyc : G ≤ convexCycle k := by
        intro u v huv
        exact ⟨hk, huv.ne, hchord u v huv⟩
      calc
        cggEdgeCount G ≤ cggEdgeCount (convexCycle k) :=
          Finset.card_le_card (SimpleGraph.edgeFinset_mono hle_cyc)
        _ = k := cggEdgeCount_convexCycle hk
        _ ≤ 2 * k - 3 := by omega

end NotPackabilityApps

end Papers.arxiv_2111_03933
