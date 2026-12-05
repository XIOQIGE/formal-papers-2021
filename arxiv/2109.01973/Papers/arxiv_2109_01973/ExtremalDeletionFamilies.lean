module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li and Yuejian Peng,
   "Sufficient spectral conditions for graphs being k-edge-Hamiltonian or k-Hamiltonian",
   arXiv:2109.01973 (https://arxiv.org/abs/2109.01973; final revised version 2021-12-20;
   published in Linear and Multilinear Algebra 71 (13) (2023), 2093-2113,
   DOI: 10.1080/03081087.2022.2093321). Original paper copyright (c) 2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied.
   See README.md. -/


public import PaperLib.Combinatorics.ExtremalGraphTheory.HamiltonianExtremal
public import Papers.arxiv_2109_01973.ExtremalFamilies
public import Papers.arxiv_2109_01973.HamiltonianClosure
public import Papers.arxiv_2109_01973.SignlessOperations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Extremal Edge-Deletion Families: Signless Laplacian Lower Bounds and Non-Hamiltonicity

This module formalizes Lemma 4.1 and its sharp boundary behavior from Yongtao Li
and Yuejian Peng, *Sufficient spectral conditions for graphs being $k$-edge-Hamiltonian or
$k$-Hamiltonian* (`arXiv:2109.01973`, final revised version 2021-12-20), proved under standard
Lean axioms inside `namespace Papers.arxiv_2109_01973`.

## Main declarations

* `two_mul_sub_one_le_signlessLapSpectralRadius_of_isInHFamily1` and
  `two_mul_sub_one_le_signlessLapSpectralRadius_of_isInLFamily1`:
  $q(G) \ge 2(n - \delta + k - 1)$ on $\mathcal{H}_{n,k,\delta}^{(1)}$ and
  $\mathcal{L}_{n,k,\delta}^{(1)}$ (Lemma 4.1).
* `not_isKHamiltonian_of_isInHFamily1`, `not_isKHamiltonian_of_isInLFamily1`,
  `not_isKEdgeHamiltonian_of_isInHFamily1`, and `not_isKEdgeHamiltonian_zero_of_isInLFamily1`:
  non-$k$-Hamiltonicity on $\mathcal{H}_{n,k,\delta}^{(1)} \cup \mathcal{L}_{n,k,\delta}^{(1)}$,
  non-$k$-edge-Hamiltonicity on $\mathcal{H}_{n,k,\delta}^{(1)}$, and non-$0$-edge-Hamiltonicity on
  $\mathcal{L}_{n,0,\delta}^{(1)}$ (Lemma 4.1).
* `not_isKEdgeHamiltonian_LGraph_deleteEdges_of_induce_hasHamiltonianPath` and
  `not_isKEdgeHamiltonian_LGraph_deleteEdges_of_forall_notMem_lPartY`:
  sharp $k \ge 1$ repair of Lemma 4.1 on $\mathcal{L}_{n,k,\delta}^{(1)}$ showing that
  `LGraph n k δ` minus core edges is not $k$-edge-Hamiltonian whenever the induced subgraph on
  `lPartY n k δ` retains a Hamiltonian path (in particular whenever no edge inside `lPartY n k δ`
  is deleted).
* `exists_isInLFamily1_and_isKEdgeHamiltonian` and
  `exists_isInLFamily1_and_not_isKEdgeHamiltonian`:
  counterexample $G_6 = L_{6,1,3} \setminus \{e_Y\} \in \mathcal{L}_{6,1,3}^{(1)}$ and companion
  non-$1$-edge-Hamiltonian witness $L_{6,1,3} \setminus \{e_{YZ}\} \in \mathcal{L}_{6,1,3}^{(1)}$.

## Source correspondence

Corresponds to `Final-Revised-Li-Peng-k-Hamiltonian-2021-12-20.tex`
(`arXiv:2109.01973`, Section 4 Lemma 4.1 `\label{lem31}`).

## Formalization Notes

See `README.md#formalization-notes`: Lemma 4.1 asserts that every graph in
$\mathcal{L}_{n,k,\delta}^{(1)}$ is not $k$-edge-Hamiltonian, which fails for $k \ge 1$ when an
edge inside $Y = K_{k+1}$ is deleted (`exists_isInLFamily1_and_isKEdgeHamiltonian`), whereas
non-$k$-edge-Hamiltonicity holds whenever the induced subgraph on $Y$ retains a Hamiltonian path
(`not_isKEdgeHamiltonian_LGraph_deleteEdges_of_induce_hasHamiltonianPath`).
-/

@[expose] public section

namespace Papers.arxiv_2109_01973

open Finset Function SimpleGraph
open scoped Matrix

/-! ### 3. Lemma 4.1 and Erratum 2 Counterexample -/

section Lemma41AndErratum

private lemma two_mul_choose_two_sub (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private lemma card_compl_of_ncard {α : Type*} [Fintype α] (S : Set α) [Fintype ↥Sᶜ] :
    Fintype.card ↥Sᶜ = Fintype.card α - S.ncard := by
  have h1 := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card, ← Set.fintypeCard_eq_ncard (s := Sᶜ)] at h1
  have hceq : @Fintype.card ↥Sᶜ (Fintype.ofFinite _) = Fintype.card ↥Sᶜ :=
    congrArg (@Fintype.card ↥Sᶜ) (Subsingleton.elim (Fintype.ofFinite _) ‹Fintype ↥Sᶜ›)
  omega

private lemma two_mul_sub_one_le_signlessLapSpectralRadius_of_core_deleteEdges
    {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {n k δ c : ℕ} (hk : k ≤ δ) (hn : 2 * δ ≤ n + k) (hm_pos : 1 ≤ n - δ + k)
    (hW_card : Fintype.card W = n) (pX : Finset W) (hpX_card : pX.card = δ - k)
    (core : Finset (Sym2 W)) (hcore_sub : core ⊆ H.edgeFinset)
    (hcore_card : core.card = (n - δ + k).choose 2)
    (hcore_mem : ∀ u v : W, s(u, v) ∈ core ↔ H.Adj u v ∧ u ∉ pX ∧ v ∉ pX)
    (cross : Finset (Sym2 W)) (hcross_sub : cross ⊆ H.edgeFinset \ core)
    (hcross_card : cross.card = c)
    (hcross_mem : ∀ u v : W,
      (s(u, v) ∈ H.edgeFinset \ core →
        (s(u, v) ∈ cross ↔ (u ∉ pX ∧ v ∈ pX) ∨ (u ∈ pX ∧ v ∉ pX))) ∧
      (s(u, v) ∈ (H.edgeFinset \ core) \ cross → u ∈ pX ∧ v ∈ pX))
    {E' : Finset (Sym2 W)} (hE' : E' ⊆ core) (hcardE' : E'.card ≤ c / 4) :
    2 * ((n : ℝ) - δ + k - 1) ≤
      (H.deleteEdges (E' : Set (Sym2 W))).signlessLapSpectralRadius := by
  classical
  let G' := H.deleteEdges (E' : Set (Sym2 W))
  let h : W → ℝ := fun u ↦ if u ∈ pX then 0 else 1
  let f : Sym2 W → ℝ := Sym2.lift ⟨fun a b ↦ (h a + h b) ^ 2, fun _ _ ↦ by ring⟩
  have hhh : h ⬝ᵥ h = ((n - δ + k : ℕ) : ℝ) := by
    rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u ↦ u ∈ pX)]
    have h1 : ∑ u ∈ Finset.univ.filter (fun u ↦ u ∈ pX), h u * h u = 0 :=
      Finset.sum_eq_zero fun u hu ↦ by simp [h, (Finset.mem_filter.mp hu).2]
    have h2 : ∑ u ∈ Finset.univ.filter (fun u ↦ u ∉ pX), h u * h u =
        ((Finset.univ \ pX).card : ℝ) := by
      have hflt : Finset.univ.filter (fun u ↦ u ∉ pX) = Finset.univ \ pX := by ext u; simp
      have h1s : ∑ u ∈ Finset.univ \ pX, h u * h u = ∑ _u ∈ Finset.univ \ pX, (1 : ℝ) :=
        Finset.sum_congr rfl fun u hu ↦ by simp [h, (Finset.mem_sdiff.mp hu).2]
      rw [hflt, h1s, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, zero_add, h2, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hW_card, hpX_card]
    congr 1; omega
  have hh_ne : h ≠ 0 := fun h0 ↦ by
    simp only [h0, dotProduct_zero] at hhh
    have hpos : (0 : ℝ) < ((n - δ + k : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
    linarith
  have hG'_edges : G'.edgeFinset = H.edgeFinset \ E' := by
    ext e; simp [G', edgeFinset_deleteEdges]
  have hpart_edges : H.edgeFinset \ E' = (core \ E') ∪ (H.edgeFinset \ core) := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ if hc : e ∈ core then .inl ⟨hc, h2⟩ else .inr ⟨h1, hc⟩,
      fun he ↦ he.elim (fun ⟨hc, h2⟩ ↦ ⟨hcore_sub hc, h2⟩)
        (fun ⟨h1, hc⟩ ↦ ⟨h1, fun he' ↦ hc (hE' he')⟩)⟩
  have hdisj_e : Disjoint (core \ E') (H.edgeFinset \ core) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hcore_sum : ∑ e ∈ core \ E', f e =
      4 * (((n - δ + k).choose 2 - E'.card : ℕ) : ℝ) := by
    have h4 : ∑ e ∈ core \ E', f e = ∑ _e ∈ core \ E', (4 : ℝ) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hc := (Finset.mem_sdiff.mp he).1
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨_, haX, hbX⟩ := (hcore_mem a b).mp hc
        simp only [f, Sym2.lift_mk, h, haX, hbX, ↓reduceIte]; norm_num
    rw [h4, Finset.sum_const, Finset.card_sdiff_of_subset hE', hcore_card,
      nsmul_eq_mul, mul_comm]
  have hcross_sum : ∑ e ∈ H.edgeFinset \ core, f e = (c : ℝ) := by
    rw [← Finset.sdiff_union_of_subset hcross_sub, Finset.sum_union Finset.sdiff_disjoint]
    have h1 : ∑ e ∈ cross, f e = (c : ℝ) := by
      have hconst : ∑ e ∈ cross, f e = ∑ _e ∈ cross, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        induction e using Sym2.ind with
        | h a b =>
          rcases (hcross_mem a b).1 (hcross_sub he) |>.mp he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
            simp [f, Sym2.lift_mk, h, ha, hb]
      rw [hconst, Finset.sum_const, hcross_card, nsmul_eq_mul, mul_one]
    have h2 : ∑ e ∈ (H.edgeFinset \ core) \ cross, f e = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      induction e using Sym2.ind with
      | h a b =>
        obtain ⟨ha, hb⟩ := (hcross_mem a b).2 he
        simp [f, Sym2.lift_mk, h, ha, hb]
    rw [h2, zero_add, h1]
  have hquad : h ⬝ᵥ (G'.signlessLapMatrix ℝ *ᵥ h) =
      4 * (((n - δ + k).choose 2 - E'.card : ℕ) : ℝ) + (c : ℝ) := by
    rw [dotProduct_signlessLapMatrix_mulVec_eq_sum_edgeFinset, hG'_edges, hpart_edges,
      Finset.sum_union hdisj_e, hcore_sum, hcross_sum]
  refine G'.le_signlessLapSpectralRadius_of_dotProduct_mulVec hh_ne ?_
  rw [hhh, hquad]
  have hE'_le_ch : E'.card ≤ (n - δ + k).choose 2 :=
    (Finset.card_le_card hE').trans_eq hcore_card
  have h4E'_le : 4 * E'.card ≤ c := by omega
  have hch := two_mul_choose_two_sub (n - δ + k)
  have hnat : 2 * (n - δ + k - 1) * (n - δ + k) ≤
      4 * ((n - δ + k).choose 2 - E'.card) + c := by
    have h4 : 4 * ((n - δ + k).choose 2 - E'.card) =
        2 * ((n - δ + k) * (n - δ + k - 1)) - 4 * E'.card := by
      rw [Nat.mul_sub, show 4 * (n - δ + k).choose 2 = 2 * (2 * (n - δ + k).choose 2) by ring,
        hch]
    have hring : 2 * (n - δ + k - 1) * (n - δ + k) =
        2 * ((n - δ + k) * (n - δ + k - 1)) := by ring
    omega
  have hcast : ((2 * (n - δ + k - 1) * (n - δ + k) : ℕ) : ℝ) ≤
      ((4 * ((n - δ + k).choose 2 - E'.card) + c : ℕ) : ℝ) := Nat.cast_le.mpr hnat
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega),
    Nat.cast_add, Nat.cast_mul] at hcast
  push_cast at hcast ⊢
  rw [Nat.cast_sub (by omega : δ ≤ n)]
  linarith

/-- **Lemma 4.1 (`\label{lem31}`, signless Laplacian lower bound on
$\mathcal{H}_{n,k,\delta}^{(1)}$)**: for `k ≤ δ`, `2 * δ ≤ n + k`, and `G ∈ IsInHFamily1 n k δ`,
`2 * ((n : ℝ) - δ + k - 1) ≤ G.signlessLapSpectralRadius`. -/
theorem two_mul_sub_one_le_signlessLapSpectralRadius_of_isInHFamily1 {n k δ : ℕ}
    (hk : k ≤ δ) (hn : 2 * δ ≤ n + k) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsInHFamily1 n k δ G) :
    2 * ((n : ℝ) - δ + k - 1) ≤ G.signlessLapSpectralRadius := by
  classical
  by_cases hm0 : n - δ + k = 0
  · obtain ⟨rfl, rfl, rfl⟩ : n = 0 ∧ δ = 0 ∧ k = 0 := ⟨by omega, by omega, by omega⟩
    simp only [Nat.cast_zero]; linarith [G.signlessLapSpectralRadius_nonneg]
  · obtain ⟨E', hE', hcardE', ⟨iso⟩⟩ := hG
    rw [iso.signlessLapSpectralRadius_eq]
    have hcross_card :
        ((HGraph n k δ).edgeFinset \ hGraphCoreEdges n k δ).card = δ * (δ - k) := by
      rw [Finset.card_sdiff_of_subset (hGraphCoreEdges_subset n k δ),
        card_edgeFinset_HGraph hk hn, card_hGraphCoreEdges hk hn]; omega
    refine two_mul_sub_one_le_signlessLapSpectralRadius_of_core_deleteEdges
      (HGraph n k δ) hk hn (by omega) (card_HGraphVert hk hn)
      (hPartX n k δ) (card_hPartX n k δ)
      (hGraphCoreEdges n k δ) (hGraphCoreEdges_subset n k δ) (card_hGraphCoreEdges hk hn)
      (fun _ _ ↦ mk_mem_hGraphCoreEdges)
      ((HGraph n k δ).edgeFinset \ hGraphCoreEdges n k δ) Finset.Subset.rfl hcross_card
      (fun a b ↦ ⟨fun he ↦ ⟨fun _ ↦ ?_, fun _ ↦ he⟩, fun he ↦ by simp at he⟩)
      hE' hcardE'
    simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, mk_mem_hGraphCoreEdges] at he
    rcases a with y₁ | (z₁ | x₁) <;> rcases b with y₂ | (z₂ | x₂) <;> simp_all

/-- **Lemma 4.1 (`\label{lem31}`, signless Laplacian lower bound on
$\mathcal{L}_{n,k,\delta}^{(1)}$)**: for `k ≤ δ`, `2 * δ ≤ n + k`, and `G ∈ IsInLFamily1 n k δ`,
`2 * ((n : ℝ) - δ + k - 1) ≤ G.signlessLapSpectralRadius`. -/
theorem two_mul_sub_one_le_signlessLapSpectralRadius_of_isInLFamily1 {n k δ : ℕ}
    (hk : k ≤ δ) (hn : 2 * δ ≤ n + k) {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsInLFamily1 n k δ G) :
    2 * ((n : ℝ) - δ + k - 1) ≤ G.signlessLapSpectralRadius := by
  classical
  by_cases hm0 : n - δ + k = 0
  · obtain ⟨rfl, rfl, rfl⟩ : n = 0 ∧ δ = 0 ∧ k = 0 := ⟨by omega, by omega, by omega⟩
    simp only [Nat.cast_zero]; linarith [G.signlessLapSpectralRadius_nonneg]
  · obtain ⟨E', hE', hcardE', ⟨iso⟩⟩ := hG
    rw [iso.signlessLapSpectralRadius_eq]
    by_cases hn1 : δ + 1 ≤ n
    · let crossYX : Finset (Sym2 (LGraphVert n k δ)) :=
        ((LGraph n k δ).edgeFinset \ lGraphCoreEdges n k δ).filter fun e ↦
          Sym2.lift ⟨fun a b ↦ (a ∉ lPartX n k δ ∧ b ∈ lPartX n k δ) ∨
            (a ∈ lPartX n k δ ∧ b ∉ lPartX n k δ),
            fun _ _ ↦ by simp only [eq_iff_iff]; tauto⟩ e
      have hcross_card : crossYX.card = (k + 1) * (δ - k) := by
        have himg : crossYX =
            ((lPartY n k δ) ×ˢ (lPartX n k δ)).image (fun p ↦ s(p.1, p.2)) := by
          ext e; induction e using Sym2.ind with
          | h a b =>
            simp only [crossYX, Finset.mem_filter, Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet,
              mk_mem_lGraphCoreEdges, Sym2.lift_mk, Finset.mem_image, Finset.mem_product,
              Sym2.eq_iff]
            rcases a with y₁ | (z₁ | x₁) <;> rcases b with y₂ | (z₂ | x₂) <;> simp_all
        have hinj : Set.InjOn (fun p : LGraphVert n k δ × LGraphVert n k δ ↦ s(p.1, p.2))
            ((lPartY n k δ ×ˢ lPartX n k δ : Finset _) : Set _) := by
          intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_coe, Finset.mem_product] at hp₁ hp₂
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
          · exact Prod.ext h1 h2
          · exact absurd (h1 ▸ hp₂.2)
              (Finset.disjoint_left.mp (disjoint_lPartY_lPartX n k δ) hp₁.1)
        rw [himg, Finset.card_image_of_injOn hinj, Finset.card_product, card_lPartY, card_lPartX]
      refine two_mul_sub_one_le_signlessLapSpectralRadius_of_core_deleteEdges
        (LGraph n k δ) hk hn (by omega) (card_LGraphVert hk hn1)
        (lPartX n k δ) (card_lPartX n k δ)
        (lGraphCoreEdges n k δ) (lGraphCoreEdges_subset n k δ) (card_lGraphCoreEdges hn1)
        (fun _ _ ↦ mk_mem_lGraphCoreEdges)
        crossYX (Finset.filter_subset _ _) hcross_card
        (fun a b ↦ ⟨fun he ↦ by simp [crossYX, he], fun he ↦ ?_⟩)
        hE' hcardE'
      simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, mk_mem_lGraphCoreEdges,
        crossYX, Finset.mem_filter, Sym2.lift_mk] at he
      rcases a with y₁ | (z₁ | x₁) <;> rcases b with y₂ | (z₂ | x₂) <;> simp_all
    · have hnδ : n = δ := by omega
      have hkδ : k = δ := by omega
      subst hnδ; subst hkδ
      have hcardV : Fintype.card (LGraphVert k k k) = k + 1 := by simp [Fintype.card_sum]
      have hle := two_mul_sub_one_le_signlessLapSpectralRadius_of_core_deleteEdges
        (LGraph k k k) (n := k + 1) (k := k) (δ := k) le_rfl (by omega) (by omega) hcardV
        (lPartX k k k) (by simp)
        (lGraphCoreEdges k k k) (lGraphCoreEdges_subset k k k)
        (by rw [card_lGraphCoreEdges_eq]; simp [Nat.add_comm])
        (fun _ _ ↦ mk_mem_lGraphCoreEdges)
        ∅ (Finset.empty_subset _) rfl
        (fun a b ↦ ⟨fun he ↦ by
          simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet,
            mk_mem_lGraphCoreEdges] at he
          rcases a with y₁ | (z₁ | x₁) <;> rcases b with y₂ | (z₂ | x₂) <;> simp_all,
          fun he ↦ by simp at he⟩)
        hE' (by simpa using hcardE')
      push_cast at hle ⊢; linarith

private lemma walk_stay_in_part_of_notMem {W : Type*} {H : SimpleGraph W} {y₀ : W}
    {A B : Finset W} (huniv : ∀ w : W, w = y₀ ∨ w ∈ A ∨ w ∈ B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) :
    ∀ {u v : W} (p : H.Walk u v), y₀ ∉ p.support → u ∈ A → v ∈ A
  | _, _, .nil, _, huA => huA
  | u, _, .cons (v := w) huw p, hy, huA => by
    have hwy : w ≠ y₀ := fun h ↦ hy (List.mem_cons_of_mem _ (h ▸ p.start_mem_support))
    have hwA : w ∈ A := by
      rcases huniv w with rfl | hwA | hwB
      · exact absurd rfl hwy
      · exact hwA
      · exact absurd huw (hno u huA w hwB)
    exact walk_stay_in_part_of_notMem huniv hno p (fun h ↦ hy (List.mem_cons_of_mem _ h)) hwA

private lemma not_isHamiltonian_of_cut_vertex {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (y₀ : W) (A B : Finset W) (hA : A.Nonempty) (hB : B.Nonempty)
    (hyA : y₀ ∉ A) (hyB : y₀ ∉ B) (hAB : Disjoint A B)
    (huniv : ∀ w : W, w = y₀ ∨ w ∈ A ∨ w ∈ B)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ H.Adj a b) :
    ¬ H.IsHamiltonian := by
  intro hH
  obtain ⟨a₀, ha₀⟩ := hA; obtain ⟨b₀, hb₀⟩ := hB
  have ha₀y : a₀ ≠ y₀ := fun h ↦ hyA (h ▸ ha₀)
  have hb₀y : b₀ ≠ y₀ := fun h ↦ hyB (h ▸ hb₀)
  have ha₀b₀ : a₀ ≠ b₀ := fun h ↦ Finset.disjoint_left.mp hAB ha₀ (h ▸ hb₀)
  have hcard3 : 3 ≤ Fintype.card W := by
    have hc : ({y₀, a₀, b₀} : Finset W).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [ha₀y.symm, hb₀y.symm]), Finset.card_pair ha₀b₀]
    linarith [Finset.card_le_univ ({y₀, a₀, b₀} : Finset W)]
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle y₀
  have hnil : ¬ c.Nil := hc.not_nil
  let q := c.tail.dropLast
  have hlen_c : c.length = Fintype.card W := hc.length_eq
  have hnot_nil_tail : ¬ c.tail.Nil := by
    rw [Walk.not_nil_iff_lt_length, Walk.length_tail, hlen_c]; omega
  have hy_not_q : y₀ ∉ q.support := fun hmem ↦ by
    have hnd := hc.isCycle.isPath_tail.support_nodup
    rw [← c.tail.support_dropLast_concat hnot_nil_tail, List.nodup_append'] at hnd
    exact hnd.2.2 hmem (List.mem_singleton_self y₀)
  have hq_mem : ∀ w : W, w ≠ y₀ → w ∈ q.support := fun w hwy ↦ by
    have hw_c : w ∈ c.support := hc.mem_support w
    rw [← c.cons_tail_eq hnil, Walk.support_cons, List.mem_cons] at hw_c
    have hw_tail := hw_c.resolve_left hwy
    rw [← c.tail.support_dropLast_concat hnot_nil_tail, List.mem_append, List.mem_singleton]
      at hw_tail
    exact hw_tail.resolve_right hwy
  obtain ⟨iA, hiA_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp (hq_mem a₀ ha₀y)
  obtain ⟨iB, hiB_eq, _⟩ := Walk.mem_support_iff_exists_getVert.mp (hq_mem b₀ hb₀y)
  have hsub_stay : ∀ {i₁ i₂ : ℕ} {u v : W} {P Q : Finset W},
      i₁ ≤ i₂ → q.getVert i₁ = u → q.getVert i₂ = v →
      (∀ w : W, w = y₀ ∨ w ∈ P ∨ w ∈ Q) →
      (∀ p ∈ P, ∀ r ∈ Q, ¬ H.Adj p r) → u ∈ P → v ∈ P := by
    intro i₁ i₂ u v P Q hle h1 h2 huniv' hno' huP
    let sub := (q.drop i₁).take (i₂ - i₁)
    have hend : (q.drop i₁).getVert (i₂ - i₁) = v := by
      rw [Walk.drop_getVert, Nat.add_sub_cancel' hle]; exact h2
    refine walk_stay_in_part_of_notMem huniv' hno' (sub.copy h1 hend) (fun h ↦ ?_) huP
    rw [Walk.support_copy, Walk.support_take] at h
    have h1' := List.mem_of_mem_take h
    rw [Walk.drop_support_eq_support_drop_min] at h1'
    exact hy_not_q (List.mem_of_mem_drop h1')
  rcases le_total iA iB with hle | hle
  · exact Finset.disjoint_left.mp hAB (hsub_stay hle hiA_eq hiB_eq huniv hno ha₀) hb₀
  · exact Finset.disjoint_left.mp hAB ha₀ (hsub_stay hle hiB_eq hiA_eq
      (fun w ↦ by rcases huniv w with h | h | h; exacts [.inl h, .inr (.inr h), .inr (.inl h)])
      (fun b hb a ha hadj ↦ hno a ha b hb hadj.symm) hb₀)

private lemma not_isHamiltonian_of_independent_neighbor_subset {W : Type*} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} (hn3 : 3 ≤ Fintype.card W) {SX TY : Finset W}
    (hSX : SX.Nonempty) (hN : ∀ u ∈ SX, ∀ v : W, H.Adj u v → v ∈ TY)
    (hTY_le : TY.card ≤ SX.card) (hz : ∃ z₀ : W, z₀ ∉ SX ∧ z₀ ∉ TY) :
    ¬ H.IsHamiltonian := by
  intro hH
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z₀, hz₀X, hz₀Y⟩ := hz
  obtain ⟨c, hc⟩ := hH.exists_isHamiltonianCycle z₀
  have hlen : c.length = Fintype.card W := hc.length_eq
  let IX : Finset ℕ := (Finset.range c.length).filter fun t ↦ c.getVert t ∈ SX
  let IY : Finset ℕ := (Finset.range (c.length + 1)).filter fun s ↦ 1 ≤ s ∧ c.getVert s ∈ TY
  have hIX_card : IX.card = SX.card := by
    refine Finset.card_bij (fun t _ ↦ c.getVert t)
      (fun t ht ↦ (Finset.mem_filter.mp ht).2)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ ?_)
      (fun u hu ↦ ?_)
    · have ht1_lt : t₁ < c.length := Finset.mem_range.mp (Finset.mem_filter.mp ht₁).1
      have ht2_lt : t₂ < c.length := Finset.mem_range.mp (Finset.mem_filter.mp ht₂).1
      by_cases ht1_0 : t₁ = 0
      · subst ht1_0
        by_cases ht2_0 : t₂ = 0
        · exact ht2_0.symm
        · have hlen_eq : c.getVert c.length = c.getVert t₂ :=
            (c.getVert_length.trans c.getVert_zero.symm).trans heq
          have := hc.isCycle.getVert_injOn (by simp; omega) (by simp; omega) hlen_eq; omega
      · by_cases ht2_0 : t₂ = 0
        · subst ht2_0
          have hlen_eq : c.getVert t₁ = c.getVert c.length :=
            heq.trans (c.getVert_zero.trans c.getVert_length.symm)
          have := hc.isCycle.getVert_injOn (by simp; omega) (by simp; omega) hlen_eq; omega
        · exact hc.isCycle.getVert_injOn (by simp; omega) (by simp; omega) heq
    · obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp (hc.mem_support u)
      have ht_ne : t ≠ c.length := by
        rintro rfl
        exact hz₀X (c.getVert_length ▸ hu)
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hu⟩, rfl⟩
  have hIY_card : IY.card = TY.card := by
    refine Finset.card_bij (fun s _ ↦ c.getVert s)
      (fun s hs ↦ (Finset.mem_filter.mp hs).2.2)
      (fun s₁ hs₁ s₂ hs₂ heq ↦ ?_)
      (fun v hv ↦ ?_)
    · obtain ⟨hs1_r, hs1_1, _⟩ := Finset.mem_filter.mp hs₁
      obtain ⟨hs2_r, hs2_1, _⟩ := Finset.mem_filter.mp hs₂
      have hs1_le : s₁ ≤ c.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs1_r)
      have hs2_le : s₂ ≤ c.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs2_r)
      exact hc.isCycle.getVert_injOn (by simp; omega) (by simp; omega) heq
    · obtain ⟨s, rfl, hs⟩ := Walk.mem_support_iff_exists_getVert.mp (hc.mem_support v)
      have hs0 : s ≠ 0 := by rintro rfl; rw [Walk.getVert_zero] at hv; exact hz₀Y hv
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hv⟩, rfl⟩
  have himg_sub : IX.image (· + 1) ⊆ IY := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ht_r, htX⟩ := Finset.mem_filter.mp ht
    have ht_lt : t < c.length := Finset.mem_range.mp ht_r
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega,
      hN _ htX _ (c.adj_getVert_succ ht_lt)⟩
  have himg_eq : IX.image (· + 1) = IY :=
    Finset.eq_of_subset_of_card_le himg_sub (by
      rw [Finset.card_image_of_injective _ (add_left_injective 1), hIX_card, hIY_card]
      exact hTY_le)
  have hIX_ne : IX.Nonempty := Finset.card_pos.mp (hIX_card ▸ hSX.card_pos)
  let tmin := IX.min' hIX_ne
  have htmin_mem := Finset.mem_filter.mp (Finset.min'_mem IX hIX_ne)
  have htmin_lt : tmin < c.length := Finset.mem_range.mp htmin_mem.1
  have htmin_ne0 : tmin ≠ 0 := by
    intro h0; have hget0 : c.getVert 0 ∈ SX := h0 ▸ htmin_mem.2
    rw [Walk.getVert_zero] at hget0; exact hz₀X hget0
  let prev := tmin - 1
  have hprev_succ : prev + 1 = tmin := Nat.sub_add_cancel (by omega)
  have hprev_adj : H.Adj (c.getVert prev) (c.getVert tmin) :=
    hprev_succ ▸ c.adj_getVert_succ (by omega : prev < c.length)
  have hprev_Y : c.getVert prev ∈ TY := hN _ htmin_mem.2 _ hprev_adj.symm
  have hprev_ne0 : prev ≠ 0 := by
    intro h0; have hget0 : c.getVert 0 ∈ TY := h0 ▸ hprev_Y
    rw [Walk.getVert_zero] at hget0; exact hz₀Y hget0
  have hprev_IY : prev ∈ IY :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hprev_Y⟩
  rw [← himg_eq, Finset.mem_image] at hprev_IY
  obtain ⟨t', ht', ht'_succ⟩ := hprev_IY
  have hle_min := Finset.min'_le IX t' ht'
  omega

private lemma not_isHamiltonian_HGraph_induce_compl {n k δ : ℕ}
    (hk : k + 2 ≤ δ) (hn : 2 * δ + 1 ≤ n + k)
    (Sfin : Finset (HGraphVert n k δ)) [Fintype ↥(Sfin : Set (HGraphVert n k δ))ᶜ]
    (hS_sub : Sfin ⊆ hPartY n k δ) (hS_card : Sfin.card = k) :
    ¬ ((HGraph n k δ).induce (Sfin : Set _)ᶜ).IsHamiltonian := by
  classical
  have hcard_c : Fintype.card ↥(Sfin : Set (HGraphVert n k δ))ᶜ = n - k := by
    rw [card_compl_of_ncard (Sfin : Set (HGraphVert n k δ)),
      card_HGraphVert (by omega) (by omega), Set.ncard_coe_finset Sfin, hS_card]
  let SX : Finset ↥(Sfin : Set (HGraphVert n k δ))ᶜ :=
    Finset.univ.filter fun u ↦ u.1 ∈ hPartX n k δ
  let TY : Finset ↥(Sfin : Set (HGraphVert n k δ))ᶜ :=
    Finset.univ.filter fun u ↦ u.1 ∈ hPartY n k δ
  have hSX_card : SX.card = δ - k := by
    rw [← card_hPartX n k δ]
    refine Finset.card_bij (fun (u : ↥(Sfin : Set (HGraphVert n k δ))ᶜ) _ ↦ u.1)
      (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
    have hvS : v ∉ Sfin := fun hmem ↦
      Finset.disjoint_left.mp (disjoint_hPartY_hPartX n k δ) (hS_sub hmem) hv
    exact ⟨⟨v, hvS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
  have hTY_card : TY.card = δ - k := by
    have himg : TY.image Subtype.val = hPartY n k δ \ Sfin := by
      ext v; simp only [TY, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨fun ⟨w, hwS, hwY, hweq⟩ ↦ hweq ▸ ⟨hwY, hwS⟩, fun ⟨hvY, hvS⟩ ↦ ⟨v, hvS, hvY, rfl⟩⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
      Finset.card_sdiff_of_subset hS_sub, card_hPartY, hS_card]
  let hz₀ : ↥(Sfin : Set (HGraphVert n k δ))ᶜ := ⟨.inr (.inl ⟨0, by omega⟩), fun hmem ↦ by
    have := hS_sub hmem; simp at this⟩
  have hz₀_mem : hz₀ ∉ SX ∧ hz₀ ∉ TY := by simp [hz₀, SX, TY]
  refine not_isHamiltonian_of_independent_neighbor_subset (by omega)
    (Finset.card_pos.mp (by omega : 0 < SX.card)) (fun u hu v hadj ↦ ?_)
    (by omega : TY.card ≤ SX.card) ⟨hz₀, hz₀_mem⟩
  simp only [SX, TY, Finset.mem_filter, Finset.mem_univ, true_and, induce_adj] at hu hadj ⊢
  rcases mem_hPartX.mp hu with ⟨x, hx⟩; rw [hx] at hadj
  rcases v with ⟨y' | (z' | x'), _⟩ <;> simp_all

private lemma card_fin_filter_lt {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun y : Fin m ↦ y.val < k)).card = k := by
  have h := Finset.card_bij
    (s := Finset.univ.filter (fun y : Fin m ↦ y.val < k))
    (t := (Finset.univ : Finset (Fin k)))
    (fun (y : Fin m) hy ↦ (⟨y.val, (Finset.mem_filter.mp hy).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun (y₁ : Fin m) _ (y₂ : Fin m) _ h ↦ Fin.ext (congrArg (@Fin.val k) h))
    (fun i _ ↦ ⟨⟨i.val, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
  simpa using h

/-- **Lemma 4.1 (`\label{lem31}`, non-$k$-Hamiltonicity of $\mathcal{H}_{n,k,\delta}^{(1)}$)**:
for `k + 2 ≤ δ` and `2 * δ + 1 ≤ n + k`, no graph in `IsInHFamily1 n k δ` is `k`-Hamiltonian. -/
theorem not_isKHamiltonian_of_isInHFamily1 {n k δ : ℕ}
    (hk : k + 2 ≤ δ) (hn : 2 * δ + 1 ≤ n + k) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsInHFamily1 n k δ G) :
    ¬ IsKHamiltonian G k := by
  classical
  obtain ⟨E', _, _, ⟨iso⟩⟩ := hG
  rw [Iso.isKHamiltonian_iff iso k]
  intro hdel
  have hH := IsKHamiltonian.mono (deleteEdges_le (G := HGraph n k δ) (E' : Set _)) hdel
  let Sfin : Finset (HGraphVert n k δ) :=
    (Finset.univ.filter (fun y : Fin δ ↦ y.val < k)).image Sum.inl
  have hS_sub : Sfin ⊆ hPartY n k δ := fun v hv ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv; simp
  have hS_card : Sfin.card = k := by
    rw [Finset.card_image_of_injective _ Sum.inl_injective, card_fin_filter_lt (by omega)]
  have hScard : (Sfin : Set (HGraphVert n k δ)).ncard = k := by
    rw [Set.ncard_coe_finset, hS_card]
  let _ : Fintype ↥(Sfin : Set (HGraphVert n k δ))ᶜ := Fintype.ofFinite _
  exact not_isHamiltonian_HGraph_induce_compl hk hn Sfin hS_sub hS_card
    (hH (Sfin : Set _) hScard.le)

/-- **Lemma 4.1 (`\label{lem31}`, non-$k$-Hamiltonicity of $\mathcal{L}_{n,k,\delta}^{(1)}$)**:
for `k + 2 ≤ δ` and `2 * δ + 1 ≤ n + k`, no graph in `IsInLFamily1 n k δ` is `k`-Hamiltonian. -/
theorem not_isKHamiltonian_of_isInLFamily1 {n k δ : ℕ}
    (hk : k + 2 ≤ δ) (hn : 2 * δ + 1 ≤ n + k) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsInLFamily1 n k δ G) :
    ¬ IsKHamiltonian G k := by
  classical
  obtain ⟨E', _, _, ⟨iso⟩⟩ := hG
  rw [Iso.isKHamiltonian_iff iso k]
  intro hdel
  have hL := IsKHamiltonian.mono (deleteEdges_le (G := LGraph n k δ) (E' : Set _)) hdel
  let Sfin : Finset (LGraphVert n k δ) :=
    (Finset.univ.filter (fun y : Fin (k + 1) ↦ y.val < k)).image Sum.inl
  let S : Set (LGraphVert n k δ) := (Sfin : Set _)
  have hScard : S.ncard = k := by
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ Sum.inl_injective,
      card_fin_filter_lt (Nat.le_succ k)]
  let _ : Fintype ↥Sᶜ := Fintype.ofFinite _
  let y₀ : ↥Sᶜ := ⟨.inl ⟨k, Nat.lt_succ_self k⟩, by simp [S, Sfin]⟩
  let A : Finset ↥Sᶜ := Finset.univ.filter fun u ↦ u.1 ∈ lPartX n k δ
  let B : Finset ↥Sᶜ := Finset.univ.filter fun u ↦ u.1 ∈ lPartZ n k δ
  refine not_isHamiltonian_of_cut_vertex y₀ A B
    ⟨⟨.inr (.inr ⟨0, by omega⟩), by simp [S, Sfin]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    ⟨⟨.inr (.inl ⟨0, by omega⟩), by simp [S, Sfin]⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    (by simp [y₀, A]) (by simp [y₀, B])
    (Finset.disjoint_left.mpr fun u huA huB ↦ by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at huA huB
      exact Finset.disjoint_left.mp (disjoint_lPartZ_lPartX n k δ) huB huA)
    (fun w ↦ ?_) (fun a ha b hb hadj ↦ ?_) (hL S hScard.le)
  · rcases w with ⟨y | (z | x), hwS⟩
    · left; have hyk : ¬ y.val < k := fun hlt ↦ hwS (Finset.mem_coe.mpr
        (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩))
      have hyval : y.val = k := by have := y.isLt; omega
      have hy_eq : y = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hyval
      subst hy_eq; rfl
    · right; right; simp [B]
    · right; left; simp [A]
  · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, induce_adj] at ha hb hadj
    rcases mem_lPartX.mp ha with ⟨x, hx⟩; rcases mem_lPartZ.mp hb with ⟨z, hz⟩
    rw [hx, hz] at hadj; simp at hadj

private lemma card_edgeFinset_induce_eq_filter {α : Type*} [Fintype α] [DecidableEq α]
    (H : SimpleGraph α) [DecidableRel H.Adj] (S : Finset α) [Fintype ↥(S : Set α)]
    [DecidableRel (H.induce (S : Set α)).Adj] :
    (H.induce (S : Set α)).edgeFinset.card =
      (H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S).card := by
  let emb : Sym2 ↥(S : Set α) ↪ Sym2 α :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have heq : (H.induce (S : Set α)).edgeFinset.map emb =
      H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S := by
    ext e; induction e using Sym2.ind with
    | h u v =>
      simp only [Finset.mem_map, mem_edgeFinset, mem_edgeSet, emb,
        Function.Embedding.coeFn_mk, Finset.mem_filter, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
      refine ⟨?_, fun ⟨huv, hu, hv⟩ ↦ ⟨s(⟨u, hu⟩, ⟨v, hv⟩), huv, rfl⟩⟩
      rintro ⟨e', he', hmap⟩
      induction e' using Sym2.ind with
      | h a b =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
        rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨he', a.2, b.2⟩
        · exact ⟨he'.symm, b.2, a.2⟩
  rw [← heq, Finset.card_map]

private lemma exists_isPath_length_eq_of_two_mul_card_edgeFinset_gt :
    ∀ (m : ℕ) {α : Type*} [Fintype α] (H : SimpleGraph α) [DecidableRel H.Adj]
      {k : ℕ}, 1 ≤ k → Fintype.card α = m → (k - 1) * m < 2 * H.edgeFinset.card →
      ∃ (a b : α) (p : H.Walk a b), p.IsPath ∧ p.length = k := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro α _ H _ k hk1 hcard hedge
    classical
    have hm_pos : 0 < m := by
      by_contra h0; have hm0 : m = 0 := by omega
      subst hm0; have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
      simp [Finset.eq_empty_of_isEmpty H.edgeFinset] at hedge
    have hcard_ge : k + 1 ≤ m := by
      have hub : H.edgeFinset.card ≤ m.choose 2 := by
        simpa [hcard] using H.card_edgeFinset_le_card_choose_two
      have hm1 : (m - 1) + 1 = m := by omega
      have hk1' : (k - 1) + 1 = k := by omega
      have h2 := two_mul_choose_two_sub m; nlinarith
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    by_cases hconn : H.Connected
    · obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length H
      by_cases hlen : k ≤ p.length
      · exact ⟨a, p.getVert k, p.take k, hp.take k, by simp [Walk.take_length, hlen]⟩
      · have hL_lt : p.length < k := by omega
        set L := p.length
        have hnbr_a : H.neighborFinset a ⊆ (p.support.tail).toFinset := fun w hw ↦ by
          rw [mem_neighborFinset] at hw; by_contra hnot; rw [List.mem_toFinset] at hnot
          have hw_not : w ∉ p.support := by
            rw [← p.cons_tail_support, List.mem_cons, not_or]; exact ⟨hw.ne', hnot⟩
          have := hmax w b (Walk.cons hw.symm p) (hp.cons hw_not)
          rw [Walk.length_cons] at this; omega
        have hnbr_b : H.neighborFinset b ⊆ (p.support.dropLast).toFinset := fun w hw ↦ by
          rw [mem_neighborFinset] at hw; by_contra hnot; rw [List.mem_toFinset] at hnot
          have hw_not : w ∉ p.support := by
            by_cases hnil : p.Nil
            · cases hnil; simp only [Walk.support_nil, List.mem_singleton] at *; exact hw.ne'
            · rw [← p.support_dropLast_concat hnil, List.mem_append, List.mem_singleton, not_or]
              exact ⟨by rwa [Walk.support_dropLast], hw.ne.symm⟩
          have := hmax a w (p.concat hw) (hp.concat hw_not hw)
          rw [Walk.length_concat] at this; omega
        have hdega : H.degree a ≤ L := by
          rw [← card_neighborFinset_eq_degree]
          exact (Finset.card_le_card hnbr_a).trans ((List.toFinset_card_le _).trans (by simp [L]))
        have hdegb : H.degree b ≤ L := by
          rw [← card_neighborFinset_eq_degree]
          exact (Finset.card_le_card hnbr_b).trans ((List.toFinset_card_le _).trans (by simp [L]))
        by_cases hsum_deg : H.degree a + H.degree b ≤ k - 1
        · obtain ⟨v, hv_deg⟩ : ∃ v : α, 2 * H.degree v ≤ k - 1 := by
            rcases le_total (H.degree a) (H.degree b) with hle | hle
            exacts [⟨a, by omega⟩, ⟨b, by omega⟩]
          let Sfin : Finset α := Finset.univ.erase v
          let _ : Fintype ↥(Sfin : Set α) := Fintype.ofFinite _
          let H' := H.induce (Sfin : Set α)
          have hS_card : Fintype.card ↥(Sfin : Set α) = m - 1 := by
            have h1 : (Sfin : Set α).ncard = Sfin.card := Set.ncard_coe_finset Sfin
            rw [← Set.fintypeCard_eq_ncard] at h1
            have hc := (congrArg (@Fintype.card ↥(Sfin : Set α))
              (Subsingleton.elim ‹Fintype ↥(Sfin : Set α)› (Fintype.ofFinite _))).trans h1
            rw [hc, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
          have hH'_edges : H'.edgeFinset.card + H.degree v = H.edgeFinset.card := by
            rw [card_edgeFinset_induce_eq_filter]
            have hneg : (H.edgeFinset.filter fun e ↦ ¬ ∀ w ∈ e, w ∈ Sfin) =
                (H.neighborFinset v).image (fun w ↦ s(v, w)) := by
              ext e; induction e using Sym2.ind with
              | h x y =>
                simp only [Sfin, Finset.mem_filter, mem_edgeFinset, mem_edgeSet,
                  Finset.mem_erase, Finset.mem_univ, and_true, Sym2.mem_iff,
                  forall_eq_or_imp, forall_eq, not_and_or, not_ne_iff, Finset.mem_image,
                  mem_neighborFinset, Sym2.eq_iff]
                exact ⟨fun ⟨hxy, h⟩ ↦ by
                  rcases h with rfl | rfl
                  · exact ⟨y, hxy, .inl ⟨rfl, rfl⟩⟩
                  · exact ⟨x, hxy.symm, .inr ⟨rfl, rfl⟩⟩,
                  fun ⟨w, hvw, h⟩ ↦ by
                  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact ⟨hvw, .inl rfl⟩
                  · exact ⟨hvw.symm, .inr rfl⟩⟩
            have hinj : Set.InjOn (fun w : α ↦ s(v, w)) (H.neighborFinset v) := by
              intro w₁ hw₁ w₂ hw₂ heq; rw [Finset.mem_coe, mem_neighborFinset] at hw₁ hw₂
              rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h1, _⟩
              · exact h
              · exact absurd h1 hw₂.ne
            have hpart := Finset.sum_filter_add_sum_filter_not H.edgeFinset
              (fun w ↦ ∀ u ∈ w, u ∈ Sfin) (fun _ ↦ 1)
            simp only [Finset.sum_const, smul_eq_mul, mul_one] at hpart
            rw [hneg, Finset.card_image_of_injOn hinj, card_neighborFinset_eq_degree] at hpart
            exact hpart
          have hIH_edge : (k - 1) * (m - 1) < 2 * H'.edgeFinset.card := by
            have : (k - 1) * m = (k - 1) * (m - 1) + (k - 1) := by
              cases m with | zero => omega | succ m' => simp [Nat.mul_succ]
            omega
          obtain ⟨a', b', p', hp', hlen'⟩ := ih (m - 1) (by omega) H' hk1 hS_card hIH_edge
          exact ⟨a'.1, b'.1, p'.map (Embedding.induce (Sfin : Set α)).toHom,
            hp'.map Subtype.val_injective, by rw [← hlen']; exact Walk.length_map _ _⟩
        · have hL_pos : 0 < L := by
            by_contra hL0; have h0 : L = 0 := by omega
            rw [h0] at hdega hdegb; omega
          by_cases hL2 : L < 2
          · have hL1 : L = 1 := by omega
            have hk2 : k = 2 := by omega
            have hdega1 : H.degree a = 1 := by omega
            have hdegb1 : H.degree b = 1 := by omega
            have hab_adj : H.Adj a b := by
              have hadj := p.adj_getVert_succ (show 0 < p.length by omega)
              have h1 : p.getVert (0 + 1) = b := by
                rw [show (0 + 1 : ℕ) = p.length by omega, Walk.getVert_length]
              rwa [h1, Walk.getVert_zero] at hadj
            have hnbra_eq : H.neighborFinset a = {b} :=
              (Finset.eq_of_subset_of_card_le
                (Finset.singleton_subset_iff.mpr (by rw [mem_neighborFinset]; exact hab_adj))
                (by rw [card_neighborFinset_eq_degree, hdega1, Finset.card_singleton])).symm
            have hnbrb_eq : H.neighborFinset b = {a} :=
              (Finset.eq_of_subset_of_card_le
                (Finset.singleton_subset_iff.mpr (by rw [mem_neighborFinset]; exact hab_adj.symm))
                (by rw [card_neighborFinset_eq_degree, hdegb1, Finset.card_singleton])).symm
            let S : Finset α := {a, b}
            have hS_card : S.card = 2 := Finset.card_pair hab_adj.ne
            let _ : Fintype ↥(S : Set α) := Fintype.ofFinite _
            let _ : Fintype ↥(S : Set α)ᶜ := Fintype.ofFinite _
            have hS_fcard : Fintype.card ↥(S : Set α) = S.card := by
              have h1 : (S : Set α).ncard = S.card := Set.ncard_coe_finset S
              rw [← Set.fintypeCard_eq_ncard] at h1
              exact (congrArg (@Fintype.card ↥(S : Set α))
                (Subsingleton.elim ‹Fintype ↥(S : Set α)› (Fintype.ofFinite _))).trans h1
            have hSc_fcard : Fintype.card ↥(S : Set α)ᶜ = m - S.card := by
              rw [card_compl_of_ncard (S : Set α), hcard, Set.ncard_coe_finset S]
            let H₁ := H.induce (S : Set α)
            let H₂ := H.induce (S : Set α)ᶜ
            let Sc : Finset α := Finset.univ \ S
            have hSc_coe : (Sc : Set α) = (S : Set α)ᶜ := by ext x; simp [Sc]
            have hsplit : H₁.edgeFinset.card + H₂.edgeFinset.card = H.edgeFinset.card := by
              have hH₁_eq : H₁.edgeFinset.card =
                  (H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ S).card :=
                card_edgeFinset_induce_eq_filter H S
              have hH₂_eq : H₂.edgeFinset.card =
                  (H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ Sc).card := by
                have hc := card_edgeFinset_induce_eq_filter H Sc
                have hcong : (H.induce (Sc : Set α)).edgeFinset.card = H₂.edgeFinset.card := by
                  refine Finset.card_bij
                    (fun e _ ↦ e.map fun x ↦ ⟨x.1, hSc_coe ▸ x.2⟩)
                    (fun e he ↦ ?_)
                    (fun e₁ _ e₂ _ heq ↦ ?_)
                    (fun e he ↦ ?_)
                  · induction e using Sym2.ind with
                    | h u v =>
                      simp only [H₂, mem_edgeFinset, mem_edgeSet, induce_adj, Sym2.map_mk] at he ⊢
                      exact he
                  · exact Sym2.map.injective
                      (f := fun x : ↥(Sc : Set α) ↦ (⟨x.1, hSc_coe ▸ x.2⟩ : ↥(S : Set α)ᶜ))
                      (fun x y h ↦ Subtype.ext (congrArg (@Subtype.val α (· ∈ (S : Set α)ᶜ)) h)) heq
                  · induction e using Sym2.ind with
                    | h u v =>
                      simp only [H₂, mem_edgeFinset, mem_edgeSet, induce_adj] at he ⊢
                      refine ⟨s(⟨u.1, hSc_coe.symm ▸ u.2⟩, ⟨v.1, hSc_coe.symm ▸ v.2⟩), he, ?_⟩
                      simp
                exact hcong.symm.trans hc
              have h2_eq : (H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ Sc) =
                  H.edgeFinset.filter (fun e ↦ ¬ ∀ v ∈ e, v ∈ S) := by
                ext e; induction e using Sym2.ind with
                | h u v =>
                  simp only [S, Sc, Finset.mem_filter, mem_edgeFinset, mem_edgeSet,
                    Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_singleton, Sym2.mem_iff, forall_eq_or_imp, forall_eq]
                  refine ⟨fun ⟨he, hu, hv⟩ ↦ ⟨he, fun ⟨hu', _⟩ ↦ hu hu'⟩,
                    fun ⟨he, hnot⟩ ↦ ⟨he, fun hu ↦ ?_, fun hv ↦ ?_⟩⟩
                  · have hv_mem : v ∈ H.neighborFinset u := by rw [mem_neighborFinset]; exact he
                    rcases hu with rfl | rfl
                    · rw [hnbra_eq, Finset.mem_singleton] at hv_mem
                      exact hnot ⟨.inl rfl, .inr hv_mem⟩
                    · rw [hnbrb_eq, Finset.mem_singleton] at hv_mem
                      exact hnot ⟨.inr rfl, .inl hv_mem⟩
                  · have hu_mem : u ∈ H.neighborFinset v := by
                      rw [mem_neighborFinset]; exact he.symm
                    rcases hv with rfl | rfl
                    · rw [hnbra_eq, Finset.mem_singleton] at hu_mem
                      exact hnot ⟨.inr hu_mem, .inl rfl⟩
                    · rw [hnbrb_eq, Finset.mem_singleton] at hu_mem
                      exact hnot ⟨.inl hu_mem, .inr rfl⟩
              have hpart := Finset.sum_filter_add_sum_filter_not H.edgeFinset
                (fun w ↦ ∀ u ∈ w, u ∈ S) (fun _ ↦ 1)
              simp only [Finset.sum_const, smul_eq_mul, mul_one] at hpart
              rw [hH₁_eq, hH₂_eq, h2_eq, hpart]
            by_cases h1 : (k - 1) * S.card < 2 * H₁.edgeFinset.card
            · obtain ⟨a', b', p', hp', hlen'⟩ := ih S.card (by omega) H₁ hk1 hS_fcard h1
              exact ⟨a'.1, b'.1, p'.map (Embedding.induce (S : Set α)).toHom,
                hp'.map Subtype.val_injective, by rw [← hlen']; exact Walk.length_map _ _⟩
            · have h2 : (k - 1) * (m - S.card) < 2 * H₂.edgeFinset.card := by
                have hmul : (k - 1) * m = (k - 1) * S.card + (k - 1) * (m - S.card) := by
                  rw [← Nat.mul_add, Nat.add_sub_cancel' (by omega : S.card ≤ m)]
                omega
              obtain ⟨a', b', p', hp', hlen'⟩ := ih (m - S.card) (by omega) H₂ hk1 hSc_fcard h2
              exact ⟨a'.1, b'.1, p'.map (Embedding.induce (S : Set α)ᶜ).toHom,
                hp'.map Subtype.val_injective, by rw [← hlen']; exact Walk.length_map _ _⟩
          · let A : Finset (Fin L) := Finset.univ.filter fun i ↦ H.Adj a (p.getVert (i.val + 1))
            let B : Finset (Fin L) := Finset.univ.filter fun i ↦ H.Adj (p.getVert i.val) b
            have hcardA : H.degree a = #A := by
              rw [← card_neighborFinset_eq_degree]; symm
              refine Finset.card_bij (fun i _ ↦ p.getVert (i.val + 1))
                (fun i hi ↦ by rw [mem_neighborFinset]; exact (Finset.mem_filter.mp hi).2)
                (fun i _ j _ hij ↦ Fin.ext (by
                  have := hp.getVert_injOn (by dsimp; omega) (by dsimp; omega) hij; omega))
                fun w hw ↦ ?_
              obtain ⟨t, ht_eq, ht⟩ := Walk.mem_support_iff_exists_getVert.mp
                (List.mem_of_mem_tail (List.mem_toFinset.mp (hnbr_a hw)))
              rw [mem_neighborFinset, ← ht_eq] at hw
              have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hw)
              exact ⟨⟨t - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simpa [Nat.sub_add_cancel ht1]⟩, by simp [Nat.sub_add_cancel ht1, ht_eq]⟩
            have hcardB : H.degree b = #B := by
              rw [← card_neighborFinset_eq_degree]; symm
              refine Finset.card_bij (fun i _ ↦ p.getVert i.val)
                (fun i hi ↦ by rw [mem_neighborFinset]; exact ((Finset.mem_filter.mp hi).2).symm)
                (fun i _ j _ hij ↦ Fin.ext (hp.getVert_injOn i.isLt.le j.isLt.le hij))
                fun w hw ↦ ?_
              obtain ⟨t, ht_eq, ht⟩ := Walk.mem_support_iff_exists_getVert.mp
                (List.mem_of_mem_dropLast (List.mem_toFinset.mp (hnbr_b hw)))
              rw [mem_neighborFinset, ← ht_eq] at hw
              have ht_lt : t < L := by
                rcases ht.eq_or_lt with rfl | hlt
                exacts [absurd (Walk.getVert_length p ▸ hw) H.irrefl, hlt]
              exact ⟨⟨t, ht_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.symm⟩, ht_eq⟩
            have hinter_pos : 0 < #(A ∩ B) := by
              have hunion : #(A ∪ B) ≤ L :=
                (Finset.card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin L)
              have hL_le : L ≤ k - 1 := by omega
              have hsum := Finset.card_union_add_card_inter A B; omega
            obtain ⟨i, hi⟩ := Finset.card_pos.mp hinter_pos
            rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter] at hi
            have hi_le : i.val ≤ p.length := i.isLt.le
            have hip1_le : i.val + 1 ≤ p.length := i.isLt
            have hdisj : (p.take i.val).support.Disjoint (p.drop (i.val + 1)).support := by
              have hnd := hp.support_nodup
              rw [← List.take_append_drop (i.val + 1) p.support, List.nodup_append'] at hnd
              intro w hwP hwQ; rw [Walk.support_take] at hwP
              rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hip1_le] at hwQ
              exact hnd.2.2 hwP hwQ
            have hne_sym : s(a, p.getVert (i.val + 1)) ≠ s(b, p.getVert i.val) := fun hsym ↦ by
              rcases Sym2.eq_iff.mp hsym with ⟨hab_eq, _⟩ | ⟨ha_eq, hb_eq⟩
              · have ha0 : p.getVert 0 = p.getVert p.length := by simpa using hab_eq
                have := hp.getVert_injOn (Nat.zero_le p.length) (Nat.le_refl p.length) ha0; omega
              · have hi0 : i.val = 0 := (hp.getVert_eq_start_iff hi_le).mp ha_eq.symm
                have hip : i.val + 1 = p.length := (hp.getVert_eq_end_iff hip1_le).mp hb_eq
                omega
            let cyc : H.Walk a a := Walk.cons hi.1.2
              ((p.drop (i.val + 1)).append (Walk.cons hi.2.2.symm (p.take i.val).reverse))
            have hcyc : cyc.IsCycle :=
              (hp.take i.val).isCycle_cons_append_cons_reverse (hp.drop (i.val + 1)) hdisj
                hi.1.2 hi.2.2.symm hne_sym
            have hcyc_len : cyc.length = L + 1 := by
              simp only [cyc, Walk.length_cons, Walk.length_append, Walk.length_reverse,
                Walk.take_length, Walk.drop_length, L]
              have hmin : i.val ⊓ p.length = i.val := Nat.min_eq_left hi_le; omega
            have hcyc_supp : ∀ w : α, w ∈ cyc.support ↔ w ∈ p.support := fun w ↦ by
              simp only [cyc, Walk.support_cons, List.mem_cons, Walk.mem_support_append_iff,
                Walk.support_reverse, List.mem_reverse]
              refine ⟨?_, fun hw ↦ ?_⟩
              · rintro (rfl | hw | rfl | hw)
                exacts [p.start_mem_support,
                  List.mem_of_mem_drop (by rwa [Walk.drop_support_eq_support_drop_min] at hw),
                  p.end_mem_support,
                  List.mem_of_mem_take (by rwa [Walk.support_take] at hw)]
              · obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hw
                by_cases hti : t ≤ i.val
                · right; right; right; rw [Walk.support_take, List.mem_take_iff_getElem]
                  exact ⟨t, by simp; omega, by rw [Walk.support_getElem_eq_getVert]⟩
                · right; left
                  rw [Walk.drop_support_eq_support_drop_min, Nat.min_eq_left hip1_le,
                    List.mem_drop_iff_getElem]
                  exact ⟨t - (i.val + 1), by rw [Walk.length_support]; omega,
                    by rw [Walk.support_getElem_eq_getVert]; congr 1; omega⟩
            have hex_out : ∃ w : α, w ∉ p.support := by
              by_contra hall; push Not at hall
              have hc1 : (Finset.univ : Finset α).card ≤ p.support.toFinset.card :=
                Finset.card_le_card fun w _ ↦ List.mem_toFinset.mpr (hall w)
              have hc2 : p.support.toFinset.card ≤ L + 1 :=
                (List.toFinset_card_le p.support).trans (by simp [L])
              rw [Finset.card_univ, hcard] at hc1; omega
            obtain ⟨w₀, hw₀⟩ := hex_out
            obtain ⟨q, _⟩ := hconn.exists_isPath w₀ a
            obtain ⟨z, Bw, _, _, hzP, hBnot, _⟩ :=
              Walk.exists_eq_append_of_exists_mem_support p.support.toFinset q
                ⟨a, q.end_mem_support, List.mem_toFinset.mpr p.start_mem_support⟩
            have hBnil : ¬ Bw.Nil := fun hnil ↦ hw₀ (hnil.eq ▸ List.mem_toFinset.mp hzP)
            let y := Bw.penultimate
            have hyz : H.Adj y z := Bw.adj_penultimate hBnil
            have hy_not_p : y ∉ p.support := by
              have := hBnot y (List.mem_of_mem_dropLast (Bw.penultimate_mem_dropLast_support hBnil))
                hyz.ne
              rwa [List.mem_toFinset] at this
            have hz_cyc : z ∈ cyc.support := (hcyc_supp z).mpr (List.mem_toFinset.mp hzP)
            let cyc' := cyc.rotate z hz_cyc
            have hcyc'_len : cyc'.length = L + 1 := by rw [Walk.length_rotate, hcyc_len]
            have hy_not_cyc' : y ∉ cyc'.dropLast.support := fun hmem ↦ by
              have hnot_nil : ¬ cyc'.Nil := by
                rw [Walk.not_nil_iff_lt_length, hcyc'_len]; omega
              have h1 : y ∈ cyc'.support := by
                rw [← cyc'.support_dropLast_concat hnot_nil]
                exact List.mem_append.mpr (.inl hmem)
              rw [Walk.mem_support_rotate_iff] at h1
              exact hy_not_p ((hcyc_supp y).mp h1)
            have hlonger := hmax y cyc'.penultimate (Walk.cons hyz cyc'.dropLast)
              ((hcyc.rotate hz_cyc).isPath_dropLast.cons hy_not_cyc')
            rw [Walk.length_cons, Walk.length_dropLast, hcyc'_len] at hlonger; omega
    · rw [connected_iff_exists_forall_reachable] at hconn; push Not at hconn
      obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by rw [hcard]; exact hm_pos)
      obtain ⟨b₀, hb₀⟩ := hconn a₀
      let S : Finset α := Finset.univ.filter fun u ↦ H.Reachable a₀ u
      have hSne : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl a₀⟩⟩
      have hSne_univ : S ≠ Finset.univ :=
        fun huniv ↦ hb₀ (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ b₀)).2
      have hno_cross : ∀ u ∈ S, ∀ v ∉ S, ¬ H.Adj u v := fun u hu v hv hadj ↦
        hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hu).2.trans hadj.reachable⟩)
      let _ : Fintype ↥(S : Set α) := Fintype.ofFinite _
      let _ : Fintype ↥(S : Set α)ᶜ := Fintype.ofFinite _
      let H₁ := H.induce (S : Set α)
      let H₂ := H.induce (S : Set α)ᶜ
      have hScard_lt : S.card < m := by
        rw [← hcard, ← Finset.card_univ]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, hSne_univ⟩)
      have hScard_pos : 0 < S.card := hSne.card_pos
      have hS_fcard : Fintype.card ↥(S : Set α) = S.card := by
        have h1 : (S : Set α).ncard = S.card := Set.ncard_coe_finset S
        rw [← Set.fintypeCard_eq_ncard] at h1
        exact (congrArg (@Fintype.card ↥(S : Set α))
          (Subsingleton.elim ‹Fintype ↥(S : Set α)› (Fintype.ofFinite _))).trans h1
      have hSc_fcard : Fintype.card ↥(S : Set α)ᶜ = m - S.card := by
        rw [card_compl_of_ncard, hcard, Set.ncard_coe_finset]
      have hedges_split : H.edgeFinset.card = H₁.edgeFinset.card + H₂.edgeFinset.card := by
        rw [card_edgeFinset_induce_eq_filter]
        have h2_eq : H₂.edgeFinset.card =
            (H.edgeFinset.filter fun e ↦ ¬ ∀ v ∈ e, v ∈ S).card := by
          have hsub : (H.edgeFinset.filter fun e ↦ ¬ ∀ v ∈ e, v ∈ S) =
              (H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ Finset.univ \ S) := by
            ext e; induction e using Sym2.ind with
            | h u v =>
              simp only [Finset.mem_filter, mem_edgeFinset, mem_edgeSet, Sym2.mem_iff,
                forall_eq_or_imp, forall_eq, not_and_or, Finset.mem_sdiff, Finset.mem_univ,
                true_and, and_congr_right_iff]
              intro huv
              exact ⟨fun h ↦ by
                rcases h with hu | hv
                · exact ⟨hu, fun hvS ↦ hno_cross v hvS u hu huv.symm⟩
                · exact ⟨fun huS ↦ hno_cross u huS v hv huv, hv⟩,
                fun ⟨hu, _⟩ ↦ .inl hu⟩
          have hfin_eq : (H.induce ((Finset.univ \ S : Finset α) : Set α)).edgeFinset.card =
              H₂.edgeFinset.card := by
            let isoSet : H.induce ((Finset.univ \ S : Finset α) : Set α) ≃g H₂ :=
              { toEquiv := Equiv.subtypeEquivRight (fun _ ↦ by simp)
                map_rel_iff' := Iff.rfl }
            exact isoSet.card_edgeFinset_eq
          rw [hsub, ← card_edgeFinset_induce_eq_filter, hfin_eq]
        have hpart := Finset.sum_filter_add_sum_filter_not H.edgeFinset
          (fun e ↦ ∀ v ∈ e, v ∈ S) (fun _ ↦ 1)
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hpart
        rw [h2_eq, hpart]
      by_cases h1 : (k - 1) * S.card < 2 * H₁.edgeFinset.card
      · obtain ⟨a', b', p', hp', hlen'⟩ := ih S.card hScard_lt H₁ hk1 hS_fcard h1
        exact ⟨a'.1, b'.1, p'.map (Embedding.induce (S : Set α)).toHom,
          hp'.map Subtype.val_injective, by rw [← hlen']; exact Walk.length_map _ _⟩
      · have h2 : (k - 1) * (m - S.card) < 2 * H₂.edgeFinset.card := by
          have hmul : (k - 1) * m = (k - 1) * S.card + (k - 1) * (m - S.card) := by
            rw [← Nat.mul_add, Nat.add_sub_cancel' hScard_lt.le]
          omega
        obtain ⟨a', b', p', hp', hlen'⟩ := ih (m - S.card) (by omega) H₂ hk1 hSc_fcard h2
        exact ⟨a'.1, b'.1, p'.map (Embedding.induce (S : Set α)ᶜ).toHom,
          hp'.map Subtype.val_injective, by rw [← hlen']; exact Walk.length_map _ _⟩

private lemma cycle_getVert_eq_of_path_edges {W : Type*}
    {G : SimpleGraph W} {a b : W} (p : G.Walk a b) (hp : p.IsPath)
    {c : G.Walk b b} (hc : c.IsCycle) (hplen : p.length + 2 ≤ c.length)
    (hmem : ∀ ⦃u v : W⦄, s(u, v) ∈ p.edges → s(u, v) ∈ c.edges)
    (h1 : c.getVert 1 = p.getVert (p.length - 1)) :
    ∀ j ≤ p.length, c.getVert j = p.getVert (p.length - j)
  | 0, _ => by simp [Walk.getVert_zero, Walk.getVert_length]
  | 1, _ => h1
  | j + 2, hj => by
    classical
    have ih1 := cycle_getVert_eq_of_path_edges p hp hc hplen hmem h1 (j + 1) (by omega)
    have ih0 := cycle_getVert_eq_of_path_edges p hp hc hplen hmem h1 j (by omega)
    let u := p.getVert (p.length - (j + 1))
    let w := p.getVert (p.length - (j + 2))
    have he_mem : s(w, u) ∈ p.edges := by
      have hmem_e := List.getElem_mem
        (show p.length - (j + 2) < p.edges.length by rw [Walk.length_edges]; omega)
      rw [p.getElem_edges] at hmem_e
      have hidx1 : p.length - (j + 2) + 1 = p.length - (j + 1) := by omega
      simpa [w, u, hidx1] using hmem_e
    have he_c : s(u, w) ∈ c.edges := by rw [Sym2.eq_swap]; exact hmem he_mem
    obtain ⟨m, hm, hmeq⟩ := (Walk.mk_mem_edges_iff_exists c).mp he_c
    have hprev_ne : c.getVert j ≠ w := fun heq ↦ by
      rw [ih0] at heq
      have := hp.getVert_injOn (by simp) (by simp) heq; omega
    have hinj := hc.getVert_injOn
    have hidx_eq : ∀ idx ≤ c.length, c.getVert idx = c.getVert (j + 1) →
        idx = j + 1 := fun idx hle heq ↦ by
      by_cases h0 : idx = 0
      · subst h0
        have hlen_eq : c.getVert c.length = c.getVert (j + 1) :=
          (c.getVert_length.trans c.getVert_zero.symm).trans heq
        have := hinj (by simp; omega) (by simp; omega) hlen_eq; omega
      · exact hinj (by simp; omega) (by simp; omega) heq
    rcases Sym2.eq_iff.mp hmeq with ⟨hmu, hmw⟩ | ⟨hmw, hmu⟩
    · have hm_eq : m = j + 1 := hidx_eq m hm.le (hmu.trans ih1.symm)
      subst hm_eq; exact hmw
    · have hm1_eq : m + 1 = j + 1 := hidx_eq (m + 1) hm (hmu.trans ih1.symm)
      have hm_eq : m = j := by omega
      subst hm_eq; exact absurd hmw hprev_ne

private lemma not_isKEdgeHamiltonian_of_isPath_and_not_induce
    {W : Type*} [Fintype W] [DecidableEq W] {H G' : SimpleGraph W} (hG'H : G' ≤ H)
    {n k : ℕ} (hk1 : 1 ≤ k) (hn_card : Fintype.card W = n) (hnk : k + 3 ≤ n)
    {ua ub : W} (p : G'.Walk ua ub) (hp : p.IsPath) (hp_len : p.length = k)
    (hub_adj : ∀ w : W, w ∉ p.support.dropLast.toFinset → w ≠ ub → H.Adj ub w)
    (hnot_ham : ∀ [Fintype ↥(p.support.dropLast.toFinset : Set W)ᶜ],
      ¬ (H.induce (p.support.dropLast.toFinset : Set W)ᶜ).IsHamiltonian) :
    ¬ IsKEdgeHamiltonian G' k := by
  let F : SimpleGraph W := SimpleGraph.fromEdgeSet p.edges.toFinset
  have hFG' : F ≤ G' := fun u v huv ↦ by
    rw [fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset] at huv
    exact p.edges_subset_edgeSet huv.1
  have hF_edge : ∀ u v : W, F.Adj u v →
      ∃ j < p.length, s(p.getVert j, p.getVert (j + 1)) = s(u, v) := fun u v huv ↦ by
    rw [fromEdgeSet_adj, Finset.mem_coe, List.mem_toFinset, Walk.mk_mem_edges_iff_exists] at huv
    exact huv.1
  have hF_nbr_sub : ∀ {i : ℕ} (hi : i ≤ p.length) {w : W},
      F.Adj (p.getVert i) w → w = p.getVert (i + 1) ∨ w = p.getVert (i - 1) := by
    intro i hi w hw
    obtain ⟨j, hj, hjeq⟩ := hF_edge _ _ hw
    rcases Sym2.eq_iff.mp hjeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl (by rw [← h2, hp.getVert_injOn (by simp; omega) (by simp; omega) h1])
    · have hj1i := hp.getVert_injOn (by simp; omega) (by simp; omega) h2
      exact .inr (by rw [← h1, ← hj1i, Nat.add_sub_cancel])
  have hFlf : IsLinearForest F := by
    refine ⟨fun x c hc ↦ ?_, fun v ↦ ?_⟩
    · have hc_verts : ∀ w ∈ c.support, ∃ i ≤ p.length, p.getVert i = w := fun w hw ↦ by
        obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hw
        have hlen3 := hc.three_le_length
        have ht' : ∃ t' < c.length, c.getVert t' = c.getVert t := by
          rcases ht.eq_or_lt with rfl | hlt
          exacts [⟨0, by omega, by rw [Walk.getVert_length, Walk.getVert_zero]⟩, ⟨t, hlt, rfl⟩]
        obtain ⟨t', ht', heq⟩ := ht'
        obtain ⟨j, hj, hjeq⟩ := hF_edge _ _ (c.adj_getVert_succ ht')
        rcases Sym2.eq_iff.mp hjeq with ⟨h1, _⟩ | ⟨_, h2⟩
        exacts [⟨j, by omega, h1.trans heq⟩, ⟨j + 1, by omega, h2.trans heq⟩]
      let I : Finset ℕ := (Finset.range (p.length + 1)).filter fun i ↦ p.getVert i ∈ c.support
      have hIne : I.Nonempty := by
        obtain ⟨i₀, hi₀, hix⟩ := hc_verts x c.start_mem_support
        exact ⟨i₀, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi₀), hix ▸ c.start_mem_support⟩⟩
      let imax := I.max' hIne
      have himax_mem := Finset.mem_filter.mp (Finset.max'_mem I hIne)
      have himax_le : imax ≤ p.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp himax_mem.1)
      obtain ⟨t, ht_eq, ht⟩ := Walk.mem_support_iff_exists_getVert.mp himax_mem.2
      have hlen3 := hc.three_le_length
      have hex_t' : ∃ t' < c.length, c.getVert t' = p.getVert imax := by
        rcases ht.eq_or_lt with rfl | hlt
        exacts [⟨0, by omega, by rw [c.getVert_zero, ← c.getVert_length, ht_eq]⟩, ⟨t, hlt, ht_eq⟩]
      obtain ⟨t', ht', hct'⟩ := hex_t'
      have hadj1 : F.Adj (p.getVert imax) (c.getVert (t' + 1)) := hct' ▸ c.adj_getVert_succ ht'
      let prev := if t' = 0 then c.length - 1 else t' - 1
      have hprev_lt : prev < c.length := by by_cases ht0 : t' = 0 <;> simp [prev, ht0] <;> omega
      have hprev_succ : prev + 1 = if t' = 0 then c.length else t' := by
        by_cases ht0 : t' = 0 <;> simp [prev, ht0] <;> omega
      have hadj2 : F.Adj (p.getVert imax) (c.getVert prev) := by
        have hadj := c.adj_getVert_succ hprev_lt; rw [hprev_succ] at hadj
        by_cases ht0 : t' = 0
        · simp only [ht0, ↓reduceIte, Walk.getVert_length] at hadj
          have hx_eq : x = p.getVert imax :=
            (c.getVert_zero.symm.trans (congrArg c.getVert ht0.symm)).trans hct'
          have hadj' : F.Adj (c.getVert prev) (p.getVert imax) := by rw [← hx_eq]; exact hadj
          exact hadj'.symm
        · simp only [ht0, ↓reduceIte, hct'] at hadj; exact hadj.symm
      have hw12_ne : c.getVert (t' + 1) ≠ c.getVert prev := fun heq ↦ by
        by_cases hprev0 : prev = 0
        · have heq' : c.getVert (t' + 1) = c.getVert c.length :=
            heq.trans ((congrArg c.getVert hprev0).trans
              (c.getVert_zero.trans c.getVert_length.symm))
          have hidx := hc.getVert_injOn (x₁ := t' + 1) (x₂ := c.length)
            (by simp; omega) (by simp; omega) heq'
          by_cases ht0 : t' = 0 <;> simp [prev, ht0] at hprev0 <;> omega
        · have hidx := hc.getVert_injOn (x₁ := t' + 1) (x₂ := prev)
            (by simp; omega) (by simp; omega) heq
          by_cases ht0 : t' = 0 <;> simp [prev, ht0] at hidx <;> omega
      have hsucc_mem : p.getVert (imax + 1) ∈ c.support := by
        rcases hF_nbr_sub himax_le hadj1 with h1 | h1
        · exact h1 ▸ Walk.getVert_mem_support c (t' + 1)
        · rcases hF_nbr_sub himax_le hadj2 with h2 | h2
          · exact h2 ▸ Walk.getVert_mem_support c prev
          · exact absurd (h1.trans h2.symm) hw12_ne
      have himax_lt : imax < p.length := by
        by_contra hnot; have himax_eq : imax = p.length := by omega
        have hlen_p : p.getVert (p.length + 1) = p.getVert p.length :=
          (p.getVert_of_length_le (Nat.le_succ _)).trans p.getVert_length.symm
        have h1_prev : c.getVert (t' + 1) = p.getVert (p.length - 1) := by
          rcases hF_nbr_sub himax_le hadj1 with h1 | h1
          · rw [himax_eq] at h1; rw [h1, hlen_p, ← himax_eq] at hadj1; exact (F.irrefl hadj1).elim
          · simpa [himax_eq] using h1
        have h2_prev : c.getVert prev = p.getVert (p.length - 1) := by
          rcases hF_nbr_sub himax_le hadj2 with h2 | h2
          · rw [himax_eq] at h2; rw [h2, hlen_p, ← himax_eq] at hadj2; exact (F.irrefl hadj2).elim
          · simpa [himax_eq] using h2
        exact hw12_ne (h1_prev.trans h2_prev.symm)
      have := Finset.le_max' I (imax + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc_mem⟩)
      omega
    · by_cases hv_ex : ∃ i ≤ p.length, p.getVert i = v
      · obtain ⟨i, hi, rfl⟩ := hv_ex
        have hsub : F.neighborSet (p.getVert i) ⊆
            ({p.getVert (i + 1), p.getVert (i - 1)} : Set _) := fun w hw ↦ by
          rcases hF_nbr_sub hi hw with h | h <;> simp [h]
        exact ((Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert _)).trans
          (Set.ncard_insert_le _ _)).trans (by simp)
      · have hemp : F.neighborSet v = ∅ := Set.eq_empty_of_forall_notMem fun w hw ↦ by
          obtain ⟨j, hj, hjeq⟩ := hF_edge v w hw
          rcases Sym2.eq_iff.mp hjeq with ⟨h1, _⟩ | ⟨_, h2⟩
          exacts [hv_ex ⟨j, by omega, h1⟩, hv_ex ⟨j + 1, by omega, h2⟩]
        simp [hemp]
  have hFk : F.edgeSet.ncard ≤ k := by
    have hsub : F.edgeSet ⊆ (p.edges.toFinset : Set _) := fun e he ↦ by
      induction e using Sym2.ind with
      | h u v => rw [mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe] at he; exact he.1
    exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_coe_finset _).le).trans
      ((List.toFinset_card_le p.edges).trans (by simp [hp_len]))
  intro hG'_keh
  obtain ⟨_, c₀, hc₀, hFc₀⟩ := hG'_keh F hFG' hFlf hFk
  have hmem_p : ∀ ⦃u v : W⦄, s(u, v) ∈ p.edges → s(u, v) ∈ c₀.edges := fun u v huv ↦
    hFc₀ (by
      rw [fromEdgeSet_adj]
      exact ⟨Finset.mem_coe.mpr (List.mem_toFinset.mpr huv),
        G'.ne_of_adj (p.edges_subset_edgeSet huv)⟩)
  let Sfin : Finset W := p.support.dropLast.toFinset
  have hSfin_card : Sfin.card = k := by
    rw [List.toFinset_card_of_nodup (hp.support_nodup.sublist (List.dropLast_sublist _)),
      List.length_dropLast, Walk.length_support, hp_len]; simp
  have hb_mem_c₀ : ub ∈ c₀.support := hc₀.mem_support _
  let c₁ := c₀.rotate ub hb_mem_c₀
  have hc₁ : c₁.IsHamiltonianCycle := hc₀.rotate hb_mem_c₀
  have hmem_c₁ : ∀ ⦃u v : W⦄, s(u, v) ∈ p.edges → s(u, v) ∈ c₁.edges :=
    fun u v huv ↦ (c₀.rotate_edges ub hb_mem_c₀).mem_iff.mpr (hmem_p huv)
  have hprev_edge : s(ub, p.getVert (k - 1)) ∈ c₁.edges := by
    have he_p := List.getElem_mem
      (show k - 1 < p.edges.length by rw [Walk.length_edges, hp_len]; omega)
    rw [p.getElem_edges] at he_p
    have hgetk : p.getVert (k - 1 + 1) = ub := by
      rw [show k - 1 + 1 = p.length by omega, Walk.getVert_length]
    rw [hgetk, Sym2.eq_swap] at he_p; exact hmem_c₁ he_p
  have hc₁_cases :
      c₁.getVert 1 = p.getVert (k - 1) ∨ c₁.reverse.getVert 1 = p.getVert (k - 1) := by
    rcases hc₁.isCycle.isPath_dropLast.eq_snd_or_eq_penultimate_of_start_mem_edges hprev_edge with
      hsnd | hpen
    exacts [.inl hsnd.symm, .inr ((Walk.getVert_reverse c₁ 1).trans hpen.symm)]
  have hfrom_cycle : ∀ c : G'.Walk ub ub, c.IsHamiltonianCycle →
      (∀ ⦃u v : W⦄, s(u, v) ∈ p.edges → s(u, v) ∈ c.edges) →
      c.getVert 1 = p.getVert (k - 1) → False := by
    intro c hc hmem_c h1
    have hlen_c : c.length = n := by rw [hc.length_eq, hn_card]
    have hget_path : ∀ j ≤ k, c.getVert j = p.getVert (k - j) := fun j hj ↦ by
      have := cycle_getVert_eq_of_path_edges p hp hc.isCycle (by omega) hmem_c
        (by simpa [hp_len] using h1) j (by omega)
      simpa [hp_len] using this
    let Sset : Set W := (Sfin : Set _)
    let _ : Fintype ↥Ssetᶜ := Fintype.ofFinite _
    have hnot_S_of_gt : ∀ m, k + 1 ≤ m → m ≤ n → c.getVert m ∉ Sfin := by
      intro m hkm hmn hmem
      obtain ⟨j, hj_len, hj_get⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hmem)
      rw [List.length_dropLast, Walk.length_support, hp_len] at hj_len
      rw [List.getElem_dropLast, ← Walk.getVert_eq_support_getElem p (by omega)] at hj_get
      have hcm : c.getVert m = c.getVert (k - j) := by
        rw [← hj_get, hget_path (k - j) (by omega)]; congr 1; omega
      by_cases hmn_eq : m = n
      · have hm0 : c.getVert c.length = c.getVert (k - j) :=
          (congrArg c.getVert (hlen_c.trans hmn_eq.symm)).trans hcm
        have := hc.isCycle.getVert_injOn (x₁ := c.length) (x₂ := k - j)
          (by simp; omega) (by simp; omega) hm0
        omega
      · have := hc.isCycle.getVert_injOn (x₁ := m) (x₂ := k - j)
          (by simp; omega) (by simp; omega) hcm
        omega
    let q := (c.drop k).tail
    have hdrop_not_nil : ¬ (c.drop k).Nil := by rw [Walk.nil_drop_iff, hlen_c]; omega
    have hq_len : q.length = n - k - 1 := by
      simp only [q, Walk.length_tail, Walk.drop_length, hlen_c]
    have hq_supp_not_S : ∀ w ∈ q.support, w ∉ Sfin := fun w hw ↦ by
      obtain ⟨t, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hw
      rw [Walk.getVert_tail, Walk.drop_getVert]
      exact hnot_S_of_gt (k + (t + 1)) (by omega) (by omega)
    have hq_path : q.IsPath := (hc.isCycle.isPath_drop (by omega : 0 < k)).tail
    have h1_snd : (c.drop k).getVert 1 = (c.drop k).snd := by
      conv_lhs => rw [← (c.drop k).cons_tail_eq hdrop_not_nil]
      simp [Walk.getVert_zero]
    rw [Walk.drop_getVert] at h1_snd
    have hq_start_ne_end : (c.drop k).snd ≠ ub := fun hst ↦ by
      have h0 : c.getVert c.length = c.getVert (k + 1) :=
        c.getVert_length.trans (h1_snd.trans hst).symm
      have := hc.isCycle.getVert_injOn (x₁ := c.length) (x₂ := k + 1)
        (by simp; omega) (by simp; omega) h0
      omega
    let qTr : H.Walk (c.drop k).snd ub :=
      q.transfer H (fun e he ↦ edgeSet_mono hG'H (q.edges_subset_edgeSet he))
    let qH := qTr.induce Ssetᶜ (fun w hw ↦ hq_supp_not_S w (by rwa [Walk.support_transfer] at hw))
    have hadj_close : (H.induce Ssetᶜ).Adj
        ⟨ub, hq_supp_not_S _ q.end_mem_support⟩
        ⟨(c.drop k).snd, hq_supp_not_S _ q.start_mem_support⟩ :=
      hub_adj (c.drop k).snd (hq_supp_not_S _ q.start_mem_support) hq_start_ne_end
    let cycH := Walk.cons hadj_close qH
    have hcycH : cycH.IsHamiltonianCycle := by
      have hqH_path : qH.IsPath := by
        rw [Walk.isPath_def]
        have hattach : ∀ (l : List W) (hp : ∀ x ∈ l, x ∈ Ssetᶜ),
            (l.attachWith (· ∈ Ssetᶜ) hp).map Subtype.val = l := fun l ↦ by
          induction l with | nil => intro _; rfl | cons a t ih => intro hp; simp [ih]
        have hmap : qH.support.map Subtype.val = q.support := by
          simp only [qH, qTr, Walk.support_induce, Walk.support_transfer]; exact hattach q.support _
        exact List.Nodup.of_map Subtype.val (by rw [hmap]; exact hq_path.support_nodup)
      have hqH_len : qH.length = n - k - 1 := by
        rw [← Walk.length_map (Embedding.induce Ssetᶜ).toHom]; simp [qH, qTr, hq_len]
      have hcycH_is : cycH.IsCycle := by
        rw [Walk.cons_isCycle_iff]
        refine ⟨hqH_path, fun hmem ↦ ?_⟩
        have he0 : s(⟨ub, hq_supp_not_S _ q.end_mem_support⟩,
            ⟨(c.drop k).snd, hq_supp_not_S _ q.start_mem_support⟩) =
            s(qH.getVert 0, qH.getVert qH.length) := by
          rw [Walk.getVert_zero, Walk.getVert_length, Sym2.eq_swap]
        rw [he0] at hmem
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := (Walk.mk_mem_edges_iff_exists qH).mp hmem
        have hqH2 : 2 ≤ qH.length := by omega
        rcases Sym2.eq_iff.mp hidx_eq with ⟨h1, h1'⟩ | ⟨h2, _⟩
        · have h0 := hqH_path.getVert_injOn (x₁ := idx) (x₂ := 0) (by simp; omega) (by simp) h1
          have h1_len := hqH_path.getVert_injOn (x₁ := idx + 1) (x₂ := qH.length)
            (by simp; omega) (by simp) h1'
          omega
        · have := hqH_path.getVert_injOn (x₁ := idx) (x₂ := qH.length) (by simp; omega) (by simp) h2
          omega
      have hcard_c : Fintype.card ↥Ssetᶜ = n - k := by
        rw [card_compl_of_ncard Sset, hn_card, Set.ncard_coe_finset Sfin, hSfin_card]
      refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hcycH_is, ?_⟩
      simp only [cycH, Walk.length_cons, hqH_len, hcard_c]; omega
    exact hnot_ham (fun _ ↦ ⟨_, cycH, hcycH⟩)
  rcases hc₁_cases with h1 | h1
  · exact hfrom_cycle c₁ hc₁ hmem_c₁ h1
  · exact hfrom_cycle c₁.reverse hc₁.reverse
      (fun u v huv ↦ by rw [Walk.edges_reverse, List.mem_reverse]; exact hmem_c₁ huv) h1

/-- **Lemma 4.1 (`\label{lem31}`, non-$k$-edge-Hamiltonicity of
$\mathcal{H}_{n,k,\delta}^{(1)}$)**: for `k + 2 ≤ δ` and `2 * δ + 1 ≤ n + k`, no graph in
`IsInHFamily1 n k δ` is `k`-edge-Hamiltonian. -/
theorem not_isKEdgeHamiltonian_of_isInHFamily1 {n k δ : ℕ}
    (hk : k + 2 ≤ δ) (hn : 2 * δ + 1 ≤ n + k) {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : IsInHFamily1 n k δ G) :
    ¬ IsKEdgeHamiltonian G k := by
  classical
  have hfinV : Finite V := by
    obtain ⟨_, _, _, ⟨iso⟩⟩ := hG; exact Finite.of_equiv _ iso.symm.toEquiv
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hk0 : k = 0
  · subst hk0
    have hn3 : 3 ≤ Fintype.card V := by
      obtain ⟨_, _, _, ⟨iso⟩⟩ := hG
      rw [Fintype.card_congr iso.toEquiv, card_HGraphVert (by omega) (by omega)]; omega
    rw [isKEdgeHamiltonian_zero_iff_isHamiltonian hn3, ← isKHamiltonian_zero_iff_isHamiltonian]
    exact not_isKHamiltonian_of_isInHFamily1 hk hn hG
  · obtain ⟨E', _, hcardE', ⟨iso⟩⟩ := hG
    have hk1 : 1 ≤ k := by omega
    rw [Iso.isKEdgeHamiltonian_iff iso k]
    let G' := (HGraph n k δ).deleteEdges (E' : Set _)
    let HY : SimpleGraph (Fin δ) :=
      { Adj := fun u v ↦ u ≠ v ∧ s(Sum.inl u, Sum.inl v) ∉ E'
        symm := ⟨fun _ _ ⟨hne, hm⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    have hHY_edges : (k - 1) * δ < 2 * HY.edgeFinset.card := by
      let emb : Sym2 (Fin δ) ↪ Sym2 (HGraphVert n k δ) :=
        ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
      have himg : HY.edgeFinset.map emb ∪ (E'.filter fun e ↦ ∀ v ∈ e, v ∈ hPartY n k δ) ⊇
          (⊤ : SimpleGraph (Fin δ)).edgeFinset.map emb := by
        intro e he; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_map.mp he
        induction e₀ using Sym2.ind with | h u v =>
          simp only [mem_edgeFinset, mem_edgeSet, top_adj, Finset.mem_union, Finset.mem_map, emb,
            Function.Embedding.coeFn_mk, Sym2.map_mk, Finset.mem_filter, Sym2.mem_iff,
            forall_eq_or_imp, forall_eq, mem_hPartY] at he₀ ⊢
          by_cases hmem : s(Sum.inl u, Sum.inl v) ∈ E'
          exacts [.inr ⟨hmem, ⟨u, rfl⟩, ⟨v, rfl⟩⟩, .inl ⟨s(u, v), ⟨he₀, hmem⟩, rfl⟩]
      have hcard_le := Finset.card_le_card himg
      have hcard_un := Finset.card_union_le
        (HY.edgeFinset.map emb) (E'.filter fun e ↦ ∀ v ∈ e, v ∈ hPartY n k δ)
      simp only [Finset.card_map, card_edgeFinset_top_eq_card_choose_two,
        Fintype.card_fin] at hcard_le hcard_un
      have hflt_le := Finset.card_filter_le E' (fun e ↦ ∀ v ∈ e, v ∈ hPartY n k δ)
      have hch := two_mul_choose_two_sub δ
      have h4E' : 4 * E'.card ≤ δ * (δ - k) := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right (show 2 * (k - 1) + (δ - k) < 2 * (δ - 1) by omega)
        (by omega : 0 < δ)
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (δ - k) δ, Nat.mul_assoc,
        Nat.mul_comm (δ - 1) δ] at hmul; omega
    obtain ⟨ya, yb, pY, hpY, hpY_len⟩ :=
      exists_isPath_length_eq_of_two_mul_card_edgeFinset_gt δ HY hk1 (Fintype.card_fin δ) hHY_edges
    let φ : HY →g G' :=
      { toFun := Sum.inl, map_rel' := fun {_ _} huv ↦ deleteEdges_adj.mpr ⟨by simp [huv.1], huv.2⟩ }
    let p : G'.Walk (.inl ya) (.inl yb) := pY.map φ
    have hp : p.IsPath := hpY.map Sum.inl_injective
    have hp_len : p.length = k := by simp [p, hpY_len]
    have hSfin_card : p.support.dropLast.toFinset.card = k := by
      rw [List.toFinset_card_of_nodup (hp.support_nodup.sublist (List.dropLast_sublist _)),
        List.length_dropLast, Walk.length_support, hp_len]; simp
    have hS_sub_Y : p.support.dropLast.toFinset ⊆ hPartY n k δ := fun v hv ↦ by
      have hv_supp := List.mem_of_mem_dropLast (List.mem_toFinset.mp hv)
      rw [Walk.support_map, List.mem_map] at hv_supp; obtain ⟨_, _, rfl⟩ := hv_supp; simp [φ]
    exact not_isKEdgeHamiltonian_of_isPath_and_not_induce (deleteEdges_le _) hk1
      (card_HGraphVert (by omega) (by omega)) (by omega) p hp hp_len
      (fun w _ hne ↦ by
        rcases w with y' | (z' | x')
        · simp only [HGraph_adj_inl, ne_eq]; exact fun heq ↦ hne (congrArg Sum.inl heq.symm)
        · simp
        · simp)
      (fun {_} ↦ not_isHamiltonian_HGraph_induce_compl hk hn _ hS_sub_Y hSfin_card)

/-- **Lemma 4.1 (`\label{lem31}`, sharp $k \ge 1$ repair on $\mathcal{L}_{n,k,\delta}^{(1)}$)**:
for `1 ≤ k`, `k < δ`, and `δ + 2 ≤ n`, any edge-deletion subgraph `(LGraph n k δ).deleteEdges E'`
whose induced subgraph on `lPartY n k δ` retains a Hamiltonian path is not `k`-edge-Hamiltonian. -/
theorem not_isKEdgeHamiltonian_LGraph_deleteEdges_of_induce_hasHamiltonianPath
    {n k δ : ℕ} (hk1 : 1 ≤ k) (hkδ : k < δ) (hn : δ + 2 ≤ n)
    {E' : Set (Sym2 (LGraphVert n k δ))}
    (hpath : (((LGraph n k δ).deleteEdges E').induce
      (lPartY n k δ : Set (LGraphVert n k δ))).HasHamiltonianPath) :
    ¬ IsKEdgeHamiltonian ((LGraph n k δ).deleteEdges E') k := by
  let G' := (LGraph n k δ).deleteEdges E'
  rw [hasHamiltonianPath_def] at hpath
  obtain ⟨ya, yb, pY, hpY⟩ := hpath
  let emb : G'.induce (lPartY n k δ : Set (LGraphVert n k δ)) ↪g G' :=
    Embedding.induce (lPartY n k δ : Set (LGraphVert n k δ))
  let p : G'.Walk ya.1 yb.1 := pY.map emb.toHom
  have hp : p.IsPath := hpY.isPath.map emb.injective
  have hsupp_univ : pY.support.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun u ↦ List.mem_toFinset.mpr (hpY.mem_support u)
  have hlen_pY : pY.support.length = k + 1 := by
    rw [← List.toFinset_card_of_nodup hpY.isPath.support_nodup, hsupp_univ, Finset.card_univ,
      Set.fintypeCard_eq_ncard, Set.ncard_coe_finset, card_lPartY]
  have hp_len : p.length = k := by
    have h1 := pY.length_support; rw [hlen_pY] at h1
    change (pY.map emb.toHom).length = k; rw [← Walk.length_map emb.toHom] at h1; omega
  obtain ⟨iyb, hyb_eq⟩ := mem_lPartY.mp yb.2
  have hp_supp_Y : ∀ v ∈ lPartY n k δ, v ∈ p.support := fun v hv ↦ by
    change v ∈ (pY.map emb.toHom).support
    rw [Walk.support_map, List.mem_map]; exact ⟨⟨v, hv⟩, hpY.mem_support ⟨v, hv⟩, rfl⟩
  have hsplit_p : p.support = p.support.dropLast ++ [yb.1] := by
    conv_lhs => rw [← List.dropLast_append_getLast (Walk.support_ne_nil p), Walk.getLast_support]
  have hyb_not_S : yb.1 ∉ p.support.dropLast.toFinset := fun hm ↦ by
    have hnd := hp.support_nodup; rw [hsplit_p, List.nodup_append] at hnd
    exact hnd.2.2 yb.1 (List.mem_toFinset.mp hm) yb.1 (List.mem_singleton.mpr rfl) rfl
  have hS_sub_Y : p.support.dropLast.toFinset ⊆ lPartY n k δ := fun v hv ↦ by
    have hv_supp : v ∈ (pY.map emb.toHom).support :=
      List.mem_of_mem_dropLast (List.mem_toFinset.mp hv)
    rw [Walk.support_map, List.mem_map] at hv_supp; obtain ⟨u, _, rfl⟩ := hv_supp; exact u.2
  refine not_isKEdgeHamiltonian_of_isPath_and_not_induce (deleteEdges_le _) hk1
    (card_LGraphVert (by omega) (by omega)) (by omega) p hp hp_len
    (fun w _ hne ↦ ?_) (fun {_} ↦ ?_)
  · rw [hyb_eq]
    rcases w with y' | zw
    · simp only [LGraph_adj_inl, ne_eq]
      exact fun heq ↦ hne (hyb_eq.symm ▸ congrArg Sum.inl heq.symm)
    · exact LGraph_adj_inl_inr iyb zw
  · let Sset : Set (LGraphVert n k δ) := (p.support.dropLast.toFinset : Set _)
    let y₀ : ↥Ssetᶜ := ⟨yb.1, hyb_not_S⟩
    let A : Finset ↥Ssetᶜ := Finset.univ.filter fun u ↦ u.1 ∈ lPartX n k δ
    let B : Finset ↥Ssetᶜ := Finset.univ.filter fun u ↦ u.1 ∈ lPartZ n k δ
    have hx₀_notS : (.inr (.inr ⟨0, by omega⟩) : LGraphVert n k δ) ∉ Sset := fun hm ↦ by
      have := hS_sub_Y hm; simp at this
    have hz₀_notS : (.inr (.inl ⟨0, by omega⟩) : LGraphVert n k δ) ∉ Sset := fun hm ↦ by
      have := hS_sub_Y hm; simp at this
    refine not_isHamiltonian_of_cut_vertex y₀ A B
      ⟨⟨.inr (.inr ⟨0, by omega⟩), hx₀_notS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      ⟨⟨.inr (.inl ⟨0, by omega⟩), hz₀_notS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      (by simp [y₀, A, hyb_eq]) (by simp [y₀, B, hyb_eq])
      (Finset.disjoint_left.mpr fun u huA huB ↦ by
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at huA huB
        exact Finset.disjoint_left.mp (disjoint_lPartZ_lPartX n k δ) huB huA)
      (fun w ↦ ?_) (fun a ha b hb hadj ↦ ?_)
    · rcases w with ⟨y | (z | x), hwS⟩
      · left; have hy_supp := hp_supp_Y (.inl y) (by simp)
        rw [hsplit_p, List.mem_append, List.mem_singleton] at hy_supp
        exact hy_supp.elim (fun hdl ↦ absurd (List.mem_toFinset.mpr hdl) hwS) fun heq ↦
          Subtype.ext heq
      · right; right; simp [B]
      · right; left; simp [A]
    · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, induce_adj] at ha hb hadj
      rcases mem_lPartX.mp ha with ⟨x, hx⟩; rcases mem_lPartZ.mp hb with ⟨z, hz⟩
      rw [hx, hz] at hadj; simp at hadj

/-- **Corollary to repaired Lemma 4.1 (`\label{lem31}` for $k \ge 1$)**: if `1 ≤ k`, `k < δ`,
`δ + 2 ≤ n`, and `E'` deletes no edge inside `lPartY n k δ`, then
`(LGraph n k δ).deleteEdges (E' : Set _)` is not `k`-edge-Hamiltonian. -/
theorem not_isKEdgeHamiltonian_LGraph_deleteEdges_of_forall_notMem_lPartY
    {n k δ : ℕ} (hk1 : 1 ≤ k) (hkδ : k < δ) (hn : δ + 2 ≤ n)
    {E' : Finset (Sym2 (LGraphVert n k δ))}
    (hnoY : ∀ u ∈ lPartY n k δ, ∀ v ∈ lPartY n k δ, s(u, v) ∉ E') :
    ¬ IsKEdgeHamiltonian ((LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ)))) k := by
  refine not_isKEdgeHamiltonian_LGraph_deleteEdges_of_induce_hasHamiltonianPath hk1 hkδ hn ?_
  have heq_top : (((LGraph n k δ).deleteEdges (E' : Set (Sym2 (LGraphVert n k δ)))).induce
      (lPartY n k δ : Set (LGraphVert n k δ))) = ⊤ := by
    ext a b
    obtain ⟨ya, hya⟩ := mem_lPartY.mp a.2; obtain ⟨yb, hyb⟩ := mem_lPartY.mp b.2
    simp only [induce_adj, deleteEdges_adj, Finset.mem_coe, top_adj, ne_eq]
    refine ⟨fun h hab ↦ (LGraph n k δ).ne_of_adj h.1 (congrArg Subtype.val hab), fun hab ↦ ⟨?_, ?_⟩⟩
    · rw [hya, hyb, LGraph_adj_inl]
      exact fun heq ↦ hab (Subtype.ext (hya.trans ((congrArg Sum.inl heq).trans hyb.symm)))
    · exact hnoY a.1 a.2 b.1 b.2
  have : Nonempty ↥(lPartY n k δ : Set (LGraphVert n k δ)) := ⟨⟨.inl ⟨0, by omega⟩, by simp⟩⟩
  rw [heq_top]; exact hasHamiltonianPath_top

/-- **Lemma 4.1 (`\label{lem31}`, $k = 0$ case on $\mathcal{L}_{n,0,\delta}^{(1)}$)**:
for `2 ≤ δ` and `2 * δ + 1 ≤ n`, no graph in `IsInLFamily1 n 0 δ` is `0`-edge-Hamiltonian. -/
theorem not_isKEdgeHamiltonian_zero_of_isInLFamily1 {n δ : ℕ}
    (hδ : 2 ≤ δ) (hn : 2 * δ + 1 ≤ n) {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hG : IsInLFamily1 n 0 δ G) :
    ¬ IsKEdgeHamiltonian G 0 := by
  have hfinV : Finite V := by
    obtain ⟨_, _, _, ⟨iso⟩⟩ := hG
    exact Finite.of_equiv _ iso.symm.toEquiv
  let _ : Fintype V := Fintype.ofFinite V
  have hn3 : 3 ≤ Fintype.card V := by
    obtain ⟨_, _, _, ⟨iso⟩⟩ := hG
    rw [Fintype.card_congr iso.toEquiv, card_LGraphVert (by omega) (by omega)]; omega
  rw [isKEdgeHamiltonian_zero_iff_isHamiltonian hn3, ← isKHamiltonian_zero_iff_isHamiltonian]
  exact not_isKHamiltonian_of_isInLFamily1 (k := 0) (by omega) (by omega) hG

private def g6Counterexample : SimpleGraph (LGraphVert 6 1 3) :=
  (LGraph 6 1 3).deleteEdges ({s(.inl 0, .inl 1)} : Finset (Sym2 (LGraphVert 6 1 3)))

private instance instDecidableRelG6Counterexample : DecidableRel g6Counterexample.Adj :=
  fun _ _ ↦ by dsimp [g6Counterexample]; infer_instance

private lemma g6Counterexample_mem_isInLFamily1 : IsInLFamily1 6 1 3 g6Counterexample := by
  dsimp only [g6Counterexample]
  refine deleteEdges_mem_isInLFamily1 (n := 6) (k := 1) (δ := 3)
    (E' := {s(.inl 0, .inl 1)}) ?_ (by decide)
  intro e he; rw [Finset.mem_singleton] at he; subst he; rw [mk_mem_lGraphCoreEdges]; decide

private lemma g6Counterexample_isKEdgeHamiltonian : IsKEdgeHamiltonian g6Counterexample 1 := by
  let y₀ : LGraphVert 6 1 3 := .inl 0; let y₁ : LGraphVert 6 1 3 := .inl 1
  let z₀ : LGraphVert 6 1 3 := .inr (.inl 0); let z₁ : LGraphVert 6 1 3 := .inr (.inl 1)
  let x₀ : LGraphVert 6 1 3 := .inr (.inr 0); let x₁ : LGraphVert 6 1 3 := .inr (.inr 1)
  let c₁ : g6Counterexample.Walk y₀ y₀ :=
    .cons (v := z₀) (by decide) (.cons (v := z₁) (by decide) (.cons (v := y₁) (by decide)
      (.cons (v := x₀) (by decide) (.cons (v := x₁) (by decide) (.cons (v := y₀) (by decide)
        .nil)))))
  let c₂ : g6Counterexample.Walk y₀ y₀ :=
    .cons (v := z₁) (by decide) (.cons (v := z₀) (by decide) (.cons (v := y₁) (by decide)
      (.cons (v := x₁) (by decide) (.cons (v := x₀) (by decide) (.cons (v := y₀) (by decide)
        .nil)))))
  have hc₁ : c₁.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨⟨⟨⟨by decide⟩, by decide⟩, by decide⟩, rfl⟩
  have hc₂ : c₂.IsHamiltonianCycle :=
    Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨⟨⟨⟨by decide⟩, by decide⟩, by decide⟩, rfl⟩
  have hcov : ∀ u v : LGraphVert 6 1 3, g6Counterexample.Adj u v →
      s(u, v) ∈ c₁.edges ∨ s(u, v) ∈ c₂.edges := fun u v huv ↦ by
    rw [← Walk.infix_support_iff_mem_edges, ← Walk.infix_support_iff_mem_edges]
    revert u v huv; decide
  intro F hFG _ hFk
  by_cases hempty : F.edgeSet = ∅
  · refine ⟨y₀, c₁, hc₁, fun u v huv ↦ ?_⟩
    have hmem : s(u, v) ∈ F.edgeSet := huv; rw [hempty] at hmem; exact hmem.elim
  · obtain ⟨e₀, he₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
    have hsing : F.edgeSet = {e₀} :=
      (Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr he₀)
        (by simpa using hFk) (Set.toFinite _)).symm
    induction e₀ using Sym2.ind with
    | h a b =>
      have huniq : ∀ ⦃u v : LGraphVert 6 1 3⦄, F.Adj u v → s(u, v) = s(a, b) := fun u v huv ↦ by
        have hmem : s(u, v) ∈ F.edgeSet := huv; rwa [hsing, Set.mem_singleton_iff] at hmem
      rcases hcov a b (hFG he₀) with hc1m | hc2m
      · exact ⟨y₀, c₁, hc₁, fun u v huv ↦ huniq huv ▸ hc1m⟩
      · exact ⟨y₀, c₂, hc₂, fun u v huv ↦ huniq huv ▸ hc2m⟩

/-- **Counterexample to Lemma 4.1 for $k \ge 1$ on
$\mathcal{L}_{n,k,\delta}^{(1)}$**: for `(n, k, δ) = (6, 1, 3)`, deleting the unique edge in
$Y = K_2$ from $L_{6,1,3}$ produces a graph in `IsInLFamily1 6 1 3` that is `1`-edge-Hamiltonian. -/
theorem exists_isInLFamily1_and_isKEdgeHamiltonian :
    ∃ G : SimpleGraph (LGraphVert 6 1 3),
      IsInLFamily1 6 1 3 G ∧ IsKEdgeHamiltonian G 1 :=
  ⟨g6Counterexample, g6Counterexample_mem_isInLFamily1, g6Counterexample_isKEdgeHamiltonian⟩

/-- **Companion non-vacuity witness for the repaired Lemma 4.1 at
`(6, 1, 3)`**: deleting a $Y$–$Z$ core edge from $L_{6,1,3}$ produces a proper edge deletion in
`IsInLFamily1 6 1 3` that is not `1`-edge-Hamiltonian. -/
theorem exists_isInLFamily1_and_not_isKEdgeHamiltonian :
    ∃ E' : Finset (Sym2 (LGraphVert 6 1 3)),
      E'.Nonempty ∧ E' ⊆ lGraphCoreEdges 6 1 3 ∧
      IsInLFamily1 6 1 3
        ((LGraph 6 1 3).deleteEdges (E' : Set (Sym2 (LGraphVert 6 1 3)))) ∧
      ¬ IsKEdgeHamiltonian
        ((LGraph 6 1 3).deleteEdges (E' : Set (Sym2 (LGraphVert 6 1 3)))) 1 := by
  refine ⟨{s(.inl 0, .inr (.inl 0))}, Finset.singleton_nonempty _, ?_, ?_, ?_⟩
  · intro e he; rw [Finset.mem_singleton] at he; subst he; rw [mk_mem_lGraphCoreEdges]; decide
  · refine deleteEdges_mem_isInLFamily1 ?_ (by decide)
    intro e he; rw [Finset.mem_singleton] at he; subst he; rw [mk_mem_lGraphCoreEdges]; decide
  · refine not_isKEdgeHamiltonian_LGraph_deleteEdges_of_forall_notMem_lPartY
      (by decide) (by decide) (by decide) fun u hu v hv hm ↦ ?_
    obtain ⟨yu, rfl⟩ := mem_lPartY.mp hu
    obtain ⟨yv, rfl⟩ := mem_lPartY.mp hv
    rw [Finset.mem_singleton, Sym2.eq_iff] at hm
    rcases hm with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h

end Lemma41AndErratum

end Papers.arxiv_2109_01973
