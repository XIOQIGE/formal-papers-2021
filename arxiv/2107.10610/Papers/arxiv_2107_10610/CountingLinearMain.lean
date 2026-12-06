module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Gerbner, "Generalized Turán problems
   for $K_{2,t}$", arXiv:2107.10610, https://arxiv.org/abs/2107.10610, DOI:
   https://doi.org/10.37236/10588. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import Papers.arxiv_2107_10610.CountingLinear
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

import Papers.arxiv_2107_10610.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 3.1, Claim 3.2 Repair/Counterexample, and Section 3.1 Benchmark (`arXiv:2107.10610`)

Completes the linear regime for counting $K_{2, t}$ in $K_{2, r}^{p, q}$-free graphs
(`main.tex`, lines 383–420):

* `card_commonNeighbors_tset_le_of_free_k2rPendant`,
  `sum_choose_commonNeighbors_le_of_free_k2rPendant`: common-neighbor bound for `t`-sets and
  vertex-wise auxiliary multigraph degree bound (`main.tex:397`).
* `claim32_repair`, `pairCommonChooseSum_le_of_free_k2rPendant`: sharp repair of Claim 3.2 and
  discharging upper bound on `pairCommonChooseSum G t` (`main.tex:400–416`).
* `generalizedExtremalNumber_k2t_k2rPendant_bounds`,
  `generalizedExtremalNumber_k2t_k2rPendant_eq_of_dvd`,
  `generalizedExtremalNumber_k2t_k2rPendant_isBigO`,
  `generalizedExtremalNumber_k2t_k2rPendant_isEquivalent`: Proposition 3.1 (`main.tex:383–386`).
* `hubFiveK4`, `hubFiveK4_claim32_counterexample`: counterexample to literal Claim 3.2.
* `generalizedExtremalNumber_k22_k20Pendant_le_three`, `prop31_r_zero_counterexample_div`,
  `prop31_r_zero_counterexample_isBigO`: `r = 0` counterexample to literal Proposition 3.1.
* `prop31_t_one_counterexample_div`, `prop31_t_one_counterexample_isBigO`: `t = 1` counterexample to
  literal Proposition 3.1 via stars $K_{1, n - 1}$.
* `k9DisjointK5`, `copyCount_k27_k9DisjointK5`,
  `free_k2rPendant_completeBipartiteGraph_seven_seven`,
  `copyCount_k27_completeBipartiteGraph_seven_seven`,
  `le_generalizedExtremalNumber_fourteen_k27_k22Pendant`: `n = 14` benchmark (`main.tex:420`).
-/

public section

noncomputable section

open Filter Finset Function SimpleGraph
open scoped Asymptotics Topology

namespace Papers.arxiv_2107_10610

/-! ### 1. Degree & Discharging Lemmas and Sharp Claim 3.2 Repair -/

section Discharging

private lemma free_k2rPendant_comm {V : Type*} {G : SimpleGraph V} {p q r : ℕ}
    (hfree : (k2rPendant p q r).Free G) : (k2rPendant q p r).Free G := by
  rintro ⟨c⟩; exact hfree ⟨c.comp (k2rPendantCommIso p q r).toCopy⟩

/-- In a $K_{2, r}^{p, q}$-free graph, every `t`-set (`t ≥ 2`) has at most `p + q + r - 1` common
neighbors (`main.tex:397`). -/
theorem card_commonNeighbors_tset_le_of_free_k2rPendant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q r t : ℕ} (ht : 2 ≤ t)
    (hfree : (k2rPendant p q r).Free G) {S : Finset V} (hS : #S = t) :
    #(Finset.univ.filter fun w : V ↦ ∀ s ∈ S, G.Adj w s) ≤ p + q + r - 1 := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < #S by omega)
  have hsub : (Finset.univ.filter fun w : V ↦ ∀ s ∈ S, G.Adj w s) ⊆
      G.neighborFinset a ∩ G.neighborFinset b := fun w hw ↦
    Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset _ _).mpr ((Finset.mem_filter.mp hw).2 a ha).symm,
       (G.mem_neighborFinset _ _).mpr ((Finset.mem_filter.mp hw).2 b hb).symm⟩
  exact (Finset.card_le_card hsub).trans (card_commonNeighbors_le_of_free_k2rPendant hfree hab)

/-- Auxiliary multigraph degree bound for a vertex `v` in a $K_{2, r}^{p, q}$-free graph
(`main.tex:397`): `∑_{w ≠ v} C(#(N(v) ∩ N(w)), t) ≤ (p + q + r - 2) * C(d(v), t)`. -/
theorem sum_choose_commonNeighbors_le_of_free_k2rPendant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q r t : ℕ} (ht : 2 ≤ t)
    (hfree : (k2rPendant p q r).Free G) (v : V) :
    ∑ w ∈ Finset.univ.erase v, (#(G.neighborFinset v ∩ G.neighborFinset w)).choose t ≤
      (p + q + r - 2) * (G.degree v).choose t := by
  have hterm : ∀ w ∈ Finset.univ.erase v,
      (#(G.neighborFinset v ∩ G.neighborFinset w)).choose t =
        ∑ S ∈ (G.neighborFinset v).powersetCard t, if S ⊆ G.neighborFinset w then 1 else 0 := by
    intro w _
    rw [← Finset.card_powersetCard, Finset.sum_boole, Nat.cast_id]
    congr 1; ext S
    simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_inter_iff]; tauto
  calc ∑ w ∈ Finset.univ.erase v, (#(G.neighborFinset v ∩ G.neighborFinset w)).choose t
      = ∑ w ∈ Finset.univ.erase v, ∑ S ∈ (G.neighborFinset v).powersetCard t,
          if S ⊆ G.neighborFinset w then 1 else 0 := Finset.sum_congr rfl hterm
    _ = ∑ S ∈ (G.neighborFinset v).powersetCard t, ∑ w ∈ Finset.univ.erase v,
          if S ⊆ G.neighborFinset w then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ _S ∈ (G.neighborFinset v).powersetCard t, (p + q + r - 2) := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        rcases Finset.mem_powersetCard.mp hS with ⟨hSv, hSc⟩
        rw [Finset.sum_boole, Nat.cast_id]
        let U := Finset.univ.filter fun w : V ↦ ∀ s ∈ S, G.Adj w s
        have hvU : v ∈ U := Finset.mem_filter.mpr
          ⟨Finset.mem_univ v, fun s hs ↦ (G.mem_neighborFinset v s).mp (hSv hs)⟩
        have hsub : ((Finset.univ.erase v).filter fun w ↦ S ⊆ G.neighborFinset w) ⊆ U.erase v := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwv, hSw⟩
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwv).1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ w, fun s hs ↦ (G.mem_neighborFinset w s).mp (hSw hs)⟩⟩
        have hUcard : #U ≤ p + q + r - 1 :=
          card_commonNeighbors_tset_le_of_free_k2rPendant ht hfree hSc
        calc #((Finset.univ.erase v).filter fun w ↦ S ⊆ G.neighborFinset w)
            ≤ #(U.erase v) := Finset.card_le_card hsub
          _ = #U - 1 := Finset.card_erase_of_mem hvU
          _ ≤ p + q + r - 2 := by omega
    _ = (p + q + r - 2) * (G.degree v).choose t := by
        rw [Finset.sum_const, Finset.card_powersetCard, G.card_neighborFinset_eq_degree,
          smul_eq_mul, mul_comm]

private lemma not_embed_of_erased_degrees {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q r : ℕ}
    (hfree : (k2rPendant p q r).Free G) {u v : V} (huv : u ≠ v)
    (hcommon : r ≤ #(G.neighborFinset u ∩ G.neighborFinset v))
    (hdu : p + q + r ≤ #((G.neighborFinset u).erase v))
    (hdv : p = 0 ∨ p + r ≤ #((G.neighborFinset v).erase u)) : False := by
  obtain ⟨R, hRsub, hRcard⟩ :=
    Finset.exists_subset_card_eq (by rwa [Finset.inter_comm] :
      r ≤ #(G.neighborFinset v ∩ G.neighborFinset u))
  have hP_exists : ∃ P : Finset V, P ⊆ (G.neighborFinset v).erase u \ R ∧ #P = p := by
    rcases hdv with rfl | hdv'
    · exact ⟨∅, Finset.empty_subset _, rfl⟩
    · have hR_in_v : R ⊆ (G.neighborFinset v).erase u := fun x hx ↦
        Finset.mem_erase.mpr
          ⟨((G.mem_neighborFinset u x).mp (Finset.mem_inter.mp (hRsub hx)).2).ne.symm,
           (Finset.mem_inter.mp (hRsub hx)).1⟩
      exact Finset.exists_subset_card_eq
        (by rw [Finset.card_sdiff_of_subset hR_in_v, hRcard]; omega)
  obtain ⟨P, hPsub, hPcard⟩ := hP_exists
  have hQ_card : q ≤ #((G.neighborFinset u).erase v \ (R ∪ P)) := by
    have hs := Finset.card_sdiff_add_card_inter ((G.neighborFinset u).erase v) (R ∪ P)
    have hinter : #((G.neighborFinset u).erase v ∩ (R ∪ P)) ≤ p + r := by
      calc #((G.neighborFinset u).erase v ∩ (R ∪ P))
          ≤ #(R ∪ P) := Finset.card_le_card Finset.inter_subset_right
        _ ≤ #R + #P := Finset.card_union_le R P
        _ = p + r := by rw [hRcard, hPcard]; omega
    omega
  exact hfree (isContained_k2rPendant_of_sets huv.symm hRsub hRcard.ge hPsub hPcard.ge
    Finset.Subset.rfl hQ_card)

private lemma card_neighborFinset_erase {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (u v : V) :
    #((G.neighborFinset u).erase v) = if G.Adj u v then G.degree u - 1 else G.degree u := by
  by_cases h : G.Adj u v
  · rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr h),
      G.card_neighborFinset_eq_degree]
    simp [h]
  · rw [Finset.erase_eq_of_notMem (fun hv ↦ h ((G.mem_neighborFinset u v).mp hv)),
      G.card_neighborFinset_eq_degree]
    simp [h]

/-- Sharp repair of Claim 3.2 (`main.tex:400–408`): structural degree bounds for `u ≠ v` sharing
at least `t ≥ r` common neighbors in a $K_{2, r}^{p, q}$-free graph, together with the `p = 0`
vanishing property and the exact boundary sum bound when `G.degree u = p + q + r`. -/
theorem claim32_repair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q r t : ℕ} (hrt : r ≤ t)
    (hfree : (k2rPendant p q r).Free G) (u : V) :
    (∀ v : V, u ≠ v → t ≤ #(G.neighborFinset u ∩ G.neighborFinset v) → ¬G.Adj u v →
        p + q + r ≤ G.degree u → G.degree v ≤ p + r - 1 ∧ G.degree v ≤ q + r - 1) ∧
    (∀ v : V, u ≠ v → t ≤ #(G.neighborFinset u ∩ G.neighborFinset v) → G.Adj u v →
        p + q + r + 1 ≤ G.degree u → G.degree v ≤ p + r ∧ G.degree v ≤ q + r) ∧
    (p = 0 → p + q + r + 1 ≤ G.degree u →
        ∀ v : V, u ≠ v → #(G.neighborFinset u ∩ G.neighborFinset v) < t) ∧
    (G.degree u = p + q + r →
        (∀ v : V, u ≠ v → t ≤ #(G.neighborFinset u ∩ G.neighborFinset v) →
            p + r ≤ G.degree v → G.Adj u v) ∧
        ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ p + r ≤ G.degree v),
            (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t ≤
          (p + q + r) * (p + q + r - 1).choose t) := by
  have hfree' := free_k2rPendant_comm hfree
  have h1 : ∀ v : V, u ≠ v → t ≤ #(G.neighborFinset u ∩ G.neighborFinset v) → ¬G.Adj u v →
      p + q + r ≤ G.degree u → G.degree v ≤ p + r - 1 ∧ G.degree v ≤ q + r - 1 := by
    intro v huv hct hnadj hdu
    have hu_e : #((G.neighborFinset u).erase v) = G.degree u := by
      rw [card_neighborFinset_erase]; simp [hnadj]
    have hv_e : #((G.neighborFinset v).erase u) = G.degree v := by
      rw [card_neighborFinset_erase]; simp [show ¬G.Adj v u from fun h ↦ hnadj h.symm]
    constructor
    · by_contra hlt
      exact not_embed_of_erased_degrees hfree huv (hrt.trans hct) (hu_e ▸ hdu)
        (if hp : p = 0 then Or.inl hp else Or.inr (by omega))
    · by_contra hlt
      exact not_embed_of_erased_degrees hfree' huv (hrt.trans hct) (by omega)
        (if hq : q = 0 then Or.inl hq else Or.inr (by omega))
  have h2 : ∀ v : V, u ≠ v → t ≤ #(G.neighborFinset u ∩ G.neighborFinset v) → G.Adj u v →
      p + q + r + 1 ≤ G.degree u → G.degree v ≤ p + r ∧ G.degree v ≤ q + r := by
    intro v huv hct hadj hdu
    have hu_e : #((G.neighborFinset u).erase v) = G.degree u - 1 := by
      rw [card_neighborFinset_erase]; simp [hadj]
    have hv_e : #((G.neighborFinset v).erase u) = G.degree v - 1 := by
      rw [card_neighborFinset_erase]; simp [hadj.symm]
    constructor
    · by_contra hlt
      exact not_embed_of_erased_degrees hfree huv (hrt.trans hct) (by omega) (Or.inr (by omega))
    · by_contra hlt
      exact not_embed_of_erased_degrees hfree' huv (hrt.trans hct) (by omega) (Or.inr (by omega))
  have h3 : p = 0 → p + q + r + 1 ≤ G.degree u →
      ∀ v : V, u ≠ v → #(G.neighborFinset u ∩ G.neighborFinset v) < t := by
    intro hp0 hdu v huv
    by_contra hlt
    have hu_e := card_neighborFinset_erase (G := G) u v
    exact not_embed_of_erased_degrees hfree huv (by omega) (by split_ifs at hu_e <;> omega)
      (Or.inl hp0)
  have h4 : G.degree u = p + q + r →
      (∀ v : V, u ≠ v → t ≤ #(G.neighborFinset u ∩ G.neighborFinset v) →
          p + r ≤ G.degree v → G.Adj u v) ∧
      ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ p + r ≤ G.degree v),
          (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t ≤
        (p + q + r) * (p + q + r - 1).choose t := by
    intro hdu
    have hadj_of : ∀ v : V, u ≠ v → t ≤ #(G.neighborFinset u ∩ G.neighborFinset v) →
        p + r ≤ G.degree v → G.Adj u v := by
      intro v huv hct hdv
      by_contra hnadj
      have := (h1 v huv hct hnadj hdu.ge).1
      have hu_e : #((G.neighborFinset u).erase v) = G.degree u := by
        rw [card_neighborFinset_erase]; simp [hnadj]
      by_cases hp : p = 0
      · exact not_embed_of_erased_degrees hfree huv (hrt.trans hct) (by omega) (Or.inl hp)
      · omega
    refine ⟨hadj_of, ?_⟩
    let S := (Finset.univ.erase u).filter fun v ↦
      p + r ≤ G.degree v ∧ t ≤ #(G.neighborFinset u ∩ G.neighborFinset v)
    have hsum_eq :
        ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ p + r ≤ G.degree v),
          (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t =
        ∑ v ∈ S, (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t := by
      symm
      refine Finset.sum_subset (fun v hv ↦ ?_) (fun v hv hnot ↦ ?_)
      · rcases Finset.mem_filter.mp hv with ⟨hve, hdv, _⟩; exact Finset.mem_filter.mpr ⟨hve, hdv⟩
      · rcases Finset.mem_filter.mp hv with ⟨hve, hdv⟩
        exact Nat.choose_eq_zero_of_lt (by
          by_contra hge; exact hnot (Finset.mem_filter.mpr ⟨hve, hdv, by omega⟩))
    have hSsub : S ⊆ G.neighborFinset u := fun v hv ↦ by
      rcases Finset.mem_filter.mp hv with ⟨hve, hdv, hct⟩
      exact (G.mem_neighborFinset u v).mpr (hadj_of v (Finset.mem_erase.mp hve).1.symm hct hdv)
    rw [hsum_eq]
    calc ∑ v ∈ S, (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t
        ≤ ∑ _v ∈ S, (p + q + r - 1).choose t :=
          Finset.sum_le_sum fun v hv ↦ Nat.choose_le_choose t
            (card_commonNeighbors_le_of_free_k2rPendant hfree
              (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1.symm)
      _ = #S * (p + q + r - 1).choose t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ #(G.neighborFinset u) * (p + q + r - 1).choose t :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hSsub)
      _ = (p + q + r) * (p + q + r - 1).choose t := by rw [G.card_neighborFinset_eq_degree, hdu]
  exact ⟨h1, h2, h3, h4⟩

private lemma mul_choose_le_sub_mul_choose {t k m : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k) (hkm : k < m) :
    m * k.choose t ≤ (k + 1 - t) * m.choose t := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkm) with rfl | hkm'
    · have h := Nat.choose_mul_succ_eq k t; linarith
    · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < m by omega)
      have hstep : (m + 1) * m.choose t = (m + 1 - t) * (m + 1).choose t := by
        have := Nat.choose_mul_succ_eq m t; linarith
      calc m * ((m + 1) * k.choose t)
          = (m + 1) * (m * k.choose t) := by ring
        _ ≤ (m + 1) * ((k + 1 - t) * m.choose t) := Nat.mul_le_mul_left _ (ih hkm')
        _ = (k + 1 - t) * ((m + 1) * m.choose t) := by ring
        _ = (k + 1 - t) * ((m + 1 - t) * (m + 1).choose t) := by rw [hstep]
        _ ≤ (k + 1 - t) * (m * (m + 1).choose t) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
        _ = m * ((k + 1 - t) * (m + 1).choose t) := by ring

private lemma discharging_binom_ineqs {p q r t : ℕ}
    (hp : 1 ≤ p) (hpq : p ≤ q) (hr : 1 ≤ r) (hrt : r ≤ t) (htm : t < p + q + r) :
    2 * (p + q + r - 2) * (p + r - 1).choose t ≤ (p + q + r) * (p + q + r - 1).choose t ∧
    (p + q + r - 2) * (p + r).choose t + (p + r) * (p + r - 1).choose t ≤
      (p + q + r) * (p + q + r - 1).choose t := by
  by_cases hq2 : 2 ≤ q
  · have hmain : 2 * (p + q + r - 2) * (p + r).choose t ≤
        (p + q + r) * (p + q + r - 1).choose t := by
      by_cases htk : t ≤ p + r
      · have htele := mul_choose_le_sub_mul_choose (by omega) htk (show p + r < p + q + r - 1 by
          omega)
        refine Nat.le_of_mul_le_mul_left ?_ (show 0 < p + q + r - 1 by omega)
        have hquad : (p + q + r - 2) * (p + q + r + 1) ≤ (p + q + r - 1) * (p + q + r) := by
          zify [show 2 ≤ p + q + r by omega, show 1 ≤ p + q + r by omega]; nlinarith
        calc (p + q + r - 1) * (2 * (p + q + r - 2) * (p + r).choose t)
            = 2 * (p + q + r - 2) * ((p + q + r - 1) * (p + r).choose t) := by ring
          _ ≤ 2 * (p + q + r - 2) * ((p + r + 1 - t) * (p + q + r - 1).choose t) :=
              Nat.mul_le_mul_left _ htele
          _ = (p + q + r - 2) * (2 * (p + r + 1 - t)) * (p + q + r - 1).choose t := by ring
          _ ≤ (p + q + r - 2) * (p + q + r + 1) * (p + q + r - 1).choose t :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          _ ≤ (p + q + r - 1) * (p + q + r) * (p + q + r - 1).choose t :=
              Nat.mul_le_mul_right _ hquad
          _ = (p + q + r - 1) * ((p + q + r) * (p + q + r - 1).choose t) := by ring
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hmono : (p + r - 1).choose t ≤ (p + r).choose t := Nat.choose_le_choose t (by omega)
    exact ⟨(Nat.mul_le_mul_left _ hmono).trans hmain,
      by linarith [Nat.mul_le_mul (show p + r ≤ p + q + r - 2 by omega) hmono]⟩
  · have hp1 : p = 1 := by omega
    have hq1 : q = 1 := by omega
    subst hp1 hq1
    rcases (show t = r ∨ t = r + 1 by omega) with ht_eq | ht_eq
    · rw [ht_eq, show 1 + r - 1 = r by omega, show 1 + r = r + 1 by omega,
        show 1 + 1 + r - 1 = r + 1 by omega, show 1 + 1 + r - 2 = r by omega,
        Nat.choose_self, Nat.choose_succ_self_right]
      constructor <;> nlinarith
    · rw [ht_eq, show 1 + r - 1 = r by omega, show 1 + r = r + 1 by omega,
        show 1 + 1 + r - 1 = r + 1 by omega, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_self]
      constructor <;> omega

private lemma pairCommonChooseSum_le_of_p_le_q {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q r t : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) (htm : t < p + q + r) (hpq : p ≤ q)
    (hfree : (k2rPendant p q r).Free G) :
    pairCommonChooseSum G t ≤ Fintype.card V * ((p + q + r) * (p + q + r - 1).choose t) := by
  let M := p + q + r
  let K := M * (M - 1).choose t
  let w : V → V → ℕ := fun u v ↦ (#(G.neighborFinset u ∩ G.neighborFinset v)).choose t
  let d' : V → ℕ := fun u ↦ ∑ v ∈ Finset.univ.erase u, w u v
  have hd'_bound : ∀ u : V, d' u ≤ (M - 2) * (G.degree u).choose t :=
    sum_choose_commonNeighbors_le_of_free_k2rPendant ht hfree
  by_cases hp0 : p = 0
  · rw [pairCommonChooseSum_def]
    calc ∑ u : V, d' u ≤ ∑ _u : V, K := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rcases lt_trichotomy (G.degree u) M with hlt | heq | hgt
          · exact (hd'_bound u).trans
              ((Nat.mul_le_mul_left _ (Nat.choose_le_choose t (by omega))).trans
                (Nat.mul_le_mul_right _ (by omega)))
          · refine (Finset.sum_le_sum_of_ne_zero fun v hv hne ↦ ?_).trans
              ((claim32_repair hrt hfree u).2.2.2 heq).2
            have hct : t ≤ #(G.neighborFinset u ∩ G.neighborFinset v) := by
              by_contra hlt'; exact hne (Nat.choose_eq_zero_of_lt (by omega))
            have hdv := Finset.card_le_card (Finset.inter_subset_right
              (s₁ := G.neighborFinset u) (s₂ := G.neighborFinset v))
            rw [G.card_neighborFinset_eq_degree] at hdv
            exact Finset.mem_filter.mpr ⟨hv, by omega⟩
          · dsimp only [d']
            rw [Finset.sum_eq_zero fun v hv ↦ Nat.choose_eq_zero_of_lt
              ((claim32_repair hrt hfree u).2.2.1 hp0 (by omega) v
                (Finset.mem_erase.mp hv).1.symm)]
            exact Nat.zero_le K
      _ = Fintype.card V * K := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
    let A : Finset V := Finset.univ.filter fun v ↦ M ≤ G.degree v
    let B : Finset V := Finset.univ.filter fun v ↦ G.degree v ≤ p + r
    let C : Finset V := Finset.univ.filter fun v ↦ p + r < G.degree v ∧ G.degree v < M
    have hAB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by dsimp [M] at h1; omega
    have hAC : Disjoint A C :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by dsimp [M] at h1 h2; omega
    have hBC : Disjoint B C := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : A ∪ B ∪ C = Finset.univ := by
      ext v
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      dsimp only [M]
      omega
    have hcard_part : #A + #B + #C = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hAB,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
        hunion, Finset.card_univ]
    have hsplitA : ∀ u ∈ A,
        d' u = (∑ v ∈ B, w u v) + ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ v ∉ B), w u v := by
      intro u hu
      have hBsub : (Finset.univ.erase u).filter (fun v ↦ v ∈ B) = B := by
        ext v; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
        exact ⟨fun h ↦ h.2, fun hv ↦ ⟨fun h ↦ Finset.disjoint_left.mp hAB hu (h ▸ hv), hv⟩⟩
      calc d' u = (∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ v ∈ B), w u v) +
              ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ v ∉ B), w u v :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ = (∑ v ∈ B, w u v) + ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ v ∉ B), w u v := by
            rw [hBsub]
    have hA_out : ∀ u ∈ A, ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ v ∉ B), w u v ≤ K := by
      intro u hu
      rcases eq_or_lt_of_le (Finset.mem_filter.mp hu).2 with heq | hgt
      · refine (Finset.sum_le_sum_of_subset fun v hv ↦ ?_).trans
          ((claim32_repair hrt hfree u).2.2.2 heq.symm).2
        rcases Finset.mem_filter.mp hv with ⟨hve, hvB⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
        exact Finset.mem_filter.mpr ⟨hve, by omega⟩
      · have hzero : ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ v ∉ B), w u v = 0 := by
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          rcases Finset.mem_filter.mp hv with ⟨hve, hvB⟩
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hvB
          refine Nat.choose_eq_zero_of_lt ?_
          by_contra hct
          have huv : u ≠ v := (Finset.mem_erase.mp hve).1.symm
          by_cases hadj : G.Adj u v
          · have := ((claim32_repair hrt hfree u).2.1 v huv (by omega) hadj
              (by dsimp [M] at hgt; omega)).1
            omega
          · have := ((claim32_repair hrt hfree u).1 v huv (by omega) hadj
              (by dsimp [M] at hgt; omega)).1
            omega
        rw [hzero]; exact Nat.zero_le K
    have hineqs := discharging_binom_ineqs hp1 hpq hr hrt htm
    have hB_bound : ∀ v ∈ B, d' v + ∑ u ∈ A, w v u ≤ K := by
      intro v hv
      have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv
      rcases lt_or_eq_of_le (Finset.mem_filter.mp hv).2 with hlt | heq
      · have h1 : ∑ u ∈ A, w v u ≤ d' v := Finset.sum_le_sum_of_subset fun u hu ↦
          Finset.mem_erase.mpr ⟨fun h ↦ hvA (h ▸ hu), Finset.mem_univ u⟩
        have h2 : d' v ≤ (M - 2) * (p + r - 1).choose t :=
          (hd'_bound v).trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose t (by omega)))
        dsimp only [K, M] at h2 ⊢; linarith [hineqs.1]
      · let A' := A.filter fun u ↦ t ≤ #(G.neighborFinset v ∩ G.neighborFinset u)
        have hA'sub : A' ⊆ G.neighborFinset v := fun u hu ↦ by
          rcases Finset.mem_filter.mp hu with ⟨huA, hct⟩
          have huv : u ≠ v := fun h ↦ hvA (h ▸ huA)
          refine (G.mem_neighborFinset v u).mpr ?_
          by_contra hnadj
          have hct' : t ≤ #(G.neighborFinset u ∩ G.neighborFinset v) := by
            rwa [Finset.inter_comm]
          have := ((claim32_repair hrt hfree u).1 v huv hct' (fun h ↦ hnadj h.symm)
            (Finset.mem_filter.mp huA).2).1
          omega
        have hA_sum : ∑ u ∈ A, w v u ≤ (p + r) * (p + r - 1).choose t := by
          have hseq : ∑ u ∈ A, w v u = ∑ u ∈ A', w v u := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ A) fun u hu hnot ↦ ?_
            exact Nat.choose_eq_zero_of_lt (by
              by_contra hge; exact hnot (Finset.mem_filter.mpr ⟨hu, by omega⟩))
          rw [hseq]
          calc ∑ u ∈ A', w v u ≤ ∑ _u ∈ A', (p + r - 1).choose t := by
                refine Finset.sum_le_sum fun u hu ↦ Nat.choose_le_choose t ?_
                have hsub : G.neighborFinset v ∩ G.neighborFinset u ⊆
                    (G.neighborFinset v).erase u := fun x hx ↦ Finset.mem_erase.mpr
                  ⟨((G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).2).ne.symm,
                   (Finset.mem_inter.mp hx).1⟩
                exact (Finset.card_le_card hsub).trans (by
                  rw [Finset.card_erase_of_mem (hA'sub hu), G.card_neighborFinset_eq_degree, heq])
            _ = #A' * (p + r - 1).choose t := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ #(G.neighborFinset v) * (p + r - 1).choose t :=
                Nat.mul_le_mul_right _ (Finset.card_le_card hA'sub)
            _ = (p + r) * (p + r - 1).choose t := by rw [G.card_neighborFinset_eq_degree, heq]
        have hdv' : d' v ≤ (M - 2) * (p + r).choose t := by
          have := hd'_bound v; rwa [heq] at this
        dsimp only [K, M] at hdv' ⊢; linarith [hineqs.2]
    have hC_bound : ∀ u ∈ C, d' u ≤ K := fun u hu ↦ by
      have hdu := (Finset.mem_filter.mp hu).2.2
      exact (hd'_bound u).trans
        ((Nat.mul_le_mul_left _ (Nat.choose_le_choose t (by omega))).trans
          (Nat.mul_le_mul_right _ (by dsimp [M]; omega)))
    have hswap : ∑ u ∈ A, ∑ v ∈ B, w u v = ∑ v ∈ B, ∑ u ∈ A, w v u := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by
        dsimp [w]; rw [Finset.inter_comm]
    have hpart : pairCommonChooseSum G t =
        (∑ u ∈ A, d' u) + (∑ v ∈ B, d' v) + ∑ u ∈ C, d' u := by
      rw [pairCommonChooseSum_def]
      change ∑ u ∈ Finset.univ, d' u = _
      rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩),
        Finset.sum_union hAB]
    have hdecomp : pairCommonChooseSum G t =
        (∑ u ∈ A, ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ v ∉ B), w u v) +
        (∑ v ∈ B, (d' v + ∑ u ∈ A, w v u)) + ∑ u ∈ C, d' u := by
      rw [hpart, Finset.sum_congr rfl hsplitA, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hswap]
      omega
    rw [hdecomp]
    calc (∑ u ∈ A, ∑ v ∈ (Finset.univ.erase u).filter (fun v ↦ v ∉ B), w u v) +
          (∑ v ∈ B, (d' v + ∑ u ∈ A, w v u)) + ∑ u ∈ C, d' u
        ≤ (∑ _u ∈ A, K) + (∑ _v ∈ B, K) + ∑ _u ∈ C, K :=
          Nat.add_le_add (Nat.add_le_add (Finset.sum_le_sum hA_out) (Finset.sum_le_sum hB_bound))
            (Finset.sum_le_sum hC_bound)
      _ = (#A + #B + #C) * K := by simp only [Finset.sum_const, smul_eq_mul]; ring
      _ = Fintype.card V * K := by rw [hcard_part]

/-- Discharging upper bound (`main.tex:393–416`): for `2 ≤ t`, `1 ≤ r ≤ t < p + q + r`, every
$K_{2, r}^{p, q}$-free graph satisfies
`pairCommonChooseSum G t ≤ |V| * (p + q + r) * C(p + q + r - 1, t)`. -/
theorem pairCommonChooseSum_le_of_free_k2rPendant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {p q r t : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) (htm : t < p + q + r)
    (hfree : (k2rPendant p q r).Free G) :
    pairCommonChooseSum G t ≤ Fintype.card V * ((p + q + r) * (p + q + r - 1).choose t) := by
  rcases le_total p q with hpq | hqp
  · exact pairCommonChooseSum_le_of_p_le_q ht hr hrt htm hpq hfree
  · have h := pairCommonChooseSum_le_of_p_le_q ht hr hrt (by omega : t < q + p + r) hqp
      (free_k2rPendant_comm hfree)
    rwa [show q + p + r = p + q + r by omega] at h

end Discharging

/-! ### 2. Proposition 3.1 (`main.tex:383–386`) -/

section Proposition31

private lemma mul_copyCount_k2t_le_of_free_k2rPendant {p q r t n : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) (htm : t < p + q + r)
    {G : SimpleGraph (Fin n)} (hfree : (k2rPendant p q r).Free G) :
    (p + q + r + 1) * G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)) ≤
      n * (⊤ : SimpleGraph (Fin (p + q + r + 1))).copyCount
        (completeBipartiteGraph (Fin 2) (Fin t)) := by
  classical
  set M := p + q + r
  set m := M + 1
  have h1 := pairCommonChooseSum_le_of_free_k2rPendant ht hr hrt htm hfree
  rw [Fintype.card_fin, ← k2tFactor_mul_copyCount_k2t G ht] at h1
  have htop' : k2tFactor t *
      (⊤ : SimpleGraph (Fin m)).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) =
      m * (M * (M - 1).choose t) := by
    rw [k2tFactor_mul_copyCount_k2t_top m ht, show m - 1 = M by omega,
      show m - 2 = M - 1 by omega]; ring
  refine Nat.le_of_mul_le_mul_left ?_ (k2tFactor_pos t)
  calc k2tFactor t * (m * G.copyCount (completeBipartiteGraph (Fin 2) (Fin t)))
      = m * (k2tFactor t * G.copyCount (completeBipartiteGraph (Fin 2) (Fin t))) := by ring
    _ ≤ m * (n * (M * (M - 1).choose t)) := Nat.mul_le_mul_left m h1
    _ = n * (k2tFactor t *
          (⊤ : SimpleGraph (Fin m)).copyCount (completeBipartiteGraph (Fin 2) (Fin t))) := by
        rw [htop']; ring
    _ = k2tFactor t *
          (n * (⊤ : SimpleGraph (Fin m)).copyCount (completeBipartiteGraph (Fin 2) (Fin t))) := by
        ring

/-- Explicit lower and upper bounds for Proposition 3.1 (`main.tex:383–386`)
when `2 ≤ t`, `1 ≤ r ≤ t < p + q + r`. -/
theorem generalizedExtremalNumber_k2t_k2rPendant_bounds {p q r t : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) (htm : t < p + q + r) (n : ℕ) :
    (n / (p + q + r + 1)) *
        (⊤ : SimpleGraph (Fin (p + q + r + 1))).copyCount
          (completeBipartiteGraph (Fin 2) (Fin t)) ≤
      generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) (k2rPendant p q r) ∧
    generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) (k2rPendant p q r) ≤
      (n / (p + q + r + 1)) *
        (⊤ : SimpleGraph (Fin (p + q + r + 1))).copyCount
          (completeBipartiteGraph (Fin 2) (Fin t)) +
        (⊤ : SimpleGraph (Fin (p + q + r + 1))).copyCount
          (completeBipartiteGraph (Fin 2) (Fin t)) := by
  set m := p + q + r + 1
  set C := (⊤ : SimpleGraph (Fin m)).copyCount (completeBipartiteGraph (Fin 2) (Fin t))
  constructor
  · rw [← copyCount_k2t_disjointCliquesFin (n / m) m n (Nat.div_mul_le_self n m) ht]
    exact copyCount_le_generalizedExtremalNumber (Fintype.card_fin n)
      (free_k2rPendant_disjointCliquesFin hr le_rfl (Nat.div_mul_le_self n m))
  · rw [generalizedExtremalNumber_le_iff]
    intro G hfree
    have hn : n ≤ m * (n / m + 1) := by
      have := Nat.div_add_mod n m; have := Nat.mod_lt n (show 0 < m by omega); nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < m by omega)
    calc m * G.copyCount (completeBipartiteGraph (Fin 2) (Fin t))
        ≤ n * C := mul_copyCount_k2t_le_of_free_k2rPendant ht hr hrt htm hfree
      _ ≤ (m * (n / m + 1)) * C := Nat.mul_le_mul_right C hn
      _ = m * ((n / m) * C + C) := by ring

/-- Exact divisibility case of Proposition 3.1 (`main.tex:384`): when
`p + q + r + 1 ∣ n`,
`ex(n, K_{2, t}, K_{2, r}^{p, q}) = (n / (p + q + r + 1)) * N(K_{2, t}, K_{p + q + r + 1})`. -/
theorem generalizedExtremalNumber_k2t_k2rPendant_eq_of_dvd {p q r t n : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) (htm : t < p + q + r)
    (hdvd : (p + q + r + 1) ∣ n) :
    generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t)) (k2rPendant p q r) =
      (n / (p + q + r + 1)) *
        (⊤ : SimpleGraph (Fin (p + q + r + 1))).copyCount
          (completeBipartiteGraph (Fin 2) (Fin t)) := by
  set m := p + q + r + 1
  set C := (⊤ : SimpleGraph (Fin m)).copyCount (completeBipartiteGraph (Fin 2) (Fin t))
  apply le_antisymm _ (generalizedExtremalNumber_k2t_k2rPendant_bounds ht hr hrt htm n).1
  rw [generalizedExtremalNumber_le_iff]
  intro G hfree
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < m by omega)
  calc m * G.copyCount (completeBipartiteGraph (Fin 2) (Fin t))
      ≤ n * C := mul_copyCount_k2t_le_of_free_k2rPendant ht hr hrt htm hfree
    _ = m * ((n / m) * C) := by rw [← mul_assoc, Nat.mul_div_cancel' hdvd]

/-- Proposition 3.1 (`main.tex:383–384`) in `+ O(1)` asymptotic form. -/
theorem generalizedExtremalNumber_k2t_k2rPendant_isBigO {p q r t : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) (htm : t < p + q + r) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
        (k2rPendant p q r) : ℝ) -
      ((n / (p + q + r + 1) : ℕ) *
        (⊤ : SimpleGraph (Fin (p + q + r + 1))).copyCount
          (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ)) := by
  set m := p + q + r + 1
  set C := (⊤ : SimpleGraph (Fin m)).copyCount (completeBipartiteGraph (Fin 2) (Fin t))
  refine Asymptotics.IsBigO.of_bound (C : ℝ) (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨hlo, hhi⟩ := generalizedExtremalNumber_k2t_k2rPendant_bounds ht hr hrt htm n
  have hlo' : ((n / m : ℕ) : ℝ) * (C : ℝ) ≤ (generalizedExtremalNumber n
      (completeBipartiteGraph (Fin 2) (Fin t)) (k2rPendant p q r) : ℝ) := by exact_mod_cast hlo
  have hhi' : (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
      (k2rPendant p q r) : ℝ) ≤ ((n / m : ℕ) : ℝ) * (C : ℝ) + (C : ℝ) := by exact_mod_cast hhi
  rw [Real.norm_eq_abs, norm_one, mul_one, abs_le]
  constructor <;> linarith

/-- Asymptotic equivalence form of Proposition 3.1 (`main.tex:383–386`):
`ex(n, K_{2, t}, K_{2, r}^{p, q}) ~ N(K_{2, t}, ⌊n / m⌋ K_m)`. -/
theorem generalizedExtremalNumber_k2t_k2rPendant_isEquivalent {p q r t : ℕ}
    (ht : 2 ≤ t) (hr : 1 ≤ r) (hrt : r ≤ t) (htm : t < p + q + r) :
    (fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
        (k2rPendant p q r) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ ((disjointCliquesFin (n / (p + q + r + 1)) (p + q + r + 1) n
          (Nat.div_mul_le_self n (p + q + r + 1))).copyCount
            (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ)) := by
  set m := p + q + r + 1
  set C := (⊤ : SimpleGraph (Fin m)).copyCount (completeBipartiteGraph (Fin 2) (Fin t))
  have hCpos : 0 < C := by
    have htop := k2tFactor_mul_copyCount_k2t_top m ht
    have hm1 : 0 < m - 1 := by omega
    have hch : 0 < (m - 2).choose t := Nat.choose_pos (by omega)
    have hprod : 0 < m * (m - 1) * (m - 2).choose t := by positivity
    rw [← htop] at hprod; exact Nat.pos_of_mul_pos_left hprod
  have hCpos_r : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hCpos
  have hdiv_tend : Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) * (C : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    refine ⟨m * (Nat.ceil (max b 0 / (C : ℝ)) + 1), fun n hn ↦ ?_⟩
    have hq : Nat.ceil (max b 0 / (C : ℝ)) + 1 ≤ n / m := by
      have := Nat.div_le_div_right (c := m) hn
      rwa [Nat.mul_div_right _ (show 0 < m by omega)] at this
    have hq' : max b 0 / (C : ℝ) ≤ ((n / m : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (max b 0 / (C : ℝ)) ≤ n / m by omega))
    linarith [(div_le_iff₀ hCpos_r).mp hq', le_max_left b 0]
  have hne : ∀ᶠ n : ℕ in atTop,
      ((disjointCliquesFin (n / m) m n (Nat.div_mul_le_self n m)).copyCount
        (completeBipartiteGraph (Fin 2) (Fin t)) : ℝ) ≠ 0 := by
    filter_upwards [eventually_ge_atTop m] with n hn
    rw [copyCount_k2t_disjointCliquesFin (n / m) m n (Nat.div_mul_le_self n m) ht]
    exact (Nat.cast_pos.mpr (Nat.mul_pos (Nat.div_pos hn (by omega)) hCpos)).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop m,
    hdiv_tend.eventually (eventually_gt_atTop ((C : ℝ) / ε))] with n hn hbig
  rw [Pi.div_apply, copyCount_k2t_disjointCliquesFin (n / m) m n (Nat.div_mul_le_self n m) ht,
    Nat.cast_mul]
  obtain ⟨hlo, hhi⟩ := generalizedExtremalNumber_k2t_k2rPendant_bounds ht hr hrt htm n
  have hden_pos : (0 : ℝ) < ((n / m : ℕ) : ℝ) * (C : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.div_pos hn (by omega))) hCpos_r
  have hlo' : ((n / m : ℕ) : ℝ) * (C : ℝ) ≤ (generalizedExtremalNumber n
      (completeBipartiteGraph (Fin 2) (Fin t)) (k2rPendant p q r) : ℝ) := by exact_mod_cast hlo
  have hhi' : (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
      (k2rPendant p q r) : ℝ) ≤ ((n / m : ℕ) : ℝ) * (C : ℝ) + (C : ℝ) := by exact_mod_cast hhi
  have hge1 : 1 ≤ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
      (k2rPendant p q r) : ℝ) / (((n / m : ℕ) : ℝ) * (C : ℝ)) := (one_le_div hden_pos).mpr hlo'
  have hlt1 : (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin t))
      (k2rPendant p q r) : ℝ) / (((n / m : ℕ) : ℝ) * (C : ℝ)) < 1 + ε := by
    rw [div_lt_iff₀ hden_pos]; linarith [(div_lt_iff₀ hε).mp hbig]
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

end Proposition31

/-! ### 3. Counterexamples (Claim 3.2 and `r = 0`) and Line-420 Benchmark -/

section CounterexamplesAndBenchmark

/-- Counterexample to the literal Claim 3.2 (`main.tex:400–402`): 5 cliques of size 4 sharing a
common hub vertex `none` (16 vertices total). -/
def hubFiveK4 : SimpleGraph (Option (Fin 5 × Fin 3)) where
  Adj x y :=
    match x, y with
    | none, some _ => True
    | some _, none => True
    | some a, some b => a.1 = b.1 ∧ a.2 ≠ b.2
    | none, none => False
  symm := ⟨fun x y h ↦ by
    rcases x with _ | a <;> rcases y with _ | b
    · exact h
    · trivial
    · trivial
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with _ | a
    · exact h
    · exact h.2 rfl⟩

/-- Definitional unfolding of adjacency in `hubFiveK4`. -/
theorem hubFiveK4_def (x y : Option (Fin 5 × Fin 3)) :
    hubFiveK4.Adj x y =
      match x, y with
      | none, some _ => True
      | some _, none => True
      | some a, some b => a.1 = b.1 ∧ a.2 ≠ b.2
      | none, none => False := by
  unfold hubFiveK4; rfl

/-- `none` is not adjacent to itself in `hubFiveK4`. -/
theorem hubFiveK4_adj_none_none : ¬hubFiveK4.Adj none none := by
  rw [hubFiveK4_def]; exact not_false

@[simp] theorem hubFiveK4_adj_none_some (a : Fin 5 × Fin 3) : hubFiveK4.Adj none (some a) := by
  rw [hubFiveK4_def]; trivial

@[simp] theorem hubFiveK4_adj_some_none (a : Fin 5 × Fin 3) : hubFiveK4.Adj (some a) none := by
  rw [hubFiveK4_def]; trivial

@[simp] theorem hubFiveK4_adj_some_some (a b : Fin 5 × Fin 3) :
    hubFiveK4.Adj (some a) (some b) ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := by
  rw [hubFiveK4_def]

private lemma hubFiveK4_three_nonhub_nbrs_false {bv : Fin 5 × Fin 3}
    {x₁ x₂ x₃ : Option (Fin 5 × Fin 3)} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hn1 : x₁ ≠ none) (hn2 : x₂ ≠ none) (hn3 : x₃ ≠ none)
    (ha1 : hubFiveK4.Adj (some bv) x₁) (ha2 : hubFiveK4.Adj (some bv) x₂)
    (ha3 : hubFiveK4.Adj (some bv) x₃) : False := by
  rcases x₁ with _ | ⟨b1, j1⟩; · exact hn1 rfl
  rcases x₂ with _ | ⟨b2, j2⟩; · exact hn2 rfl
  rcases x₃ with _ | ⟨b3, j3⟩; · exact hn3 rfl
  rw [hubFiveK4_adj_some_some] at ha1 ha2 ha3
  dsimp only at ha1 ha2 ha3
  have hj12 : j1 ≠ j2 := fun h ↦ h12 (by rw [← ha1.1, ← ha2.1, h])
  have hj13 : j1 ≠ j3 := fun h ↦ h13 (by rw [← ha1.1, ← ha3.1, h])
  have hj23 : j2 ≠ j3 := fun h ↦ h23 (by rw [← ha2.1, ← ha3.1, h])
  omega

/-- `hubFiveK4` is $K_{2, 2}^{1, 1}$-free. -/
theorem hubFiveK4_free_k2rPendant : (k2rPendant 1 1 2).Free hubFiveK4 := by
  rintro ⟨f⟩
  have hne : ∀ x y : Fin 2 ⊕ Fin 2 ⊕ Fin 1 ⊕ Fin 1, x ≠ y → f x ≠ f y :=
    fun _ _ h he ↦ h (f.injective he)
  have hr0u : hubFiveK4.Adj (f (.inl 0)) (f (.inr (.inl 0))) := f.toHom.map_rel (by simp)
  have hr0v : hubFiveK4.Adj (f (.inl 1)) (f (.inr (.inl 0))) := f.toHom.map_rel (by simp)
  have hr1u : hubFiveK4.Adj (f (.inl 0)) (f (.inr (.inl 1))) := f.toHom.map_rel (by simp)
  have hr1v : hubFiveK4.Adj (f (.inl 1)) (f (.inr (.inl 1))) := f.toHom.map_rel (by simp)
  have hau : hubFiveK4.Adj (f (.inl 0)) (f (.inr (.inr (.inl 0)))) := f.toHom.map_rel (by simp)
  have hbv : hubFiveK4.Adj (f (.inl 1)) (f (.inr (.inr (.inr 0)))) := f.toHom.map_rel (by simp)
  cases hu : f (.inl 0) with
  | none =>
    cases hv : f (.inl 1) with
    | none => exact hne (.inl 0) (.inl 1) (by decide) (hu.trans hv.symm)
    | some bv =>
      exact hubFiveK4_three_nonhub_nbrs_false
        (hne (.inr (.inl 0)) (.inr (.inl 1)) (by decide))
        (hne (.inr (.inl 0)) (.inr (.inr (.inr 0))) (by decide))
        (hne (.inr (.inl 1)) (.inr (.inr (.inr 0))) (by decide))
        (hu ▸ hne (.inr (.inl 0)) (.inl 0) (by decide))
        (hu ▸ hne (.inr (.inl 1)) (.inl 0) (by decide))
        (hu ▸ hne (.inr (.inr (.inr 0))) (.inl 0) (by decide))
        (hv ▸ hr0v) (hv ▸ hr1v) (hv ▸ hbv)
  | some bu =>
    cases hv : f (.inl 1) with
    | none =>
      exact hubFiveK4_three_nonhub_nbrs_false
        (hne (.inr (.inl 0)) (.inr (.inl 1)) (by decide))
        (hne (.inr (.inl 0)) (.inr (.inr (.inl 0))) (by decide))
        (hne (.inr (.inl 1)) (.inr (.inr (.inl 0))) (by decide))
        (hv ▸ hne (.inr (.inl 0)) (.inl 1) (by decide))
        (hv ▸ hne (.inr (.inl 1)) (.inl 1) (by decide))
        (hv ▸ hne (.inr (.inr (.inl 0))) (.inl 1) (by decide))
        (hu ▸ hr0u) (hu ▸ hr1u) (hu ▸ hau)
    | some bv =>
      have hblk : bu.1 = bv.1 := by
        cases hr0 : f (.inr (.inl 0)) with
        | none =>
          cases hr1 : f (.inr (.inl 1)) with
          | none =>
            exact absurd (hr0.trans hr1.symm) (hne (.inr (.inl 0)) (.inr (.inl 1)) (by decide))
          | some c =>
            rw [hu, hr1, hubFiveK4_adj_some_some] at hr1u
            rw [hv, hr1, hubFiveK4_adj_some_some] at hr1v; exact hr1u.1.trans hr1v.1.symm
        | some c =>
          rw [hu, hr0, hubFiveK4_adj_some_some] at hr0u
          rw [hv, hr0, hubFiveK4_adj_some_some] at hr0v; exact hr0u.1.trans hr0v.1.symm
      let Bset : Finset (Option (Fin 5 × Fin 3)) :=
        insert none (Finset.univ.image fun j : Fin 3 ↦ some (bu.1, j))
      have hcardB : #Bset ≤ 4 :=
        (Finset.card_insert_le _ _).trans
          (Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) 1)
      have hnbr : ∀ y, hubFiveK4.Adj (some bu) y → y ∈ Bset := by
        rintro (_ | ⟨c1, c2⟩) hy
        · exact Finset.mem_insert_self _ _
        · rw [hubFiveK4_adj_some_some] at hy
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨c2, Finset.mem_univ _, by rw [hy.1]⟩)
      have hnbr' : ∀ y, hubFiveK4.Adj (some bv) y → y ∈ Bset := by
        rintro (_ | ⟨c1, c2⟩) hy
        · exact Finset.mem_insert_self _ _
        · rw [hubFiveK4_adj_some_some] at hy
          exact Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨c2, Finset.mem_univ _, by rw [hblk, hy.1]⟩)
      have hmem : ∀ x : Fin 2 ⊕ Fin 2 ⊕ Fin 1 ⊕ Fin 1, f x ∈ Bset := by
        rintro (i | (k | (c | d)))
        · fin_cases i
          · change f (.inl 0) ∈ Bset; rw [hu]
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨bu.2, Finset.mem_univ _, rfl⟩)
          · change f (.inl 1) ∈ Bset; rw [hv]
            exact Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨bv.2, Finset.mem_univ _, by rw [hblk]⟩)
        · fin_cases k
          · exact hnbr _ (hu ▸ hr0u)
          · exact hnbr _ (hu ▸ hr1u)
        · fin_cases c
          exact hnbr _ (hu ▸ hau)
        · fin_cases d
          exact hnbr' _ (hv ▸ hbv)
      let g : Fin 2 ⊕ Fin 2 ⊕ Fin 1 ⊕ Fin 1 → Option (Fin 5 × Fin 3) := fun x ↦ f x
      have hg : Function.Injective g := fun _ _ h ↦ f.injective h
      have himg : #(Finset.univ.image g) ≤ #Bset :=
        Finset.card_le_card fun y hy ↦ by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact hmem x
      rw [Finset.card_image_of_injective _ hg, Finset.card_univ] at himg
      simp only [Fintype.card_sum, Fintype.card_fin] at himg
      omega

/-- Exact degrees and counterexample inequality refuting the literal Claim 3.2
(`main.tex:400–402`) on `hubFiveK4` with `p = 1, q = 1, r = 2, t = 2` (`15 > 12`). -/
theorem hubFiveK4_claim32_counterexample :
    (k2rPendant 1 1 2).Free hubFiveK4 ∧
    (∀ [DecidableRel hubFiveK4.Adj],
      hubFiveK4.degree none = 15 ∧
      (∀ x : Fin 5 × Fin 3, hubFiveK4.degree (some x) = 3) ∧
      ∑ w ∈ (Finset.univ.erase (none : Option (Fin 5 × Fin 3))).filter
          (fun w ↦ 1 + 2 ≤ hubFiveK4.degree w),
        (#(hubFiveK4.neighborFinset none ∩ hubFiveK4.neighborFinset w)).choose 2 = 15 ∧
      (1 + 1 + 2) * (1 + 1 + 2 - 1).choose 2 = 12) := by
  refine ⟨hubFiveK4_free_k2rPendant, ?_⟩
  intro _
  have hN_none : hubFiveK4.neighborFinset none = Finset.univ.erase none := by
    ext x; cases x <;> simp
  have hdeg_none : hubFiveK4.degree none = 15 := by
    rw [← hubFiveK4.card_neighborFinset_eq_degree, hN_none,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_option,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hN_some : ∀ x : Fin 5 × Fin 3,
      hubFiveK4.neighborFinset (some x) =
        insert none ((Finset.univ.erase x.2).image fun j ↦ some (x.1, j)) := by
    intro ⟨b, i⟩; ext y
    cases y with
    | none => simp
    | some c =>
      rcases c with ⟨b', j⟩
      simp only [mem_neighborFinset, hubFiveK4_adj_some_some, Finset.mem_insert,
        Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Option.some.injEq,
        Prod.mk.injEq, reduceCtorEq, false_or]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨j, h2.symm, h1, rfl⟩,
        fun ⟨j', hj', h1, h2⟩ ↦ ⟨h1, h2 ▸ hj'.symm⟩⟩
  have hdeg_some : ∀ x : Fin 5 × Fin 3, hubFiveK4.degree (some x) = 3 := fun x ↦ by
    rw [← hubFiveK4.card_neighborFinset_eq_degree, hN_some x,
      Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Option.some.inj h)).2),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hfilter : ((Finset.univ.erase (none : Option (Fin 5 × Fin 3))).filter
      fun w ↦ 1 + 2 ≤ hubFiveK4.degree w) = Finset.univ.erase none := by
    ext w; cases w with | none => simp | some x => simp [hdeg_some x]
  have hcommon : ∀ x : Fin 5 × Fin 3,
      #(hubFiveK4.neighborFinset none ∩ hubFiveK4.neighborFinset (some x)) = 2 := fun x ↦ by
    have hinter : hubFiveK4.neighborFinset none ∩ hubFiveK4.neighborFinset (some x) =
        (Finset.univ.erase x.2).image fun j ↦ some (x.1, j) := by
      rw [hN_none, hN_some x]; ext y; cases y <;> simp
    rw [hinter, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Option.some.inj h)).2),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  refine ⟨hdeg_none, hdeg_some, ?_, by decide⟩
  rw [hfilter]
  calc ∑ w ∈ Finset.univ.erase (none : Option (Fin 5 × Fin 3)),
        (#(hubFiveK4.neighborFinset none ∩ hubFiveK4.neighborFinset w)).choose 2
      = ∑ _w ∈ Finset.univ.erase (none : Option (Fin 5 × Fin 3)), 1 :=
        Finset.sum_congr rfl fun w hw ↦ by
          cases w with
          | none => exact absurd rfl (Finset.mem_erase.mp hw).1
          | some x => rw [hcommon x]; rfl
    _ = 15 := by
        rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]

/-- Exact $K_{2, 2}$ copy count in $K_4$: `N(K_{2, 2}, K_4) = 3`. -/
theorem copyCount_k22_top_four :
    (⊤ : SimpleGraph (Fin 4)).copyCount (completeBipartiteGraph (Fin 2) (Fin 2)) = 3 := by
  have h := k2tFactor_mul_copyCount_k2t_top 4 (t := 2) (by decide)
  rw [k2tFactor_two] at h
  have hval : 4 * (4 - 1) * (4 - 2).choose 2 = 12 := by decide
  omega

/-- `r = 0` bound: every $K_{2, 0}^{2, 1}$-free graph on `n` vertices contains at most `3` copies of
$K_{2, 2}$, so `ex(n, K_{2, 2}, K_{2, 0}^{2, 1}) ≤ 3` for all `n`. -/
theorem generalizedExtremalNumber_k22_k20Pendant_le_three (n : ℕ) :
    generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2))
      (k2rPendant 2 1 0) ≤ 3 := by
  rw [generalizedExtremalNumber_le_iff]
  intro G hfree
  classical
  have hmul := k2tFactor_mul_copyCount_k2t G (t := 2) (by decide)
  rw [k2tFactor_two] at hmul
  by_cases h0 : G.copyCount (completeBipartiteGraph (Fin 2) (Fin 2)) = 0
  · omega
  · have hpos : 0 < pairCommonChooseSum G 2 := by omega
    rw [pairCommonChooseSum_def] at hpos
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    obtain ⟨a₁, ha₁, hch⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha₀
    have ha01 : a₀ ≠ a₁ := (Finset.mem_erase.mp ha₁).1.symm
    have hge2 : 2 ≤ #(G.neighborFinset a₀ ∩ G.neighborFinset a₁) := by
      by_contra hlt; exact hch (Nat.choose_eq_zero_of_lt (by omega))
    obtain ⟨b₀, hb₀, b₁, hb₁, hb01⟩ :=
      Finset.one_lt_card.mp (show 1 < #(G.neighborFinset a₀ ∩ G.neighborFinset a₁) by omega)
    have ha0b0 : G.Adj a₀ b₀ := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hb₀).1
    have ha1b0 : G.Adj a₁ b₀ := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hb₀).2
    have ha0b1 : G.Adj a₀ b₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hb₁).1
    have ha1b1 : G.Adj a₁ b₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hb₁).2
    let A : Finset (Fin n) := {a₀, a₁, b₀, b₁}
    have hcardA : #A = 4 := by
      simp [A, ha01, hb01, ha0b0.ne, ha0b1.ne, ha1b0.ne, ha1b1.ne]
    have hno_ext : ∀ c : Fin n, c ∉ A → ∀ d : Fin n, ¬G.Adj c d := by
      intro c hc d hcd
      have hcA : c ≠ a₀ ∧ c ≠ a₁ ∧ c ≠ b₀ ∧ c ≠ b₁ := by simpa [A, not_or] using hc
      by_cases hd : d ∈ A
      · have hstep : ∀ u v x y : Fin n, u ∈ A → v ∈ A → x ∈ A → y ∈ A →
            u ≠ v → x ≠ v → y ≠ u → y ≠ x → G.Adj u x → G.Adj v y → G.Adj u c → False := by
          intro u v x y _ hvA hxA hyA huv hxv hyu hyx hux hvy huc
          have hcv : c ≠ v := fun h ↦ hc (h ▸ hvA)
          have hcx : c ≠ x := fun h ↦ hc (h ▸ hxA)
          have hcy : c ≠ y := fun h ↦ hc (h ▸ hyA)
          exact hfree (isContained_k2rPendant_of_sets (p := 2) (q := 1) (r := 0) huv
            (R := ∅) (Finset.empty_subset _) le_rfl (P := {x, c}) (by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
                  ⟨hxv, (G.mem_neighborFinset _ _).mpr hux⟩, Finset.notMem_empty _⟩
              · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
                  ⟨hcv, (G.mem_neighborFinset _ _).mpr huc⟩, Finset.notMem_empty _⟩)
            (by rw [Finset.card_pair hcx.symm]) (Q := {y}) (by
              intro z hz; rw [Finset.mem_singleton.mp hz]
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
                ⟨hyu, (G.mem_neighborFinset _ _).mpr hvy⟩, by simp [hyx, hcy.symm]⟩)
            (by simp))
        simp only [A, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with hd_eq | hd_eq | hd_eq | hd_eq
        · rw [hd_eq] at hcd
          exact hstep a₀ a₁ b₀ b₁ (by simp [A]) (by simp [A]) (by simp [A]) (by simp [A])
            ha01 ha1b0.ne.symm ha0b1.ne.symm hb01.symm ha0b0 ha1b1 hcd.symm
        · rw [hd_eq] at hcd
          exact hstep a₁ a₀ b₀ b₁ (by simp [A]) (by simp [A]) (by simp [A]) (by simp [A])
            ha01.symm ha0b0.ne.symm ha1b1.ne.symm hb01.symm ha1b0 ha0b1 hcd.symm
        · rw [hd_eq] at hcd
          exact hstep b₀ b₁ a₀ a₁ (by simp [A]) (by simp [A]) (by simp [A]) (by simp [A])
            hb01 ha0b1.ne ha1b0.ne ha01.symm ha0b0.symm ha1b1.symm hcd.symm
        · rw [hd_eq] at hcd
          exact hstep b₁ b₀ a₀ a₁ (by simp [A]) (by simp [A]) (by simp [A]) (by simp [A])
            hb01.symm ha0b0.ne ha1b1.ne ha01.symm ha0b1.symm ha1b0.symm hcd.symm
      · have hdA : d ≠ a₀ ∧ d ≠ a₁ ∧ d ≠ b₀ ∧ d ≠ b₁ := by simpa [A, not_or] using hd
        exact hfree (isContained_k2rPendant_of_sets (p := 2) (q := 1) (r := 0) hcA.1.symm
          (R := ∅) (Finset.empty_subset _) le_rfl (P := {b₀, b₁}) (by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
                ⟨hcA.2.2.1.symm, (G.mem_neighborFinset _ _).mpr ha0b0⟩, Finset.notMem_empty _⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
                ⟨hcA.2.2.2.symm, (G.mem_neighborFinset _ _).mpr ha0b1⟩, Finset.notMem_empty _⟩)
          (by rw [Finset.card_pair hb01]) (Q := {d}) (by
            intro z hz; rw [Finset.mem_singleton.mp hz]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
              ⟨hdA.1, (G.mem_neighborFinset _ _).mpr hcd⟩, by simp [hdA.2.2.1, hdA.2.2.2]⟩)
          (by simp))
    have hsum_le : pairCommonChooseSum G 2 ≤ 12 := by
      rw [pairCommonChooseSum_def]
      have hemp_of : ∀ u v : Fin n, (u ∉ A ∨ v ∉ A) →
          G.neighborFinset u ∩ G.neighborFinset v = ∅ := fun u v huv ↦ by
        rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
        rcases huv with hu | hv
        · exact hno_ext u hu x ((G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).1)
        · exact hno_ext v hv x ((G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx).2)
      have hrestrict : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2 =
          ∑ u ∈ A, ∑ v ∈ A.erase u, (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2 := by
        symm
        refine (Finset.sum_congr rfl fun u hu ↦ ?_).trans
          (Finset.sum_subset (Finset.subset_univ A) fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦ by
            rw [hemp_of u v (Or.inl hu), Finset.card_empty]; rfl)
        exact Finset.sum_subset (Finset.erase_subset_erase u (Finset.subset_univ A))
          fun v hv hvA ↦ by
            have hvnot : v ∉ A := fun h ↦ hvA (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hv).1, h⟩)
            rw [hemp_of u v (Or.inr hvnot), Finset.card_empty]; rfl
      rw [hrestrict]
      calc ∑ u ∈ A, ∑ v ∈ A.erase u, (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2
          ≤ ∑ u ∈ A, ∑ _v ∈ A.erase u, 1 := by
            refine Finset.sum_le_sum fun u hu ↦ Finset.sum_le_sum fun v hv ↦ ?_
            have hsub : G.neighborFinset u ∩ G.neighborFinset v ⊆ (A.erase u).erase v := by
              intro x hx
              have hux := (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).1
              have hvx := (G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx).2
              exact Finset.mem_erase.mpr ⟨hvx.ne.symm, Finset.mem_erase.mpr ⟨hux.ne.symm,
                by by_contra hxn; exact hno_ext x hxn u hux.symm⟩⟩
            exact Nat.choose_le_choose 2 ((Finset.card_le_card hsub).trans (by
              rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu, hcardA]))
        _ = 12 := by
            have : ∀ u ∈ A, ∑ _v ∈ A.erase u, (1 : ℕ) = 3 := fun u hu ↦ by
              rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hu, hcardA]
            rw [Finset.sum_congr rfl this, Finset.sum_const, hcardA, smul_eq_mul]
    omega

/-- Counterexample refuting the literal divisibility claim of Proposition 3.1 when `r = 0`:
`(2 + 1 + 0 + 1) ∣ 8`, yet `ex(8, K_{2, 2}, K_{2, 0}^{2, 1}) ≤ 3 < 6`. -/
theorem prop31_r_zero_counterexample_div :
    (2 + 1 + 0 + 1) ∣ 8 ∧
    generalizedExtremalNumber 8 (completeBipartiteGraph (Fin 2) (Fin 2)) (k2rPendant 2 1 0) <
      (8 / (2 + 1 + 0 + 1)) *
        (⊤ : SimpleGraph (Fin (2 + 1 + 0 + 1))).copyCount
          (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  refine ⟨by decide, ?_⟩
  have hle := generalizedExtremalNumber_k22_k20Pendant_le_three 8
  have h4 := copyCount_k22_top_four; omega

/-- Counterexample refuting the literal `+ O(1)` claim of Proposition 3.1 when `r = 0`. -/
theorem prop31_r_zero_counterexample_isBigO :
    ¬ ((fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin 2))
        (k2rPendant 2 1 0) : ℝ) -
      ((n / (2 + 1 + 0 + 1) : ℕ) *
        (⊤ : SimpleGraph (Fin (2 + 1 + 0 + 1))).copyCount
          (completeBipartiteGraph (Fin 2) (Fin 2)) : ℝ)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) := by
  intro hbig
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbig
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  let k := max N (Nat.ceil (max C 0) + 2)
  have hspec := hN (4 * k) (by omega)
  rw [Real.norm_eq_abs, norm_one, mul_one, copyCount_k22_top_four,
    Nat.mul_div_right k (by decide : 0 < 2 + 1 + 0 + 1)] at hspec
  have hle : (generalizedExtremalNumber (4 * k) (completeBipartiteGraph (Fin 2) (Fin 2))
      (k2rPendant 2 1 0) : ℝ) ≤ 3 := by
    exact_mod_cast generalizedExtremalNumber_k22_k20Pendant_le_three (4 * k)
  have hkC : max C 0 + 2 ≤ (k : ℝ) := by
    have : (Nat.ceil (max C 0) : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast (le_max_right N _)
    linarith [Nat.le_ceil (max C 0)]
  have hbound := (abs_le.mp hspec).1
  norm_num at hbound
  linarith [le_max_left C 0, le_max_right C 0]

private lemma card_iso_k21 :
    Nat.card (completeBipartiteGraph (Fin 2) (Fin 1) ≃g
      completeBipartiteGraph (Fin 2) (Fin 1)) = 2 := by
  have hfix : ∀ σ : completeBipartiteGraph (Fin 2) (Fin 1) ≃g
      completeBipartiteGraph (Fin 2) (Fin 1), σ (.inr 0) = .inr 0 := by
    intro σ
    rcases hx : σ (.inr 0) with a | b
    · have h1 := σ.map_rel_iff.mpr (by simp [completeBipartiteGraph_adj] :
        (completeBipartiteGraph (Fin 2) (Fin 1)).Adj (.inl 0) (.inr 0))
      have h2 := σ.map_rel_iff.mpr (by simp [completeBipartiteGraph_adj] :
        (completeBipartiteGraph (Fin 2) (Fin 1)).Adj (.inl 1) (.inr 0))
      rw [hx] at h1 h2
      rcases h0_eq : σ (.inl 0) with _ | j0 <;> rcases h1_eq : σ (.inl 1) with _ | j1
      · rw [h0_eq] at h1; simp [completeBipartiteGraph_adj] at h1
      · rw [h0_eq] at h1; simp [completeBipartiteGraph_adj] at h1
      · rw [h1_eq] at h2; simp [completeBipartiteGraph_adj] at h2
      · have hinj := σ.injective.ne (show (Sum.inl 0 : Fin 2 ⊕ Fin 1) ≠ Sum.inl 1 by decide)
        rw [h0_eq, h1_eq, Subsingleton.elim j0 j1] at hinj
        exact absurd rfl hinj
    · exact congrArg Sum.inr (Subsingleton.elim b 0)
  have h0_inl : ∀ σ : completeBipartiteGraph (Fin 2) (Fin 1) ≃g
      completeBipartiteGraph (Fin 2) (Fin 1), ∃ i : Fin 2, σ (.inl 0) = .inl i := by
    intro σ
    rcases h : σ (.inl 0) with i | j
    · exact ⟨i, rfl⟩
    · have hne := σ.injective.ne (show (Sum.inl 0 : Fin 2 ⊕ Fin 1) ≠ Sum.inr 0 by decide)
      rw [h, hfix σ, Subsingleton.elim j 0] at hne; exact absurd rfl hne
  let e : (completeBipartiteGraph (Fin 2) (Fin 1) ≃g
      completeBipartiteGraph (Fin 2) (Fin 1)) ≃ Fin 2 :=
    { toFun := fun σ ↦ match σ (.inl 0) with | .inl i => i | .inr _ => 0
      invFun := fun i ↦
        { toEquiv := Equiv.sumCongr (Equiv.addLeft i) (Equiv.refl (Fin 1))
          map_rel_iff' := by rintro (a | b) (c | d) <;> simp [completeBipartiteGraph_adj] }
      left_inv := fun σ ↦ by
        obtain ⟨i, hi⟩ := h0_inl σ
        ext x; simp only [RelIso.coe_fn_mk, Equiv.sumCongr_apply, hi]
        rcases x with a | b
        · fin_cases a
          · simp [hi]
          · rcases h1 : σ (.inl 1) with i1 | j1
            · have hne := σ.injective.ne (show (Sum.inl 0 : Fin 2 ⊕ Fin 1) ≠ Sum.inl 1 by decide)
              rw [hi, h1] at hne; fin_cases i <;> fin_cases i1 <;> simp_all
            · have hne := σ.injective.ne (show (Sum.inl 1 : Fin 2 ⊕ Fin 1) ≠ Sum.inr 0 by decide)
              rw [h1, hfix σ, Subsingleton.elim j1 0] at hne; exact absurd rfl hne
        · rw [Subsingleton.elim b 0, hfix σ]; simp
      right_inv := fun i ↦ by simp }
  rw [Nat.card_congr e, Nat.card_fin]

/-- For every `m`, the star `K_{1, m}` is `K_{2, 1}^{1, 0}`-free (`P_4`-free). -/
theorem free_k21Pendant_star (m : ℕ) :
    (k2rPendant 1 0 1).Free (completeBipartiteGraph (Fin 1) (Fin m)) := by
  rintro ⟨c⟩
  have has_deg2 : ∀ (x y₁ y₂ : Fin 2 ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 0), y₁ ≠ y₂ →
      (k2rPendant 1 0 1).Adj x y₁ → (k2rPendant 1 0 1).Adj x y₂ →
      ∃ i : Fin 1, c x = .inl i := by
    intro x y₁ y₂ hne h1 h2
    rcases hcx : c x with i | j
    · exact ⟨i, rfl⟩
    · exfalso
      have ha1 : (completeBipartiteGraph (Fin 1) (Fin m)).Adj (c x) (c y₁) := c.toHom.map_rel h1
      have ha2 : (completeBipartiteGraph (Fin 1) (Fin m)).Adj (c x) (c y₂) := c.toHom.map_rel h2
      rw [hcx] at ha1 ha2
      rcases cy1 : c y₁ with i1 | j1 <;> rcases cy2 : c y₂ with i2 | j2
      · have hne' : c y₁ ≠ c y₂ := c.injective.ne hne
        rw [cy1, cy2, Subsingleton.elim i1 i2] at hne'; exact hne' rfl
      all_goals simp [completeBipartiteGraph_adj, cy1, cy2] at ha1 ha2
  obtain ⟨i1, hi1⟩ := has_deg2 (.inl 0) (.inr (.inl 0)) (.inr (.inr (.inl 0)))
    (by decide) (by simp) (by simp)
  obtain ⟨i2, hi2⟩ := has_deg2 (.inr (.inl 0)) (.inl 0) (.inl 1) (by decide) (by simp) (by simp)
  have hne : c (.inl 0) ≠ c (.inr (.inl 0)) :=
    c.injective.ne (show (Sum.inl 0 : Fin 2 ⊕ Fin 1 ⊕ Fin 1 ⊕ Fin 0) ≠
      Sum.inr (Sum.inl 0) by decide)
  rw [hi1, hi2, Subsingleton.elim i1 i2] at hne; exact hne rfl

private lemma copyCount_k21_top_three :
    (⊤ : SimpleGraph (Fin 3)).copyCount (completeBipartiteGraph (Fin 2) (Fin 1)) = 3 := by
  have hlab : (⊤ : SimpleGraph (Fin 3)).labelledCopyCount
      (completeBipartiteGraph (Fin 2) (Fin 1)) = 6 := by
    rw [labelledCopyCount, Fintype.card_eq_nat_card]
    have hcard : Nat.card ((completeBipartiteGraph (Fin 2) (Fin 1)).Copy
        (⊤ : SimpleGraph (Fin 3))) = Nat.card {f : Fin 3 → Fin 3 // Function.Injective f} := by
      let eqv := finSumFinEquiv (m := 2) (n := 1)
      refine Nat.card_congr
        { toFun := fun c ↦ ⟨fun i ↦ c (eqv.symm i), c.injective.comp eqv.symm.injective⟩
          invFun := fun f ↦
            { toHom :=
                { toFun := fun w ↦ f.1 (eqv w)
                  map_rel' := fun {a b} hab ↦ (f.2.comp eqv.injective).ne
                    ((completeBipartiteGraph (Fin 2) (Fin 1)).ne_of_adj hab) }
              injective' := f.2.comp eqv.injective }
          left_inv := fun c ↦ Copy.ext fun w ↦ congrArg c (eqv.symm_apply_apply w)
          right_inv := fun f ↦ Subtype.ext (funext fun i ↦
            congrArg f.1 (eqv.apply_symm_apply i)) }
    rw [hcard, Nat.card_eq_fintype_card]
    decide
  have hmul := labelledCopyCount_eq_card_iso_mul_copyCount (G := (⊤ : SimpleGraph (Fin 3)))
    (H := completeBipartiteGraph (Fin 2) (Fin 1))
  rw [hlab, card_iso_k21] at hmul; omega

private lemma choose_two_le_copyCount_k21_star (m : ℕ) :
    m * (m - 1) / 2 ≤
      (completeBipartiteGraph (Fin 1) (Fin m)).copyCount
        (completeBipartiteGraph (Fin 2) (Fin 1)) := by
  have _ : Finite ((completeBipartiteGraph (Fin 2) (Fin 1)).Copy
      (completeBipartiteGraph (Fin 1) (Fin m))) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hmul := labelledCopyCount_eq_card_iso_mul_copyCount
    (G := completeBipartiteGraph (Fin 1) (Fin m)) (H := completeBipartiteGraph (Fin 2) (Fin 1))
  rw [card_iso_k21] at hmul
  let P := {p : Fin m × Fin m // p.1 ≠ p.2}
  let mkCopy : P →
      (completeBipartiteGraph (Fin 2) (Fin 1)).Copy (completeBipartiteGraph (Fin 1) (Fin m)) :=
    fun p ↦
      { toHom :=
          { toFun := fun | .inl 0 => .inr p.1.1 | .inl 1 => .inr p.1.2 | .inr 0 => .inl 0
            map_rel' := by
              rintro (i | j) (i' | j') h
              · simp [completeBipartiteGraph_adj] at h
              · fin_cases i <;> (fin_cases j'; simp [completeBipartiteGraph_adj])
              · fin_cases j; fin_cases i' <;> simp [completeBipartiteGraph_adj]
              · simp [completeBipartiteGraph_adj] at h }
        injective' := by
          rintro (i | j) (i' | j') h
          · fin_cases i <;> fin_cases i' <;> first | rfl | exact absurd (Sum.inr.inj h) p.2 |
              exact absurd (Sum.inr.inj h).symm p.2
          · fin_cases i <;> (fin_cases j'; simp at h)
          · fin_cases j; fin_cases i' <;> simp at h
          · exact congrArg Sum.inr (Subsingleton.elim j j') }
  have hinj : Function.Injective mkCopy := by
    intro ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ h
    have h1 := Sum.inr.inj (DFunLike.congr_fun h (.inl 0))
    have h2 := Sum.inr.inj (DFunLike.congr_fun h (.inl 1))
    dsimp at h1 h2; subst h1 h2; rfl
  have hP : m * (m - 1) ≤ Nat.card P := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2) =
        Finset.univ \ Finset.univ.image (fun i : Fin m ↦ (i, i)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin, Nat.mul_sub_left_distrib, mul_one]
  have hlab : m * (m - 1) ≤ (completeBipartiteGraph (Fin 1) (Fin m)).labelledCopyCount
      (completeBipartiteGraph (Fin 2) (Fin 1)) := by
    rw [labelledCopyCount, Fintype.card_eq_nat_card]
    exact hP.trans (Nat.card_le_card_of_injective mkCopy hinj)
  omega

private lemma star_le_generalizedExtremalNumber_k21 {n : ℕ} (hn : 1 ≤ n) :
    (n - 1) * (n - 2) / 2 ≤
      generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin 1)) (k2rPendant 1 0 1) := by
  let e : Fin 1 ⊕ Fin (n - 1) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : 1 + (n - 1) = n))
  let G := (completeBipartiteGraph (Fin 1) (Fin (n - 1))).map e.toEmbedding
  have hfree : (k2rPendant 1 0 1).Free G := by
    refine (free_map_iff_of_forall_exists_adj ?_ _ e.toEmbedding).mpr (free_k21Pendant_star (n - 1))
    rintro (_ | (_ | (_ | b)))
    · exact ⟨.inr (.inl 0), by simp⟩
    · exact ⟨.inl 0, by simp⟩
    · exact ⟨.inl 0, by simp⟩
    · exact Fin.elim0 b
  have hno_k21 : ∀ w : Fin 2 ⊕ Fin 1,
      ∃ w', (completeBipartiteGraph (Fin 2) (Fin 1)).Adj w w' := by
    rintro (a | b)
    · exact ⟨.inr 0, by simp [completeBipartiteGraph_adj]⟩
    · exact ⟨.inl 0, by simp [completeBipartiteGraph_adj]⟩
  have hcopy_eq : G.copyCount (completeBipartiteGraph (Fin 2) (Fin 1)) =
      (completeBipartiteGraph (Fin 1) (Fin (n - 1))).copyCount
        (completeBipartiteGraph (Fin 2) (Fin 1)) :=
    copyCount_map_of_forall_exists_adj hno_k21 _ e.toEmbedding
  have h1 := choose_two_le_copyCount_k21_star (n - 1)
  have h2 := copyCount_le_generalizedExtremalNumber (H := completeBipartiteGraph (Fin 2) (Fin 1))
    (Fintype.card_fin n) hfree
  rw [show n - 1 - 1 = n - 2 by omega] at h1
  omega

/-- Counterexample refuting the literal divisibility claim of Proposition 3.1 when `t = 1`:
`(1 + 0 + 1 + 1) ∣ 6`, yet `(6 / 3) * N(K_{2, 1}, K_3) = 6 < 10 ≤ ex(6, K_{2, 1}, K_{2, 1}^{1, 0})`.
-/
theorem prop31_t_one_counterexample_div :
    (1 + 0 + 1 + 1) ∣ 6 ∧
    (6 / (1 + 0 + 1 + 1)) *
        (⊤ : SimpleGraph (Fin (1 + 0 + 1 + 1))).copyCount
          (completeBipartiteGraph (Fin 2) (Fin 1)) <
      generalizedExtremalNumber 6 (completeBipartiteGraph (Fin 2) (Fin 1)) (k2rPendant 1 0 1) := by
  refine ⟨by decide, ?_⟩
  have h1 := star_le_generalizedExtremalNumber_k21 (n := 6) (by omega)
  have h3 := copyCount_k21_top_three
  omega

/-- Counterexample refuting the literal `+ O(1)` claim of Proposition 3.1 when `t = 1` via stars
`K_{1, n - 1}` (`Ω(n^2)` vs `O(n)`). -/
theorem prop31_t_one_counterexample_isBigO :
    ¬ ((fun n : ℕ ↦ (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin 1))
        (k2rPendant 1 0 1) : ℝ) -
      ((n / (1 + 0 + 1 + 1) : ℕ) *
        (⊤ : SimpleGraph (Fin (1 + 0 + 1 + 1))).copyCount
          (completeBipartiteGraph (Fin 2) (Fin 1)) : ℝ)) =O[atTop]
      (fun _ : ℕ ↦ (1 : ℝ))) := by
  intro hbig
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbig
  obtain ⟨N, hN⟩ := eventually_atTop.mp hC
  let n := max N (2 * Nat.ceil (max C 0) + 10)
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hspec := hN n (le_max_left _ _)
  rw [Real.norm_eq_abs, norm_one, mul_one, copyCount_k21_top_three] at hspec
  have hge_nat := star_le_generalizedExtremalNumber_k21 hn1
  have hdiv_le : (n / (1 + 0 + 1 + 1)) * 3 ≤ n := by omega
  have hge_real : (((n : ℝ) - 1) * ((n : ℝ) - 2)) / 2 ≤
      (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin 1))
        (k2rPendant 1 0 1) : ℝ) := by
    have hdvd : (n - 1) * (n - 2) / 2 * 2 = (n - 1) * (n - 2) := by
      simpa [show n - 1 - 1 = n - 2 by omega] using
        (Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self (n - 1))))
    have h2 : (((n - 1) * (n - 2) : ℕ) : ℝ) = (((n - 1) * (n - 2) / 2 : ℕ) : ℝ) * 2 := by
      exact_mod_cast hdvd.symm
    have h4 : (((n - 1) * (n - 2) / 2 : ℕ) : ℝ) ≤
        (generalizedExtremalNumber n (completeBipartiteGraph (Fin 2) (Fin 1))
          (k2rPendant 1 0 1) : ℝ) := by exact_mod_cast hge_nat
    rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_sub hn2, Nat.cast_one] at h2
    linarith
  have hbound := (abs_le.mp hspec).2
  have hdiv_r : ((n / (1 + 0 + 1 + 1) : ℕ) : ℝ) * 3 ≤ (n : ℝ) := by exact_mod_cast hdiv_le
  have hn_big : 2 * max C 0 + 10 ≤ (n : ℝ) := by
    have h1 : (2 * Nat.ceil (max C 0) + 10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _)
    linarith [Nat.le_ceil (max C 0)]
  nlinarith [le_max_left C 0, le_max_right C 0]

/-- Disjoint union $K_9 \sqcup K_5$ on 14 vertices (`main.tex:420`). -/
def k9DisjointK5 : SimpleGraph (Fin 9 ⊕ Fin 5) where
  Adj x y :=
    match x, y with
    | .inl a, .inl b => a ≠ b
    | .inr a, .inr b => a ≠ b
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with a | a <;> rcases y with b | b <;> first | exact h.symm | exact h⟩
  loopless := ⟨fun x h ↦ by rcases x with a | a <;> exact h rfl⟩

/-- Definitional unfolding of adjacency in `k9DisjointK5`. -/
theorem k9DisjointK5_def (x y : Fin 9 ⊕ Fin 5) :
    k9DisjointK5.Adj x y =
      match x, y with
      | .inl a, .inl b => a ≠ b
      | .inr a, .inr b => a ≠ b
      | _, _ => False := by
  unfold k9DisjointK5; rfl

@[simp] theorem k9DisjointK5_adj_inl_inl (a b : Fin 9) :
    k9DisjointK5.Adj (.inl a) (.inl b) ↔ a ≠ b := by rw [k9DisjointK5_def]

@[simp] theorem k9DisjointK5_adj_inr_inr (a b : Fin 5) :
    k9DisjointK5.Adj (.inr a) (.inr b) ↔ a ≠ b := by rw [k9DisjointK5_def]

@[simp] theorem k9DisjointK5_adj_inl_inr (a : Fin 9) (b : Fin 5) :
    ¬k9DisjointK5.Adj (.inl a) (.inr b) := by rw [k9DisjointK5_def]; exact not_false

@[simp] theorem k9DisjointK5_adj_inr_inl (a : Fin 5) (b : Fin 9) :
    ¬k9DisjointK5.Adj (.inr a) (.inl b) := by rw [k9DisjointK5_def]; exact not_false

private lemma sum_erase_sumType_inl {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α ⊕ β → ℕ) (a : α) (hzero : ∀ b : β, f (.inr b) = 0) :
    ∑ v ∈ Finset.univ.erase (Sum.inl a : α ⊕ β), f v = ∑ b ∈ Finset.univ.erase a, f (.inl b) := by
  have hsub : ∑ v ∈ Finset.univ.erase (Sum.inl a : α ⊕ β), f v =
      ∑ v ∈ (Finset.univ.erase a).image Sum.inl, f v := by
    symm
    refine Finset.sum_subset (fun v hv ↦ ?_) (fun v hv hnot ↦ ?_)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (Sum.inl.inj h), Finset.mem_univ _⟩
    · rcases v with b | b
      · exact absurd (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hv).1 (congrArg Sum.inl h), Finset.mem_univ _⟩, rfl⟩) hnot
      · exact hzero b
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)]

private lemma sum_erase_sumType_inr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : α ⊕ β → ℕ) (a : β) (hzero : ∀ b : α, f (.inl b) = 0) :
    ∑ v ∈ Finset.univ.erase (Sum.inr a : α ⊕ β), f v = ∑ b ∈ Finset.univ.erase a, f (.inr b) := by
  have hsub : ∑ v ∈ Finset.univ.erase (Sum.inr a : α ⊕ β), f v =
      ∑ v ∈ (Finset.univ.erase a).image Sum.inr, f v := by
    symm
    refine Finset.sum_subset (fun v hv ↦ ?_) (fun v hv hnot ↦ ?_)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hb).1 (Sum.inr.inj h), Finset.mem_univ _⟩
    · rcases v with b | b
      · exact hzero b
      · exact absurd (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hv).1 (congrArg Sum.inr h), Finset.mem_univ _⟩, rfl⟩) hnot
  rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr.inj h)]

/-- `N(K_{2, 7}, K_9 ⊔ K_5) = 36` (`main.tex:420`). -/
theorem copyCount_k27_k9DisjointK5 :
    k9DisjointK5.copyCount (completeBipartiteGraph (Fin 2) (Fin 7)) = 36 := by
  classical
  have hmul := k2tFactor_mul_copyCount_k2t k9DisjointK5 (t := 7) (by decide)
  rw [k2tFactor_of_ne_two (by decide)] at hmul
  have hlr : ∀ (a : Fin 9) (b : Fin 5),
      k9DisjointK5.neighborFinset (.inl a) ∩ k9DisjointK5.neighborFinset (.inr b) = ∅ := by
    intro a b
    rw [Finset.eq_empty_iff_forall_notMem]; rintro (c | c) hx <;> simp at hx
  have hll : ∀ a b : Fin 9, a ≠ b →
      #(k9DisjointK5.neighborFinset (.inl a) ∩ k9DisjointK5.neighborFinset (.inl b)) = 7 := by
    intro a b hab
    have heq : k9DisjointK5.neighborFinset (.inl a) ∩ k9DisjointK5.neighborFinset (.inl b) =
        ((Finset.univ.erase a).erase b).image Sum.inl := by
      ext x; rcases x with c | c
      · simp only [Finset.mem_inter, mem_neighborFinset, k9DisjointK5_adj_inl_inl,
          Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, Sum.inl.injEq,
          exists_eq_right]
        exact ⟨fun h ↦ ⟨h.2.symm, h.1.symm⟩, fun h ↦ ⟨h.2.symm, h.1.symm⟩⟩
      · simp
    rw [heq, Finset.card_image_of_injective _ Sum.inl_injective,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hsum : pairCommonChooseSum k9DisjointK5 7 = 72 := by
    rw [pairCommonChooseSum_def, Fintype.sum_sum_type]
    have hright : ∑ a : Fin 5, ∑ v ∈ Finset.univ.erase (Sum.inr a : Fin 9 ⊕ Fin 5),
        (#(k9DisjointK5.neighborFinset (.inr a) ∩ k9DisjointK5.neighborFinset v)).choose 7 = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      rcases v with b | b
      · rw [Finset.inter_comm, hlr b a, Finset.card_empty]; rfl
      · have hle5 : #(k9DisjointK5.neighborFinset (.inr a) ∩
            k9DisjointK5.neighborFinset (.inr b)) ≤ 5 :=
          (Finset.card_le_card fun x hx ↦ by
            rcases x with c | c; · simp at hx
            · exact Finset.mem_image_of_mem _ (Finset.mem_univ c)).trans
            (by rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
              Fintype.card_fin])
        exact Nat.choose_eq_zero_of_lt (by omega)
    have hleft : ∀ a : Fin 9, ∑ v ∈ Finset.univ.erase (Sum.inl a : Fin 9 ⊕ Fin 5),
        (#(k9DisjointK5.neighborFinset (.inl a) ∩ k9DisjointK5.neighborFinset v)).choose 7 = 8 := by
      intro a
      rw [sum_erase_sumType_inl _ a fun b ↦ by rw [hlr a b, Finset.card_empty]; rfl]
      calc ∑ b ∈ Finset.univ.erase a,
            (#(k9DisjointK5.neighborFinset (.inl a) ∩
              k9DisjointK5.neighborFinset (.inl b))).choose 7
          = ∑ _b ∈ Finset.univ.erase a, 1 := Finset.sum_congr rfl fun b hb ↦ by
              rw [hll a b (Finset.mem_erase.mp hb).1.symm]; rfl
        _ = 8 := by rw [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp [hleft, hright]
  omega

/-- $K_{7, 7}$ is $K_{2, 2}^{3, 3}$-free (`main.tex:420`). -/
theorem free_k2rPendant_completeBipartiteGraph_seven_seven :
    (k2rPendant 3 3 2).Free (completeBipartiteGraph (Fin 7) (Fin 7)) := by
  rintro ⟨f⟩
  let r₀ : Fin 2 ⊕ Fin 2 ⊕ Fin 3 ⊕ Fin 3 := .inr (.inl 0)
  have h0r : (completeBipartiteGraph (Fin 7) (Fin 7)).Adj (f (.inl 0)) (f r₀) :=
    f.toHom.map_rel (by simp [r₀])
  have h1r : (completeBipartiteGraph (Fin 7) (Fin 7)).Adj (f (.inl 1)) (f r₀) :=
    f.toHom.map_rel (by simp [r₀])
  have hside : ∀ y : Fin 2 ⊕ Fin 3 ⊕ Fin 3, (f (.inr y)).isLeft = (f r₀).isLeft := by
    rintro (k | (a | b))
    · have hadj : (completeBipartiteGraph (Fin 7) (Fin 7)).Adj (f (.inl 0)) (f (.inr (.inl k))) :=
        f.toHom.map_rel (by simp)
      cases h0 : f (.inl 0) <;> cases hr : f r₀ <;> cases hk : f (.inr (.inl k)) <;>
        simp_all [completeBipartiteGraph_adj]
    · have hadj : (completeBipartiteGraph (Fin 7) (Fin 7)).Adj (f (.inl 0))
          (f (.inr (.inr (.inl a)))) := f.toHom.map_rel (by simp)
      cases h0 : f (.inl 0) <;> cases hr : f r₀ <;> cases ha : f (.inr (.inr (.inl a))) <;>
        simp_all [completeBipartiteGraph_adj]
    · have hadj : (completeBipartiteGraph (Fin 7) (Fin 7)).Adj (f (.inl 1))
          (f (.inr (.inr (.inr b)))) := f.toHom.map_rel (by simp)
      cases h1 : f (.inl 1) <;> cases hr : f r₀ <;> cases hb : f (.inr (.inr (.inr b))) <;>
        simp_all [completeBipartiteGraph_adj]
  cases hr : f r₀ with
  | inl x =>
    let g : Fin 2 ⊕ Fin 3 ⊕ Fin 3 → Fin 7 := fun y ↦ (f (.inr y)).getLeft (by rw [hside y, hr]; rfl)
    have hinj : Function.Injective g := fun y₁ y₂ heq ↦ by
      apply Sum.inr_injective; apply f.injective; change f (.inr y₁) = f (.inr y₂)
      rw [← Sum.inl_getLeft (f (.inr y₁)) (by rw [hside y₁, hr]; rfl),
        ← Sum.inl_getLeft (f (.inr y₂)) (by rw [hside y₂, hr]; rfl)]
      exact congrArg Sum.inl heq
    have hle := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_sum, Fintype.card_fin] at hle; omega
  | inr x =>
    have hR : ∀ y, (f (.inr y)).isRight = true := fun y ↦ by
      have h := hside y; rw [hr] at h; cases hfy : f (.inr y) <;> simp_all
    let g : Fin 2 ⊕ Fin 3 ⊕ Fin 3 → Fin 7 := fun y ↦ (f (.inr y)).getRight (hR y)
    have hinj : Function.Injective g := fun y₁ y₂ heq ↦ by
      apply Sum.inr_injective; apply f.injective; change f (.inr y₁) = f (.inr y₂)
      rw [← Sum.inr_getRight (f (.inr y₁)) (hR y₁), ← Sum.inr_getRight (f (.inr y₂)) (hR y₂)]
      exact congrArg Sum.inr heq
    have hle := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_sum, Fintype.card_fin] at hle; omega

/-- `N(K_{2, 7}, K_{7, 7}) = 42` (`main.tex:420`). -/
theorem copyCount_k27_completeBipartiteGraph_seven_seven :
    (completeBipartiteGraph (Fin 7) (Fin 7)).copyCount
      (completeBipartiteGraph (Fin 2) (Fin 7)) = 42 := by
  classical
  have hmul := k2tFactor_mul_copyCount_k2t (completeBipartiteGraph (Fin 7) (Fin 7)) (t := 7)
    (by decide)
  rw [k2tFactor_of_ne_two (by decide)] at hmul
  let K := completeBipartiteGraph (Fin 7) (Fin 7)
  have hll : ∀ a b : Fin 7, #(K.neighborFinset (.inl a) ∩ K.neighborFinset (.inl b)) = 7 :=
    fun a b ↦ by
      have heq : K.neighborFinset (.inl a) ∩ K.neighborFinset (.inl b) =
          (Finset.univ : Finset (Fin 7)).image Sum.inr := by
        ext x; rcases x with c | c <;> simp [K, completeBipartiteGraph_adj]
      rw [heq, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
        Fintype.card_fin]
  have hrr : ∀ a b : Fin 7, #(K.neighborFinset (.inr a) ∩ K.neighborFinset (.inr b)) = 7 :=
    fun a b ↦ by
      have heq : K.neighborFinset (.inr a) ∩ K.neighborFinset (.inr b) =
          (Finset.univ : Finset (Fin 7)).image Sum.inl := by
        ext x; rcases x with c | c <;> simp [K, completeBipartiteGraph_adj]
      rw [heq, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_fin]
  have hlr : ∀ a b : Fin 7, K.neighborFinset (.inl a) ∩ K.neighborFinset (.inr b) = ∅ :=
    fun a b ↦ by
      rw [Finset.eq_empty_iff_forall_notMem]
      rintro (c | c) hx <;> simp [K, completeBipartiteGraph_adj] at hx
  have hsum : pairCommonChooseSum K 7 = 84 := by
    rw [pairCommonChooseSum_def, Fintype.sum_sum_type]
    have h1 : ∀ a : Fin 7, ∑ v ∈ Finset.univ.erase (Sum.inl a : Fin 7 ⊕ Fin 7),
        (#(K.neighborFinset (.inl a) ∩ K.neighborFinset v)).choose 7 = 6 := fun a ↦ by
      rw [sum_erase_sumType_inl _ a fun b ↦ by rw [hlr a b, Finset.card_empty]; rfl]
      calc ∑ b ∈ Finset.univ.erase a,
            (#(K.neighborFinset (.inl a) ∩ K.neighborFinset (.inl b))).choose 7
          = ∑ _b ∈ Finset.univ.erase a, 1 := Finset.sum_congr rfl fun b _ ↦ by rw [hll a b]; rfl
        _ = 6 := by rw [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h2 : ∀ a : Fin 7, ∑ v ∈ Finset.univ.erase (Sum.inr a : Fin 7 ⊕ Fin 7),
        (#(K.neighborFinset (.inr a) ∩ K.neighborFinset v)).choose 7 = 6 := fun a ↦ by
      rw [sum_erase_sumType_inr _ a fun b ↦ by
        rw [Finset.inter_comm, hlr b a, Finset.card_empty]; rfl]
      calc ∑ b ∈ Finset.univ.erase a,
            (#(K.neighborFinset (.inr a) ∩ K.neighborFinset (.inr b))).choose 7
          = ∑ _b ∈ Finset.univ.erase a, 1 := Finset.sum_congr rfl fun b _ ↦ by rw [hrr a b]; rfl
        _ = 6 := by rw [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp [h1, h2]
  dsimp only [K] at hsum; omega

/-- Line-420 benchmark (`main.tex:420`): `42 ≤ ex(14, K_{2, 7}, K_{2, 2}^{3, 3})`, strictly
exceeding `N(K_{2, 7}, K_9 ⊔ K_5) = 36`. -/
theorem le_generalizedExtremalNumber_fourteen_k27_k22Pendant :
    42 ≤ generalizedExtremalNumber 14 (completeBipartiteGraph (Fin 2) (Fin 7))
      (k2rPendant 3 3 2) := by
  rw [← copyCount_k27_completeBipartiteGraph_seven_seven]
  exact copyCount_le_generalizedExtremalNumber
    (show Fintype.card (Fin 7 ⊕ Fin 7) = 14 by decide)
    free_k2rPendant_completeBipartiteGraph_seven_seven

end CounterexamplesAndBenchmark

end Papers.arxiv_2107_10610
