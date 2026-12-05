module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Aaron Potechin, Goutham
   Rajendran, Madhur Tulsiani, Jeff Xu, "Sum-of-Squares Lower Bounds for Sparse Independent
   Set", arXiv:2111.09250, https://arxiv.org/abs/2111.09250. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.StatisticalDistance
public import Papers.arxiv_2111_09250.PBiasedFourier
public import Papers.arxiv_2111_09250.PlantedDistribution

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Repaired Edge-Count Distinguishability for the Naïve Planted Distribution

Companion to `PlantedDistribution.lean` for Proposition 4.1 (`pseudocalibration.tex:41-57`):

- `edgeCount`, `bernoulliAverage_edgeCount`, `bernoulliAverage_edgeCount_var`,
  `planted_bernoulliAverage_edgeCount`: exact means and variances of the edge count under
  `G(n, p)` and `𝒟_pl`.
- `naive_planted_edge_distinguishable`: explicit non-asymptotic TV lower bound via the edge-count
  threshold test `|E(G)| ≤ p (1 - q^2 / 2) C(n, 2)`, showing distinguishability w.h.p. whenever
  `d k^4 / n^3 → ∞` and `k → ∞` (the sharp threshold `d = o(n^{1/3})` at `k = Θ(n/d)`).
-/

public section

namespace Papers.arxiv_2111_09250

open Finset Real
open scoped BigOperators NNReal Cslib.Probability.PMF

/-- Number of edges in a graph represented by `ω : NonDiagEdge n → Bool`. -/
def edgeCount {n : ℕ} (ω : NonDiagEdge n → Bool) : ℝ :=
  ∑ e : NonDiagEdge n, if ω e then (1 : ℝ) else 0

/-- Exact expected edge count under `G(n, p)`: `E[|E(G)|] = p * C(n, 2)`. -/
theorem bernoulliAverage_edgeCount {n : ℕ} (p : ℝ) :
    Cslib.BitString.bernoulliAverage p (edgeCount (n := n)) = p * (n.choose 2 : ℝ) := by
  unfold edgeCount
  rw [Cslib.BitString.bernoulliAverage_sum]
  have hterm : ∀ e : NonDiagEdge n,
      Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
        if ω e then (1 : ℝ) else 0) = p := fun e ↦ by
    have hprod : ∀ ω : NonDiagEdge n → Bool,
        (if ω e then (1 : ℝ) else 0) =
          ∏ e' : NonDiagEdge n, if e' = e then (if ω e' then (1 : ℝ) else 0) else 1 :=
      fun ω ↦ by simp
    simp_rw [hprod]
    rw [Cslib.BitString.bernoulliAverage_prod
      (g := fun e' b ↦ if e' = e then (if b then (1 : ℝ) else 0) else 1),
      Finset.prod_eq_single e]
    · simp
    · intro e' _ he'; simp only [he', ↓reduceIte]; ring
    · intro h; exact (h (Finset.mem_univ e)).elim
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_nonDiagEdge, nsmul_eq_mul, mul_comm]

/-- Exact variance of `edgeCount` under `G(n, p)`: `Var[|E(G)|] = p * (1 - p) * C(n, 2)`. -/
theorem bernoulliAverage_edgeCount_var {n : ℕ} (p : ℝ) :
    Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
      (edgeCount ω - p * (n.choose 2 : ℝ)) ^ 2) = p * (1 - p) * (n.choose 2 : ℝ) := by
  have hdiff : ∀ ω : NonDiagEdge n → Bool,
      edgeCount ω - p * (n.choose 2 : ℝ) =
        ∑ e : NonDiagEdge n, ((if ω e then (1 : ℝ) else 0) - p) := fun ω ↦ by
    unfold edgeCount
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_nonDiagEdge, nsmul_eq_mul,
      mul_comm]
  simp_rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Cslib.BitString.bernoulliAverage_sum]
  have hinner : ∀ e₁ : NonDiagEdge n,
      Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
        ∑ e₂ : NonDiagEdge n, ((if ω e₁ then (1 : ℝ) else 0) - p) *
          ((if ω e₂ then (1 : ℝ) else 0) - p)) = p * (1 - p) := by
    intro e₁
    rw [Cslib.BitString.bernoulliAverage_sum, Finset.sum_eq_single e₁]
    · have hprod : ∀ ω : NonDiagEdge n → Bool,
          ((if ω e₁ then (1 : ℝ) else 0) - p) * ((if ω e₁ then (1 : ℝ) else 0) - p) =
            ∏ e : NonDiagEdge n, if e = e₁ then ((if ω e then (1 : ℝ) else 0) - p) ^ 2 else 1 :=
        fun ω ↦ by simp [sq]
      simp_rw [hprod]
      rw [Cslib.BitString.bernoulliAverage_prod
        (g := fun e b ↦ if e = e₁ then ((if b then (1 : ℝ) else 0) - p) ^ 2 else 1),
        Finset.prod_eq_single e₁]
      · simp only [↓reduceIte, Bool.false_eq_true]; ring
      · intro e _ he; simp only [he, ↓reduceIte]; ring
      · intro h; exact (h (Finset.mem_univ e₁)).elim
    · intro e₂ _ hne
      have hprod : ∀ ω : NonDiagEdge n → Bool,
          ((if ω e₁ then (1 : ℝ) else 0) - p) * ((if ω e₂ then (1 : ℝ) else 0) - p) =
            ∏ e : NonDiagEdge n, if e = e₁ then ((if ω e then (1 : ℝ) else 0) - p)
              else if e = e₂ then ((if ω e then (1 : ℝ) else 0) - p) else 1 := fun ω ↦ by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e₁),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e₂⟩)]
        have hrest : ∏ e ∈ (Finset.univ.erase e₁).erase e₂,
            (if e = e₁ then ((if ω e then (1 : ℝ) else 0) - p)
              else if e = e₂ then ((if ω e then (1 : ℝ) else 0) - p) else 1) = 1 :=
          Finset.prod_eq_one fun e he ↦ by
            have h1 : e ≠ e₂ := (Finset.mem_erase.mp he).1
            have h2 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
            simp [h1, h2]
        simp [hne, hrest]
      simp_rw [hprod]
      rw [Cslib.BitString.bernoulliAverage_prod
        (g := fun e b ↦ if e = e₁ then ((if b then (1 : ℝ) else 0) - p)
          else if e = e₂ then ((if b then (1 : ℝ) else 0) - p) else 1)]
      refine Finset.prod_eq_zero (Finset.mem_univ e₁) ?_
      simp only [↓reduceIte, Bool.false_eq_true]; ring
    · intro h; exact (h (Finset.mem_univ e₁)).elim
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_nonDiagEdge, nsmul_eq_mul]; ring

/-- Exact expected edge count under `𝒟_pl`: `E_{pl}[|E(G̃)|] = p * (1 - q^2) * C(n, 2)`. -/
theorem planted_bernoulliAverage_edgeCount {n : ℕ} (p q : ℝ) :
    Cslib.BitString.bernoulliAverage q (fun s : Fin n → Bool ↦
      Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
        edgeCount (plantedGraphOf (boolToFinset s) ω))) =
      p * (1 - q ^ 2) * (n.choose 2 : ℝ) := by
  have hinner : ∀ s : Fin n → Bool,
      Cslib.BitString.bernoulliAverage p (fun ω : NonDiagEdge n → Bool ↦
        edgeCount (plantedGraphOf (boolToFinset s) ω)) =
      ∑ e : NonDiagEdge n, if e ∈ edgesInside (boolToFinset s) then (0 : ℝ) else p := by
    intro s
    unfold edgeCount
    rw [Cslib.BitString.bernoulliAverage_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ edgesInside (boolToFinset s)
    · have hall : ∀ v ∈ e.1, v ∈ boolToFinset s := mem_edgesInside.mp he
      have h0 : ∀ ω : NonDiagEdge n → Bool,
          (if plantedGraphOf (boolToFinset s) ω e then (1 : ℝ) else 0) = 0 := fun ω ↦ by
        rw [plantedGraphOf_apply, ite_eq_left hall]; simp
      simp_rw [h0]
      rw [ite_eq_left he, Cslib.BitString.bernoulliAverage_const]
    · have hnot : ¬ ∀ v ∈ e.1, v ∈ boolToFinset s := fun h ↦ he (mem_edgesInside.mpr h)
      simp only [he, ↓reduceIte, plantedGraphOf_apply, hnot]
      have hprod : ∀ ω : NonDiagEdge n → Bool,
          (if ω e then (1 : ℝ) else 0) =
            ∏ e' : NonDiagEdge n, if e' = e then (if ω e' then (1 : ℝ) else 0) else 1 :=
        fun ω ↦ by simp
      simp_rw [hprod]
      rw [Cslib.BitString.bernoulliAverage_prod
        (g := fun e' b ↦ if e' = e then (if b then (1 : ℝ) else 0) else 1),
        Finset.prod_eq_single e]
      · simp
      · intro e' _ he'; simp only [he', ↓reduceIte]; ring
      · intro h; exact (h (Finset.mem_univ e)).elim
  simp_rw [hinner]
  rw [Cslib.BitString.bernoulliAverage_sum]
  have hterm : ∀ e : NonDiagEdge n,
      Cslib.BitString.bernoulliAverage q (fun s : Fin n → Bool ↦
        if e ∈ edgesInside (boolToFinset s) then (0 : ℝ) else p) = p * (1 - q ^ 2) := by
    intro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      have hrew : ∀ s : Fin n → Bool,
          (if (⟨s(u, v), he⟩ : NonDiagEdge n) ∈ edgesInside (boolToFinset s) then (0 : ℝ) else p) =
          p - p * (if ({u, v} : Finset (Fin n)) ⊆ boolToFinset s then (1 : ℝ) else 0) := fun s ↦ by
        have hmem : (⟨s(u, v), he⟩ : NonDiagEdge n) ∈ edgesInside (boolToFinset s) ↔
            ({u, v} : Finset (Fin n)) ⊆ boolToFinset s := by
          simp only [mem_edgesInside, Sym2.mem_iff, Finset.insert_subset_iff,
            Finset.singleton_subset_iff]
          exact ⟨fun h ↦ ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩,
            fun ⟨hu, hv⟩ w hw ↦ by rcases hw with rfl | rfl <;> assumption⟩
        by_cases h : ({u, v} : Finset (Fin n)) ⊆ boolToFinset s
        · rw [ite_eq_left (hmem.mpr h), ite_eq_left h]; ring
        · rw [ite_eq_right (fun h' ↦ h (hmem.mp h')), ite_eq_right h]; ring
      simp_rw [hrew]
      rw [Cslib.BitString.bernoulliAverage_sub, Cslib.BitString.bernoulliAverage_const,
        Cslib.BitString.bernoulliAverage_const_mul, bernoulliAverage_subset_ind,
        Finset.card_pair huv]
      ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_nonDiagEdge, nsmul_eq_mul]; ring

/-- Helper: variance of `C(|S|, 2)` for `S ~ Bin(n, q)` is bounded by
`C(n, 2) * q^2 + n^3 * q^3`. -/
private lemma var_choose_two_le {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (_hq1 : q ≤ 1) :
    Cslib.BitString.bernoulliAverage q (fun s : Fin n → Bool ↦
      (((boolToFinset s).card.choose 2 : ℝ) - q ^ 2 * (n.choose 2 : ℝ)) ^ 2) ≤
      (n.choose 2 : ℝ) * q ^ 2 + (n : ℝ) ^ 3 * q ^ 3 := by
  have hsum_e : ∀ s : Fin n → Bool,
      ((boolToFinset s).card.choose 2 : ℝ) - q ^ 2 * (n.choose 2 : ℝ) =
        ∑ e : NonDiagEdge n,
          ((if edgeFinsetVerts {e} ⊆ boolToFinset s then (1 : ℝ) else 0) - q ^ 2) := fun s ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_nonDiagEdge, nsmul_eq_mul,
      mul_comm]
    congr 1
    rw [← card_edgesInside (boolToFinset s)]
    have hcard_eq : (edgesInside (boolToFinset s)).card =
        ∑ e : NonDiagEdge n, if e ∈ edgesInside (boolToFinset s) then 1 else 0 := by
      simp only [Finset.sum_boole, Nat.cast_id, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hcard_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hiff : e ∈ edgesInside (boolToFinset s) ↔ edgeFinsetVerts {e} ⊆ boolToFinset s := by
      simp [mem_edgesInside, Finset.subset_iff, mem_edgeFinsetVerts]
    by_cases h : e ∈ edgesInside (boolToFinset s)
    · simp [h, hiff.mp h]
    · simp [h, show ¬ edgeFinsetVerts {e} ⊆ boolToFinset s from fun h' ↦ h (hiff.mpr h')]
  have hcard2 : ∀ e : NonDiagEdge n, (edgeFinsetVerts {e}).card = 2 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hEq : edgeFinsetVerts {⟨s(u, v), he⟩} = {u, v} := by
        ext w; simp [mem_edgeFinsetVerts, Sym2.mem_iff]
      rw [hEq, Finset.card_pair (Sym2.mk_isDiag_iff.not.mp he)]
  simp_rw [hsum_e, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Cslib.BitString.bernoulliAverage_sum]
  have hcov : ∀ e₁ e₂ : NonDiagEdge n,
      Cslib.BitString.bernoulliAverage q (fun s : Fin n → Bool ↦
        ((if edgeFinsetVerts {e₁} ⊆ boolToFinset s then (1 : ℝ) else 0) - q ^ 2) *
          ((if edgeFinsetVerts {e₂} ⊆ boolToFinset s then (1 : ℝ) else 0) - q ^ 2)) =
      q ^ (edgeFinsetVerts {e₁} ∪ edgeFinsetVerts {e₂}).card - q ^ 4 := by
    intro e₁ e₂
    have hexp : ∀ s : Fin n → Bool,
        ((if edgeFinsetVerts {e₁} ⊆ boolToFinset s then (1 : ℝ) else 0) - q ^ 2) *
          ((if edgeFinsetVerts {e₂} ⊆ boolToFinset s then (1 : ℝ) else 0) - q ^ 2) =
        (if edgeFinsetVerts {e₁} ∪ edgeFinsetVerts {e₂} ⊆ boolToFinset s then (1 : ℝ) else 0) -
          q ^ 2 * (if edgeFinsetVerts {e₁} ⊆ boolToFinset s then (1 : ℝ) else 0) -
          q ^ 2 * (if edgeFinsetVerts {e₂} ⊆ boolToFinset s then (1 : ℝ) else 0) +
          q ^ 4 := fun s ↦ by
      by_cases h1 : edgeFinsetVerts {e₁} ⊆ boolToFinset s <;>
        by_cases h2 : edgeFinsetVerts {e₂} ⊆ boolToFinset s
      · have hU : edgeFinsetVerts {e₁} ∪ edgeFinsetVerts {e₂} ⊆ boolToFinset s :=
          Finset.union_subset h1 h2
        simp [h1, h2, hU]; ring
      · have hU : ¬ edgeFinsetVerts {e₁} ∪ edgeFinsetVerts {e₂} ⊆ boolToFinset s :=
          fun h ↦ h2 ((Finset.union_subset_iff.mp h).2)
        simp [h1, h2, hU]; ring
      · have hU : ¬ edgeFinsetVerts {e₁} ∪ edgeFinsetVerts {e₂} ⊆ boolToFinset s :=
          fun h ↦ h1 ((Finset.union_subset_iff.mp h).1)
        simp [h1, h2, hU]; ring
      · have hU : ¬ edgeFinsetVerts {e₁} ∪ edgeFinsetVerts {e₂} ⊆ boolToFinset s :=
          fun h ↦ h1 ((Finset.union_subset_iff.mp h).1)
        simp [h1, h2, hU]; ring
    simp_rw [hexp]
    rw [Cslib.BitString.bernoulliAverage_add, Cslib.BitString.bernoulliAverage_sub,
      Cslib.BitString.bernoulliAverage_sub, Cslib.BitString.bernoulliAverage_const_mul,
      Cslib.BitString.bernoulliAverage_const_mul, Cslib.BitString.bernoulliAverage_const,
      bernoulliAverage_subset_ind, bernoulliAverage_subset_ind, bernoulliAverage_subset_ind,
      hcard2 e₁, hcard2 e₂]
    ring
  have hinner : ∀ e₁ : NonDiagEdge n,
      Cslib.BitString.bernoulliAverage q (fun s : Fin n → Bool ↦
        ∑ e₂ : NonDiagEdge n,
          ((if edgeFinsetVerts {e₁} ⊆ boolToFinset s then (1 : ℝ) else 0) - q ^ 2) *
            ((if edgeFinsetVerts {e₂} ⊆ boolToFinset s then (1 : ℝ) else 0) - q ^ 2)) ≤
      q ^ 2 + 2 * (n : ℝ) * q ^ 3 := by
    intro e₁
    rw [Cslib.BitString.bernoulliAverage_sum]
    simp_rw [hcov]
    have hpt : ∀ e₂ : NonDiagEdge n,
        q ^ (edgeFinsetVerts {e₁} ∪ edgeFinsetVerts {e₂}).card - q ^ 4 ≤
        (if e₂ = e₁ then q ^ 2 else 0) +
          (if e₂ ≠ e₁ ∧ ¬ Disjoint (edgeFinsetVerts {e₁}) (edgeFinsetVerts {e₂}) then q ^ 3
            else 0) := by
      intro e₂
      have hcu := Finset.card_union_add_card_inter (edgeFinsetVerts {e₁}) (edgeFinsetVerts {e₂})
      rw [hcard2 e₁, hcard2 e₂] at hcu
      by_cases hEq : e₂ = e₁
      · subst hEq
        simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero,
          Finset.union_idempotent, hcard2 e₂]
        linarith [pow_nonneg hq0 4]
      · by_cases hdisj : Disjoint (edgeFinsetVerts {e₁}) (edgeFinsetVerts {e₂})
        · have hinter0 : (edgeFinsetVerts {e₁} ∩ edgeFinsetVerts {e₂}).card = 0 := by
            rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, Finset.card_empty]
          have hun4 : (edgeFinsetVerts {e₁} ∪ edgeFinsetVerts {e₂}).card = 4 := by omega
          simp [hEq, hdisj, hun4]
        · have hinter_pos : 1 ≤ (edgeFinsetVerts {e₁} ∩ edgeFinsetVerts {e₂}).card := by
            rw [Finset.one_le_card]
            exact Finset.not_disjoint_iff.mp hdisj |> fun ⟨x, hx1, hx2⟩ ↦
              ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
          have hinter_le1 : (edgeFinsetVerts {e₁} ∩ edgeFinsetVerts {e₂}).card ≤ 1 := by
            by_contra hgt
            push Not at hgt
            have hsub : edgeFinsetVerts {e₁} = edgeFinsetVerts {e₂} := by
              have h1 : edgeFinsetVerts {e₁} ∩ edgeFinsetVerts {e₂} = edgeFinsetVerts {e₁} :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard2 e₁]; omega)
              have h2 : edgeFinsetVerts {e₁} ∩ edgeFinsetVerts {e₂} = edgeFinsetVerts {e₂} :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard2 e₂]; omega)
              exact h1.symm.trans h2
            apply hEq
            rcases e₁ with ⟨s₁, hs₁⟩; rcases e₂ with ⟨s₂, hs₂⟩
            apply Subtype.ext
            induction s₁ using Sym2.ind with
            | _ u₁ v₁ =>
              induction s₂ using Sym2.ind with
              | _ u₂ v₂ =>
                have h1 : edgeFinsetVerts {⟨s(u₁, v₁), hs₁⟩} = {u₁, v₁} := by
                  ext w; simp [mem_edgeFinsetVerts, Sym2.mem_iff]
                have h2 : edgeFinsetVerts {⟨s(u₂, v₂), hs₂⟩} = {u₂, v₂} := by
                  ext w; simp [mem_edgeFinsetVerts, Sym2.mem_iff]
                rw [h1, h2] at hsub
                have hu : u₂ = u₁ ∨ u₂ = v₁ := by
                  simpa only [Finset.mem_insert, Finset.mem_singleton, true_or, true_iff] using
                    Finset.ext_iff.mp hsub.symm u₂
                have hv : v₂ = u₁ ∨ v₂ = v₁ := by
                  simpa only [Finset.mem_insert, Finset.mem_singleton, or_true, true_iff] using
                    Finset.ext_iff.mp hsub.symm v₂
                have hne : u₂ ≠ v₂ := Sym2.mk_isDiag_iff.not.mp hs₂
                rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
                · exact (hne rfl).elim
                · rfl
                · exact Sym2.eq_swap
                · exact (hne rfl).elim
          have hun3 : (edgeFinsetVerts {e₁} ∪ edgeFinsetVerts {e₂}).card = 3 := by omega
          simp only [hEq, ↓reduceIte, ne_eq, not_false_eq_true, hdisj, and_self, zero_add, hun3]
          linarith [pow_nonneg hq0 4]
    refine (Finset.sum_le_sum fun e₂ _ ↦ hpt e₂).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    gcongr
    have hcnt : ((Finset.univ : Finset (NonDiagEdge n)).filter
        fun e₂ ↦ e₂ ≠ e₁ ∧ ¬ Disjoint (edgeFinsetVerts {e₁}) (edgeFinsetVerts {e₂})).card ≤
        2 * n := by
      rcases e₁ with ⟨s₁, hs₁⟩
      induction s₁ using Sym2.ind with
      | _ u v =>
        let S₁ := (Finset.univ : Finset (NonDiagEdge n)).filter fun e₂ ↦ u ∈ e₂.1
        let S₂ := (Finset.univ : Finset (NonDiagEdge n)).filter fun e₂ ↦ v ∈ e₂.1
        have hsub : (Finset.univ.filter fun e₂ : NonDiagEdge n ↦
            e₂ ≠ ⟨s(u, v), hs₁⟩ ∧
              ¬ Disjoint (edgeFinsetVerts {⟨s(u, v), hs₁⟩}) (edgeFinsetVerts {e₂})) ⊆
            S₁ ∪ S₂ := by
          intro e₂ he₂
          have hnd := (Finset.mem_filter.mp he₂).2.2
          obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hnd
          have hw_uv : w = u ∨ w = v := by
            simpa [mem_edgeFinsetVerts, Sym2.mem_iff] using hw1
          have hw_e2 : w ∈ e₂.1 := by simpa [mem_edgeFinsetVerts] using hw2
          rw [Finset.mem_union]
          rcases hw_uv with rfl | rfl
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_e2⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_e2⟩)
        have hbound_S : ∀ x : Fin n,
            ((Finset.univ : Finset (NonDiagEdge n)).filter fun e₂ ↦ x ∈ e₂.1).card ≤ n := by
          intro x
          have hinj : Function.Injective (fun e : { e₂ : NonDiagEdge n // x ∈ e₂.1 } ↦
              Sym2.Mem.other e.2) := by
            rintro ⟨⟨a, ha⟩, hxa⟩ ⟨⟨b, hb⟩, hxb⟩ hEq
            dsimp only at hEq
            apply Subtype.ext; apply Subtype.ext
            have h1 := Sym2.other_spec hxa
            have h2 := Sym2.other_spec hxb
            rw [← h1, ← h2, hEq]
          calc ((Finset.univ : Finset (NonDiagEdge n)).filter fun e₂ ↦ x ∈ e₂.1).card
              = Fintype.card { e₂ : NonDiagEdge n // x ∈ e₂.1 } := by rw [Fintype.card_subtype]
            _ ≤ Fintype.card (Fin n) := Fintype.card_le_of_injective _ hinj
            _ = n := Fintype.card_fin n
        calc _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hsub
          _ ≤ S₁.card + S₂.card := Finset.card_union_le _ _
          _ ≤ n + n := add_le_add (hbound_S u) (hbound_S v)
          _ = 2 * n := by ring
    exact_mod_cast hcnt
  have hrew : (∑ a : NonDiagEdge n,
      Cslib.BitString.bernoulliAverage q (fun s : Fin n → Bool ↦
        ∑ i : NonDiagEdge n,
          ((if edgeFinsetVerts {a} ⊆ boolToFinset s then (1 : ℝ) else 0) - q ^ 2) *
            ((if edgeFinsetVerts {i} ⊆ boolToFinset s then (1 : ℝ) else 0) - q ^ 2))) ≤
      (n.choose 2 : ℝ) * q ^ 2 + (n : ℝ) ^ 3 * q ^ 3 := by
    calc _ ≤ ∑ _e₁ : NonDiagEdge n, (q ^ 2 + 2 * (n : ℝ) * q ^ 3) :=
          Finset.sum_le_sum fun e _ ↦ hinner e
      _ = (n.choose 2 : ℝ) * q ^ 2 + 2 * (n.choose 2 : ℝ) * (n : ℝ) * q ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, card_nonDiagEdge, nsmul_eq_mul]; ring
      _ ≤ (n.choose 2 : ℝ) * q ^ 2 + (n : ℝ) ^ 3 * q ^ 3 := by
          have hch : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
            rw [Nat.choose_two_right]
            have h1 : n * (n - 1) / 2 * 2 ≤ n * (n - 1) := Nat.div_mul_le_self _ 2
            have h1R : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
              exact_mod_cast h1
            have h2 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
            nlinarith
          have hmul : 2 * (n.choose 2 : ℝ) * (n : ℝ) * q ^ 3 ≤ (n : ℝ) ^ 2 * (n : ℝ) * q ^ 3 := by
            have := mul_le_mul_of_nonneg_right hch (show 0 ≤ (n : ℝ) * q ^ 3 by positivity)
            linarith
          linarith
  simpa only [sq] using hrew

/-- Helper: event-probability gap is bounded above by statistical distance. -/
private lemma sub_sum_le_pmf_dist {α : Type*} [Fintype α]
    (P Q : PMF α) (A : Finset α) :
    (∑ x ∈ A, (P x).toReal) - (∑ x ∈ A, (Q x).toReal) ≤ dist P Q := by
  classical
  have hP1 : ∑ x : α, (P x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ _),
      ← (hasSum_fintype P).tsum_eq, PMF.tsum_coe, ENNReal.toReal_one]
  have hQ1 : ∑ x : α, (Q x).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ _),
      ← (hasSum_fintype Q).tsum_eq, PMF.tsum_coe, ENNReal.toReal_one]
  have hsplitP : ∑ x ∈ A, (P x).toReal + ∑ x ∈ Aᶜ, (P x).toReal = 1 := by
    rw [Finset.sum_add_sum_compl, hP1]
  have hsplitQ : ∑ x ∈ A, (Q x).toReal + ∑ x ∈ Aᶜ, (Q x).toReal = 1 := by
    rw [Finset.sum_add_sum_compl, hQ1]
  have h1 : (∑ x ∈ A, (P x).toReal) - (∑ x ∈ A, (Q x).toReal) ≤
      ∑ x ∈ A, |(P x).toReal - (Q x).toReal| := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun x _ ↦ le_abs_self _
  have h2 : (∑ x ∈ A, (P x).toReal) - (∑ x ∈ A, (Q x).toReal) ≤
      ∑ x ∈ Aᶜ, |(P x).toReal - (Q x).toReal| := by
    have heq : (∑ x ∈ A, (P x).toReal) - (∑ x ∈ A, (Q x).toReal) =
        ∑ x ∈ Aᶜ, ((Q x).toReal - (P x).toReal) := by
      rw [Finset.sum_sub_distrib]; linarith
    rw [heq]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [abs_sub_comm]; exact le_abs_self _
  rw [Cslib.Probability.PMF.dist_eq, ← Finset.sum_add_sum_compl A]
  linarith

/-- **Sharp repaired Proposition 4.1 (`pseudocalibration.tex:41-57`)**:
the edge-count threshold test `|E(G)| ≤ p (1 - q^2 / 2) C(n, 2)` achieves an explicit
non-asymptotic TV lower bound between `𝒟_pl` and `G(n, p)`:
`dist(𝒟_pl, G(n, p)) ≥ 1 - (8 p C(n, 2) + 4 p^2 C(n, 2) q^2 + 4 p^2 n^3 q^3) / (p q^2 C(n, 2))^2`.
In particular, `𝒟_pl` and `G(n, p)` are distinguishable with probability `1 - o(1)` whenever
`d k^4 / n^3 → ∞` and `k → ∞` (which for `k = Θ(n/d)` is the sharp threshold `d = o(n^{1/3})`,
and for `k = Θ(n/√d)` holds for all `d = o(n)`). -/
theorem naive_planted_edge_distinguishable {n : ℕ} (hn : 2 ≤ n)
    {p q : ℝ≥0} (hp : p ≤ 1) (hq : q ≤ 1) (hp0 : (0 : ℝ) < p) (hq0 : (0 : ℝ) < q) :
    1 - (8 * (p : ℝ) * (n.choose 2 : ℝ) + 4 * (p : ℝ) ^ 2 * (n.choose 2 : ℝ) * (q : ℝ) ^ 2 +
          4 * (p : ℝ) ^ 2 * (n : ℝ) ^ 3 * (q : ℝ) ^ 3) /
        ((p : ℝ) * (q : ℝ) ^ 2 * (n.choose 2 : ℝ)) ^ 2 ≤
      dist (plantedGraphPMF n p q hp hq) (erdosRenyiPMF n p hp) := by
  classical
  have hp1 : (p : ℝ) ≤ 1 := by exact_mod_cast hp
  have hq1 : (q : ℝ) ≤ 1 := by exact_mod_cast hq
  have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  set Δ : ℝ := (p : ℝ) * (q : ℝ) ^ 2 * (n.choose 2 : ℝ) / 2
  have hΔ_pos : 0 < Δ := by positivity
  set thresh : ℝ := (p : ℝ) * (1 - (q : ℝ) ^ 2 / 2) * (n.choose 2 : ℝ)
  let A : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G ↦ edgeCount ((edgeBoolEquiv n).symm G) ≤ thresh
  have htv : (∑ G ∈ A, (plantedGraphPMF n p q hp hq G).toReal) -
      (∑ G ∈ A, (erdosRenyiPMF n p hp G).toReal) ≤
      dist (plantedGraphPMF n p q hp hq) (erdosRenyiPMF n p hp) :=
    sub_sum_le_pmf_dist (plantedGraphPMF n p q hp hq) (erdosRenyiPMF n p hp) A
  have hPG_A : (∑ G ∈ A, (erdosRenyiPMF n p hp G).toReal) =
      Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω : NonDiagEdge n → Bool ↦
        if edgeCount ω ≤ thresh then (1 : ℝ) else 0) := by
    have hbij : ∑ G ∈ A, (erdosRenyiPMF n p hp G).toReal =
        ∑ ω : NonDiagEdge n → Bool,
          if edgeCount ω ≤ thresh then
            (erdosRenyiPMF n p hp (edgeBoolEquiv n ω)).toReal else 0 := by
      simp only [A, Finset.sum_filter]
      rw [← (edgeBoolEquiv n).sum_comp]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp
    rw [hbij]
    unfold Cslib.BitString.bernoulliAverage
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [erdosRenyiPMF_apply_toReal]
    by_cases h : edgeCount ω ≤ thresh <;> simp [h]
  have hPG_le : (∑ G ∈ A, (erdosRenyiPMF n p hp G).toReal) ≤
      (p : ℝ) * (n.choose 2 : ℝ) / Δ ^ 2 := by
    rw [hPG_A]
    have hpt : ∀ ω : NonDiagEdge n → Bool,
        (if edgeCount ω ≤ thresh then (1 : ℝ) else 0) ≤
          (edgeCount ω - (p : ℝ) * (n.choose 2 : ℝ)) ^ 2 / Δ ^ 2 := by
      intro ω
      by_cases hle : edgeCount ω ≤ thresh
      · rw [ite_eq_left hle, le_div_iff₀ (sq_pos_of_pos hΔ_pos), one_mul]
        have hgap : Δ ≤ (p : ℝ) * (n.choose 2 : ℝ) - edgeCount ω := by
          have : thresh = (p : ℝ) * (n.choose 2 : ℝ) - Δ := by simp only [thresh, Δ]; ring
          linarith
        have hsq := pow_le_pow_left₀ hΔ_pos.le hgap 2
        linarith [show ((p : ℝ) * (n.choose 2 : ℝ) - edgeCount ω) ^ 2 =
          (edgeCount ω - (p : ℝ) * (n.choose 2 : ℝ)) ^ 2 by ring]
      · rw [ite_eq_right hle]; positivity
    calc _ ≤ Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω ↦
            (edgeCount ω - (p : ℝ) * (n.choose 2 : ℝ)) ^ 2 / Δ ^ 2) :=
          Cslib.BitString.bernoulliAverage_mono hp0.le hp1 hpt
      _ = Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω ↦
            (edgeCount ω - (p : ℝ) * (n.choose 2 : ℝ)) ^ 2) / Δ ^ 2 := by
          simp_rw [div_eq_inv_mul]; rw [Cslib.BitString.bernoulliAverage_const_mul]
      _ = (p : ℝ) * (1 - (p : ℝ)) * (n.choose 2 : ℝ) / Δ ^ 2 := by
          rw [bernoulliAverage_edgeCount_var]
      _ ≤ (p : ℝ) * (n.choose 2 : ℝ) / Δ ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith [mul_nonneg hp0.le hch_pos.le]
  have hPpl_compl : 1 - (∑ G ∈ A, (plantedGraphPMF n p q hp hq G).toReal) =
      Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
        Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω : NonDiagEdge n → Bool ↦
          if edgeCount (plantedGraphOf (boolToFinset s) ω) ≤ thresh then (0 : ℝ) else 1)) := by
    have hsum_all : (∑ G : SimpleGraph (Fin n), (plantedGraphPMF n p q hp hq G).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun G _ ↦ PMF.apply_ne_top _ _),
        ← (hasSum_fintype (plantedGraphPMF n p q hp hq)).tsum_eq, PMF.tsum_coe, ENNReal.toReal_one]
    have hcompl : 1 - (∑ G ∈ A, (plantedGraphPMF n p q hp hq G).toReal) =
        ∑ G : SimpleGraph (Fin n),
          if edgeCount ((edgeBoolEquiv n).symm G) ≤ thresh then (0 : ℝ)
          else (plantedGraphPMF n p q hp hq G).toReal := by
      rw [← hsum_all]
      have : ∑ G ∈ A, (plantedGraphPMF n p q hp hq G).toReal =
          ∑ G : SimpleGraph (Fin n),
            if edgeCount ((edgeBoolEquiv n).symm G) ≤ thresh then
              (plantedGraphPMF n p q hp hq G).toReal else 0 := by
        simp [A, Finset.sum_filter]
      rw [this, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      split_ifs <;> ring
    rw [hcompl]
    have hswap : ∀ G : SimpleGraph (Fin n),
        (if edgeCount ((edgeBoolEquiv n).symm G) ≤ thresh then (0 : ℝ)
          else (plantedGraphPMF n p q hp hq G).toReal) =
        Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
          Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω : NonDiagEdge n → Bool ↦
            if edgeBoolEquiv n (plantedGraphOf (boolToFinset s) ω) = G then
              if edgeCount ((edgeBoolEquiv n).symm G) ≤ thresh then (0 : ℝ) else 1
            else 0)) := by
      intro G
      by_cases hG : edgeCount ((edgeBoolEquiv n).symm G) ≤ thresh
      · simp [hG, Cslib.BitString.bernoulliAverage_const]
      · simp only [hG, ↓reduceIte]
        rw [plantedGraphPMF_apply, tsum_fintype,
          ENNReal.toReal_sum (fun s _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        unfold Cslib.BitString.bernoulliAverage
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [ENNReal.toReal_mul, subsetBoolPMF_apply_toReal]
        congr 1
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun ω _ ↦ by
          split_ifs <;> simp [PMF.apply_ne_top])]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hEq : edgeBoolEquiv n (plantedGraphOf (boolToFinset s) ω) = G
        · simp only [hEq, ↓reduceIte, edgeVecPMF_apply_toReal, mul_one]
        · simp only [hEq, Ne.symm hEq, ↓reduceIte, ENNReal.toReal_zero, mul_zero]
    simp_rw [hswap]
    rw [← Cslib.BitString.bernoulliAverage_sum]
    congr 1; funext s
    rw [← Cslib.BitString.bernoulliAverage_sum]
    congr 1; funext ω
    rw [Finset.sum_eq_single (edgeBoolEquiv n (plantedGraphOf (boolToFinset s) ω))]
    · simp only [↓reduceIte, Equiv.symm_apply_apply]
    · intro G _ hne; rw [ite_eq_right hne.symm]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hPpl_var : Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
      Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω : NonDiagEdge n → Bool ↦
        (edgeCount (plantedGraphOf (boolToFinset s) ω) -
          (p : ℝ) * (1 - (q : ℝ) ^ 2) * (n.choose 2 : ℝ)) ^ 2)) ≤
      (p : ℝ) * (n.choose 2 : ℝ) +
        (p : ℝ) ^ 2 * ((n.choose 2 : ℝ) * (q : ℝ) ^ 2 + (n : ℝ) ^ 3 * (q : ℝ) ^ 3) := by
    have hinner_var : ∀ s : Fin n → Bool,
        Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω : NonDiagEdge n → Bool ↦
          (edgeCount (plantedGraphOf (boolToFinset s) ω) -
            (p : ℝ) * (1 - (q : ℝ) ^ 2) * (n.choose 2 : ℝ)) ^ 2) =
        (p : ℝ) * (1 - (p : ℝ)) * ((Finset.univ \ edgesInside (boolToFinset s)).card : ℝ) +
          ((p : ℝ) * (((boolToFinset s).card.choose 2 : ℝ) -
            (q : ℝ) ^ 2 * (n.choose 2 : ℝ))) ^ 2 := by
      intro s
      set E_out := Finset.univ \ edgesInside (boolToFinset s)
      set c_s : ℝ := (p : ℝ) * (((boolToFinset s).card.choose 2 : ℝ) -
        (q : ℝ) ^ 2 * (n.choose 2 : ℝ))
      have hcard_out :
          (E_out.card : ℝ) = (n.choose 2 : ℝ) - ((boolToFinset s).card.choose 2 : ℝ) := by
        have hsub : edgesInside (boolToFinset s) ⊆ Finset.univ := Finset.subset_univ _
        have h1 : E_out.card + (edgesInside (boolToFinset s)).card =
            Fintype.card (NonDiagEdge n) := by
          rw [← Finset.card_univ, Finset.card_sdiff_add_card_eq_card hsub]
        rw [card_edgesInside, card_nonDiagEdge] at h1
        have h1R : (E_out.card : ℝ) + ((boolToFinset s).card.choose 2 : ℝ) = (n.choose 2 : ℝ) := by
          exact_mod_cast h1
        linarith
      have hX_split : ∀ ω : NonDiagEdge n → Bool,
          edgeCount (plantedGraphOf (boolToFinset s) ω) -
            (p : ℝ) * (1 - (q : ℝ) ^ 2) * (n.choose 2 : ℝ) =
          (∑ e ∈ E_out, ((if ω e then (1 : ℝ) else 0) - (p : ℝ))) - c_s := fun ω ↦ by
        have hEc : edgeCount (plantedGraphOf (boolToFinset s) ω) =
            ∑ e ∈ E_out, if ω e then (1 : ℝ) else 0 := by
          unfold edgeCount
          rw [← Finset.union_sdiff_of_subset (Finset.subset_univ (edgesInside (boolToFinset s))),
            Finset.sum_union Finset.disjoint_sdiff]
          have h0 : ∑ e ∈ edgesInside (boolToFinset s),
              (if plantedGraphOf (boolToFinset s) ω e then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun e he ↦ by
              rw [plantedGraphOf_apply, ite_eq_left (mem_edgesInside.mp he)]; simp
          rw [h0, zero_add]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have hnot : ¬ ∀ v ∈ e.1, v ∈ boolToFinset s :=
            fun h ↦ (Finset.mem_sdiff.mp he).2 (mem_edgesInside.mpr h)
          rw [plantedGraphOf_apply, ite_eq_right hnot]
        rw [hEc, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard_out]
        simp only [c_s]; ring
      have hsq_exp : ∀ ω : NonDiagEdge n → Bool,
          (edgeCount (plantedGraphOf (boolToFinset s) ω) -
            (p : ℝ) * (1 - (q : ℝ) ^ 2) * (n.choose 2 : ℝ)) ^ 2 =
          (∑ e ∈ E_out, ((if ω e then (1 : ℝ) else 0) - (p : ℝ))) ^ 2 +
            (-2 * c_s) * (∑ e ∈ E_out, ((if ω e then (1 : ℝ) else 0) - (p : ℝ))) +
            c_s ^ 2 := fun ω ↦ by rw [hX_split ω]; ring
      simp_rw [hsq_exp]
      rw [Cslib.BitString.bernoulliAverage_add, Cslib.BitString.bernoulliAverage_add,
        Cslib.BitString.bernoulliAverage_const_mul, Cslib.BitString.bernoulliAverage_const]
      have hmean0 : Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω : NonDiagEdge n → Bool ↦
          ∑ e ∈ E_out, ((if ω e then (1 : ℝ) else 0) - (p : ℝ))) = 0 := by
        rw [Cslib.BitString.bernoulliAverage_sum]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        have hprod : ∀ ω : NonDiagEdge n → Bool,
            (if ω e then (1 : ℝ) else 0) - (p : ℝ) =
              ∏ e' : NonDiagEdge n, if e' = e then ((if ω e' then (1 : ℝ) else 0) - (p : ℝ))
                else 1 := fun ω ↦ by simp
        simp_rw [hprod]
        rw [Cslib.BitString.bernoulliAverage_prod
          (g := fun e' b ↦ if e' = e then ((if b then (1 : ℝ) else 0) - (p : ℝ)) else 1)]
        refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
        simp only [↓reduceIte, Bool.false_eq_true]; ring
      have hvar_out : Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω : NonDiagEdge n → Bool ↦
          (∑ e ∈ E_out, ((if ω e then (1 : ℝ) else 0) - (p : ℝ))) ^ 2) =
          (p : ℝ) * (1 - (p : ℝ)) * (E_out.card : ℝ) := by
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        rw [Cslib.BitString.bernoulliAverage_sum]
        have hterm : ∀ e₁ ∈ E_out,
            Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω : NonDiagEdge n → Bool ↦
              ∑ e₂ ∈ E_out, ((if ω e₁ then (1 : ℝ) else 0) - (p : ℝ)) *
                ((if ω e₂ then (1 : ℝ) else 0) - (p : ℝ))) = (p : ℝ) * (1 - (p : ℝ)) := by
          intro e₁ he₁
          rw [Cslib.BitString.bernoulliAverage_sum, Finset.sum_eq_single e₁]
          · have hprod : ∀ ω : NonDiagEdge n → Bool,
                ((if ω e₁ then (1 : ℝ) else 0) - (p : ℝ)) *
                  ((if ω e₁ then (1 : ℝ) else 0) - (p : ℝ)) =
                  ∏ e : NonDiagEdge n, if e = e₁ then
                    ((if ω e then (1 : ℝ) else 0) - (p : ℝ)) ^ 2 else 1 := fun ω ↦ by simp [sq]
            simp_rw [hprod]
            rw [Cslib.BitString.bernoulliAverage_prod
              (g := fun e b ↦ if e = e₁ then ((if b then (1 : ℝ) else 0) - (p : ℝ)) ^ 2 else 1),
              Finset.prod_eq_single e₁]
            · simp only [↓reduceIte, Bool.false_eq_true]; ring
            · intro e _ he; simp only [he, ↓reduceIte]; ring
            · intro h; exact (h (Finset.mem_univ e₁)).elim
          · intro e₂ _ hne
            have hprod : ∀ ω : NonDiagEdge n → Bool,
                ((if ω e₁ then (1 : ℝ) else 0) - (p : ℝ)) *
                  ((if ω e₂ then (1 : ℝ) else 0) - (p : ℝ)) =
                  ∏ e : NonDiagEdge n, if e = e₁ then ((if ω e then (1 : ℝ) else 0) - (p : ℝ))
                    else if e = e₂ then ((if ω e then (1 : ℝ) else 0) - (p : ℝ)) else 1 :=
              fun ω ↦ by
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e₁),
                  ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ e₂⟩)]
                have hrest : ∏ e ∈ (Finset.univ.erase e₁).erase e₂,
                    (if e = e₁ then ((if ω e then (1 : ℝ) else 0) - (p : ℝ))
                      else if e = e₂ then ((if ω e then (1 : ℝ) else 0) - (p : ℝ)) else 1) = 1 :=
                  Finset.prod_eq_one fun e he ↦ by
                    have h1 : e ≠ e₂ := (Finset.mem_erase.mp he).1
                    have h2 : e ≠ e₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
                    simp [h1, h2]
                simp [hne, hrest]
            simp_rw [hprod]
            rw [Cslib.BitString.bernoulliAverage_prod
              (g := fun e b ↦ if e = e₁ then ((if b then (1 : ℝ) else 0) - (p : ℝ))
                else if e = e₂ then ((if b then (1 : ℝ) else 0) - (p : ℝ)) else 1)]
            refine Finset.prod_eq_zero (Finset.mem_univ e₁) ?_
            simp only [↓reduceIte, Bool.false_eq_true]; ring
          · intro h; exact (h he₁).elim
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hvar_out, hmean0, mul_zero, add_zero]
    simp_rw [hinner_var]
    rw [Cslib.BitString.bernoulliAverage_add]
    have hpart1 : Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
        (p : ℝ) * (1 - (p : ℝ)) * ((Finset.univ \ edgesInside (boolToFinset s)).card : ℝ)) ≤
        (p : ℝ) * (n.choose 2 : ℝ) := by
      have hle : ∀ s : Fin n → Bool,
          (p : ℝ) * (1 - (p : ℝ)) * ((Finset.univ \ edgesInside (boolToFinset s)).card : ℝ) ≤
          (p : ℝ) * (n.choose 2 : ℝ) := fun s ↦ by
        have hc : ((Finset.univ \ edgesInside (boolToFinset s)).card : ℝ) ≤ (n.choose 2 : ℝ) := by
          have : (Finset.univ \ edgesInside (boolToFinset s)).card ≤ n.choose 2 := by
            calc _ ≤ (Finset.univ : Finset (NonDiagEdge n)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = n.choose 2 := by rw [Finset.card_univ, card_nonDiagEdge]
          exact_mod_cast this
        have h1 : (p : ℝ) * (1 - (p : ℝ)) ≤ (p : ℝ) := by nlinarith
        have h2 : 0 ≤ (p : ℝ) * (1 - (p : ℝ)) := mul_nonneg hp0.le (by linarith)
        calc _ ≤ (p : ℝ) * (1 - (p : ℝ)) * (n.choose 2 : ℝ) := mul_le_mul_of_nonneg_left hc h2
          _ ≤ (p : ℝ) * (n.choose 2 : ℝ) := mul_le_mul_of_nonneg_right h1 hch_pos.le
      calc _ ≤ Cslib.BitString.bernoulliAverage (q : ℝ) (fun _ : Fin n → Bool ↦
              (p : ℝ) * (n.choose 2 : ℝ)) :=
            Cslib.BitString.bernoulliAverage_mono hq0.le hq1 hle
        _ = (p : ℝ) * (n.choose 2 : ℝ) := Cslib.BitString.bernoulliAverage_const _ _
    have hpart2 : Cslib.BitString.bernoulliAverage (q : ℝ) (fun s : Fin n → Bool ↦
        ((p : ℝ) * (((boolToFinset s).card.choose 2 : ℝ) -
          (q : ℝ) ^ 2 * (n.choose 2 : ℝ))) ^ 2) ≤
        (p : ℝ) ^ 2 * ((n.choose 2 : ℝ) * (q : ℝ) ^ 2 + (n : ℝ) ^ 3 * (q : ℝ) ^ 3) := by
      simp_rw [mul_pow]
      rw [Cslib.BitString.bernoulliAverage_const_mul]
      exact mul_le_mul_of_nonneg_left (var_choose_two_le hq0.le hq1) (sq_nonneg _)
    linarith
  have hPpl_compl_le : 1 - (∑ G ∈ A, (plantedGraphPMF n p q hp hq G).toReal) ≤
      ((p : ℝ) * (n.choose 2 : ℝ) +
        (p : ℝ) ^ 2 * ((n.choose 2 : ℝ) * (q : ℝ) ^ 2 + (n : ℝ) ^ 3 * (q : ℝ) ^ 3)) / Δ ^ 2 := by
    rw [hPpl_compl]
    have hpt : ∀ (s : Fin n → Bool) (ω : NonDiagEdge n → Bool),
        (if edgeCount (plantedGraphOf (boolToFinset s) ω) ≤ thresh then (0 : ℝ) else 1) ≤
          (edgeCount (plantedGraphOf (boolToFinset s) ω) -
            (p : ℝ) * (1 - (q : ℝ) ^ 2) * (n.choose 2 : ℝ)) ^ 2 / Δ ^ 2 := by
      intro s ω
      by_cases hle : edgeCount (plantedGraphOf (boolToFinset s) ω) ≤ thresh
      · rw [ite_eq_left hle]; positivity
      · rw [ite_eq_right hle, le_div_iff₀ (sq_pos_of_pos hΔ_pos), one_mul]
        have hgap : Δ ≤ edgeCount (plantedGraphOf (boolToFinset s) ω) -
            (p : ℝ) * (1 - (q : ℝ) ^ 2) * (n.choose 2 : ℝ) := by
          have : thresh = (p : ℝ) * (1 - (q : ℝ) ^ 2) * (n.choose 2 : ℝ) + Δ := by
            simp only [thresh, Δ]; ring
          linarith [not_le.mp hle]
        exact pow_le_pow_left₀ hΔ_pos.le hgap 2
    calc _ ≤ Cslib.BitString.bernoulliAverage (q : ℝ) (fun s ↦
            Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω ↦
              (edgeCount (plantedGraphOf (boolToFinset s) ω) -
                (p : ℝ) * (1 - (q : ℝ) ^ 2) * (n.choose 2 : ℝ)) ^ 2 / Δ ^ 2)) :=
          Cslib.BitString.bernoulliAverage_mono hq0.le hq1 fun s ↦
            Cslib.BitString.bernoulliAverage_mono hp0.le hp1 fun ω ↦ hpt s ω
      _ = Cslib.BitString.bernoulliAverage (q : ℝ) (fun s ↦
            Cslib.BitString.bernoulliAverage (p : ℝ) (fun ω ↦
              (edgeCount (plantedGraphOf (boolToFinset s) ω) -
                (p : ℝ) * (1 - (q : ℝ) ^ 2) * (n.choose 2 : ℝ)) ^ 2)) / Δ ^ 2 := by
          simp_rw [div_eq_inv_mul, Cslib.BitString.bernoulliAverage_const_mul]
      _ ≤ _ := div_le_div_of_nonneg_right hPpl_var (sq_nonneg Δ)
  have hcomb : 1 - (8 * (p : ℝ) * (n.choose 2 : ℝ) +
      4 * (p : ℝ) ^ 2 * (n.choose 2 : ℝ) * (q : ℝ) ^ 2 +
      4 * (p : ℝ) ^ 2 * (n : ℝ) ^ 3 * (q : ℝ) ^ 3) /
      ((p : ℝ) * (q : ℝ) ^ 2 * (n.choose 2 : ℝ)) ^ 2 =
      1 - ((p : ℝ) * (n.choose 2 : ℝ) +
        (p : ℝ) ^ 2 * ((n.choose 2 : ℝ) * (q : ℝ) ^ 2 + (n : ℝ) ^ 3 * (q : ℝ) ^ 3)) / Δ ^ 2 -
      (p : ℝ) * (n.choose 2 : ℝ) / Δ ^ 2 := by
    simp only [Δ]; ring
  linarith

end Papers.arxiv_2111_09250
