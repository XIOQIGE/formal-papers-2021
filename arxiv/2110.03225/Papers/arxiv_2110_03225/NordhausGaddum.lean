module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinglensana Phanjoubam, Sainkupar Mn
   Mawiong, "On general Sombor index", arXiv:2110.03225, https://arxiv.org/abs/2110.03225, DOI:
   https://doi.org/10.1142/S1793557123500523. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_03225.Defs
public import Papers.arxiv_2110_03225.Inequalities
public import Papers.arxiv_2110_03225.Bounds

import PaperLib.Combinatorics.TopologicalIndex.Operations
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Nordhaus–Gaddum Bounds for the General Sombor Index (`arXiv:2110.03225v1`, §3.2)

This module formalizes Subsection 3.2 (Theorem 3.4 and Equations (1)–(3) of its proof) of
Phanjoubam and Mawiong, *On general Sombor index* (`arXiv:2110.03225v1`), under standard Lean
axioms.

## Main declarations

- **Complement graph identities and Equations (1)–(3)**:
  `Papers.arxiv_2110_03225.card_edgeFinset_add_compl_nat`,
  `Papers.arxiv_2110_03225.card_edgeFinset_add_compl`,
  `Papers.arxiv_2110_03225.firstZagrebIndex_add_compl_ge`,
  `Papers.arxiv_2110_03225.nordhausGaddum_eqn1_forgotten`,
  `Papers.arxiv_2110_03225.nordhausGaddum_eqn2_of_two_le`,
  `Papers.arxiv_2110_03225.nordhausGaddum_eqn2_rev_of_Ioo_zero_two`,
  `Papers.arxiv_2110_03225.nordhausGaddum_eqn3_of_Ioo_zero_two`,
  `Papers.arxiv_2110_03225.nordhausGaddum_eqn2_counterexample`.
- **Theorem 3.4 (Nordhaus–Gaddum bounds for $SO_\alpha(G) + SO_\alpha(\overline{G})$)**:
  `Papers.arxiv_2110_03225.nordhausGaddum_upper_of_pos`,
  `Papers.arxiv_2110_03225.nordhausGaddum_upper_eq_iff_of_pos`,
  `Papers.arxiv_2110_03225.nordhausGaddum_lower_of_one_le`,
  `Papers.arxiv_2110_03225.nordhausGaddum_lower_of_Ioo_zero_one`,
  `Papers.arxiv_2110_03225.nordhausGaddum_lower_of_neg`,
  `Papers.arxiv_2110_03225.nordhausGaddum_lower_eq_iff_of_neg`,
  `Papers.arxiv_2110_03225.nordhausGaddum_upper_lt_of_neg`.

## Source correspondence

- `main.tex` line 216: `card_edgeFinset_add_compl_nat`, `card_edgeFinset_add_compl`,
  `firstZagrebIndex_add_compl_ge`.
- `main.tex` lines 217–221 (``): `nordhausGaddum_eqn1_forgotten`.
- `main.tex` lines 223–228 (``): `nordhausGaddum_eqn2_of_two_le`,
  `nordhausGaddum_eqn2_rev_of_Ioo_zero_two`, `nordhausGaddum_eqn2_counterexample`.
- `main.tex` lines 231–235 (``): `nordhausGaddum_eqn3_of_Ioo_zero_two`.
- `main.tex` lines 196–207 (Theorem 3.4): `nordhausGaddum_upper_of_pos`,
  `nordhausGaddum_upper_eq_iff_of_pos`, `nordhausGaddum_lower_of_one_le`,
  `nordhausGaddum_lower_of_Ioo_zero_one`, `nordhausGaddum_lower_of_neg`,
  `nordhausGaddum_lower_eq_iff_of_neg`, `nordhausGaddum_upper_lt_of_neg`.

## Formalization Notes

All inequalities and equality characterizations in the statement of Theorem 3.4 (`main.tex`
lines 196–207) hold as stated. In the proof (`main.tex` lines 223–228), Equation (2)
(``) is invoked for $\alpha > 1$ via convexity of $x^{\alpha/2}$, which actually
holds for $\alpha \ge 2$ (`nordhausGaddum_eqn2_of_two_le`) and reverses for $0 < \alpha < 2$
(`nordhausGaddum_eqn2_rev_of_Ioo_zero_two`, witnessed on $P_4$ at $\alpha = 3/2$ in
`nordhausGaddum_eqn2_counterexample`); `nordhausGaddum_lower_of_one_le` instead proves the
$\alpha \ge 1$ lower bound of Theorem 3.4(1) uniformly via convexity of $x^\alpha$ on $[0, \infty)$
and `firstZagrebIndex_add_compl_ge`. (Line 216 also contains a typographical $M_1(G)^2$ where
$M_1(\overline{G})^2$ is intended.)
-/

public section

namespace Papers.arxiv_2110_03225

open SimpleGraph
open scoped Finset

/-! ### 1. Private Edge-Sum and Convexity Helpers -/

section Helpers

private noncomputable def edgeDegSqSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2,
    fun _ _ ↦ by dsimp only; rw [add_comm]⟩

private lemma edgeDegSqSum_mk {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    edgeDegSqSum G s(u, v) = (G.degree u : ℝ) ^ 2 + (G.degree v : ℝ) ^ 2 := rfl

private lemma edgeDegSqSum_pos_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    0 < edgeDegSqSum G e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    have hu : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr huv.degree_pos_left
    have hv : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr huv.degree_pos_right
    rw [edgeDegSqSum_mk]; positivity

private lemma generalSomborIndex_eq_sum_edgeDegSqSum_rpow {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (α : ℝ) :
    generalSomborIndex G α = ∑ e ∈ G.edgeFinset, edgeDegSqSum G e ^ (α / 2) := by
  rw [generalSomborIndex_eq_sum_edgeFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => rfl

private lemma sum_edgeDegSqSum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, edgeDegSqSum G e = G.forgottenIndex := by
  rw [← generalSomborIndex_two G, generalSomborIndex_eq_sum_edgeDegSqSum_rpow G 2]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]

private noncomputable def edgeDegAdd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Sym2 V → ℝ :=
  Sym2.lift ⟨fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ),
    fun _ _ ↦ by dsimp only; rw [add_comm]⟩

private lemma edgeDegAdd_mk {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    edgeDegAdd G s(u, v) = (G.degree u : ℝ) + (G.degree v : ℝ) := rfl

private lemma edgeDegAdd_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) : 0 ≤ edgeDegAdd G e := by
  induction e using Sym2.ind with
  | _ u v => rw [edgeDegAdd_mk]; positivity

private lemma sum_edgeDegAdd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, edgeDegAdd G e = G.firstZagrebIndex := by
  rw [G.firstZagrebIndex_def, SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v => rfl

private lemma cast_choose_two (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · norm_num
  · have hmod : n * (n - 1) % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, h]
      have : (n - 1) % 2 = 0 := by omega
      simp [this]
    have h2 : 2 * n.choose 2 = n * (n - 1) := by rw [Nat.choose_two_right]; omega
    have h2r : (2 : ℝ) * ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast h2
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn0), Nat.cast_one] at h2r
    linarith

private lemma convexOn_rpow_finset_mean_le {ι : Type*} {t : Finset ι} (ht : t.Nonempty)
    {x : ι → ℝ} (hx : ∀ i ∈ t, 0 ≤ x i) {p : ℝ} (hp : 1 ≤ p) :
    (#t : ℝ) ^ (1 - p) * (∑ i ∈ t, x i) ^ p ≤ ∑ i ∈ t, x i ^ p := by
  have hk : (0 : ℝ) < #t := Nat.cast_pos.mpr ht.card_pos
  have hw₁ : ∑ _ ∈ t, (#t : ℝ)⁻¹ = 1 := by simp [hk.ne']
  have hj := (convexOn_rpow hp).map_sum_le (fun _ _ ↦ by positivity) hw₁ hx
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg hx), Real.inv_rpow hk.le,
    ← Real.rpow_neg hk.le] at hj
  have hj' := mul_le_mul_of_nonneg_left hj hk.le
  have h1p : (#t : ℝ) * (#t : ℝ) ^ (-p) = (#t : ℝ) ^ (1 - p) := by
    nth_rw 1 [← Real.rpow_one (#t : ℝ)]
    rw [← Real.rpow_add hk, sub_eq_add_neg]
  have hlhs : (#t : ℝ) * ((#t : ℝ) ^ (-p) * (∑ i ∈ t, x i) ^ p) =
      (#t : ℝ) ^ (1 - p) * (∑ i ∈ t, x i) ^ p := by rw [← mul_assoc, h1p]
  have hrhs : (#t : ℝ) * ((#t : ℝ)⁻¹ * ∑ i ∈ t, x i ^ p) = ∑ i ∈ t, x i ^ p := by
    rw [← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
  linarith

private lemma cast_degree_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V) (u : V) :
    (G.degree u : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
  have h : ((G.degree u : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.le_sub_one_of_lt (G.degree_lt_card_verts u))
  rwa [Nat.cast_sub hn, Nat.cast_one] at h

end Helpers

/-! ### 2. Complement Identities and Equations (1)–(3) -/

section ComplementAndEquations

/-- The edge counts of `G` and `Gᶜ` sum to $\binom{|V|}{2}$. -/
theorem card_edgeFinset_add_compl_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  classical
  have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj]
        at he1 he2
      exact he2.2 he1
  have hunion : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        SimpleGraph.compl_adj, SimpleGraph.top_adj]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact G.ne_of_adj h
        · exact hne
      · intro hne
        by_cases h : G.Adj u v
        · exact Or.inl h
        · exact Or.inr ⟨hne, h⟩
  have hsum : #G.edgeFinset + #Gᶜ.edgeFinset = #(⊤ : SimpleGraph V).edgeFinset := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  rw [← SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  convert hsum using 2

/-- Real-valued edge-count identity $m + \overline{m} = n(n - 1)/2$ (`main.tex` line 216). -/
theorem card_edgeFinset_add_compl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    (#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  have hnat : ((#G.edgeFinset + #Gᶜ.edgeFinset : ℕ) : ℝ) =
      (((Fintype.card V).choose 2 : ℕ) : ℝ) :=
    congrArg Nat.cast (card_edgeFinset_add_compl_nat G)
  push_cast at hnat
  exact hnat.trans (cast_choose_two (Fintype.card V))

private lemma card_disjSum_compl_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hn : 2 ≤ Fintype.card V) :
    0 < #(G.edgeFinset.disjSum Gᶜ.edgeFinset) := by
  rw [Finset.card_disjSum, card_edgeFinset_add_compl_nat G, Nat.choose_two_right]
  exact Nat.div_pos (Nat.mul_le_mul hn (by omega : 1 ≤ Fintype.card V - 1)) (by decide)

private lemma disjSum_edgeDegSqSum_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {i : Sym2 V ⊕ Sym2 V}
    (hi : i ∈ G.edgeFinset.disjSum Gᶜ.edgeFinset) :
    0 < Sum.elim (edgeDegSqSum G) (edgeDegSqSum Gᶜ) i := by
  rcases Finset.mem_disjSum.mp hi with ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact edgeDegSqSum_pos_of_mem he
  · exact edgeDegSqSum_pos_of_mem he

/-- Complement lower bound on the first Zagreb index (`main.tex` line 221):
$n(n - 1)^2 / 2 \le M_1(G) + M_1(\overline{G})$. -/
theorem firstZagrebIndex_add_compl_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 / 2 ≤
      G.firstZagrebIndex + Gᶜ.firstZagrebIndex := by
  rcases isEmpty_or_nonempty V with hem | hne
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, zero_mul, zero_div]
    exact add_nonneg G.firstZagrebIndex_nonneg Gᶜ.firstZagrebIndex_nonneg
  · have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
    rw [G.firstZagrebIndex_eq_sum_degree_sq, Gᶜ.firstZagrebIndex_eq_sum_degree_sq,
      ← Finset.sum_add_distrib]
    have hpt : ∀ u : V, ((Fintype.card V : ℝ) - 1) ^ 2 / 2 ≤
        (G.degree u : ℝ) ^ 2 + (Gᶜ.degree u : ℝ) ^ 2 := fun u ↦ by
      have hdeg_lt : G.degree u ≤ Fintype.card V - 1 :=
        Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)
      have hcompl_nat : Gᶜ.degree u = Fintype.card V - 1 - G.degree u := by
        convert G.degree_compl u
      have hsum_nat : G.degree u + Gᶜ.degree u = Fintype.card V - 1 := by omega
      have hsum_real : (G.degree u : ℝ) + (Gᶜ.degree u : ℝ) = (Fintype.card V : ℝ) - 1 := by
        exact_mod_cast (by rw [hsum_nat, Nat.cast_sub hn1, Nat.cast_one] :
          ((G.degree u + Gᶜ.degree u : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1)
      nlinarith [sq_nonneg ((G.degree u : ℝ) - (Gᶜ.degree u : ℝ))]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset V)) fun u _ ↦ hpt u
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    linarith

private lemma firstZagrebIndex_sq_div_le_forgottenIndex {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] {D : ℝ} (hmD : 2 * (#H.edgeFinset : ℝ) ≤ D) :
    H.firstZagrebIndex ^ 2 / D ≤ H.forgottenIndex := by
  by_cases hm0 : #H.edgeFinset = 0
  · have hem : H.edgeFinset = ∅ := Finset.card_eq_zero.mp hm0
    have hM1 : H.firstZagrebIndex = 0 := by
      rw [H.firstZagrebIndex_def, SimpleGraph.edgeDegreeSum_def, SimpleGraph.edgeWeightSum_def,
        hem, Finset.sum_empty]
    rw [hM1]
    simpa using H.forgottenIndex_nonneg
  · have hm1 : 1 ≤ #H.edgeFinset := Nat.one_le_iff_ne_zero.mpr hm0
    have hm_pos : (0 : ℝ) < 2 * (#H.edgeFinset : ℝ) := by positivity
    have h1 := sq_firstZagrebIndex_div_two_mul_le_forgottenIndex H hm1
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hm_pos hmD).trans h1

/-- **Equation (1)** (``, `main.tex` lines 217–221):
$n(n - 1)^3 / 2^3 \le F(G) + F(\overline{G})$. -/
theorem nordhausGaddum_eqn1_forgotten {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 3 / 2 ^ 3 ≤
      G.forgottenIndex + Gᶜ.forgottenIndex := by
  by_cases hn2 : 2 ≤ Fintype.card V
  · set D : ℝ := (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)
    have hn_r : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn2
    have hD : 0 < D := by dsimp [D]; nlinarith
    have hsum_e : (#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ) = D / 2 :=
      card_edgeFinset_add_compl G
    have hFG := firstZagrebIndex_sq_div_le_forgottenIndex G
      (by linarith [Nat.cast_nonneg (α := ℝ) #Gᶜ.edgeFinset] : 2 * (#G.edgeFinset : ℝ) ≤ D)
    have hFGc := firstZagrebIndex_sq_div_le_forgottenIndex Gᶜ
      (by linarith [Nat.cast_nonneg (α := ℝ) #G.edgeFinset] : 2 * (#Gᶜ.edgeFinset : ℝ) ≤ D)
    have hM1_sq := pow_le_pow_left₀ (by positivity) (firstZagrebIndex_add_compl_ge G) 2
    have hquad : (G.firstZagrebIndex + Gᶜ.firstZagrebIndex) ^ 2 ≤
        2 * (G.firstZagrebIndex ^ 2 + Gᶜ.firstZagrebIndex ^ 2) := by
      nlinarith [sq_nonneg (G.firstZagrebIndex - Gᶜ.firstZagrebIndex)]
    have hdiv : ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 / 2) ^ 2 / (2 * D) ≤
        (G.firstZagrebIndex ^ 2 + Gᶜ.firstZagrebIndex ^ 2) / D := by
      rw [div_le_div_iff₀ (by positivity) hD]; nlinarith [hM1_sq.trans hquad]
    have hsimp : ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 / 2) ^ 2 / (2 * D) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 3 / 2 ^ 3 := by
      have hDn : D ≠ 0 := hD.ne'; dsimp [D] at hDn ⊢; field_simp
    rw [add_div] at hdiv; linarith
  · have hnonneg := add_nonneg G.forgottenIndex_nonneg Gᶜ.forgottenIndex_nonneg
    rcases (by omega : Fintype.card V = 0 ∨ Fintype.card V = 1) with h0 | h1
    · simp only [h0, Nat.cast_zero, zero_mul, zero_div]; exact hnonneg
    · simp only [h1, Nat.cast_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero, zero_div]; exact hnonneg

/-- **Equation (2)** (``, `main.tex` lines 223–228), repaired to its valid range
$\alpha \ge 2$:
$(m + \overline{m})^{1 - \alpha/2} (F(G) + F(\overline{G}))^{\alpha/2} \le
SO_\alpha(G) + SO_\alpha(\overline{G})$. -/
theorem nordhausGaddum_eqn2_of_two_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hn : 2 ≤ Fintype.card V)
    {α : ℝ} (hα : 2 ≤ α) :
    ((#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ)) ^ (1 - α / 2) *
        (G.forgottenIndex + Gᶜ.forgottenIndex) ^ (α / 2) ≤
      generalSomborIndex G α + generalSomborIndex Gᶜ α := by
  let t := G.edgeFinset.disjSum Gᶜ.edgeFinset
  have ht : t.Nonempty := Finset.card_pos.mp (card_disjSum_compl_pos G hn)
  let x : Sym2 V ⊕ Sym2 V → ℝ := Sum.elim (edgeDegSqSum G) (edgeDegSqSum Gᶜ)
  have hj := convexOn_rpow_finset_mean_le ht
    (fun _ hi ↦ (disjSum_edgeDegSqSum_pos G hi).le) (p := α / 2) (by linarith)
  have hcard_t : (#t : ℝ) = (#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ) := by
    rw [Finset.card_disjSum, Nat.cast_add]
  have hsum_x : ∑ i ∈ t, x i = G.forgottenIndex + Gᶜ.forgottenIndex := by
    rw [Finset.sum_disjSum]; simp only [x, Sum.elim_inl, Sum.elim_inr, sum_edgeDegSqSum]
  have hsum_rpow : ∑ i ∈ t, x i ^ (α / 2) = generalSomborIndex G α + generalSomborIndex Gᶜ α := by
    rw [Finset.sum_disjSum]
    simp only [x, Sum.elim_inl, Sum.elim_inr, ← generalSomborIndex_eq_sum_edgeDegSqSum_rpow]
  rwa [hcard_t, hsum_x, hsum_rpow] at hj

private lemma eqn2_concave_aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hn : 2 ≤ Fintype.card V)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    let t := G.edgeFinset.disjSum Gᶜ.edgeFinset
    let x : Sym2 V ⊕ Sym2 V → ℝ := Sum.elim (edgeDegSqSum G) (edgeDegSqSum Gᶜ)
    (generalSomborIndex G α + generalSomborIndex Gᶜ α ≤
      ((#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ)) ^ (1 - α / 2) *
        (G.forgottenIndex + Gᶜ.forgottenIndex) ^ (α / 2)) ∧
    (generalSomborIndex G α + generalSomborIndex Gᶜ α =
      ((#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ)) ^ (1 - α / 2) *
        (G.forgottenIndex + Gᶜ.forgottenIndex) ^ (α / 2) →
      ∀ i ∈ t, ∀ j ∈ t, x i = x j) := by
  intro t x
  have ht : t.Nonempty := Finset.card_pos.mp (card_disjSum_compl_pos G hn)
  have hk : (0 : ℝ) < #t := Nat.cast_pos.mpr ht.card_pos
  have hx : ∀ i ∈ t, x i ∈ Set.Ioi (0 : ℝ) := fun _ hi ↦ disjSum_edgeDegSqSum_pos G hi
  have hconv : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun y : ℝ ↦ -(y ^ (α / 2))) :=
    (Real.strictConcaveOn_rpow (by linarith) (by linarith)).neg.subset
      (Set.Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
  have hcard_t : (#t : ℝ) = (#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ) := by
    rw [Finset.card_disjSum, Nat.cast_add]
  have hmean : ∑ i ∈ t, x i / (#t : ℝ) = (G.forgottenIndex + Gᶜ.forgottenIndex) / (#t : ℝ) := by
    rw [← Finset.sum_div, Finset.sum_disjSum]
    simp only [x, Sum.elim_inl, Sum.elim_inr, sum_edgeDegSqSum]
  have hrhs : (1 / (#t : ℝ)) * ∑ i ∈ t, x i ^ (α / 2) =
      (generalSomborIndex G α + generalSomborIndex Gᶜ α) / (#t : ℝ) := by
    rw [Finset.sum_disjSum]
    simp only [x, Sum.elim_inl, Sum.elim_inr, ← generalSomborIndex_eq_sum_edgeDegSqSum_rpow]; ring
  have hF_nn := add_nonneg G.forgottenIndex_nonneg Gᶜ.forgottenIndex_nonneg
  have hpow : (#t : ℝ) * ((G.forgottenIndex + Gᶜ.forgottenIndex) / (#t : ℝ)) ^ (α / 2) =
      ((#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ)) ^ (1 - α / 2) *
        (G.forgottenIndex + Gᶜ.forgottenIndex) ^ (α / 2) := by
    rw [Real.div_rpow hF_nn hk.le, ← hcard_t, Real.rpow_sub hk, Real.rpow_one]; field_simp
  refine ⟨?_, fun heq ↦ ?_⟩
  · have hmul := mul_le_mul_of_nonneg_left (strictConvexOn_neg_finset_mean_ge hconv ht hx) hk.le
    rw [hmean, hrhs, hpow] at hmul
    have hdiv : (#t : ℝ) * ((generalSomborIndex G α + generalSomborIndex Gᶜ α) / (#t : ℝ)) =
        generalSomborIndex G α + generalSomborIndex Gᶜ α := by field_simp [hk.ne']
    linarith
  · have hj_eq : (∑ i ∈ t, x i / (#t : ℝ)) ^ (α / 2) =
        (1 / (#t : ℝ)) * ∑ i ∈ t, x i ^ (α / 2) := by
      rw [hmean, hrhs]; have hdiv := congrArg (· / (#t : ℝ)) heq
      rw [← hpow] at hdiv; field_simp [hk.ne'] at hdiv ⊢; linarith
    exact (strictConvexOn_neg_finset_mean_eq_iff hconv ht hx).mp hj_eq

/-- Reverse of Equation (2) across the strict-concavity range $0 < \alpha < 2$:
$SO_\alpha(G) + SO_\alpha(\overline{G}) \le
(m + \overline{m})^{1 - \alpha/2} (F(G) + F(\overline{G}))^{\alpha/2}$. -/
theorem nordhausGaddum_eqn2_rev_of_Ioo_zero_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hn : 2 ≤ Fintype.card V)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    generalSomborIndex G α + generalSomborIndex Gᶜ α ≤
      ((#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ)) ^ (1 - α / 2) *
        (G.forgottenIndex + Gᶜ.forgottenIndex) ^ (α / 2) :=
  (eqn2_concave_aux G hn hα0 hα2).1

/-- **Equation (3)** (``, `main.tex` lines 231–235), valid for all $0 < \alpha < 2$:
$(F(G) + F(\overline{G}))^{\alpha/2} \le SO_\alpha(G) + SO_\alpha(\overline{G})$. -/
theorem nordhausGaddum_eqn3_of_Ioo_zero_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    (G.forgottenIndex + Gᶜ.forgottenIndex) ^ (α / 2) ≤
      generalSomborIndex G α + generalSomborIndex Gᶜ α := by
  have hsub : (G.forgottenIndex + Gᶜ.forgottenIndex) ^ (α / 2) ≤
      G.forgottenIndex ^ (α / 2) + Gᶜ.forgottenIndex ^ (α / 2) :=
    Real.rpow_add_le_add_rpow G.forgottenIndex_nonneg Gᶜ.forgottenIndex_nonneg
      (by linarith) (by linarith)
  exact hsub.trans (add_le_add (theorem2_part1_le G hα0 hα2) (theorem2_part1_le Gᶜ hα0 hα2))

/-- Counterexample showing Equation (2) (``) fails on $(1, 2)$: for $P_4$ and
$\alpha = 3/2 \in (1, 2)$, the strict reverse inequality holds. -/
theorem nordhausGaddum_eqn2_counterexample :
    2 ≤ Fintype.card (Fin 4) ∧ (1 : ℝ) < 3 / 2 ∧
      generalSomborIndex (pathGraph 4) (3 / 2) +
          generalSomborIndex (pathGraph 4)ᶜ (3 / 2) <
        ((#(pathGraph 4).edgeFinset : ℝ) + (#(pathGraph 4)ᶜ.edgeFinset : ℝ)) ^
            (1 - (3 / 2 : ℝ) / 2) *
          ((pathGraph 4).forgottenIndex + (pathGraph 4)ᶜ.forgottenIndex) ^
            ((3 / 2 : ℝ) / 2) := by
  have hn : 2 ≤ Fintype.card (Fin 4) := by decide
  obtain ⟨hle, heq_imp⟩ := eqn2_concave_aux (pathGraph 4) hn (α := 3 / 2)
    (by norm_num) (by norm_num)
  refine ⟨hn, by norm_num, lt_of_le_of_ne hle fun heq ↦ ?_⟩
  have hconst := heq_imp heq
  have h01 : (.inl s((0 : Fin 4), 1) : Sym2 (Fin 4) ⊕ Sym2 (Fin 4)) ∈
      (pathGraph 4).edgeFinset.disjSum (pathGraph 4)ᶜ.edgeFinset :=
    Finset.inl_mem_disjSum.mpr ((pathGraph 4).mem_edgeFinset.mpr (pathGraph_adj.mpr (Or.inl rfl)))
  have h12 : (.inl s((1 : Fin 4), 2) : Sym2 (Fin 4) ⊕ Sym2 (Fin 4)) ∈
      (pathGraph 4).edgeFinset.disjSum (pathGraph 4)ᶜ.edgeFinset :=
    Finset.inl_mem_disjSum.mpr ((pathGraph 4).mem_edgeFinset.mpr (pathGraph_adj.mpr (Or.inl rfl)))
  have hval := hconst _ h01 _ h12
  simp only [Sum.elim_inl, edgeDegSqSum_mk] at hval
  have hd0 : (pathGraph 4).degree 0 = 1 := degree_pathGraph_zero (by decide)
  have hd1 : (pathGraph 4).degree 1 = 2 := degree_pathGraph_of_interior (by decide) (by decide)
  have hd2 : (pathGraph 4).degree 2 = 2 := degree_pathGraph_of_interior (by decide) (by decide)
  rw [hd0, hd1, hd2] at hval
  norm_num at hval

end ComplementAndEquations

/-! ### 3. Theorem 3.4: Nordhaus–Gaddum Bounds -/

section Theorem3_4

private lemma nordhausGaddum_sum_const_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hn : 2 ≤ Fintype.card V) (α : ℝ) :
    2 ^ (α / 2) * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) ^ α +
        2 ^ (α / 2) * (#Gᶜ.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) ^ α =
      2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ (α + 1) := by
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn; linarith
  have h2 : (2 : ℝ) ^ (α / 2) / 2 = 2 ^ (-1 + α / 2) := by
    rw [add_comm, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_one,
      div_eq_mul_inv]
  have hm : ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 1) ^ α =
      ((Fintype.card V : ℝ) - 1) ^ (α + 1) := by
    rw [add_comm, Real.rpow_add hn1, Real.rpow_one]
  calc 2 ^ (α / 2) * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) ^ α +
        2 ^ (α / 2) * (#Gᶜ.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) ^ α
      = 2 ^ (α / 2) * ((#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ)) *
          ((Fintype.card V : ℝ) - 1) ^ α := by ring
    _ = (2 ^ (α / 2) / 2) * (Fintype.card V : ℝ) *
          (((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 1) ^ α) := by
        rw [card_edgeFinset_add_compl G]; ring
    _ = _ := by rw [h2, hm]

private lemma compl_eq_bot_iff_eq_top {V : Type*} (G : SimpleGraph V) : Gᶜ = ⊥ ↔ G = ⊤ := by
  constructor
  · intro h; ext u v; simp only [SimpleGraph.top_adj]
    refine ⟨G.ne_of_adj, fun huv ↦ ?_⟩
    by_contra hnot
    have hpadj : Gᶜ.Adj u v := (SimpleGraph.compl_adj G u v).mpr ⟨huv, hnot⟩
    rw [h] at hpadj; exact hpadj
  · intro h; subst h; ext u v; simp

private lemma compl_eq_top_or_bot {V : Type*} {G : SimpleGraph V}
    (h : G = ⊤ ∨ G = ⊥) : Gᶜ = ⊤ ∨ Gᶜ = ⊥ := by
  rcases h with rfl | rfl
  · exact Or.inr ((compl_eq_bot_iff_eq_top ⊤).mpr rfl)
  · exact Or.inl ((compl_eq_bot_iff_eq_top (⊥ : SimpleGraph V)ᶜ).mp (by rw [compl_compl]))

/-- **Theorem 3.4(1)** (upper bound, `main.tex` lines 198–199): for a graph `G` on $n \ge 2$
vertices and $\alpha > 0$,
$SO_\alpha(G) + SO_\alpha(\overline{G}) \le 2^{-1 + \alpha/2} n (n - 1)^{\alpha + 1}$. -/
theorem nordhausGaddum_upper_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hn : 2 ≤ Fintype.card V)
    {α : ℝ} (hα : 0 < α) :
    generalSomborIndex G α + generalSomborIndex Gᶜ α ≤
      2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ (α + 1) := by
  linarith [theorem2_part3_le G hn hα, theorem2_part3_le Gᶜ hn hα,
    nordhausGaddum_sum_const_eq G hn α]

/-- Equality characterization in **Theorem 3.4(1)** ($\alpha > 0$):
$SO_\alpha(G) + SO_\alpha(\overline{G}) = 2^{-1 + \alpha/2} n (n - 1)^{\alpha + 1}$ if and only
if $G = K_n$ or $G = \overline{K_n}$. -/
theorem nordhausGaddum_upper_eq_iff_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hn : 2 ≤ Fintype.card V)
    {α : ℝ} (hα : 0 < α) :
    generalSomborIndex G α + generalSomborIndex Gᶜ α =
      2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ (α + 1) ↔
      G = ⊤ ∨ G = ⊥ := by
  have h1 := theorem2_part3_le G hn hα
  have h2 := theorem2_part3_le Gᶜ hn hα
  have hconst := nordhausGaddum_sum_const_eq G hn α
  constructor
  · intro heq
    exact (theorem2_part3_eq_iff G hn hα).mp (by linarith)
  · intro htb
    have hG := (theorem2_part3_eq_iff G hn hα).mpr htb
    have hGc := (theorem2_part3_eq_iff Gᶜ hn hα).mpr (compl_eq_top_or_bot htb)
    linarith

/-- **Theorem 3.4(1)** (lower bound for $\alpha \ge 1$, `main.tex` lines 200–201):
$n(n - 1)^{1 + \alpha} / 2^{1 + \alpha} \le SO_\alpha(G) + SO_\alpha(\overline{G})$. -/
theorem nordhausGaddum_lower_of_one_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hn : 2 ≤ Fintype.card V)
    {α : ℝ} (hα : 1 ≤ α) :
    (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ (1 + α) / (2 : ℝ) ^ (1 + α) ≤
      generalSomborIndex G α + generalSomborIndex Gᶜ α := by
  have hpt : ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (e : Sym2 V),
      (2 : ℝ) ^ (-(α / 2)) * edgeDegAdd H e ^ α ≤ edgeDegSqSum H e ^ (α / 2) := by
    intro H _ e; induction e using Sym2.ind with
    | _ u v =>
      rw [edgeDegAdd_mk, edgeDegSqSum_mk]
      set a : ℝ := (H.degree u : ℝ)
      set b : ℝ := (H.degree v : ℝ)
      have hab_nn : 0 ≤ a + b := by dsimp [a, b]; positivity
      have hrpow := Real.rpow_le_rpow (by positivity)
        (by nlinarith [sq_nonneg (a - b)] : (a + b) ^ 2 / 2 ≤ a ^ 2 + b ^ 2)
        (by linarith : 0 ≤ α / 2)
      have hid : ((a + b) ^ 2 / 2) ^ (α / 2) = (2 : ℝ) ^ (-(α / 2)) * (a + b) ^ α := by
        rw [div_eq_mul_inv, Real.mul_rpow (sq_nonneg _) (by positivity),
          Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          ← Real.rpow_natCast (a + b) 2, ← Real.rpow_mul hab_nn]
        push_cast; ring_nf
      linarith
  have hsum_graph : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      (2 : ℝ) ^ (-(α / 2)) * ∑ e ∈ H.edgeFinset, edgeDegAdd H e ^ α ≤
        generalSomborIndex H α := fun H _ ↦ by
    rw [generalSomborIndex_eq_sum_edgeDegSqSum_rpow H α, Finset.mul_sum]
    exact Finset.sum_le_sum fun e _ ↦ hpt H e
  have hSO : (2 : ℝ) ^ (-(α / 2)) *
      ((∑ e ∈ G.edgeFinset, edgeDegAdd G e ^ α) +
        (∑ e ∈ Gᶜ.edgeFinset, edgeDegAdd Gᶜ e ^ α)) ≤
      generalSomborIndex G α + generalSomborIndex Gᶜ α := by
    linarith [hsum_graph G, hsum_graph Gᶜ]
  let t : Finset (Sym2 V ⊕ Sym2 V) := G.edgeFinset.disjSum Gᶜ.edgeFinset
  have ht : t.Nonempty := Finset.card_pos.mp (card_disjSum_compl_pos G hn)
  let x : Sym2 V ⊕ Sym2 V → ℝ := Sum.elim (edgeDegAdd G) (edgeDegAdd Gᶜ)
  have hx : ∀ i ∈ t, 0 ≤ x i := fun i _ ↦ by
    cases i with | inl e => exact edgeDegAdd_nonneg G e | inr e => exact edgeDegAdd_nonneg Gᶜ e
  have hj := convexOn_rpow_finset_mean_le ht hx hα
  rw [Finset.card_disjSum, Nat.cast_add, card_edgeFinset_add_compl G, Finset.sum_disjSum,
    Finset.sum_disjSum] at hj
  simp only [x, Sum.elim_inl, Sum.elim_inr, sum_edgeDegAdd] at hj
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn; linarith
  have hM1_pow : ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 / 2) ^ α ≤
      (G.firstZagrebIndex + Gᶜ.firstZagrebIndex) ^ α :=
    Real.rpow_le_rpow (by positivity) (firstZagrebIndex_add_compl_ge G) (by linarith)
  have h1 := (mul_le_mul_of_nonneg_left hM1_pow (by positivity)).trans hj
  have h2 := (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (-(α / 2)))).trans
    hSO
  have hid2 : (2 : ℝ) ^ (-(α / 2)) *
      (((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2) ^ (1 - α) *
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 / 2) ^ α) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ (1 + α) / (2 : ℝ) ^ (1 + α / 2) := by
    set N : ℝ := (Fintype.card V : ℝ); set M : ℝ := (Fintype.card V : ℝ) - 1
    rw [Real.div_rpow (by positivity) (by norm_num), Real.div_rpow (by positivity) (by norm_num),
      Real.mul_rpow hn_pos.le hn1_pos.le, Real.mul_rpow hn_pos.le (sq_nonneg _),
      ← Real.rpow_natCast M 2, ← Real.rpow_mul hn1_pos.le]
    have hN : N ^ (1 - α) * N ^ α = N := by
      rw [← Real.rpow_add hn_pos, show 1 - α + α = 1 by ring, Real.rpow_one]
    have hM : M ^ (1 - α) * M ^ (↑(2 : ℕ) * α) = M ^ (1 + α) := by
      rw [← Real.rpow_add hn1_pos]; congr 1; push_cast; ring
    have h2ab : (2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ α = 2 := by
      rw [← Real.rpow_add (by norm_num), show 1 - α + α = 1 by ring, Real.rpow_one]
    have h2p : (2 : ℝ) * (2 : ℝ) ^ (α / 2) = 2 ^ (1 + α / 2) := by
      nth_rw 1 [← Real.rpow_one (2 : ℝ)]; rw [← Real.rpow_add (by norm_num)]
    calc (2 : ℝ) ^ (-(α / 2)) *
          ((N ^ (1 - α) * M ^ (1 - α) / 2 ^ (1 - α)) *
            (N ^ α * M ^ (↑(2 : ℕ) * α) / 2 ^ α))
        = (2 : ℝ) ^ (-(α / 2)) *
            ((N ^ (1 - α) * N ^ α) * (M ^ (1 - α) * M ^ (↑(2 : ℕ) * α)) /
              ((2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ α)) := by ring
      _ = ((2 : ℝ) ^ (α / 2))⁻¹ * (N * M ^ (1 + α) / 2) := by
          rw [hN, hM, h2ab, Real.rpow_neg (by norm_num)]
      _ = N * M ^ (1 + α) / ((2 : ℝ) * (2 : ℝ) ^ (α / 2)) := by ring
      _ = N * M ^ (1 + α) / 2 ^ (1 + α / 2) := by rw [h2p]
  have hden : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ (1 + α) / (2 : ℝ) ^ (1 + α) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ (1 + α) / (2 : ℝ) ^ (1 + α / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  linarith

/-- **Theorem 3.4(1)** (lower bound for $0 < \alpha < 1$, `main.tex` lines 202–203):
$n^{\alpha/2} (n - 1)^{3\alpha/2} / 2^{3\alpha/2} \le SO_\alpha(G) + SO_\alpha(\overline{G})$. -/
theorem nordhausGaddum_lower_of_Ioo_zero_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hn : 2 ≤ Fintype.card V)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (Fintype.card V : ℝ) ^ (α / 2) * ((Fintype.card V : ℝ) - 1) ^ (3 * α / 2) /
        (2 : ℝ) ^ (3 * α / 2) ≤
      generalSomborIndex G α + generalSomborIndex Gᶜ α := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn; linarith
  have hrpow := Real.rpow_le_rpow (by positivity) (nordhausGaddum_eqn1_forgotten G)
    (by linarith : 0 ≤ α / 2)
  have heq3 := nordhausGaddum_eqn3_of_Ioo_zero_two G hα0 (by linarith)
  have hid : ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 3 / 2 ^ 3) ^ (α / 2) =
      (Fintype.card V : ℝ) ^ (α / 2) * ((Fintype.card V : ℝ) - 1) ^ (3 * α / 2) /
        (2 : ℝ) ^ (3 * α / 2) := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hn_pos.le (by positivity),
      ← Real.rpow_natCast ((Fintype.card V : ℝ) - 1) 3, ← Real.rpow_mul hn1_pos.le,
      ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
    push_cast; ring_nf
  linarith

private lemma single_graph_neg_const_eq {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    (2 * ((n : ℝ) - 1) ^ 2) ^ (α / 2) = 2 ^ (α / 2) * ((n : ℝ) - 1) ^ α := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  rw [Real.mul_rpow (by norm_num) (by positivity),
    ← Real.rpow_natCast ((n : ℝ) - 1) 2, ← Real.rpow_mul hn1.le]
  push_cast; ring_nf

private lemma single_graph_neg_term_le {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : α < 0)
    {u v : V} (huv : H.Adj u v) :
    (2 * ((Fintype.card V : ℝ) - 1) ^ 2) ^ (α / 2) ≤
      ((H.degree u : ℝ) ^ 2 + (H.degree v : ℝ) ^ 2) ^ (α / 2) := by
  have hu : (0 : ℝ) < H.degree u := Nat.cast_pos.mpr huv.degree_pos_left
  have hv : (0 : ℝ) < H.degree v := Nat.cast_pos.mpr huv.degree_pos_right
  have hsq_u := pow_le_pow_left₀ (Nat.cast_nonneg _) (cast_degree_le_card_sub_one H (by omega) u) 2
  have hsq_v := pow_le_pow_left₀ (Nat.cast_nonneg _) (cast_degree_le_card_sub_one H (by omega) v) 2
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

private lemma single_graph_lower_of_neg {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : α < 0) :
    2 ^ (α / 2) * (#H.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) ^ α ≤
      generalSomborIndex H α := by
  rw [generalSomborIndex_def, SimpleGraph.generalSomborIndex_def]
  have hle := H.card_mul_le_edgeDegreeSum
    (w := fun x y ↦ ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) ^ (α / 2))
    (fun _ _ ↦ by rw [add_comm ((_ : ℝ) ^ 2)])
    (c := 2 ^ (α / 2) * ((Fintype.card V : ℝ) - 1) ^ α) fun u v huv ↦ by
      rw [← single_graph_neg_const_eq hn α]; exact single_graph_neg_term_le H hn hα huv
  linarith

private lemma single_graph_lower_eq_iff_of_neg {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (hn : 2 ≤ Fintype.card V) {α : ℝ} (hα : α < 0) :
    generalSomborIndex H α =
      2 ^ (α / 2) * (#H.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) ^ α ↔
      H = ⊤ ∨ H = ⊥ := by
  classical
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn; linarith
  constructor
  · intro heq
    by_cases hbot : H = ⊥
    · exact Or.inr hbot
    · refine Or.inl ?_
      have hsum_eq : ∑ e ∈ H.edgeFinset, (2 * ((Fintype.card V : ℝ) - 1) ^ 2) ^ (α / 2) =
          ∑ e ∈ H.edgeFinset, edgeDegSqSum H e ^ (α / 2) := by
        rw [← generalSomborIndex_eq_sum_edgeDegSqSum_rpow H α, heq, Finset.sum_const,
          nsmul_eq_mul, single_graph_neg_const_eq hn α]; ring
      have hterm_le : ∀ e ∈ H.edgeFinset,
          (2 * ((Fintype.card V : ℝ) - 1) ^ 2) ^ (α / 2) ≤ edgeDegSqSum H e ^ (α / 2) :=
        fun e he ↦ by
          induction e using Sym2.ind with
          | _ u v => exact single_graph_neg_term_le H hn hα (H.mem_edgeFinset.mp he)
      have hterm_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq
      have hadj_deg : ∀ ⦃u v : V⦄, H.Adj u v →
          H.degree u = Fintype.card V - 1 ∧ H.degree v = Fintype.card V - 1 := by
        intro u v huv
        have hpow_eq := hterm_eq s(u, v) (H.mem_edgeFinset.mpr huv)
        rw [edgeDegSqSum_mk] at hpow_eq
        have hu_pos : (0 : ℝ) < H.degree u := Nat.cast_pos.mpr huv.degree_pos_left
        have hv_pos : (0 : ℝ) < H.degree v := Nat.cast_pos.mpr huv.degree_pos_right
        have hsq_eq : (H.degree u : ℝ) ^ 2 + (H.degree v : ℝ) ^ 2 =
            2 * ((Fintype.card V : ℝ) - 1) ^ 2 := by
          rcases lt_trichotomy ((H.degree u : ℝ) ^ 2 + (H.degree v : ℝ) ^ 2)
              (2 * ((Fintype.card V : ℝ) - 1) ^ 2) with hlt | heq_sq | hgt
          · have := Real.rpow_lt_rpow_of_neg (by positivity) hlt (by linarith : α / 2 < 0)
            linarith
          · exact heq_sq
          · have := Real.rpow_lt_rpow_of_neg (by positivity) hgt (by linarith : α / 2 < 0)
            linarith
        have hsq_u := pow_le_pow_left₀ (Nat.cast_nonneg _)
          (cast_degree_le_card_sub_one H (by omega) u) 2
        have hsq_v := pow_le_pow_left₀ (Nat.cast_nonneg _)
          (cast_degree_le_card_sub_one H (by omega) v) 2
        have hu_eq : (H.degree u : ℝ) = (Fintype.card V : ℝ) - 1 := by
          nlinarith [show (H.degree u : ℝ) ^ 2 = ((Fintype.card V : ℝ) - 1) ^ 2 by linarith]
        have hv_eq : (H.degree v : ℝ) = (Fintype.card V : ℝ) - 1 := by
          nlinarith [show (H.degree v : ℝ) ^ 2 = ((Fintype.card V : ℝ) - 1) ^ 2 by linarith]
        exact ⟨by exact_mod_cast (by rw [hu_eq, Nat.cast_sub (by omega), Nat.cast_one] :
            (H.degree u : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ)),
          by exact_mod_cast (by rw [hv_eq, Nat.cast_sub (by omega), Nat.cast_one] :
            (H.degree v : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ))⟩
      obtain ⟨e₀, he₀⟩ := H.edgeFinset_nonempty.mpr hbot
      obtain ⟨u₀, hu₀_deg⟩ : ∃ u₀ : V, H.degree u₀ = Fintype.card V - 1 := by
        induction e₀ using Sym2.ind with
        | _ a _ => exact ⟨a, (hadj_deg (H.mem_edgeFinset.mp he₀)).1⟩
      have hnb_eq : ∀ z : V, H.degree z = Fintype.card V - 1 →
          H.neighborFinset z = Finset.univ.erase z := fun z hz ↦
        Finset.eq_of_subset_of_card_le
          (fun w hw ↦ Finset.mem_erase.mpr
            ⟨(H.ne_of_adj ((H.mem_neighborFinset z w).mp hw)).symm, Finset.mem_univ w⟩)
          (by rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
            H.card_neighborFinset_eq_degree, hz])
      have hall_deg : ∀ w : V, H.degree w = Fintype.card V - 1 := fun w ↦ by
        rcases eq_or_ne w u₀ with rfl | hne
        · exact hu₀_deg
        · exact (hadj_deg ((H.mem_neighborFinset u₀ w).mp
            (hnb_eq u₀ hu₀_deg ▸ Finset.mem_erase.mpr ⟨hne, Finset.mem_univ w⟩))).2
      ext x y; simp only [SimpleGraph.top_adj]
      refine ⟨H.ne_of_adj, fun hxy ↦ (H.mem_neighborFinset x y).mp ?_⟩
      rw [hnb_eq x (hall_deg x)]; exact Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  · rintro (htop | hbot)
    · have hreg : H.IsRegularOfDegree (Fintype.card V - 1) := fun v ↦ by
        have hnb : H.neighborFinset v = Finset.univ.erase v := by
          ext w; simp [htop, SimpleGraph.mem_neighborFinset, Finset.mem_erase, ne_comm]
        rw [← H.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem (Finset.mem_univ v),
          Finset.card_univ]
      rw [generalSomborIndex_of_isRegularOfDegree H hreg (by omega) α,
        Nat.cast_sub (by omega), Nat.cast_one]
    · have hm0 : #H.edgeFinset = 0 := Finset.card_eq_zero.mpr (H.edgeFinset_eq_empty.mpr hbot)
      rw [generalSomborIndex_eq_of_eq hbot α, generalSomborIndex_bot, hm0, Nat.cast_zero,
        mul_zero, zero_mul]

/-- **Theorem 3.4(2)** (lower bound for $\alpha < 0$, `main.tex` lines 204–205):
$2^{-1 + \alpha/2} n (n - 1)^{\alpha + 1} \le SO_\alpha(G) + SO_\alpha(\overline{G})$. -/
theorem nordhausGaddum_lower_of_neg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hn : 2 ≤ Fintype.card V)
    {α : ℝ} (hα : α < 0) :
    2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ (α + 1) ≤
      generalSomborIndex G α + generalSomborIndex Gᶜ α := by
  linarith [single_graph_lower_of_neg G hn hα, single_graph_lower_of_neg Gᶜ hn hα,
    nordhausGaddum_sum_const_eq G hn α]

/-- Equality characterization in **Theorem 3.4(2)** ($\alpha < 0$):
$SO_\alpha(G) + SO_\alpha(\overline{G}) = 2^{-1 + \alpha/2} n (n - 1)^{\alpha + 1}$ if and only
if $G = K_n$ or $G = \overline{K_n}$. -/
theorem nordhausGaddum_lower_eq_iff_of_neg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hn : 2 ≤ Fintype.card V)
    {α : ℝ} (hα : α < 0) :
    generalSomborIndex G α + generalSomborIndex Gᶜ α =
      2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ (α + 1) ↔
      G = ⊤ ∨ G = ⊥ := by
  have h1 := single_graph_lower_of_neg G hn hα
  have h2 := single_graph_lower_of_neg Gᶜ hn hα
  have hconst := nordhausGaddum_sum_const_eq G hn α
  constructor
  · intro heq
    exact (single_graph_lower_eq_iff_of_neg G hn hα).mp (by linarith)
  · intro htb
    have hG := (single_graph_lower_eq_iff_of_neg G hn hα).mpr htb
    have hGc := (single_graph_lower_eq_iff_of_neg Gᶜ hn hα).mpr (compl_eq_top_or_bot htb)
    linarith

/-- **Theorem 3.4(2)** (strict upper bound for $\alpha < 0$, `main.tex` lines 204–205):
$SO_\alpha(G) + SO_\alpha(\overline{G}) < 2^{\alpha/2} n (n - 1)$. -/
theorem nordhausGaddum_upper_lt_of_neg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (hn : 2 ≤ Fintype.card V)
    {α : ℝ} (hα : α < 0) :
    generalSomborIndex G α + generalSomborIndex Gᶜ α <
      2 ^ (α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  have h1 := theorem2_part2_le G hn hα
  have h2 := theorem2_part2_le Gᶜ hn hα
  have hpow : (2 : ℝ) * 2 ^ (-1 + α / 2) = 2 ^ (α / 2) := by
    nth_rw 1 [← Real.rpow_one (2 : ℝ)]; rw [← Real.rpow_add (by norm_num)]; congr 1; ring
  have hdouble : 2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) +
      2 ^ (-1 + α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) =
      2 ^ (α / 2) * (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    linear_combination (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * hpow
  refine lt_of_le_of_ne (by linarith) fun heq ↦ ?_
  have hG_top := ((theorem2_part2_eq_iff G hn hα).mp (by linarith)).2
  have hGc_top := ((theorem2_part2_eq_iff Gᶜ hn hα).mp (by linarith)).2
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact ((SimpleGraph.compl_adj G u v).mp (by simp [hGc_top, huv])).2 (by simp [hG_top, huv])

end Theorem3_4

end Papers.arxiv_2110_03225
