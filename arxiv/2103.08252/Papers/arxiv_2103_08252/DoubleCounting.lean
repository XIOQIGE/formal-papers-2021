module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Mohammadi, Sophie Stevens, "Attaining
   the Exponent 5/4 for the Sum-Product Problem in Finite Fields", arXiv:2103.08252,
   https://arxiv.org/abs/2103.08252, DOI: https://doi.org/10.1093/imrn/rnab338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2103_08252.MomentEnergy

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Double-Counting Regularisation Arguments of Rudnev, Shakan, and Shkredov

Formalizes Section 3 (`main.tex` lines 327–396) of Ali Mohammadi and Sophie Stevens,
*"Attaining the exponent 5/4 for the sum-product problem in finite fields"* (`arXiv:2103.08252`),
under standard Lean axioms:

* `exists_subset_rss_additive_sum`, `exists_subset_rss_additive_sub`: **Proposition 1**
  (``) over any `[AddCommGroup G] [DecidableEq G]` with a
  uniform absolute constant `K > 0`.
* `exists_subset_rss_mul`, `exists_subset_rss_div`: **Proposition 2**
  (``) over any `[CommGroup G] [DecidableEq G]` via
  `@[to_additive]`, lifted to `[Field F] [DecidableEq F]` in `exists_subset_rss_field_mul` and
  `exists_subset_rss_field_div` with a uniform absolute constant `K > 0`.
* `witness_rss_zmod5`: concrete non-vacuity witness on `ZMod 5`.

## Formalization notes

* `main.tex` lines 352 and 355 write `P_C` for `P_B` and `(2|B|/3)^2` for `(|B|/3)^2` (since
  `|S_a ∩ S_b| ≥ |B|/3` for `|S_a|, |S_b| ≥ 2|B|/3`); corrected using `1 / 9`.
* `main.tex` lines 334, 371, 374, and 395 assert `\E_{4/3}(B) ≈ |ℱ| ν^{4/3}` and
  `\E(A, ℱ) ≈ |ℰ| μ^2` for the inner pair-sum shells `(ℱ, ℰ)`. The dyadic localization of
  `S_0` and `S_1` establishes `|ℱ| ν^{4/3} ≤ \E_{4/3}(B)` and `|ℰ| μ^2 ≤ \E(A, ℱ)`, which
  suffice for Section 4 (`MainTheorem.lean`).
-/

public section

namespace Papers.arxiv_2103_08252

open Finset
open scoped BigOperators Pointwise Combinatorics.Additive

/-! ### 1. Group Double-Counting Core (Additive & Multiplicative via `@[to_additive]`) -/

section GroupCore

@[to_additive rssPairOp_add]
private def rssPairOp {G : Type*} [CommGroup G] (useDiv : Bool) (x y : G) : G :=
  if useDiv then x / y else x * y

@[to_additive rssOpSet_add]
private def rssOpSet {G : Type*} [CommGroup G] [DecidableEq G]
    (useDiv : Bool) (X Y : Finset G) : Finset G :=
  if useDiv then X / Y else X * Y

@[to_additive rssOpConv_add]
private def rssOpConv {G : Type*} [CommGroup G] [DecidableEq G]
    (useDiv : Bool) (X Y : Finset G) (z : G) : ℕ :=
  if useDiv then X.convolution Y⁻¹ z else X.convolution Y z

@[to_additive rssPairOp_mem_rssOpSet_add]
private lemma rssPairOp_mem_rssOpSet {G : Type*} [CommGroup G] [DecidableEq G]
    {useDiv : Bool} {X Y : Finset G} {x y : G} (hx : x ∈ X) (hy : y ∈ Y) :
    rssPairOp useDiv x y ∈ rssOpSet useDiv X Y := by
  cases useDiv <;> simp [rssPairOp, rssOpSet, mul_mem_mul, div_mem_div, hx, hy]

@[to_additive rssPairOp_div_rssPairOp_add]
private lemma rssPairOp_div_rssPairOp {G : Type*} [CommGroup G] (useDiv : Bool) (a b c : G) :
    rssPairOp useDiv a c / rssPairOp useDiv b c = a / b := by
  cases useDiv <;> simp [rssPairOp, div_eq_mul_inv, mul_inv_rev, mul_assoc]

@[to_additive rssPairOp_eq_imp_add]
private lemma rssPairOp_eq_imp {G : Type*} [CommGroup G] {useDiv : Bool} {a₁ a₂ c₁ c₂ : G}
    (h : rssPairOp useDiv a₁ c₁ = rssPairOp useDiv a₂ c₂) :
    a₁ / a₂ = if useDiv then c₁ / c₂ else c₂ / c₁ := by
  cases useDiv <;> simp only [rssPairOp, Bool.false_eq_true, ↓reduceIte] at h ⊢
  · exact div_eq_div_iff_mul_eq_mul.mpr (h.trans (mul_comm _ _))
  · exact div_eq_div_iff_mul_eq_mul.mpr ((div_eq_div_iff_mul_eq_mul.mp h).trans (mul_comm _ _))

@[to_additive rssPairOp_div_eq_imp_add]
private lemma rssPairOp_div_eq_imp {G : Type*} [CommGroup G] {useDiv : Bool} {a₁ b₁ a₂ b₂ d : G}
    (h : rssPairOp useDiv a₁ b₁ / rssPairOp useDiv a₂ b₂ = d) :
    (if useDiv then b₂ / b₁ else b₁ / b₂) = d / (a₁ / a₂) := by
  rw [← h]; cases useDiv <;>
    simp only [rssPairOp, Bool.false_eq_true, ↓reduceIte, div_eq_mul_inv, mul_inv_rev, inv_inv]
  · calc b₁ * b₂⁻¹ = (a₁ * a₁⁻¹) * (a₂⁻¹ * a₂) * (b₁ * b₂⁻¹) := by simp
      _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]
  · calc b₂ * b₁⁻¹ = (a₁ * a₁⁻¹) * (a₂⁻¹ * a₂) * (b₂ * b₁⁻¹) := by simp
      _ = _ := by simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma pairSwap_inj {α : Type*} {b : Bool} {x₁ y₁ x₂ y₂ : α}
    (h : (if b then (x₁, y₁) else (y₁, x₁)) = (if b then (x₂, y₂) else (y₂, x₂))) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h <;> tauto

@[to_additive rssOpConv_eq_card_filter_add]
private lemma rssOpConv_eq_card_filter {G : Type*} [CommGroup G] [DecidableEq G]
    (useDiv : Bool) (X Y : Finset G) (z : G) :
    rssOpConv useDiv X Y z = #((X ×ˢ Y).filter fun xy ↦ rssPairOp useDiv xy.1 xy.2 = z) := by
  cases useDiv
  · simp [rssOpConv, rssPairOp, convolution]
  · rw [rssOpConv, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← card_div_eq]; simp [rssPairOp]

@[to_additive rssPopThreshold_add]
private noncomputable def rssPopThreshold {G : Type*} [CommGroup G] [DecidableEq G]
    (useDiv : Bool) (ε : ℝ) (X : Finset G) : ℝ :=
  (ε / 3) * (#X : ℝ) ^ 2 / (#(rssOpSet useDiv X X) : ℝ)

@[to_additive rssPopSet_add]
private noncomputable def rssPopSet {G : Type*} [CommGroup G] [DecidableEq G]
    (useDiv : Bool) (ε : ℝ) (X : Finset G) : Finset G :=
  (rssOpSet useDiv X X).filter fun z ↦ rssPopThreshold useDiv ε X ≤ (rssOpConv useDiv X X z : ℝ)

@[to_additive rssRefinement_add]
private noncomputable def rssRefinement {G : Type*} [CommGroup G] [DecidableEq G]
    (useDiv : Bool) (ε : ℝ) (X : Finset G) : Finset G :=
  X.filter fun a ↦ (2 / 3 : ℝ) * (#X : ℝ) ≤
    (#(X.filter fun b ↦ rssPairOp useDiv a b ∈ rssPopSet useDiv ε X) : ℝ)

@[to_additive rssRefinement_spec_add]
private lemma rssRefinement_spec {G : Type*} [CommGroup G] [DecidableEq G]
    (useDiv : Bool) {ε : ℝ} (_hε : 0 ≤ ε) (X : Finset G) :
    rssRefinement useDiv ε X ⊆ X ∧ (1 - ε) * (#X : ℝ) ≤ (#(rssRefinement useDiv ε X) : ℝ) := by
  refine ⟨filter_subset _ _, ?_⟩
  rcases X.eq_empty_or_nonempty with rfl | hXne; · simp
  let R := rssRefinement useDiv ε X; let P := rssPopSet useDiv ε X; let Y := X \ R
  have hXpos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr hXne.card_pos
  have hSXpos : (0 : ℝ) < (#(rssOpSet useDiv X X) : ℝ) :=
    let ⟨x, hx⟩ := hXne; Nat.cast_pos.mpr (card_pos.mpr ⟨_, rssPairOp_mem_rssOpSet hx hx⟩)
  have hsum_Y : (1 / 3 : ℝ) * (#X : ℝ) * (#Y : ℝ) ≤
      ∑ y ∈ Y, (#(X.filter fun b ↦ rssPairOp useDiv y b ∉ P) : ℝ) := by
    calc (1 / 3 : ℝ) * (#X : ℝ) * (#Y : ℝ) = ∑ _y ∈ Y, (1 / 3 : ℝ) * (#X : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := sum_le_sum fun y hy ↦ by
          have hlt : (#(X.filter fun b ↦ rssPairOp useDiv y b ∈ P) : ℝ) <
              (2 / 3 : ℝ) * (#X : ℝ) :=
            lt_of_not_ge fun h ↦ (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, h⟩)
          have hp : (#(X.filter fun b ↦ rssPairOp useDiv y b ∈ P) : ℝ) +
              (#(X.filter fun b ↦ rssPairOp useDiv y b ∉ P) : ℝ) = (#X : ℝ) := by
            exact_mod_cast card_filter_add_card_filter_not (s := X)
              (p := fun b ↦ rssPairOp useDiv y b ∈ P)
          linarith
  have hbad_nat : ∑ y ∈ Y, #(X.filter fun b ↦ rssPairOp useDiv y b ∉ P) ≤
      ∑ z ∈ rssOpSet useDiv X X \ P, rssOpConv useDiv X X z := by
    refine le_trans (b := #((X ×ˢ X).filter fun xy ↦ rssPairOp useDiv xy.1 xy.2 ∉ P)) ?_ ?_
    · rw [← card_sigma]; refine card_le_card_of_injOn (fun p ↦ (p.1, p.2)) (fun p hp ↦ ?_)
        (fun _ _ _ _ h ↦ Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
      rcases mem_sigma.mp hp with ⟨hy, hb⟩; rcases mem_filter.mp hb with ⟨hbX, hP⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨(mem_sdiff.mp hy).1, hbX⟩, hP⟩
    · simp_rw [rssOpConv_eq_card_filter, sum_card_fiberwise_eq_card_filter]
      exact card_le_card fun ⟨_, _⟩ h ↦ by
        simp only [mem_filter, mem_product, mem_sdiff] at h ⊢
        exact ⟨h.1, rssPairOp_mem_rssOpSet h.1.1 h.1.2, h.2⟩
  have hsum_P : ∑ z ∈ rssOpSet useDiv X X \ P, (rssOpConv useDiv X X z : ℝ) ≤
      (ε / 3) * (#X : ℝ) ^ 2 := calc
    _ ≤ ∑ _z ∈ rssOpSet useDiv X X \ P, rssPopThreshold useDiv ε X := sum_le_sum fun z hz ↦
          le_of_not_ge fun h ↦ (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, h⟩)
    _ ≤ (#(rssOpSet useDiv X X) : ℝ) * rssPopThreshold useDiv ε X := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset))
            (by dsimp [rssPopThreshold]; positivity)
    _ = _ := by dsimp [rssPopThreshold]; field_simp [hSXpos.ne']
  have hY_card : (#Y : ℝ) ≤ ε * (#X : ℝ) := le_of_mul_le_mul_left
    (by linarith [hsum_Y.trans ((by exact_mod_cast hbad_nat : _ ≤ _).trans hsum_P)])
    (by positivity : (0 : ℝ) < 1 / 3 * #X)
  have h1 : #Y = #X - #R := card_sdiff_of_subset (filter_subset _ _)
  have h2 : #R ≤ #X := card_le_card (filter_subset _ _)
  have hR_card : (#R : ℝ) = (#X : ℝ) - (#Y : ℝ) := by
    rw [show #R = #X - #Y by omega, Nat.cast_sub (card_le_card sdiff_subset)]
  linarith

@[to_additive rssQuadSol_add]
private noncomputable def rssQuadSol {G : Type*} [CommGroup G] [DecidableEq G]
    (useDiv : Bool) (B D P : Finset G) : Finset ((G × G) × (G × G)) :=
  ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun q ↦ q.1.1 / q.1.2 ∈ D ∧ rssPairOp useDiv q.1.1 q.2.1 ∈ P ∧
    rssPairOp useDiv q.1.2 q.2.1 ∈ P ∧ rssPairOp useDiv q.1.1 q.2.2 ∈ P ∧
    rssPairOp useDiv q.1.2 q.2.2 ∈ P

@[to_additive rssQuadSol_lower_add]
private lemma rssQuadSol_lower {G : Type*} [CommGroup G] [DecidableEq G]
    (useDiv : Bool) {B C D P : Finset G} (hCB : C ⊆ B)
    (hC_deg : ∀ c ∈ C,
      (2 / 3 : ℝ) * (#B : ℝ) ≤ (#(B.filter fun x ↦ rssPairOp useDiv c x ∈ P) : ℝ))
    {t : ℝ} (_ht : 0 ≤ t) (hD_lo : ∀ d ∈ D, t ≤ (C.convolution C⁻¹ d : ℝ)) :
    (#D : ℝ) * t * ((#B : ℝ) / 3) ^ 2 ≤ (#(rssQuadSol useDiv B D P) : ℝ) := by
  let S : G → Finset G := fun a ↦ B.filter fun x ↦ rssPairOp useDiv a x ∈ P
  have hinter : ∀ a ∈ C, ∀ b ∈ C, (#B : ℝ) / 3 ≤ (#(S a ∩ S b) : ℝ) := fun a ha b hb ↦ by
    have h1 := hC_deg a ha; have h2 := hC_deg b hb
    have hU : (#(S a ∪ S b) : ℝ) ≤ (#B : ℝ) :=
      Nat.cast_le.mpr (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _)))
    have hinc : (#(S a ∪ S b) : ℝ) + (#(S a ∩ S b) : ℝ) = (#(S a) : ℝ) + (#(S b) : ℝ) := by
      exact_mod_cast card_union_add_card_inter (S a) (S b)
    linarith
  let gp : Finset (G × G) := (C ×ˢ C).filter fun ab ↦ ab.1 / ab.2 ∈ D
  have hsub : #(gp.sigma fun ab ↦ (S ab.1 ∩ S ab.2) ×ˢ (S ab.1 ∩ S ab.2)) ≤
      #(rssQuadSol useDiv B D P) := by
    refine card_le_card_of_injOn (fun p ↦ (p.1, p.2)) (fun ⟨ab, cd⟩ hp ↦ ?_)
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ heq ↦ by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl)
    rcases mem_sigma.mp hp with ⟨hab, hcd⟩; rcases mem_filter.mp hab with ⟨hCC, hD⟩
    rcases mem_product.mp hCC with ⟨ha, hb⟩; rcases mem_product.mp hcd with ⟨hc, hd⟩
    rcases mem_inter.mp hc with ⟨hc1, hc2⟩; rcases mem_inter.mp hd with ⟨hd1, hd2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hCB ha, hCB hb⟩,
      mem_product.mpr ⟨(mem_filter.mp hc1).1, (mem_filter.mp hd1).1⟩⟩, hD,
      (mem_filter.mp hc1).2, (mem_filter.mp hc2).2, (mem_filter.mp hd1).2,
      (mem_filter.mp hd2).2⟩
  have hgp_lo : (#D : ℝ) * t ≤ (#gp : ℝ) := by
    have hcard : #gp = ∑ d ∈ D, C.convolution C⁻¹ d := by
      simp_rw [← card_div_eq, sum_card_fiberwise_eq_card_filter]; rfl
    rw [hcard, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hD_lo
  have hsig_lo : (#gp : ℝ) * ((#B : ℝ) / 3) ^ 2 ≤
      (#(gp.sigma fun ab ↦ (S ab.1 ∩ S ab.2) ×ˢ (S ab.1 ∩ S ab.2)) : ℝ) := by
    rw [card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]; refine sum_le_sum fun ab hab ↦ ?_
    have habCC := mem_product.mp (mem_filter.mp hab).1; rw [card_product, Nat.cast_mul, ← sq]
    exact pow_le_pow_left₀ (by positivity) (hinter ab.1 habCC.1 ab.2 habCC.2) 2
  exact ((mul_le_mul_of_nonneg_right hgp_lo (by positivity)).trans hsig_lo).trans
    (Nat.cast_le.mpr hsub)

@[to_additive rssQuotTarget_add]
private noncomputable def rssQuotTarget {G : Type*} [CommGroup G] [DecidableEq G]
    (D P : Finset G) : Finset ((G × G) × (G × G)) :=
  ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun z ↦ z.1.1 / z.1.2 ∈ D ∧ z.1.1 / z.1.2 = z.2.1 / z.2.2

@[to_additive sq_card_rssQuadSol_le_add]
private lemma sq_card_rssQuadSol_le {G : Type*} [CommGroup G] [DecidableEq G]
    (useDiv : Bool) (B D P : Finset G) :
    (#(rssQuadSol useDiv B D P) : ℝ) ^ 2 ≤
      (#(rssQuotTarget D P) : ℝ) * mulMomentEnergy B B 4 := by
  let Q := rssQuadSol useDiv B D P; let T := rssQuotTarget D P
  let φ : ((G × G) × (G × G)) → ((G × G) × (G × G)) := fun q ↦
    ((rssPairOp useDiv q.1.1 q.2.1, rssPairOp useDiv q.1.2 q.2.1),
      (rssPairOp useDiv q.1.1 q.2.2, rssPairOp useDiv q.1.2 q.2.2))
  let fiber : ((G × G) × (G × G)) → Finset ((G × G) × (G × G)) := fun z ↦ Q.filter fun q ↦ φ q = z
  have hQ_eq : (#Q : ℝ) = ∑ z ∈ T, (#(fiber z) : ℝ) := by
    exact_mod_cast show #Q = ∑ z ∈ T, #(fiber z) by
      rw [sum_card_fiberwise_eq_card_filter]; refine congrArg Finset.card (Finset.ext fun q ↦ ?_)
      simp only [mem_filter]; refine ⟨fun hq ↦ ⟨hq, ?_⟩, fun h ↦ h.1⟩
      rcases mem_filter.mp hq with ⟨_, hD, h1, h2, h3, h4⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨h1, h2⟩, mem_product.mpr ⟨h3, h4⟩⟩,
        by rw [rssPairOp_div_rssPairOp, rssPairOp_div_rssPairOp]; exact ⟨hD, rfl⟩⟩
  have hCS : (#Q : ℝ) ^ 2 ≤ (#T : ℝ) * ∑ z ∈ T, (#(fiber z) : ℝ) ^ 2 := by
    rw [hQ_eq]; simpa [sq] using sq_sum_le_card_mul_sum_sq (s := T) (f := fun z ↦ (#(fiber z) : ℝ))
  let Fk : G → Finset (G × G) := fun k ↦ (B ×ˢ B).filter fun ab ↦ ab.1 / ab.2 = k
  let K4 := (B / B).sigma fun k ↦ (Fk k ×ˢ Fk k) ×ˢ (Fk k ×ˢ Fk k)
  have hE4_eq : (#K4 : ℝ) = mulMomentEnergy B B 4 := by
    rw [mulMomentEnergy_def]; simp_rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact_mod_cast show #K4 = ∑ k ∈ B / B, B.convolution B⁻¹ k ^ 4 by
      rw [card_sigma]; exact sum_congr rfl fun k _ ↦ by
        simp only [Fk, card_product, ← card_div_eq]; ring
  let sw : G → G → G × G := fun x y ↦ if useDiv then (x, y) else (y, x)
  let g : ((G × G) × (G × G)) × ((G × G) × (G × G)) →
      ((G × G) × (G × G)) × ((G × G) × (G × G)) := fun p ↦
    (((p.1.1.1, p.2.1.1), (p.1.1.2, p.2.1.2)), (sw p.1.2.1 p.2.2.1, sw p.1.2.2 p.2.2.2))
  have hfib_le : ∑ z ∈ T, #(fiber z) ^ 2 ≤ #K4 := by
    rw [show ∑ z ∈ T, #(fiber z) ^ 2 = #(T.sigma fun z ↦ fiber z ×ˢ fiber z) by
      rw [card_sigma]; exact sum_congr rfl fun _ _ ↦ by rw [card_product, sq]]
    refine card_le_card_of_injOn (fun x ↦ ⟨x.2.1.1.1 / x.2.2.1.1, g x.2⟩) (fun ⟨_, p⟩ hp ↦ ?_)
      (fun ⟨_, p₁⟩ hp₁ ⟨_, p₂⟩ hp₂ heq ↦ ?_)
    · rcases mem_sigma.mp hp with ⟨_, hp12⟩; rcases mem_product.mp hp12 with ⟨hp1, hp2⟩
      have hφeq : φ p.1 = φ p.2 := (mem_filter.mp hp1).2.trans (mem_filter.mp hp2).2.symm
      have hp1B := mem_product.mp (mem_filter.mp (mem_filter.mp hp1).1).1
      have hp2B := mem_product.mp (mem_filter.mp (mem_filter.mp hp2).1).1
      rcases mem_product.mp hp1B.1 with ⟨ha1, hb1⟩; rcases mem_product.mp hp1B.2 with ⟨hc1, hd1⟩
      rcases mem_product.mp hp2B.1 with ⟨ha2, hb2⟩; rcases mem_product.mp hp2B.2 with ⟨hc2, hd2⟩
      rcases Prod.mk.inj hφeq with ⟨hc, hd⟩
      rcases Prod.mk.inj hc with ⟨hac, hbc⟩; rcases Prod.mk.inj hd with ⟨had, _⟩
      have e1 := rssPairOp_eq_imp hac; have e2 := rssPairOp_eq_imp hbc
      have e3 := rssPairOp_eq_imp had
      have hsw : ∀ {x y : G}, x ∈ B → y ∈ B → (sw x y).1 ∈ B ∧ (sw x y).2 ∈ B := fun hx hy ↦ by
        cases useDiv <;> simp [sw, hx, hy]
      have hsw_div : ∀ x y : G, (sw x y).1 / (sw x y).2 = if useDiv then x / y else y / x :=
        fun x y ↦ by cases useDiv <;> rfl
      refine mem_sigma.mpr ⟨div_mem_div ha1 ha2, ?_⟩; simp only [g, Fk, mem_product, mem_filter]
      exact ⟨⟨⟨⟨ha1, ha2⟩, trivial⟩, ⟨⟨hb1, hb2⟩, (e1.trans e2.symm).symm⟩⟩,
        ⟨⟨hsw hc1 hc2, (hsw_div _ _).trans e1.symm⟩, ⟨hsw hd1 hd2, (hsw_div _ _).trans e3.symm⟩⟩⟩
    · rcases Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2) with ⟨hab, hcd⟩
      rcases Prod.mk.inj hab with ⟨ha, hb⟩; rcases Prod.mk.inj ha with ⟨ha1, ha2⟩
      rcases Prod.mk.inj hb with ⟨hb1, hb2⟩; rcases Prod.mk.inj hcd with ⟨hc, hd⟩
      rcases pairSwap_inj hc with ⟨hc1, hc2⟩; rcases pairSwap_inj hd with ⟨hd1, hd2⟩
      have hpeq : p₁ = p₂ := Prod.ext (Prod.ext (Prod.ext ha1 hb1) (Prod.ext hc1 hd1))
        (Prod.ext (Prod.ext ha2 hb2) (Prod.ext hc2 hd2))
      subst hpeq
      exact Sigma.ext ((mem_filter.mp (mem_product.mp (mem_sigma.mp hp₁).2).1).2.symm.trans
        (mem_filter.mp (mem_product.mp (mem_sigma.mp hp₂).2).1).2) (heq_of_eq rfl)
  exact hCS.trans (mul_le_mul_of_nonneg_left (by rw [← hE4_eq]; exact_mod_cast hfib_le)
    (Nat.cast_nonneg _))

@[to_additive card_rssQuotTarget_eq_add]
private lemma card_rssQuotTarget_eq {G : Type*} [CommGroup G] [DecidableEq G] (D P : Finset G) :
    #(rssQuotTarget D P) = ∑ d ∈ D, P.convolution P⁻¹ d ^ 2 := by
  let Fd : G → Finset (G × G) := fun d ↦ (P ×ˢ P).filter fun xy ↦ xy.1 / xy.2 = d
  rw [show ∑ d ∈ D, P.convolution P⁻¹ d ^ 2 = #(D.sigma fun d ↦ Fd d ×ˢ Fd d) by
    rw [card_sigma]
    exact sum_congr rfl fun d _ ↦ by simp only [Fd, card_product, ← card_div_eq, sq]]
  refine (card_bij (fun x _ ↦ x.2) (fun ⟨d, xy⟩ hx ↦ ?_)
    (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq ↦ ?_) (fun ⟨xy₁, xy₂⟩ hy ↦ ?_)).symm
  · rcases mem_sigma.mp hx with ⟨hd, hxy⟩; rcases mem_product.mp hxy with ⟨h1, h2⟩
    rcases mem_filter.mp h1 with ⟨hp1, e1⟩; rcases mem_filter.mp h2 with ⟨hp2, e2⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp1, hp2⟩, e1.symm ▸ hd, e1.trans e2.symm⟩
  · dsimp at heq; subst heq
    exact Sigma.ext ((mem_filter.mp (mem_product.mp (mem_sigma.mp h₁).2).1).2.symm.trans
      (mem_filter.mp (mem_product.mp (mem_sigma.mp h₂).2).1).2) (heq_of_eq rfl)
  · rcases mem_filter.mp hy with ⟨hp, hd, heq⟩; rcases mem_product.mp hp with ⟨hp1, hp2⟩
    exact ⟨⟨xy₁.1 / xy₁.2, (xy₁, xy₂)⟩, mem_sigma.mpr ⟨hd, mem_product.mpr
      ⟨mem_filter.mpr ⟨hp1, rfl⟩, mem_filter.mpr ⟨hp2, heq.symm⟩⟩⟩, rfl⟩

@[to_additive rssPairConvSum_add]
private noncomputable def rssPairConvSum {G : Type*} [CommGroup G] [DecidableEq G]
    (B : Finset G) (d : G) : ℝ :=
  ∑ f ∈ B / B, (B.convolution B⁻¹ f : ℝ) * (B.convolution B⁻¹ (d / f) : ℝ)

@[to_additive rssPopConv_le_pairConvSum_add]
private lemma rssPopConv_le_pairConvSum {G : Type*} [CommGroup G] [DecidableEq G]
    (useDiv : Bool) {ε : ℝ} (_hε : 0 ≤ ε) (B : Finset G) (d : G) :
    rssPopThreshold useDiv ε B ^ 2 * ((rssPopSet useDiv ε B).convolution
      (rssPopSet useDiv ε B)⁻¹ d : ℝ) ≤ rssPairConvSum B d := by
  let P := rssPopSet useDiv ε B; let θ := rssPopThreshold useDiv ε B
  have hθ : 0 ≤ θ := by dsimp [θ, rssPopThreshold]; positivity
  let S := rssOpSet useDiv B B
  let L := ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter fun b ↦
    rssPairOp useDiv b.1.1 b.1.2 / rssPairOp useDiv b.2.1 b.2.2 = d
  have hPS : θ ^ 2 * (P.convolution P⁻¹ d : ℝ) ≤
      ∑ xy ∈ (S ×ˢ S).filter fun xy ↦ xy.1 / xy.2 = d,
        (rssOpConv useDiv B B xy.1 : ℝ) * (rssOpConv useDiv B B xy.2 : ℝ) := by
    have hP : θ ^ 2 * (P.convolution P⁻¹ d : ℝ) ≤
        ∑ xy ∈ (P ×ˢ P).filter fun xy ↦ xy.1 / xy.2 = d,
          (rssOpConv useDiv B B xy.1 : ℝ) * (rssOpConv useDiv B B xy.2 : ℝ) := by
      rw [← card_div_eq, show θ ^ 2 * (#((P ×ˢ P).filter fun xy ↦ xy.1 / xy.2 = d) : ℝ) =
          ∑ _xy ∈ (P ×ˢ P).filter fun xy ↦ xy.1 / xy.2 = d, θ * θ by
        rw [sum_const, nsmul_eq_mul, sq]; ring]
      exact sum_le_sum fun xy hxy ↦ let hxyP := mem_product.mp (mem_filter.mp hxy).1
        mul_le_mul (mem_filter.mp hxyP.1).2 (mem_filter.mp hxyP.2).2 hθ (Nat.cast_nonneg _)
    exact hP.trans (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (product_subset_product
      (filter_subset _ _) (filter_subset _ _))) fun _ _ _ ↦ mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _))
  have heq_nat : ∑ xy ∈ (S ×ˢ S).filter fun xy ↦ xy.1 / xy.2 = d,
      rssOpConv useDiv B B xy.1 * rssOpConv useDiv B B xy.2 ≤ #L := by
    let Fop : G → Finset (G × G) :=
      fun z ↦ (B ×ˢ B).filter fun ab ↦ rssPairOp useDiv ab.1 ab.2 = z
    rw [show ∑ xy ∈ (S ×ˢ S).filter fun xy ↦ xy.1 / xy.2 = d,
        rssOpConv useDiv B B xy.1 * rssOpConv useDiv B B xy.2 =
        #(((S ×ˢ S).filter fun xy ↦ xy.1 / xy.2 = d).sigma fun xy ↦ Fop xy.1 ×ˢ Fop xy.2) by
      rw [card_sigma]; exact sum_congr rfl fun _ _ ↦ by
        simp only [Fop, card_product, rssOpConv_eq_card_filter]]
    refine card_le_card_of_injOn (fun x ↦ x.2) (fun ⟨xy, b⟩ hx ↦ ?_)
      (fun ⟨_, _⟩ h₁ ⟨_, _⟩ h₂ heq ↦ ?_)
    · rcases mem_sigma.mp hx with ⟨hxy, hbb⟩; rcases mem_product.mp hbb with ⟨h1, h2⟩
      rcases mem_filter.mp h1 with ⟨hb1, e1⟩; rcases mem_filter.mp h2 with ⟨hb2, e2⟩
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hb1, hb2⟩,
        by rw [e1, e2]; exact (mem_filter.mp hxy).2⟩
    · dsimp at heq; subst heq
      have e1 := (mem_filter.mp (mem_product.mp (mem_sigma.mp h₁).2).1).2
      have e2 := (mem_filter.mp (mem_product.mp (mem_sigma.mp h₁).2).2).2
      have e1' := (mem_filter.mp (mem_product.mp (mem_sigma.mp h₂).2).1).2
      have e2' := (mem_filter.mp (mem_product.mp (mem_sigma.mp h₂).2).2).2
      exact Sigma.ext (Prod.ext (e1.symm.trans e1') (e2.symm.trans e2')) (heq_of_eq rfl)
  have hcount_le : #L ≤ ∑ f ∈ B / B, B.convolution B⁻¹ f * B.convolution B⁻¹ (d / f) := by
    let Fdiv : G → Finset (G × G) := fun k ↦ (B ×ˢ B).filter fun ab ↦ ab.1 / ab.2 = k
    rw [show ∑ f ∈ B / B, B.convolution B⁻¹ f * B.convolution B⁻¹ (d / f) =
        #((B / B).sigma fun f ↦ Fdiv f ×ˢ Fdiv (d / f)) by
      rw [card_sigma]
      exact sum_congr rfl fun f _ ↦ by simp only [Fdiv, card_product, ← card_div_eq]]
    let sw : G → G → G × G := fun x y ↦ if useDiv then (y, x) else (x, y)
    let hmap : ((G × G) × (G × G)) → ((G × G) × (G × G)) := fun b ↦
      ((b.1.1, b.2.1), sw b.1.2 b.2.2)
    refine card_le_card_of_injOn (fun b ↦ ⟨b.1.1 / b.2.1, hmap b⟩) (fun b hb ↦ ?_)
      (fun b₁ _ b₂ _ heq ↦ ?_)
    · rcases mem_filter.mp hb with ⟨hbb, hdiv⟩; rcases mem_product.mp hbb with ⟨hb1, hb2⟩
      rcases mem_product.mp hb1 with ⟨h11, h12⟩; rcases mem_product.mp hb2 with ⟨h21, h22⟩
      have hsw : (sw b.1.2 b.2.2).1 ∈ B ∧ (sw b.1.2 b.2.2).2 ∈ B := by
        cases useDiv <;> simp [sw, h12, h22]
      have hsw_div : (sw b.1.2 b.2.2).1 / (sw b.1.2 b.2.2).2 =
          if useDiv then b.2.2 / b.1.2 else b.1.2 / b.2.2 := by cases useDiv <;> rfl
      refine mem_sigma.mpr ⟨div_mem_div h11 h21, ?_⟩
      simp only [hmap, Fdiv, mem_product, mem_filter]
      exact ⟨⟨⟨h11, h21⟩, trivial⟩, ⟨hsw, hsw_div.trans (rssPairOp_div_eq_imp hdiv)⟩⟩
    · rcases Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2) with ⟨hab, hsw⟩
      rcases Prod.mk.inj hab with ⟨ha, hb⟩; rcases pairSwap_inj hsw with ⟨hd, hc⟩
      exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)
  exact hPS.trans ((by exact_mod_cast heq_nat : _ ≤ (#L : ℝ)).trans
    (by dsimp [rssPairConvSum]; exact_mod_cast hcount_le))

@[to_additive sum_conv_div_le_sum_filter_add]
private lemma sum_conv_div_le_sum_filter {G : Type*} [CommGroup G] [DecidableEq G]
    {A B ℱ : Finset G} (hBA : B ⊆ A) (d : G) :
    ∑ f ∈ ℱ, (B.convolution B⁻¹ (d / f) : ℝ) ≤
      ∑ e ∈ A / ℱ, if d * e ∈ A then (A.convolution ℱ⁻¹ e : ℝ) else 0 := by
  exact_mod_cast show ∑ f ∈ ℱ, B.convolution B⁻¹ (d / f) ≤
      ∑ e ∈ A / ℱ, if d * e ∈ A then A.convolution ℱ⁻¹ e else 0 by
    rw [show ∑ f ∈ ℱ, B.convolution B⁻¹ (d / f) =
        #(ℱ.sigma fun f ↦ (B ×ˢ B).filter fun ab ↦ ab.1 / ab.2 = d / f) by
      rw [card_sigma]; exact sum_congr rfl fun _ _ ↦ by rw [← card_div_eq],
      show ∑ e ∈ A / ℱ, (if d * e ∈ A then A.convolution ℱ⁻¹ e else 0) =
        #(((A / ℱ).filter fun e ↦ d * e ∈ A).sigma fun e ↦
          (A ×ˢ ℱ).filter fun bf ↦ bf.1 / bf.2 = e) by
      rw [card_sigma, ← sum_filter]; exact sum_congr rfl fun _ _ ↦ by rw [← card_div_eq]]
    refine card_le_card_of_injOn (fun x ↦ ⟨x.2.2 / x.1, (x.2.2, x.1)⟩) (fun ⟨f, ab⟩ hx ↦ ?_)
      (fun ⟨_, ab₁⟩ h₁ ⟨_, ab₂⟩ h₂ heq ↦ ?_)
    · rcases mem_sigma.mp hx with ⟨hf, hab⟩; rcases mem_filter.mp hab with ⟨hbb, hdiv⟩
      rcases mem_product.mp hbb with ⟨ha, hb⟩
      have hde : d * (ab.2 / f) = ab.1 := by
        rw [mul_div_assoc', mul_div_right_comm, ← hdiv, div_mul_cancel]
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨div_mem_div (hBA hb) hf, hde ▸ hBA ha⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨hBA hb, hf⟩, rfl⟩⟩
    · rcases Prod.mk.inj (eq_of_heq (Sigma.mk.inj heq).2) with ⟨hb, rfl⟩
      have h1 := (mem_filter.mp (mem_sigma.mp h₁).2).2
      have h2 := (mem_filter.mp (mem_sigma.mp h₂).2).2
      have ha : ab₁.1 = ab₂.1 := by
        rw [← div_mul_cancel ab₁.1 ab₁.2, h1, ← h2, hb, div_mul_cancel]
      exact Sigma.ext rfl (heq_of_eq (Prod.ext ha hb))

end GroupCore

/-! ### 2. Propositions 1 and 2 over Commutative Groups and Fields -/

section PublicPropositions

private lemma dyadicShell_sq_sum_cs {α β : Type*} {Ω : Finset α} {D : Finset β}
    {r w : α → ℝ} {fD : β → ℝ} {M L : ℝ} (hM2 : 2 ≤ M) (hML : Real.log M ≤ L)
    (hr1 : ∀ x ∈ Ω, 1 ≤ r x) (hrM : ∀ x ∈ Ω, r x ≤ M) (hw0 : ∀ x ∈ Ω, 0 ≤ w x)
    (hSpos : 0 < ∑ d ∈ D, fD d ^ 2) (hsum : ∑ d ∈ D, fD d ^ 2 = ∑ x ∈ Ω, r x * w x) :
    ∃ τ : ℝ, (dyadicShell Ω r τ).Nonempty ∧ 1 ≤ τ ∧ τ ≤ M ∧
      (∀ x ∈ dyadicShell Ω r τ, τ ≤ r x ∧ r x < 2 * τ) ∧
      (∀ k : ℝ, 0 ≤ k → (#(dyadicShell Ω r τ) : ℝ) * τ ^ k ≤ ∑ x ∈ Ω, r x ^ k) ∧
      ∀ g : β → ℝ, ∑ x ∈ dyadicShell Ω r τ, w x = ∑ d ∈ D, fD d * g d →
        ∑ d ∈ D, fD d ^ 2 ≤ 144 * L ^ 2 * τ ^ 2 * ∑ d ∈ D, g d ^ 2 := by
  let S₀ := ∑ d ∈ D, fD d ^ 2
  obtain ⟨τ, hne, h1τ_max, hτM, hreg, _, hlog_six, hmid, _⟩ :=
    exists_dyadicShell_sum_mul_ge_log_of_one_le hM2 hw0 hrM (fun x hx _ ↦ hr1 x hx) hSpos hsum.le
  let ℱ := dyadicShell Ω r τ; have hℱ_sub : ℱ ⊆ Ω := dyadicShell_subset
  have h1τ : 1 ≤ τ := (le_max_left _ _).trans h1τ_max
  refine ⟨τ, hne, h1τ, hτM, hreg, fun k hk ↦ ?_, fun g hswap ↦ ?_⟩
  · rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun x hx ↦ Real.rpow_le_rpow (by linarith) (hreg x hx).1 hk).trans
      (sum_le_sum_of_subset_of_nonneg hℱ_sub fun x hx _ ↦
        Real.rpow_nonneg (zero_le_one.trans (hr1 x hx)) _)
  · have hlogM_pos : 0 < 6 * Real.log M :=
      mul_pos (by norm_num) (Real.log_pos (lt_of_lt_of_le (by norm_num) hM2))
    have hL_pos : 0 < L := (Real.log_pos (lt_of_lt_of_le (by norm_num) hM2)).trans_le hML
    have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one h1τ
    have hS0_shell : S₀ ≤ 12 * L * τ * ∑ x ∈ ℱ, w x := by
      have h1 : S₀ ≤ 6 * Real.log M * ∑ x ∈ ℱ, r x * w x :=
        ((div_le_iff₀ hlogM_pos).mp hlog_six).trans_eq (mul_comm _ _)
      have h2 : 6 * Real.log M * ∑ x ∈ ℱ, r x * w x ≤ 6 * L * (2 * τ * ∑ x ∈ ℱ, w x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hML (by norm_num)) hmid (sum_nonneg fun x hx ↦
          mul_nonneg (zero_le_one.trans (hr1 x (hℱ_sub hx))) (hw0 x (hℱ_sub hx))) (by positivity)
      linarith [h1, h2]
    have hS0_sqrt : S₀ ≤ 12 * L * τ * (Real.sqrt S₀ * Real.sqrt (∑ d ∈ D, g d ^ 2)) :=
      hS0_shell.trans (mul_le_mul_of_nonneg_left (hswap ▸ Real.sum_mul_le_sqrt_mul_sqrt D fD g)
        (by positivity))
    have hS0_div : Real.sqrt S₀ ≤ 12 * L * τ * Real.sqrt (∑ d ∈ D, g d ^ 2) :=
      le_of_mul_le_mul_right (by rw [Real.mul_self_sqrt hSpos.le]; linarith)
        (Real.sqrt_pos.mpr hSpos)
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _) hS0_div 2
    rw [Real.sq_sqrt hSpos.le, mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hpow
    linarith

@[to_additive rss_dyadic_first_add]
private lemma rss_dyadic_first {G : Type*} [CommGroup G] [DecidableEq G]
    (A B D : Finset G) (hBne : B.Nonempty) (hBA : B ⊆ A) :
    ∃ ν : ℝ, let ℱ := dyadicShell (B / B) (fun f ↦ (B.convolution B⁻¹ f : ℝ)) ν
      ℱ.Nonempty ∧ 1 ≤ ν ∧ ν ≤ (#B : ℝ) ∧
      (∀ f ∈ ℱ, ν ≤ (B.convolution B⁻¹ f : ℝ) ∧ (B.convolution B⁻¹ f : ℝ) < 2 * ν) ∧
      (#ℱ : ℝ) * ν ^ (4 / 3 : ℝ) ≤ mulMomentEnergy B B (4 / 3) ∧
      ∑ d ∈ D, rssPairConvSum B d ^ 2 ≤ 144 * (logFactor #A) ^ 2 * ν ^ 2 *
        ∑ d ∈ D, (∑ f ∈ ℱ, (B.convolution B⁻¹ (d / f) : ℝ)) ^ 2 := by
  let S₀ : ℝ := ∑ d ∈ D, rssPairConvSum B d ^ 2
  by_cases hS0_zero : S₀ = 0
  · obtain ⟨ν, hℱne, h1ν, hνB, hreg, hE_lo, _⟩ :=
      exists_dyadicShell_mulMomentEnergy hBne hBne (k := (4 / 3 : ℝ)) (by norm_num)
    exact ⟨ν, hℱne, h1ν, by simpa using hνB, hreg, hE_lo,
      by change S₀ ≤ _; rw [hS0_zero]; positivity⟩
  have hS0_pos : 0 < S₀ := lt_of_le_of_ne (sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS0_zero)
  let rB : G → ℝ := fun f ↦ (B.convolution B⁻¹ f : ℝ)
  let w : G → ℝ := fun f ↦ ∑ d ∈ D, rssPairConvSum B d * (B.convolution B⁻¹ (d / f) : ℝ)
  have hrB_pos : ∀ f ∈ B / B, 1 ≤ rB f := fun f hf ↦ by
    rw [Nat.one_le_cast, Nat.succ_le_iff, convolution_pos, ← div_eq_mul_inv]; exact hf
  have hrB_le_B : ∀ f ∈ B / B, rB f ≤ (#B : ℝ) := fun _ _ ↦
    Nat.cast_le.mpr (convolution_le_card_right.trans (card_inv B).le)
  have hw0 : ∀ f ∈ B / B, 0 ≤ w f := fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg
    (sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hsum_eq : S₀ = ∑ f ∈ B / B, rB f * w f := by
    calc S₀ = ∑ d ∈ D, rssPairConvSum B d *
          ∑ f ∈ B / B, (B.convolution B⁻¹ f : ℝ) * (B.convolution B⁻¹ (d / f) : ℝ) :=
          sum_congr rfl fun d _ ↦ by rw [sq]; rfl
      _ = ∑ d ∈ D, ∑ f ∈ B / B, rB f * (rssPairConvSum B d * (B.convolution B⁻¹ (d / f) : ℝ)) :=
          sum_congr rfl fun d _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ f ∈ B / B, rB f * w f := by
          rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  obtain ⟨ν, hℱne, h1ν, _, hreg, hE_k, hcs⟩ := dyadicShell_sq_sum_cs (le_max_right (#B : ℝ) 2)
    (Real.log_le_log (by positivity) (max_le_max_right 2 (Nat.cast_le.mpr (card_le_card hBA))))
    hrB_pos (fun f hf ↦ (hrB_le_B f hf).trans (le_max_left _ _)) hw0 hS0_pos hsum_eq
  let ℱ := dyadicShell (B / B) rB ν; have ⟨f₀, hf₀⟩ := hℱne
  exact ⟨ν, hℱne, h1ν, (hreg f₀ hf₀).1.trans (hrB_le_B f₀ (dyadicShell_subset hf₀)),
    hreg, (hE_k (4 / 3) (by norm_num)).trans_eq (mulMomentEnergy_def B B (4 / 3)).symm,
    hcs _ (by dsimp [w]; rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm)⟩

@[to_additive rss_dyadic_second_add]
private lemma rss_dyadic_second {G : Type*} [CommGroup G] [DecidableEq G]
    (A ℱ D : Finset G) (hAne : A.Nonempty) (hℱne : ℱ.Nonempty) :
    ∃ μ : ℝ, let ℰ := dyadicShell (A / ℱ) (fun e ↦ (A.convolution ℱ⁻¹ e : ℝ)) μ
      ℰ.Nonempty ∧ 1 ≤ μ ∧ μ ≤ min (#A : ℝ) (#ℱ : ℝ) ∧
      (∀ e ∈ ℰ, μ ≤ (A.convolution ℱ⁻¹ e : ℝ) ∧ (A.convolution ℱ⁻¹ e : ℝ) < 2 * μ) ∧
      (#ℰ : ℝ) * μ ^ 2 ≤ mulMomentEnergy A ℱ 2 ∧
      (∑ d ∈ D, (∑ e ∈ A / ℱ, if d * e ∈ A then (A.convolution ℱ⁻¹ e : ℝ) else 0) ^ 2) ^ 2 ≤
        144 ^ 2 * (logFactor #A) ^ 4 * μ ^ 4 * (#D : ℝ) * mulMomentEnergy A ℰ 4 := by
  let fD : G → ℝ := fun d ↦ ∑ e ∈ A / ℱ, if d * e ∈ A then (A.convolution ℱ⁻¹ e : ℝ) else 0
  let S₁ : ℝ := ∑ d ∈ D, fD d ^ 2
  by_cases hS1_zero : S₁ = 0
  · obtain ⟨μ, hℰne, h1μ, hμ_min, hreg, hE_lo, _⟩ :=
      exists_dyadicShell_mulMomentEnergy hAne hℱne (k := (2 : ℝ)) (by norm_num)
    refine ⟨μ, hℰne, h1μ, hμ_min, hreg, ?_, ?_⟩
    · rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hE_lo; exact hE_lo
    · change S₁ ^ 2 ≤ _; rw [hS1_zero, zero_pow two_ne_zero]
      exact mul_nonneg (by positivity) (mulMomentEnergy_nonneg A _ 4)
  have hS1_pos : 0 < S₁ := lt_of_le_of_ne (sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hS1_zero)
  let rAF : G → ℝ := fun e ↦ (A.convolution ℱ⁻¹ e : ℝ)
  let w : G → ℝ := fun e ↦ ∑ d ∈ D, if d * e ∈ A then fD d else 0
  have hrAF_pos : ∀ e ∈ A / ℱ, 1 ≤ rAF e := fun e he ↦ by
    rw [Nat.one_le_cast, Nat.succ_le_iff, convolution_pos, ← div_eq_mul_inv]; exact he
  have hrAF_le_m : ∀ e ∈ A / ℱ, rAF e ≤ min (#A : ℝ) (#ℱ : ℝ) := fun _ _ ↦
    le_min (Nat.cast_le.mpr convolution_le_card_left)
      (Nat.cast_le.mpr (convolution_le_card_right.trans (card_inv ℱ).le))
  have hw0 : ∀ e ∈ A / ℱ, 0 ≤ w e := fun _ _ ↦ sum_nonneg fun _ _ ↦ by
    split_ifs; exacts [sum_nonneg fun _ _ ↦ by split_ifs <;> positivity, le_rfl]
  have hsum_eq : S₁ = ∑ e ∈ A / ℱ, rAF e * w e := by
    calc S₁ = ∑ d ∈ D, fD d * fD d := sum_congr rfl fun d _ ↦ sq (fD d)
      _ = ∑ d ∈ D, ∑ e ∈ A / ℱ, rAF e * (if d * e ∈ A then fD d else 0) :=
          sum_congr rfl fun d _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
      _ = ∑ e ∈ A / ℱ, rAF e * w e := by
          rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
  obtain ⟨μ, hℰne, h1μ, _, hreg, hE_k, hcs⟩ := dyadicShell_sq_sum_cs
    (le_max_right (min (#A : ℝ) (#ℱ : ℝ)) 2)
    (Real.log_le_log (by positivity) (max_le_max_right 2 (min_le_left _ _))) hrAF_pos
    (fun e he ↦ (hrAF_le_m e he).trans (le_max_left _ _)) hw0 hS1_pos hsum_eq
  let ℰ := dyadicShell (A / ℱ) rAF μ; have ⟨e₀, he₀⟩ := hℰne
  have hfilter_eq : ∀ d : G, #(ℰ.filter fun e ↦ d * e ∈ A) = A.convolution ℰ⁻¹ d := fun d ↦ by
    rw [← card_div_eq]
    refine card_bij (fun e _ ↦ (d * e, e)) (fun e he ↦ mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp he).1⟩, mul_div_cancel_right d e⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) (fun ⟨a, e⟩ hae ↦ ?_)
    rcases mem_filter.mp hae with ⟨hp, hdiv⟩; rcases mem_product.mp hp with ⟨haA, heℰ⟩
    have hde : d * e = a := (congrArg (· * e) hdiv.symm).trans (div_mul_cancel a e)
    exact ⟨e, mem_filter.mpr ⟨heℰ, hde ▸ haA⟩, Prod.ext hde rfl⟩
  have hS1_le := hcs (fun d ↦ (A.convolution ℰ⁻¹ d : ℝ)) (by
    dsimp [w]; rw [sum_comm]; exact sum_congr rfl fun d _ ↦ by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, hfilter_eq d])
  have hcs_sq :
      (∑ d ∈ D, (A.convolution ℰ⁻¹ d : ℝ) ^ 2) ^ 2 ≤ (#D : ℝ) * mulMomentEnergy A ℰ 4 := by
    refine (sq_sum_le_card_mul_sum_sq (s := D) (f := fun d ↦ (A.convolution ℰ⁻¹ d : ℝ) ^ 2)).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [mulMomentEnergy_def]
    calc ∑ d ∈ D, ((A.convolution ℰ⁻¹ d : ℝ) ^ 2) ^ 2
        = ∑ d ∈ D, (A.convolution ℰ⁻¹ d : ℝ) ^ (4 : ℝ) := sum_congr rfl fun _ _ ↦ by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ ≤ ∑ d ∈ D ∪ (A / ℰ), (A.convolution ℰ⁻¹ d : ℝ) ^ (4 : ℝ) := sum_le_sum_of_subset_of_nonneg
          subset_union_left fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ = ∑ d ∈ A / ℰ, (A.convolution ℰ⁻¹ d : ℝ) ^ (4 : ℝ) := by
          refine (sum_subset subset_union_right fun d _ hnot ↦ ?_).symm
          have hconv0 : A.convolution ℰ⁻¹ d = 0 := by_contra fun hne ↦
            hnot (div_eq_mul_inv A ℰ ▸ convolution_pos.mp (Nat.pos_of_ne_zero hne))
          rw [hconv0, Nat.cast_zero, Real.zero_rpow (by norm_num)]
  have hpow := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _) hS1_le 2
  refine ⟨μ, hℰne, h1μ, (hreg e₀ he₀).1.trans (hrAF_le_m e₀ (dyadicShell_subset he₀)), hreg,
    by simpa [Real.rpow_natCast, mulMomentEnergy_def] using hE_k 2 (by norm_num), ?_⟩
  calc S₁ ^ 2
      ≤ (144 * (logFactor #A) ^ 2 * μ ^ 2 * ∑ d ∈ D, (A.convolution ℰ⁻¹ d : ℝ) ^ 2) ^ 2 := hpow
    _ = 144 ^ 2 * (logFactor #A) ^ 4 * μ ^ 4 * (∑ d ∈ D, (A.convolution ℰ⁻¹ d : ℝ) ^ 2) ^ 2 := by
        ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcs_sq (by positivity)).trans_eq (by ring)

private noncomputable def rssBaseConst : ℝ :=
  (1 / Real.exp (-(4 / 3 + 1 : ℝ))) ^ 3 * (6 * (2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 *
    (6561 * (6 / 5) ^ 8 * 72 ^ 8 * 144 ^ 4)

private lemma rssBaseConst_pos : 0 < rssBaseConst := by
  dsimp [rssBaseConst]; positivity

@[to_additive exists_subset_rss_additive_core]
private lemma exists_subset_rss_core {G : Type*} [CommGroup G] [DecidableEq G]
    (useDiv : Bool) (A : Finset G) :
    ∃ B ⊆ A, ∃ ℱ ⊆ B / B, ∃ ℰ ⊆ A / ℱ, ∃ ν μ : ℝ,
      (5 / 6 : ℝ) * (#A : ℝ) ≤ (#B : ℝ) ∧ 1 ≤ ν ∧ (B.Nonempty → ν ≤ (#B : ℝ)) ∧
      (∀ f ∈ ℱ, ν ≤ (B.convolution B⁻¹ f : ℝ) ∧ (B.convolution B⁻¹ f : ℝ) < 2 * ν) ∧
      (#ℱ : ℝ) * ν ^ (4 / 3 : ℝ) ≤ mulMomentEnergy B B (4 / 3) ∧
      1 ≤ μ ∧ (A.Nonempty → ℱ.Nonempty → μ ≤ min (#A : ℝ) (#ℱ : ℝ)) ∧
      (∀ e ∈ ℰ, μ ≤ (A.convolution ℱ⁻¹ e : ℝ) ∧ (A.convolution ℱ⁻¹ e : ℝ) < 2 * μ) ∧
      (#ℰ : ℝ) * μ ^ 2 ≤ mulMomentEnergy A ℱ 2 ∧
      (#A : ℝ) ^ 24 * (mulMomentEnergy B B (4 / 3)) ^ 3 ≤
        rssBaseConst * (logFactor #A) ^ 19 * (#(rssOpSet useDiv A A) : ℝ) ^ 8 *
          (mulMomentEnergy A A 4) ^ 2 * mulMomentEnergy A ℰ 4 * μ ^ 4 * ν ^ 4 := by
  let L : ℝ := logFactor #A; let c₂ : ℝ := Real.exp (-(4 / 3 + 1 : ℝ))
  let K : ℝ := rssBaseConst
  have hK_pos : 0 < K := rssBaseConst_pos
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · refine ⟨∅, Subset.rfl, ∅, Subset.rfl, ∅, Subset.rfl, 1, 1, by simp,
      le_rfl, fun h ↦ absurd h not_nonempty_empty, fun _ hf ↦ absurd hf (notMem_empty _), by simp,
      le_rfl, fun h ↦ absurd h not_nonempty_empty, fun _ he ↦ absurd he (notMem_empty _), by simp,
      by simp⟩
  have hLpos : 0 < L := logFactor_pos #A
  have hL_gt : (2 / 3 : ℝ) < L := two_div_three_lt_logFactor #A
  let c₁ : ℝ := 1 / 6; let ε : ℝ := c₁ / (2 * L); have hε0 : 0 ≤ ε := by dsimp [ε, c₁]; positivity
  have hε_def : ε = 1 / (12 * L) := by dsimp [ε, c₁]; ring
  obtain ⟨hc₂_pos, _, B, hBA, hB_size, hE_reg⟩ :=
    exists_subset_mulMomentEnergy_regularisation_logFactor (A := A) (s := (4 / 3 : ℝ))
      (c₁ := c₁) (by norm_num) (by norm_num [c₁]) (by norm_num [c₁])
      (fun X _ _ ↦ rssRefinement_spec useDiv hε0 X)
  let C := rssRefinement useDiv ε B; have hCB : C ⊆ B := filter_subset _ _
  have hB_five_six : (5 / 6 : ℝ) * (#A : ℝ) ≤ (#B : ℝ) :=
    (by norm_num [c₁] : (1 - c₁ : ℝ) = 5 / 6) ▸ hB_size
  have hApos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hBpos : (0 : ℝ) < (#B : ℝ) := by linarith
  have hBne : B.Nonempty := card_pos.mp (Nat.cast_pos.mp hBpos)
  have hC_lo : (1 - ε) * (#B : ℝ) ≤ (#C : ℝ) := (rssRefinement_spec useDiv hε0 B).2
  have hε_le : ε ≤ 1 / 8 := by dsimp [ε, c₁]; rw [div_le_iff₀ (by positivity)]; linarith
  have hCne : C.Nonempty := card_pos.mp (Nat.cast_pos.mp (by nlinarith : (0 : ℝ) < (#C : ℝ)))
  obtain ⟨t, hDne, h1t, _, hD_reg, _, hD_hi⟩ :=
    exists_dyadicShell_mulMomentEnergy hCne hCne (k := (4 / 3 : ℝ)) (by norm_num)
  let D := dyadicShell (C / C) (fun d ↦ (C.convolution C⁻¹ d : ℝ)) t
  have hDpos : (0 : ℝ) < (#D : ℝ) := Nat.cast_pos.mpr hDne.card_pos
  have ht0 : 0 ≤ t := by linarith
  have hEB_cube : (mulMomentEnergy B B (4 / 3)) ^ 3 ≤
      (1 / c₂) ^ 3 * (6 * (2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 * L ^ 3 * (#D : ℝ) ^ 3 * t ^ 4 := by
    have h1 : mulMomentEnergy B B (4 / 3) ≤ (1 / c₂) * mulMomentEnergy C C (4 / 3) := by
      rw [one_div, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hc₂_pos, mul_comm]; exact hE_reg
    have hLF : logFactor (min #C #C) ≤ L := by
      rw [min_self]; exact logFactor_mono (card_le_card (hCB.trans hBA))
    have h2 : mulMomentEnergy C C (4 / 3) ≤
        6 * (2 : ℝ) ^ (4 / 3 : ℝ) * L * (#D : ℝ) * t ^ (4 / 3 : ℝ) :=
      hD_hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLF (by positivity)) (Nat.cast_nonneg _))
        (Real.rpow_nonneg ht0 _))
    have hEB_D : mulMomentEnergy B B (4 / 3) ≤
        (1 / c₂) * (6 * (2 : ℝ) ^ (4 / 3 : ℝ)) * L * (#D : ℝ) * t ^ (4 / 3 : ℝ) :=
      (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq (by ring)
    have ht4 : (t ^ (4 / 3 : ℝ)) ^ 3 = t ^ 4 := by
      rw [← Real.rpow_natCast (t ^ (4 / 3 : ℝ)) 3, ← Real.rpow_mul ht0,
        ← Real.rpow_natCast t 4]; congr 1; norm_num
    exact (pow_le_pow_left₀ (mulMomentEnergy_nonneg B B _) hEB_D 3).trans_eq (by rw [← ht4]; ring)
  obtain ⟨ν, hℱne, h1ν, hνB, hℱ_reg, hℱ_lo, hS0_le⟩ := rss_dyadic_first A B D hBne hBA
  let ℱ := dyadicShell (B / B) (fun f ↦ (B.convolution B⁻¹ f : ℝ)) ν
  obtain ⟨μ, hℰne, h1μ, hμ_min, hℰ_reg, hℰ_lo, hS1_le⟩ := rss_dyadic_second A ℱ D hAne hℱne
  let ℰ := dyadicShell (A / ℱ) (fun e ↦ (A.convolution ℱ⁻¹ e : ℝ)) μ
  let P := rssPopSet useDiv ε B; let S₀ : ℝ := ∑ d ∈ D, rssPairConvSum B d ^ 2
  let S₁ : ℝ := ∑ d ∈ D, (∑ e ∈ A / ℱ, if d * e ∈ A then (A.convolution ℱ⁻¹ e : ℝ) else 0) ^ 2
  have hν0 : 0 ≤ ν := by linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hD4_A8 : (#D : ℝ) ^ 4 * t ^ 4 * (#A : ℝ) ^ 8 ≤
      6561 * (6 / 5) ^ 8 * (#(rssQuotTarget D P) : ℝ) ^ 2 * (mulMomentEnergy A A 4) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) (rssQuadSol_lower useDiv hCB
      (fun c hc ↦ (mem_filter.mp hc).2) ht0 (fun d hd ↦ (hD_reg d hd).1)) 4
    have h2 := pow_le_pow_left₀ (by positivity) (sq_card_rssQuadSol_le useDiv B D P) 2
    have h12 : ((#D : ℝ) * t * ((#B : ℝ) / 3) ^ 2) ^ 4 ≤
        ((#(rssQuotTarget D P) : ℝ) * mulMomentEnergy B B 4) ^ 2 :=
      h1.trans ((by ring : (#(rssQuadSol useDiv B D P) : ℝ) ^ 4 =
        ((#(rssQuadSol useDiv B D P) : ℝ) ^ 2) ^ 2) ▸ h2)
    have hA8 : (#A : ℝ) ^ 8 ≤ (6 / 5 : ℝ) ^ 8 * (#B : ℝ) ^ 8 :=
      (pow_le_pow_left₀ hApos.le (by linarith : (#A : ℝ) ≤ (6 / 5 : ℝ) * #B) 8).trans_eq (by ring)
    have hB8 : (#D : ℝ) ^ 4 * t ^ 4 * (#B : ℝ) ^ 8 ≤
        6561 * (#(rssQuotTarget D P) : ℝ) ^ 2 * (mulMomentEnergy A A 4) ^ 2 := by
      have hmul : (#(rssQuotTarget D P) : ℝ) ^ 2 * (mulMomentEnergy B B 4) ^ 2 ≤
          (#(rssQuotTarget D P) : ℝ) ^ 2 * (mulMomentEnergy A A 4) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mulMomentEnergy_nonneg B B 4)
          (mulMomentEnergy_mono hBA hBA (k := (4 : ℝ)) (by norm_num)) 2) (by positivity)
      calc (#D : ℝ) ^ 4 * t ^ 4 * (#B : ℝ) ^ 8
          = 6561 * ((#D : ℝ) * t * ((#B : ℝ) / 3) ^ 2) ^ 4 := by ring
        _ ≤ 6561 * ((#(rssQuotTarget D P) : ℝ) * mulMomentEnergy B B 4) ^ 2 :=
            mul_le_mul_of_nonneg_left h12 (by norm_num)
        _ ≤ 6561 * ((#(rssQuotTarget D P) : ℝ) ^ 2 * (mulMomentEnergy A A 4) ^ 2) :=
            mul_le_mul_of_nonneg_left (hmul.trans_eq' (by ring)) (by norm_num)
        _ = _ := by ring
    calc (#D : ℝ) ^ 4 * t ^ 4 * (#A : ℝ) ^ 8
        ≤ (#D : ℝ) ^ 4 * t ^ 4 * ((6 / 5 : ℝ) ^ 8 * (#B : ℝ) ^ 8) :=
          mul_le_mul_of_nonneg_left hA8 (by positivity)
      _ = (6 / 5 : ℝ) ^ 8 * ((#D : ℝ) ^ 4 * t ^ 4 * (#B : ℝ) ^ 8) := by ring
      _ ≤ (6 / 5 : ℝ) ^ 8 *
            (6561 * (#(rssQuotTarget D P) : ℝ) ^ 2 * (mulMomentEnergy A A 4) ^ 2) :=
          mul_le_mul_of_nonneg_left hB8 (by positivity)
      _ = _ := by ring
  have hS_le : #(rssOpSet useDiv B B) ≤ #(rssOpSet useDiv A A) := by
    cases useDiv <;> [exact card_le_card (mul_subset_mul hBA hBA);
      exact card_le_card (div_subset_div hBA hBA)]
  have hSBpos : (0 : ℝ) < (#(rssOpSet useDiv B B) : ℝ) :=
    let ⟨b₀, hb₀⟩ := hBne; Nat.cast_pos.mpr (card_pos.mpr ⟨_, rssPairOp_mem_rssOpSet hb₀ hb₀⟩)
  have hθpos : 0 < rssPopThreshold useDiv ε B := by
    dsimp [rssPopThreshold]; rw [hε_def]; positivity
  have hθ_inv_8 : (1 / rssPopThreshold useDiv ε B) ^ 8 * (#A : ℝ) ^ 16 ≤
      72 ^ 8 * L ^ 8 * (#(rssOpSet useDiv A A) : ℝ) ^ 8 := by
    have h1θ : 1 / rssPopThreshold useDiv ε B =
        36 * L * (#(rssOpSet useDiv B B) : ℝ) / (#B : ℝ) ^ 2 := by
      dsimp [rssPopThreshold, L]; rw [hε_def]; field_simp [hSBpos.ne', hLpos.ne', hBpos.ne']; ring
    have hbd : (1 / rssPopThreshold useDiv ε B) * (#A : ℝ) ^ 2 ≤
        72 * L * (#(rssOpSet useDiv A A) : ℝ) := by
      rw [h1θ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc 36 * L * (#(rssOpSet useDiv B B) : ℝ) * (#A : ℝ) ^ 2
          ≤ (36 * L * (#(rssOpSet useDiv A A) : ℝ)) * (2 * (#B : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hS_le) (by positivity))
              (by nlinarith) (by positivity) (by positivity)
        _ = 72 * L * (#(rssOpSet useDiv A A) : ℝ) * (#B : ℝ) ^ 2 := by ring
    exact (by ring : (1 / rssPopThreshold useDiv ε B) ^ 8 * (#A : ℝ) ^ 16 =
      ((1 / rssPopThreshold useDiv ε B) * (#A : ℝ) ^ 2) ^ 8).trans_le
      ((pow_le_pow_left₀ (by positivity) hbd 8).trans_eq (by ring))
  have hT_le : rssPopThreshold useDiv ε B ^ 8 * (#(rssQuotTarget D P) : ℝ) ^ 2 ≤ S₀ ^ 2 := by
    have hTeq : (#(rssQuotTarget D P) : ℝ) = ∑ d ∈ D, (P.convolution P⁻¹ d : ℝ) ^ 2 := by
      exact_mod_cast card_rssQuotTarget_eq D P
    have hsumP :
        rssPopThreshold useDiv ε B ^ 4 * ∑ d ∈ D, (P.convolution P⁻¹ d : ℝ) ^ 2 ≤ S₀ := by
      rw [mul_sum]; exact sum_le_sum fun d _ ↦ by
        rw [show rssPopThreshold useDiv ε B ^ 4 * (P.convolution P⁻¹ d : ℝ) ^ 2 =
          (rssPopThreshold useDiv ε B ^ 2 * (P.convolution P⁻¹ d : ℝ)) ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity) (rssPopConv_le_pairConvSum useDiv hε0 B d) 2
    rw [hTeq]
    exact (by ring : rssPopThreshold useDiv ε B ^ 8 *
      (∑ d ∈ D, (P.convolution P⁻¹ d : ℝ) ^ 2) ^ 2 =
      (rssPopThreshold useDiv ε B ^ 4 * ∑ d ∈ D, (P.convolution P⁻¹ d : ℝ) ^ 2) ^ 2).trans_le
      (pow_le_pow_left₀ (by positivity) hsumP 2)
  have hS0_full :
      S₀ ^ 2 ≤ 144 ^ 4 * L ^ 8 * ν ^ 4 * μ ^ 4 * (#D : ℝ) * mulMomentEnergy A ℰ 4 := by
    have hS01 : S₀ ≤ 144 * L ^ 2 * ν ^ 2 * S₁ :=
      hS0_le.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun d _ ↦ pow_le_pow_left₀
        (sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (sum_conv_div_le_sum_filter hBA d) 2)
        (by positivity))
    have hS0_sq := pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ sq_nonneg _) hS01 2
    calc S₀ ^ 2 ≤ 144 ^ 2 * L ^ 4 * ν ^ 4 * S₁ ^ 2 := hS0_sq.trans_eq (by ring)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hS1_le (by positivity)).trans_eq (by ring)
  have hTA16 : (#(rssQuotTarget D P) : ℝ) ^ 2 * (#A : ℝ) ^ 16 ≤
      72 ^ 8 * L ^ 8 * (#(rssOpSet useDiv A A) : ℝ) ^ 8 *
        (144 ^ 4 * L ^ 8 * ν ^ 4 * μ ^ 4 * (#D : ℝ) * mulMomentEnergy A ℰ 4) := by
    have hθ_ne : rssPopThreshold useDiv ε B ≠ 0 := hθpos.ne'
    have hsplit : (#(rssQuotTarget D P) : ℝ) ^ 2 * (#A : ℝ) ^ 16 =
        ((1 / rssPopThreshold useDiv ε B) ^ 8 * (#A : ℝ) ^ 16) *
          (rssPopThreshold useDiv ε B ^ 8 * (#(rssQuotTarget D P) : ℝ) ^ 2) := by
      rw [one_div, inv_pow, mul_comm ((rssPopThreshold useDiv ε B ^ 8)⁻¹), mul_assoc,
        ← mul_assoc (rssPopThreshold useDiv ε B ^ 8)⁻¹,
        inv_mul_cancel₀ (pow_ne_zero 8 hθ_ne), one_mul, mul_comm]
    rw [hsplit]; exact mul_le_mul hθ_inv_8 (hT_le.trans hS0_full)
      (mul_nonneg (pow_nonneg hθpos.le 8) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hLpos.le 8))
        (pow_nonneg (Nat.cast_nonneg _) 8))
  have hD3_full : (#D : ℝ) ^ 3 * t ^ 4 * (#A : ℝ) ^ 24 ≤
      6561 * (6 / 5) ^ 8 * 72 ^ 8 * 144 ^ 4 * L ^ 16 * (#(rssOpSet useDiv A A) : ℝ) ^ 8 *
        (mulMomentEnergy A A 4) ^ 2 * mulMomentEnergy A ℰ 4 * μ ^ 4 * ν ^ 4 := by
    refine le_of_mul_le_mul_right ?_ hDpos
    calc ((#D : ℝ) ^ 3 * t ^ 4 * (#A : ℝ) ^ 24) * (#D : ℝ)
        = ((#D : ℝ) ^ 4 * t ^ 4 * (#A : ℝ) ^ 8) * (#A : ℝ) ^ 16 := by ring
      _ ≤ (6561 * (6 / 5) ^ 8 * (#(rssQuotTarget D P) : ℝ) ^ 2 * (mulMomentEnergy A A 4) ^ 2) *
            (#A : ℝ) ^ 16 := mul_le_mul_of_nonneg_right hD4_A8 (by positivity)
      _ = 6561 * (6 / 5) ^ 8 * (mulMomentEnergy A A 4) ^ 2 *
            ((#(rssQuotTarget D P) : ℝ) ^ 2 * (#A : ℝ) ^ 16) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hTA16 (by positivity)).trans_eq (by ring)
  have hfinal : (#A : ℝ) ^ 24 * (mulMomentEnergy B B (4 / 3)) ^ 3 ≤
      K * L ^ 19 * (#(rssOpSet useDiv A A) : ℝ) ^ 8 *
        (mulMomentEnergy A A 4) ^ 2 * mulMomentEnergy A ℰ 4 * μ ^ 4 * ν ^ 4 := by
    calc (#A : ℝ) ^ 24 * (mulMomentEnergy B B (4 / 3)) ^ 3
        ≤ (#A : ℝ) ^ 24 * ((1 / c₂) ^ 3 * (6 * (2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 * L ^ 3 *
            (#D : ℝ) ^ 3 * t ^ 4) := mul_le_mul_of_nonneg_left hEB_cube (by positivity)
      _ = (1 / c₂) ^ 3 * (6 * (2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 * L ^ 3 *
            ((#D : ℝ) ^ 3 * t ^ 4 * (#A : ℝ) ^ 24) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hD3_full (by positivity)).trans_eq
          (by dsimp [K, rssBaseConst, c₂]; ring)
  exact ⟨B, hBA, ℱ, dyadicShell_subset, ℰ, dyadicShell_subset, ν, μ, hB_five_six,
    h1ν, fun _ ↦ hνB, hℱ_reg, hℱ_lo, h1μ, fun _ _ ↦ hμ_min, hℰ_reg, hℰ_lo, hfinal⟩

/-- **Proposition 2 (``, product-set form)** in an
arbitrary commutative group `G` (`main.tex` lines 390–396), with a uniform absolute constant
`K > 0` independent of `G` and `A`. -/
@[to_additive exists_subset_rss_additive_sum
/-- **Proposition 1 (``, sumset form)** in an arbitrary
commutative additive group `G` (`main.tex` lines 329–335), with a uniform absolute constant
`K > 0` independent of `G` and `A`. -/]
theorem exists_subset_rss_mul.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ (G : Type u) [CommGroup G] [DecidableEq G] (A : Finset G),
      ∃ B ⊆ A, ∃ ℱ ⊆ B / B, ∃ ℰ ⊆ A / ℱ, ∃ ν μ : ℝ,
        (5 / 6 : ℝ) * (#A : ℝ) ≤ (#B : ℝ) ∧ 1 ≤ ν ∧ (B.Nonempty → ν ≤ (#B : ℝ)) ∧
        (∀ f ∈ ℱ, ν ≤ (B.convolution B⁻¹ f : ℝ) ∧ (B.convolution B⁻¹ f : ℝ) < 2 * ν) ∧
        (#ℱ : ℝ) * ν ^ (4 / 3 : ℝ) ≤ mulMomentEnergy B B (4 / 3) ∧
        1 ≤ μ ∧ (A.Nonempty → ℱ.Nonempty → μ ≤ min (#A : ℝ) (#ℱ : ℝ)) ∧
        (∀ e ∈ ℰ, μ ≤ (A.convolution ℱ⁻¹ e : ℝ) ∧ (A.convolution ℱ⁻¹ e : ℝ) < 2 * μ) ∧
        (#ℰ : ℝ) * μ ^ 2 ≤ mulMomentEnergy A ℱ 2 ∧
        (#A : ℝ) ^ 24 * (mulMomentEnergy B B (4 / 3)) ^ 3 ≤
          K * (logFactor #A) ^ 19 * (#(A * A) : ℝ) ^ 8 *
            (mulMomentEnergy A A 4) ^ 2 * mulMomentEnergy A ℰ 4 * μ ^ 4 * ν ^ 4 :=
  ⟨rssBaseConst, rssBaseConst_pos, fun _ _ _ A ↦ by
    simpa [rssOpSet] using exists_subset_rss_core false A⟩

/-- **Proposition 2 (ratio-set variant)** in an arbitrary commutative group `G` (`main.tex` line
389), replacing `|AA|^8` with `|A/A|^8`, with a uniform absolute constant `K > 0`. -/
@[to_additive exists_subset_rss_additive_sub
/-- **Proposition 1 (difference-set variant)** in an arbitrary commutative additive group `G`
(`main.tex` line 341), replacing `|A+A|^8` with `|A-A|^8`, with a uniform absolute constant
`K > 0`. -/]
theorem exists_subset_rss_div.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ (G : Type u) [CommGroup G] [DecidableEq G] (A : Finset G),
      ∃ B ⊆ A, ∃ ℱ ⊆ B / B, ∃ ℰ ⊆ A / ℱ, ∃ ν μ : ℝ,
        (5 / 6 : ℝ) * (#A : ℝ) ≤ (#B : ℝ) ∧ 1 ≤ ν ∧ (B.Nonempty → ν ≤ (#B : ℝ)) ∧
        (∀ f ∈ ℱ, ν ≤ (B.convolution B⁻¹ f : ℝ) ∧ (B.convolution B⁻¹ f : ℝ) < 2 * ν) ∧
        (#ℱ : ℝ) * ν ^ (4 / 3 : ℝ) ≤ mulMomentEnergy B B (4 / 3) ∧
        1 ≤ μ ∧ (A.Nonempty → ℱ.Nonempty → μ ≤ min (#A : ℝ) (#ℱ : ℝ)) ∧
        (∀ e ∈ ℰ, μ ≤ (A.convolution ℱ⁻¹ e : ℝ) ∧ (A.convolution ℱ⁻¹ e : ℝ) < 2 * μ) ∧
        (#ℰ : ℝ) * μ ^ 2 ≤ mulMomentEnergy A ℱ 2 ∧
        (#A : ℝ) ^ 24 * (mulMomentEnergy B B (4 / 3)) ^ 3 ≤
          K * (logFactor #A) ^ 19 * (#(A / A) : ℝ) ^ 8 *
            (mulMomentEnergy A A 4) ^ 2 * mulMomentEnergy A ℰ 4 * μ ^ 4 * ν ^ 4 :=
  ⟨rssBaseConst, rssBaseConst_pos, fun _ _ _ A ↦ by
    simpa [rssOpSet] using exists_subset_rss_core true A⟩

private lemma rss_field_lift_core {F : Type*} [Field F] [DecidableEq F]
    (useDiv : Bool) (A : Finset F) :
    ∃ B ⊆ A, ∃ ℱ ⊆ fieldDivSet B B, ∃ ℰ ⊆ fieldDivSet A ℱ, ∃ ν μ : ℝ,
      (0 : F) ∉ ℱ ∧ (0 : F) ∉ ℰ ∧ ((A.erase 0).Nonempty → (0 : F) ∉ B) ∧
      (#A : ℝ) / 2 ≤ (#B : ℝ) ∧ 1 ≤ ν ∧ (B.Nonempty → (0 : F) ∉ B → ν ≤ (#B : ℝ)) ∧
      (∀ f ∈ ℱ, ν ≤ (fieldDivRep B B f : ℝ) ∧ (fieldDivRep B B f : ℝ) < 2 * ν) ∧
      (#ℱ : ℝ) * ν ^ (4 / 3 : ℝ) ≤ fieldMulMomentEnergy B B (4 / 3) ∧
      1 ≤ μ ∧ ((A.erase 0).Nonempty → ℱ.Nonempty → μ ≤ min (#A : ℝ) (#ℱ : ℝ)) ∧
      (∀ e ∈ ℰ, μ ≤ (fieldDivRep A ℱ e : ℝ) ∧ (fieldDivRep A ℱ e : ℝ) < 2 * μ) ∧
      (#ℰ : ℝ) * μ ^ 2 ≤ fieldMulMomentEnergy A ℱ 2 ∧
      (#A : ℝ) ^ 24 * (fieldMulMomentEnergy B B (4 / 3)) ^ 3 ≤
        (2 ^ 24 * rssBaseConst) * (logFactor #A) ^ 19 *
          (#(if useDiv then fieldDivSet A A else A * A) : ℝ) ^ 8 *
          (fieldMulMomentEnergy A A 4) ^ 2 * fieldMulMomentEnergy A ℰ 4 * μ ^ 4 * ν ^ 4 := by
  have hK₀ : 0 < rssBaseConst := rssBaseConst_pos
  by_cases hAer : (A.erase 0).Nonempty
  · let A_u := toUnitsFinset A
    obtain ⟨B_u, hBA_u, ℱ_u, hℱ_u, ℰ_u, hℰ_u, ν, μ, hB_u_size, h1ν, hν_bd, hℱ_reg, hℱ_lo,
        h1μ, hμ_bd, hℰ_reg, hℰ_lo, hineq⟩ := exists_subset_rss_core useDiv A_u
    let B := ofUnitsFinset B_u; let ℱ := ofUnitsFinset ℱ_u; let ℰ := ofUnitsFinset ℰ_u
    have hB0 : (0 : F) ∉ B := zero_notMem_ofUnitsFinset B_u
    have hBA : B ⊆ A := fun _ hx ↦
      let ⟨_, hu, hux⟩ := mem_ofUnitsFinset.mp hx; hux ▸ mem_toUnitsFinset.mp (hBA_u hu)
    have hℱ_sub : ℱ ⊆ fieldDivSet B B := by
      dsimp [ℱ, B]; rw [← ofUnitsFinset_div]
      exact fun _ hx ↦
        let ⟨u, hu, e⟩ := mem_ofUnitsFinset.mp hx; mem_ofUnitsFinset.mpr ⟨u, hℱ_u hu, e⟩
    have hℰ_sub : ℰ ⊆ fieldDivSet A ℱ := by
      have h1 : ℰ ⊆ fieldDivSet (ofUnitsFinset A_u) ℱ := by
        dsimp [ℰ, ℱ]; rw [← ofUnitsFinset_div]
        exact fun _ hx ↦
          let ⟨u, hu, e⟩ := mem_ofUnitsFinset.mp hx; mem_ofUnitsFinset.mpr ⟨u, hℰ_u hu, e⟩
      exact h1.trans (fieldDivSet_mono
        (by rw [ofUnitsFinset_toUnitsFinset]; exact erase_subset _ _) Subset.rfl)
    have hAu_ne : A_u.Nonempty := by rw [← card_pos, card_toUnitsFinset]; exact hAer.card_pos
    have hAu_le_A : #A_u ≤ #A := by rw [card_toUnitsFinset]; exact card_erase_le
    have hA_bd : #A ≤ #A_u + 1 := by
      rw [card_toUnitsFinset]; by_cases h0 : (0 : F) ∈ A
      · rw [card_erase_of_mem h0]; have := hAer.card_pos; omega
      · rw [erase_eq_of_notMem h0]; omega
    have hB_half : (#A : ℝ) / 2 ≤ (#B : ℝ) := by
      rw [card_ofUnitsFinset]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hAu_ne.card_pos) with h1 | h2
      · have hB1 : 1 ≤ #B_u := by
          have : (5 / 6 : ℝ) * 1 ≤ (#B_u : ℝ) := by simpa [← h1] using hB_u_size
          by_contra h0; have hB0' : #B_u = 0 := by omega
          rw [hB0', Nat.cast_zero] at this; norm_num at this
        have hA2 : (#A : ℝ) ≤ 2 := by exact_mod_cast (by omega : #A ≤ 2)
        have hB1R : (1 : ℝ) ≤ (#B_u : ℝ) := Nat.one_le_cast.mpr hB1; linarith
      · have hAu_ge2 : (2 : ℝ) ≤ (#A_u : ℝ) := Nat.cast_le.mpr h2
        have hA_le : (#A : ℝ) ≤ (#A_u : ℝ) + 1 := by exact_mod_cast hA_bd
        linarith
    have hBu_to := toUnitsFinset_ofUnitsFinset B_u; have hℱu_to := toUnitsFinset_ofUnitsFinset ℱ_u
    have hℰu_to := toUnitsFinset_ofUnitsFinset ℰ_u
    have hEB_eq : fieldMulMomentEnergy B B (4 / 3) = mulMomentEnergy B_u B_u (4 / 3) := by
      rw [fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset hB0, hBu_to]
    have hA0e : (0 : F) ∉ A.erase 0 := Finset.notMem_erase 0 A
    have hAu_eq : A_u = toUnitsFinset (A.erase 0) := (toUnitsFinset_erase_zero A).symm
    have hEA4_le : mulMomentEnergy A_u A_u 4 ≤ fieldMulMomentEnergy A A 4 := by
      rw [hAu_eq, ← fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset hA0e]
      exact fieldMulMomentEnergy_mono (erase_subset 0 A) (erase_subset 0 A) (by norm_num)
    have hEℰ4_le : mulMomentEnergy A_u ℰ_u 4 ≤ fieldMulMomentEnergy A ℰ 4 := by
      rw [hAu_eq, ← hℰu_to, ← fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset hA0e]
      exact fieldMulMomentEnergy_mono (erase_subset 0 A) Subset.rfl (by norm_num)
    have hEℱ2_le : mulMomentEnergy A_u ℱ_u 2 ≤ fieldMulMomentEnergy A ℱ 2 := by
      rw [hAu_eq, ← hℱu_to, ← fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset hA0e]
      exact fieldMulMomentEnergy_mono (erase_subset 0 A) Subset.rfl (by norm_num)
    have hOp_le :
        #(rssOpSet useDiv A_u A_u) ≤ #(if useDiv then fieldDivSet A A else A * A) := by
      cases useDiv
      · simpa [rssOpSet] using card_mul_toUnitsFinset_le A A
      · simpa [rssOpSet] using card_div_toUnitsFinset_le A A
    refine ⟨B, hBA, ℱ, hℱ_sub, ℰ, hℰ_sub, ν, μ,
      zero_notMem_ofUnitsFinset ℱ_u, zero_notMem_ofUnitsFinset ℰ_u, fun _ ↦ hB0, hB_half, h1ν,
      fun _ _ ↦ by rw [card_ofUnitsFinset]
                   exact hν_bd (by rwa [← card_pos, ← card_ofUnitsFinset B_u, card_pos]),
      fun f hf ↦ by obtain ⟨u, hu, rfl⟩ := mem_ofUnitsFinset.mp hf
                    rw [fieldDivRep_coe_unit, hBu_to]; exact hℱ_reg u hu,
      by rw [hEB_eq, card_ofUnitsFinset]; exact hℱ_lo, h1μ,
      fun _ hℱne ↦ by
        rw [card_ofUnitsFinset]
        have hℱu_ne : ℱ_u.Nonempty := by rwa [← card_pos, ← card_ofUnitsFinset ℱ_u, card_pos]
        exact (hμ_bd hAu_ne hℱu_ne).trans (min_le_min (Nat.cast_le.mpr hAu_le_A) le_rfl),
      fun e he ↦ by obtain ⟨u, hu, rfl⟩ := mem_ofUnitsFinset.mp he
                    rw [fieldDivRep_coe_unit, hℱu_to]; exact hℰ_reg u hu,
      by rw [card_ofUnitsFinset]; exact hℰ_lo.trans hEℱ2_le, ?_⟩
    have hA_le_2Au : (#A : ℝ) ≤ 2 * (#A_u : ℝ) := by
      have := hAu_ne.card_pos; exact_mod_cast (by omega : #A ≤ 2 * #A_u)
    have hA24 : (#A : ℝ) ^ 24 ≤ 2 ^ 24 * (#A_u : ℝ) ^ 24 :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hA_le_2Au 24).trans_eq (by ring)
    have hL19 : (logFactor #A_u) ^ 19 ≤ (logFactor #A) ^ 19 :=
      pow_le_pow_left₀ (logFactor_pos _).le (logFactor_mono hAu_le_A) 19
    have hOp8 : (#(rssOpSet useDiv A_u A_u) : ℝ) ^ 8 ≤
        (#(if useDiv then fieldDivSet A A else A * A) : ℝ) ^ 8 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hOp_le) 8
    have hE1 := mulMomentEnergy_nonneg A_u A_u 4; have hE2 := mulMomentEnergy_nonneg A_u ℰ_u 4
    have hFE1 := fieldMulMomentEnergy_nonneg A A 4; have hL0 := (logFactor_pos #A).le
    have hKL : rssBaseConst * (logFactor #A_u) ^ 19 ≤ rssBaseConst * (logFactor #A) ^ 19 :=
      mul_le_mul_of_nonneg_left hL19 hK₀.le
    have hKLO : rssBaseConst * (logFactor #A_u) ^ 19 * (#(rssOpSet useDiv A_u A_u) : ℝ) ^ 8 ≤
        rssBaseConst * (logFactor #A) ^ 19 *
          (#(if useDiv then fieldDivSet A A else A * A) : ℝ) ^ 8 :=
      mul_le_mul hKL hOp8 (by positivity) (mul_nonneg hK₀.le (pow_nonneg hL0 19))
    have hE12 : (mulMomentEnergy A_u A_u 4) ^ 2 * mulMomentEnergy A_u ℰ_u 4 ≤
        (fieldMulMomentEnergy A A 4) ^ 2 * fieldMulMomentEnergy A ℰ 4 :=
      mul_le_mul (pow_le_pow_left₀ hE1 hEA4_le 2) hEℰ4_le hE2 (pow_nonneg hFE1 2)
    have h3 : (rssBaseConst * (logFactor #A_u) ^ 19 * (#(rssOpSet useDiv A_u A_u) : ℝ) ^ 8 *
          (mulMomentEnergy A_u A_u 4) ^ 2 * mulMomentEnergy A_u ℰ_u 4) * (μ ^ 4 * ν ^ 4) ≤
        (rssBaseConst * (logFactor #A) ^ 19 *
          (#(if useDiv then fieldDivSet A A else A * A) : ℝ) ^ 8 *
          ((fieldMulMomentEnergy A A 4) ^ 2 * fieldMulMomentEnergy A ℰ 4)) * (μ ^ 4 * ν ^ 4) :=
      mul_le_mul_of_nonneg_right ((mul_le_mul hKLO hE12 (mul_nonneg (pow_nonneg hE1 2) hE2)
        (mul_nonneg (mul_nonneg hK₀.le (pow_nonneg hL0 19))
          (pow_nonneg (Nat.cast_nonneg _) 8))).trans_eq' (by ring))
        (mul_nonneg (pow_nonneg (zero_le_one.trans h1μ) 4) (pow_nonneg (zero_le_one.trans h1ν) 4))
    calc (#A : ℝ) ^ 24 * (fieldMulMomentEnergy B B (4 / 3)) ^ 3
        ≤ 2 ^ 24 * ((#A_u : ℝ) ^ 24 * (mulMomentEnergy B_u B_u (4 / 3)) ^ 3) := by
          rw [hEB_eq]; exact (mul_le_mul_of_nonneg_right hA24
            (pow_nonneg (mulMomentEnergy_nonneg _ _ _) 3)).trans_eq (by ring)
      _ ≤ 2 ^ 24 * (rssBaseConst * (logFactor #A_u) ^ 19 * (#(rssOpSet useDiv A_u A_u) : ℝ) ^ 8 *
            (mulMomentEnergy A_u A_u 4) ^ 2 * mulMomentEnergy A_u ℰ_u 4 * μ ^ 4 * ν ^ 4) :=
          mul_le_mul_of_nonneg_left hineq (by positivity)
      _ ≤ _ :=
          (mul_le_mul_of_nonneg_left (h3.trans_eq' (by ring)) (by positivity)).trans_eq (by ring)
  · have hE0 : fieldMulMomentEnergy A A (4 / 3) = 0 := by
      rw [fieldMulMomentEnergy_def, fieldDivSet_def, not_nonempty_iff_eq_empty.mp hAer, div_empty,
        sum_empty]
    refine ⟨A, Subset.rfl, ∅, empty_subset _, ∅, empty_subset _, 1, 1,
      notMem_empty _, notMem_empty _, fun h ↦ absurd h hAer,
      by linarith [Nat.cast_nonneg (α := ℝ) #A], le_rfl,
      fun ⟨a, ha⟩ h0 ↦ absurd ⟨a, mem_erase.mpr ⟨fun h ↦ h0 (h ▸ ha), ha⟩⟩ hAer,
      fun _ hf ↦ absurd hf (notMem_empty _),
      by rw [card_empty, Nat.cast_zero, zero_mul]; exact fieldMulMomentEnergy_nonneg _ _ _,
      le_rfl, fun h ↦ absurd h hAer, fun _ he ↦ absurd he (notMem_empty _),
      by rw [card_empty, Nat.cast_zero, zero_mul]; exact fieldMulMomentEnergy_nonneg _ _ _, ?_⟩
    rw [hE0, zero_pow (by positivity), mul_zero]
    have hE4 := fieldMulMomentEnergy_nonneg A ∅ 4
    have hL19 := pow_nonneg (logFactor_pos #A).le 19; positivity

/-- **Proposition 2 (``, product-set form over fields)**
(`main.tex` lines 390–396), with a uniform absolute constant `K > 0`. -/
theorem exists_subset_rss_field_mul.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ (F : Type u) [Field F] [DecidableEq F] (A : Finset F),
      ∃ B ⊆ A, ∃ ℱ ⊆ fieldDivSet B B, ∃ ℰ ⊆ fieldDivSet A ℱ, ∃ ν μ : ℝ,
        (0 : F) ∉ ℱ ∧ (0 : F) ∉ ℰ ∧ ((A.erase 0).Nonempty → (0 : F) ∉ B) ∧
        (#A : ℝ) / 2 ≤ (#B : ℝ) ∧ 1 ≤ ν ∧ (B.Nonempty → (0 : F) ∉ B → ν ≤ (#B : ℝ)) ∧
        (∀ f ∈ ℱ, ν ≤ (fieldDivRep B B f : ℝ) ∧ (fieldDivRep B B f : ℝ) < 2 * ν) ∧
        (#ℱ : ℝ) * ν ^ (4 / 3 : ℝ) ≤ fieldMulMomentEnergy B B (4 / 3) ∧
        1 ≤ μ ∧ ((A.erase 0).Nonempty → ℱ.Nonempty → μ ≤ min (#A : ℝ) (#ℱ : ℝ)) ∧
        (∀ e ∈ ℰ, μ ≤ (fieldDivRep A ℱ e : ℝ) ∧ (fieldDivRep A ℱ e : ℝ) < 2 * μ) ∧
        (#ℰ : ℝ) * μ ^ 2 ≤ fieldMulMomentEnergy A ℱ 2 ∧
        (#A : ℝ) ^ 24 * (fieldMulMomentEnergy B B (4 / 3)) ^ 3 ≤
          K * (logFactor #A) ^ 19 * (#(A * A) : ℝ) ^ 8 *
            (fieldMulMomentEnergy A A 4) ^ 2 * fieldMulMomentEnergy A ℰ 4 * μ ^ 4 * ν ^ 4 :=
  ⟨2 ^ 24 * rssBaseConst, by have := rssBaseConst_pos; positivity,
    fun _ _ _ A ↦ by simpa using rss_field_lift_core false A⟩

/-- **Proposition 2 (ratio-set variant over fields)** (`main.tex` line 389), replacing `|AA|^8`
with `|fieldDivSet A A|^8`, with a uniform absolute constant `K > 0`. -/
theorem exists_subset_rss_field_div.{u} :
    ∃ K : ℝ, 0 < K ∧ ∀ (F : Type u) [Field F] [DecidableEq F] (A : Finset F),
      ∃ B ⊆ A, ∃ ℱ ⊆ fieldDivSet B B, ∃ ℰ ⊆ fieldDivSet A ℱ, ∃ ν μ : ℝ,
        (0 : F) ∉ ℱ ∧ (0 : F) ∉ ℰ ∧ ((A.erase 0).Nonempty → (0 : F) ∉ B) ∧
        (#A : ℝ) / 2 ≤ (#B : ℝ) ∧ 1 ≤ ν ∧ (B.Nonempty → (0 : F) ∉ B → ν ≤ (#B : ℝ)) ∧
        (∀ f ∈ ℱ, ν ≤ (fieldDivRep B B f : ℝ) ∧ (fieldDivRep B B f : ℝ) < 2 * ν) ∧
        (#ℱ : ℝ) * ν ^ (4 / 3 : ℝ) ≤ fieldMulMomentEnergy B B (4 / 3) ∧
        1 ≤ μ ∧ ((A.erase 0).Nonempty → ℱ.Nonempty → μ ≤ min (#A : ℝ) (#ℱ : ℝ)) ∧
        (∀ e ∈ ℰ, μ ≤ (fieldDivRep A ℱ e : ℝ) ∧ (fieldDivRep A ℱ e : ℝ) < 2 * μ) ∧
        (#ℰ : ℝ) * μ ^ 2 ≤ fieldMulMomentEnergy A ℱ 2 ∧
        (#A : ℝ) ^ 24 * (fieldMulMomentEnergy B B (4 / 3)) ^ 3 ≤
          K * (logFactor #A) ^ 19 * (#(fieldDivSet A A) : ℝ) ^ 8 *
            (fieldMulMomentEnergy A A 4) ^ 2 * fieldMulMomentEnergy A ℰ 4 * μ ^ 4 * ν ^ 4 :=
  ⟨2 ^ 24 * rssBaseConst, by have := rssBaseConst_pos; positivity,
    fun _ _ _ A ↦ by simpa using rss_field_lift_core true A⟩

/-- Non-vacuity witness for Propositions 1 and 2 on `{1, 2, 3} ⊆ ZMod 5`. -/
theorem witness_rss_zmod5 :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    ∃ (A : Finset (ZMod 5)), 2 ≤ #A ∧ 0 < addMomentEnergy A A (4 / 3) ∧
      0 < fieldMulMomentEnergy A A (4 / 3) := by
  intro _
  let A : Finset (ZMod 5) := {1, 2, 3}
  have hAne : A.Nonempty := ⟨1, by simp [A]⟩
  have h0A : (0 : ZMod 5) ∉ A := by decide
  refine ⟨A, by decide, addMomentEnergy_pos hAne hAne _, ?_⟩
  rw [fieldMulMomentEnergy_eq_mulMomentEnergy_toUnitsFinset h0A]
  have hAu : (toUnitsFinset A).Nonempty := by
    rw [← card_pos, card_toUnitsFinset_of_zero_notMem h0A]; exact hAne.card_pos
  exact mulMomentEnergy_pos hAu hAu _

end PublicPropositions

end Papers.arxiv_2103_08252
