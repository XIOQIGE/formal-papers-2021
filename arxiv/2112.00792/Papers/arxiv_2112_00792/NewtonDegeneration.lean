module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.Border
public import Mathlib.RingTheory.MvPolynomial.MonomialOrder

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Monomial Orders, Robbiano Weight Theorem, and Newton Polytope Degeneration

This module formalizes Section 2.7 of Andrews and Forbes (arXiv:2112.00792).
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial
open scoped LaurentSeries LaurentPolynomial MonomialOrder

/-! ### Section 2.7: Monomial Orders and Newton Polytope Degeneration -/

section MonomialOrders

variable {R : Type*} [CommRing R]

/-- **Lemma (`lem:LM commutes`)**: Over a domain, the leading monomial of a product of nonzero
polynomials is the product (sum of exponents) of their leading monomials. -/
theorem leadingMonomial_mul {σ : Type*} [IsDomain R] (m : MonomialOrder σ)
    {f g : MvPolynomial σ R} (hf : f ≠ 0) (hg : g ≠ 0) :
    m.degree (f * g) = m.degree f + m.degree g :=
  m.degree_mul hf hg

/-- A monomial order `m` on `Fin n` is specified by a sequence of real weight vectors
`u : Fin s → Fin n → ℝ` if `a ≺[m] b` holds iff at the first index `j` where the inner products
differ, `⟨a, u j⟩ < ⟨b, u j⟩`. -/
@[expose] def SpecifiedByRealWeights {n s : ℕ} (m : MonomialOrder (Fin n))
    (u : Fin s → Fin n → ℝ) : Prop :=
  ∀ a b : Fin n →₀ ℕ, a ≺[m] b ↔
    ∃ j : Fin s,
      (∀ i : Fin s, i < j → ∑ k : Fin n, (a k : ℝ) * u i k = ∑ k : Fin n, (b k : ℝ) * u i k) ∧
      ∑ k : Fin n, (a k : ℝ) * u j k < ∑ k : Fin n, (b k : ℝ) * u j k

/-- A monomial order `m` on `Fin n` is specified by a sequence of natural-number weight vectors
`u : Fin s → Fin n → ℕ`. -/
@[expose] def SpecifiedByNatWeights {n s : ℕ} (m : MonomialOrder (Fin n))
    (u : Fin s → Fin n → ℕ) : Prop :=
  ∀ a b : Fin n →₀ ℕ, a ≺[m] b ↔
    ∃ j : Fin s,
      (∀ i : Fin s, i < j → ∑ k : Fin n, a k * u i k = ∑ k : Fin n, b k * u i k) ∧
      ∑ k : Fin n, a k * u j k < ∑ k : Fin n, b k * u j k

/-- **Fact (Section 2.7)**: The lexicographic monomial order on `Fin n` is specified by the
standard basis integral weight vectors `e_0, ..., e_{n-1} ∈ ℕ^n`. -/
theorem lex_specifiedByNatWeights (n : ℕ) :
    SpecifiedByNatWeights (MonomialOrder.lex : MonomialOrder (Fin n))
      (fun i k => if i = k then 1 else 0) := by
  intro a b
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [MonomialOrder.lex_lt_iff]
  rfl

/-! #### Robbiano's Theorem (`thm:weight order`) -/

section Robbiano

private lemma exists_order_hom_real {V : Type*} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (hpos : 0 < Module.finrank ℚ V)
    (lt : V → V → Prop)
    (h_irrefl : ∀ x, ¬ lt x x)
    (h_trans : ∀ x y z, lt x y → lt y z → lt x z)
    (h_total : ∀ x y, lt x y ∨ x = y ∨ lt y x)
    (h_add : ∀ x y z, lt x y → lt (x + z) (y + z))
    (h_smul : ∀ (q : ℚ), 0 < q → ∀ x y, lt x y → lt (q • x) (q • y)) :
    ∃ φ : V →ₗ[ℚ] ℝ, (∀ x, lt 0 x → 0 ≤ φ x) ∧ (∃ e : V, φ e ≠ 0) := by
  classical
  let le (x y : V) : Prop := lt x y ∨ x = y
  have hle_refl : ∀ x, le x x := fun _ => Or.inr rfl
  have hle_trans : ∀ x y z, le x y → le y z → le x z := by
    intro x y z h1 h2
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact Or.inl (h_trans x y z h1 h2)
      · exact Or.inl h1
    · exact h2
  have hle_add : ∀ x y z, le x y → le (x + z) (y + z) := by
    intro x y z h
    rcases h with h | rfl
    · exact Or.inl (h_add x y z h)
    · exact Or.inr rfl
  have hle_add_le : ∀ a b c d, le a b → le c d → le (a + c) (b + d) := by
    intro a b c d h1 h2
    refine hle_trans _ (b + c) _ (hle_add a b c h1) ?_
    rw [add_comm b c, add_comm b d]
    exact hle_add c d b h2
  have hlt_neg : ∀ x y, lt x y → lt (-y) (-x) := by
    intro x y h
    have := h_add x y (-x - y) h
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using this
  have hle_smul : ∀ (q : ℚ), 0 ≤ q → ∀ x y, le x y → le (q • x) (q • y) := by
    intro q hq x y h
    rcases hq.eq_or_lt with rfl | hq'
    · simp [hle_refl]
    · rcases h with h | rfl
      · exact Or.inl (h_smul q hq' x y h)
      · exact Or.inr rfl
  have hlt_asymm : ∀ x y, lt x y → ¬ lt y x := fun x y h1 h2 => h_irrefl x (h_trans x y x h1 h2)
  have hlt_ne : ∀ x y, lt x y → x ≠ y := fun x y h heq => h_irrefl x (heq ▸ h)
  -- Pick a finite basis of `V`, orient each basis vector to be `> 0`, and let `e` be their sum.
  let b := Module.finBasis ℚ V
  let d := Module.finrank ℚ V
  have hd : 0 < d := hpos
  let bpos : Fin d → V := fun i => if lt 0 (b i) then b i else -b i
  have hbpos_lt : ∀ i, lt 0 (bpos i) := by
    intro i
    dsimp only [bpos]
    split_ifs with h
    · exact h
    · rcases h_total 0 (b i) with h1 | h1 | h1
      · exact absurd h1 h
      · exact absurd h1.symm (b.ne_zero i)
      · simpa using hlt_neg (b i) 0 h1
  let e : V := ∑ i : Fin d, bpos i
  have he_pos : lt 0 e := by
    have hsum_pos : ∀ (s : Finset (Fin d)), s.Nonempty → lt 0 (∑ i ∈ s, bpos i) := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp at hs
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        rcases s.eq_empty_or_nonempty with rfl | hne
        · simpa using hbpos_lt a
        · have h1 := hbpos_lt a
          have h2 := ih hne
          have h3 := h_add 0 (bpos a) (∑ i ∈ s, bpos i) h1
          rw [zero_add] at h3
          have h4 := h_trans 0 (∑ i ∈ s, bpos i) (bpos a + ∑ i ∈ s, bpos i) h2 h3
          simpa [add_comm] using h4
    exact hsum_pos Finset.univ ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hbpos_le_e : ∀ i : Fin d, le (bpos i) e := by
    intro i
    have hpart : le 0 (∑ j ∈ Finset.univ.erase i, bpos j) := by
      have hnn : ∀ s : Finset (Fin d), le 0 (∑ j ∈ s, bpos j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [hle_refl]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          simpa using hle_add_le 0 (bpos a) 0 (∑ j ∈ s, bpos j) (Or.inl (hbpos_lt a)) ih
      exact hnn _
    have hadd := hle_add 0 _ (bpos i) hpart
    rw [zero_add, add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hadd
    exact hadd
  -- Every `x ∈ V` is bounded above and below by rational multiples of `e`.
  have hbound : ∀ x : V, ∃ M : ℚ, 0 ≤ M ∧ le (-(M • e)) x ∧ le x (M • e) := by
    intro x
    let c : Fin d → ℚ := fun i =>
      if lt 0 (b i) then b.repr x i else -b.repr x i
    have hx : x = ∑ i : Fin d, c i • bpos i := by
      conv_lhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [c, bpos]
      split_ifs <;> simp
    refine ⟨∑ i : Fin d, |c i|, Finset.sum_nonneg fun i _ => abs_nonneg _, ?_, ?_⟩
    · rw [hx, Finset.sum_smul, ← Finset.sum_neg_distrib]
      have hterm : ∀ i : Fin d, le (-(|c i| • e)) (c i • bpos i) := by
        intro i
        have h1 : le (-(|c i| • e)) (-(|c i| • bpos i)) := by
          have := hle_smul |c i| (abs_nonneg _) (bpos i) e (hbpos_le_e i)
          rcases this with h | h
          · exact Or.inl (hlt_neg _ _ h)
          · exact Or.inr (congrArg Neg.neg h.symm)
        have h2 : le (-(|c i| • bpos i)) (c i • bpos i) := by
          have hc : 0 ≤ c i + |c i| := by linarith [neg_abs_le (c i)]
          have h3 := hle_smul (c i + |c i|) hc 0 (bpos i) (Or.inl (hbpos_lt i))
          rw [smul_zero, add_smul] at h3
          have h4 := hle_add _ _ (-(|c i| • bpos i)) h3
          simpa [add_assoc] using h4
        exact hle_trans _ _ _ h1 h2
      have hsum : ∀ s : Finset (Fin d),
          le (∑ i ∈ s, -(|c i| • e)) (∑ i ∈ s, c i • bpos i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [hle_refl]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact hle_add_le _ _ _ _ (hterm a) ih
      exact hsum Finset.univ
    · rw [hx, Finset.sum_smul]
      have hterm : ∀ i : Fin d, le (c i • bpos i) (|c i| • e) := by
        intro i
        have h1 : le (c i • bpos i) (|c i| • bpos i) := by
          have hc : 0 ≤ |c i| - c i := sub_nonneg.2 (le_abs_self _)
          have h3 := hle_smul (|c i| - c i) hc 0 (bpos i) (Or.inl (hbpos_lt i))
          rw [smul_zero, sub_smul] at h3
          have h4 := hle_add _ _ (c i • bpos i) h3
          simpa using h4
        exact hle_trans _ _ _ h1 (hle_smul |c i| (abs_nonneg _) (bpos i) e (hbpos_le_e i))
      have hsum : ∀ s : Finset (Fin d),
          le (∑ i ∈ s, c i • bpos i) (∑ i ∈ s, |c i| • e) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [hle_refl]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact hle_add_le _ _ _ _ (hterm a) ih
      exact hsum Finset.univ
  -- Define `φ(x) = sSup { (q : ℝ) | le (q • e) x }`.
  let S (x : V) : Set ℝ := { r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ le (q • e) x }
  have hS_ne : ∀ x : V, (S x).Nonempty := by
    intro x
    obtain ⟨M, _, hlo, _⟩ := hbound x
    exact ⟨(-M : ℚ), -M, rfl, by simpa using hlo⟩
  have hq_le_of_smul : ∀ (q r : ℚ), le (q • e) (r • e) → q ≤ r := by
    intro q r h
    by_contra hlt
    push Not at hlt
    have h1 := h_smul (q - r) (sub_pos.2 hlt) 0 e he_pos
    rw [smul_zero, sub_smul] at h1
    have h2 := h_add _ _ (r • e) h1
    rw [zero_add, sub_add_cancel] at h2
    rcases h with h | h
    · exact hlt_asymm _ _ h2 h
    · exact hlt_ne _ _ h2 h.symm
  have hS_bdd : ∀ x : V, BddAbove (S x) := by
    intro x
    obtain ⟨M, _, _, hhi⟩ := hbound x
    refine ⟨(M : ℝ), ?_⟩
    rintro _ ⟨q, rfl, hq⟩
    exact_mod_cast hq_le_of_smul q M (hle_trans _ _ _ hq hhi)
  let φfun (x : V) : ℝ := sSup (S x)
  have hle_φ_of_le : ∀ (q : ℚ) (x : V), le (q • e) x → (q : ℝ) ≤ φfun x :=
    fun q x hq => le_csSup (hS_bdd x) ⟨q, rfl, hq⟩
  have hφ_le_of_le : ∀ (q : ℚ) (x : V), le x (q • e) → φfun x ≤ (q : ℝ) := by
    intro q x hq
    refine csSup_le (hS_ne x) ?_
    rintro _ ⟨r, rfl, hr⟩
    exact_mod_cast hq_le_of_smul r q (hle_trans _ _ _ hr hq)
  have hφ_add : ∀ x y : V, φfun (x + y) = φfun x + φfun y := by
    intro x y
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show φfun x < φfun x + ε / 2 by linarith)
      obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show φfun y < φfun y + ε / 2 by linarith)
      have hle_x : le x (qx • e) := by
        rcases h_total x (qx • e) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hle_φ_of_le qx x (Or.inl h)) (not_le.2 hqx1)
      have hle_y : le y (qy • e) := by
        rcases h_total y (qy • e) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hle_φ_of_le qy y (Or.inl h)) (not_le.2 hqy1)
      have hle_xy : le (x + y) ((qx + qy) • e) := by
        rw [add_smul]; exact hle_add_le _ _ _ _ hle_x hle_y
      have h := hφ_le_of_le (qx + qy) (x + y) hle_xy
      push_cast at h; linarith
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨qx, hqx1, hqx2⟩ := exists_rat_btwn (show φfun x - ε / 2 < φfun x by linarith)
      obtain ⟨qy, hqy1, hqy2⟩ := exists_rat_btwn (show φfun y - ε / 2 < φfun y by linarith)
      have hle_x : le (qx • e) x := by
        rcases h_total (qx • e) x with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hφ_le_of_le qx x (Or.inl h)) (not_le.2 hqx2)
      have hle_y : le (qy • e) y := by
        rcases h_total (qy • e) y with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hφ_le_of_le qy y (Or.inl h)) (not_le.2 hqy2)
      have hle_xy : le ((qx + qy) • e) (x + y) := by
        rw [add_smul]; exact hle_add_le _ _ _ _ hle_x hle_y
      have h := hle_φ_of_le (qx + qy) (x + y) hle_xy
      push_cast at h; linarith
  have hφ_zero : φfun 0 = 0 := by
    have := hφ_add 0 0; rw [add_zero] at this; linarith
  have hφ_neg : ∀ x : V, φfun (-x) = -φfun x := by
    intro x
    have := hφ_add x (-x); rw [add_neg_cancel, hφ_zero] at this; linarith
  have hφ_smul_pos : ∀ (q : ℚ), 0 < q → ∀ x : V, φfun (q • x) = (q : ℝ) * φfun x := by
    intro q hq x
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
        (show φfun x < φfun x + ε / (q : ℝ) by linarith [div_pos hε hqR])
      have hrx : le x (r • e) := by
        rcases h_total x (r • e) with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hle_φ_of_le r x (Or.inl h)) (not_le.2 hr1)
      have hqrx : le (q • x) ((q * r) • e) := by
        rw [mul_smul]; exact hle_smul q hq.le _ _ hrx
      have h := hφ_le_of_le (q * r) (q • x) hqrx
      push_cast at h
      have hmul : (q : ℝ) * (r : ℝ) < (q : ℝ) * (φfun x + ε / (q : ℝ)) :=
        mul_lt_mul_of_pos_left hr2 hqR
      have : (q : ℝ) * (φfun x + ε / (q : ℝ)) = (q : ℝ) * φfun x + ε := by field_simp
      linarith
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
        (show φfun x - ε / (q : ℝ) < φfun x by linarith [div_pos hε hqR])
      have hrx : le (r • e) x := by
        rcases h_total (r • e) x with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (hφ_le_of_le r x (Or.inl h)) (not_le.2 hr2)
      have hqrx : le ((q * r) • e) (q • x) := by
        rw [mul_smul]; exact hle_smul q hq.le _ _ hrx
      have h := hle_φ_of_le (q * r) (q • x) hqrx
      push_cast at h
      have hmul : (q : ℝ) * (φfun x - ε / (q : ℝ)) < (q : ℝ) * (r : ℝ) :=
        mul_lt_mul_of_pos_left hr1 hqR
      have : (q : ℝ) * (φfun x - ε / (q : ℝ)) = (q : ℝ) * φfun x - ε := by field_simp
      linarith
  have hφ_smul : ∀ (q : ℚ) (x : V), φfun (q • x) = q • φfun x := by
    intro q x
    rw [Rat.smul_def]
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · have h1 := hφ_smul_pos (-q) (neg_pos.2 hq) x
      rw [neg_smul, hφ_neg] at h1
      push_cast at h1; linarith
    · simp [hφ_zero]
    · exact hφ_smul_pos q hq x
  refine ⟨⟨⟨φfun, hφ_add⟩, hφ_smul⟩, ?_, ⟨e, ?_⟩⟩
  · intro x hx
    have := hle_φ_of_le 0 x (by simpa using Or.inl hx)
    simpa using this
  · have h1 := hle_φ_of_le 1 e (by simp [hle_refl])
    have h2 : (1 : ℝ) ≤ φfun e := by simpa using h1
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one h2)

/-- **Theorem 2.22 (`thm:weight order`, Robbiano 1985/1986)**:
Every monomial order `m` on `Fin n` is specified by a sequence of `s ≤ n` real weight vectors
`u : Fin s → Fin n → ℝ`. -/
theorem robbiano_weight_order {n : ℕ} (m : MonomialOrder (Fin n)) :
    ∃ (s : ℕ), s ≤ n ∧ ∃ (u : Fin s → Fin n → ℝ), SpecifiedByRealWeights m u := by
  classical
  -- Extend `m` to a strict linear order on `Fin n → ℚ` via clearing denominators and splitting
  -- into positive/negative parts.
  let posPart (v : Fin n → ℚ) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun k =>
      if 0 ≤ v k then (v k).num.toNat * (∏ j : Fin n, (v j).den) / (v k).den else 0
  let negPart (v : Fin n → ℚ) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun k =>
      if v k < 0 then (-(v k).num).toNat * (∏ j : Fin n, (v j).den) / (v k).den else 0
  let denom (v : Fin n → ℚ) : ℕ := ∏ j : Fin n, (v j).den
  have hdenom_pos : ∀ v, 0 < denom v := fun v => Finset.prod_pos fun j _ => (v j).pos
  have hparts_eq : ∀ (v : Fin n → ℚ) (k : Fin n),
      ((posPart v k : ℚ) - (negPart v k : ℚ)) = (denom v : ℚ) * v k := by
    intro v k
    have hdvd : (v k).den ∣ denom v := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    obtain ⟨c, hc⟩ := hdvd
    have hden_ne : ((v k).den : ℚ) ≠ 0 := by exact_mod_cast (v k).pos.ne'
    have hden_mul : ((v k).den : ℚ) * v k = ((v k).num : ℚ) := by
      rw [mul_comm]; exact ((div_eq_iff hden_ne).1 (Rat.num_div_den (v k))).symm
    change (((if 0 ≤ v k then (v k).num.toNat * denom v / (v k).den else 0 : ℕ) : ℚ) -
      ((if v k < 0 then (-(v k).num).toNat * denom v / (v k).den else 0 : ℕ) : ℚ)) =
      (denom v : ℚ) * v k
    split_ifs with h1 h2
    · linarith
    · rw [Nat.cast_zero, sub_zero, hc, mul_left_comm, Nat.mul_div_cancel_left _ (v k).pos]
      have hnum0 : 0 ≤ (v k).num := Rat.num_nonneg.2 h1
      have hnum : ((v k).num.toNat : ℚ) = ((v k).num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hnum0
      push_cast [hnum]
      linear_combination -(c : ℚ) * hden_mul
    · rw [Nat.cast_zero, zero_sub, hc, mul_left_comm, Nat.mul_div_cancel_left _ (v k).pos]
      have h2' : v k < 0 := lt_of_not_ge h1
      have hnum0 : 0 ≤ -(v k).num := by
        have : (v k).num < 0 := Rat.num_neg.2 h2'
        omega
      have hnum : ((-(v k).num).toNat : ℚ) = -((v k).num : ℚ) := by
        have := Int.toNat_of_nonneg hnum0
        exact_mod_cast this
      push_cast [hnum]
      linear_combination -(c : ℚ) * hden_mul
    · exfalso; linarith
  -- Compare `v, w : Fin n → ℚ` using common denominator `D = denom v * denom w`.
  let qlt (v w : Fin n → ℚ) : Prop :=
    denom w • posPart v + denom v • negPart w ≺[m] denom v • posPart w + denom w • negPart v
  -- Key characterization: for any positive integer `D` and `a, b : Fin n →₀ ℕ` with
  -- `a k - b k = D * (w k - v k)`, `qlt v w ↔ b ≺[m] a`!
  have hqlt_iff : ∀ (v w : Fin n → ℚ) (D : ℕ), 0 < D → ∀ (a b : Fin n →₀ ℕ),
      (∀ k, (a k : ℚ) - (b k : ℚ) = (D : ℚ) * (w k - v k)) →
      (qlt v w ↔ b ≺[m] a) := by
    intro v w D hD a b hab
    have hE : 0 < denom v * denom w := Nat.mul_pos (hdenom_pos v) (hdenom_pos w)
    -- Multiply `qlt` by `D` and `(b ≺ a)` by `denom v * denom w` using `nsmul` compatibility.
    have hsmul_lt : ∀ (c : ℕ), 0 < c → ∀ (p q : Fin n →₀ ℕ), p ≺[m] q ↔ c • p ≺[m] c • q := by
      intro c hc p q
      constructor
      · intro h
        rw [map_nsmul, map_nsmul]
        exact nsmul_lt_nsmul_right hc.ne' h
      · intro h
        by_contra hnot
        rcases lt_trichotomy (m.toSyn p) (m.toSyn q) with h1 | h1 | h1
        · exact hnot h1
        · rw [map_nsmul, map_nsmul, h1] at h; exact lt_irrefl _ h
        · rw [map_nsmul, map_nsmul] at h
          exact lt_asymm h (nsmul_lt_nsmul_right hc.ne' h1)
    have heq : D • (denom w • posPart v + denom v • negPart w) + (denom v * denom w) • a =
        D • (denom v • posPart w + denom w • negPart v) + (denom v * denom w) • b := by
      ext k
      have h1 := hparts_eq v k
      have h2 := hparts_eq w k
      have h3 := hab k
      suffices hQ : ((D • (denom w • posPart v + denom v • negPart w) +
          (denom v * denom w) • a) k : ℚ) =
          ((D • (denom v • posPart w + denom w • negPart v) +
          (denom v * denom w) • b) k : ℚ) by exact_mod_cast hQ
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul]
      linear_combination (D : ℚ) * (denom w : ℚ) * h1 -
        (D : ℚ) * (denom v : ℚ) * h2 + (denom v : ℚ) * (denom w : ℚ) * h3
    rw [show qlt v w ↔ D • (denom w • posPart v + denom v • negPart w) ≺[m]
        D • (denom v • posPart w + denom w • negPart v) from hsmul_lt D hD _ _]
    rw [hsmul_lt (denom v * denom w) hE b a]
    have hiff : ∀ x y z t : Fin n →₀ ℕ, x + t = y + z → (x ≺[m] y ↔ z ≺[m] t) := by
      intro x y z t hxyzt
      have hsyn : m.toSyn x + m.toSyn t = m.toSyn y + m.toSyn z := by
        rw [← map_add, ← map_add, hxyzt]
      constructor <;> intro h
      · by_contra hle
        have h' : m.toSyn t ≤ m.toSyn z := not_lt.1 hle
        have hlt := add_lt_add_of_lt_of_le h h'
        rw [hsyn] at hlt
        exact lt_irrefl _ hlt
      · by_contra hle
        have h' : m.toSyn y ≤ m.toSyn x := not_lt.1 hle
        have hlt := add_lt_add_of_le_of_lt h' h
        rw [← hsyn] at hlt
        exact lt_irrefl _ hlt
    exact hiff _ _ _ _ heq
  -- Verify `qlt` is a strict linear ordered `ℚ`-vector space order on `Fin n → ℚ`.
  have hq_irrefl : ∀ x, ¬ qlt x x := fun x h => lt_irrefl _ h
  have hq_trans : ∀ x y z, qlt x y → qlt y z → qlt x z := by
    intro x y z hxy hyz
    let D := denom x * denom y * denom z
    have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (hdenom_pos x) (hdenom_pos y)) (hdenom_pos z)
    have h1 := (hqlt_iff x y D hD
      ((denom x * denom z) • posPart y + (denom y * denom z) • negPart x)
      ((denom y * denom z) • posPart x + (denom x * denom z) • negPart y)
      (fun k => by
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
          D]
        linear_combination (denom x : ℚ) * (denom z : ℚ) * hparts_eq y k -
          (denom y : ℚ) * (denom z : ℚ) * hparts_eq x k)).1 hxy
    have h2 := (hqlt_iff y z D hD
      ((denom x * denom y) • posPart z + (denom x * denom z) • negPart y)
      ((denom x * denom z) • posPart y + (denom x * denom y) • negPart z)
      (fun k => by
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
          D]
        linear_combination (denom x : ℚ) * (denom y : ℚ) * hparts_eq z k -
          (denom x : ℚ) * (denom z : ℚ) * hparts_eq y k)).1 hyz
    have h3 : ((denom y * denom z) • posPart x + (denom x * denom z) • negPart y) +
        ((denom x * denom z) • posPart y + (denom x * denom y) • negPart z) ≺[m]
        ((denom x * denom z) • posPart y + (denom y * denom z) • negPart x) +
        ((denom x * denom y) • posPart z + (denom x * denom z) • negPart y) := by
      calc m.toSyn (((denom y * denom z) • posPart x + (denom x * denom z) • negPart y) +
            ((denom x * denom z) • posPart y + (denom x * denom y) • negPart z))
          = m.toSyn ((denom y * denom z) • posPart x + (denom x * denom z) • negPart y) +
            m.toSyn ((denom x * denom z) • posPart y + (denom x * denom y) • negPart z) :=
              map_add m.toSyn _ _
        _ < m.toSyn ((denom x * denom z) • posPart y + (denom y * denom z) • negPart x) +
            m.toSyn ((denom x * denom y) • posPart z + (denom x * denom z) • negPart y) :=
              add_lt_add h1 h2
        _ = m.toSyn (((denom x * denom z) • posPart y + (denom y * denom z) • negPart x) +
            ((denom x * denom y) • posPart z + (denom x * denom z) • negPart y)) :=
              (map_add m.toSyn _ _).symm
    refine (hqlt_iff x z D hD
      ((denom x * denom y) • posPart z + (denom y * denom z) • negPart x)
      ((denom y * denom z) • posPart x + (denom x * denom y) • negPart z)
      (fun k => by
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
          D]
        linear_combination (denom x : ℚ) * (denom y : ℚ) * hparts_eq z k -
          (denom y : ℚ) * (denom z : ℚ) * hparts_eq x k)).2 ?_
    have hsyn : m.toSyn ((denom y * denom z) • posPart x + (denom x * denom y) • negPart z) +
        m.toSyn ((denom x * denom z) • posPart y + (denom x * denom z) • negPart y) <
        m.toSyn ((denom x * denom y) • posPart z + (denom y * denom z) • negPart x) +
        m.toSyn ((denom x * denom z) • posPart y + (denom x * denom z) • negPart y) := by
      rw [← map_add, ← map_add]
      convert h3 using 2 <;> ext k <;> simp <;> ring
    exact lt_of_add_lt_add_right hsyn
  have hq_total : ∀ x y, qlt x y ∨ x = y ∨ qlt y x := by
    intro x y
    rcases lt_trichotomy
      (m.toSyn (denom y • posPart x + denom x • negPart y))
      (m.toSyn (denom x • posPart y + denom y • negPart x)) with h | h | h
    · exact Or.inl h
    · right; left
      have heq := m.toSyn.injective h
      funext k
      have hk := congrArg (fun f : Fin n →₀ ℕ => (f k : ℚ)) heq
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add,
        Nat.cast_mul] at hk
      have hdiff : (denom x : ℚ) * (denom y : ℚ) * (x k - y k) = 0 := by
        linear_combination (denom y : ℚ) * (hparts_eq x k).symm -
          (denom x : ℚ) * (hparts_eq y k).symm + hk
      have hne : (denom x : ℚ) * (denom y : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (hdenom_pos x) (hdenom_pos y)).ne'
      linarith [(mul_eq_zero.1 hdiff).resolve_left hne]
    · exact Or.inr (Or.inr h)
  have hq_add : ∀ x y z, qlt x y → qlt (x + z) (y + z) := by
    intro x y z hxy
    refine (hqlt_iff (x + z) (y + z) (denom x * denom y)
      (Nat.mul_pos (hdenom_pos x) (hdenom_pos y))
      (denom x • posPart y + denom y • negPart x)
      (denom y • posPart x + denom x • negPart y) (fun k => by
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
          Pi.add_apply]
        linear_combination (denom x : ℚ) * hparts_eq y k - (denom y : ℚ) * hparts_eq x k)).2 hxy
  have hq_smul : ∀ (q : ℚ), 0 < q → ∀ x y, qlt x y → qlt (q • x) (q • y) := by
    intro q hq x y hxy
    have hnum : 0 < q.num.toNat := by
      have : 0 < q.num := Rat.num_pos.2 hq; omega
    have hqeq : (q.num.toNat : ℚ) = (q.den : ℚ) * q := by
      have h1 : (q.num.toNat : ℚ) = (q.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.2 hq).le
      rw [h1, mul_comm]
      exact (div_eq_iff (by exact_mod_cast q.pos.ne')).1 (Rat.num_div_den q)
    have hsmul_lt : ∀ (p r : Fin n →₀ ℕ), p ≺[m] r → q.num.toNat • p ≺[m] q.num.toNat • r := by
      intro p r h; rw [map_nsmul, map_nsmul]; exact nsmul_lt_nsmul_right hnum.ne' h
    refine (hqlt_iff (q • x) (q • y) (q.den * denom x * denom y)
      (Nat.mul_pos (Nat.mul_pos q.pos (hdenom_pos x)) (hdenom_pos y))
      (q.num.toNat • (denom x • posPart y + denom y • negPart x))
      (q.num.toNat • (denom y • posPart x + denom x • negPart y)) (fun k => by
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_mul,
          Pi.smul_apply]
        have hx := hparts_eq x k
        have hy := hparts_eq y k
        linear_combination (q.num.toNat : ℚ) * (denom x : ℚ) * hy -
          (q.num.toNat : ℚ) * (denom y : ℚ) * hx +
          (denom x : ℚ) * (denom y : ℚ) * (y k - x k) * hqeq)).2 (hsmul_lt _ _ hxy)
  -- Induct on subspaces `W : Submodule ℚ (Fin n → ℚ)` to build weight vectors.
  have hind : ∀ (d : ℕ) (W : Submodule ℚ (Fin n → ℚ)), Module.finrank ℚ W ≤ d →
      ∃ (s : ℕ), s ≤ d ∧ ∃ (u : Fin s → Fin n → ℝ),
        ∀ v ∈ W, qlt 0 v ↔
          ∃ j : Fin s,
            (∀ i : Fin s, i < j → ∑ k : Fin n, (v k : ℝ) * u i k = 0) ∧
            0 < ∑ k : Fin n, (v k : ℝ) * u j k := by
    intro d
    induction d with
    | zero =>
      intro W hW
      have hbot : W = ⊥ := Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hW)
      refine ⟨0, le_rfl, Fin.elim0, fun v hv => ?_⟩
      subst hbot
      rw [(Submodule.mem_bot ℚ).1 hv]
      simp [hq_irrefl]
    | succ d ih =>
      intro W hW
      by_cases h0 : Module.finrank ℚ W = 0
      · obtain ⟨s, hs, u, hu⟩ := ih W (by omega)
        exact ⟨s, by omega, u, hu⟩
      · have hpos : 0 < Module.finrank ℚ W := Nat.pos_of_ne_zero h0
        obtain ⟨φ, hφ_nonneg, e, he⟩ := exists_order_hom_real hpos
          (fun x y : W => qlt x.1 y.1)
          (fun x => hq_irrefl x.1)
          (fun x y z => hq_trans x.1 y.1 z.1)
          (fun x y => by
            rcases hq_total x.1 y.1 with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inl (Subtype.ext h))
            · exact Or.inr (Or.inr h))
          (fun x y z => hq_add x.1 y.1 z.1)
          (fun q hq x y => hq_smul q hq x.1 y.1)
        -- Extend `φ : W →ₗ[ℚ] ℝ` to `Φ : (Fin n → ℚ) →ₗ[ℚ] ℝ` using a complement of `W`.
        obtain ⟨Wcomp, hWcomp⟩ := Submodule.exists_isCompl W
        let eW : (W × Wcomp) ≃ₗ[ℚ] (Fin n → ℚ) := Submodule.prodEquivOfIsCompl W Wcomp hWcomp
        let Φ : (Fin n → ℚ) →ₗ[ℚ] ℝ := φ.comp ((LinearMap.fst ℚ W Wcomp).comp eW.symm.toLinearMap)
        have hΦ : ∀ x : W, Φ x.1 = φ x := by
          intro x
          have hpair : eW.symm x.1 = (x, 0) :=
            eW.injective (by
              rw [LinearEquiv.apply_symm_apply]
              change (x : Fin n → ℚ) = (x : Fin n → ℚ) + (0 : Fin n → ℚ)
              simp)
          simp [Φ, hpair]
        let u₀ : Fin n → ℝ := fun k => Φ (Pi.single k 1)
        have hΦ_eq : ∀ v : Fin n → ℚ, Φ v = ∑ k : Fin n, (v k : ℝ) * u₀ k := by
          intro v
          have hexp : v = ∑ k : Fin n, v k • Pi.single k (1 : ℚ) := by
            ext j; simp [Pi.single_apply]
          conv_lhs => rw [hexp]
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, Rat.smul_def]
        -- Restrict to `W' = W ⊓ ker Φ`, which has strictly smaller finrank.
        let W' : Submodule ℚ (Fin n → ℚ) := W ⊓ LinearMap.ker Φ
        have hW'_lt : Module.finrank ℚ W' < Module.finrank ℚ W := by
          refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => ?_)
          have heW' : e.1 ∈ W' := by rw [h]; exact e.2
          have hker : Φ e.1 = 0 := heW'.2
          rw [hΦ e] at hker
          exact he hker
        obtain ⟨s, hs, u', hu'⟩ := ih W' (by omega)
        let u : Fin (s + 1) → Fin n → ℝ := Fin.cons u₀ u'
        refine ⟨s + 1, by omega, u, fun v hv => ?_⟩
        have hφv : φ ⟨v, hv⟩ = ∑ k : Fin n, (v k : ℝ) * u₀ k := by
          rw [← hΦ ⟨v, hv⟩, hΦ_eq v]
        constructor
        · intro hlt
          have hnn : 0 ≤ ∑ k : Fin n, (v k : ℝ) * u₀ k := by
            rw [← hφv]; exact hφ_nonneg ⟨v, hv⟩ hlt
          rcases hnn.eq_or_lt with heq | hgt
          · have hvW' : v ∈ W' := ⟨hv, LinearMap.mem_ker.2 (by rw [hΦ_eq v, ← heq])⟩
            obtain ⟨j, hj1, hj2⟩ := (hu' v hvW').1 hlt
            refine ⟨j.succ, fun i hi => ?_, by simpa [u] using hj2⟩
            cases i using Fin.cases with
            | zero => simpa [u] using heq.symm
            | succ i' => exact hj1 i' (Fin.succ_lt_succ_iff.1 hi)
          · exact ⟨0, fun i hi => absurd hi (Fin.not_lt_zero i), by simpa [u] using hgt⟩
        · rintro ⟨j, hj1, hj2⟩
          cases j using Fin.cases with
          | zero =>
            simp only [u, Fin.cons_zero] at hj2
            by_contra hnot
            rcases hq_total 0 v with h1 | h1 | h1
            · exact hnot h1
            · subst h1; simp at hj2
            · have hneg : qlt 0 (-v) := by
                have := hq_add v 0 (-v) h1; simpa using this
              have hnn := hφ_nonneg ⟨-v, W.neg_mem hv⟩ hneg
              have hne : φ ⟨-v, W.neg_mem hv⟩ = -φ ⟨v, hv⟩ := by
                have := map_neg φ ⟨v, hv⟩; exact this
              rw [hne, hφv] at hnn; linarith
          | succ j' =>
            have h0 : ∑ k : Fin n, (v k : ℝ) * u₀ k = 0 := by
              simpa [u] using hj1 0 (Fin.succ_pos j')
            have hvW' : v ∈ W' := ⟨hv, LinearMap.mem_ker.2 (by rw [hΦ_eq v, h0])⟩
            exact (hu' v hvW').2 ⟨j', fun i hi => hj1 i.succ (Fin.succ_lt_succ_iff.2 hi),
              by simpa [u] using hj2⟩
  obtain ⟨s, hs, u, hu⟩ := hind n ⊤ (by simp)
  refine ⟨s, hs, u, fun a b => ?_⟩
  let v : Fin n → ℚ := fun k => (b k : ℚ) - (a k : ℚ)
  have hv_iff : a ≺[m] b ↔ qlt 0 v := by
    have h1 := hqlt_iff 0 v 1 Nat.one_pos b a (fun k => by simp [v])
    exact h1.symm
  rw [hv_iff, hu v trivial]
  constructor <;> rintro ⟨j, hj1, hj2⟩ <;> refine ⟨j, fun i hi => ?_, ?_⟩
  · have h := hj1 i hi
    simp only [v, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h
    exact h.symm
  · simp only [v, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib, sub_pos] at hj2
    exact hj2
  · have h := hj1 i hi
    simp only [v, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
    exact h.symm
  · simp only [v, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib, sub_pos]
    exact hj2

end Robbiano

/-! #### Newton Polytope Degeneration (`lem:single newton degeneration`,
`lem:multiple newton degeneration`, `lem:approximate lc`) -/

/-- Weighted inner product `⟨a, u⟩ = ∑ k, a k * u k` in `ℤ`. -/
@[expose] def intWeight {n : ℕ} (u : Fin n → ℤ) (a : Fin n →₀ ℕ) : ℤ :=
  ∑ k : Fin n, (a k : ℤ) * u k

/-- Weighted inner product `⟨a, u⟩ = ∑ k, a k * u k` in `ℝ`. -/
@[expose] def realWeight {n : ℕ} (u : Fin n → ℝ) (a : Fin n →₀ ℕ) : ℝ :=
  ∑ k : Fin n, (a k : ℝ) * u k

/-- Scale variables `x_i ↦ T^{d_i} x_i` and multiply by `T^m` in `MvPolynomial (Fin n) R[T;T⁻¹]`. -/
noncomputable def scaleVarsLaurent {n : ℕ} (m : ℤ) (d : Fin n → ℤ)
    (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R[T;T⁻¹] :=
  C (LaurentPolynomial.T m) *
    aeval (fun i : Fin n => C (LaurentPolynomial.T (d i)) * X i) f

theorem coeff_scaleVarsLaurent {n : ℕ} (m : ℤ) (d : Fin n → ℤ)
    (f : MvPolynomial (Fin n) R) (a : Fin n →₀ ℕ) :
    (scaleVarsLaurent m d f).coeff a =
      LaurentPolynomial.C (f.coeff a) * LaurentPolynomial.T (m + intWeight d a) := by
  classical
  unfold scaleVarsLaurent
  rw [coeff_C_mul]
  conv_lhs => rw [f.as_sum]
  rw [map_sum, coeff_sum]
  have hT_sum : ∀ (s : Finset (Fin n)) (g : Fin n → ℤ),
      ∏ i ∈ s, (LaurentPolynomial.T (g i) : R[T;T⁻¹]) = LaurentPolynomial.T (∑ i ∈ s, g i) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [LaurentPolynomial.T_zero]
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, LaurentPolynomial.T_add]
  have hterm : ∀ b : Fin n →₀ ℕ,
      (aeval (fun i : Fin n => C (LaurentPolynomial.T (d i)) * X i)
        (monomial b (f.coeff b))).coeff a =
      if b = a then LaurentPolynomial.C (f.coeff a) * LaurentPolynomial.T (intWeight d a)
      else 0 := by
    intro b
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hC : algebraMap R (MvPolynomial (Fin n) R[T;T⁻¹]) (f.coeff b) =
        C (LaurentPolynomial.C (f.coeff b)) := rfl
    rw [hC]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
    have hprodT : (∏ i : Fin n, LaurentPolynomial.T (d i) ^ b i : R[T;T⁻¹]) =
        LaurentPolynomial.T (intWeight d b) := by
      unfold intWeight
      rw [← hT_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [LaurentPolynomial.T_pow, mul_comm]
    have hprodX : (∏ i : Fin n, (X i : MvPolynomial (Fin n) R[T;T⁻¹]) ^ b i) =
        monomial b 1 := by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [hprodT, hprodX, C_mul_monomial, mul_one, C_mul_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · rfl
  simp only [hterm, Finset.sum_ite_eq', mem_support_iff]
  split_ifs with ha
  · rw [mul_left_comm, ← LaurentPolynomial.T_add]
  · push Not at ha; simp [ha]

private theorem coeff_C_mul_T_eq (c : R) (k i : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T k).coeff i = if i = k then c else 0 := by
  change (AddMonoidAlgebra.single (0 : ℤ) c * AddMonoidAlgebra.single k (1 : R)).coeff i = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply, eq_comm]

/-- **Lemma (`lem:single newton degeneration`, Bürgisser 2004 Example 2.2)**:
For `f ∈ R[x]` and `u ∈ ℤ^n`, if `λ` is an upper bound on `⟨a, u⟩` for `a ∈ supp(f)` (in
particular `λ = max_{a ∈ supp(f)} ⟨a, u⟩`), then
`T^λ f(T^{-u_1} x_1, ..., T^{-u_n} x_n) = ∑_{a ∈ supp(f), ⟨a, u⟩ = λ} α_a x^a + O(T)`. -/
theorem single_newton_degeneration {n : ℕ} (f : MvPolynomial (Fin n) R) (u : Fin n → ℤ)
    (lam : ℤ) (hlam : ∀ a ∈ f.support, intWeight u a ≤ lam) :
    PolyApproximates 0 (scaleVarsLaurent lam (fun i => -u i) f)
      (∑ a ∈ f.support.filter (fun a => intWeight u a = lam), monomial a (f.coeff a)) := by
  classical
  intro a i hi
  rw [coeff_scaleVarsLaurent]
  have hwt : intWeight (fun k => -u k) a = -intWeight u a := by
    simp [intWeight, Finset.sum_neg_distrib]
  rw [hwt, ← sub_eq_add_neg, coeff_C_mul_T_eq]
  -- Simplify RHS coefficient.
  have hrhs : (∑ b ∈ f.support.filter (fun b => intWeight u b = lam),
      monomial b (f.coeff b)).coeff a =
      if a ∈ f.support ∧ intWeight u a = lam then f.coeff a else 0 := by
    rw [coeff_sum]
    simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter]
  rw [hrhs]
  by_cases ha : a ∈ f.support
  · have hle : intWeight u a ≤ lam := hlam a ha
    by_cases hi0 : i = 0
    · subst hi0
      have hiff : (0 : ℤ) = lam - intWeight u a ↔ intWeight u a = lam := by omega
      simp [ha, hiff]
    · have hne : i ≠ lam - intWeight u a := by omega
      simp [hi0, hne]
  · have h0 : f.coeff a = 0 := notMem_support_iff.1 ha
    simp [ha, h0]

/-- Finite rational-approximation lemma: given a finite set `S ⊆ (Fin n →₀ ℕ)` and a real vector
`u : Fin n → ℝ`, there exists an integer vector `v : Fin n → ℤ` inducing the exact same
`≤` / `=` / `<` comparisons on `S` as `u`. -/
private theorem exists_int_weight_same_order {n : ℕ} (S : Finset (Fin n →₀ ℕ))
    (u : Fin n → ℝ) :
    ∃ v : Fin n → ℤ, ∀ a ∈ S, ∀ b ∈ S,
      (realWeight u a < realWeight u b ↔ intWeight v a < intWeight v b) ∧
      (realWeight u a = realWeight u b ↔ intWeight v a = intWeight v b) := by
  classical
  -- Let `K ⊆ (Fin n → ℚ)` be the `ℚ`-subspace spanned by `{ b - a | a, b ∈ S, ⟨u, a⟩ = ⟨u, b⟩ }`.
  let diffs : Set (Fin n → ℚ) :=
    { d | ∃ a ∈ S, ∃ b ∈ S, realWeight u a = realWeight u b ∧
      d = fun k => (b k : ℚ) - (a k : ℚ) }
  let K : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ diffs
  -- `K` has a complement `L : Submodule ℚ (Fin n → ℚ)` (`K ⊓ L = ⊥`, `K ⊔ L = ⊤`).
  obtain ⟨L, hKL⟩ := Submodule.exists_isCompl K
  let bL := Module.finBasis ℚ L
  -- Define the `ℚ`-linear functional `f_u(x) = ∑ k, (x k : ℝ) * u k`, which vanishes on `K`.
  let fu : (Fin n → ℚ) →ₗ[ℚ] ℝ :=
    { toFun := fun x => ∑ k : Fin n, (x k : ℝ) * u k
      map_add' := fun x y => by
        simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun q x => by
        simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum,
          Rat.smul_def, RingHom.id_apply] }
  have hfu_K : ∀ x ∈ K, fu x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem d hd =>
      rcases hd with ⟨a, _, b, _, hab, rfl⟩
      simp only [fu, LinearMap.coe_mk, AddHom.coe_mk, Rat.cast_sub, Rat.cast_natCast, sub_mul,
        Finset.sum_sub_distrib]
      exact sub_eq_zero.2 hab.symm
    | zero => exact map_zero fu
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul q x _ hx => rw [map_smul, hx, smul_zero]
  -- Pick `δ > 0` smaller than the minimum gap `⟨u, b⟩ - ⟨u, a⟩` over pairs with `⟨u, a⟩ < ⟨u, b⟩`.
  let strictPairs := (S ×ˢ S).filter (fun p => realWeight u p.1 < realWeight u p.2)
  let δ : ℝ :=
    if h : strictPairs.Nonempty then
      strictPairs.inf' h (fun p => realWeight u p.2 - realWeight u p.1)
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro p hp
      rw [Finset.mem_filter] at hp
      linarith
    · norm_num
  have hδ_le_pair : ∀ p ∈ strictPairs, δ ≤ realWeight u p.2 - realWeight u p.1 := by
    intro p hp
    have hne : strictPairs.Nonempty := ⟨p, hp⟩
    dsimp only [δ]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.inf'_le (f := fun p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) =>
      realWeight u p.2 - realWeight u p.1) hp
  -- Decompose `Fin n → ℚ ≃ K × L` using `Submodule.prodEquivOfIsCompl`.
  let eKL : (K × L) ≃ₗ[ℚ] (Fin n → ℚ) := Submodule.prodEquivOfIsCompl K L hKL
  let projK : (Fin n → ℚ) →ₗ[ℚ] K := (LinearMap.fst ℚ K L).comp eKL.symm.toLinearMap
  let projL : (Fin n → ℚ) →ₗ[ℚ] L := (LinearMap.snd ℚ K L).comp eKL.symm.toLinearMap
  have hdecomp : ∀ x : Fin n → ℚ, (projK x : Fin n → ℚ) + (projL x : Fin n → ℚ) = x := by
    intro x
    exact eKL.apply_symm_apply x
  let fM (p : (Fin n →₀ ℕ) × (Fin n →₀ ℕ)) : ℝ :=
    ∑ j : Fin (Module.finrank ℚ L),
      |(bL.repr (projL (fun k => (p.2 k : ℚ) - (p.1 k : ℚ))) j : ℝ)|
  let M : ℝ := 1 + ∑ p ∈ S ×ˢ S, fM p
  have hM_pos : 0 < M := by
    refine add_pos_of_pos_of_nonneg one_pos ?_
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- Approximate `fu (bL j)` by a rational `q j` within `δ / (2 * M)`.
  have happrox : ∀ j : Fin (Module.finrank ℚ L),
      ∃ q : ℚ, |(q : ℝ) - fu (bL j)| < δ / (2 * M) := fun j => by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show fu (bL j) - δ / (2 * M) < fu (bL j) + δ / (2 * M) by
        have : 0 < δ / (2 * M) := div_pos hδ_pos (by linarith)
        linarith)
    exact ⟨q, abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩⟩
  choose q hq using happrox
  -- Define `g : (Fin n → ℚ) →ₗ[ℚ] ℚ` vanishing on `K` and mapping `bL j ↦ q j`.
  let gL : L →ₗ[ℚ] ℚ := bL.constr ℚ q
  let g : (Fin n → ℚ) →ₗ[ℚ] ℚ := gL.comp projL
  have hg_K : ∀ x ∈ K, g x = 0 := by
    intro x hx
    have : projL x = 0 := by
      have h1 : (projL x : Fin n → ℚ) ∈ K := by
        have h2 := hdecomp x
        have h3 : (projL x : Fin n → ℚ) = x - (projK x : Fin n → ℚ) :=
          eq_sub_of_add_eq' h2
        rw [h3]
        exact K.sub_mem hx (projK x).2
      exact Subtype.ext (Submodule.disjoint_def.1 hKL.disjoint _ h1 (projL x).2)
    simp [g, this]
  -- Clear denominators of `k ↦ g (Pi.single k 1)` to get `v : Fin n → ℤ`.
  let w : Fin n → ℚ := fun k => g (Pi.single k 1)
  let D : ℕ := ∏ k : Fin n, (w k).den
  have hD_pos : 0 < D := Finset.prod_pos fun k _ => (w k).pos
  let v : Fin n → ℤ := fun k => (w k).num * ((D / (w k).den : ℕ) : ℤ)
  have hv_eq : ∀ k : Fin n, (v k : ℚ) = (D : ℚ) * w k := by
    intro k
    have hdvd : (w k).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    obtain ⟨c, hc⟩ := hdvd
    have hden_ne : ((w k).den : ℚ) ≠ 0 := by exact_mod_cast (w k).pos.ne'
    have hden_mul : ((w k).den : ℚ) * w k = ((w k).num : ℚ) := by
      rw [mul_comm]; exact ((div_eq_iff hden_ne).1 (Rat.num_div_den (w k))).symm
    dsimp only [v]
    rw [hc, Nat.mul_div_cancel_left _ (w k).pos]
    push_cast
    linear_combination -(c : ℚ) * hden_mul
  have hwt_eq : ∀ a b : Fin n →₀ ℕ,
      ((intWeight v b - intWeight v a : ℤ) : ℚ) = (D : ℚ) * g (fun k => (b k : ℚ) - (a k : ℚ)) := by
    intro a b
    have h1 : g (fun k => (b k : ℚ) - (a k : ℚ)) = ∑ k : Fin n, ((b k : ℚ) - (a k : ℚ)) * w k := by
      have hexp : (fun k : Fin n => (b k : ℚ) - (a k : ℚ)) =
          ∑ k : Fin n, ((b k : ℚ) - (a k : ℚ)) • Pi.single k (1 : ℚ) := by
        ext j
        simp [Pi.single_apply]
      conv_lhs => rw [hexp]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [w]
    rw [h1, Finset.mul_sum]
    simp only [intWeight, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hv_eq k]; ring
  -- Now compare `g(b - a)` with `fu(b - a) = realWeight u b - realWeight u a`.
  have hdiff_err : ∀ a ∈ S, ∀ b ∈ S,
      |(g (fun k => (b k : ℚ) - (a k : ℚ)) : ℝ) - (realWeight u b - realWeight u a)| < δ / 2 := by
    intro a ha b hb
    let x : Fin n → ℚ := fun k => (b k : ℚ) - (a k : ℚ)
    have hfu_x : fu x = realWeight u b - realWeight u a := by
      simp [fu, x, realWeight, sub_mul, Finset.sum_sub_distrib]
    rw [← hfu_x]
    have hfu_L : fu x = fu (projL x : Fin n → ℚ) := by
      conv_lhs => rw [← hdecomp x]
      rw [map_add, hfu_K _ (projK x).2, zero_add]
    rw [hfu_L]
    have hgx : (g x : ℝ) = ∑ j, (bL.repr (projL x) j : ℝ) * (q j : ℝ) := by
      change ((gL (projL x) : ℚ) : ℝ) = _
      conv_lhs => rw [← bL.sum_repr (projL x)]
      rw [map_sum, Rat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [gL]
    have hfux : fu (projL x : Fin n → ℚ) = ∑ j, (bL.repr (projL x) j : ℝ) * fu (bL j) := by
      have hsum : (projL x : Fin n → ℚ) = ∑ j, bL.repr (projL x) j • (bL j : Fin n → ℚ) := by
        have h := congrArg Subtype.val (bL.sum_repr (projL x)).symm
        rw [Submodule.coe_sum] at h
        exact h
      rw [hsum, map_sum]
      refine Finset.sum_congr rfl fun j _ => by simp [Rat.smul_def]
    rw [hgx, hfux, ← Finset.sum_sub_distrib]
    have hsub_eq : ∀ j, (bL.repr (projL x) j : ℝ) * (q j : ℝ) -
        (bL.repr (projL x) j : ℝ) * fu (bL j) =
        (bL.repr (projL x) j : ℝ) * ((q j : ℝ) - fu (bL j)) := fun j => by ring
    simp_rw [hsub_eq]
    calc |∑ j, (bL.repr (projL x) j : ℝ) * ((q j : ℝ) - fu (bL j))|
        ≤ ∑ j, |(bL.repr (projL x) j : ℝ) * ((q j : ℝ) - fu (bL j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |(bL.repr (projL x) j : ℝ)| * |(q j : ℝ) - fu (bL j)| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j, |(bL.repr (projL x) j : ℝ)| * (δ / (2 * M)) := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hq j).le (abs_nonneg _)
      _ = (∑ j, |(bL.repr (projL x) j : ℝ)|) * (δ / (2 * M)) := by rw [← Finset.sum_mul]
      _ < M * (δ / (2 * M)) := by
          refine mul_lt_mul_of_pos_right ?_ (div_pos hδ_pos (by linarith))
          have hle : fM (a, b) ≤ ∑ p ∈ S ×ˢ S, fM p :=
            Finset.single_le_sum (f := fM)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.mem_product.2 ⟨ha, hb⟩)
          have hle' : ∑ j, |(bL.repr (projL x) j : ℝ)| ≤ ∑ p ∈ S ×ˢ S, fM p := hle
          dsimp only [M]; linarith
      _ = δ / 2 := by field_simp
  have hEq : ∀ x ∈ S, ∀ y ∈ S, realWeight u x = realWeight u y → intWeight v x = intWeight v y := by
    intro x hx y hy heq
    have hmem : (fun k => (y k : ℚ) - (x k : ℚ)) ∈ K :=
      Submodule.subset_span ⟨x, hx, y, hy, heq, rfl⟩
    have h0 := hwt_eq x y
    rw [hg_K _ hmem, mul_zero] at h0
    have : intWeight v y - intWeight v x = 0 := by exact_mod_cast h0
    omega
  have hLt : ∀ x ∈ S, ∀ y ∈ S, realWeight u x < realWeight u y → intWeight v x < intWeight v y := by
    intro x hx y hy hlt
    have hmem : (x, y) ∈ strictPairs :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hlt⟩
    have hδ_le : δ ≤ realWeight u y - realWeight u x := hδ_le_pair (x, y) hmem
    have herr := (abs_sub_lt_iff.1 (hdiff_err x hx y hy)).2
    have hg_pos : (0 : ℝ) < (g (fun k => (y k : ℚ) - (x k : ℚ)) : ℝ) := by linarith
    have hg_posQ : 0 < g (fun k => (y k : ℚ) - (x k : ℚ)) := by exact_mod_cast hg_pos
    have hpos : (0 : ℚ) < ((intWeight v y - intWeight v x : ℤ) : ℚ) := by
      rw [hwt_eq x y]; exact mul_pos (by exact_mod_cast hD_pos) hg_posQ
    have : (0 : ℤ) < intWeight v y - intWeight v x := by exact_mod_cast hpos
    omega
  refine ⟨v, fun a ha b hb => ?_⟩
  constructor
  · refine ⟨hLt a ha b hb, fun h => ?_⟩
    rcases lt_trichotomy (realWeight u a) (realWeight u b) with h1 | h1 | h1
    · exact h1
    · exact absurd (hEq a ha b hb h1) (ne_of_lt h)
    · exact absurd (hLt b hb a ha h1) (not_lt.2 h.le)
  · refine ⟨hEq a ha b hb, fun h => ?_⟩
    rcases lt_trichotomy (realWeight u a) (realWeight u b) with h1 | h1 | h1
    · exact absurd (hLt a ha b hb h1) (by omega)
    · exact h1
    · exact absurd (hLt b hb a ha h1) (by omega)

/-- Iteratively restricted face `H_k` of `f.support` along real weight vectors `u`. -/
noncomputable def newtonFace {n k : ℕ} (S : Finset (Fin n →₀ ℕ)) (u : Fin k → Fin n → ℝ) :
    Finset (Fin n →₀ ℕ) :=
  match k with
  | 0 => S
  | k + 1 =>
    let H := newtonFace S (fun i : Fin k => u i.castSucc)
    if h : H.Nonempty then
      let lam := H.sup' h (fun a => realWeight (u (Fin.last k)) a)
      H.filter (fun a => realWeight (u (Fin.last k)) a = lam)
    else ∅

theorem newtonFace_subset {n k : ℕ} (S : Finset (Fin n →₀ ℕ)) (u : Fin k → Fin n → ℝ) :
    newtonFace S u ⊆ S := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    simp only [newtonFace]
    split_ifs
    · exact (Finset.filter_subset _ _).trans (ih _)
    · exact Finset.empty_subset _

theorem newtonFace_nonempty {n k : ℕ} {S : Finset (Fin n →₀ ℕ)} (hS : S.Nonempty)
    (u : Fin k → Fin n → ℝ) : (newtonFace S u).Nonempty := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    have hH := ih (fun i => u i.castSucc)
    simp only [newtonFace, hH, ↓reduceDIte]
    obtain ⟨a, ha, hmax⟩ := Finset.exists_mem_eq_sup' hH (fun a => realWeight (u (Fin.last k)) a)
    exact ⟨a, Finset.mem_filter.2 ⟨ha, hmax.symm⟩⟩

private theorem mem_newtonFace_succ {n k : ℕ} {S : Finset (Fin n →₀ ℕ)}
    {u : Fin (k + 1) → Fin n → ℝ} (hH : (newtonFace S (fun i : Fin k => u i.castSucc)).Nonempty)
    (a : Fin n →₀ ℕ) :
    a ∈ newtonFace S u ↔
      a ∈ newtonFace S (fun i : Fin k => u i.castSucc) ∧
        realWeight (u (Fin.last k)) a =
          (newtonFace S (fun i : Fin k => u i.castSucc)).sup' hH
            (fun b => realWeight (u (Fin.last k)) b) := by
  simp only [newtonFace, hH, ↓reduceDIte, Finset.mem_filter]

/-- **Lemma (`lem:multiple newton degeneration`)**:
Given `f ∈ R[x]` and real weight vectors `u^{(1)}, ..., u^{(k)} ∈ ℝ^n`, there exist integers
`d_1, ..., d_n` and `m` such that
`T^m f(T^{d_1} x_1, ..., T^{d_n} x_n) = ∑_{a ∈ H_k} α_a x^a + O(T)`
where `H_k = newtonFace f.support u`. Moreover, if `u` consists of nonnegative integer vectors
and `k ≥ 1`, we can choose `d_i` strictly negative whenever some `u^{(j)}_i > 0`. -/
theorem multiple_newton_degeneration {n k : ℕ} (f : MvPolynomial (Fin n) R)
    (u : Fin k → Fin n → ℝ) :
    ∃ (m : ℤ) (d : Fin n → ℤ),
      PolyApproximates 0 (scaleVarsLaurent m d f)
        (∑ a ∈ newtonFace f.support u, monomial a (f.coeff a)) := by
  classical
  -- Induct on `k` constructing a single integer weight vector `w : Fin n → ℤ` (with `d = -w`)
  -- whose maximal set on `f.support` is `newtonFace f.support u`.
  suffices h : ∃ (w : Fin n → ℤ) (lam : ℤ),
      (∀ a ∈ f.support, intWeight w a ≤ lam) ∧
      f.support.filter (fun a => intWeight w a = lam) = newtonFace f.support u by
    obtain ⟨w, lam, hle, hfilt⟩ := h
    refine ⟨lam, fun i => -w i, ?_⟩
    rw [← hfilt]
    exact single_newton_degeneration f w lam hle
  by_cases hf : f.support.Nonempty
  · induction k with
    | zero =>
      refine ⟨0, 0, fun a _ => by simp [intWeight], ?_⟩
      simp [newtonFace, intWeight]
    | succ k ih =>
      obtain ⟨w', lam', hle', hfilt'⟩ := ih (fun i => u i.castSucc)
      obtain ⟨v, hv⟩ := exists_int_weight_same_order f.support (u (Fin.last k))
      set H := newtonFace f.support (fun i : Fin k => u i.castSucc) with hH_def
      have hH_ne : H.Nonempty := newtonFace_nonempty hf _
      have hH_sub : H ⊆ f.support := newtonFace_subset _ _
      -- Pick `M` larger than `max_{a, b ∈ f.support} |intWeight v a - intWeight v b|`.
      let M : ℤ := 1 + 2 * f.support.sup' hf (fun a => |intWeight v a|)
      have hM_pos : 0 < M := by
        have h0 : 0 ≤ f.support.sup' hf (fun a => |intWeight v a|) := by
          obtain ⟨a, ha⟩ := hf
          exact le_trans (abs_nonneg _) (Finset.le_sup' (fun a => |intWeight v a|) ha)
        linarith
      let w : Fin n → ℤ := fun i => M * w' i + v i
      have hw_eq : ∀ a : Fin n →₀ ℕ, intWeight w a = M * intWeight w' a + intWeight v a := by
        intro a
        unfold intWeight
        simp only [w, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      let lamV : ℤ := H.sup' hH_ne (fun a => intWeight v a)
      let lam : ℤ := M * lam' + lamV
      refine ⟨w, lam, ?_, ?_⟩
      · intro a ha
        rw [hw_eq a]
        have hwa : intWeight w' a ≤ lam' := hle' a ha
        by_cases haH : a ∈ H
        · have hva : intWeight v a ≤ lamV := Finset.le_sup' (fun a => intWeight v a) haH
          have heq : intWeight w' a = lam' := by
            rw [← hfilt'] at haH; exact (Finset.mem_filter.1 haH).2
          rw [heq]; dsimp only [lam]; linarith
        · have hlt : intWeight w' a ≤ lam' - 1 := by
            have hne : intWeight w' a ≠ lam' := fun heq =>
              haH (hfilt' ▸ Finset.mem_filter.2 ⟨ha, heq⟩)
            omega
          obtain ⟨b, hbH, hblam⟩ := Finset.exists_mem_eq_sup' hH_ne (fun a => intWeight v a)
          have hbS : b ∈ f.support := hH_sub hbH
          have h1 : intWeight v a ≤ f.support.sup' hf (fun a => |intWeight v a|) :=
            le_trans (le_abs_self _) (Finset.le_sup' (fun a => |intWeight v a|) ha)
          have h2 : -f.support.sup' hf (fun a => |intWeight v a|) ≤ intWeight v b :=
            le_trans (neg_le_neg (Finset.le_sup' (fun a => |intWeight v a|) hbS)) (neg_abs_le _)
          have hgap : intWeight v a - lamV < M := by
            have hblam' : lamV = intWeight v b := hblam
            rw [hblam']; dsimp only [M]; linarith
          nlinarith
      · ext a
        rw [Finset.mem_filter, mem_newtonFace_succ (hH := hH_ne)]
        constructor
        · rintro ⟨ha, heq⟩
          rw [hw_eq a] at heq
          have haH : a ∈ H := by
            by_contra haH
            have hwa : intWeight w' a ≤ lam' := hle' a ha
            have hlt : intWeight w' a ≤ lam' - 1 := by
              have hne : intWeight w' a ≠ lam' := fun h =>
                haH (hfilt' ▸ Finset.mem_filter.2 ⟨ha, h⟩)
              omega
            obtain ⟨b, hbH, hblam⟩ := Finset.exists_mem_eq_sup' hH_ne (fun a => intWeight v a)
            have hbS : b ∈ f.support := hH_sub hbH
            have h1 : intWeight v a ≤ f.support.sup' hf (fun a => |intWeight v a|) :=
              le_trans (le_abs_self _) (Finset.le_sup' (fun a => |intWeight v a|) ha)
            have h2 : -f.support.sup' hf (fun a => |intWeight v a|) ≤ intWeight v b :=
              le_trans (neg_le_neg (Finset.le_sup' (fun a => |intWeight v a|) hbS)) (neg_abs_le _)
            have hgap : intWeight v a - lamV < M := by
              have hblam' : lamV = intWeight v b := hblam
              rw [hblam']; dsimp only [M]; linarith
            nlinarith
          have hwa : intWeight w' a = lam' := by
            rw [← hfilt'] at haH; exact (Finset.mem_filter.1 haH).2
          have hva : intWeight v a = lamV := by nlinarith
          refine ⟨haH, ?_⟩
          apply le_antisymm
          · exact Finset.le_sup' (fun a => realWeight (u (Fin.last k)) a) haH
          · rw [Finset.sup'_le_iff]
            intro b hbH
            have hvb : intWeight v b ≤ intWeight v a := by
              rw [hva]; exact Finset.le_sup' (fun a => intWeight v a) hbH
            by_contra hlt
            push Not at hlt
            have := (hv a ha b (hH_sub hbH)).1.1 hlt
            omega
        · rintro ⟨haH, hmax⟩
          change a ∈ H at haH
          have ha : a ∈ f.support := hH_sub haH
          have hwa : intWeight w' a = lam' := by
            rw [← hfilt'] at haH; exact (Finset.mem_filter.1 haH).2
          have hva : intWeight v a = lamV := by
            apply le_antisymm (Finset.le_sup' (fun a => intWeight v a) haH)
            change H.sup' hH_ne (fun a => intWeight v a) ≤ intWeight v a
            rw [Finset.sup'_le_iff]
            intro b hbH
            have hrb : realWeight (u (Fin.last k)) b ≤ realWeight (u (Fin.last k)) a := by
              rw [hmax]; exact Finset.le_sup' (fun a => realWeight (u (Fin.last k)) a) hbH
            rcases hrb.eq_or_lt with heq | hlt
            · exact ((hv b (hH_sub hbH) a ha).2.1 heq).le
            · exact ((hv b (hH_sub hbH) a ha).1.1 hlt).le
          exact ⟨ha, by rw [hw_eq a, hwa, hva]⟩
  · -- `f = 0`
    rw [Finset.not_nonempty_iff_eq_empty] at hf
    refine ⟨0, 0, fun a ha => by simp [hf] at ha, ?_⟩
    have hsub := newtonFace_subset f.support u
    rw [hf, Finset.subset_empty] at hsub
    simp [hf, hsub]

/-- **Lemma (`lem:approximate lc`)**:
Given `f ∈ R[x]` and a monomial order `m` on `Fin n` specified by natural-number weight vectors
`u : Fin s → Fin n → ℕ`, there exist `q : ℤ` and nonzero integers `d : Fin n → ℤ` such that
`f(T^{d_1}, ..., T^{d_n}) = T^q · LC_m(f) + O(T^{q+1})` in `R[T; T⁻¹]`. -/
theorem approximate_leadingCoeff {n s : ℕ} (f : MvPolynomial (Fin n) R)
    (m : MonomialOrder (Fin n)) (u : Fin s → Fin n → ℕ)
    (hu : SpecifiedByNatWeights m u) :
    ∃ (q : ℤ) (d : Fin n → ℤ), (∀ i : Fin n, d i ≠ 0) ∧
      ∀ t : ℤ, t ≤ q →
        (aeval (fun i : Fin n => (LaurentPolynomial.T (d i) : R[T;T⁻¹])) f).coeff t =
          if t = q then m.leadingCoeff f else 0 := by
  classical
  -- Build a single positive integer weight vector `w : Fin n → ℤ` with `∀ i, 0 < w i`
  -- achieving its unique maximum on `f.support` at `m.degree f`.
  -- Induct on `k ≤ s` maintaining `∀ i, (∃ j < k, 0 < u j i) → 0 < w i`.
  by_cases hf0 : f = 0
  · subst hf0
    refine ⟨0, fun _ => -1, fun _ => by norm_num, fun t _ => ?_⟩
    simp
  have hfne : f.support.Nonempty := MvPolynomial.support_nonempty.2 hf0
  -- Construct `w : Fin n → ℤ` by `w_0 = 0`, `w_{k+1} = M * w_k + u_k` with `M ≥ 1` large.
  let uR : Fin s → Fin n → ℝ := fun j i => (u j i : ℝ)
  have hbuild : ∀ (k : ℕ) (hk : k ≤ s),
      ∃ (w : Fin n → ℤ) (lam : ℤ),
        (∀ i : Fin n, 0 ≤ w i) ∧
        (∀ i : Fin n, (∃ j : Fin s, j.1 < k ∧ 0 < u j i) → 0 < w i) ∧
        (∀ a ∈ f.support, intWeight w a ≤ lam) ∧
        f.support.filter (fun a => intWeight w a = lam) =
          newtonFace f.support (fun j : Fin k => uR ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, 0, fun _ => le_rfl, fun _ ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _),
        fun _ _ => by simp [intWeight], ?_⟩
      simp [newtonFace, intWeight]
    | succ k ih =>
      intro hk
      obtain ⟨w', lam', hw'_nn, hw'_pos, hle', hfilt'⟩ := ih (Nat.le_of_succ_le hk)
      let j₀ : Fin s := ⟨k, hk⟩
      set H := newtonFace f.support
        (fun j : Fin k => uR ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩) with hH_def
      have hH_ne : H.Nonempty := newtonFace_nonempty hfne _
      have hH_sub : H ⊆ f.support := newtonFace_subset _ _
      let v : Fin n → ℤ := fun i => (u j₀ i : ℤ)
      let M : ℤ := 1 + 2 * f.support.sup' hfne (fun a => |intWeight v a|)
      have hM_pos : 0 < M := by
        have h0 : 0 ≤ f.support.sup' hfne (fun a => |intWeight v a|) := by
          obtain ⟨a, ha⟩ := hfne
          exact le_trans (abs_nonneg _) (Finset.le_sup' (fun a => |intWeight v a|) ha)
        linarith
      let w : Fin n → ℤ := fun i => M * w' i + v i
      have hw_eq : ∀ a : Fin n →₀ ℕ, intWeight w a = M * intWeight w' a + intWeight v a := by
        intro a
        unfold intWeight
        simp only [w, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      let lamV : ℤ := H.sup' hH_ne (fun a => intWeight v a)
      let lam : ℤ := M * lam' + lamV
      refine ⟨w, lam,
        fun i => by have := hw'_nn i; have : 0 ≤ v i := Int.natCast_nonneg _; nlinarith,
        fun i ⟨j, hj, huj⟩ => ?_, ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
        · have h1 := hw'_pos i ⟨j, hlt, huj⟩
          have h2 : 0 ≤ v i := Int.natCast_nonneg _
          nlinarith
        · have hj_eq : j = j₀ := Fin.ext heq
          subst hj_eq
          have h1 := hw'_nn i
          have h2 : 0 < v i := by dsimp only [v]; exact_mod_cast huj
          nlinarith
      · intro a ha
        rw [hw_eq a]
        have hwa : intWeight w' a ≤ lam' := hle' a ha
        by_cases haH : a ∈ H
        · have hva : intWeight v a ≤ lamV := Finset.le_sup' (fun a => intWeight v a) haH
          have heq : intWeight w' a = lam' := by
            rw [← hfilt'] at haH; exact (Finset.mem_filter.1 haH).2
          rw [heq]; dsimp only [lam]; linarith
        · have hlt : intWeight w' a ≤ lam' - 1 := by
            have hne : intWeight w' a ≠ lam' := fun h =>
              haH (hfilt' ▸ Finset.mem_filter.2 ⟨ha, h⟩)
            omega
          obtain ⟨b, hbH, hblam⟩ := Finset.exists_mem_eq_sup' hH_ne (fun a => intWeight v a)
          have hbS : b ∈ f.support := hH_sub hbH
          have h1 : intWeight v a ≤ f.support.sup' hfne (fun a => |intWeight v a|) :=
            le_trans (le_abs_self _) (Finset.le_sup' (fun a => |intWeight v a|) ha)
          have h2 : -f.support.sup' hfne (fun a => |intWeight v a|) ≤ intWeight v b :=
            le_trans (neg_le_neg (Finset.le_sup' (fun a => |intWeight v a|) hbS)) (neg_abs_le _)
          have hgap : intWeight v a - lamV < M := by
            have hblam' : lamV = intWeight v b := hblam
            rw [hblam']; dsimp only [M]; linarith
          nlinarith
      · ext a
        rw [Finset.mem_filter, mem_newtonFace_succ (hH := hH_ne)]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hr_eq : ∀ b : Fin n →₀ ℕ,
            realWeight (uR j₀) b = (intWeight v b : ℝ) := by
          intro b; simp [realWeight, intWeight, uR, v]
        have hsup_eq : H.sup' hH_ne (fun b => realWeight (uR j₀) b) = (lamV : ℝ) := by
          apply le_antisymm
          · rw [Finset.sup'_le_iff]
            intro b hb
            rw [hr_eq b]
            exact_mod_cast Finset.le_sup' (fun b => intWeight v b) hb
          · obtain ⟨b, hbH, hblam⟩ := Finset.exists_mem_eq_sup' hH_ne (fun b => intWeight v b)
            have hblam' : lamV = intWeight v b := hblam
            rw [hblam', ← hr_eq b]
            exact Finset.le_sup' (fun b => realWeight (uR j₀) b) hbH
        constructor
        · rintro ⟨ha, heq⟩
          rw [hw_eq a] at heq
          have haH : a ∈ H := by
            by_contra haH
            have hwa : intWeight w' a ≤ lam' := hle' a ha
            have hlt : intWeight w' a ≤ lam' - 1 := by
              have hne : intWeight w' a ≠ lam' := fun h =>
                haH (hfilt' ▸ Finset.mem_filter.2 ⟨ha, h⟩)
              omega
            obtain ⟨b, hbH, hblam⟩ := Finset.exists_mem_eq_sup' hH_ne (fun a => intWeight v a)
            have hbS : b ∈ f.support := hH_sub hbH
            have h1 : intWeight v a ≤ f.support.sup' hfne (fun a => |intWeight v a|) :=
              le_trans (le_abs_self _) (Finset.le_sup' (fun a => |intWeight v a|) ha)
            have h2 : -f.support.sup' hfne (fun a => |intWeight v a|) ≤ intWeight v b :=
              le_trans (neg_le_neg (Finset.le_sup' (fun a => |intWeight v a|) hbS)) (neg_abs_le _)
            have hgap : intWeight v a - lamV < M := by
              have hblam' : lamV = intWeight v b := hblam
              rw [hblam']; dsimp only [M]; linarith
            nlinarith
          have hwa : intWeight w' a = lam' := by
            rw [← hfilt'] at haH; exact (Finset.mem_filter.1 haH).2
          have hva : intWeight v a = lamV := by nlinarith
          refine ⟨haH, ?_⟩
          change realWeight (uR j₀) a = H.sup' hH_ne (fun b => realWeight (uR j₀) b)
          rw [hr_eq, hsup_eq, hva]
        · rintro ⟨haH, hmax⟩
          change a ∈ H at haH
          change realWeight (uR j₀) a = H.sup' hH_ne (fun b => realWeight (uR j₀) b) at hmax
          have ha : a ∈ f.support := hH_sub haH
          have hwa : intWeight w' a = lam' := by
            rw [← hfilt'] at haH; exact (Finset.mem_filter.1 haH).2
          have hva : intWeight v a = lamV := by
            have : (intWeight v a : ℝ) = (lamV : ℝ) := by
              rw [← hr_eq, ← hsup_eq]; exact hmax
            exact_mod_cast this
          exact ⟨ha, by rw [hw_eq a, hwa, hva]⟩
  obtain ⟨w, lam, _, hw_pos, hle, hfilt⟩ := hbuild s le_rfl
  -- Show `∀ i, 0 < w i` because `0 ≺[m] single i 1`.
  have hw_strict : ∀ i : Fin n, 0 < w i := by
    intro i
    have hlt : (0 : Fin n →₀ ℕ) ≺[m] Finsupp.single i 1 := by
      have hne : Finsupp.single i 1 ≠ (0 : Fin n →₀ ℕ) := Finsupp.single_ne_zero.2 one_ne_zero
      exact lt_of_le_of_ne (by simp) (fun h => hne (m.toSyn.injective h.symm))
    obtain ⟨j, _, hj⟩ := (hu 0 (Finsupp.single i 1)).1 hlt
    have huj : 0 < u j i := by
      simpa [Finsupp.single_apply] using hj
    exact hw_pos i ⟨j, j.2, huj⟩
  -- Show `newtonFace f.support uR = {m.degree f}`.
  have hface_singleton : newtonFace f.support uR = {m.degree f} := by
    have hdeg_mem : m.degree f ∈ f.support :=
      mem_support_iff.2 (m.leadingCoeff_ne_zero_iff.2 hf0)
    have hmax_all : ∀ a ∈ f.support, a ≼[m] m.degree f :=
      fun a ha => m.le_degree ha
    -- Show by induction on `k ≤ s` that `m.degree f ∈ newtonFace` and every element of
    -- `newtonFace` agrees with `m.degree f` on the first `k` weights.
    have hstep : ∀ (k : ℕ) (hk : k ≤ s),
        let H := newtonFace f.support (fun j : Fin k => uR ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
        m.degree f ∈ H ∧ ∀ a ∈ H, ∀ j : Fin k,
          ∑ i : Fin n, a i * u ⟨j.1, lt_of_lt_of_le j.2 hk⟩ i =
            ∑ i : Fin n, m.degree f i * u ⟨j.1, lt_of_lt_of_le j.2 hk⟩ i := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨hdeg_mem, fun _ _ j => j.elim0⟩
      | succ k ih =>
        intro hk
        obtain ⟨hmem, hagree⟩ := ih (Nat.le_of_succ_le hk)
        set H' := newtonFace f.support
          (fun j : Fin k => uR ⟨j.1, lt_of_lt_of_le j.2 (Nat.le_of_succ_le hk)⟩)
        have hH'_ne : H'.Nonempty := ⟨m.degree f, hmem⟩
        have hH'_sub : H' ⊆ f.support := newtonFace_subset _ _
        let j₀ : Fin s := ⟨k, hk⟩
        have hdeg_ge : ∀ a ∈ H',
            ∑ i : Fin n, a i * u j₀ i ≤ ∑ i : Fin n, m.degree f i * u j₀ i := by
          intro a ha
          have hle_m := hmax_all a (hH'_sub ha)
          rcases hle_m.eq_or_lt with heq | hlt
          · rw [m.toSyn.injective heq]
          · obtain ⟨j, hj1, hj2⟩ := (hu a (m.degree f)).1 hlt
            by_cases hjk : j.1 < k
            · exfalso
              have := hagree a ha ⟨j.1, hjk⟩
              exact ne_of_lt hj2 this
            · rcases Nat.eq_or_lt_of_le (not_lt.1 hjk) with heq | hgt
              · have : j = j₀ := Fin.ext heq.symm
                subst this; exact hj2.le
              · exact (hj1 j₀ (Fin.mk_lt_mk.2 hgt)).le
        have hsup : H'.sup' hH'_ne (fun a => realWeight (uR j₀) a) =
            realWeight (uR j₀) (m.degree f) := by
          apply le_antisymm
          · rw [Finset.sup'_le_iff]
            intro a ha
            have := hdeg_ge a ha
            simpa only [realWeight, uR, ← Nat.cast_mul, ← Nat.cast_sum] using
              (Nat.cast_le (α := ℝ)).2 this
          · exact Finset.le_sup' (fun a => realWeight (uR j₀) a) hmem
        refine ⟨?_, ?_⟩
        · rw [mem_newtonFace_succ (hH := hH'_ne)]
          simp only [Fin.val_castSucc, Fin.val_last]
          exact ⟨hmem, hsup.symm⟩
        · intro a ha j
          rw [mem_newtonFace_succ (hH := hH'_ne)] at ha
          simp only [Fin.val_castSucc, Fin.val_last] at ha
          rcases Nat.lt_succ_iff_lt_or_eq.1 j.2 with hlt | heq
          · exact hagree a ha.1 ⟨j.1, hlt⟩
          · have h1 : (∑ i : Fin n, a i * u j₀ i : ℝ) = ∑ i : Fin n, m.degree f i * u j₀ i := by
              have ha2 : realWeight (uR j₀) a = realWeight (uR j₀) (m.degree f) :=
                ha.2.trans hsup
              simpa only [realWeight, uR, ← Nat.cast_mul, ← Nat.cast_sum] using ha2
            have h2 : ∑ i : Fin n, a i * u j₀ i = ∑ i : Fin n, m.degree f i * u j₀ i := by
              exact_mod_cast h1
            have hjeq : (⟨j.1, lt_of_lt_of_le j.2 hk⟩ : Fin s) = j₀ := Fin.ext heq
            simpa [hjeq] using h2
    obtain ⟨hmem, hagree⟩ := hstep s le_rfl
    ext a
    simp only [Finset.mem_singleton]
    constructor
    · intro ha
      have hle_m := hmax_all a (newtonFace_subset _ _ ha)
      rcases hle_m.eq_or_lt with heq | hlt
      · exact m.toSyn.injective heq
      · obtain ⟨j, _, hj2⟩ := (hu a (m.degree f)).1 hlt
        exact absurd (hagree a ha j) (ne_of_lt hj2)
    · rintro rfl; exact hmem
  -- Now apply `single_newton_degeneration` and evaluate `x_i ↦ 1`!
  have hdeg := single_newton_degeneration f w lam hle
  rw [hfilt, hface_singleton, Finset.sum_singleton] at hdeg
  refine ⟨-lam, fun i => -w i, fun i => by dsimp only; have := hw_strict i; omega, fun t ht => ?_⟩
  -- Note `aeval (fun i => T (-w i)) f = eval (fun _ => 1) (aeval (fun i => C (T (-w i)) * X i) f)`.
  have heval : aeval (fun i : Fin n => (LaurentPolynomial.T (-w i) : R[T;T⁻¹])) f =
      LaurentPolynomial.T (-lam) *
        eval (fun _ : Fin n => (1 : R[T;T⁻¹])) (scaleVarsLaurent lam (fun i => -w i) f) := by
    unfold scaleVarsLaurent
    rw [map_mul, eval_C, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, one_mul]
    have haux : ∀ g : MvPolynomial (Fin n) R,
        aeval (fun i : Fin n => (LaurentPolynomial.T (-w i) : R[T;T⁻¹])) g =
          eval (fun _ : Fin n => (1 : R[T;T⁻¹]))
            (aeval (fun i : Fin n => C (LaurentPolynomial.T (-w i)) * X i) g) := by
      intro g
      induction g using MvPolynomial.induction_on with
      | C r =>
        simp only [aeval_C]
        change (algebraMap R R[T;T⁻¹]) r =
          eval (fun _ : Fin n => (1 : R[T;T⁻¹])) (C (algebraMap R R[T;T⁻¹] r))
        rw [eval_C]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, aeval_X, eval_C, eval_X, mul_one, hp]
    exact haux f
  rw [heval]
  have hcoeff_mul : ∀ p : R[T;T⁻¹],
      (LaurentPolynomial.T (-lam) * p).coeff t = p.coeff (t + lam) := by
    intro p
    induction p using AddMonoidAlgebra.induction_on with
    | of g =>
      change (AddMonoidAlgebra.single (-lam) (1 : R) * AddMonoidAlgebra.single g (1 : R)).coeff t =
        (AddMonoidAlgebra.single g (1 : R)).coeff (t + lam)
      rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single]
      have hiff : -lam + g = t ↔ g = t + lam := by omega
      simp [Finsupp.single_apply, hiff]
    | add p q hp hq =>
      rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add]
      exact congrArg₂ (· + ·) hp hq
    | smul r p hp =>
      rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul]
      exact congrArg (r • ·) hp
  rw [hcoeff_mul]
  -- Evaluate `eval (fun _ => 1) Q = ∑ a ∈ Q.support, Q.coeff a`.
  let Q := scaleVarsLaurent lam (fun i => -w i) f
  have heval_sum : eval (fun _ : Fin n => (1 : R[T;T⁻¹])) Q = ∑ a ∈ Q.support, Q.coeff a := by
    rw [eval_eq']
    refine Finset.sum_congr rfl fun a _ => ?_
    simp
  have hsum_coeff : ∀ (S : Finset (Fin n →₀ ℕ)) (g : (Fin n →₀ ℕ) → R[T;T⁻¹]) (k : ℤ),
      (∑ a ∈ S, g a).coeff k = ∑ a ∈ S, (g a).coeff k := by
    intro S g k
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add]
      exact congrArg ((g a).coeff k + ·) ih
  rw [heval_sum, hsum_coeff]
  have hterm : ∀ a ∈ Q.support, (Q.coeff a).coeff (t + lam) =
      if t + lam = 0 then (monomial (m.degree f) (f.coeff (m.degree f))).coeff a else 0 :=
    fun a _ => hdeg a (t + lam) (by omega)
  rw [Finset.sum_congr rfl hterm]
  by_cases htq : t = -lam
  · subst htq
    simp only [neg_add_cancel, ↓reduceIte, coeff_monomial]
    by_cases hmem : m.degree f ∈ Q.support
    · rw [Finset.sum_eq_single (m.degree f)]
      · simp [MonomialOrder.leadingCoeff]
      · intro a _ hne; simp [hne.symm]
      · exact fun h => absurd hmem h
    · have h0 : Q.coeff (m.degree f) = 0 := notMem_support_iff.1 hmem
      have h1 : (Q.coeff (m.degree f)).coeff 0 =
          if (0 : ℤ) = 0 then (monomial (m.degree f) (f.coeff (m.degree f))).coeff (m.degree f)
          else 0 := hdeg (m.degree f) 0 le_rfl
      rw [h0, AddMonoidAlgebra.coeff_zero] at h1
      simp only [coeff_monomial, ↓reduceIte] at h1
      rw [Finset.sum_eq_zero]
      · exact h1
      · intro a ha
        have hne : m.degree f ≠ a := fun h => hmem (h ▸ ha)
        simp [hne]
  · have hne0 : t + lam ≠ 0 := by omega
    simp [htq, hne0]

end MonomialOrders

end Papers.arxiv_2112_00792
