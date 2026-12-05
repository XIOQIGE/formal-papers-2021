module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tori Braun, James Carzon, Jenna Gorham,
   Kelly Jabbusch, "Classifying toric 3-fold codes of dimensions 4 and 5", arXiv:2103.16763,
   https://arxiv.org/abs/2103.16763. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16763.CyclicFibers
public import Papers.arxiv_2103_16763.Defs
public import Papers.arxiv_2103_16763.Dim5MinDist

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Column-Image Invariant (`prop:521`) and Rational Laurent Units Lemmas

This module proves Proposition `prop:521` (`isMonomialEquivalent_polytope21_right`) and the
finite-field units and rational Laurent functional-equation lemmas used in the classification of
fixed-$t$ toric codes on $P^{(2,1)}(s, t)$ in Section 4.2 of Braun, Carzon, Gorham, and Jabbusch
(*Classifying toric 3-fold codes of dimensions 4 and 5*, `arXiv:2103.16763`).
-/

namespace Papers.arxiv_2103_16763

@[expose] public section

open TauCeti
open scoped Polynomial

/-! ### 1. Column-image cardinality invariant and Proposition `prop:521` -/

section ColumnImageInvariant

variable (F : Type*) [Field F] [Fintype F]

private def evalTuple (S : Finset (Fin 3 → ℤ)) (x : Fin 3 → Fˣ) : S → F :=
  fun p ↦ toricMonomial F p.1 x

private lemma card_image_evalTuple_le_of_isMonomialEquivalent [DecidableEq F]
    {S₁ S₂ : Finset (Fin 3 → ℤ)} (h0 : (![0, 0, 0] : Fin 3 → ℤ) ∈ S₁)
    (heq : IsMonomialEquivalent (toricCode F S₁) (toricCode F S₂)) :
    (Finset.univ.image (evalTuple F S₁)).card ≤ (Finset.univ.image (evalTuple F S₂)).card := by
  classical
  rw [isMonomialEquivalent_iff] at heq
  obtain ⟨u, e, hmap⟩ := heq
  let p₀ : S₁ := ⟨![0, 0, 0], h0⟩
  have hcoeff : ∀ p : S₁, ∃ b : S₂ → F, ∀ y : Fin 3 → Fˣ,
      (u (e.symm y) : F) * toricMonomial F p.1 (e.symm y) = toricPolyEval F b y := by
    intro p
    let w₁ : (Fin 3 → Fˣ) → F := toricPolyEval F (Pi.single p 1)
    have hw₁_mem : w₁ ∈ toricCode F S₁ := (mem_toricCode_iff F).mpr ⟨Pi.single p 1, rfl⟩
    have hw₂_mem : monomialEquiv u e w₁ ∈ toricCode F S₂ := by
      rw [← hmap]; exact ⟨w₁, hw₁_mem, rfl⟩
    obtain ⟨b, hb⟩ := (mem_toricCode_iff F).mp hw₂_mem
    refine ⟨b, fun y ↦ ?_⟩
    have hy := congrFun hb y
    simp only [monomialEquiv_apply] at hy
    have hw₁_val : w₁ (e.symm y) = toricMonomial F p.1 (e.symm y) := by
      dsimp only [w₁]
      rw [toricPolyEval_apply, Finset.sum_eq_single p]
      · simp
      · intro q _ hq; simp [Pi.single_eq_of_ne hq]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [← hw₁_val, ← hy]
  choose b hb using hcoeff
  have hu_eq : ∀ y : Fin 3 → Fˣ, (u (e.symm y) : F) = toricPolyEval F (b p₀) y := by
    intro y
    have h := hb p₀ y
    rw [toricMonomial_def, toricMonomialUnit_def, Fin.prod_univ_three] at h
    change (u (e.symm y) : F) *
        ((e.symm y 0 ^ (0 : ℤ) * e.symm y 1 ^ (0 : ℤ) * e.symm y 2 ^ (0 : ℤ) : Fˣ) : F) =
      toricPolyEval F (b p₀) y at h
    simpa only [zpow_zero, mul_one, Units.val_one] using h
  have hfactor : ∀ y₁ y₂ : Fin 3 → Fˣ, evalTuple F S₂ y₁ = evalTuple F S₂ y₂ →
      evalTuple F S₁ (e.symm y₁) = evalTuple F S₁ (e.symm y₂) := by
    intro y₁ y₂ hev
    have hpoly_eq : ∀ c : S₂ → F, toricPolyEval F c y₁ = toricPolyEval F c y₂ := by
      intro c
      simp only [toricPolyEval_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hq := congrFun hev q
      dsimp only [evalTuple] at hq
      rw [hq]
    have hu12 : (u (e.symm y₁) : F) = (u (e.symm y₂) : F) := by
      rw [hu_eq y₁, hu_eq y₂, hpoly_eq]
    ext p
    dsimp only [evalTuple]
    have h1 := hb p y₁
    have h2 := hb p y₂
    rw [hpoly_eq (b p), ← h2, hu12] at h1
    exact mul_left_cancel₀ (Units.ne_zero (u (e.symm y₂))) h1
  have hsub : Finset.univ.image (evalTuple F S₁) =
      (Finset.univ.image (evalTuple F S₂)).biUnion fun t ↦
        (Finset.univ.filter fun y ↦ evalTuple F S₂ y = t).image
          fun y ↦ evalTuple F S₁ (e.symm y) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨evalTuple F S₂ (e x), ⟨e x, rfl⟩, e x, rfl, ?_⟩
      rw [e.symm_apply_apply]
    · rintro ⟨_, _, y, rfl, rfl⟩
      exact ⟨e.symm y, rfl⟩
  rw [hsub]
  refine (Finset.card_biUnion_le).trans ?_
  calc
    ∑ t ∈ Finset.univ.image (evalTuple F S₂),
        ((Finset.univ.filter fun y ↦ evalTuple F S₂ y = t).image
          fun y ↦ evalTuple F S₁ (e.symm y)).card
      ≤ ∑ _t ∈ Finset.univ.image (evalTuple F S₂), 1 := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [Finset.card_le_one]
        rintro _ ha _ hb'
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
        rcases ha with ⟨y₁, hy₁, rfl⟩
        rcases hb' with ⟨y₂, hy₂, rfl⟩
        exact hfactor y₁ y₂ (hy₁.trans hy₂.symm)
    _ = (Finset.univ.image (evalTuple F S₂)).card := by simp

private lemma card_image_evalTuple_polytope21 [DecidableEq F] {s t : ℤ} (ht : t ≠ 0) :
    (Finset.univ.image (evalTuple F (polytope21Vertices s t))).card =
      (Fintype.card F - 1) ^ 2 *
        ((Fintype.card F - 1) / Nat.gcd t.natAbs (Fintype.card F - 1)) := by
  classical
  let p₀ : polytope21Vertices s t := ⟨![0, 0, 0], by simp [polytope21Vertices_def]⟩
  let p₁ : polytope21Vertices s t := ⟨![1, 0, 0], by simp [polytope21Vertices_def]⟩
  let p₂ : polytope21Vertices s t := ⟨![-1, 0, 0], by simp [polytope21Vertices_def]⟩
  let p₃ : polytope21Vertices s t := ⟨![0, 0, 1], by simp [polytope21Vertices_def]⟩
  let p₄ : polytope21Vertices s t := ⟨![s, t, 1], by simp [polytope21Vertices_def]⟩
  let φ : (Fin 3 → Fˣ) → Fˣ × Fˣ × Fˣ := fun x ↦ (x 0, x 2, x 1 ^ t)
  have h11 : ∀ x₁ x₂ : Fin 3 → Fˣ, evalTuple F (polytope21Vertices s t) x₁ =
      evalTuple F (polytope21Vertices s t) x₂ ↔ φ x₁ = φ x₂ := by
    intro x₁ x₂
    constructor
    · intro h
      have h1 : (x₁ 0 : F) = (x₂ 0 : F) := by
        have := congrFun h p₁
        simpa [evalTuple, p₁, toricMonomialUnit_def, Fin.prod_univ_three] using this
      have h3 : (x₁ 2 : F) = (x₂ 2 : F) := by
        have := congrFun h p₃
        simpa [evalTuple, p₃, toricMonomialUnit_def, Fin.prod_univ_three] using this
      have h4 : ((x₁ 0 ^ s * x₁ 1 ^ t * x₁ 2 : Fˣ) : F) =
          ((x₂ 0 ^ s * x₂ 1 ^ t * x₂ 2 : Fˣ) : F) := by
        have := congrFun h p₄
        simpa [evalTuple, p₄, toricMonomialUnit_def, Fin.prod_univ_three,
          mul_assoc] using this
      have hx0 : x₁ 0 = x₂ 0 := Units.ext h1
      have hx2 : x₁ 2 = x₂ 2 := Units.ext h3
      have h4u : x₁ 0 ^ s * x₁ 1 ^ t * x₁ 2 = x₂ 0 ^ s * x₂ 1 ^ t * x₂ 2 := Units.ext h4
      rw [hx0, hx2] at h4u
      have hy : x₁ 1 ^ t = x₂ 1 ^ t := mul_left_cancel (mul_right_cancel h4u)
      simp [φ, hx0, hx2, hy]
    · intro h
      have hx0 : x₁ 0 = x₂ 0 := (Prod.mk.inj h).1
      have hx2 : x₁ 2 = x₂ 2 := (Prod.mk.inj (Prod.mk.inj h).2).1
      have hy : x₁ 1 ^ t = x₂ 1 ^ t := (Prod.mk.inj (Prod.mk.inj h).2).2
      ext q
      have hq := q.2
      simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with h' | h' | h' | h' | h'
      · have : q = p₀ := Subtype.ext h'; subst this
        simp [evalTuple, p₀, toricMonomialUnit_def, Fin.prod_univ_three]
      · have : q = p₁ := Subtype.ext h'; subst this
        simp [evalTuple, p₁, toricMonomialUnit_def, Fin.prod_univ_three, hx0]
      · have : q = p₃ := Subtype.ext h'; subst this
        simp [evalTuple, p₃, toricMonomialUnit_def, Fin.prod_univ_three, hx2]
      · have : q = p₂ := Subtype.ext h'; subst this
        simp [evalTuple, p₂, toricMonomialUnit_def, Fin.prod_univ_three, hx0]
      · have : q = p₄ := Subtype.ext h'; subst this
        simp only [evalTuple, p₄, toricMonomial_def, toricMonomialUnit_def, Fin.prod_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, hx0, hx2, Units.val_mul]
        rw [hy]
  have hcard_eq : (Finset.univ.image (evalTuple F (polytope21Vertices s t))).card =
      (Finset.univ.image φ).card := by
    refine Finset.card_bij (fun v hv ↦ φ (Classical.choose (Finset.mem_image.mp hv)))
      (fun v hv ↦ Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
      (fun v₁ hv₁ v₂ hv₂ hφ ↦ ?_)
      (fun w hw ↦ ?_)
    · have hspec₁ := (Classical.choose_spec (Finset.mem_image.mp hv₁)).2
      have hspec₂ := (Classical.choose_spec (Finset.mem_image.mp hv₂)).2
      rw [← hspec₁, ← hspec₂]
      exact (h11 _ _).mpr hφ
    · rcases Finset.mem_image.mp hw with ⟨x, _, rfl⟩
      refine ⟨evalTuple F (polytope21Vertices s t) x,
        Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, ?_⟩
      exact (h11 _ _).mp (Classical.choose_spec
        (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))).2
  rw [hcard_eq]
  have himg_eq : Finset.univ.image φ =
      (Finset.univ : Finset Fˣ) ×ˢ
        ((Finset.univ : Finset Fˣ) ×ˢ (Finset.univ.image fun y : Fˣ ↦ y ^ t)) := by
    ext p
    simp only [φ, Finset.mem_product, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x 1, rfl⟩
    · rintro ⟨y, hy⟩
      refine ⟨![p.1, y, p.2.1], ?_⟩
      ext <;> simp [hy]
  rw [himg_eq, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_units, sq]
  have hrng : (Finset.univ.image fun y : Fˣ ↦ y ^ t).card =
      (Fintype.card F - 1) / Nat.gcd t.natAbs (Fintype.card F - 1) := by
    let g := Nat.gcd t.natAbs (Fintype.card F - 1)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ht)
    have hsum : (Finset.univ.image fun y : Fˣ ↦ y ^ t).card * g = Fintype.card F - 1 := by
      calc
        (Finset.univ.image fun y : Fˣ ↦ y ^ t).card * g
            = ∑ _w ∈ Finset.univ.image (fun y : Fˣ ↦ y ^ t), g := by
              rw [Finset.sum_const, smul_eq_mul]
        _ = ∑ w ∈ Finset.univ.image (fun y : Fˣ ↦ y ^ t),
              (Finset.univ.filter fun y : Fˣ ↦ y ^ t = w).card := by
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            obtain ⟨y₀, _, rfl⟩ := Finset.mem_image.mp hw
            exact (card_fiber_unitsPow_of_mem_range F t ⟨y₀, rfl⟩).symm
        _ = (Finset.univ : Finset Fˣ).card :=
            (Finset.card_eq_sum_card_image (fun y : Fˣ ↦ y ^ t) Finset.univ).symm
        _ = Fintype.card F - 1 := by rw [Finset.card_univ, Fintype.card_units]
    exact Nat.eq_div_of_mul_eq_left hg_pos.ne' hsum
  rw [hrng, mul_assoc]

/-- **Proposition `prop:521`**: for $q \ge 3$, $t_1, t_2 \ge 1$, and
$\gcd(s, t_1) = \gcd(s, t_2) = 1$,
the $5$-dimensional toric codes $C_{P^{(2,1)}(s, t_1)}$ and $C_{P^{(2,1)}(s, t_2)}$ are monomially
equivalent if and only if $\gcd(t_1, q - 1) = \gcd(t_2, q - 1)$. -/
theorem isMonomialEquivalent_polytope21_right (hq : 3 ≤ Fintype.card F)
    {s t₁ t₂ : ℤ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    IsMonomialEquivalent
      (toricCode F (polytope21Vertices s t₁))
      (toricCode F (polytope21Vertices s t₂)) ↔
    Nat.gcd t₁.natAbs (Fintype.card F - 1) = Nat.gcd t₂.natAbs (Fintype.card F - 1) := by
  classical
  constructor
  · intro heq
    have hle1 := card_image_evalTuple_le_of_isMonomialEquivalent F
      (by simp [polytope21Vertices_def]) heq
    have hle2 := card_image_evalTuple_le_of_isMonomialEquivalent F
      (by simp [polytope21Vertices_def]) heq.symm
    have heq_card := le_antisymm hle1 hle2
    rw [card_image_evalTuple_polytope21 F (by omega : t₁ ≠ 0),
      card_image_evalTuple_polytope21 F (by omega : t₂ ≠ 0)] at heq_card
    have hq_sub_ne : (Fintype.card F - 1) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (by omega)
    have hdiv_eq := mul_left_cancel₀ hq_sub_ne heq_card
    let g₁ := Nat.gcd t₁.natAbs (Fintype.card F - 1)
    let g₂ := Nat.gcd t₂.natAbs (Fintype.card F - 1)
    have hg₁_dvd : g₁ ∣ Fintype.card F - 1 := Nat.gcd_dvd_right _ _
    have hg₂_dvd : g₂ ∣ Fintype.card F - 1 := Nat.gcd_dvd_right _ _
    have hm1 : g₁ * ((Fintype.card F - 1) / g₁) = Fintype.card F - 1 :=
      Nat.mul_div_cancel' hg₁_dvd
    have hm2 : g₂ * ((Fintype.card F - 1) / g₂) = Fintype.card F - 1 :=
      Nat.mul_div_cancel' hg₂_dvd
    change (Fintype.card F - 1) / g₁ = (Fintype.card F - 1) / g₂ at hdiv_eq
    have hd_pos : 0 < (Fintype.card F - 1) / g₂ :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hg₂_dvd)
        (Nat.pos_of_ne_zero fun h0 ↦ by
          have : Fintype.card F - 1 = 0 := (Nat.gcd_eq_zero_iff.mp h0).2; omega)
    rw [hdiv_eq] at hm1
    exact mul_right_cancel₀ hd_pos.ne' (hm1.trans hm2.symm)
  · intro hgcd
    obtain ⟨ey, hey⟩ := exists_equiv_zpow_eq_of_gcd_eq F hgcd
    let e : (Fin 3 → Fˣ) ≃ (Fin 3 → Fˣ) :=
      { toFun := fun x ↦ ![x 0, ey (x 1), x 2]
        invFun := fun y ↦ ![y 0, ey.symm (y 1), y 2]
        left_inv := fun x ↦ by ext i; fin_cases i <;> simp
        right_inv := fun y ↦ by ext i; fin_cases i <;> simp }
    let u : (Fin 3 → Fˣ) → Fˣ := fun _ ↦ 1
    let mapPt : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun p ↦
      if p = ![s, t₁, 1] then ![s, t₂, 1] else p
    let invPt : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun q ↦
      if q = ![s, t₂, 1] then ![s, t₁, 1] else q
    have h0_1 : (![0, 0, 0] : Fin 3 → ℤ) ≠ ![s, t₁, 1] := fun h ↦ by
      have := congrFun h 2; simp at this
    have h1_1 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![s, t₁, 1] := fun h ↦ by
      have := congrFun h 2; simp at this
    have h001_1 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![s, t₁, 1] := fun h ↦ by
      have := congrFun h 1; simp at this; omega
    have hm1_1 : (![-1, 0, 0] : Fin 3 → ℤ) ≠ ![s, t₁, 1] := fun h ↦ by
      have := congrFun h 2; simp at this
    have h0_2 : (![0, 0, 0] : Fin 3 → ℤ) ≠ ![s, t₂, 1] := fun h ↦ by
      have := congrFun h 2; simp at this
    have h1_2 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![s, t₂, 1] := fun h ↦ by
      have := congrFun h 2; simp at this
    have h001_2 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![s, t₂, 1] := fun h ↦ by
      have := congrFun h 1; simp at this; omega
    have hm1_2 : (![-1, 0, 0] : Fin 3 → ℤ) ≠ ![s, t₂, 1] := fun h ↦ by
      have := congrFun h 2; simp at this
    have hinv_map : ∀ v : Fin 3 → ℤ,
        v = ![0, 0, 0] ∨ v = ![1, 0, 0] ∨ v = ![0, 0, 1] ∨ v = ![-1, 0, 0] ∨ v = ![s, t₁, 1] →
        invPt (mapPt v) = v := by
      rintro v (rfl | rfl | rfl | rfl | rfl)
      · simp only [mapPt, invPt, h0_1, h0_2, ite_false]
      · simp only [mapPt, invPt, h1_1, h1_2, ite_false]
      · simp only [mapPt, invPt, h001_1, h001_2, ite_false]
      · simp only [mapPt, invPt, hm1_1, hm1_2, ite_false]
      · simp only [mapPt, invPt, ite_true]
    have hmap_inv : ∀ v : Fin 3 → ℤ,
        v = ![0, 0, 0] ∨ v = ![1, 0, 0] ∨ v = ![0, 0, 1] ∨ v = ![-1, 0, 0] ∨ v = ![s, t₂, 1] →
        mapPt (invPt v) = v := by
      rintro v (rfl | rfl | rfl | rfl | rfl)
      · simp only [mapPt, invPt, h0_2, h0_1, ite_false]
      · simp only [mapPt, invPt, h1_2, h1_1, ite_false]
      · simp only [mapPt, invPt, h001_2, h001_1, ite_false]
      · simp only [mapPt, invPt, hm1_2, hm1_1, ite_false]
      · simp only [mapPt, invPt, ite_true]
    let σ : polytope21Vertices s t₁ ≃ polytope21Vertices s t₂ :=
      { toFun := fun p ↦ ⟨mapPt p.1, by
          have hp := p.2
          simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
          rcases hp with h | h | h | h | h <;> rw [h] <;>
            simp [mapPt, h0_1, h1_1, h001_1, hm1_1]⟩
        invFun := fun q ↦ ⟨invPt q.1, by
          have hq := q.2
          simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with h | h | h | h | h <;> rw [h] <;>
            simp [invPt, h0_2, h1_2, h001_2, hm1_2]⟩
        left_inv := fun p ↦
          Subtype.ext (hinv_map p.1 (by simpa [polytope21Vertices_def] using p.2))
        right_inv := fun q ↦
          Subtype.ext (hmap_inv q.1 (by simpa [polytope21Vertices_def] using q.2)) }
    refine isMonomialEquivalent_toricCode_of_row_equiv u e σ fun p x ↦ ?_
    have hp := p.2
    simp only [polytope21Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h | h | h
    · have hp_eq : p = ⟨![0, 0, 0], by simp [polytope21Vertices_def]⟩ := Subtype.ext h
      subst hp_eq
      simp [u, σ, mapPt, h0_1, toricMonomialUnit_def, Fin.prod_univ_three]
    · have hp_eq : p = ⟨![1, 0, 0], by simp [polytope21Vertices_def]⟩ := Subtype.ext h
      subst hp_eq
      simp [u, σ, mapPt, h1_1, e, toricMonomialUnit_def, Fin.prod_univ_three]
    · have hp_eq : p = ⟨![0, 0, 1], by simp [polytope21Vertices_def]⟩ := Subtype.ext h
      subst hp_eq
      simp [u, σ, mapPt, h001_1, e, toricMonomialUnit_def, Fin.prod_univ_three]
    · have hp_eq : p = ⟨![-1, 0, 0], by simp [polytope21Vertices_def]⟩ := Subtype.ext h
      subst hp_eq
      simp [u, σ, mapPt, hm1_1, e, toricMonomialUnit_def, Fin.prod_univ_three]
    · have hp_eq : p = ⟨![s, t₁, 1], by simp [polytope21Vertices_def]⟩ := Subtype.ext h
      subst hp_eq
      have hy_eq : (ey.symm (x 1)) ^ t₁ = (x 1) ^ t₂ := by
        have h1 := hey (ey.symm (x 1))
        rw [Equiv.apply_symm_apply] at h1
        exact h1.symm
      have hσ_val : (σ ⟨![s, t₁, 1], by simp [polytope21Vertices_def]⟩).1 = ![s, t₂, 1] := by
        simp [σ, mapPt]
      rw [hσ_val]
      simp only [toricMonomial_def, toricMonomialUnit_def, Fin.prod_univ_three]
      change (u (e.symm x) : F) *
          ((e.symm x 0 ^ s * e.symm x 1 ^ t₁ * e.symm x 2 ^ (1 : ℤ) : Fˣ) : F) =
        ((x 0 ^ s * x 1 ^ t₂ * x 2 ^ (1 : ℤ) : Fˣ) : F)
      have he0 : e.symm x 0 = x 0 := rfl
      have he1 : e.symm x 1 = ey.symm (x 1) := rfl
      have he2 : e.symm x 2 = x 2 := rfl
      rw [he0, he1, he2, hy_eq]
      simp only [u, Units.val_one, one_mul]

end ColumnImageInvariant


lemma laurent1_eq_zero_of_three_roots {F : Type*} [Field F] (a b c : F)
    {x₁ x₂ x₃ : Fˣ} (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (hr1 : a + b * (x₁ : F) + c * (x₁ : F)⁻¹ = 0)
    (hr2 : a + b * (x₂ : F) + c * (x₂ : F)⁻¹ = 0)
    (hr3 : a + b * (x₃ : F) + c * (x₃ : F)⁻¹ = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hx1 : (x₁ : F) ≠ 0 := Units.ne_zero _
  have hx2 : (x₂ : F) ≠ 0 := Units.ne_zero _
  have hx3 : (x₃ : F) ≠ 0 := Units.ne_zero _
  have h12' : (x₁ : F) ≠ (x₂ : F) := fun h ↦ h12 (Units.ext h)
  have h13' : (x₁ : F) ≠ (x₃ : F) := fun h ↦ h13 (Units.ext h)
  have h23' : (x₂ : F) ≠ (x₃ : F) := fun h ↦ h23 (Units.ext h)
  have hq1 : b * (x₁ : F) ^ 2 + a * (x₁ : F) + c = 0 := by
    have := congrArg (· * (x₁ : F)) hr1
    field_simp [hx1] at this
    linear_combination this
  have hq2 : b * (x₂ : F) ^ 2 + a * (x₂ : F) + c = 0 := by
    have := congrArg (· * (x₂ : F)) hr2
    field_simp [hx2] at this
    linear_combination this
  have hq3 : b * (x₃ : F) ^ 2 + a * (x₃ : F) + c = 0 := by
    have := congrArg (· * (x₃ : F)) hr3
    field_simp [hx3] at this
    linear_combination this
  have hd12 : (x₁ : F) - (x₂ : F) ≠ 0 := sub_ne_zero.mpr h12'
  have hd13 : (x₁ : F) - (x₃ : F) ≠ 0 := sub_ne_zero.mpr h13'
  have hd23 : (x₂ : F) - (x₃ : F) ≠ 0 := sub_ne_zero.mpr h23'
  have hl12 : b * ((x₁ : F) + (x₂ : F)) + a = 0 := by
    apply mul_left_cancel₀ hd12
    rw [mul_zero]
    linear_combination hq1 - hq2
  have hl13 : b * ((x₁ : F) + (x₃ : F)) + a = 0 := by
    apply mul_left_cancel₀ hd13
    rw [mul_zero]
    linear_combination hq1 - hq3
  have hb0 : b = 0 := by
    apply mul_left_cancel₀ hd23
    rw [mul_zero]
    linear_combination hl12 - hl13
  have ha0 : a = 0 := by linear_combination hl12 - ((x₁ : F) + (x₂ : F)) * hb0
  have hc0 : c = 0 := by linear_combination hq1 - (x₁ : F) ^ 2 * hb0 - (x₁ : F) * ha0
  exact ⟨ha0, hb0, hc0⟩

lemma exists_three_units {F : Type*} [Field F] [Fintype F] (hq : 4 ≤ Fintype.card F) :
    ∃ x₁ x₂ x₃ : Fˣ, x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ := by
  classical
  have hcard : 3 ≤ (Finset.univ : Finset Fˣ).card := by
    rw [Finset.card_univ, Fintype.card_units]; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  rw [Finset.card_eq_three] at hS_card
  obtain ⟨x₁, x₂, x₃, h12, h13, h23, _⟩ := hS_card
  exact ⟨x₁, x₂, x₃, h12, h13, h23⟩

lemma bezout_zpow_surjective {F : Type*} [Field F]
    {s t : ℤ} (hgcd : Nat.gcd s.natAbs t.natAbs = 1) (w : Fˣ) :
    ∃ x y : Fˣ, x ^ s * y ^ t = w := by
  have hbez : (1 : ℤ) = (s.natAbs : ℤ) * Nat.gcdA s.natAbs t.natAbs +
      (t.natAbs : ℤ) * Nat.gcdB s.natAbs t.natAbs := by
    have := Nat.gcd_eq_gcd_ab s.natAbs t.natAbs
    rw [hgcd, Nat.cast_one] at this
    exact this
  let u : ℤ := if 0 ≤ s then Nat.gcdA s.natAbs t.natAbs else -Nat.gcdA s.natAbs t.natAbs
  let v : ℤ := if 0 ≤ t then Nat.gcdB s.natAbs t.natAbs else -Nat.gcdB s.natAbs t.natAbs
  have hu : s * u = (s.natAbs : ℤ) * Nat.gcdA s.natAbs t.natAbs := by
    dsimp only [u]; split_ifs with hs0
    · rw [Int.natAbs_of_nonneg hs0]
    · push Not at hs0; rw [Int.ofNat_natAbs_of_nonpos hs0.le]; ring
  have hv : t * v = (t.natAbs : ℤ) * Nat.gcdB s.natAbs t.natAbs := by
    dsimp only [v]; split_ifs with ht0
    · rw [Int.natAbs_of_nonneg ht0]
    · push Not at ht0; rw [Int.ofNat_natAbs_of_nonpos ht0.le]; ring
  refine ⟨w ^ u, w ^ v, ?_⟩
  rw [← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm u s, mul_comm v t,
    hu, hv, ← hbez, zpow_one]

lemma mobius_units_monomial {F : Type*} [Field F]
    (d₀ f₀ d₁ f₁ : F)
    (hden : ∀ w : Fˣ, d₀ + f₀ * (w : F) ≠ 0)
    (hnum : ∀ w : Fˣ, d₁ + f₁ * (w : F) ≠ 0)
    (hnonconst : ∃ w₁ w₂ : Fˣ,
      (d₁ + f₁ * (w₁ : F)) / (d₀ + f₀ * (w₁ : F)) ≠
        (d₁ + f₁ * (w₂ : F)) / (d₀ + f₀ * (w₂ : F))) :
    ∃ (lam : Fˣ) (eps : ℤ), (eps = 1 ∨ eps = -1) ∧
      ∀ w : Fˣ, (d₁ + f₁ * (w : F)) / (d₀ + f₀ * (w : F)) = (lam : F) * ((w ^ eps : Fˣ) : F) := by
  have hzero_or : ∀ a b : F, (∀ w : Fˣ, a + b * (w : F) ≠ 0) → a = 0 ∨ b = 0 := by
    intro a b hab
    by_contra hboth
    push Not at hboth
    let w₀ : Fˣ :=
      Units.mk0 (-a * b⁻¹) (mul_ne_zero (neg_ne_zero.mpr hboth.1) (inv_ne_zero hboth.2))
    apply hab w₀
    simp only [w₀, Units.val_mk0]
    field_simp [hboth.2]; ring
  rcases hzero_or d₀ f₀ hden with hd₀ | hf₀ <;> rcases hzero_or d₁ f₁ hnum with hd₁ | hf₁
  · exfalso
    obtain ⟨w₁, w₂, hne⟩ := hnonconst
    have hf₀_ne : f₀ ≠ 0 := fun h ↦ by have := hden 1; simp [hd₀, h] at this
    have hf₁_ne : f₁ ≠ 0 := fun h ↦ by have := hnum 1; simp [hd₁, h] at this
    apply hne
    simp only [hd₀, hd₁, zero_add]
    field_simp [hf₀_ne, hf₁_ne, Units.ne_zero w₁, Units.ne_zero w₂]
  · have hf₀_ne : f₀ ≠ 0 := fun h ↦ by have := hden 1; simp [hd₀, h] at this
    have hd₁_ne : d₁ ≠ 0 := fun h ↦ by have := hnum 1; simp [h, hf₁] at this
    refine ⟨Units.mk0 (d₁ * f₀⁻¹) (mul_ne_zero hd₁_ne (inv_ne_zero hf₀_ne)), -1, Or.inr rfl, ?_⟩
    intro w
    simp only [hd₀, hf₁, zero_add, zero_mul, add_zero, Units.val_mk0, zpow_neg, zpow_one,
      Units.val_inv_eq_inv_val]
    field_simp [hf₀_ne, Units.ne_zero w]
  · have hd₀_ne : d₀ ≠ 0 := fun h ↦ by have := hden 1; simp [h, hf₀] at this
    have hf₁_ne : f₁ ≠ 0 := fun h ↦ by have := hnum 1; simp [hd₁, h] at this
    refine ⟨Units.mk0 (f₁ * d₀⁻¹) (mul_ne_zero hf₁_ne (inv_ne_zero hd₀_ne)), 1, Or.inl rfl, ?_⟩
    intro w
    simp only [hf₀, hd₁, zero_mul, add_zero, zero_add, Units.val_mk0, zpow_one]
    field_simp [hd₀_ne]
  · exfalso
    obtain ⟨w₁, w₂, hne⟩ := hnonconst
    apply hne
    simp only [hf₀, hf₁, zero_mul, add_zero]

lemma units_rat_laurent_monomial {F : Type*} [Field F] [Fintype F]
    (hq : 6 ≤ Fintype.card F) (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : F)
    (hA0_ne : ∀ x : Fˣ, a₀ + b₀ * (x : F) + c₀ * (x : F)⁻¹ ≠ 0)
    (hrel : ∀ x : Fˣ,
      (a₁ + b₁ * (x : F) + c₁ * (x : F)⁻¹) * (a₂ + b₂ * (x : F) + c₂ * (x : F)⁻¹) =
        (a₀ + b₀ * (x : F) + c₀ * (x : F)⁻¹) ^ 2)
    (hinj : Function.Injective fun x : Fˣ ↦
      (a₁ + b₁ * (x : F) + c₁ * (x : F)⁻¹) / (a₀ + b₀ * (x : F) + c₀ * (x : F)⁻¹)) :
    ∃ (lam : Fˣ) (eps : ℤ), (eps = 1 ∨ eps = -1) ∧
      ∀ x : Fˣ, (a₁ + b₁ * (x : F) + c₁ * (x : F)⁻¹) /
        (a₀ + b₀ * (x : F) + c₀ * (x : F)⁻¹) = (lam : F) * ((x ^ eps : Fˣ) : F) := by
  classical
  -- Consider the cleared-denominator degree `≤ 2` polynomials `Qᵢ(T) = bᵢ T^2 + aᵢ T + cᵢ`.
  -- Since `|Fˣ| = q - 1 ≥ 5`, `Q₁(x)/Q₀(x)` has at most 3 bad points in `Fˣ`, forcing
  -- either `(u₂, u₃) = (0, 0)` or `(u₁, u₂) = (0, 0)`, reducing to a Möbius map `λ x^{±1}`.
  let Q₀ : F[X] :=
    Polynomial.C b₀ * Polynomial.X ^ 2 + Polynomial.C a₀ * Polynomial.X + Polynomial.C c₀
  let Q₁ : F[X] :=
    Polynomial.C b₁ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C c₁
  let Q₂ : F[X] :=
    Polynomial.C b₂ * Polynomial.X ^ 2 + Polynomial.C a₂ * Polynomial.X + Polynomial.C c₂
  have hQ_eval : ∀ (a b c : F) (x : Fˣ),
      Polynomial.eval (x : F)
        (Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C c) =
        (x : F) * (a + b * (x : F) + c * (x : F)⁻¹) := fun a b c x ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    field_simp [Units.ne_zero x]; ring
  have hQ0_ne : ∀ x : Fˣ, Polynomial.eval (x : F) Q₀ ≠ 0 := fun x ↦ by
    dsimp only [Q₀]; rw [hQ_eval]
    exact mul_ne_zero (Units.ne_zero x) (hA0_ne x)
  have hQ_rel : ∀ x : Fˣ,
      Polynomial.eval (x : F) (Q₁ * Q₂ - Q₀ ^ 2) = 0 := fun x ↦ by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow]
    dsimp only [Q₀, Q₁, Q₂]
    rw [hQ_eval, hQ_eval, hQ_eval]
    have h := hrel x
    calc
      ((x : F) * (a₁ + b₁ * (x : F) + c₁ * (x : F)⁻¹)) *
          ((x : F) * (a₂ + b₂ * (x : F) + c₂ * (x : F)⁻¹)) -
          ((x : F) * (a₀ + b₀ * (x : F) + c₀ * (x : F)⁻¹)) ^ 2
          = (x : F) ^ 2 * ((a₁ + b₁ * (x : F) + c₁ * (x : F)⁻¹) *
              (a₂ + b₂ * (x : F) + c₂ * (x : F)⁻¹) -
              (a₀ + b₀ * (x : F) + c₀ * (x : F)⁻¹) ^ 2) := by ring
      _ = 0 := by rw [h, sub_self, mul_zero]
  have hA1_ne : ∀ x : Fˣ, a₁ + b₁ * (x : F) + c₁ * (x : F)⁻¹ ≠ 0 := by
    intro x h0
    have h := hrel x
    rw [h0, zero_mul] at h
    exact pow_ne_zero 2 (hA0_ne x) h.symm
  have hQ1_ne : ∀ x : Fˣ, Polynomial.eval (x : F) Q₁ ≠ 0 := fun x ↦ by
    dsimp only [Q₁]; rw [hQ_eval]
    exact mul_ne_zero (Units.ne_zero x) (hA1_ne x)
  let u₁ : F := b₁ * a₀ - b₀ * a₁
  let u₂ : F := b₁ * c₀ - b₀ * c₁
  let u₃ : F := a₁ * c₀ - a₀ * c₁
  have hcross : ∀ x y : Fˣ,
      (a₁ + b₁ * (x : F) + c₁ * (x : F)⁻¹) * (a₀ + b₀ * (y : F) + c₀ * (y : F)⁻¹) -
      (a₀ + b₀ * (x : F) + c₀ * (x : F)⁻¹) * (a₁ + b₁ * (y : F) + c₁ * (y : F)⁻¹) =
        ((x : F) - (y : F)) * ((x : F) * (y : F))⁻¹ *
          (u₁ * (x : F) * (y : F) + u₂ * ((x : F) + (y : F)) + u₃) := by
    intro x y
    dsimp only [u₁, u₂, u₃]
    field_simp [Units.ne_zero x, Units.ne_zero y]
    ring
  have hu_ne : u₁ ≠ 0 ∨ u₂ ≠ 0 ∨ u₃ ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨x₁, x₂, _, h12, _, _⟩ := exists_three_units (by omega : 4 ≤ Fintype.card F)
    apply h12
    apply hinj
    dsimp only
    rw [div_eq_div_iff (hA0_ne x₁) (hA0_ne x₂)]
    have hc := hcross x₁ x₂
    rw [hall.1, hall.2.1, hall.2.2] at hc
    simp only [zero_mul, add_zero, mul_zero] at hc
    exact (sub_eq_zero.mp hc).trans (mul_comm _ _)
  have hLy_no_other : ∀ x y : Fˣ, x ≠ y →
      (u₁ * (y : F) + u₂) * (x : F) + (u₂ * (y : F) + u₃) ≠ 0 := by
    intro x y hxy hL
    apply hxy
    apply hinj
    dsimp only
    rw [div_eq_div_iff (hA0_ne x) (hA0_ne y)]
    have hc := hcross x y
    have hL' : u₁ * (x : F) * (y : F) + u₂ * ((x : F) + (y : F)) + u₃ = 0 := by
      linear_combination hL
    rw [hL', mul_zero] at hc
    exact (sub_eq_zero.mp hc).trans (mul_comm _ _)
  have h_case_or : (u₂ = 0 ∧ u₃ = 0) ∨ (u₁ = 0 ∧ u₂ = 0) := by
    by_cases hu12 : u₁ = 0 ∧ u₂ = 0
    · exact Or.inr hu12
    · left
      have h_no_sym2 : ¬ (u₁ = 0 ∧ u₃ = 0) := by
        rintro ⟨hu1, hu3⟩
        have hu2 : u₂ ≠ 0 := fun h ↦ hu12 ⟨hu1, h⟩
        have hchar2 : (2 : F) = 0 := by
          by_contra h2
          obtain ⟨y, _, _, _, _, _⟩ := exists_three_units (by omega : 4 ≤ Fintype.card F)
          have hneg_ne : -y ≠ y := fun h ↦ by
            have h1 : (2 : F) * (y : F) = 0 := by
              have := congrArg Units.val h
              simp only [Units.val_neg] at this
              linear_combination -this
            exact h2 ((mul_eq_zero.mp h1).resolve_right (Units.ne_zero y))
          have hL0 := hLy_no_other (-y) y hneg_ne
          rw [hu1, hu3] at hL0
          simp only [zero_mul, zero_add, add_zero, Units.val_neg] at hL0
          apply hL0; ring
        have ha₀0 : a₀ = 0 := by
          by_contra ha0
          apply hu2
          dsimp only [u₂]
          have hb1 : b₁ = b₀ * a₁ * a₀⁻¹ := by
            have := sub_eq_zero.mp hu1; field_simp [ha0]; linear_combination this
          have hc1 : c₁ = c₀ * a₁ * a₀⁻¹ := by
            have := sub_eq_zero.mp hu3; field_simp [ha0]; linear_combination -this
          rw [hb1, hc1]; ring
        have ha₁0 : a₁ = 0 := by
          by_cases hb0 : b₀ = 0
          · have hc0 : c₀ ≠ 0 := fun h ↦ by have := hA0_ne 1; simp [ha₀0, hb0, h] at this
            have := sub_eq_zero.mp hu3
            simp [ha₀0] at this
            exact this.resolve_right hc0
          · have h := sub_eq_zero.mp hu1
            rw [ha₀0, mul_zero] at h
            exact (mul_eq_zero.mp h.symm).resolve_left hb0
        have hsq_surj : ∀ w : Fˣ, ∃ x : Fˣ, x ^ 2 = w := by
          intro w
          obtain ⟨p, hcharp, n, hp_prime, hcard_eq⟩ := FiniteField.card' F
          have : CharP F p := hcharp
          have hp2 : p = 2 := by
            by_contra hp_ne2
            have hcop_p2 : Nat.Coprime p 2 :=
              (hp_prime.coprime_iff_not_dvd).mpr fun h2p ↦
                hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2p)
            have hbez := Nat.gcd_eq_gcd_ab p 2
            rw [hcop_p2, Nat.cast_one] at hbez
            have h10 : (1 : F) = 0 := by
              have hcast := congrArg (Int.cast : ℤ → F) hbez
              simp [hchar2] at hcast
            exact one_ne_zero h10
          have hodd : Odd (Fintype.card F - 1) := by
            have hn1 : 1 ≤ (n : ℕ) := n.2
            have hpow2 : 2 ^ (n : ℕ) = 2 * 2 ^ ((n : ℕ) - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
            have hpos : 1 ≤ 2 ^ ((n : ℕ) - 1) := Nat.one_le_two_pow
            rw [hcard_eq, hp2, hpow2]
            refine ⟨2 ^ ((n : ℕ) - 1) - 1, ?_⟩
            omega
          have hgcd_eq : Nat.gcd (1 : ℤ).natAbs (Fintype.card F - 1) =
              Nat.gcd (2 : ℤ).natAbs (Fintype.card F - 1) := by
            have h2c : Nat.Coprime 2 (Fintype.card F - 1) := Nat.coprime_two_left.mpr hodd
            change Nat.gcd 1 (Fintype.card F - 1) = Nat.gcd 2 (Fintype.card F - 1)
            rw [h2c, Nat.gcd_one_left]
          obtain ⟨ey, hey⟩ := exists_equiv_zpow_eq_of_gcd_eq F hgcd_eq
          refine ⟨ey w, ?_⟩
          simpa using hey w
        have hb0_or_c0 : b₀ = 0 ∨ c₀ = 0 := by
          by_contra hbc
          push Not at hbc
          obtain ⟨x, hx⟩ :=
            hsq_surj (Units.mk0 (c₀ * b₀⁻¹) (mul_ne_zero hbc.2 (inv_ne_zero hbc.1)))
          apply hA0_ne x
          have hx' : (x : F) ^ 2 = c₀ * b₀⁻¹ := by
            have := congrArg Units.val hx
            simpa using this
          rw [ha₀0, zero_add]
          have hmul : (x : F) * (b₀ * (x : F) + c₀ * (x : F)⁻¹) = b₀ * (x : F) ^ 2 + c₀ := by
            field_simp [Units.ne_zero x]
          have h0 : b₀ * (x : F) ^ 2 + c₀ = 0 := by
            rw [hx']
            field_simp [hbc.1]
            calc
              c₀ * (1 + 1) = c₀ * (2 : F) := by ring
              _ = 0 := by rw [hchar2, mul_zero]
          rw [h0] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left (Units.ne_zero x)
        have hb1_or_c1 : b₁ = 0 ∨ c₁ = 0 := by
          by_contra hbc
          push Not at hbc
          obtain ⟨x, hx⟩ :=
            hsq_surj (Units.mk0 (c₁ * b₁⁻¹) (mul_ne_zero hbc.2 (inv_ne_zero hbc.1)))
          apply hA1_ne x
          have hx' : (x : F) ^ 2 = c₁ * b₁⁻¹ := by
            have := congrArg Units.val hx
            simpa using this
          rw [ha₁0, zero_add]
          have hmul : (x : F) * (b₁ * (x : F) + c₁ * (x : F)⁻¹) = b₁ * (x : F) ^ 2 + c₁ := by
            field_simp [Units.ne_zero x]
          have h0 : b₁ * (x : F) ^ 2 + c₁ = 0 := by
            rw [hx']
            field_simp [hbc.1]
            calc
              c₁ * (1 + 1) = c₁ * (2 : F) := by ring
              _ = 0 := by rw [hchar2, mul_zero]
          rw [h0] at hmul
          exact (mul_eq_zero.mp hmul).resolve_left (Units.ne_zero x)
        apply hu2
        dsimp only [u₂]
        rcases hb0_or_c0 with hb0 | hc0 <;> rcases hb1_or_c1 with hb1 | hc1
        · simp [hb0, hb1]
        · exfalso
          have hc0 : c₀ ≠ 0 := fun h ↦ by have := hA0_ne 1; simp [ha₀0, hb0, h] at this
          have hb1 : b₁ ≠ 0 := fun h ↦ by have := hA1_ne 1; simp [ha₁0, h, hc1] at this
          obtain ⟨p, hcharp, n, hp_prime, hcard_eq⟩ := FiniteField.card' F
          have : CharP F p := hcharp
          have hp2 : p = 2 := by
            by_contra hp_ne2
            have hcop_p2 : Nat.Coprime p 2 :=
              (hp_prime.coprime_iff_not_dvd).mpr fun h2p ↦
                hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2p)
            have hbez := Nat.gcd_eq_gcd_ab p 2
            rw [hcop_p2, Nat.cast_one] at hbez
            have h10 : (1 : F) = 0 := by
              have hcast := congrArg (Int.cast : ℤ → F) hbez
              simp [hchar2] at hcast
            exact one_ne_zero h10
          have hn_ge3 : 3 ≤ (n : ℕ) := by
            by_contra hn_lt3
            have hn_le2 : (n : ℕ) ≤ 2 := by omega
            have hle4 : 2 ^ (n : ℕ) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hn_le2
            rw [hcard_eq, hp2] at hq
            omega
          have hcard_ge7 : 7 ≤ Fintype.card Fˣ := by
            rw [Fintype.card_units, hcard_eq, hp2]
            have hge8 : 2 ^ 3 ≤ 2 ^ (n : ℕ) := Nat.pow_le_pow_right (by decide) hn_ge3
            omega
          let P : F[X] :=
            Polynomial.C (b₁ * b₂) * Polynomial.X ^ 4 +
            Polynomial.C (b₁ * a₂) * Polynomial.X ^ 3 +
            Polynomial.C (b₁ * c₂) * Polynomial.X ^ 2 +
            Polynomial.C (-(c₀ ^ 2))
          have hp_ne : P ≠ 0 := by
            intro h0
            have hev := congrArg (Polynomial.eval 0) h0
            simp [P, hc0] at hev
          have hdeg : P.natDegree ≤ 4 := by
            dsimp only [P]
            have d1 : (Polynomial.C (b₁ * b₂) * Polynomial.X ^ 4).natDegree ≤ 4 :=
              Polynomial.natDegree_C_mul_X_pow_le _ 4
            have d2 : (Polynomial.C (b₁ * a₂) * Polynomial.X ^ 3).natDegree ≤ 3 :=
              Polynomial.natDegree_C_mul_X_pow_le _ 3
            have d3 : (Polynomial.C (b₁ * c₂) * Polynomial.X ^ 2).natDegree ≤ 2 :=
              Polynomial.natDegree_C_mul_X_pow_le _ 2
            have d4 : (Polynomial.C (-(c₀ ^ 2))).natDegree = 0 := Polynomial.natDegree_C _
            have da := Polynomial.natDegree_add_le
              (Polynomial.C (b₁ * b₂) * Polynomial.X ^ 4 +
                Polynomial.C (b₁ * a₂) * Polynomial.X ^ 3 +
                Polynomial.C (b₁ * c₂) * Polynomial.X ^ 2)
              (Polynomial.C (-(c₀ ^ 2)))
            have db := Polynomial.natDegree_add_le
              (Polynomial.C (b₁ * b₂) * Polynomial.X ^ 4 +
                Polynomial.C (b₁ * a₂) * Polynomial.X ^ 3)
              (Polynomial.C (b₁ * c₂) * Polynomial.X ^ 2)
            have dc := Polynomial.natDegree_add_le
              (Polynomial.C (b₁ * b₂) * Polynomial.X ^ 4)
              (Polynomial.C (b₁ * a₂) * Polynomial.X ^ 3)
            omega
          have hroot : ∀ x : Fˣ, (x : F) ∈ P.roots.toFinset := by
            intro x
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
            have hr := hrel x
            simp only [ha₀0, ha₁0, hb0, hc1, zero_add, zero_mul, add_zero] at hr
            simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X]
            have hx0 : (x : F) ≠ 0 := Units.ne_zero x
            have hr' := congrArg (· * (x : F) ^ 2) hr
            field_simp [hx0] at hr'
            linear_combination hr'
          have hle_deg : Fintype.card Fˣ ≤ 4 := by
            have hle_card : Fintype.card Fˣ ≤ P.roots.toFinset.card := by
              rw [← Finset.card_univ]
              refine Finset.card_le_card_of_injOn (fun x : Fˣ ↦ (x : F))
                (fun x _ ↦ hroot x) (fun _ _ _ _ h ↦ Units.ext h)
            exact hle_card.trans ((Multiset.toFinset_card_le _).trans
              ((Polynomial.card_roots' P).trans hdeg))
          omega
        · exfalso
          have hb0 : b₀ ≠ 0 := fun h ↦ by have := hA0_ne 1; simp [ha₀0, h, hc0] at this
          have hc1 : c₁ ≠ 0 := fun h ↦ by have := hA1_ne 1; simp [ha₁0, hb1, h] at this
          obtain ⟨p, hcharp, n, hp_prime, hcard_eq⟩ := FiniteField.card' F
          have : CharP F p := hcharp
          have hp2 : p = 2 := by
            by_contra hp_ne2
            have hcop_p2 : Nat.Coprime p 2 :=
              (hp_prime.coprime_iff_not_dvd).mpr fun h2p ↦
                hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2p)
            have hbez := Nat.gcd_eq_gcd_ab p 2
            rw [hcop_p2, Nat.cast_one] at hbez
            have h10 : (1 : F) = 0 := by
              have hcast := congrArg (Int.cast : ℤ → F) hbez
              simp [hchar2] at hcast
            exact one_ne_zero h10
          have hn_ge3 : 3 ≤ (n : ℕ) := by
            by_contra hn_lt3
            have hn_le2 : (n : ℕ) ≤ 2 := by omega
            have hle4 : 2 ^ (n : ℕ) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) hn_le2
            rw [hcard_eq, hp2] at hq
            omega
          have hcard_ge7 : 7 ≤ Fintype.card Fˣ := by
            rw [Fintype.card_units, hcard_eq, hp2]
            have hge8 : 2 ^ 3 ≤ 2 ^ (n : ℕ) := Nat.pow_le_pow_right (by decide) hn_ge3
            omega
          let P : F[X] :=
            Polynomial.C (b₀ ^ 2) * Polynomial.X ^ 4 +
            Polynomial.C (-(c₁ * b₂)) * Polynomial.X ^ 2 +
            Polynomial.C (-(c₁ * a₂)) * Polynomial.X +
            Polynomial.C (-(c₁ * c₂))
          have hp_ne : P ≠ 0 := by
            intro h0
            have hcoeff4 := congrArg (fun q : F[X] ↦ q.coeff 4) h0
            simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hcoeff4
            norm_num at hcoeff4
            exact hb0 hcoeff4
          have hdeg : P.natDegree ≤ 4 := by
            dsimp only [P]
            have d1 : (Polynomial.C (b₀ ^ 2) * Polynomial.X ^ 4).natDegree ≤ 4 :=
              Polynomial.natDegree_C_mul_X_pow_le _ 4
            have d2 : (Polynomial.C (-(c₁ * b₂)) * Polynomial.X ^ 2).natDegree ≤ 2 :=
              Polynomial.natDegree_C_mul_X_pow_le _ 2
            have d3 : (Polynomial.C (-(c₁ * a₂)) * Polynomial.X).natDegree ≤ 1 := by
              simpa using Polynomial.natDegree_C_mul_X_pow_le (-(c₁ * a₂)) 1
            have d4 : (Polynomial.C (-(c₁ * c₂))).natDegree = 0 := Polynomial.natDegree_C _
            have da := Polynomial.natDegree_add_le
              (Polynomial.C (b₀ ^ 2) * Polynomial.X ^ 4 +
                Polynomial.C (-(c₁ * b₂)) * Polynomial.X ^ 2 +
                Polynomial.C (-(c₁ * a₂)) * Polynomial.X)
              (Polynomial.C (-(c₁ * c₂)))
            have db := Polynomial.natDegree_add_le
              (Polynomial.C (b₀ ^ 2) * Polynomial.X ^ 4 +
                Polynomial.C (-(c₁ * b₂)) * Polynomial.X ^ 2)
              (Polynomial.C (-(c₁ * a₂)) * Polynomial.X)
            have dc := Polynomial.natDegree_add_le
              (Polynomial.C (b₀ ^ 2) * Polynomial.X ^ 4)
              (Polynomial.C (-(c₁ * b₂)) * Polynomial.X ^ 2)
            omega
          have hroot : ∀ x : Fˣ, (x : F) ∈ P.roots.toFinset := by
            intro x
            rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot]
            have hr := hrel x
            simp only [ha₀0, ha₁0, hc0, hb1, zero_add, zero_mul, add_zero] at hr
            simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_C, Polynomial.eval_X]
            have hx0 : (x : F) ≠ 0 := Units.ne_zero x
            have hr' := congrArg (· * (x : F) ^ 2) hr
            field_simp [hx0] at hr'
            linear_combination -hr'
          have hle_deg : Fintype.card Fˣ ≤ 4 := by
            have hle_card : Fintype.card Fˣ ≤ P.roots.toFinset.card := by
              rw [← Finset.card_univ]
              refine Finset.card_le_card_of_injOn (fun x : Fˣ ↦ (x : F))
                (fun x _ ↦ hroot x) (fun _ _ _ _ h ↦ Units.ext h)
            exact hle_card.trans ((Multiset.toFinset_card_le _).trans
              ((Polynomial.card_roots' P).trans hdeg))
          omega
        · simp [hc0, hc1]
      have hgood_imp : ∀ y : Fˣ, u₁ * (y : F) + u₂ ≠ 0 →
          u₁ * (y : F) ^ 2 + (2 : F) * u₂ * (y : F) + u₃ ≠ 0 →
          u₂ * (y : F) + u₃ = 0 := by
        intro y hden_y hne_y
        by_contra hnum_y
        let x₀ : Fˣ := Units.mk0 (-(u₂ * (y : F) + u₃) * (u₁ * (y : F) + u₂)⁻¹)
          (mul_ne_zero (neg_ne_zero.mpr hnum_y) (inv_ne_zero hden_y))
        have hx0_ne_y : x₀ ≠ y := by
          intro heq
          apply hne_y
          have hval : -(u₂ * (y : F) + u₃) * (u₁ * (y : F) + u₂)⁻¹ = (y : F) := by
            simpa [x₀] using congrArg Units.val heq
          have h1 := congrArg (· * (u₁ * (y : F) + u₂)) hval
          rw [inv_mul_cancel_right₀ hden_y] at h1
          linear_combination -h1
        apply hLy_no_other x₀ y hx0_ne_y
        simp only [x₀, Units.val_mk0]
        field_simp [hden_y]; ring
      let Bad1 := Finset.univ.filter fun y : Fˣ ↦ u₁ * (y : F) + u₂ = 0
      let Bad2 := Finset.univ.filter fun y : Fˣ ↦
        u₁ * (y : F) ^ 2 + (2 : F) * u₂ * (y : F) + u₃ = 0
      have hBad1_le : Bad1.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro y₁ hy₁ y₂ hy₂
        simp only [Bad1, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
        by_cases hu1 : u₁ = 0
        · rw [hu1, zero_mul, zero_add] at hy₁
          exact False.elim (hu12 ⟨hu1, hy₁⟩)
        · apply Units.ext
          apply mul_left_cancel₀ hu1
          linear_combination hy₁ - hy₂
      have hBad2_le : Bad2.card ≤ 2 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hgt
        rw [Finset.card_eq_three] at hS_card
        obtain ⟨y₁, y₂, y₃, h12, h13, h23, hS_eq⟩ := hS_card
        have hm1 : y₁ ∈ Bad2 := hS_sub (by simp [hS_eq])
        have hm2 : y₂ ∈ Bad2 := hS_sub (by simp [hS_eq])
        have hm3 : y₃ ∈ Bad2 := hS_sub (by simp [hS_eq])
        simp only [Bad2, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 hm2 hm3
        have hr1 : (2 : F) * u₂ + u₁ * (y₁ : F) + u₃ * (y₁ : F)⁻¹ = 0 := by
          field_simp [Units.ne_zero y₁]
          linear_combination hm1
        have hr2 : (2 : F) * u₂ + u₁ * (y₂ : F) + u₃ * (y₂ : F)⁻¹ = 0 := by
          field_simp [Units.ne_zero y₂]
          linear_combination hm2
        have hr3 : (2 : F) * u₂ + u₁ * (y₃ : F) + u₃ * (y₃ : F)⁻¹ = 0 := by
          field_simp [Units.ne_zero y₃]
          linear_combination hm3
        obtain ⟨_, hu1_0, hu3_0⟩ := laurent1_eq_zero_of_three_roots _ _ _ h12 h13 h23 hr1 hr2 hr3
        exact h_no_sym2 ⟨hu1_0, hu3_0⟩
      have hcard_units : 5 ≤ (Finset.univ : Finset Fˣ).card := by
        rw [Finset.card_univ, Fintype.card_units]; omega
      have hsub_le : (Finset.univ : Finset Fˣ).card ≤
          (Finset.univ \ (Bad1 ∪ Bad2)).card + (Bad1.card + Bad2.card) := by
        calc
          (Finset.univ : Finset Fˣ).card
              ≤ ((Finset.univ \ (Bad1 ∪ Bad2)) ∪ (Bad1 ∪ Bad2)).card :=
            Finset.card_le_card fun x _ ↦ by by_cases x ∈ Bad1 ∪ Bad2 <;> simp
          _ ≤ (Finset.univ \ (Bad1 ∪ Bad2)).card + (Bad1 ∪ Bad2).card :=
            Finset.card_union_le _ _
          _ ≤ (Finset.univ \ (Bad1 ∪ Bad2)).card + (Bad1.card + Bad2.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
      have hu2_0 : u₂ = 0 := by
        by_contra hu2
        have hGood_le1 : (Finset.univ \ (Bad1 ∪ Bad2)).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro y₁ hy₁ y₂ hy₂
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or,
            Bad1, Bad2, Finset.mem_filter] at hy₁ hy₂
          have heq1 := hgood_imp y₁ hy₁.1 hy₁.2
          have heq2 := hgood_imp y₂ hy₂.1 hy₂.2
          apply Units.ext
          apply mul_left_cancel₀ hu2
          linear_combination heq1 - heq2
        omega
      refine ⟨hu2_0, ?_⟩
      obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ (Bad1 ∪ Bad2)).card)
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or,
        Bad1, Bad2, Finset.mem_filter] at hy₀
      have heq := hgood_imp y₀ hy₀.1 hy₀.2
      rw [hu2_0, zero_mul, zero_add] at heq
      exact heq
  rcases h_case_or with ⟨hu2, hu3⟩ | ⟨hu1, hu2⟩
  · have hu1 : u₁ ≠ 0 := by
      rcases hu_ne with h1 | h2 | h3
      · exact h1
      · exact absurd hu2 h2
      · exact absurd hu3 h3
    have hc₀ : c₀ = 0 := by
      by_contra hc0
      apply hu1
      dsimp only [u₁]
      have hb1 : b₁ = b₀ * c₁ * c₀⁻¹ := by
        have := sub_eq_zero.mp hu2; field_simp [hc0]; linear_combination this
      have ha1 : a₁ = a₀ * c₁ * c₀⁻¹ := by
        have := sub_eq_zero.mp hu3; field_simp [hc0]; linear_combination this
      rw [hb1, ha1]; ring
    have hc₁ : c₁ = 0 := by
      have h := sub_eq_zero.mp hu2
      rw [hc₀, mul_zero] at h
      by_cases hb0 : b₀ = 0
      · have ha0 : a₀ ≠ 0 := fun ha ↦ by have := hA0_ne 1; simp [ha, hb0, hc₀] at this
        have h2 := sub_eq_zero.mp hu3
        rw [hc₀, mul_zero] at h2
        exact (mul_eq_zero.mp h2.symm).resolve_left ha0
      · exact (mul_eq_zero.mp h.symm).resolve_left hb0
    have hnonconst : ∃ w₁ w₂ : Fˣ,
        (a₁ + b₁ * (w₁ : F)) / (a₀ + b₀ * (w₁ : F)) ≠
          (a₁ + b₁ * (w₂ : F)) / (a₀ + b₀ * (w₂ : F)) := by
      obtain ⟨x₁, x₂, _, h12, _, _⟩ := exists_three_units (by omega : 4 ≤ Fintype.card F)
      refine ⟨x₁, x₂, fun h ↦ h12 (hinj ?_)⟩
      simpa [hc₀, hc₁] using h
    obtain ⟨lam, eps, heps, hmob⟩ := mobius_units_monomial
      a₀ b₀ a₁ b₁ (fun w ↦ by simpa [hc₀] using hA0_ne w) (fun w ↦ by simpa [hc₁] using hA1_ne w)
      hnonconst
    refine ⟨lam, eps, heps, fun x ↦ ?_⟩
    simpa [hc₀, hc₁] using hmob x
  · have hu3 : u₃ ≠ 0 := by
      rcases hu_ne with h1 | h2 | h3
      · exact absurd hu1 h1
      · exact absurd hu2 h2
      · exact h3
    have hb₀ : b₀ = 0 := by
      by_contra hb0
      apply hu3
      dsimp only [u₃]
      have ha1 : a₁ = a₀ * b₁ * b₀⁻¹ := by
        have := sub_eq_zero.mp hu1; field_simp [hb0]; linear_combination -this
      have hc1 : c₁ = c₀ * b₁ * b₀⁻¹ := by
        have := sub_eq_zero.mp hu2; field_simp [hb0]; linear_combination -this
      rw [ha1, hc1]; ring
    have hb₁ : b₁ = 0 := by
      have h := sub_eq_zero.mp hu1
      rw [hb₀, zero_mul] at h
      by_cases ha0 : a₀ = 0
      · have hc0 : c₀ ≠ 0 := fun hc ↦ by have := hA0_ne 1; simp [ha0, hb₀, hc] at this
        have h2 := sub_eq_zero.mp hu2
        rw [hb₀, zero_mul] at h2
        exact (mul_eq_zero.mp h2).resolve_right hc0
      · exact (mul_eq_zero.mp h).resolve_right ha0
    have hnonconst : ∃ w₁ w₂ : Fˣ,
        (a₁ + c₁ * (w₁ : F)) / (a₀ + c₀ * (w₁ : F)) ≠
          (a₁ + c₁ * (w₂ : F)) / (a₀ + c₀ * (w₂ : F)) := by
      obtain ⟨x₁, x₂, _, h12, _, _⟩ := exists_three_units (by omega : 4 ≤ Fintype.card F)
      refine ⟨x₁⁻¹, x₂⁻¹, fun h ↦ h12 (hinj ?_)⟩
      simpa [hb₀, hb₁] using h
    obtain ⟨lam, eps, heps, hmob⟩ := mobius_units_monomial
      a₀ c₀ a₁ c₁ (fun w ↦ by simpa [hb₀] using hA0_ne w⁻¹)
      (fun w ↦ by simpa [hb₁] using hA1_ne w⁻¹) hnonconst
    refine ⟨lam, -eps, by omega, fun x ↦ ?_⟩
    have h := hmob x⁻¹
    simpa [hb₀, hb₁, zpow_neg] using h

lemma units_dvd_of_forall_zpow_mem_range_gcd {F : Type*} [Field F] [Fintype F]
    {t k : ℤ} (ht : t ≠ 0)
    (hmem : ∀ x : Fˣ, x ^ k ∈ Set.range (unitsPowHom F t)) :
    ((Nat.gcd t.natAbs (Fintype.card F - 1) : ℕ) : ℤ) ∣ k := by
  classical
  let g := Nat.gcd t.natAbs (Fintype.card F - 1)
  have hg_dvd : g ∣ Fintype.card F - 1 := Nat.gcd_dvd_right _ _
  have hm_eq : g * ((Fintype.card F - 1) / g) = Fintype.card F - 1 := Nat.mul_div_cancel' hg_dvd
  have hpow_one : ∀ x : Fˣ, x ^ (k * (((Fintype.card F - 1) / g : ℕ) : ℤ)) = 1 := by
    intro x
    obtain ⟨u, hu⟩ := hmem x
    rw [unitsPowHom_apply] at hu
    rw [_root_.zpow_mul, ← hu, ← _root_.zpow_mul]
    have hdiv : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ t * (((Fintype.card F - 1) / g : ℕ) : ℤ) := by
      have hg_dvd_t : (g : ℤ) ∣ t := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
      obtain ⟨c, hc⟩ := hg_dvd_t
      refine ⟨c, ?_⟩
      calc
        t * (((Fintype.card F - 1) / g : ℕ) : ℤ)
            = (g : ℤ) * c * (((Fintype.card F - 1) / g : ℕ) : ℤ) := by rw [hc]
        _ = ((g * ((Fintype.card F - 1) / g) : ℕ) : ℤ) * c := by push_cast; ring
        _ = ((Fintype.card F - 1 : ℕ) : ℤ) * c := by rw [hm_eq]
    obtain ⟨r, hr⟩ := hdiv
    have hu_card : u ^ (Fintype.card F - 1) = 1 := Units.ext <| by
      simpa using FiniteField.pow_card_sub_one_eq_one (u : F) (Units.ne_zero u)
    rw [hr, _root_.zpow_mul, _root_.zpow_natCast, hu_card, one_zpow]
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf ξ = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card, Fintype.card_units]
  have hξ_pow : ξ ^ (k * (((Fintype.card F - 1) / g : ℕ) : ℤ)) = 1 := hpow_one ξ
  have habs_pow : ξ ^ (k * (((Fintype.card F - 1) / g : ℕ) : ℤ)).natAbs = 1 := by
    rcases Int.natAbs_eq (k * (((Fintype.card F - 1) / g : ℕ) : ℤ)) with hpos_eq | hneg_eq
    · rw [← zpow_natCast, ← hpos_eq]; exact hξ_pow
    · have h1 : (ξ ^ (k * (((Fintype.card F - 1) / g : ℕ) : ℤ)).natAbs)⁻¹ = 1 := by
        rw [← zpow_natCast, ← zpow_neg, ← hneg_eq]; exact hξ_pow
      exact inv_eq_one.mp h1
  have hdvd_nat : (Fintype.card F - 1) ∣ (k * (((Fintype.card F - 1) / g : ℕ) : ℤ)).natAbs := by
    have hdvd0 := orderOf_dvd_of_pow_eq_one habs_pow
    rw [hord] at hdvd0
    exact hdvd0
  have hdvd_int : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ k * (((Fintype.card F - 1) / g : ℕ) : ℤ) :=
    Int.natCast_dvd.mpr hdvd_nat
  obtain ⟨c, hc⟩ := hdvd_int
  have hm_pos : (0 : ℤ) < (((Fintype.card F - 1) / g : ℕ) : ℤ) := by
    have ht_pos : 0 < t.natAbs := Int.natAbs_pos.mpr ht
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ ht_pos
    have h1lt := Fintype.one_lt_card (α := F)
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd (by omega : 0 < Fintype.card F - 1) hg_dvd) hg_pos
  refine ⟨c, ?_⟩
  apply mul_left_cancel₀ hm_pos.ne'
  calc
    (((Fintype.card F - 1) / g : ℕ) : ℤ) * k
        = k * (((Fintype.card F - 1) / g : ℕ) : ℤ) := by ring
    _ = ((Fintype.card F - 1 : ℕ) : ℤ) * c := hc
    _ = ((g * ((Fintype.card F - 1) / g) : ℕ) : ℤ) * c := by rw [hm_eq]
    _ = (((Fintype.card F - 1) / g : ℕ) : ℤ) * ((g : ℤ) * c) := by push_cast; ring


end

end Papers.arxiv_2103_16763
