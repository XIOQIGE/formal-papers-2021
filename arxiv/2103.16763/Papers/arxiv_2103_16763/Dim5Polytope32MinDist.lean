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

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimum Distance Bounds for $P^{(3,2)}(s, t)$ (`ineq:mindist32down`, `ineq:mindist32up`)

This module formalizes the remaining two bounds of Theorem `thm:mindist5` in Section 4.1 of
Braun, Carzon, Gorham, and Jabbusch (*Classifying toric 3-fold codes of dimensions 4 and 5*,
`arXiv:2103.16763`):

* **`ineq:mindist32down`** (`hammingMinDist_polytope32_ge`): for $q \ge 3$ and $s, t \ge 1$ with
  $\gcd(s, t) = 1$,
  $$d(C_{P^{(3,2)}(s, t)}) \ge (q - 1)^3 - (q - 2)^2 - (s + t) q.$$
* **`ineq:mindist32up`** (`hammingMinDist_polytope32_le`): for $q \ge 3$ and $s, t \ge 1$ with
  $\gcd(s, t) = 1$,
  $$d(C_{P^{(3,2)}(s, t)}) \le (q - 1)^3 - (q - 1)(q - 3) - q \gcd(s + t, q - 1).$$
-/

namespace Papers.arxiv_2103_16763

@[expose] public section

open TauCeti

section Polytope32MinDist

variable (F : Type*) [Field F]

private def polytope32Coeff (s t : ℤ) (a b c d e : F) : polytope32Vertices s t → F := fun p ↦
  if p.1 = ![0, 0, 0] then a
  else if p.1 = ![1, 0, 0] then b
  else if p.1 = ![0, 1, 0] then c
  else if p.1 = ![0, 0, 1] then d
  else e

private lemma toricPolyEval_polytope32Coeff {s t : ℤ} (ht : t ≠ 0) (a b c d e : F)
    (x y z : Fˣ) :
    toricPolyEval F (polytope32Coeff F s t a b c d e) ![x, y, z] =
      a + b * (x : F) + c * (y : F) +
        (d + e * ((x ^ s * y ^ t : Fˣ) : F)) * (z : F) := by
  have h01 : (![0, 0, 0] : Fin 3 → ℤ) ∉
      ({![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, t, 1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact absurd (congrFun h 0) (by decide)
    · intro h; exact absurd (congrFun h 1) (by decide)
    · intro h; exact absurd (congrFun h 2) (by decide)
    · intro h; have h2 := congrFun h 2; simp at h2
  have h12 : (![1, 0, 0] : Fin 3 → ℤ) ∉
      ({![0, 1, 0], ![0, 0, 1], ![s, t, 1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact absurd (congrFun h 0) (by decide)
    · intro h; exact absurd (congrFun h 0) (by decide)
    · intro h; have h2 := congrFun h 2; simp at h2
  have h23 : (![0, 1, 0] : Fin 3 → ℤ) ∉ ({![0, 0, 1], ![s, t, 1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩
    · intro h; exact absurd (congrFun h 1) (by decide)
    · intro h; have h2 := congrFun h 2; simp at h2
  have h34 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![s, t, 1] := by
    intro h; have h1 := congrFun h 1; simp at h1; exact ht h1.symm
  have h10 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h010_0 : (![0, 1, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 1) (by decide)
  have h010_1 : (![0, 1, 0] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h001_0 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have h001_1 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have h001_010 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![0, 1, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have hst_0 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have hst_1 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have hst_010 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 1, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have hst_001 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 1] := by
    intro h
    have h1 : t = 0 := by simpa using congrFun h 1
    exact ht h1
  have hsum : (∑ p : polytope32Vertices s t,
      polytope32Coeff F s t a b c d e p * toricMonomial F p.1 ![x, y, z]) =
      ∑ p ∈ polytope32Vertices s t,
        (if p = ![0, 0, 0] then a
         else if p = ![1, 0, 0] then b
         else if p = ![0, 1, 0] then c
         else if p = ![0, 0, 1] then d
         else e) * toricMonomial F p ![x, y, z] := by
    rw [Finset.univ_eq_attach, ← Finset.sum_attach (polytope32Vertices s t)]
    rfl
  rw [toricPolyEval_apply, hsum]
  simp [polytope32Vertices_def, h01, h12, h23, h34, h10, h010_0, h010_1, h001_0, h001_1,
    h001_010, hst_0, hst_1, hst_010, hst_001, toricMonomialUnit_def, Fin.prod_univ_three]
  ring

private lemma eq_polytope32Coeff {s t : ℤ} (ht : t ≠ 0)
    (coeff : polytope32Vertices s t → F) :
    ∃ a b c d e : F, coeff = polytope32Coeff F s t a b c d e ∧
      (coeff ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 ∨ e ≠ 0) := by
  let p₀ : polytope32Vertices s t := ⟨![0, 0, 0], by simp [polytope32Vertices_def]⟩
  let p₁ : polytope32Vertices s t := ⟨![1, 0, 0], by simp [polytope32Vertices_def]⟩
  let p₂ : polytope32Vertices s t := ⟨![0, 1, 0], by simp [polytope32Vertices_def]⟩
  let p₃ : polytope32Vertices s t := ⟨![0, 0, 1], by simp [polytope32Vertices_def]⟩
  let p₄ : polytope32Vertices s t := ⟨![s, t, 1], by simp [polytope32Vertices_def]⟩
  have h10 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h010_0 : (![0, 1, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 1) (by decide)
  have h010_1 : (![0, 1, 0] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h001_0 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have h001_1 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have h001_010 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![0, 1, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have hst_0 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have hst_1 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have hst_010 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 1, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have hst_001 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 1] := by
    intro h
    have h1 : t = 0 := by simpa using congrFun h 1
    exact ht h1
  refine ⟨coeff p₀, coeff p₁, coeff p₂, coeff p₃, coeff p₄, ?_, ?_⟩
  · ext q
    have hq := q.2
    simp only [polytope32Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h | h | h | h
    · have : q = p₀ := Subtype.ext h; subst this; simp [polytope32Coeff, p₀]
    · have : q = p₁ := Subtype.ext h; subst this; simp [polytope32Coeff, p₁, h10]
    · have : q = p₂ := Subtype.ext h; subst this; simp [polytope32Coeff, p₂, h010_0, h010_1]
    · have : q = p₃ := Subtype.ext h; subst this
      simp [polytope32Coeff, p₃, h001_0, h001_1, h001_010]
    · have : q = p₄ := Subtype.ext h; subst this
      simp [polytope32Coeff, p₄, hst_0, hst_1, hst_010, hst_001]
  · constructor
    · intro hne
      by_contra hall
      push Not at hall
      apply hne
      ext q
      have hq := q.2
      simp only [polytope32Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with h | h | h | h | h
      · have : q = p₀ := Subtype.ext h; subst this; exact hall.1
      · have : q = p₁ := Subtype.ext h; subst this; exact hall.2.1
      · have : q = p₂ := Subtype.ext h; subst this; exact hall.2.2.1
      · have : q = p₃ := Subtype.ext h; subst this; exact hall.2.2.2.1
      · have : q = p₄ := Subtype.ext h; subst this; exact hall.2.2.2.2
    · intro hor h0
      rcases hor with ha | hb | hc | hd | he
      · exact ha (congrFun h0 p₀)
      · exact hb (congrFun h0 p₁)
      · exact hc (congrFun h0 p₂)
      · exact hd (congrFun h0 p₃)
      · exact he (congrFun h0 p₄)

/-- **Theorem `thm:mindist5`, inequality `ineq:mindist32down`**: for $q \ge 3$ and $s, t \ge 1$
with $\gcd(s, t) = 1$,
$d(C_{P^{(3,2)}(s, t)}) \ge (q - 1)^3 - (q - 2)^2 - (s + t) q$. -/
theorem hammingMinDist_polytope32_ge [Fintype F] [DecidableEq F] (hq : 3 ≤ Fintype.card F)
    {s t : ℤ} (hs : 1 ≤ s) (ht : 1 ≤ t) (hcop : IsCoprime s t) :
    (Fintype.card F - 1) ^ 3 - (Fintype.card F - 2) ^ 2 -
        (s.natAbs + t.natAbs) * Fintype.card F ≤
      Set.hammingMinDist (toricCode F (polytope32Vertices s t) : Set ((Fin 3 → Fˣ) → F)) := by
  classical
  have ht0 : t ≠ 0 := by omega
  have hS_ne : (polytope32Vertices s t).Nonempty := ⟨![0, 0, 0], by simp [polytope32Vertices_def]⟩
  have hqZ : (3 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
  have h1' : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
  have h2' : ((Fintype.card F - 2 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 2 := by omega
  have hst_ge2 : 2 ≤ s.natAbs + t.natAbs := by omega
  have hsq_le : (Fintype.card F - 1) ^ 2 ≤
      (Fintype.card F - 2) ^ 2 + (s.natAbs + t.natAbs) * Fintype.card F := by
    have hmul : 2 * Fintype.card F ≤ (s.natAbs + t.natAbs) * Fintype.card F :=
      Nat.mul_le_mul_right _ hst_ge2
    have h1 : (Fintype.card F - 1) ^ 2 ≤ (Fintype.card F - 2) ^ 2 + 2 * Fintype.card F := by
      exact_mod_cast (by
        push_cast [h1', h2']
        nlinarith [hqZ] :
          (((Fintype.card F - 1) ^ 2 : ℕ) : ℤ) ≤
            (((Fintype.card F - 2) ^ 2 + 2 * Fintype.card F : ℕ) : ℤ))
    omega
  rw [Nat.sub_sub]
  rcases lt_or_ge ((Fintype.card F - 2) ^ 2 + (s.natAbs + t.natAbs) * Fintype.card F)
      ((Fintype.card F - 1) ^ 3) with hM_lt | hM_ge
  swap
  · rw [Nat.sub_eq_zero_of_le hM_ge]
    exact Nat.zero_le _
  refine hammingMinDist_toricCode_ge_sub_of_bound F (polytope32Vertices s t) hS_ne
    ((Fintype.card F - 2) ^ 2 + (s.natAbs + t.natAbs) * Fintype.card F) hM_lt
    fun coeff hcoeff ↦ ?_
  obtain ⟨a, b, c, d, e, rfl, hne_iff⟩ := eq_polytope32Coeff F ht0 coeff
  have hne := hne_iff.mp hcoeff
  let e3 : (Fin 3 → Fˣ) ≃ (Fˣ × Fˣ) × Fˣ :=
    { toFun := fun v ↦ ((v 0, v 1), v 2)
      invFun := fun p ↦ ![p.1.1, p.1.2, p.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  have hu : (Finset.univ : Finset (Fin 3 → Fˣ)).map e3.toEmbedding =
      ((Finset.univ : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ)) ×ˢ (Finset.univ : Finset Fˣ) := by
    ext ⟨⟨x, y⟩, z⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_product, and_self, iff_true]
    exact ⟨![x, y, z], rfl⟩
  let P : Fˣ × Fˣ → F := fun xy ↦ a + b * (xy.1 : F) + c * (xy.2 : F)
  let Q : Fˣ × Fˣ → F := fun xy ↦ d + e * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)
  have hcount : toricZeroCount F (polytope32Vertices s t) (polytope32Coeff F s t a b c d e) =
      ∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ, if P (x, y) + Q (x, y) * (z : F) = 0 then 1 else 0 := by
    simp only [toricZeroCount_def, Finset.card_filter]
    rw [Fintype.sum_equiv e3
      (fun v ↦ if toricPolyEval F (polytope32Coeff F s t a b c d e) v = 0 then 1 else 0)
      (fun p ↦ if P p.1 + Q p.1 * (p.2 : F) = 0 then 1 else 0)
      (fun v ↦ by
        have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
        rw [hv]
        simp only [e3, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
          toricPolyEval_polytope32Coeff F ht0 a b c d e, P, Q]),
      Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [hcount]
  have hid := card_torus_linear_z_eq F P Q
  let ZP := (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0).card
  let ZQ := (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ Q xy = 0).card
  let N := (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0 ∧ Q xy = 0).card
  change (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ, if P (x, y) + Q (x, y) * (z : F) = 0 then 1 else 0) +
    ZP + ZQ = (Fintype.card F - 1) ^ 2 + N * Fintype.card F at hid
  by_cases hde : d = 0 ∨ e = 0
  · by_cases he0 : e = 0
    · subst he0
      by_cases hd0 : d = 0
      · subst hd0
        have hZQ_eq : ZQ = (Fintype.card F - 1) ^ 2 := by
          have hset : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ Q xy = 0) = Finset.univ := by
            ext ⟨x, y⟩; simp [Q]
          dsimp only [ZQ]; rw [hset, Finset.card_univ, Fintype.card_prod, Fintype.card_units, sq]
        have hN_eq : N = ZP := by
          have hset : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0 ∧ Q xy = 0) =
              (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0) := by
            ext ⟨x, y⟩; simp [Q]
          dsimp only [N, ZP]; rw [hset]
        have hZP_le : ZP ≤ Fintype.card F - 1 := by
          by_cases hb0 : b = 0
          · by_cases hc0 : c = 0
            · have ha0 : a ≠ 0 := by
                rcases hne with h | h | h | h | h <;> simp_all
              have hZP0 : ZP = 0 := by
                dsimp only [ZP]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro ⟨x, y⟩ _; simp [P, ha0, hb0, hc0]
              omega
            · have hsub : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0) ⊆
                  (Finset.univ : Finset Fˣ).map
                    ⟨fun x : Fˣ ↦ (x, if h : -a * c⁻¹ = 0 then 1 else Units.mk0 _ h),
                      fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
                intro ⟨x, y⟩ hxy
                have hP := (Finset.mem_filter.mp hxy).2
                simp only [P, hb0, zero_mul, add_zero] at hP
                have hy_val : (y : F) = -a * c⁻¹ := by
                  have h1 : c * (y : F) = -a := by linear_combination hP
                  calc
                    (y : F) = c⁻¹ * (c * (y : F)) := by rw [inv_mul_cancel_left₀ hc0]
                    _ = -a * c⁻¹ := by rw [h1]; ring
                have hy_ne : -a * c⁻¹ ≠ 0 := hy_val ▸ Units.ne_zero y
                simp only [Finset.mem_map, Finset.mem_univ, true_and,
                  Function.Embedding.coeFn_mk, Prod.mk.injEq, hy_ne, ↓reduceDIte,
                  Units.ext_iff, Units.val_mk0]
                exact ⟨x, rfl, hy_val.symm⟩
              calc
                ZP ≤ _ := Finset.card_le_card hsub
                _ = Fintype.card F - 1 := by
                  rw [Finset.card_map, Finset.card_univ, Fintype.card_units]
          · have hsub : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0) ⊆
                (Finset.univ : Finset Fˣ).map
                  ⟨fun y : Fˣ ↦ (if h : -(a + c * (y : F)) * b⁻¹ = 0 then 1 else Units.mk0 _ h, y),
                    fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
              intro ⟨x, y⟩ hxy
              have hP := (Finset.mem_filter.mp hxy).2
              dsimp only [P] at hP
              have hx_val : (x : F) = -(a + c * (y : F)) * b⁻¹ := by
                have h1 : b * (x : F) = -(a + c * (y : F)) := by linear_combination hP
                calc
                  (x : F) = b⁻¹ * (b * (x : F)) := by rw [inv_mul_cancel_left₀ hb0]
                  _ = -(a + c * (y : F)) * b⁻¹ := by rw [h1]; ring
              have hx_ne : -(a + c * (y : F)) * b⁻¹ ≠ 0 := hx_val ▸ Units.ne_zero x
              rw [Finset.mem_map]
              refine ⟨y, Finset.mem_univ y, Prod.ext (Units.ext ?_) rfl⟩
              change ((if h : -(a + c * (y : F)) * b⁻¹ = 0 then (1 : Fˣ)
                else Units.mk0 _ h : Fˣ) : F) = (x : F)
              split_ifs with h0
              · exact absurd h0 hx_ne
              · simp [Units.val_mk0, hx_val]
            calc
              ZP ≤ _ := Finset.card_le_card hsub
              _ = Fintype.card F - 1 := by
                rw [Finset.card_map, Finset.card_univ, Fintype.card_units]
        rw [hZQ_eq, hN_eq] at hid
        have hmul_zp : ZP * Fintype.card F = ZP * (Fintype.card F - 1) + ZP := by
          calc
            ZP * Fintype.card F = ZP * (Fintype.card F - 1 + 1) := by congr 2; omega
            _ = ZP * (Fintype.card F - 1) + ZP := by rw [mul_add, mul_one]
        have hcnt_eq : (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ,
            if P (x, y) + Q (x, y) * (z : F) = 0 then 1 else 0) =
            ZP * (Fintype.card F - 1) := by omega
        have hcnt_le : (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ,
            if P (x, y) + Q (x, y) * (z : F) = 0 then 1 else 0) ≤ (Fintype.card F - 1) ^ 2 := by
          rw [hcnt_eq, sq]
          exact Nat.mul_le_mul_right _ hZP_le
        exact hcnt_le.trans hsq_le
      · have hN0 : N = 0 := by
          dsimp only [N]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨x, y⟩ _; simp [Q, hd0]
        rw [hN0, zero_mul, add_zero] at hid
        have hcnt_le : (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ,
            if P (x, y) + Q (x, y) * (z : F) = 0 then 1 else 0) ≤ (Fintype.card F - 1) ^ 2 := by
          omega
        exact hcnt_le.trans hsq_le
    · have hd0 : d = 0 := hde.resolve_right he0
      subst hd0
      have hN0 : N = 0 := by
        dsimp only [N]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ⟨x, y⟩ _; simp [Q, he0, zpow_ne_zero s (Units.ne_zero x),
          zpow_ne_zero t (Units.ne_zero y)]
      rw [hN0, zero_mul, add_zero] at hid
      omega
  · push Not at hde
    obtain ⟨hd0, he0⟩ := hde
    have hZQ_eq : ZQ = Fintype.card F - 1 := by
      dsimp only [ZQ, Q]
      rw [Finset.card_filter, Fintype.sum_prod_type]
      simp_rw [← Finset.card_filter]
      exact sum_fiber_bezout_torus_eq F hcop hd0 he0
    rw [hZQ_eq] at hid
    by_cases hb0 : b = 0
    · by_cases hc0 : c = 0
      · by_cases ha0 : a = 0
        · have hZP_eq : ZP = (Fintype.card F - 1) ^ 2 := by
            have hset : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0) = Finset.univ := by
              ext ⟨x, y⟩; simp [P, ha0, hb0, hc0]
            dsimp only [ZP]; rw [hset, Finset.card_univ, Fintype.card_prod, Fintype.card_units, sq]
          have hN_eq : N = Fintype.card F - 1 := by
            have hset : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0 ∧ Q xy = 0) =
                (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ Q xy = 0) := by
              ext ⟨x, y⟩; simp [P, ha0, hb0, hc0]
            dsimp only [N]; rw [hset]; exact hZQ_eq
          rw [hZP_eq, hN_eq] at hid
          have hmul_sub : (Fintype.card F - 1) * Fintype.card F - (Fintype.card F - 1) =
              (Fintype.card F - 1) ^ 2 := by
            calc
              (Fintype.card F - 1) * Fintype.card F - (Fintype.card F - 1)
                  = (Fintype.card F - 1) * (Fintype.card F - 1 + 1) - (Fintype.card F - 1) := by
                      congr 2; omega
              _ = (Fintype.card F - 1) * (Fintype.card F - 1) + (Fintype.card F - 1) -
                    (Fintype.card F - 1) := by rw [mul_add, mul_one]
              _ = (Fintype.card F - 1) ^ 2 := by rw [Nat.add_sub_cancel, sq]
          omega
        · have hZP0 : ZP = 0 := by
            dsimp only [ZP]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ⟨x, y⟩ _; simp [P, ha0, hb0, hc0]
          have hN0 : N = 0 := by
            dsimp only [N]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ⟨x, y⟩ _; simp [P, ha0, hb0, hc0]
          rw [hZP0, hN0, zero_mul, add_zero, add_zero] at hid
          omega
      · by_cases ha0 : a = 0
        · have hZP0 : ZP = 0 := by
            dsimp only [ZP]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ⟨x, y⟩ _; simp [P, ha0, hb0, hc0, Units.ne_zero]
          have hN0 : N = 0 := by
            dsimp only [N]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ⟨x, y⟩ _; simp [P, ha0, hb0, hc0, Units.ne_zero]
          rw [hZP0, hN0, zero_mul, add_zero, add_zero] at hid
          omega
        · let y₀ : Fˣ := Units.mk0 (-a * c⁻¹) (mul_ne_zero (neg_ne_zero.mpr ha0) (inv_ne_zero hc0))
          have hPy : ∀ x y : Fˣ, P (x, y) = 0 ↔ y = y₀ := by
            intro x y
            simp only [P, hb0, zero_mul, add_zero, Units.ext_iff, y₀, Units.val_mk0]
            constructor
            · intro h
              have h1 : c * (y : F) = -a := by linear_combination h
              calc
                (y : F) = c⁻¹ * (c * (y : F)) := by rw [inv_mul_cancel_left₀ hc0]
                _ = -a * c⁻¹ := by rw [h1]; ring
            · intro h; rw [h]; field_simp [hc0]; ring
          have hZP_eq : ZP = Fintype.card F - 1 := by
            have hset : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0) =
                (Finset.univ : Finset Fˣ) ×ˢ ({y₀} : Finset Fˣ) := by
              ext ⟨x, y⟩; simp [hPy, eq_comm]
            dsimp only [ZP]
            rw [hset, Finset.card_product, Finset.card_univ, Fintype.card_units,
              Finset.card_singleton, mul_one]
          let target : Fˣ := Units.mk0 (-d * e⁻¹ * (((y₀ ^ t : Fˣ) : F))⁻¹)
            (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd0) (inv_ne_zero he0))
              (inv_ne_zero (Units.ne_zero _)))
          have hN_le : N ≤ s.natAbs := by
            have hsub : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0 ∧ Q xy = 0) ⊆
                (Finset.univ.filter fun x : Fˣ ↦ x ^ s = target) ×ˢ ({y₀} : Finset Fˣ) := by
              intro ⟨x, y⟩ hxy
              rcases Finset.mem_filter.mp hxy with ⟨_, hP, hQ⟩
              have hy : y = y₀ := (hPy x y).mp hP
              subst hy
              simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, and_true, Units.ext_iff, target, Units.val_mk0]
              simp only [Q, Units.val_mul] at hQ
              have h1 : e * ((x ^ s : Fˣ) : F) * ((y₀ ^ t : Fˣ) : F) = -d := by
                linear_combination hQ
              calc
                ((x ^ s : Fˣ) : F) =
                    (e * ((x ^ s : Fˣ) : F) * ((y₀ ^ t : Fˣ) : F)) *
                      e⁻¹ * (((y₀ ^ t : Fˣ) : F))⁻¹ := by
                  field_simp [he0, Units.ne_zero]
                _ = -d * e⁻¹ * (((y₀ ^ t : Fˣ) : F))⁻¹ := by
                  rw [h1]
            calc
              N ≤ ((Finset.univ.filter fun x : Fˣ ↦ x ^ s = target) ×ˢ
                  ({y₀} : Finset Fˣ)).card := Finset.card_le_card hsub
              _ = (Finset.univ.filter fun x : Fˣ ↦ x ^ s = target).card := by simp
              _ ≤ Nat.gcd s.natAbs (Fintype.card F - 1) := card_fiber_unitsPow_le_gcd F s target
              _ ≤ s.natAbs := Nat.gcd_le_left _ (by omega)
          rw [hZP_eq] at hid
          have hmul : N * Fintype.card F ≤ (s.natAbs + t.natAbs) * Fintype.card F :=
            Nat.mul_le_mul_right _ (hN_le.trans (Nat.le_add_right _ _))
          have hcmp : (Fintype.card F - 1) ^ 2 ≤
              (Fintype.card F - 2) ^ 2 + 2 * (Fintype.card F - 1) := by
            exact_mod_cast (by
              push_cast [h1', h2']
              nlinarith [hqZ] :
                (((Fintype.card F - 1) ^ 2 : ℕ) : ℤ) ≤
                  (((Fintype.card F - 2) ^ 2 + 2 * (Fintype.card F - 1) : ℕ) : ℤ))
          omega
    · by_cases hc0 : c = 0
      · by_cases ha0 : a = 0
        · have hZP0 : ZP = 0 := by
            dsimp only [ZP]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ⟨x, y⟩ _; simp [P, ha0, hb0, hc0, Units.ne_zero]
          have hN0 : N = 0 := by
            dsimp only [N]; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ⟨x, y⟩ _; simp [P, ha0, hb0, hc0, Units.ne_zero]
          rw [hZP0, hN0, zero_mul, add_zero, add_zero] at hid
          omega
        · let x₀ : Fˣ := Units.mk0 (-a * b⁻¹) (mul_ne_zero (neg_ne_zero.mpr ha0) (inv_ne_zero hb0))
          have hPx : ∀ x y : Fˣ, P (x, y) = 0 ↔ x = x₀ := by
            intro x y
            simp only [P, hc0, zero_mul, add_zero, Units.ext_iff, x₀, Units.val_mk0]
            constructor
            · intro h
              have h1 : b * (x : F) = -a := by linear_combination h
              calc
                (x : F) = b⁻¹ * (b * (x : F)) := by rw [inv_mul_cancel_left₀ hb0]
                _ = -a * b⁻¹ := by rw [h1]; ring
            · intro h; rw [h]; field_simp [hb0]; ring
          have hZP_eq : ZP = Fintype.card F - 1 := by
            have hset : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0) =
                ({x₀} : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ) := by
              ext ⟨x, y⟩; simp [hPx, eq_comm]
            dsimp only [ZP]
            rw [hset, Finset.card_product, Finset.card_singleton, Finset.card_univ,
              Fintype.card_units, one_mul]
          let target : Fˣ := Units.mk0 (-d * e⁻¹ * (((x₀ ^ s : Fˣ) : F))⁻¹)
            (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd0) (inv_ne_zero he0))
              (inv_ne_zero (Units.ne_zero _)))
          have hN_le : N ≤ t.natAbs := by
            have hsub : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0 ∧ Q xy = 0) ⊆
                ({x₀} : Finset Fˣ) ×ˢ (Finset.univ.filter fun y : Fˣ ↦ y ^ t = target) := by
              intro ⟨x, y⟩ hxy
              rcases Finset.mem_filter.mp hxy with ⟨_, hP, hQ⟩
              have hx : x = x₀ := (hPx x y).mp hP
              subst hx
              simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_singleton, Units.ext_iff, target, Units.val_mk0]
              simp only [Q, Units.val_mul] at hQ
              have h1 : e * ((x₀ ^ s : Fˣ) : F) * ((y ^ t : Fˣ) : F) = -d := by
                linear_combination hQ
              calc
                ((y ^ t : Fˣ) : F) =
                    (e * ((x₀ ^ s : Fˣ) : F) * ((y ^ t : Fˣ) : F)) *
                      e⁻¹ * (((x₀ ^ s : Fˣ) : F))⁻¹ := by
                  field_simp [he0, Units.ne_zero]
                _ = -d * e⁻¹ * (((x₀ ^ s : Fˣ) : F))⁻¹ := by
                  rw [h1]
            calc
              N ≤ (({x₀} : Finset Fˣ) ×ˢ
                  (Finset.univ.filter fun y : Fˣ ↦ y ^ t = target)).card := Finset.card_le_card hsub
              _ = (Finset.univ.filter fun y : Fˣ ↦ y ^ t = target).card := by simp
              _ ≤ Nat.gcd t.natAbs (Fintype.card F - 1) := card_fiber_unitsPow_le_gcd F t target
              _ ≤ t.natAbs := Nat.gcd_le_left _ (by omega)
          rw [hZP_eq] at hid
          have hmul : N * Fintype.card F ≤ (s.natAbs + t.natAbs) * Fintype.card F :=
            Nat.mul_le_mul_right _ (hN_le.trans (Nat.le_add_left _ _))
          have hcmp : (Fintype.card F - 1) ^ 2 ≤
              (Fintype.card F - 2) ^ 2 + 2 * (Fintype.card F - 1) := by
            exact_mod_cast (by
              push_cast [h1', h2']
              nlinarith [hqZ] :
                (((Fintype.card F - 1) ^ 2 : ℕ) : ℤ) ≤
                  (((Fintype.card F - 2) ^ 2 + 2 * (Fintype.card F - 1) : ℕ) : ℤ))
          omega
      · -- Generic case `b ≠ 0`, `c ≠ 0`, `d ≠ 0`, `e ≠ 0`:
        -- `ZP ≥ q - 2` and `N ≤ s + t` by degree `s + t` univariate polynomial!
        have hZP_ge : Fintype.card F - 2 ≤ ZP := by
          let bad : Finset Fˣ :=
            if h : -a * b⁻¹ = 0 then ∅ else {Units.mk0 (-a * b⁻¹) h}
          have hbad_le : bad.card ≤ 1 := by
            dsimp only [bad]; split_ifs <;> simp
          let fMap : Fˣ → Fˣ × Fˣ := fun x ↦
            if h : -(a + b * (x : F)) * c⁻¹ = 0 then (x, 1) else (x, Units.mk0 _ h)
          have hsub_card : (Finset.univ \ bad).card ≤ ZP := by
            refine Finset.card_le_card_of_injOn fMap ?_ ?_
            · intro x hx
              have hx_nmem : x ∉ bad := (Finset.mem_sdiff.mp hx).2
              have hab_ne : a + b * (x : F) ≠ 0 := by
                intro h0
                apply hx_nmem
                have hx_eq : (x : F) = -a * b⁻¹ := by
                  have h1 : b * (x : F) = -a := by linear_combination h0
                  calc
                    (x : F) = b⁻¹ * (b * (x : F)) := by rw [inv_mul_cancel_left₀ hb0]
                    _ = -a * b⁻¹ := by rw [h1]; ring
                have hne0 : -a * b⁻¹ ≠ 0 := hx_eq ▸ Units.ne_zero x
                simp only [bad, hne0, ↓reduceDIte, Finset.mem_singleton, Units.ext_iff,
                  Units.val_mk0, hx_eq]
              have hy_ne : -(a + b * (x : F)) * c⁻¹ ≠ 0 :=
                mul_ne_zero (neg_ne_zero.mpr hab_ne) (inv_ne_zero hc0)
              simp only [fMap, hy_ne, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter,
                Finset.mem_univ, true_and, P, Units.val_mk0]
              field_simp [hc0]
              ring
            · intro x₁ _ x₂ _ heq
              have h1 : (fMap x₁).1 = x₁ := by dsimp only [fMap]; split_ifs <;> rfl
              have h2 : (fMap x₂).1 = x₂ := by dsimp only [fMap]; split_ifs <;> rfl
              rw [← h1, ← h2, heq]
          have hsdiff : Fintype.card F - 2 ≤ (Finset.univ \ bad).card := by
            have h1 : (Finset.univ : Finset Fˣ).card - bad.card ≤ (Finset.univ \ bad).card :=
              Finset.le_card_sdiff bad Finset.univ
            rw [Finset.card_univ, Fintype.card_units] at h1
            omega
          exact hsdiff.trans hsub_card
        have hN_le : N ≤ s.natAbs + t.natAbs := by
          have hs_pos : 1 ≤ s.natAbs := by omega
          have ht_pos : 1 ≤ t.natAbs := by omega
          have hs_eq : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg (by omega)
          have ht_eq : (t.natAbs : ℤ) = t := Int.natAbs_of_nonneg (by omega)
          let kLead : F := e * (-b * c⁻¹) ^ t.natAbs
          have hkLead_ne : kLead ≠ 0 :=
            mul_ne_zero he0 (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr hb0) (inv_ne_zero hc0)))
          let mon1 : Polynomial F := (Polynomial.C (a * b⁻¹) + Polynomial.X) ^ t.natAbs
          have hmon1 : mon1.Monic := by
            dsimp only [mon1]
            rw [add_comm]
            exact (Polynomial.monic_X_add_C _).pow _
          have hmon1_deg : mon1.natDegree = t.natAbs := by
            dsimp only [mon1]
            rw [add_comm, (Polynomial.monic_X_add_C _).natDegree_pow, Polynomial.natDegree_X_add_C,
              mul_one]
          let term2 : Polynomial F := Polynomial.C kLead * Polynomial.X ^ s.natAbs * mon1
          have hterm2_deg : term2.natDegree = s.natAbs + t.natAbs := by
            dsimp only [term2]
            have hne_cx : Polynomial.C kLead * Polynomial.X ^ s.natAbs ≠ 0 :=
              mul_ne_zero (Polynomial.C_ne_zero.mpr hkLead_ne) (pow_ne_zero _ Polynomial.X_ne_zero)
            rw [Polynomial.natDegree_mul hne_cx hmon1.ne_zero,
              Polynomial.natDegree_C_mul_X_pow s.natAbs kLead hkLead_ne, hmon1_deg]
          let polyR : Polynomial F := Polynomial.C d + term2
          have hpolyR_deg : polyR.natDegree = s.natAbs + t.natAbs := by
            dsimp only [polyR]
            rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
            · exact hterm2_deg
            · rw [hterm2_deg, Polynomial.natDegree_C]; omega
          have hpolyR_ne : polyR ≠ 0 := by
            intro h0
            rw [h0, Polynomial.natDegree_zero] at hpolyR_deg
            omega
          have hsub_roots : N ≤ polyR.roots.toFinset.card := by
            refine Finset.card_le_card_of_injOn (fun xy : Fˣ × Fˣ ↦ (xy.1 : F)) ?_ ?_
            · intro xy hxy
              rcases Finset.mem_filter.mp hxy with ⟨_, hP, hQ⟩
              rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpolyR_ne,
                Polynomial.IsRoot]
              have hy_eq : (xy.2 : F) = (-b * c⁻¹) * ((xy.1 : F) + a * b⁻¹) := by
                have h1 : c * (xy.2 : F) = -(a + b * (xy.1 : F)) := by
                  dsimp only [P] at hP; linear_combination hP
                calc
                  (xy.2 : F) = c⁻¹ * (c * (xy.2 : F)) := by rw [inv_mul_cancel_left₀ hc0]
                  _ = (-b * c⁻¹) * ((xy.1 : F) + a * b⁻¹) := by
                      rw [h1]; field_simp [hb0, hc0]; ring
              have hQ' : d + e * ((xy.1 : F) ^ s.natAbs * (xy.2 : F) ^ t.natAbs) = 0 := by
                dsimp only [Q] at hQ
                rw [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
                  ← hs_eq, ← ht_eq, zpow_natCast, zpow_natCast] at hQ
                exact hQ
              have hrhs_pow : ((-b * c⁻¹) * ((xy.1 : F) + a * b⁻¹)) ^ t.natAbs =
                  (-b * c⁻¹) ^ t.natAbs * ((xy.1 : F) + a * b⁻¹) ^ t.natAbs := mul_pow _ _ _
              simp only [polyR, term2, mon1, kLead, Polynomial.eval_add, Polynomial.eval_mul,
                Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
              rw [← hQ', hy_eq, hrhs_pow]
              ring
            · intro xy₁ hxy₁ xy₂ hxy₂ hxeq
              have hx12 : xy₁.1 = xy₂.1 := Units.ext hxeq
              have hP1 : P xy₁ = 0 := (Finset.mem_filter.mp hxy₁).2.1
              have hP2 : P xy₂ = 0 := (Finset.mem_filter.mp hxy₂).2.1
              have hy12 : xy₁.2 = xy₂.2 := by
                apply Units.ext
                have h1 : c * (xy₁.2 : F) = -(a + b * (xy₁.1 : F)) := by
                  dsimp only [P] at hP1; linear_combination hP1
                have h2 : c * (xy₂.2 : F) = -(a + b * (xy₂.1 : F)) := by
                  dsimp only [P] at hP2; linear_combination hP2
                calc
                  (xy₁.2 : F) = c⁻¹ * (c * (xy₁.2 : F)) := by rw [inv_mul_cancel_left₀ hc0]
                  _ = c⁻¹ * (c * (xy₂.2 : F)) := by rw [h1, h2, hx12]
                  _ = (xy₂.2 : F) := by rw [inv_mul_cancel_left₀ hc0]
              exact Prod.ext hx12 hy12
          calc
            N ≤ polyR.roots.toFinset.card := hsub_roots
            _ ≤ polyR.roots.card := Multiset.toFinset_card_le _
            _ ≤ polyR.natDegree := Polynomial.card_roots' polyR
            _ = s.natAbs + t.natAbs := hpolyR_deg
        have hmul : N * Fintype.card F ≤ (s.natAbs + t.natAbs) * Fintype.card F :=
          Nat.mul_le_mul_right _ hN_le
        have hcmp : (Fintype.card F - 1) ^ 2 + (s.natAbs + t.natAbs) * Fintype.card F ≤
            (Fintype.card F - 2) ^ 2 + (s.natAbs + t.natAbs) * Fintype.card F +
              (Fintype.card F - 2) + (Fintype.card F - 1) := by
          have hsq2 : (Fintype.card F - 1) ^ 2 ≤
              (Fintype.card F - 2) ^ 2 + (Fintype.card F - 2) + (Fintype.card F - 1) := by
            exact_mod_cast (by
              push_cast [h1', h2']
              nlinarith [hqZ] :
                (((Fintype.card F - 1) ^ 2 : ℕ) : ℤ) ≤
                  (((Fintype.card F - 2) ^ 2 + (Fintype.card F - 2) +
                    (Fintype.card F - 1) : ℕ) : ℤ))
          omega
        omega

/-- **Theorem `thm:mindist5`, inequality `ineq:mindist32up`**: for $q \ge 3$ and $s, t \ge 1$
with $\gcd(s, t) = 1$,
$d(C_{P^{(3,2)}(s, t)}) \le (q - 1)^3 - (q - 1)(q - 3) - q \gcd(s + t, q - 1)$. -/
theorem hammingMinDist_polytope32_le [Fintype F] [DecidableEq F] (hq : 3 ≤ Fintype.card F)
    {s t : ℤ} (ht : 1 ≤ t) (hcop : IsCoprime s t) :
    Set.hammingMinDist (toricCode F (polytope32Vertices s t) : Set ((Fin 3 → Fˣ) → F)) ≤
      (Fintype.card F - 1) ^ 3 - (Fintype.card F - 1) * (Fintype.card F - 3) -
        Fintype.card F * Nat.gcd (s + t).natAbs (Fintype.card F - 1) := by
  classical
  have ht0 : t ≠ 0 := by omega
  have hS_ne : (polytope32Vertices s t).Nonempty := ⟨![0, 0, 0], by simp [polytope32Vertices_def]⟩
  let coeff := polytope32Coeff F s t 0 1 (-1) (-1) 1
  have hcoeff_ne : coeff ≠ 0 := by
    intro h0
    have hc := congrFun h0 ⟨![1, 0, 0], by simp [polytope32Vertices_def]⟩
    have h10 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
      intro h; exact absurd (congrFun h 0) (by decide)
    simp only [coeff, polytope32Coeff, h10, ↓reduceIte, Pi.zero_apply, one_ne_zero] at hc
  let e3 : (Fin 3 → Fˣ) ≃ (Fˣ × Fˣ) × Fˣ :=
    { toFun := fun v ↦ ((v 0, v 1), v 2)
      invFun := fun p ↦ ![p.1.1, p.1.2, p.2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  let P : Fˣ × Fˣ → F := fun xy ↦ 0 + 1 * (xy.1 : F) + (-1) * (xy.2 : F)
  let Q : Fˣ × Fˣ → F := fun xy ↦ -1 + 1 * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)
  have hcount : toricZeroCount F (polytope32Vertices s t) coeff =
      ∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ, if P (x, y) + Q (x, y) * (z : F) = 0 then 1 else 0 := by
    simp only [toricZeroCount_def, Finset.card_filter]
    refine (Fintype.sum_equiv e3
      (fun v ↦ if toricPolyEval F coeff v = 0 then 1 else 0)
      (fun p ↦ if P p.1 + Q p.1 * (p.2 : F) = 0 then 1 else 0)
      fun v ↦ ?_).trans ?_
    · dsimp only [e3, Equiv.coe_fn_mk, coeff, P, Q]
      have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
      conv_lhs => rw [hv]
      rw [toricPolyEval_polytope32Coeff F ht0]
    · simp only [Fintype.sum_prod_type]
  have hid := card_torus_linear_z_eq F P Q
  let ZP := (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0).card
  let ZQ := (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ Q xy = 0).card
  let N := (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0 ∧ Q xy = 0).card
  change (∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ, if P (x, y) + Q (x, y) * (z : F) = 0 then 1 else 0) +
    ZP + ZQ = (Fintype.card F - 1) ^ 2 + N * Fintype.card F at hid
  have hZP_eq : ZP = Fintype.card F - 1 := by
    have hset : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0) =
        (Finset.univ : Finset Fˣ).map ⟨fun x ↦ (x, x), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro h
        refine ⟨x, Prod.ext rfl (Units.ext ?_)⟩
        dsimp only [P] at h
        change (x : F) = (y : F)
        linear_combination h
      · rintro ⟨w, hw⟩
        have hx : w = x := (Prod.mk.inj hw).1
        have hy : w = y := (Prod.mk.inj hw).2
        subst hx hy
        dsimp only [P]
        ring
    dsimp only [ZP]; rw [hset, Finset.card_map, Finset.card_univ, Fintype.card_units]
  have hZQ_eq : ZQ = Fintype.card F - 1 := by
    dsimp only [ZQ, Q]
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [← Finset.card_filter]
    exact sum_fiber_bezout_torus_eq F hcop (by norm_num) one_ne_zero
  have hN_eq : N = Nat.gcd (s + t).natAbs (Fintype.card F - 1) := by
    have hset : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ P xy = 0 ∧ Q xy = 0) =
        (Finset.univ.filter fun x : Fˣ ↦ x ^ (s + t) = 1).map
          ⟨fun x ↦ (x, x), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨hP, hQ⟩
        have hxy : x = y := Units.ext (sub_eq_zero.mp
          (by dsimp only [P] at hP; linear_combination hP))
        subst hxy
        refine ⟨x, ?_, rfl⟩
        rw [_root_.zpow_add]
        apply Units.ext
        rw [Units.val_mul, Units.val_one]
        dsimp only [Q] at hQ
        rw [Units.val_mul] at hQ
        linear_combination hQ
      · rintro ⟨w, hw, hweq⟩
        have hx : w = x := (Prod.mk.inj hweq).1
        have hy : w = y := (Prod.mk.inj hweq).2
        subst hx hy
        refine ⟨by dsimp only [P]; ring, ?_⟩
        rw [_root_.zpow_add] at hw
        have hw'' : ((w ^ s * w ^ t : Fˣ) : F) = 1 := by simpa using congrArg Units.val hw
        dsimp only [Q]
        linear_combination hw''
    dsimp only [N]
    rw [hset, Finset.card_map]
    exact card_fiber_unitsPow_one F (s + t)
  rw [hZP_eq, hZQ_eq, hN_eq] at hid
  have hqZ : (3 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
  have h1' : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
  have h3' : ((Fintype.card F - 3 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 3 := by omega
  have hcnt_eq : toricZeroCount F (polytope32Vertices s t) coeff =
      (Fintype.card F - 1) * (Fintype.card F - 3) +
        Fintype.card F * Nat.gcd (s + t).natAbs (Fintype.card F - 1) := by
    suffices hZ : ((toricZeroCount F (polytope32Vertices s t) coeff : ℕ) : ℤ) =
        (((Fintype.card F - 1) * (Fintype.card F - 3) +
          Fintype.card F * Nat.gcd (s + t).natAbs (Fintype.card F - 1) : ℕ) : ℤ) by
      exact Nat.cast_injective hZ
    rw [hcount]
    have hidZ : (((∑ x : Fˣ, ∑ y : Fˣ, ∑ z : Fˣ,
        if P (x, y) + Q (x, y) * (z : F) = 0 then 1 else 0) +
        (Fintype.card F - 1) + (Fintype.card F - 1) : ℕ) : ℤ) =
        (((Fintype.card F - 1) ^ 2 +
          Nat.gcd (s + t).natAbs (Fintype.card F - 1) * Fintype.card F : ℕ) : ℤ) :=
      congrArg Nat.cast hid
    push_cast [h1', h3'] at hidZ ⊢
    linear_combination hidZ
  have hcnt_lt : toricZeroCount F (polytope32Vertices s t) coeff < (Fintype.card F - 1) ^ 3 := by
    have hg_le : Nat.gcd (s + t).natAbs (Fintype.card F - 1) ≤ Fintype.card F - 1 :=
      Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
    have hmul_le : Fintype.card F * Nat.gcd (s + t).natAbs (Fintype.card F - 1) ≤
        Fintype.card F * (Fintype.card F - 1) :=
      Nat.mul_le_mul_left _ hg_le
    have hquad_lt : ((Fintype.card F - 1) * (Fintype.card F - 3) +
        Fintype.card F * (Fintype.card F - 1) : ℤ) < ((Fintype.card F - 1) ^ 3 : ℤ) := by
      nlinarith [hqZ, sq_nonneg ((Fintype.card F : ℤ) - 2)]
    have hquad_lt_nat : (Fintype.card F - 1) * (Fintype.card F - 3) +
        Fintype.card F * (Fintype.card F - 1) < (Fintype.card F - 1) ^ 3 := by
      exact_mod_cast (by push_cast [h1', h3']; exact hquad_lt :
        (((Fintype.card F - 1) * (Fintype.card F - 3) +
          Fintype.card F * (Fintype.card F - 1) : ℕ) : ℤ) < (((Fintype.card F - 1) ^ 3 : ℕ) : ℤ))
    omega
  have hev_ne : toricPolyEval F coeff ≠ 0 := by
    intro h0
    have hcount_all : toricZeroCount F (polytope32Vertices s t) coeff =
        (Fintype.card F - 1) ^ 3 := by
      simp only [toricZeroCount_def, h0, Pi.zero_apply, Finset.filter_true,
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_units]
    omega
  have hset_eq : (toricCode F (polytope32Vertices s t) : Set ((Fin 3 → Fˣ) → F)) =
      ((toricCode F (polytope32Vertices s t)).toAddSubgroup : Set ((Fin 3 → Fˣ) → F)) := rfl
  rw [hset_eq, Set.hammingMinDist_eq_sInf_hammingNorm, Nat.sub_sub]
  refine (Nat.sInf_le (Set.mem_ofPred.mpr
    ⟨toricPolyEval F coeff, (mem_toricCode_iff F).mpr ⟨coeff, rfl⟩, hev_ne, rfl⟩)).trans ?_
  have hadd := hammingNorm_toricPolyEval_add_toricZeroCount F (polytope32Vertices s t) coeff
  rw [hcnt_eq] at hadd
  omega

end Polytope32MinDist

end

end Papers.arxiv_2103_16763
