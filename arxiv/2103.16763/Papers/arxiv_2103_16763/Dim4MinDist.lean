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


public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2103_16763.CyclicFibers
public import Papers.arxiv_2103_16763.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimum Distance of Four-Dimensional Toric Codes on White's Empty Tetrahedra

This module formalizes Section 2.1 of Braun, Carzon, Gorham, and Jabbusch (*Classifying toric
3-fold codes of dimensions 4 and 5*, `arXiv:2103.16763`):

* Exact zero-count upper bounds and attainability on White's empty tetrahedron $T(s, t)$
  (`sec. 2.1`, Propositions 2.1.1 and 2.1.2, `eq:zf1`, `eq:maxzf1`, `eq:maxzf2`).
* **Theorem `thm:mindist4`**: the exact minimum Hamming distance formula
  $$d(C_{T(s, t)}) = \begin{cases}
    (q - 1)^3 - (q - 1)^2 & \text{if } \gcd(t, q - 1) = 1, \\
    (q - 1)^3 - (q - 1)(q - 3) - q \gcd(t, q - 1) & \text{otherwise.}
  \end{cases}$$
-/

namespace Papers.arxiv_2103_16763

@[expose] public section

/-! ### 2. Zero counts and minimum distance of White's empty tetrahedron (`thm:mindist4`) -/

section EmptyTetrahedronMinDist

variable (F : Type*) [Field F]

/-- Evaluation of $f(x, y, z) = a + b x + c z + d x^s y^t z$ on $(F^*)^3$. -/
def emptyTetrahedronPoly (s t : ℤ) (a b c d : F) (x y z : Fˣ) : F :=
  a + b * (x : F) + c * (z : F) + d * ((x ^ s * y ^ t * z : Fˣ) : F)

theorem emptyTetrahedronPoly_def (s t : ℤ) (a b c d : F) (x y z : Fˣ) :
    emptyTetrahedronPoly F s t a b c d x y z =
      a + b * (x : F) + c * (z : F) + d * ((x ^ s * y ^ t * z : Fˣ) : F) := rfl

/-- Coefficient vector on `emptyTetrahedronVertices s t` corresponding to $(a, b, c, d) \in F^4$. -/
def emptyTetrahedronCoeff (s t : ℤ) (a b c d : F) : emptyTetrahedronVertices s t → F :=
  fun p ↦
    if p.1 = ![0, 0, 0] then a
    else if p.1 = ![1, 0, 0] then b
    else if p.1 = ![0, 0, 1] then c
    else d

omit [Field F] in
theorem emptyTetrahedronCoeff_def (s t : ℤ) (a b c d : F) :
    emptyTetrahedronCoeff F s t a b c d = fun p ↦
      if p.1 = ![0, 0, 0] then a
      else if p.1 = ![1, 0, 0] then b
      else if p.1 = ![0, 0, 1] then c
      else d := rfl

theorem toricPolyEval_emptyTetrahedronCoeff {s t : ℤ} (ht : t ≠ 0)
    (a b c d : F) (x y z : Fˣ) :
    toricPolyEval F (emptyTetrahedronCoeff F s t a b c d) ![x, y, z] =
      emptyTetrahedronPoly F s t a b c d x y z := by
  simp only [toricPolyEval_apply, emptyTetrahedronPoly]
  have h01 : (![0, 0, 0] : Fin 3 → ℤ) ∉ ({![1, 0, 0], ![0, 0, 1], ![s, t, 1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact absurd (congrFun h 0) (by decide)
    · intro h; exact absurd (congrFun h 2) (by decide)
    · intro h; have h2 := congrFun h 2; simp at h2
  have h12 : (![1, 0, 0] : Fin 3 → ℤ) ∉ ({![0, 0, 1], ![s, t, 1]} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_⟩
    · intro h; exact absurd (congrFun h 0) (by decide)
    · intro h; have h2 := congrFun h 2; simp at h2
  have h23 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![s, t, 1] := by
    intro h; have h1 := congrFun h 1; simp at h1; exact ht h1.symm
  have hattach : (∑ p : emptyTetrahedronVertices s t,
      emptyTetrahedronCoeff F s t a b c d p * toricMonomial F p.1 ![x, y, z]) =
      ∑ q ∈ emptyTetrahedronVertices s t,
        if hq : q ∈ emptyTetrahedronVertices s t then
          emptyTetrahedronCoeff F s t a b c d ⟨q, hq⟩ * toricMonomial F q ![x, y, z]
        else 0 := by
    rw [← Finset.sum_attach (emptyTetrahedronVertices s t)]
    refine Finset.sum_congr rfl fun q _ ↦ by simp [q.2]
  rw [hattach]
  simp only [emptyTetrahedronVertices_def]
  rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_pair h23]
  have h10 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h20 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have h21 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h30 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have h31 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have h32 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 1] := by
    intro h; have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact ht h1
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
    ↓reduceDIte, emptyTetrahedronCoeff, ↓reduceIte, h10, h20, h21, h30, h31, h32]
  have hm0 : toricMonomial F ![0, 0, 0] ![x, y, z] = 1 := by
    simp [toricMonomialUnit_def, Fin.prod_univ_three]
  have hm1 : toricMonomial F ![1, 0, 0] ![x, y, z] = (x : F) := by
    simp [toricMonomialUnit_def, Fin.prod_univ_three]
  have hm2 : toricMonomial F ![0, 0, 1] ![x, y, z] = (z : F) := by
    simp [toricMonomialUnit_def, Fin.prod_univ_three]
  have hm3 : toricMonomial F ![s, t, 1] ![x, y, z] = ((x ^ s * y ^ t * z : Fˣ) : F) := by
    simp [toricMonomialUnit_def, Fin.prod_univ_three, mul_assoc]
  rw [hm0, hm1, hm2, hm3]
  ring

/-- Every coefficient vector `coeff : emptyTetrahedronVertices s t → F` equals
`emptyTetrahedronCoeff F s t a b c d` for unique `(a, b, c, d)`. -/
theorem eq_emptyTetrahedronCoeff {s t : ℤ} (ht : t ≠ 0)
    (coeff : emptyTetrahedronVertices s t → F) :
    ∃ a b c d : F, coeff = emptyTetrahedronCoeff F s t a b c d ∧
      (coeff ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) := by
  let a := coeff ⟨![0, 0, 0], by simp [emptyTetrahedronVertices_def]⟩
  let b := coeff ⟨![1, 0, 0], by simp [emptyTetrahedronVertices_def]⟩
  let c := coeff ⟨![0, 0, 1], by simp [emptyTetrahedronVertices_def]⟩
  let d := coeff ⟨![s, t, 1], by simp [emptyTetrahedronVertices_def]⟩
  have h10 : (![1, 0, 0] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h20 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; exact absurd (congrFun h 2) (by decide)
  have h21 : (![0, 0, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have h30 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have h31 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![1, 0, 0] := by
    intro h; have h2 := congrFun h 2; simp at h2
  have h32 : (![s, t, 1] : Fin 3 → ℤ) ≠ ![0, 0, 1] := by
    intro h; have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    exact ht h1
  have heq : coeff = emptyTetrahedronCoeff F s t a b c d := by
    ext ⟨p, hp⟩
    simp only [emptyTetrahedronVertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · simp [emptyTetrahedronCoeff, a]
    · simp [emptyTetrahedronCoeff, b, h10]
    · simp [emptyTetrahedronCoeff, c, h20, h21]
    · simp [emptyTetrahedronCoeff, d, h30, h31, h32]
  refine ⟨a, b, c, d, heq, ?_⟩
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    rw [heq]
    ext ⟨p, hp⟩
    simp only [emptyTetrahedronVertices_def, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      simp [emptyTetrahedronCoeff, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2,
        h10, h20, h21, h30, h31, h32]
  · intro hne h0
    rcases hne with ha | hb | hc | hd
    · exact ha (congrFun h0 ⟨![0, 0, 0], by simp [emptyTetrahedronVertices_def]⟩)
    · exact hb (congrFun h0 ⟨![1, 0, 0], by simp [emptyTetrahedronVertices_def]⟩)
    · exact hc (congrFun h0 ⟨![0, 0, 1], by simp [emptyTetrahedronVertices_def]⟩)
    · exact hd (congrFun h0 ⟨![s, t, 1], by simp [emptyTetrahedronVertices_def]⟩)

private def fin3ProdEquiv (U : Type*) : (Fin 3 → U) ≃ (U × U) × U where
  toFun v := ((v 0, v 1), v 2)
  invFun p := ![p.1.1, p.1.2, p.2]
  left_inv v := by ext i; fin_cases i <;> rfl
  right_inv p := by cases p with | mk xy z => cases xy; rfl

private lemma toricZeroCount_emptyTetrahedron_eq_sum [Fintype F] [DecidableEq F]
    {s t : ℤ} (ht : t ≠ 0) (a b c d : F) :
    toricZeroCount F (emptyTetrahedronVertices s t) (emptyTetrahedronCoeff F s t a b c d) =
      ∑ xy : Fˣ × Fˣ,
        (Finset.univ.filter fun z : Fˣ ↦
          (a + b * (xy.1 : F)) +
            (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z : F) = 0).card := by
  classical
  rw [toricZeroCount_def]
  let e3 := fin3ProdEquiv Fˣ
  rw [← Finset.card_map e3.toEmbedding, Finset.map_filter]
  have hu : Finset.univ.map e3.toEmbedding =
      ((Finset.univ : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ)) ×ˢ (Finset.univ : Finset Fˣ) := by
    ext t; simp
  rw [hu, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hev : toricPolyEval F (emptyTetrahedronCoeff F s t a b c d) ![xy.1, xy.2, z] =
      (a + b * (xy.1 : F)) + (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z : F) := by
    rw [toricPolyEval_emptyTetrahedronCoeff F ht, emptyTetrahedronPoly]
    push_cast
    ring
  change (if toricPolyEval F (emptyTetrahedronCoeff F s t a b c d) ![xy.1, xy.2, z] = 0
    then 1 else 0) = _
  rw [hev]

private lemma sum_filter_linear_z_eq_ite [Fintype F] [DecidableEq F]
    (A : F) (B : Fˣ → F) :
    (∑ y : Fˣ, (Finset.univ.filter fun z : Fˣ ↦ A + B y * (z : F) = 0).card) =
      if A = 0 then
        (Fintype.card F - 1) * (Finset.univ.filter fun y : Fˣ ↦ B y = 0).card
      else
        (Fintype.card F - 1) - (Finset.univ.filter fun y : Fˣ ↦ B y = 0).card := by
  classical
  by_cases hA : A = 0
  · subst hA
    simp only [↓reduceIte, zero_add, mul_eq_zero, Units.ne_zero, or_false]
    have hterm : ∀ y : Fˣ,
        (Finset.univ.filter fun z : Fˣ ↦ B y = 0).card =
          if B y = 0 then Fintype.card F - 1 else 0 := fun y ↦ by
      by_cases hy : B y = 0
      · simp [hy, Fintype.card_units]
      · simp [hy]
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, ← Finset.sum_filter,
      Finset.sum_const, smul_eq_mul, mul_comm]
  · simp only [hA, ↓reduceIte]
    have hterm : ∀ y : Fˣ,
        (Finset.univ.filter fun z : Fˣ ↦ A + B y * (z : F) = 0).card =
          if B y = 0 then 0 else 1 := fun y ↦ by
      by_cases hy : B y = 0
      · simp [hy, hA]
      · simp only [hy, ↓reduceIte]
        let z₀ : Fˣ := Units.mk0 (-A * (B y)⁻¹) (mul_ne_zero (neg_ne_zero.mpr hA) (inv_ne_zero hy))
        have hset : (Finset.univ.filter fun z : Fˣ ↦ A + B y * (z : F) = 0) = {z₀} := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Units.ext_iff, z₀, Units.val_mk0]
          constructor
          · intro h
            have h1 : B y * (z : F) = -A := by linear_combination h
            calc
              (z : F) = (B y)⁻¹ * (B y * (z : F)) := by rw [inv_mul_cancel_left₀ hy]
              _ = -A * (B y)⁻¹ := by rw [h1]; ring
          · intro h
            rw [h, mul_comm (-A), mul_inv_cancel_left₀ hy]
            ring
        rw [hset, Finset.card_singleton]
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
    have hrew : ∀ (P : Prop) [Decidable P],
        (if P then (0 : ℕ) else 1) = (if ¬ P then 1 else 0) := fun P _ ↦ by split_ifs <;> rfl
    simp only [hrew]
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Fˣ)) (p := fun y : Fˣ ↦ B y = 0)
    have huniv : (Finset.univ : Finset Fˣ).card = Fintype.card F - 1 := by
      rw [Finset.card_univ, Fintype.card_units]
    omega

/-- **Proposition 2.1.1 (`eq:zf1`, `eq:maxzf1`)**: when $q \ge 3$, $\gcd(s, t) = 1$, $t \neq 0$,
and $a, b, c, d \in F^*$, the zero count of $f(x, y, z) = a + b x + c z + d x^s y^t z$ satisfies
$$Z(f) = q \, N(-a b^{-1}) + (q - 1)(q - 3) \le q \gcd(|t|, q - 1) + (q - 1)(q - 3),$$
with equality when $f(x, y, z) = 1 - x - z + x^s y^t z$. -/
theorem toricZeroCount_emptyTetrahedron_of_ne_zero [Fintype F] [DecidableEq F]
    (hq : 3 ≤ Fintype.card F) {s t : ℤ} (ht : t ≠ 0) (hcop : IsCoprime s t)
    {a b c d : F} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    toricZeroCount F (emptyTetrahedronVertices s t) (emptyTetrahedronCoeff F s t a b c d) ≤
      Fintype.card F * Nat.gcd t.natAbs (Fintype.card F - 1) +
        (Fintype.card F - 1) * (Fintype.card F - 3) := by
  classical
  let x₀ : Fˣ := Units.mk0 (-a * b⁻¹) (by simp [ha, hb])
  let N : Fˣ → ℕ := fun x ↦
    (Finset.univ.filter fun y : Fˣ ↦ c + d * ((x ^ s * y ^ t : Fˣ) : F) = 0).card
  have hcount : toricZeroCount F (emptyTetrahedronVertices s t)
      (emptyTetrahedronCoeff F s t a b c d) =
      ∑ x : Fˣ, if x = x₀ then (Fintype.card F - 1) * N x else (Fintype.card F - 1) - N x := by
    rw [toricZeroCount_emptyTetrahedron_eq_sum F ht, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [sum_filter_linear_z_eq_ite]
    have hab_iff : a + b * (x : F) = 0 ↔ x = x₀ := by
      simp only [Units.ext_iff, x₀, Units.val_mk0]
      constructor
      · intro h0
        have h1 : b * (x : F) = -a := by linear_combination h0
        calc
          (x : F) = b⁻¹ * (b * (x : F)) := by rw [inv_mul_cancel_left₀ hb]
          _ = -a * b⁻¹ := by rw [h1]; ring
      · intro h
        rw [h, mul_comm (-a), mul_inv_cancel_left₀ hb]
        ring
    by_cases hx : x = x₀
    · rw [hab_iff.mpr hx]
      simp only [hx, ↓reduceIte, N]
    · have hne0 : a + b * (x : F) ≠ 0 := fun h0 ↦ hx (hab_iff.mp h0)
      simp only [hx, hne0, ↓reduceIte, N]
  have hN_sum : (∑ x : Fˣ, N x) = Fintype.card F - 1 :=
    sum_fiber_bezout_torus_eq F hcop hc hd
  have hN_le : ∀ x : Fˣ, N x ≤ Fintype.card F - 1 := fun x ↦
    (Finset.card_le_univ _).trans (by rw [Fintype.card_units])
  have hsum_erase : (∑ x ∈ (Finset.univ : Finset Fˣ).erase x₀, ((Fintype.card F - 1) - N x)) =
      (Fintype.card F - 2) * (Fintype.card F - 1) - ((Fintype.card F - 1) - N x₀) := by
    have h1 : ∀ x ∈ (Finset.univ : Finset Fˣ).erase x₀,
        ((Fintype.card F - 1 : ℕ) : ℤ) - (N x : ℤ) = ((Fintype.card F - 1 - N x : ℕ) : ℤ) :=
      fun x _ ↦ (Nat.cast_sub (by have := hN_le x; omega)).symm
    have hcast :
        ((∑ x ∈ (Finset.univ : Finset Fˣ).erase x₀, ((Fintype.card F - 1) - N x) : ℕ) : ℤ) =
        ((Fintype.card F - 2) * (Fintype.card F - 1) - ((Fintype.card F - 1) - N x₀) : ℕ) := by
      rw [Nat.cast_sum, ← Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_units,
        nsmul_eq_mul]
      have herase_N : (∑ x ∈ (Finset.univ : Finset Fˣ).erase x₀, (N x : ℤ)) =
          ((Fintype.card F - 1 : ℕ) : ℤ) - (N x₀ : ℤ) := by
        have hadd := Finset.add_sum_erase (Finset.univ : Finset Fˣ) (fun x ↦ (N x : ℤ))
          (Finset.mem_univ x₀)
        have hN_sumZ : (∑ x : Fˣ, (N x : ℤ)) = ((Fintype.card F - 1 : ℕ) : ℤ) := by
          exact_mod_cast hN_sum
        linarith
      rw [herase_N, Nat.cast_sub (by have := hN_le x₀; omega)]
      have hsub_le0 :
          (Fintype.card F - 1) - N x₀ ≤ (Fintype.card F - 2) * (Fintype.card F - 1) := by
        have : 1 ≤ Fintype.card F - 2 := by omega
        calc
          (Fintype.card F - 1) - N x₀ ≤ 1 * (Fintype.card F - 1) := by omega
          _ ≤ (Fintype.card F - 2) * (Fintype.card F - 1) := Nat.mul_le_mul_right _ this
      have hq2 : ((Fintype.card F - 2 : ℕ) : ℤ) = ((Fintype.card F - 1 : ℕ) : ℤ) - 1 := by omega
      rw [Nat.cast_sub hsub_le0, Nat.cast_mul, hq2, Nat.cast_one, Nat.cast_sub (hN_le x₀)]
    exact Nat.cast_injective hcast
  have hexact_eq : toricZeroCount F (emptyTetrahedronVertices s t)
      (emptyTetrahedronCoeff F s t a b c d) =
      Fintype.card F * N x₀ + (Fintype.card F - 1) * (Fintype.card F - 3) := by
    rw [hcount, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    simp only [↓reduceIte]
    have herase_ite : (∑ x ∈ (Finset.univ : Finset Fˣ).erase x₀,
        if x = x₀ then (Fintype.card F - 1) * N x else (Fintype.card F - 1) - N x) =
        ∑ x ∈ (Finset.univ : Finset Fˣ).erase x₀, ((Fintype.card F - 1) - N x) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [(Finset.mem_erase.mp hx).1]
    rw [herase_ite, hsum_erase]
    have hNx0 := hN_le x₀
    have hq3 : 3 ≤ Fintype.card F := hq
    have hq2 : 2 ≤ Fintype.card F := by omega
    have hq1 : 1 ≤ Fintype.card F := by omega
    have hsub_le : (Fintype.card F - 1) - N x₀ ≤ (Fintype.card F - 2) * (Fintype.card F - 1) := by
      have h1 : (Fintype.card F - 1) - N x₀ ≤ 1 * (Fintype.card F - 1) := by omega
      exact h1.trans (Nat.mul_le_mul_right _ (by omega))
    zify [hq3, hq2, hq1, hNx0, hsub_le]
    ring
  rw [hexact_eq]
  refine Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _
  let target : Fˣ := Units.mk0 (-c * d⁻¹ * (((x₀ ^ s : Fˣ) : F))⁻¹)
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) (inv_ne_zero hd))
      (inv_ne_zero (Units.ne_zero _)))
  have hfib_eq : N x₀ = (Finset.univ.filter fun y : Fˣ ↦ y ^ t = target).card := by
    dsimp only [N]
    congr 1
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.ext_iff, target, Units.val_mk0,
      Units.val_mul]
    constructor
    · intro h
      have h1 : d * ((x₀ ^ s : Fˣ) : F) * ((y ^ t : Fˣ) : F) = -c := by
        linear_combination h
      have hcoeff : d * ((x₀ ^ s : Fˣ) : F) ≠ 0 := mul_ne_zero hd (Units.ne_zero _)
      calc
        ((y ^ t : Fˣ) : F) = (d * ((x₀ ^ s : Fˣ) : F))⁻¹ *
            (d * ((x₀ ^ s : Fˣ) : F) * ((y ^ t : Fˣ) : F)) := by
          rw [inv_mul_cancel_left₀ hcoeff]
        _ = -c * d⁻¹ * (((x₀ ^ s : Fˣ) : F))⁻¹ := by
          rw [h1, mul_inv]; ring
    · intro h
      rw [h]
      have hx0s : ((x₀ ^ s : Fˣ) : F) ≠ 0 := Units.ne_zero _
      field_simp [hd, hx0s]
      ring
  rw [hfib_eq]
  exact card_fiber_unitsPow_le_gcd F t target

/-- Attainability of `eq:maxzf1` for $f(x, y, z) = 1 - x - z + x^s y^t z$ when $q \ge 3$ and
$\gcd(s, t) = 1$. -/
theorem exists_toricZeroCount_emptyTetrahedron_eq_max [Fintype F] [DecidableEq F]
    (hq : 3 ≤ Fintype.card F) {s t : ℤ} (ht : t ≠ 0) (hcop : IsCoprime s t) :
    ∃ coeff : emptyTetrahedronVertices s t → F, coeff ≠ 0 ∧
      toricZeroCount F (emptyTetrahedronVertices s t) coeff =
        Fintype.card F * Nat.gcd t.natAbs (Fintype.card F - 1) +
          (Fintype.card F - 1) * (Fintype.card F - 3) := by
  classical
  let coeff := emptyTetrahedronCoeff F s t 1 (-1) (-1) 1
  have hne : coeff ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨![0, 0, 0], by simp [emptyTetrahedronVertices_def]⟩
    simp [coeff, emptyTetrahedronCoeff] at h1
  refine ⟨coeff, hne, ?_⟩
  let x₀ : Fˣ := Units.mk0 (-(1 : F) * (-1 : F)⁻¹) (by simp)
  have hx₀_one : x₀ = 1 := by ext; simp [x₀]
  let N : Fˣ → ℕ := fun x ↦
    (Finset.univ.filter fun y : Fˣ ↦ (-1 : F) + 1 * ((x ^ s * y ^ t : Fˣ) : F) = 0).card
  have hcount : toricZeroCount F (emptyTetrahedronVertices s t) coeff =
      ∑ x : Fˣ, if x = x₀ then (Fintype.card F - 1) * N x else (Fintype.card F - 1) - N x := by
    dsimp only [coeff]
    rw [toricZeroCount_emptyTetrahedron_eq_sum F ht, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp only
    rw [sum_filter_linear_z_eq_ite]
    have hab_iff : (1 : F) + (-1 : F) * (x : F) = 0 ↔ x = x₀ := by
      rw [hx₀_one]
      simp only [Units.ext_iff, Units.val_one]
      constructor
      · intro h0; linear_combination -h0
      · intro h; rw [h]; ring
    by_cases hx : x = x₀
    · rw [hab_iff.mpr hx]
      simp only [hx, ↓reduceIte, N]
    · have hne0 : (1 : F) + (-1 : F) * (x : F) ≠ 0 := fun h0 ↦ hx (hab_iff.mp h0)
      simp only [hx, hne0, ↓reduceIte, N]
  have hN_sum : (∑ x : Fˣ, N x) = Fintype.card F - 1 :=
    sum_fiber_bezout_torus_eq F hcop (by norm_num) one_ne_zero
  have hN_le : ∀ x : Fˣ, N x ≤ Fintype.card F - 1 := fun x ↦
    (Finset.card_le_univ _).trans (by rw [Fintype.card_units])
  have hNx0_eq : N x₀ = Nat.gcd t.natAbs (Fintype.card F - 1) := by
    have hset : (Finset.univ.filter fun y : Fˣ ↦ (-1 : F) + 1 * ((x₀ ^ s * y ^ t : Fˣ) : F) = 0) =
        Finset.univ.filter fun y : Fˣ ↦ y ^ t = 1 := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx₀_one, one_zpow, one_mul,
        Units.ext_iff, Units.val_one]
      constructor
      · intro h; linear_combination h
      · intro h; rw [h]; ring
    dsimp only [N]
    rw [hset]
    exact card_fiber_unitsPow_one F t
  rw [hcount, ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
  simp only [↓reduceIte]
  have herase_ite : (∑ x ∈ (Finset.univ : Finset Fˣ).erase x₀,
      if x = x₀ then (Fintype.card F - 1) * N x else (Fintype.card F - 1) - N x) =
      ∑ x ∈ (Finset.univ : Finset Fˣ).erase x₀, ((Fintype.card F - 1) - N x) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp [(Finset.mem_erase.mp hx).1]
  rw [herase_ite]
  have hsum_erase : (∑ x ∈ (Finset.univ : Finset Fˣ).erase x₀, ((Fintype.card F - 1) - N x)) =
      (Fintype.card F - 2) * (Fintype.card F - 1) - ((Fintype.card F - 1) - N x₀) := by
    have h1 : ∀ x ∈ (Finset.univ : Finset Fˣ).erase x₀,
        ((Fintype.card F - 1 : ℕ) : ℤ) - (N x : ℤ) = ((Fintype.card F - 1 - N x : ℕ) : ℤ) :=
      fun x _ ↦ (Nat.cast_sub (by have := hN_le x; omega)).symm
    have hcast :
        ((∑ x ∈ (Finset.univ : Finset Fˣ).erase x₀, ((Fintype.card F - 1) - N x) : ℕ) : ℤ) =
        ((Fintype.card F - 2) * (Fintype.card F - 1) - ((Fintype.card F - 1) - N x₀) : ℕ) := by
      rw [Nat.cast_sum, ← Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_units,
        nsmul_eq_mul]
      have herase_N : (∑ x ∈ (Finset.univ : Finset Fˣ).erase x₀, (N x : ℤ)) =
          ((Fintype.card F - 1 : ℕ) : ℤ) - (N x₀ : ℤ) := by
        have hadd := Finset.add_sum_erase (Finset.univ : Finset Fˣ) (fun x ↦ (N x : ℤ))
          (Finset.mem_univ x₀)
        have hN_sumZ : (∑ x : Fˣ, (N x : ℤ)) = ((Fintype.card F - 1 : ℕ) : ℤ) := by
          exact_mod_cast hN_sum
        linarith
      rw [herase_N, Nat.cast_sub (by have := hN_le x₀; omega)]
      have hsub_le0 :
          (Fintype.card F - 1) - N x₀ ≤ (Fintype.card F - 2) * (Fintype.card F - 1) := by
        have : 1 ≤ Fintype.card F - 2 := by omega
        calc
          (Fintype.card F - 1) - N x₀ ≤ 1 * (Fintype.card F - 1) := by omega
          _ ≤ (Fintype.card F - 2) * (Fintype.card F - 1) := Nat.mul_le_mul_right _ this
      have hq2 : ((Fintype.card F - 2 : ℕ) : ℤ) = ((Fintype.card F - 1 : ℕ) : ℤ) - 1 := by omega
      rw [Nat.cast_sub hsub_le0, Nat.cast_mul, hq2, Nat.cast_one, Nat.cast_sub (hN_le x₀)]
    exact Nat.cast_injective hcast
  rw [hsum_erase, hNx0_eq]
  have hgcd_le : Nat.gcd t.natAbs (Fintype.card F - 1) ≤ Fintype.card F - 1 :=
    Nat.gcd_le_right _ (by omega)
  have hq3 : 3 ≤ Fintype.card F := hq
  have hq2 : 2 ≤ Fintype.card F := by omega
  have hq1 : 1 ≤ Fintype.card F := by omega
  have hsub_le : (Fintype.card F - 1) - Nat.gcd t.natAbs (Fintype.card F - 1) ≤
      (Fintype.card F - 2) * (Fintype.card F - 1) := by
    have h1 : (Fintype.card F - 1) - Nat.gcd t.natAbs (Fintype.card F - 1) ≤
        1 * (Fintype.card F - 1) := by omega
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  zify [hq3, hq2, hq1, hgcd_le, hsub_le]
  ring

/-- **Proposition 2.1.2 (`eq:maxzf2`)**: when at least one coefficient of
$f(x, y, z) = a + b x + c z + d x^s y^t z$ is zero and $(a, b, c, d) \neq (0, 0, 0, 0)$, we have
$Z(f) \le (q - 1)^2$, with equality attained by $f(x, y, z) = 1 + x$ when $q \ge 3$. -/
theorem toricZeroCount_emptyTetrahedron_of_exists_zero [Fintype F] [DecidableEq F]
    {s t : ℤ} (ht : t ≠ 0)
    (hcop : IsCoprime s t)
    {a b c d : F} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0)
    (hzero : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0) :
    toricZeroCount F (emptyTetrahedronVertices s t) (emptyTetrahedronCoeff F s t a b c d) ≤
      (Fintype.card F - 1) ^ 2 := by
  classical
  rw [toricZeroCount_emptyTetrahedron_eq_sum F ht]
  have hunit_sq : (Finset.univ : Finset (Fˣ × Fˣ)).card = (Fintype.card F - 1) ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_units, sq]
  have hcount_mul_z : ∀ (B : F) (z : Fˣ), B * (z : F) = 0 ↔ B = 0 := fun B z ↦ by
    simp [Units.ne_zero]
  have hbound_of_A_ne : (∀ xy : Fˣ × Fˣ, a + b * (xy.1 : F) ≠ 0) →
      (∑ xy : Fˣ × Fˣ, (Finset.univ.filter fun z : Fˣ ↦
        (a + b * (xy.1 : F)) +
          (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z : F) = 0).card) ≤
        (Fintype.card F - 1) ^ 2 := by
    intro hA
    calc
      _ ≤ ∑ _xy : Fˣ × Fˣ, 1 := by
          refine Finset.sum_le_sum fun xy _ ↦ ?_
          by_cases hB : c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0
          · have hemp : (Finset.univ.filter fun z : Fˣ ↦
                (a + b * (xy.1 : F)) +
                  (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z : F) = 0) = ∅ := by
              ext z
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty]
              push_cast at hB ⊢
              rw [hB, zero_mul, add_zero]
              exact iff_false_intro (hA xy)
            rw [hemp, Finset.card_empty]; exact Nat.zero_le _
          · refine (Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
            have h1 : (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z₁ : F) =
                (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z₂ : F) := by
              linear_combination hz₁ - hz₂
            exact Units.ext (mul_left_cancel₀ hB h1)
      _ = (Fintype.card F - 1) ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, hunit_sq]
  have hbound_of_B_ne : (∀ xy : Fˣ × Fˣ, c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) ≠ 0) →
      (∑ xy : Fˣ × Fˣ, (Finset.univ.filter fun z : Fˣ ↦
        (a + b * (xy.1 : F)) +
          (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z : F) = 0).card) ≤
        (Fintype.card F - 1) ^ 2 := by
    intro hB
    calc
      _ ≤ ∑ _xy : Fˣ × Fˣ, 1 := by
          refine Finset.sum_le_sum fun xy _ ↦ ?_
          refine (Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
          have h1 : (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z₁ : F) =
              (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z₂ : F) := by
            linear_combination hz₁ - hz₂
          exact Units.ext (mul_left_cancel₀ (hB xy) h1)
      _ = (Fintype.card F - 1) ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, hunit_sq]
  rcases hzero with ha | hb | hc | hd
  · by_cases hb0 : b = 0
    · -- `a = 0, b = 0`: `(c + d * x^s * y^t) * z = 0`.
      have hcd : c ≠ 0 ∨ d ≠ 0 := by tauto
      have hterm : ∀ xy : Fˣ × Fˣ,
          (Finset.univ.filter fun z : Fˣ ↦
            (a + b * (xy.1 : F)) +
              (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z : F) = 0).card =
            if c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0 then
              Fintype.card F - 1 else 0 := fun xy ↦ by
        simp only [ha, hb0, zero_mul, add_zero, zero_add, hcount_mul_z]
        by_cases h0 : c + d * ((xy.1 : F) ^ s * (xy.2 : F) ^ t) = 0
        · simp [h0, Fintype.card_units]
        · simp [h0]
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      by_cases hc0 : c = 0
      · have hd0 : d ≠ 0 := by tauto
        have hemp : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
            c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0) = ∅ := by
          ext xy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc0, hd0, zero_add,
            mul_eq_zero, Units.ne_zero, or_self, Finset.notMem_empty]
        rw [hemp, Finset.card_empty, zero_mul]; exact Nat.zero_le _
      · by_cases hd0 : d = 0
        · have hemp : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
              c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0) = ∅ := by
            ext xy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc0, hd0, zero_mul,
              add_zero, Finset.notMem_empty]
          rw [hemp, Finset.card_empty, zero_mul]; exact Nat.zero_le _
        · have hcard_eq : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
              c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0).card = Fintype.card F - 1 := by
            rw [Finset.card_filter, Fintype.sum_prod_type]
            simp_rw [← Finset.card_filter]
            exact sum_fiber_bezout_torus_eq F hcop hc0 hd0
          rw [hcard_eq, ← sq]
    · exact hbound_of_A_ne fun xy ↦ by simp [ha, hb0]
  · by_cases ha0 : a = 0
    · -- Same as `a = 0, b = 0`:
      have hcd : c ≠ 0 ∨ d ≠ 0 := by tauto
      have hterm : ∀ xy : Fˣ × Fˣ,
          (Finset.univ.filter fun z : Fˣ ↦
            (a + b * (xy.1 : F)) +
              (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z : F) = 0).card =
            if c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0 then
              Fintype.card F - 1 else 0 := fun xy ↦ by
        simp only [ha0, hb, zero_mul, add_zero, zero_add, hcount_mul_z]
        by_cases h0 : c + d * ((xy.1 : F) ^ s * (xy.2 : F) ^ t) = 0
        · simp [h0, Fintype.card_units]
        · simp [h0]
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      by_cases hc0 : c = 0
      · have hd0 : d ≠ 0 := by tauto
        have hemp : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
            c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0) = ∅ := by
          ext xy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc0, hd0, zero_add,
            mul_eq_zero, Units.ne_zero, or_self, Finset.notMem_empty]
        rw [hemp, Finset.card_empty, zero_mul]; exact Nat.zero_le _
      · by_cases hd0 : d = 0
        · have hemp : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
              c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0) = ∅ := by
            ext xy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc0, hd0, zero_mul,
              add_zero, Finset.notMem_empty]
          rw [hemp, Finset.card_empty, zero_mul]; exact Nat.zero_le _
        · have hcard_eq : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦
              c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F) = 0).card = Fintype.card F - 1 := by
            rw [Finset.card_filter, Fintype.sum_prod_type]
            simp_rw [← Finset.card_filter]
            exact sum_fiber_bezout_torus_eq F hcop hc0 hd0
          rw [hcard_eq, ← sq]
    · exact hbound_of_A_ne fun xy ↦ by simp [hb, ha0]
  · by_cases hd0 : d = 0
    · -- `c = 0, d = 0`: `a + b * x = 0`.
      have hab : a ≠ 0 ∨ b ≠ 0 := by tauto
      have hterm : ∀ xy : Fˣ × Fˣ,
          (Finset.univ.filter fun z : Fˣ ↦
            (a + b * (xy.1 : F)) +
              (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z : F) = 0).card =
            if a + b * (xy.1 : F) = 0 then Fintype.card F - 1 else 0 := fun xy ↦ by
        simp only [hc, hd0, zero_mul, add_zero]
        by_cases h0 : a + b * (xy.1 : F) = 0
        · simp [h0, Fintype.card_units]
        · simp [h0]
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      by_cases hb0 : b = 0
      · have ha0 : a ≠ 0 := by tauto
        have hemp : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ a + b * (xy.1 : F) = 0) = ∅ := by
          ext xy; simp [hb0, ha0]
        rw [hemp, Finset.card_empty, zero_mul]; exact Nat.zero_le _
      · have hle : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ a + b * (xy.1 : F) = 0).card ≤
            Fintype.card F - 1 := by
          refine (Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _)
            (fun xy₁ hxy₁ xy₂ hxy₂ hy ↦ ?_)).trans
            (by rw [Finset.card_univ, Fintype.card_units])
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy₁ hxy₂
          have h1 : b * (xy₁.1 : F) = b * (xy₂.1 : F) := by linear_combination hxy₁ - hxy₂
          exact Prod.ext (Units.ext (mul_left_cancel₀ hb0 h1)) hy
        rw [sq]
        exact Nat.mul_le_mul_right _ hle
    · exact hbound_of_B_ne fun xy ↦ by
        simp only [hc, hd0, zero_add, ne_eq, mul_eq_zero, Units.ne_zero, or_false,
          not_false_eq_true]
  · by_cases hc0 : c = 0
    · have hab : a ≠ 0 ∨ b ≠ 0 := by tauto
      have hterm : ∀ xy : Fˣ × Fˣ,
          (Finset.univ.filter fun z : Fˣ ↦
            (a + b * (xy.1 : F)) +
              (c + d * ((xy.1 ^ s * xy.2 ^ t : Fˣ) : F)) * (z : F) = 0).card =
            if a + b * (xy.1 : F) = 0 then Fintype.card F - 1 else 0 := fun xy ↦ by
        simp only [hc0, hd, zero_mul, add_zero]
        by_cases h0 : a + b * (xy.1 : F) = 0
        · simp [h0, Fintype.card_units]
        · simp [h0]
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      by_cases hb0 : b = 0
      · have ha0 : a ≠ 0 := by tauto
        have hemp : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ a + b * (xy.1 : F) = 0) = ∅ := by
          ext xy; simp [hb0, ha0]
        rw [hemp, Finset.card_empty, zero_mul]; exact Nat.zero_le _
      · have hle : (Finset.univ.filter fun xy : Fˣ × Fˣ ↦ a + b * (xy.1 : F) = 0).card ≤
            Fintype.card F - 1 := by
          refine (Finset.card_le_card_of_injOn Prod.snd (fun _ _ ↦ Finset.mem_univ _)
            (fun xy₁ hxy₁ xy₂ hxy₂ hy ↦ ?_)).trans
            (by rw [Finset.card_univ, Fintype.card_units])
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hxy₁ hxy₂
          have h1 : b * (xy₁.1 : F) = b * (xy₂.1 : F) := by linear_combination hxy₁ - hxy₂
          exact Prod.ext (Units.ext (mul_left_cancel₀ hb0 h1)) hy
        rw [sq]
        exact Nat.mul_le_mul_right _ hle
    · exact hbound_of_B_ne fun xy ↦ by
        simp only [hd, hc0, zero_mul, add_zero, ne_eq, not_false_eq_true]

/-- Attainability of `eq:maxzf2` for $f(x, y, z) = 1 + x$ when $q \ge 3$. -/
theorem exists_toricZeroCount_emptyTetrahedron_eq_sq [Fintype F] [DecidableEq F]
    {s t : ℤ} (ht : t ≠ 0) :
    ∃ coeff : emptyTetrahedronVertices s t → F, coeff ≠ 0 ∧
      toricZeroCount F (emptyTetrahedronVertices s t) coeff = (Fintype.card F - 1) ^ 2 := by
  let coeff := emptyTetrahedronCoeff F s t 1 1 0 0
  have hne : coeff ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨![0, 0, 0], by simp [emptyTetrahedronVertices_def]⟩
    simp [coeff, emptyTetrahedronCoeff] at h1
  refine ⟨coeff, hne, ?_⟩
  let m1 : Fˣ := Units.mk0 (-1 : F) (by simp)
  have heq : (Finset.univ.filter fun x : Fin 3 → Fˣ ↦
      toricPolyEval F coeff x = 0) =
      Finset.univ.filter fun x : Fin 3 → Fˣ ↦ x 0 = m1 := by
    ext x
    have hx : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Units.ext_iff, m1, Units.val_mk0]
    rw [← hx, toricPolyEval_emptyTetrahedronCoeff F ht, emptyTetrahedronPoly]
    simp only [Matrix.cons_val_zero, one_mul, zero_mul, add_zero]
    constructor
    · intro h; linear_combination h
    · intro h; rw [h]; ring
  rw [toricZeroCount_def, heq]
  have hcard_bij :
      (({m1} : Finset Fˣ) ×ˢ
        ((Finset.univ : Finset Fˣ) ×ˢ (Finset.univ : Finset Fˣ))).card =
      (Finset.univ.filter fun x : Fin 3 → Fˣ ↦ x 0 = m1).card := by
    refine Finset.card_bij (fun p _ ↦ ![p.1, p.2.1, p.2.2]) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true] at hp
      simp [hp]
    · intro p₁ _ p₂ _ h
      have h0 : p₁.1 = p₂.1 := congrFun h 0
      have h1 : p₁.2.1 = p₂.2.1 := congrFun h 1
      have h2 : p₁.2.2 = p₂.2.2 := congrFun h 2
      exact Prod.ext h0 (Prod.ext h1 h2)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨(x 0, (x 1, x 2)), ?_, ?_⟩
      · simp [hx]
      · ext i; fin_cases i <;> rfl
  rw [← hcard_bij, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_product,
    Finset.card_univ, Fintype.card_units, sq]

/-- **Theorem `thm:mindist4`**: for any finite field $\mathbb{F}_q$ with $q \ge 3$ and any
integers $s, t$ with $t \ge 1$ and $\gcd(s, t) = 1$, the minimum Hamming distance of the
$4$-dimensional toric code $C_{T(s, t)}$ is
$$d(C_{T(s, t)}) = \begin{cases}
  (q - 1)^3 - (q - 1)^2 & \text{if } \gcd(t, q - 1) = 1, \\
  (q - 1)^3 - (q - 1)(q - 3) - q \gcd(t, q - 1) & \text{otherwise.}
\end{cases}$$ -/
theorem hammingMinDist_emptyTetrahedron [Fintype F] [DecidableEq F] (hq : 3 ≤ Fintype.card F)
    {s t : ℤ} (ht : 1 ≤ t) (hcop : IsCoprime s t) :
    Set.hammingMinDist
      (toricCode F (emptyTetrahedronVertices s t) : Set ((Fin 3 → Fˣ) → F)) =
      if Nat.gcd t.natAbs (Fintype.card F - 1) = 1 then
        (Fintype.card F - 1) ^ 3 - (Fintype.card F - 1) ^ 2
      else
        (Fintype.card F - 1) ^ 3 - (Fintype.card F - 1) * (Fintype.card F - 3) -
          Fintype.card F * Nat.gcd t.natAbs (Fintype.card F - 1) := by
  have ht0 : t ≠ 0 := by omega
  have hS_ne : (emptyTetrahedronVertices s t).Nonempty := ⟨![0, 0, 0], by
    simp [emptyTetrahedronVertices_def]⟩
  let q := Fintype.card F
  let g := Nat.gcd t.natAbs (q - 1)
  have hqZ : (3 : ℤ) ≤ (Fintype.card F : ℤ) := by exact_mod_cast hq
  have hq_sub : (2 : ℤ) ≤ (Fintype.card F : ℤ) - 1 := by omega
  have hq_cube : (2 : ℤ) * ((Fintype.card F : ℤ) - 1) ^ 2 ≤ ((Fintype.card F : ℤ) - 1) ^ 3 := by
    nlinarith [hq_sub]
  have hg_le : g ≤ q - 1 := Nat.gcd_le_right _ (by omega)
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
    intro h0
    have hq1 : q - 1 = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
    omega)
  have hM1_lt : q * g + (q - 1) * (q - 3) < (q - 1) ^ 3 := by
    have h1 : q * g + (q - 1) * (q - 3) ≤ q * (q - 1) + (q - 1) * (q - 3) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left q hg_le) _
    have h2 : q * (q - 1) + (q - 1) * (q - 3) < (q - 1) ^ 3 := by
      dsimp only [q]
      zify [show 3 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F by omega]
      nlinarith [hqZ, hq_sub, hq_cube]
    exact lt_of_le_of_lt h1 h2
  have hM2_lt : (q - 1) ^ 2 < (q - 1) ^ 3 := by
    dsimp only [q]
    zify [show 3 ≤ Fintype.card F by omega, show 1 ≤ Fintype.card F by omega]
    nlinarith [hqZ, hq_sub, hq_cube]
  split_ifs with hg1
  · rw [hammingMinDist_toricCode_eq_sub_of_bound F (emptyTetrahedronVertices s t) hS_ne
      ((q - 1) ^ 2) hM2_lt _ (exists_toricZeroCount_emptyTetrahedron_eq_sq F ht0)]
    intro coeff hcoeff
    obtain ⟨a, b, c, d, rfl, hne_iff⟩ := eq_emptyTetrahedronCoeff F ht0 coeff
    have hne := hne_iff.mp hcoeff
    by_cases hzero : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0
    · exact toricZeroCount_emptyTetrahedron_of_exists_zero F ht0 hcop hne hzero
    · push Not at hzero
      have h1 := toricZeroCount_emptyTetrahedron_of_ne_zero F hq ht0 hcop
        hzero.1 hzero.2.1 hzero.2.2.1 hzero.2.2.2
      rw [hg1, mul_one] at h1
      have hcmp : q + (q - 1) * (q - 3) ≤ (q - 1) ^ 2 := by
        dsimp only [q]
        have h1' : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
        have h3' : ((Fintype.card F - 3 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 3 := by omega
        exact_mod_cast (by
          push_cast [h1', h3']
          nlinarith [hqZ] :
            ((Fintype.card F + (Fintype.card F - 1) * (Fintype.card F - 3) : ℕ) : ℤ) ≤
              (((Fintype.card F - 1) ^ 2 : ℕ) : ℤ))
      exact h1.trans hcmp
  · have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun h0 ↦ by
      have : q - 1 = 0 := (Nat.gcd_eq_zero_iff.mp h0).2; omega
    have hg2 : 2 ≤ g := by dsimp only [g, q] at hg_pos ⊢; omega
    rw [← Nat.sub_add_eq,
      hammingMinDist_toricCode_eq_sub_of_bound F (emptyTetrahedronVertices s t) hS_ne
        (q * g + (q - 1) * (q - 3)) hM1_lt _
        (by
          simpa [add_comm] using exists_toricZeroCount_emptyTetrahedron_eq_max F hq ht0 hcop)]
    · dsimp only [q, g]
      congr 1
      ring
    · intro coeff hcoeff
      obtain ⟨a, b, c, d, rfl, hne_iff⟩ := eq_emptyTetrahedronCoeff F ht0 coeff
      have hne := hne_iff.mp hcoeff
      by_cases hzero : a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0
      · have h1 := toricZeroCount_emptyTetrahedron_of_exists_zero F ht0 hcop hne hzero
        have hcmp : (q - 1) ^ 2 ≤ q * g + (q - 1) * (q - 3) := by
          dsimp only [q, g]
          have h1' : ((Fintype.card F - 1 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 1 := by omega
          have h3' : ((Fintype.card F - 3 : ℕ) : ℤ) = (Fintype.card F : ℤ) - 3 := by omega
          have hg2Z : (2 : ℤ) ≤ (Nat.gcd t.natAbs (Fintype.card F - 1) : ℤ) := by
            exact_mod_cast hg2
          exact_mod_cast (by
            push_cast [h1', h3']
            nlinarith [hqZ, hg2Z] :
              (((Fintype.card F - 1) ^ 2 : ℕ) : ℤ) ≤
                ((Fintype.card F * Nat.gcd t.natAbs (Fintype.card F - 1) +
                  (Fintype.card F - 1) * (Fintype.card F - 3) : ℕ) : ℤ))
        exact h1.trans hcmp
      · push Not at hzero
        have h1 := toricZeroCount_emptyTetrahedron_of_ne_zero F hq ht0 hcop
          hzero.1 hzero.2.1 hzero.2.2.1 hzero.2.2.2
        simpa [q, g, add_comm] using h1

end EmptyTetrahedronMinDist

end

end Papers.arxiv_2103_16763
