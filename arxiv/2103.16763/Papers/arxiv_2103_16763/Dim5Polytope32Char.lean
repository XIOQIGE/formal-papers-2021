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
public import Papers.arxiv_2103_16763.Dim5UnitsRat

import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nowhere-Zero Codewords and Character-Relation Invariant for $P^{(3,2)}(s, t)$

This module establishes the foundational invariants of $5$-dimensional toric codes on
$P^{(3,2)}(s, t)$ used both for classifying $C_{P^{(3,2)}(s, t)}$ up to monomial equivalence and
for separating width-$1$ signatures in Section 4.2 of Braun, Carzon, Gorham, and Jabbusch
(*Classifying toric 3-fold codes of dimensions 4 and 5*, `arXiv:2103.16763`):

* `polytope32Pt`, `polytope32FinEquiv`: explicit `Fin 5` indexing of `polytope32Vertices s t`
  whenever $(s, t) \ne (0, 0)$.
* `eq_single_monomial_of_forall_toricPolyEval_polytope32_ne_zero`: every nowhere-zero codeword in
  $C_{P^{(3,2)}(s, t)}$ (for $q \ge 4$, $t \ne 0$, and $\gcd(s, t) = 1$) is a nonzero scalar
  multiple of a single vertex monomial.
* `exists_polytope32_character_relation`: any monomial equivalence $C_S \sim C_{P^{(3,2)}(s, t)}$
  ($q \ge 4$, $t \ne 0$, $\gcd(s, t) = 1$) induces a map $\sigma : S \to P^{(3,2)}(s, t)$ separating
  modulo-$(q - 1)$-distinct lattice points and preserving affine dependencies modulo $q - 1$.
-/

namespace Papers.arxiv_2103_16763

@[expose] public section

open TauCeti

/-! ### 1. Indexed vertices of $P^{(3,2)}(s, t)$ -/

section IndexedVertices

/-- Ordered $5$-tuple of vertices of $P^{(3,2)}(s, t)$:
$((0,0,0), (1,0,0), (0,1,0), (0,0,1), (s,t,1))$. -/
def polytope32Pt (s t : ℤ) : Fin 5 → Fin 3 → ℤ :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![s, t, 1]]

theorem polytope32Pt_zero (s t : ℤ) : polytope32Pt s t 0 = ![0, 0, 0] := rfl
theorem polytope32Pt_one (s t : ℤ) : polytope32Pt s t 1 = ![1, 0, 0] := rfl
theorem polytope32Pt_two (s t : ℤ) : polytope32Pt s t 2 = ![0, 1, 0] := rfl
theorem polytope32Pt_three (s t : ℤ) : polytope32Pt s t 3 = ![0, 0, 1] := rfl
theorem polytope32Pt_four (s t : ℤ) : polytope32Pt s t 4 = ![s, t, 1] := rfl

theorem polytope32Pt_mem (s t : ℤ) (i : Fin 5) :
    polytope32Pt s t i ∈ polytope32Vertices s t := by
  fin_cases i <;> simp [polytope32Pt, polytope32Vertices_def]

theorem polytope32Pt_injective {s t : ℤ} (hst : ¬ (s = 0 ∧ t = 0)) :
    Function.Injective (polytope32Pt s t)
  | 0, 0, _ | 1, 1, _ | 2, 2, _ | 3, 3, _ | 4, 4, _ => rfl
  | 0, 1, h | 2, 1, h | 3, 1, h => absurd (congrFun h 0) Int.zero_ne_one
  | 1, 0, h | 1, 2, h | 1, 3, h => absurd (congrFun h 0) Int.one_ne_zero
  | 0, 2, h | 3, 2, h => absurd (congrFun h 1) Int.zero_ne_one
  | 2, 0, h | 2, 3, h => absurd (congrFun h 1) Int.one_ne_zero
  | 0, 3, h | 0, 4, h | 1, 4, h | 2, 4, h => absurd (congrFun h 2) Int.zero_ne_one
  | 3, 0, h | 4, 0, h | 4, 1, h | 4, 2, h => absurd (congrFun h 2) Int.one_ne_zero
  | 3, 4, h => absurd ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩ hst
  | 4, 3, h => absurd ⟨congrFun h 0, congrFun h 1⟩ hst

/-- Explicit equivalence `Fin 5 ≃ polytope32Vertices s t` when $(s, t) \ne (0, 0)$. -/
noncomputable def polytope32FinEquiv {s t : ℤ} (hst : ¬ (s = 0 ∧ t = 0)) :
    Fin 5 ≃ polytope32Vertices s t :=
  Equiv.ofBijective (fun i ↦ ⟨polytope32Pt s t i, polytope32Pt_mem s t i⟩)
    ⟨fun i j h ↦ polytope32Pt_injective hst (congrArg Subtype.val h), fun q ↦ by
      have hq := q.2
      simp only [polytope32Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with h | h | h | h | h
      · exact ⟨0, Subtype.ext h.symm⟩
      · exact ⟨1, Subtype.ext h.symm⟩
      · exact ⟨2, Subtype.ext h.symm⟩
      · exact ⟨3, Subtype.ext h.symm⟩
      · exact ⟨4, Subtype.ext h.symm⟩⟩

@[simp]
theorem polytope32FinEquiv_val {s t : ℤ} (hst : ¬ (s = 0 ∧ t = 0)) (i : Fin 5) :
    (polytope32FinEquiv hst i).1 = polytope32Pt s t i := rfl

end IndexedVertices

/-! ### 2. Nowhere-zero codewords and character-relation invariant -/

section CharacterRelation

/-- Every nowhere-zero codeword in $C_{P^{(3,2)}(s, t)}$ (for $q \ge 4$, $t \ne 0$, and
$\gcd(s, t) = 1$) is a nonzero scalar multiple of a single monomial vertex character. -/
theorem eq_single_monomial_of_forall_toricPolyEval_polytope32_ne_zero
    (F : Type*) [Field F] [Fintype F] (hq : 4 ≤ Fintype.card F)
    {s t : ℤ} (ht : t ≠ 0) (hgcd : Nat.gcd s.natAbs t.natAbs = 1)
    (c : polytope32Vertices s t → F)
    (hne : ∀ x : Fin 3 → Fˣ, toricPolyEval F c x ≠ 0) :
    ∃ (p : polytope32Vertices s t) (α : Fˣ), ∀ x : Fin 3 → Fˣ,
      toricPolyEval F c x = (α : F) * toricMonomial F p.1 x := by
  classical
  let q₀ : polytope32Vertices s t := ⟨![0, 0, 0], by simp [polytope32Vertices_def]⟩
  let q₁ : polytope32Vertices s t := ⟨![1, 0, 0], by simp [polytope32Vertices_def]⟩
  let q₂ : polytope32Vertices s t := ⟨![0, 1, 0], by simp [polytope32Vertices_def]⟩
  let q₃ : polytope32Vertices s t := ⟨![0, 0, 1], by simp [polytope32Vertices_def]⟩
  let q₄ : polytope32Vertices s t := ⟨![s, t, 1], by simp [polytope32Vertices_def]⟩
  let a := c q₀
  let b := c q₁
  let cc := c q₂
  let d := c q₃
  let e := c q₄
  have hq01 : q₀ ≠ q₁ := fun h ↦ by
    have h0 := congrFun (Subtype.ext_iff.mp h) 0; simp [q₀, q₁] at h0
  have hq02 : q₀ ≠ q₂ := fun h ↦ by
    have h1 := congrFun (Subtype.ext_iff.mp h) 1; simp [q₀, q₂] at h1
  have hq03 : q₀ ≠ q₃ := fun h ↦ by
    have h2 := congrFun (Subtype.ext_iff.mp h) 2; simp [q₀, q₃] at h2
  have hq04 : q₀ ≠ q₄ := fun h ↦ by
    have h2 := congrFun (Subtype.ext_iff.mp h) 2; simp [q₀, q₄] at h2
  have hq12 : q₁ ≠ q₂ := fun h ↦ by
    have h0 := congrFun (Subtype.ext_iff.mp h) 0; simp [q₁, q₂] at h0
  have hq13 : q₁ ≠ q₃ := fun h ↦ by
    have h0 := congrFun (Subtype.ext_iff.mp h) 0; simp [q₁, q₃] at h0
  have hq14 : q₁ ≠ q₄ := fun h ↦ by
    have h2 := congrFun (Subtype.ext_iff.mp h) 2; simp [q₁, q₄] at h2
  have hq23 : q₂ ≠ q₃ := fun h ↦ by
    have h1 := congrFun (Subtype.ext_iff.mp h) 1; simp [q₂, q₃] at h1
  have hq24 : q₂ ≠ q₄ := fun h ↦ by
    have h2 := congrFun (Subtype.ext_iff.mp h) 2; simp [q₂, q₄] at h2
  have hq34 : q₃ ≠ q₄ := fun h ↦ by
    have h1 := congrFun (Subtype.ext_iff.mp h) 1; simp [q₃, q₄] at h1; exact ht h1.symm
  have huniv_eq : (Finset.univ : Finset (polytope32Vertices s t)) = {q₀, q₁, q₂, q₃, q₄} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hq := q.2
    simp only [polytope32Vertices_def, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h | h | h | h
    · left; exact Subtype.ext h
    · right; left; exact Subtype.ext h
    · right; right; left; exact Subtype.ext h
    · right; right; right; left; exact Subtype.ext h
    · right; right; right; right; exact Subtype.ext h
  have heval : ∀ x₀ x₁ x₂ : Fˣ, toricPolyEval F c ![x₀, x₁, x₂] =
      a + b * (x₀ : F) + cc * (x₁ : F) +
        (d + e * (((x₀ ^ s * x₁ ^ t : Fˣ) : F))) * (x₂ : F) := by
    intro x₀ x₁ x₂
    rw [toricPolyEval_apply, huniv_eq,
      Finset.sum_insert (by simp [hq01, hq02, hq03, hq04]),
      Finset.sum_insert (by simp [hq12, hq13, hq14]),
      Finset.sum_insert (by simp [hq23, hq24]),
      Finset.sum_pair hq34]
    have hm0 : toricMonomial F q₀.1 ![x₀, x₁, x₂] = 1 := by
      simp [q₀, toricMonomialUnit_def, Fin.prod_univ_three]
    have hm1 : toricMonomial F q₁.1 ![x₀, x₁, x₂] = (x₀ : F) := by
      simp [q₁, toricMonomialUnit_def, Fin.prod_univ_three]
    have hm2 : toricMonomial F q₂.1 ![x₀, x₁, x₂] = (x₁ : F) := by
      simp [q₂, toricMonomialUnit_def, Fin.prod_univ_three]
    have hm3 : toricMonomial F q₃.1 ![x₀, x₁, x₂] = (x₂ : F) := by
      simp [q₃, toricMonomialUnit_def, Fin.prod_univ_three]
    have hm4 : toricMonomial F q₄.1 ![x₀, x₁, x₂] =
        (((x₀ ^ s * x₁ ^ t : Fˣ) : F)) * (x₂ : F) := by
      simp [q₄, toricMonomialUnit_def, Fin.prod_univ_three, Units.val_mul, mul_assoc]
    rw [hm0, hm1, hm2, hm3, hm4]
    simp only [a, b, cc, d, e]
    ring
  have hxy_or : ∀ x₀ x₁ : Fˣ,
      a + b * (x₀ : F) + cc * (x₁ : F) = 0 ∨ d + e * (((x₀ ^ s * x₁ ^ t : Fˣ) : F)) = 0 := by
    intro x₀ x₁
    by_contra hboth
    push Not at hboth
    generalize hD : d + e * (((x₀ ^ s * x₁ ^ t : Fˣ) : F)) = D at hboth
    let x₂ : Fˣ := Units.mk0
      (-(a + b * (x₀ : F) + cc * (x₁ : F)) * D⁻¹)
      (mul_ne_zero (neg_ne_zero.mpr hboth.1) (inv_ne_zero hboth.2))
    apply hne ![x₀, x₁, x₂]
    rw [heval, hD]
    simp only [x₂, Units.val_mk0]
    field_simp [hboth.2]; ring
  by_cases hde : d = 0 ∧ e = 0
  · have hlin : ∀ x₀ x₁ : Fˣ, a + b * (x₀ : F) + cc * (x₁ : F) ≠ 0 := by
      intro x₀ x₁
      have h := hne ![x₀, x₁, 1]
      rwa [heval, hde.1, hde.2, zero_mul, add_zero, zero_mul, add_zero] at h
    have h_not_bc : ¬ (b ≠ 0 ∧ cc ≠ 0) := by
      rintro ⟨hb, hcc⟩
      obtain ⟨z₁, z₂, _, h12, _, _⟩ := exists_three_units hq
      have hne_z : a + cc * (z₁ : F) ≠ 0 ∨ a + cc * (z₂ : F) ≠ 0 := by
        by_contra h0; push Not at h0
        have : cc * ((z₁ : F) - (z₂ : F)) = 0 := by linear_combination h0.1 - h0.2
        exact hcc ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr fun h ↦ h12 (Units.ext h)))
      rcases hne_z with hz | hz
      · let x₀ : Fˣ := Units.mk0 (-(a + cc * (z₁ : F)) * b⁻¹)
          (mul_ne_zero (neg_ne_zero.mpr hz) (inv_ne_zero hb))
        apply hlin x₀ z₁
        simp only [x₀, Units.val_mk0]; field_simp [hb]; ring
      · let x₀ : Fˣ := Units.mk0 (-(a + cc * (z₂ : F)) * b⁻¹)
          (mul_ne_zero (neg_ne_zero.mpr hz) (inv_ne_zero hb))
        apply hlin x₀ z₂
        simp only [x₀, Units.val_mk0]; field_simp [hb]; ring
    have h_not_ab : ¬ (a ≠ 0 ∧ b ≠ 0) := by
      rintro ⟨ha, hb⟩
      have hcc0 : cc = 0 := by_contra fun hcc ↦ h_not_bc ⟨hb, hcc⟩
      let x₀ : Fˣ := Units.mk0 (-a * b⁻¹) (mul_ne_zero (neg_ne_zero.mpr ha) (inv_ne_zero hb))
      apply hlin x₀ 1
      simp only [x₀, Units.val_mk0, hcc0, zero_mul, add_zero]; field_simp [hb]; ring
    have h_not_ac : ¬ (a ≠ 0 ∧ cc ≠ 0) := by
      rintro ⟨ha, hcc⟩
      have hb0 : b = 0 := by_contra fun hb ↦ h_not_bc ⟨hb, hcc⟩
      let x₁ : Fˣ := Units.mk0 (-a * cc⁻¹) (mul_ne_zero (neg_ne_zero.mpr ha) (inv_ne_zero hcc))
      apply hlin 1 x₁
      simp only [x₁, Units.val_mk0, hb0, zero_mul, add_zero]; field_simp [hcc]; ring
    have hx_vec : ∀ x : Fin 3 → Fˣ, ![x 0, x 1, x 2] = x := by
      intro x; ext i; fin_cases i <;> rfl
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have hcc : cc ≠ 0 := fun hcc ↦ by have := hlin 1 1; simp [ha, hb, hcc] at this
        refine ⟨q₂, Units.mk0 cc hcc, fun x ↦ ?_⟩
        rw [← hx_vec x, heval]
        simp [q₂, ha, hb, hde.1, hde.2, toricMonomialUnit_def, Fin.prod_univ_three]
      · have hcc0 : cc = 0 := by_contra fun hcc ↦ h_not_bc ⟨hb, hcc⟩
        refine ⟨q₁, Units.mk0 b hb, fun x ↦ ?_⟩
        rw [← hx_vec x, heval]
        simp [q₁, ha, hcc0, hde.1, hde.2, toricMonomialUnit_def, Fin.prod_univ_three]
    · have hb0 : b = 0 := by_contra fun hb ↦ h_not_ab ⟨ha, hb⟩
      have hcc0 : cc = 0 := by_contra fun hcc ↦ h_not_ac ⟨ha, hcc⟩
      refine ⟨q₀, Units.mk0 a ha, fun x ↦ ?_⟩
      rw [← hx_vec x, heval]
      simp [q₀, hb0, hcc0, hde.1, hde.2, toricMonomialUnit_def, Fin.prod_univ_three]
  · have hex_w : ∃ w : Fˣ, d + e * (w : F) ≠ 0 := by
      obtain ⟨w₁, w₂, _, h12, _, _⟩ := exists_three_units hq
      by_contra hall; push Not at hall
      have h1 := hall w₁; have h2 := hall w₂
      have : e * ((w₁ : F) - (w₂ : F)) = 0 := by linear_combination h1 - h2
      have he0 : e = 0 := (mul_eq_zero.mp this).resolve_right
        (sub_ne_zero.mpr fun h ↦ h12 (Units.ext h))
      have hd0 : d = 0 := by
        have := h1
        rw [he0, zero_mul, add_zero] at this
        exact this
      exact hde ⟨hd0, he0⟩
    have habc0 : a = 0 ∧ b = 0 ∧ cc = 0 := by
      have hcc0 : cc = 0 := by
        by_contra hcc
        by_cases he0 : e = 0
        · have hd0 : d ≠ 0 := fun hd ↦ hde ⟨hd, he0⟩
          obtain ⟨z₁, z₂, _, h12, _, _⟩ := exists_three_units hq
          have r1 := (hxy_or 1 z₁).resolve_right (by simp [he0, hd0])
          have r2 := (hxy_or 1 z₂).resolve_right (by simp [he0, hd0])
          have : cc * ((z₁ : F) - (z₂ : F)) = 0 := by linear_combination r1 - r2
          exact hcc
            ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr fun h ↦ h12 (Units.ext h)))
        · by_cases hyt1 : ∀ y : Fˣ, y ^ t = 1
          · obtain ⟨z₁, z₂, _, h12, _, _⟩ := exists_three_units hq
            have hu_ne : d + e * ((z₁ ^ s : Fˣ) : F) ≠ 0 ∨ d + e * ((z₂ ^ s : Fˣ) : F) ≠ 0 := by
              by_contra h0; push Not at h0
              have : e * (((z₁ ^ s : Fˣ) : F) - ((z₂ ^ s : Fˣ) : F)) = 0 := by
                linear_combination h0.1 - h0.2
              have heq_zs : z₁ ^ s = z₂ ^ s := Units.ext (sub_eq_zero.mp
                ((mul_eq_zero.mp this).resolve_left he0))
              obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
              have hord : orderOf ξ = Fintype.card F - 1 := by
                rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card,
                  Fintype.card_units]
              have hdvd_t : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ t := by
                rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.mpr (hyt1 ξ)
              have hdvd_t_abs : (Fintype.card F - 1) ∣ t.natAbs :=
                (Int.natCast_dvd (m := Fintype.card F - 1) (n := t.natAbs)).mp
                  (Int.dvd_natAbs.mpr hdvd_t)
              have hcop_s : Nat.Coprime s.natAbs (Fintype.card F - 1) := by
                rw [Nat.coprime_iff_gcd_eq_one]
                apply Nat.eq_one_of_dvd_one
                conv_rhs => rw [← hgcd]
                exact Nat.dvd_gcd (Nat.gcd_dvd_left s.natAbs (Fintype.card F - 1))
                  ((Nat.gcd_dvd_right s.natAbs (Fintype.card F - 1)).trans hdvd_t_abs)
              have hbez := Nat.gcd_eq_gcd_ab s.natAbs (Fintype.card F - 1)
              rw [Nat.coprime_iff_gcd_eq_one.mp hcop_s, Nat.cast_one] at hbez
              let c₀ : ℤ := if 0 ≤ s then Nat.gcdA s.natAbs (Fintype.card F - 1)
                else -Nat.gcdA s.natAbs (Fintype.card F - 1)
              have hc₀s : s * c₀ = (s.natAbs : ℤ) * Nat.gcdA s.natAbs (Fintype.card F - 1) := by
                dsimp only [c₀]; split_ifs with hs0
                · rw [Int.natAbs_of_nonneg hs0]
                · push Not at hs0; rw [Int.ofNat_natAbs_of_nonpos hs0.le]; ring
              have hpow_c0 : ∀ u : Fˣ, (u ^ s) ^ c₀ = u := by
                intro u
                rw [← _root_.zpow_mul, hc₀s,
                  show (s.natAbs : ℤ) * Nat.gcdA s.natAbs (Fintype.card F - 1) =
                    1 - ((Fintype.card F - 1 : ℕ) : ℤ) *
                      Nat.gcdB s.natAbs (Fintype.card F - 1) by
                    linear_combination -hbez,
                  _root_.zpow_sub, zpow_one, _root_.zpow_mul, _root_.zpow_natCast,
                  ← Fintype.card_units, pow_card_eq_one, one_zpow, inv_one, mul_one]
              exact h12 (by rw [← hpow_c0 z₁, ← hpow_c0 z₂, heq_zs])
            rcases hu_ne with hu | hu
            · have r1 := (hxy_or z₁ z₁).resolve_right (by simpa [hyt1] using hu)
              have r2 := (hxy_or z₁ z₂).resolve_right (by simpa [hyt1] using hu)
              have : cc * ((z₁ : F) - (z₂ : F)) = 0 := by linear_combination r1 - r2
              exact hcc ((mul_eq_zero.mp this).resolve_right
                (sub_ne_zero.mpr fun h ↦ h12 (Units.ext h)))
            · have r1 := (hxy_or z₂ z₁).resolve_right (by simpa [hyt1] using hu)
              have r2 := (hxy_or z₂ z₂).resolve_right (by simpa [hyt1] using hu)
              have : cc * ((z₁ : F) - (z₂ : F)) = 0 := by linear_combination r1 - r2
              exact hcc ((mul_eq_zero.mp this).resolve_right
                (sub_ne_zero.mpr fun h ↦ h12 (Units.ext h)))
          · push Not at hyt1
            obtain ⟨y_ne, hy_ne⟩ := hyt1
            let BadY := Finset.univ.filter fun y : Fˣ ↦ d + e * ((y ^ t : Fˣ) : F) = 0
            have hBadY_le : BadY.card ≤ Nat.gcd t.natAbs (Fintype.card F - 1) := by
              by_cases hemp : BadY = ∅
              · simp [hemp]
              · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
                have hy₀_mem := Finset.mem_filter.mp hy₀
                have hsub : BadY ⊆
                    Finset.univ.filter fun y : Fˣ ↦ unitsPowHom F t y = unitsPowHom F t y₀ := by
                  intro y hy
                  simp only [BadY, Finset.mem_filter, Finset.mem_univ, true_and] at hy hy₀_mem ⊢
                  change y ^ t = y₀ ^ t
                  apply Units.ext
                  apply mul_left_cancel₀ he0
                  linear_combination hy - hy₀_mem
                exact (Finset.card_le_card hsub).trans (card_fiber_unitsPow_le_gcd F t _)
            have hg_lt : Nat.gcd t.natAbs (Fintype.card F - 1) < Fintype.card F - 1 := by
              refine lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)) ?_
              intro hg_eq
              apply hy_ne
              have hdvd : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ t := by
                rw [← hg_eq]; exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
              obtain ⟨c', hc'⟩ := hdvd
              rw [hc', _root_.zpow_mul, _root_.zpow_natCast, ← Fintype.card_units,
                pow_card_eq_one, one_zpow]
            have hg_le_half : 2 * Nat.gcd t.natAbs (Fintype.card F - 1) ≤ Fintype.card F - 1 := by
              obtain ⟨k, hk⟩ := Nat.gcd_dvd_right t.natAbs (Fintype.card F - 1)
              have hk2 : 2 ≤ k := by
                by_contra hk_lt
                interval_cases k
                · rw [mul_zero] at hk; omega
                · rw [mul_one] at hk; exact hg_lt.ne hk.symm
              nlinarith
            have hgood_ge2 : 2 ≤ (Finset.univ \ BadY).card := by
              have hcard_u : (Finset.univ : Finset Fˣ).card = Fintype.card F - 1 := by
                rw [Finset.card_univ, Fintype.card_units]
              have hsub_card : (Finset.univ \ BadY).card =
                  (Finset.univ : Finset Fˣ).card - BadY.card := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _)]
              omega
            obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hgood_ge2
            rw [Finset.card_eq_two] at hS_card
            obtain ⟨y₁, y₂, hy12, hS_eq⟩ := hS_card
            have hm1 : y₁ ∈ Finset.univ \ BadY := hS_sub (by simp [hS_eq])
            have hm2 : y₂ ∈ Finset.univ \ BadY := hS_sub (by simp [hS_eq])
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, BadY,
              Finset.mem_filter] at hm1 hm2
            have r1 := (hxy_or 1 y₁).resolve_right (by simpa [one_zpow] using hm1)
            have r2 := (hxy_or 1 y₂).resolve_right (by simpa [one_zpow] using hm2)
            have : cc * ((y₁ : F) - (y₂ : F)) = 0 := by linear_combination r1 - r2
            exact hcc ((mul_eq_zero.mp this).resolve_right
              (sub_ne_zero.mpr fun h ↦ hy12 (Units.ext h)))
      have hb0 : b = 0 := by
        by_contra hb
        obtain ⟨z₁, z₂, z₃, h12, h13, h23⟩ := exists_three_units hq
        have h_at_most_one : ∀ u₁ u₂ : Fˣ, u₁ ≠ u₂ →
            (a + b * (u₁ : F) = 0 ∧ a + b * (u₂ : F) = 0) → False := by
          intro u₁ u₂ hu12 ⟨r1, r2⟩
          have : b * ((u₁ : F) - (u₂ : F)) = 0 := by linear_combination r1 - r2
          exact hb
            ((mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr fun h ↦ hu12 (Units.ext h)))
        have hbad_u : ∀ u₁ u₂ : Fˣ, u₁ ≠ u₂ →
            a + b * (u₁ : F) ≠ 0 → a + b * (u₂ : F) ≠ 0 → False := by
          intro u₁ u₂ hu12 hu1 hu2
          have hd1 : ∀ y : Fˣ, d + e * (((u₁ ^ s * y ^ t : Fˣ) : F)) = 0 := fun y ↦
            (hxy_or u₁ y).resolve_left (by simpa [hcc0] using hu1)
          have hd2 : ∀ y : Fˣ, d + e * (((u₂ ^ s * y ^ t : Fˣ) : F)) = 0 := fun y ↦
            (hxy_or u₂ y).resolve_left (by simpa [hcc0] using hu2)
          have he0 : e ≠ 0 := fun he ↦ by
            have := hd1 1
            rw [he, zero_mul, add_zero] at this
            exact hde ⟨this, he⟩
          have hyt1 : ∀ y : Fˣ, y ^ t = 1 := by
            intro y
            have h1 := hd1 y; have h0 := hd1 1
            rw [one_zpow, mul_one] at h0
            have : e * (((u₁ ^ s * y ^ t : Fˣ) : F) - ((u₁ ^ s : Fˣ) : F)) = 0 := by
              linear_combination h1 - h0
            have heq := Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left he0))
            exact mul_left_cancel (by simpa using heq : u₁ ^ s * y ^ t = u₁ ^ s * 1)
          have heq_us : u₁ ^ s = u₂ ^ s := by
            have h1 := hd1 1; have h2 := hd2 1
            rw [one_zpow, mul_one] at h1 h2
            have : e * (((u₁ ^ s : Fˣ) : F) - ((u₂ ^ s : Fˣ) : F)) = 0 := by
              linear_combination h1 - h2
            exact Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left he0))
          obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
          have hord : orderOf ξ = Fintype.card F - 1 := by
            rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card,
              Fintype.card_units]
          have hdvd_t : ((Fintype.card F - 1 : ℕ) : ℤ) ∣ t := by
            rw [← hord]; exact orderOf_dvd_iff_zpow_eq_one.mpr (hyt1 ξ)
          have hdvd_t_abs : (Fintype.card F - 1) ∣ t.natAbs :=
            (Int.natCast_dvd (m := Fintype.card F - 1) (n := t.natAbs)).mp
              (Int.dvd_natAbs.mpr hdvd_t)
          have hcop_s : Nat.Coprime s.natAbs (Fintype.card F - 1) := by
            rw [Nat.coprime_iff_gcd_eq_one]
            apply Nat.eq_one_of_dvd_one
            conv_rhs => rw [← hgcd]
            exact Nat.dvd_gcd (Nat.gcd_dvd_left s.natAbs (Fintype.card F - 1))
              ((Nat.gcd_dvd_right s.natAbs (Fintype.card F - 1)).trans hdvd_t_abs)
          have hbez := Nat.gcd_eq_gcd_ab s.natAbs (Fintype.card F - 1)
          rw [Nat.coprime_iff_gcd_eq_one.mp hcop_s, Nat.cast_one] at hbez
          let c₀ : ℤ := if 0 ≤ s then Nat.gcdA s.natAbs (Fintype.card F - 1)
            else -Nat.gcdA s.natAbs (Fintype.card F - 1)
          have hc₀s : s * c₀ = (s.natAbs : ℤ) * Nat.gcdA s.natAbs (Fintype.card F - 1) := by
            dsimp only [c₀]; split_ifs with hs0
            · rw [Int.natAbs_of_nonneg hs0]
            · push Not at hs0; rw [Int.ofNat_natAbs_of_nonpos hs0.le]; ring
          have hpow_c0 : ∀ u : Fˣ, (u ^ s) ^ c₀ = u := by
            intro u
            rw [← _root_.zpow_mul, hc₀s,
              show (s.natAbs : ℤ) * Nat.gcdA s.natAbs (Fintype.card F - 1) =
                1 - ((Fintype.card F - 1 : ℕ) : ℤ) *
                  Nat.gcdB s.natAbs (Fintype.card F - 1) by
                linear_combination -hbez,
              _root_.zpow_sub, zpow_one, _root_.zpow_mul, _root_.zpow_natCast,
              ← Fintype.card_units, pow_card_eq_one, one_zpow, inv_one, mul_one]
          exact hu12 (by rw [← hpow_c0 u₁, ← hpow_c0 u₂, heq_us])
        by_cases hz1 : a + b * (z₁ : F) = 0
        · by_cases hz2 : a + b * (z₂ : F) = 0
          · exact h_at_most_one z₁ z₂ h12 ⟨hz1, hz2⟩
          · by_cases hz3 : a + b * (z₃ : F) = 0
            · exact h_at_most_one z₁ z₃ h13 ⟨hz1, hz3⟩
            · exact hbad_u z₂ z₃ h23 hz2 hz3
        · by_cases hz2 : a + b * (z₂ : F) = 0
          · by_cases hz3 : a + b * (z₃ : F) = 0
            · exact h_at_most_one z₂ z₃ h23 ⟨hz2, hz3⟩
            · exact hbad_u z₁ z₃ h13 hz1 hz3
          · exact hbad_u z₁ z₂ h12 hz1 hz2
      have ha0 : a = 0 := by
        obtain ⟨w, hw⟩ := hex_w
        obtain ⟨x₀, x₁, hxy_w⟩ := bezout_zpow_surjective hgcd w
        have r := (hxy_or x₀ x₁).resolve_right (by simpa [hxy_w] using hw)
        simpa [hb0, hcc0] using r
      exact ⟨ha0, hb0, hcc0⟩
    have hden_w : ∀ w : Fˣ, d + e * (w : F) ≠ 0 := by
      intro w
      obtain ⟨x₀, x₁, hxy_w⟩ := bezout_zpow_surjective hgcd w
      have h := hne ![x₀, x₁, 1]
      rw [heval, habc0.1, habc0.2.1, habc0.2.2, hxy_w] at h
      simpa using h
    have hd_or_e : d = 0 ∨ e = 0 := by
      by_contra hboth
      push Not at hboth
      let w₀ : Fˣ :=
        Units.mk0 (-d * e⁻¹) (mul_ne_zero (neg_ne_zero.mpr hboth.1) (inv_ne_zero hboth.2))
      apply hden_w w₀
      simp only [w₀, Units.val_mk0]; field_simp [hboth.2]; ring
    rcases hd_or_e with hd0 | he0
    · have he_ne : e ≠ 0 := fun he ↦ hde ⟨hd0, he⟩
      refine ⟨q₄, Units.mk0 e he_ne, fun x ↦ ?_⟩
      have hx_vec : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
      rw [← hx_vec, heval]
      simp [q₄, habc0.1, habc0.2.1, habc0.2.2, hd0, toricMonomialUnit_def,
        Fin.prod_univ_three, Units.val_mul, mul_assoc]
    · have hd_ne : d ≠ 0 := fun hd ↦ hde ⟨hd, he0⟩
      refine ⟨q₃, Units.mk0 d hd_ne, fun x ↦ ?_⟩
      have hx_vec : ![x 0, x 1, x 2] = x := by ext i; fin_cases i <;> rfl
      rw [← hx_vec, heval]
      simp [q₃, habc0.1, habc0.2.1, habc0.2.2, he0, toricMonomialUnit_def,
        Fin.prod_univ_three]

private lemma zpow_finset_sum {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι)
    (a : G) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, _root_.zpow_add, Finset.prod_insert hi, ih]

private lemma prod_zpow_comm {G : Type*} [CommGroup G] {ι : Type*} (s : Finset ι)
    (f : ι → G) (n : ℤ) :
    (∏ i ∈ s, f i) ^ n = ∏ i ∈ s, (f i) ^ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, mul_zpow, Finset.prod_insert hi, ih]

/-- **Character-relation invariant for $P^{(3,2)}(s, t)$**: for $q \ge 4$, $t \ne 0$, and
$\gcd(s, t) = 1$, any monomial equivalence $C_S \sim C_{P^{(3,2)}(s, t)}$ induces a map
$\sigma : S \to P^{(3,2)}(s, t)$ that separates modulo-$(q - 1)$-distinct lattice points and sends
every integer affine dependence on $S$ to a congruence relation modulo $q - 1$ on
$P^{(3,2)}(s, t)$. -/
theorem exists_polytope32_character_relation {F : Type*} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {s t : ℤ} (ht : t ≠ 0) (hgcd : Nat.gcd s.natAbs t.natAbs = 1)
    {S : Finset (Fin 3 → ℤ)}
    (heq : IsMonomialEquivalent (toricCode F S) (toricCode F (polytope32Vertices s t))) :
    ∃ σ : S → polytope32Vertices s t,
      (∀ p₁ p₂ : S,
        (∃ i : Fin 3, ¬ (((Fintype.card F - 1 : ℕ) : ℤ) ∣ (p₁.1 i - p₂.1 i))) →
        σ p₁ ≠ σ p₂) ∧
      ∀ (w : S → ℤ),
        (∑ p : S, w p = 0) →
        (∀ i : Fin 3, ∑ p : S, w p * p.1 i = 0) →
        ∀ i : Fin 3, ((Fintype.card F - 1 : ℕ) : ℤ) ∣ ∑ p : S, w p * (σ p).1 i := by
  classical
  rw [isMonomialEquivalent_iff] at heq
  obtain ⟨u, e, hmap⟩ := heq
  have hmon_img : ∀ p : S, ∃ (q : polytope32Vertices s t) (α : Fˣ),
      ∀ y : Fin 3 → Fˣ,
        (u (e.symm y) : F) * toricMonomial F p.1 (e.symm y) =
          (α : F) * toricMonomial F q.1 y := by
    intro p
    let w₁ : (Fin 3 → Fˣ) → F := toricPolyEval F (Pi.single p 1)
    have hw₁_mem : w₁ ∈ toricCode F S := (mem_toricCode_iff F).mpr ⟨Pi.single p 1, rfl⟩
    have hw₂_mem : monomialEquiv u e w₁ ∈ toricCode F (polytope32Vertices s t) := by
      rw [← hmap]; exact ⟨w₁, hw₁_mem, rfl⟩
    obtain ⟨c, hc⟩ := (mem_toricCode_iff F).mp hw₂_mem
    have hc_ne : ∀ y : Fin 3 → Fˣ, toricPolyEval F c y ≠ 0 := by
      intro y
      have hy := congrFun hc y
      simp only [monomialEquiv_apply] at hy
      have hw₁_val : w₁ (e.symm y) = toricMonomial F p.1 (e.symm y) := by
        dsimp only [w₁]
        rw [toricPolyEval_apply, Finset.sum_eq_single p]
        · simp
        · intro q _ hq'; simp [Pi.single_eq_of_ne hq']
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      rw [hy, hw₁_val]
      exact mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
    obtain ⟨q, α, hq_eq⟩ := eq_single_monomial_of_forall_toricPolyEval_polytope32_ne_zero
      F hq ht hgcd c hc_ne
    refine ⟨q, α, fun y ↦ ?_⟩
    have hy := congrFun hc y
    simp only [monomialEquiv_apply] at hy
    have hw₁_val : w₁ (e.symm y) = toricMonomial F p.1 (e.symm y) := by
      dsimp only [w₁]
      rw [toricPolyEval_apply, Finset.sum_eq_single p]
      · simp
      · intro q' _ hq'; simp [Pi.single_eq_of_ne hq']
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rw [← hq_eq y, hy, hw₁_val]
  choose σ_fn α_fn hσ_eq using hmon_img
  refine ⟨σ_fn, ?_, ?_⟩
  · intro p₁ p₂ ⟨i, hi⟩ hp
    have hchar : ∀ x : Fin 3 → Fˣ,
        (α_fn p₂ : F) * toricMonomial F p₁.1 x = (α_fn p₁ : F) * toricMonomial F p₂.1 x := by
      intro x
      let y := e x
      have hy : e.symm y = x := e.symm_apply_apply x
      have h1 := hσ_eq p₁ y
      have h2 := hσ_eq p₂ y
      rw [hy, hp] at h1
      rw [hy] at h2
      apply mul_left_cancel₀ (Units.ne_zero (u x))
      calc
        (u x : F) * ((α_fn p₂ : F) * toricMonomial F p₁.1 x)
            = (α_fn p₂ : F) * ((u x : F) * toricMonomial F p₁.1 x) := by ring
        _ = (α_fn p₂ : F) * ((α_fn p₁ : F) * toricMonomial F (σ_fn p₂).1 y) := by rw [h1]
        _ = (α_fn p₁ : F) * ((α_fn p₂ : F) * toricMonomial F (σ_fn p₂).1 y) := by ring
        _ = (α_fn p₁ : F) * ((u x : F) * toricMonomial F p₂.1 x) := by rw [h2]
        _ = (u x : F) * ((α_fn p₁ : F) * toricMonomial F p₂.1 x) := by ring
    have hα_eq : α_fn p₂ = α_fn p₁ := by
      apply Units.ext
      have h := hchar 1
      simpa [toricMonomialUnit_def] using h
    rw [hα_eq] at hchar
    apply hi
    obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf ξ = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card, Fintype.card_units]
    rw [← hord]
    refine orderOf_dvd_iff_zpow_eq_one.mpr ?_
    let x : Fin 3 → Fˣ := fun j ↦ if j = i then ξ else 1
    have hx := mul_left_cancel₀ (Units.ne_zero (α_fn p₁)) (hchar x)
    have hpow : ξ ^ p₁.1 i = ξ ^ p₂.1 i := by
      apply Units.ext
      simpa [x, toricMonomialUnit_def, Fin.prod_univ_three] using hx
    rw [_root_.zpow_sub, hpow, mul_inv_cancel]
  · intro w hw0 hw_lin i
    have hprod_one : ∀ y : Fin 3 → Fˣ,
        ∏ p : S, ((α_fn p * toricMonomialUnit F (σ_fn p).1 y) ^ w p) = 1 := by
      intro y
      have hterm : ∀ p : S,
          (α_fn p * toricMonomialUnit F (σ_fn p).1 y) ^ w p =
            (u (e.symm y) * toricMonomialUnit F p.1 (e.symm y)) ^ w p := by
        intro p
        congr 1
        apply Units.ext
        simpa [Units.val_mul] using (hσ_eq p y).symm
      simp_rw [hterm, mul_zpow]
      rw [Finset.prod_mul_distrib, ← zpow_finset_sum, hw0, zpow_zero, one_mul]
      have hmon_prod : ∏ p : S, toricMonomialUnit F p.1 (e.symm y) ^ w p = 1 := by
        simp_rw [toricMonomialUnit_def, prod_zpow_comm, ← _root_.zpow_mul]
        rw [Finset.prod_comm]
        refine Finset.prod_eq_one fun j _ ↦ ?_
        rw [← zpow_finset_sum]
        have hsum_j : ∑ p : S, p.1 j * w p = 0 := by
          simpa [mul_comm] using hw_lin j
        rw [hsum_j, zpow_zero]
      exact hmon_prod
    have h1 := hprod_one 1
    simp only [toricMonomialUnit_def, Pi.one_apply, one_zpow, Finset.prod_const_one, mul_one] at h1
    obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf ξ = Fintype.card F - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hξ, Nat.card_eq_fintype_card, Fintype.card_units]
    rw [← hord]
    refine orderOf_dvd_iff_zpow_eq_one.mpr ?_
    let y : Fin 3 → Fˣ := fun j ↦ if j = i then ξ else 1
    have hy := hprod_one y
    simp_rw [mul_zpow] at hy
    rw [Finset.prod_mul_distrib, h1, one_mul] at hy
    have hmon_y : ∏ p : S, toricMonomialUnit F (σ_fn p).1 y ^ w p =
        ξ ^ ∑ p : S, w p * (σ_fn p).1 i := by
      simp_rw [toricMonomialUnit_def, prod_zpow_comm, ← _root_.zpow_mul]
      rw [Finset.prod_comm, Finset.prod_eq_single i]
      · simp only [y, ↓reduceIte, ← zpow_finset_sum]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ mul_comm _ _
      · intro j _ hj; simp [y, hj]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    rwa [hmon_y] at hy

end CharacterRelation

end

end Papers.arxiv_2103_16763
