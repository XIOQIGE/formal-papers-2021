module

/- Source paper attribution (adapted work):
   Title: Congruence modulo 4 for Andrews' integer partition with even parts below odd parts
   Creators: Dandan Chen, Rong Chen
   Source: arXiv:2110.12682 (2021-10-25), https://arxiv.org/abs/2110.12682
   Copyright: Copyright © 2021 Dandan Chen, Rong Chen
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2110_12682.VenkovAction
public import PaperLib.NumberTheory.QuadraticForm.GaussComposition

/-!
# Transitivity and Freeness of Venkov's Action on Pure Imaginary Shells

This internal module proves that for squarefree `n` with `n % 12 = 2`, the proper class group
`PosDefProperClass (12 * n)` acts freely and transitively via `venkovAct` on the
unit-conjugation orbits `ConjOrbit (3 * n)`, establishing
`Nonempty (PosDefProperClass (12 * n) ≃ ConjOrbit (3 * n))`.
-/

@[expose] public section

namespace Papers.arxiv_2110_12682

open EisensteinQuaternion
open scoped MatrixGroups Quaternion TauCeti.BinaryQuadraticForm

private lemma star_intCast'' (m : ℤ) : star (m : EisensteinQuaternion) = m := by
  ext <;> simp

private lemma intCast_left_cancel'' {m : ℤ} (hm : m ≠ 0) {x y : EisensteinQuaternion}
    (h : (m : EisensteinQuaternion) * x = (m : EisensteinQuaternion) * y) : x = y := by
  have ha : m * x.a = m * y.a := by
    have := congrArg a h; simpa [a_mul, a_intCast, b_intCast, c_intCast, d_intCast] using this
  have hb : m * x.b = m * y.b := by
    have := congrArg b h; simpa [b_mul, a_intCast, b_intCast, c_intCast, d_intCast] using this
  have hc : m * x.c = m * y.c := by
    have := congrArg c h; simpa [c_mul, a_intCast, b_intCast, c_intCast, d_intCast] using this
  have hd : m * x.d = m * y.d := by
    have := congrArg d h; simpa [d_mul, a_intCast, b_intCast, c_intCast, d_intCast] using this
  ext
  · exact mul_left_cancel₀ hm ha
  · exact mul_left_cancel₀ hm hb
  · exact mul_left_cancel₀ hm hc
  · exact mul_left_cancel₀ hm hd

private lemma venkovAct_mul {n : ℕ} [NeZero (12 * n)]
    [Fact ((-((12 * n : ℕ) : ℤ)) % 4 = 0 ∨ (-((12 * n : ℕ) : ℤ)) % 4 = 1)]
    (hsf : Squarefree n) (hn : n % 12 = 2)
    (q₁ q₂ : TauCeti.BinaryQuadraticForm.PosDefProperClass (12 * n)) (x : ConjOrbit (3 * n)) :
    venkovAct (q₁ * q₂) x = venkovAct q₁ (venkovAct q₂ x) := by
  have hn12 : (-((12 * n : ℕ) : ℤ)) % 4 = 0 ∨ (-((12 * n : ℕ) : ℤ)) % 4 = 1 := Fact.out
  obtain ⟨a₁, a₂, B, C, f, g, h, rfl, rfl, hf, hg, hh, hpic⟩ :=
    TauCeti.BinaryQuadraticForm.exists_posDefProperClassToPic_mul_posDefProperClassToPic_eq
      (12 * n) hn12 q₁ q₂
  have hmul_eq : (Quotient.mk _ f : TauCeti.BinaryQuadraticForm.PosDefProperClass (12 * n)) *
      Quotient.mk _ g = Quotient.mk _ h := by
    apply (TauCeti.BinaryQuadraticForm.posDefProperClassMulEquivPic (12 * n)).injective
    rw [map_mul, TauCeti.BinaryQuadraticForm.posDefProperClassMulEquivPic_apply,
      TauCeti.BinaryQuadraticForm.posDefProperClassMulEquivPic_apply,
      TauCeti.BinaryQuadraticForm.posDefProperClassMulEquivPic_apply]
    exact hpic
  rw [hmul_eq]
  induction x using Quotient.inductionOn with | h v => ?_
  obtain ⟨B₀, hB₀, hdisc_h, ha12, hC, _⟩ := half_b_of_mem_posDef h.2
  rw [hh] at hB₀ hdisc_h ha12 hC
  dsimp only at hB₀ hdisc_h ha12 hC
  obtain ⟨_, _, _, ha₁', _, _⟩ := half_b_of_mem_posDef f.2
  rw [hf] at ha₁'; dsimp only at ha₁'
  have ha₁ : 0 < a₁ := ha₁'
  obtain ⟨_, _, _, ha₂', _, _⟩ := half_b_of_mem_posDef g.2
  rw [hg] at ha₂'; dsimp only at ha₂'
  have ha₂ : 0 < a₂ := ha₂'
  obtain ⟨w₂, π₂, hw₂, hπ₂, _, hv'⟩ := exists_venkov_factor g.2 v.2
  rw [hg] at hw₂ hπ₂ hv'
  dsimp only at hw₂ hπ₂ hv'
  have hB_div : B / 2 = B₀ := by omega
  rw [hB_div] at hw₂ hv'
  obtain ⟨w₁, π₁, hw₁, hπ₁, _, hv''⟩ := exists_venkov_factor f.2 hv'
  rw [hf] at hw₁ hπ₁ hv''
  dsimp only at hw₁ hπ₁ hv''
  rw [hB_div] at hw₁ hv''
  have hpw : π₂ * w₂ = w₁ * π₁ := by
    have := congrArg (· + (B₀ : EisensteinQuaternion)) hw₁
    simpa [sub_add_cancel] using this
  have hsum_2B : ((2 * B₀ : ℤ) : EisensteinQuaternion) * (w₂ * star π₁) =
      (a₁ : EisensteinQuaternion) *
        (w₂ * w₁ + star π₂ * star π₁ * (C : EisensteinQuaternion)) := by
    have ht1 : (((B₀ : EisensteinQuaternion) + v.1) * w₂) * star π₁ =
        (a₁ : EisensteinQuaternion) * (w₂ * w₁) := by
      calc (((B₀ : EisensteinQuaternion) + v.1) * w₂) * star π₁
          = ((w₂ * π₂) * w₂) * star π₁ := by rw [hw₂]
        _ = (w₂ * (π₂ * w₂)) * star π₁ := by rw [mul_assoc w₂ π₂ w₂]
        _ = (w₂ * w₁) * (π₁ * star π₁) := by rw [hpw]; simp only [mul_assoc]
        _ = (a₁ : EisensteinQuaternion) * (w₂ * w₁) := by
            rw [mul_star_self, hπ₁, intCast_mul_comm]
    have ht2 : (((B₀ : EisensteinQuaternion) - v.1) * w₂) * star π₁ =
        (a₁ : EisensteinQuaternion) * (star π₂ * star π₁ * (C : EisensteinQuaternion)) := by
      have hsub : (B₀ : EisensteinQuaternion) - v.1 = star π₂ * star w₂ := by
        rw [← star_mul, ← hw₂, star_add, v.2.2, star_intCast'', sub_eq_add_neg]
      have hsw₂ : star w₂ * w₂ = ((a₁ * C : ℤ) : EisensteinQuaternion) := by
        rw [star_mul_self]
        have hnw₂ : w₂.normSq = a₁ * C := by
          apply mul_left_cancel₀ ha₂.ne'
          have hnw := congrArg normSq hw₂
          rw [normSq_mul, hπ₂, add_pureIm_normSq B₀ v.2.2, mem_normShell_iff.mp v.2.1] at hnw
          push_cast at hnw ⊢
          linarith
        rw [hnw₂]
      calc (((B₀ : EisensteinQuaternion) - v.1) * w₂) * star π₁
          = ((star π₂ * star w₂) * w₂) * star π₁ := by rw [hsub]
        _ = (star π₂ * (star w₂ * w₂)) * star π₁ := by rw [mul_assoc (star π₂) (star w₂) w₂]
        _ = (a₁ : EisensteinQuaternion) * (star π₂ * star π₁ * (C : EisensteinQuaternion)) := by
            rw [hsw₂, Int.cast_mul,
              ← mul_assoc (star π₂) (a₁ : EisensteinQuaternion) (C : EisensteinQuaternion),
              ← intCast_mul_comm a₁ (star π₂),
              mul_assoc ((a₁ : EisensteinQuaternion) * star π₂) (C : EisensteinQuaternion)
                (star π₁),
              intCast_mul_comm C (star π₁),
              mul_assoc (a₁ : EisensteinQuaternion) (star π₂)
                (star π₁ * (C : EisensteinQuaternion)),
              ← mul_assoc (star π₂) (star π₁) (C : EisensteinQuaternion)]
    have hadd : (((B₀ : EisensteinQuaternion) + v.1) + ((B₀ : EisensteinQuaternion) - v.1)) =
        ((2 * B₀ : ℤ) : EisensteinQuaternion) := by
      ext <;>
        simp only [a_add, b_add, c_add, d_add, a_sub, b_sub, c_sub, d_sub,
          a_intCast, b_intCast, c_intCast, d_intCast] <;> ring
    calc ((2 * B₀ : ℤ) : EisensteinQuaternion) * (w₂ * star π₁)
        = (((B₀ : EisensteinQuaternion) + v.1) * w₂) * star π₁ +
            (((B₀ : EisensteinQuaternion) - v.1) * w₂) * star π₁ := by
            rw [← hadd, add_mul, ← mul_assoc ((B₀ : EisensteinQuaternion) + v.1),
              ← mul_assoc ((B₀ : EisensteinQuaternion) - v.1)]
      _ = (a₁ : EisensteinQuaternion) *
            (w₂ * w₁ + star π₂ * star π₁ * (C : EisensteinQuaternion)) := by
            rw [ht1, ht2, mul_add]
  have ha2_mul : (a₂ : EisensteinQuaternion) * (w₂ * star π₁) =
      (a₁ : EisensteinQuaternion) * (star π₂ * w₁) := by
    calc (a₂ : EisensteinQuaternion) * (w₂ * star π₁)
        = (star π₂ * π₂) * (w₂ * star π₁) := by rw [star_mul_self, hπ₂]
      _ = star π₂ * ((w₁ * π₁) * star π₁) := by rw [← hpw]; simp only [mul_assoc]
      _ = (a₁ : EisensteinQuaternion) * (star π₂ * w₁) := by
            rw [mul_assoc w₁, mul_star_self, hπ₁, ← mul_assoc, intCast_mul_comm]
  have hgcd1 : Int.gcd a₁ (Int.gcd a₂ (2 * B₀)) = 1 := by
    let g₀ : ℤ := (Int.gcd a₁ (Int.gcd a₂ (2 * B₀)) : ℤ)
    have hd_a₁ : g₀ ∣ a₁ := Int.gcd_dvd_left _ _
    have hd_a₂ : g₀ ∣ a₂ := (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
    have hd_2B : g₀ ∣ 2 * B₀ := (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)
    have hcop2 : IsCoprime (2 : ℤ) g₀ := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      refine (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h2g ↦ ?_)
      have h2g' : (2 : ℤ) ∣ g₀ := by
        obtain ⟨k₂, hk₂⟩ := h2g
        exact ⟨(k₂ : ℤ), by have : (0 : ℤ) ≤ g₀ := Int.natCast_nonneg _; omega⟩
      obtain ⟨ka₁, hka₁⟩ := h2g'.trans hd_a₁
      obtain ⟨ka₂, hka₂⟩ := h2g'.trans hd_a₂
      have h4prod : (4 : ℤ) ∣ a₁ * a₂ * C := ⟨ka₁ * ka₂ * C, by rw [hka₁, hka₂]; ring⟩
      have h2Bsq : (2 : ℤ) ∣ B₀ ^ 2 := by
        obtain ⟨k4, hk4⟩ := h4prod
        refine ⟨2 * k4 - 3 * ((n / 2 : ℕ) : ℤ), ?_⟩
        have hn2 : (n : ℤ) = 2 * ((n / 2 : ℕ) : ℤ) := by omega
        linarith
      have h2B₀ : (2 : ℤ) ∣ B₀ := Int.prime_two.dvd_of_dvd_pow h2Bsq
      obtain ⟨kb, hkb⟩ := h2B₀
      have h4Bsq : (4 : ℤ) ∣ B₀ ^ 2 := ⟨kb ^ 2, by rw [hkb]; ring⟩
      obtain ⟨k4, hk4⟩ := dvd_sub h4prod h4Bsq
      omega
    have hd_B₀ : g₀ ∣ B₀ := hcop2.symm.dvd_of_dvd_mul_left hd_2B
    have hsq3 : g₀ ^ 2 ∣ ((3 * n : ℕ) : ℤ) := by
      have h1' : g₀ ^ 2 ∣ a₁ * a₂ * C := by
        rw [sq]; exact dvd_mul_of_dvd_left (mul_dvd_mul hd_a₁ hd_a₂) _
      have h2' : g₀ ^ 2 ∣ B₀ ^ 2 := pow_dvd_pow_of_dvd hd_B₀ 2
      have : ((3 * n : ℕ) : ℤ) = a₁ * a₂ * C - B₀ ^ 2 := by push_cast; linarith
      rw [this]; exact dvd_sub h1' h2'
    have hunit := isUnit_of_sq_dvd_three_mul hsf hn hsq3
    have hg0_nn : 0 ≤ g₀ := Int.natCast_nonneg _
    rw [Int.isUnit_iff] at hunit
    have : g₀ = 1 := by omega
    exact Nat.cast_injective this
  let u := Int.gcdA a₁ (Int.gcd a₂ (2 * B₀))
  let t := Int.gcdB a₁ (Int.gcd a₂ (2 * B₀))
  have hut : (Int.gcd a₁ (Int.gcd a₂ (2 * B₀)) : ℤ) =
      a₁ * u + (Int.gcd a₂ (2 * B₀) : ℤ) * t := Int.gcd_eq_gcd_ab _ _
  let r' := Int.gcdA a₂ (2 * B₀)
  let s' := Int.gcdB a₂ (2 * B₀)
  have hrs : (Int.gcd a₂ (2 * B₀) : ℤ) = a₂ * r' + (2 * B₀) * s' := Int.gcd_eq_gcd_ab _ _
  have hut1 : (1 : ℤ) = a₁ * u + (Int.gcd a₂ (2 * B₀) : ℤ) * t := by
    rw [hgcd1, Nat.cast_one] at hut; exact hut
  let r₀ : EisensteinQuaternion :=
    (u : EisensteinQuaternion) * (w₂ * star π₁) +
      ((t * r' : ℤ) : EisensteinQuaternion) * (star π₂ * w₁) +
      ((t * s' : ℤ) : EisensteinQuaternion) *
        (w₂ * w₁ + star π₂ * star π₁ * (C : EisensteinQuaternion))
  have hr₀_eq : (a₁ : EisensteinQuaternion) * r₀ = w₂ * star π₁ := by
    have hcast : ((u * a₁ + t * (r' * a₂ + s' * (2 * B₀)) : ℤ) : EisensteinQuaternion) =
        (u : EisensteinQuaternion) * (a₁ : EisensteinQuaternion) +
        ((t * r' : ℤ) : EisensteinQuaternion) * (a₂ : EisensteinQuaternion) +
        ((t * s' : ℤ) : EisensteinQuaternion) * ((2 * B₀ : ℤ) : EisensteinQuaternion) := by
      have heq_z : u * a₁ + t * (r' * a₂ + s' * (2 * B₀)) =
          u * a₁ + (t * r') * a₂ + (t * s') * (2 * B₀) := by ring
      rw [heq_z, Int.cast_add, Int.cast_add, Int.cast_mul u a₁,
        Int.cast_mul (t * r') a₂, Int.cast_mul (t * s') (2 * B₀)]
    have hterm1 : (a₁ : EisensteinQuaternion) * ((u : EisensteinQuaternion) * (w₂ * star π₁)) =
        (u : EisensteinQuaternion) * ((a₁ : EisensteinQuaternion) * (w₂ * star π₁)) := by
      rw [← mul_assoc, intCast_mul_comm, mul_assoc]
    have hterm2 : (a₁ : EisensteinQuaternion) *
        (((t * r' : ℤ) : EisensteinQuaternion) * (star π₂ * w₁)) =
        ((t * r' : ℤ) : EisensteinQuaternion) * ((a₁ : EisensteinQuaternion) * (star π₂ * w₁)) := by
      rw [← mul_assoc, intCast_mul_comm, mul_assoc]
    have hterm3 : (a₁ : EisensteinQuaternion) *
        (((t * s' : ℤ) : EisensteinQuaternion) *
          (w₂ * w₁ + star π₂ * star π₁ * (C : EisensteinQuaternion))) =
        ((t * s' : ℤ) : EisensteinQuaternion) * ((a₁ : EisensteinQuaternion) *
          (w₂ * w₁ + star π₂ * star π₁ * (C : EisensteinQuaternion))) := by
      rw [← mul_assoc, intCast_mul_comm, mul_assoc]
    calc (a₁ : EisensteinQuaternion) * r₀
        = (u : EisensteinQuaternion) * ((a₁ : EisensteinQuaternion) * (w₂ * star π₁)) +
          ((t * r' : ℤ) : EisensteinQuaternion) * ((a₁ : EisensteinQuaternion) * (star π₂ * w₁)) +
          ((t * s' : ℤ) : EisensteinQuaternion) * ((a₁ : EisensteinQuaternion) *
            (w₂ * w₁ + star π₂ * star π₁ * (C : EisensteinQuaternion))) := by
            dsimp only [r₀]
            rw [mul_add, mul_add, hterm1, hterm2, hterm3]
      _ = (u : EisensteinQuaternion) * ((a₁ : EisensteinQuaternion) * (w₂ * star π₁)) +
          ((t * r' : ℤ) : EisensteinQuaternion) * ((a₂ : EisensteinQuaternion) * (w₂ * star π₁)) +
          ((t * s' : ℤ) : EisensteinQuaternion) *
            (((2 * B₀ : ℤ) : EisensteinQuaternion) * (w₂ * star π₁)) := by
            rw [← ha2_mul, ← hsum_2B]
      _ = ((u * a₁ + t * (r' * a₂ + s' * (2 * B₀)) : ℤ) : EisensteinQuaternion) *
            (w₂ * star π₁) := by
            rw [hcast, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc]
      _ = w₂ * star π₁ := by
            have h1 : (u * a₁ + t * (r' * a₂ + s' * (2 * B₀)) : ℤ) = 1 := by
              linear_combination -hut1 - t * hrs
            rw [h1]; simp
  have hw₂_eq : w₂ = r₀ * π₁ := by
    apply intCast_left_cancel'' ha₁.ne'
    calc (a₁ : EisensteinQuaternion) * w₂
        = w₂ * (star π₁ * π₁) := by rw [star_mul_self, hπ₁, intCast_mul_comm]
      _ = ((a₁ : EisensteinQuaternion) * r₀) * π₁ := by rw [← mul_assoc, ← hr₀_eq]
      _ = (a₁ : EisensteinQuaternion) * (r₀ * π₁) := by rw [mul_assoc]
  have hw₁_eq : π₂ * r₀ = w₁ := by
    apply intCast_left_cancel'' ha₁.ne'
    calc (a₁ : EisensteinQuaternion) * (π₂ * r₀)
        = (π₂ * r₀) * (π₁ * star π₁) := by rw [mul_star_self, hπ₁, intCast_mul_comm]
      _ = (π₂ * (r₀ * π₁)) * star π₁ := by simp only [mul_assoc]
      _ = (w₁ * π₁) * star π₁ := by rw [← hw₂_eq, hpw]
      _ = (a₁ : EisensteinQuaternion) * w₁ := by
            rw [mul_assoc, mul_star_self, hπ₁, intCast_mul_comm]
  have hwh_eq : ((h.1.b / 2 : ℤ) : EisensteinQuaternion) + v.1 = r₀ * (π₁ * π₂) := by
    rw [hh, hB_div, hw₂, hw₂_eq, mul_assoc]
  have hπh_norm : (π₁ * π₂).normSq = h.1.a := by
    rw [hh, normSq_mul, hπ₁, hπ₂]
  have hπwh_eq : (π₁ * π₂) * r₀ - ((h.1.b / 2 : ℤ) : EisensteinQuaternion) =
      π₁ * w₁ - (B₀ : EisensteinQuaternion) := by
    rw [hh, hB_div, mul_assoc, hw₁_eq]
  have hv''_h : (π₁ * π₂) * r₀ - ((h.1.b / 2 : ℤ) : EisensteinQuaternion) ∈ normShell (3 * n) ∧
      star ((π₁ * π₂) * r₀ - ((h.1.b / 2 : ℤ) : EisensteinQuaternion)) =
        -((π₁ * π₂) * r₀ - ((h.1.b / 2 : ℤ) : EisensteinQuaternion)) := by
    rw [hπwh_eq]; exact hv''
  have hgb : g.1.b / 2 = B₀ := by rw [hg]; exact hB_div
  have hfb : f.1.b / 2 = B₀ := by rw [hf]; exact hB_div
  have hv'g : π₂ * w₂ - ((g.1.b / 2 : ℤ) : EisensteinQuaternion) ∈ normShell (3 * n) ∧
      star (π₂ * w₂ - ((g.1.b / 2 : ℤ) : EisensteinQuaternion)) =
        -(π₂ * w₂ - ((g.1.b / 2 : ℤ) : EisensteinQuaternion)) := by
    rw [hgb]; exact hv'
  have hgv : venkovAct (Quotient.mk _ g) (Quotient.mk _ v) =
      Quotient.mk (conjSetoid (3 * n)) ⟨π₂ * w₂ - (B₀ : EisensteinQuaternion), hv'⟩ := by
    rw [venkovAct_mk]
    refine Quotient.sound ((conjSetoid (3 * n)).trans
      (venkovRaw_spec g v (by rw [hgb]; exact hw₂) (by rw [hg]; exact hπ₂) hv'g) ?_)
    have hsubg : (⟨π₂ * w₂ - ((g.1.b / 2 : ℤ) : EisensteinQuaternion), hv'g⟩ :
        PureImCarrier (3 * n)) = ⟨π₂ * w₂ - (B₀ : EisensteinQuaternion), hv'⟩ :=
      Subtype.ext (congrArg (fun x : ℤ ↦ π₂ * w₂ - (x : EisensteinQuaternion)) hgb)
    rw [hsubg]
  rw [hgv, venkovAct_mk, venkovAct_mk, Quotient.eq]
  refine (conjSetoid (3 * n)).trans (venkovRaw_spec h v hwh_eq hπh_norm hv''_h) ?_
  have hsub : (⟨(π₁ * π₂) * r₀ - ((h.1.b / 2 : ℤ) : EisensteinQuaternion), hv''_h⟩ :
      PureImCarrier (3 * n)) = ⟨π₁ * w₁ - (B₀ : EisensteinQuaternion), hv''⟩ := Subtype.ext hπwh_eq
  rw [hsub]
  have hv''f : π₁ * w₁ - ((f.1.b / 2 : ℤ) : EisensteinQuaternion) ∈ normShell (3 * n) ∧
      star (π₁ * w₁ - ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) =
        -(π₁ * w₁ - ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) := by
    rw [hfb]; exact hv''
  refine (conjSetoid (3 * n)).symm ((conjSetoid (3 * n)).trans
    (venkovRaw_spec f ⟨π₂ * w₂ - (B₀ : EisensteinQuaternion), hv'⟩
      (by rw [hfb]; exact hw₁) (by rw [hf]; exact hπ₁) hv''f) ?_)
  have hsubf : (⟨π₁ * w₁ - ((f.1.b / 2 : ℤ) : EisensteinQuaternion), hv''f⟩ :
      PureImCarrier (3 * n)) = ⟨π₁ * w₁ - (B₀ : EisensteinQuaternion), hv''⟩ :=
    Subtype.ext (congrArg (fun x : ℤ ↦ π₁ * w₁ - (x : EisensteinQuaternion)) hfb)
  rw [hsubf]

private lemma int_isCoprime_two_of_emod_eq_one {X : ℤ} (hX : X % 2 = 1) : IsCoprime (2 : ℤ) X := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have hdvd2 : (Int.gcd 2 X : ℤ) ∣ 2 := Int.gcd_dvd_left 2 X
  have hle : (Int.gcd 2 X : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hdvd2
  have hne0 : (Int.gcd 2 X : ℤ) ≠ 0 := by
    intro h0; rw [h0] at hdvd2; exact absurd hdvd2 (by decide)
  have hdiv2 : (Int.gcd 2 X : ℤ) ∣ X := Int.gcd_dvd_right _ _
  have hne2 : (Int.gcd 2 X : ℤ) ≠ 2 := by
    intro h2; rw [h2] at hdiv2; omega
  omega

private lemma venkovAct_eq_self_imp_one {n : ℕ} [NeZero (12 * n)]
    [Fact ((-((12 * n : ℕ) : ℤ)) % 4 = 0 ∨ (-((12 * n : ℕ) : ℤ)) % 4 = 1)]
    (hsf : Squarefree n) (hn : n % 12 = 2)
    (q : TauCeti.BinaryQuadraticForm.PosDefProperClass (12 * n)) (x : ConjOrbit (3 * n))
    (hqx : venkovAct q x = x) : q = 1 := by
  have hn12 : (-((12 * n : ℕ) : ℤ)) % 4 = 0 ∨ (-((12 * n : ℕ) : ℤ)) % 4 = 1 := Fact.out
  induction q using Quotient.inductionOn with | h f => ?_
  induction x using Quotient.inductionOn with | h v => ?_
  rw [venkovAct_mk, Quotient.eq] at hqx
  obtain ⟨b₀, hb₀, hnorm, ha, _, _⟩ := half_b_of_mem_posDef f.2
  have hb_div : f.1.b / 2 = b₀ := by omega
  obtain ⟨w, π, hw, hπ, _, hv'⟩ := exists_venkov_factor f.2 v.2
  rw [hb_div] at hw hv'
  obtain ⟨u, hu, hu_conj⟩ :=
    (conjSetoid (3 * n)).trans ((conjSetoid (3 * n)).symm (venkovRaw_spec f v
      (by rw [hb_div]; exact hw) hπ (by rw [hb_div]; exact hv'))) hqx
  have hu1 := mem_normShell_iff.mp hu
  let γ : EisensteinQuaternion := u * π
  have hγ_norm : γ.normSq = f.1.a := by rw [normSq_mul, hu1, hπ, Nat.cast_one, one_mul]
  have hγ_fac : (b₀ : EisensteinQuaternion) + v.1 = (w * star u) * γ := by
    calc (b₀ : EisensteinQuaternion) + v.1 = w * π := hw
      _ = w * ((star u * u) * π) := by
            rw [star_mul_self, hu1]; simp only [Nat.cast_one, Int.cast_one, one_mul]
      _ = (w * star u) * γ := by simp only [γ, mul_assoc]
  have hγ_comm : γ * v.1 = v.1 * γ := by
    have hu_conj' : u * (π * w - (b₀ : EisensteinQuaternion)) * star u = v.1 := by
      simpa [hb_div] using hu_conj
    have hconj1 : u * (π * w) * star u = (b₀ : EisensteinQuaternion) + v.1 := by
      have : u * (π * w - (b₀ : EisensteinQuaternion)) * star u + (b₀ : EisensteinQuaternion) =
          v.1 + (b₀ : EisensteinQuaternion) := congrArg (· + (b₀ : EisensteinQuaternion)) hu_conj'
      rw [mul_sub, sub_mul, ← intCast_mul_comm b₀ u, mul_assoc (b₀ : EisensteinQuaternion),
        mul_star_self, hu1, Nat.cast_one, Int.cast_one, mul_one, sub_add_cancel, add_comm] at this
      exact this
    have hmul_r : ((b₀ : EisensteinQuaternion) + v.1) * γ =
        γ * ((b₀ : EisensteinQuaternion) + v.1) := by
      calc ((b₀ : EisensteinQuaternion) + v.1) * γ
          = (u * (π * w) * star u) * (u * π) := by rw [hconj1]
        _ = (u * π) * (w * ((star u * u) * π)) := by simp only [mul_assoc]
        _ = γ * ((b₀ : EisensteinQuaternion) + v.1) := by
              rw [star_mul_self, hu1, Nat.cast_one, Int.cast_one, one_mul, ← hw]
    rw [add_mul, mul_add, ← intCast_mul_comm b₀ γ] at hmul_r
    exact (add_left_cancel hmul_r).symm
  have hvb : v.1.b = 2 * v.1.a := by have := congrArg a v.2.2; simp at this; omega
  have hb_eq := congrArg b hγ_comm
  have hc_eq := congrArg c hγ_comm
  have hd_eq := congrArg d hγ_comm
  simp only [b_mul, c_mul, d_mul, hvb] at hb_eq hc_eq hd_eq
  have hcd_cross : γ.c * v.1.d = γ.d * v.1.c := by linarith
  have huc : 2 * γ.c * v.1.a = γ.b * v.1.c := by linarith
  have hud : 2 * γ.d * v.1.a = γ.b * v.1.d := by linarith
  have hprim := pureIm_isPrimitive hsf hn v.2
  let u₁ := Int.gcdA v.1.a (Int.gcd v.1.c v.1.d)
  let t₁ := Int.gcdB v.1.a (Int.gcd v.1.c v.1.d)
  have hut₁ : (Int.gcd v.1.a (Int.gcd v.1.c v.1.d) : ℤ) =
      v.1.a * u₁ + (Int.gcd v.1.c v.1.d : ℤ) * t₁ := Int.gcd_eq_gcd_ab _ _
  let r₁ := Int.gcdA v.1.c v.1.d
  let s₁ := Int.gcdB v.1.c v.1.d
  have hrs₁ : (Int.gcd v.1.c v.1.d : ℤ) = v.1.c * r₁ + v.1.d * s₁ := Int.gcd_eq_gcd_ab _ _
  have hut₁' : (1 : ℤ) = v.1.a * u₁ + (Int.gcd v.1.c v.1.d : ℤ) * t₁ := by
    rw [hprim, Nat.cast_one] at hut₁; exact hut₁
  let K : ℤ := u₁ * γ.b + 2 * t₁ * r₁ * γ.c + 2 * t₁ * s₁ * γ.d
  have hKb : γ.b = K * v.1.a := by
    linear_combination γ.b * hut₁' + γ.b * t₁ * hrs₁ - t₁ * r₁ * huc - t₁ * s₁ * hud
  have hKc : 2 * γ.c = K * v.1.c := by
    linear_combination 2 * γ.c * hut₁' + 2 * γ.c * t₁ * hrs₁ + u₁ * huc + 2 * t₁ * s₁ * hcd_cross
  have hKd : 2 * γ.d = K * v.1.d := by
    linear_combination 2 * γ.d * hut₁' + 2 * γ.d * t₁ * hrs₁ + u₁ * hud - 2 * t₁ * r₁ * hcd_cross
  have hK_even : 2 ∣ K := by
    by_contra hodd
    have hKmod : K % 2 = 1 := by omega
    have hvc2 : 2 ∣ v.1.c := by
      have : (K * v.1.c) % 2 = 0 := by rw [← hKc]; omega
      rw [Int.mul_emod, hKmod, one_mul, Int.emod_emod] at this
      exact Int.dvd_of_emod_eq_zero this
    have hvd2 : 2 ∣ v.1.d := by
      have : (K * v.1.d) % 2 = 0 := by rw [← hKd]; omega
      rw [Int.mul_emod, hKmod, one_mul, Int.emod_emod] at this
      exact Int.dvd_of_emod_eq_zero this
    obtain ⟨c', hc'⟩ := hvc2
    obtain ⟨d', hd'⟩ := hvd2
    have hvn := mem_normShell_iff.mp v.2.1
    rw [normSq_def, hvb, hc', hd'] at hvn
    have ha4 : v.1.a ^ 2 % 4 = 0 ∨ v.1.a ^ 2 % 4 = 1 := by
      rw [sq, Int.mul_emod]
      have := Int.emod_nonneg v.1.a (by decide : (4 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos v.1.a (by decide : (0 : ℤ) < 4)
      interval_cases v.1.a % 4 <;> decide
    have : 3 * v.1.a ^ 2 + 4 * (c' ^ 2 - c' * d' + d' ^ 2) = (3 * n : ℕ) := by linarith
    omega
  obtain ⟨y₀, hy₀⟩ := hK_even
  let x₀ : ℤ := γ.a - y₀ * v.1.a
  have hγ_lin : γ = (x₀ : EisensteinQuaternion) + (y₀ : EisensteinQuaternion) * v.1 := by
    have hγb : γ.b = 2 * y₀ * v.1.a := by rw [hKb, hy₀]
    have hγc : γ.c = y₀ * v.1.c :=
      mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by rw [hy₀, mul_assoc] at hKc; exact hKc)
    have hγd : γ.d = y₀ * v.1.d :=
      mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) (by rw [hy₀, mul_assoc] at hKd; exact hKd)
    ext <;> simp only [x₀, hγb, hγc, hγd, hvb, a_add, b_add, c_add, d_add, a_mul, b_mul,
      c_mul, d_mul, a_intCast, b_intCast, c_intCast, d_intCast, zero_mul, sub_zero, add_zero] <;>
      ring
  have hx₀y₀_norm : x₀ ^ 2 + 3 * (n : ℤ) * y₀ ^ 2 = f.1.a := by
    have hvn := mem_normShell_iff.mp v.2.1
    simp only [hγ_lin, normSq_def, a_add, b_add, c_add, d_add, a_mul, b_mul, c_mul, d_mul,
      a_intCast, b_intCast, c_intCast, d_intCast, zero_mul, sub_zero, add_zero, hvb] at hγ_norm
    rw [normSq_def, hvb] at hvn
    push_cast at hvn
    linear_combination hγ_norm - y₀ ^ 2 * hvn
  have hstar_γ : star γ = (x₀ : EisensteinQuaternion) - (y₀ : EisensteinQuaternion) * v.1 := by
    rw [hγ_lin, star_add, star_mul, star_intCast'', star_intCast'', v.2.2,
      ← intCast_mul_comm y₀, mul_neg, sub_eq_add_neg]
  have hprod_eq : ((b₀ * x₀ + 3 * (n : ℤ) * y₀ : ℤ) : EisensteinQuaternion) +
      ((x₀ - b₀ * y₀ : ℤ) : EisensteinQuaternion) * v.1 =
      (f.1.a : EisensteinQuaternion) * (w * star u) := by
    calc ((b₀ * x₀ + 3 * (n : ℤ) * y₀ : ℤ) : EisensteinQuaternion) +
          ((x₀ - b₀ * y₀ : ℤ) : EisensteinQuaternion) * v.1
        = ((b₀ : EisensteinQuaternion) + v.1) *
            ((x₀ : EisensteinQuaternion) - (y₀ : EisensteinQuaternion) * v.1) := by
            have hvn := mem_normShell_iff.mp v.2.1
            rw [normSq_def, hvb] at hvn; push_cast at hvn
            ext <;> simp only [a_add, b_add, c_add, d_add, a_mul, b_mul, c_mul, d_mul,
              a_sub, b_sub, c_sub, d_sub, a_intCast, b_intCast, c_intCast, d_intCast,
              zero_mul, sub_zero, add_zero, hvb]
            · linear_combination -y₀ * hvn
            · ring
            · ring
            · ring
      _ = ((w * star u) * γ) * star γ := by rw [← hγ_fac, ← hstar_γ]
      _ = (f.1.a : EisensteinQuaternion) * (w * star u) := by
            rw [mul_assoc, mul_star_self, hγ_norm, intCast_mul_comm]
  have ha_dvd_x : f.1.a ∣ x₀ - b₀ * y₀ := by
    have hcb := congrArg b hprod_eq
    have hcc := congrArg c hprod_eq
    have hcd := congrArg d hprod_eq
    simp only [b_add, c_add, d_add, b_mul, c_mul, d_mul, a_intCast, b_intCast, c_intCast, d_intCast,
      zero_mul, sub_zero, add_zero] at hcb hcc hcd
    have h1_2 : f.1.a ∣ 2 * ((x₀ - b₀ * y₀) * v.1.a) :=
      ⟨(w * star u).b, by rw [b_mul]; rw [hvb] at hcb; linarith⟩
    have h2 : f.1.a ∣ (x₀ - b₀ * y₀) * v.1.c := ⟨(w * star u).c, by rw [c_mul]; linarith⟩
    have h3 : f.1.a ∣ (x₀ - b₀ * y₀) * v.1.d := ⟨(w * star u).d, by rw [d_mul]; linarith⟩
    have hdvd2Y : f.1.a ∣ 2 * (x₀ - b₀ * y₀) := by
      have hcomb : 2 * (x₀ - b₀ * y₀) = u₁ * (2 * ((x₀ - b₀ * y₀) * v.1.a)) +
          2 * t₁ * r₁ * ((x₀ - b₀ * y₀) * v.1.c) + 2 * t₁ * s₁ * ((x₀ - b₀ * y₀) * v.1.d) := by
        linear_combination 2 * (x₀ - b₀ * y₀) * hut₁' + 2 * (x₀ - b₀ * y₀) * t₁ * hrs₁
      rw [hcomb]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h1_2 _) (dvd_mul_of_dvd_right h2 _))
        (dvd_mul_of_dvd_right h3 _)
    by_cases ha_odd : f.1.a % 2 = 1
    · exact (int_isCoprime_two_of_emod_eq_one ha_odd).symm.dvd_of_dvd_mul_left hdvd2Y
    · obtain ⟨a', ha'⟩ : 2 ∣ f.1.a := Int.dvd_of_emod_eq_zero (by omega)
      have ha'_odd : a' % 2 = 1 := by
        by_contra hnot
        have h4a : (4 : ℤ) ∣ b₀ ^ 2 + 3 * (n : ℤ) := by
          obtain ⟨a'', ha''⟩ : 2 ∣ a' := Int.dvd_of_emod_eq_zero (by omega)
          exact ⟨a'' * f.1.c, by linear_combination hnorm + f.1.c * ha' + 2 * f.1.c * ha''⟩
        have hb0_mod : b₀ % 2 = 0 ∨ b₀ % 2 = 1 := by omega
        have hn4 : (n : ℤ) % 4 = 2 := by exact_mod_cast (by omega : n % 4 = 2)
        rcases hb0_mod with hb2 | hb2
        · obtain ⟨k, hk⟩ : 2 ∣ b₀ := Int.dvd_of_emod_eq_zero hb2
          obtain ⟨q, hq⟩ := h4a
          have : (4 * k ^ 2 + 3 * (n : ℤ)) % 4 = (4 * q) % 4 := by
            have hb_sq : b₀ ^ 2 = 4 * k ^ 2 := by linear_combination (b₀ + 2 * k) * hk
            rw [← hb_sq, hq]
          omega
        · obtain ⟨k, hk⟩ : 2 ∣ b₀ - 1 := Int.dvd_of_emod_eq_zero (by omega)
          obtain ⟨q, hq⟩ := h4a
          have : (4 * (k ^ 2 + k) + 1 + 3 * (n : ℤ)) % 4 = (4 * q) % 4 := by
            have hb_sq : b₀ ^ 2 = 4 * (k ^ 2 + k) + 1 := by linear_combination (b₀ + 2 * k + 1) * hk
            rw [← hb_sq, hq]
          omega
      have ha'_dvd_Y : a' ∣ x₀ - b₀ * y₀ := by
        have hmul : 2 * a' ∣ 2 * (x₀ - b₀ * y₀) := ha' ▸ hdvd2Y
        exact (Int.mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp hmul
      have hg_odd : (Int.gcd v.1.c v.1.d : ℤ) % 2 = 1 := by
        by_contra hnot
        have h2g : 2 ∣ Int.gcd v.1.c v.1.d := by omega
        have h2c : (2 : ℤ) ∣ v.1.c := Int.ofNat_dvd_left.mpr (h2g.trans (Nat.gcd_dvd_left _ _))
        have h2d : (2 : ℤ) ∣ v.1.d := Int.ofNat_dvd_left.mpr (h2g.trans (Nat.gcd_dvd_right _ _))
        have hv_norm : v.1.normSq = 3 * (n : ℤ) := by
          exact_mod_cast mem_normShell_iff.mp v.2.1
        obtain ⟨qc, hqc⟩ := h2c; obtain ⟨qd, hqd⟩ := h2d
        have h2a : (2 : ℤ) ∣ v.1.a := by
          have hn2 : (2 : ℤ) ∣ (n : ℤ) := by exact_mod_cast (by omega : 2 ∣ n)
          obtain ⟨qn, hqn⟩ := hn2
          have hmod2 : (3 * v.1.a ^ 2) % 2 = 0 := by
            let sqa := v.1.a ^ 2
            simp only [normSq_def, hvb, hqc, hqd, hqn] at hv_norm
            have hv_norm' : 3 * sqa + 4 * (qc ^ 2 - qc * qd + qd ^ 2) = 2 * (3 * qn) := by
              dsimp [sqa]; linear_combination hv_norm
            omega
          have ha_mod : v.1.a % 2 = 0 ∨ v.1.a % 2 = 1 := by omega
          rcases ha_mod with h | h
          · exact Int.dvd_of_emod_eq_zero h
          · obtain ⟨ka, hka⟩ : 2 ∣ v.1.a - 1 := Int.dvd_of_emod_eq_zero (by omega)
            have : (3 * v.1.a ^ 2) % 2 = 1 := by
              have : 3 * v.1.a ^ 2 = 2 * (6 * ka ^ 2 + 6 * ka + 1) + 1 := by
                linear_combination (3 * v.1.a + 6 * ka + 3) * hka
              omega
            omega
        have h2all : 2 ∣ Int.gcd v.1.a (Int.gcd v.1.c v.1.d) :=
          Nat.dvd_gcd (Int.ofNat_dvd_left.mp h2a) h2g
        rw [hprim] at h2all; exact absurd h2all (by decide)
      have h2_dvd_gY : (2 : ℤ) ∣ (Int.gcd v.1.c v.1.d : ℤ) * (x₀ - b₀ * y₀) := by
        have h2a' : (2 : ℤ) ∣ f.1.a := ⟨a', ha'⟩
        have hcomb : (Int.gcd v.1.c v.1.d : ℤ) * (x₀ - b₀ * y₀) =
            r₁ * ((x₀ - b₀ * y₀) * v.1.c) + s₁ * ((x₀ - b₀ * y₀) * v.1.d) := by
          linear_combination (x₀ - b₀ * y₀) * hrs₁
        rw [hcomb]
        exact dvd_add (dvd_mul_of_dvd_right (h2a'.trans h2) _)
          (dvd_mul_of_dvd_right (h2a'.trans h3) _)
      have h2_dvd_Y : (2 : ℤ) ∣ x₀ - b₀ * y₀ :=
        (int_isCoprime_two_of_emod_eq_one hg_odd).dvd_of_dvd_mul_left h2_dvd_gY
      rw [ha']
      exact (int_isCoprime_two_of_emod_eq_one ha'_odd).mul_dvd h2_dvd_Y ha'_dvd_Y
  obtain ⟨p, hp⟩ := ha_dvd_x
  have heval1 : f.1.eval p y₀ = 1 := by
    apply mul_left_cancel₀ ha.ne'
    calc f.1.a * f.1.eval p y₀
        = (f.1.a * p) ^ 2 + 2 * b₀ * (f.1.a * p) * y₀ + (f.1.a * f.1.c) * y₀ ^ 2 := by
            rw [TauCeti.BinaryQuadraticForm.eval_def, hb₀]; ring
      _ = (x₀ - b₀ * y₀) ^ 2 + 2 * b₀ * (x₀ - b₀ * y₀) * y₀ + (b₀ ^ 2 + 3 * (n : ℤ)) * y₀ ^ 2 := by
            rw [← hp, ← hnorm]
      _ = f.1.a * 1 := by linarith
  have hcop : IsCoprime p y₀ := ⟨f.1.a * p + f.1.b * y₀, f.1.c * y₀, by
    rw [TauCeti.BinaryQuadraticForm.eval_def] at heval1; linarith⟩
  obtain ⟨γ₁, hγ₁⟩ := TauCeti.BinaryQuadraticForm.exists_smul_a_eq_eval f.1 hcop
  rw [heval1] at hγ₁
  let f₁ : TauCeti.BinaryQuadraticForm ℤ := γ₁ • f.1
  have hf₁_disc : f₁.discrim = -((12 * n : ℕ) : ℤ) := by
    have hf2 := f.2
    rw [TauCeti.BinaryQuadraticForm.mem_posDef_inf_primitiveForms] at hf2
    exact (TauCeti.BinaryQuadraticForm.discrim_smul γ₁ f.1).trans hf2.1
  rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim, hγ₁] at hf₁_disc
  have hdisc' : f₁.b ^ 2 - 4 * f₁.c = -(12 * (n : ℤ)) := by push_cast at hf₁_disc; linarith
  obtain ⟨k, hk⟩ : 2 ∣ f₁.b :=
    Int.prime_two.dvd_of_dvd_pow (n := 2) ⟨2 * f₁.c - 6 * (n : ℤ), by linarith⟩
  have hf₁_c : f₁.c = k ^ 2 + 3 * (n : ℤ) := by
    have h4c : 4 * f₁.c = 4 * k ^ 2 + 12 * (n : ℤ) := by
      linear_combination -hdisc' + (f₁.b + 2 * k) * hk
    exact mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0) (by linarith)
  have hprin : ((ModularGroup.T ^ k * γ₁) • f.1) =
      TauCeti.BinaryQuadraticForm.principalForm (-((12 * n : ℕ) : ℤ)) := by
    rw [mul_smul]
    change ModularGroup.T ^ k • f₁ = _
    rw [TauCeti.BinaryQuadraticForm.T_zpow_smul, hγ₁, hk, hf₁_c]
    ext <;> simp [TauCeti.BinaryQuadraticForm.principalForm_a,
      TauCeti.BinaryQuadraticForm.principalForm_b,
      TauCeti.BinaryQuadraticForm.principalForm_c] <;> ring_nf <;> omega
  rw [TauCeti.BinaryQuadraticForm.one_posDefProperClass_eq, Quotient.eq]
  exact MulAction.orbitRel_apply.mpr
    ⟨(ModularGroup.T ^ k * γ₁)⁻¹, Subtype.ext (inv_smul_eq_iff.mpr hprin.symm)⟩

private lemma three_dvd_sq_add_sq {x y : ℤ} (h : (3 : ℤ) ∣ x ^ 2 + y ^ 2) :
    (3 : ℤ) ∣ x ∧ (3 : ℤ) ∣ y := by
  obtain ⟨k, hk⟩ := h
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
  have hx2 : (x ^ 2) % 3 = (x % 3) ^ 2 % 3 := by simp [pow_two, Int.mul_emod]
  have hy2 : (y ^ 2) % 3 = (y % 3) ^ 2 % 3 := by simp [pow_two, Int.mul_emod]
  have h0 : (x ^ 2 + y ^ 2) % 3 = 0 := by omega
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
    simp [hx, hy] at hx2 hy2 <;> omega

private lemma exists_venkov_shift_dvd_two {n : ℕ} (hn : n % 12 = 2)
    {v₁ v₂ : PureImCarrier (3 * n)} {π : EisensteinQuaternion}
    (hπ_comm : π * v₁.1 = v₂.1 * π)
    (hs_prim : Int.gcd (star π).a (Int.gcd (star π).b (Int.gcd (star π).c (star π).d)) = 1)
    (hs_im : (star π).b = 2 * (star π).a)
    (h2A : (2 : ℤ) ∣ (star π).normSq) :
    ¬((4 : ℤ) ∣ (star π).normSq) ∧
      ∃ b₂ : ℤ, CoordDvd 2 ((b₂ : EisensteinQuaternion) * star π + v₁.1 * star π) := by
  let s : EisensteinQuaternion := star π
  let A : ℤ := s.normSq
  have hπ_norm : π.normSq = A := (normSq_star π).symm
  let z : EisensteinQuaternion := v₁.1 * s
  have hv₁b : v₁.1.b = 2 * v₁.1.a := by have := congrArg a v₁.2.2; simp at this; omega
  have hs_b : s.b = 2 * s.a := hs_im
  have hA_def : A = 3 * s.a ^ 2 + (s.c ^ 2 - s.c * s.d + s.d ^ 2) := by
    simp only [A, normSq_def, hs_b]; ring
  have hsa_odd : s.a % 2 = 1 := by
    by_contra hsa0
    have hsa2 : (2 : ℤ) ∣ s.a := Int.dvd_of_emod_eq_zero (by omega)
    have hsb2 : (2 : ℤ) ∣ s.b := ⟨s.a, hs_b⟩
    have hscd2 : (2 : ℤ) ∣ s.c ^ 2 - s.c * s.d + s.d ^ 2 := by
      obtain ⟨ka, hka⟩ := hsa2
      obtain ⟨k2, hk2⟩ := h2A
      refine ⟨k2 - 6 * ka ^ 2, ?_⟩
      change A = 2 * k2 at hk2
      rw [hA_def, hka] at hk2; linear_combination hk2
    have hscd0 : (s.c ^ 2 - s.c * s.d + s.d ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd hscd2
    have hmod2 : (s.c ^ 2 - s.c * s.d + s.d ^ 2) % 2 =
        ((s.c % 2) ^ 2 - (s.c % 2) * (s.d % 2) + (s.d % 2) ^ 2) % 2 := by
      have hc : s.c ≡ s.c % 2 [ZMOD 2] := (Int.mod_modEq s.c 2).symm
      have hd : s.d ≡ s.d % 2 [ZMOD 2] := (Int.mod_modEq s.d 2).symm
      exact ((hc.pow 2).sub (hc.mul hd)).add (hd.pow 2)
    rw [hmod2] at hscd0
    have hsc_b : 0 ≤ s.c % 2 ∧ s.c % 2 < 2 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    have hsd_b : 0 ≤ s.d % 2 ∧ s.d % 2 < 2 :=
      ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
    rcases hsc_b with ⟨_, _⟩; rcases hsd_b with ⟨_, _⟩
    interval_cases hsc1 : s.c % 2 <;> interval_cases hsd1 : s.d % 2 <;>
      simp only [Int.reducePow, mul_zero, mul_one, sub_self,
        sub_zero, zero_add, add_zero, Int.zero_emod, Int.one_emod] at hscd0
    · have hsc2 : (2 : ℤ) ∣ s.c := Int.dvd_of_emod_eq_zero hsc1
      have hsd2 : (2 : ℤ) ∣ s.d := Int.dvd_of_emod_eq_zero hsd1
      have h2g : 2 ∣ Int.gcd s.a (Int.gcd s.b (Int.gcd s.c s.d)) := by
        rw [Int.gcd_def, Int.gcd_def, Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
        exact Nat.dvd_gcd (Int.ofNat_dvd_left.mp hsa2)
          (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hsb2)
            (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hsc2) (Int.ofNat_dvd_left.mp hsd2)))
      rw [hs_prim] at h2g; exact absurd h2g (by decide)
    · exact absurd hscd0 (by decide)
    · exact absurd hscd0 (by decide)
    · exact absurd hscd0 (by decide)
  have h4svs : s * v₁.1 * s = -((A : EisensteinQuaternion) * v₂.1) := by
    have hss : star s = -s := by
      ext <;> simp only [a_star, b_star, c_star, d_star, a_neg, b_neg, c_neg, d_neg, hs_b]; ring
    calc s * v₁.1 * s = -((star s * v₁.1) * s) := by rw [hss, neg_mul, neg_mul, neg_neg]
      _ = -((π * v₁.1) * star π) := by simp only [s, star_star]
      _ = -((A : EisensteinQuaternion) * v₂.1) := by
          rw [hπ_comm, mul_assoc, mul_star_self, hπ_norm, intCast_mul_comm]
  have hA2_z : (((3 * s.a ^ 2 + (s.c ^ 2 - s.c * s.d + s.d ^ 2) : ℤ)) : ZMod 2) = 0 := by
    rw [← hA_def]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd A 2).mpr h2A
  obtain ⟨k2A, hk2A⟩ := h2A
  change A = 2 * k2A at hk2A
  have hsvs_two : (2 : ℤ) ∣ (s * v₁.1 * s).a ∧ (2 : ℤ) ∣ (s * v₁.1 * s).b ∧
      (2 : ℤ) ∣ (s * v₁.1 * s).c ∧ (2 : ℤ) ∣ (s * v₁.1 * s).d := by
    rw [h4svs, hk2A]
    refine ⟨⟨-k2A * v₂.1.a, ?_⟩, ⟨-k2A * v₂.1.b, ?_⟩,
      ⟨-k2A * v₂.1.c, ?_⟩, ⟨-k2A * v₂.1.d, ?_⟩⟩ <;>
      simp only [a_neg, b_neg, c_neg, d_neg, a_mul, b_mul, c_mul, d_mul,
        a_intCast, b_intCast, c_intCast, d_intCast, zero_mul, sub_zero, add_zero] <;> ring
  obtain ⟨ha2, hb2, hc2, hd2⟩ := hsvs_two
  have hza : (((s * v₁.1 * s).a : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ha2
  have hzb : (((s * v₁.1 * s).b : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hb2
  have hzc : (((s * v₁.1 * s).c : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hc2
  have hzd : (((s * v₁.1 * s).d : ℤ) : ZMod 2) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hd2
  simp only [a_mul, b_mul, c_mul, d_mul, hv₁b, hs_b] at hza hzb hzc hzd
  push_cast at hA2_z hza hzb hzc hzd
  have hzsa : ((s.a : ℤ) : ZMod 2) = 1 := by
    rw [← ZMod.intCast_mod s.a 2]; norm_num [hsa_odd]
  rw [hzsa] at hA2_z hza hzb hzc hzd
  ring_nf at hA2_z hza hzb hzc hzd
  have hz_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by
    intro x; fin_cases x <;> [left; right] <;> rfl
  have hvc_vd : (((v₁.1.c : ℤ) : ZMod 2) = 0 ∧ ((v₁.1.d : ℤ) : ZMod 2) = 0) ∨
      (((v₁.1.c : ℤ) : ZMod 2) = (s.c : ZMod 2) ∧ ((v₁.1.d : ℤ) : ZMod 2) = (s.d : ZMod 2)) := by
    rcases hz_cases (s.c : ZMod 2) with hsc | hsc <;>
    rcases hz_cases (s.d : ZMod 2) with hsd | hsd <;>
    rcases hz_cases (v₁.1.a : ZMod 2) with hva | hva <;>
    rcases hz_cases (v₁.1.c : ZMod 2) with hvc | hvc <;>
    rcases hz_cases (v₁.1.d : ZMod 2) with hvd | hvd <;>
      (rw [hsc, hsd] at hA2_z hza hzb hzc hzd ⊢
       rw [hva] at hza hzb hzc hzd
       rw [hvc, hvd] at hza hzb hzc hzd ⊢
       first | (left; exact ⟨rfl, rfl⟩)
             | (right; exact ⟨rfl, rfl⟩)
             | (exfalso; revert hA2_z hza hzb hzc hzd; decide))
  refine ⟨?_, ?_⟩
  · intro h4A
    obtain ⟨k4A, hk4A⟩ := h4A
    change A = 4 * k4A at hk4A
    rcases hvc_vd with ⟨hvc0, hvd0⟩ | ⟨hvcs, hvds⟩
    · obtain ⟨qvc, hqvc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v₁.1.c 2).mp hvc0
      obtain ⟨qvd, hqvd⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd v₁.1.d 2).mp hvd0
      push_cast at hqvc hqvd
      have hv₁n : v₁.1.normSq = 3 * (n : ℤ) := by exact_mod_cast mem_normShell_iff.mp v₁.2.1
      rw [normSq_def, hv₁b, hqvc, hqvd] at hv₁n
      have h3a4 : (3 * v₁.1.a ^ 2) % 4 = 2 := by
        have : 3 * v₁.1.a ^ 2 = 3 * (n : ℤ) - 4 * (qvc ^ 2 - qvc * qvd + qvd ^ 2) := by linarith
        omega
      have hva4 : v₁.1.a ^ 2 % 4 = 0 ∨ v₁.1.a ^ 2 % 4 = 1 := by
        rw [sq, Int.mul_emod]
        have := Int.emod_nonneg v₁.1.a (by decide : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos v₁.1.a (by decide : (0 : ℤ) < 4)
        interval_cases v₁.1.a % 4 <;> decide
      rw [Int.mul_emod] at h3a4
      rcases hva4 with hva4 | hva4 <;> rw [hva4] at h3a4 <;> revert h3a4 <;> decide
    · have h2dc : (2 : ℤ) ∣ v₁.1.c - s.c :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; exact sub_eq_zero.mpr hvcs)
      have h2dd : (2 : ℤ) ∣ v₁.1.d - s.d :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by push_cast; exact sub_eq_zero.mpr hvds)
      obtain ⟨dvc, hdvc⟩ := h2dc
      obtain ⟨dvd, hdvd⟩ := h2dd
      have hsvs_four : (4 : ℤ) ∣ (s * v₁.1 * s).a ∧ (4 : ℤ) ∣ (s * v₁.1 * s).b ∧
          (4 : ℤ) ∣ (s * v₁.1 * s).c ∧ (4 : ℤ) ∣ (s * v₁.1 * s).d := by
        rw [h4svs, hk4A]
        refine ⟨⟨-k4A * v₂.1.a, ?_⟩, ⟨-k4A * v₂.1.b, ?_⟩,
          ⟨-k4A * v₂.1.c, ?_⟩, ⟨-k4A * v₂.1.d, ?_⟩⟩ <;>
          simp only [a_neg, b_neg, c_neg, d_neg, a_mul, b_mul, c_mul, d_mul,
            a_intCast, b_intCast, c_intCast, d_intCast, zero_mul, sub_zero, add_zero] <;> ring
      obtain ⟨⟨ka4, hka4⟩, ⟨kb4, hkb4⟩, ⟨kc4, hkc4⟩, ⟨kd4, hkd4⟩⟩ := hsvs_four
      simp only [a_mul, b_mul, c_mul, d_mul, hv₁b, hs_b] at hka4 hkb4 hkc4 hkd4
      have hvc_e : v₁.1.c = s.c + 2 * dvc := by linarith
      have hvd_e : v₁.1.d = s.d + 2 * dvd := by linarith
      set qsa := s.a / 2; set qsc := s.c / 2; set sc := s.c % 2
      set qsd := s.d / 2; set sd := s.d % 2
      have hsa_e : s.a = 2 * qsa + 1 := by omega
      have hsc_e : s.c = 2 * qsc + sc := by omega
      have hsd_e : s.d = 2 * qsd + sd := by omega
      have ⟨hsc0, hsc2⟩ : 0 ≤ sc ∧ sc < 2 := by omega
      have ⟨hsd0, hsd2⟩ : 0 ≤ sd ∧ sd < 2 := by omega
      rw [hA_def, hsa_e, hsc_e, hsd_e] at hk4A
      rw [hvc_e, hvd_e, hsa_e, hsc_e, hsd_e] at hka4 hkb4 hkc4 hkd4
      ring_nf at hk4A hka4 hkb4 hkc4 hkd4
      have h4_z : (((3 + sc ^ 2 - sc * sd + sd ^ 2 : ℤ)) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨2 * k4A - 6 * qsa - 6 * qsa ^ 2 -
          2 * qsc * sc + qsc * sd - 2 * qsc ^ 2 + 2 * qsc * qsd + qsd * sc -
          2 * qsd * sd - 2 * qsd ^ 2, by linear_combination hk4A⟩
      have hn4 : (3 : ZMod 4) * (n : ZMod 4) = 2 := by
        have h1 : ((3 * n : ℕ) : ZMod 4) = 2 := by
          rw [← ZMod.natCast_mod (3 * n) 4]
          have hmod : (3 * n) % 4 = 2 := by omega
          rw [hmod]; rfl
        push_cast at h1; exact h1
      interval_cases sc <;> interval_cases sd <;> ring_nf at hk4A hka4 hkb4 hkc4 hkd4
      · push_cast at h4_z; revert h4_z; decide
      · clear hπ_comm hs_prim hs_im hπ_norm z h4svs hk2A ha2 hb2 hc2 hd2 hzsa hA2_z
          hza hzb hzc hzd hvcs hvds hdvc hdvd hsc0 hsc2 hsd0 hsd2 h4_z hk4A hka4 hkb4 hkc4
        have hd_mod : (((1 + qsc + dvc + v₁.1.a : ℤ)) : ZMod 2) = 0 := by
          obtain ⟨w, hw⟩ : ∃ w : ℤ, w = kd4 - qsa * 3 - qsa * qsd * 6 +
            qsa * qsd * v₁.1.a * 6 - qsa * dvd * 6 + qsa * v₁.1.a * 3 -
            qsa ^ 2 * 3 - qsa ^ 2 * qsd * 6 - qsa ^ 2 * dvd * 6 - qsc * qsd * 2 +
            qsc * qsd * dvc * 4 - qsc * qsd ^ 2 * 2 + qsc * dvc * 2 + qsc ^ 2 +
            qsc ^ 2 * qsd * 2 - qsc ^ 2 * dvd * 2 - qsd * dvc * 2 + qsd * dvd * 2 +
            qsd * v₁.1.a * 3 + qsd ^ 2 * 3 - qsd ^ 2 * dvc * 2 + qsd ^ 2 * dvd * 2 +
            qsd ^ 3 * 2 - dvd + v₁.1.a * 2 := ⟨_, rfl⟩
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨w, ?_⟩
          have h4 : 2 * (1 + qsc + dvc + v₁.1.a) = 2 * (2 * w) := by
            rw [hw]; linear_combination hkd4
          exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h4
        have hv₁n : v₁.1.normSq = 3 * (n : ℤ) := by exact_mod_cast mem_normShell_iff.mp v₁.2.1
        rw [normSq_def, hv₁b, hvc_e, hvd_e, hsc_e, hsd_e] at hv₁n
        have h4z := congrArg (Int.castRingHom (ZMod 4)) hv₁n
        simp only [Int.coe_castRingHom] at h4z
        push_cast at h4z hd_mod
        rw [hn4] at h4z
        ring_nf at h4z
        simp only [show (4 : ZMod 4) = 0 from rfl, show (8 : ZMod 4) = 0 from rfl,
          mul_zero, add_zero, sub_zero] at h4z
        set qva := v₁.1.a / 2; set va := v₁.1.a % 2
        have hva_e : v₁.1.a = 2 * qva + va := by omega
        have hva0 : 0 ≤ va := Int.emod_nonneg _ (by decide)
        have hva2lt : va < 2 := Int.emod_lt_of_pos _ (by decide)
        interval_cases va
        · have hva0' : ((v₁.1.a : ℤ) : ZMod 4) = ((2 * qva : ℤ) : ZMod 4) := by congr 1; omega
          rw [hva0'] at h4z; push_cast at h4z; ring_nf at h4z
          simp only [show (12 : ZMod 4) = 0 from rfl, mul_zero, add_zero] at h4z
          rcases (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) (qsc : ZMod 4)
            with h1 | h1 | h1 | h1 <;>
          rcases (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) (dvc : ZMod 4)
            with h2 | h2 | h2 | h2 <;> (rw [h1, h2] at h4z; revert h4z; decide)
        · have hva1 : ((v₁.1.a : ℤ) : ZMod 4) = ((2 * qva + 1 : ℤ) : ZMod 4) :=
            congrArg Int.cast (by omega)
          have hva2 : ((v₁.1.a : ZMod 2)) = 1 := by
            rw [hva_e]; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
          rw [hva2] at hd_mod
          rw [hva1] at h4z; push_cast at h4z; ring_nf at h4z
          simp only [show (12 : ZMod 4) = 0 from rfl, mul_zero, add_zero] at h4z
          set r1 := qsc % 4; set r2 := dvc % 4
          have hr1_0 : 0 ≤ r1 := Int.emod_nonneg _ (by decide)
          have hr1_4 : r1 < 4 := Int.emod_lt_of_pos _ (by decide)
          have hr2_0 : 0 ≤ r2 := Int.emod_nonneg _ (by decide)
          have hr2_4 : r2 < 4 := Int.emod_lt_of_pos _ (by decide)
          have hqsc_e : qsc = 4 * (qsc / 4) + r1 := by omega
          have hdvc_e : dvc = 4 * (dvc / 4) + r2 := by omega
          rw [hqsc_e, hdvc_e] at hd_mod h4z
          push_cast at hd_mod h4z
          simp only [show (4 : ZMod 2) = 0 from rfl, show (4 : ZMod 4) = 0 from rfl,
            zero_mul, zero_add] at hd_mod h4z
          interval_cases r1 <;> interval_cases r2 <;>
            first | (revert hd_mod; decide) | (revert h4z; decide)
      · clear hπ_comm hs_prim hs_im hπ_norm z h4svs hk2A ha2 hb2 hc2 hd2 hzsa hA2_z
          hza hzb hzc hzd hvcs hvds hdvc hdvd hsc0 hsc2 hsd0 hsd2 h4_z hk4A hka4 hkb4 hkd4
        have hc_mod : (((1 + qsd + dvd + v₁.1.a : ℤ)) : ZMod 2) = 0 := by
          obtain ⟨w, hw⟩ : ∃ w : ℤ, w = kc4 - qsa * 3 - qsa * qsc * 6 +
            qsa * qsc * v₁.1.a * 6 - qsa * dvc * 6 + qsa * v₁.1.a * 3 -
            qsa ^ 2 * 3 - qsa ^ 2 * qsc * 6 - qsa ^ 2 * dvc * 6 - qsc * qsd * 2 +
            qsc * qsd * dvd * 4 + qsc * qsd ^ 2 * 2 + qsc * dvc * 2 - qsc * dvd * 2 +
            qsc * v₁.1.a * 3 + qsc ^ 2 * 3 - qsc ^ 2 * qsd * 2 + qsc ^ 2 * dvc * 2 -
            qsc ^ 2 * dvd * 2 + qsc ^ 3 * 2 + qsd * dvd * 2 + qsd ^ 2 -
            qsd ^ 2 * dvc * 2 - dvc + v₁.1.a * 2 := ⟨_, rfl⟩
          refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨w, ?_⟩
          have h4 : 2 * (1 + qsd + dvd + v₁.1.a) = 2 * (2 * w) := by
            rw [hw]; linear_combination hkc4
          exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h4
        have hv₁n : v₁.1.normSq = 3 * (n : ℤ) := by exact_mod_cast mem_normShell_iff.mp v₁.2.1
        rw [normSq_def, hv₁b, hvc_e, hvd_e, hsc_e, hsd_e] at hv₁n
        have h4z := congrArg (Int.castRingHom (ZMod 4)) hv₁n
        simp only [Int.coe_castRingHom] at h4z
        push_cast at h4z hc_mod
        rw [hn4] at h4z
        ring_nf at h4z
        simp only [show (4 : ZMod 4) = 0 from rfl, show (8 : ZMod 4) = 0 from rfl,
          mul_zero, add_zero, sub_zero] at h4z
        set qva := v₁.1.a / 2; set va := v₁.1.a % 2
        have hva_e : v₁.1.a = 2 * qva + va := by omega
        have hva0 : 0 ≤ va := Int.emod_nonneg _ (by decide)
        have hva2lt : va < 2 := Int.emod_lt_of_pos _ (by decide)
        interval_cases va
        · have hva0' : ((v₁.1.a : ℤ) : ZMod 4) = ((2 * qva : ℤ) : ZMod 4) := by congr 1; omega
          rw [hva0'] at h4z; push_cast at h4z; ring_nf at h4z
          simp only [show (12 : ZMod 4) = 0 from rfl, mul_zero, add_zero] at h4z
          rcases (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) (qsd : ZMod 4)
            with h1 | h1 | h1 | h1 <;>
          rcases (by decide : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3) (dvd : ZMod 4)
            with h2 | h2 | h2 | h2 <;> (rw [h1, h2] at h4z; revert h4z; decide)
        · have hva1 : ((v₁.1.a : ℤ) : ZMod 4) = ((2 * qva + 1 : ℤ) : ZMod 4) :=
            congrArg Int.cast (by omega)
          have hva2 : ((v₁.1.a : ZMod 2)) = 1 := by
            rw [hva_e]; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
          rw [hva2] at hc_mod
          rw [hva1] at h4z; push_cast at h4z; ring_nf at h4z
          simp only [show (12 : ZMod 4) = 0 from rfl, mul_zero, add_zero] at h4z
          set r1 := qsd % 4; set r2 := dvd % 4
          have hr1_0 : 0 ≤ r1 := Int.emod_nonneg _ (by decide)
          have hr1_4 : r1 < 4 := Int.emod_lt_of_pos _ (by decide)
          have hr2_0 : 0 ≤ r2 := Int.emod_nonneg _ (by decide)
          have hr2_4 : r2 < 4 := Int.emod_lt_of_pos _ (by decide)
          have hqsd_e : qsd = 4 * (qsd / 4) + r1 := by omega
          have hdvd_e : dvd = 4 * (dvd / 4) + r2 := by omega
          rw [hqsd_e, hdvd_e] at hc_mod h4z
          push_cast at hc_mod h4z
          simp only [show (4 : ZMod 2) = 0 from rfl, show (4 : ZMod 4) = 0 from rfl,
            zero_mul, zero_add] at hc_mod h4z
          interval_cases r1 <;> interval_cases r2 <;>
            first | (revert hc_mod; decide) | (revert h4z; decide)
      · clear hπ_comm hs_prim hs_im hπ_norm z h4svs hk2A ha2 hb2 hc2 hd2 hzsa hA2_z
          hza hzb hzc hzd hvcs hvds hdvc hdvd hsc0 hsc2 hsd0 hsd2 h4_z
        have hqs2 : (2 : ℤ) ∣ qsc + qsd := ⟨k4A - 1 - qsa * 3 - qsa ^ 2 * 3 +
          qsc * qsd - qsc ^ 2 - qsd ^ 2, by linarith only [hk4A]⟩
        clear hk4A hkb4 hkc4 hkd4
        obtain ⟨kqs, hkqs⟩ := hqs2
        obtain ⟨w, hw⟩ : ∃ w : ℤ, w = -ka4 - qsa - qsa * qsc * 2 + qsa * qsc * qsd * 4 -
          qsa * qsc * dvc * 4 + qsa * qsc * dvd * 2 - qsa * qsc ^ 2 * 4 - qsa * qsd * 2 +
          qsa * qsd * dvc * 2 - qsa * qsd * dvd * 4 - qsa * qsd ^ 2 * 4 - qsa * dvc -
          qsa * dvd - qsa * v₁.1.a * 3 - qsa ^ 2 * v₁.1.a * 3 - qsc + qsc * qsd * 2 -
          qsc * qsd * v₁.1.a - qsc * dvc * 2 + qsc * dvd + kqs * v₁.1.a -
          qsc ^ 2 * 2 + qsc ^ 2 * v₁.1.a - qsd + qsd * dvc - qsd * dvd * 2 -
          qsd ^ 2 * 2 + qsd ^ 2 * v₁.1.a := ⟨_, rfl⟩
        have hka2 : (2 : ℤ) ∣ v₁.1.a + dvc + dvd + 1 := ⟨w, by
          have h2 : 2 * (v₁.1.a + dvc + dvd + 1) = 2 * (2 * w) := by
            rw [hw]; linear_combination -hka4 + 2 * v₁.1.a * hkqs
          exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h2⟩
        obtain ⟨kka, hkka⟩ := hka2
        have hqsd_e : qsd = 2 * kqs - qsc := by linarith only [hkqs]
        have hdvd_e : dvd = 2 * kka - v₁.1.a - dvc - 1 := by linarith only [hkka]
        have hv₁n : v₁.1.normSq = 3 * (n : ℤ) := by exact_mod_cast mem_normShell_iff.mp v₁.2.1
        rw [normSq_def, hv₁b, hvc_e, hvd_e, hsc_e, hsd_e, hqsd_e, hdvd_e] at hv₁n
        have h4z := congrArg (Int.castRingHom (ZMod 4)) hv₁n
        simp only [Int.coe_castRingHom] at h4z
        push_cast at h4z
        rw [hn4] at h4z
        set qva := v₁.1.a / 2; set va := v₁.1.a % 2
        have hva_e : v₁.1.a = 2 * qva + va := by omega
        have hva0 : 0 ≤ va := Int.emod_nonneg _ (by decide)
        have hva2lt : va < 2 := Int.emod_lt_of_pos _ (by decide)
        interval_cases va
        · have hva0' : ((v₁.1.a : ℤ) : ZMod 4) = ((2 * qva : ℤ) : ZMod 4) := by
            congr 1; omega
          rw [hva0'] at h4z; push_cast at h4z; ring_nf at h4z
          simp only [show (12 : ZMod 4) = 0 from rfl, show (16 : ZMod 4) = 0 from rfl,
            show (24 : ZMod 4) = 0 from rfl, show (28 : ZMod 4) = 0 from rfl,
            show (32 : ZMod 4) = 0 from rfl, mul_zero, add_zero, sub_zero] at h4z
          revert h4z; decide
        · have hva1 : ((v₁.1.a : ℤ) : ZMod 4) = ((2 * qva + 1 : ℤ) : ZMod 4) :=
            congrArg Int.cast (by omega)
          rw [hva1] at h4z; push_cast at h4z; ring_nf at h4z
          simp only [show (12 : ZMod 4) = 0 from rfl, show (16 : ZMod 4) = 0 from rfl,
            show (24 : ZMod 4) = 0 from rfl, show (28 : ZMod 4) = 0 from rfl,
            show (32 : ZMod 4) = 0 from rfl, show (40 : ZMod 4) = 0 from rfl,
            mul_zero, add_zero, sub_zero] at h4z
          revert h4z; decide
  · let b₂ : ℤ :=
      if ((v₁.1.a : ZMod 2) = 0 ∧ (v₁.1.c : ZMod 2) = 0 ∧ (v₁.1.d : ZMod 2) = 0) ∨
        ((v₁.1.a : ZMod 2) = 1 ∧ ¬((v₁.1.c : ZMod 2) = 0 ∧ (v₁.1.d : ZMod 2) = 0))
      then 0 else 1
    have hb₂_z : ((((b₂ : EisensteinQuaternion) * s + z).a : ℤ) : ZMod 2) = 0 ∧
        ((((b₂ : EisensteinQuaternion) * s + z).b : ℤ) : ZMod 2) = 0 ∧
        ((((b₂ : EisensteinQuaternion) * s + z).c : ℤ) : ZMod 2) = 0 ∧
        ((((b₂ : EisensteinQuaternion) * s + z).d : ℤ) : ZMod 2) = 0 := by
      simp only [z, a_add, b_add, c_add, d_add, a_mul, b_mul, c_mul, d_mul,
        a_intCast, b_intCast, c_intCast, d_intCast, hv₁b, hs_b, zero_mul, sub_zero, add_zero]
      push_cast
      rw [hzsa]
      ring_nf
      rcases hvc_vd with ⟨hvc0, hvd0⟩ | ⟨hvcs, hvds⟩
      · simp only [b₂, hvc0, hvd0, and_self, not_true_eq_false, and_false, or_false]
        rcases hz_cases (v₁.1.a : ZMod 2) with hva | hva
        · rw [hva]; simp only [and_self, ite_true]; push_cast; ring_nf; trivial
        · rw [hva]; simp only [one_ne_zero, false_and, ite_false]; push_cast; ring_nf
          rcases hz_cases (s.c : ZMod 2) with hsc | hsc <;>
          rcases hz_cases (s.d : ZMod 2) with hsd | hsd <;>
            (rw [hsc, hsd]; decide)
      · have hsc_sd_ne : ¬((s.c : ZMod 2) = 0 ∧ (s.d : ZMod 2) = 0) := by
          rintro ⟨hsc0, hsd0⟩; rw [hsc0, hsd0] at hA2_z; revert hA2_z; decide
        simp only [b₂, hvcs, hvds, hsc_sd_ne, and_false, false_or, not_false_eq_true, and_true]
        rcases hz_cases (v₁.1.a : ZMod 2) with hva | hva
        · rw [hva]; simp only [zero_ne_one, ite_false]; push_cast; ring_nf
          rcases hz_cases (s.c : ZMod 2) with hsc | hsc <;>
          rcases hz_cases (s.d : ZMod 2) with hsd | hsd <;>
            (rw [hsc, hsd] at hA2_z ⊢; revert hA2_z; decide)
        · rw [hva]; simp only [ite_true]; push_cast; ring_nf
          exact ⟨by linear_combination -hA2_z, trivial, trivial, trivial⟩
    exact ⟨b₂,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hb₂_z.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hb₂_z.2.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hb₂_z.2.2.1,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hb₂_z.2.2.2⟩

private lemma exists_venkov_shift_dvd {n : ℕ} (hn : n % 12 = 2)
    {v₁ v₂ : PureImCarrier (3 * n)} {π : EisensteinQuaternion}
    (hπ_comm : π * v₁.1 = v₂.1 * π)
    (hs_prim : Int.gcd (star π).a (Int.gcd (star π).b (Int.gcd (star π).c (star π).d)) = 1)
    (hs_im : (star π).b = 2 * (star π).a) :
    ∃ b₀ : ℤ, CoordDvd (star π).normSq ((b₀ : EisensteinQuaternion) * star π + v₁.1 * star π) := by
  let s : EisensteinQuaternion := star π
  let A : ℤ := s.normSq
  have hπ_norm : π.normSq = A := (normSq_star π).symm
  let z : EisensteinQuaternion := v₁.1 * s
  have hsz : star s * z = (A : EisensteinQuaternion) * v₂.1 := by
    calc star s * z = (π * v₁.1) * star π := by simp only [s, z, star_star, mul_assoc]
      _ = (A : EisensteinQuaternion) * v₂.1 := by
            rw [hπ_comm, mul_assoc, mul_star_self, hπ_norm, intCast_mul_comm]
  have hzs : z * star s = (A : EisensteinQuaternion) * v₁.1 := by
    calc z * star s = v₁.1 * (star π * π) := by simp only [s, z, star_star, mul_assoc]
      _ = (A : EisensteinQuaternion) * v₁.1 := by
            rw [star_mul_self, hπ_norm, intCast_mul_comm]
  have hv₁b : v₁.1.b = 2 * v₁.1.a := by have := congrArg a v₁.2.2; simp at this; omega
  have hcd_eq : z.c * s.d - z.d * s.c = A * (v₂.1.a - v₁.1.a) := by
    have h1 := congrArg a hsz; have h2 := congrArg a hzs
    simp only [a_mul, b_star, a_star, c_star, d_star, a_intCast, b_intCast, c_intCast, d_intCast,
      zero_mul, sub_zero, add_zero] at h1 h2
    linear_combination h1 - h2
  have hd_cd : A ∣ z.c * s.d - z.d * s.c := ⟨v₂.1.a - v₁.1.a, hcd_eq⟩
  have hd_ab : A ∣ z.a * s.b - z.b * s.a := by
    refine ⟨v₂.1.a - v₁.1.a - v₂.1.b, ?_⟩
    have h1 := congrArg b hsz
    simp only [b_mul, b_star, a_star, c_star, d_star, a_intCast, b_intCast, c_intCast, d_intCast,
      zero_mul, sub_zero, add_zero] at h1
    linear_combination -h1 + hcd_eq
  have heq_c_diff : (z.b * s.c - z.c * s.b) - 2 * (z.b * s.d - s.b * z.d) =
      A * (v₂.1.c - v₁.1.c) := by
    have h1c := congrArg c hsz; have h2c := congrArg c hzs
    simp only [c_mul, b_star, a_star, c_star, d_star, a_intCast, b_intCast, c_intCast, d_intCast,
      zero_mul, sub_zero, add_zero] at h1c h2c
    linear_combination h1c - h2c
  have htr : s + star s = ((2 * s.a - s.b : ℤ) : EisensteinQuaternion) := by
    ext <;> simp only [a_add, b_add, c_add, d_add, a_star, b_star, c_star, d_star,
      a_intCast, b_intCast, c_intCast, d_intCast] <;> ring
  have hzs_comm_sz : z * s - s * z = (A : EisensteinQuaternion) * (v₂.1 - v₁.1) := by
    have h1 : z * (s + star s) = (s + star s) * z := by rw [htr, intCast_mul_comm]
    rw [mul_add, add_mul, hzs, hsz] at h1
    calc z * s - s * z
        = (z * s + (A : EisensteinQuaternion) * v₁.1) -
            (s * z + (A : EisensteinQuaternion) * v₁.1) := by abel
      _ = (s * z + (A : EisensteinQuaternion) * v₂.1) -
            (s * z + (A : EisensteinQuaternion) * v₁.1) := by rw [h1]
      _ = (A : EisensteinQuaternion) * (v₂.1 - v₁.1) := by rw [mul_sub]; abel
  have heq_d_comm : 2 * (z.b * s.c - z.c * s.b) - (z.b * s.d - s.b * z.d) =
      A * (v₂.1.d - v₁.1.d) := by
    have hd := congrArg d hzs_comm_sz
    simp only [d_sub, d_mul, a_intCast, b_intCast, c_intCast, d_intCast,
      zero_mul, sub_zero, add_zero] at hd
    linear_combination hd
  have heq_UY : (z.a * s.c - z.c * s.a) - (z.b * s.d - s.b * z.d) = -A * v₁.1.c := by
    simp only [z, A, normSq_def, a_mul, b_mul, c_mul, d_mul, hv₁b]; ring
  have heq_XYV : (z.b * s.c - z.c * s.b) - (z.b * s.d - s.b * z.d) +
      (z.a * s.d - z.d * s.a) = -A * v₁.1.d := by
    simp only [z, A, normSq_def, a_mul, b_mul, c_mul, d_mul, hv₁b]; ring
  have h3X : A ∣ 3 * (z.b * s.c - z.c * s.b) :=
    ⟨2 * (v₂.1.d - v₁.1.d) - (v₂.1.c - v₁.1.c), by linear_combination 2 * heq_d_comm - heq_c_diff⟩
  have h3W : A ∣ 3 * (z.b * s.d - s.b * z.d) :=
    ⟨(v₂.1.d - v₁.1.d) - 2 * (v₂.1.c - v₁.1.c), by linear_combination heq_d_comm - 2 * heq_c_diff⟩
  have h3U : A ∣ 3 * (z.a * s.c - z.c * s.a) :=
    ⟨-3 * v₁.1.c + ((v₂.1.d - v₁.1.d) - 2 * (v₂.1.c - v₁.1.c)),
      by linear_combination 3 * heq_UY + (heq_d_comm - 2 * heq_c_diff)⟩
  have h3V : A ∣ 3 * (z.a * s.d - z.d * s.a) :=
    ⟨-3 * v₁.1.d - (2 * (v₂.1.d - v₁.1.d) - (v₂.1.c - v₁.1.c)) +
        ((v₂.1.d - v₁.1.d) - 2 * (v₂.1.c - v₁.1.c)),
      by linear_combination 3 * heq_XYV - (2 * heq_d_comm - heq_c_diff) +
        (heq_d_comm - 2 * heq_c_diff)⟩
  have hcancel3 : ∀ M : ℤ, ((3 : ℤ) ∣ A → (3 : ℤ) ∣ M) → A ∣ 3 * M → A ∣ M := by
    intro M h3M hA3M
    by_cases h3A : (3 : ℤ) ∣ A
    · obtain ⟨A', hA'⟩ := h3A
      have h4A : 4 * A = (2 * s.a - s.b) ^ 2 + 3 * s.b ^ 2 + (2 * s.c - s.d) ^ 2 + 3 * s.d ^ 2 := by
        simp only [A, normSq_def]; ring
      have h3sq1 : (3 : ℤ) ∣ (2 * s.a - s.b) ^ 2 + (2 * s.c - s.d) ^ 2 :=
        ⟨4 * A' - s.b ^ 2 - s.d ^ 2, by linarith⟩
      obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := three_dvd_sq_add_sq h3sq1
      have h3nA' : ¬ (3 : ℤ) ∣ A' := by
        rintro ⟨A'', hA''⟩
        have h3sq2 : (3 : ℤ) ∣ s.b ^ 2 + s.d ^ 2 := by
          refine ⟨4 * A'' - q₁ ^ 2 - q₂ ^ 2, ?_⟩
          have h3mul : 3 * (s.b ^ 2 + s.d ^ 2) = 3 * (3 * (4 * A'' - q₁ ^ 2 - q₂ ^ 2)) := by
            rw [hq₁, hq₂] at h4A; linear_combination -h4A + 4 * hA' + 12 * hA''
          exact mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) h3mul
        obtain ⟨hb3, hd3⟩ := three_dvd_sq_add_sq h3sq2
        have ha3 : (3 : ℤ) ∣ s.a := by
          obtain ⟨qb, hqb⟩ := hb3
          have h2a : 2 * s.a = 3 * (q₁ + qb) := by linarith
          have hpar : (q₁ + qb) % 2 = 0 := by omega
          exact ⟨(q₁ + qb) / 2, by omega⟩
        have hc3 : (3 : ℤ) ∣ s.c := by
          obtain ⟨qd, hqd⟩ := hd3
          have h2c : 2 * s.c = 3 * (q₂ + qd) := by linarith
          have hpar : (q₂ + qd) % 2 = 0 := by omega
          exact ⟨(q₂ + qd) / 2, by omega⟩
        have h3g : 3 ∣ Int.gcd s.a (Int.gcd s.b (Int.gcd s.c s.d)) := by
          rw [Int.gcd_def, Int.gcd_def, Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
          exact Nat.dvd_gcd (Int.ofNat_dvd_left.mp ha3)
            (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hb3)
              (Nat.dvd_gcd (Int.ofNat_dvd_left.mp hc3) (Int.ofNat_dvd_left.mp hd3)))
        rw [hs_prim] at h3g; exact absurd h3g (by decide)
      have hcop3A' : IsCoprime (3 : ℤ) A' := Int.prime_three.coprime_iff_not_dvd.mpr h3nA'
      have hA'M : A' ∣ M :=
        hcop3A'.symm.dvd_of_dvd_mul_left ((dvd_mul_left A' 3).trans (hA' ▸ hA3M))
      rw [hA']
      exact hcop3A'.mul_dvd (h3M ⟨A', hA'⟩) hA'M
    · exact (Int.prime_three.coprime_iff_not_dvd.mpr h3A).symm.dvd_of_dvd_mul_left hA3M
  have h3z : (3 : ℤ) ∣ A → (3 : ℤ) ∣ z.a ∧ (3 : ℤ) ∣ z.b ∧ (3 : ℤ) ∣ z.c ∧ (3 : ℤ) ∣ z.d := by
    rintro ⟨A', hA'⟩
    have h4A :
        4 * A = (2 * s.a - s.b) ^ 2 + 3 * s.b ^ 2 + (2 * s.c - s.d) ^ 2 + 3 * s.d ^ 2 := by
      simp only [A, normSq_def]; ring
    have h3sq1 : (3 : ℤ) ∣ (2 * s.a - s.b) ^ 2 + (2 * s.c - s.d) ^ 2 :=
      ⟨4 * A' - s.b ^ 2 - s.d ^ 2, by linarith⟩
    obtain ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩ := three_dvd_sq_add_sq h3sq1
    have hv₁norm : v₁.1.normSq = 3 * (n : ℤ) := by
      exact_mod_cast mem_normShell_iff.mp v₁.2.1
    have h3cd_sq : (3 : ℤ) ∣ (v₁.1.c + v₁.1.d) ^ 2 := by
      refine ⟨(n : ℤ) - v₁.1.a ^ 2 + v₁.1.c * v₁.1.d, ?_⟩
      simp only [normSq_def, hv₁b] at hv₁norm; linear_combination hv₁norm
    obtain ⟨qcd, hqcd⟩ := Int.prime_three.dvd_of_dvd_pow h3cd_sq
    refine ⟨⟨-v₁.1.a * s.a + 2 * v₁.1.a * q₁ + v₁.1.c * s.c - 2 * v₁.1.c * q₂ - qcd * s.d, ?_⟩,
      ⟨v₁.1.a * q₁ + v₁.1.c * s.c - v₁.1.c * q₂ - qcd * s.c, ?_⟩,
      ⟨-v₁.1.a * s.c + 2 * v₁.1.a * q₂ - v₁.1.c * s.a + 2 * qcd * s.a -
        (v₁.1.d - v₁.1.c) * q₁, ?_⟩,
      ⟨v₁.1.a * q₂ - v₁.1.c * s.a + v₁.1.c * q₁ + qcd * s.a, ?_⟩⟩
    · simp only [z, a_mul, hv₁b]
      linear_combination 2 * v₁.1.a * hq₁ - 2 * v₁.1.c * hq₂ - s.d * hqcd
    · simp only [z, b_mul, hv₁b]
      linear_combination v₁.1.a * hq₁ - v₁.1.c * hq₂ - s.c * hqcd
    · simp only [z, c_mul, hv₁b]
      linear_combination 2 * v₁.1.a * hq₂ - (v₁.1.d - v₁.1.c) * hq₁ + 2 * s.a * hqcd
    · simp only [z, d_mul, hv₁b]
      linear_combination v₁.1.a * hq₂ + v₁.1.c * hq₁ + s.a * hqcd
  have hd_bc : A ∣ z.b * s.c - z.c * s.b := by
    refine hcancel3 _ (fun h3 => ?_) h3X
    obtain ⟨_, hzb, hzc, _⟩ := h3z h3
    exact dvd_sub (dvd_mul_of_dvd_left hzb _) (dvd_mul_of_dvd_left hzc _)
  have hd_bd : A ∣ 2 * (z.d * s.b - z.b * s.d) := by
    have hd_W : A ∣ z.b * s.d - z.b * s.d + (z.b * s.d - s.b * z.d) := by
      rw [sub_self, zero_add]
      refine hcancel3 _ (fun h3 => ?_) h3W
      obtain ⟨_, hzb, _, hzd⟩ := h3z h3
      exact dvd_sub (dvd_mul_of_dvd_left hzb _) (dvd_mul_of_dvd_right hzd _)
    rw [sub_self, zero_add] at hd_W
    exact ⟨-2 * hd_W.choose, by have := hd_W.choose_spec; linarith⟩
  have hd_ac : A ∣ 2 * (z.a * s.c - z.c * s.a) := by
    have hd_U : A ∣ z.a * s.c - z.c * s.a := by
      refine hcancel3 _ (fun h3 => ?_) h3U
      obtain ⟨hza, _, hzc, _⟩ := h3z h3
      exact dvd_sub (dvd_mul_of_dvd_left hza _) (dvd_mul_of_dvd_left hzc _)
    exact dvd_mul_of_dvd_right hd_U 2
  have hd_ad : A ∣ 2 * (z.a * s.d - z.d * s.a) := by
    have hd_V : A ∣ z.a * s.d - z.d * s.a := by
      refine hcancel3 _ (fun h3 => ?_) h3V
      obtain ⟨hza, _, _, hzd⟩ := h3z h3
      exact dvd_sub (dvd_mul_of_dvd_left hza _) (dvd_mul_of_dvd_left hzd _)
    exact dvd_mul_of_dvd_right hd_V 2
  let u₁ := Int.gcdA s.a (Int.gcd s.b (Int.gcd s.c s.d))
  let t₁ := Int.gcdB s.a (Int.gcd s.b (Int.gcd s.c s.d))
  have hut₁ : (Int.gcd s.a (Int.gcd s.b (Int.gcd s.c s.d)) : ℤ) =
      s.a * u₁ + (Int.gcd s.b (Int.gcd s.c s.d) : ℤ) * t₁ := Int.gcd_eq_gcd_ab _ _
  let u₂ := Int.gcdA s.b (Int.gcd s.c s.d)
  let t₂ := Int.gcdB s.b (Int.gcd s.c s.d)
  have hut₂ : (Int.gcd s.b (Int.gcd s.c s.d) : ℤ) =
      s.b * u₂ + (Int.gcd s.c s.d : ℤ) * t₂ := Int.gcd_eq_gcd_ab _ _
  let u₃ := Int.gcdA s.c s.d
  let u₄ := Int.gcdB s.c s.d
  have hut₃ : (Int.gcd s.c s.d : ℤ) = s.c * u₃ + s.d * u₄ := Int.gcd_eq_gcd_ab _ _
  have hut₁' : (1 : ℤ) = s.a * u₁ + (Int.gcd s.b (Int.gcd s.c s.d) : ℤ) * t₁ := by
    rw [hs_prim, Nat.cast_one] at hut₁; exact hut₁
  have hbez_s : u₁ * s.a + t₁ * u₂ * s.b + t₁ * t₂ * u₃ * s.c + t₁ * t₂ * u₄ * s.d = 1 := by
    calc u₁ * s.a + t₁ * u₂ * s.b + t₁ * t₂ * u₃ * s.c + t₁ * t₂ * u₄ * s.d
        = s.a * u₁ + t₁ * (s.b * u₂ + t₂ * (s.c * u₃ + s.d * u₄)) := by ring
      _ = s.a * u₁ + t₁ * (s.b * u₂ + (Int.gcd s.c s.d : ℤ) * t₂) := by rw [← hut₃]; ring
      _ = s.a * u₁ + (Int.gcd s.b (Int.gcd s.c s.d) : ℤ) * t₁ := by rw [← hut₂]; ring
      _ = 1 := hut₁'.symm
  let c₁ := u₁; let c₂ := t₁ * u₂; let c₃ := t₁ * t₂ * u₃; let c₄ := t₁ * t₂ * u₄
  let b_raw : ℤ := -(c₁ * z.a + c₂ * z.b + c₃ * z.c + c₄ * z.d)
  have hdiv_odd : ∀ M : ℤ, IsCoprime (2 : ℤ) M → M ∣ A →
      CoordDvd M ((b_raw : EisensteinQuaternion) * s + z) := by
    intro M hcop2 hMA
    have hab : M ∣ z.a * s.b - z.b * s.a := hMA.trans hd_ab
    have hac : M ∣ z.a * s.c - z.c * s.a := hcop2.symm.dvd_of_dvd_mul_left (hMA.trans hd_ac)
    have had : M ∣ z.a * s.d - z.d * s.a := hcop2.symm.dvd_of_dvd_mul_left (hMA.trans hd_ad)
    have hbc : M ∣ z.b * s.c - z.c * s.b := hMA.trans hd_bc
    have hbd : M ∣ z.d * s.b - z.b * s.d := hcop2.symm.dvd_of_dvd_mul_left (hMA.trans hd_bd)
    have hcd : M ∣ z.c * s.d - z.d * s.c := hMA.trans hd_cd
    refine ⟨?_, ?_, ?_, ?_⟩
    · have heq : ((b_raw : EisensteinQuaternion) * s + z).a =
          c₂ * (z.a * s.b - z.b * s.a) + c₃ * (z.a * s.c - z.c * s.a) +
            c₄ * (z.a * s.d - z.d * s.a) := by
        simp only [b_raw, c₁, c₂, c₃, c₄, a_add, a_mul, a_intCast, b_intCast, c_intCast, d_intCast,
          zero_mul, sub_zero, add_zero]
        linear_combination -z.a * hbez_s
      rw [heq]; exact dvd_add (dvd_add (dvd_mul_of_dvd_right hab _) (dvd_mul_of_dvd_right hac _))
        (dvd_mul_of_dvd_right had _)
    · have heq : ((b_raw : EisensteinQuaternion) * s + z).b =
          -c₁ * (z.a * s.b - z.b * s.a) + c₃ * (z.b * s.c - z.c * s.b) -
            c₄ * (z.d * s.b - z.b * s.d) := by
        simp only [b_raw, c₁, c₂, c₃, c₄, b_add, b_mul, a_intCast, b_intCast, c_intCast, d_intCast,
          zero_mul, sub_zero, add_zero]
        linear_combination -z.b * hbez_s
      rw [heq]; exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hab _) (dvd_mul_of_dvd_right hbc _))
        (dvd_mul_of_dvd_right hbd _)
    · have heq : ((b_raw : EisensteinQuaternion) * s + z).c =
          -c₁ * (z.a * s.c - z.c * s.a) - c₂ * (z.b * s.c - z.c * s.b) +
            c₄ * (z.c * s.d - z.d * s.c) := by
        simp only [b_raw, c₁, c₂, c₃, c₄, c_add, c_mul, a_intCast, b_intCast, c_intCast, d_intCast,
          zero_mul, sub_zero, add_zero]
        linear_combination -z.c * hbez_s
      rw [heq]; exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hac _) (dvd_mul_of_dvd_right hbc _))
        (dvd_mul_of_dvd_right hcd _)
    · have heq : ((b_raw : EisensteinQuaternion) * s + z).d =
          -c₁ * (z.a * s.d - z.d * s.a) + c₂ * (z.d * s.b - z.b * s.d) -
            c₃ * (z.c * s.d - z.d * s.c) := by
        simp only [b_raw, c₁, c₂, c₃, c₄, d_add, d_mul, a_intCast, b_intCast, c_intCast, d_intCast,
          zero_mul, sub_zero, add_zero]
        linear_combination -z.d * hbez_s
      rw [heq]; exact dvd_sub (dvd_add (dvd_mul_of_dvd_right had _) (dvd_mul_of_dvd_right hbd _))
        (dvd_mul_of_dvd_right hcd _)
  clear hut₁ hut₂ hut₃ hut₁' hbez_s
  by_cases hA_even : A % 2 = 0
  · have h2A : (2 : ℤ) ∣ A := Int.dvd_of_emod_eq_zero hA_even
    obtain ⟨hn4A, b₂, hb₂⟩ := exists_venkov_shift_dvd_two hn hπ_comm hs_prim hs_im h2A
    obtain ⟨A₀, hA₀⟩ := h2A
    have hA₀_odd : A₀ % 2 = 1 := by
      by_contra hnot1
      have h2A₀ : (2 : ℤ) ∣ A₀ := Int.dvd_of_emod_eq_zero (by omega)
      obtain ⟨k4, hk4⟩ := h2A₀
      exact hn4A ⟨k4, by linarith⟩
    have hcop2 : IsCoprime (2 : ℤ) A₀ := int_isCoprime_two_of_emod_eq_one hA₀_odd
    have hodd_part := hdiv_odd A₀ hcop2 ⟨2, by linarith⟩
    let b₀ : ℤ := b_raw + A₀ * ((b₂ - b_raw) % 2)
    have hb₀_odd : CoordDvd A₀ ((b₀ : EisensteinQuaternion) * s + z) := by
      have heq : (b₀ : EisensteinQuaternion) * s + z =
          ((b_raw : EisensteinQuaternion) * s + z) +
            (A₀ : EisensteinQuaternion) *
              ((((b₂ - b_raw) % 2 : ℤ) : EisensteinQuaternion) * s) := by
        simp only [b₀, Int.cast_add, Int.cast_mul]; noncomm_ring
      rw [heq]
      refine ⟨hodd_part.1.add ⟨((((b₂ - b_raw) % 2 : ℤ) : EisensteinQuaternion) * s).a, ?_⟩,
        hodd_part.2.1.add ⟨((((b₂ - b_raw) % 2 : ℤ) : EisensteinQuaternion) * s).b, ?_⟩,
        hodd_part.2.2.1.add ⟨((((b₂ - b_raw) % 2 : ℤ) : EisensteinQuaternion) * s).c, ?_⟩,
        hodd_part.2.2.2.add ⟨((((b₂ - b_raw) % 2 : ℤ) : EisensteinQuaternion) * s).d, ?_⟩⟩ <;>
        simp only [a_mul, b_mul, c_mul, d_mul, a_intCast, b_intCast, c_intCast, d_intCast,
          zero_mul, sub_zero, add_zero]
    have hb₀_two : CoordDvd 2 ((b₀ : EisensteinQuaternion) * s + z) := by
      have h2diff : (2 : ℤ) ∣ b₀ - b₂ := by
        have hmod : (b₀ - b₂) % 2 = 0 := by
          have h1 : A₀ ≡ 1 [ZMOD 2] := hA₀_odd
          have h2 : (b₂ - b_raw) % 2 ≡ b₂ - b_raw [ZMOD 2] := Int.mod_modEq _ 2
          have h3 : A₀ * ((b₂ - b_raw) % 2) ≡ 1 * (b₂ - b_raw) [ZMOD 2] := h1.mul h2
          have h4 := ((Int.ModEq.refl b_raw).add h3).sub (Int.ModEq.refl b₂)
          change (b_raw + A₀ * ((b₂ - b_raw) % 2) - b₂) % 2 = (0 : ℤ) % 2
          rw [h4]; ring_nf; simp
        exact Int.dvd_of_emod_eq_zero hmod
      obtain ⟨k2, hk2⟩ := h2diff
      have heq : (b₀ : EisensteinQuaternion) * s + z =
          ((b₂ : EisensteinQuaternion) * s + z) +
            ((2 : ℤ) : EisensteinQuaternion) * ((k2 : EisensteinQuaternion) * s) := by
        have hb0_e : b₀ = b₂ + 2 * k2 := by linarith
        rw [hb0_e, Int.cast_add, Int.cast_mul]; noncomm_ring
      rw [heq]
      refine ⟨hb₂.1.add ⟨((k2 : EisensteinQuaternion) * s).a, ?_⟩,
        hb₂.2.1.add ⟨((k2 : EisensteinQuaternion) * s).b, ?_⟩,
        hb₂.2.2.1.add ⟨((k2 : EisensteinQuaternion) * s).c, ?_⟩,
        hb₂.2.2.2.add ⟨((k2 : EisensteinQuaternion) * s).d, ?_⟩⟩ <;>
        simp only [a_mul, b_mul, c_mul, d_mul, a_intCast, b_intCast, c_intCast, d_intCast,
          zero_mul, sub_zero, add_zero]
    refine ⟨b₀, ?_, ?_, ?_, ?_⟩ <;>
      change A ∣ _ <;> rw [hA₀] <;>
      first | exact hcop2.mul_dvd hb₀_two.1 hb₀_odd.1
            | exact hcop2.mul_dvd hb₀_two.2.1 hb₀_odd.2.1
            | exact hcop2.mul_dvd hb₀_two.2.2.1 hb₀_odd.2.2.1
            | exact hcop2.mul_dvd hb₀_two.2.2.2 hb₀_odd.2.2.2
  · have hA_odd : A % 2 = 1 := by omega
    exact ⟨b_raw, hdiv_odd A (int_isCoprime_two_of_emod_eq_one hA_odd) (dvd_refl A)⟩

private lemma exists_venkovAct_eq {n : ℕ} [NeZero (12 * n)]
    [Fact ((-((12 * n : ℕ) : ℤ)) % 4 = 0 ∨ (-((12 * n : ℕ) : ℤ)) % 4 = 1)]
    (hsf : Squarefree n) (hn : n % 12 = 2) (x₁ x₂ : ConjOrbit (3 * n)) :
    ∃ q : TauCeti.BinaryQuadraticForm.PosDefProperClass (12 * n),
      venkovAct q x₁ = x₂ := by
  have hn12 : (-((12 * n : ℕ) : ℤ)) % 4 = 0 ∨ (-((12 * n : ℕ) : ℤ)) % 4 = 1 := Fact.out
  induction x₁ using Quotient.inductionOn with | h v₁ => ?_
  induction x₂ using Quotient.inductionOn with | h v₂ => ?_
  have hv₁b : v₁.1.b = 2 * v₁.1.a := by have := congrArg a v₁.2.2; simp at this; omega
  let q₀ : EisensteinQuaternion :=
    if v₂.1 + v₁.1 ≠ 0 then v₂.1 + v₁.1
    else ⟨2 * v₁.1.c - v₁.1.d, 2 * (2 * v₁.1.c - v₁.1.d), -6 * v₁.1.a, 0⟩
  have hq₀_ne : q₀ ≠ 0 := by
    dsimp only [q₀]; split_ifs with hne0
    · exact hne0
    · intro h0
      have hd2c : v₁.1.d = 2 * v₁.1.c := by have := congrArg a h0; simp at this; omega
      have ha0 : v₁.1.a = 0 := by have := congrArg c h0; simp at this; omega
      have hvn := mem_normShell_iff.mp v₁.2.1
      rw [normSq_def, hv₁b, ha0, hd2c] at hvn
      push_cast at hvn
      have hc_sq : v₁.1.c ^ 2 = (n : ℤ) := by linarith
      have hc4 : v₁.1.c ^ 2 % 4 = 0 ∨ v₁.1.c ^ 2 % 4 = 1 := by
        rw [sq, Int.mul_emod]
        have := Int.emod_nonneg v₁.1.c (by decide : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos v₁.1.c (by decide : (0 : ℤ) < 4)
        interval_cases v₁.1.c % 4 <;> decide
      omega
  have hq₀_comm : q₀ * v₁.1 = v₂.1 * q₀ := by
    dsimp only [q₀]; split_ifs with hne0
    · have hv₁_sq : v₁.1 * v₁.1 = -((3 * (n : ℤ) : ℤ) : EisensteinQuaternion) := by
        have h := star_mul_self v₁.1
        rw [v₁.2.2, mem_normShell_iff.mp v₁.2.1, neg_mul] at h
        simpa [neg_neg] using congrArg Neg.neg h
      have hv₂_sq : v₂.1 * v₂.1 = -((3 * (n : ℤ) : ℤ) : EisensteinQuaternion) := by
        have h := star_mul_self v₂.1
        rw [v₂.2.2, mem_normShell_iff.mp v₂.2.1, neg_mul] at h
        simpa [neg_neg] using congrArg Neg.neg h
      rw [add_mul, mul_add, hv₁_sq, hv₂_sq, add_comm]
    · push Not at hne0
      have hv₂_eq : v₂.1 = -v₁.1 := eq_neg_of_add_eq_zero_left hne0
      rw [hv₂_eq]; ext <;> simp [hv₁b] <;> ring
  let g_nat : ℕ := Int.gcd q₀.a (Int.gcd q₀.b (Int.gcd q₀.c q₀.d))
  let g : ℤ := (g_nat : ℤ)
  have hg_nat_pos : 0 < g_nat := by
    refine Nat.pos_of_ne_zero fun h0 ↦ hq₀_ne ?_
    dsimp only [g_nat] at h0
    simp only [Int.gcd_eq_zero_iff, Int.natCast_eq_zero] at h0
    ext <;> simp [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]
  have hg_pos : 0 < g := Int.natCast_pos.mpr hg_nat_pos
  obtain ⟨π, hq₀_eq⟩ := coordDvd_iff_exists_mul.mp
    ⟨Int.gcd_dvd_left _ _,
     (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _),
     (Int.gcd_dvd_right _ _).trans ((Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)),
     (Int.gcd_dvd_right _ _).trans ((Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _))⟩
  have hq₀_eq' : q₀ = (g : EisensteinQuaternion) * π := hq₀_eq
  have hπ_comm : π * v₁.1 = v₂.1 * π := by
    apply intCast_left_cancel'' hg_pos.ne'
    calc (g : EisensteinQuaternion) * (π * v₁.1) = q₀ * v₁.1 := by rw [← mul_assoc, ← hq₀_eq']
      _ = (g : EisensteinQuaternion) * (v₂.1 * π) := by
            rw [hq₀_comm, hq₀_eq', ← mul_assoc, ← intCast_mul_comm g v₂.1, mul_assoc]
  have hπ_ne : π ≠ 0 := fun h0 ↦ hq₀_ne (by rw [hq₀_eq', h0, mul_zero])
  let s : EisensteinQuaternion := star π
  have hs_ne : s ≠ 0 := fun h0 ↦ hπ_ne (star_injective (by simpa [s] using h0))
  have hs_prim : Int.gcd s.a (Int.gcd s.b (Int.gcd s.c s.d)) = 1 := by
    let g₁_nat : ℕ := Int.gcd s.a (Int.gcd s.b (Int.gcd s.c s.d))
    let g₁ : ℤ := (g₁_nat : ℤ)
    obtain ⟨s', hs'⟩ := coordDvd_iff_exists_mul.mp
      ⟨Int.gcd_dvd_left _ _,
       (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _),
       (Int.gcd_dvd_right _ _).trans ((Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)),
       (Int.gcd_dvd_right _ _).trans ((Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _))⟩
    have hs'' : s = (g₁ : EisensteinQuaternion) * s' := hs'
    have hq₀' : q₀ = ((g * g₁ : ℤ) : EisensteinQuaternion) * star s' := by
      calc q₀ = (g : EisensteinQuaternion) * star s := by rw [hq₀_eq']; simp [s]
        _ = ((g * g₁ : ℤ) : EisensteinQuaternion) * star s' := by
              rw [hs'', star_mul, star_intCast'', ← intCast_mul_comm g₁, ← mul_assoc]
              push_cast; rfl
    have hdvd_a : g_nat * g₁_nat ∣ q₀.a.natAbs := by
      refine Int.ofNat_dvd_left.mp ⟨(star s').a, ?_⟩
      rw [Nat.cast_mul, hq₀']
      simp only [a_mul, a_intCast, b_intCast, c_intCast, d_intCast,
        zero_mul, sub_zero, add_zero]
      dsimp only [g, g₁]
    have hdvd_b : g_nat * g₁_nat ∣ q₀.b.natAbs := by
      refine Int.ofNat_dvd_left.mp ⟨(star s').b, ?_⟩
      rw [Nat.cast_mul, hq₀']
      simp only [b_mul, a_intCast, b_intCast, c_intCast, d_intCast,
        zero_mul, sub_zero, add_zero]
      dsimp only [g, g₁]
    have hdvd_c : g_nat * g₁_nat ∣ q₀.c.natAbs := by
      refine Int.ofNat_dvd_left.mp ⟨(star s').c, ?_⟩
      rw [Nat.cast_mul, hq₀']
      simp only [c_mul, a_intCast, b_intCast, c_intCast, d_intCast,
        zero_mul, sub_zero, add_zero]
      dsimp only [g, g₁]
    have hdvd_d : g_nat * g₁_nat ∣ q₀.d.natAbs := by
      refine Int.ofNat_dvd_left.mp ⟨(star s').d, ?_⟩
      rw [Nat.cast_mul, hq₀']
      simp only [d_mul, a_intCast, b_intCast, c_intCast, d_intCast,
        zero_mul, sub_zero, add_zero]
      dsimp only [g, g₁]
    have hdiv_nat : g_nat * g₁_nat ∣ g_nat := by
      dsimp only [g_nat]
      rw [Int.gcd_def, Int.gcd_def, Int.gcd_def,
        Int.natAbs_natCast, Int.natAbs_natCast]
      exact Nat.dvd_gcd hdvd_a (Nat.dvd_gcd hdvd_b (Nat.dvd_gcd hdvd_c hdvd_d))
    obtain ⟨m, hm⟩ := hdiv_nat
    have hm1 : g₁_nat * m = 1 :=
      Nat.eq_of_mul_eq_mul_left hg_nat_pos (by linarith)
    exact Nat.eq_one_of_mul_eq_one_right hm1
  have hq₀_im : q₀.b = 2 * q₀.a := by
    have hv₂b : v₂.1.b = 2 * v₂.1.a := by have := congrArg a v₂.2.2; simp at this; omega
    dsimp only [q₀]; split_ifs
    · simp only [b_add, a_add]; omega
    · rfl
  have hπ_im : π.b = 2 * π.a := by
    apply mul_left_cancel₀ hg_pos.ne'
    have hqb := congrArg b hq₀_eq'
    have hqa := congrArg a hq₀_eq'
    simp only [b_mul, a_mul, a_intCast, b_intCast, c_intCast, d_intCast,
      zero_mul, sub_zero, add_zero] at hqb hqa
    linarith
  have hs_im : (star π).b = 2 * (star π).a := by
    simp only [a_star, b_star]; omega
  obtain ⟨b₀, hw_dvd⟩ := exists_venkov_shift_dvd hn hπ_comm hs_prim hs_im
  let s : EisensteinQuaternion := star π
  have hs_ne : s ≠ 0 := fun h0 ↦ hπ_ne (star_injective (by simpa [s] using h0))
  let A : ℤ := s.normSq
  have hA_pos : 0 < A := normSq_pos_iff.mpr hs_ne
  have hπ_norm : π.normSq = A := (normSq_star π).symm
  let z : EisensteinQuaternion := v₁.1 * s
  have hsz : star s * z = (A : EisensteinQuaternion) * v₂.1 := by
    calc star s * z = (π * v₁.1) * star π := by simp only [s, z, star_star, mul_assoc]
      _ = (A : EisensteinQuaternion) * v₂.1 := by
            rw [hπ_comm, mul_assoc, mul_star_self, hπ_norm, intCast_mul_comm]
  obtain ⟨w, hw_eq⟩ := coordDvd_iff_exists_mul.mp hw_dvd
  have hnorm_b₀ : b₀ ^ 2 + 3 * (n : ℤ) = A * w.normSq := by
    apply mul_left_cancel₀ hA_pos.ne'
    have h1 := congrArg normSq hw_eq
    have h2 : ((b₀ : EisensteinQuaternion) * s + z).normSq = (b₀ ^ 2 + 3 * (n : ℤ)) * A := by
      have heq : (b₀ : EisensteinQuaternion) * s + z =
          ((b₀ : EisensteinQuaternion) + v₁.1) * s := by simp only [z, add_mul]
      rw [heq, normSq_mul, add_pureIm_normSq b₀ v₁.2.2, mem_normShell_iff.mp v₁.2.1]
      push_cast; ring
    rw [normSq_mul, normSq_intCast, h2] at h1
    linarith
  let f₀ : TauCeti.BinaryQuadraticForm ℤ := ⟨A, 2 * b₀, w.normSq⟩
  have hf₀_disc : f₀.discrim = -((12 * n : ℕ) : ℤ) := by
    rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim]
    dsimp only [f₀]
    push_cast
    linarith
  have hf₀_prim : f₀.IsPrimitive := by
    rw [TauCeti.BinaryQuadraticForm.isPrimitive_iff, TauCeti.BinaryQuadraticForm.content_def]
    dsimp only [f₀]
    let g' : ℤ := (Int.gcd A (Int.gcd (2 * b₀) w.normSq) : ℤ)
    have hga : g' ∣ A := Int.gcd_dvd_left _ _
    have hgb : g' ∣ 2 * b₀ := (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
    have hgc : g' ∣ w.normSq := (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)
    have hcop2 : IsCoprime (2 : ℤ) g' := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      by_contra hne2
      have h2dvd : (2 : ℤ) ∣ g' := by
        have hdvd2 : (Int.gcd 2 g' : ℤ) ∣ 2 := Int.gcd_dvd_left 2 g'
        have hle : (Int.gcd 2 g' : ℤ) ≤ 2 := Int.le_of_dvd (by decide) hdvd2
        have hne0 : (Int.gcd 2 g' : ℤ) ≠ 0 := by
          intro h0; rw [h0] at hdvd2; exact absurd hdvd2 (by decide)
        have : (Int.gcd 2 g' : ℤ) = 2 := by omega
        rw [← this]; exact Int.gcd_dvd_right _ _
      obtain ⟨k₁, hk₁⟩ := h2dvd.trans hga
      obtain ⟨k₂, hk₂⟩ := h2dvd.trans hgc
      have hmod4 : (b₀ ^ 2 + 3 * (n : ℤ)) % 4 = 0 := by
        rw [hnorm_b₀, hk₁, hk₂]
        have : (2 * k₁) * (2 * k₂) = 4 * (k₁ * k₂) := by ring
        omega
      have hb4 : b₀ ^ 2 % 4 = 0 ∨ b₀ ^ 2 % 4 = 1 := by
        rw [sq, Int.mul_emod]
        have := Int.emod_nonneg b₀ (by decide : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos b₀ (by decide : (0 : ℤ) < 4)
        interval_cases b₀ % 4 <;> decide
      omega
    have hgb' : g' ∣ b₀ := hcop2.symm.dvd_of_dvd_mul_left hgb
    have hsq3 : g' ^ 2 ∣ ((3 * n : ℕ) : ℤ) := by
      have h1' : g' ^ 2 ∣ A * w.normSq := by rw [sq]; exact mul_dvd_mul hga hgc
      have h2' : g' ^ 2 ∣ b₀ ^ 2 := pow_dvd_pow_of_dvd hgb' 2
      have : ((3 * n : ℕ) : ℤ) = A * w.normSq - b₀ ^ 2 := by push_cast; linarith
      rw [this]; exact dvd_sub h1' h2'
    have hunit := isUnit_of_sq_dvd_three_mul hsf hn hsq3
    have hg'_nn : 0 ≤ g' := Int.natCast_nonneg _
    rw [Int.isUnit_iff] at hunit
    have : (Int.gcd A (Int.gcd (2 * b₀) w.normSq) : ℤ) = (1 : ℕ) := by
      change g' = 1; omega
    exact Int.ofNat.inj this
  let f : VenkovFormSet n :=
    ⟨f₀, (TauCeti.BinaryQuadraticForm.mem_posDef_inf_primitiveForms (12 * n)).mpr
      ⟨hf₀_disc, hA_pos, hf₀_prim⟩⟩
  have hb_div : f.1.b / 2 = b₀ := by dsimp only [f, f₀]; omega
  have hwπ : ((f.1.b / 2 : ℤ) : EisensteinQuaternion) + v₁.1 = w * π := by
    rw [hb_div]
    have hmul : (((b₀ : EisensteinQuaternion) + v₁.1) * s) = (w * π) * s := by
      calc ((b₀ : EisensteinQuaternion) + v₁.1) * s
          = (b₀ : EisensteinQuaternion) * s + z := by simp only [z, add_mul]
        _ = (A : EisensteinQuaternion) * w := hw_eq
        _ = w * (star s * s) := by rw [star_mul_self, intCast_mul_comm]
        _ = (w * π) * s := by simp only [s, star_star, mul_assoc]
    have hmul' : ((b₀ : EisensteinQuaternion) + v₁.1) * (A : EisensteinQuaternion) =
        (w * π) * (A : EisensteinQuaternion) := by
      calc ((b₀ : EisensteinQuaternion) + v₁.1) * (A : EisensteinQuaternion)
          = (((b₀ : EisensteinQuaternion) + v₁.1) * s) * star s := by
              rw [mul_assoc, mul_star_self]
        _ = ((w * π) * s) * star s := by rw [hmul]
        _ = (w * π) * (A : EisensteinQuaternion) := by rw [mul_assoc, mul_star_self]
    rw [← intCast_mul_comm A, ← intCast_mul_comm A] at hmul'
    exact intCast_left_cancel'' hA_pos.ne' hmul'
  have hπw : π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion) = v₂.1 := by
    rw [hb_div]
    apply intCast_left_cancel'' hA_pos.ne'
    calc (A : EisensteinQuaternion) * (π * w - (b₀ : EisensteinQuaternion))
        = π * ((A : EisensteinQuaternion) * w) -
            (A : EisensteinQuaternion) * (b₀ : EisensteinQuaternion) := by
            rw [mul_sub, ← mul_assoc, intCast_mul_comm A π, mul_assoc]
      _ = π * ((b₀ : EisensteinQuaternion) * s + z) -
            (A : EisensteinQuaternion) * (b₀ : EisensteinQuaternion) := by rw [← hw_eq]
      _ = (b₀ : EisensteinQuaternion) * (star s * s) + (π * v₁.1) * s -
            (A : EisensteinQuaternion) * (b₀ : EisensteinQuaternion) := by
            simp only [z, s, star_star, mul_add, ← mul_assoc, intCast_mul_comm b₀ π]
      _ = (v₂.1 * π) * star π := by
            rw [star_mul_self, intCast_mul_comm A b₀, add_sub_cancel_left, hπ_comm]
      _ = (A : EisensteinQuaternion) * v₂.1 := by
            rw [mul_assoc, mul_star_self, hπ_norm, intCast_mul_comm]
  refine ⟨Quotient.mk _ f, ?_⟩
  rw [venkovAct_mk, Quotient.eq]
  have hv₂' : π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion) ∈ normShell (3 * n) ∧
      star (π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) =
        -(π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) := by
    rw [hπw]; exact v₂.2
  have hrel := venkovRaw_spec f v₁ hwπ hπ_norm hv₂'
  have hsub : (⟨π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion), hv₂'⟩ :
      PureImCarrier (3 * n)) = v₂ := Subtype.ext hπw
  rwa [hsub] at hrel

/-- For squarefree `n` with `n % 12 = 2`, the proper class group `PosDefProperClass (12 * n)` is
in bijection with the unit-conjugation orbits `ConjOrbit (3 * n)`. -/
theorem exists_posDefProperClass_equiv_conjOrbit {n : ℕ} [NeZero (12 * n)] (hsf : Squarefree n)
    (hn : n % 12 = 2) (hne_orb : Nonempty (ConjOrbit (3 * n))) :
    Nonempty (TauCeti.BinaryQuadraticForm.PosDefProperClass (12 * n) ≃ ConjOrbit (3 * n)) := by
  have hn12 : (-((12 * n : ℕ) : ℤ)) % 4 = 0 ∨ (-((12 * n : ℕ) : ℤ)) % 4 = 1 := Or.inl (by omega)
  let _ : Fact ((-((12 * n : ℕ) : ℤ)) % 4 = 0 ∨ (-((12 * n : ℕ) : ℤ)) % 4 = 1) := ⟨hn12⟩
  obtain ⟨x₀⟩ := hne_orb
  refine ⟨Equiv.ofBijective (fun q ↦ venkovAct q x₀) ⟨?_, ?_⟩⟩
  · intro q₁ q₂ heq
    change venkovAct q₁ x₀ = venkovAct q₂ x₀ at heq
    have hfix : venkovAct (q₁⁻¹ * q₂) x₀ = x₀ := by
      calc venkovAct (q₁⁻¹ * q₂) x₀ = venkovAct q₁⁻¹ (venkovAct q₂ x₀) :=
            venkovAct_mul hsf hn q₁⁻¹ q₂ x₀
        _ = venkovAct q₁⁻¹ (venkovAct q₁ x₀) := by rw [heq]
        _ = venkovAct (q₁⁻¹ * q₁) x₀ := (venkovAct_mul hsf hn q₁⁻¹ q₁ x₀).symm
        _ = x₀ := by
              rw [inv_mul_cancel, TauCeti.BinaryQuadraticForm.one_posDefProperClass_eq]
              induction x₀ using Quotient.inductionOn with | h v => ?_
              rw [venkovAct_mk, Quotient.eq]
              let f₁ : VenkovFormSet n :=
                ⟨TauCeti.BinaryQuadraticForm.principalForm (-((12 * n : ℕ) : ℤ)),
                 TauCeti.BinaryQuadraticForm.principalForm_mem_posDef_inf_primitiveForms
                   (12 * n) Fact.out⟩
              have hb0 : f₁.1.b / 2 = 0 := by
                simp only [f₁, TauCeti.BinaryQuadraticForm.principalForm_b]; omega
              have ha1 : f₁.1.a = 1 := by
                simp only [f₁, TauCeti.BinaryQuadraticForm.principalForm_a]
              have hv_eq : ((f₁.1.b / 2 : ℤ) : EisensteinQuaternion) + v.1 = v.1 * 1 := by
                rw [hb0]; simp
              have hrel := venkovRaw_spec f₁ v hv_eq (by simp [ha1])
                (by rw [hb0]; simpa using v.2)
              have hsub : (⟨1 * v.1 - ((f₁.1.b / 2 : ℤ) : EisensteinQuaternion),
                  by rw [hb0]; simpa using v.2⟩ : PureImCarrier (3 * n)) = v := by
                apply Subtype.ext; dsimp only; rw [hb0]; simp
              rwa [hsub] at hrel
    have h1 := venkovAct_eq_self_imp_one hsf hn (q₁⁻¹ * q₂) x₀ hfix
    exact inv_mul_eq_one.mp h1
  · intro x
    exact exists_venkovAct_eq hsf hn x₀ x

end Papers.arxiv_2110_12682
