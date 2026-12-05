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

public import PaperLib.NumberTheory.QuadraticForm.MaximalQuaternionOrder.Eisenstein
public import TauCeti.NumberTheory.BinaryQuadraticForm.PrimitiveReduced

import Mathlib.Data.Nat.Squarefree

/-!
# Venkov Action of Binary Quadratic Forms on Pure Imaginary Eisenstein Shells

This internal module defines the conjugation orbit equivalence `ConjOrbit m` on pure imaginary
Eisenstein quaternion shells `PureImCarrier m` and constructs Venkov's well-defined action
`venkovAct : PosDefProperClass (12 * n) → ConjOrbit (3 * n) → ConjOrbit (3 * n)`.
-/

@[expose] public section

namespace Papers.arxiv_2110_12682

open EisensteinQuaternion
open scoped MatrixGroups Quaternion

/-- Pure imaginary shell `{v ∈ normShell m | star v = -v}` (matching `pureImShell`). -/
abbrev PureImCarrier (m : ℕ) :=
  {v : EisensteinQuaternion // v ∈ normShell m ∧ star v = -v}

noncomputable instance instFintypePureImCarrier (m : ℕ) : Fintype (PureImCarrier m) :=
  Fintype.ofEquiv
    {v : EisensteinQuaternion // v ∈ (normShell m).filter fun v ↦ star v = -v}
    ⟨fun v ↦ ⟨v.1, Finset.mem_filter.mp v.2⟩,
     fun v ↦ ⟨v.1, Finset.mem_filter.mpr v.2⟩,
     fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Primitive positive definite integral binary quadratic forms of discriminant `-12 * n`. -/
abbrev VenkovFormSet (n : ℕ) [NeZero (12 * n)] :=
  ↥(TauCeti.BinaryQuadraticForm.posDef (12 * n) ⊓
    TauCeti.BinaryQuadraticForm.primitiveForms (-((12 * n : ℕ) : ℤ)))

private lemma star_intCast' (m : ℤ) : star (m : EisensteinQuaternion) = m := by
  ext <;> simp

private lemma intCast_left_cancel' {m : ℤ} (hm : m ≠ 0) {x y : EisensteinQuaternion}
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

/-- `3 * n` is squarefree when `n` is squarefree and `n % 12 = 2`. -/
theorem squarefree_three_mul {n : ℕ} (hsf : Squarefree n) (hn : n % 12 = 2) :
    Squarefree (3 * n) := by
  rw [Nat.squarefree_mul ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega))]
  exact ⟨Nat.prime_three.squarefree, hsf⟩

/-- Any integer whose square divides `3 * n` (`n` squarefree, `n % 12 = 2`) is a unit. -/
theorem isUnit_of_sq_dvd_three_mul {n : ℕ} (hsf : Squarefree n) (hn : n % 12 = 2)
    {m : ℤ} (hm : m ^ 2 ∣ ((3 * n : ℕ) : ℤ)) : IsUnit m := by
  have hm_nat : m.natAbs * m.natAbs ∣ 3 * n := by
    rw [← Int.natCast_dvd_natCast]; push_cast
    simpa [sq, Int.natAbs_sq] using hm
  exact Int.isUnit_iff_natAbs_eq.mpr
    (Nat.isUnit_iff.mp (squarefree_three_mul hsf hn _ hm_nat))

/-- Every `v ∈ PureImCarrier (3 * n)` (`n` squarefree, `n % 12 = 2`) is primitive. -/
theorem pureIm_isPrimitive {n : ℕ} (hsf : Squarefree n) (hn : n % 12 = 2)
    {v : EisensteinQuaternion} (hv : v ∈ normShell (3 * n) ∧ star v = -v) :
    Int.gcd v.a (Int.gcd v.c v.d) = 1 := by
  obtain ⟨hv_norm, hv_star⟩ := hv
  rw [mem_normShell_iff] at hv_norm
  have hvb : v.b = 2 * v.a := by have := congrArg a hv_star; simp at this; omega
  let g : ℤ := (Int.gcd v.a (Int.gcd v.c v.d) : ℤ)
  have hga : g ∣ v.a := Int.gcd_dvd_left _ _
  have hgc : g ∣ v.c := (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
  have hgd : g ∣ v.d := (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)
  obtain ⟨q, hq⟩ := coordDvd_iff_exists_mul.mp
    ⟨hga, hvb ▸ dvd_mul_of_dvd_right hga 2, hgc, hgd⟩
  rw [hq, normSq_mul, normSq_intCast] at hv_norm
  have hunit := isUnit_of_sq_dvd_three_mul hsf hn ⟨q.normSq, hv_norm.symm⟩
  have hg_nn : 0 ≤ g := Int.natCast_nonneg _
  rw [Int.isUnit_iff] at hunit
  have : g = 1 := by omega
  exact Nat.cast_eq_one.mp this

private lemma unit_conj_mem_pureIm {m : ℕ} {u v : EisensteinQuaternion}
    (hu : u ∈ normShell 1) (hv : v ∈ normShell m ∧ star v = -v) :
    u * v * star u ∈ normShell m ∧ star (u * v * star u) = -(u * v * star u) := by
  rw [mem_normShell_iff] at hu
  obtain ⟨hv_norm, hv_star⟩ := hv
  rw [mem_normShell_iff] at hv_norm ⊢
  refine ⟨?_, ?_⟩
  · rw [normSq_mul, normSq_mul, normSq_star, hu, hv_norm]; ring
  · simp [mul_assoc, hv_star]

/-- Unit-conjugation equivalence relation on `PureImCarrier m`. -/
def ConjRel (m : ℕ) (v₁ v₂ : PureImCarrier m) : Prop :=
  ∃ u ∈ normShell 1, u * v₁.1 * star u = v₂.1

/-- Decidability of unit-conjugation equivalence on `PureImCarrier m`. -/
instance instDecidableRelConjRel (m : ℕ) : DecidableRel (ConjRel m) :=
  fun _ _ ↦ Finset.decidableExistsAndFinset

/-- Setoid of unit-conjugation orbits on `PureImCarrier m`. -/
def conjSetoid (m : ℕ) : Setoid (PureImCarrier m) where
  r := ConjRel m
  iseqv :=
    { refl := fun v ↦ ⟨1, by simp, by simp⟩
      symm := by
        rintro v₁ v₂ ⟨u, hu, heq⟩
        have hu1 := mem_normShell_iff.mp hu
        refine ⟨star u, by rw [mem_normShell_iff, normSq_star, hu1], ?_⟩
        calc star u * v₂.1 * star (star u)
            = star u * (u * v₁.1 * star u) * star (star u) := by rw [← heq]
          _ = (star u * u) * v₁.1 * (star u * u) := by simp [mul_assoc]
          _ = v₁.1 := by rw [star_mul_self, hu1]; simp
      trans := by
        rintro v₁ v₂ v₃ ⟨u₁, hu₁, h12⟩ ⟨u₂, hu₂, h23⟩
        refine ⟨u₂ * u₁, ?_, ?_⟩
        · rw [mem_normShell_iff, normSq_mul, mem_normShell_iff.mp hu₁, mem_normShell_iff.mp hu₂]
          ring
        · calc (u₂ * u₁) * v₁.1 * star (u₂ * u₁)
              = u₂ * (u₁ * v₁.1 * star u₁) * star u₂ := by simp [mul_assoc]
            _ = v₃.1 := by rw [h12, h23] }

/-- Quotient of `PureImCarrier m` by `normShell 1`-conjugation. -/
abbrev ConjOrbit (m : ℕ) := Quotient (conjSetoid m)

noncomputable instance instFintypeConjOrbit (m : ℕ) : Fintype (ConjOrbit m) :=
  @Quotient.fintype _ _ (conjSetoid m) (instDecidableRelConjRel m)

private lemma three_dvd_of_sq_eq_three_mul {n : ℕ} (hn : n % 3 ≠ 0) {x y : ℤ}
    (hxy : y ^ 2 = 3 * (n : ℤ) * x ^ 2) : (3 : ℤ) ∣ x := by
  have hy_nonneg := Int.emod_nonneg y (by decide : (3 : ℤ) ≠ 0)
  have hy_lt := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 3)
  have hy3 : y % 3 = 0 := by
    have hmod : (y % 3) * (y % 3) % 3 = 0 := by
      rw [← Int.mul_emod, ← sq, hxy, mul_assoc]; omega
    interval_cases h : y % 3 <;> omega
  obtain ⟨k, rfl⟩ : (3 : ℤ) ∣ y := ⟨y / 3, by omega⟩
  have h1 : (n : ℤ) * x ^ 2 = 3 * k ^ 2 := by linarith
  have hx_nonneg := Int.emod_nonneg x (by decide : (3 : ℤ) ≠ 0)
  have hx_lt := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 3)
  have hx3 : x % 3 = 0 := by
    have hmod : ((x % 3) * (x % 3) * (n : ℤ)) % 3 = (3 * k ^ 2) % 3 := by
      have hL : ((x % 3) * (x % 3) * (n : ℤ)) % 3 = ((x * x % 3) * ((n : ℤ) % 3)) % 3 := by
        rw [Int.mul_emod ((x % 3) * (x % 3)) (n : ℤ) 3, ← Int.mul_emod x x 3]
      have hR : (x * x * (n : ℤ)) % 3 = ((x * x % 3) * ((n : ℤ) % 3)) % 3 :=
        Int.mul_emod (x * x) (n : ℤ) 3
      rw [hL, ← hR, ← sq, mul_comm (x ^ 2), h1]
    interval_cases h : x % 3 <;> omega
  exact ⟨x / 3, by omega⟩

private lemma normShell_one_cd_eq_zero_of_comm {n : ℕ} (hn : n % 12 = 2)
    {u v : EisensteinQuaternion} (hu_norm : normSq u = 1) (hv_norm : normSq v = (3 * n : ℕ))
    (hvb : v.b = 2 * v.a) (hub0 : u.b = 0) (hcd_cross : u.c * v.d = u.d * v.c)
    (huc : 2 * u.c * v.a = u.b * v.c) (hud : 2 * u.d * v.a = u.b * v.d) :
    u.c = 0 ∧ u.d = 0 := by
  by_contra hucd0
  rw [hub0] at huc hud
  have hucd_pos : 0 < u.c ^ 2 - u.c * u.d + u.d ^ 2 := by
    have h4cd := four_mul_normSq ⟨0, 0, u.c, u.d⟩
    simp only [normSq_def] at h4cd
    by_contra hle
    have : u.d = 0 := by nlinarith [sq_nonneg (2 * u.c - u.d), sq_nonneg u.d]
    have : u.c = 0 := by
      have : (2 * u.c - u.d) ^ 2 = 0 := by nlinarith [sq_nonneg (2 * u.c - u.d), sq_nonneg u.d]
      have : 2 * u.c - u.d = 0 := sq_eq_zero_iff.mp this
      omega
    exact hucd0 ⟨‹u.c = 0›, ‹u.d = 0›⟩
  have hua0 : u.a = 0 := by
    have h1 : u.a ^ 2 + u.c ^ 2 - u.c * u.d + u.d ^ 2 = 1 := by
      simpa [normSq_def, hub0] using hu_norm
    have : u.a ^ 2 = 0 := by nlinarith [sq_nonneg u.a]
    exact sq_eq_zero_iff.mp this
  have hucd1 : u.c ^ 2 - u.c * u.d + u.d ^ 2 = 1 := by
    simpa [normSq_def, hua0, hub0] using hu_norm
  have hva0 : v.a = 0 := by
    by_cases hc_ne : u.c = 0
    · have hd_ne : u.d ≠ 0 := fun hd0 ↦ hucd0 ⟨hc_ne, hd0⟩
      exact (mul_eq_zero.mp (by linarith : 2 * u.d * v.a = 0)).resolve_left (by omega)
    · exact (mul_eq_zero.mp (by linarith : 2 * u.c * v.a = 0)).resolve_left (by omega)
  have hv_cd : v.c ^ 2 - v.c * v.d + v.d ^ 2 = 3 * (n : ℤ) := by
    rw [normSq_def, hvb, hva0] at hv_norm; push_cast at hv_norm; linarith
  have hvc_sq : v.c ^ 2 = 3 * (n : ℤ) * u.c ^ 2 := by
    have : (u.c ^ 2 - u.c * u.d + u.d ^ 2) * v.c ^ 2 =
        u.c ^ 2 * (v.c ^ 2 - v.c * v.d + v.d ^ 2) := by
      linear_combination (u.c * v.c - u.c * v.d - u.d * v.c) * hcd_cross
    rw [hucd1, one_mul, hv_cd] at this; linarith
  have hvd_sq : v.d ^ 2 = 3 * (n : ℤ) * u.d ^ 2 := by
    have : (u.c ^ 2 - u.c * u.d + u.d ^ 2) * v.d ^ 2 =
        u.d ^ 2 * (v.c ^ 2 - v.c * v.d + v.d ^ 2) := by
      linear_combination (u.c * v.d + u.d * v.c - u.d * v.d) * hcd_cross
    rw [hucd1, one_mul, hv_cd] at this; linarith
  obtain ⟨kc, hkc⟩ := three_dvd_of_sq_eq_three_mul (by omega : n % 3 ≠ 0) hvc_sq
  obtain ⟨kd, hkd⟩ := three_dvd_of_sq_eq_three_mul (by omega : n % 3 ≠ 0) hvd_sq
  have hmul : ∃ m : ℤ, 9 * m = 1 :=
    ⟨kc ^ 2 - kc * kd + kd ^ 2, by rw [hkc, hkd] at hucd1; linear_combination hucd1⟩
  rcases hmul with ⟨m, hm⟩
  omega

/-- A unit `u ∈ normShell 1` commutes with `v ∈ PureImCarrier (3 * n)` (`n % 12 = 2`) if and only
if `u = ±1`. -/
theorem normShell_one_comm_pureIm_iff {n : ℕ} (hn : n % 12 = 2)
    {u v : EisensteinQuaternion} (hu : u ∈ normShell 1)
    (hv : v ∈ normShell (3 * n) ∧ star v = -v) :
    u * v = v * u ↔ u = 1 ∨ u = -1 := by
  refine ⟨fun hcomm ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  obtain ⟨hv_norm, hv_star⟩ := hv
  rw [mem_normShell_iff] at hv_norm
  have hu_norm := mem_normShell_iff.mp hu
  have hvb : v.b = 2 * v.a := by have := congrArg a hv_star; simp at this; omega
  have hcd_ne : v.c ≠ 0 ∨ v.d ≠ 0 := by
    by_contra h0; push Not at h0
    rw [normSq_def, hvb, h0.1, h0.2] at hv_norm
    push_cast at hv_norm
    have hsq : v.a ^ 2 = (n : ℤ) := by linarith
    have ha4 : v.a ^ 2 % 4 = 0 ∨ v.a ^ 2 % 4 = 1 := by
      rw [sq, Int.mul_emod]
      have := Int.emod_nonneg v.a (by decide : (4 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos v.a (by decide : (0 : ℤ) < 4)
      interval_cases v.a % 4 <;> decide
    omega
  have hb_eq := congrArg b hcomm
  have hc_eq := congrArg c hcomm
  have hd_eq := congrArg d hcomm
  simp only [b_mul, c_mul, d_mul, hvb] at hb_eq hc_eq hd_eq
  have hcd_cross : u.c * v.d = u.d * v.c := by linarith
  have huc : 2 * u.c * v.a = u.b * v.c := by linarith
  have hud : 2 * u.d * v.a = u.b * v.d := by linarith
  have h4u := four_mul_normSq u; rw [hu_norm] at h4u; push_cast at h4u
  have hub0 : u.b = 0 := by
    by_contra hub
    have hub2 : 1 ≤ u.b ^ 2 := sq_pos_of_ne_zero hub
    have hub_sq1 : u.b ^ 2 = 1 := by
      nlinarith [sq_nonneg (2 * u.a - u.b), sq_nonneg (2 * u.c - u.d), sq_nonneg u.d]
    have hub_pm : u.b = 1 ∨ u.b = -1 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hub_sq1.trans (one_pow 2).symm) with h | h <;> simp [h]
    have ha_odd_pos : 0 < (2 * u.a - u.b) ^ 2 :=
      sq_pos_of_ne_zero (by rcases hub_pm with h | h <;> omega)
    have ha_odd : (2 * u.a - u.b) ^ 2 ≥ 1 := ha_odd_pos
    have hcd0 : (2 * u.c - u.d) ^ 2 + 3 * u.d ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * u.c - u.d), sq_nonneg u.d]
    have hud0 : u.d = 0 := by nlinarith [sq_nonneg (2 * u.c - u.d), sq_nonneg u.d]
    have huc0 : u.c = 0 := by
      have : (2 * u.c - u.d) ^ 2 = 0 := by nlinarith [sq_nonneg u.d]
      have : 2 * u.c - u.d = 0 := sq_eq_zero_iff.mp this
      omega
    rw [huc0] at huc; rw [hud0] at hud
    rcases hcd_ne with hc0 | hd0
    · exact hc0 ((mul_eq_zero.mp (by linarith : u.b * v.c = 0)).resolve_left hub)
    · exact hd0 ((mul_eq_zero.mp (by linarith : u.b * v.d = 0)).resolve_left hub)
  have hucd0 : u.c = 0 ∧ u.d = 0 :=
    normShell_one_cd_eq_zero_of_comm hn hu_norm hv_norm hvb hub0 hcd_cross huc hud
  rw [hub0, hucd0.1, hucd0.2] at h4u
  have hua : u.a = 1 ∨ u.a = -1 := by
    have hsq1 : u.a ^ 2 = 1 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with h | h <;> simp [h]
  rcases hua with ha1 | ha1
  · left; ext <;> simp [ha1, hub0, hucd0.1, hucd0.2]
  · right; ext <;> simp [ha1, hub0, hucd0.1, hucd0.2]

private lemma card_conjRel_fiber {n : ℕ} (hn : n % 12 = 2) (x : PureImCarrier (3 * n)) :
    (Finset.univ.filter (ConjRel (3 * n) x)).card = 6 := by
  let g : normShell 1 → PureImCarrier (3 * n) := fun u ↦
    ⟨u.1 * x.1 * star u.1, unit_conj_mem_pureIm u.2 x.2⟩
  have him : Finset.univ.image g = Finset.univ.filter (ConjRel (3 * n) x) := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, ConjRel, g]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, rfl⟩
    · rintro ⟨u, hu, huy⟩; exact ⟨⟨u, hu⟩, Subtype.ext huy⟩
  have hcount : ∀ y ∈ Finset.univ.image g,
      (Finset.univ.filter fun u : normShell 1 ↦ g u = y).card = 2 := by
    intro y hy
    rw [him, Finset.mem_filter] at hy
    obtain ⟨u₀, hu₀, heq₀⟩ := hy.2
    have hneg_mem : -u₀ ∈ normShell 1 := by
      rw [mem_normShell_iff, normSq_neg]; exact mem_normShell_iff.mp hu₀
    have hpair : (Finset.univ.filter fun u : normShell 1 ↦ g u = y) =
        {⟨u₀, hu₀⟩, ⟨-u₀, hneg_mem⟩} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, g]
      refine ⟨fun hgu ↦ ?_, ?_⟩
      · have heq : u.1 * x.1 * star u.1 = u₀ * x.1 * star u₀ := hgu.2.trans heq₀.symm
        have hu₀_norm := mem_normShell_iff.mp hu₀
        have hu_norm := mem_normShell_iff.mp u.2
        have h1 : (u.1 * x.1 * star u.1) * u.1 = u.1 * x.1 := by
          rw [mul_assoc (u.1 * x.1), star_mul_self, hu_norm, Nat.cast_one, Int.cast_one, mul_one]
        have hcomm : (star u₀ * u.1) * x.1 = x.1 * (star u₀ * u.1) := by
          calc (star u₀ * u.1) * x.1
              = star u₀ * (u.1 * x.1) := mul_assoc _ _ _
            _ = star u₀ * ((u.1 * x.1 * star u.1) * u.1) := by rw [h1]
            _ = (star u₀ * (u.1 * x.1 * star u.1)) * u.1 := (mul_assoc _ _ _).symm
            _ = (star u₀ * (u₀ * x.1 * star u₀)) * u.1 := by rw [heq]
            _ = ((star u₀ * u₀) * x.1) * (star u₀ * u.1) := by simp only [mul_assoc]
            _ = x.1 * (star u₀ * u.1) := by
                  rw [star_mul_self, hu₀_norm, Nat.cast_one, Int.cast_one, one_mul]
        have hst_u : star u₀ * u.1 ∈ normShell 1 := by
          rw [mem_normShell_iff, normSq_mul, normSq_star, hu₀_norm, hu_norm]
          push_cast
        rcases (normShell_one_comm_pureIm_iff hn hst_u x.2).mp hcomm with h2 | h2
        · left; calc u.1 = (u₀ * star u₀) * u.1 := by rw [mul_star_self, hu₀_norm]; simp
            _ = u₀ * (star u₀ * u.1) := by rw [mul_assoc]
            _ = u₀ := by rw [h2, mul_one]
        · right; calc u.1 = (u₀ * star u₀) * u.1 := by rw [mul_star_self, hu₀_norm]; simp
            _ = u₀ * (star u₀ * u.1) := by rw [mul_assoc]
            _ = -u₀ := by rw [h2, mul_neg, mul_one]
      · rintro (hu_eq | hu_eq)
        · rw [hu_eq]; exact ⟨Finset.mem_univ _, heq₀⟩
        · rw [hu_eq]; refine ⟨Finset.mem_univ _, ?_⟩; rw [← heq₀]; ext <;> simp [mul_assoc]
    rw [hpair, Finset.card_pair]
    intro hne
    have hne' := congrArg Subtype.val hne
    have hu₀1 := mem_normShell_iff.mp hu₀
    have ha0 : u₀.a = 0 := by have := congrArg a hne'; simp at this; omega
    have hb0 : u₀.b = 0 := by have := congrArg b hne'; simp at this; omega
    have hc0 : u₀.c = 0 := by have := congrArg c hne'; simp at this; omega
    have hd0 : u₀.d = 0 := by have := congrArg d hne'; simp at this; omega
    simp [normSq_def, ha0, hb0, hc0, hd0] at hu₀1
  have h12 := Finset.card_eq_sum_card_image g Finset.univ
  rw [Finset.card_univ, Fintype.card_coe, card_normShell_one, him,
    Finset.sum_congr rfl fun y hy ↦ hcount y (him ▸ hy),
    Finset.sum_const, smul_eq_mul] at h12
  omega

/-- Every conjugation orbit on `PureImCarrier (3 * n)` (`n % 12 = 2`) has cardinality `6`, so
`Fintype.card (PureImCarrier (3 * n)) = 6 * Fintype.card (ConjOrbit (3 * n))`. -/
theorem card_pureImCarrier_eq_six_mul_card_conjOrbit {n : ℕ} (hn : n % 12 = 2) :
    Fintype.card (PureImCarrier (3 * n)) = 6 * Fintype.card (ConjOrbit (3 * n)) := by
  let _ := conjSetoid (3 * n)
  let _ := @Quotient.decidableEq _ (conjSetoid (3 * n)) (instDecidableRelConjRel (3 * n))
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (PureImCarrier (3 * n))))
    (t := (Finset.univ : Finset (ConjOrbit (3 * n))))
    (f := Quotient.mk (conjSetoid (3 * n))) (fun _ _ ↦ Finset.mem_univ _)
  have hquot_fib : ∀ q ∈ (Finset.univ : Finset (ConjOrbit (3 * n))),
      (Finset.univ.filter fun y : PureImCarrier (3 * n) ↦
        Quotient.mk (conjSetoid (3 * n)) y = q).card = 6 := by
    intro q _
    induction q using Quotient.inductionOn with | h x => ?_
    have heq : (Finset.univ.filter fun y : PureImCarrier (3 * n) ↦
        Quotient.mk (conjSetoid (3 * n)) y = Quotient.mk (conjSetoid (3 * n)) x) =
        Finset.univ.filter (ConjRel (3 * n) x) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ (conjSetoid (3 * n)).symm (@Quotient.exact _ (conjSetoid (3 * n)) _ _ h),
        fun h ↦ @Quotient.sound _ (conjSetoid (3 * n)) _ _ ((conjSetoid (3 * n)).symm h)⟩
    rw [heq, card_conjRel_fiber hn x]
  rw [Finset.card_univ, Finset.sum_congr rfl hquot_fib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hpart
  linarith

/-- Extracts `b₀ = f.b / 2` and norm/primitivity relations for `f ∈ VenkovFormSet n`. -/
theorem half_b_of_mem_posDef {n : ℕ} [NeZero (12 * n)] {f : TauCeti.BinaryQuadraticForm ℤ}
    (hf : f ∈ TauCeti.BinaryQuadraticForm.posDef (12 * n) ⊓
      TauCeti.BinaryQuadraticForm.primitiveForms (-((12 * n : ℕ) : ℤ))) :
    ∃ b₀ : ℤ, f.b = 2 * b₀ ∧ b₀ ^ 2 + 3 * (n : ℤ) = f.a * f.c ∧ 0 < f.a ∧ 0 < f.c ∧
      Int.gcd f.a (Int.gcd (2 * b₀) f.c) = 1 := by
  rw [TauCeti.BinaryQuadraticForm.mem_posDef_inf_primitiveForms] at hf
  obtain ⟨hd, ha, hprim⟩ := hf
  have hd' : f.b ^ 2 - 4 * f.a * f.c = -12 * (n : ℤ) := by
    rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim] at hd
    push_cast at hd
    linarith
  have hb2_even : Even (f.b ^ 2) := ⟨2 * f.a * f.c - 6 * (n : ℤ), by linarith⟩
  obtain ⟨b₀, hb₀⟩ : 2 ∣ f.b := even_iff_two_dvd.mp (Int.even_pow.mp hb2_even).1
  have hnorm : b₀ ^ 2 + 3 * (n : ℤ) = f.a * f.c := by rw [hb₀] at hd'; linarith
  have hc : 0 < f.c := by
    have hn0 : n ≠ 0 := by intro h; simp [h] at ‹NeZero (12 * n)›
    have hn_pos : (0 : ℤ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    nlinarith [sq_nonneg b₀]
  have hgcd : Int.gcd f.a (Int.gcd (2 * b₀) f.c) = 1 := by
    rw [← hb₀, ← TauCeti.BinaryQuadraticForm.content_def,
      ← TauCeti.BinaryQuadraticForm.isPrimitive_iff]
    exact hprim
  exact ⟨b₀, hb₀, hnorm, ha, hc, hgcd⟩

/-- Reduced norm of `b₀ + v` for pure imaginary `v`. -/
theorem add_pureIm_normSq (b₀ : ℤ) {v : EisensteinQuaternion} (hv : star v = -v) :
    ((b₀ : EisensteinQuaternion) + v).normSq = b₀ ^ 2 + v.normSq := by
  have hvb : v.b = 2 * v.a := by have := congrArg a hv; simp at this; omega
  simp only [normSq_def, a_add, b_add, c_add, d_add, a_intCast, b_intCast, c_intCast, d_intCast,
    zero_add, hvb]
  ring

private lemma dvd_two_mul_b_of_mul_eq {A Q b₀ : ℤ} {α w q : EisensteinQuaternion}
    (hα : α + star α = ((2 * b₀ : ℤ) : EisensteinQuaternion))
    (h1 : (A : EisensteinQuaternion) * (w * q) = (Q : EisensteinQuaternion) * α) :
    A ∣ Q * (2 * b₀) := by
  have hsum : (A : EisensteinQuaternion) * (w * q + star (w * q)) =
      (Q : EisensteinQuaternion) * ((2 * b₀ : ℤ) : EisensteinQuaternion) := by
    calc (A : EisensteinQuaternion) * (w * q + star (w * q))
        = (A : EisensteinQuaternion) * (w * q) +
            star ((A : EisensteinQuaternion) * (w * q)) := by
            rw [mul_add, star_mul (A : EisensteinQuaternion) (w * q), star_intCast',
              ← intCast_mul_comm A (star (w * q))]
      _ = (Q : EisensteinQuaternion) * (α + star α) := by
            rw [h1, star_mul (Q : EisensteinQuaternion) α, star_intCast',
              ← intCast_mul_comm Q (star α), mul_add]
      _ = (Q : EisensteinQuaternion) * ((2 * b₀ : ℤ) : EisensteinQuaternion) := by rw [hα]
  have ha_eq := congrArg a hsum
  simp only [a_mul, a_intCast, b_intCast, c_intCast, d_intCast,
    zero_mul, sub_zero, add_zero] at ha_eq
  exact ⟨(w * q + star (w * q)).a, ha_eq.symm⟩

/-- Venkov factorization of `(f.b / 2) + v = w * π` with `π.normSq = f.a` and `w.normSq = f.c`. -/
theorem exists_venkov_factor {n : ℕ} [NeZero (12 * n)] {f : TauCeti.BinaryQuadraticForm ℤ}
    (hf : f ∈ TauCeti.BinaryQuadraticForm.posDef (12 * n) ⊓
      TauCeti.BinaryQuadraticForm.primitiveForms (-((12 * n : ℕ) : ℤ)))
    {v : EisensteinQuaternion} (hv : v ∈ normShell (3 * n) ∧ star v = -v) :
    ∃ w π : EisensteinQuaternion,
      ((f.b / 2 : ℤ) : EisensteinQuaternion) + v = w * π ∧
      π.normSq = f.a ∧ w.normSq = f.c ∧
      (π * w - ((f.b / 2 : ℤ) : EisensteinQuaternion) ∈ normShell (3 * n) ∧
        star (π * w - ((f.b / 2 : ℤ) : EisensteinQuaternion)) =
          -(π * w - ((f.b / 2 : ℤ) : EisensteinQuaternion))) := by
  obtain ⟨b₀, hb₀, hnorm, ha, hc, hgcd⟩ := half_b_of_mem_posDef hf
  have hb_div : f.b / 2 = b₀ := by omega
  obtain ⟨hv_norm, hv_star⟩ := hv
  rw [mem_normShell_iff] at hv_norm
  obtain ⟨α, hα_def⟩ : ∃ α : EisensteinQuaternion, α = (b₀ : EisensteinQuaternion) + v := ⟨_, rfl⟩
  have hα_sum : α + star α = ((2 * b₀ : ℤ) : EisensteinQuaternion) := by
    rw [hα_def, star_add, hv_star, star_intCast', two_mul, Int.cast_add]
    abel
  have hα_norm : α.normSq = f.a * f.c := by
    rw [hα_def, add_pureIm_normSq b₀ hv_star, hv_norm]; push_cast; linarith
  obtain ⟨faQ, hfaQ⟩ : ∃ x : EisensteinQuaternion, x = ((f.a : ℤ) : EisensteinQuaternion) :=
    ⟨_, rfl⟩
  obtain ⟨π, r, s, hbez, ⟨w, hw⟩, ⟨q, hq⟩⟩ := exists_right_gcd_bezout α faQ
  have hq_norm : q.normSq * π.normSq = f.a ^ 2 := by
    have h := congrArg normSq hq; rw [hfaQ, normSq_mul, normSq_intCast] at h; exact h.symm
  have hπ_pos : 0 < π.normSq := by
    have hnn := normSq_nonneg π
    by_contra h0; have : π.normSq = 0 := by omega
    rw [this, mul_zero] at hq_norm; nlinarith
  have hw_norm : w.normSq * π.normSq = f.a * f.c := by
    have h := congrArg normSq hw; rw [normSq_mul, hα_norm] at h; exact h.symm
  obtain ⟨πnQ, hπnQ⟩ : ∃ x : EisensteinQuaternion, x = ((π.normSq : ℤ) : EisensteinQuaternion) :=
    ⟨_, rfl⟩
  have hπ_star_pi : π * star π = πnQ := hπnQ ▸ mul_star_self π
  have hstar_pi_pi : star π * π = πnQ := hπnQ ▸ star_mul_self π
  have hπ_q : π * q = faQ := by
    have h1 : q * πnQ = faQ * star π := by
      calc q * πnQ = (q * π) * star π := by rw [← hπ_star_pi, mul_assoc]
        _ = faQ * star π := by rw [← hq]
    have h2 : (π * q) * πnQ = faQ * πnQ := by
      calc (π * q) * πnQ = π * (q * πnQ) := mul_assoc _ _ _
        _ = π * (faQ * star π) := by rw [h1]
        _ = faQ * (π * star π) := by
              rw [hfaQ, ← mul_assoc, ← intCast_mul_comm f.a π, mul_assoc]
        _ = faQ * πnQ := by rw [hπ_star_pi]
    rw [hπnQ, ← intCast_mul_comm π.normSq (π * q), ← intCast_mul_comm π.normSq faQ] at h2
    exact intCast_left_cancel' hπ_pos.ne' h2
  have hπ_dvd_2b : π.normSq ∣ f.a * (2 * b₀) := by
    have hmul : ((π.normSq : ℤ) : EisensteinQuaternion) * (w * star q) =
        ((f.a : ℤ) : EisensteinQuaternion) * α := by
      rw [← hπnQ, ← hfaQ]
      have hsq : star π * star q = faQ := by
        calc star π * star q = star (q * π) := (star_mul q π).symm
          _ = star faQ := by rw [← hq]
          _ = faQ := by rw [hfaQ, star_intCast']
      calc πnQ * (w * star q)
          = (w * πnQ) * star q := by
              rw [hπnQ, ← mul_assoc, intCast_mul_comm π.normSq w, ← hπnQ]
        _ = (w * (π * star π)) * star q := by rw [hπ_star_pi]
        _ = α * (star π * star q) := by rw [← mul_assoc w, ← hw]; simp only [mul_assoc]
        _ = α * faQ := by rw [hsq]
        _ = faQ * α := by rw [hfaQ, ← intCast_mul_comm f.a α]
    exact dvd_two_mul_b_of_mul_eq hα_sum hmul
  have hdvd_a_of : ∀ D : ℤ, D ∣ f.a * f.a → D ∣ f.a * (2 * b₀) → D ∣ f.a * f.c → D ∣ f.a := by
    intro D haa hab hac
    let u := Int.gcdA f.a (Int.gcd (2 * b₀) f.c)
    let t := Int.gcdB f.a (Int.gcd (2 * b₀) f.c)
    have hut : (Int.gcd f.a (Int.gcd (2 * b₀) f.c) : ℤ) =
        f.a * u + (Int.gcd (2 * b₀) f.c : ℤ) * t := Int.gcd_eq_gcd_ab _ _
    let r' := Int.gcdA (2 * b₀) f.c
    let s' := Int.gcdB (2 * b₀) f.c
    have hrs : (Int.gcd (2 * b₀) f.c : ℤ) = (2 * b₀) * r' + f.c * s' := Int.gcd_eq_gcd_ab _ _
    have hut1 : (1 : ℤ) = f.a * u + (Int.gcd (2 * b₀) f.c : ℤ) * t := by
      rw [hgcd, Nat.cast_one] at hut
      exact hut
    have hcomb : f.a = u * (f.a * f.a) + t * r' * (f.a * (2 * b₀)) + t * s' * (f.a * f.c) := by
      linear_combination f.a * hut1 + f.a * t * hrs
    rw [hcomb]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_right haa _)
      (dvd_mul_of_dvd_right hab _)) (dvd_mul_of_dvd_right hac _)
  have hπ_dvd_a := hdvd_a_of π.normSq ⟨q.normSq, by linarith [hq_norm]⟩ hπ_dvd_2b
    ⟨w.normSq, by linarith [hw_norm]⟩
  obtain ⟨k₁, hk₁⟩ := hπ_dvd_a
  have hk₁_pos : 0 < k₁ := by nlinarith
  obtain ⟨k₁Q, hk₁Q⟩ : ∃ x : EisensteinQuaternion, x = ((k₁ : ℤ) : EisensteinQuaternion) :=
    ⟨_, rfl⟩
  have hq_eq : q = star π * k₁Q := by
    have h1 : πnQ * q = πnQ * (star π * k₁Q) := by
      calc πnQ * q = (star π * π) * q := by rw [← hstar_pi_pi]
        _ = star π * faQ := by rw [mul_assoc, hπ_q]
        _ = star π * (πnQ * k₁Q) := by
              have hfa_eq : faQ = πnQ * k₁Q := by
                rw [hfaQ, hπnQ, hk₁Q, hk₁, Int.cast_mul]
              rw [hfa_eq]
        _ = πnQ * (star π * k₁Q) := by
              rw [← mul_assoc, hπnQ, ← intCast_mul_comm π.normSq (star π), ← hπnQ, mul_assoc]
    rw [hπnQ] at h1
    exact intCast_left_cancel' hπ_pos.ne' h1
  have hw_norm_k₁ : w.normSq = k₁ * f.c := by
    apply mul_left_cancel₀ hπ_pos.ne'
    calc π.normSq * w.normSq = w.normSq * π.normSq := mul_comm _ _
      _ = f.a * f.c := hw_norm
      _ = (π.normSq * k₁) * f.c := by rw [hk₁]
      _ = π.normSq * (k₁ * f.c) := by ring
  have hrw_sq : r * w + s * q = 1 := by
    have h1 : faQ * (r * w + s * q) = faQ * 1 := by
      have hαq : α * q = faQ * w := by
        calc α * q = w * (π * q) := by rw [hw, mul_assoc]
          _ = w * faQ := by rw [hπ_q]
          _ = faQ * w := by rw [hfaQ, ← intCast_mul_comm f.a w]
      calc faQ * (r * w + s * q)
          = r * (faQ * w) + s * (faQ * q) := by
              rw [mul_add, hfaQ, ← mul_assoc _ r, intCast_mul_comm f.a r, mul_assoc r,
                ← mul_assoc _ s, intCast_mul_comm f.a s, mul_assoc s, ← hfaQ]
        _ = (r * α + s * faQ) * q := by rw [← hαq, add_mul, mul_assoc, mul_assoc]
        _ = π * q := by rw [hbez]
        _ = faQ * 1 := by rw [hπ_q, mul_one]
    rw [hfaQ] at h1
    exact intCast_left_cancel' ha.ne' h1
  obtain ⟨fcQ, hfcQ⟩ : ∃ x : EisensteinQuaternion, x = ((f.c : ℤ) : EisensteinQuaternion) :=
    ⟨_, rfl⟩
  let w' : EisensteinQuaternion := star (r * fcQ + (s * star π) * star w)
  have hw_fac : w = k₁Q * w' := by
    have hst_w : star w = k₁Q * (r * fcQ + (s * star π) * star w) := by
      have hww : w * star w = k₁Q * fcQ := by
        rw [mul_star_self, hw_norm_k₁, hk₁Q, hfcQ, Int.cast_mul]
      calc star w = (r * w + s * q) * star w := by rw [hrw_sq, one_mul]
        _ = r * (k₁Q * fcQ) + ((s * star π) * k₁Q) * star w := by
              rw [add_mul, mul_assoc r, hww, hq_eq]; simp only [mul_assoc]
        _ = k₁Q * (r * fcQ + (s * star π) * star w) := by
              rw [mul_add]
              congr 1
              · rw [← mul_assoc r, hk₁Q, ← intCast_mul_comm k₁ r, ← hk₁Q, mul_assoc]
              · rw [hk₁Q, ← intCast_mul_comm k₁ (s * star π), ← hk₁Q, mul_assoc]
    calc w = star (star w) := (star_star w).symm
      _ = k₁Q * w' := by
            rw [hst_w, star_mul, hk₁Q, star_intCast', intCast_mul_comm k₁ _, ← hk₁Q]
  have hk₁_dvd_fc : k₁ ∣ f.c := by
    have hn_w : k₁ ^ 2 * w'.normSq = k₁ * f.c := by
      have h := congrArg normSq hw_fac
      rw [hk₁Q, normSq_mul, normSq_intCast] at h
      linarith [hw_norm_k₁]
    refine ⟨w'.normSq, mul_left_cancel₀ hk₁_pos.ne' ?_⟩
    linarith
  have hk₁_dvd_2b : k₁ ∣ 2 * b₀ := by
    have hsum : ((2 * b₀ : ℤ) : EisensteinQuaternion) =
        k₁Q * (w' * π + star (w' * π)) := by
      calc ((2 * b₀ : ℤ) : EisensteinQuaternion) = α + star α := hα_sum.symm
        _ = k₁Q * (w' * π) + star (k₁Q * (w' * π)) := by rw [hw, hw_fac, mul_assoc]
        _ = k₁Q * (w' * π + star (w' * π)) := by
              rw [star_mul, hk₁Q, star_intCast', ← intCast_mul_comm k₁ (star (w' * π)),
                ← hk₁Q, mul_add]
    have ha_eq := congrArg a hsum
    rw [hk₁Q] at ha_eq
    simp only [a_mul, a_intCast, b_intCast, c_intCast, d_intCast,
      zero_mul, sub_zero, add_zero] at ha_eq
    exact ⟨(w' * π + star (w' * π)).a, ha_eq⟩
  have hk₁_dvd_gcd : k₁ ∣ f.a.gcd ↑((2 * b₀).gcd f.c) :=
    Int.dvd_coe_gcd ⟨π.normSq, hk₁.trans (mul_comm _ _)⟩ (Int.dvd_coe_gcd hk₁_dvd_2b hk₁_dvd_fc)
  rw [hgcd] at hk₁_dvd_gcd
  have hk₁_eq_one : k₁ = 1 := by
    have := Int.le_of_dvd (by decide) hk₁_dvd_gcd; omega
  have hπ_norm_eq : π.normSq = f.a := by rw [hk₁, hk₁_eq_one, mul_one]
  have hw_norm_eq : w.normSq = f.c := by rw [hw_norm_k₁, hk₁_eq_one, one_mul]
  obtain ⟨v', hv'_def⟩ : ∃ x : EisensteinQuaternion, x = π * w - (b₀ : EisensteinQuaternion) :=
    ⟨_, rfl⟩
  have hv'_mul : ((f.a : ℤ) : EisensteinQuaternion) * v' = π * v * star π := by
    have h1 : π * α * star π = ((f.a : ℤ) : EisensteinQuaternion) * (π * w) := by
      calc π * α * star π = (π * w) * (π * star π) := by rw [hw]; simp only [mul_assoc]
        _ = ((f.a : ℤ) : EisensteinQuaternion) * (π * w) := by
            rw [mul_star_self, hπ_norm_eq, intCast_mul_comm]
    have h2 : π * α * star π =
        ((f.a : ℤ) : EisensteinQuaternion) * (b₀ : EisensteinQuaternion) + π * v * star π := by
      calc π * α * star π = π * ((b₀ : EisensteinQuaternion) + v) * star π := by rw [hα_def]
        _ = ((b₀ : EisensteinQuaternion) * π) * star π + π * v * star π := by
            rw [mul_add, add_mul, intCast_mul_comm]
        _ = ((f.a : ℤ) : EisensteinQuaternion) * (b₀ : EisensteinQuaternion) + π * v * star π := by
            rw [mul_assoc (b₀ : EisensteinQuaternion), mul_star_self, hπ_norm_eq,
              intCast_mul_comm (b₀ : ℤ)]
    have h3 : ((f.a : ℤ) : EisensteinQuaternion) * v' =
        ((f.a : ℤ) : EisensteinQuaternion) * (π * w) -
          ((f.a : ℤ) : EisensteinQuaternion) * (b₀ : EisensteinQuaternion) := by
      rw [hv'_def, mul_sub]
    rw [h3, ← h1, h2, add_sub_cancel_left]
  have hw' : (b₀ : EisensteinQuaternion) + v = w * π := hα_def ▸ hw
  have hv'_norm : v'.normSq = ((3 * n : ℕ) : ℤ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha.ne')
    have h := congrArg normSq hv'_mul
    rw [normSq_mul, normSq_intCast, normSq_mul, normSq_mul, normSq_star, hπ_norm_eq, hv_norm] at h
    push_cast at h ⊢; linarith
  have hv'_mem : v' ∈ normShell (3 * n) := (mem_normShell_iff (n := 3 * n) (x := v')).mpr hv'_norm
  have hv'_star : star v' = -v' := by
    have hst : faQ * star v' = faQ * (-v') := by
      calc faQ * star v'
          = star (faQ * v') := by
              rw [star_mul, hfaQ, star_intCast', intCast_mul_comm f.a (star v'), ← hfaQ]
        _ = star (π * v * star π) := by rw [hfaQ, hv'_mul]
        _ = -(π * v * star π) := by
              simp only [star_mul, star_star, hv_star, mul_neg, neg_mul, mul_assoc]
        _ = faQ * (-v') := by rw [hfaQ, ← hv'_mul, mul_neg]
    rw [hfaQ] at hst
    exact intCast_left_cancel' ha.ne' hst
  rw [← hb_div] at hw' hv'_def
  rw [hv'_def] at hv'_mem hv'_star
  exact ⟨w, π, hw', hπ_norm_eq, hw_norm_eq, hv'_mem, hv'_star⟩

/-- Uniqueness up to unit conjugation of the Venkov factorization `(f.b / 2) + v = w * π`. -/
theorem venkov_factor_conj {n : ℕ} [NeZero (12 * n)] {f : TauCeti.BinaryQuadraticForm ℤ}
    (hf : f ∈ TauCeti.BinaryQuadraticForm.posDef (12 * n) ⊓
      TauCeti.BinaryQuadraticForm.primitiveForms (-((12 * n : ℕ) : ℤ)))
    {v : EisensteinQuaternion} (hv : v ∈ normShell (3 * n) ∧ star v = -v)
    {w₁ π₁ w₂ π₂ : EisensteinQuaternion}
    (h1 : ((f.b / 2 : ℤ) : EisensteinQuaternion) + v = w₁ * π₁) (hn1 : π₁.normSq = f.a)
    (hv1 : π₁ * w₁ - ((f.b / 2 : ℤ) : EisensteinQuaternion) ∈ normShell (3 * n) ∧
      star (π₁ * w₁ - ((f.b / 2 : ℤ) : EisensteinQuaternion)) =
        -(π₁ * w₁ - ((f.b / 2 : ℤ) : EisensteinQuaternion)))
    (h2 : ((f.b / 2 : ℤ) : EisensteinQuaternion) + v = w₂ * π₂) (hn2 : π₂.normSq = f.a)
    (hv2 : π₂ * w₂ - ((f.b / 2 : ℤ) : EisensteinQuaternion) ∈ normShell (3 * n) ∧
      star (π₂ * w₂ - ((f.b / 2 : ℤ) : EisensteinQuaternion)) =
        -(π₂ * w₂ - ((f.b / 2 : ℤ) : EisensteinQuaternion))) :
    ConjRel (3 * n) ⟨π₁ * w₁ - ((f.b / 2 : ℤ) : EisensteinQuaternion), hv1⟩
      ⟨π₂ * w₂ - ((f.b / 2 : ℤ) : EisensteinQuaternion), hv2⟩ := by
  obtain ⟨b₀, hb₀, hnorm, ha, hc, hgcd⟩ := half_b_of_mem_posDef hf
  have hb_div : f.b / 2 = b₀ := by omega
  obtain ⟨α, hα_def⟩ : ∃ α : EisensteinQuaternion, α = (b₀ : EisensteinQuaternion) + v := ⟨_, rfl⟩
  have hα_sum : α + star α = ((2 * b₀ : ℤ) : EisensteinQuaternion) := by
    rw [hα_def, star_add, hv.2, star_intCast', two_mul, Int.cast_add]; abel
  have hα_norm : α.normSq = f.a * f.c := by
    rw [hα_def, add_pureIm_normSq b₀ hv.2, mem_normShell_iff.mp hv.1]; push_cast; linarith
  obtain ⟨π₀, r, s, hbez, ⟨w₀, hw₀⟩, ⟨q₀, hq₀⟩⟩ :=
    exists_right_gcd_bezout α ((f.a : ℤ) : EisensteinQuaternion)
  have hrel0 : ∀ (w π : EisensteinQuaternion)
      (hw : α = w * π) (hπ : π.normSq = f.a),
      ∃ u ∈ normShell 1, u * (π * w - (b₀ : EisensteinQuaternion)) * star u =
        π₀ * w₀ - (b₀ : EisensteinQuaternion) := by
    intro w π hw hπ
    let u := r * w + s * star π
    have huπ : u * π = π₀ := by
      calc u * π = r * (w * π) + s * (star π * π) := by simp [u, add_mul, mul_assoc]
        _ = π₀ := by rw [← hw, star_mul_self, hπ]; exact hbez
    have hπ₀_norm : π₀.normSq = f.a := by
      by_cases hπ₀0 : π₀ = 0
      · exfalso; rw [hπ₀0] at hw₀
        have h0 : α.normSq = 0 := by rw [hw₀]; simp
        obtain ⟨hvn, hvs⟩ := hv
        rw [mem_normShell_iff] at hvn
        rw [hα_def, add_pureIm_normSq b₀ hvs, hvn] at h0
        have hn0 : n ≠ 0 := by intro h; simp [h] at ‹NeZero (12 * n)›
        have hn_pos : (0 : ℤ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
        push_cast at h0
        nlinarith [sq_nonneg b₀]
      · have hpos0 : 0 < π₀.normSq := normSq_pos_iff.mpr hπ₀0
        have hu_norm : u.normSq * f.a = π₀.normSq := by
          have h := congrArg normSq huπ; rw [normSq_mul, hπ] at h; exact h
        have hq₀_norm : q₀.normSq * π₀.normSq = f.a ^ 2 := by
          have h := congrArg normSq hq₀; rw [normSq_mul, normSq_intCast] at h; exact h.symm
        have hw₀_norm : w₀.normSq * π₀.normSq = f.a * f.c := by
          have h := congrArg normSq hw₀; rw [normSq_mul, hα_norm] at h; exact h.symm
        obtain ⟨πnQ, hπnQ⟩ :
            ∃ x : EisensteinQuaternion, x = ((π₀.normSq : ℤ) : EisensteinQuaternion) :=
          ⟨_, rfl⟩
        have hπ₀_dvd_2b : π₀.normSq ∣ f.a * (2 * b₀) := by
          have hmul : ((π₀.normSq : ℤ) : EisensteinQuaternion) * (w₀ * star q₀) =
              ((f.a : ℤ) : EisensteinQuaternion) * α := by
            rw [← hπnQ]
            have hsq : star π₀ * star q₀ = ((f.a : ℤ) : EisensteinQuaternion) := by
              rw [← star_mul, ← hq₀, star_intCast']
            calc πnQ * (w₀ * star q₀)
                = (w₀ * (π₀ * star π₀)) * star q₀ := by
                    rw [hπnQ, ← mul_assoc, intCast_mul_comm π₀.normSq w₀, mul_star_self]
              _ = (w₀ * π₀) * (star π₀ * star q₀) := by simp only [mul_assoc]
              _ = α * ((f.a : ℤ) : EisensteinQuaternion) := by rw [← hw₀, hsq]
              _ = ((f.a : ℤ) : EisensteinQuaternion) * α := by rw [← intCast_mul_comm f.a α]
          exact dvd_two_mul_b_of_mul_eq hα_sum hmul
        let ub := Int.gcdA f.a (Int.gcd (2 * b₀) f.c)
        let tb := Int.gcdB f.a (Int.gcd (2 * b₀) f.c)
        have hub : (1 : ℤ) = f.a * ub + (Int.gcd (2 * b₀) f.c : ℤ) * tb := by
          have h := Int.gcd_eq_gcd_ab f.a (Int.gcd (2 * b₀) f.c)
          rw [hgcd, Nat.cast_one] at h; exact h
        let rb := Int.gcdA (2 * b₀) f.c
        let sb := Int.gcdB (2 * b₀) f.c
        have hrb : (Int.gcd (2 * b₀) f.c : ℤ) = (2 * b₀) * rb + f.c * sb := Int.gcd_eq_gcd_ab _ _
        have hcomb : f.a =
            ub * (f.a * f.a) + tb * rb * (f.a * (2 * b₀)) + tb * sb * (f.a * f.c) := by
          linear_combination f.a * hub + f.a * tb * hrb
        have hdiv1 : f.a ∣ π₀.normSq := ⟨u.normSq, hu_norm.symm.trans (mul_comm _ _)⟩
        have hdiv2 : π₀.normSq ∣ f.a := by
          rw [hcomb]
          exact dvd_add (dvd_add (dvd_mul_of_dvd_right ⟨q₀.normSq, by linarith [hq₀_norm]⟩ _)
            (dvd_mul_of_dvd_right hπ₀_dvd_2b _))
            (dvd_mul_of_dvd_right ⟨w₀.normSq, by linarith [hw₀_norm]⟩ _)
        obtain ⟨k1, hk1⟩ := hdiv1
        obtain ⟨k2, hk2⟩ := hdiv2
        have : k1 * k2 = 1 := by
          apply mul_left_cancel₀ ha.ne'
          calc f.a * (k1 * k2) = (f.a * k1) * k2 := by ring
            _ = f.a * 1 := by rw [← hk1, ← hk2, mul_one]
        have hk1_pos : 0 < k1 :=
          pos_of_mul_pos_right (by linarith : 0 < f.a * k1) (le_of_lt ha)
        have hk2_pos : 0 < k2 :=
          pos_of_mul_pos_right (by linarith : 0 < π₀.normSq * k2) (le_of_lt hpos0)
        have : k1 = 1 := by nlinarith
        rw [this, mul_one] at hk1; exact hk1
    have hu_norm : u.normSq = 1 := by
      have h := congrArg normSq huπ; rw [normSq_mul, hπ, hπ₀_norm] at h
      exact mul_right_cancel₀ ha.ne' (by linarith)
    have hw_eq : w₀ * u = w := by
      have hm : (w₀ * u) * ((f.a : ℤ) : EisensteinQuaternion) =
          w * ((f.a : ℤ) : EisensteinQuaternion) := by
        calc (w₀ * u) * ((f.a : ℤ) : EisensteinQuaternion)
            = (w₀ * π₀) * star π := by rw [← hπ, ← mul_star_self, ← huπ]; simp only [mul_assoc]
          _ = w * ((f.a : ℤ) : EisensteinQuaternion) := by
                rw [← hw₀, hw, mul_assoc, mul_star_self, hπ]
      rw [← intCast_mul_comm (f.a : ℤ), ← intCast_mul_comm (f.a : ℤ) w] at hm
      exact intCast_left_cancel' ha.ne' hm
    refine ⟨u, mem_normShell_iff.mpr hu_norm, ?_⟩
    calc u * (π * w - (b₀ : EisensteinQuaternion)) * star u
        = (u * (π * w) - u * (b₀ : EisensteinQuaternion)) * star u := by rw [mul_sub]
      _ = (u * π) * (w * star u) - (b₀ : EisensteinQuaternion) * (u * star u) := by
            rw [sub_mul, ← intCast_mul_comm b₀ u]; simp only [mul_assoc]
      _ = π₀ * ((w₀ * u) * star u) - (b₀ : EisensteinQuaternion) := by
            rw [huπ, hw_eq, mul_star_self, hu_norm]; simp
      _ = π₀ * w₀ - (b₀ : EisensteinQuaternion) := by
            rw [mul_assoc w₀, mul_star_self, hu_norm]; simp
  obtain ⟨u₁, hu₁, heq₁⟩ := hrel0 w₁ π₁ (by simpa [hα_def, hb_div] using h1) hn1
  obtain ⟨u₂, hu₂, heq₂⟩ := hrel0 w₂ π₂ (by simpa [hα_def, hb_div] using h2) hn2
  have hv1' : π₁ * w₁ - (b₀ : EisensteinQuaternion) ∈ normShell (3 * n) ∧
      star (π₁ * w₁ - (b₀ : EisensteinQuaternion)) = -(π₁ * w₁ - (b₀ : EisensteinQuaternion)) := by
    simpa [hb_div] using hv1
  have hv₀ := unit_conj_mem_pureIm hu₁ hv1'
  rw [heq₁] at hv₀
  have hrel1 : ConjRel (3 * n) ⟨π₁ * w₁ - ((f.b / 2 : ℤ) : EisensteinQuaternion), hv1⟩
      ⟨π₀ * w₀ - (b₀ : EisensteinQuaternion), hv₀⟩ := ⟨u₁, hu₁, by simpa [hb_div] using heq₁⟩
  have hrel2 : ConjRel (3 * n) ⟨π₂ * w₂ - ((f.b / 2 : ℤ) : EisensteinQuaternion), hv2⟩
      ⟨π₀ * w₀ - (b₀ : EisensteinQuaternion), hv₀⟩ := ⟨u₂, hu₂, by simpa [hb_div] using heq₂⟩
  exact (conjSetoid (3 * n)).trans hrel1 ((conjSetoid (3 * n)).symm hrel2)

/-- Raw representative map for Venkov's action on `PureImCarrier (3 * n)`. -/
noncomputable def venkovRaw {n : ℕ} [NeZero (12 * n)] (f : VenkovFormSet n)
    (x : PureImCarrier (3 * n)) : PureImCarrier (3 * n) :=
  let h := exists_venkov_factor f.2 x.2
  ⟨Classical.choose (Classical.choose_spec h) * Classical.choose h -
    ((f.1.b / 2 : ℤ) : EisensteinQuaternion),
   (Classical.choose_spec (Classical.choose_spec h)).2.2.2⟩

/-- Any factorization `(f.b / 2) + x = w * π` represents `venkovRaw f x` up to unit conjugation. -/
theorem venkovRaw_spec {n : ℕ} [NeZero (12 * n)] (f : VenkovFormSet n) (x : PureImCarrier (3 * n))
    {w π : EisensteinQuaternion}
    (hw : ((f.1.b / 2 : ℤ) : EisensteinQuaternion) + x.1 = w * π) (hπ : π.normSq = f.1.a)
    (hv' : π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion) ∈ normShell (3 * n) ∧
      star (π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) =
        -(π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion))) :
    ConjRel (3 * n) (venkovRaw f x) ⟨π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion), hv'⟩ := by
  let h := exists_venkov_factor f.2 x.2
  have hspec := Classical.choose_spec (Classical.choose_spec h)
  exact venkov_factor_conj f.2 x.2 hspec.1 hspec.2.1 hspec.2.2.2 hw hπ hv'

private lemma venkovRaw_conj_x {n : ℕ} [NeZero (12 * n)] (f : VenkovFormSet n)
    {x y : PureImCarrier (3 * n)} (hxy : ConjRel (3 * n) x y) :
    ConjRel (3 * n) (venkovRaw f x) (venkovRaw f y) := by
  obtain ⟨u, hu, heq⟩ := hxy
  have hu1 := mem_normShell_iff.mp hu
  obtain ⟨w, π, hw, hπ, _, hv'⟩ := exists_venkov_factor f.2 x.2
  have hwy : ((f.1.b / 2 : ℤ) : EisensteinQuaternion) + y.1 =
      (u * w * star u) * (u * π * star u) := by
    calc ((f.1.b / 2 : ℤ) : EisensteinQuaternion) + y.1
        = ((f.1.b / 2 : ℤ) : EisensteinQuaternion) + u * x.1 * star u := by rw [← heq]
      _ = u * (((f.1.b / 2 : ℤ) : EisensteinQuaternion) + x.1) * star u := by
            rw [mul_add, add_mul, ← intCast_mul_comm ((f.1.b / 2 : ℤ)) u,
              mul_assoc ((f.1.b / 2 : ℤ) : EisensteinQuaternion), mul_star_self, hu1]
            simp only [Nat.cast_one, Int.cast_one, mul_one]
      _ = u * (w * π) * star u := by rw [hw]
      _ = (u * w * star u) * (u * π * star u) := by
            simp only [mul_assoc]
            rw [← mul_assoc (star u), star_mul_self, hu1]
            simp only [Nat.cast_one, Int.cast_one, one_mul]
  have hπy : (u * π * star u).normSq = f.1.a := by
    rw [normSq_mul, normSq_mul, normSq_star, hu1, hπ]; ring
  have hv'y : (u * π * star u) * (u * w * star u) - ((f.1.b / 2 : ℤ) : EisensteinQuaternion) =
      u * (π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) * star u := by
    calc (u * π * star u) * (u * w * star u) - ((f.1.b / 2 : ℤ) : EisensteinQuaternion)
        = u * (π * w) * star u -
            u * ((f.1.b / 2 : ℤ) : EisensteinQuaternion) * star u := by
            congr 1
            · simp only [mul_assoc]; rw [← mul_assoc (star u), star_mul_self, hu1]
              simp only [Nat.cast_one, Int.cast_one, one_mul]
            · rw [← intCast_mul_comm ((f.1.b / 2 : ℤ)) u, mul_assoc, mul_star_self, hu1]
              simp only [Nat.cast_one, Int.cast_one, mul_one]
      _ = u * (π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) * star u := by
            rw [mul_sub, sub_mul]
  have hvy'_mem : (u * π * star u) * (u * w * star u) -
      ((f.1.b / 2 : ℤ) : EisensteinQuaternion) ∈ normShell (3 * n) ∧
      star ((u * π * star u) * (u * w * star u) -
        ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) =
        -((u * π * star u) * (u * w * star u) -
          ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) := by
    have huc := unit_conj_mem_pureIm hu hv'
    refine ⟨(mem_normShell_iff (n := 3 * n)
      (x := (u * π * star u) * (u * w * star u) - ((f.1.b / 2 : ℤ) : EisensteinQuaternion))).mpr
      (by rw [hv'y]; exact mem_normShell_iff.mp huc.1), ?_⟩
    rw [hv'y]; exact huc.2
  have h1 : ConjRel (3 * n) (venkovRaw f y)
      ⟨(u * π * star u) * (u * w * star u) - ((f.1.b / 2 : ℤ) : EisensteinQuaternion), hvy'_mem⟩ :=
    venkovRaw_spec f y hwy hπy hvy'_mem
  have h2 : ConjRel (3 * n) (venkovRaw f x)
      ⟨π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion), hv'⟩ :=
    venkovRaw_spec f x hw hπ hv'
  have h3 : ConjRel (3 * n)
      ⟨π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion), hv'⟩
      ⟨u * (π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) * star u,
        unit_conj_mem_pureIm hu hv'⟩ :=
    ⟨u, hu, rfl⟩
  have h4 : (⟨(u * π * star u) * (u * w * star u) -
      ((f.1.b / 2 : ℤ) : EisensteinQuaternion), hvy'_mem⟩ : PureImCarrier (3 * n)) =
      ⟨u * (π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) * star u,
        unit_conj_mem_pureIm hu hv'⟩ :=
    Subtype.ext hv'y
  rw [h4] at h1
  exact (conjSetoid (3 * n)).trans ((conjSetoid (3 * n)).trans h2 h3)
    ((conjSetoid (3 * n)).symm h1)

private lemma venkovRaw_sl2 {n : ℕ} [NeZero (12 * n)] (γ : SL(2, ℤ))
    (f f' : VenkovFormSet n) (hf' : f'.1 = γ • f.1) (x : PureImCarrier (3 * n)) :
    ConjRel (3 * n) (venkovRaw f' x) (venkovRaw f x) := by
  obtain ⟨b₀, hb₀, -, -, -, -⟩ := half_b_of_mem_posDef f.2
  have hb_div : f.1.b / 2 = b₀ := by omega
  obtain ⟨b₁, hb₁, -, -, -, -⟩ := half_b_of_mem_posDef f'.2
  have hb₁_div : f'.1.b / 2 = b₁ := by omega
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have h := γ.2; rw [Matrix.det_fin_two] at h; exact h
  have hb₁_eq : b₁ = b₀ * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) -
      f.1.a * γ 0 1 * γ 1 1 - f.1.c * γ 0 0 * γ 1 0 := by
    have hsm := TauCeti.BinaryQuadraticForm.smul_b γ f.1
    rw [← hf', hb₀, hb₁] at hsm; linarith
  obtain ⟨w, π, hw, hπ, hwc, hv'⟩ := exists_venkov_factor f.2 x.2
  have hwf : ((f.1.b / 2 : ℤ) : EisensteinQuaternion) + x.1 = w * π := hw
  have hv'f : π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion) ∈ normShell (3 * n) ∧
      star (π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) =
        -(π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion)) := hv'
  rw [hb_div] at hw hv'
  let π₁ : EisensteinQuaternion :=
    (γ 1 1 : EisensteinQuaternion) * π - (γ 1 0 : EisensteinQuaternion) * star w
  let w₁ : EisensteinQuaternion :=
    (γ 0 0 : EisensteinQuaternion) * w - (γ 0 1 : EisensteinQuaternion) * star π
  have hπw_sum : π * w + star w * star π = ((2 * b₀ : ℤ) : EisensteinQuaternion) := by
    have hst : star (π * w) = star w * star π := star_mul π w
    have hpw : π * w = (b₀ : EisensteinQuaternion) + (π * w - (b₀ : EisensteinQuaternion)) := by
      abel
    have hst' : star ((b₀ : EisensteinQuaternion) + (π * w - (b₀ : EisensteinQuaternion))) =
        (b₀ : EisensteinQuaternion) - (π * w - (b₀ : EisensteinQuaternion)) := by
      rw [star_add, hv'.2, star_intCast']; abel
    rw [← hst, hpw, hst', two_mul, Int.cast_add]; abel
  have hπ₁_norm : π₁.normSq = f'.1.a := by
    have hm : π₁ * star π₁ = (f'.1.a : EisensteinQuaternion) := by
      have hs1 : star π₁ = (γ 1 1 : EisensteinQuaternion) * star π -
          (γ 1 0 : EisensteinQuaternion) * w := by
        simp only [π₁, star_sub, star_mul, star_intCast', star_star, intCast_mul_comm]
      calc π₁ * star π₁
          = ((γ 1 1 : EisensteinQuaternion) * π) * ((γ 1 1 : EisensteinQuaternion) * star π) -
            ((γ 1 1 : EisensteinQuaternion) * π) * ((γ 1 0 : EisensteinQuaternion) * w) -
            ((γ 1 0 : EisensteinQuaternion) * star w) * ((γ 1 1 : EisensteinQuaternion) * star π) +
            ((γ 1 0 : EisensteinQuaternion) * star w) * ((γ 1 0 : EisensteinQuaternion) * w) := by
              rw [hs1]; dsimp only [π₁]; rw [sub_mul, mul_sub, mul_sub]; abel
        _ = ((γ 1 1 : EisensteinQuaternion) * (γ 1 1 : EisensteinQuaternion)) * (π * star π) +
            ((γ 1 0 : EisensteinQuaternion) * (γ 1 0 : EisensteinQuaternion)) * (star w * w) -
            ((γ 1 0 : EisensteinQuaternion) * (γ 1 1 : EisensteinQuaternion)) *
              (π * w + star w * star π) := by
              have c1 : ((γ 1 1 : EisensteinQuaternion) * π) *
                  ((γ 1 1 : EisensteinQuaternion) * star π) =
                  ((γ 1 1 : EisensteinQuaternion) * (γ 1 1 : EisensteinQuaternion)) *
                    (π * star π) := by
                rw [mul_assoc, ← mul_assoc π, ← intCast_mul_comm (γ 1 1) π, mul_assoc, ← mul_assoc]
              have c2 : ((γ 1 0 : EisensteinQuaternion) * star w) *
                  ((γ 1 0 : EisensteinQuaternion) * w) =
                  ((γ 1 0 : EisensteinQuaternion) * (γ 1 0 : EisensteinQuaternion)) *
                    (star w * w) := by
                rw [mul_assoc, ← mul_assoc (star w), ← intCast_mul_comm (γ 1 0) (star w),
                  mul_assoc, ← mul_assoc]
              have c3 : ((γ 1 1 : EisensteinQuaternion) * π) *
                  ((γ 1 0 : EisensteinQuaternion) * w) =
                  ((γ 1 0 : EisensteinQuaternion) * (γ 1 1 : EisensteinQuaternion)) * (π * w) := by
                rw [mul_assoc, ← mul_assoc π, ← intCast_mul_comm (γ 1 0) π, mul_assoc, ← mul_assoc,
                  intCast_mul_comm (γ 1 0) (γ 1 1)]
              have c4 : ((γ 1 0 : EisensteinQuaternion) * star w) *
                  ((γ 1 1 : EisensteinQuaternion) * star π) =
                  ((γ 1 0 : EisensteinQuaternion) * (γ 1 1 : EisensteinQuaternion)) *
                    (star w * star π) := by
                rw [mul_assoc, ← mul_assoc (star w), ← intCast_mul_comm (γ 1 1) (star w),
                  mul_assoc, ← mul_assoc]
              rw [c1, c2, c3, c4, mul_add]; abel
        _ = (f'.1.a : EisensteinQuaternion) := by
              rw [mul_star_self, star_mul_self, hπ, hwc, hπw_sum]
              have ha' : f'.1.a =
                  f.1.a * γ 1 1 ^ 2 - f.1.b * γ 1 0 * γ 1 1 + f.1.c * γ 1 0 ^ 2 := by
                rw [hf']; exact TauCeti.BinaryQuadraticForm.smul_a γ f.1
              rw [sq, sq] at ha'
              rw [ha', hb₀]
              ext <;> simp [a_intCast, b_intCast, c_intCast, d_intCast] <;> ring
    have ha1 := congrArg a (mul_star_self π₁ |>.symm.trans hm)
    simp only [a_intCast] at ha1; exact ha1
  have hw₁π₁ : ((f'.1.b / 2 : ℤ) : EisensteinQuaternion) + x.1 = w₁ * π₁ := by
    rw [hb₁_div]
    calc ((b₁ : ℤ) : EisensteinQuaternion) + x.1
        = ((γ 0 0 * γ 1 1 : ℤ) : EisensteinQuaternion) * (w * π) +
          ((γ 0 1 * γ 1 0 : ℤ) : EisensteinQuaternion) * (star π * star w) -
          ((γ 0 0 * γ 1 0 : ℤ) : EisensteinQuaternion) * (w * star w) -
          ((γ 0 1 * γ 1 1 : ℤ) : EisensteinQuaternion) * (star π * π) := by
            have hsw : star π * star w = (b₀ : EisensteinQuaternion) - x.1 := by
              rw [← star_mul, ← hw, star_add, x.2.2, star_intCast', sub_eq_add_neg]
            rw [← hw, hsw, mul_star_self, star_mul_self, hπ, hwc, hb₁_eq]
            ext <;> simp [a_intCast, b_intCast, c_intCast, d_intCast]
            · linear_combination -(x : EisensteinQuaternion).a * hdet
            · linear_combination -(x : EisensteinQuaternion).b * hdet
            · linear_combination -(x : EisensteinQuaternion).c * hdet
            · linear_combination -(x : EisensteinQuaternion).d * hdet
      _ = w₁ * π₁ := by
            ext <;> simp [w₁, π₁, a_intCast, b_intCast, c_intCast, d_intCast] <;> ring
  have hπ₁w₁ : π₁ * w₁ - ((f'.1.b / 2 : ℤ) : EisensteinQuaternion) = π * w - b₀ := by
    rw [hb₁_div]
    let δ : EisensteinQuaternion := π * w - (b₀ : EisensteinQuaternion)
    have hsw : star w * star π = (b₀ : EisensteinQuaternion) - δ := by
      have h2b : ((2 * b₀ : ℤ) : EisensteinQuaternion) =
          (b₀ : EisensteinQuaternion) + (b₀ : EisensteinQuaternion) := by
        rw [two_mul, Int.cast_add]
      calc star w * star π
          = (π * w + star w * star π) - π * w := (add_sub_cancel_left _ _).symm
        _ = (b₀ : EisensteinQuaternion) - δ := by rw [hπw_sum, h2b]; dsimp only [δ]; abel
    calc π₁ * w₁ - (b₁ : EisensteinQuaternion)
        = ((γ 0 0 * γ 1 1 : ℤ) : EisensteinQuaternion) * (π * w) +
          ((γ 0 1 * γ 1 0 : ℤ) : EisensteinQuaternion) * (star w * star π) -
          ((γ 0 1 * γ 1 1 : ℤ) : EisensteinQuaternion) * (π * star π) -
          ((γ 0 0 * γ 1 0 : ℤ) : EisensteinQuaternion) * (star w * w) -
          (b₁ : EisensteinQuaternion) := by
            ext <;> simp [π₁, w₁, a_intCast, b_intCast, c_intCast, d_intCast] <;> ring
      _ = δ := by
            rw [hsw, mul_star_self, star_mul_self, hπ, hwc, hb₁_eq]
            ext <;> simp [δ, a_intCast, b_intCast, c_intCast, d_intCast]
            · linear_combination
                (π.a * w.a - π.b * w.b - π.c * w.c + π.c * w.d - w.d * π.d - b₀) * hdet
            · linear_combination
                (π.a * w.b - w.b * π.b + π.b * w.a + π.c * w.d - π.d * w.c) * hdet
            · linear_combination
                (π.a * w.c - π.b * w.d + π.c * w.a - π.c * w.b + w.b * π.d) * hdet
            · linear_combination
                (π.a * w.d - w.d * π.b + π.b * w.c - π.c * w.b + π.d * w.a) * hdet
  have hv'₁' : π₁ * w₁ - ((f'.1.b / 2 : ℤ) : EisensteinQuaternion) ∈ normShell (3 * n) ∧
      star (π₁ * w₁ - ((f'.1.b / 2 : ℤ) : EisensteinQuaternion)) =
        -(π₁ * w₁ - ((f'.1.b / 2 : ℤ) : EisensteinQuaternion)) := by
    rw [hπ₁w₁]; exact hv'
  refine (conjSetoid (3 * n)).trans (venkovRaw_spec f' x hw₁π₁ hπ₁_norm hv'₁') ?_
  have hsub : (⟨π₁ * w₁ - ((f'.1.b / 2 : ℤ) : EisensteinQuaternion), hv'₁'⟩ :
      PureImCarrier (3 * n)) =
      ⟨π * w - ((f.1.b / 2 : ℤ) : EisensteinQuaternion), hv'f⟩ := by
    apply Subtype.ext; dsimp only; rw [hπ₁w₁, hb_div]
  rw [hsub]
  exact (conjSetoid (3 * n)).symm (venkovRaw_spec f x hwf hπ hv'f)

/-- Venkov's action of `PosDefProperClass (12 * n)` on `ConjOrbit (3 * n)`. -/
noncomputable def venkovAct {n : ℕ} [NeZero (12 * n)]
    (q : TauCeti.BinaryQuadraticForm.PosDefProperClass (12 * n)) (x : ConjOrbit (3 * n)) :
    ConjOrbit (3 * n) :=
  Quotient.lift₂ (fun f y ↦ Quotient.mk (conjSetoid (3 * n)) (venkovRaw f y))
    (fun f₁ y₁ f₂ y₂ hf hy ↦ by
      obtain ⟨γ, hγ⟩ := MulAction.orbitRel_apply.mp hf
      exact Quotient.sound ((conjSetoid (3 * n)).trans
        (venkovRaw_conj_x f₁ hy)
        (venkovRaw_sl2 γ f₂ f₁ (Subtype.ext_iff.mp hγ).symm y₂))) q x

/-- Evaluating `venkovAct` on quotient representatives. -/
theorem venkovAct_mk {n : ℕ} [NeZero (12 * n)] (f : VenkovFormSet n)
    (y : PureImCarrier (3 * n)) :
    venkovAct (Quotient.mk _ f) (Quotient.mk _ y) = Quotient.mk _ (venkovRaw f y) := rfl

end Papers.arxiv_2110_12682
