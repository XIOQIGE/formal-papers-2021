module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vasiliki Kouni and Holger Rauhut, "Spark Deficient Gabor Frames for Inverse Problems",
arXiv:2110.09296 (2021-10-13), https://arxiv.org/abs/2110.09296. Original paper copyright (c)
2021 the authors, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2110_09296.Defs

import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Zauner Matrix, Zauner Unitary, Weyl–Heisenberg Covariance, and Trace Formula

Algebraic and spectral properties of the Zauner matrix `zaunerMat` and the Zauner unitary
`zaunerUnitary` from *Spark Deficient Gabor Frames for Inverse Problems* (`arXiv:2110.09296`),
including the order-3 identity `(zaunerMat L) ^ 3 = 1`, unitarity of `zaunerUnitary L βInv θ`
for all `0 < L`, existence and unimodularity of star-window eigenvectors, Weyl–Heisenberg matrix
conjugation covariance for odd `L`, covariance of discrete Gabor atoms with lattice parameter
`(a, b) = (1, 1)`, and the nonvanishing trace identity `‖(zaunerUnitary L βInv θ).trace‖ ^ 2 = 3`
when `Odd L` and `3 ∣ L`.

## Main declarations

- Zauner matrix identities (`Papers.arxiv_2110_09296`): `zaunerMat_det`, `zaunerMat_pow_three`,
  `zaunerMat_mulVec_zero`, `zaunerMat_mulVec_one`, `zaunerFinPair`, `zaunerFinPair_def`,
  `fst_zaunerFinPair`, `snd_zaunerFinPair`, `zmod_fst_zaunerFinPair`, `zmod_snd_zaunerFinPair`.
- Root of unity and Zauner unitary (`Papers.arxiv_2110_09296`): `norm_zaunerTau`,
  `zaunerTau_sq`, `star_zaunerTau`, `star_zaunerTau_zpow`, `zaunerTau_pow_nat_of_odd`,
  `zaunerTau_zpow_modEq_of_odd`, `zaunerUnitary_eq_neg_one_of_odd`,
  `zaunerUnitary_mem_unitaryGroup`, `exists_isStarWindow`, `norm_eigenvalue_eq_one_of_isStarWindow`.
- Weyl–Heisenberg operators and Zauner covariance (`Papers.arxiv_2110_09296`): `whMatrix`,
  `whMatrix_def`, `whMatrix_apply`, `whMatrix_mulVec_discreteGaborAtom`, `zaunerPhase`,
  `zaunerPhase_def`, `norm_zaunerPhase`, `zaunerPhase_ne_zero`,
  `zaunerUnitary_mul_whMatrix_mul_conjTranspose`,
  `toEuclideanLin_zaunerUnitary_discreteGaborAtom_one_one`,
  `toEuclideanLin_zaunerUnitary_discreteGaborAtom_of_eigenvector`, `zaunerPhase_mul_ne_zero`,
  `zaunerPhase_mul_eigenvalue_ne_zero`, `zaunerUnitary_cube_mul_whMatrix_mul_conjTranspose`,
  `zaunerUnitary_cube_comm_whMatrix`, `zaunerUnitary_cube_eq_smul_one`,
  `exists_finrank_eigenspace_zaunerUnitary_ge`.
- Trace formula (`Papers.arxiv_2110_09296`): `zaunerTau_cube_of_three_dvd`,
  `norm_trace_zaunerUnitary_sq_of_odd_three_dvd`, `trace_zaunerUnitary_ne_zero_of_odd_three_dvd`.

## Source correspondence

From `bare_conf_ICCHA.tex`:

- `\eqref{sic}`: `zaunerMat_det`, `zaunerMat_pow_three`, `zaunerUnitary_mem_unitaryGroup`,
  `exists_isStarWindow`, `zaunerUnitary_cube_eq_smul_one`,
  `exists_finrank_eigenspace_zaunerUnitary_ge`.
- `` context (`g_*` eigenvectors and Zauner covariance):
  `toEuclideanLin_zaunerUnitary_discreteGaborAtom_one_one`,
  `toEuclideanLin_zaunerUnitary_discreteGaborAtom_of_eigenvector`,
  `zaunerUnitary_mul_whMatrix_mul_conjTranspose`, `norm_trace_zaunerUnitary_sq_of_odd_three_dvd`,
  `trace_zaunerUnitary_ne_zero_of_odd_three_dvd`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace ComplexConjugate Matrix

namespace Papers.arxiv_2110_09296

/-! ### Zauner matrix identities over `ZMod L` and action on `Fin L × Fin L` -/

section ZaunerMatrix

/-- The Zauner matrix over `ZMod L` has determinant `1`. -/
theorem zaunerMat_det (L : ℕ) : (zaunerMat L).det = 1 := by
  rw [Matrix.det_fin_two, zaunerMat_apply_zero_zero, zaunerMat_apply_one_one,
    zaunerMat_apply_zero_one, zaunerMat_apply_one_zero]
  ring

/-- The Zauner matrix over `ZMod L` satisfies `(zaunerMat L) ^ 3 = 1`. -/
theorem zaunerMat_pow_three (L : ℕ) : (zaunerMat L) ^ 3 = 1 := by
  rw [pow_succ, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The `0`-th coordinate of `zaunerMat L *ᵥ v` equals `-v 1`. -/
theorem zaunerMat_mulVec_zero (L : ℕ) (v : Fin 2 → ZMod L) : (zaunerMat L *ᵥ v) 0 = -v 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp

/-- The `1`-st coordinate of `zaunerMat L *ᵥ v` equals `v 0 - v 1`. -/
theorem zaunerMat_mulVec_one (L : ℕ) (v : Fin 2 → ZMod L) :
    (zaunerMat L *ᵥ v) 1 = v 0 - v 1 := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp
  ring

/-- Action of the Zauner matrix on `(p, q) : Fin L × Fin L`, representing `(-q, p - q) mod L`. -/
def zaunerFinPair {L : ℕ} (p : Fin L × Fin L) : Fin L × Fin L :=
  ⟨⟨(L - p.2.1) % L, Nat.mod_lt _ p.1.pos⟩, ⟨(L + p.1.1 - p.2.1) % L, Nat.mod_lt _ p.1.pos⟩⟩

theorem zaunerFinPair_def {L : ℕ} (p : Fin L × Fin L) :
    zaunerFinPair p =
      ⟨⟨(L - p.2.1) % L, Nat.mod_lt _ p.1.pos⟩,
        ⟨(L + p.1.1 - p.2.1) % L, Nat.mod_lt _ p.1.pos⟩⟩ := by
  rfl

@[simp, grind =]
theorem fst_zaunerFinPair {L : ℕ} (p : Fin L × Fin L) :
    (zaunerFinPair p).1 = ⟨(L - p.2.1) % L, Nat.mod_lt _ p.1.pos⟩ := by rfl

@[simp, grind =]
theorem snd_zaunerFinPair {L : ℕ} (p : Fin L × Fin L) :
    (zaunerFinPair p).2 = ⟨(L + p.1.1 - p.2.1) % L, Nat.mod_lt _ p.1.pos⟩ := by rfl

/-- Modular compatibility of `(zaunerFinPair p).1` with `-(p.2.1 : ZMod L)`. -/
theorem zmod_fst_zaunerFinPair {L : ℕ} (p : Fin L × Fin L) :
    ((zaunerFinPair p).1.1 : ZMod L) = -(p.2.1 : ZMod L) := by
  have hle : p.2.1 ≤ L := p.2.2.le
  apply eq_neg_of_add_eq_zero_left
  rw [fst_zaunerFinPair, Fin.val_mk, ZMod.natCast_mod, ← Nat.cast_add, Nat.sub_add_cancel hle,
    ZMod.natCast_self]

/-- Modular compatibility of `(zaunerFinPair p).2` with `(p.1.1 : ZMod L) - (p.2.1 : ZMod L)`. -/
theorem zmod_snd_zaunerFinPair {L : ℕ} (p : Fin L × Fin L) :
    ((zaunerFinPair p).2.1 : ZMod L) = (p.1.1 : ZMod L) - (p.2.1 : ZMod L) := by
  have hle : p.2.1 ≤ L + p.1.1 := by have := p.2.2; omega
  apply eq_sub_of_add_eq
  rw [snd_zaunerFinPair, Fin.val_mk, ZMod.natCast_mod, ← Nat.cast_add, Nat.sub_add_cancel hle,
    Nat.cast_add, ZMod.natCast_self, zero_add]

end ZaunerMatrix

/-! ### Roots of unity `zaunerTau`, unitarity of `zaunerUnitary`, and star windows -/

section ZaunerUnitary

/-- The Zauner phase base `zaunerTau L` has complex norm `1`. -/
@[simp, grind =]
theorem norm_zaunerTau (L : ℕ) : ‖zaunerTau L‖ = 1 := by
  rw [zaunerTau_def, norm_neg, show Complex.I * Real.pi / (L : ℂ) =
    ((Real.pi / (L : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- For `0 < L`, `(zaunerTau L) ^ 2 = exp (2 * π * i / L)`. -/
theorem zaunerTau_sq {L : ℕ} (hL : 0 < L) :
    (zaunerTau L) ^ 2 = Complex.exp (2 * Real.pi * Complex.I / (L : ℂ)) := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  rw [zaunerTau_def, neg_sq, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- Complex conjugation inverts `zaunerTau L`. -/
theorem star_zaunerTau (L : ℕ) : star (zaunerTau L) = (zaunerTau L)⁻¹ := by
  rw [Complex.star_def]
  exact (Complex.inv_eq_conj (norm_zaunerTau L)).symm

/-- Complex conjugation negates integer exponents of `zaunerTau L`. -/
theorem star_zaunerTau_zpow (L : ℕ) (k : ℤ) :
    star ((zaunerTau L) ^ k) = (zaunerTau L) ^ (-k) := by
  rw [star_zpow₀, star_zaunerTau, zpow_neg, inv_zpow]

/-- When `L` is odd, `(zaunerTau L) ^ L = 1`. -/
theorem zaunerTau_pow_nat_of_odd {L : ℕ} (hL : Odd L) : (zaunerTau L) ^ L = 1 := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.pos.ne'
  rw [zaunerTau_def, neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow hL, ← Complex.exp_nat_mul,
    show (L : ℂ) * (Complex.I * Real.pi / (L : ℂ)) = Real.pi * Complex.I by field_simp,
    Complex.exp_pi_mul_I]
  ring

/-- When `L` is odd, integer powers of `zaunerTau L` depend only on the residue class modulo `L`.
-/
theorem zaunerTau_zpow_modEq_of_odd {L : ℕ} (hL : Odd L) {a b : ℤ}
    (hab : a ≡ b [ZMOD (L : ℤ)]) : (zaunerTau L) ^ a = (zaunerTau L) ^ b := by
  obtain ⟨k, hk⟩ := hab.symm.dvd
  have ha : a = b + (L : ℤ) * k := by linarith
  rw [ha, zpow_add₀ (zaunerTau_ne_zero L), zpow_mul, zpow_natCast, zaunerTau_pow_nat_of_odd hL,
    one_zpow, mul_one]

/-- When `L` is odd and `((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`, `zaunerUnitary L βInv θ`
coincides with `zaunerUnitary L (-1) θ`. -/
theorem zaunerUnitary_eq_neg_one_of_odd {L : ℕ} {βInv : ℤ} {θ : ℝ} (hL : Odd L)
    (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) :
    zaunerUnitary L βInv θ = zaunerUnitary L (-1) θ := by
  have hβ_neg : βInv ≡ -1 [ZMOD (L : ℤ)] := by
    obtain ⟨k, hk⟩ := hβ.symm.dvd
    refine Int.modEq_iff_dvd.mpr ⟨k - βInv, ?_⟩
    linarith
  ext u v
  rw [zaunerUnitary_apply, zaunerUnitary_apply]
  congr 1
  exact zaunerTau_zpow_modEq_of_odd hL (hβ_neg.mul_right _)

private lemma isCoprime_of_sub_one_mul_modEq_one {L : ℕ} {βInv : ℤ}
    (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) : IsCoprime βInv (L : ℤ) := by
  obtain ⟨q, hq⟩ := hβ.symm.dvd
  exact ⟨(L : ℤ) - 1, -q, by linarith⟩

private lemma sum_exp_two_pi_I_mul_div_eq_ite {L : ℕ} (hL : 0 < L) (c : ℤ) :
    ∑ u : Fin L, Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (u.1 : ℂ) / (L : ℂ)) =
      if (L : ℤ) ∣ c then (L : ℂ) else 0 := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) / (L : ℂ))
  have hsum : (∑ u : Fin L,
      Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (u.1 : ℂ) / (L : ℂ))) =
      ∑ u ∈ Finset.range L, ζ ^ u := by
    rw [Fin.sum_univ_eq_sum_range
      (fun u ↦ Complex.exp (2 * Real.pi * Complex.I * (c : ℂ) * (u : ℂ) / (L : ℂ))) L]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [show ζ ^ u = Complex.exp ((u : ℂ) * (2 * Real.pi * Complex.I * (c : ℂ) / (L : ℂ))) by
      simpa [ζ] using (Complex.exp_nat_mul _ u).symm]
    congr 1
    ring
  rw [hsum]
  by_cases hdvd : (L : ℤ) ∣ c
  · rw [ite_eq_left hdvd]
    obtain ⟨m, rfl⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      rw [show 2 * Real.pi * Complex.I * ((L : ℤ) * m : ℤ) / (L : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp,
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · rw [ite_eq_right hdvd]
    have hζ_ne : ζ ≠ 1 := by
      intro hζ1
      rw [Complex.exp_eq_one_iff] at hζ1
      obtain ⟨m, hm⟩ := hζ1
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcz : (c : ℂ) = ((m * (L : ℤ) : ℤ) : ℂ) := by
        have hmul : 2 * Real.pi * Complex.I * (c : ℂ) =
            (2 * Real.pi * Complex.I) * ((m : ℂ) * (L : ℂ)) := by
          have := congrArg (· * (L : ℂ)) hm
          simpa [div_mul_cancel₀ _ hL0, mul_assoc, mul_left_comm, mul_comm] using this
        have h' := mul_left_cancel₀ h2pi hmul
        simpa [Int.cast_mul] using h'
      exact hdvd ⟨m, by have hcz_int : c = m * (L : ℤ) := Int.cast_inj.mp hcz; linarith⟩
    have hζ_pow : ζ ^ L = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul,
        show (L : ℂ) * (2 * Real.pi * Complex.I * (c : ℂ) / (L : ℂ)) =
          (c : ℂ) * (2 * Real.pi * Complex.I) by field_simp,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne L, hζ_pow, sub_self, zero_div]

private lemma star_exp_I_mul_div_sqrt_mul (L : ℕ) (θ : ℝ) :
    star (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) *
        (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) =
      (L : ℂ)⁻¹ := by
  have hsqrt : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg L), Complex.ofReal_natCast]
  have hexp : star (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    simp
  rw [Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.star_def]
  calc (star (Complex.exp (Complex.I * (θ : ℂ))) / (Real.sqrt L : ℂ)) *
        (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ))
      = (star (Complex.exp (Complex.I * (θ : ℂ))) * Complex.exp (Complex.I * (θ : ℂ))) /
          ((Real.sqrt L : ℂ) * (Real.sqrt L : ℂ)) := by ring
    _ = 1 / (L : ℂ) := by rw [hexp, hsqrt]
    _ = (L : ℂ)⁻¹ := one_div (L : ℂ)

private lemma dvd_sub_fin_iff_eq {L : ℕ} {v w : Fin L} :
    (L : ℤ) ∣ ((v.1 : ℤ) - (w.1 : ℤ)) ↔ v = w := by
  constructor
  · rintro ⟨t, ht⟩
    have hv : (0 : ℤ) ≤ v.1 ∧ (v.1 : ℤ) < L := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr v.2⟩
    have hw : (0 : ℤ) ≤ w.1 ∧ (w.1 : ℤ) < L := ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr w.2⟩
    have ht0 : t = 0 := by nlinarith
    have hvw : (v.1 : ℤ) = (w.1 : ℤ) := sub_eq_zero.mp (by rw [ht, ht0, mul_zero])
    exact Fin.ext (Int.ofNat.inj hvw)
  · rintro rfl
    simp

/-- For all `0 < L` and `((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`, `zaunerUnitary L βInv θ`
belongs to the unitary group `Matrix.unitaryGroup (Fin L) ℂ`. -/
theorem zaunerUnitary_mem_unitaryGroup {L : ℕ} (hL : 0 < L) {βInv : ℤ}
    (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ) :
    zaunerUnitary L βInv θ ∈ Matrix.unitaryGroup (Fin L) ℂ := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hcop : IsCoprime βInv (L : ℤ) := isCoprime_of_sub_one_mul_modEq_one hβ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext v w
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (u : Fin L) :
      (zaunerUnitary L βInv θ)ᴴ v u * zaunerUnitary L βInv θ u w =
        (L : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
          ((βInv * ((v.1 : ℤ) - (w.1 : ℤ)) : ℤ) : ℂ) * (u.1 : ℂ) / (L : ℂ)) := by
    rw [Matrix.conjTranspose_apply, zaunerUnitary_apply, zaunerUnitary_apply, star_mul',
      show
        (star (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) *
          star ((zaunerTau L) ^
          (βInv * (((L : ℤ) - 1) * (u.1 : ℤ) ^ 2 - 2 * (u.1 : ℤ) * (v.1 : ℤ))))) *
        ((Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) *
          (zaunerTau L) ^
          (βInv * (((L : ℤ) - 1) * (u.1 : ℤ) ^ 2 - 2 * (u.1 : ℤ) * (w.1 : ℤ)))) =
        (star (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) *
          (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ))) *
        (star ((zaunerTau L) ^
          (βInv * (((L : ℤ) - 1) * (u.1 : ℤ) ^ 2 - 2 * (u.1 : ℤ) * (v.1 : ℤ)))) *
          (zaunerTau L) ^
          (βInv * (((L : ℤ) - 1) * (u.1 : ℤ) ^ 2 - 2 * (u.1 : ℤ) * (w.1 : ℤ)))) by ring,
      star_exp_I_mul_div_sqrt_mul L θ, star_zaunerTau_zpow, ← zpow_add₀ (zaunerTau_ne_zero L),
      show -(βInv * (((L : ℤ) - 1) * (u.1 : ℤ) ^ 2 - 2 * (u.1 : ℤ) * (v.1 : ℤ))) +
          βInv * (((L : ℤ) - 1) * (u.1 : ℤ) ^ 2 - 2 * (u.1 : ℤ) * (w.1 : ℤ)) =
        2 * (βInv * ((v.1 : ℤ) - (w.1 : ℤ)) * (u.1 : ℤ)) by ring,
      zpow_mul, show (zaunerTau L) ^ (2 : ℤ) = (zaunerTau L) ^ 2 by rfl, zaunerTau_sq hL,
      ← Complex.exp_int_mul]
    congr 2
    push_cast
    ring
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.mul_sum,
    sum_exp_two_pi_I_mul_div_eq_ite hL]
  have hdvd_iff : (L : ℤ) ∣ βInv * ((v.1 : ℤ) - (w.1 : ℤ)) ↔ v = w := by
    rw [← dvd_sub_fin_iff_eq (L := L) (v := v) (w := w)]
    exact ⟨fun hd ↦ hcop.symm.dvd_of_dvd_mul_left hd, fun hd ↦ dvd_mul_of_dvd_right hd βInv⟩
  by_cases hvw : v = w
  · rw [ite_eq_left (hdvd_iff.mpr hvw), ite_eq_left hvw, inv_mul_cancel₀ hL0]
  · rw [ite_eq_right hvw, ite_eq_right (mt hdvd_iff.mp hvw), mul_zero]

/-- For every `0 < L`, `βInv : ℤ`, and `θ : ℝ`, there exists a star window `g` for `(L, βInv, θ)`.
-/
theorem exists_isStarWindow {L : ℕ} (hL : 0 < L) (βInv : ℤ) (θ : ℝ) :
    ∃ g : EuclideanSpace ℂ (Fin L), IsStarWindow βInv θ g := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨μ, hμ⟩ :=
    Module.End.exists_eigenvalue (Matrix.toEuclideanLin (zaunerUnitary L βInv θ))
  obtain ⟨g, hg⟩ := hμ.exists_hasEigenvector
  exact ⟨g, isStarWindow_iff_exists_hasEigenvector.mpr ⟨μ, hg⟩⟩

/-- Any eigenvalue `μ` of `zaunerUnitary L βInv θ` has norm `1` when `0 < L` and
`((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`. -/
theorem norm_eigenvalue_eq_one_of_isStarWindow {L : ℕ} {βInv : ℤ} {θ : ℝ}
    {g : EuclideanSpace ℂ (Fin L)} {μ : ℂ} (hL : 0 < L)
    (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (hg : g ≠ 0)
    (heig : (zaunerUnitary L βInv θ).mulVec g.ofLp = μ • g.ofLp) : ‖μ‖ = 1 := by
  let U : Matrix.unitaryGroup (Fin L) ℂ :=
    ⟨zaunerUnitary L βInv θ, zaunerUnitary_mem_unitaryGroup hL hβ θ⟩
  let x : EuclideanSpace ℂ (Fin L) := WithLp.toLp 2 (U.1 *ᵥ g.ofLp)
  have hx_eig : x = μ • g := PiLp.ext fun i ↦ congrFun heig i
  have hnorm_sq : ‖x‖ ^ 2 = ‖g‖ ^ 2 := by
    have hinner : ⟪x, x⟫_ℂ = ⟪g, g⟫_ℂ := by
      have hunit : U.1ᴴ * U.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp U.2)
      have hdot : star (U.1 *ᵥ g.ofLp) ⬝ᵥ (U.1 *ᵥ g.ofLp) = star g.ofLp ⬝ᵥ g.ofLp := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunit,
          Matrix.vecMul_one]
      simpa only [x, PiLp.inner_apply, RCLike.inner_apply, Complex.star_def, dotProduct,
        Pi.star_apply, mul_comm] using hdot
    have hreal := congrArg RCLike.re hinner
    simpa only [inner_self_eq_norm_sq] using hreal
  have hnorm_eq : ‖x‖ = ‖g‖ := by
    have := congrArg Real.sqrt hnorm_sq
    simpa [Real.sqrt_sq (norm_nonneg _)] using this
  rw [hx_eig, norm_smul] at hnorm_eq
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hg) (by simpa using hnorm_eq)

end ZaunerUnitary

/-! ### Weyl–Heisenberg matrices and Zauner covariance for odd `L` -/

section WeylHeisenberg

/-- The Weyl–Heisenberg time-frequency shift matrix `W_{p, q} = M_q T_p` on `ℂ^L`, with `(l, r)`
entry `exp (2π i q l / L)` when `r ≡ l - p (mod L)` and `0` otherwise. -/
noncomputable def whMatrix (L : ℕ) (p q : ℤ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun l r ↦
    if (r.1 : ZMod L) = (l.1 : ZMod L) - (p : ZMod L) then
      Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (l.1 : ℂ) / (L : ℂ))
    else 0

theorem whMatrix_def (L : ℕ) (p q : ℤ) :
    whMatrix L p q = Matrix.of fun l r ↦
      if (r.1 : ZMod L) = (l.1 : ZMod L) - (p : ZMod L) then
        Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (l.1 : ℂ) / (L : ℂ))
      else 0 := by rfl

@[simp, grind =]
theorem whMatrix_apply (L : ℕ) (p q : ℤ) (l r : Fin L) :
    whMatrix L p q l r =
      if (r.1 : ZMod L) = (l.1 : ZMod L) - (p : ZMod L) then
        Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (l.1 : ℂ) / (L : ℂ))
      else 0 := by rfl

private lemma fin_eq_of_zmod_eq {L : ℕ} {x y : Fin L}
    (h : (x.1 : ZMod L) = (y.1 : ZMod L)) : x = y := by
  have : NeZero L := ⟨x.pos.ne'⟩
  ext
  have hval := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] using hval

/-- Applying `whMatrix L n.1 m.1` to `g` yields the `(1, 1)`-lattice discrete Gabor atom
`discreteGaborAtom g 1 1 n m`. -/
theorem whMatrix_mulVec_discreteGaborAtom {L : ℕ} (g : EuclideanSpace ℂ (Fin L))
    (n m : Fin L) :
    WithLp.toLp 2 ((whMatrix L n.1 m.1).mulVec g.ofLp) =
      discreteGaborAtom g 1 1 (Fin.cast (Nat.div_one L).symm n)
        (Fin.cast (Nat.div_one L).symm m) := by
  refine PiLp.ext fun l ↦ ?_
  rw [discreteGaborAtom_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
  rw [Matrix.mulVec, dotProduct]
  have hsingle : ∀ r ∈ Finset.univ, r ≠ shiftIdx l n.1 → whMatrix L n.1 m.1 l r * g r = 0 := by
    intro r _ hr
    have hz : (r.1 : ZMod L) ≠ (l.1 : ZMod L) - ((n.1 : ℤ) : ZMod L) := by
      intro heq
      apply hr
      apply fin_eq_of_zmod_eq
      rw [zmod_shiftIdx]
      simpa using heq
    rw [whMatrix_apply, ite_eq_right hz, zero_mul]
  rw [Finset.sum_eq_single (shiftIdx l n.1) hsingle (by simp)]
  have hz_eq : ((shiftIdx l n.1).1 : ZMod L) = (l.1 : ZMod L) - ((n.1 : ℤ) : ZMod L) := by
    rw [zmod_shiftIdx]
    simp
  rw [whMatrix_apply, ite_eq_left hz_eq]
  simp

/-- The Zauner covariance phase factor `τ ^ (2 * q * p - q ^ 2)`. -/
noncomputable def zaunerPhase (L : ℕ) (p q : ℤ) : ℂ :=
  (zaunerTau L) ^ (2 * q * p - q ^ 2)

theorem zaunerPhase_def (L : ℕ) (p q : ℤ) :
    zaunerPhase L p q = (zaunerTau L) ^ (2 * q * p - q ^ 2) := by rfl

/-- The Zauner covariance phase factor `zaunerPhase L p q` has norm `1`. -/
@[simp, grind =]
theorem norm_zaunerPhase (L : ℕ) (p q : ℤ) : ‖zaunerPhase L p q‖ = 1 := by
  rw [zaunerPhase_def, norm_zpow, norm_zaunerTau, one_zpow]

/-- The Zauner covariance phase factor `zaunerPhase L p q` is always nonzero. -/
theorem zaunerPhase_ne_zero (L : ℕ) (p q : ℤ) : zaunerPhase L p q ≠ 0 := by
  rw [zaunerPhase_def]
  exact zpow_ne_zero _ (zaunerTau_ne_zero L)

private lemma zaunerUnitary_neg_one_apply {L : ℕ} (hL : Odd L) (θ : ℝ) (u v : Fin L) :
    zaunerUnitary L (-1) θ u v =
      (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) *
        (zaunerTau L) ^ ((u.1 : ℤ) ^ 2 + 2 * (u.1 : ℤ) * (v.1 : ℤ)) := by
  rw [zaunerUnitary_apply]
  congr 1
  apply zaunerTau_zpow_modEq_of_odd hL
  exact Int.modEq_iff_dvd.mpr ⟨(u.1 : ℤ) ^ 2, by ring⟩

private lemma whMatrix_congr {L : ℕ} (hL : 0 < L) {p₁ p₂ q₁ q₂ : ℤ}
    (hp : p₁ ≡ p₂ [ZMOD (L : ℤ)]) (hq : q₁ ≡ q₂ [ZMOD (L : ℤ)]) :
    whMatrix L p₁ q₁ = whMatrix L p₂ q₂ := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hpz : (p₁ : ZMod L) = (p₂ : ZMod L) := (ZMod.intCast_eq_intCast_iff p₁ p₂ L).mpr hp
  obtain ⟨k, hk⟩ := hq.symm.dvd
  have hq_eq : q₁ = q₂ + k * (L : ℤ) := by linarith
  ext l r
  rw [whMatrix_apply, whMatrix_apply, hpz]
  split_ifs with h
  · rw [hq_eq, show 2 * Real.pi * Complex.I * ((q₂ + k * (L : ℤ) : ℤ) : ℂ) * (l.1 : ℂ) /
          (L : ℂ) =
        2 * Real.pi * Complex.I * (q₂ : ℂ) * (l.1 : ℂ) / (L : ℂ) +
          ((k * (l.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rfl

/-- When `L` is odd and `((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`, conjugating `whMatrix L p q`
by `zaunerUnitary L βInv θ` produces `zaunerPhase L p q • whMatrix L (-q) (p - q)`. -/
theorem zaunerUnitary_mul_whMatrix_mul_conjTranspose {L : ℕ} (hL : Odd L) {βInv : ℤ}
    (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ) (p q : ℤ) :
    zaunerUnitary L βInv θ * whMatrix L p q * (zaunerUnitary L βInv θ)ᴴ =
      zaunerPhase L p q • whMatrix L (-q) (p - q) := by
  have hL_pos : 0 < L := hL.pos
  have : NeZero L := ⟨hL_pos.ne'⟩
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  rw [zaunerUnitary_eq_neg_one_of_odd hL hβ]
  ext u w
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  let r₀ : Fin L → Fin L := fun l ↦ ⟨((l.1 : ZMod L) - (p : ZMod L)).val, ZMod.val_lt _⟩
  have hr₀_zmod (l : Fin L) : ((r₀ l).1 : ZMod L) = (l.1 : ZMod L) - (p : ZMod L) := by
    simp [r₀]
  have hr₀_modEq (l : Fin L) : ((r₀ l).1 : ℤ) ≡ (l.1 : ℤ) - p [ZMOD (L : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa [Int.cast_natCast] using hr₀_zmod l
  have hinner (l : Fin L) :
      (∑ r : Fin L, zaunerUnitary L (-1) θ u l * whMatrix L p q l r *
          star (zaunerUnitary L (-1) θ w r)) =
        (L : ℂ)⁻¹ * (zaunerTau L) ^ ((u.1 : ℤ) ^ 2 - (w.1 : ℤ) ^ 2 + 2 * (w.1 : ℤ) * p) *
          Complex.exp (2 * Real.pi * Complex.I *
            (((u.1 : ℤ) + q - (w.1 : ℤ) : ℤ) : ℂ) * (l.1 : ℂ) / (L : ℂ)) := by
    have hzero : ∀ r ∈ Finset.univ, r ≠ r₀ l →
        zaunerUnitary L (-1) θ u l * whMatrix L p q l r * star (zaunerUnitary L (-1) θ w r) = 0 :=
      fun r _ hr ↦ by
        have hz : (r.1 : ZMod L) ≠ (l.1 : ZMod L) - (p : ZMod L) := fun h ↦
          hr (fin_eq_of_zmod_eq (h.trans (hr₀_zmod l).symm))
        simp [whMatrix_apply, hz]
    rw [Finset.sum_eq_single (r₀ l) hzero (by simp), whMatrix_apply, ite_eq_left (hr₀_zmod l),
      zaunerUnitary_neg_one_apply hL θ u l, zaunerUnitary_neg_one_apply hL θ w (r₀ l),
      star_mul', star_zaunerTau_zpow]
    have hwh : Complex.exp (2 * Real.pi * Complex.I * (q : ℂ) * (l.1 : ℂ) / (L : ℂ)) =
        (zaunerTau L) ^ (2 * q * (l.1 : ℤ)) := by
      rw [show (2 * q * (l.1 : ℤ) : ℤ) = 2 * (q * (l.1 : ℤ)) by ring, zpow_mul,
        show (zaunerTau L) ^ (2 : ℤ) = (zaunerTau L) ^ 2 by rfl, zaunerTau_sq hL_pos,
        ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    have hcongr : (zaunerTau L) ^ (-((w.1 : ℤ) ^ 2 + 2 * (w.1 : ℤ) * ((r₀ l).1 : ℤ))) =
        (zaunerTau L) ^ (-((w.1 : ℤ) ^ 2 + 2 * (w.1 : ℤ) * ((l.1 : ℤ) - p))) := by
      apply zaunerTau_zpow_modEq_of_odd hL
      exact (((hr₀_modEq l).mul_left (2 * (w.1 : ℤ))).add_left ((w.1 : ℤ) ^ 2)).neg
    have hexp_l : Complex.exp (2 * Real.pi * Complex.I *
          (((u.1 : ℤ) + q - (w.1 : ℤ) : ℤ) : ℂ) * (l.1 : ℂ) / (L : ℂ)) =
        (zaunerTau L) ^ (2 * (((u.1 : ℤ) + q - (w.1 : ℤ)) * (l.1 : ℤ))) := by
      rw [zpow_mul, show (zaunerTau L) ^ (2 : ℤ) = (zaunerTau L) ^ 2 by rfl, zaunerTau_sq hL_pos,
        ← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    rw [hwh, hcongr, hexp_l]
    calc ((Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) *
            (zaunerTau L) ^ ((u.1 : ℤ) ^ 2 + 2 * (u.1 : ℤ) * (l.1 : ℤ))) *
          (zaunerTau L) ^ (2 * q * (l.1 : ℤ)) *
          (star (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) *
            (zaunerTau L) ^ (-((w.1 : ℤ) ^ 2 + 2 * (w.1 : ℤ) * ((l.1 : ℤ) - p))))
        = (star (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) *
            (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ))) *
          ((zaunerTau L) ^ ((u.1 : ℤ) ^ 2 + 2 * (u.1 : ℤ) * (l.1 : ℤ)) *
            (zaunerTau L) ^ (2 * q * (l.1 : ℤ)) *
            (zaunerTau L) ^ (-((w.1 : ℤ) ^ 2 + 2 * (w.1 : ℤ) * ((l.1 : ℤ) - p)))) := by ring
      _ = (L : ℂ)⁻¹ *
          (zaunerTau L) ^ (((u.1 : ℤ) ^ 2 - (w.1 : ℤ) ^ 2 + 2 * (w.1 : ℤ) * p) +
            2 * (((u.1 : ℤ) + q - (w.1 : ℤ)) * (l.1 : ℤ))) := by
          rw [star_exp_I_mul_div_sqrt_mul L θ, ← zpow_add₀ (zaunerTau_ne_zero L),
            ← zpow_add₀ (zaunerTau_ne_zero L)]
          congr 2
          ring
      _ = (L : ℂ)⁻¹ * (zaunerTau L) ^ ((u.1 : ℤ) ^ 2 - (w.1 : ℤ) ^ 2 + 2 * (w.1 : ℤ) * p) *
          (zaunerTau L) ^ (2 * (((u.1 : ℤ) + q - (w.1 : ℤ)) * (l.1 : ℤ))) := by
          rw [zpow_add₀ (zaunerTau_ne_zero L)]
          ring
  simp_rw [hinner, ← Finset.mul_sum, sum_exp_two_pi_I_mul_div_eq_ite hL_pos]
  have hdvd_iff : (L : ℤ) ∣ (u.1 : ℤ) + q - (w.1 : ℤ) ↔
      (w.1 : ZMod L) = (u.1 : ZMod L) - ((-q : ℤ) : ZMod L) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    constructor
    · intro h
      linear_combination -h
    · intro h
      linear_combination -h
  by_cases hcond : (w.1 : ZMod L) = (u.1 : ZMod L) - ((-q : ℤ) : ZMod L)
  · have hdvd : (L : ℤ) ∣ (u.1 : ℤ) + q - (w.1 : ℤ) := hdvd_iff.mpr hcond
    rw [ite_eq_left hdvd, whMatrix_apply, ite_eq_left hcond, mul_assoc, mul_comm _ (L : ℂ),
      ← mul_assoc, inv_mul_cancel₀ hL0, one_mul]
    have hw_mod : (w.1 : ℤ) ≡ (u.1 : ℤ) + q [ZMOD (L : ℤ)] :=
      Int.modEq_iff_dvd.mpr hdvd
    have hexp_mod : (u.1 : ℤ) ^ 2 - (w.1 : ℤ) ^ 2 + 2 * (w.1 : ℤ) * p ≡
        (2 * q * p - q ^ 2) + 2 * ((p - q) * (u.1 : ℤ)) [ZMOD (L : ℤ)] := by
      have h1 : (u.1 : ℤ) ^ 2 - (w.1 : ℤ) ^ 2 + 2 * (w.1 : ℤ) * p ≡
          (u.1 : ℤ) ^ 2 - ((u.1 : ℤ) + q) ^ 2 + 2 * ((u.1 : ℤ) + q) * p [ZMOD (L : ℤ)] :=
        ((Int.ModEq.refl _).sub (hw_mod.pow 2)).add ((hw_mod.mul_left 2).mul_right p)
      convert h1 using 1
      ring
    rw [zaunerTau_zpow_modEq_of_odd hL hexp_mod, zpow_add₀ (zaunerTau_ne_zero L),
      ← zaunerPhase_def, zpow_mul, show (zaunerTau L) ^ (2 : ℤ) = (zaunerTau L) ^ 2 by rfl,
      zaunerTau_sq hL_pos, ← Complex.exp_int_mul]
    congr 2
    push_cast
    ring
  · have hndvd : ¬ (L : ℤ) ∣ (u.1 : ℤ) + q - (w.1 : ℤ) := mt hdvd_iff.mp hcond
    rw [ite_eq_right hndvd, whMatrix_apply, ite_eq_right hcond, mul_zero, mul_zero]

/-- Covariance of `zaunerUnitary` on `(1, 1)`-lattice discrete Gabor atoms for odd `L` and
`((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`. -/
theorem toEuclideanLin_zaunerUnitary_discreteGaborAtom_one_one {L : ℕ} (hL : Odd L) {βInv : ℤ}
    (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ) (g : EuclideanSpace ℂ (Fin L))
    (p q : Fin L) :
    Matrix.toEuclideanLin (zaunerUnitary L βInv θ)
        (discreteGaborAtom g 1 1
          (Fin.cast (Nat.div_one L).symm p) (Fin.cast (Nat.div_one L).symm q)) =
      zaunerPhase L p.1 q.1 •
        discreteGaborAtom (WithLp.toLp 2 ((zaunerUnitary L βInv θ).mulVec g.ofLp)) 1 1
          (Fin.cast (Nat.div_one L).symm (zaunerFinPair (p, q)).1)
          (Fin.cast (Nat.div_one L).symm (zaunerFinPair (p, q)).2) := by
  have hL_pos : 0 < L := hL.pos
  let U := zaunerUnitary L βInv θ
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin L) ℂ :=
    zaunerUnitary_mem_unitaryGroup hL_pos hβ θ
  have hU_unit : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hcov : U * whMatrix L p.1 q.1 =
      (zaunerPhase L p.1 q.1 • whMatrix L (-q.1) (p.1 - q.1)) * U := by
    calc U * whMatrix L p.1 q.1
        = U * whMatrix L p.1 q.1 * (Uᴴ * U) := by rw [hU_unit, Matrix.mul_one]
      _ = (U * whMatrix L p.1 q.1 * Uᴴ) * U := by simp only [Matrix.mul_assoc]
      _ = (zaunerPhase L p.1 q.1 • whMatrix L (-q.1) (p.1 - q.1)) * U := by
          rw [zaunerUnitary_mul_whMatrix_mul_conjTranspose hL hβ θ p.1 q.1]
  have hwh_congr : whMatrix L (-(q.1 : ℤ)) ((p.1 : ℤ) - (q.1 : ℤ)) =
      whMatrix L ((zaunerFinPair (p, q)).1.1 : ℤ) ((zaunerFinPair (p, q)).2.1 : ℤ) := by
    apply whMatrix_congr hL_pos
    · rw [← ZMod.intCast_eq_intCast_iff, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]
      exact (zmod_fst_zaunerFinPair (p, q)).symm
    · rw [← ZMod.intCast_eq_intCast_iff, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
        Int.cast_natCast]
      exact (zmod_snd_zaunerFinPair (p, q)).symm
  rw [← whMatrix_mulVec_discreteGaborAtom g p q,
    ← whMatrix_mulVec_discreteGaborAtom (WithLp.toLp 2 (U.mulVec g.ofLp))
      (zaunerFinPair (p, q)).1 (zaunerFinPair (p, q)).2]
  refine PiLp.ext fun i ↦ ?_
  rw [Matrix.toLpLin_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.mulVec_mulVec, hcov, Matrix.smul_mul,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, hwh_congr]

/-- Covariance of `zaunerUnitary` on `(1, 1)`-lattice discrete Gabor atoms when `g` is an
eigenvector of `zaunerUnitary L βInv θ` with eigenvalue `μ`. -/
theorem toEuclideanLin_zaunerUnitary_discreteGaborAtom_of_eigenvector {L : ℕ} (hL : Odd L)
    {βInv : ℤ} (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) {θ : ℝ}
    {g : EuclideanSpace ℂ (Fin L)} {μ : ℂ}
    (heig : (zaunerUnitary L βInv θ).mulVec g.ofLp = μ • g.ofLp) (p q : Fin L) :
    Matrix.toEuclideanLin (zaunerUnitary L βInv θ)
        (discreteGaborAtom g 1 1
          (Fin.cast (Nat.div_one L).symm p) (Fin.cast (Nat.div_one L).symm q)) =
      (zaunerPhase L p.1 q.1 * μ) •
        discreteGaborAtom g 1 1
          (Fin.cast (Nat.div_one L).symm (zaunerFinPair (p, q)).1)
          (Fin.cast (Nat.div_one L).symm (zaunerFinPair (p, q)).2) := by
  rw [toEuclideanLin_zaunerUnitary_discreteGaborAtom_one_one hL hβ θ g p q, heig]
  have hsmul :
      discreteGaborAtom (WithLp.toLp 2 (μ • g.ofLp)) 1 1
          (Fin.cast (Nat.div_one L).symm (zaunerFinPair (p, q)).1)
          (Fin.cast (Nat.div_one L).symm (zaunerFinPair (p, q)).2) =
        μ • discreteGaborAtom g 1 1
          (Fin.cast (Nat.div_one L).symm (zaunerFinPair (p, q)).1)
          (Fin.cast (Nat.div_one L).symm (zaunerFinPair (p, q)).2) :=
    PiLp.ext fun l ↦ by
      simp only [discreteGaborAtom_apply, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply]
      ring
  rw [hsmul, smul_smul]

/-- For any nonzero scalar `μ`, the combined covariance factor `zaunerPhase L p q * μ` is nonzero.
-/
theorem zaunerPhase_mul_ne_zero (L : ℕ) (p q : ℤ) {μ : ℂ} (hμ : μ ≠ 0) :
    zaunerPhase L p q * μ ≠ 0 :=
  mul_ne_zero (zaunerPhase_ne_zero L p q) hμ

/-- For a nonzero eigenvector `g` of `zaunerUnitary L βInv θ` with eigenvalue `μ` (under `0 < L` and
`((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`), `zaunerPhase L p q * μ ≠ 0`. -/
theorem zaunerPhase_mul_eigenvalue_ne_zero {L : ℕ} (hL : 0 < L) {βInv : ℤ}
    (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) {θ : ℝ} {g : EuclideanSpace ℂ (Fin L)}
    {μ : ℂ} (hg : g ≠ 0) (heig : (zaunerUnitary L βInv θ).mulVec g.ofLp = μ • g.ofLp)
    (p q : ℤ) : zaunerPhase L p q * μ ≠ 0 := by
  have hnorm := norm_eigenvalue_eq_one_of_isStarWindow hL hβ hg heig
  have hμ : μ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  exact zaunerPhase_mul_ne_zero L p q hμ

/-- Conjugating `whMatrix L p q` by `(zaunerUnitary L βInv θ) ^ 3` returns `whMatrix L p q` when
`L` is odd and `((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`. -/
theorem zaunerUnitary_cube_mul_whMatrix_mul_conjTranspose {L : ℕ} (hL : Odd L) {βInv : ℤ}
    (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ) (p q : ℤ) :
    (zaunerUnitary L βInv θ) ^ 3 * whMatrix L p q * ((zaunerUnitary L βInv θ) ^ 3)ᴴ =
      whMatrix L p q := by
  let U := zaunerUnitary L βInv θ
  have hc1 := zaunerUnitary_mul_whMatrix_mul_conjTranspose hL hβ θ p q
  have hc2 := zaunerUnitary_mul_whMatrix_mul_conjTranspose hL hβ θ (-q) (p - q)
  have hc3 := zaunerUnitary_mul_whMatrix_mul_conjTranspose hL hβ θ (-(p - q)) (-q - (p - q))
  have hpow3 : U ^ 3 = U * (U * U) := pow_three U
  have hconj3 : (U * (U * U))ᴴ = Uᴴ * Uᴴ * Uᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hphase :
      zaunerPhase L p q * zaunerPhase L (-q) (p - q) *
          zaunerPhase L (-(p - q)) (-q - (p - q)) = 1 := by
    simp only [zaunerPhase_def, ← zpow_add₀ (zaunerTau_ne_zero L)]
    rw [show (2 * q * p - q ^ 2) + (2 * (p - q) * (-q) - (p - q) ^ 2) +
        (2 * (-q - (p - q)) * (-(p - q)) - (-q - (p - q)) ^ 2) = 0 by ring, zpow_zero]
  have hwh_id : whMatrix L (-(-q - (p - q))) (-(p - q) - (-q - (p - q))) = whMatrix L p q := by
    rw [show -(-q - (p - q)) = p by ring, show -(p - q) - (-q - (p - q)) = q by ring]
  change U ^ 3 * whMatrix L p q * (U ^ 3)ᴴ = whMatrix L p q
  calc U ^ 3 * whMatrix L p q * (U ^ 3)ᴴ
      = (U * (U * U)) * whMatrix L p q * (U * (U * U))ᴴ := by rw [hpow3]
    _ = (U * (U * U)) * whMatrix L p q * (Uᴴ * Uᴴ * Uᴴ) := by rw [hconj3]
    _ = U * (U * (U * whMatrix L p q * Uᴴ) * Uᴴ) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (U * (zaunerPhase L p q • whMatrix L (-q) (p - q)) * Uᴴ) * Uᴴ := by
        rw [hc1]
    _ = zaunerPhase L p q • (U * (U * whMatrix L (-q) (p - q) * Uᴴ) * Uᴴ) := by
        simp only [Matrix.mul_smul, Matrix.smul_mul]
    _ = (zaunerPhase L p q * zaunerPhase L (-q) (p - q)) •
          (U * whMatrix L (-(p - q)) (-q - (p - q)) * Uᴴ) := by
        rw [hc2]
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    _ = (zaunerPhase L p q * zaunerPhase L (-q) (p - q) *
          zaunerPhase L (-(p - q)) (-q - (p - q))) •
          whMatrix L (-(-q - (p - q))) (-(p - q) - (-q - (p - q))) := by
        rw [hc3, smul_smul, mul_assoc]
    _ = whMatrix L p q := by
        rw [hphase, hwh_id, one_smul]

/-- `(zaunerUnitary L βInv θ) ^ 3` commutes with every Weyl–Heisenberg matrix `whMatrix L p q`
when `L` is odd and `((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`. -/
theorem zaunerUnitary_cube_comm_whMatrix {L : ℕ} (hL : Odd L) {βInv : ℤ}
    (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ) (p q : ℤ) :
    (zaunerUnitary L βInv θ) ^ 3 * whMatrix L p q =
      whMatrix L p q * (zaunerUnitary L βInv θ) ^ 3 := by
  let U := zaunerUnitary L βInv θ
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin L) ℂ :=
    zaunerUnitary_mem_unitaryGroup hL.pos hβ θ
  have hU3_mem : U ^ 3 ∈ Matrix.unitaryGroup (Fin L) ℂ := pow_mem hU_mem 3
  have hU3_unit : (U ^ 3)ᴴ * U ^ 3 = 1 := Matrix.mem_unitaryGroup_iff'.mp hU3_mem
  calc U ^ 3 * whMatrix L p q
      = (U ^ 3 * whMatrix L p q) * ((U ^ 3)ᴴ * U ^ 3) := by rw [hU3_unit, Matrix.mul_one]
    _ = (U ^ 3 * whMatrix L p q * (U ^ 3)ᴴ) * U ^ 3 := by simp only [Matrix.mul_assoc]
    _ = whMatrix L p q * U ^ 3 := by
        rw [zaunerUnitary_cube_mul_whMatrix_mul_conjTranspose hL hβ θ p q]

/-- Projective order-3 property of the Zauner unitary: for odd `L` and
`((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`, `(zaunerUnitary L βInv θ) ^ 3 = c • 1` for some
unimodular scalar `c : ℂ`. -/
theorem zaunerUnitary_cube_eq_smul_one {L : ℕ} (hL : Odd L) {βInv : ℤ}
    (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (zaunerUnitary L βInv θ) ^ 3 = c • (1 : Matrix (Fin L) (Fin L) ℂ) := by
  have hL_pos : 0 < L := hL.pos
  have : NeZero L := ⟨hL_pos.ne'⟩
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  let M := (zaunerUnitary L βInv θ) ^ 3
  have hcomm01 : M * whMatrix L 0 1 = whMatrix L 0 1 * M :=
    zaunerUnitary_cube_comm_whMatrix hL hβ θ 0 1
  have hcomm10 : M * whMatrix L 1 0 = whMatrix L 1 0 * M :=
    zaunerUnitary_cube_comm_whMatrix hL hβ θ 1 0
  have hoff : ∀ u v : Fin L, u ≠ v → M u v = 0 := by
    intro u v huv
    have hmul := congrArg (fun A : Matrix (Fin L) (Fin L) ℂ ↦ A u v) hcomm01
    have hlhs : (M * whMatrix L 0 1) u v =
        M u v * Complex.exp (2 * Real.pi * Complex.I * (v.1 : ℂ) / (L : ℂ)) := by
      rw [Matrix.mul_apply]
      have hzero : ∀ r ∈ Finset.univ, r ≠ v → M u r * whMatrix L 0 1 r v = 0 := by
        intro r _ hrv
        have hz : (v.1 : ZMod L) ≠ (r.1 : ZMod L) - ((0 : ℤ) : ZMod L) := fun h ↦
          hrv (fin_eq_of_zmod_eq (by simpa using h.symm))
        rw [whMatrix_apply, ite_eq_right hz, mul_zero]
      rw [Finset.sum_eq_single v hzero (by simp), whMatrix_apply, ite_eq_left (by simp)]
      simp
    have hrhs : (whMatrix L 0 1 * M) u v =
        Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) / (L : ℂ)) * M u v := by
      rw [Matrix.mul_apply]
      have hzero : ∀ r ∈ Finset.univ, r ≠ u → whMatrix L 0 1 u r * M r v = 0 := by
        intro r _ hru
        have hz : (r.1 : ZMod L) ≠ (u.1 : ZMod L) - ((0 : ℤ) : ZMod L) := fun h ↦
          hru (fin_eq_of_zmod_eq (by simpa using h))
        rw [whMatrix_apply, ite_eq_right hz, zero_mul]
      rw [Finset.sum_eq_single u hzero (by simp), whMatrix_apply, ite_eq_left (by simp)]
      simp
    rw [hlhs, hrhs] at hmul
    have hdiff : Complex.exp (2 * Real.pi * Complex.I * (v.1 : ℂ) / (L : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) / (L : ℂ)) ≠ 0 := by
      intro heq
      have hexp :
          Complex.exp (2 * Real.pi * Complex.I * ((v.1 : ℂ) - (u.1 : ℂ)) / (L : ℂ)) = 1 := by
        rw [show 2 * Real.pi * Complex.I * ((v.1 : ℂ) - (u.1 : ℂ)) / (L : ℂ) =
            2 * Real.pi * Complex.I * (v.1 : ℂ) / (L : ℂ) -
              2 * Real.pi * Complex.I * (u.1 : ℂ) / (L : ℂ) by ring,
          Complex.exp_sub, sub_eq_zero.mp heq, div_self (Complex.exp_ne_zero _)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
      have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul2 : (2 * Real.pi * Complex.I) * ((((v.1 : ℤ) - (u.1 : ℤ) : ℤ) : ℂ)) =
          (2 * Real.pi * Complex.I) * (((k * (L : ℤ) : ℤ) : ℂ)) := by
        have h' := congrArg (· * (L : ℂ)) hk
        calc (2 * Real.pi * Complex.I) * ((((v.1 : ℤ) - (u.1 : ℤ) : ℤ) : ℂ))
            = (2 * Real.pi * Complex.I * ((v.1 : ℂ) - (u.1 : ℂ)) / (L : ℂ)) * (L : ℂ) := by
              push_cast; field_simp
          _ = (k * (2 * Real.pi * Complex.I)) * (L : ℂ) := h'
          _ = (2 * Real.pi * Complex.I) * (((k * (L : ℤ) : ℤ) : ℂ)) := by push_cast; ring
      have hz_eq : ((v.1 : ℤ) - (u.1 : ℤ)) = (L : ℤ) * k := by
        have hc := Int.cast_injective (α := ℂ) (mul_left_cancel₀ h2pi hmul2)
        linarith
      exact huv (dvd_sub_fin_iff_eq.mp ⟨k, hz_eq⟩).symm
    have hzero_prod : M u v * (Complex.exp (2 * Real.pi * Complex.I * (v.1 : ℂ) / (L : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (u.1 : ℂ) / (L : ℂ))) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp hzero_prod).resolve_right hdiff
  have hstep : ∀ u : Fin L, M u u = M (shiftIdx u 1) (shiftIdx u 1) := by
    intro u
    have hmul := congrArg (fun A : Matrix (Fin L) (Fin L) ℂ ↦ A u (shiftIdx u 1)) hcomm10
    have hlhs : (M * whMatrix L 1 0) u (shiftIdx u 1) = M u u := by
      rw [Matrix.mul_apply]
      have hzero : ∀ r ∈ Finset.univ, r ≠ u → M u r * whMatrix L 1 0 r (shiftIdx u 1) = 0 := by
        intro r _ hru
        have hz : ((shiftIdx u 1).1 : ZMod L) ≠ (r.1 : ZMod L) - ((1 : ℤ) : ZMod L) := by
          intro h
          apply hru
          rw [zmod_shiftIdx] at h
          simp only [Nat.cast_one, Int.cast_one] at h
          exact fin_eq_of_zmod_eq (sub_left_inj.mp h.symm)
        rw [whMatrix_apply, ite_eq_right hz, mul_zero]
      rw [Finset.sum_eq_single u hzero (by simp), whMatrix_apply,
        ite_eq_left (by rw [zmod_shiftIdx]; simp)]
      simp
    have hrhs : (whMatrix L 1 0 * M) u (shiftIdx u 1) = M (shiftIdx u 1) (shiftIdx u 1) := by
      rw [Matrix.mul_apply]
      have hzero : ∀ r ∈ Finset.univ, r ≠ shiftIdx u 1 →
          whMatrix L 1 0 u r * M r (shiftIdx u 1) = 0 := by
        intro r _ hrs
        have hz : (r.1 : ZMod L) ≠ (u.1 : ZMod L) - ((1 : ℤ) : ZMod L) := by
          intro h
          apply hrs
          apply fin_eq_of_zmod_eq
          rw [zmod_shiftIdx]
          simpa using h
        rw [whMatrix_apply, ite_eq_right hz, zero_mul]
      rw [Finset.sum_eq_single (shiftIdx u 1) hzero (by simp), whMatrix_apply,
        ite_eq_left (by rw [zmod_shiftIdx]; simp)]
      simp
    rw [hlhs, hrhs] at hmul
    exact hmul
  let u₀ : Fin L := ⟨0, hL_pos⟩
  have hshift_eq : ∀ n : ℕ, M (shiftIdx u₀ n) (shiftIdx u₀ n) = M u₀ u₀ := by
    intro n
    induction n with
    | zero => simp [shiftIdx_zero]
    | succ n ih =>
      rw [← shiftIdx_add, ← hstep (shiftIdx u₀ n), ih]
  have hdiag : ∀ u : Fin L, M u u = M u₀ u₀ := by
    intro u
    have hu_eq : shiftIdx u₀ (L - u.1) = u := by
      apply fin_eq_of_zmod_eq
      rw [zmod_shiftIdx]
      have hle : u.1 ≤ L := u.2.le
      simp only [u₀, Nat.cast_zero, zero_sub, Nat.cast_sub hle, ZMod.natCast_self,
        zero_sub, neg_neg]
    simpa [hu_eq] using hshift_eq (L - u.1)
  have hU_mem : zaunerUnitary L βInv θ ∈ Matrix.unitaryGroup (Fin L) ℂ :=
    zaunerUnitary_mem_unitaryGroup hL_pos hβ θ
  have hM_mem : M ∈ Matrix.unitaryGroup (Fin L) ℂ := pow_mem hU_mem 3
  have hM_unit : M * Mᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hM_mem
  have hc_norm : ‖M u₀ u₀‖ = 1 := by
    have h00 := congrArg (fun A : Matrix (Fin L) (Fin L) ℂ ↦ A u₀ u₀) hM_unit
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
    have hsingle : ∀ r ∈ Finset.univ, r ≠ u₀ → M u₀ r * Mᴴ r u₀ = 0 := by
      intro r _ hr
      rw [hoff u₀ r hr.symm, zero_mul]
    rw [Finset.sum_eq_single u₀ hsingle (by simp), Matrix.conjTranspose_apply,
      Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at h00
    have hsq : ‖M u₀ u₀‖ ^ 2 = 1 := by exact_mod_cast h00
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (M u₀ u₀)])
  refine ⟨M u₀ u₀, hc_norm, ?_⟩
  ext u v
  change M u v = (M u₀ u₀ • (1 : Matrix (Fin L) (Fin L) ℂ)) u v
  by_cases huv : u = v
  · subst huv
    simp [hdiag u]
  · simp [hoff u v huv, huv]

/-- For odd `L` and `((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`, some eigenspace of
`Matrix.toEuclideanLin (zaunerUnitary L βInv θ)` has `ℂ`-dimension at least `L / 3`
(specifically `L ≤ 3 * Module.finrank ℂ (eigenspace ... μ)`). -/
theorem exists_finrank_eigenspace_zaunerUnitary_ge {L : ℕ} (hL : Odd L) {βInv : ℤ}
    (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ) :
    ∃ μ : ℂ, L ≤ 3 * Module.finrank ℂ
      (Module.End.eigenspace (Matrix.toEuclideanLin (zaunerUnitary L βInv θ)) μ) := by
  obtain ⟨c, hc_norm, hc_eq⟩ := zaunerUnitary_cube_eq_smul_one hL hβ θ
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc_norm]; exact one_ne_zero)
  let μ₀ : ℂ := Complex.exp (Complex.log c / 3)
  have hμ₀_cube : μ₀ ^ 3 = c := by
    rw [show μ₀ ^ 3 = Complex.exp (3 * (Complex.log c / 3)) from (Complex.exp_nat_mul _ 3).symm,
      mul_div_cancel₀ _ (by norm_num), Complex.exp_log hc_ne]
  have hμ₀_ne : μ₀ ≠ 0 := Complex.exp_ne_zero _
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω_ne0 : ω ≠ 0 := Complex.exp_ne_zero _
  have hω_cube : ω ^ 3 = 1 := by
    rw [show ω ^ 3 = Complex.exp (3 * (2 * Real.pi * Complex.I / 3)) from
        (Complex.exp_nat_mul _ 3).symm,
      mul_div_cancel₀ _ (by norm_num), Complex.exp_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := by
    intro h1
    have hre := congrArg Complex.re h1
    have harg : (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ω = Complex.exp (2 * Real.pi * Complex.I / 3) from rfl, harg,
      Complex.exp_ofReal_mul_I_re, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hre
    norm_num at hre
  have hω_sum : 1 + ω + ω ^ 2 = 0 := by
    have hmul : (ω - 1) * (1 + ω + ω ^ 2) = 0 := by
      calc (ω - 1) * (1 + ω + ω ^ 2) = ω ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hω_cube
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hω_ne)
  let T : Module.End ℂ (EuclideanSpace ℂ (Fin L)) :=
    Matrix.toEuclideanLin (zaunerUnitary L βInv θ)
  have hT_cube : T ^ 3 = c • 1 := by
    have h1 : Matrix.toEuclideanLin ((zaunerUnitary L βInv θ) ^ 3) = T ^ 3 := by
      rw [pow_three, pow_three]
      ext x i
      simp [T, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [← h1, hc_eq]
    ext x i
    simp
  let μ : Fin 3 → ℂ := fun k ↦ ω ^ k.1 * μ₀
  let P : Fin 3 → Module.End ℂ (EuclideanSpace ℂ (Fin L)) := fun k ↦
    (1 / 3 : ℂ) • (1 + (μ k)⁻¹ • T + ((μ k)⁻¹) ^ 2 • T ^ 2)
  have hμ_cube (k : Fin 3) : (μ k) ^ 3 = c := by
    dsimp [μ]
    rw [mul_pow, ← pow_mul, mul_comm k.1 3, pow_mul, hω_cube, one_pow, one_mul, hμ₀_cube]
  have hμ_ne (k : Fin 3) : μ k ≠ 0 := mul_ne_zero (pow_ne_zero _ hω_ne0) hμ₀_ne
  have hTP (k : Fin 3) (x : EuclideanSpace ℂ (Fin L)) : T (P k x) = μ k • P k x := by
    have hc_inv : ((μ k)⁻¹) ^ 2 * c = μ k := by
      have hk3 : μ k * (μ k) ^ 2 = c := by rw [← pow_succ', hμ_cube k]
      field_simp [hμ_ne k]
      rw [← hk3]
      ring
    have hlin : T * (1 + (μ k)⁻¹ • T + ((μ k)⁻¹) ^ 2 • T ^ 2) =
        μ k • (1 + (μ k)⁻¹ • T + ((μ k)⁻¹) ^ 2 • T ^ 2) := by
      rw [mul_add, mul_add, mul_one, Algebra.mul_smul_comm, Algebra.mul_smul_comm, ← pow_two,
        ← pow_succ', hT_cube, smul_smul, hc_inv, smul_add, smul_add, smul_smul, smul_smul,
        mul_inv_cancel₀ (hμ_ne k), one_smul,
        show μ k * ((μ k)⁻¹) ^ 2 = (μ k)⁻¹ by field_simp [hμ_ne k]]
      abel
    have hP : T * P k = μ k • P k := by
      dsimp [P]
      rw [Algebra.mul_smul_comm, hlin, smul_comm]
    exact congrArg (fun f : Module.End ℂ (EuclideanSpace ℂ (Fin L)) ↦ f x) hP
  have hP_sum : P 0 + P 1 + P 2 = 1 := by
    have h0 : μ 0 = μ₀ := by simp [μ]
    have h1 : μ 1 = ω * μ₀ := by simp [μ]
    have h2 : μ 2 = ω ^ 2 * μ₀ := by simp [μ]
    have hinv1 : (μ 0)⁻¹ + (μ 1)⁻¹ + (μ 2)⁻¹ = 0 := by
      rw [h0, h1, h2]
      have hsub : 1 + ω⁻¹ + (ω ^ 2)⁻¹ = 0 := by
        apply mul_right_cancel₀ (pow_ne_zero 2 hω_ne0)
        calc (1 + ω⁻¹ + (ω ^ 2)⁻¹) * ω ^ 2 = ω ^ 2 + ω + 1 := by field_simp [hω_ne0]
          _ = 0 * ω ^ 2 := by rw [zero_mul]; linear_combination hω_sum
      calc μ₀⁻¹ + (ω * μ₀)⁻¹ + (ω ^ 2 * μ₀)⁻¹
          = μ₀⁻¹ * (1 + ω⁻¹ + (ω ^ 2)⁻¹) := by field_simp
        _ = 0 := by rw [hsub, mul_zero]
    have hinv2 : ((μ 0)⁻¹) ^ 2 + ((μ 1)⁻¹) ^ 2 + ((μ 2)⁻¹) ^ 2 = 0 := by
      rw [h0, h1, h2]
      have hsub : 1 + (ω⁻¹) ^ 2 + ((ω ^ 2)⁻¹) ^ 2 = 0 := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hω_ne0)
        calc (1 + (ω⁻¹) ^ 2 + ((ω ^ 2)⁻¹) ^ 2) * ω ^ 4
            = ω * ω ^ 3 + ω ^ 2 + 1 := by field_simp [hω_ne0]
          _ = 1 + ω + ω ^ 2 := by rw [hω_cube]; ring
          _ = 0 * ω ^ 4 := by rw [hω_sum, zero_mul]
      calc (μ₀⁻¹) ^ 2 + ((ω * μ₀)⁻¹) ^ 2 + ((ω ^ 2 * μ₀)⁻¹) ^ 2
          = (μ₀⁻¹) ^ 2 * (1 + (ω⁻¹) ^ 2 + ((ω ^ 2)⁻¹) ^ 2) := by field_simp
        _ = 0 := by rw [hsub, mul_zero]
    have h111 : (1 : Module.End ℂ (EuclideanSpace ℂ (Fin L))) + 1 + 1 = (3 : ℂ) • 1 := by
      refine LinearMap.ext fun v ↦ ?_
      simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
      module
    dsimp [P]
    calc (1 / 3 : ℂ) • (1 + (μ 0)⁻¹ • T + ((μ 0)⁻¹) ^ 2 • T ^ 2) +
          (1 / 3 : ℂ) • (1 + (μ 1)⁻¹ • T + ((μ 1)⁻¹) ^ 2 • T ^ 2) +
          (1 / 3 : ℂ) • (1 + (μ 2)⁻¹ • T + ((μ 2)⁻¹) ^ 2 • T ^ 2)
        = (1 / 3 : ℂ) • (((1 : Module.End ℂ (EuclideanSpace ℂ (Fin L))) + 1 + 1) +
            ((μ 0)⁻¹ + (μ 1)⁻¹ + (μ 2)⁻¹) • T +
            (((μ 0)⁻¹) ^ 2 + ((μ 1)⁻¹) ^ 2 + ((μ 2)⁻¹) ^ 2) • T ^ 2) := by
          module
      _ = 1 := by
          rw [h111, hinv1, hinv2, zero_smul, zero_smul, add_zero, add_zero, smul_smul]
          norm_num
  let E : Fin 3 → Submodule ℂ (EuclideanSpace ℂ (Fin L)) := fun k ↦ Module.End.eigenspace T (μ k)
  have hsup : E 0 ⊔ E 1 ⊔ E 2 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = P 0 x + P 1 x + P 2 x := by
      have := congrArg (fun f : Module.End ℂ (EuclideanSpace ℂ (Fin L)) ↦ f x) hP_sum.symm
      simpa using this
    rw [hx]
    have h0 : P 0 x ∈ E 0 := Module.End.mem_eigenspace_iff.mpr (hTP 0 x)
    have h1 : P 1 x ∈ E 1 := Module.End.mem_eigenspace_iff.mpr (hTP 1 x)
    have h2 : P 2 x ∈ E 2 := Module.End.mem_eigenspace_iff.mpr (hTP 2 x)
    exact Submodule.add_mem_sup (Submodule.add_mem_sup h0 h1) h2
  have hle_sum : L ≤ Module.finrank ℂ (E 0) + Module.finrank ℂ (E 1) + Module.finrank ℂ (E 2) := by
    have hfin : Module.finrank ℂ ↥(E 0 ⊔ E 1 ⊔ E 2) = L := by
      rw [hsup]
      simp
    have h12 := Submodule.finrank_sup_add_finrank_inf_eq (E 0) (E 1)
    have h123 := Submodule.finrank_sup_add_finrank_inf_eq (E 0 ⊔ E 1) (E 2)
    omega
  by_contra hall
  push Not at hall
  have h0 := hall (μ 0)
  have h1 := hall (μ 1)
  have h2 := hall (μ 2)
  change 3 * Module.finrank ℂ (E 0) < L at h0
  change 3 * Module.finrank ℂ (E 1) < L at h1
  change 3 * Module.finrank ℂ (E 2) < L at h2
  omega

end WeylHeisenberg

/-! ### Trace formula for `Odd L` and `3 ∣ L` -/

section TraceFormula

/-- When `L = 3 * k` with `0 < k`, `(zaunerTau L) ^ 3 = zaunerTau k`. -/
theorem zaunerTau_cube_of_three_dvd {L k : ℕ} (hLk : L = 3 * k) (hk : 0 < k) :
    (zaunerTau L) ^ 3 = zaunerTau k := by
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [hLk, zaunerTau_def, zaunerTau_def, neg_eq_neg_one_mul, mul_pow,
    show (-1 : ℂ) ^ 3 = -1 by norm_num, neg_one_mul, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  field_simp

/-- When `L` is odd, `3 ∣ L`, and `((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`, the squared norm of
the trace of `zaunerUnitary L βInv θ` equals `3`. -/
theorem norm_trace_zaunerUnitary_sq_of_odd_three_dvd {L : ℕ} (hL : Odd L) (h3 : 3 ∣ L)
    {βInv : ℤ} (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ) :
    ‖(zaunerUnitary L βInv θ).trace‖ ^ 2 = 3 := by
  obtain ⟨k, hLk⟩ := h3
  have hk_odd : Odd k := (Nat.odd_mul.mp (hLk ▸ hL)).2
  have hk_pos : 0 < k := hk_odd.pos
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.pos.ne'
  rw [zaunerUnitary_eq_neg_one_of_odd hL hβ, Matrix.trace]
  have hdiag (u : Fin L) :
      zaunerUnitary L (-1) θ u u =
        (Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)) *
          (zaunerTau k) ^ ((u.1 : ℤ) ^ 2) := by
    rw [zaunerUnitary_apply]
    congr 1
    have hmod : (-1 : ℤ) * (((L : ℤ) - 1) * (u.1 : ℤ) ^ 2 - 2 * (u.1 : ℤ) * (u.1 : ℤ)) ≡
        3 * (u.1 : ℤ) ^ 2 [ZMOD (L : ℤ)] := Int.modEq_iff_dvd.mpr ⟨(u.1 : ℤ) ^ 2, by ring⟩
    rw [zaunerTau_zpow_modEq_of_odd hL hmod, zpow_mul,
      show (zaunerTau L) ^ (3 : ℤ) = (zaunerTau L) ^ 3 by rfl,
      zaunerTau_cube_of_three_dvd hLk hk_pos]
  simp_rw [Matrix.diag_apply, hdiag, ← Finset.mul_sum]
  have hsum_split : (∑ u : Fin L, (zaunerTau k) ^ ((u.1 : ℤ) ^ 2)) =
      3 * ∑ j : Fin k, (zaunerTau k) ^ ((j.1 : ℤ) ^ 2) := by
    let e : Fin 3 × Fin k ≃ Fin L :=
      finProdFinEquiv.trans (Fin.castOrderIso hLk.symm).toEquiv
    rw [(Fintype.sum_equiv e (fun p ↦ (zaunerTau k) ^ (((e p).1 : ℤ) ^ 2))
      (fun u ↦ (zaunerTau k) ^ ((u.1 : ℤ) ^ 2)) fun _ ↦ rfl).symm]
    have hcongr (p : Fin 3 × Fin k) :
        (zaunerTau k) ^ (((e p).1 : ℤ) ^ 2) = (zaunerTau k) ^ ((p.2.1 : ℤ) ^ 2) := by
      apply zaunerTau_zpow_modEq_of_odd hk_odd
      have hval : ((e p).1 : ℤ) = (k : ℤ) * (p.1.1 : ℤ) + (p.2.1 : ℤ) := by
        simp [e, Nat.cast_add, Nat.cast_mul]
        ring
      rw [hval]
      exact Int.modEq_iff_dvd.mpr
        ⟨-((p.1.1 : ℤ) ^ 2 * (k : ℤ) + 2 * (p.1.1 : ℤ) * (p.2.1 : ℤ)), by ring⟩
    simp_rw [hcongr, Fintype.sum_prod_type, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
  let a : ℕ := (k + 1) / 2
  have ha2 : 2 * a = k + 1 := by
    obtain ⟨r, hr⟩ := hk_odd
    omega
  have htau_k : zaunerTau k =
      Complex.exp (2 * Real.pi * Complex.I * ((a : ℤ) : ℂ) / (k : ℂ)) := by
    rw [zaunerTau_def, neg_eq_neg_one_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_add]
    congr 1
    have ha2c : (2 : ℂ) * (a : ℂ) = (k : ℂ) + 1 := by exact_mod_cast ha2
    push_cast
    calc Real.pi * Complex.I + Complex.I * Real.pi / (k : ℂ)
        = Complex.I * Real.pi * ((k : ℂ) + 1) / (k : ℂ) := by field_simp
      _ = 2 * Real.pi * Complex.I * (a : ℂ) / (k : ℂ) := by rw [← ha2c]; ring
  have hgauss : (∑ j : Fin k, (zaunerTau k) ^ ((j.1 : ℤ) ^ 2)) = ZMod.quadGaussSum a k := by
    rw [ZMod.quadGaussSum_def,
      Fin.sum_univ_eq_sum_range (fun j ↦ (zaunerTau k) ^ ((j : ℤ) ^ 2)) k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [htau_k, show ((j : ℤ) ^ 2 : ℤ) = ((j ^ 2 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hgcd : (a : ℤ).gcd k = 1 := by
    rw [Int.gcd_natCast_natCast]
    apply Nat.eq_one_of_dvd_one
    have hdv1 : Nat.gcd a k ∣ 2 * a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left a k) 2
    have hdv2 : Nat.gcd a k ∣ k := Nat.gcd_dvd_right a k
    rw [ha2] at hdv1
    simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub hdv1 hdv2
  have hnorm_gauss : ‖ZMod.quadGaussSum a k‖ ^ 2 = (k : ℝ) := by
    have hconj := ZMod.conj_mul_quadGaussSum_of_odd hk_odd hgcd
    have hsq : ((‖ZMod.quadGaussSum a k‖ ^ 2 : ℝ) : ℂ) = (k : ℂ) := by
      rw [Complex.ofReal_pow, ← Complex.mul_conj' (ZMod.quadGaussSum a k), mul_comm, hconj]
    exact_mod_cast hsq
  have hpref : ‖Complex.exp (Complex.I * (θ : ℂ)) / (Real.sqrt L : ℂ)‖ ^ 2 = (L : ℝ)⁻¹ := by
    rw [norm_div, show Complex.I * (θ : ℂ) = ((θ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg L), one_div]
  rw [hsum_split, hgauss, norm_mul, norm_mul, mul_pow, mul_pow, hpref,
    show ‖(3 : ℂ)‖ ^ 2 = (9 : ℝ) by norm_num, hnorm_gauss, hLk]
  have hk_real : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  push_cast
  field_simp
  norm_num

/-- When `L` is odd, `3 ∣ L`, and `((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]`, the trace of
`zaunerUnitary L βInv θ` is nonzero. -/
theorem trace_zaunerUnitary_ne_zero_of_odd_three_dvd {L : ℕ} (hL : Odd L) (h3 : 3 ∣ L)
    {βInv : ℤ} (hβ : ((L : ℤ) - 1) * βInv ≡ 1 [ZMOD (L : ℤ)]) (θ : ℝ) :
    (zaunerUnitary L βInv θ).trace ≠ 0 := by
  intro h0
  have hsq := norm_trace_zaunerUnitary_sq_of_odd_three_dvd hL h3 hβ θ
  rw [h0, norm_zero, zero_pow two_ne_zero] at hsq
  norm_num at hsq

end TraceFormula

end Papers.arxiv_2110_09296
