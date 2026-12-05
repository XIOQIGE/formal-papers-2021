module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Integral Bases and Invariant
   Vectors for Weil Representations", arXiv:2106.03247, https://arxiv.org/abs/2106.03247, DOI:
   https://doi.org/10.1007/s40993-022-00413-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteBilinearModule.Hyperbolic
public import Papers.arxiv_2106_03247.IntegralBasisCore
public import Papers.arxiv_2106_03247.IntegralBasisOdd

import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.GaussSum

/-!
# Integral Weil Bases for Nikulin Prime-Power Generators (Section 4)

Explicit integral Weil bases for all prime-power Nikulin generators in Section 4 of Shaul Zemel,
*Integral Bases and Invariant Vectors for Weil Representations* (`arXiv:2106.03247`):
- Dyadic generators: `dyadicCyclic 1 θ` (`Odd θ`), `dyadicU k`, `dyadicV k`, and `dyadicCyclic k θ`
  (induction via `orthogonalQuotient` and `hasIntegralWeilBasis_of_isIsotropic_prime_step`).
- Odd prime-power cyclic generators: `oddCyclic (p ^ k) hp_odd.pow θ` (`IsCoprime p θ`), via even
  Lagrangians (`isLagrangian_zmultiples_oddCyclic_even_pow`) and odd prime-power descent from
  Lemma 4.5 (`oddCyclic_prime_hasIntegralWeilBasis`).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real

universe u

private lemma isSelfDual_of_isQuasiIsotropic_of_card_sq {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H : AddSubgroup A}
    (hH : IsQuasiIsotropic A H) (hcard : Nat.card H ^ 2 = Nat.card A) :
    IsSelfDual A H := by
  have hle : H ≤ HPerp A H := (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH
  have hmul := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
    A.toFiniteBilinearModule hA H
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hce : Nat.card (HPerp A H) = Nat.card H :=
    Nat.mul_left_cancel hpos (hmul.trans (hcard.symm.trans (pow_two _)))
  exact (AddSubgroup.eq_of_le_of_card_ge hle hce.le).symm

private lemma orthogonalComplement_eq_of_le_of_card_mul {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H Hperp : AddSubgroup A} (hsub : Hperp ≤ HPerp A H)
    (hcard : Nat.card H * Nat.card Hperp = Nat.card A) :
    HPerp A H = Hperp := by
  have hmul := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
    A.toFiniteBilinearModule hA H
  have hpos : 0 < Nat.card H := Nat.card_pos
  have hce : Nat.card (HPerp A H) = Nat.card Hperp :=
    Nat.mul_left_cancel hpos (hmul.trans hcard.symm)
  exact (AddSubgroup.eq_of_le_of_card_ge hsub hce.le).symm

private lemma zmod_pow_card_zmultiples {p n m : ℕ} (hp : 0 < p) (hm : m ≤ n) :
    Nat.card (AddSubgroup.zmultiples ((p ^ m : ℕ) : ZMod (p ^ n))) = p ^ (n - m) := by
  have hpn : 0 < p ^ n := pow_pos hp n
  have hdvd : p ^ m ∣ p ^ n := pow_dvd_pow p hm
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ hpn.ne', Nat.gcd_eq_right hdvd,
    show n = m + (n - m) by omega, pow_add,
    Nat.mul_div_cancel_left _ (pow_pos hp m), Nat.add_sub_cancel_left]

/-! ## Dyadic Generators: `dyadicCyclic 1`, `dyadicU`, `dyadicV` -/

section DyadicGenerators

/-- Integral Weil basis for the anisotropic dyadic cyclic module `dyadicCyclic 1 θ` (`θ` odd),
using `{a_{0,0}^D, ρ_D(T) a_{0,0}^D}` as in Proposition 4.6 (`main.tex:430-432`). -/
theorem hasIntegralWeilBasis_dyadicCyclic_one {θ : ℤ} (hθ : Odd θ) :
    HasIntegralWeilBasis (dyadicCyclic 1 θ) ((isNondegenerate_dyadicCyclic_iff 1 θ).mpr hθ) := by
  let hD := (isNondegenerate_dyadicCyclic_iff 1 θ).mpr hθ
  let ε : ℂ := expCircle ((θ / 4 : ℚ) : AddCircle (1 : ℚ))
  let z0 : (dyadicCyclic 1 θ : Type) := (0 : ZMod (2 ^ 1))
  let z1 : (dyadicCyclic 1 θ : Type) := (1 : ZMod (2 ^ 1))
  have hq0 : (dyadicCyclic 1 θ).quadratic z0 = 0 := (dyadicCyclic 1 θ).quadratic.map_zero
  have hq1 : (dyadicCyclic 1 θ).quadratic z1 = ((θ / 4 : ℚ) : AddCircle (1 : ℚ)) := by
    change (dyadicCyclic 1 θ).quadratic ((1 : ℤ) : ZMod (2 ^ 1)) = _
    rw [dyadicCyclic_quadratic_intCast]; push_cast; norm_num
  have hε_sq : ε ^ 2 = -1 := by
    dsimp only [ε]
    rw [← AddChar.map_nsmul_eq_pow, ← AddCircle.coe_nsmul, nsmul_eq_mul]
    obtain ⟨t, rfl⟩ := hθ
    rw [show ((2 : ℕ) : ℚ) * ((2 * t + 1 : ℤ) / 4) = 1 / 2 + ((t : ℤ) : ℚ) by push_cast; ring,
      AddCircle.coe_add,
      show (((t : ℤ) : ℚ) : AddCircle (1 : ℚ)) = 0 from
        (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨t, by rw [zsmul_eq_mul, mul_one]⟩,
      add_zero]
    exact expCircle_one_div_two
  have hε2 : ε * ε + 1 = 0 := by linear_combination hε_sq
  have hε_int : IsIntegral ℤ ε := isIntegral_expCircle _
  have hε_ne1 : ε - 1 ≠ 0 := by
    intro h0
    have h1 : ε = 1 := sub_eq_zero.mp h0
    rw [h1, one_pow] at hε_sq
    norm_num at hε_sq
  have hv0_def : vecH (dyadicCyclic 1 θ) ⊤ 0 0 =
      (√2 : ℂ)⁻¹ • ((dyadicCyclic 1 θ).weilE z0 + (dyadicCyclic 1 θ).weilE z1) := by
    let : Fintype (⊤ : AddSubgroup (dyadicCyclic 1 θ)) :=
      Fintype.ofEquiv (ZMod (2 ^ 1)) AddSubgroup.topEquiv.symm.toEquiv
    rw [vecH_eq_sum, show Nat.card (⊤ : AddSubgroup (dyadicCyclic 1 θ)) = 2 from by
      rw [AddSubgroup.card_top, natCard_dyadicCyclic]; norm_num]
    simp only [zero_add, FiniteBilinearModule.pairing_zero_right, AddChar.map_zero_eq_one,
      one_smul]
    congr 1
    let : Fintype (dyadicCyclic 1 θ) := inferInstanceAs (Fintype (ZMod (2 ^ 1)))
    have heq : (∑ γ : (⊤ : AddSubgroup (dyadicCyclic 1 θ)),
        (dyadicCyclic 1 θ).weilE (γ : dyadicCyclic 1 θ)) =
        ∑ γ : (dyadicCyclic 1 θ), (dyadicCyclic 1 θ).weilE γ :=
      Fintype.sum_equiv (AddSubgroup.topEquiv (G := (dyadicCyclic 1 θ))).toEquiv _ _ fun _ ↦ rfl
    have hsum : (∑ γ : (dyadicCyclic 1 θ), (dyadicCyclic 1 θ).weilE γ) =
        (dyadicCyclic 1 θ).weilE z0 + (dyadicCyclic 1 θ).weilE z1 := by
      have hz01 : z0 ≠ z1 := (by decide : (0 : ZMod (2 ^ 1)) ≠ 1)
      refine Fintype.sum_eq_add z0 z1 hz01 fun γ ⟨hγ0, hγ1⟩ ↦ ?_
      change γ ≠ (0 : ZMod (2 ^ 1)) at hγ0
      change γ ≠ (1 : ZMod (2 ^ 1)) at hγ1
      have hfin : ∀ a : ZMod (2 ^ 1), a = 0 ∨ a = 1 := by decide
      rcases hfin γ with h0 | h1
      · exact absurd h0 hγ0
      · exact absurd h1 hγ1
    exact heq.trans hsum
  let v₀ : (dyadicCyclic 1 θ) → ℂ := vecH (dyadicCyclic 1 θ) ⊤ 0 0
  let v₁ : (dyadicCyclic 1 θ) → ℂ := weilRep hD mpT v₀
  have hv1_def : v₁ =
      (√2 : ℂ)⁻¹ • ((dyadicCyclic 1 θ).weilE z0 + ε • (dyadicCyclic 1 θ).weilE z1) := by
    dsimp only [v₁, v₀]
    rw [hv0_def, map_smul, map_add, weilRep_weilE_mpT, weilRep_weilE_mpT, hq0, hq1,
      AddChar.map_zero_eq_one, one_smul]
  let v : Fin 2 → ((dyadicCyclic 1 θ) → ℂ) := ![v₀, v₁]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0' : (√2 : ℂ)⁻¹ * (c 0 + c 1) = 0 := by
      have hx := congrFun hc z0
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hx
      change c 0 * v₀ z0 + c 1 * v₁ z0 = 0 at hx
      dsimp only [v₀] at hx
      rw [hv0_def, hv1_def] at hx
      have hE00 : (dyadicCyclic 1 θ).weilE z0 z0 = 1 := (dyadicCyclic 1 θ).weilE_self z0
      have hE10 : (dyadicCyclic 1 θ).weilE z1 z0 = 0 :=
        (dyadicCyclic 1 θ).weilE_ne (by decide : (0 : ZMod (2 ^ 1)) ≠ 1)
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hE00, hE10, mul_zero, add_zero,
        mul_one] at hx
      linear_combination hx
    have h1' : (√2 : ℂ)⁻¹ * (c 0 + ε * c 1) = 0 := by
      have hx := congrFun hc z1
      simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hx
      change c 0 * v₀ z1 + c 1 * v₁ z1 = 0 at hx
      dsimp only [v₀] at hx
      rw [hv0_def, hv1_def] at hx
      have hE01 : (dyadicCyclic 1 θ).weilE z0 z1 = 0 :=
        (dyadicCyclic 1 θ).weilE_ne (by decide : (1 : ZMod (2 ^ 1)) ≠ 0)
      have hE11 : (dyadicCyclic 1 θ).weilE z1 z1 = 1 := (dyadicCyclic 1 θ).weilE_self z1
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hE01, hE11, zero_add, mul_one] at hx
      linear_combination hx
    have hrt : (√2 : ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (by norm_num)))
    have h0'' : c 0 + c 1 = 0 := mul_left_cancel₀ hrt (by simpa using h0')
    have h1'' : c 0 + ε * c 1 = 0 := mul_left_cancel₀ hrt (by simpa using h1')
    have hc1 : c 1 = 0 := mul_left_cancel₀ hε_ne1 (by linear_combination h1'' - h0'')
    have hc0 : c 0 = 0 := by linear_combination h0'' - hc1
    fin_cases i
    · exact hc0
    · exact hc1
  have hcard : Fintype.card (Fin 2) = Module.finrank ℂ ((dyadicCyclic 1 θ) → ℂ) := by
    rw [Fintype.card_fin, (dyadicCyclic 1 θ).finrank_fun_eq_natCard, natCard_dyadicCyclic, pow_one]
  let b : Module.Basis (Fin 2) ℂ ((dyadicCyclic 1 θ) → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb0 : b 0 = v₀ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) 0
  have hb1 : b 1 = v₁ := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) 1
  have hT1 : weilRep hD mpT v₁ = (-ε) • v₀ + (1 + ε) • v₁ := by
    have hE0 : weilRep hD mpT ((dyadicCyclic 1 θ).weilE z0) = (dyadicCyclic 1 θ).weilE z0 := by
      rw [weilRep_weilE_mpT, hq0, AddChar.map_zero_eq_one, one_smul]
    have hE1 : weilRep hD mpT ((dyadicCyclic 1 θ).weilE z1) = ε • (dyadicCyclic 1 θ).weilE z1 := by
      rw [weilRep_weilE_mpT, hq1]
    rw [hv1_def, map_smul, map_add, map_smul, hE0, hE1]
    dsimp only [v₀]
    rw [hv0_def]
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hgs : (dyadicCyclic 1 θ).gaussSum = 1 + ε := by
    let : Fintype (dyadicCyclic 1 θ) := inferInstanceAs (Fintype (ZMod (2 ^ 1)))
    rw [gaussSum_eq_sum]
    have hu : (Finset.univ : Finset (ZMod (2 ^ 1))) = {0, 1} := by decide
    change ∑ x : ZMod (2 ^ 1), expCircle ((dyadicCyclic 1 θ).quadratic x) = _
    rw [hu, Finset.sum_pair (by decide), show (0 : ZMod (2 ^ 1)) = z0 from rfl,
      show (1 : ZMod (2 ^ 1)) = z1 from rfl, hq0, hq1, AddChar.map_zero_eq_one]
  have hgs_inv : (dyadicCyclic 1 θ).gaussSum⁻¹ = (1 - ε) * (2 : ℂ)⁻¹ := by
    rw [hgs]
    refine inv_eq_of_mul_eq_one_right ?_
    calc (1 + ε) * ((1 - ε) * (2 : ℂ)⁻¹) = (1 - ε ^ 2) * (2 : ℂ)⁻¹ := by ring
      _ = 1 := by rw [hε_sq]; norm_num
  have hp11 : (dyadicCyclic 1 θ).toFiniteBilinearModule.pairing z1 z1 =
      ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    change (dyadicCyclic 1 θ).toFiniteBilinearModule.pairing ((1 : ℤ) : ZMod (2 ^ 1))
      ((1 : ℤ) : ZMod (2 ^ 1)) = _
    rw [dyadicCyclic_pairing_intCast]
    obtain ⟨t, rfl⟩ := hθ
    rw [← sub_eq_zero, ← AddCircle.coe_sub]
    refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨t, ?_⟩
    rw [zsmul_eq_mul, mul_one]; push_cast; ring
  have he11 : expCircle (-(dyadicCyclic 1 θ).toFiniteBilinearModule.pairing z1 z1) = -1 := by
    rw [hp11, expCircle_neg, expCircle_one_div_two, map_neg, map_one]
  have hp00 : (dyadicCyclic 1 θ).toFiniteBilinearModule.pairing z0 z0 = 0 :=
    (dyadicCyclic 1 θ).toFiniteBilinearModule.pairing_zero_left z0
  have hp01 : (dyadicCyclic 1 θ).toFiniteBilinearModule.pairing z0 z1 = 0 :=
    (dyadicCyclic 1 θ).toFiniteBilinearModule.pairing_zero_left z1
  have hp10 : (dyadicCyclic 1 θ).toFiniteBilinearModule.pairing z1 z0 = 0 :=
    (dyadicCyclic 1 θ).toFiniteBilinearModule.pairing_zero_right z1
  have hF0 : (dyadicCyclic 1 θ).weilFourier v₀ = (√2 : ℂ) • (dyadicCyclic 1 θ).weilE z0 := by
    let : Fintype (dyadicCyclic 1 θ) := inferInstanceAs (Fintype (ZMod (2 ^ 1)))
    have hu : (Finset.univ : Finset (ZMod (2 ^ 1))) = {0, 1} := by decide
    dsimp only [v₀]
    rw [hv0_def, map_smul, map_add, weilFourier_weilE, weilFourier_weilE]
    change (√2 : ℂ)⁻¹ • ((∑ δ : ZMod (2 ^ 1),
        expCircle (-(dyadicCyclic 1 θ).toFiniteBilinearModule.pairing z0 δ) •
          (dyadicCyclic 1 θ).weilE δ) +
      ∑ δ : ZMod (2 ^ 1),
        expCircle (-(dyadicCyclic 1 θ).toFiniteBilinearModule.pairing z1 δ) •
          (dyadicCyclic 1 θ).weilE δ) = _
    rw [hu, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      show (0 : ZMod (2 ^ 1)) = z0 from rfl, show (1 : ZMod (2 ^ 1)) = z1 from rfl,
      hp00, hp01, hp10, neg_zero, AddChar.map_zero_eq_one, one_smul, he11, neg_one_smul]
    ext x
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    have hrt2 : (√2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hrt0 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    field_simp [hrt0]
    linear_combination (-((dyadicCyclic 1 θ).weilE z0 x)) * hrt2
  have hS0 : weilRep hD mpS v₀ = v₁ - ε • v₀ := by
    rw [weilRep_mpS_eq_inv_gaussSum_smul_weilFourier, LinearMap.smul_apply, hgs_inv, hF0,
      smul_smul]
    ext x
    dsimp only [v₀]
    rw [hv0_def, hv1_def]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hrt2 : (√2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hrt0 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    field_simp [hrt0]
    rw [hrt2]
    ring
  have hF1 : (dyadicCyclic 1 θ).weilFourier v₁ =
      (√2 : ℂ)⁻¹ • ((1 + ε) • (dyadicCyclic 1 θ).weilE z0 +
        (1 - ε) • (dyadicCyclic 1 θ).weilE z1) := by
    let : Fintype (dyadicCyclic 1 θ) := inferInstanceAs (Fintype (ZMod (2 ^ 1)))
    have hu : (Finset.univ : Finset (ZMod (2 ^ 1))) = {0, 1} := by decide
    rw [hv1_def, map_smul, map_add, map_smul, weilFourier_weilE, weilFourier_weilE]
    change (√2 : ℂ)⁻¹ • ((∑ δ : ZMod (2 ^ 1),
        expCircle (-(dyadicCyclic 1 θ).toFiniteBilinearModule.pairing z0 δ) •
          (dyadicCyclic 1 θ).weilE δ) +
      ε • ∑ δ : ZMod (2 ^ 1),
        expCircle (-(dyadicCyclic 1 θ).toFiniteBilinearModule.pairing z1 δ) •
          (dyadicCyclic 1 θ).weilE δ) = _
    rw [hu, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      show (0 : ZMod (2 ^ 1)) = z0 from rfl, show (1 : ZMod (2 ^ 1)) = z1 from rfl,
      hp00, hp01, hp10, neg_zero, AddChar.map_zero_eq_one, one_smul, he11, neg_one_smul]
    ext x
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hS1 : weilRep hD mpS v₁ = (1 - ε) • v₀ + ε • v₁ := by
    rw [weilRep_mpS_eq_inv_gaussSum_smul_weilFourier, LinearMap.smul_apply, hgs_inv, hF1,
      smul_smul]
    ext x
    dsimp only [v₀]
    rw [hv0_def, hv1_def]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-hε2) * ((2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ *
      ((dyadicCyclic 1 θ).weilE z0 x + (dyadicCyclic 1 θ).weilE z1 x))
  refine hasIntegralWeilBasis_of_mpS_mpT b (fun i j ↦ ?_) (fun i j ↦ ?_)
  · fin_cases j <;> dsimp
    · rw [hb0, hS0, map_sub, map_smul, ← hb0, ← hb1, b.repr_self, b.repr_self]
      fin_cases i <;> dsimp
      · simp [hε_int.neg]
      · simp [isIntegral_one]
    · rw [hb1, hS1, map_add, map_smul, map_smul, ← hb0, ← hb1, b.repr_self, b.repr_self]
      fin_cases i <;> dsimp
      · simp [isIntegral_one.sub hε_int]
      · simp [hε_int]
  · fin_cases j <;> dsimp
    · have : weilRep hD mpT (b 0) = b 1 := by rw [hb0, hb1]
      rw [this, b.repr_self]
      fin_cases i <;> dsimp
      · simp [isIntegral_zero]
      · simp [isIntegral_one]
    · rw [hb1, hT1, map_add, map_smul, map_smul, ← hb0, ← hb1, b.repr_self, b.repr_self]
      fin_cases i <;> dsimp
      · simp [hε_int.neg]
      · simp [isIntegral_one.add hε_int]

/-- Every Nikulin dyadic hyperbolic plane `dyadicU k` (`k ≥ 0`) admits an integral Weil basis,
via the self-dual Lagrangian `⊤ × ⊥`. -/
theorem hasIntegralWeilBasis_dyadicU (k : ℕ) :
    HasIntegralWeilBasis (dyadicU k) (isNondegenerate_dyadicU k) := by
  have hlag : IsSelfDual (dyadicU k)
      ((⊤ : AddSubgroup (ZMod (2 ^ k))).prod (⊥ : AddSubgroup (ZMod (2 ^ k)))) :=
    ((FiniteBilinearModule.isLagrangian_def _ _).mp
      (IsLagrangian.toFiniteBilinearModule _ (isLagrangian_dyadicU_top_prod_bot k))).symm
  exact hasIntegralWeilBasis_of_isSelfDual (isNondegenerate_dyadicU k) hlag

/-- Every Nikulin anisotropic-rank-2 dyadic generator `dyadicV k` (`k ≥ 0`) admits an integral
Weil basis, via the self-dual subgroup `(2^j ℤ/2^{2j}ℤ)²` (`k = 2j`) or
`2^{j+1}ℤ/2^{2j+1}ℤ × 2^jℤ/2^{2j+1}ℤ` (`k = 2j+1`). -/
theorem hasIntegralWeilBasis_dyadicV (k : ℕ) :
    HasIntegralWeilBasis (dyadicV k) (isNondegenerate_dyadicV k) := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have h2pos : 0 < 2 ^ (2 * j) := pow_pos (by decide) _
    have hdvd : 2 ^ j ∣ 2 ^ (2 * j) := pow_dvd_pow 2 (by omega)
    let S : AddSubgroup (ZMod (2 ^ (2 * j))) :=
      AddSubgroup.zmultiples ((2 ^ j : ℕ) : ZMod (2 ^ (2 * j)))
    have hScard : Nat.card S = 2 ^ j := by
      rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ h2pos.ne', Nat.gcd_eq_right hdvd, two_mul,
        pow_add, Nat.mul_div_cancel _ (pow_pos (by decide) j)]
    let H0 : AddSubgroup (ZMod (2 ^ (2 * j)) × ZMod (2 ^ (2 * j))) := S.prod S
    have hH0card : Nat.card H0 ^ 2 = Nat.card (ZMod (2 ^ (2 * j)) × ZMod (2 ^ (2 * j))) := by
      rw [show H0 = S.prod S from rfl, Nat.card_congr (AddSubgroup.prodEquiv S S).toEquiv,
        Nat.card_prod, hScard, Nat.card_prod, Nat.card_zmod]
      ring
    let H : AddSubgroup (dyadicV (2 * j)) := H0
    have hHcard : Nat.card H ^ 2 = Nat.card (dyadicV (2 * j)) := hH0card
    have hQiso : IsQuasiIsotropic (dyadicV (2 * j)) H := by
      rw [isQuasiIsotropic_def, FiniteBilinearModule.isIsotropic_def]
      rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy
      obtain ⟨a₁, ha₁⟩ := AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_prod.mp hx).1
      obtain ⟨a₂, ha₂⟩ := AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_prod.mp hx).2
      obtain ⟨b₁, hb₁⟩ := AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_prod.mp hy).1
      obtain ⟨b₂, hb₂⟩ := AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_prod.mp hy).2
      have hsub (z : ℤ) (c : ZMod (2 ^ (2 * j))) (hc : z • ((2 ^ j : ℕ) : ZMod (2 ^ (2 * j))) = c) :
          c = ((z * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod (2 ^ (2 * j))) := by
        rw [← hc, zsmul_eq_mul]; push_cast; ring
      have hx₁ := hsub a₁ x₁ ha₁
      have hx₂ := hsub a₂ x₂ ha₂
      have hy₁ := hsub b₁ y₁ hb₁
      have hy₂ := hsub b₂ y₂ hb₂
      change (dyadicV (2 * j)).toFiniteBilinearModule.pairing (x₁, x₂) (y₁, y₂) = 0
      rw [dyadicV_pairing, hx₁, hx₂, hy₁, hy₂]
      have hcast_eq : (2 : ZMod (2 ^ (2 * j))) * ((a₁ * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod _) *
            ((b₁ * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod _) +
          ((a₁ * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod _) * ((b₂ * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod _) +
          ((b₁ * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod _) * ((a₂ * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod _) +
          (2 : ZMod (2 ^ (2 * j))) * ((a₂ * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod _) *
            ((b₂ * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod _) =
          ((((2 * a₁ * b₁ + a₁ * b₂ + b₁ * a₂ + 2 * a₂ * b₂ : ℤ) *
            ((2 ^ (2 * j) : ℕ) : ℤ)) : ℤ) : ZMod (2 ^ (2 * j))) := by
        push_cast; rw [two_mul, pow_add]; ring
      rw [hcast_eq, ZMod.toRatAddCircle_intCast, AddCircle.coe_eq_zero_iff]
      refine ⟨2 * a₁ * b₁ + a₁ * b₂ + b₁ * a₂ + 2 * a₂ * b₂, ?_⟩
      rw [zsmul_eq_mul, mul_one]; push_cast; field_simp
    exact hasIntegralWeilBasis_of_isSelfDual (isNondegenerate_dyadicV _)
      (isSelfDual_of_isQuasiIsotropic_of_card_sq (isNondegenerate_dyadicV _) hQiso hHcard)
  · have h2pos : 0 < 2 ^ (2 * j + 1) := pow_pos (by decide) _
    have hdvd1 : 2 ^ (j + 1) ∣ 2 ^ (2 * j + 1) := pow_dvd_pow 2 (by omega)
    have hdvd2 : 2 ^ j ∣ 2 ^ (2 * j + 1) := pow_dvd_pow 2 (by omega)
    let S₁ : AddSubgroup (ZMod (2 ^ (2 * j + 1))) :=
      AddSubgroup.zmultiples ((2 ^ (j + 1) : ℕ) : ZMod (2 ^ (2 * j + 1)))
    let S₂ : AddSubgroup (ZMod (2 ^ (2 * j + 1))) :=
      AddSubgroup.zmultiples ((2 ^ j : ℕ) : ZMod (2 ^ (2 * j + 1)))
    have hS1 : Nat.card S₁ = 2 ^ j := by
      rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ h2pos.ne', Nat.gcd_eq_right hdvd1,
        show 2 * j + 1 = (j + 1) + j by omega, pow_add,
        Nat.mul_div_cancel_left _ (pow_pos (by decide) (j + 1))]
    have hS2 : Nat.card S₂ = 2 ^ (j + 1) := by
      rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ h2pos.ne', Nat.gcd_eq_right hdvd2,
        show 2 * j + 1 = j + (j + 1) by omega, pow_add,
        Nat.mul_div_cancel_left _ (pow_pos (by decide) j)]
    let H0 : AddSubgroup (ZMod (2 ^ (2 * j + 1)) × ZMod (2 ^ (2 * j + 1))) := S₁.prod S₂
    have hH0card : Nat.card H0 ^ 2 =
        Nat.card (ZMod (2 ^ (2 * j + 1)) × ZMod (2 ^ (2 * j + 1))) := by
      rw [show H0 = S₁.prod S₂ from rfl, Nat.card_congr (AddSubgroup.prodEquiv S₁ S₂).toEquiv,
        Nat.card_prod, hS1, hS2, Nat.card_prod, Nat.card_zmod, ← pow_add,
        show j + (j + 1) = 2 * j + 1 by omega]
      ring
    let H : AddSubgroup (dyadicV (2 * j + 1)) := H0
    have hHcard : Nat.card H ^ 2 = Nat.card (dyadicV (2 * j + 1)) := hH0card
    have hQiso : IsQuasiIsotropic (dyadicV (2 * j + 1)) H := by
      rw [isQuasiIsotropic_def, FiniteBilinearModule.isIsotropic_def]
      rintro ⟨x₁, x₂⟩ hx ⟨y₁, y₂⟩ hy
      obtain ⟨a₁, ha₁⟩ := AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_prod.mp hx).1
      obtain ⟨a₂, ha₂⟩ := AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_prod.mp hx).2
      obtain ⟨b₁, hb₁⟩ := AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_prod.mp hy).1
      obtain ⟨b₂, hb₂⟩ := AddSubgroup.mem_zmultiples_iff.mp (AddSubgroup.mem_prod.mp hy).2
      have hsub (m : ℕ) (z : ℤ) (c : ZMod (2 ^ (2 * j + 1)))
          (hc : z • ((2 ^ m : ℕ) : ZMod (2 ^ (2 * j + 1))) = c) :
          c = ((z * ((2 ^ m : ℕ) : ℤ) : ℤ) : ZMod (2 ^ (2 * j + 1))) := by
        rw [← hc, zsmul_eq_mul]; push_cast; ring
      have hx₁ := hsub (j + 1) a₁ x₁ ha₁
      have hx₂ := hsub j a₂ x₂ ha₂
      have hy₁ := hsub (j + 1) b₁ y₁ hb₁
      have hy₂ := hsub j b₂ y₂ hb₂
      change (dyadicV (2 * j + 1)).toFiniteBilinearModule.pairing (x₁, x₂) (y₁, y₂) = 0
      rw [dyadicV_pairing, hx₁, hx₂, hy₁, hy₂]
      have hcast_eq : (2 : ZMod (2 ^ (2 * j + 1))) *
            ((a₁ * ((2 ^ (j + 1) : ℕ) : ℤ) : ℤ) : ZMod _) *
            ((b₁ * ((2 ^ (j + 1) : ℕ) : ℤ) : ℤ) : ZMod _) +
          ((a₁ * ((2 ^ (j + 1) : ℕ) : ℤ) : ℤ) : ZMod _) *
            ((b₂ * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod _) +
          ((b₁ * ((2 ^ (j + 1) : ℕ) : ℤ) : ℤ) : ZMod _) *
            ((a₂ * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod _) +
          (2 : ZMod (2 ^ (2 * j + 1))) * ((a₂ * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod _) *
            ((b₂ * ((2 ^ j : ℕ) : ℤ) : ℤ) : ZMod _) =
          ((((4 * a₁ * b₁ + a₁ * b₂ + b₁ * a₂ + a₂ * b₂ : ℤ) *
            ((2 ^ (2 * j + 1) : ℕ) : ℤ)) : ℤ) : ZMod (2 ^ (2 * j + 1))) := by
        push_cast; rw [show 2 * j + 1 = j + j + 1 by omega, pow_add, pow_add, pow_one]; ring
      rw [hcast_eq, ZMod.toRatAddCircle_intCast, AddCircle.coe_eq_zero_iff]
      refine ⟨4 * a₁ * b₁ + a₁ * b₂ + b₁ * a₂ + a₂ * b₂, ?_⟩
      rw [zsmul_eq_mul, mul_one]; push_cast; field_simp
    exact hasIntegralWeilBasis_of_isSelfDual (isNondegenerate_dyadicV _)
      (isSelfDual_of_isQuasiIsotropic_of_card_sq (isNondegenerate_dyadicV _) hQiso hHcard)

end DyadicGenerators

/-! ## Dyadic Cyclic Descent: `dyadicCyclic k θ` -/

section DyadicCyclicDescent

private lemma dyadicCyclic_pairing_zmultiples {k m₁ m₂ : ℕ} [NeZero k] (θ : ℤ)
    (hm : k ≤ m₁ + m₂) {x y : ZMod (2 ^ k)}
    (hx : x ∈ AddSubgroup.zmultiples ((2 ^ m₁ : ℕ) : ZMod (2 ^ k)))
    (hy : y ∈ AddSubgroup.zmultiples ((2 ^ m₂ : ℕ) : ZMod (2 ^ k))) :
    (dyadicCyclic k θ).toFiniteBilinearModule.pairing x y = 0 := by
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  have hx' : x = ((a * (2 ^ m₁ : ℕ) : ℤ) : ZMod (2 ^ k)) := by
    rw [← ha, zsmul_eq_mul]; push_cast; ring
  have hy' : y = ((b * (2 ^ m₂ : ℕ) : ℤ) : ZMod (2 ^ k)) := by
    rw [← hb, zsmul_eq_mul]; push_cast; ring
  rw [hx', hy', dyadicCyclic_pairing_intCast]
  refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨θ * a * b * (2 ^ (m₁ + m₂ - k) : ℕ), ?_⟩
  rw [zsmul_eq_mul, mul_one]
  have hpow : (2 : ℚ) ^ m₁ * (2 : ℚ) ^ m₂ = (2 : ℚ) ^ k * (2 : ℚ) ^ (m₁ + m₂ - k) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hm]
  have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
  push_cast
  field_simp [h2k]
  rw [show (θ : ℚ) * a * b * (2 : ℚ) ^ m₁ * (2 : ℚ) ^ m₂ =
      θ * a * b * ((2 : ℚ) ^ m₁ * (2 : ℚ) ^ m₂) by ring, hpow]
  ring

private lemma dyadicCyclic_quadratic_zmultiples {k m : ℕ} [NeZero k] (θ : ℤ)
    (hm : k + 1 ≤ 2 * m) {x : ZMod (2 ^ k)}
    (hx : x ∈ AddSubgroup.zmultiples ((2 ^ m : ℕ) : ZMod (2 ^ k))) :
    (dyadicCyclic k θ).quadratic x = 0 := by
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  have hx' : x = ((a * (2 ^ m : ℕ) : ℤ) : ZMod (2 ^ k)) := by
    rw [← ha, zsmul_eq_mul]; push_cast; ring
  rw [hx', dyadicCyclic_quadratic_intCast]
  refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨θ * a ^ 2 * (2 ^ (2 * m - (k + 1)) : ℕ), ?_⟩
  rw [zsmul_eq_mul, mul_one]
  have hpow : ((2 : ℚ) ^ m) ^ 2 = (2 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (2 * m - (k + 1)) := by
    rw [← pow_mul, mul_comm m 2, ← pow_add, Nat.add_sub_cancel' hm]
  have h2k : (2 : ℚ) ^ (k + 1) ≠ 0 := by positivity
  push_cast
  field_simp [h2k]
  rw [show (θ : ℚ) * a ^ 2 * (2 : ℚ) ^ (2 * m - (k + 1)) * (2 : ℚ) ^ (k + 1) =
      θ * a ^ 2 * ((2 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (2 * m - (k + 1))) by ring, ← hpow]

private noncomputable def zmodSubgroup (n m : ℕ) : AddSubgroup (ZMod n) :=
  AddSubgroup.zmultiples (m : ZMod n)

private lemma mem_zmodSubgroup_iff {n m : ℕ} (x : ZMod n) :
    x ∈ zmodSubgroup n m ↔ ∃ a : ℤ, a • (m : ZMod n) = x :=
  AddSubgroup.mem_zmultiples_iff

private lemma zmodSubgroup_le_of_dvd {n m₁ m₂ : ℕ} (hd : m₂ ∣ m₁) :
    zmodSubgroup n m₁ ≤ zmodSubgroup n m₂ := by
  rw [zmodSubgroup, zmodSubgroup, AddSubgroup.zmultiples_le, AddSubgroup.mem_zmultiples_iff]
  obtain ⟨k, hk⟩ := hd
  refine ⟨(k : ℤ), ?_⟩
  rw [natCast_zsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_comm, ← hk]

private lemma card_zmodSubgroup_pow {p n m : ℕ} (hp : 0 < p) (hm : m ≤ n) :
    Nat.card (zmodSubgroup (p ^ n) (p ^ m)) = p ^ (n - m) :=
  zmod_pow_card_zmultiples hp hm

private lemma nsmul_mem_zmodSubgroup_pow {p n m : ℕ} (x : ZMod (p ^ n))
    (hx : x ∈ zmodSubgroup (p ^ n) (p ^ m)) :
    p • x ∈ zmodSubgroup (p ^ n) (p ^ (m + 1)) := by
  obtain ⟨t, rfl⟩ := (mem_zmodSubgroup_iff x).mp hx
  rw [mem_zmodSubgroup_iff]
  refine ⟨t, ?_⟩
  rw [smul_comm, zsmul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]
  push_cast; rw [pow_succ]; ring

private lemma zmod_mul_add_sub_dvd {p m_sub : ℕ} (hp : 0 < p) (x y : ZMod (p ^ m_sub)) :
    ∃ q : ℤ, (p * ((x + y).val : ℤ) - (p * x.val + p * y.val)) = q * (p ^ (m_sub + 1) : ℤ) := by
  have : NeZero (p ^ m_sub) := ⟨pow_ne_zero _ hp.ne'⟩
  have hdvd_mod : ((p ^ m_sub : ℕ) : ℤ) ∣ (((x + y).val : ℤ) - (x.val + y.val)) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ m_sub)).mp ?_
    rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_self]
  obtain ⟨q, hq⟩ := hdvd_mod
  refine ⟨q, ?_⟩
  have hpow : (p ^ (m_sub + 1) : ℤ) = p * (p ^ m_sub : ℤ) := by rw [pow_succ']
  calc (p : ℤ) * ((x + y).val : ℤ) - (p * x.val + p * y.val)
      = p * (((x + y).val : ℤ) - (x.val + y.val)) := by ring
    _ = p * (((p ^ m_sub : ℕ) : ℤ) * q) := by rw [hq]
    _ = q * (p ^ (m_sub + 1) : ℤ) := by push_cast at *; rw [hpow]; ring

private lemma zmod_mul_dvd_cast_zero {p k m_sub : ℕ} (hp : 0 < p) (hk : k = m_sub + 2)
    (z : ZMod (p ^ m_sub))
    (hz : ((p * z.val : ℕ) : ZMod (p ^ k)) ∈ zmodSubgroup (p ^ k) (p ^ (m_sub + 1))) :
    z = 0 := by
  have : NeZero (p ^ m_sub) := ⟨pow_ne_zero _ hp.ne'⟩
  obtain ⟨q, hq⟩ := (mem_zmodSubgroup_iff _).mp hz
  rw [zsmul_eq_mul] at hq
  have hq' : ((q * (p ^ (m_sub + 1) : ℕ) : ℤ) : ZMod (p ^ k)) =
      (((p * z.val : ℕ) : ℤ) : ZMod (p ^ k)) := by simpa using hq
  rw [ZMod.intCast_eq_intCast_iff, Int.modEq_iff_dvd] at hq'
  obtain ⟨r, hr⟩ := hq'
  have hk_eq : (p ^ k : ℤ) = (p ^ (m_sub + 1) : ℤ) * p := by
    rw [hk, pow_succ]
  have hdvd_p : (p ^ (m_sub + 1) : ℤ) ∣ (p * (z.val : ℤ)) := by
    refine ⟨q + p * r, ?_⟩
    have hhr : (p : ℤ) * z.val - q * (p ^ (m_sub + 1) : ℤ) = (p ^ k : ℤ) * r := by
      simpa using hr
    calc (p : ℤ) * (z.val : ℤ)
        = q * (p ^ (m_sub + 1) : ℤ) + (p ^ k : ℤ) * r := by linarith
      _ = q * (p ^ (m_sub + 1) : ℤ) + (p ^ (m_sub + 1) : ℤ) * p * r := by rw [hk_eq]
      _ = (p ^ (m_sub + 1) : ℤ) * (q + p * r) := by ring
  have hdvd_m : (p ^ m_sub : ℤ) ∣ (z.val : ℤ) := by
    obtain ⟨w, hw⟩ := hdvd_p
    refine ⟨w, ?_⟩
    have hpow : (p ^ (m_sub + 1) : ℤ) = p * (p ^ m_sub : ℤ) := by
      rw [pow_succ']
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
    exact mul_left_cancel₀ hp0 (by calc (p : ℤ) * (z.val : ℤ) = (p ^ (m_sub + 1) : ℤ) * w := hw
      _ = p * ((p ^ m_sub : ℤ) * w) := by rw [hpow, mul_assoc])
  rw [← ZMod.natCast_zmod_val z]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd z.val (p ^ m_sub)).mpr hdvd_m

private lemma hasIntegralWeilBasis_dyadicCyclic_pos {θ : ℤ} (hθ : Odd θ) :
    ∀ k : ℕ, (hk : 1 ≤ k) →
      let : NeZero k := ⟨Nat.ne_of_gt hk⟩
      HasIntegralWeilBasis (dyadicCyclic k θ) ((isNondegenerate_dyadicCyclic_iff k θ).mpr hθ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hkpos
  have : NeZero k := ⟨Nat.ne_of_gt hkpos⟩
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rcases j with _ | j
    · cases hkpos
    · have hA : (dyadicCyclic (2 * (j + 1)) θ).IsNondegenerate :=
        (isNondegenerate_dyadicCyclic_iff _ θ).mpr hθ
      let H : AddSubgroup (dyadicCyclic (2 * (j + 1)) θ) :=
        zmodSubgroup (2 ^ (2 * (j + 1))) (2 ^ (j + 1))
      have hQiso : IsQuasiIsotropic (dyadicCyclic (2 * (j + 1)) θ) H := by
        rw [isQuasiIsotropic_def, FiniteBilinearModule.isIsotropic_def]
        intro x hx y hy
        exact dyadicCyclic_pairing_zmultiples θ (by omega) hx hy
      have hcard : Nat.card H ^ 2 = Nat.card (dyadicCyclic (2 * (j + 1)) θ) := by
        have hm := card_zmodSubgroup_pow (p := 2) (n := 2 * (j + 1)) (m := j + 1)
          (by decide) (by omega)
        change Nat.card (zmodSubgroup _ _) ^ 2 = Nat.card (ZMod (2 ^ (2 * (j + 1))))
        rw [hm, Nat.card_zmod, ← pow_mul]
        congr 1; omega
      exact hasIntegralWeilBasis_of_isSelfDual hA
        (isSelfDual_of_isQuasiIsotropic_of_card_sq hA hQiso hcard)
  · rcases j with _ | j
    · simpa using hasIntegralWeilBasis_dyadicCyclic_one hθ
    · let k := 2 * (j + 1) + 1
      have : NeZero k := ⟨by omega⟩
      have hA : (dyadicCyclic k θ).IsNondegenerate :=
        (isNondegenerate_dyadicCyclic_iff k θ).mpr hθ
      let J : AddSubgroup (dyadicCyclic k θ) := zmodSubgroup (2 ^ k) (2 ^ (2 * j + 2))
      let H : AddSubgroup (dyadicCyclic k θ) := zmodSubgroup (2 ^ k) (2 ^ (j + 2))
      let Hperp : AddSubgroup (dyadicCyclic k θ) := zmodSubgroup (2 ^ k) (2 ^ (j + 1))
      let Jperp : AddSubgroup (dyadicCyclic k θ) := zmodSubgroup (2 ^ k) (2 ^ 1)
      have hJcard : Nat.card J = 2 := by
        have hm := card_zmodSubgroup_pow (p := 2) (n := k) (m := 2 * j + 2) (by decide) (by omega)
        change Nat.card (zmodSubgroup (2 ^ k) (2 ^ (2 * j + 2))) = 2
        rw [hm, show k - (2 * j + 2) = 1 by omega, pow_one]
      have hJ_iso : (dyadicCyclic k θ).IsIsotropic J := by
        rw [(dyadicCyclic k θ).isIsotropic_def]
        intro x hx
        exact dyadicCyclic_quadratic_zmultiples θ (by omega) hx
      have hH_qiso : IsQuasiIsotropic (dyadicCyclic k θ) H := by
        rw [isQuasiIsotropic_def, FiniteBilinearModule.isIsotropic_def]
        intro x hx y hy
        exact dyadicCyclic_pairing_zmultiples θ (by omega) hx hy
      have hJH : J ≤ H :=
        zmodSubgroup_le_of_dvd (pow_dvd_pow 2 (by omega))
      have hHperp_eq : HPerp (dyadicCyclic k θ) H = Hperp := by
        refine orthogonalComplement_eq_of_le_of_card_mul hA (fun x hx ↦ ?_) ?_
        · rw [(dyadicCyclic k θ).toFiniteBilinearModule.mem_orthogonalComplement_iff]
          intro y hy
          rw [FiniteBilinearModule.pairing_comm]
          have hx' : (x : ZMod (2 ^ k)) ∈
              AddSubgroup.zmultiples ((2 ^ (j + 1) : ℕ) : ZMod (2 ^ k)) := hx
          have hy' : (y : ZMod (2 ^ k)) ∈
              AddSubgroup.zmultiples ((2 ^ (j + 2) : ℕ) : ZMod (2 ^ k)) := hy
          exact dyadicCyclic_pairing_zmultiples (k := k) (m₁ := j + 2) (m₂ := j + 1) θ
            (by omega) hy' hx'
        · have h1 : Nat.card H = 2 ^ (k - (j + 2)) :=
            card_zmodSubgroup_pow (by decide) (by omega)
          have h2 : Nat.card Hperp = 2 ^ (k - (j + 1)) :=
            card_zmodSubgroup_pow (by decide) (by omega)
          change Nat.card (zmodSubgroup (2 ^ k) (2 ^ (j + 2))) *
              Nat.card (zmodSubgroup (2 ^ k) (2 ^ (j + 1))) =
            Nat.card (dyadicCyclic k θ)
          have h1' : Nat.card (zmodSubgroup (2 ^ k) (2 ^ (j + 2))) = 2 ^ (k - (j + 2)) := h1
          have h2' : Nat.card (zmodSubgroup (2 ^ k) (2 ^ (j + 1))) = 2 ^ (k - (j + 1)) := h2
          rw [natCard_dyadicCyclic, h1', h2', ← pow_add]
          congr 1; omega
      have hJperp_eq : HPerp (dyadicCyclic k θ) J = Jperp := by
        refine orthogonalComplement_eq_of_le_of_card_mul hA (fun x hx ↦ ?_) ?_
        · rw [(dyadicCyclic k θ).toFiniteBilinearModule.mem_orthogonalComplement_iff]
          intro y hy
          rw [FiniteBilinearModule.pairing_comm]
          have hx' : (x : ZMod (2 ^ k)) ∈
              AddSubgroup.zmultiples ((2 ^ 1 : ℕ) : ZMod (2 ^ k)) := hx
          have hy' : (y : ZMod (2 ^ k)) ∈
              AddSubgroup.zmultiples ((2 ^ (2 * j + 2) : ℕ) : ZMod (2 ^ k)) := hy
          exact dyadicCyclic_pairing_zmultiples (k := k) (m₁ := 2 * j + 2) (m₂ := 1) θ
            (by omega) hy' hx'
        · have h2 : Nat.card Jperp = 2 ^ (k - 1) :=
            card_zmodSubgroup_pow (by decide) (by omega)
          change Nat.card (zmodSubgroup (2 ^ k) (2 ^ (2 * j + 2))) *
              Nat.card (zmodSubgroup (2 ^ k) (2 ^ 1)) =
            Nat.card (dyadicCyclic k θ)
          have h1' : Nat.card (zmodSubgroup (2 ^ k) (2 ^ (2 * j + 2))) = 2 := hJcard
          have h2' : Nat.card (zmodSubgroup (2 ^ k) (2 ^ 1)) = 2 ^ (k - 1) := h2
          rw [natCard_dyadicCyclic, h1', h2', mul_comm, ← pow_succ, show k - 1 + 1 = k by omega]
      have hexp : ∀ x ∈ HPerp (dyadicCyclic k θ) H, (2 : ℕ) • x ∈ H := fun x hx ↦ by
        rw [hHperp_eq] at hx
        have hx' : (x : ZMod (2 ^ k)) ∈ zmodSubgroup (2 ^ k) (2 ^ (j + 1)) := hx
        have hstep := nsmul_mem_zmodSubgroup_pow (p := 2) (n := k) (m := j + 1)
          (x : ZMod (2 ^ k)) hx'
        rw [show j + 1 + 1 = j + 2 by omega] at hstep
        exact hstep
      obtain ⟨HtildePerp, hT1, hT2, hT3, hT4, _⟩ :=
        exists_complement_orthogonalComplement_mod_isotropicPart hH_qiso Nat.prime_two hexp
      let hc : IsQuasiIsotropicComplement hH_qiso HtildePerp := ⟨hT1, hT2, hT3, hT4⟩
      let m_sub : ℕ := 2 * j + 1
      have : NeZero m_sub := ⟨by omega⟩
      have hm_lt : m_sub < k := by omega
      have hQ_int_dyad : HasIntegralWeilBasis (dyadicCyclic m_sub θ)
          ((isNondegenerate_dyadicCyclic_iff m_sub θ).mpr hθ) := ih m_sub hm_lt (by omega)
      have hz_mem (z : ZMod (2 ^ m_sub)) :
          ((2 * z.val : ℕ) : ZMod (2 ^ k)) ∈ HPerp (dyadicCyclic k θ) J := by
        rw [hJperp_eq]
        exact (mem_zmodSubgroup_iff _).mpr ⟨(z.val : ℤ), by simp [zsmul_eq_mul, mul_comm]⟩
      let f : ZMod (2 ^ m_sub) →+ (dyadicCyclic k θ).orthogonalQuotient J hJ_iso :=
        { toFun := fun z ↦ (dyadicCyclic k θ).orthogonalQuotientMk J hJ_iso
            ⟨((2 * z.val : ℕ) : ZMod (2 ^ k)), hz_mem z⟩
          map_zero' := by
            simp only [ZMod.val_zero, mul_zero, Nat.cast_zero]
            exact map_zero _
          map_add' := fun x y ↦ by
            rw [← map_add ((dyadicCyclic k θ).orthogonalQuotientMk J hJ_iso),
              (dyadicCyclic k θ).orthogonalQuotientMk_eq_iff]
            obtain ⟨q, hq⟩ := zmod_mul_add_sub_dvd (by decide : 0 < 2) x y
            refine (mem_zmodSubgroup_iff _).mpr ⟨q, ?_⟩
            have hcast := congrArg (Int.cast (R := ZMod (2 ^ k))) hq
            have hcast' : ((2 : ZMod (2 ^ k)) * ((x + y).val : ZMod (2 ^ k)) -
                ((2 : ZMod (2 ^ k)) * (x.val : ZMod (2 ^ k)) +
                  (2 : ZMod (2 ^ k)) * (y.val : ZMod (2 ^ k)))) =
                (q : ZMod (2 ^ k)) * ((2 ^ (m_sub + 1) : ℕ) : ZMod (2 ^ k)) := by
              simpa [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
                Int.cast_natCast] using hcast
            rw [zsmul_eq_mul, ← show m_sub + 1 = 2 * j + 2 by omega]
            change (q : ZMod (2 ^ k)) * ((2 ^ (m_sub + 1) : ℕ) : ZMod (2 ^ k)) =
              ((2 * (x + y).val : ℕ) : ZMod (2 ^ k)) -
                (((2 * x.val : ℕ) : ZMod (2 ^ k)) + ((2 * y.val : ℕ) : ZMod (2 ^ k)))
            calc (q : ZMod (2 ^ k)) * ((2 ^ (m_sub + 1) : ℕ) : ZMod (2 ^ k))
                = ((2 : ZMod (2 ^ k)) * ((x + y).val : ZMod (2 ^ k)) -
                    ((2 : ZMod (2 ^ k)) * (x.val : ZMod (2 ^ k)) +
                      (2 : ZMod (2 ^ k)) * (y.val : ZMod (2 ^ k)))) := hcast'.symm
              _ = _ := by push_cast; ring }
      have hf_bij : Function.Bijective f := by
        have hinj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          intro z hz
          rw [AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            (dyadicCyclic k θ).orthogonalQuotientMk_eq_zero_iff] at hz
          exact zmod_mul_dvd_cast_zero (by decide) (show k = m_sub + 2 by omega) z hz
        have hcardQ : Nat.card ((dyadicCyclic k θ).orthogonalQuotient J hJ_iso) = 2 ^ m_sub := by
          have hmul := IsNondegenerate.card_orthogonalQuotient_mul_card_sq
            (dyadicCyclic k θ) hA hJ_iso
          have hcardA : Nat.card (dyadicCyclic k θ) = 2 ^ k := natCard_dyadicCyclic k θ
          rw [hJcard, hcardA] at hmul
          have hsplit : 2 ^ k = 2 ^ m_sub * 2 ^ 2 := by rw [← pow_add]; congr 1
          have hmul' : Nat.card ((dyadicCyclic k θ).orthogonalQuotient J hJ_iso) * 2 ^ 2 =
              2 ^ m_sub * 2 ^ 2 := hmul.trans hsplit
          exact Nat.mul_right_cancel (by decide : 0 < 2 ^ 2) hmul'
        cases nonempty_fintype ((dyadicCyclic k θ).orthogonalQuotient J hJ_iso)
        exact (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hinj, by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod]
            exact hcardQ.symm⟩
      let eQ : Isometry (dyadicCyclic m_sub θ) ((dyadicCyclic k θ).orthogonalQuotient J hJ_iso) :=
        { toLinearEquiv := (AddEquiv.ofBijective f hf_bij).toIntLinearEquiv
          map_app' := fun z ↦ by
            let z' : ZMod (2 ^ m_sub) := z
            change ((dyadicCyclic k θ).orthogonalQuotient J hJ_iso).quadratic (f z') =
              (dyadicCyclic m_sub θ).quadratic z'
            dsimp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [(dyadicCyclic k θ).orthogonalQuotient_quadratic_mk]
            have hqA : (dyadicCyclic k θ).quadratic ((2 * z'.val : ℕ) : ZMod (2 ^ k)) =
                ((θ * (2 * z'.val : ℤ) ^ 2 / 2 ^ (k + 1) : ℚ) : AddCircle (1 : ℚ)) := by
              have h := dyadicCyclic_quadratic_intCast k θ (2 * z'.val : ℤ)
              simpa [Int.cast_natCast] using h
            have hqM : (dyadicCyclic m_sub θ).quadratic z' =
                ((θ * (z'.val : ℤ) ^ 2 / 2 ^ (m_sub + 1) : ℚ) : AddCircle (1 : ℚ)) := by
              have hz' := dyadicCyclic_quadratic_intCast m_sub θ (z'.val : ℤ)
              rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hz'
            rw [hqA, hqM]
            congr 1
            have hpow : (2 : ℚ) ^ (k + 1) = 4 * (2 : ℚ) ^ (m_sub + 1) := by
              rw [show k + 1 = m_sub + 1 + 2 by omega, pow_add]; norm_num; ring
            rw [hpow]; push_cast; ring }
      have hQ_int : HasIntegralWeilBasis ((dyadicCyclic k θ).orthogonalQuotient J hJ_iso)
          (hA.isNondegenerate_orthogonalQuotient (dyadicCyclic k θ) hJ_iso) :=
        (Isometry.hasIntegralWeilBasis_iff ((isNondegenerate_dyadicCyclic_iff m_sub θ).mpr hθ)
          eQ).mp hQ_int_dyad
      exact hasIntegralWeilBasis_of_isIsotropic_prime_step hA hc Nat.prime_two hJcard hJH hJ_iso
        hexp hQ_int

/-- Every nondegenerate Nikulin dyadic cyclic generator `dyadicCyclic k θ` (`Odd θ`) admits an
integral Weil basis. -/
theorem hasIntegralWeilBasis_dyadicCyclic (k : ℕ) [NeZero k] {θ : ℤ} (hθ : Odd θ) :
    HasIntegralWeilBasis (dyadicCyclic k θ) ((isNondegenerate_dyadicCyclic_iff k θ).mpr hθ) :=
  hasIntegralWeilBasis_dyadicCyclic_pos hθ k (Nat.one_le_iff_ne_zero.mpr (NeZero.ne k))

end DyadicCyclicDescent

/-! ## Odd Prime-Power Cyclic Descent: `oddCyclic (p ^ k)` -/

section OddCyclicDescent

private lemma oddCyclic_pairing_zmultiples {p k m₁ m₂ : ℕ} (hp_odd : Odd p) (_hk : 1 ≤ k) (θ : ℤ)
    (hm : k ≤ m₁ + m₂) {x y : ZMod (p ^ k)}
    (hx : x ∈ AddSubgroup.zmultiples ((p ^ m₁ : ℕ) : ZMod (p ^ k)))
    (hy : y ∈ AddSubgroup.zmultiples ((p ^ m₂ : ℕ) : ZMod (p ^ k))) :
    (oddCyclic (p ^ k) hp_odd.pow θ).toFiniteBilinearModule.pairing x y = 0 := by
  have hp_pos : 0 < p := hp_odd.pos
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  have hx' : x = ((a * (p ^ m₁ : ℕ) : ℤ) : ZMod (p ^ k)) := by
    rw [← ha, zsmul_eq_mul]; push_cast; ring
  have hy' : y = ((b * (p ^ m₂ : ℕ) : ℤ) : ZMod (p ^ k)) := by
    rw [← hb, zsmul_eq_mul]; push_cast; ring
  rw [hx', hy', oddCyclic_pairing_intCast]
  refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨θ * a * b * (p ^ (m₁ + m₂ - k) : ℕ), ?_⟩
  rw [zsmul_eq_mul, mul_one]
  have hpow : (p : ℚ) ^ m₁ * (p : ℚ) ^ m₂ = (p : ℚ) ^ k * (p : ℚ) ^ (m₁ + m₂ - k) := by
    rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hm]
  have hpk : (p : ℚ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_pos.ne')
  push_cast
  field_simp [hpk]
  rw [show (θ : ℚ) * a * b * (p : ℚ) ^ m₁ * (p : ℚ) ^ m₂ =
      θ * a * b * ((p : ℚ) ^ m₁ * (p : ℚ) ^ m₂) by ring, hpow]
  ring

private lemma oddCyclic_quadratic_zmultiples {p k m : ℕ} (hp_odd : Odd p) (_hk : 1 ≤ k) (θ : ℤ)
    (hm : k ≤ 2 * m) {x : ZMod (p ^ k)}
    (hx : x ∈ AddSubgroup.zmultiples ((p ^ m : ℕ) : ZMod (p ^ k))) :
    (oddCyclic (p ^ k) hp_odd.pow θ).quadratic x = 0 := by
  have hp_pos : 0 < p := hp_odd.pos
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  have hx' : x = ((a * (p ^ m : ℕ) : ℤ) : ZMod (p ^ k)) := by
    rw [← ha, zsmul_eq_mul]; push_cast; ring
  rw [hx', oddCyclic_quadratic_intCast]
  obtain ⟨t, ht⟩ := hp_odd.pow (n := k)
  refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr
    ⟨θ * (t + 1) * a ^ 2 * (p ^ (2 * m - k) : ℕ), ?_⟩
  rw [zsmul_eq_mul, mul_one]
  have htq : (p : ℚ) ^ k + 1 = 2 * (t + 1 : ℚ) := by
    have : ((p ^ k : ℕ) : ℚ) = 2 * t + 1 := by exact_mod_cast ht
    push_cast at this; linarith
  have hpow : ((p : ℚ) ^ m) ^ 2 = (p : ℚ) ^ k * (p : ℚ) ^ (2 * m - k) := by
    rw [← pow_mul, mul_comm m 2, ← pow_add, Nat.add_sub_cancel' hm]
  have hpk : (p : ℚ) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_pos.ne')
  push_cast
  field_simp [hpk]
  rw [htq, show ((p : ℚ) ^ m) ^ 2 = (p : ℚ) ^ k * (p : ℚ) ^ (2 * m - k) from hpow]
  ring

/-- Every nondegenerate odd prime-power cyclic generator `oddCyclic (p ^ k) hp_odd.pow θ` admits
an integral Weil basis. -/
theorem hasIntegralWeilBasis_oddCyclic_pow {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (k : ℕ) {θ : ℤ} (hθ : IsCoprime (p : ℤ) θ) :
    HasIntegralWeilBasis (oddCyclic (p ^ k) hp_odd.pow θ)
      ((isNondegenerate_oddCyclic_iff (p ^ k) hp_odd.pow θ).mpr (by
        simpa only [Nat.cast_pow] using hθ.pow_left)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hnd := (isNondegenerate_oddCyclic_iff (p ^ (2 * j)) hp_odd.pow θ).mpr
      (by simpa only [Nat.cast_pow] using hθ.pow_left)
    let H : AddSubgroup (oddCyclic (p ^ (2 * j)) hp_odd.pow θ) :=
      AddSubgroup.zmultiples ((p ^ j : ℕ) : ZMod (p ^ (2 * j)))
    have hlag := isLagrangian_zmultiples_oddCyclic_even_pow hp_odd j hθ
    have hself : IsSelfDual (oddCyclic (p ^ (2 * j)) hp_odd.pow θ) H :=
      ((oddCyclic (p ^ (2 * j)) hp_odd.pow θ).toFiniteBilinearModule.isLagrangian_def H).mp
        (IsLagrangian.toFiniteBilinearModule _ hlag) |>.symm
    exact hasIntegralWeilBasis_of_isSelfDual hnd hself
  · rcases j with _ | j
    · simpa using oddCyclic_prime_hasIntegralWeilBasis hp hp_odd hθ
    · let k := 2 * (j + 1) + 1
      have hkpos : 1 ≤ k := by omega
      have hA : (oddCyclic (p ^ k) hp_odd.pow θ).IsNondegenerate :=
        (isNondegenerate_oddCyclic_iff (p ^ k) hp_odd.pow θ).mpr
          (by simpa only [Nat.cast_pow] using hθ.pow_left)
      let J : AddSubgroup (oddCyclic (p ^ k) hp_odd.pow θ) :=
        zmodSubgroup (p ^ k) (p ^ (2 * j + 2))
      let H : AddSubgroup (oddCyclic (p ^ k) hp_odd.pow θ) :=
        zmodSubgroup (p ^ k) (p ^ (j + 2))
      let Hperp : AddSubgroup (oddCyclic (p ^ k) hp_odd.pow θ) :=
        zmodSubgroup (p ^ k) (p ^ (j + 1))
      let Jperp : AddSubgroup (oddCyclic (p ^ k) hp_odd.pow θ) :=
        zmodSubgroup (p ^ k) (p ^ 1)
      have hJcard : Nat.card J = p := by
        have hm := card_zmodSubgroup_pow (p := p) (n := k) (m := 2 * j + 2) hp.pos (by omega)
        change Nat.card (zmodSubgroup (p ^ k) (p ^ (2 * j + 2))) = p
        rw [hm, show k - (2 * j + 2) = 1 by omega, pow_one]
      have hJ_iso : (oddCyclic (p ^ k) hp_odd.pow θ).IsIsotropic J := by
        rw [(oddCyclic (p ^ k) hp_odd.pow θ).isIsotropic_def]
        intro x hx
        exact oddCyclic_quadratic_zmultiples hp_odd hkpos θ (by omega) hx
      have hH_qiso : IsQuasiIsotropic (oddCyclic (p ^ k) hp_odd.pow θ) H := by
        rw [isQuasiIsotropic_def, FiniteBilinearModule.isIsotropic_def]
        intro x hx y hy
        exact oddCyclic_pairing_zmultiples hp_odd hkpos θ (by omega) hx hy
      have hJH : J ≤ H :=
        zmodSubgroup_le_of_dvd (pow_dvd_pow p (by omega))
      have hHperp_eq : HPerp (oddCyclic (p ^ k) hp_odd.pow θ) H = Hperp := by
        refine orthogonalComplement_eq_of_le_of_card_mul hA (fun x hx ↦ ?_) ?_
        · rw [(oddCyclic (p ^ k) hp_odd.pow θ).toFiniteBilinearModule.mem_orthogonalComplement_iff]
          intro y hy
          rw [FiniteBilinearModule.pairing_comm]
          have hx' : (x : ZMod (p ^ k)) ∈
              AddSubgroup.zmultiples ((p ^ (j + 1) : ℕ) : ZMod (p ^ k)) := hx
          have hy' : (y : ZMod (p ^ k)) ∈
              AddSubgroup.zmultiples ((p ^ (j + 2) : ℕ) : ZMod (p ^ k)) := hy
          exact oddCyclic_pairing_zmultiples hp_odd hkpos θ (k := k) (m₁ := j + 2) (m₂ := j + 1)
            (by omega) hy' hx'
        · have h1 : Nat.card H = p ^ (k - (j + 2)) :=
            card_zmodSubgroup_pow hp.pos (by omega)
          have h2 : Nat.card Hperp = p ^ (k - (j + 1)) :=
            card_zmodSubgroup_pow hp.pos (by omega)
          change Nat.card (zmodSubgroup (p ^ k) (p ^ (j + 2))) *
              Nat.card (zmodSubgroup (p ^ k) (p ^ (j + 1))) =
            Nat.card (oddCyclic (p ^ k) hp_odd.pow θ)
          have h1' : Nat.card (zmodSubgroup (p ^ k) (p ^ (j + 2))) = p ^ (k - (j + 2)) := h1
          have h2' : Nat.card (zmodSubgroup (p ^ k) (p ^ (j + 1))) = p ^ (k - (j + 1)) := h2
          rw [natCard_oddCyclic, h1', h2', ← pow_add]
          congr 1; omega
      have hJperp_eq : HPerp (oddCyclic (p ^ k) hp_odd.pow θ) J = Jperp := by
        refine orthogonalComplement_eq_of_le_of_card_mul hA (fun x hx ↦ ?_) ?_
        · rw [(oddCyclic (p ^ k) hp_odd.pow θ).toFiniteBilinearModule.mem_orthogonalComplement_iff]
          intro y hy
          rw [FiniteBilinearModule.pairing_comm]
          have hx' : (x : ZMod (p ^ k)) ∈
              AddSubgroup.zmultiples ((p ^ 1 : ℕ) : ZMod (p ^ k)) := hx
          have hy' : (y : ZMod (p ^ k)) ∈
              AddSubgroup.zmultiples ((p ^ (2 * j + 2) : ℕ) : ZMod (p ^ k)) := hy
          exact oddCyclic_pairing_zmultiples hp_odd hkpos θ (k := k) (m₁ := 2 * j + 2) (m₂ := 1)
            (by omega) hy' hx'
        · have h2 : Nat.card Jperp = p ^ (k - 1) :=
            card_zmodSubgroup_pow hp.pos (by omega)
          change Nat.card (zmodSubgroup (p ^ k) (p ^ (2 * j + 2))) *
              Nat.card (zmodSubgroup (p ^ k) (p ^ 1)) =
            Nat.card (oddCyclic (p ^ k) hp_odd.pow θ)
          have h1' : Nat.card (zmodSubgroup (p ^ k) (p ^ (2 * j + 2))) = p := hJcard
          have h2' : Nat.card (zmodSubgroup (p ^ k) (p ^ 1)) = p ^ (k - 1) := h2
          rw [natCard_oddCyclic, h1', h2', mul_comm, ← pow_succ, show k - 1 + 1 = k by omega]
      have hexp : ∀ x ∈ HPerp (oddCyclic (p ^ k) hp_odd.pow θ) H, p • x ∈ H := fun x hx ↦ by
        rw [hHperp_eq] at hx
        have hx' : (x : ZMod (p ^ k)) ∈ zmodSubgroup (p ^ k) (p ^ (j + 1)) := hx
        have hstep := nsmul_mem_zmodSubgroup_pow (p := p) (n := k) (m := j + 1)
          (x : ZMod (p ^ k)) hx'
        rw [show j + 1 + 1 = j + 2 by omega] at hstep
        exact hstep
      obtain ⟨HtildePerp, hT1, hT2, hT3, hT4, _⟩ :=
        exists_complement_orthogonalComplement_mod_isotropicPart hH_qiso hp hexp
      let hc : IsQuasiIsotropicComplement hH_qiso HtildePerp := ⟨hT1, hT2, hT3, hT4⟩
      let m_sub : ℕ := 2 * j + 1
      have : NeZero (p ^ m_sub) := ⟨pow_ne_zero _ hp.ne_zero⟩
      have hm_lt : m_sub < k := by omega
      have hQ_int_odd : HasIntegralWeilBasis (oddCyclic (p ^ m_sub) hp_odd.pow θ)
          ((isNondegenerate_oddCyclic_iff (p ^ m_sub) hp_odd.pow θ).mpr (by
            simpa only [Nat.cast_pow] using hθ.pow_left)) := ih m_sub hm_lt
      have hz_mem (z : ZMod (p ^ m_sub)) :
          ((p * z.val : ℕ) : ZMod (p ^ k)) ∈ HPerp (oddCyclic (p ^ k) hp_odd.pow θ) J := by
        rw [hJperp_eq]
        exact (mem_zmodSubgroup_iff _).mpr ⟨(z.val : ℤ), by simp [zsmul_eq_mul, mul_comm]⟩
      let f : ZMod (p ^ m_sub) →+ (oddCyclic (p ^ k) hp_odd.pow θ).orthogonalQuotient J hJ_iso :=
        { toFun := fun z ↦ (oddCyclic (p ^ k) hp_odd.pow θ).orthogonalQuotientMk J hJ_iso
            ⟨((p * z.val : ℕ) : ZMod (p ^ k)), hz_mem z⟩
          map_zero' := by
            simp only [ZMod.val_zero, mul_zero, Nat.cast_zero]
            exact map_zero _
          map_add' := fun x y ↦ by
            rw [← map_add ((oddCyclic (p ^ k) hp_odd.pow θ).orthogonalQuotientMk J hJ_iso),
              (oddCyclic (p ^ k) hp_odd.pow θ).orthogonalQuotientMk_eq_iff]
            obtain ⟨q, hq⟩ := zmod_mul_add_sub_dvd hp.pos x y
            refine (mem_zmodSubgroup_iff _).mpr ⟨q, ?_⟩
            have hcast := congrArg (Int.cast (R := ZMod (p ^ k))) hq
            have hcast' : ((p : ZMod (p ^ k)) * ((x + y).val : ZMod (p ^ k)) -
                ((p : ZMod (p ^ k)) * (x.val : ZMod (p ^ k)) +
                  (p : ZMod (p ^ k)) * (y.val : ZMod (p ^ k)))) =
                (q : ZMod (p ^ k)) * ((p ^ (m_sub + 1) : ℕ) : ZMod (p ^ k)) := by
              simpa [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
                using hcast
            rw [zsmul_eq_mul, ← show m_sub + 1 = 2 * j + 2 by omega]
            change (q : ZMod (p ^ k)) * ((p ^ (m_sub + 1) : ℕ) : ZMod (p ^ k)) =
              ((p * (x + y).val : ℕ) : ZMod (p ^ k)) -
                (((p * x.val : ℕ) : ZMod (p ^ k)) + ((p * y.val : ℕ) : ZMod (p ^ k)))
            calc (q : ZMod (p ^ k)) * ((p ^ (m_sub + 1) : ℕ) : ZMod (p ^ k))
                = ((p : ZMod (p ^ k)) * ((x + y).val : ZMod (p ^ k)) -
                    ((p : ZMod (p ^ k)) * (x.val : ZMod (p ^ k)) +
                      (p : ZMod (p ^ k)) * (y.val : ZMod (p ^ k)))) := hcast'.symm
              _ = _ := by push_cast; ring }
      have hf_bij : Function.Bijective f := by
        have hinj : Function.Injective f := by
          rw [injective_iff_map_eq_zero]
          intro z hz
          rw [AddMonoidHom.coe_mk, ZeroHom.coe_mk,
            (oddCyclic (p ^ k) hp_odd.pow θ).orthogonalQuotientMk_eq_zero_iff] at hz
          exact zmod_mul_dvd_cast_zero hp.pos (show k = m_sub + 2 by omega) z hz
        have hcardQ :
            Nat.card ((oddCyclic (p ^ k) hp_odd.pow θ).orthogonalQuotient J hJ_iso) =
              p ^ m_sub := by
          have hmul := IsNondegenerate.card_orthogonalQuotient_mul_card_sq
            (oddCyclic (p ^ k) hp_odd.pow θ) hA hJ_iso
          have hcardA : Nat.card (oddCyclic (p ^ k) hp_odd.pow θ) = p ^ k :=
            natCard_oddCyclic (p ^ k) hp_odd.pow θ
          rw [hJcard, hcardA] at hmul
          have hsplit : p ^ k = p ^ m_sub * p ^ 2 := by
            rw [← pow_add]; congr 1
          have hmul' :
              Nat.card ((oddCyclic (p ^ k) hp_odd.pow θ).orthogonalQuotient J hJ_iso) * p ^ 2 =
                p ^ m_sub * p ^ 2 := hmul.trans hsplit
          exact Nat.mul_right_cancel (pow_pos hp.pos 2) hmul'
        cases nonempty_fintype ((oddCyclic (p ^ k) hp_odd.pow θ).orthogonalQuotient J hJ_iso)
        exact (Fintype.bijective_iff_injective_and_card f).mpr
          ⟨hinj, by
            rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod]
            exact hcardQ.symm⟩
      let eQ : Isometry (oddCyclic (p ^ m_sub) hp_odd.pow θ)
          ((oddCyclic (p ^ k) hp_odd.pow θ).orthogonalQuotient J hJ_iso) :=
        { toLinearEquiv := (AddEquiv.ofBijective f hf_bij).toIntLinearEquiv
          map_app' := fun z ↦ by
            let z' : ZMod (p ^ m_sub) := z
            change ((oddCyclic (p ^ k) hp_odd.pow θ).orthogonalQuotient J hJ_iso).quadratic
                (f z') =
              (oddCyclic (p ^ m_sub) hp_odd.pow θ).quadratic z'
            dsimp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
            rw [(oddCyclic (p ^ k) hp_odd.pow θ).orthogonalQuotient_quadratic_mk]
            have h2k : 2 + m_sub = k := by omega
            have hpow1 := pow_nsmul_oddCyclic_quadratic hp_odd 2 m_sub θ
              (z'.val : ZMod (p ^ (2 + m_sub)))
            have hcast : ZMod.castHom (pow_dvd_pow p (Nat.le_add_left m_sub 2)) (ZMod (p ^ m_sub))
                (z'.val : ZMod (p ^ (2 + m_sub))) = z' := by
              rw [map_natCast, ZMod.natCast_zmod_val]
            rw [hcast] at hpow1
            have hq_lhs : (oddCyclic (p ^ k) hp_odd.pow θ).quadratic
                  ((p * z'.val : ℕ) : ZMod (p ^ k)) =
                (p ^ 2) • (oddCyclic (p ^ k) hp_odd.pow θ).quadratic (z'.val : ZMod (p ^ k)) := by
              have hq1 := oddCyclic_quadratic_intCast (p ^ k) hp_odd.pow θ ((p * z'.val : ℕ) : ℤ)
              have hq2 := oddCyclic_quadratic_intCast (p ^ k) hp_odd.pow θ (z'.val : ℤ)
              rw [Int.cast_natCast] at hq1 hq2
              rw [hq1, hq2, ← AddCircle.coe_nsmul, nsmul_eq_mul]
              congr 1
              push_cast; ring
            have hq_2k : (oddCyclic (p ^ (2 + m_sub)) hp_odd.pow θ).quadratic
                  (z'.val : ZMod (p ^ (2 + m_sub))) =
                (oddCyclic (p ^ k) hp_odd.pow θ).quadratic (z'.val : ZMod (p ^ k)) := by
              have h1 := oddCyclic_quadratic_intCast (p ^ (2 + m_sub)) hp_odd.pow θ (z'.val : ℤ)
              have h2 := oddCyclic_quadratic_intCast (p ^ k) hp_odd.pow θ (z'.val : ℤ)
              rw [Int.cast_natCast] at h1 h2
              rw [h1, h2, h2k]
            rw [hq_lhs, ← hq_2k]
            exact hpow1 }
      have hQ_int : HasIntegralWeilBasis ((oddCyclic (p ^ k) hp_odd.pow θ).orthogonalQuotient
            J hJ_iso)
          (hA.isNondegenerate_orthogonalQuotient (oddCyclic (p ^ k) hp_odd.pow θ) hJ_iso) :=
        (Isometry.hasIntegralWeilBasis_iff _ eQ).mp hQ_int_odd
      exact hasIntegralWeilBasis_of_isIsotropic_prime_step hA hc hp hJcard hJH hJ_iso hexp hQ_int

end OddCyclicDescent

end Papers.arxiv_2106_03247
