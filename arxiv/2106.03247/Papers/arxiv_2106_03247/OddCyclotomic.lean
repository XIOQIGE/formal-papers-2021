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

public import Papers.arxiv_2106_03247.IntegralBasisCore
public import PaperLib.LinearAlgebra.FiniteBilinearModule.Witt.Anisotropic

import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Cyclotomic Integrality and Polynomial Annihilator Helpers for Odd Prime Modules

Preparation for Lemma 4.5 (`\label{irrodd}`) of Shaul Zemel, *Integral Bases and Invariant
Vectors for Weil Representations* (`arXiv:2106.03247`):
- `oddCyclic_primitiveRoot`, `oddCyclic_expCircle_quadratic`, `oddCyclic_expCircle_pairing`,
  `oddCyclic_expCircle_neg_pairing`: root-of-unity structure on `oddCyclic p hp_odd θ`.
- `isIntegral_sqrt_div_prod_one_sub`: algebraic integrality of
  `√p / ∏ j : Fin n, (1 - ζ ^ f j)` via squaring and cancelling `(1 - ζ) ^ (2 * n)` against
  `p = ∏_{k=1}^{p-1} (1 - ζ ^ k)`.
- `isIntegral_coeff_prod_X_sub_C`, `aeval_eq_sum_lt`, `aeval_eigenvector`: polynomial
  annihilator tools for `weilRep hA mpT`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real

/-! ## Roots of unity and algebraic integrality for odd prime cyclic modules -/

section RootOfUnityAndIntegrality

/-- The primitive `p`-th root of unity `ζ = e(q(1))` attached to `oddCyclic p hp_odd θ`. -/
theorem oddCyclic_primitiveRoot {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) :
    IsPrimitiveRoot (expCircle ((oddCyclic p hp_odd θ).quadratic (1 : ZMod p))) p := by
  let A := oddCyclic p hp_odd θ
  let ζ := expCircle ((oddCyclic p hp_odd θ).quadratic (1 : ZMod p))
  refine (IsPrimitiveRoot.iff_def ζ p).mpr ⟨?_, fun l hl ↦ ?_⟩
  · change expCircle ((oddCyclic p hp_odd θ).quadratic (1 : ZMod p)) ^ p = 1
    rw [← AddChar.map_nsmul_eq_pow]
    have hq : Nat.card A • A.quadratic ((1 : ZMod p) : A) = 0 :=
      A.natCard_nsmul_quadratic_of_odd ((natCard_oddCyclic p hp_odd θ).symm ▸ hp_odd) (1 : ZMod p)
    rw [natCard_oddCyclic] at hq
    change p • (oddCyclic p hp_odd θ).quadratic (1 : ZMod p) = 0 at hq
    rw [hq, AddChar.map_zero_eq_one]
  · have hq0 : l • (oddCyclic p hp_odd θ).quadratic (1 : ZMod p) = 0 :=
      TauCeti.expCircle_eq_one_iff.mp (by simpa only [ζ, AddChar.map_nsmul_eq_pow] using hl)
    have h2l : (2 * l) • (oddCyclic p hp_odd θ).quadratic ((1 : ℤ) : ZMod p) = 0 := by
      rw [mul_comm 2 l, mul_nsmul]
      have h1 : ((1 : ℤ) : ZMod p) = (1 : ZMod p) := Int.cast_one
      rw [h1, hq0, nsmul_zero]
    have hcoe : ((θ * l / p : ℚ) : AddCircle (1 : ℚ)) = 0 := by
      rw [oddCyclic_quadratic_intCast, ← AddCircle.coe_nsmul, nsmul_eq_mul] at h2l
      have hdiff : (((θ * l / p : ℚ) - (2 * l : ℕ) * (θ * (p + 1) * (1 : ℤ) ^ 2 / (2 * p)) : ℚ) :
          AddCircle (1 : ℚ)) = 0 := by
        refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨-(θ * l), ?_⟩
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        rw [zsmul_eq_mul, mul_one]
        push_cast
        field_simp
        ring
      rw [AddCircle.coe_sub, h2l, sub_zero] at hdiff
      exact hdiff
    have hdvdZ : (p : ℤ) ∣ θ * (l : ℤ) :=
      (AddCircle.coe_intCast_div_natCast_eq_zero_iff hp.ne_zero (θ * l)).mp
        (by simpa only [Int.cast_mul, Int.cast_natCast] using hcoe)
    exact Int.natCast_dvd_natCast.mp (hθ.dvd_of_dvd_mul_left hdvdZ)

/-- `e(q(k)) = ζ ^ (k ^ 2)` on `oddCyclic p hp_odd θ` for `k : ℕ`. -/
theorem oddCyclic_expCircle_quadratic {p : ℕ} (hp_odd : Odd p) (θ : ℤ) (k : ℕ) :
    expCircle ((oddCyclic p hp_odd θ).quadratic (k : ZMod p)) =
      expCircle ((oddCyclic p hp_odd θ).quadratic (1 : ZMod p)) ^ (k ^ 2) := by
  rw [show (k : ZMod p) = ((k : ℤ) : ZMod p) by simp,
    show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by simp,
    oddCyclic_quadratic_intCast, oddCyclic_quadratic_intCast, ← AddChar.map_nsmul_eq_pow,
    ← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  ring_nf

/-- `e(b(a, b)) = ζ ^ (2 * a * b)` on `oddCyclic p hp_odd θ` for `a b : ℕ`. -/
theorem oddCyclic_expCircle_pairing {p : ℕ} (hp_odd : Odd p) (θ : ℤ) (a b : ℕ) :
    expCircle ((oddCyclic p hp_odd θ).toFiniteBilinearModule.pairing (a : ZMod p) (b : ZMod p)) =
      expCircle ((oddCyclic p hp_odd θ).quadratic (1 : ZMod p)) ^ (2 * a * b) := by
  rw [show (a : ZMod p) = ((a : ℤ) : ZMod p) by simp,
    show (b : ZMod p) = ((b : ℤ) : ZMod p) by simp,
    show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by simp,
    oddCyclic_pairing_intCast, oddCyclic_quadratic_intCast, ← AddChar.map_nsmul_eq_pow,
    ← AddCircle.coe_nsmul]
  congr 1
  rw [← sub_eq_zero, ← AddCircle.coe_sub]
  refine (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨-(θ * a * b), ?_⟩
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_odd.pos.ne'
  rw [zsmul_eq_mul, nsmul_eq_mul, mul_one]
  push_cast
  field_simp
  ring

/-- Negated pairing exponential `e(-b(a, b)) = ζ ^ (-(2 * a * b : ℤ))`. -/
theorem oddCyclic_expCircle_neg_pairing {p : ℕ} (hp_odd : Odd p) (θ : ℤ) (a b : ℕ) :
    expCircle (-(oddCyclic p hp_odd θ).toFiniteBilinearModule.pairing
        (a : ZMod p) (b : ZMod p)) =
      expCircle ((oddCyclic p hp_odd θ).quadratic (1 : ZMod p)) ^ (-(2 * a * b : ℤ)) := by
  rw [AddChar.map_neg_eq_inv, oddCyclic_expCircle_pairing, zpow_neg, ← zpow_natCast]
  push_cast
  rfl

private lemma exists_unit_mul_one_sub {p : ℕ} (hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    {a : ℕ} (ha : ¬ p ∣ a) :
    ∃ u : (Algebra.adjoin ℤ ({ζ} : Set ℂ))ˣ, 1 - ζ ^ a = (u : ℂ) * (1 - ζ) := by
  let S := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  let ζS : S := ⟨ζ, Algebra.subset_adjoin rfl⟩
  have hζS : IsPrimitiveRoot ζS p := (IsPrimitiveRoot.iff_def ζS p).mpr
    ⟨Subtype.ext hζ.pow_eq_one, fun l hl ↦ hζ.dvd_of_pow_eq_one l (congrArg Subtype.val hl)⟩
  have hu := hζS.geom_sum_isUnit hp.two_le (hp.coprime_iff_not_dvd.mpr ha).symm
  refine ⟨hu.unit, ?_⟩
  have hgeom := congrArg (fun x : S ↦ -(x : ℂ)) (geom_sum_mul ζS a)
  simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow, OneMemClass.coe_one,
    neg_sub, neg_mul_eq_mul_neg] at hgeom
  rw [← hgeom, hu.unit_spec]

private lemma prod_X_sub_C_dvd_geomSum {p : ℕ} (_hp : p.Prime) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) :
    ∀ s : Finset (Fin (p - 1)),
      (∏ k ∈ s, (Polynomial.X - Polynomial.C (ζ ^ (k.1 + 1)))) ∣
        ∑ i ∈ Finset.range p, Polynomial.X ^ i := by
  classical
  let P : Polynomial ℂ := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hroot : P.IsRoot (ζ ^ (a.1 + 1)) := by
      have hne : ζ ^ (a.1 + 1) ≠ 1 := fun h ↦ by
        have hd := hζ.dvd_of_pow_eq_one (a.1 + 1) h
        have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
        have hlt : a.1 + 1 < p := by have := a.2; omega
        omega
      have hgm := geom_sum_mul (ζ ^ (a.1 + 1)) p
      have hp0 : (ζ ^ (a.1 + 1)) ^ p - 1 = 0 := by
        rw [← pow_mul, mul_comm (a.1 + 1) p, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      rw [hp0] at hgm
      have heval : P.eval (ζ ^ (a.1 + 1)) = ∑ i ∈ Finset.range p, (ζ ^ (a.1 + 1)) ^ i := by
        simp [P]
      rw [Polynomial.IsRoot, heval]
      exact (mul_eq_zero.mp hgm).resolve_right (sub_ne_zero.mpr hne)
    have hdvd1 : (Polynomial.X - Polynomial.C (ζ ^ (a.1 + 1))) ∣ P :=
      Polynomial.dvd_iff_isRoot.mpr hroot
    have hcop : IsCoprime (Polynomial.X - Polynomial.C (ζ ^ (a.1 + 1)))
        (∏ k ∈ s, (Polynomial.X - Polynomial.C (ζ ^ (k.1 + 1)))) := by
      refine IsCoprime.prod_right fun k hk ↦ ?_
      have hne_val : ζ ^ (a.1 + 1) ≠ ζ ^ (k.1 + 1) := fun heq ↦ by
        have hka : a = k := Fin.ext <| by
          have := hζ.injOn_pow (Finset.mem_range.mpr (by have := a.2; omega))
            (Finset.mem_range.mpr (by have := k.2; omega)) heq
          omega
        exact ha (hka ▸ hk)
      refine ⟨-Polynomial.C (ζ ^ (a.1 + 1) - ζ ^ (k.1 + 1))⁻¹,
        Polynomial.C (ζ ^ (a.1 + 1) - ζ ^ (k.1 + 1))⁻¹, ?_⟩
      rw [neg_mul, add_comm, ← sub_eq_add_neg, ← mul_sub,
        show (Polynomial.X - Polynomial.C (ζ ^ (k.1 + 1))) -
          (Polynomial.X - Polynomial.C (ζ ^ (a.1 + 1))) =
          Polynomial.C (ζ ^ (a.1 + 1) - ζ ^ (k.1 + 1)) by simp [map_sub],
        ← Polynomial.C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne_val), Polynomial.C_1]
    exact hcop.mul_dvd hdvd1 ih

private lemma prod_one_sub_pow_eq_natCast {p : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) :
    ∏ k : Fin (p - 1), (1 - ζ ^ (k.1 + 1)) = (p : ℂ) := by
  let F : Polynomial ℂ := ∏ k : Fin (p - 1), (Polynomial.X - Polynomial.C (ζ ^ (k.1 + 1)))
  let P : Polynomial ℂ := ∑ i ∈ Finset.range p, Polynomial.X ^ i
  have hdvd : F ∣ P := prod_X_sub_C_dvd_geomSum hp hζ Finset.univ
  have hmonF : F.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hdegF : F.natDegree = p - 1 := by
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.univ)
      (h := fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp_rw [Polynomial.natDegree_X_sub_C]
    simp
  have hP_coeff : ∀ k : ℕ, P.coeff k = if k < p then 1 else 0 := fun k ↦ by
    dsimp [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  have hdegP : P.natDegree = p - 1 := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero ?_)
    · rw [hP_coeff, ite_eq_right (by have := hp.pos; omega)]
    · rw [hP_coeff, ite_eq_left (by have := hp.two_le; omega)]; exact one_ne_zero
  have hmonP : P.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdegP, hP_coeff,
      ite_eq_left (by have := hp.two_le; omega)]
  have hFP : F = P := by
    obtain ⟨Q, hQ⟩ := hdvd
    have hP0 : P ≠ 0 := hmonP.ne_zero
    have hQ0 : Q ≠ 0 := fun h ↦ by simp only [h, mul_zero] at hQ; exact hP0 hQ
    have hdegQ : Q.natDegree = 0 := by
      have hadd := Polynomial.natDegree_mul hmonF.ne_zero hQ0
      rw [← hQ, hdegP, hdegF] at hadd
      omega
    have hmonQ : Q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hQ
      rw [Polynomial.leadingCoeff_mul, hmonF.leadingCoeff, one_mul, hmonP.leadingCoeff] at hlc
      exact hlc.symm
    have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonQ hdegQ
    rw [hQ, hQ1, mul_one]
  have heval := congrArg (Polynomial.eval (1 : ℂ)) hFP
  simpa [F, P, Polynomial.eval_prod] using heval

/-- Algebraic integrality of `√p / ∏ j : Fin n, (1 - ζ ^ f j)` (`2 * n + 1 = p`) when `p ∤ f j`
for all `j`. Proved by squaring to eliminate `(1 - ζ) ^ (2 * n)` against
`p = ∏_{k=1}^{p-1} (1 - ζ ^ k)`. -/
theorem isIntegral_sqrt_div_prod_one_sub {p n : ℕ} (hp : p.Prime) (hn : 2 * n + 1 = p)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p) (f : Fin n → ℕ) (hf : ∀ j, ¬ p ∣ f j) :
    IsIntegral ℤ ((√(p : ℝ) : ℂ) / ∏ j : Fin n, (1 - ζ ^ f j)) := by
  let S := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_one hp.ne_zero, by simp [hζ.pow_eq_one]⟩
  have hS_int : ∀ z : S, IsIntegral ℤ (z : ℂ) := fun z ↦
    Algebra.adjoin_induction (fun _ hx ↦ hx ▸ hζ_int) (fun _ ↦ isIntegral_algebraMap)
      (fun _ _ _ _ ↦ IsIntegral.add) (fun _ _ _ _ ↦ IsIntegral.mul) z.2
  have hunit_prod : ∀ {ι : Type} (s : Finset ι) (g : ι → ℕ), (∀ i ∈ s, ¬ p ∣ g i) →
      ∃ u : Sˣ, ∏ i ∈ s, (1 - ζ ^ g i) = (u : ℂ) * (1 - ζ) ^ s.card := by
    classical
    intro ι s g hg
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert a s ha ih =>
      obtain ⟨ua, hua⟩ := exists_unit_mul_one_sub hp hζ (hg a (Finset.mem_insert_self a s))
      obtain ⟨us, hus⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      refine ⟨ua * us, ?_⟩
      rw [Finset.prod_insert ha, hua, hus, Finset.card_insert_of_notMem ha, pow_succ',
        Units.val_mul, Subalgebra.coe_mul]
      ring
  obtain ⟨u, hu⟩ := hunit_prod (ι := Fin n) Finset.univ f fun j _ ↦ hf j
  have hpf_ndvd : ∀ k ∈ (Finset.univ : Finset (Fin (p - 1))), ¬ p ∣ (k.1 + 1) := fun k _ hd ↦ by
    have := Nat.le_of_dvd (Nat.succ_pos _) hd; have := k.2; omega
  obtain ⟨w, hw⟩ := hunit_prod (ι := Fin (p - 1)) Finset.univ
    (fun k : Fin (p - 1) ↦ k.1 + 1) hpf_ndvd
  have hp_eq : (p : ℂ) = (w : ℂ) * (1 - ζ) ^ (2 * n) := by
    rw [← prod_one_sub_pow_eq_natCast hp hζ, hw]
    simp [show p - 1 = 2 * n by omega]
  have h1ζ_ne : (1 - ζ) ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp.one_lt).symm
  have hu_ne : (u : ℂ) ≠ 0 := fun h ↦ by
    have h1 : ((u * u⁻¹ : Sˣ) : ℂ) = (u : ℂ) * (u⁻¹ : Sˣ) := by
      rw [Units.val_mul, Subalgebra.coe_mul]
    rw [mul_inv_cancel, Units.val_one, OneMemClass.coe_one, h, zero_mul] at h1
    exact one_ne_zero h1
  let c : ℂ := (√(p : ℝ) : ℂ) / ∏ j : Fin n, (1 - ζ ^ f j)
  have hc2_eq : c ^ 2 = ((w * u⁻¹ ^ 2 : Sˣ) : S) := by
    dsimp only [c]
    rw [div_pow, ← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), ofReal_natCast, hu,
      Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, mul_comm n 2, hp_eq]
    have hmul : (w : ℂ) * (1 - ζ) ^ (2 * n) / ((u : ℂ) ^ 2 * (1 - ζ) ^ (2 * n)) =
        (w : ℂ) * (u : ℂ)⁻¹ ^ 2 := by
      have hpow_ne : (1 - ζ) ^ (2 * n) ≠ 0 := pow_ne_zero _ h1ζ_ne
      field_simp [hpow_ne, hu_ne]
    rw [hmul]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Subalgebra.coe_mul, Subalgebra.coe_pow]
    have hu_inv : (u : ℂ)⁻¹ = ((u⁻¹ : Sˣ) : ℂ) :=
      inv_eq_of_mul_eq_one_right (by exact_mod_cast congrArg Subtype.val u.mul_inv)
    rw [hu_inv]
  have hc2_int : IsIntegral ℤ (c ^ 2) := hc2_eq ▸ hS_int _
  have hcR : IsIntegral (integralClosure ℤ ℂ) c :=
    ⟨Polynomial.X ^ 2 - Polynomial.C ⟨c ^ 2, hc2_int⟩,
      Polynomial.monic_X_pow_sub_C _ (by norm_num), by simp⟩
  exact isIntegral_trans c hcR

end RootOfUnityAndIntegrality

/-! ## Polynomial annihilators and `mpT` powers -/

section PolynomialAndMpT

/-- Every coefficient of `∏ i ∈ s, (X - C (α i))` is `IsIntegral ℤ` when every `α i` is. -/
theorem isIntegral_coeff_prod_X_sub_C {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (hα : ∀ i ∈ s, IsIntegral ℤ (α i)) :
    ∀ k : ℕ, IsIntegral ℤ ((∏ i ∈ s, (Polynomial.X - Polynomial.C (α i))).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | insert a s ha ih =>
    intro k
    rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hQ := ih fun i hi ↦ hα i (Finset.mem_insert_of_mem hi)
    have ha_int := hα a (Finset.mem_insert_self a s)
    cases k with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, zero_sub]
      exact (ha_int.mul (hQ 0)).neg
    | succ k =>
      rw [Polynomial.coeff_X_mul]
      exact (hQ k).sub (ha_int.mul (hQ (k + 1)))

/-- Expansion of `Polynomial.aeval T P v` when `P.natDegree < m`. -/
theorem aeval_eq_sum_lt {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V)
    (P : Polynomial ℂ) {m : ℕ} (hdeg : P.natDegree < m) (v : V) :
    Polynomial.aeval T P v = ∑ k : Fin m, P.coeff k.1 • (T ^ k.1) v := by
  conv_lhs => rw [P.as_sum_range' m hdeg]
  rw [map_sum, LinearMap.sum_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    LinearMap.smul_apply]

/-- Evaluating `Polynomial.aeval T P` on an eigenvector of `T` with eigenvalue `lam`. -/
theorem aeval_eigenvector {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V)
    (P : Polynomial ℂ) {v : V} {lam : ℂ} (hv : T v = lam • v) :
    Polynomial.aeval T P v = P.eval lam • v := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [map_add, ihp, ihq, add_smul]
  | monomial n a =>
    have hpow : ∀ k : ℕ, (T ^ k) v = lam ^ k • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul, hv, smul_smul,
          ← pow_succ]
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, hpow, smul_smul, Polynomial.eval_monomial]

end PolynomialAndMpT

end Papers.arxiv_2106_03247
