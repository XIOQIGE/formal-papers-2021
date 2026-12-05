module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surdive Atamewoue Tsafack, Arnaud Fobasso
   Tchinda, Yuming Feng, Selestin Ndjeya, "A non commutative generalization BL-rings",
   arXiv:2104.08907v1, https://arxiv.org/abs/2104.08907v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.Division
public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import PaperLib.RingTheory.Derivation.Ideal
public import PaperLib.RingTheory.TwoSidedIdeal.Isomorphism
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Papers.arxiv_2104_08907.OreSubringRightNoetherian

/-!
# Weyl–Ore Ring `ℚ(t)[X; id, d/dt]` and Its Noncommutative Local Subring `ℚ + A * X`

This module constructs the differential Weyl–Ore polynomial ring `weylOreRing = ℚ(t)[X; id, d/dt]`
over `RatFunc ℚ` and its noncommutative Noetherian subring
`ratSubringWeyl = ℚ + weylOreRing * X`, which serves as the building block for the noncommutative
Example 3.11(1) counterexample in `Papers.arxiv_2104_08907.NoetherianCounterexample`:

1. `weylDiffRat` is the standard `ℚ`-derivation `d/dt` on `RatFunc ℚ`, with
   `weylDiffRat RatFunc.X = 1` (`weylDiffRat_X`) and kernel `ℚ` (`weylDiffRat_ker`).
2. `weylOreRing` has only two two-sided ideals `{⊥, ⊤}` (`weylOreRing_twoSidedIdeal_eq_bot_or_top`)
   and is a simple ring (`isSimpleRing_weylOreRing`).
3. `ratSubringWeyl` is a noncommutative (`ratSubringWeyl_not_comm`), left and right Noetherian
   unital domain (`isNoetherianRing_ratSubringWeyl`, `isNoetherianRing_op_ratSubringWeyl`) whose
   two-sided ideals are precisely `{⊥, ratMaxIdeal, ⊤}` (`ratSubringWeyl_ideal_trichotomy`) with
   `ratMaxIdeal * ratMaxIdeal = ratMaxIdeal` (`ratMaxIdeal_mul_self`).

## Main declarations

- `Papers.arxiv_2104_08907.weylDiffRat`, `Papers.arxiv_2104_08907.weylOreRing`,
  `Papers.arxiv_2104_08907.weylDiffRat_X`, `Papers.arxiv_2104_08907.weylDiffRat_ker`,
  `Papers.arxiv_2104_08907.weylOreRing_twoSidedIdeal_eq_bot_or_top`,
  `Papers.arxiv_2104_08907.isSimpleRing_weylOreRing`.
- `Papers.arxiv_2104_08907.ratSubringWeyl`, `Papers.arxiv_2104_08907.ratConstProj`,
  `Papers.arxiv_2104_08907.ratMaxIdeal`, `Papers.arxiv_2104_08907.mem_ratMaxIdeal_iff`,
  `Papers.arxiv_2104_08907.isNoetherianRing_ratSubringWeyl`,
  `Papers.arxiv_2104_08907.isNoetherianRing_op_ratSubringWeyl`,
  `Papers.arxiv_2104_08907.ratMaxIdeal_le_of_ne_bot`,
  `Papers.arxiv_2104_08907.ratMaxIdeal_mul_self`,
  `Papers.arxiv_2104_08907.ratSubringWeyl_ideal_trichotomy`,
  `Papers.arxiv_2104_08907.X_mem_ratMaxIdeal`,
  `Papers.arxiv_2104_08907.ratSubringWeyl_not_comm`.

## Formalization Notes

Used in the Example 3.11(1) counterexample (`README.md` `## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2104_08907

noncomputable section WeylOreSubring

open TauCeti TauCeti.OreExtension

section WeylOreRing

/-- Standard derivation `d/dt` on the rational function field `RatFunc ℚ` as a
`(AlgHom.id ℚ (RatFunc ℚ))`-sigma-derivation. -/
def weylDiffRat : SigmaDerivation (AlgHom.id ℚ (RatFunc ℚ)) :=
  (Derivation.localization (nonZeroDivisors (Polynomial ℚ)) (RatFunc ℚ)
    Polynomial.derivative').toSigmaDerivation

/-- The differential Weyl–Ore polynomial ring `ℚ(t)[X; id, d/dt]`. -/
abbrev weylOreRing : Type :=
  TauCeti.OreExtension (AlgHom.id ℚ (RatFunc ℚ)) weylDiffRat

private lemma weylDiffRat_algebraMap (p : Polynomial ℚ) :
    weylDiffRat (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.derivative p) := by
  change (Derivation.localization (nonZeroDivisors (Polynomial ℚ)) (RatFunc ℚ)
    Polynomial.derivative') (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) = _
  rw [Derivation.localization_algebraMap]
  rfl

/-- The generator `RatFunc.X` satisfies `weylDiffRat RatFunc.X = 1`. -/
theorem weylDiffRat_X : weylDiffRat (RatFunc.X : RatFunc ℚ) = 1 := by
  have hX : (RatFunc.X : RatFunc ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) Polynomial.X := rfl
  rw [hX, weylDiffRat_algebraMap, Polynomial.derivative_X, map_one]

/-- The constants of `weylDiffRat` in `RatFunc ℚ` are precisely `ℚ`. -/
theorem weylDiffRat_ker (x : RatFunc ℚ) (hx : weylDiffRat x = 0) :
    ∃ q : ℚ, algebraMap ℚ (RatFunc ℚ) q = x := by
  let F := RatFunc ℚ
  let ι : Polynomial ℚ →+* F := algebraMap (Polynomial ℚ) F
  have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℚ) F
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial ℚ)) x
  have hs_ne : s.1 ≠ 0 := nonZeroDivisors.ne_zero s.2
  let g : Polynomial ℚ := EuclideanDomain.gcd p s.1
  have hg_ne : g ≠ 0 := fun hg0 ↦
    hs_ne (zero_dvd_iff.mp (hg0 ▸ EuclideanDomain.gcd_dvd_right p s.1))
  obtain ⟨p₁, hp₁⟩ := EuclideanDomain.gcd_dvd_left p s.1
  obtain ⟨q₁, hq₁⟩ := EuclideanDomain.gcd_dvd_right p s.1
  have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hs_ne (by rw [hq₁, h0, mul_zero])
  have hbez : 1 = p₁ * EuclideanDomain.gcdA p s.1 + q₁ * EuclideanDomain.gcdB p s.1 := by
    have hmul : g * 1 =
        g * (p₁ * EuclideanDomain.gcdA p s.1 + q₁ * EuclideanDomain.gcdB p s.1) := by
      calc
        g * 1 = g := mul_one g
        _ = p * EuclideanDomain.gcdA p s.1 + s.1 * EuclideanDomain.gcdB p s.1 :=
          EuclideanDomain.gcd_eq_gcd_ab p s.1
        _ = (g * p₁) * EuclideanDomain.gcdA p s.1 + (g * q₁) * EuclideanDomain.gcdB p s.1 :=
          congrArg₂ (· * EuclideanDomain.gcdA p s.1 + · * EuclideanDomain.gcdB p s.1) hp₁ hq₁
        _ = g * (p₁ * EuclideanDomain.gcdA p s.1 + q₁ * EuclideanDomain.gcdB p s.1) := by ring
    exact mul_left_cancel₀ hg_ne hmul
  let y : F := IsLocalization.mk' F p s
  have hxy : y * ι q₁ = ι p₁ := by
    have hspec : y * ι s.1 = ι p := IsLocalization.mk'_spec F p s
    have hgF : ι g ≠ 0 := fun h0 ↦ hg_ne (hι_inj (by simpa using h0))
    apply mul_left_cancel₀ hgF
    calc
      ι g * (y * ι q₁) = y * (ι g * ι q₁) := by ring
      _ = y * ι s.1 := by rw [← map_mul, ← hq₁]
      _ = ι p := hspec
      _ = ι g * ι p₁ := by rw [hp₁, map_mul]
  have hderiv_rel : Polynomial.derivative p₁ * q₁ = p₁ * Polynomial.derivative q₁ := by
    have hweyl_mul : weylDiffRat (y * ι q₁) = y * weylDiffRat (ι q₁) := by
      rw [weylDiffRat.leibniz, AlgHom.id_apply, hx, zero_mul, add_zero]
    have hweyl_eq : y * ι (Polynomial.derivative q₁) = ι (Polynomial.derivative p₁) := by
      rw [← weylDiffRat_algebraMap, ← hweyl_mul, hxy, weylDiffRat_algebraMap]
    apply hι_inj
    rw [map_mul, map_mul]
    calc
      ι (Polynomial.derivative p₁) * ι q₁ = (y * ι (Polynomial.derivative q₁)) * ι q₁ := by
        rw [hweyl_eq]
      _ = (y * ι q₁) * ι (Polynomial.derivative q₁) := by ring
      _ = ι p₁ * ι (Polynomial.derivative q₁) := by rw [hxy]
  have hq₁_dvd : q₁ ∣ Polynomial.derivative q₁ := by
    refine ⟨Polynomial.derivative p₁ * EuclideanDomain.gcdA p s.1 +
      Polynomial.derivative q₁ * EuclideanDomain.gcdB p s.1, ?_⟩
    calc
      Polynomial.derivative q₁ = 1 * Polynomial.derivative q₁ := (one_mul _).symm
      _ = (p₁ * EuclideanDomain.gcdA p s.1 + q₁ * EuclideanDomain.gcdB p s.1) *
            Polynomial.derivative q₁ := by rw [← hbez]
      _ = (p₁ * Polynomial.derivative q₁) * EuclideanDomain.gcdA p s.1 +
            q₁ * (Polynomial.derivative q₁ * EuclideanDomain.gcdB p s.1) := by ring
      _ = (Polynomial.derivative p₁ * q₁) * EuclideanDomain.gcdA p s.1 +
            q₁ * (Polynomial.derivative q₁ * EuclideanDomain.gcdB p s.1) := by rw [← hderiv_rel]
      _ = q₁ * (Polynomial.derivative p₁ * EuclideanDomain.gcdA p s.1 +
            Polynomial.derivative q₁ * EuclideanDomain.gcdB p s.1) := by ring
  have hq₁_deriv : Polynomial.derivative q₁ = 0 := by
    by_contra hne0
    have hdeg_pos : q₁.natDegree ≠ 0 := fun hd0 ↦
      hne0 (Polynomial.derivative_of_natDegree_zero hd0)
    have hlt : (Polynomial.derivative q₁).natDegree < q₁.natDegree :=
      Polynomial.natDegree_derivative_lt hdeg_pos
    have hle : q₁.natDegree ≤ (Polynomial.derivative q₁).natDegree :=
      Polynomial.natDegree_le_of_dvd hq₁_dvd hne0
    omega
  have hp₁_deriv : Polynomial.derivative p₁ = 0 := by
    rw [hq₁_deriv, mul_zero] at hderiv_rel
    exact (mul_eq_zero.mp hderiv_rel).resolve_right hq₁_ne
  have hp₁C : p₁ = Polynomial.C (p₁.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hp₁_deriv
  have hq₁C : q₁ = Polynomial.C (q₁.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hq₁_deriv
  have hq0_ne : q₁.coeff 0 ≠ 0 := fun h0 ↦ hq₁_ne (by rw [hq₁C, h0, map_zero])
  refine ⟨p₁.coeff 0 * (q₁.coeff 0)⁻¹, ?_⟩
  have hqF_ne : ι q₁ ≠ 0 := fun h0 ↦ hq₁_ne (hι_inj (by simpa using h0))
  apply mul_right_cancel₀ hqF_ne
  have halg_C : ∀ c : ℚ, algebraMap ℚ F c = ι (Polynomial.C c) := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) F c]
    rfl
  rw [hxy, halg_C, ← map_mul]
  congr 1
  calc
    Polynomial.C (p₁.coeff 0 * (q₁.coeff 0)⁻¹) * q₁
      = Polynomial.C (p₁.coeff 0 * (q₁.coeff 0)⁻¹) * Polynomial.C (q₁.coeff 0) := by rw [← hq₁C]
    _ = Polynomial.C (p₁.coeff 0 * (q₁.coeff 0)⁻¹ * q₁.coeff 0) := (map_mul _ _ _).symm
    _ = Polynomial.C (p₁.coeff 0) := by rw [inv_mul_cancel_right₀ hq0_ne]
    _ = p₁ := hp₁C.symm

private lemma X_pow_succ_mul_C_tF (k : ℕ) :
    (X (σ := AlgHom.id ℚ (RatFunc ℚ)) (δ := weylDiffRat)) ^ (k + 1) * C RatFunc.X =
      C RatFunc.X * X ^ (k + 1) + C (((k + 1 : ℕ) : RatFunc ℚ)) * X ^ k := by
  have hXt : (X : weylOreRing) * C RatFunc.X = C RatFunc.X * X + 1 := by
    rw [X_mul_C, AlgHom.id_apply, weylDiffRat_X, C_one]
  induction k with
  | zero =>
    simpa only [zero_add, pow_one, pow_zero, mul_one, Nat.cast_one, C_one] using hXt
  | succ k ih =>
    calc
      (X : weylOreRing) ^ (k + 2) * C RatFunc.X
        = (X ^ (k + 1) * X) * C RatFunc.X := by rw [pow_succ]
      _ = X ^ (k + 1) * (X * C RatFunc.X) := mul_assoc _ _ _
      _ = X ^ (k + 1) * (C RatFunc.X * X + 1) := by rw [hXt]
      _ = (X ^ (k + 1) * C RatFunc.X) * X + X ^ (k + 1) := by rw [mul_add, mul_one, mul_assoc]
      _ = (C RatFunc.X * X ^ (k + 1) + C (((k + 1 : ℕ) : RatFunc ℚ)) * X ^ k) * X +
            X ^ (k + 1) := by rw [ih]
      _ = C RatFunc.X * X ^ (k + 2) +
            (C (((k + 1 : ℕ) : RatFunc ℚ)) + 1) * X ^ (k + 1) := by
          simp only [add_mul, mul_assoc, ← pow_succ]
          rw [one_mul, add_assoc]
      _ = C RatFunc.X * X ^ (k + 2) + C (((k + 2 : ℕ) : RatFunc ℚ)) * X ^ (k + 1) := by
          have hcast : (((k + 1 : ℕ) : RatFunc ℚ) + 1) = ((k + 2 : ℕ) : RatFunc ℚ) := by
            push_cast; ring
          rw [← C_one, ← map_add, hcast]

/-- Every two-sided ideal of `weylOreRing` is `⊥` or `⊤`. -/
theorem weylOreRing_twoSidedIdeal_eq_bot_or_top (J : TwoSidedIdeal weylOreRing) :
    J = ⊥ ∨ J = ⊤ := by
  classical
  by_cases hJ : J = ⊥
  · exact Or.inl hJ
  · right
    have hJas_ne : J.asIdeal ≠ ⊥ := fun hbot ↦ hJ (TwoSidedIdeal.asIdeal_injective hbot)
    obtain ⟨w, hw_monic, hJw⟩ := exists_monic_span_singleton_of_ne_bot hJas_ne
    by_cases hdeg : w.natDegree = 0
    · have hw1 : w = 1 := by
        ext n
        cases n with
        | zero =>
          have hlc : coeff w 0 = w.leadingCoeff := by
            rw [leadingCoeff_def, hdeg]
          rw [hlc, monic_iff.mp hw_monic, ← C_one, coeff_C]
          simp
        | succ m =>
          rw [coeff_eq_zero_of_natDegree_lt (by omega), ← C_one, coeff_C]
          simp
      have h1J : (1 : weylOreRing) ∈ J := by
        rw [← TwoSidedIdeal.mem_asIdeal, hJw, hw1]
        exact Ideal.mem_span_singleton_self 1
      exact (TwoSidedIdeal.one_mem_iff J).mp h1J
    · exfalso
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hdeg
      let tF : RatFunc ℚ := RatFunc.X
      let z : weylOreRing := w * C tF - C tF * w
      have hw_mem : w ∈ J := by
        rw [← TwoSidedIdeal.mem_asIdeal, hJw]
        exact Ideal.mem_span_singleton_self w
      have hz_mem : z ∈ J := J.sub_mem (J.mul_mem_right w (C tF) hw_mem)
        (J.mul_mem_left (C tF) w hw_mem)
      have hw_sum : w = C (coeff w 0) +
          ∑ m ∈ Finset.range (d + 1), monomial (m + 1) (coeff w (m + 1)) := by
        have hw_raw : w = ∑ k ∈ Finset.range (d + 2), monomial k (coeff w k) := by
          ext n
          rw [finsetSum_coeff]
          by_cases hn : n < d + 2
          · rw [Finset.sum_eq_single n]
            · simp [coeff_monomial]
            · intro b _ hbn; simp [coeff_monomial, hbn]
            · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hn))
          · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
            symm
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            have hk_lt : k < d + 2 := Finset.mem_range.mp hk
            simp [coeff_monomial, show k ≠ n by omega]
        conv_lhs => rw [hw_raw]
        rw [Finset.sum_range_succ', monomial_zero_left, add_comm]
      have hterm : ∀ m : ℕ,
          monomial (σ := AlgHom.id ℚ (RatFunc ℚ)) (δ := weylDiffRat)
              (m + 1) (coeff w (m + 1)) * C tF -
            C tF * monomial (m + 1) (coeff w (m + 1)) =
            monomial m (((m + 1 : ℕ) : RatFunc ℚ) * coeff w (m + 1)) := by
        intro m
        rw [← C_mul_X_pow_eq_monomial, mul_assoc (C (coeff w (m + 1))), X_pow_succ_mul_C_tF m,
          mul_add, ← mul_assoc (C tF), ← C_mul, mul_comm tF (coeff w (m + 1)), C_mul,
          mul_assoc (C (coeff w (m + 1))) (C tF), add_sub_cancel_left,
          ← mul_assoc (C (coeff w (m + 1))), ← C_mul, mul_comm (coeff w (m + 1)),
          C_mul_X_pow_eq_monomial]
      have hz_sum : z = ∑ m ∈ Finset.range (d + 1),
          monomial m (((m + 1 : ℕ) : RatFunc ℚ) * coeff w (m + 1)) := by
        calc
          z = (C (coeff w 0) + ∑ m ∈ Finset.range (d + 1), monomial (m + 1) (coeff w (m + 1))) *
                C tF -
              C tF * (C (coeff w 0) +
                ∑ m ∈ Finset.range (d + 1), monomial (m + 1) (coeff w (m + 1))) := by
            conv_lhs => dsimp [z]; rw [hw_sum]
          _ = (C (coeff w 0) * C tF - C tF * C (coeff w 0)) +
                ∑ m ∈ Finset.range (d + 1),
                  (monomial (m + 1) (coeff w (m + 1)) * C tF -
                    C tF * monomial (m + 1) (coeff w (m + 1))) := by
            rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
            abel
          _ = ∑ m ∈ Finset.range (d + 1),
                monomial m (((m + 1 : ℕ) : RatFunc ℚ) * coeff w (m + 1)) := by
            have h0 : C (σ := AlgHom.id ℚ _) (δ := weylDiffRat) (coeff w 0) * C tF -
                C tF * C (coeff w 0) = 0 := by
              rw [← C_mul, ← C_mul, mul_comm (coeff w 0) tF, sub_self]
            rw [h0, zero_add]
            exact Finset.sum_congr rfl fun m _ ↦ hterm m
      have hzd : coeff z d ≠ 0 := by
        rw [hz_sum, finsetSum_coeff, Finset.sum_eq_single d]
        · simp only [coeff_monomial, ↓reduceIte]
          have hlc : coeff w (d + 1) = 1 := by
            have := monic_iff.mp hw_monic
            rwa [leadingCoeff_def, hd] at this
          rw [hlc, mul_one]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
        · intro m _ hmd
          simp [coeff_monomial, hmd]
        · intro hnot
          exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d)))
      have hz_ne : z ≠ 0 := fun hz0 ↦ hzd (by rw [hz0, coeff_zero])
      have hz_deg : z.natDegree < w.natDegree := by
        have hle_d : z.natDegree ≤ d := by
          rw [natDegree_le_iff]
          intro n hn
          rw [hz_sum, finsetSum_coeff]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hm_lt : m < d + 1 := Finset.mem_range.mp hm
          simp [coeff_monomial, show m ≠ n by omega]
        omega
      have hz_span : z ∈ Ideal.span {w} := by
        rwa [← hJw, TwoSidedIdeal.mem_asIdeal]
      obtain ⟨q, hqw⟩ := Ideal.mem_span_singleton'.mp hz_span
      have hq_ne : q ≠ 0 := fun hq0 ↦ hz_ne (by rw [← hqw, hq0, zero_mul])
      have hdeg_mul := hw_monic.natDegree_mul hq_ne
      rw [hqw] at hdeg_mul
      omega

/-- `weylOreRing` is a simple ring (`IsSimpleRing weylOreRing`). -/
theorem isSimpleRing_weylOreRing : IsSimpleRing weylOreRing :=
  TwoSidedIdeal.isMaximal_bot_iff_isSimpleRing.mp
    ⟨⟨bot_ne_top, fun J hlt ↦ (weylOreRing_twoSidedIdeal_eq_bot_or_top J).resolve_left hlt.ne'⟩⟩

end WeylOreRing

section RatSubringWeyl

/-- The noncommutative Noetherian local-like subring `ℚ + weylOreRing * X`. -/
def ratSubringWeyl : Subring weylOreRing :=
  leftConstSubring rfl weylDiffRat

/-- Canonical ring homomorphism `ratSubringWeyl →+* ℚ` extracting the degree-0 constant. -/
def ratConstProj : ratSubringWeyl →+* ℚ :=
  leftConstProj rfl weylDiffRat

/-- Any left multiple `u * X` belongs to `ratSubringWeyl`. -/
theorem mul_X_mem_ratSubringWeyl (u : weylOreRing) : u * X ∈ ratSubringWeyl :=
  mul_X_mem_leftConstSubring rfl weylDiffRat u

/-- The indeterminate `X` belongs to `ratSubringWeyl`. -/
theorem X_mem_ratSubringWeyl : (X : weylOreRing) ∈ ratSubringWeyl := by
  simpa only [one_mul] using mul_X_mem_ratSubringWeyl 1

/-- Every rational constant `C (algebraMap ℚ (RatFunc ℚ) q)` belongs to `ratSubringWeyl`. -/
theorem C_rat_mem_ratSubringWeyl (q : ℚ) :
    C (σ := AlgHom.id ℚ (RatFunc ℚ)) (δ := weylDiffRat) (algebraMap ℚ (RatFunc ℚ) q) ∈
      ratSubringWeyl :=
  algebraMap_rat_mem_leftConstSubring rfl weylDiffRat q

/-- Evaluating `ratConstProj` on a constant polynomial `C (algebraMap ℚ (RatFunc ℚ) q)`
gives `q`. -/
theorem ratConstProj_C_rat (q : ℚ) :
    ratConstProj ⟨C (algebraMap ℚ (RatFunc ℚ) q), C_rat_mem_ratSubringWeyl q⟩ = q :=
  leftConstProj_C_rat rfl weylDiffRat q

/-- Characterization of `ratConstProj a = 0` via vanishing of the degree-0 coefficient. -/
theorem ratConstProj_eq_zero_iff (a : ratSubringWeyl) :
    ratConstProj a = 0 ↔ coeff a.1 0 = 0 :=
  leftConstProj_eq_zero_iff rfl weylDiffRat a

/-- The unique maximal two-sided ideal `weylOreRing * X` of `ratSubringWeyl`. -/
def ratMaxIdeal : TwoSidedIdeal ratSubringWeyl :=
  TwoSidedIdeal.ker ratConstProj

/-- Membership in `ratMaxIdeal` is equivalent to `ratConstProj a = 0`. -/
@[simp]
theorem mem_ratMaxIdeal_iff (a : ratSubringWeyl) :
    a ∈ ratMaxIdeal ↔ ratConstProj a = 0 :=
  TwoSidedIdeal.mem_ker ratConstProj

/-- `ratSubringWeyl` is left Noetherian. -/
theorem isNoetherianRing_ratSubringWeyl : IsNoetherianRing ratSubringWeyl :=
  isNoetherianRing_leftConstSubring rfl weylDiffRat weylDiffRat_ker weylDiffRat_X

/-- `ratSubringWeyl` is right Noetherian. -/
theorem isNoetherianRing_op_ratSubringWeyl : IsNoetherianRing ratSubringWeylᵐᵒᵖ :=
  isNoetherianRing_op_leftConstSubring rfl weylDiffRat weylDiffRat_ker weylDiffRat_X

/-- The indeterminate `X` lies in `ratMaxIdeal`. -/
theorem X_mem_ratMaxIdeal :
    (⟨X, X_mem_ratSubringWeyl⟩ : ratSubringWeyl) ∈ ratMaxIdeal := by
  rw [mem_ratMaxIdeal_iff, ratConstProj_eq_zero_iff]
  simpa only [one_mul] using coeff_mul_X_zero weylDiffRat 1

/-- `ratSubringWeyl` is noncommutative (`X` and `RatFunc.X * X` do not commute). -/
theorem ratSubringWeyl_not_comm :
    ∃ a b : ratSubringWeyl, a * b ≠ b * a := by
  let a : ratSubringWeyl := ⟨X, X_mem_ratSubringWeyl⟩
  let b : ratSubringWeyl := ⟨C RatFunc.X * X, mul_X_mem_ratSubringWeyl (C RatFunc.X)⟩
  refine ⟨a, b, fun h ↦ ?_⟩
  have heq : (X : weylOreRing) * (C RatFunc.X * X) = (C RatFunc.X * X) * X :=
    congrArg Subtype.val h
  have hXt : (X : weylOreRing) * C RatFunc.X = C RatFunc.X * X + 1 := by
    rw [X_mul_C, AlgHom.id_apply, weylDiffRat_X, C_one]
  have hX_ne : (X : weylOreRing) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : weylOreRing ↦ coeff p 1) h0
    simp at this
  have hdiff : (X : weylOreRing) = 0 := by
    calc
      (X : weylOreRing) = (C RatFunc.X * X + 1) * X - (C RatFunc.X * X) * X := by
        rw [add_mul, one_mul, add_sub_cancel_left]
      _ = X * (C RatFunc.X * X) - (C RatFunc.X * X) * X := by rw [← mul_assoc, hXt]
      _ = 0 := sub_eq_zero.mpr heq
  exact hX_ne hdiff

private lemma mem_twoSidedIdeal_span_singleton {R : Type*} [Ring R] (z x : R)
    (hx : x ∈ TwoSidedIdeal.span {z}) :
    ∃ (m : ℕ) (a b : Fin m → R), x = ∑ i : Fin m, a i * z * b i := by
  let S : Set R := {y | ∃ (m : ℕ) (a b : Fin m → R), y = ∑ i : Fin m, a i * z * b i}
  have h0 : (0 : R) ∈ S := ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  have hadd : ∀ {u v : R}, u ∈ S → v ∈ S → u + v ∈ S := by
    rintro _ _ ⟨m₁, a₁, b₁, rfl⟩ ⟨m₂, a₂, b₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.addCases a₁ a₂, Fin.addCases b₁ b₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by simp
  have hneg : ∀ {u : R}, u ∈ S → -u ∈ S := by
    rintro _ ⟨m, a, b, rfl⟩
    refine ⟨m, fun i ↦ -a i, b, ?_⟩
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_mul, neg_mul]
  have hmulL : ∀ {r u : R}, u ∈ S → r * u ∈ S := by
    rintro r _ ⟨m, a, b, rfl⟩
    refine ⟨m, fun i ↦ r * a i, b, ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only; simp only [mul_assoc]
  have hmulR : ∀ {u r : R}, u ∈ S → u * r ∈ S := by
    rintro _ r ⟨m, a, b, rfl⟩
    refine ⟨m, a, fun i ↦ b i * r, ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only; simp only [mul_assoc]
  let K : TwoSidedIdeal R := TwoSidedIdeal.mk' S h0 hadd hneg hmulL hmulR
  have hzK : ({z} : Set R) ⊆ K := fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]
    change z ∈ TwoSidedIdeal.mk' S h0 hadd hneg hmulL hmulR
    rw [TwoSidedIdeal.mem_mk']
    exact ⟨1, fun _ ↦ 1, fun _ ↦ 1, by simp⟩
  exact (TwoSidedIdeal.mem_mk' S h0 hadd hneg hmulL hmulR x).mp
    (TwoSidedIdeal.span_le.mpr hzK hx)

/-- Every nonzero two-sided ideal of `ratSubringWeyl` contains `ratMaxIdeal`. -/
theorem ratMaxIdeal_le_of_ne_bot {I : TwoSidedIdeal ratSubringWeyl} (hI : I ≠ ⊥) :
    ratMaxIdeal ≤ I := by
  obtain ⟨r, hrI, hr0⟩ : ∃ r ∈ I, r ≠ 0 := by
    by_contra h; push Not at h
    exact hI (TwoSidedIdeal.ext fun x ↦ ⟨fun hx ↦ (TwoSidedIdeal.mem_bot _).mpr (h x hx),
      fun hx ↦ (TwoSidedIdeal.mem_bot _).mp hx ▸ I.zero_mem⟩)
  let xR : ratSubringWeyl := ⟨X, X_mem_ratSubringWeyl⟩
  let y : ratSubringWeyl := r * xR
  have hyI : y ∈ I := I.mul_mem_right r xR hrI
  have hr_val_ne : r.1 ≠ 0 := fun h0 ↦ hr0 (Subtype.ext h0)
  have hX_ne : (X : weylOreRing) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : weylOreRing ↦ coeff p 1) h0
    simp at this
  have hy_ne : y.1 ≠ 0 := mul_ne_zero hr_val_ne hX_ne
  let z : weylOreRing := X * y.1
  have hz_ne : z ≠ 0 := mul_ne_zero hX_ne hy_ne
  have hz_top : TwoSidedIdeal.span {z} = ⊤ :=
    (weylOreRing_twoSidedIdeal_eq_bot_or_top _).resolve_left fun hbot ↦ hz_ne <| by
      have hz_mem : z ∈ TwoSidedIdeal.span ({z} : Set weylOreRing) :=
        TwoSidedIdeal.subset_span (Set.mem_singleton z)
      rwa [hbot, TwoSidedIdeal.mem_bot] at hz_mem
  have h1_span : (1 : weylOreRing) ∈ TwoSidedIdeal.span {z} := hz_top ▸ TwoSidedIdeal.mem_top _
  obtain ⟨m, a, b, h1⟩ := mem_twoSidedIdeal_span_singleton z 1 h1_span
  intro p hp
  rw [mem_ratMaxIdeal_iff, ratConstProj_eq_zero_iff] at hp
  obtain ⟨cp, v, hpv⟩ := exists_add_mul_X weylDiffRat p.1
  have hcp0 : cp = 0 := by
    have := congrArg (fun q : weylOreRing ↦ coeff q 0) hpv
    rw [hp, coeff_add, coeff_C] at this
    simp only [↓reduceIte, coeff_mul_X_zero, add_zero] at this
    exact this.symm
  have hp_eq : p.1 = v * X := by rw [hpv, hcp0, map_zero, zero_add]
  have hp_decomp : p = ∑ i : Fin m,
      ⟨(v * a i) * X, mul_X_mem_ratSubringWeyl _⟩ *
        y * ⟨b i * X, mul_X_mem_ratSubringWeyl _⟩ := by
    apply Subtype.ext
    have hcoe_sum : ∀ (s : Finset (Fin m)) (f : Fin m → ratSubringWeyl),
        (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := fun s f ↦ by
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert i s hi ih => simp [hi, ih]
    rw [hcoe_sum]
    calc
      p.1 = v * 1 * X := by rw [mul_one, hp_eq]
      _ = v * (∑ i : Fin m, a i * (X * y.1) * b i) * X := by rw [← h1]
      _ = ∑ i : Fin m, ((v * a i) * X) * y.1 * (b i * X) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [mul_assoc]
  rw [hp_decomp]
  exact Finset.sum_induction _ (· ∈ I) (fun _ _ ↦ I.add_mem) I.zero_mem fun i _ ↦
    I.mul_mem_right _ _ (I.mul_mem_left _ _ hyI)

/-- The maximal ideal `ratMaxIdeal` is idempotent: `ratMaxIdeal * ratMaxIdeal = ratMaxIdeal`. -/
theorem ratMaxIdeal_mul_self : ratMaxIdeal * ratMaxIdeal = ratMaxIdeal := by
  refine le_antisymm TwoSidedIdeal.mul_le_left fun p hp ↦ ?_
  rw [mem_ratMaxIdeal_iff, ratConstProj_eq_zero_iff] at hp
  obtain ⟨c, u, hcu⟩ := exists_add_mul_X weylDiffRat p.1
  have hc0 : c = 0 := by
    have := congrArg (fun q : weylOreRing ↦ coeff q 0) hcu
    rw [hp, coeff_add, coeff_C] at this
    simp only [↓reduceIte, coeff_mul_X_zero, add_zero] at this
    exact this.symm
  have hp_eq : p.1 = u * X := by rw [hcu, hc0, map_zero, zero_add]
  have hXt : (X : weylOreRing) * C RatFunc.X - C RatFunc.X * X = 1 := by
    rw [X_mul_C, AlgHom.id_apply, weylDiffRat_X, C_one, add_sub_cancel_left]
  let p₁ : ratSubringWeyl := ⟨u * X, mul_X_mem_ratSubringWeyl u⟩
  let q₁ : ratSubringWeyl := ⟨C RatFunc.X * X, mul_X_mem_ratSubringWeyl (C RatFunc.X)⟩
  let p₂ : ratSubringWeyl := ⟨(u * C RatFunc.X) * X, mul_X_mem_ratSubringWeyl (u * C RatFunc.X)⟩
  let q₂ : ratSubringWeyl := ⟨X, X_mem_ratSubringWeyl⟩
  have hp1M : p₁ ∈ ratMaxIdeal := by
    rw [mem_ratMaxIdeal_iff, ratConstProj_eq_zero_iff]; exact coeff_mul_X_zero _ _
  have hq1M : q₁ ∈ ratMaxIdeal := by
    rw [mem_ratMaxIdeal_iff, ratConstProj_eq_zero_iff]; exact coeff_mul_X_zero _ _
  have hp2M : p₂ ∈ ratMaxIdeal := by
    rw [mem_ratMaxIdeal_iff, ratConstProj_eq_zero_iff]; exact coeff_mul_X_zero _ _
  have hq2M : q₂ ∈ ratMaxIdeal := X_mem_ratMaxIdeal
  have hp_sub : p = p₁ * q₁ - p₂ * q₂ := by
    apply Subtype.ext
    change p.1 = (u * X) * (C RatFunc.X * X) - ((u * C RatFunc.X) * X) * X
    calc
      p.1 = u * 1 * X := by rw [mul_one, hp_eq]
      _ = u * (X * C RatFunc.X - C RatFunc.X * X) * X := by rw [← hXt]
      _ = (u * X) * (C RatFunc.X * X) - ((u * C RatFunc.X) * X) * X := by
        rw [mul_sub, sub_mul]; simp only [mul_assoc]
  rw [hp_sub]
  exact (ratMaxIdeal * ratMaxIdeal).sub_mem (TwoSidedIdeal.mul_mem_mul hp1M hq1M)
    (TwoSidedIdeal.mul_mem_mul hp2M hq2M)

/-- Complete 3-ideal classification of `ratSubringWeyl`: `{⊥, ratMaxIdeal, ⊤}`. -/
theorem ratSubringWeyl_ideal_trichotomy (I : TwoSidedIdeal ratSubringWeyl) :
    I = ⊥ ∨ I = ratMaxIdeal ∨ I = ⊤ := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · have hMI : ratMaxIdeal ≤ I := ratMaxIdeal_le_of_ne_bot hI
    by_cases hIM : I ≤ ratMaxIdeal
    · exact Or.inr (Or.inl (le_antisymm hIM hMI))
    · right; right
      obtain ⟨r, hrI, hrM⟩ : ∃ r ∈ I, r ∉ ratMaxIdeal := by
        by_contra h; push Not at h; exact hIM h
      have hq0 : ratConstProj r ≠ 0 := by
        rwa [mem_ratMaxIdeal_iff] at hrM
      let q := ratConstProj r
      let qC : ratSubringWeyl := ⟨C (algebraMap ℚ _ q), C_rat_mem_ratSubringWeyl q⟩
      let qInvC : ratSubringWeyl := ⟨C (algebraMap ℚ _ q⁻¹), C_rat_mem_ratSubringWeyl q⁻¹⟩
      have hsubM : r - qC ∈ ratMaxIdeal := by
        rw [mem_ratMaxIdeal_iff, map_sub, ratConstProj_C_rat, sub_self]
      have hqCI : qC ∈ I := by
        have := I.sub_mem hrI (hMI hsubM)
        rwa [sub_sub_cancel] at this
      have h1I : (1 : ratSubringWeyl) ∈ I := by
        have hmul1 : qInvC * qC = 1 := Subtype.ext <| by
          change C (algebraMap ℚ _ q⁻¹) * C (algebraMap ℚ _ q) = 1
          rw [← C_mul, ← map_mul, inv_mul_cancel₀ hq0, map_one, C_one]
        exact hmul1 ▸ I.mul_mem_left qInvC qC hqCI
      exact (TwoSidedIdeal.one_mem_iff I).mp h1I

end RatSubringWeyl

end WeylOreSubring

end Papers.arxiv_2104_08907
