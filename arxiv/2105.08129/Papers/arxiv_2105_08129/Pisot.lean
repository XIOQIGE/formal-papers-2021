module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Solomyak, "Fourier decay for
   homogeneous self-affine measures", arXiv:2105.08129, https://arxiv.org/abs/2105.08129, DOI:
   https://doi.org/10.4171/jfg/119. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.TakagiFunction
public import TauCeti.NumberTheory.Pisot.Basic

import PaperLib.NumberTheory.AlgebraicIntegers.PowerSum
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Pisot Families and Pisot Power Estimates

This module formalizes Pisot families (P.V. $m$-tuples) from §1.3 of `arXiv:2105.08129` together
with the Diophantine power estimates for Pisot numbers used in Remark 1.5(a):

1. **Pisot families** (`IsPisotFamily`): complex $m$-tuples $(\theta_1, \dots, \theta_m)$ with
   $|\theta_j| > 1$ for all $j$ that are roots of a common monic integer polynomial whose other
   complex roots all lie strictly inside the open unit disc, together with equivalence to
   `TauCeti.IsPisot` for positive real singletons (`isPisotFamily_singleton_ofReal_iff`).
2. **Pisot power estimates**: exponential convergence of $\mathrm{dist}(\theta^n, \mathbb{Z})$ to
   `0` via Girard–Newton power sums (`exists_distToInt_pow_le`) and non-half-integrality of integer
   powers $\theta^n$ for every Pisot number $\theta \neq 2$ (`zpow_ne_int_add_half`).

## Main declarations

* `Papers.arxiv_2105_08129.IsPisotFamily`, `Papers.arxiv_2105_08129.isPisotFamily_def`,
  `Papers.arxiv_2105_08129.isPisotFamily_iff`,
  `Papers.arxiv_2105_08129.isPisotFamily_singleton_ofReal_iff`
* `Papers.arxiv_2105_08129.exists_distToInt_pow_le`
* `Papers.arxiv_2105_08129.zpow_ne_int_add_half`

## Source correspondence

Read against `SAF13.tex` (`arXiv:2105.08129`):
* §1.3 lines 378–384 (Definition 1.6, Pisot family / P.V. $m$-tuple): `IsPisotFamily`,
  `isPisotFamily_singleton_ofReal_iff`.
* §1.1 lines 281–283 and §1.2 line 363 (Pisot numbers and non-Rajchman Bernoulli convolutions):
  `exists_distToInt_pow_le`, `zpow_ne_int_add_half`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_08129

open Polynomial Set

/-! ### Pisot families -/

/-- A tuple `θ : Fin m → ℂ` is a *Pisot family* (or *P.V. `m`-tuple*) if `1 < ‖θ j‖` for every `j`
and there exists a monic integer polynomial `P` vanishing on every `θ j` whose complex roots outside
`Set.range θ` all lie in the open unit disc `‖z‖ < 1`. -/
@[expose] def IsPisotFamily {m : ℕ} (θ : Fin m → ℂ) : Prop :=
  (∀ j : Fin m, 1 < ‖θ j‖) ∧
    ∃ P : Polynomial ℤ, P.Monic ∧ (∀ j : Fin m, Polynomial.aeval (θ j) P = 0) ∧
      ∀ z ∈ P.aroots ℂ, z ∉ Set.range θ → ‖z‖ < 1

lemma isPisotFamily_def {m : ℕ} (θ : Fin m → ℂ) :
    IsPisotFamily θ =
      ((∀ j : Fin m, 1 < ‖θ j‖) ∧
        ∃ P : Polynomial ℤ, P.Monic ∧ (∀ j : Fin m, Polynomial.aeval (θ j) P = 0) ∧
          ∀ z ∈ P.aroots ℂ, z ∉ Set.range θ → ‖z‖ < 1) := rfl

@[simp] lemma isPisotFamily_iff {m : ℕ} {θ : Fin m → ℂ} :
    IsPisotFamily θ ↔
      (∀ j : Fin m, 1 < ‖θ j‖) ∧
        ∃ P : Polynomial ℤ, P.Monic ∧ (∀ j : Fin m, Polynomial.aeval (θ j) P = 0) ∧
          ∀ z ∈ P.aroots ℂ, z ∉ Set.range θ → ‖z‖ < 1 := Iff.rfl

/-- For a positive real number `θ > 0`, the singleton tuple `fun _ : Fin 1 ↦ (θ : ℂ)` is a Pisot
family if and only if `θ` is a Pisot number. -/
theorem isPisotFamily_singleton_ofReal_iff {θ : ℝ} (hθ : 0 < θ) :
    IsPisotFamily (fun _ : Fin 1 ↦ (θ : ℂ)) ↔ TauCeti.IsPisot θ := by
  rw [isPisotFamily_iff]
  constructor
  · rintro ⟨hnorm, P, hPmon, hProot, hPconj⟩
    have h1 : 1 < θ := by
      have h0 := hnorm 0
      rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ] at h0
    have hθ_root : Polynomial.aeval θ P = 0 := by
      have hC := hProot 0
      have halg : (θ : ℂ) = algebraMap ℝ ℂ θ := rfl
      rw [halg, Polynomial.aeval_algebraMap_apply] at hC
      exact Complex.ofReal_eq_zero.mp hC
    refine TauCeti.IsPisot.of_monic hPmon hθ_root h1 fun z hz hne ↦ ?_
    refine hPconj z hz ?_
    rintro ⟨_, rfl⟩
    exact hne rfl
  · intro hPisot
    refine ⟨fun _ ↦ ?_, minpoly ℤ θ, minpoly.monic hPisot.isIntegral, fun _ ↦ ?_,
      fun z hz hnot ↦ ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans hPisot.one_lt)]
      exact hPisot.one_lt
    · have halg : (θ : ℂ) = algebraMap ℝ ℂ θ := rfl
      rw [halg, Polynomial.aeval_algebraMap_apply, minpoly.aeval ℤ θ, map_zero]
    · exact hPisot.norm_lt_one hz fun heq ↦ hnot ⟨0, heq.symm⟩

/-! ### Power estimates and non-half-integrality for Pisot numbers -/

private lemma exists_multiset_pow_sum_le (S : Multiset ℂ) (hS : ∀ z ∈ S, ‖z‖ < 1) :
    ∃ C > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1, ∀ n : ℕ, (S.map fun z ↦ ‖z‖ ^ n).sum ≤ C * r ^ n := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨1, zero_lt_one, 0, ⟨le_rfl, zero_lt_one⟩, fun n ↦ ?_⟩
    simp only [Multiset.map_zero, Multiset.sum_zero]
    positivity
  | cons w T ih =>
    obtain ⟨C₁, hC₁, r₁, hr₁, hT⟩ := ih (fun z hz ↦ hS z (Multiset.mem_cons_of_mem hz))
    have hw : ‖w‖ < 1 := hS w (Multiset.mem_cons_self w T)
    let r : ℝ := max ‖w‖ r₁
    have hr_mem : r ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨le_trans (norm_nonneg w) (le_max_left _ _), max_lt hw hr₁.2⟩
    refine ⟨1 + C₁, by linarith, r, hr_mem, fun n ↦ ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons]
    have hw_pow : ‖w‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg w) (le_max_left _ _) n
    have hr₁_pow : r₁ ^ n ≤ r ^ n := pow_le_pow_left₀ hr₁.1 (le_max_right _ _) n
    calc ‖w‖ ^ n + (T.map fun z ↦ ‖z‖ ^ n).sum
        ≤ r ^ n + C₁ * r₁ ^ n := add_le_add hw_pow (hT n)
      _ ≤ r ^ n + C₁ * r ^ n :=
          add_le_add_right (mul_le_mul_of_nonneg_left hr₁_pow hC₁.le) _
      _ = (1 + C₁) * r ^ n := by ring

/-- The powers of a Pisot number `θ` approach the integers exponentially fast: there exist `C > 0`
and `r ∈ [0, 1)` such that `Real.distToInt (θ ^ n) ≤ C * r ^ n` for every `n : ℕ`. -/
theorem exists_distToInt_pow_le {θ : ℝ} (hθ : TauCeti.IsPisot θ) :
    ∃ C > 0, ∃ r ∈ Set.Ico (0 : ℝ) 1, ∀ n : ℕ, Real.distToInt (θ ^ n) ≤ C * r ^ n := by
  let P : Polynomial ℤ := minpoly ℤ θ
  let g : ℕ := P.natDegree
  have hPmon : P.Monic := minpoly.monic hθ.isIntegral
  let PC : Polynomial ℂ := P.map (algebraMap ℤ ℂ)
  have hsp : PC.Splits := IsAlgClosed.splits PC
  have h_int_Q : IsIntegral ℚ θ := hθ.isIntegral.tower_top
  have h_irr_Q : Irreducible (minpoly ℚ θ) := minpoly.irreducible h_int_Q
  have h_sep_Q : (minpoly ℚ θ).Separable := h_irr_Q.separable
  have hPC_eq : PC = (minpoly ℚ θ).map (algebraMap ℚ ℂ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ.isIntegral, Polynomial.map_map]
    congr 1
  have h_nodup : PC.roots.Nodup := by
    rw [hPC_eq]
    exact Polynomial.nodup_roots (h_sep_Q.map)
  have hθ_mem : (θ : ℂ) ∈ PC.roots := by
    change (θ : ℂ) ∈ P.aroots ℂ
    rw [mem_aroots]
    refine ⟨hPmon.ne_zero, ?_⟩
    have halg : (θ : ℂ) = algebraMap ℝ ℂ θ := rfl
    rw [halg, Polynomial.aeval_algebraMap_apply, minpoly.aeval ℤ θ, map_zero]
  let S : Multiset ℂ := PC.roots.erase (θ : ℂ)
  have hroots_cons : PC.roots = (θ : ℂ) ::ₘ S := (Multiset.cons_erase hθ_mem).symm
  have hθ_not_mem_S : (θ : ℂ) ∉ S := by
    rw [hroots_cons] at h_nodup
    exact (Multiset.nodup_cons.mp h_nodup).1
  have hS_lt_one : ∀ z ∈ S, ‖z‖ < 1 := fun z hz ↦
    hθ.norm_lt_one (Multiset.mem_of_mem_erase hz) fun heq ↦ hθ_not_mem_S (heq ▸ hz)
  obtain ⟨C, hC, r, hr, hS_bound⟩ := exists_multiset_pow_sum_le S hS_lt_one
  refine ⟨C, hC, r, hr, fun n ↦ ?_⟩
  let kn : ℤ := P.newtonPowerSum g n
  have hnewton : (kn : ℂ) = (PC.roots.map (· ^ n)).sum :=
    Polynomial.cast_newtonPowerSum_eq_sum_roots_map hsp hPmon rfl n
  rw [hroots_cons, Multiset.map_cons, Multiset.sum_cons] at hnewton
  have hdiff : ((θ ^ n - (kn : ℝ) : ℝ) : ℂ) = -(S.map (· ^ n)).sum := by
    push_cast
    linear_combination -hnewton
  have hdist_le : Real.distToInt (θ ^ n) ≤ |θ ^ n - (kn : ℝ)| := by
    rw [Real.distToInt_eq_infDist, ← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem ⟨kn, rfl⟩
  have habs_eq : |θ ^ n - (kn : ℝ)| = ‖(S.map (· ^ n)).sum‖ := by
    have hnorm := congrArg norm hdiff
    rwa [Complex.norm_real, Real.norm_eq_abs, norm_neg] at hnorm
  have hsum_norm : ‖(S.map (· ^ n)).sum‖ ≤ (S.map fun z ↦ ‖z‖ ^ n).sum := by
    refine (norm_multiset_sum_le _).trans ?_
    simp only [Multiset.map_map, Function.comp_def, norm_pow, le_rfl]
  exact hdist_le.trans (habs_eq.trans_le (hsum_norm.trans (hS_bound n)))

private lemma irreducible_X_pow_sub_C_two {r : ℕ} (hr : 2 ≤ r) :
    Irreducible (X ^ r - C 2 : Polynomial ℤ) := by
  let P_id : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hprime : P_id.IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr Int.prime_two
  have hmonic : (X ^ r - C 2 : Polynomial ℤ).Monic := monic_X_pow_sub_C 2 (by omega)
  have hdeg : (X ^ r - C 2 : Polynomial ℤ).degree = (r : WithBot ℕ) :=
    degree_X_pow_sub_C (by omega : 0 < r) 2
  refine Polynomial.irreducible_of_eisenstein_criterion (P := P_id) hprime ?_ ?_ ?_ ?_
    hmonic.isPrimitive
  · rw [hmonic.leadingCoeff, Ideal.mem_span_singleton]
    omega
  · intro j hj
    rw [hdeg, Nat.cast_lt] at hj
    rw [Ideal.mem_span_singleton, coeff_sub, coeff_X_pow, ite_eq_right (by omega : j ≠ r), coeff_C]
    rcases eq_or_ne j 0 with rfl | hj0
    · simp
    · simp [hj0]
  · rw [hdeg]
    exact_mod_cast (by omega : 0 < r)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, coeff_sub, coeff_X_pow,
      ite_eq_right (by omega : 0 ≠ r), coeff_C_zero]
    norm_num

/-- For every Pisot number `θ ≠ 2` and integers `n, k : ℤ`, the integer power `θ ^ n` is never equal
to the half-integer `k + 1 / 2`. -/
theorem zpow_ne_int_add_half {θ : ℝ} (hθ : TauCeti.IsPisot θ) (hne : θ ≠ 2)
    (n : ℤ) (k : ℤ) : θ ^ n ≠ (k : ℝ) + 1 / 2 := by
  intro heq
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, -n = (r : ℤ) := Int.eq_ofNat_of_zero_le (by omega)
    have hr_pos : 1 ≤ r := by omega
    have hθ_pos : 0 < θ := zero_lt_one.trans hθ.one_lt
    have hn_val : θ ^ n = (θ ^ r)⁻¹ := by
      have hnr : n = -(r : ℤ) := by omega
      rw [hnr, zpow_neg, zpow_natCast]
    rw [hn_val] at heq
    have hpow_gt_one : 1 < θ ^ r := one_lt_pow₀ hθ.one_lt (by omega)
    have hinv_pos : 0 < (θ ^ r)⁻¹ := inv_pos.mpr (zero_lt_one.trans hpow_gt_one)
    have hinv_lt_one : (θ ^ r)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow_gt_one
    rw [heq] at hinv_pos hinv_lt_one
    have hk_gt : (-1 : ℤ) < 2 * k := by
      have : (-1 : ℝ) < (2 * k : ℤ) := by push_cast; linarith
      exact_mod_cast this
    have hk_lt : 2 * k < (1 : ℤ) := by
      have : ((2 * k : ℤ) : ℝ) < 1 := by push_cast; linarith
      exact_mod_cast this
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, zero_add] at heq
    have hθr_eq_two : θ ^ r = 2 := by
      have hne0 : θ ^ r ≠ 0 := (zero_lt_one.trans hpow_gt_one).ne'
      field_simp at heq
      linarith
    rcases eq_or_lt_of_le hr_pos with rfl | hr2
    · rw [pow_one] at hθr_eq_two
      exact hne hθr_eq_two
    · let Q : Polynomial ℤ := X ^ r - C 2
      have hQ_monic : Q.Monic := monic_X_pow_sub_C 2 (by omega)
      have hQ_irr : Irreducible Q := irreducible_X_pow_sub_C_two hr2
      have hQ_aeval : Polynomial.aeval θ Q = 0 := by
        dsimp [Q]
        rw [map_sub, map_pow, aeval_X, aeval_C, eq_intCast, hθr_eq_two]
        norm_num
      have hdvd : minpoly ℤ θ ∣ Q := minpoly.isIntegrallyClosed_dvd hθ.isIntegral hQ_aeval
      have hnot_unit : ¬IsUnit (minpoly ℤ θ) := by
        intro hu
        have hdeg0 := natDegree_eq_zero_of_isUnit hu
        have hdeg_pos := minpoly.natDegree_pos hθ.isIntegral
        omega
      have hassoc : Associated (minpoly ℤ θ) Q := by
        obtain ⟨R, hQR⟩ := hdvd
        rcases hQ_irr.isUnit_or_isUnit hQR with hu | hu
        · exact absurd hu hnot_unit
        · exact ⟨hu.unit, hQR.symm⟩
      have hmin_eq : minpoly ℤ θ = Q :=
        eq_of_monic_of_associated (minpoly.monic hθ.isIntegral) hQ_monic hassoc
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))
      let z : ℂ := (θ : ℂ) * ζ
      have hrC_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hζ_pow : ζ ^ r = 1 := by
        dsimp [ζ]
        rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hrC_ne, Complex.exp_two_pi_mul_I]
      have hz_root : z ∈ (minpoly ℤ θ).aroots ℂ := by
        rw [hmin_eq, mem_aroots]
        refine ⟨hQ_monic.ne_zero, ?_⟩
        simp only [Q, map_sub, map_pow, aeval_X, map_ofNat]
        rw [mul_pow, hζ_pow, mul_one, ← Complex.ofReal_pow, hθr_eq_two]
        norm_num
      have hζ_ne_one : ζ ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        obtain ⟨m, hm⟩ := h1
        have hpi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        have hm' : (1 : ℂ) / (r : ℂ) = (m : ℂ) := by
          apply mul_left_cancel₀ hpi_ne
          calc (2 * (Real.pi : ℂ) * Complex.I) * (1 / (r : ℂ))
              = 2 * Real.pi * Complex.I / (r : ℂ) := by ring
            _ = m * (2 * Real.pi * Complex.I) := hm
            _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
        have hmrC : (1 : ℂ) = (m : ℂ) * (r : ℂ) := by
          rw [div_eq_iff hrC_ne] at hm'
          exact hm'
        have hmrZ : (1 : ℤ) = m * (r : ℤ) := by exact_mod_cast hmrC
        have hle : (r : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one ⟨m, by linarith⟩
        omega
      have hz_ne : z ≠ (θ : ℂ) := by
        intro hz_eq
        have hθC_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ_pos.ne'
        apply hζ_ne_one
        exact mul_left_cancel₀ hθC_ne (hz_eq.trans (mul_one (θ : ℂ)).symm)
      have hζ_norm : ‖ζ‖ = 1 := by
        have hζ_form : 2 * (Real.pi : ℂ) * Complex.I / (r : ℂ) =
            (((2 * Real.pi / r : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        dsimp [ζ]
        rw [hζ_form, Complex.norm_exp_ofReal_mul_I]
      have hz_norm : 1 < ‖z‖ := by
        dsimp [z]
        rw [norm_mul, hζ_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθ_pos]
        exact hθ.one_lt
      exact (hθ.norm_lt_one hz_root hz_ne).not_ge hz_norm.le
  · simp only [zpow_zero] at heq
    have hZ : (2 : ℤ) = 2 * k + 1 := by
      have hR : ((2 : ℤ) : ℝ) = ((2 * k + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast hR
    omega
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := Int.eq_ofNat_of_zero_le hn_pos.le
    rw [zpow_natCast] at heq
    have hint_R : IsIntegral ℤ (θ ^ m) := hθ.isIntegral.pow m
    have hcast : (θ ^ m : ℝ) = ((((2 * k + 1 : ℚ) / 2 : ℚ) : ℝ)) := by
      push_cast
      linarith
    rw [hcast] at hint_R
    have hint_Q : IsIntegral ℤ (((2 * k + 1 : ℚ) / 2 : ℚ)) := by
      rw [← isIntegral_algebraMap_iff (B := ℝ)]
      exact hint_R
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_Q
    have hzQ : (2 * z : ℚ) = (2 * k + 1 : ℚ) := by
      rw [eq_intCast] at hz
      linarith
    have hzZ : 2 * z = 2 * k + 1 := by exact_mod_cast hzQ
    omega

end Papers.arxiv_2105_08129
