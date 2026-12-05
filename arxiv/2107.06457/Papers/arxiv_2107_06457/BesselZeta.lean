module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Chavan, Sarth Chavan, Christophe
   Vignat, Tanay Wakhare, "Dirichlet Series Under Standard Convolutions: Variations on
   Ramanujan's Identity for Odd Zeta Values", arXiv:2107.06457,
   https://arxiv.org/abs/2107.06457, DOI: https://doi.org/10.1007/s11139-022-00624-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.BesselProduct
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2107_06457.Defs

import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.BesselMcMahon
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Zeros
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Data.PNat.Equiv
import Papers.arxiv_2107_06457.InfiniteConv

/-!
# Bessel Zeta Function Convolutions and Half-Integer Specializations

Formalizes the Bessel zeta function `ζ_{B,ν}(s)` (`besselZeta`), its generating function via the
normalized Bessel factor and modified Bessel ratios, the main convolution identity (`Thm 3.7`,
`thm:The-Bessel-zeta`), and its half-integer specializations at `ν = 1 / 2` (recovering the
generalized Ramanujan `coth` identity), `ν = 3 / 2` (repaired tangent-root identity, using
`besselJOrderZero_three_halves_pos`), and `ν = -1 / 2` (repaired alternating-zeta `tanh`
identity, using `besselJOrderZero_neg_one_half_eq`). All results hold under standard Lean axioms.
-/

open Complex Filter Topology
open scoped BigOperators Real

public section

namespace Papers.arxiv_2107_06457

/-! ### Bessel zeta function and basic series API -/

/-- Bessel zeta function `ζ_{B,ν}(s) = ∑' n : ℕ+, (j_{ν,n} ^ 2) ^ (-s)` built from the
ordered strictly positive zeros `Real.besselJOrderZero ν n` of `J_ν`. -/
noncomputable def besselZeta (ν : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ+, ((Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ 2) ^ (-s)

/-- Unfolding lemma for `besselZeta`. -/
theorem besselZeta_def :
    besselZeta = fun ν s ↦ ∑' n : ℕ+, ((Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ 2) ^ (-s) := by
  rfl

/-- Evaluation lemma for `besselZeta`. -/
@[simp, grind =]
theorem besselZeta_apply (ν : ℝ) (s : ℂ) :
    besselZeta ν s = ∑' n : ℕ+, ((Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ 2) ^ (-s) := by rfl

/-- Evaluation of `besselZeta` at natural numbers `k : ℕ`. -/
theorem besselZeta_nat (ν : ℝ) (k : ℕ) :
    besselZeta ν k = ∑' n : ℕ+, (1 : ℂ) / (Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ (2 * k) := by
  rw [besselZeta_apply]
  exact tsum_congr fun n ↦ by rw [cpow_neg, cpow_natCast, ← pow_mul, one_div]

/-- Natural-number values of `besselZeta` equal `dirichletSeries` on `(j_{ν,n})^2`. -/
theorem besselZeta_nat_eq_dirichletSeries (ν : ℝ) (k : ℕ) :
    besselZeta ν k =
      dirichletSeries (fun n : ℕ+ ↦ (Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ 2) (fun _ ↦ 1) k := by
  rw [besselZeta_nat, dirichletSeries_apply]
  exact tsum_congr fun _ ↦ by rw [← pow_mul]

/-- Compatibility with `Real.besselRayleighSum` at natural numbers `k : ℕ`. -/
theorem besselZeta_nat_eq_besselRayleighSum (ν : ℝ) (k : ℕ) :
    besselZeta ν k = (Real.besselRayleighSum ν k : ℂ) := by
  rw [besselZeta_nat, Real.besselRayleighSum_def, Complex.ofReal_tsum,
    ← Equiv.pnatEquivNat.symm.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe]
  push_cast
  rw [one_div, inv_pow, ← pow_mul, mul_comm 2 k]

/-- Summability of `∑' n : ℕ+, 1 / j_{ν,n}^(2k)` for `-1 < ν` and `1 ≤ k`. -/
theorem summable_inv_besselJOrderZero_sq_pow {ν : ℝ} (hν : -1 < ν) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ+ ↦ (1 : ℝ) / Real.besselJOrderZero ν (n : ℕ) ^ (2 * k)) := by
  refine Equiv.pnatEquivNat.symm.summable_iff.mp
    ((Real.summable_inv_sq_besselJOrderZero_pow hν hk).congr fun m ↦ ?_)
  simp [Equiv.pnatEquivNat_symm_apply, one_div, inv_pow, ← pow_mul, mul_comm 2 k]

private lemma summable_inv_besselJOrderZero_odd_pow {ν : ℝ} (hν : -1 < ν) {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun n : ℕ+ ↦ (1 : ℝ) / Real.besselJOrderZero ν (n : ℕ) ^ (2 * N + 1)) := by
  have hj1_pos : 0 < Real.besselJOrderZero ν 1 := Real.besselJOrderZero_pos hν le_rfl
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
    ((summable_inv_besselJOrderZero_sq_pow hν hN).mul_left (Real.besselJOrderZero ν 1)⁻¹)
  · have hjn := (Real.besselJOrderZero_pos hν n.pos).le; positivity
  · have hle : Real.besselJOrderZero ν 1 ≤ Real.besselJOrderZero ν (n : ℕ) :=
      (Real.strictMono_besselJOrderZero hν).monotone n.pos
    have hinv_le : (Real.besselJOrderZero ν (n : ℕ))⁻¹ ≤ (Real.besselJOrderZero ν 1)⁻¹ :=
      inv_anti₀ hj1_pos hle
    have hjn := (Real.besselJOrderZero_pos hν n.pos).le
    rw [one_div, one_div, pow_succ', mul_inv]
    exact mul_le_mul_of_nonneg_right hinv_le (by positivity)

private lemma summable_norm_signed_bessel_sq_div {ν γ : ℝ} (hν : -1 < ν) (hγ : 0 < γ)
    (s : ℂ) (hs : ‖s‖ = 1) {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun n : ℕ+ ↦
      ‖(1 : ℂ) / (s * ((Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ 2 / (γ : ℂ))) ^ k‖) := by
  refine ((summable_inv_besselJOrderZero_sq_pow hν hk).mul_left (γ ^ k)).congr fun n ↦ ?_
  have hjn : 0 < Real.besselJOrderZero ν (n : ℕ) := Real.besselJOrderZero_pos hν n.pos
  simp only [norm_div, norm_one, norm_pow, norm_mul, hs, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hjn, abs_of_pos hγ, one_mul]
  rw [div_pow, ← pow_mul]
  field_simp [hγ.ne', hjn.ne']

private lemma dirichletSeries_signed_bessel_sq_div {ν : ℝ} (hν : -1 < ν) (γ : ℝ)
    (s : ℂ) (hs : s = 1 ∨ s = -1) {k : ℕ} :
    dirichletSeries (fun n : ℕ+ ↦ s * ((Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ 2 / (γ : ℂ)))
        (fun _ ↦ 1) k =
      (s * (γ : ℂ)) ^ k * besselZeta ν k := by
  have ⟨hs_ne, hs_sq⟩ : s ≠ 0 ∧ s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [dirichletSeries_apply, besselZeta_nat, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hjn : (Real.besselJOrderZero ν (n : ℕ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.besselJOrderZero_pos hν n.pos).ne'
  rw [mul_pow, div_pow, ← pow_mul]
  field_simp [hjn, pow_ne_zero k hs_ne]
  rw [mul_pow s (γ : ℂ), ← mul_assoc, ← mul_pow, ← sq, hs_sq, one_pow, one_mul]

/-! ### Bessel zeta generating function via `besselJNormalized` and `besselI` -/

private lemma deriv_div_besselJNormalized_neg_sq {ν : ℝ} (hν : -1 < ν) {u : ℝ} (hu : 0 < u) :
    (u : ℂ) ^ 2 * (deriv (besselJNormalized (ν : ℂ)) (-((u : ℂ) ^ 2)) /
        besselJNormalized (ν : ℂ) (-((u : ℂ) ^ 2))) =
      (ν : ℂ) - ((u : ℂ) / 2) *
        ((Real.besselI (ν - 1) u / Real.besselI ν u : ℝ) : ℂ) := by
  have hnu1 : 0 < ν + 1 := by linarith
  have hG : Gamma ((ν : ℂ) + 1) ≠ 0 := by
    rw [show (ν : ℂ) + 1 = ((ν + 1 : ℝ) : ℂ) by push_cast; ring, Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hnu1).ne'
  have hu2_ne : (u : ℂ) / 2 ≠ 0 := by simp [hu.ne']
  have hpow_ne : ((u : ℂ) / 2) ^ (ν : ℂ) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hu2_ne)
  have hbI_pos : 0 < Real.besselI ν u := Real.besselI_pos hν hu
  have hbI0 : (Real.besselI ν u : ℂ) =
      ((u : ℂ) / 2) ^ (ν : ℂ) * regularizedHGFun 0 {(ν : ℂ) + 1} (((u : ℂ) / 2) ^ 2) := by
    rw [Real.ofReal_besselI_of_pos ν hu, Complex.besselI_def]
  have hbI1 : (Real.besselI (ν + 1) u : ℂ) =
      ((u : ℂ) / 2) ^ ((ν : ℂ) + 1) * regularizedHGFun 0 {(ν : ℂ) + 2} (((u : ℂ) / 2) ^ 2) := by
    rw [Real.ofReal_besselI_of_pos (ν + 1) hu, Complex.besselI_def]; push_cast; ring_nf
  have hhg_ne : regularizedHGFun 0 {(ν : ℂ) + 1} (((u : ℂ) / 2) ^ 2) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hbI0; exact (Complex.ofReal_ne_zero.mpr hbI_pos.ne') hbI0
  have hF_eq : besselJNormalized (ν : ℂ) (-((u : ℂ) ^ 2)) =
      Gamma ((ν : ℂ) + 1) * regularizedHGFun 0 {(ν : ℂ) + 1} (((u : ℂ) / 2) ^ 2) := by
    rw [besselJNormalized_def, show -(-((u : ℂ) ^ 2)) / 4 = ((u : ℂ) / 2) ^ 2 by ring]
  have hdF_eq : deriv (besselJNormalized (ν : ℂ)) (-((u : ℂ) ^ 2)) =
      -(Gamma ((ν : ℂ) + 1) / 4) * regularizedHGFun 0 {(ν : ℂ) + 2} (((u : ℂ) / 2) ^ 2) := by
    rw [deriv_besselJNormalized, show -(-((u : ℂ) ^ 2)) / 4 = ((u : ℂ) / 2) ^ 2 by ring]
  have hcpow_add : ((u : ℂ) / 2) ^ ((ν : ℂ) + 1) = ((u : ℂ) / 2) ^ (ν : ℂ) * ((u : ℂ) / 2) := by
    rw [cpow_add _ _ hu2_ne, cpow_one]
  have hrecC : (ν : ℂ) - ((u : ℂ) / 2) *
        ((Real.besselI (ν - 1) u / Real.besselI ν u : ℝ) : ℂ) =
      -((u : ℂ) / 2) * ((Real.besselI (ν + 1) u : ℂ) / (Real.besselI ν u : ℂ)) := by
    exact_mod_cast (by
      have htw := Real.two_mul_self_mul_besselI ν u
      field_simp [hbI_pos.ne']; linarith :
      ν - u / 2 * (Real.besselI (ν - 1) u / Real.besselI ν u) =
        -(u / 2) * (Real.besselI (ν + 1) u / Real.besselI ν u))
  rw [hF_eq, hdF_eq, hrecC, hbI0, hbI1, hcpow_add]
  field_simp [hG, hhg_ne, hpow_ne, Complex.ofReal_ne_zero.mpr hu.ne']
  norm_num

/-- Generating-function evaluation `∑' N : ℕ+, ζ_{B,ν}(N) z^N = -z F_ν'(z) / F_ν(z)` inside
the first-zero disk `‖z‖ < j_{ν,1}^2`. -/
theorem hasSum_besselZeta_mul_pow {ν : ℝ} (hν : -1 < ν) {z : ℂ}
    (hz : ‖z‖ < Real.besselJOrderZero ν 1 ^ 2) :
    HasSum (fun N : ℕ+ ↦ besselZeta ν N * z ^ (N : ℕ))
      (-z * (deriv (besselJNormalized (ν : ℂ)) z / besselJNormalized (ν : ℂ) z)) := by
  have hs := (Complex.hasSum_neg_deriv_div_besselJNormalized_besselRayleighSum hν hz).mul_left z
  have hs_comp : HasSum ((fun N : ℕ+ ↦ besselZeta ν N * z ^ (N : ℕ)) ∘
      ⇑Equiv.pnatEquivNat.symm)
      (z * (-deriv (besselJNormalized (ν : ℂ)) z / besselJNormalized (ν : ℂ) z)) := by
    refine hs.congr_fun fun m ↦ ?_
    dsimp [Function.comp_def]
    rw [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, ← besselZeta_nat_eq_besselRayleighSum,
      pow_succ']
    ring
  have hgoal : z * (-deriv (besselJNormalized (ν : ℂ)) z / besselJNormalized (ν : ℂ) z) =
      -z * (deriv (besselJNormalized (ν : ℂ)) z / besselJNormalized (ν : ℂ) z) := by ring
  exact hgoal ▸ Equiv.pnatEquivNat.symm.hasSum_iff.mp hs_comp

/-- Normalized-Bessel ratio form of the generating function: `-z * F_ν'(z) / F_ν(z) =
(z / (4 * (ν + 1))) * F_{ν + 1}(z) / F_ν(z)` for all `z : ℂ` when `-1 < ν`. -/
theorem neg_mul_deriv_div_besselJNormalized {ν : ℝ} (hν : -1 < ν) (z : ℂ) :
    -z * (deriv (besselJNormalized (ν : ℂ)) z / besselJNormalized (ν : ℂ) z) =
      (z / (4 * ((ν : ℂ) + 1))) *
        (besselJNormalized ((ν : ℂ) + 1) z / besselJNormalized (ν : ℂ) z) := by
  have hnu1 : (ν : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : ν + 1 ≠ 0)
  rw [deriv_besselJNormalized, besselJNormalized_def ((ν : ℂ) + 1) z,
    show (ν : ℂ) + 2 = (ν : ℂ) + 1 + 1 by ring, Gamma_add_one _ hnu1]
  field_simp [hnu1]

/-- Exact evaluation of `zetaGenFun` on `(j_{ν,n})^2` at negative real points `-(u^2)`
(`0 < u`) in terms of `Real.besselI (ν - 1) u / Real.besselI ν u`. -/
theorem zetaGenFun_besselJOrderZero_neg_sq {ν : ℝ} (hν : -1 < ν) {u : ℝ} (hu : 0 < u) :
    zetaGenFun (fun n : ℕ+ ↦ (Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ 2) (fun _ ↦ 1)
        (-((u : ℂ) ^ 2)) =
      (ν : ℂ) - ((u : ℂ) / 2) *
        ((Real.besselI (ν - 1) u / Real.besselI ν u : ℝ) : ℂ) := by
  have hw : ∀ k : ℕ, -((u : ℂ) ^ 2) ≠ (Real.besselJOrderZero ν (k + 1) : ℂ) ^ 2 := by
    intro k hk
    have hre := congrArg Complex.re hk
    norm_cast at hre
    nlinarith [sq_nonneg (Real.besselJOrderZero ν (k + 1)), sq_pos_of_pos hu]
  have hlog := Complex.deriv_div_besselJNormalized_eq_neg_tsum hν hw
  have hmul := congrArg ((u : ℂ) ^ 2 * ·) hlog
  rw [deriv_div_besselJNormalized_neg_sq hν hu, mul_neg, ← tsum_mul_left, ← tsum_neg] at hmul
  rw [zetaGenFun_apply, hmul, ← Equiv.pnatEquivNat.symm.tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe, one_mul]
  ring

/-- Scaled generating-function identity for `x_n = s * j_{ν,n}^2 / γ` at `-s * u^2 / γ`. -/
theorem zetaGenFun_besselJOrderZero_scaled {ν γ : ℝ} (hν : -1 < ν) (hγ : 0 < γ)
    {s : ℂ} (hs : s = 1 ∨ s = -1) {u : ℝ} (hu : 0 < u) :
    zetaGenFun (fun n : ℕ+ ↦ s * ((Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ 2 / (γ : ℂ)))
        (fun _ ↦ 1) (-s * ((u : ℂ) ^ 2 / (γ : ℂ))) =
      (ν : ℂ) - ((u : ℂ) / 2) *
        ((Real.besselI (ν - 1) u / Real.besselI ν u : ℝ) : ℂ) := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rw [← zetaGenFun_besselJOrderZero_neg_sq hν hu, zetaGenFun_apply, zetaGenFun_apply]
  refine tsum_congr fun n ↦ ?_
  simp only [one_mul]
  field_simp [hs_ne, Complex.ofReal_ne_zero.mpr hγ.ne']

/-- Specialization at `x_n = j_{ν,n}^2 / β` evaluated at `y_q = -j_{ν,q}^2 / α`. -/
theorem zetaGenFun_bessel_x_at_y {ν α β : ℝ} (hν : -1 < ν) (hα : 0 < α) (hβ : 0 < β) (q : ℕ+) :
    zetaGenFun (fun n : ℕ+ ↦ (Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ 2 / (β : ℂ)) (fun _ ↦ 1)
        (-((Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ 2 / (α : ℂ))) =
      (ν : ℂ) - ((Real.sqrt (β / α) * Real.besselJOrderZero ν (q : ℕ) / 2 : ℝ) : ℂ) *
        ((Real.besselI (ν - 1) (Real.sqrt (β / α) * Real.besselJOrderZero ν (q : ℕ)) /
          Real.besselI ν (Real.sqrt (β / α) * Real.besselJOrderZero ν (q : ℕ)) : ℝ) : ℂ) := by
  have hu : 0 < Real.sqrt (β / α) * Real.besselJOrderZero ν (q : ℕ) :=
    mul_pos (Real.sqrt_pos.mpr (div_pos hβ hα)) (Real.besselJOrderZero_pos hν q.pos)
  have h := zetaGenFun_besselJOrderZero_scaled hν hβ (Or.inl rfl) hu
  simp only [one_mul, neg_one_mul] at h
  have harg : -((((Real.sqrt (β / α) * Real.besselJOrderZero ν (q : ℕ) : ℝ) : ℂ) ^ 2) /
      (β : ℂ)) = -((Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ 2 / (α : ℂ)) := by
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (div_pos hβ hα).le]
    push_cast; field_simp [hα.ne', hβ.ne']
  rw [harg] at h; rw [h]; push_cast; rfl

/-- Specialization at `y_n = -j_{ν,n}^2 / α` evaluated at `x_q = j_{ν,q}^2 / β`. -/
theorem zetaGenFun_bessel_y_at_x {ν α β : ℝ} (hν : -1 < ν) (hα : 0 < α) (hβ : 0 < β) (q : ℕ+) :
    zetaGenFun (fun n : ℕ+ ↦ -((Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ 2 / (α : ℂ))) (fun _ ↦ 1)
        ((Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ 2 / (β : ℂ)) =
      (ν : ℂ) - ((Real.sqrt (α / β) * Real.besselJOrderZero ν (q : ℕ) / 2 : ℝ) : ℂ) *
        ((Real.besselI (ν - 1) (Real.sqrt (α / β) * Real.besselJOrderZero ν (q : ℕ)) /
          Real.besselI ν (Real.sqrt (α / β) * Real.besselJOrderZero ν (q : ℕ)) : ℝ) : ℂ) := by
  have hu : 0 < Real.sqrt (α / β) * Real.besselJOrderZero ν (q : ℕ) :=
    mul_pos (Real.sqrt_pos.mpr (div_pos hα hβ)) (Real.besselJOrderZero_pos hν q.pos)
  have h := zetaGenFun_besselJOrderZero_scaled hν hα (Or.inr rfl) hu
  simp only [neg_one_mul, neg_neg, one_mul] at h
  have harg : (((Real.sqrt (α / β) * Real.besselJOrderZero ν (q : ℕ) : ℝ) : ℂ) ^ 2) / (α : ℂ) =
      (Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ 2 / (β : ℂ) := by
    rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt (div_pos hα hβ).le]
    push_cast; field_simp [hα.ne', hβ.ne']
  rw [harg] at h; rw [h]; push_cast; ring

/-! ### Main Bessel zeta convolution theorem (`Thm 3.7`, `thm:The-Bessel-zeta`) -/

private lemma besselI_ratio_bounded_at_zeros {ν : ℝ} (hν : -1 < ν) {r : ℝ} (hr : 0 < r) :
    ∃ C ≥ 0, ∀ q : ℕ+,
      |Real.besselI (ν - 1) (r * Real.besselJOrderZero ν (q : ℕ)) /
        Real.besselI ν (r * Real.besselJOrderZero ν (q : ℕ))| ≤ C := by
  have hrat_tend :
      Tendsto (fun u : ℝ ↦ Real.besselI (ν - 1) u / Real.besselI ν u) atTop (𝓝 1) := by
    have hdiv := (Real.tendsto_sqrt_mul_exp_neg_mul_besselI (ν - 1)).div
      (Real.tendsto_sqrt_mul_exp_neg_mul_besselI ν) one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hfac : Real.sqrt (2 * Real.pi * u) * Real.exp (-u) ≠ 0 :=
      mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_pos (-u)).ne'
    dsimp; field_simp [hfac]
  have hrat_ev : ∀ᶠ u : ℝ in atTop, |Real.besselI (ν - 1) u / Real.besselI ν u| ≤ 2 := by
    filter_upwards [hrat_tend.eventually (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2))] with u hu
    exact abs_le.mpr ⟨by linarith [hu.1], hu.2⟩
  obtain ⟨R, hR⟩ := eventually_atTop.mp hrat_ev
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (((Real.tendsto_besselJOrderZero_atTop hν).const_mul_atTop hr).eventually_ge_atTop R)
  let g : ℕ+ → ℝ := fun q ↦
    |Real.besselI (ν - 1) (r * Real.besselJOrderZero ν (q : ℕ)) /
      Real.besselI ν (r * Real.besselJOrderZero ν (q : ℕ))|
  let S : Finset ℕ := Finset.range (M + 1)
  let C : ℝ := max 2 (S.sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    fun m ↦ if hm : 1 ≤ m then g ⟨m, hm⟩ else 0)
  refine ⟨C, le_trans (by norm_num) (le_max_left _ _), fun q ↦ ?_⟩
  by_cases hq : M ≤ (q : ℕ)
  · exact le_trans (hR _ (hM _ hq)) (le_max_left _ _)
  · have hq_mem : (q : ℕ) ∈ S := Finset.mem_range.mpr (by omega)
    have hle := Finset.le_sup' (fun m ↦ if hm : 1 ≤ m then g ⟨m, hm⟩ else 0) hq_mem
    split_ifs at hle with h1
    · exact le_trans hle (le_max_right _ _)
    · exact absurd q.pos h1

/-- Summability of `q ↦ j_{ν,q}^{-(2N+1)} * (I_{ν-1}(r * j_{ν,q}) / I_ν(r * j_{ν,q}))`
for `-1 < ν`, `0 < r`, and `1 ≤ N`. -/
theorem summable_besselI_ratio_div_besselJOrderZero {ν : ℝ} (hν : -1 < ν) {r : ℝ} (hr : 0 < r)
    {N : ℕ} (hN : 1 ≤ N) :
    Summable (fun q : ℕ+ ↦
      (1 / (Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ (2 * N + 1)) *
        ((Real.besselI (ν - 1) (r * Real.besselJOrderZero ν (q : ℕ)) /
          Real.besselI ν (r * Real.besselJOrderZero ν (q : ℕ)) : ℝ) : ℂ)) := by
  obtain ⟨C, _, hbound⟩ := besselI_ratio_bounded_at_zeros hν hr
  refine Summable.of_norm_bounded
    ((summable_inv_besselJOrderZero_odd_pow hν hN).mul_left C) fun q ↦ ?_
  have hq : 0 < Real.besselJOrderZero ν (q : ℕ) := Real.besselJOrderZero_pos hν q.pos
  rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hbound q) (by positivity)

private lemma dirichletSeries_bessel_zetaGenFun_eval {ν γ r : ℝ} (hν : -1 < ν) (hγ : 0 < γ)
    (hr : 0 < r) (s : ℂ) (hs : s = 1 ∨ s = -1) {N : ℕ} (hN : 1 ≤ N) (f : ℕ+ → ℂ)
    (hf : ∀ q : ℕ+, f q = (ν : ℂ) -
      ((r * Real.besselJOrderZero ν (q : ℕ) / 2 : ℝ) : ℂ) *
        ((Real.besselI (ν - 1) (r * Real.besselJOrderZero ν (q : ℕ)) /
          Real.besselI ν (r * Real.besselJOrderZero ν (q : ℕ)) : ℝ) : ℂ)) :
    dirichletSeries (fun q : ℕ+ ↦ s * ((Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ 2 / (γ : ℂ)))
        f (N + 1) =
      (s * (γ : ℂ)) ^ (N + 1) * ((ν : ℂ) * besselZeta ν (N + 1) -
        ((r : ℂ) / 2) * ∑' q : ℕ+, (1 / (Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ (2 * N + 1)) *
          ((Real.besselI (ν - 1) (r * Real.besselJOrderZero ν (q : ℕ)) /
            Real.besselI ν (r * Real.besselJOrderZero ν (q : ℕ)) : ℝ) : ℂ)) := by
  have ⟨hs_ne, hs_sq⟩ : s ≠ 0 ∧ s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_ev : s ^ (2 * N + 2) = 1 := by
    rw [show 2 * N + 2 = 2 * (N + 1) by ring, pow_mul, hs_sq, one_pow]
  have hsum1 : Summable (fun q : ℕ+ ↦
      (ν : ℂ) * (1 / (Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ (2 * N + 2))) :=
    ((Complex.ofRealCLM.summable (summable_inv_besselJOrderZero_sq_pow hν
      (by omega : 1 ≤ N + 1))).congr fun q ↦ by
        simp [one_div, show 2 * (N + 1) = 2 * N + 2 by ring]).mul_left (ν : ℂ)
  have hsum2 : Summable (fun q : ℕ+ ↦
      ((r : ℂ) / 2) * ((1 / (Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ (2 * N + 1)) *
        ((Real.besselI (ν - 1) (r * Real.besselJOrderZero ν (q : ℕ)) /
          Real.besselI ν (r * Real.besselJOrderZero ν (q : ℕ)) : ℝ) : ℂ))) :=
    (summable_besselI_ratio_div_besselJOrderZero hν hr hN).mul_left ((r : ℂ) / 2)
  rw [dirichletSeries_apply, show (fun q : ℕ+ ↦ f q /
      (s * ((Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ 2 / (γ : ℂ))) ^ (N + 1)) =
      fun q : ℕ+ ↦ (s * (γ : ℂ)) ^ (N + 1) *
        ((ν : ℂ) * (1 / (Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ (2 * N + 2)) -
          ((r : ℂ) / 2) * ((1 / (Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ (2 * N + 1)) *
            ((Real.besselI (ν - 1) (r * Real.besselJOrderZero ν (q : ℕ)) /
              Real.besselI ν (r * Real.besselJOrderZero ν (q : ℕ)) : ℝ) : ℂ))) from
    funext fun q ↦ by
      have hjq : (Real.besselJOrderZero ν (q : ℕ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.besselJOrderZero_pos hν q.pos).ne'
      rw [hf q, mul_pow, div_pow, ← pow_mul, show 2 * (N + 1) = 2 * N + 2 by ring,
        pow_succ (Real.besselJOrderZero ν (q : ℕ) : ℂ) (2 * N + 1), mul_pow s (γ : ℂ)]
      push_cast; field_simp [hjq, hγ.ne', pow_ne_zero (N + 1) hs_ne]
      rw [← pow_mul, show (N + 1) * 2 = 2 * N + 2 by ring, hs_ev]; ring,
    tsum_mul_left, hsum1.tsum_sub hsum2, tsum_mul_left, tsum_mul_left,
    show (N : ℂ) + 1 = ((N + 1 : ℕ) : ℂ) by push_cast; rfl, besselZeta_nat,
    show 2 * (N + 1) = 2 * N + 2 by ring]

private lemma norm_le_norm_add_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖(a : ℂ)‖ ≤ 1 * ‖((a + b : ℝ) : ℂ)‖ := by
  rw [one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
    Real.norm_of_nonneg (add_nonneg ha hb)]
  linarith

/-- **Bessel zeta convolution identity** (`Thm 3.7`, `thm:The-Bessel-zeta` of `arXiv:2107.06457`):
for `-1 < ν`, `0 < α`, `0 < β`, and `1 ≤ N`,
`∑_{k=1}^N (-1)^k α^{N-k+1} β^k ζ_{B,ν}(k) ζ_{B,ν}(N+1-k) = ...`. -/
theorem bessel_zeta_convolution {ν : ℝ} (hν : -1 < ν) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (N - k + 1) * (β : ℂ) ^ k *
        besselZeta ν k * besselZeta ν (N + 1 - k) =
      (ν : ℂ) * ((α : ℂ) ^ (N + 1) + (-(β : ℂ)) ^ (N + 1)) * besselZeta ν (N + 1) -
        ((α : ℂ) ^ (N + 1) / 2) * (Real.sqrt (β / α) : ℂ) *
          ∑' q : ℕ+, (1 / (Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ (2 * N + 1)) *
            ((Real.besselI (ν - 1) (Real.sqrt (β / α) * Real.besselJOrderZero ν (q : ℕ)) /
              Real.besselI ν (Real.sqrt (β / α) * Real.besselJOrderZero ν (q : ℕ)) : ℝ) : ℂ) -
        ((-(β : ℂ)) ^ (N + 1) / 2) * (Real.sqrt (α / β) : ℂ) *
          ∑' q : ℕ+, (1 / (Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ (2 * N + 1)) *
            ((Real.besselI (ν - 1) (Real.sqrt (α / β) * Real.besselJOrderZero ν (q : ℕ)) /
              Real.besselI ν (Real.sqrt (α / β) * Real.besselJOrderZero ν (q : ℕ)) : ℝ) : ℂ) := by
  let x : ℕ+ → ℂ := fun n ↦ (Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ 2 / (β : ℂ)
  let y : ℕ+ → ℂ := fun n ↦ -((Real.besselJOrderZero ν (n : ℕ) : ℂ) ^ 2 / (α : ℂ))
  have hx0 : ∀ p : ℕ+, x p ≠ 0 := fun p ↦ by
    have hp := (Real.besselJOrderZero_pos hν p.pos).ne'; simp [x, hp, hβ.ne']
  have hy0 : ∀ q : ℕ+, y q ≠ 0 := fun q ↦ by
    have hq := (Real.besselJOrderZero_pos hν q.pos).ne'; simp [y, hq, hα.ne']
  have hxy : ∀ p q : ℕ+, x p ≠ y q := fun p q h ↦ by
    have hp : 0 < Real.besselJOrderZero ν (p : ℕ) ^ 2 / β :=
      div_pos (sq_pos_of_pos (Real.besselJOrderZero_pos hν p.pos)) hβ
    have hq : 0 < Real.besselJOrderZero ν (q : ℕ) ^ 2 / α :=
      div_pos (sq_pos_of_pos (Real.besselJOrderZero_pos hν q.pos)) hα
    have h' : ((Real.besselJOrderZero ν (p : ℕ) ^ 2 / β : ℝ) : ℂ) =
        ((-(Real.besselJOrderZero ν (q : ℕ) ^ 2 / α) : ℝ) : ℂ) := by
      dsimp [x, y] at h; push_cast; exact h
    linarith [Complex.ofReal_injective h']
  have hconv := dirichletConv_tsum_two_of_bound x (fun _ ↦ 1) y (fun _ ↦ 1) hN 1 1
    zero_le_one zero_le_one hx0 hy0 hxy
    (fun k hk ↦ (summable_norm_signed_bessel_sq_div hν hβ 1 norm_one
      (Finset.mem_Icc.mp hk).1).congr fun _ ↦ by simp [x])
    (fun k hk ↦ (summable_norm_signed_bessel_sq_div hν hα (-1) (by simp)
      (Finset.mem_Icc.mp hk).1).congr fun _ ↦ by simp [y])
    (fun p q ↦ by
      rw [show x p - y q = (((Real.besselJOrderZero ν (p : ℕ) ^ 2 / β +
        Real.besselJOrderZero ν (q : ℕ) ^ 2 / α : ℝ) : ℂ)) by dsimp [x, y]; push_cast; ring,
        show x p = (((Real.besselJOrderZero ν (p : ℕ) ^ 2 / β : ℝ) : ℂ)) by
          dsimp [x]; push_cast; rfl]
      exact norm_le_norm_add_of_nonneg (by positivity) (by positivity))
    (fun p q ↦ by
      rw [show y q - x p = -(((Real.besselJOrderZero ν (q : ℕ) ^ 2 / α +
        Real.besselJOrderZero ν (p : ℕ) ^ 2 / β : ℝ) : ℂ)) by dsimp [x, y]; push_cast; ring,
        show y q = -(((Real.besselJOrderZero ν (q : ℕ) ^ 2 / α : ℝ) : ℂ)) by
          dsimp [y]; push_cast; rfl, norm_neg, norm_neg]
      exact norm_le_norm_add_of_nonneg (by positivity) (by positivity))
  have hlhs : dirichletConv (dirichletSeries x (fun _ ↦ 1)) (dirichletSeries y (fun _ ↦ 1)) N =
      (-1 : ℂ) ^ (N + 1) * ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (N - k + 1) *
        (β : ℂ) ^ k * besselZeta ν k * besselZeta ν (N + 1 - k) := by
    rw [dirichletConv_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hx_d := dirichletSeries_signed_bessel_sq_div hν β 1 (Or.inl rfl) (k := k)
    have hy_d := dirichletSeries_signed_bessel_sq_div hν α (-1) (Or.inr rfl) (k := N + 1 - k)
    simp only [one_mul, neg_one_mul] at hx_d hy_d
    change dirichletSeries x (fun _ ↦ 1) k * dirichletSeries y (fun _ ↦ 1) (N + 1 - k) = _
    dsimp only [x, y]
    rw [show (N : ℂ) + 1 - (k : ℂ) = ((N + 1 - k : ℕ) : ℂ) by
        push_cast [Nat.cast_sub (by omega : k ≤ N + 1)]; ring,
      hx_d, hy_d, neg_pow (α : ℂ) (N + 1 - k), show N - k + 1 = N + 1 - k by omega]
    have hsign : (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (N + 1 - k) := by
      rw [← pow_add, show N + 1 + k = (N + 1 - k) + 2 * k by omega, pow_add, pow_mul, neg_one_sq,
        one_pow, mul_one]
    rw [← hsign]; ring
  have hterm1 := dirichletSeries_bessel_zetaGenFun_eval hν hβ
    (Real.sqrt_pos.mpr (div_pos hα hβ)) 1 (Or.inl rfl) hN
    (fun p ↦ zetaGenFun y (fun _ ↦ 1) (x p)) (fun q ↦ zetaGenFun_bessel_y_at_x hν hα hβ q)
  have hterm2 := dirichletSeries_bessel_zetaGenFun_eval hν hα
    (Real.sqrt_pos.mpr (div_pos hβ hα)) (-1) (Or.inr rfl) hN
    (fun q ↦ zetaGenFun x (fun _ ↦ 1) (y q)) (fun q ↦ zetaGenFun_bessel_x_at_y hν hα hβ q)
  simp only [one_mul, neg_one_mul] at hconv hterm1 hterm2
  change _ = dirichletSeries x _ _ + dirichletSeries y _ _ at hconv
  have hterm2' : dirichletSeries y (fun q ↦ zetaGenFun x (fun _ ↦ 1) (y q)) (N + 1) =
      (-(α : ℂ)) ^ (N + 1) * ((ν : ℂ) * besselZeta ν (N + 1) -
        ((Real.sqrt (β / α) : ℂ) / 2) * ∑' q : ℕ+,
          (1 / (Real.besselJOrderZero ν (q : ℕ) : ℂ) ^ (2 * N + 1)) *
            ((Real.besselI (ν - 1) (Real.sqrt (β / α) * Real.besselJOrderZero ν (q : ℕ)) /
              Real.besselI ν (Real.sqrt (β / α) * Real.besselJOrderZero ν (q : ℕ)) : ℝ) :
                ℂ)) := by
    simpa [y, neg_mul] using hterm2
  rw [hlhs, hterm1, hterm2'] at hconv
  have hmul := congrArg ((-1 : ℂ) ^ (N + 1) * ·) hconv
  have hneg_sq : (-1 : ℂ) ^ (N + 1) * (-1 : ℂ) ^ (N + 1) = 1 := by
    rw [← pow_two, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [← mul_assoc, hneg_sq, one_mul, mul_add, ← mul_assoc _ ((β : ℂ) ^ (N + 1)),
    ← mul_assoc _ ((-(α : ℂ)) ^ (N + 1)), ← mul_pow (-1 : ℂ) (β : ℂ) (N + 1),
    show (-1 : ℂ) * (β : ℂ) = -(β : ℂ) by ring,
    show (-1 : ℂ) ^ (N + 1) * (-(α : ℂ)) ^ (N + 1) = (α : ℂ) ^ (N + 1) by
      rw [neg_pow (α : ℂ) (N + 1), ← mul_assoc, hneg_sq, one_mul]] at hmul
  rw [hmul]; ring

/-! ### Specialization at `ν = 1 / 2`: generalized Ramanujan identity -/

private lemma pnat_zeta_eq {p : ℕ} (hp : 1 < p) :
    ∑' n : ℕ+, (1 : ℂ) / (n : ℂ) ^ p = riemannZeta p := by
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ p),
    zeta_eq_tsum_one_div_nat_add_one_cpow (by exact_mod_cast hp : 1 < (p : ℂ).re)]
  exact tsum_congr fun n ↦ by simp [cpow_natCast, Nat.cast_add_one]

/-- Evaluation of `besselZeta (1 / 2)` at `k ≥ 1`: `ζ_{B, 1/2}(k) = ζ(2k) / π^(2k)`. -/
theorem besselZeta_one_half {k : ℕ} (hk : 1 ≤ k) :
    besselZeta (1 / 2) k = riemannZeta (2 * k) / (Real.pi : ℂ) ^ (2 * k) := by
  rw [besselZeta_nat]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hterm :
      (fun n : ℕ+ ↦ (1 : ℂ) / (Real.besselJOrderZero (1 / 2) (n : ℕ) : ℂ) ^ (2 * k)) =
      fun n : ℕ+ ↦ ((Real.pi : ℂ) ^ (2 * k))⁻¹ * ((1 : ℂ) / (n : ℂ) ^ (2 * k)) := by
    ext n
    rw [Real.besselJOrderZero_one_half (n : ℕ), Complex.ofReal_mul, Complex.ofReal_natCast,
      mul_pow]
    field_simp [hpi, Nat.cast_ne_zero.mpr n.ne_zero]
  rw [hterm, tsum_mul_left, pnat_zeta_eq (by omega : 1 < 2 * k), div_eq_inv_mul]
  push_cast; rfl

/-- Modified Bessel ratio at order `1 / 2`: `I_{-1/2}(u) / I_{1/2}(u) = coth u` for `0 < u`. -/
theorem besselI_neg_one_half_div_one_half {u : ℝ} (hu : 0 < u) :
    Real.besselI (-1 / 2) u / Real.besselI (1 / 2) u = Real.coth u := by
  rw [Real.besselI_neg_one_half hu, Real.besselI_one_half hu, Real.coth_def]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 / (Real.pi * u))).ne']

/-- Recovery of the generalized Ramanujan `coth` identity (`bessel_zeta_convolution` at
`ν = 1 / 2`, lines 793-804 of `arXiv:2107.06457`). -/
theorem bessel_zeta_one_half_eq_ramanujan {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (-(β : ℂ)) ^ k * (α : ℂ) ^ (N + 1 - k) * riemannZeta (2 * k) *
        riemannZeta (2 * N + 2 - 2 * k) =
      (((α : ℂ) ^ (N + 1) + (-(β : ℂ)) ^ (N + 1)) / 2) * riemannZeta (2 * N + 2) -
        ((α : ℂ) ^ (N + 1) * (Real.pi : ℂ) / 2) * ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) *
          (Real.sqrt (β / α) : ℂ) * (Real.coth (Real.pi * (n : ℝ) * Real.sqrt (β / α)) : ℂ) -
        ((Real.pi : ℂ) * (-(β : ℂ)) ^ (N + 1) / 2) * ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) *
          (Real.sqrt (α / β) : ℂ) *
          (Real.coth (Real.pi * (n : ℝ) * Real.sqrt (α / β)) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpi_pow : (Real.pi : ℂ) ^ (2 * N + 2) ≠ 0 := pow_ne_zero _ hpi
  have hconv := bessel_zeta_convolution (ν := 1 / 2) (by norm_num) hα hβ hN
  have hlhs :
      (Real.pi : ℂ) ^ (2 * N + 2) * ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (N - k + 1) *
        (β : ℂ) ^ k * besselZeta (1 / 2) k * besselZeta (1 / 2) (N + 1 - k) =
      ∑ k ∈ Finset.Icc 1 N, (-(β : ℂ)) ^ k * (α : ℂ) ^ (N + 1 - k) * riemannZeta (2 * k) *
        riemannZeta (2 * N + 2 - 2 * k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [show (N : ℂ) + 1 - (k : ℂ) = ((N + 1 - k : ℕ) : ℂ) by
        push_cast [Nat.cast_sub (by omega : k ≤ N + 1)]; ring,
      besselZeta_one_half hk.1, besselZeta_one_half (k := N + 1 - k) (by omega),
      neg_pow (β : ℂ) k, show N - k + 1 = N + 1 - k by omega,
      show 2 * ((N + 1 - k : ℕ) : ℂ) = 2 * (N : ℂ) + 2 - 2 * (k : ℂ) by
        push_cast [Nat.cast_sub (by omega : k ≤ N + 1)]; ring]
    have hpow : (Real.pi : ℂ) ^ (2 * k) * (Real.pi : ℂ) ^ (2 * (N + 1 - k)) =
        (Real.pi : ℂ) ^ (2 * N + 2) := by rw [← pow_add]; congr 1; omega
    field_simp [hpi]; rw [← hpow]; ring
  have hsum_eval : ∀ (c : ℂ) {r : ℝ} (hr : 0 < r),
      (Real.pi : ℂ) ^ (2 * N + 2) * (c * (r : ℂ) * ∑' q : ℕ+,
        (1 / (Real.besselJOrderZero (1 / 2) (q : ℕ) : ℂ) ^ (2 * N + 1)) *
          ((Real.besselI (1 / 2 - 1) (r * Real.besselJOrderZero (1 / 2) (q : ℕ)) /
            Real.besselI (1 / 2) (r * Real.besselJOrderZero (1 / 2) (q : ℕ)) : ℝ) : ℂ)) =
      (c * (Real.pi : ℂ)) * ∑' n : ℕ+, (1 / (n : ℂ) ^ (2 * N + 1)) * (r : ℂ) *
        (Real.coth (Real.pi * (n : ℝ) * r) : ℂ) := fun c {r} hr ↦ by
    have hterm : ∀ q : ℕ+,
        (1 / (Real.besselJOrderZero (1 / 2) (q : ℕ) : ℂ) ^ (2 * N + 1)) *
          ((Real.besselI (1 / 2 - 1) (r * Real.besselJOrderZero (1 / 2) (q : ℕ)) /
            Real.besselI (1 / 2) (r * Real.besselJOrderZero (1 / 2) (q : ℕ)) : ℝ) : ℂ) =
        ((Real.pi : ℂ) ^ (2 * N + 1))⁻¹ *
          ((1 / (q : ℂ) ^ (2 * N + 1)) * (Real.coth (Real.pi * (q : ℝ) * r) : ℂ)) := fun q ↦ by
      have hq_pos : 0 < r * ((q : ℝ) * Real.pi) := by positivity
      rw [Real.besselJOrderZero_one_half (q : ℕ), show (1 / 2 - 1 : ℝ) = -1 / 2 by norm_num,
        besselI_neg_one_half_div_one_half hq_pos, Complex.ofReal_mul, Complex.ofReal_natCast,
        mul_pow, show r * ((q : ℝ) * Real.pi) = Real.pi * (q : ℝ) * r by ring]
      field_simp [hpi, Nat.cast_ne_zero.mpr q.ne_zero]
    set S : ℂ := ∑' q : ℕ+, (1 / (q : ℂ) ^ (2 * N + 1)) *
      (Real.coth (Real.pi * (q : ℝ) * r) : ℂ)
    rw [tsum_congr hterm, tsum_mul_left]
    rw [show (Real.pi : ℂ) ^ (2 * N + 2) * (c * (r : ℂ) * (((Real.pi : ℂ) ^ (2 * N + 1))⁻¹ * S)) =
        (c * (Real.pi : ℂ)) * ((r : ℂ) * S) by
      rw [pow_succ (Real.pi : ℂ) (2 * N + 1)]; field_simp [hpi]]
    dsimp only [S]; rw [← tsum_mul_left]; congr 1; exact tsum_congr fun q ↦ by ring
  have hmul := congrArg ((Real.pi : ℂ) ^ (2 * N + 2) * ·) hconv
  rw [hlhs, mul_sub, mul_sub] at hmul
  have hz_n1 : besselZeta (1 / 2) ((N : ℂ) + 1) =
      riemannZeta (2 * N + 2) / (Real.pi : ℂ) ^ (2 * N + 2) := by
    rw [show (N : ℂ) + 1 = ((N + 1 : ℕ) : ℂ) by push_cast; rfl, besselZeta_one_half (by omega)]
    push_cast; ring_nf
  have h1 : (Real.pi : ℂ) ^ (2 * N + 2) * (((1 / 2 : ℝ) : ℂ) * ((α : ℂ) ^ (N + 1) +
      (-(β : ℂ)) ^ (N + 1)) * besselZeta (1 / 2) ((N : ℂ) + 1)) =
      (((α : ℂ) ^ (N + 1) + (-(β : ℂ)) ^ (N + 1)) / 2) * riemannZeta (2 * N + 2) := by
    rw [hz_n1]; push_cast; field_simp [hpi_pow]
  rw [h1, hsum_eval ((α : ℂ) ^ (N + 1) / 2) (Real.sqrt_pos.mpr (div_pos hβ hα)),
    hsum_eval ((-(β : ℂ)) ^ (N + 1) / 2) (Real.sqrt_pos.mpr (div_pos hα hβ))] at hmul
  rw [hmul]; ring

/-! ### Specialization at `ν = 3 / 2` (repaired tangent-root identity) -/

/-- Strict positivity of `j_{3/2, n}` for `n : ℕ+`. -/
theorem besselJOrderZero_three_halves_pos (n : ℕ+) : 0 < Real.besselJOrderZero (3 / 2) (n : ℕ) :=
  Real.besselJOrderZero_pos (by norm_num) n.pos

/-- Every `j_{3/2, n}` (`n : ℕ+`) satisfies `tan x = x`. -/
theorem tan_besselJOrderZero_three_halves (n : ℕ+) :
    Real.tan (Real.besselJOrderZero (3 / 2) (n : ℕ)) = Real.besselJOrderZero (3 / 2) (n : ℕ) := by
  set z : ℝ := Real.besselJOrderZero (3 / 2) (n : ℕ)
  have hz_pos : 0 < z := besselJOrderZero_three_halves_pos n
  have hsp_eq : z = Real.sphericalBesselJZero 1 (n : ℕ) := by
    rw [Real.sphericalBesselJZero_def, show ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 by norm_num]
  have hzero : Real.sphericalBesselJ 1 z = 0 := by
    rw [hsp_eq]; exact Real.sphericalBesselJ_sphericalBesselJZero 1 n.pos
  rw [Real.sphericalBesselJ_one_eq hz_pos.ne'] at hzero
  have hsc : Real.sin z = z * Real.cos z := by
    have hsub := sub_eq_zero.mp hzero; field_simp [hz_pos.ne'] at hsub ⊢; linarith
  have hcos : Real.cos z ≠ 0 := fun hc ↦ by
    have hs0 : Real.sin z = 0 := by rw [hsc, hc, mul_zero]
    have h1 := Real.sin_sq_add_cos_sq z; rw [hs0, hc] at h1; norm_num at h1
  rw [Real.tan_eq_sin_div_cos, hsc, mul_div_cancel_right₀ z hcos]

/-- Characterization of the strictly positive roots of `tan x = x` as `j_{3/2, n}` (`n : ℕ+`). -/
theorem tan_eq_self_iff_besselJOrderZero_three_halves {x : ℝ} (hx : 0 < x) :
    Real.tan x = x ↔ ∃ n : ℕ+, x = Real.besselJOrderZero (3 / 2) (n : ℕ) := by
  refine ⟨fun htan ↦ ?_, fun ⟨n, hn⟩ ↦ hn ▸ tan_besselJOrderZero_three_halves n⟩
  have hcos : Real.cos x ≠ 0 := fun hc ↦ by
    rw [Real.tan_eq_sin_div_cos, hc, div_zero] at htan; exact hx.ne' htan.symm
  have hsc : Real.sin x = x * Real.cos x := (div_eq_iff hcos).mp
    (by rwa [← Real.tan_eq_sin_div_cos])
  have hsp : Real.sphericalBesselJ 1 x = 0 := by
    rw [Real.sphericalBesselJ_one_eq hx.ne', hsc]; field_simp [hx.ne']; ring
  obtain ⟨m, hm, hxm⟩ :=
    (Real.sphericalBesselJ_eq_zero_iff_exists_sphericalBesselJZero 1 hx).mp hsp
  refine ⟨(⟨m, hm⟩ : ℕ+), ?_⟩
  rw [hxm, Real.sphericalBesselJZero_def, show ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 by norm_num]; rfl

/-- Modified Bessel ratio at order `3 / 2`: `I_{1/2}(u) / I_{3/2}(u) = u / (u * coth u - 1)`
for `0 < u`. -/
theorem besselI_one_half_div_three_halves {u : ℝ} (hu : 0 < u) :
    Real.besselI (1 / 2) u / Real.besselI (3 / 2) u = u / (u * Real.coth u - 1) := by
  have hb1 : 0 < Real.besselI (1 / 2) u := Real.besselI_pos (by norm_num) hu
  have hb3 : 0 < Real.besselI (3 / 2) u := Real.besselI_pos (by norm_num) hu
  have hrec := Real.two_mul_self_mul_besselI (1 / 2) u
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    show 2 * (1 / 2 : ℝ) * Real.besselI (1 / 2) u = Real.besselI (1 / 2) u by ring] at hrec
  have hcoth_gt : 1 < u * Real.coth u := by
    rw [← Real.mulCoth_of_ne_zero hu.ne']; exact Real.one_lt_mulCoth_of_ne_zero hu.ne'
  have hrat : Real.besselI (-1 / 2) u = Real.coth u * Real.besselI (1 / 2) u := by
    rw [← besselI_neg_one_half_div_one_half hu, div_mul_cancel₀ _ hb1.ne']
  rw [hrat] at hrec
  field_simp [hb3.ne', (sub_ne_zero.mpr hcoth_gt.ne' : u * Real.coth u - 1 ≠ 0)]
  linarith

/-- Repaired Bessel zeta convolution identity at `ν = 3 / 2` (lines 818-833 of `arXiv:2107.06457`,
restoring the omitted `/ 2` factors on both series and correcting `z_n^{2N+1}` to `z_n^{2N}` in
the second series; written with `(-1)^k` and `+ 3/2`). -/
theorem bessel_zeta_three_halves {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (N - k + 1) * (β : ℂ) ^ k *
        besselZeta (3 / 2) k * besselZeta (3 / 2) (N + 1 - k) =
      (3 / 2 : ℂ) * ((α : ℂ) ^ (N + 1) + (-(β : ℂ)) ^ (N + 1)) * besselZeta (3 / 2) (N + 1) -
        ((α : ℂ) ^ N * (β : ℂ) / 2) * ∑' n : ℕ+,
          (1 / (Real.besselJOrderZero (3 / 2) (n : ℕ) : ℂ) ^ (2 * N)) *
            (1 / ((Real.sqrt (β / α) * Real.besselJOrderZero (3 / 2) (n : ℕ) *
              Real.coth (Real.sqrt (β / α) * Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1 :
                ℝ) : ℂ)) -
        (((-1 : ℂ) ^ (N + 1) * (β : ℂ) ^ N * (α : ℂ)) / 2) * ∑' n : ℕ+,
          (1 / (Real.besselJOrderZero (3 / 2) (n : ℕ) : ℂ) ^ (2 * N)) *
            (1 / ((Real.sqrt (α / β) * Real.besselJOrderZero (3 / 2) (n : ℕ) *
              Real.coth (Real.sqrt (α / β) * Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1 :
                ℝ) : ℂ)) := by
  have hconv := bessel_zeta_convolution (ν := 3 / 2) (by norm_num) hα hβ hN
  have hseries : ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b),
      (Real.sqrt (b / a) : ℂ) * ∑' n : ℕ+,
        (1 / (Real.besselJOrderZero (3 / 2) (n : ℕ) : ℂ) ^ (2 * N + 1)) *
          ((Real.besselI (3 / 2 - 1) (Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ)) /
            Real.besselI (3 / 2) (Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ)) :
              ℝ) : ℂ) =
      ((b / a : ℝ) : ℂ) * ∑' n : ℕ+,
        (1 / (Real.besselJOrderZero (3 / 2) (n : ℕ) : ℂ) ^ (2 * N)) *
          (1 / ((Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ) *
            Real.coth (Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1 : ℝ) :
              ℂ)) := fun {a b} ha hb ↦ by
    have hba : 0 < b / a := div_pos hb ha
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hz_pos : 0 < Real.besselJOrderZero (3 / 2) (n : ℕ) := besselJOrderZero_three_halves_pos n
    have hu_pos : 0 < Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ) :=
      mul_pos (Real.sqrt_pos.mpr hba) hz_pos
    have hgt : 1 < Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ) *
        Real.coth (Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ)) := by
      rw [← Real.mulCoth_of_ne_zero hu_pos.ne']; exact Real.one_lt_mulCoth_of_ne_zero hu_pos.ne'
    have hden_ne : (Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ) *
        Real.coth (Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1 : ℝ) ≠ 0 :=
      sub_ne_zero.mpr hgt.ne'
    rw [show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num, besselI_one_half_div_three_halves hu_pos]
    exact_mod_cast (by
      rw [pow_succ]; field_simp [ha.ne', hb.ne', hz_pos.ne', hden_ne]
      rw [Real.sq_sqrt hba.le]; field_simp [ha.ne'] :
      Real.sqrt (b / a) * (1 / Real.besselJOrderZero (3 / 2) (n : ℕ) ^ (2 * N + 1) *
        (Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ) /
          (Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ) *
            Real.coth (Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1))) =
      b / a * (1 / Real.besselJOrderZero (3 / 2) (n : ℕ) ^ (2 * N) *
        (1 / (Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ) *
          Real.coth (Real.sqrt (b / a) * Real.besselJOrderZero (3 / 2) (n : ℕ)) - 1))))
  rw [mul_assoc ((α : ℂ) ^ (N + 1) / 2), mul_assoc ((-(β : ℂ)) ^ (N + 1) / 2),
    hseries hα hβ, hseries hβ hα] at hconv
  have hc1 : ((α : ℂ) ^ (N + 1) / 2) * ((β / α : ℝ) : ℂ) = (α : ℂ) ^ N * (β : ℂ) / 2 := by
    push_cast; rw [pow_succ' (α : ℂ) N]; field_simp [Complex.ofReal_ne_zero.mpr hα.ne']
  have hc2 : ((-(β : ℂ)) ^ (N + 1) / 2) * ((α / β : ℝ) : ℂ) =
      (-1 : ℂ) ^ (N + 1) * (β : ℂ) ^ N * (α : ℂ) / 2 := by
    push_cast; rw [neg_pow (β : ℂ) (N + 1), pow_succ' (β : ℂ) N]
    field_simp [Complex.ofReal_ne_zero.mpr hβ.ne']
  rw [hconv, ← mul_assoc ((α : ℂ) ^ (N + 1) / 2), hc1,
    ← mul_assoc ((-(β : ℂ)) ^ (N + 1) / 2), hc2]
  push_cast; rfl

/-! ### Specialization at `ν = -1 / 2` (repaired alternating-zeta `tanh` identity) -/

/-- Exact zeros at order `-1 / 2`: `j_{-1/2, n} = (π / 2) * (2n - 1)` for `n : ℕ+`. -/
theorem besselJOrderZero_neg_one_half_eq (n : ℕ+) :
    Real.besselJOrderZero (-1 / 2) (n : ℕ) = (Real.pi / 2) * (2 * (n : ℝ) - 1) := by
  rw [Real.besselJOrderZero_neg_one_half n.pos]; ring

private lemma pnat_odd_zeta_eq {p : ℕ} (hp : 1 < p) :
    ∑' n : ℕ+, (1 : ℂ) / (2 * (n : ℂ) - 1) ^ p =
      (1 - (2 : ℂ) ^ (-(p : ℤ))) * riemannZeta p := by
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ p) :=
    (Complex.ofRealCLM.summable ((Real.summable_nat_pow_inv.mpr hp).comp_injective
      Nat.succ_injective)).congr fun n ↦ by simp [one_div]
  let e : Bool × ℕ ≃ ℕ :=
    { toFun := fun ⟨b, m⟩ ↦ cond b (2 * m + 1) (2 * m)
      invFun := fun n ↦ (decide (n % 2 = 1), n / 2)
      left_inv := fun ⟨b, m⟩ ↦ by cases b <;> apply Prod.ext <;> simp; omega
      right_inv := fun n ↦ by by_cases h : n % 2 = 1 <;> simp [h] <;> omega }
  have hsplit : ∑' n : ℕ+, (1 : ℂ) / (n : ℂ) ^ p =
      (∑' m : ℕ+, (1 : ℂ) / (2 * (m : ℂ) - 1) ^ p) +
        (∑' m : ℕ+, (1 : ℂ) / (2 * (m : ℂ)) ^ p) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ p),
      tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦ (1 : ℂ) / (2 * (m : ℂ) - 1) ^ p),
      tsum_pnat_eq_tsum_succ (f := fun m : ℕ ↦ (1 : ℂ) / (2 * (m : ℂ)) ^ p)]
    have hts := e.tsum_eq (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ) ^ p)
    have hprod := (e.summable_iff.mpr hsum).tsum_prod
    dsimp only [Function.comp_def] at hprod; rw [← hts, hprod, tsum_bool]; congr 1
    · exact tsum_congr fun m ↦ by dsimp [e]; rw [Bool.cond_false]; push_cast; ring_nf
    · exact tsum_congr fun m ↦ by dsimp [e]; rw [Bool.cond_true]; push_cast; ring_nf
  have heven : ∑' m : ℕ+, (1 : ℂ) / (2 * (m : ℂ)) ^ p = (2 : ℂ) ^ (-(p : ℤ)) * riemannZeta p := by
    rw [show (fun m : ℕ+ ↦ (1 : ℂ) / (2 * (m : ℂ)) ^ p) =
      fun m : ℕ+ ↦ (2 : ℂ) ^ (-(p : ℤ)) * ((1 : ℂ) / (m : ℂ) ^ p) from
        funext fun m ↦ by rw [mul_pow, zpow_neg, zpow_natCast]; ring,
      tsum_mul_left, pnat_zeta_eq hp]
  rw [pnat_zeta_eq hp, heven] at hsplit; linear_combination -hsplit

/-- Evaluation of `besselZeta (-1 / 2)` at `k ≥ 1`:
`ζ_{B, -1/2}(k) = ((2^(2k) - 1) / π^(2k)) * ζ(2k)`. -/
theorem besselZeta_neg_one_half {k : ℕ} (hk : 1 ≤ k) :
    besselZeta (-1 / 2) k =
      (((2 : ℂ) ^ (2 * k) - 1) / (Real.pi : ℂ) ^ (2 * k)) * riemannZeta (2 * k) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [besselZeta_nat]
  have hterm :
      (fun n : ℕ+ ↦ (1 : ℂ) / (Real.besselJOrderZero (-1 / 2) (n : ℕ) : ℂ) ^ (2 * k)) =
      fun n : ℕ+ ↦ ((2 : ℂ) / (Real.pi : ℂ)) ^ (2 * k) *
        ((1 : ℂ) / (2 * (n : ℂ) - 1) ^ (2 * k)) := by
    ext n; rw [besselJOrderZero_neg_one_half_eq n]; push_cast
    have h2n : 2 * (n : ℂ) - 1 ≠ 0 := by
      exact_mod_cast (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr n.pos; linarith :
        (0 : ℝ) < 2 * (n : ℝ) - 1).ne'
    rw [mul_pow, div_pow, div_pow]; field_simp [hpi, h2n]
  rw [hterm, tsum_mul_left, pnat_odd_zeta_eq (by omega : 1 < 2 * k), div_pow, zpow_neg,
    zpow_natCast]
  push_cast; field_simp [hpi, pow_ne_zero (2 * k) (by norm_num : (2 : ℂ) ≠ 0)]

/-- Modified Bessel ratio at order `-1 / 2`: `I_{-3/2}(u) / I_{-1/2}(u) = tanh u - 1 / u`
for `0 < u`. -/
theorem besselI_neg_three_halves_div_neg_one_half {u : ℝ} (hu : 0 < u) :
    Real.besselI (-3 / 2) u / Real.besselI (-1 / 2) u = Real.tanh u - 1 / u := by
  have hb_neg : 0 < Real.besselI (-1 / 2) u := Real.besselI_pos (by norm_num) hu
  have hrec := Real.two_mul_self_mul_besselI (-1 / 2) u
  rw [show (-1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    show 2 * (-1 / 2 : ℝ) * Real.besselI (-1 / 2) u = -Real.besselI (-1 / 2) u by ring] at hrec
  have h1 : Real.besselI (1 / 2) u = Real.tanh u * Real.besselI (-1 / 2) u := by
    have hrat : Real.besselI (1 / 2) u / Real.besselI (-1 / 2) u = Real.tanh u := by
      rw [← show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, ← Real.besselIRatio_eq_div (-1 / 2) hu,
        Real.besselIRatio_neg_one_half u]
    rw [← hrat, div_mul_cancel₀ _ hb_neg.ne']
  rw [h1] at hrec
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num] at hb_neg hrec
  rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
  field_simp [hb_neg.ne', hu.ne']; linarith

private lemma summable_pnat_inv_odd_pow {p : ℕ} (hp : 1 < p) :
    Summable (fun q : ℕ+ ↦ (1 : ℝ) / (2 * (q : ℝ) - 1) ^ p) := by
  refine Summable.of_nonneg_of_le (fun q ↦ ?_) (fun q ↦ ?_)
    ((Real.summable_nat_pow_inv.mpr hp).comp_injective PNat.coe_injective)
  · have : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr q.pos
    have : 0 ≤ 2 * (q : ℝ) - 1 := by linarith
    positivity
  · have : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr q.pos
    simpa [one_div] using one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith : (q : ℝ) ≤ 2 * (q : ℝ) - 1) p)

private lemma summable_tanh_div_odd_pow {N : ℕ} (hN : 1 ≤ N) (r : ℝ) :
    Summable (fun q : ℕ+ ↦
      ((Real.tanh ((Real.pi / 2) * r * (2 * (q : ℝ) - 1)) : ℝ) : ℂ) /
        (2 * (q : ℂ) - 1) ^ (2 * N + 1)) := by
  refine Summable.of_norm_bounded (summable_pnat_inv_odd_pow (by omega : 1 < 2 * N + 1))
    fun q ↦ ?_
  have hpos : 0 < 2 * (q : ℝ) - 1 := by
    have : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr q.pos; linarith
  have hsub_eq : (2 * (q : ℂ) - 1) = (((2 * (q : ℝ) - 1 : ℝ) : ℂ)) := by push_cast; rfl
  rw [norm_div, Complex.norm_real, hsub_eq, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hpos, div_le_div_iff_of_pos_right (by positivity)]
  exact (Real.abs_tanh_lt_one _).le

/-- Repaired Bessel zeta convolution identity at `ν = -1 / 2` (lines 835-857 of
`arXiv:2107.06457`, correcting the `j_{-3/2,n}` typo, cancelling the constant
`-(1/2)(α^{N+1}+(-β)^{N+1})(2^{2N+2}-1)ζ(2N+2)` terms identically against the `-1 / u` terms of
`I_{-3/2}(u)/I_{-1/2}(u) = tanh u - 1 / u`, removing the spurious uncancelled
`2^{2N}(α^{N+1}(-β)^{N+1})` term, and removing the doubled `/ 2` factor in front of both `tanh`
series). -/
theorem bessel_zeta_neg_one_half {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {N : ℕ} (hN : 1 ≤ N) :
    ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (N - k + 1) * (β : ℂ) ^ k *
        ((2 : ℂ) ^ (2 * k) - 1) * riemannZeta (2 * k) *
        ((2 : ℂ) ^ (2 * N + 2 - 2 * k) - 1) * riemannZeta (2 * N + 2 - 2 * k) =
      -((α : ℂ) ^ (N + 1) * (Real.pi : ℂ) * (Real.sqrt (β / α) : ℂ) * (2 : ℂ) ^ (2 * N)) *
        ∑' q : ℕ+, ((Real.tanh ((Real.pi / 2) * Real.sqrt (β / α) * (2 * (q : ℝ) - 1)) : ℝ) :
          ℂ) / (2 * (q : ℂ) - 1) ^ (2 * N + 1) -
      ((-(β : ℂ)) ^ (N + 1) * (Real.pi : ℂ) * (Real.sqrt (α / β) : ℂ) * (2 : ℂ) ^ (2 * N)) *
        ∑' q : ℕ+, ((Real.tanh ((Real.pi / 2) * Real.sqrt (α / β) * (2 * (q : ℝ) - 1)) : ℝ) :
          ℂ) / (2 * (q : ℂ) - 1) ^ (2 * N + 1) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpi_pow : (Real.pi : ℂ) ^ (2 * N + 2) ≠ 0 := pow_ne_zero _ hpi
  have hconv := bessel_zeta_convolution (ν := -1 / 2) (by norm_num) hα hβ hN
  have hlhs :
      (Real.pi : ℂ) ^ (2 * N + 2) * ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (N - k + 1) *
        (β : ℂ) ^ k * besselZeta (-1 / 2) k * besselZeta (-1 / 2) (N + 1 - k) =
      ∑ k ∈ Finset.Icc 1 N, (-1 : ℂ) ^ k * (α : ℂ) ^ (N - k + 1) * (β : ℂ) ^ k *
        ((2 : ℂ) ^ (2 * k) - 1) * riemannZeta (2 * k) *
        ((2 : ℂ) ^ (2 * N + 2 - 2 * k) - 1) * riemannZeta (2 * N + 2 - 2 * k) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
    rw [show (N : ℂ) + 1 - (k : ℂ) = ((N + 1 - k : ℕ) : ℂ) by
        push_cast [Nat.cast_sub (by omega : k ≤ N + 1)]; ring,
      besselZeta_neg_one_half hk.1, besselZeta_neg_one_half (k := N + 1 - k) (by omega),
      show 2 * (N + 1 - k) = 2 * N + 2 - 2 * k by omega,
      show 2 * ((N + 1 - k : ℕ) : ℂ) = 2 * (N : ℂ) + 2 - 2 * (k : ℂ) by
        push_cast [Nat.cast_sub (by omega : k ≤ N + 1)]; ring]
    have hpow : (Real.pi : ℂ) ^ (2 * k) * (Real.pi : ℂ) ^ (2 * N + 2 - 2 * k) =
        (Real.pi : ℂ) ^ (2 * N + 2) := by rw [← pow_add]; congr 1; omega
    field_simp [hpi]; rw [← hpow]; ring
  have hseries : ∀ (c : ℂ) {r : ℝ} (hr : 0 < r),
      (Real.pi : ℂ) ^ (2 * N + 2) * ((c / 2) * (r : ℂ) * ∑' q : ℕ+,
        (1 / (Real.besselJOrderZero (-1 / 2) (q : ℕ) : ℂ) ^ (2 * N + 1)) *
          ((Real.besselI (-1 / 2 - 1) (r * Real.besselJOrderZero (-1 / 2) (q : ℕ)) /
            Real.besselI (-1 / 2) (r * Real.besselJOrderZero (-1 / 2) (q : ℕ)) : ℝ) : ℂ)) =
      (c * (Real.pi : ℂ) * (r : ℂ) * (2 : ℂ) ^ (2 * N)) *
        (∑' q : ℕ+, ((Real.tanh ((Real.pi / 2) * r * (2 * (q : ℝ) - 1)) : ℝ) : ℂ) /
          (2 * (q : ℂ) - 1) ^ (2 * N + 1)) -
      (1 / 2 : ℂ) * c * ((2 : ℂ) ^ (2 * N + 2) - 1) * riemannZeta (2 * N + 2) := fun c {r} hr ↦ by
    have hodd2 : Summable (fun q : ℕ+ ↦ (1 : ℂ) / (2 * (q : ℂ) - 1) ^ (2 * N + 2)) :=
      (Complex.ofRealCLM.summable (summable_pnat_inv_odd_pow (by omega : 1 < 2 * N + 2))).congr
        fun q ↦ by simp [one_div]
    have hterm :
        (fun q : ℕ+ ↦ (1 / (Real.besselJOrderZero (-1 / 2) (q : ℕ) : ℂ) ^ (2 * N + 1)) *
          ((Real.besselI (-1 / 2 - 1) (r * Real.besselJOrderZero (-1 / 2) (q : ℕ)) /
            Real.besselI (-1 / 2) (r * Real.besselJOrderZero (-1 / 2) (q : ℕ)) : ℝ) : ℂ)) =
        fun q : ℕ+ ↦
          ((2 : ℂ) ^ (2 * N + 1) / (Real.pi : ℂ) ^ (2 * N + 1)) *
            (((Real.tanh ((Real.pi / 2) * r * (2 * (q : ℝ) - 1)) : ℝ) : ℂ) /
              (2 * (q : ℂ) - 1) ^ (2 * N + 1)) -
          ((2 : ℂ) ^ (2 * N + 2) / ((r : ℂ) * (Real.pi : ℂ) ^ (2 * N + 2))) *
            ((1 : ℂ) / (2 * (q : ℂ) - 1) ^ (2 * N + 2)) := by
      ext q
      have hz_pos : 0 < Real.besselJOrderZero (-1 / 2) (q : ℕ) :=
        Real.besselJOrderZero_pos (by norm_num) q.pos
      have hu_pos : 0 < r * Real.besselJOrderZero (-1 / 2) (q : ℕ) := mul_pos hr hz_pos
      have h2q : 2 * (q : ℂ) - 1 ≠ 0 := by
        exact_mod_cast (by have : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr q.pos; linarith :
          (0 : ℝ) < 2 * (q : ℝ) - 1).ne'
      rw [show (-1 / 2 - 1 : ℝ) = -3 / 2 by norm_num,
        besselI_neg_three_halves_div_neg_one_half hu_pos, besselJOrderZero_neg_one_half_eq q,
        show r * (Real.pi / 2 * (2 * (q : ℝ) - 1)) = Real.pi / 2 * r * (2 * (q : ℝ) - 1) by ring]
      simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_natCast, Complex.ofReal_ofNat]
      rw [show ((Real.pi : ℂ) / 2 * (2 * (q : ℂ) - 1)) ^ (2 * N + 1) =
          (Real.pi : ℂ) ^ (2 * N + 1) / (2 : ℂ) ^ (2 * N + 1) * (2 * (q : ℂ) - 1) ^ (2 * N + 1) by
          rw [mul_pow, div_pow],
        pow_succ (2 : ℂ) (2 * N + 1), pow_succ (Real.pi : ℂ) (2 * N + 1),
        pow_succ (2 * (q : ℂ) - 1) (2 * N + 1)]
      field_simp [hpi, Complex.ofReal_ne_zero.mpr hr.ne', h2q]
    rw [hterm, ((summable_tanh_div_odd_pow hN r).mul_left _).tsum_sub (hodd2.mul_left _),
      tsum_mul_left, tsum_mul_left, pnat_odd_zeta_eq (by omega : 1 < 2 * N + 2),
      show ((2 * N + 2 : ℕ) : ℂ) = 2 * (N : ℂ) + 2 by push_cast; ring, zpow_neg, zpow_natCast,
      pow_succ (Real.pi : ℂ) (2 * N + 1), pow_succ (2 : ℂ) (2 * N)]
    field_simp [hpi, Complex.ofReal_ne_zero.mpr hr.ne',
      pow_ne_zero (2 * N + 2) (by norm_num : (2 : ℂ) ≠ 0)]
  have hmul := congrArg ((Real.pi : ℂ) ^ (2 * N + 2) * ·) hconv
  rw [hlhs, mul_sub, mul_sub] at hmul
  have hz_n1 : besselZeta (-1 / 2) ((N : ℂ) + 1) =
      (((2 : ℂ) ^ (2 * N + 2) - 1) / (Real.pi : ℂ) ^ (2 * N + 2)) * riemannZeta (2 * N + 2) := by
    rw [show (N : ℂ) + 1 = ((N + 1 : ℕ) : ℂ) by push_cast; rfl,
      besselZeta_neg_one_half (k := N + 1) (by omega), show 2 * (N + 1) = 2 * N + 2 by ring]
    push_cast; ring_nf
  have ht1 : (Real.pi : ℂ) ^ (2 * N + 2) * (((-1 / 2 : ℝ) : ℂ) *
      ((α : ℂ) ^ (N + 1) + (-(β : ℂ)) ^ (N + 1)) * besselZeta (-1 / 2) ((N : ℂ) + 1)) =
      -(1 / 2 : ℂ) * ((α : ℂ) ^ (N + 1) + (-(β : ℂ)) ^ (N + 1)) *
        ((2 : ℂ) ^ (2 * N + 2) - 1) * riemannZeta (2 * N + 2) := by
    rw [hz_n1]; push_cast; field_simp [hpi_pow]
  rw [ht1, hseries ((α : ℂ) ^ (N + 1)) (Real.sqrt_pos.mpr (div_pos hβ hα)),
    hseries ((-(β : ℂ)) ^ (N + 1)) (Real.sqrt_pos.mpr (div_pos hα hβ))] at hmul
  rw [hmul]; ring

end Papers.arxiv_2107_06457
