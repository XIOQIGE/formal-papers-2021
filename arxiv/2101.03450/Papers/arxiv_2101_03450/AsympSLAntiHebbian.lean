module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyeok Byeon, Seung-Yeal Ha, Hansol Park,
   "Asymptotic interplay of states and adapted coupling gains in the Lohe hermitian sphere
   model", arXiv:2101.03450 (v1), https://arxiv.org/abs/2101.03450. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2101_03450.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Data.Fin.VecNotation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_03450.BasicProperties
import Papers.arxiv_2101_03450.Existence
import Papers.arxiv_2101_03450.ODETools

/-!
# Asymptotically Stuart–Landau Coupling Gains: Anti-Hebbian Aggregation

Complete aggregation for the Lohe hermitian sphere model in the asymptotically Stuart–Landau
regime (`IsAsympSLSol`) under `antiHebbianLaw`, formalized under standard Lean axioms.

## Main declarations

- `asympSL_kappa_mul_ge_lamTilde`, `abs_lamTilde_le_mul_kappa`: gain-ratio comparison (`L5.1`).
- `hasDerivAt_lyapunovL_asympSL_antiHebbian`: time derivative of `lyapunovL` (`L5.2`).
- `asympSL_antiHebbian_lamTilde_uniform`, `asympSL_antiHebbian_lyapunovL_deriv_le`,
  `asympSL_antiHebbian_lyapunovL_deriv_explicit_le`: uniform `lamTilde` decay and `lyapunovL`
  differential inequality (`L5.3`).
- `asympSL_antiHebbian_lyapunovL_antitone`, `asympSL_antiHebbian_rePair_gt_two_max`: monotonicity
  of `lyapunovL` (`L5.4`) and lower bound on `rePair` (`L5.5`).
- `asympSL_antiHebbian_complete_aggregation`, `exists_asympSL_antiHebbian_witness`: complete
  aggregation and coupling decay (`T3.3`) with an `N = 2, d = 1` global trajectory witness.

## Source correspondence

- `arXiv:2101.03450v1`, `main.tex`: Section 3.2.1 (`T3.3`) and
  Section 5.1 (`L5.1`–`L5.5`, proof of `T3.3`, lines 1566–1947).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_03450

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate InnerProductSpace

variable {N d : ℕ}

/-- Gain-ratio comparison for the asymptotically Stuart–Landau system: if
`lamTilde i j 0 ≤ c * κ i j 0` and `Γtilde u v ≤ c * Γ₀ u v` on the hermitian unit sphere with
`0 ≤ μ`, then `lamTilde i j t ≤ c * κ i j t` for all `t ≥ 0` (without requiring `0 < c`). -/
theorem asympSL_kappa_mul_ge_lamTilde {γ μ c : ℝ}
    {Γ₀ Γtilde : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsAsympSLSol γ μ Γ₀ Γtilde z κ lamTilde) (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hμ : 0 ≤ μ) (hinit : ∀ i j : Fin N, lamTilde i j 0 ≤ c * κ i j 0)
    (hΓ : ∀ u v : EuclideanSpace ℂ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 → Γtilde u v ≤ c * Γ₀ u v) :
    ∀ t ≥ 0, ∀ i j : Fin N, lamTilde i j t ≤ c * κ i j t := by
  have hnorm := norm_eq_one_of_isAsympSLSol hsol hz0
  rw [isAsympSLSol_iff] at hsol; obtain ⟨_, hκ_cont, hlam_cont, _, hκ_deriv, hlam_deriv⟩ := hsol
  intro t ht i j
  have hlow := linear_ode_lower_exp (y := fun s ↦ c * κ i j s - lamTilde i j s)
    (y' := fun s ↦ c * (-γ * κ i j s + μ * Γ₀ (z i s) (z j s)) -
      (-γ * lamTilde i j s + μ * Γtilde (z i s) (z j s))) (γ := γ)
    (((continuousOn_const.mul (hκ_cont i j))).sub (hlam_cont i j))
    (fun s hs ↦ ((hκ_deriv i j s hs).const_mul c).sub (hlam_deriv i j s hs))
    (fun s hs ↦ by
      linarith [mul_nonneg hμ (sub_nonneg.mpr (hΓ _ _ (hnorm i s hs.le) (hnorm j s hs.le)))]) t ht
  linarith [mul_nonneg (sub_nonneg.mpr (hinit i j)) (Real.exp_pos (-γ * t)).le]

/-- Absolute-value gain-ratio bound for `Γtilde = 0`: if `Γ₀ ≥ 0` on the unit sphere,
`0 ≤ μ`, `0 ≤ c`, and `|lamTilde i j 0| ≤ c * κ i j 0`, then `|lamTilde i j t| ≤ c * κ i j t`
for all `t ≥ 0`. -/
theorem abs_lamTilde_le_mul_kappa {γ μ c : ℝ}
    {Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsAsympSLSol γ μ Γ₀ (fun _ _ ↦ 0) z κ lamTilde) (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hμ : 0 ≤ μ) (hc : 0 ≤ c)
    (hΓ₀ : ∀ u v : EuclideanSpace ℂ (Fin (d + 1)), ‖u‖ = 1 → ‖v‖ = 1 → 0 ≤ Γ₀ u v)
    (hinit : ∀ i j : Fin N, |lamTilde i j 0| ≤ c * κ i j 0) :
    ∀ t ≥ 0, ∀ i j : Fin N, |lamTilde i j t| ≤ c * κ i j t := by
  have hnorm := norm_eq_one_of_isAsympSLSol hsol hz0
  rw [isAsympSLSol_iff] at hsol; obtain ⟨_, hκ_cont, hlam_cont, _, hκ_deriv, hlam_deriv⟩ := hsol
  intro t ht i j
  have hlam_eq := linear_ode_eq_exp (γ := γ) (hlam_cont i j)
    (fun s hs ↦ (hlam_deriv i j s hs).congr_deriv (by ring)) t ht
  have hκ_low := linear_ode_lower_exp (γ := γ) (hκ_cont i j) (fun s hs ↦ hκ_deriv i j s hs)
    (fun s hs ↦ by linarith [mul_nonneg hμ (hΓ₀ _ _ (hnorm i s hs.le) (hnorm j s hs.le))]) t ht
  rw [hlam_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (hinit i j) (Real.exp_pos _).le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hκ_low hc)

private lemma continuousOn_finset_sum_real {ι : Type*} {S : Set ℝ} (s : Finset ι)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s has ih =>
    rw [show (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t from
      funext fun _ ↦ Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r ↦ ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | insert a s has ih =>
    rw [show (fun r ↦ ∑ i ∈ insert a s, f i r) = fun r ↦ f a r + ∑ i ∈ s, f i r from
      funext fun _ ↦ Finset.sum_insert has, Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_antiHebbianLaw_comp {u v : ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {S : Set ℝ} (hu : ContinuousOn u S) (hv : ContinuousOn v S) :
    ContinuousOn (fun t ↦ antiHebbianLaw (u t) (v t)) S := by
  rw [show (fun t ↦ antiHebbianLaw (u t) (v t)) = fun t ↦ ‖u t - v t‖ ^ 2 from
    funext fun t ↦ antiHebbianLaw_apply (u t) (v t)]
  exact ((hu.sub hv).norm).pow 2

private lemma continuousOn_rePair_comp {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {S : Set ℝ} (hz : ∀ j, ContinuousOn (z j) S) (i j : Fin N) :
    ContinuousOn (fun t ↦ rePair (fun l ↦ z l t) i j) S := by
  rw [show (fun t ↦ rePair (fun l ↦ z l t) i j) = fun t ↦ (inner ℂ (z i t) (z j t)).re from
    funext fun t ↦ rePair_apply (fun l ↦ z l t) i j]
  exact Complex.continuous_re.comp_continuousOn ((hz i).inner (hz j))

private lemma continuousOn_lyapunovL {μ : ℝ} {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ} {S : Set ℝ}
    (hz : ∀ j, ContinuousOn (z j) S) (hκ : ∀ i j, ContinuousOn (κ i j) S) (i j : Fin N) :
    ContinuousOn (fun t ↦ lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j) S := by
  rw [show (fun t ↦ lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j) =
      fun t ↦ ‖z i t - z j t‖ ^ 2 / 2 + (4 * μ * (N : ℝ))⁻¹ * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2
    from funext fun t ↦ lyapunovL_def μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j]
  exact ((((hz i).sub (hz j)).norm.pow 2).div_const 2).add (continuousOn_const.mul
    (continuousOn_finset_sum_real Finset.univ fun k _ ↦ ((hκ i k).sub (hκ j k)).pow 2))

private noncomputable def lyapunovLDerivRHS (γ μ : ℝ) (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lamTilde : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  -((1 - rePair z i j) / (N : ℝ)) * ∑ k : Fin N, (κ i k * rePair z i k + κ j k * rePair z j k) -
    (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k - κ j k) ^ 2 -
    (2 * imPair z i j / (N : ℝ)) *
      ∑ k : Fin N, (lamTilde i k * imPair z i k - lamTilde j k * imPair z j k)

/-- Time derivative of `lyapunovL` along unit-sphere solutions of the anti-Hebbian
asymptotically Stuart–Landau system. -/
theorem hasDerivAt_lyapunovL_asympSL_antiHebbian [NeZero N] {γ μ : ℝ}
    {Γtilde : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsAsympSLSol γ μ antiHebbianLaw Γtilde z κ lamTilde) (hμ : μ ≠ 0)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1) (i j : Fin N) {t : ℝ} (ht : t > 0) :
    HasDerivAt (fun s ↦ lyapunovL μ (fun l ↦ z l s) (fun a b ↦ κ a b s) i j)
      (-((1 - rePair (fun l ↦ z l t) i j) / (N : ℝ)) *
          ∑ k : Fin N, (κ i k t * rePair (fun l ↦ z l t) i k +
            κ j k t * rePair (fun l ↦ z l t) j k) -
        (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2 -
        (2 * imPair (fun l ↦ z l t) i j / (N : ℝ)) *
          ∑ k : Fin N, (lamTilde i k t * imPair (fun l ↦ z l t) i k -
            lamTilde j k t * imPair (fun l ↦ z l t) j k)) t := by
  have hnorm := norm_eq_one_of_isAsympSLSol hsol hz0
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hR_deriv := hasDerivAt_rePair_asympSL hsol i j ht
  have hsol' := hsol; rw [isAsympSLSol_iff] at hsol'; obtain ⟨_, _, _, _, hκ_deriv, _⟩ := hsol'
  let zt : Fin N → EuclideanSpace ℂ (Fin (d + 1)) := fun l ↦ z l t
  have hev : (fun s ↦ 1 - rePair (fun l ↦ z l s) i j +
        (4 * μ * (N : ℝ))⁻¹ * ∑ k : Fin N, (κ i k s - κ j k s) ^ 2) =ᶠ[𝓝 t]
      (fun s ↦ lyapunovL μ (fun l ↦ z l s) (fun a b ↦ κ a b s) i j) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using
      (lyapunovL_eq_rePair (μ := μ) (z := fun l ↦ z l s) (κ := fun a b ↦ κ a b s)
        (hnorm i s hs.le) (hnorm j s hs.le)).symm
  have hκ_sum_deriv : HasDerivAt (fun s ↦ ∑ k : Fin N, (κ i k s - κ j k s) ^ 2)
      (∑ k : Fin N, 2 * (κ i k t - κ j k t) * ((-γ * κ i k t + μ * antiHebbianLaw (z i t) (z k t)) -
        (-γ * κ j k t + μ * antiHebbianLaw (z j t) (z k t)))) t :=
    hasDerivAt_finset_sum_real Finset.univ fun k _ ↦ by
      convert ((hκ_deriv i k t ht).sub (hκ_deriv j k t ht)).pow 2 using 1
      dsimp only [Pi.sub_apply]; ring
  convert ((hR_deriv.const_sub 1).add
    (hκ_sum_deriv.const_mul (4 * μ * (N : ℝ))⁻¹)).congr_of_eventuallyEq hev.symm using 1
  have hΓ_eq : ∀ a k : Fin N, antiHebbianLaw (z a t) (z k t) = 2 * (1 - rePair zt a k) :=
    fun a k ↦ antiHebbianLaw_eq_rePair (z := zt) (hnorm a t ht.le) (hnorm k t ht.le)
  have hκ_expand : (4 * μ * (N : ℝ))⁻¹ * ∑ k : Fin N, 2 * (κ i k t - κ j k t) *
        ((-γ * κ i k t + μ * antiHebbianLaw (z i t) (z k t)) -
          (-γ * κ j k t + μ * antiHebbianLaw (z j t) (z k t))) =
      -(γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2 -
        (N : ℝ)⁻¹ * ∑ k : Fin N, (κ i k t - κ j k t) * (rePair zt i k - rePair zt j k) := by
    have hsum : ∑ k : Fin N, 2 * (κ i k t - κ j k t) *
          ((-γ * κ i k t + μ * antiHebbianLaw (z i t) (z k t)) -
            (-γ * κ j k t + μ * antiHebbianLaw (z j t) (z k t))) =
        (-2 * γ) * (∑ k : Fin N, (κ i k t - κ j k t) ^ 2) +
          (-4 * μ) * ∑ k : Fin N, (κ i k t - κ j k t) * (rePair zt i k - rePair zt j k) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hΓ_eq i k, hΓ_eq j k]; ring
    rw [hsum, mul_add, ← mul_assoc, show (4 * μ * (N : ℝ))⁻¹ * (-2 * γ) =
        -(γ / (2 * μ * (N : ℝ))) by field_simp; ring,
      ← mul_assoc, show (4 * μ * (N : ℝ))⁻¹ * (-4 * μ) = -(N : ℝ)⁻¹ by field_simp]
    ring
  rw [hκ_expand]
  let S₁ : ℝ := ∑ k : Fin N, (κ j k t * (rePair zt i k - rePair zt j k * rePair zt i j) +
    κ i k t * (rePair zt j k - rePair zt i k * rePair zt i j))
  let S₂ : ℝ := ∑ k : Fin N, (κ i k t - κ j k t) * (rePair zt i k - rePair zt j k)
  have hsum_eq : S₁ + S₂ = (1 - rePair zt i j) *
      ∑ k : Fin N, (κ i k t * rePair zt i k + κ j k t * rePair zt j k) := by
    dsimp only [S₁, S₂]; rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcomb : -((N : ℝ)⁻¹ * S₁) - (N : ℝ)⁻¹ * S₂ = -((1 - rePair zt i j) / (N : ℝ)) *
      ∑ k : Fin N, (κ i k t * rePair zt i k + κ j k t * rePair zt j k) := by
    rw [show -((N : ℝ)⁻¹ * S₁) - (N : ℝ)⁻¹ * S₂ = -(N : ℝ)⁻¹ * (S₁ + S₂) by ring, hsum_eq]; ring
  dsimp only [S₁, S₂, zt] at hcomb; rw [show 2 * imPair zt i j / (N : ℝ) =
    2 * (N : ℝ)⁻¹ * imPair zt i j by ring]; linarith

/-- Uniform coupling profile when `Γtilde = 0` and `lamTilde i j 0 = lamTilde0`: there is a single
profile `lamFn t = lamTilde0 * exp (-γ t)` equal to `lamTilde i j t` for all `t ≥ 0`. -/
theorem asympSL_antiHebbian_lamTilde_uniform {γ μ lamTilde0 : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsAsympSLSol γ μ antiHebbianLaw (fun _ _ ↦ 0) z κ lamTilde)
    (hlam0 : ∀ i j : Fin N, lamTilde i j 0 = lamTilde0) :
    ∃ lamFn : ℝ → ℝ, (∀ t ≥ 0, lamFn t = lamTilde0 * Real.exp (-γ * t)) ∧
      (∀ i j : Fin N, ∀ t ≥ 0, lamTilde i j t = lamFn t) := by
  rw [isAsympSLSol_iff] at hsol; obtain ⟨_, _, hlam_cont, _, _, hlam_deriv⟩ := hsol
  refine ⟨fun t ↦ lamTilde0 * Real.exp (-γ * t), fun _ _ ↦ rfl, fun i j t ht ↦ ?_⟩
  have hode := linear_ode_eq_exp (γ := γ) (hlam_cont i j)
    (fun s hs ↦ (hlam_deriv i j s hs).congr_deriv (by ring)) t ht
  rwa [hlam0 i j] at hode

/-- Explicit differential inequality for `lyapunovL`: under `Γtilde = 0` and uniform initial
`lamTilde0`, the explicit derivative expression from `hasDerivAt_lyapunovL_asympSL_antiHebbian`
satisfies the reduced upper bound for all `t ≥ 0`. -/
theorem asympSL_antiHebbian_lyapunovL_deriv_explicit_le [NeZero N] {γ μ lamTilde0 : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsAsympSLSol γ μ antiHebbianLaw (fun _ _ ↦ 0) z κ lamTilde)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1) (hlam0 : ∀ i j : Fin N, lamTilde i j 0 = lamTilde0)
    (i j : Fin N) {t : ℝ} (ht : t ≥ 0) :
    (-((1 - rePair (fun l ↦ z l t) i j) / (N : ℝ)) *
        ∑ k : Fin N, (κ i k t * rePair (fun l ↦ z l t) i k +
          κ j k t * rePair (fun l ↦ z l t) j k) -
      (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2 -
      (2 * imPair (fun l ↦ z l t) i j / (N : ℝ)) *
        ∑ k : Fin N, (lamTilde i k t * imPair (fun l ↦ z l t) i k -
          lamTilde j k t * imPair (fun l ↦ z l t) j k)) ≤
      -((1 - rePair (fun l ↦ z l t) i j) / (N : ℝ)) *
          ∑ k : Fin N, (κ i k t * rePair (fun l ↦ z l t) i k +
            κ j k t * rePair (fun l ↦ z l t) j k - 4 * |lamTilde0 * Real.exp (-γ * t)|) -
        (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2 := by
  have hnorm := norm_eq_one_of_isAsympSLSol hsol hz0
  obtain ⟨lamFn, hlamFn_def, hlam_eq⟩ := asympSL_antiHebbian_lamTilde_uniform hsol hlam0
  let zt : Fin N → EuclideanSpace ℂ (Fin (d + 1)) := fun l ↦ z l t
  set lam_t : ℝ := lamTilde0 * Real.exp (-γ * t)
  have hlam_val : ∀ a b : Fin N, lamTilde a b t = lam_t := fun a b ↦
    (hlam_eq a b t ht).trans (hlamFn_def t ht)
  have hI_ij := abs_imPair_le_sqrt (z := zt) (hnorm i t ht) (hnorm j t ht)
  have hterm_le : ∀ k : Fin N,
      |2 * imPair zt i j * (lamTilde i k t * imPair zt i k - lamTilde j k t * imPair zt j k)| ≤
        (1 - rePair zt i j) * (4 * |lam_t|) := fun k ↦ by
    rw [hlam_val i k, hlam_val j k, ← mul_sub]
    have hprod : |imPair zt i j| * |imPair zt i k - imPair zt j k| ≤ 2 * (1 - rePair zt i j) :=
      (mul_le_mul hI_ij (abs_imPair_sub_le_sqrt (z := zt) (hnorm i t ht) (hnorm j t ht)
        (hnorm k t ht)) (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt (by
          linarith [rePair_le_one (z := zt) (hnorm i t ht) (hnorm j t ht)]))
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ 2 * |lam_t|)]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let S_lam : ℝ := ∑ k : Fin N, (lamTilde i k t * imPair zt i k - lamTilde j k t * imPair zt j k)
  have hrot_le : -(2 * imPair zt i j / (N : ℝ)) * S_lam ≤
      ((1 - rePair zt i j) / (N : ℝ)) * ∑ _k : Fin N, (4 * |lam_t|) := by
    calc -(2 * imPair zt i j / (N : ℝ)) * S_lam ≤ |-(2 * imPair zt i j / (N : ℝ)) * S_lam| :=
          le_abs_self _
      _ = (N : ℝ)⁻¹ * |∑ k : Fin N, 2 * imPair zt i j *
            (lamTilde i k t * imPair zt i k - lamTilde j k t * imPair zt j k)| := by
          rw [show -(2 * imPair zt i j / (N : ℝ)) * S_lam =
              -((N : ℝ)⁻¹ * (2 * imPair zt i j * S_lam)) by ring,
            abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hN_pos), Finset.mul_sum]
      _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, ((1 - rePair zt i j) * (4 * |lam_t|)) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ hterm_le k)) (inv_pos.mpr hN_pos).le
      _ = ((1 - rePair zt i j) / (N : ℝ)) * ∑ _k : Fin N, (4 * |lam_t|) := by
          rw [← Finset.mul_sum]; ring
  have hmerge : -((1 - rePair zt i j) / (N : ℝ)) *
        ∑ k : Fin N, (κ i k t * rePair zt i k + κ j k t * rePair zt j k) +
      ((1 - rePair zt i j) / (N : ℝ)) * ∑ _k : Fin N, (4 * |lam_t|) =
      -((1 - rePair zt i j) / (N : ℝ)) *
        ∑ k : Fin N, (κ i k t * rePair zt i k + κ j k t * rePair zt j k - 4 * |lam_t|) := by
    rw [Finset.sum_sub_distrib]; ring
  dsimp only [S_lam, zt] at hrot_le hmerge; linarith

/-- Differential inequality for `lyapunovL`: along unit-sphere solutions of the anti-Hebbian
`IsAsympSLSol` system with `Γtilde = 0` and uniform initial `lamTilde0`, `lyapunovL` is
differentiable on `(0, ∞)` with derivative bounded above by the perturbed anti-Hebbian
dissipation expression in `rePair`, `κ`, and `|lamTilde0 * exp (-γ * t)|`. -/
theorem asympSL_antiHebbian_lyapunovL_deriv_le [NeZero N] {γ μ lamTilde0 : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hμ : μ ≠ 0) (hsol : IsAsympSLSol γ μ antiHebbianLaw (fun _ _ ↦ 0) z κ lamTilde)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1) (hlam0 : ∀ i j : Fin N, lamTilde i j 0 = lamTilde0) :
    ∃ L' : Fin N → Fin N → ℝ → ℝ, ∀ i j : Fin N, ∀ t > 0,
      HasDerivAt (fun s ↦ lyapunovL μ (fun l ↦ z l s) (fun a b ↦ κ a b s) i j) (L' i j t) t ∧
      L' i j t ≤
        -((1 - rePair (fun l ↦ z l t) i j) / (N : ℝ)) *
          ∑ k : Fin N, (κ i k t * rePair (fun l ↦ z l t) i k +
            κ j k t * rePair (fun l ↦ z l t) j k - 4 * |lamTilde0 * Real.exp (-γ * t)|) -
        (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2 :=
  ⟨fun i j t ↦ lyapunovLDerivRHS γ μ (fun l ↦ z l t) (fun a b ↦ κ a b t)
      (fun a b ↦ lamTilde a b t) i j, fun i j _ ht ↦
    ⟨hasDerivAt_lyapunovL_asympSL_antiHebbian hsol hμ hz0 i j ht,
      asympSL_antiHebbian_lyapunovL_deriv_explicit_le hsol hz0 hlam0 i j ht.le⟩⟩

private noncomputable abbrev maxTwoLamDivKappa [NeZero N] (lam0 : ℝ) (κ0 : Fin N → Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ 2 * |lam0| / κ0 p.1 p.2

private noncomputable abbrev maxLyapunovL [NeZero N] (μ : ℝ)
    (z0 : Fin N → EuclideanSpace ℂ (Fin (d + 1))) (κ0 : Fin N → Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ lyapunovL μ z0 κ0 p.1 p.2

private lemma le_maxLyapunovL [NeZero N] (μ : ℝ) (z0 : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ0 : Fin N → Fin N → ℝ) (i j : Fin N) : lyapunovL μ z0 κ0 i j ≤ maxLyapunovL μ z0 κ0 :=
  Finset.le_sup' (f := fun p : Fin N × Fin N ↦ lyapunovL μ z0 κ0 p.1 p.2) (Finset.mem_univ (i, j))

private lemma isClosed_Icc_exists_le {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ} {b C : ℝ}
    (hf : ∀ p, ContinuousOn (f p) (Icc 0 b)) :
    IsClosed {t ∈ Icc 0 b | ∃ p : ι, f p t ≤ C} := by
  rw [show {t ∈ Icc 0 b | ∃ p : ι, f p t ≤ C} = ⋃ p : ι, (Icc 0 b ∩ {t | f p t ≤ C}) by
    ext t; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_and_left]]
  exact isClosed_iUnion_of_finite fun p ↦
    (hf p).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

private lemma inv_nat_mul_sum_const_anti [NeZero N] (c : ℝ) :
    (N : ℝ)⁻¹ * ∑ _k : Fin N, c = c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]

private lemma sup_two_mul_eq_two_mul_sup [NeZero N] (lamTilde0 : ℝ) (κ0 : Fin N → Fin N → ℝ) :
    maxTwoLamDivKappa lamTilde0 κ0 = 2 * (Finset.univ.sup' Finset.univ_nonempty
      fun p : Fin N × Fin N ↦ |lamTilde0| / κ0 p.1 p.2) := by
  refine le_antisymm (Finset.sup'_le_iff _ _ |>.mpr fun p hp ↦ ?_) ?_
  · have hle := Finset.le_sup' (f := fun q : Fin N × Fin N ↦ |lamTilde0| / κ0 q.1 q.2) hp
    linarith [show 2 * |lamTilde0| / κ0 p.1 p.2 = 2 * (|lamTilde0| / κ0 p.1 p.2) by ring]
  · obtain ⟨p, hp, hp_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun q : Fin N × Fin N ↦ |lamTilde0| / κ0 q.1 q.2)
    rw [hp_eq]
    have hle := Finset.le_sup' (f := fun q : Fin N × Fin N ↦ 2 * |lamTilde0| / κ0 q.1 q.2) hp
    linarith [show 2 * |lamTilde0| / κ0 p.1 p.2 = 2 * (|lamTilde0| / κ0 p.1 p.2) by ring]

private lemma asympSL_antiHebbian_bootstrap [NeZero N] {γ μ lamTilde0 : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 < μ)
    (hsol : IsAsympSLSol γ μ antiHebbianLaw (fun _ _ ↦ 0) z κ lamTilde)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1) (hκ0 : ∀ i j : Fin N, 0 < κ i j 0)
    (hlam0 : ∀ i j : Fin N, lamTilde i j 0 = lamTilde0)
    (hinit : maxTwoLamDivKappa lamTilde0 (fun a b ↦ κ a b 0) +
      maxLyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) < 1) :
    let c2 := maxTwoLamDivKappa lamTilde0 (fun a b ↦ κ a b 0)
    (∀ i j : Fin N, ∀ t > 0,
      lyapunovLDerivRHS γ μ (fun l ↦ z l t) (fun a b ↦ κ a b t) (fun a b ↦ lamTilde a b t) i j ≤
        -((1 - rePair (fun l ↦ z l t) i j) / (N : ℝ)) * ∑ k : Fin N,
          (κ i k t * (rePair (fun l ↦ z l t) i k - c2) +
            κ j k t * (rePair (fun l ↦ z l t) j k - c2)) -
        (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2) ∧
    (∀ t ≥ 0, ∀ i j : Fin N, c2 < rePair (fun l ↦ z l t) i j) ∧
    (∀ i j : Fin N,
      AntitoneOn (fun t ↦ lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j) (Ici 0)) := by
  have hnorm := norm_eq_one_of_isAsympSLSol hsol hz0
  have hκ_pos := kappa_pos_of_isAsympSLSol hsol hz0 hμ.le (fun u v _ _ ↦ antiHebbianLaw_nonneg u v)
    hκ0
  have hsol' := hsol; rw [isAsympSLSol_iff] at hsol'; obtain ⟨hz_cont, hκ_cont, _, _, _, _⟩ := hsol'
  set c : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
    |lamTilde0| / κ p.1 p.2 0
  set c2 : ℝ := maxTwoLamDivKappa lamTilde0 (fun a b ↦ κ a b 0)
  have hc2_eq : c2 = 2 * c := sup_two_mul_eq_two_mul_sup lamTilde0 (fun a b ↦ κ a b 0)
  have hc_nn : 0 ≤ c := le_trans (div_nonneg (abs_nonneg _) (hκ0 0 0).le)
    (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ |lamTilde0| / κ p.1 p.2 0)
      (Finset.mem_univ (0, 0)))
  have habs_lam_le := abs_lamTilde_le_mul_kappa hsol hz0 hμ.le hc_nn
    (fun u v _ _ ↦ antiHebbianLaw_nonneg u v) fun i j ↦ by
      rw [hlam0 i j]
      have hm := mul_le_mul_of_nonneg_right (Finset.le_sup'
        (f := fun p : Fin N × Fin N ↦ |lamTilde0| / κ p.1 p.2 0) (Finset.mem_univ (i, j)))
        (hκ0 i j).le
      rwa [div_mul_cancel₀ _ (hκ0 i j).ne'] at hm
  obtain ⟨lamFn, hlamFn_def, hlam_eq⟩ := asympSL_antiHebbian_lamTilde_uniform hsol hlam0
  have h1_div_nn : ∀ {s : ℝ} (hs : 0 ≤ s) (i j : Fin N),
      0 ≤ (1 - rePair (fun l ↦ z l s) i j) / (N : ℝ) := fun {s} hs i j ↦ div_nonneg
    (sub_nonneg.mpr (rePair_le_one (z := fun l ↦ z l s) (hnorm i s hs) (hnorm j s hs)))
    (Nat.cast_nonneg N)
  have hred_ineq : ∀ i j : Fin N, ∀ t > 0,
      lyapunovLDerivRHS γ μ (fun l ↦ z l t) (fun a b ↦ κ a b t) (fun a b ↦ lamTilde a b t) i j ≤
        -((1 - rePair (fun l ↦ z l t) i j) / (N : ℝ)) * ∑ k : Fin N,
          (κ i k t * (rePair (fun l ↦ z l t) i k - c2) +
            κ j k t * (rePair (fun l ↦ z l t) j k - c2)) -
        (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2 := fun i j t ht ↦ by
    have hbase := asympSL_antiHebbian_lyapunovL_deriv_explicit_le hsol hz0 hlam0 i j ht.le
    have hsum_ge : ∑ k : Fin N, (κ i k t * (rePair (fun l ↦ z l t) i k - c2) +
          κ j k t * (rePair (fun l ↦ z l t) j k - c2)) ≤
        ∑ k : Fin N, (κ i k t * rePair (fun l ↦ z l t) i k +
          κ j k t * rePair (fun l ↦ z l t) j k - 4 * |lamTilde0 * Real.exp (-γ * t)|) :=
      Finset.sum_le_sum fun k _ ↦ by
        have hik := (hlam_eq i k t ht.le).trans (hlamFn_def t ht.le) ▸ habs_lam_le t ht.le i k
        have hjk := (hlam_eq j k t ht.le).trans (hlamFn_def t ht.le) ▸ habs_lam_le t ht.le j k
        rw [hc2_eq]; linarith
    dsimp only [lyapunovLDerivRHS]
    linarith [mul_le_mul_of_nonneg_left hsum_ge (h1_div_nn ht.le i j)]
  have hderiv_nonpos_of : ∀ {s : ℝ} (hs : 0 < s),
      (∀ a b : Fin N, c2 ≤ rePair (fun l ↦ z l s) a b) → ∀ i j : Fin N,
        lyapunovLDerivRHS γ μ (fun l ↦ z l s) (fun a b ↦ κ a b s) (fun a b ↦ lamTilde a b s) i j ≤
          0 := fun {s} hs hge i j ↦ by
    have hsum_nn : 0 ≤ ∑ k : Fin N, (κ i k s * (rePair (fun l ↦ z l s) i k - c2) +
        κ j k s * (rePair (fun l ↦ z l s) j k - c2)) := Finset.sum_nonneg fun k _ ↦ add_nonneg
      (mul_nonneg (hκ_pos i k s hs.le).le (sub_nonneg.mpr (hge i k)))
      (mul_nonneg (hκ_pos j k s hs.le).le (sub_nonneg.mpr (hge j k)))
    have hsq_nn : 0 ≤ (γ / (2 * μ * (N : ℝ))) * ∑ k : Fin N, (κ i k s - κ j k s) ^ 2 :=
      mul_nonneg (div_nonneg hγ (by positivity)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith [hred_ineq i j s hs, mul_nonneg (h1_div_nn hs.le i j) hsum_nn]
  have hR_gt : ∀ t ≥ 0, ∀ i j : Fin N, c2 < rePair (fun l ↦ z l t) i j := by
    by_contra hnot; push Not at hnot; obtain ⟨t₀, ht₀, i₀, j₀, hij₀⟩ := hnot
    let S : Set ℝ := {t ∈ Icc 0 t₀ | ∃ p : Fin N × Fin N, rePair (fun l ↦ z l t) p.1 p.2 ≤ c2}
    have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
    have hS_closed : IsClosed S := isClosed_Icc_exists_le fun p ↦
      (continuousOn_rePair_comp hz_cont p.1 p.2).mono Icc_subset_Ici_self
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨t₀, right_mem_Icc.mpr ht₀, (i₀, j₀), hij₀⟩ hS_bdd
    have h0_not : (0 : ℝ) ∉ S := fun ⟨_, ⟨i, j⟩, hij⟩ ↦ by
      linarith [one_sub_rePair_le_lyapunovL hμ (z := fun l ↦ z l 0) (κ := fun a b ↦ κ a b 0)
        (hz0 i) (hz0 j), le_maxLyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) i j]
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 (fun h ↦ h0_not (h ▸ ht₁_mem))
    have hbefore : ∀ s ∈ Ioo 0 t₁, ∀ a b : Fin N, c2 ≤ rePair (fun l ↦ z l s) a b := by
      intro s hs a b; by_contra hlt; push Not at hlt
      linarith [csInf_le hS_bdd ⟨⟨hs.1.le, le_trans hs.2.le ht₁_mem.1.2⟩, (a, b), hlt.le⟩, hs.2]
    obtain ⟨⟨i, j⟩, hij_le⟩ := ht₁_mem.2
    have hL_le := antitoneOn_Icc_of_hasDerivAt_nonpos
      ((continuousOn_lyapunovL hz_cont hκ_cont i j).mono Icc_subset_Ici_self)
      (fun s hs ↦ hasDerivAt_lyapunovL_asympSL_antiHebbian hsol hμ.ne' hz0 i j hs.1)
      (fun s hs ↦ hderiv_nonpos_of hs.1 (hbefore s hs) i j)
      (left_mem_Icc.mpr ht₁_pos.le) (right_mem_Icc.mpr ht₁_pos.le) ht₁_pos.le
    linarith [one_sub_rePair_le_lyapunovL hμ (z := fun l ↦ z l t₁) (κ := fun a b ↦ κ a b t₁)
      (hnorm i t₁ ht₁_pos.le) (hnorm j t₁ ht₁_pos.le),
      le_maxLyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) i j]
  exact ⟨hred_ineq, hR_gt, fun i j ↦ antitoneOn_Ici_of_hasDerivAt_nonpos
    (continuousOn_lyapunovL hz_cont hκ_cont i j)
    (fun t ht ↦ hasDerivAt_lyapunovL_asympSL_antiHebbian hsol hμ.ne' hz0 i j ht)
    (fun t ht ↦ hderiv_nonpos_of ht (fun a b ↦ (hR_gt t ht.le a b).le) i j)⟩

/-- Monotonicity of `lyapunovL`: under `Γtilde = 0`, uniform initial `lamTilde0`, positive initial
gains, and `max_{i,j} (2 |lamTilde0| / κ_{ij}^0) + max_{k,l} L_{kl}^0 < 1`, each `lyapunovL` is
antitone on `[0, ∞)`. -/
theorem asympSL_antiHebbian_lyapunovL_antitone [NeZero N] {γ μ lamTilde0 : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 < μ)
    (hsol : IsAsympSLSol γ μ antiHebbianLaw (fun _ _ ↦ 0) z κ lamTilde)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1) (hκ0 : ∀ i j : Fin N, 0 < κ i j 0)
    (hlam0 : ∀ i j : Fin N, lamTilde i j 0 = lamTilde0)
    (hinit : (Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
          2 * |lamTilde0| / κ p.1 p.2 0) +
        (Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
          lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) p.1 p.2) < 1) :
    ∀ i j : Fin N,
      AntitoneOn (fun t ↦ lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j) (Ici 0) :=
  (asympSL_antiHebbian_bootstrap hγ hμ hsol hz0 hκ0 hlam0 hinit).2.2

/-- Uniform positivity of pairwise real inner products: under `Γtilde = 0`, uniform initial
`lamTilde0`, positive initial gains, and `max (2 |lamTilde0| / κ^0) + max L^0 < 1`, the minimum
pairwise `rePair` stays strictly above `2 * max_{i,j} (|lamTilde0| / κ_{ij}^0)` and each reduced
damping summand is positive. -/
theorem asympSL_antiHebbian_rePair_gt_two_max [NeZero N] {γ μ lamTilde0 : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hγ : 0 ≤ γ) (hμ : 0 < μ)
    (hsol : IsAsympSLSol γ μ antiHebbianLaw (fun _ _ ↦ 0) z κ lamTilde)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1) (hκ0 : ∀ i j : Fin N, 0 < κ i j 0)
    (hlam0 : ∀ i j : Fin N, lamTilde i j 0 = lamTilde0)
    (hinit : (Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
          2 * |lamTilde0| / κ p.1 p.2 0) +
        (Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
          lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) p.1 p.2) < 1) :
    (∀ t ≥ 0, 2 * (Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
          |lamTilde0| / κ p.1 p.2 0) <
        Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × Fin N ↦
          rePair (fun l ↦ z l t) p.1 p.2) ∧
    (∀ t ≥ 0, ∀ i k : Fin N, 0 < κ i k t * (rePair (fun l ↦ z l t) i k -
      (Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
        2 * |lamTilde0| / κ p.1 p.2 0))) := by
  have hR_gt := (asympSL_antiHebbian_bootstrap hγ hμ hsol hz0 hκ0 hlam0 hinit).2.1
  have hκ_pos := kappa_pos_of_isAsympSLSol hsol hz0 hμ.le
    (fun u v _ _ ↦ antiHebbianLaw_nonneg u v) hκ0
  have hc2_eq := sup_two_mul_eq_two_mul_sup lamTilde0 (fun a b ↦ κ a b 0)
  refine ⟨fun t ht ↦ ?_, fun t ht i k ↦ mul_pos (hκ_pos i k t ht) (sub_pos.mpr (hR_gt t ht i k))⟩
  rw [Finset.lt_inf'_iff]; intro p _; rw [← hc2_eq]; exact hR_gt t ht p.1 p.2

private noncomputable def rePairDerivRHS (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lamTilde : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  ((N : ℝ)⁻¹ * ∑ k : Fin N, (κ j k * (rePair z i k - rePair z j k * rePair z i j) +
      κ i k * (rePair z j k - rePair z i k * rePair z i j))) +
    (2 * (N : ℝ)⁻¹ * imPair z i j * ∑ k : Fin N,
      (lamTilde i k * imPair z i k - lamTilde j k * imPair z j k))

private lemma abs_rePair_deriv_asympSL_le [NeZero N] {Bκ Blam : ℝ} (hBκ : 0 ≤ Bκ)
    (hBlam : 0 ≤ Blam) {z : Fin N → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lamTilde : Fin N → Fin N → ℝ} (hz : ∀ l, ‖z l‖ = 1) (hκ : ∀ a b, 0 ≤ κ a b ∧ κ a b ≤ Bκ)
    (hlam : ∀ a b, |lamTilde a b| ≤ Blam) (i j : Fin N) :
    |rePairDerivRHS z κ lamTilde i j| ≤ 4 * Bκ + 4 * Blam := by
  have hN_inv_nn : 0 ≤ (N : ℝ)⁻¹ := by positivity
  have hI_le : ∀ a b : Fin N, |imPair z a b| ≤ 1 := fun a b ↦ by
    have := imPair_sq_add_rePair_sq_le_one (hz a) (hz b)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (rePair z a b)],
      by nlinarith [sq_nonneg (rePair z a b)]⟩
  have hκR : ∀ a b k : Fin N, |κ b k * (rePair z a k - rePair z b k * rePair z a b)| ≤ 2 * Bκ :=
    fun a b k ↦ by
      rw [abs_mul, abs_of_nonneg (hκ b k).1]
      have hm : |rePair z b k * rePair z a b| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul (abs_rePair_le_one (hz b) (hz k)) (abs_rePair_le_one (hz a) (hz b))
          (abs_nonneg _) zero_le_one).trans (by norm_num)
      have hsub : |rePair z a k - rePair z b k * rePair z a b| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [abs_rePair_le_one (hz a) (hz k)])
      linarith [mul_le_mul (hκ b k).2 hsub (abs_nonneg _) hBκ]
  have hp1 : |(N : ℝ)⁻¹ * ∑ k : Fin N, (κ j k * (rePair z i k - rePair z j k * rePair z i j) +
      κ i k * (rePair z j k - rePair z i k * rePair z i j))| ≤ 4 * Bκ := by
    rw [abs_mul, abs_of_nonneg hN_inv_nn]
    have hsum : |∑ k : Fin N, (κ j k * (rePair z i k - rePair z j k * rePair z i j) +
        κ i k * (rePair z j k - rePair z i k * rePair z i j))| ≤ ∑ _k : Fin N, (4 * Bκ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        have ht1 := hκR i j k
        have ht2 : |κ i k * (rePair z j k - rePair z i k * rePair z i j)| ≤ 2 * Bκ := by
          rw [rePair_symm z i j]; exact hκR j i k
        exact (abs_add_le _ _).trans (by linarith))
    have hm := mul_le_mul_of_nonneg_left hsum hN_inv_nn
    rwa [inv_nat_mul_sum_const_anti] at hm
  have hp2 : |2 * (N : ℝ)⁻¹ * imPair z i j * ∑ k : Fin N,
      (lamTilde i k * imPair z i k - lamTilde j k * imPair z j k)| ≤ 4 * Blam := by
    have hsum : |∑ k : Fin N, (lamTilde i k * imPair z i k - lamTilde j k * imPair z j k)| ≤
        ∑ _k : Fin N, (2 * Blam) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        have h1 : |lamTilde i k * imPair z i k| ≤ Blam := by
          rw [abs_mul]; exact (mul_le_mul (hlam i k) (hI_le i k) (abs_nonneg _) hBlam).trans_eq
            (mul_one _)
        have h2 : |lamTilde j k * imPair z j k| ≤ Blam := by
          rw [abs_mul]; exact (mul_le_mul (hlam j k) (hI_le j k) (abs_nonneg _) hBlam).trans_eq
            (mul_one _)
        exact (abs_sub _ _).trans (by linarith))
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hN_inv_nn]
    have hm := mul_le_mul
      (mul_le_mul_of_nonneg_left (a := 2 * (N : ℝ)⁻¹) (hI_le i j) (by positivity)) hsum
      (abs_nonneg _) (by positivity)
    rwa [show 2 * (N : ℝ)⁻¹ * 1 * ∑ _k : Fin N, (2 * Blam) = 4 * Blam by
      linarith [inv_nat_mul_sum_const_anti (N := N) (2 * Blam)]] at hm
  dsimp only [rePairDerivRHS]; exact (abs_add_le _ _).trans (by linarith)

/-- Complete aggregation for the anti-Hebbian asymptotically Stuart–Landau system: when `γ > 0`,
`μ > 0`, `Γtilde = 0`, initial `lamTilde` is uniform (`lamTilde0`), initial gains satisfy
`κ_{ij}^0 > 0`, and `max_{i,j} (2 |lamTilde0| / κ_{ij}^0) + max_{k,l} L_{kl}^0 < 1`, all pairwise
distances `‖z_i(t) - z_j(t)‖` and gains `κ_{ij}(t)` tend to `0` as `t → ∞`, giving
`CompleteAggregation`. -/
theorem asympSL_antiHebbian_complete_aggregation [NeZero N] {γ μ lamTilde0 : ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))} {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hγ : 0 < γ) (hμ : 0 < μ)
    (hsol : IsAsympSLSol γ μ antiHebbianLaw (fun _ _ ↦ 0) z κ lamTilde)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1) (hκ0 : ∀ i j : Fin N, 0 < κ i j 0)
    (hlam0 : ∀ i j : Fin N, lamTilde i j 0 = lamTilde0)
    (hinit : (Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
          2 * |lamTilde0| / κ p.1 p.2 0) +
        (Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦
          lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) p.1 p.2) < 1) :
    (∀ i j : Fin N,
      Tendsto (fun t ↦ ‖z i t - z j t‖) atTop (𝓝 0) ∧ Tendsto (κ i j) atTop (𝓝 0)) ∧
    CompleteAggregation z := by
  have hnorm := norm_eq_one_of_isAsympSLSol hsol hz0
  have hκ_pos := kappa_pos_of_isAsympSLSol hsol hz0 hμ.le (fun u v _ _ ↦ antiHebbianLaw_nonneg u v)
    hκ0
  obtain ⟨hred_ineq, hR_gt, hL_anti⟩ :=
    asympSL_antiHebbian_bootstrap hγ.le hμ hsol hz0 hκ0 hlam0 hinit
  have hsol' := hsol; rw [isAsympSLSol_iff] at hsol'
  obtain ⟨hz_cont, hκ_cont, _, _, hκ_deriv, _⟩ := hsol'
  obtain ⟨lamFn, hlamFn_def, hlam_eq⟩ := asympSL_antiHebbian_lamTilde_uniform hsol hlam0
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  set c2 : ℝ := maxTwoLamDivKappa lamTilde0 (fun a b ↦ κ a b 0)
  set L0_max : ℝ := maxLyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0)
  set κ0_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin N × Fin N ↦ κ p.1 p.2 0
  set Bκ : ℝ := κ0_max + 4 * μ / γ
  have hBκ_pos : 0 < Bκ := by
    have : 0 < κ0_max := lt_of_lt_of_le (hκ0 0 0)
      (Finset.le_sup' (f := fun p : Fin N × Fin N ↦ κ p.1 p.2 0) (Finset.mem_univ (0, 0)))
    positivity
  have hκ_bdd : ∀ a b : Fin N, ∀ t ≥ 0, κ a b t ≤ Bκ := fun a b t ht ↦ by
    have hup := linear_ode_const_upper hγ.ne' (hκ_cont a b) (fun s hs ↦ hκ_deriv a b s hs)
      (C := 4 * μ) (fun s hs ↦ by
        rw [antiHebbianLaw_apply]
        nlinarith [norm_sub_sq_le_four (hnorm a s hs.le) (hnorm b s hs.le)]) t ht
    have hexp_le : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hκ0_le := Finset.le_sup' (f := fun p : Fin N × Fin N ↦ κ p.1 p.2 0)
      (Finset.mem_univ (a, b))
    dsimp [Bκ]; linarith [mul_le_mul_of_nonneg_left hexp_le (hκ0 a b).le,
      (by positivity : 0 ≤ (4 * μ / γ) * Real.exp (-γ * t))]
  have hR_gap : ∀ t ≥ 0, ∀ a b : Fin N, 1 - L0_max - c2 ≤ rePair (fun l ↦ z l t) a b - c2 :=
    fun t ht a b ↦ by
      linarith [one_sub_rePair_le_lyapunovL hμ (z := fun l ↦ z l t) (κ := fun p q ↦ κ p q t)
        (hnorm a t ht) (hnorm b t ht), hL_anti a b (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht,
        le_maxLyapunovL μ (fun l ↦ z l 0) (fun p q ↦ κ p q 0) a b]
  have hterm_nn : ∀ t ≥ 0, ∀ a b : Fin N, 0 ≤ κ a b t * (rePair (fun l ↦ z l t) a b - c2) :=
    fun t ht a b ↦ mul_nonneg (hκ_pos a b t ht).le (sub_nonneg.mpr (hR_gt t ht a b).le)
  have hpair : ∀ i j : Fin N,
      Tendsto (fun t ↦ ‖z i t - z j t‖) atTop (𝓝 0) ∧ Tendsto (κ i j) atTop (𝓝 0) := fun i j ↦ by
    let Oij : ℝ → ℝ := fun t ↦ (N : ℝ)⁻¹ * ∑ k : Fin N,
      (κ i k t * (rePair (fun l ↦ z l t) i k - c2) + κ j k t * (rePair (fun l ↦ z l t) j k - c2))
    let Mij : ℝ → ℝ := fun t ↦ min (Oij t) (2 * γ)
    have hO_cont : ContinuousOn Oij (Ici 0) :=
      continuousOn_const.mul (continuousOn_finset_sum_real Finset.univ fun k _ ↦
        ((hκ_cont i k).mul ((continuousOn_rePair_comp hz_cont i k).sub continuousOn_const)).add
          ((hκ_cont j k).mul ((continuousOn_rePair_comp hz_cont j k).sub continuousOn_const)))
    have hM_cont : ContinuousOn Mij (Ici 0) := hO_cont.inf continuousOn_const
    have hM_nn : ∀ t ≥ 0, 0 ≤ Mij t := fun t ht ↦ le_min
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
        add_nonneg (hterm_nn t ht i k) (hterm_nn t ht j k))) (by positivity)
    have hL_ode : ∀ t ≥ 0, lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j ≤
        lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) i j *
          Real.exp (-∫ s in (0 : ℝ)..t, Mij s) :=
      ode_le_mul_exp_neg_integral (continuousOn_lyapunovL hz_cont hκ_cont i j) hM_cont
        (fun t ht ↦ hasDerivAt_lyapunovL_asympSL_antiHebbian hsol hμ.ne' hz0 i j ht) fun t ht ↦ by
          have hr := hred_ineq i j t ht
          have hL_eq := lyapunovL_eq_rePair (μ := μ) (z := fun l ↦ z l t) (κ := fun a b ↦ κ a b t)
            (i := i) (j := j) (hnorm i t ht.le) (hnorm j t ht.le)
          have hm1 := mul_le_mul_of_nonneg_right (min_le_left (Oij t) (2 * γ))
            (sub_nonneg.mpr (rePair_le_one (z := fun l ↦ z l t) (hnorm i t ht.le)
              (hnorm j t ht.le)))
          have h2_nn : 0 ≤ (4 * μ * (N : ℝ))⁻¹ * ∑ k : Fin N, (κ i k t - κ j k t) ^ 2 :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hcoef : (2 * γ) * (4 * μ * (N : ℝ))⁻¹ = γ / (2 * μ * (N : ℝ)) := by field_simp; ring
          have hm2 := (mul_le_mul_of_nonneg_right (min_le_right (Oij t) (2 * γ)) h2_nn).trans_eq
            (by rw [← mul_assoc, hcoef])
          have hO_rw : -((1 - rePair (fun l ↦ z l t) i j) / (N : ℝ)) * ∑ k : Fin N,
              (κ i k t * (rePair (fun l ↦ z l t) i k - c2) +
                κ j k t * (rePair (fun l ↦ z l t) j k - c2)) =
              -(Oij t * (1 - rePair (fun l ↦ z l t) i j)) := by dsimp only [Oij]; ring
          rw [hL_eq]; rw [hO_rw] at hr; dsimp only [lyapunovLDerivRHS] at hr; linarith
    rcases tendsto_integral_atTop_or_exists_tendsto hM_cont hM_nn with hdiv | ⟨IM, _, hIM_le, _⟩
    · have hexp0 : Tendsto (fun t ↦ lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) i j *
          Real.exp (-∫ s in (0 : ℝ)..t, Mij s)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)).const_mul
          (lyapunovL μ (fun l ↦ z l 0) (fun a b ↦ κ a b 0) i j)
      have hL_zero : Tendsto (fun t ↦ lyapunovL μ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j)
          atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp0
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t _ ↦ lyapunovL_nonneg hμ _ _ i j)
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hL_ode t ht)
      have hnsq_zero : Tendsto (fun t ↦ ‖z i t - z j t‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) (by simpa using hL_zero.const_mul 2)
        have hle := pairDistSqHalf_le_lyapunovL hμ (fun l ↦ z l t) (fun a b ↦ κ a b t) i j
        rw [pairDistSqHalf_apply] at hle; linarith
      have hf_tend : Tendsto (fun t ↦ μ * antiHebbianLaw (z i t) (z j t)) atTop (𝓝 0) := by
        rw [show (fun t ↦ μ * antiHebbianLaw (z i t) (z j t)) = fun t ↦ μ * ‖z i t - z j t‖ ^ 2
          from funext fun _ ↦ by rw [antiHebbianLaw_apply]]
        simpa using hnsq_zero.const_mul μ
      exact ⟨by simpa [Real.sqrt_sq (norm_nonneg _)] using hnsq_zero.sqrt,
        damped_ode_tendsto_zero hγ (hκ_cont i j) (fun t ht ↦ (hκ_pos i j t ht).le)
          (fun t ht ↦ hκ_deriv i j t ht)
          (continuousOn_const.mul (continuousOn_antiHebbianLaw_comp (hz_cont i) (hz_cont j)))
          hf_tend (fun _ _ ↦ le_rfl)⟩
    · set δ : ℝ := 1 - L0_max - c2
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith
      set cM : ℝ := min (δ / (N : ℝ)) (2 * γ / Bκ)
      have hcM_pos : 0 < cM := by dsimp [cM]; positivity
      have hκ_le_M : ∀ t ≥ 0, cM * κ i j t ≤ Mij t := fun t ht ↦ by
        have hsingle := Finset.single_le_sum (f := fun k : Fin N ↦
            κ i k t * (rePair (fun l ↦ z l t) i k - c2) +
              κ j k t * (rePair (fun l ↦ z l t) j k - c2))
          (fun k _ ↦ add_nonneg (hterm_nn t ht i k) (hterm_nn t ht j k)) (Finset.mem_univ j)
        have hjj_nn := hterm_nn t ht j j
        have hij_ge := mul_le_mul_of_nonneg_left (hR_gap t ht i j) (hκ_pos i j t ht).le
        have hκ_le_O : (δ / (N : ℝ)) * κ i j t ≤ Oij t := by
          rw [show (δ / (N : ℝ)) * κ i j t = (N : ℝ)⁻¹ * (δ * κ i j t) by ring]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hκ_le_2γ : (2 * γ / Bκ) * κ i j t ≤ 2 * γ :=
          (mul_le_mul_of_nonneg_left (hκ_bdd i j t ht) (by positivity)).trans_eq
            (div_mul_cancel₀ _ hBκ_pos.ne')
        exact le_min ((mul_le_mul_of_nonneg_right (min_le_left _ _) (hκ_pos i j t ht).le).trans
          hκ_le_O) ((mul_le_mul_of_nonneg_right (min_le_right _ _) (hκ_pos i j t ht).le).trans
          hκ_le_2γ)
      have hκ_int_conv : ∃ Lκ : ℝ, Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, κ i j s) atTop (𝓝 Lκ) := by
        rcases tendsto_integral_atTop_or_exists_tendsto (hκ_cont i j)
            (fun t ht ↦ (hκ_pos i j t ht).le) with hκ_div | ⟨Lκ, _, _, hLκ⟩
        · exfalso
          obtain ⟨T, hT⟩ := eventually_atTop.mp ((tendsto_atTop.mp hκ_div) (cM⁻¹ * IM + 1))
          have hsub : Set.uIcc 0 (max T 0) ⊆ Ici 0 := by
            rw [uIcc_of_le (le_max_right T 0)]; exact Icc_subset_Ici_self
          have hmono := intervalIntegral.integral_mono_on (le_max_right T 0)
            (((hκ_cont i j).mono hsub).intervalIntegrable.const_mul cM)
            ((hM_cont.mono hsub).intervalIntegrable (μ := volume)) fun s hs ↦ hκ_le_M s hs.1
          rw [intervalIntegral.integral_const_mul] at hmono
          have hm := mul_le_mul_of_nonneg_left (hmono.trans (hIM_le _ (le_max_right T 0)))
            (inv_pos.mpr hcM_pos).le
          rw [← mul_assoc, inv_mul_cancel₀ hcM_pos.ne', one_mul] at hm
          linarith [hT (max T 0) (le_max_left T 0)]
        · exact ⟨Lκ, hLκ⟩
      let κdot : ℝ → ℝ := fun s ↦ -γ * κ i j s + μ * antiHebbianLaw (z i s) (z j s)
      have hκdot_bdd : ∀ s > 0, |κdot s| ≤ γ * Bκ + 4 * μ := fun s hs ↦ by
        have h1 : |-γ * κ i j s| ≤ γ * Bκ := by
          rw [abs_mul, abs_neg, abs_of_pos hγ, abs_of_pos (hκ_pos i j s hs.le)]
          exact mul_le_mul_of_nonneg_left (hκ_bdd i j s hs.le) hγ.le
        have h2 : |μ * antiHebbianLaw (z i s) (z j s)| ≤ 4 * μ := by
          rw [abs_mul, abs_of_pos hμ, antiHebbianLaw_apply, abs_of_nonneg (sq_nonneg _)]
          nlinarith [norm_sub_sq_le_four (hnorm i s hs.le) (hnorm j s hs.le)]
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      have hκ_zero : Tendsto (κ i j) atTop (𝓝 0) := barbalat_lemma
        (uniformContinuousOn_Ici_of_hasDerivAt_bdd (by positivity) (hκ_cont i j)
          (fun s hs ↦ hκ_deriv i j s hs) hκdot_bdd) hκ_int_conv
      have hκdot_cont : ContinuousOn κdot (Ici 0) := ((continuousOn_const.mul (hκ_cont i j))).add
        (continuousOn_const.mul (continuousOn_antiHebbianLaw_comp (hz_cont i) (hz_cont j)))
      let Rdot : ℝ → ℝ := fun t ↦
        rePairDerivRHS (fun l ↦ z l t) (fun a b ↦ κ a b t) (fun a b ↦ lamTilde a b t) i j
      have hκdot_zero : Tendsto κdot atTop (𝓝 0) := barbalat_lemma
        (uniformContinuousOn_Ici_of_hasDerivAt_bdd (f' := fun t ↦ -γ * κdot t - 2 * μ * Rdot t)
          (M := γ * (γ * Bκ + 4 * μ) + 2 * μ * (4 * Bκ + 4 * |lamTilde0|))
          (by positivity) hκdot_cont (fun t ht ↦ by
            have hev : (fun s ↦ -γ * κ i j s + 2 * μ * (1 - rePair (fun l ↦ z l s) i j)) =ᶠ[𝓝 t]
                κdot := by
              filter_upwards [Ioi_mem_nhds ht] with s hs
              dsimp only [κdot]
              rw [antiHebbianLaw_eq_rePair (z := fun l ↦ z l s) (hnorm i s hs.le)
                (hnorm j s hs.le)]; ring
            exact ((((hκ_deriv i j t ht).const_mul (-γ)).add
              (((hasDerivAt_rePair_asympSL hsol i j ht).const_sub 1).const_mul
                (2 * μ))).congr_deriv (by
                  change -γ * (-γ * κ i j t + μ * antiHebbianLaw (z i t) (z j t)) +
                    2 * μ * -(rePairDerivRHS (fun l ↦ z l t) (fun a b ↦ κ a b t)
                      (fun a b ↦ lamTilde a b t) i j) = -γ * κdot t - 2 * μ * Rdot t
                  dsimp only [κdot, Rdot]; ring)).congr_of_eventuallyEq hev.symm)
          fun t ht ↦ by
            have hRdot : |Rdot t| ≤ 4 * Bκ + 4 * |lamTilde0| :=
              abs_rePair_deriv_asympSL_le hBκ_pos.le (abs_nonneg _)
                (z := fun l ↦ z l t) (κ := fun a b ↦ κ a b t)
                (lamTilde := fun a b ↦ lamTilde a b t)
                (fun l ↦ hnorm l t ht.le) (fun a b ↦ ⟨(hκ_pos a b t ht.le).le, hκ_bdd a b t ht.le⟩)
                (fun a b ↦ by
                  rw [hlam_eq a b t ht.le, hlamFn_def t ht.le, abs_mul, abs_of_pos (Real.exp_pos _)]
                  have hexp_le : Real.exp (-γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
                  simpa using mul_le_mul_of_nonneg_left hexp_le (abs_nonneg lamTilde0)) i j
            have h1 : |-γ * κdot t| ≤ γ * (γ * Bκ + 4 * μ) := by
              rw [abs_mul, abs_neg, abs_of_pos hγ]
              exact mul_le_mul_of_nonneg_left (hκdot_bdd t ht) hγ.le
            have h2 : |2 * μ * Rdot t| ≤ 2 * μ * (4 * Bκ + 4 * |lamTilde0|) := by
              rw [abs_mul, abs_of_pos (by positivity)]
              exact mul_le_mul_of_nonneg_left hRdot (by positivity)
            exact (abs_sub _ _).trans (add_le_add h1 h2))
        ⟨0 - κ i j 0, (hκ_zero.sub tendsto_const_nhds).congr' (by
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have hsub : Set.uIcc 0 t ⊆ Ici 0 := by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self
          exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
            ((hκ_cont i j).mono Icc_subset_Ici_self) (fun s hs ↦ hκ_deriv i j s hs.1)
            (hκdot_cont.mono hsub).intervalIntegrable).symm)⟩
      have hnsq_zero : Tendsto (fun t ↦ ‖z i t - z j t‖ ^ 2) atTop (𝓝 0) := by
        rw [show (fun t ↦ ‖z i t - z j t‖ ^ 2) = fun t ↦ μ⁻¹ * (κdot t + γ * κ i j t) from
          funext fun t ↦ by dsimp only [κdot]; rw [antiHebbianLaw_apply]; field_simp; ring]
        simpa using (hκdot_zero.add (hκ_zero.const_mul γ)).const_mul μ⁻¹
      exact ⟨by simpa [Real.sqrt_sq (norm_nonneg _)] using hnsq_zero.sqrt, hκ_zero⟩
  exact ⟨hpair, (completeAggregation_iff_forall z).mpr fun i j ↦ (hpair i j).1⟩

/-- Concrete `N = 2, d = 1` global trajectory witness on `ℍ𝕊¹` with nonzero `lamTilde0 = 1 / 10`,
distinct complex states, and asymmetric `κ0`, jointly satisfying all hypotheses and conclusions of
`asympSL_antiHebbian_complete_aggregation`. -/
theorem exists_asympSL_antiHebbian_witness :
    ∃ (z : Fin 2 → ℝ → EuclideanSpace ℂ (Fin (1 + 1))) (κ lamTilde : Fin 2 → Fin 2 → ℝ → ℝ)
      (lamTilde0 : ℝ),
      lamTilde0 ≠ 0 ∧ z 0 0 ≠ z 1 0 ∧ κ 0 1 0 ≠ κ 1 0 0 ∧
      IsAsympSLSol 1 1 antiHebbianLaw (fun _ _ ↦ 0) z κ lamTilde ∧
      (∀ j : Fin 2, ‖z j 0‖ = 1) ∧ (∀ i j : Fin 2, 0 < κ i j 0) ∧
      (∀ i j : Fin 2, lamTilde i j 0 = lamTilde0) ∧
      (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
          2 * |lamTilde0| / κ p.1 p.2 0) +
        (Finset.univ.sup' Finset.univ_nonempty fun p : Fin 2 × Fin 2 ↦
          lyapunovL 1 (fun l ↦ z l 0) (fun a b ↦ κ a b 0) p.1 p.2) < 1 ∧
      (∀ i j : Fin 2,
        Tendsto (fun t ↦ ‖z i t - z j t‖) atTop (𝓝 0) ∧ Tendsto (κ i j) atTop (𝓝 0)) ∧
      CompleteAggregation z := by
  let u0 : EuclideanSpace ℂ (Fin (1 + 1)) := WithLp.toLp 2 ![1, 0]
  let u1 : EuclideanSpace ℂ (Fin (1 + 1)) := WithLp.toLp 2 ![(4 / 5 : ℂ), (3 / 5 : ℂ) * Complex.I]
  let z0 : Fin 2 → EuclideanSpace ℂ (Fin (1 + 1)) := ![u0, u1]
  let κ0 : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 0 then (6 / 5 : ℝ) else 1
  have hz0_norm : ∀ j : Fin 2, ‖z0 j‖ = 1 := fun j ↦ by
    have hsq : ‖z0 j‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      fin_cases j <;> [simp [z0, u0];
        (change ‖(4 / 5 : ℂ)‖ ^ 2 + ‖(3 / 5 : ℂ) * Complex.I‖ ^ 2 = 1
         rw [Complex.sq_norm, Complex.sq_norm]; simp [Complex.normSq]; norm_num)]
    nlinarith [norm_nonneg (z0 j)]
  obtain ⟨z, κ, lamTilde, hsol, hz_init, hκ_init, hlam_init⟩ :=
    exists_isAsympSLSol_antiHebbian (N := 2) (d := 1) (γ := 1) (μ := 1)
      one_pos one_pos z0 hz0_norm κ0 (fun _ _ ↦ (1 / 10 : ℝ))
  have hz0_unit : ∀ j : Fin 2, ‖z j 0‖ = 1 := fun j ↦ by rw [hz_init j, hz0_norm j]
  have hz_neq : z 0 0 ≠ z 1 0 := by
    rw [hz_init 0, hz_init 1]; intro heq
    have hc := congr_arg (fun v : EuclideanSpace ℂ (Fin (1 + 1)) ↦ (v 0).re) heq
    simp [z0, u0, u1] at hc; norm_num at hc
  have hκ_asym : κ 0 1 0 ≠ κ 1 0 0 := by rw [hκ_init 0 1, hκ_init 1 0]; norm_num [κ0]
  have hκ0_pos : ∀ i j : Fin 2, 0 < κ i j 0 := fun i j ↦ by
    rw [hκ_init i j]; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one] <;> norm_num [κ0]
  have hsup1 : maxTwoLamDivKappa (1 / 10 : ℝ) (fun a b ↦ κ a b 0) ≤ 1 / 5 := by
    rw [Finset.sup'_le_iff]; rintro ⟨i, j⟩ _; dsimp only; rw [hκ_init i j]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> norm_num [κ0]
  have hR01 : rePair (fun l ↦ z l 0) 0 1 = 4 / 5 := by
    rw [rePair_apply, hz_init 0, hz_init 1, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]; simp [z0, u0, u1]
  have hsup2 : maxLyapunovL 1 (fun l ↦ z l 0) (fun a b ↦ κ a b 0) ≤ 41 / 200 := by
    rw [Finset.sup'_le_iff]; rintro ⟨i, j⟩ _
    rw [lyapunovL_eq_rePair (μ := 1) (z := fun l ↦ z l 0) (κ := fun a b ↦ κ a b 0)
      (hz0_unit i) (hz0_unit j), Fin.sum_univ_two, hκ_init i 0, hκ_init j 0,
      hκ_init i 1, hκ_init j 1]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      simp only [rePair_self_of_norm_eq_one (z := fun l ↦ z l 0) (hz0_unit 0),
        rePair_self_of_norm_eq_one (z := fun l ↦ z l 0) (hz0_unit 1),
        rePair_symm (fun l ↦ z l 0) 1 0, hR01] <;> norm_num [κ0]
  have hinit_lt : maxTwoLamDivKappa (1 / 10 : ℝ) (fun a b ↦ κ a b 0) +
      maxLyapunovL 1 (fun l ↦ z l 0) (fun a b ↦ κ a b 0) < 1 := by linarith
  have hmain := asympSL_antiHebbian_complete_aggregation (N := 2) (d := 1) (γ := 1) (μ := 1)
    (lamTilde0 := 1 / 10) one_pos one_pos hsol hz0_unit hκ0_pos hlam_init hinit_lt
  exact ⟨z, κ, lamTilde, 1 / 10, by norm_num, hz_neq, hκ_asym, hsol, hz0_unit, hκ0_pos,
    hlam_init, hinit_lt, hmain.1, hmain.2⟩

end Papers.arxiv_2101_03450
