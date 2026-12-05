module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen E. Allahverdyan, David Petrosyan,
   "Dissipative search of an unstructured database", arXiv:2106.02703,
   https://arxiv.org/abs/2106.02703, DOI: https://doi.org/10.1103/PhysRevA.105.032447. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2106_02703.Defs

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectrum Condition, Gibbs Ground-State Probability, and Reversible Spectral Theory

Formalizes Section 2 (energy-gap condition Eq. `eq:H1spcetcond`, equilibrium ground-state
probability Eq. `eq:mont` with Case-1 sign repair and disproof witness, Gershgorin and
Perron–Frobenius spectral structure of the reversible Markov generator Eq. `eq:ME`, Dirichlet
form, and variational Rayleigh/Poincaré characterization of the relaxation time `τ_rlx = 1 / |α₂|`)
of A. E. Allahverdyan and D. Petrosyan, *Dissipative search of an unstructured database*,
arXiv:2106.02703.

## Main results

* `unique_ground_state_of_spectrum_cond`: under `max η - min η < |ε|` (`ε < 0`), state `ℓ` is the
  unique ground state of `H = H₀ + H₁` with uniform spectral gap `Δ_N = min η - (max η + ε) > 0`.
* `gibbsProb_target_eq_inv_one_add` and `not_eq_mont_minus_sign`: exact equilibrium ground-state
  probability `[1 + e^{β ε}(e^{β η_ℓ} ∑_k e^{-β η_k} - 1)]⁻¹`, together with a compiling
  counterexample to the printed minus sign in Eq. `eq:mont`.
* `eigenvalue_bounds_of_gershgorin`: Gershgorin column-disc bound `-2 γ_l ≤ μ ≤ 0`.
* `neg_quadForm_symmetrizedMatrix_eq_dirichletForm`, `secondEigenvalue_lt_zero`,
  `neg_secondEigenvalue_le_rayleigh`, `poincare_implies_relaxationTime_le`: Dirichlet form,
  simplicity of `α₁ = 0`, strict negativity of `α₂`, and Rayleigh/Poincaré bounds for `τ_rlx`.
-/

public section

namespace Papers.arxiv_2106_02703

open scoped BigOperators Matrix InnerProductSpace
open Matrix

section SpectrumCondition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under Eq. `eq:H1spcetcond` (`η_max - η_min < |ε|` with `ε < 0`), the target state `ℓ` is the
unique ground state of `H = H₀ + H₁`, with gap at least `η_min - (η_max + ε) > 0`. -/
theorem unique_ground_state_of_spectrum_cond [Nonempty ι] {η : ι → ℝ} {ε : ℝ}
    (hε : ε < 0)
    (hcond : Finset.univ.sup' Finset.univ_nonempty η -
        Finset.univ.inf' Finset.univ_nonempty η < |ε|)
    (ℓ : ι) :
    0 < Finset.univ.inf' Finset.univ_nonempty η -
        (Finset.univ.sup' Finset.univ_nonempty η + ε) ∧
      ∀ k : ι, k ≠ ℓ →
        Finset.univ.inf' Finset.univ_nonempty η -
            (Finset.univ.sup' Finset.univ_nonempty η + ε) ≤
          totalEnergies η ε ℓ k - totalEnergies η ε ℓ ℓ := by
  have habs : |ε| = -ε := abs_of_neg hε
  rw [habs] at hcond
  refine ⟨by linarith, fun k hk ↦ ?_⟩
  rw [totalEnergies_ne _ _ hk, totalEnergies_target]
  have hle : η ℓ ≤ Finset.univ.sup' Finset.univ_nonempty η :=
    Finset.le_sup' η (Finset.mem_univ ℓ)
  have hge : Finset.univ.inf' Finset.univ_nonempty η ≤ η k :=
    Finset.inf'_le η (Finset.mem_univ k)
  linarith

/-- The minimal energy gap `Δ_N = η_min - (η_max + ε)` is attained at a target `ℓ_max` maximizing
`η` and an excited state `k_min` minimizing `η`. -/
theorem minimal_energy_gap_attained [Nonempty ι] {η : ι → ℝ} {ε : ℝ} {ℓ_max k_min : ι}
    (hne : k_min ≠ ℓ_max)
    (hmax : η ℓ_max = Finset.univ.sup' Finset.univ_nonempty η)
    (hmin : η k_min = Finset.univ.inf' Finset.univ_nonempty η) :
    totalEnergies η ε ℓ_max k_min - totalEnergies η ε ℓ_max ℓ_max =
      Finset.univ.inf' Finset.univ_nonempty η -
        (Finset.univ.sup' Finset.univ_nonempty η + ε) := by
  rw [totalEnergies_ne _ _ hne, totalEnergies_target, hmax, hmin]

end SpectrumCondition

section GibbsGroundProb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact equilibrium ground-state probability (repaired Eq. `eq:mont` with `+` sign):
`p_ℓ^{(eq)} = [1 + e^{β ε}(e^{β η_ℓ} ∑_k e^{-β η_k} - 1)]⁻¹`. -/
theorem gibbsProb_target_eq_inv_one_add (η : ι → ℝ) (ε β : ℝ) (ℓ : ι) :
    gibbsProb (totalEnergies η ε ℓ) β ℓ =
      (1 + Real.exp (β * ε) *
        (Real.exp (β * η ℓ) * (∑ k : ι, Real.exp (-(β * η k))) - 1))⁻¹ := by
  rw [gibbsProb_eq_inv_mul_exp, gibbsPartition_eq_sum]
  have hZ : ∑ k : ι, Real.exp (-(β * totalEnergies η ε ℓ k)) =
      Real.exp (-(β * (η ℓ + ε))) +
        (∑ k : ι, Real.exp (-(β * η k))) - Real.exp (-(β * η ℓ)) := by
    have hsplit : ∑ k : ι, Real.exp (-(β * totalEnergies η ε ℓ k)) =
        Real.exp (-(β * totalEnergies η ε ℓ ℓ)) +
          ∑ k ∈ Finset.univ.erase ℓ, Real.exp (-(β * totalEnergies η ε ℓ k)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ℓ)]
    rw [hsplit, totalEnergies_target]
    have herase : ∑ k ∈ Finset.univ.erase ℓ, Real.exp (-(β * totalEnergies η ε ℓ k)) =
        ∑ k ∈ Finset.univ.erase ℓ, Real.exp (-(β * η k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [totalEnergies_ne _ _ (Finset.ne_of_mem_erase hk)]
    rw [herase]
    have hadd := Finset.add_sum_erase Finset.univ (fun k ↦ Real.exp (-(β * η k)))
      (Finset.mem_univ ℓ)
    linarith
  rw [hZ, totalEnergies_target]
  have hpos : 0 < Real.exp (-(β * (η ℓ + ε))) := Real.exp_pos _
  have hfactor : Real.exp (-(β * (η ℓ + ε))) +
      (∑ k : ι, Real.exp (-(β * η k))) - Real.exp (-(β * η ℓ)) =
      Real.exp (-(β * (η ℓ + ε))) *
        (1 + Real.exp (β * ε) *
          (Real.exp (β * η ℓ) * (∑ k : ι, Real.exp (-(β * η k))) - 1)) := by
    have h1 : Real.exp (-(β * (η ℓ + ε))) * (Real.exp (β * ε) * Real.exp (β * η ℓ)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have : -(β * (η ℓ + ε)) + (β * ε + β * η ℓ) = 0 := by ring
      rw [this, Real.exp_zero]
    have h2 : Real.exp (-(β * (η ℓ + ε))) * Real.exp (β * ε) = Real.exp (-(β * η ℓ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(β * (η ℓ + ε))) +
          (∑ k : ι, Real.exp (-(β * η k))) - Real.exp (-(β * η ℓ))
        = Real.exp (-(β * (η ℓ + ε))) +
            1 * (∑ k : ι, Real.exp (-(β * η k))) - Real.exp (-(β * η ℓ)) := by ring
      _ = Real.exp (-(β * (η ℓ + ε))) +
            Real.exp (-(β * (η ℓ + ε))) * (Real.exp (β * ε) * Real.exp (β * η ℓ)) *
              (∑ k : ι, Real.exp (-(β * η k))) -
            Real.exp (-(β * (η ℓ + ε))) * Real.exp (β * ε) := by rw [h1, h2]
      _ = Real.exp (-(β * (η ℓ + ε))) *
            (1 + Real.exp (β * ε) *
              (Real.exp (β * η ℓ) * (∑ k : ι, Real.exp (-(β * η k))) - 1)) := by ring
  rw [hfactor, mul_inv, mul_comm (Real.exp (-(β * (η ℓ + ε))))⁻¹, mul_assoc,
    inv_mul_cancel₀ hpos.ne', mul_one]

/-- Counterexample to the literal minus sign printed in Eq. `eq:mont` (`main.tex:162`):
for `N = 2`, `η = 0`, `ε = -1`, `β = 1`, `ℓ = 0`, the literal RHS `(1 - e⁻¹)⁻¹` strictly exceeds
`1`, whereas the true Gibbs equilibrium probability is `(1 + e⁻¹)⁻¹ < 1`. -/
theorem not_eq_mont_minus_sign :
    let η : Fin 2 → ℝ := fun _ ↦ 0
    let ε : ℝ := -1
    let β : ℝ := 1
    let ℓ : Fin 2 := 0
    gibbsProb (totalEnergies η ε ℓ) β ℓ ≠
      (1 - Real.exp (β * ε) *
        (Real.exp (β * η ℓ) * (∑ k : Fin 2, Real.exp (-(β * η k))) - 1))⁻¹ ∧
      1 < (1 - Real.exp (β * ε) *
        (Real.exp (β * η ℓ) * (∑ k : Fin 2, Real.exp (-(β * η k))) - 1))⁻¹ := by
  dsimp only
  have hprob : gibbsProb (totalEnergies (fun _ ↦ 0) (-1) (0 : Fin 2)) 1 0 =
      (1 + Real.exp (-1))⁻¹ := by
    rw [gibbsProb_target_eq_inv_one_add]
    simp; norm_num
  have hrhs : (1 - Real.exp (1 * (-1)) *
      (Real.exp (1 * (0 : ℝ)) * (∑ k : Fin 2, Real.exp (-(1 * (0 : ℝ)))) - 1))⁻¹ =
      (1 - Real.exp (-1))⁻¹ := by
    simp; norm_num
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]; norm_num
  have hgt : 1 < (1 - Real.exp (-1))⁻¹ := by
    rw [one_lt_inv₀ (by linarith)]
    linarith
  have hlt : (1 + Real.exp (-1))⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]
    right; linarith
  rw [hprob, hrhs]
  exact ⟨ne_of_lt (lt_trans hlt hgt), hgt⟩

/-- For `β > 0`, a target state with larger auxiliary energy `η ℓ` has a smaller equilibrium
ground-state probability and a larger search error probability. -/
theorem gibbsProb_target_antitone_in_energy {η : ι → ℝ} {ε β : ℝ} (hβ : 0 < β)
    {ℓ₁ ℓ₂ : ι} (hη : η ℓ₁ ≤ η ℓ₂) :
    gibbsProb (totalEnergies η ε ℓ₂) β ℓ₂ ≤ gibbsProb (totalEnergies η ε ℓ₁) β ℓ₁ ∧
      errorProb (totalEnergies η ε ℓ₁) β ℓ₁ ≤ errorProb (totalEnergies η ε ℓ₂) β ℓ₂ := by
  have hS : 0 < ∑ k : ι, Real.exp (-(β * η k)) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨ℓ₁, Finset.mem_univ ℓ₁⟩
  have h1 : 0 < 1 + Real.exp (β * ε) *
      (Real.exp (β * η ℓ₁) * (∑ k : ι, Real.exp (-(β * η k))) - 1) := by
    have hge : Real.exp (-(β * η ℓ₁)) ≤ ∑ k : ι, Real.exp (-(β * η k)) :=
      Finset.single_le_sum (f := fun k ↦ Real.exp (-(β * η k)))
        (fun k _ ↦ (Real.exp_pos _).le) (Finset.mem_univ ℓ₁)
    have hmul : 1 ≤ Real.exp (β * η ℓ₁) * ∑ k : ι, Real.exp (-(β * η k)) := by
      calc (1 : ℝ) = Real.exp (β * η ℓ₁) * Real.exp (-(β * η ℓ₁)) := by
            rw [← Real.exp_add]; simp
        _ ≤ Real.exp (β * η ℓ₁) * ∑ k : ι, Real.exp (-(β * η k)) :=
            mul_le_mul_of_nonneg_left hge (Real.exp_pos _).le
    have hterm : 0 ≤ Real.exp (β * ε) *
        (Real.exp (β * η ℓ₁) * (∑ k : ι, Real.exp (-(β * η k))) - 1) :=
      mul_nonneg (Real.exp_pos _).le (by linarith)
    linarith
  have hmono : Real.exp (β * η ℓ₁) ≤ Real.exp (β * η ℓ₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hη hβ.le)
  have hden : 1 + Real.exp (β * ε) *
        (Real.exp (β * η ℓ₁) * (∑ k : ι, Real.exp (-(β * η k))) - 1) ≤
      1 + Real.exp (β * ε) *
        (Real.exp (β * η ℓ₂) * (∑ k : ι, Real.exp (-(β * η k))) - 1) := by
    have hm : Real.exp (β * η ℓ₁) * (∑ k : ι, Real.exp (-(β * η k))) ≤
        Real.exp (β * η ℓ₂) * (∑ k : ι, Real.exp (-(β * η k))) :=
      mul_le_mul_of_nonneg_right hmono hS.le
    have hsub : Real.exp (β * η ℓ₁) * (∑ k : ι, Real.exp (-(β * η k))) - 1 ≤
        Real.exp (β * η ℓ₂) * (∑ k : ι, Real.exp (-(β * η k))) - 1 := by linarith
    have := mul_le_mul_of_nonneg_left hsub (Real.exp_pos (β * ε)).le
    linarith
  have hprob : gibbsProb (totalEnergies η ε ℓ₂) β ℓ₂ ≤
      gibbsProb (totalEnergies η ε ℓ₁) β ℓ₁ := by
    rw [gibbsProb_target_eq_inv_one_add, gibbsProb_target_eq_inv_one_add]
    exact inv_anti₀ h1 hden
  exact ⟨hprob, by rw [errorProb_eq_one_sub, errorProb_eq_one_sub]; linarith⟩

end GibbsGroundProb

section DirichletForm

variable {ι : Type*} [Fintype ι]

/-- Equilibrium expectation `E_π[f] = ∑ k, p_k^{(eq)} f_k`. -/
noncomputable def gibbsMean (ε : ι → ℝ) (β : ℝ) (f : ι → ℝ) : ℝ :=
  ∑ k : ι, gibbsProb ε β k * f k

/-- Equilibrium variance `Var_π(f) = ∑ k, p_k^{(eq)} (f_k - E_π[f])^2`. -/
noncomputable def gibbsVar (ε : ι → ℝ) (β : ℝ) (f : ι → ℝ) : ℝ :=
  ∑ k : ι, gibbsProb ε β k * (f k - gibbsMean ε β f) ^ 2

/-- Reversible Dirichlet form `E(f, f) = (1/2) ∑_{k, l} p_l^{(eq)} v_{kl} (f_k - f_l)^2`. -/
noncomputable def dirichletForm (v : ι → ι → ℝ) (ε : ι → ℝ) (β : ℝ) (f : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : ι, ∑ l : ι, gibbsProb ε β l * v k l * (f k - f l) ^ 2

/-- Equation lemma for `gibbsMean`. -/
theorem gibbsMean_eq_sum (ε : ι → ℝ) (β : ℝ) (f : ι → ℝ) :
    gibbsMean ε β f = ∑ k : ι, gibbsProb ε β k * f k := by
  rfl

/-- Equation lemma for `gibbsVar`. -/
theorem gibbsVar_eq_sum (ε : ι → ℝ) (β : ℝ) (f : ι → ℝ) :
    gibbsVar ε β f = ∑ k : ι, gibbsProb ε β k * (f k - gibbsMean ε β f) ^ 2 := by
  rfl

/-- Equation lemma for `dirichletForm`. -/
theorem dirichletForm_eq_half_sum (v : ι → ι → ℝ) (ε : ι → ℝ) (β : ℝ) (f : ι → ℝ) :
    dirichletForm v ε β f =
      (1 / 2 : ℝ) * ∑ k : ι, ∑ l : ι, gibbsProb ε β l * v k l * (f k - f l) ^ 2 := by
  rfl

/-- Equilibrium variance is nonnegative. -/
theorem gibbsVar_nonneg (ε : ι → ℝ) (β : ℝ) (f : ι → ℝ) :
    0 ≤ gibbsVar ε β f :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (gibbsProb_nonneg ε β k) (sq_nonneg _)

/-- Equilibrium variance minimizes the weighted squared distance to any constant `c`. -/
theorem gibbsVar_le_sum_sq_sub_const [Nonempty ι] (ε : ι → ℝ) (β : ℝ) (f : ι → ℝ) (c : ℝ) :
    gibbsVar ε β f ≤ ∑ k : ι, gibbsProb ε β k * (f k - c) ^ 2 := by
  have hexp : ∑ k : ι, gibbsProb ε β k * (f k - c) ^ 2 =
      gibbsVar ε β f + (gibbsMean ε β f - c) ^ 2 := by
    have hsplit : ∀ k : ι, gibbsProb ε β k * (f k - c) ^ 2 =
        gibbsProb ε β k * (f k - gibbsMean ε β f) ^ 2 +
        2 * (gibbsMean ε β f - c) * (gibbsProb ε β k * (f k - gibbsMean ε β f)) +
        gibbsProb ε β k * (gibbsMean ε β f - c) ^ 2 := fun k ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have hzero : ∑ k : ι, gibbsProb ε β k * (f k - gibbsMean ε β f) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_gibbsProb, one_mul]
      rw [gibbsMean_eq_sum]; ring
    rw [hzero, sum_gibbsProb, gibbsVar_eq_sum]
    ring
  rw [hexp]
  linarith [sq_nonneg (gibbsMean ε β f - c)]

/-- Pairwise representation `Var_π(f) = (1/2) ∑_{k, l} π_k π_l (f_k - f_l)^2`. -/
theorem gibbsVar_eq_half_sum_pairs [Nonempty ι] (ε : ι → ℝ) (β : ℝ) (f : ι → ℝ) :
    gibbsVar ε β f =
      (1 / 2 : ℝ) * ∑ k : ι, ∑ l : ι,
        gibbsProb ε β k * gibbsProb ε β l * (f k - f l) ^ 2 := by
  have hterm : ∀ k l : ι,
      gibbsProb ε β k * gibbsProb ε β l * (f k - f l) ^ 2 =
      gibbsProb ε β k * gibbsProb ε β l * (f k - gibbsMean ε β f) ^ 2 -
        gibbsProb ε β k * gibbsProb ε β l *
          (2 * (f k - gibbsMean ε β f) * (f l - gibbsMean ε β f)) +
        gibbsProb ε β k * gibbsProb ε β l * (f l - gibbsMean ε β f) ^ 2 := fun k l ↦ by ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ k : ι, ∑ l : ι,
      gibbsProb ε β k * gibbsProb ε β l * (f k - gibbsMean ε β f) ^ 2 = gibbsVar ε β f := by
    rw [gibbsVar_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpull : ∑ l : ι, gibbsProb ε β k * gibbsProb ε β l * (f k - gibbsMean ε β f) ^ 2 =
        (∑ l : ι, gibbsProb ε β l) *
          (gibbsProb ε β k * (f k - gibbsMean ε β f) ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hpull, sum_gibbsProb, one_mul]
  have h2 : ∑ k : ι, ∑ l : ι,
      gibbsProb ε β k * gibbsProb ε β l * (f l - gibbsMean ε β f) ^ 2 = gibbsVar ε β f := by
    rw [Finset.sum_comm, gibbsVar_eq_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpull : ∑ k : ι, gibbsProb ε β k * gibbsProb ε β l * (f l - gibbsMean ε β f) ^ 2 =
        (∑ k : ι, gibbsProb ε β k) *
          (gibbsProb ε β l * (f l - gibbsMean ε β f) ^ 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hpull, sum_gibbsProb, one_mul]
  have hcross : ∑ k : ι, ∑ l : ι,
      gibbsProb ε β k * gibbsProb ε β l *
        (2 * (f k - gibbsMean ε β f) * (f l - gibbsMean ε β f)) = 0 := by
    have hz : ∑ l : ι, gibbsProb ε β l * (f l - gibbsMean ε β f) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_gibbsProb, one_mul]
      rw [gibbsMean_eq_sum]; ring
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hpull : ∑ l : ι, gibbsProb ε β k * gibbsProb ε β l *
          (2 * (f k - gibbsMean ε β f) * (f l - gibbsMean ε β f)) =
        (2 * gibbsProb ε β k * (f k - gibbsMean ε β f)) *
          ∑ l : ι, gibbsProb ε β l * (f l - gibbsMean ε β f) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hpull, hz, mul_zero]
  rw [h1, h2, hcross]; ring

/-- The Dirichlet form is nonnegative whenever off-diagonal rates are nonnegative. -/
theorem dirichletForm_nonneg {v : ι → ι → ℝ} (hv : ∀ k l, k ≠ l → 0 ≤ v k l)
    (ε : ι → ℝ) (β : ℝ) (f : ι → ℝ) :
    0 ≤ dirichletForm v ε β f := by
  classical
  rw [dirichletForm_eq_half_sum]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ ?_)
  by_cases h : k = l
  · subst h; simp
  · exact mul_nonneg (mul_nonneg (gibbsProb_nonneg ε β l) (hv k l h)) (sq_nonneg _)

/-- When all off-diagonal transition rates are strictly positive, `dirichletForm v ε β f = 0`
if and only if `f` is constant. -/
theorem dirichletForm_eq_zero_iff_const [Nonempty ι]
    {v : ι → ι → ℝ} (hv : ∀ k l, k ≠ l → 0 < v k l) (ε : ι → ℝ) (β : ℝ) (f : ι → ℝ) :
    dirichletForm v ε β f = 0 ↔ ∀ k l : ι, f k = f l := by
  classical
  constructor
  · intro h0 k l
    by_cases hkl : k = l
    · exact congrArg f hkl
    · rw [dirichletForm_eq_half_sum] at h0
      have hsum0 : ∑ i : ι, ∑ j : ι, gibbsProb ε β j * v i j * (f i - f j) ^ 2 = 0 := by
        linarith
      have hterm_nn : ∀ i : ι, 0 ≤ ∑ j : ι, gibbsProb ε β j * v i j * (f i - f j) ^ 2 := by
        intro i
        refine Finset.sum_nonneg fun j _ ↦ ?_
        by_cases hij : i = j
        · subst hij; simp
        · exact mul_nonneg (mul_nonneg (gibbsProb_nonneg ε β j) (hv i j hij).le) (sq_nonneg _)
      have hk0 : ∑ j : ι, gibbsProb ε β j * v k j * (f k - f j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i).mp hsum0 k (Finset.mem_univ k)
      have hinner_nn : ∀ j : ι, 0 ≤ gibbsProb ε β j * v k j * (f k - f j) ^ 2 := by
        intro j
        by_cases hkj : k = j
        · subst hkj; simp
        · exact mul_nonneg (mul_nonneg (gibbsProb_nonneg ε β j) (hv k j hkj).le) (sq_nonneg _)
      have hkl0 : gibbsProb ε β l * v k l * (f k - f l) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hinner_nn j).mp hk0 l (Finset.mem_univ l)
      have hcoeff : 0 < gibbsProb ε β l * v k l :=
        mul_pos (gibbsProb_pos ε β l) (hv k l hkl)
      have hsq0 : (f k - f l) ^ 2 = 0 := (mul_eq_zero.mp hkl0).resolve_left hcoeff.ne'
      linarith [sq_eq_zero_iff.mp hsq0]
  · intro hconst
    rw [dirichletForm_eq_half_sum]
    have hzero : ∀ k l : ι, gibbsProb ε β l * v k l * (f k - f l) ^ 2 = 0 := by
      intro k l; rw [hconst k l]; simp
    simp [hzero]

end DirichletForm

section ReversibleSpectralTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Similarity preserves characteristic polynomials: `charpoly Ã = charpoly A`. -/
theorem charpoly_symmetrizedMatrix (v : ι → ι → ℝ) (ε : ι → ℝ) (β : ℝ) :
    (symmetrizedMatrix v ε β).charpoly = (masterMatrix v).charpoly := by
  rw [symmetrizedMatrix_eq_conj]
  let u : (Matrix ι ι ℝ)ˣ :=
    ⟨symmScale ε β, symmScaleInv ε β,
      symmScale_mul_symmScaleInv ε β, symmScaleInv_mul_symmScale ε β⟩
  have hinv : symmScaleInv ε β = u.val⁻¹ :=
    (Matrix.inv_eq_left_inv (symmScaleInv_mul_symmScale ε β)).symm
  have hval : symmScale ε β = u.val := rfl
  rw [hinv, hval]
  exact Matrix.charpoly_units_conj' u (masterMatrix v)

/-- Gershgorin's circle theorem (column-disc version, Sec. 2): every real eigenvalue `μ` of
`masterMatrix v` (with `v_{kl} ≥ 0`, `v_{kk} = 0`) lies in `[-2 γ_l, 0]` for some state `l`. -/
theorem eigenvalue_bounds_of_gershgorin {v : ι → ι → ℝ}
    (hv : ∀ k l, k ≠ l → 0 ≤ v k l) (hv0 : ∀ k, v k k = 0)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue (Matrix.toLin' (masterMatrix v)) μ) :
    ∃ l : ι, -2 * exitRate v l ≤ μ ∧ μ ≤ 0 := by
  have hroot : (masterMatrix v)ᵀ.charpoly.IsRoot μ := by
    rw [Matrix.charpoly_transpose, ← Matrix.charpoly_toLin']
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hμ
  have hμT : Module.End.HasEigenvalue (Matrix.toLin' (masterMatrix v)ᵀ) μ := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hroot
  obtain ⟨l, hl⟩ := eigenvalue_mem_ball hμT
  refine ⟨l, ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq, Matrix.transpose_apply,
    masterMatrix_apply_diag_of_zero v (hv0 l)] at hl
  have hoff : ∑ j ∈ Finset.univ.erase l, ‖(masterMatrix v)ᵀ l j‖ = exitRate v l := by
    have hcongr : ∑ j ∈ Finset.univ.erase l, ‖(masterMatrix v)ᵀ l j‖ =
        ∑ j ∈ Finset.univ.erase l, v j l := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ l := Finset.ne_of_mem_erase hj
      rw [Matrix.transpose_apply, masterMatrix_apply_ne _ hne, Real.norm_of_nonneg (hv j l hne)]
    rw [hcongr, exitRate_eq_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), hv0 l, zero_add]
  rw [hoff, abs_le] at hl
  constructor <;> linarith

/-- Key quadratic-form identity: for `x_k = √(p_k^{(eq)}) f_k`,
`-(x ⬝ᵥ Ã *ᵥ x) = dirichletForm v ε β f`. -/
theorem neg_quadForm_symmetrizedMatrix_eq_dirichletForm [Nonempty ι]
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) (f : ι → ℝ) :
    -((fun k ↦ Real.sqrt (gibbsProb ε β k) * f k) ⬝ᵥ
        (symmetrizedMatrix v ε β *ᵥ fun k ↦ Real.sqrt (gibbsProb ε β k) * f k)) =
      dirichletForm v ε β f := by
  have hZpos : 0 < gibbsPartition ε β := gibbsPartition_pos ε β
  have hdb_pi : ∀ k l : ι, gibbsProb ε β l * v k l = gibbsProb ε β k * v l k := by
    intro k l
    rw [gibbsProb_eq_inv_mul_exp, gibbsProb_eq_inv_mul_exp]
    have h := (satisfiesDetailedBalance_iff.mp hdb) k l
    calc (gibbsPartition ε β)⁻¹ * Real.exp (-(β * ε l)) * v k l
        = (gibbsPartition ε β)⁻¹ * (v k l * Real.exp (-(β * ε l))) := by ring
      _ = (gibbsPartition ε β)⁻¹ * (v l k * Real.exp (-(β * ε k))) := by rw [h]
      _ = (gibbsPartition ε β)⁻¹ * Real.exp (-(β * ε k)) * v l k := by ring
  have hsqrt_prod : ∀ k l : ι,
      Real.sqrt (gibbsProb ε β k) * Real.exp (-(β / 2 * (ε l - ε k))) *
        Real.sqrt (gibbsProb ε β l) = gibbsProb ε β l := by
    intro k l
    have hpk := gibbsProb_eq_inv_mul_exp ε β k
    have hpl := gibbsProb_eq_inv_mul_exp ε β l
    have hsk : Real.sqrt (gibbsProb ε β k) =
        Real.sqrt (gibbsPartition ε β)⁻¹ * Real.exp (-(β / 2 * ε k)) := by
      rw [hpk, Real.sqrt_mul (inv_nonneg.mpr hZpos.le),
        show -(β * ε k) = -(β / 2 * ε k) + -(β / 2 * ε k) by ring,
        Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    have hsl : Real.sqrt (gibbsProb ε β l) =
        Real.sqrt (gibbsPartition ε β)⁻¹ * Real.exp (-(β / 2 * ε l)) := by
      rw [hpl, Real.sqrt_mul (inv_nonneg.mpr hZpos.le),
        show -(β * ε l) = -(β / 2 * ε l) + -(β / 2 * ε l) by ring,
        Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [hsk, hsl, hpl]
    have hsq : Real.sqrt (gibbsPartition ε β)⁻¹ * Real.sqrt (gibbsPartition ε β)⁻¹ =
        (gibbsPartition ε β)⁻¹ := Real.mul_self_sqrt (inv_nonneg.mpr hZpos.le)
    calc Real.sqrt (gibbsPartition ε β)⁻¹ * Real.exp (-(β / 2 * ε k)) *
          Real.exp (-(β / 2 * (ε l - ε k))) *
          (Real.sqrt (gibbsPartition ε β)⁻¹ * Real.exp (-(β / 2 * ε l)))
        = (Real.sqrt (gibbsPartition ε β)⁻¹ * Real.sqrt (gibbsPartition ε β)⁻¹) *
          (Real.exp (-(β / 2 * ε k)) * Real.exp (-(β / 2 * (ε l - ε k))) *
            Real.exp (-(β / 2 * ε l))) := by ring
      _ = (gibbsPartition ε β)⁻¹ * Real.exp (-(β * ε l)) := by
          rw [hsq, ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
  have hquad : (fun k ↦ Real.sqrt (gibbsProb ε β k) * f k) ⬝ᵥ
      (symmetrizedMatrix v ε β *ᵥ fun k ↦ Real.sqrt (gibbsProb ε β k) * f k) =
      ∑ k : ι, ∑ l : ι, gibbsProb ε β l * masterMatrix v k l * f k * f l := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [symmetrizedMatrix_apply]
    have hp := hsqrt_prod k l
    calc Real.sqrt (gibbsProb ε β k) * f k *
          (masterMatrix v k l * Real.exp (-(β / 2 * (ε l - ε k))) *
            (Real.sqrt (gibbsProb ε β l) * f l))
        = (Real.sqrt (gibbsProb ε β k) * Real.exp (-(β / 2 * (ε l - ε k))) *
            Real.sqrt (gibbsProb ε β l)) * masterMatrix v k l * f k * f l := by ring
      _ = gibbsProb ε β l * masterMatrix v k l * f k * f l := by rw [hp]
  rw [hquad]
  have hA : ∑ k : ι, ∑ l : ι, gibbsProb ε β l * masterMatrix v k l * f k * f l =
      (∑ k : ι, ∑ l : ι, gibbsProb ε β l * v k l * (f k * f l)) -
        ∑ l : ι, gibbsProb ε β l * exitRate v l * f l ^ 2 := by
    have hsplit : ∀ k l : ι,
        gibbsProb ε β l * masterMatrix v k l * f k * f l =
        gibbsProb ε β l * v k l * (f k * f l) -
          if k = l then gibbsProb ε β l * exitRate v l * f l ^ 2 else 0 := by
      intro k l
      rw [masterMatrix_apply]
      split_ifs with h
      · subst h; ring
      · ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Finset.sum_ite_eq']
  rw [hA]
  have hdiag : ∑ l : ι, gibbsProb ε β l * exitRate v l * f l ^ 2 =
      ∑ k : ι, ∑ l : ι, gibbsProb ε β l * v k l * f l ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [exitRate_eq_sum, Finset.mul_sum, Finset.sum_mul]
  have hsym : ∑ k : ι, ∑ l : ι, gibbsProb ε β l * v k l * f k ^ 2 =
      ∑ k : ι, ∑ l : ι, gibbsProb ε β l * v k l * f l ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hdb_pi l k]
  rw [dirichletForm_eq_half_sum]
  have hexpand : ∑ k : ι, ∑ l : ι, gibbsProb ε β l * v k l * (f k - f l) ^ 2 =
      (∑ k : ι, ∑ l : ι, gibbsProb ε β l * v k l * f k ^ 2) -
        2 * (∑ k : ι, ∑ l : ι, gibbsProb ε β l * v k l * (f k * f l)) +
        ∑ k : ι, ∑ l : ι, gibbsProb ε β l * v k l * f l ^ 2 := by
    have hterm : ∀ k l : ι, gibbsProb ε β l * v k l * (f k - f l) ^ 2 =
        gibbsProb ε β l * v k l * f k ^ 2 -
          2 * (gibbsProb ε β l * v k l * (f k * f l)) +
          gibbsProb ε β l * v k l * f l ^ 2 := fun k l ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, hsym, ← hdiag]
  ring

/-- The normalized square-root Gibbs vector `u₀_k = √(p_k^{(eq)})` is a unit null vector of `Ã`. -/
theorem symmetrizedMatrix_mulVec_sqrt_gibbsProb [Nonempty ι]
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) :
    symmetrizedMatrix v ε β *ᵥ (fun k ↦ Real.sqrt (gibbsProb ε β k)) = 0 ∧
      (fun k ↦ Real.sqrt (gibbsProb ε β k)) ⬝ᵥ (fun k ↦ Real.sqrt (gibbsProb ε β k)) = 1 := by
  have hZpos : 0 < gibbsPartition ε β := gibbsPartition_pos ε β
  have hu : (fun k ↦ Real.sqrt (gibbsProb ε β k)) =
      Real.sqrt (gibbsPartition ε β)⁻¹ • (symmScaleInv ε β *ᵥ (fun k ↦ Real.exp (-(β * ε k)))) := by
    ext k
    rw [Pi.smul_apply, smul_eq_mul, symmScaleInv_mulVec, gibbsProb_eq_inv_mul_exp,
      Real.sqrt_mul (inv_nonneg.mpr hZpos.le),
      show -(β * ε k) = -(β / 2 * ε k) + -(β / 2 * ε k) by ring,
      Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    congr 1
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  constructor
  · rw [hu, Matrix.mulVec_smul, symmetrizedMatrix_eq_conj, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, Matrix.mul_assoc, symmScale_mul_symmScaleInv, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, masterMatrix_mulVec_exp_eq_zero hdb, Matrix.mulVec_zero, smul_zero]
  · simp only [dotProduct]
    have hsq : ∀ k : ι, Real.sqrt (gibbsProb ε β k) * Real.sqrt (gibbsProb ε β k) =
        gibbsProb ε β k := fun k ↦ Real.mul_self_sqrt (gibbsProb_nonneg ε β k)
    simp_rw [hsq]
    exact sum_gibbsProb ε β

/-- Every quadratic form `x ⬝ᵥ Ã *ᵥ x` is nonpositive when off-diagonal rates are nonnegative. -/
theorem quadForm_symmetrizedMatrix_nonpos [Nonempty ι]
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 ≤ v k l) (hdb : SatisfiesDetailedBalance v ε β) (x : ι → ℝ) :
    x ⬝ᵥ (symmetrizedMatrix v ε β *ᵥ x) ≤ 0 := by
  let f : ι → ℝ := fun k ↦ x k / Real.sqrt (gibbsProb ε β k)
  have hx : x = fun k ↦ Real.sqrt (gibbsProb ε β k) * f k := by
    ext k
    have hpos : Real.sqrt (gibbsProb ε β k) ≠ 0 :=
      (Real.sqrt_pos.mpr (gibbsProb_pos ε β k)).ne'
    simp [f, mul_div_cancel₀ _ hpos]
  rw [hx]
  have h := neg_quadForm_symmetrizedMatrix_eq_dirichletForm hdb f
  have hnn := dirichletForm_nonneg hv ε β f
  linarith

/-- All eigenvalues of `symmetrizedMatrix v ε β` are nonpositive (`≤ 0`). -/
theorem symmetrizedMatrix_eigenvalues_nonpos [Nonempty ι]
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 ≤ v k l) (hdb : SatisfiesDetailedBalance v ε β) (i : ι) :
    (symmetrizedMatrix_isHermitian hdb).eigenvalues i ≤ 0 := by
  have hÃ := symmetrizedMatrix_isHermitian hdb
  rw [hÃ.eigenvalues_eq i]
  simpa using quadForm_symmetrizedMatrix_nonpos hv hdb (hÃ.eigenvectorBasis i)

/-- The sorted eigenvalues `eigenvalues₀` of `symmetrizedMatrix` are all nonpositive, and the
largest eigenvalue `eigenvalues₀ 0` equals `0`. -/
theorem symmetrizedMatrix_eigenvalues₀_zero [Nonempty ι]
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 ≤ v k l) (hdb : SatisfiesDetailedBalance v ε β) :
    (∀ j : Fin (Fintype.card ι), (symmetrizedMatrix_isHermitian hdb).eigenvalues₀ j ≤ 0) ∧
      (symmetrizedMatrix_isHermitian hdb).eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 0 := by
  have hÃ := symmetrizedMatrix_isHermitian hdb
  have hle : ∀ j : Fin (Fintype.card ι), hÃ.eigenvalues₀ j ≤ 0 := by
    intro j
    have hmem : hÃ.eigenvalues₀ j ∈ Set.range hÃ.eigenvalues := by
      have h1 : (hÃ.eigenvalues₀ j : ℝ) ∈
          Multiset.map (RCLike.ofReal ∘ hÃ.eigenvalues₀) Finset.univ.val :=
        Multiset.mem_map.mpr ⟨j, Finset.mem_val.mpr (Finset.mem_univ j), rfl⟩
      rw [← hÃ.roots_charpoly_eq_eigenvalues₀, hÃ.roots_charpoly_eq_eigenvalues] at h1
      obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp h1
      exact ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hmem
    rw [← hi]
    exact symmetrizedMatrix_eigenvalues_nonpos hv hdb i
  refine ⟨hle, le_antisymm (hle _) ?_⟩
  obtain ⟨hnull, hnorm⟩ := symmetrizedMatrix_mulVec_sqrt_gibbsProb hdb
  have hne : (fun k ↦ Real.sqrt (gibbsProb ε β k)) ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hnorm
    norm_num at hnorm
  have hroot0 : (symmetrizedMatrix v ε β).charpoly.IsRoot (0 : ℝ) := by
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨by simp [Matrix.toLin'_apply, hnull], hne⟩
  have hmem0 : (0 : ℝ) ∈ (symmetrizedMatrix v ε β).charpoly.roots := by
    rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    exact hroot0
  rw [hÃ.roots_charpoly_eq_eigenvalues₀] at hmem0
  obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem0
  have hj' : hÃ.eigenvalues₀ j = 0 := hj
  calc (0 : ℝ) = hÃ.eigenvalues₀ j := hj'.symm
    _ ≤ hÃ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := hÃ.eigenvalues₀_antitone (Fin.zero_le j)

/-- When off-diagonal transition rates are strictly positive, the kernel of `Ã` is 1-dimensional,
spanned by `k ↦ √(p_k^{(eq)})`. -/
theorem symmetrizedMatrix_mulVec_eq_zero_iff [Nonempty ι]
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 < v k l) (hdb : SatisfiesDetailedBalance v ε β) (x : ι → ℝ) :
    symmetrizedMatrix v ε β *ᵥ x = 0 ↔
      ∃ c : ℝ, x = c • fun k ↦ Real.sqrt (gibbsProb ε β k) := by
  constructor
  · intro hx
    let f : ι → ℝ := fun k ↦ x k / Real.sqrt (gibbsProb ε β k)
    have hxf : x = fun k ↦ Real.sqrt (gibbsProb ε β k) * f k := by
      ext k
      have hpos : Real.sqrt (gibbsProb ε β k) ≠ 0 :=
        (Real.sqrt_pos.mpr (gibbsProb_pos ε β k)).ne'
      simp [f, mul_div_cancel₀ _ hpos]
    have hd0 : dirichletForm v ε β f = 0 := by
      rw [← neg_quadForm_symmetrizedMatrix_eq_dirichletForm hdb f, ← hxf, hx, dotProduct_zero,
        neg_zero]
    have hconst := (dirichletForm_eq_zero_iff_const hv ε β f).mp hd0
    obtain ⟨k₀⟩ := ‹Nonempty ι›
    refine ⟨f k₀, ?_⟩
    ext k
    rw [hxf]
    simp [Pi.smul_apply, smul_eq_mul, hconst k k₀, mul_comm]
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, (symmetrizedMatrix_mulVec_sqrt_gibbsProb hdb).1, smul_zero]

/-- Uniqueness of the stationary Gibbs distribution (Sec. 2 / Perron–Frobenius): when `v_{kl} > 0`
for all `k ≠ l` and detailed balance holds, `p = gibbsProb ε β` is the unique normalized solution
to `A p = 0`. -/
theorem masterMatrix_unique_stationary [Nonempty ι]
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 < v k l) (hdb : SatisfiesDetailedBalance v ε β)
    {p : ι → ℝ} (hp : masterMatrix v *ᵥ p = 0) (hsum : ∑ k : ι, p k = 1) :
    p = gibbsProb ε β := by
  let x : ι → ℝ := symmScaleInv ε β *ᵥ p
  have hx0 : symmetrizedMatrix v ε β *ᵥ x = 0 := by
    rw [symmetrizedMatrix_eq_conj]
    simp only [x, Matrix.mulVec_mulVec, Matrix.mul_assoc, symmScale_mul_symmScaleInv,
      Matrix.mul_one]
    rw [← Matrix.mulVec_mulVec, hp, Matrix.mulVec_zero]
  obtain ⟨c, hc⟩ := (symmetrizedMatrix_mulVec_eq_zero_iff hv hdb x).mp hx0
  have hp_eq : p = (c * Real.sqrt (gibbsPartition ε β)) • gibbsProb ε β := by
    have h1 : p = symmScale ε β *ᵥ x := by
      simp only [x, Matrix.mulVec_mulVec, symmScale_mul_symmScaleInv, Matrix.one_mulVec]
    rw [h1, hc, Matrix.mulVec_smul]
    ext k
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, symmScale_mulVec]
    have hZpos : 0 < gibbsPartition ε β := gibbsPartition_pos ε β
    have hpk := gibbsProb_eq_inv_mul_exp ε β k
    have hsk : Real.sqrt (gibbsProb ε β k) =
        (Real.sqrt (gibbsPartition ε β))⁻¹ * Real.exp (-(β / 2 * ε k)) := by
      rw [hpk, Real.sqrt_mul (inv_nonneg.mpr hZpos.le), Real.sqrt_inv,
        show -(β * ε k) = -(β / 2 * ε k) + -(β / 2 * ε k) by ring,
        Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    rw [hsk, hpk]
    have hsq : Real.sqrt (gibbsPartition ε β) * (gibbsPartition ε β)⁻¹ =
        (Real.sqrt (gibbsPartition ε β))⁻¹ := by
      have hne : Real.sqrt (gibbsPartition ε β) ≠ 0 := (Real.sqrt_pos.mpr hZpos).ne'
      field_simp [hne, hZpos.ne']
      exact Real.sq_sqrt hZpos.le
    calc c * (Real.exp (-(β / 2 * ε k)) *
          ((Real.sqrt (gibbsPartition ε β))⁻¹ * Real.exp (-(β / 2 * ε k))))
        = c * (Real.sqrt (gibbsPartition ε β))⁻¹ *
            (Real.exp (-(β / 2 * ε k)) * Real.exp (-(β / 2 * ε k))) := by ring
      _ = c * (Real.sqrt (gibbsPartition ε β) * (gibbsPartition ε β)⁻¹) *
            Real.exp (-(β * ε k)) := by
          rw [hsq, ← Real.exp_add]
          congr 2; ring
      _ = c * Real.sqrt (gibbsPartition ε β) *
            ((gibbsPartition ε β)⁻¹ * Real.exp (-(β * ε k))) := by ring
  have hc_one : c * Real.sqrt (gibbsPartition ε β) = 1 := by
    have hs := congrArg (fun q : ι → ℝ ↦ ∑ k : ι, q k) hp_eq
    rw [hsum] at hs
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_gibbsProb, mul_one] at hs
    exact hs.symm
  rw [hp_eq, hc_one, one_smul]

/-- The second largest eigenvalue `α₂` of a detailed-balance master matrix (`Fintype.card ι ≥ 2`),
defined via the sorted eigenvalues `eigenvalues₀` of the symmetric matrix `Ã`. -/
noncomputable def secondEigenvalue {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) (hN : 2 ≤ Fintype.card ι) : ℝ :=
  (symmetrizedMatrix_isHermitian hdb).eigenvalues₀ ⟨1, by omega⟩

/-- The exponential relaxation time `τ_rlx = 1 / |α₂| = (-α₂)⁻¹` (Sec. 2 & App. B). -/
noncomputable def relaxationTime {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) (hN : 2 ≤ Fintype.card ι) : ℝ :=
  (-secondEigenvalue hdb hN)⁻¹

/-- Equation lemma for `secondEigenvalue`. -/
theorem secondEigenvalue_eq {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) (hN : 2 ≤ Fintype.card ι) :
    secondEigenvalue hdb hN = (symmetrizedMatrix_isHermitian hdb).eigenvalues₀ ⟨1, by omega⟩ := by
  rfl

/-- Equation lemma for `relaxationTime`. -/
theorem relaxationTime_eq {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) (hN : 2 ≤ Fintype.card ι) :
    relaxationTime hdb hN = (-secondEigenvalue hdb hN)⁻¹ := by
  rfl

/-- Under strictly positive off-diagonal transition rates, `α₁ = 0` is a simple eigenvalue, so
every sorted eigenvalue `eigenvalues₀ j` with `j ≥ 1` is strictly negative (`α₂ < 0`). -/
theorem symmetrizedMatrix_eigenvalues₀_lt_zero
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 < v k l) (hdb : SatisfiesDetailedBalance v ε β)
    {j : Fin (Fintype.card ι)} (hj : 0 < j.val) :
    (symmetrizedMatrix_isHermitian hdb).eigenvalues₀ j < 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hÃ := symmetrizedMatrix_isHermitian hdb
  have hnn : ∀ k l, k ≠ l → 0 ≤ v k l := fun k l h ↦ (hv k l h).le
  have hle : hÃ.eigenvalues₀ j ≤ 0 := (symmetrizedMatrix_eigenvalues₀_zero hnn hdb).1 j
  refine lt_of_le_of_ne hle ?_
  intro heq
  have h0 : hÃ.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 0 :=
    (symmetrizedMatrix_eigenvalues₀_zero hnn hdb).2
  have hcount_ge : 2 ≤ (Finset.univ.filter fun m : Fin (Fintype.card ι) ↦
      hÃ.eigenvalues₀ m = 0).card := by
    have hsub : ({⟨0, Fintype.card_pos⟩, j} : Finset (Fin (Fintype.card ι))) ⊆
        Finset.univ.filter fun m ↦ hÃ.eigenvalues₀ m = 0 := by
      intro m hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hm with rfl | rfl
      · exact h0
      · exact heq
    have hne : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card ι)) ≠ j := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    calc 2 = ({⟨0, Fintype.card_pos⟩, j} : Finset (Fin (Fintype.card ι))).card := by
          rw [Finset.card_pair hne]
      _ ≤ _ := Finset.card_le_card hsub
  have hcount_eq : (Finset.univ.filter fun m : Fin (Fintype.card ι) ↦
      hÃ.eigenvalues₀ m = 0).card =
      (Finset.univ.filter fun i : ι ↦ hÃ.eigenvalues i = 0).card := by
    have hroots : Multiset.map hÃ.eigenvalues₀ Finset.univ.val =
        Multiset.map hÃ.eigenvalues Finset.univ.val := by
      have h1 := hÃ.roots_charpoly_eq_eigenvalues₀
      have h2 := hÃ.roots_charpoly_eq_eigenvalues
      have h1' : (symmetrizedMatrix v ε β).charpoly.roots =
          Multiset.map hÃ.eigenvalues₀ Finset.univ.val := by
        simpa using h1
      have h2' : (symmetrizedMatrix v ε β).charpoly.roots =
          Multiset.map hÃ.eigenvalues Finset.univ.val := by
        simpa using h2
      rw [← h1', h2']
    have hcnt := congrArg (Multiset.count (0 : ℝ)) hroots
    have hL : Multiset.count (0 : ℝ) (Multiset.map hÃ.eigenvalues₀ Finset.univ.val) =
        (Finset.univ.filter fun m : Fin (Fintype.card ι) ↦ hÃ.eigenvalues₀ m = 0).card := by
      rw [Multiset.count_map]
      simp [Finset.card_def, Finset.filter_val, eq_comm]
    have hR : Multiset.count (0 : ℝ) (Multiset.map hÃ.eigenvalues Finset.univ.val) =
        (Finset.univ.filter fun i : ι ↦ hÃ.eigenvalues i = 0).card := by
      rw [Multiset.count_map]
      simp [Finset.card_def, Finset.filter_val, eq_comm]
    linarith
  rw [hcount_eq] at hcount_ge
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ :=
    Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by norm_num) hcount_ge)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
  have hker1 : symmetrizedMatrix v ε β *ᵥ (hÃ.eigenvectorBasis i₁) = 0 := by
    rw [hÃ.mulVec_eigenvectorBasis i₁, hi₁, zero_smul]
  have hker2 : symmetrizedMatrix v ε β *ᵥ (hÃ.eigenvectorBasis i₂) = 0 := by
    rw [hÃ.mulVec_eigenvectorBasis i₂, hi₂, zero_smul]
  obtain ⟨c₁, hc₁⟩ := (symmetrizedMatrix_mulVec_eq_zero_iff hv hdb _).mp hker1
  obtain ⟨c₂, hc₂⟩ := (symmetrizedMatrix_mulVec_eq_zero_iff hv hdb _).mp hker2
  have horth : ⟪hÃ.eigenvectorBasis i₁, hÃ.eigenvectorBasis i₂⟫_ℝ = 0 :=
    hÃ.eigenvectorBasis.orthonormal.2 hne
  have hnorm1 : ⟪hÃ.eigenvectorBasis i₁, hÃ.eigenvectorBasis i₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hÃ.eigenvectorBasis.orthonormal.1 i₁, one_pow]
  have hnorm2 : ⟪hÃ.eigenvectorBasis i₂, hÃ.eigenvectorBasis i₂⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hÃ.eigenvectorBasis.orthonormal.1 i₂, one_pow]
  have hinner_dot : ∀ a b : EuclideanSpace ℝ ι, ⟪a, b⟫_ℝ = (⇑a) ⬝ᵥ (⇑b) := fun a b ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  rw [hinner_dot, hc₁, hc₂, smul_dotProduct, dotProduct_smul,
    (symmetrizedMatrix_mulVec_sqrt_gibbsProb hdb).2, smul_eq_mul, smul_eq_mul, mul_one] at horth
  rw [hinner_dot, hc₁, smul_dotProduct, dotProduct_smul,
    (symmetrizedMatrix_mulVec_sqrt_gibbsProb hdb).2, smul_eq_mul, smul_eq_mul, mul_one] at hnorm1
  rw [hinner_dot, hc₂, smul_dotProduct, dotProduct_smul,
    (symmetrizedMatrix_mulVec_sqrt_gibbsProb hdb).2, smul_eq_mul, smul_eq_mul, mul_one] at hnorm2
  rcases mul_eq_zero.mp horth with hc1z | hc2z
  · rw [hc1z, zero_mul] at hnorm1; norm_num at hnorm1
  · rw [hc2z, zero_mul] at hnorm2; norm_num at hnorm2

/-- Under strictly positive off-diagonal transition rates, `α₂ < 0`. -/
theorem secondEigenvalue_lt_zero
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 < v k l) (hdb : SatisfiesDetailedBalance v ε β)
    (hN : 2 ≤ Fintype.card ι) :
    secondEigenvalue hdb hN < 0 :=
  symmetrizedMatrix_eigenvalues₀_lt_zero hv hdb (j := ⟨1, by omega⟩) (by norm_num)

/-- Under strictly positive off-diagonal transition rates, `relaxationTime > 0`. -/
theorem relaxationTime_pos
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 < v k l) (hdb : SatisfiesDetailedBalance v ε β)
    (hN : 2 ≤ Fintype.card ι) :
    0 < relaxationTime hdb hN :=
  inv_pos.mpr (neg_pos.mpr (secondEigenvalue_lt_zero hv hdb hN))

/-- `secondEigenvalue` and `relaxationTime` are invariant under relabeling states by a bijection
`σ : κ ≃ ι`. -/
theorem secondEigenvalue_comp_equiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hdb : SatisfiesDetailedBalance v ε β) (σ : κ ≃ ι)
    (hNι : 2 ≤ Fintype.card ι) (hNκ : 2 ≤ Fintype.card κ) :
    let hdb' : SatisfiesDetailedBalance (fun i j ↦ v (σ i) (σ j)) (ε ∘ σ) β :=
      satisfiesDetailedBalance_iff.mpr fun i j ↦ (satisfiesDetailedBalance_iff.mp hdb) (σ i) (σ j)
    secondEigenvalue hdb' hNκ = secondEigenvalue hdb hNι ∧
      relaxationTime hdb' hNκ = relaxationTime hdb hNι := by
  intro hdb'
  have hsub : symmetrizedMatrix (fun i j ↦ v (σ i) (σ j)) (ε ∘ σ) β =
      (symmetrizedMatrix v ε β).submatrix σ σ := by
    ext i j
    rw [symmetrizedMatrix_apply, Matrix.submatrix_apply, symmetrizedMatrix_apply,
      ← masterMatrix_submatrix_equiv, Matrix.submatrix_apply]
    rfl
  have hcp : (symmetrizedMatrix (fun i j ↦ v (σ i) (σ j)) (ε ∘ σ) β).charpoly =
      (symmetrizedMatrix v ε β).charpoly := by
    rw [hsub]
    exact Matrix.charpoly_reindex σ.symm (symmetrizedMatrix v ε β)
  have hÃ := symmetrizedMatrix_isHermitian hdb
  have hÃ' := symmetrizedMatrix_isHermitian hdb'
  have hlist : List.ofFn hÃ'.eigenvalues₀ = List.ofFn hÃ.eigenvalues₀ := by
    rw [← hÃ'.sort_roots_charpoly_eq_eigenvalues₀, ← hÃ.sort_roots_charpoly_eq_eigenvalues₀, hcp]
  have heq : secondEigenvalue hdb' hNκ = secondEigenvalue hdb hNι := by
    have h1 : (List.ofFn hÃ'.eigenvalues₀)[1]'(by simp; omega) =
        (List.ofFn hÃ.eigenvalues₀)[1]'(by simp; omega) := by
      simp [hlist]
    simpa [secondEigenvalue, List.getElem_ofFn] using h1
  exact ⟨heq, by unfold relaxationTime; rw [heq]⟩

/-- Variational upper bound on `-α₂` (Rayleigh quotient): for any `f : ι → ℝ`,
`(-α₂) * Var_π(f) ≤ E(f, f)`. -/
theorem neg_secondEigenvalue_le_rayleigh
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 < v k l) (hdb : SatisfiesDetailedBalance v ε β)
    (hN : 2 ≤ Fintype.card ι) (f : ι → ℝ) :
    (-secondEigenvalue hdb hN) * gibbsVar ε β f ≤ dirichletForm v ε β f := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hÃ := symmetrizedMatrix_isHermitian hdb
  let g : ι → ℝ := fun k ↦ f k - gibbsMean ε β f
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 fun k ↦ Real.sqrt (gibbsProb ε β k) * g k
  have hdir_g : dirichletForm v ε β g = dirichletForm v ε β f := by
    rw [dirichletForm_eq_half_sum, dirichletForm_eq_half_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [g]; ring
  have hvar_eq : gibbsVar ε β f = ∑ i : ι, ((hÃ.eigenvectorBasis).repr x i) ^ 2 := by
    have hnorm : ‖x‖ ^ 2 = ∑ k : ι, gibbsProb ε β k * (g k) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (gibbsProb_nonneg ε β k)]
    have hrepr : ‖(hÃ.eigenvectorBasis).repr x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [(hÃ.eigenvectorBasis).repr.norm_map x]
    rw [EuclideanSpace.norm_sq_eq] at hrepr
    simp_rw [Real.norm_eq_abs, sq_abs] at hrepr
    rw [gibbsVar_eq_sum, ← hnorm, ← hrepr]
  have hquad_repr : -(⇑x ⬝ᵥ (symmetrizedMatrix v ε β *ᵥ ⇑x)) =
      ∑ i : ι, (-hÃ.eigenvalues i) * ((hÃ.eigenvectorBasis).repr x i) ^ 2 := by
    have hsum_x : x = ∑ i : ι, ((hÃ.eigenvectorBasis).repr x i) • hÃ.eigenvectorBasis i :=
      ((hÃ.eigenvectorBasis).sum_repr x).symm
    have hsum_vec : (⇑x : ι → ℝ) =
        ∑ i : ι, ((hÃ.eigenvectorBasis).repr x i) • ⇑(hÃ.eigenvectorBasis i) := by
      ext k
      have hk := congrFun (congrArg WithLp.ofLp hsum_x) k
      simpa using hk
    have hAx : symmetrizedMatrix v ε β *ᵥ ⇑x =
        ∑ i : ι, (hÃ.eigenvalues i * (hÃ.eigenvectorBasis).repr x i) •
          ⇑(hÃ.eigenvectorBasis i) := by
      conv_lhs => rw [hsum_vec]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, hÃ.mulVec_eigenvectorBasis i, smul_smul, mul_comm]
    rw [hAx]
    conv_lhs => arg 1; arg 1; rw [hsum_vec]
    rw [sum_dotProduct]
    simp_rw [dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have horth : ∀ i j : ι, (⇑(hÃ.eigenvectorBasis i)) ⬝ᵥ (⇑(hÃ.eigenvectorBasis j)) =
        if i = j then 1 else 0 := fun i j ↦ by
      have hinner : (⇑(hÃ.eigenvectorBasis i)) ⬝ᵥ (⇑(hÃ.eigenvectorBasis j)) =
          ⟪hÃ.eigenvectorBasis i, hÃ.eigenvectorBasis j⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
      rw [hinner]
      split_ifs with h
      · subst h; rw [real_inner_self_eq_norm_sq, hÃ.eigenvectorBasis.orthonormal.1 i, one_pow]
      · exact hÃ.eigenvectorBasis.orthonormal.2 h
    simp_rw [horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hdir_g, ← neg_quadForm_symmetrizedMatrix_eq_dirichletForm hdb g]
  change (-secondEigenvalue hdb hN) * gibbsVar ε β f ≤ -(⇑x ⬝ᵥ (symmetrizedMatrix v ε β *ᵥ ⇑x))
  rw [hvar_eq, hquad_repr, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi0 : hÃ.eigenvalues i = 0
  · have hker : symmetrizedMatrix v ε β *ᵥ (hÃ.eigenvectorBasis i) = 0 := by
      rw [hÃ.mulVec_eigenvectorBasis i, hi0, zero_smul]
    obtain ⟨c, hc⟩ := (symmetrizedMatrix_mulVec_eq_zero_iff hv hdb _).mp hker
    have hrepr0 : (hÃ.eigenvectorBasis).repr x i = 0 := by
      rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, hc, dotProduct_smul, smul_eq_mul]
      have hdot : (⇑x) ⬝ᵥ (fun k ↦ Real.sqrt (gibbsProb ε β k)) = 0 := by
        simp only [dotProduct, x, g]
        have hterm : ∀ k : ι,
            Real.sqrt (gibbsProb ε β k) * (f k - gibbsMean ε β f) *
              Real.sqrt (gibbsProb ε β k) =
            gibbsProb ε β k * f k - gibbsProb ε β k * gibbsMean ε β f := fun k ↦ by
          have hs := Real.mul_self_sqrt (gibbsProb_nonneg ε β k)
          calc Real.sqrt (gibbsProb ε β k) * (f k - gibbsMean ε β f) *
                Real.sqrt (gibbsProb ε β k)
              = (Real.sqrt (gibbsProb ε β k) * Real.sqrt (gibbsProb ε β k)) *
                  (f k - gibbsMean ε β f) := by ring
            _ = gibbsProb ε β k * (f k - gibbsMean ε β f) := by rw [hs]
            _ = gibbsProb ε β k * f k - gibbsProb ε β k * gibbsMean ε β f := by ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_gibbsProb, one_mul]
        rw [gibbsMean_eq_sum]; ring
      rw [hdot, mul_zero]
    rw [hrepr0]; simp
  · have hmem : hÃ.eigenvalues i ∈
        Multiset.map (RCLike.ofReal (K := ℝ) ∘ hÃ.eigenvalues₀) Finset.univ.val := by
      rw [← hÃ.roots_charpoly_eq_eigenvalues₀, hÃ.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
    obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hmem
    have hj' : hÃ.eigenvalues₀ j = hÃ.eigenvalues i := hj
    have hjpos : 0 < j.val := by
      by_contra h0
      have hjz : j = ⟨0, Fintype.card_pos⟩ := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hjz, (symmetrizedMatrix_eigenvalues₀_zero (fun k l h ↦ (hv k l h).le) hdb).2] at hj'
      exact hi0 hj'.symm
    have hle : hÃ.eigenvalues i ≤ secondEigenvalue hdb hN := by
      rw [← hj', secondEigenvalue]
      exact hÃ.eigenvalues₀_antitone (show (⟨1, by omega⟩ : Fin (Fintype.card ι)) ≤ j by
        exact Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hjpos))
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Poincaré inequality implies a spectral gap lower bound and relaxation time upper bound:
if `Var_π(f) ≤ C * E(f, f)` for all `f : ι → ℝ` (with `C > 0`), then `-α₂ ≥ C⁻¹` and `τ_rlx ≤ C`. -/
theorem poincare_implies_relaxationTime_le
    {v : ι → ι → ℝ} {ε : ι → ℝ} {β : ℝ}
    (hv : ∀ k l, k ≠ l → 0 < v k l) (hdb : SatisfiesDetailedBalance v ε β)
    (hN : 2 ≤ Fintype.card ι) {C : ℝ} (hC : 0 < C)
    (hpoinc : ∀ f : ι → ℝ, gibbsVar ε β f ≤ C * dirichletForm v ε β f) :
    C⁻¹ ≤ -secondEigenvalue hdb hN ∧ relaxationTime hdb hN ≤ C := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hÃ := symmetrizedMatrix_isHermitian hdb
  have hmem : secondEigenvalue hdb hN ∈
      Multiset.map (RCLike.ofReal (K := ℝ) ∘ hÃ.eigenvalues) Finset.univ.val := by
    rw [← hÃ.roots_charpoly_eq_eigenvalues, hÃ.roots_charpoly_eq_eigenvalues₀]
    exact Multiset.mem_map.mpr ⟨⟨1, by omega⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
  obtain ⟨i₂, _, hi₂⟩ := Multiset.mem_map.mp hmem
  have hi₂' : hÃ.eigenvalues i₂ = secondEigenvalue hdb hN := hi₂
  let u : EuclideanSpace ℝ ι := hÃ.eigenvectorBasis i₂
  let f : ι → ℝ := fun k ↦ u k / Real.sqrt (gibbsProb ε β k)
  have hu_eq : (⇑u : ι → ℝ) = fun k ↦ Real.sqrt (gibbsProb ε β k) * f k := by
    ext k
    have hpos : Real.sqrt (gibbsProb ε β k) ≠ 0 :=
      (Real.sqrt_pos.mpr (gibbsProb_pos ε β k)).ne'
    simp [f, mul_div_cancel₀ _ hpos]
  have hmean : gibbsMean ε β f = 0 := by
    have hu0_null := (symmetrizedMatrix_mulVec_sqrt_gibbsProb hdb).1
    have hdot : (fun k ↦ Real.sqrt (gibbsProb ε β k)) ⬝ᵥ (symmetrizedMatrix v ε β *ᵥ ⇑u) = 0 := by
      have hsym := symmetrizedMatrix_isSymm hdb
      calc (fun k ↦ Real.sqrt (gibbsProb ε β k)) ⬝ᵥ (symmetrizedMatrix v ε β *ᵥ ⇑u)
          = ((fun k ↦ Real.sqrt (gibbsProb ε β k)) ᵥ* symmetrizedMatrix v ε β) ⬝ᵥ ⇑u :=
              Matrix.dotProduct_mulVec _ _ _
        _ = ((symmetrizedMatrix v ε β)ᵀ *ᵥ (fun k ↦ Real.sqrt (gibbsProb ε β k))) ⬝ᵥ ⇑u := by
              rw [Matrix.mulVec_transpose]
        _ = 0 := by rw [hsym.eq, hu0_null, zero_dotProduct]
    have heig : symmetrizedMatrix v ε β *ᵥ ⇑u = secondEigenvalue hdb hN • ⇑u := by
      rw [← hi₂']; exact hÃ.mulVec_eigenvectorBasis i₂
    rw [heig, dotProduct_smul, smul_eq_mul] at hdot
    have hne : secondEigenvalue hdb hN ≠ 0 := (secondEigenvalue_lt_zero hv hdb hN).ne
    have hdot0 : (fun k ↦ Real.sqrt (gibbsProb ε β k)) ⬝ᵥ ⇑u = 0 :=
      (mul_eq_zero.mp hdot).resolve_left hne
    rw [gibbsMean_eq_sum]
    have hterm : ∀ k : ι, gibbsProb ε β k * f k = Real.sqrt (gibbsProb ε β k) * u k := fun k ↦ by
      have hpos : Real.sqrt (gibbsProb ε β k) ≠ 0 :=
        (Real.sqrt_pos.mpr (gibbsProb_pos ε β k)).ne'
      simp only [f]
      field_simp [hpos]
      rw [Real.sq_sqrt (gibbsProb_nonneg ε β k), mul_comm]
    simp_rw [hterm]
    exact hdot0
  have hvar : gibbsVar ε β f = 1 := by
    rw [gibbsVar_eq_sum, hmean]
    have hterm : ∀ k : ι, gibbsProb ε β k * (f k - 0) ^ 2 = (u k) ^ 2 := fun k ↦ by
      simp only [f, sub_zero, div_pow, Real.sq_sqrt (gibbsProb_nonneg ε β k)]
      exact mul_div_cancel₀ _ (gibbsProb_pos ε β k).ne'
    simp_rw [hterm]
    have hnorm : ‖u‖ ^ 2 = 1 := by
      rw [hÃ.eigenvectorBasis.orthonormal.1 i₂, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simpa [Real.norm_eq_abs, sq_abs] using hnorm
  have hdir : dirichletForm v ε β f = -secondEigenvalue hdb hN := by
    rw [← neg_quadForm_symmetrizedMatrix_eq_dirichletForm hdb f, ← hu_eq]
    have heig : symmetrizedMatrix v ε β *ᵥ ⇑u = secondEigenvalue hdb hN • ⇑u := by
      rw [← hi₂']; exact hÃ.mulVec_eigenvectorBasis i₂
    rw [heig, dotProduct_smul, smul_eq_mul]
    have hnorm : (⇑u : ι → ℝ) ⬝ᵥ ⇑u = 1 := by
      have h1 : ⟪u, u⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hÃ.eigenvectorBasis.orthonormal.1 i₂, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa using h1
    rw [hnorm, mul_one]
  have hstep := hpoinc f
  rw [hvar, hdir] at hstep
  have hgap : C⁻¹ ≤ -secondEigenvalue hdb hN := by
    rw [inv_le_iff_one_le_mul₀ hC]
    linarith
  have htau : relaxationTime hdb hN ≤ C := by
    unfold relaxationTime
    rw [inv_le_comm₀ (neg_pos.mpr (secondEigenvalue_lt_zero hv hdb hN)) hC]
    exact hgap
  exact ⟨hgap, htau⟩

end ReversibleSpectralTheory

end Papers.arxiv_2106_02703
