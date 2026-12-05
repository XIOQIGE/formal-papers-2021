module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitriy Y. Anistratov, "Multilevel
   Iteration Method for Binary Stochastic Transport Problems", arXiv:2104.01141,
   https://arxiv.org/abs/2104.01141. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact

/-!
# Levermore–Pomraning Binary Stochastic Transport Model in 1D Slab Geometry

Formalization of Section 1 and the basic operators and closures of Section 2 of Dmitriy Y.
Anistratov, *Multilevel Iteration Method for Binary Stochastic Transport Problems*,
arXiv:2104.01141, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2104_01141.BinaryMaterial`: two-element material index (`mat1`, `mat2`),
  involution `other`, and `Fintype` / sum reduction identities.
* `Papers.arxiv_2104_01141.BinaryStochasticMedium`: 1D slab $[0, X]$ with homogeneous Markov
  binary mixing statistics (`slabWidth`, `chordLength`, `sigmaT`, `sigmaS`), derived absorption
  cross section `sigmaA`, Markov probability `prob`, detailed-balance exchange identity
  `prob_div_chordLength_other`, and reciprocal chord sum identities.
* `Papers.arxiv_2104_01141.BinaryStochasticMedium.ensembleAvg`, `ensembleAvgSpatial`,
  `ensembleAvgAngular`: ensemble averaging $\langle f \rangle = p_1 f_1 + p_2 f_2$ with
  linearity, positivity, derivative, and interval-integral commutation.
* Full-range and half-range angular moments (`scalarFluxMoment`, `currentMoment`, `secondMoment`,
  `absFirstMoment`, `absSecondMoment`, `partialFluxPos`, `partialFluxNeg`, `partialCurrentPos`,
  `partialCurrentNeg`, `partialSecondMomentPos`, `partialSecondMomentNeg`), orientation lemmas, and
  half-range splitting identities (`absFirstMoment_eq_sub_partialCurrents`,
  `absSecondMoment_eq_sub_partialSecondMoments`).
* Linear-fractional closure factors (`factorCPlus`, `factorCNeg`, `factorEPlus`, `factorENeg`),
  closure identities, physical bounds, strict denominator separation
  (`factorCPlus_sub_factorCNeg_pos`), isotropic benchmarks, and `SlabBoundaryCond`.
* `Papers.arxiv_2104_01141.transportOpL`, `IsBSMTransportSolution`, equivalence with the
  high-order operator equation (`bsm_te_iff_highOrder`), parametric differentiation under the
  angular integral (`hasDerivWithinAt_weighted_intervalIntegral`,
  `hasDerivAt_weighted_intervalIntegral`), exact non-degenerate continuous solutions
  (`linearAnisotropicSolution_isSolution`, `heterogeneousAbsorberSolution_isSolution`), and
  counterexample witnesses for source typographical slips (`eq9_cross_material_typo_counterexample`,
  `eq12_and_eq17b_sign_typo_counterexample`).

## Source correspondence

* Section 1 (Eqs. (1)–(2)): `BinaryStochasticMedium`, `SlabBoundaryCond`,
  `BinaryStochasticMedium.ensembleAvg`, `scalarFluxMoment`, `currentMoment`,
  `IsBSMTransportSolution`.
* Section 2 (Eqs. (8)–(11), (26)–(27)): `partialFluxPos`, `partialFluxNeg`, `partialCurrentPos`,
  `partialCurrentNeg`, `partialSecondMomentPos`, `partialSecondMomentNeg`, `factorCPlus`,
  `factorCNeg`, `factorEPlus`, `factorENeg`, `transportOpL`, `bsm_te_iff_highOrder`.

## Formalization notes

* Linear-fractional factor typo in the numerator index of $C_\ell^\pm$ (writing $\psi_{\ell'}$
  instead of $\psi_\ell$): witnessed by `eq9_cross_material_typo_counterexample`.
* Boundary incoming flux/current sign and index typos in $\phi_\ell^{in,-}$ (writing
  $\psi_\ell^{in,+}$) and $J_\ell^{in-}$ (omitting the leading $-$ sign): witnessed by
  `eq12_and_eq17b_sign_typo_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2104_01141

open MeasureTheory Set Filter
open scoped Topology

/-! ### Binary Material Index -/

/-- Index of the two immiscible constituent materials in a binary stochastic mixture. -/
inductive BinaryMaterial : Type
  | mat1
  | mat2
  deriving DecidableEq, Repr

namespace BinaryMaterial

/-- The complementary material $\ell' \neq \ell$ in a binary mixture. -/
def other : BinaryMaterial → BinaryMaterial
  | mat1 => mat2
  | mat2 => mat1

instance : Fintype BinaryMaterial where
  elems := {.mat1, .mat2}
  complete
    | .mat1 => by simp
    | .mat2 => by simp

lemma univ_eq : (Finset.univ : Finset BinaryMaterial) = {.mat1, .mat2} := rfl
@[simp] lemma other_mat1 : other .mat1 = .mat2 := rfl
@[simp] lemma other_mat2 : other .mat2 = .mat1 := rfl
@[simp] lemma other_other (ℓ : BinaryMaterial) : ℓ.other.other = ℓ := by cases ℓ <;> rfl
lemma other_ne_self (ℓ : BinaryMaterial) : ℓ.other ≠ ℓ := by cases ℓ <;> decide
lemma self_ne_other (ℓ : BinaryMaterial) : ℓ ≠ ℓ.other := by cases ℓ <;> decide
lemma eq_other_iff_ne {ℓ ℓ' : BinaryMaterial} : ℓ' = ℓ.other ↔ ℓ' ≠ ℓ := by
  cases ℓ <;> cases ℓ' <;> decide

lemma sum_binaryMaterial {M : Type*} [AddCommMonoid M] (f : BinaryMaterial → M) :
    ∑ ℓ : BinaryMaterial, f ℓ = f .mat1 + f .mat2 := by
  rw [univ_eq, Finset.sum_pair (by decide : (BinaryMaterial.mat1 : BinaryMaterial) ≠ .mat2)]

lemma sum_binaryMaterial_add_other {M : Type*} [AddCommMonoid M]
    (f : BinaryMaterial → M) (ℓ : BinaryMaterial) :
    ∑ ℓ' : BinaryMaterial, f ℓ' = f ℓ + f ℓ.other := by
  rw [sum_binaryMaterial]; cases ℓ <;> [rfl; exact add_comm _ _]

end BinaryMaterial

/-! ### Binary Stochastic Medium -/

/-- A 1D slab $[0, X]$ occupied by a homogeneous Markov binary stochastic mixture of two materials
with positive mean chord lengths $\lambda_\ell$, nonnegative total cross sections $\sigma_{t,\ell}$,
and scattering cross sections $0 \le \sigma_{s,\ell} \le \sigma_{t,\ell}$. -/
@[ext]
structure BinaryStochasticMedium where
  /-- Slab thickness $X > 0$. -/
  slabWidth : ℝ
  /-- Positivity of slab thickness. -/
  slabWidth_pos : 0 < slabWidth
  /-- Mean chord length $\lambda_\ell > 0$ of alternating layers of material $\ell$. -/
  chordLength : BinaryMaterial → ℝ
  /-- Positivity of mean chord lengths. -/
  chordLength_pos : ∀ ℓ, 0 < chordLength ℓ
  /-- Total macroscopic cross section $\sigma_{t,\ell} \ge 0$ of material $\ell$. -/
  sigmaT : BinaryMaterial → ℝ
  /-- Nonnegativity of total cross sections. -/
  sigmaT_nonneg : ∀ ℓ, 0 ≤ sigmaT ℓ
  /-- Scattering macroscopic cross section $\sigma_{s,\ell} \ge 0$ of material $\ell$. -/
  sigmaS : BinaryMaterial → ℝ
  /-- Nonnegativity of scattering cross sections. -/
  sigmaS_nonneg : ∀ ℓ, 0 ≤ sigmaS ℓ
  /-- Physical admissibility $\sigma_{s,\ell} \le \sigma_{t,\ell}$. -/
  sigmaS_le_sigmaT : ∀ ℓ, sigmaS ℓ ≤ sigmaT ℓ

namespace BinaryStochasticMedium

variable (M : BinaryStochasticMedium)

/-- Absorption cross section $\sigma_{a,\ell} = \sigma_{t,\ell} - \sigma_{s,\ell}$. -/
def sigmaA (ℓ : BinaryMaterial) : ℝ := M.sigmaT ℓ - M.sigmaS ℓ

lemma sigmaA_def (ℓ : BinaryMaterial) : M.sigmaA ℓ = M.sigmaT ℓ - M.sigmaS ℓ := rfl
lemma sigmaA_nonneg (ℓ : BinaryMaterial) : 0 ≤ M.sigmaA ℓ := sub_nonneg.mpr (M.sigmaS_le_sigmaT ℓ)
lemma sigmaA_add_sigmaS (ℓ : BinaryMaterial) : M.sigmaA ℓ + M.sigmaS ℓ = M.sigmaT ℓ :=
  sub_add_cancel _ _
lemma sigmaA_le_sigmaT (ℓ : BinaryMaterial) : M.sigmaA ℓ ≤ M.sigmaT ℓ :=
  sub_le_self _ (M.sigmaS_nonneg ℓ)

/-- Homogeneous Markov probability $p_\ell = \lambda_\ell / (\lambda_1 + \lambda_2)$. -/
noncomputable def prob (ℓ : BinaryMaterial) : ℝ :=
  M.chordLength ℓ / (M.chordLength .mat1 + M.chordLength .mat2)

lemma prob_def (ℓ : BinaryMaterial) :
    M.prob ℓ = M.chordLength ℓ / (M.chordLength .mat1 + M.chordLength .mat2) := rfl

lemma chordLength_sum_pos : 0 < M.chordLength .mat1 + M.chordLength .mat2 :=
  add_pos (M.chordLength_pos .mat1) (M.chordLength_pos .mat2)

lemma prob_pos (ℓ : BinaryMaterial) : 0 < M.prob ℓ :=
  div_pos (M.chordLength_pos ℓ) M.chordLength_sum_pos

lemma prob_nonneg (ℓ : BinaryMaterial) : 0 ≤ M.prob ℓ := (M.prob_pos ℓ).le
lemma prob_ne_zero (ℓ : BinaryMaterial) : M.prob ℓ ≠ 0 := (M.prob_pos ℓ).ne'

lemma prob_lt_one (ℓ : BinaryMaterial) : M.prob ℓ < 1 := by
  rw [prob_def, div_lt_one M.chordLength_sum_pos]
  cases ℓ
  · exact lt_add_of_pos_right _ (M.chordLength_pos .mat2)
  · exact lt_add_of_pos_left _ (M.chordLength_pos .mat1)

lemma prob_le_one (ℓ : BinaryMaterial) : M.prob ℓ ≤ 1 := (M.prob_lt_one ℓ).le

lemma prob_sum : M.prob .mat1 + M.prob .mat2 = 1 := by
  simp only [prob_def, ← add_div]
  exact div_self M.chordLength_sum_pos.ne'

lemma sum_prob : ∑ ℓ : BinaryMaterial, M.prob ℓ = 1 := by
  rw [BinaryMaterial.sum_binaryMaterial, M.prob_sum]

lemma prob_div_chordLength_eq (ℓ : BinaryMaterial) :
    M.prob ℓ / M.chordLength ℓ = 1 / (M.chordLength .mat1 + M.chordLength .mat2) := by
  rw [prob_def, div_right_comm, div_self (M.chordLength_pos ℓ).ne']

lemma prob_div_chordLength_other (ℓ : BinaryMaterial) :
    M.prob ℓ / M.chordLength ℓ = M.prob ℓ.other / M.chordLength ℓ.other := by
  rw [M.prob_div_chordLength_eq ℓ, M.prob_div_chordLength_eq ℓ.other]

lemma inv_chordLength_add_other (ℓ : BinaryMaterial) :
    1 / M.chordLength ℓ + 1 / M.chordLength ℓ.other =
      (M.chordLength .mat1 + M.chordLength .mat2) /
        (M.chordLength .mat1 * M.chordLength .mat2) := by
  have h1 : M.chordLength .mat1 ≠ 0 := (M.chordLength_pos .mat1).ne'
  have h2 : M.chordLength .mat2 ≠ 0 := (M.chordLength_pos .mat2).ne'
  cases ℓ <;> simp only [BinaryMaterial.other] <;> field_simp [h1, h2]
  exact add_comm _ _

lemma prob_mul_inv_chord_sum (ℓ : BinaryMaterial) :
    M.prob ℓ * (1 / M.chordLength ℓ + 1 / M.chordLength ℓ.other) = 1 / M.chordLength ℓ.other := by
  have h1 : M.chordLength .mat1 ≠ 0 := (M.chordLength_pos .mat1).ne'
  have h2 : M.chordLength .mat2 ≠ 0 := (M.chordLength_pos .mat2).ne'
  have hs : M.chordLength .mat1 + M.chordLength .mat2 ≠ 0 := M.chordLength_sum_pos.ne'
  rw [prob_def, inv_chordLength_add_other]
  cases ℓ <;> simp only [BinaryMaterial.other] <;> field_simp [h1, h2, hs]

/-! ### Ensemble Averages -/

/-- Total ensemble average $\langle f \rangle = p_1 f_1 + p_2 f_2$. -/
noncomputable def ensembleAvg (f : BinaryMaterial → ℝ) : ℝ :=
  M.prob .mat1 * f .mat1 + M.prob .mat2 * f .mat2

lemma ensembleAvg_def (f : BinaryMaterial → ℝ) :
    M.ensembleAvg f = M.prob .mat1 * f .mat1 + M.prob .mat2 * f .mat2 := rfl

lemma ensembleAvg_eq_sum (f : BinaryMaterial → ℝ) :
    M.ensembleAvg f = ∑ ℓ : BinaryMaterial, M.prob ℓ * f ℓ := by
  rw [BinaryMaterial.sum_binaryMaterial, ensembleAvg_def]

lemma ensembleAvg_eq_add_other (f : BinaryMaterial → ℝ) (ℓ : BinaryMaterial) :
    M.ensembleAvg f = M.prob ℓ * f ℓ + M.prob ℓ.other * f ℓ.other := by
  rw [ensembleAvg_eq_sum, BinaryMaterial.sum_binaryMaterial_add_other]

/-- Pointwise spatial ensemble average $\langle f \rangle(x) = p_1 f_1(x) + p_2 f_2(x)$. -/
noncomputable def ensembleAvgSpatial (f : BinaryMaterial → ℝ → ℝ) (x : ℝ) : ℝ :=
  M.ensembleAvg (fun ℓ => f ℓ x)

lemma ensembleAvgSpatial_def (f : BinaryMaterial → ℝ → ℝ) (x : ℝ) :
    M.ensembleAvgSpatial f x = M.prob .mat1 * f .mat1 x + M.prob .mat2 * f .mat2 x := rfl

/-- Pointwise angular-spatial ensemble average $\langle \psi \rangle(x, \mu) =
p_1 \psi_1(x, \mu) + p_2 \psi_2(x, \mu)$. -/
noncomputable def ensembleAvgAngular (ψ : BinaryMaterial → ℝ → ℝ → ℝ) (x μ : ℝ) : ℝ :=
  M.ensembleAvg (fun ℓ => ψ ℓ x μ)

lemma ensembleAvgAngular_def (ψ : BinaryMaterial → ℝ → ℝ → ℝ) (x μ : ℝ) :
    M.ensembleAvgAngular ψ x μ =
      M.prob .mat1 * ψ .mat1 x μ + M.prob .mat2 * ψ .mat2 x μ := rfl

lemma ensembleAvg_add (f g : BinaryMaterial → ℝ) :
    M.ensembleAvg (fun ℓ => f ℓ + g ℓ) = M.ensembleAvg f + M.ensembleAvg g := by
  simp only [ensembleAvg_def]; ring

lemma ensembleAvg_sub (f g : BinaryMaterial → ℝ) :
    M.ensembleAvg (fun ℓ => f ℓ - g ℓ) = M.ensembleAvg f - M.ensembleAvg g := by
  simp only [ensembleAvg_def]; ring

lemma ensembleAvg_neg (f : BinaryMaterial → ℝ) :
    M.ensembleAvg (fun ℓ => -f ℓ) = -M.ensembleAvg f := by
  simp only [ensembleAvg_def]; ring

lemma ensembleAvg_smul (c : ℝ) (f : BinaryMaterial → ℝ) :
    M.ensembleAvg (fun ℓ => c * f ℓ) = c * M.ensembleAvg f := by
  simp only [ensembleAvg_def]; ring

@[simp] lemma ensembleAvg_const (c : ℝ) : M.ensembleAvg (fun _ => c) = c := by
  rw [ensembleAvg_def, ← add_mul, M.prob_sum, one_mul]

lemma ensembleAvg_nonneg {f : BinaryMaterial → ℝ} (hf : ∀ ℓ, 0 ≤ f ℓ) : 0 ≤ M.ensembleAvg f :=
  add_nonneg (mul_nonneg (M.prob_nonneg .mat1) (hf .mat1))
    (mul_nonneg (M.prob_nonneg .mat2) (hf .mat2))

lemma ensembleAvg_pos {f : BinaryMaterial → ℝ} (hf : ∀ ℓ, 0 < f ℓ) : 0 < M.ensembleAvg f :=
  add_pos (mul_pos (M.prob_pos .mat1) (hf .mat1)) (mul_pos (M.prob_pos .mat2) (hf .mat2))

lemma ensembleAvg_mono {f g : BinaryMaterial → ℝ} (h : ∀ ℓ, f ℓ ≤ g ℓ) :
    M.ensembleAvg f ≤ M.ensembleAvg g :=
  add_le_add (mul_le_mul_of_nonneg_left (h .mat1) (M.prob_nonneg .mat1))
    (mul_le_mul_of_nonneg_left (h .mat2) (M.prob_nonneg .mat2))

lemma hasDerivAt_ensembleAvgSpatial {f f' : BinaryMaterial → ℝ → ℝ} {x : ℝ}
    (hf : ∀ ℓ, HasDerivAt (f ℓ) (f' ℓ x) x) :
    HasDerivAt (M.ensembleAvgSpatial f) (M.ensembleAvg (fun ℓ => f' ℓ x)) x := by
  have h1 : HasDerivAt (fun y => M.prob .mat1 * f .mat1 y) (M.prob .mat1 * f' .mat1 x) x := by
    simpa using (hasDerivAt_const x (M.prob .mat1)).fun_mul (hf .mat1)
  have h2 : HasDerivAt (fun y => M.prob .mat2 * f .mat2 y) (M.prob .mat2 * f' .mat2 x) x := by
    simpa using (hasDerivAt_const x (M.prob .mat2)).fun_mul (hf .mat2)
  exact h1.fun_add h2

lemma hasDerivWithinAt_ensembleAvgSpatial {f f' : BinaryMaterial → ℝ → ℝ} {s : Set ℝ} {x : ℝ}
    (hf : ∀ ℓ, HasDerivWithinAt (f ℓ) (f' ℓ x) s x) :
    HasDerivWithinAt (M.ensembleAvgSpatial f) (M.ensembleAvg (fun ℓ => f' ℓ x)) s x := by
  have h1 : HasDerivWithinAt (fun y => M.prob .mat1 * f .mat1 y)
      (M.prob .mat1 * f' .mat1 x) s x := by
    simpa using (hasDerivWithinAt_const x s (M.prob .mat1)).fun_mul (hf .mat1)
  have h2 : HasDerivWithinAt (fun y => M.prob .mat2 * f .mat2 y)
      (M.prob .mat2 * f' .mat2 x) s x := by
    simpa using (hasDerivWithinAt_const x s (M.prob .mat2)).fun_mul (hf .mat2)
  exact h1.fun_add h2

lemma intervalIntegrable_ensembleAvg_fn {F : BinaryMaterial → ℝ → ℝ} {a b : ℝ}
    (hF : ∀ ℓ, IntervalIntegrable (F ℓ) volume a b) :
    IntervalIntegrable (fun μ => M.ensembleAvg (fun ℓ => F ℓ μ)) volume a b := by
  simpa only [ensembleAvg_def] using
    ((hF .mat1).const_mul (M.prob .mat1)).add ((hF .mat2).const_mul (M.prob .mat2))

lemma intervalIntegral_ensembleAvg_fn {F : BinaryMaterial → ℝ → ℝ} {a b : ℝ}
    (hF : ∀ ℓ, IntervalIntegrable (F ℓ) volume a b) :
    (∫ μ in a..b, M.ensembleAvg (fun ℓ => F ℓ μ)) =
      M.ensembleAvg (fun ℓ => ∫ μ in a..b, F ℓ μ) := by
  simp only [ensembleAvg_def]
  rw [intervalIntegral.integral_add ((hF .mat1).const_mul _) ((hF .mat2).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma intervalIntegral_ensembleAvgAngular {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {x a b : ℝ}
    (hψ : ∀ ℓ, IntervalIntegrable (fun μ => ψ ℓ x μ) volume a b) :
    (∫ μ in a..b, M.ensembleAvgAngular ψ x μ) =
      M.ensembleAvg (fun ℓ => ∫ μ in a..b, ψ ℓ x μ) :=
  M.intervalIntegral_ensembleAvg_fn hψ

end BinaryStochasticMedium

/-! ### Full-Range and Half-Range Angular Moments -/

/-- Full-range scalar flux moment $\phi(g) = \int_{-1}^{1} g(\mu)\,d\mu$. -/
noncomputable def scalarFluxMoment (g : ℝ → ℝ) : ℝ := ∫ μ in (-1 : ℝ)..1, g μ

/-- Full-range current moment $J(g) = \int_{-1}^{1} \mu g(\mu)\,d\mu$. -/
noncomputable def currentMoment (g : ℝ → ℝ) : ℝ := ∫ μ in (-1 : ℝ)..1, μ * g μ

/-- Full-range second angular moment $K(g) = \int_{-1}^{1} \mu^2 g(\mu)\,d\mu$. -/
noncomputable def secondMoment (g : ℝ → ℝ) : ℝ := ∫ μ in (-1 : ℝ)..1, μ ^ 2 * g μ

/-- Full-range $|\mu|$-weighted moment $\int_{-1}^{1} |\mu| g(\mu)\,d\mu$. -/
noncomputable def absFirstMoment (g : ℝ → ℝ) : ℝ := ∫ μ in (-1 : ℝ)..1, |μ| * g μ

/-- Full-range $\mu |\mu|$-weighted moment $\int_{-1}^{1} \mu |\mu| g(\mu)\,d\mu$. -/
noncomputable def absSecondMoment (g : ℝ → ℝ) : ℝ := ∫ μ in (-1 : ℝ)..1, μ * |μ| * g μ

/-- Positive half-range partial scalar flux $\phi^+(g) = \int_0^1 g(\mu)\,d\mu$. -/
noncomputable def partialFluxPos (g : ℝ → ℝ) : ℝ := ∫ μ in (0 : ℝ)..1, g μ

/-- Negative half-range partial scalar flux $\phi^-(g) = -\int_0^{-1} g(\mu)\,d\mu =
\int_{-1}^0 g(\mu)\,d\mu$. -/
noncomputable def partialFluxNeg (g : ℝ → ℝ) : ℝ := ∫ μ in (-1 : ℝ)..0, g μ

/-- Positive half-range partial current $J^+(g) = \int_0^1 \mu g(\mu)\,d\mu$. -/
noncomputable def partialCurrentPos (g : ℝ → ℝ) : ℝ := ∫ μ in (0 : ℝ)..1, μ * g μ

/-- Negative half-range partial current $J^-(g) = -\int_0^{-1} \mu g(\mu)\,d\mu =
\int_{-1}^0 \mu g(\mu)\,d\mu$. -/
noncomputable def partialCurrentNeg (g : ℝ → ℝ) : ℝ := ∫ μ in (-1 : ℝ)..0, μ * g μ

/-- Positive half-range second moment $K^+(g) = \int_0^1 \mu^2 g(\mu)\,d\mu$. -/
noncomputable def partialSecondMomentPos (g : ℝ → ℝ) : ℝ := ∫ μ in (0 : ℝ)..1, μ ^ 2 * g μ

/-- Negative half-range second moment $K^-(g) = -\int_0^{-1} \mu^2 g(\mu)\,d\mu =
\int_{-1}^0 \mu^2 g(\mu)\,d\mu$. -/
noncomputable def partialSecondMomentNeg (g : ℝ → ℝ) : ℝ := ∫ μ in (-1 : ℝ)..0, μ ^ 2 * g μ

lemma scalarFluxMoment_def (g : ℝ → ℝ) : scalarFluxMoment g = ∫ μ in (-1 : ℝ)..1, g μ := rfl
lemma currentMoment_def (g : ℝ → ℝ) : currentMoment g = ∫ μ in (-1 : ℝ)..1, μ * g μ := rfl
lemma secondMoment_def (g : ℝ → ℝ) : secondMoment g = ∫ μ in (-1 : ℝ)..1, μ ^ 2 * g μ := rfl
lemma absFirstMoment_def (g : ℝ → ℝ) : absFirstMoment g = ∫ μ in (-1 : ℝ)..1, |μ| * g μ := rfl
lemma absSecondMoment_def (g : ℝ → ℝ) :
    absSecondMoment g = ∫ μ in (-1 : ℝ)..1, μ * |μ| * g μ := rfl
lemma partialFluxPos_def (g : ℝ → ℝ) : partialFluxPos g = ∫ μ in (0 : ℝ)..1, g μ := rfl
lemma partialFluxNeg_def (g : ℝ → ℝ) : partialFluxNeg g = ∫ μ in (-1 : ℝ)..0, g μ := rfl
lemma partialCurrentPos_def (g : ℝ → ℝ) : partialCurrentPos g = ∫ μ in (0 : ℝ)..1, μ * g μ := rfl
lemma partialCurrentNeg_def (g : ℝ → ℝ) :
    partialCurrentNeg g = ∫ μ in (-1 : ℝ)..0, μ * g μ := rfl
lemma partialSecondMomentPos_def (g : ℝ → ℝ) :
    partialSecondMomentPos g = ∫ μ in (0 : ℝ)..1, μ ^ 2 * g μ := rfl
lemma partialSecondMomentNeg_def (g : ℝ → ℝ) :
    partialSecondMomentNeg g = ∫ μ in (-1 : ℝ)..0, μ ^ 2 * g μ := rfl

private lemma neg_integral_zero_neg_one (h : ℝ → ℝ) :
    -(∫ μ in (0 : ℝ)..(-1 : ℝ), h μ) = ∫ μ in (-1 : ℝ)..0, h μ := by
  rw [intervalIntegral.integral_symm (-1) 0, neg_neg]

lemma partialFluxNeg_eq_neg_integral_zero_neg_one (g : ℝ → ℝ) :
    partialFluxNeg g = -(∫ μ in (0 : ℝ)..(-1 : ℝ), g μ) :=
  (neg_integral_zero_neg_one g).symm

lemma partialCurrentNeg_eq_neg_integral_zero_neg_one (g : ℝ → ℝ) :
    partialCurrentNeg g = -(∫ μ in (0 : ℝ)..(-1 : ℝ), μ * g μ) :=
  (neg_integral_zero_neg_one (fun μ => μ * g μ)).symm

lemma partialSecondMomentNeg_eq_neg_integral_zero_neg_one (g : ℝ → ℝ) :
    partialSecondMomentNeg g = -(∫ μ in (0 : ℝ)..(-1 : ℝ), μ ^ 2 * g μ) :=
  (neg_integral_zero_neg_one (fun μ => μ ^ 2 * g μ)).symm

section Integrability

lemma intervalIntegrable_zero_one_of_neg_one_one {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) : IntervalIntegrable g volume 0 1 :=
  hg.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))

lemma intervalIntegrable_neg_one_zero_of_neg_one_one {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) : IntervalIntegrable g volume (-1) 0 :=
  hg.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))

lemma intervalIntegrable_mul_id {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) : IntervalIntegrable (fun μ => μ * g μ) volume a b :=
  hg.continuousOn_mul continuousOn_id

lemma intervalIntegrable_mul_sq {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun μ => μ ^ 2 * g μ) volume a b :=
  hg.continuousOn_mul (continuousOn_id.pow 2)

lemma intervalIntegrable_mul_abs {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun μ => |μ| * g μ) volume a b :=
  hg.continuousOn_mul continuous_abs.continuousOn

lemma intervalIntegrable_mul_abs_mul {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun μ => μ * |μ| * g μ) volume a b :=
  hg.continuousOn_mul (continuousOn_id.mul continuous_abs.continuousOn)

end Integrability

section SplittingIdentities

lemma scalarFluxMoment_eq_add_partials {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) :
    scalarFluxMoment g = partialFluxPos g + partialFluxNeg g := by
  rw [scalarFluxMoment_def, partialFluxPos_def, partialFluxNeg_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_neg_one_zero_of_neg_one_one hg)
      (intervalIntegrable_zero_one_of_neg_one_one hg), add_comm]

lemma currentMoment_eq_add_partials {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) :
    currentMoment g = partialCurrentPos g + partialCurrentNeg g := by
  have hmg := intervalIntegrable_mul_id hg
  rw [currentMoment_def, partialCurrentPos_def, partialCurrentNeg_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_neg_one_zero_of_neg_one_one hmg)
      (intervalIntegrable_zero_one_of_neg_one_one hmg), add_comm]

lemma secondMoment_eq_add_partials {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) :
    secondMoment g = partialSecondMomentPos g + partialSecondMomentNeg g := by
  have hmg := intervalIntegrable_mul_sq hg
  rw [secondMoment_def, partialSecondMomentPos_def, partialSecondMomentNeg_def,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_neg_one_zero_of_neg_one_one hmg)
      (intervalIntegrable_zero_one_of_neg_one_one hmg), add_comm]

lemma absFirstMoment_eq_sub_partialCurrents {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) :
    absFirstMoment g = partialCurrentPos g - partialCurrentNeg g := by
  have habs := intervalIntegrable_mul_abs hg
  have hneg : (∫ μ in (-1 : ℝ)..0, |μ| * g μ) = -(∫ μ in (-1 : ℝ)..0, μ * g μ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun μ hμ => ?_)
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hμ
    rw [abs_of_nonpos hμ.2, neg_mul]
  have hpos : (∫ μ in (0 : ℝ)..1, |μ| * g μ) = ∫ μ in (0 : ℝ)..1, μ * g μ := by
    refine intervalIntegral.integral_congr (fun μ hμ => ?_)
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hμ
    rw [abs_of_nonneg hμ.1]
  rw [absFirstMoment_def, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_neg_one_zero_of_neg_one_one habs)
      (intervalIntegrable_zero_one_of_neg_one_one habs),
    hneg, hpos, partialCurrentPos_def, partialCurrentNeg_def, add_comm, sub_eq_add_neg]

lemma absSecondMoment_eq_sub_partialSecondMoments {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume (-1) 1) :
    absSecondMoment g = partialSecondMomentPos g - partialSecondMomentNeg g := by
  have habs := intervalIntegrable_mul_abs_mul hg
  have hneg : (∫ μ in (-1 : ℝ)..0, μ * |μ| * g μ) = -(∫ μ in (-1 : ℝ)..0, μ ^ 2 * g μ) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun μ hμ => ?_)
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hμ
    rw [abs_of_nonpos hμ.2]; ring
  have hpos : (∫ μ in (0 : ℝ)..1, μ * |μ| * g μ) = ∫ μ in (0 : ℝ)..1, μ ^ 2 * g μ := by
    refine intervalIntegral.integral_congr (fun μ hμ => ?_)
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hμ
    rw [abs_of_nonneg hμ.1]; ring
  rw [absSecondMoment_def, ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_neg_one_zero_of_neg_one_one habs)
      (intervalIntegrable_zero_one_of_neg_one_one habs),
    hneg, hpos, partialSecondMomentPos_def, partialSecondMomentNeg_def, add_comm, sub_eq_add_neg]

end SplittingIdentities

section MomentLinearityAndSign

lemma partialFluxPos_nonneg {g : ℝ → ℝ} (hg : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ g μ) :
    0 ≤ partialFluxPos g := intervalIntegral.integral_nonneg (by norm_num) hg

lemma partialFluxNeg_nonneg {g : ℝ → ℝ} (hg : ∀ μ ∈ Icc (-1 : ℝ) 0, 0 ≤ g μ) :
    0 ≤ partialFluxNeg g := intervalIntegral.integral_nonneg (by norm_num) hg

lemma scalarFluxMoment_nonneg {g : ℝ → ℝ} (hg : ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ g μ) :
    0 ≤ scalarFluxMoment g := intervalIntegral.integral_nonneg (by norm_num) hg

lemma partialCurrentPos_nonneg {g : ℝ → ℝ} (hg : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ g μ) :
    0 ≤ partialCurrentPos g :=
  intervalIntegral.integral_nonneg (by norm_num) (fun μ hμ => mul_nonneg hμ.1 (hg μ hμ))

lemma partialCurrentNeg_nonpos {g : ℝ → ℝ} (hg : ∀ μ ∈ Icc (-1 : ℝ) 0, 0 ≤ g μ) :
    partialCurrentNeg g ≤ 0 := by
  rw [partialCurrentNeg_def, ← neg_nonneg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_nonneg (by norm_num) (fun μ hμ => ?_)
  rw [← neg_mul]; exact mul_nonneg (neg_nonneg.mpr hμ.2) (hg μ hμ)

lemma partialSecondMomentPos_nonneg {g : ℝ → ℝ} (hg : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ g μ) :
    0 ≤ partialSecondMomentPos g :=
  intervalIntegral.integral_nonneg (by norm_num) (fun μ hμ => mul_nonneg (sq_nonneg μ) (hg μ hμ))

lemma partialSecondMomentNeg_nonneg {g : ℝ → ℝ} (hg : ∀ μ ∈ Icc (-1 : ℝ) 0, 0 ≤ g μ) :
    0 ≤ partialSecondMomentNeg g :=
  intervalIntegral.integral_nonneg (by norm_num) (fun μ hμ => mul_nonneg (sq_nonneg μ) (hg μ hμ))

lemma scalarFluxMoment_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1) :
    scalarFluxMoment (fun μ => f μ + g μ) = scalarFluxMoment f + scalarFluxMoment g :=
  intervalIntegral.integral_add hf hg

lemma scalarFluxMoment_smul (c : ℝ) (f : ℝ → ℝ) :
    scalarFluxMoment (fun μ => c * f μ) = c * scalarFluxMoment f :=
  intervalIntegral.integral_const_mul c f

lemma currentMoment_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1)
    (hg : IntervalIntegrable g volume (-1) 1) :
    currentMoment (fun μ => f μ + g μ) = currentMoment f + currentMoment g := by
  simp only [currentMoment_def, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_mul_id hf) (intervalIntegrable_mul_id hg)

lemma currentMoment_smul (c : ℝ) (f : ℝ → ℝ) :
    currentMoment (fun μ => c * f μ) = c * currentMoment f := by
  simp only [currentMoment_def, show ∀ μ, μ * (c * f μ) = c * (μ * f μ) from fun μ => by ring]
  exact intervalIntegral.integral_const_mul c _

lemma partialFluxPos_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    partialFluxPos (fun μ => f μ + g μ) = partialFluxPos f + partialFluxPos g :=
  intervalIntegral.integral_add hf hg

lemma partialFluxPos_smul (c : ℝ) (f : ℝ → ℝ) :
    partialFluxPos (fun μ => c * f μ) = c * partialFluxPos f :=
  intervalIntegral.integral_const_mul c f

lemma partialFluxNeg_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 0)
    (hg : IntervalIntegrable g volume (-1) 0) :
    partialFluxNeg (fun μ => f μ + g μ) = partialFluxNeg f + partialFluxNeg g :=
  intervalIntegral.integral_add hf hg

lemma partialFluxNeg_smul (c : ℝ) (f : ℝ → ℝ) :
    partialFluxNeg (fun μ => c * f μ) = c * partialFluxNeg f :=
  intervalIntegral.integral_const_mul c f

lemma partialCurrentPos_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    partialCurrentPos (fun μ => f μ + g μ) = partialCurrentPos f + partialCurrentPos g := by
  simp only [partialCurrentPos_def, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_mul_id hf) (intervalIntegrable_mul_id hg)

lemma partialCurrentPos_smul (c : ℝ) (f : ℝ → ℝ) :
    partialCurrentPos (fun μ => c * f μ) = c * partialCurrentPos f := by
  simp only [partialCurrentPos_def,
    show ∀ μ, μ * (c * f μ) = c * (μ * f μ) from fun μ => by ring]
  exact intervalIntegral.integral_const_mul c _

lemma partialCurrentNeg_add {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 0)
    (hg : IntervalIntegrable g volume (-1) 0) :
    partialCurrentNeg (fun μ => f μ + g μ) = partialCurrentNeg f + partialCurrentNeg g := by
  simp only [partialCurrentNeg_def, mul_add]
  exact intervalIntegral.integral_add (intervalIntegrable_mul_id hf) (intervalIntegrable_mul_id hg)

lemma partialCurrentNeg_smul (c : ℝ) (f : ℝ → ℝ) :
    partialCurrentNeg (fun μ => c * f μ) = c * partialCurrentNeg f := by
  simp only [partialCurrentNeg_def,
    show ∀ μ, μ * (c * f μ) = c * (μ * f μ) from fun μ => by ring]
  exact intervalIntegral.integral_const_mul c _

end MomentLinearityAndSign

namespace BinaryStochasticMedium

variable (M : BinaryStochasticMedium)

private lemma intervalIntegral_mul_id_ensembleAvg {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {x a b : ℝ}
    (hψ : ∀ ℓ, IntervalIntegrable (fun μ => ψ ℓ x μ) volume a b) :
    (∫ μ in a..b, μ * M.ensembleAvgAngular ψ x μ) =
      M.ensembleAvg (fun ℓ => ∫ μ in a..b, μ * ψ ℓ x μ) := by
  simp only [ensembleAvgAngular_def, ensembleAvg_def, mul_add]
  have h1 := intervalIntegrable_mul_id (hψ .mat1)
  have h2 := intervalIntegrable_mul_id (hψ .mat2)
  have h3 : (fun μ => μ * (M.prob .mat1 * ψ .mat1 x μ)) =
      fun μ => M.prob .mat1 * (μ * ψ .mat1 x μ) := funext fun μ => by ring
  have h4 : (fun μ => μ * (M.prob .mat2 * ψ .mat2 x μ)) =
      fun μ => M.prob .mat2 * (μ * ψ .mat2 x μ) := funext fun μ => by ring
  rw [intervalIntegral.integral_add (h3 ▸ h1.const_mul _) (h4 ▸ h2.const_mul _),
    h3, h4, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma scalarFluxMoment_ensembleAvg {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {x : ℝ}
    (hψ : ∀ ℓ, IntervalIntegrable (fun μ => ψ ℓ x μ) volume (-1) 1) :
    scalarFluxMoment (M.ensembleAvgAngular ψ x) =
      M.ensembleAvg (fun ℓ => scalarFluxMoment (ψ ℓ x)) :=
  M.intervalIntegral_ensembleAvgAngular hψ

lemma currentMoment_ensembleAvg {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {x : ℝ}
    (hψ : ∀ ℓ, IntervalIntegrable (fun μ => ψ ℓ x μ) volume (-1) 1) :
    currentMoment (M.ensembleAvgAngular ψ x) =
      M.ensembleAvg (fun ℓ => currentMoment (ψ ℓ x)) :=
  M.intervalIntegral_mul_id_ensembleAvg hψ

lemma partialFluxPos_ensembleAvg {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {x : ℝ}
    (hψ : ∀ ℓ, IntervalIntegrable (fun μ => ψ ℓ x μ) volume 0 1) :
    partialFluxPos (M.ensembleAvgAngular ψ x) =
      M.ensembleAvg (fun ℓ => partialFluxPos (ψ ℓ x)) :=
  M.intervalIntegral_ensembleAvgAngular hψ

lemma partialFluxNeg_ensembleAvg {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {x : ℝ}
    (hψ : ∀ ℓ, IntervalIntegrable (fun μ => ψ ℓ x μ) volume (-1) 0) :
    partialFluxNeg (M.ensembleAvgAngular ψ x) =
      M.ensembleAvg (fun ℓ => partialFluxNeg (ψ ℓ x)) :=
  M.intervalIntegral_ensembleAvgAngular hψ

lemma partialCurrentPos_ensembleAvg {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {x : ℝ}
    (hψ : ∀ ℓ, IntervalIntegrable (fun μ => ψ ℓ x μ) volume 0 1) :
    partialCurrentPos (M.ensembleAvgAngular ψ x) =
      M.ensembleAvg (fun ℓ => partialCurrentPos (ψ ℓ x)) :=
  M.intervalIntegral_mul_id_ensembleAvg hψ

lemma partialCurrentNeg_ensembleAvg {ψ : BinaryMaterial → ℝ → ℝ → ℝ} {x : ℝ}
    (hψ : ∀ ℓ, IntervalIntegrable (fun μ => ψ ℓ x μ) volume (-1) 0) :
    partialCurrentNeg (M.ensembleAvgAngular ψ x) =
      M.ensembleAvg (fun ℓ => partialCurrentNeg (ψ ℓ x)) :=
  M.intervalIntegral_mul_id_ensembleAvg hψ

end BinaryStochasticMedium

/-! ### Linear-Fractional Closure Factors -/

/-- Positive half-range linear-fractional current factor $C^+(g) = J^+(g) / \phi^+(g)$. -/
noncomputable def factorCPlus (g : ℝ → ℝ) : ℝ := partialCurrentPos g / partialFluxPos g

/-- Negative half-range linear-fractional current factor $C^-(g) = J^-(g) / \phi^-(g)$. -/
noncomputable def factorCNeg (g : ℝ → ℝ) : ℝ := partialCurrentNeg g / partialFluxNeg g

/-- Positive half-range linear-fractional Eddington factor $E^+(g) = K^+(g) / \phi^+(g)$. -/
noncomputable def factorEPlus (g : ℝ → ℝ) : ℝ := partialSecondMomentPos g / partialFluxPos g

/-- Negative half-range linear-fractional Eddington factor $E^-(g) = K^-(g) / \phi^-(g)$. -/
noncomputable def factorENeg (g : ℝ → ℝ) : ℝ := partialSecondMomentNeg g / partialFluxNeg g

lemma factorCPlus_def (g : ℝ → ℝ) :
    factorCPlus g = partialCurrentPos g / partialFluxPos g := rfl
lemma factorCNeg_def (g : ℝ → ℝ) :
    factorCNeg g = partialCurrentNeg g / partialFluxNeg g := rfl
lemma factorEPlus_def (g : ℝ → ℝ) :
    factorEPlus g = partialSecondMomentPos g / partialFluxPos g := rfl
lemma factorENeg_def (g : ℝ → ℝ) :
    factorENeg g = partialSecondMomentNeg g / partialFluxNeg g := rfl

lemma factorCNeg_eq_oriented_ratio (g : ℝ → ℝ) :
    factorCNeg g = (∫ μ in (0 : ℝ)..(-1 : ℝ), μ * g μ) / (∫ μ in (0 : ℝ)..(-1 : ℝ), g μ) := by
  rw [factorCNeg_def, partialCurrentNeg_eq_neg_integral_zero_neg_one,
    partialFluxNeg_eq_neg_integral_zero_neg_one, neg_div_neg_eq]

lemma factorENeg_eq_oriented_ratio (g : ℝ → ℝ) :
    factorENeg g =
      (∫ μ in (0 : ℝ)..(-1 : ℝ), μ ^ 2 * g μ) / (∫ μ in (0 : ℝ)..(-1 : ℝ), g μ) := by
  rw [factorENeg_def, partialSecondMomentNeg_eq_neg_integral_zero_neg_one,
    partialFluxNeg_eq_neg_integral_zero_neg_one, neg_div_neg_eq]

lemma partialCurrentPos_eq_factorCPlus_mul {g : ℝ → ℝ} (h : partialFluxPos g ≠ 0) :
    partialCurrentPos g = factorCPlus g * partialFluxPos g := by
  rw [factorCPlus_def, div_mul_cancel₀ _ h]

lemma partialCurrentNeg_eq_factorCNeg_mul {g : ℝ → ℝ} (h : partialFluxNeg g ≠ 0) :
    partialCurrentNeg g = factorCNeg g * partialFluxNeg g := by
  rw [factorCNeg_def, div_mul_cancel₀ _ h]

lemma partialSecondMomentPos_eq_factorEPlus_mul {g : ℝ → ℝ} (h : partialFluxPos g ≠ 0) :
    partialSecondMomentPos g = factorEPlus g * partialFluxPos g := by
  rw [factorEPlus_def, div_mul_cancel₀ _ h]

lemma partialSecondMomentNeg_eq_factorENeg_mul {g : ℝ → ℝ} (h : partialFluxNeg g ≠ 0) :
    partialSecondMomentNeg g = factorENeg g * partialFluxNeg g := by
  rw [factorENeg_def, div_mul_cancel₀ _ h]

section FactorBounds

private lemma pos_weighted_integral_pos {g w : ℝ → ℝ} (hint : IntervalIntegrable g volume 0 1)
    (hw_cont : ContinuousOn w (Icc 0 1)) (hw_pos : ∀ μ ∈ Ioc (0 : ℝ) 1, 0 < w μ)
    (hg : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ g μ) (hpos : 0 < partialFluxPos g) :
    0 < ∫ μ in (0 : ℝ)..1, w μ * g μ := by
  have h1 : IntervalIntegrable (fun μ => w μ * g μ) volume 0 1 :=
    hint.continuousOn_mul (by rwa [uIcc_of_le zero_le_one])
  have hnn : 0 ≤ᵐ[volume.restrict (uIoc (0 : ℝ) 1)] (fun μ => w μ * g μ) := by
    rw [uIoc_of_le zero_le_one, EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ (fun μ hμ =>
      mul_nonneg (hw_pos μ hμ).le (hg μ (Ioc_subset_Icc_self hμ)))
  have hnn0 : 0 ≤ᵐ[volume.restrict (uIoc (0 : ℝ) 1)] g := by
    rw [uIoc_of_le zero_le_one, EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ (fun μ hμ => hg μ (Ioc_subset_Icc_self hμ))
  rw [partialFluxPos_def, intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn0 hint]
    at hpos
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn h1]
  refine ⟨zero_lt_one, hpos.2.trans_le (measure_mono ?_)⟩
  rintro μ ⟨hμg, hμI⟩
  exact ⟨mul_ne_zero (hw_pos μ hμI).ne' hμg, hμI⟩

private lemma neg_weighted_integral_pos {g w : ℝ → ℝ} (hint : IntervalIntegrable g volume (-1) 0)
    (hw_cont : ContinuousOn w (Icc (-1) 0)) (hw_nonneg : ∀ μ ∈ Icc (-1 : ℝ) 0, 0 ≤ w μ)
    (hw_pos : ∀ μ ∈ Ioo (-1 : ℝ) 0, 0 < w μ) (hg : ∀ μ ∈ Icc (-1 : ℝ) 0, 0 ≤ g μ)
    (hpos : 0 < partialFluxNeg g) :
    0 < ∫ μ in (-1 : ℝ)..0, w μ * g μ := by
  have h1 : IntervalIntegrable (fun μ => w μ * g μ) volume (-1) 0 :=
    hint.continuousOn_mul (by rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)])
  have hnn : 0 ≤ᵐ[volume.restrict (uIoc (-1 : ℝ) 0)] (fun μ => w μ * g μ) := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0), EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ (fun μ hμ =>
      mul_nonneg (hw_nonneg μ (Ioc_subset_Icc_self hμ)) (hg μ (Ioc_subset_Icc_self hμ)))
  have hnn0 : 0 ≤ᵐ[volume.restrict (uIoc (-1 : ℝ) 0)] g := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0), EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ (fun μ hμ => hg μ (Ioc_subset_Icc_self hμ))
  rw [partialFluxNeg_def, intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn0 hint]
    at hpos
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnn h1]
  refine ⟨by norm_num, ?_⟩
  have hsub : Function.support g ∩ Ioo (-1 : ℝ) 0 ⊆
      Function.support (fun μ => w μ * g μ) ∩ Ioc (-1 : ℝ) 0 := by
    rintro μ ⟨hμg, hμI⟩
    exact ⟨mul_ne_zero (hw_pos μ hμI).ne' hμg, Ioo_subset_Ioc_self hμI⟩
  have hmeas : (Function.support g ∩ Ioc (-1 : ℝ) 0) =ᵐ[volume]
      (Function.support g ∩ Ioo (-1 : ℝ) 0) := by
    rw [Set.inter_comm _ (Ioc (-1 : ℝ) 0), Set.inter_comm _ (Ioo (-1 : ℝ) 0)]
    exact Ioo_ae_eq_Ioc.symm.inter EventuallyEqSet.rfl
  rw [measure_congr hmeas] at hpos
  exact hpos.2.trans_le (measure_mono hsub)

lemma factorCPlus_nonneg {g : ℝ → ℝ} (hg : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ g μ) : 0 ≤ factorCPlus g :=
  div_nonneg (partialCurrentPos_nonneg hg) (partialFluxPos_nonneg hg)

lemma factorCPlus_le_one {g : ℝ → ℝ} (hint : IntervalIntegrable g volume 0 1)
    (hg : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ g μ) (hpos : 0 < partialFluxPos g) :
    factorCPlus g ≤ 1 := by
  rw [factorCPlus_def, div_le_one hpos]
  exact intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_mul_id hint) hint
    (fun μ hμ => mul_le_of_le_one_left (hg μ hμ) hμ.2)

lemma factorCPlus_pos {g : ℝ → ℝ} (hint : IntervalIntegrable g volume 0 1)
    (hg : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ g μ) (hpos : 0 < partialFluxPos g) :
    0 < factorCPlus g :=
  div_pos (pos_weighted_integral_pos hint continuousOn_id (fun _ hμ => hμ.1) hg hpos) hpos

lemma factorCNeg_nonpos {g : ℝ → ℝ} (hg : ∀ μ ∈ Icc (-1 : ℝ) 0, 0 ≤ g μ) : factorCNeg g ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (partialCurrentNeg_nonpos hg) (partialFluxNeg_nonneg hg)

lemma neg_one_le_factorCNeg {g : ℝ → ℝ} (hint : IntervalIntegrable g volume (-1) 0)
    (hg : ∀ μ ∈ Icc (-1 : ℝ) 0, 0 ≤ g μ) (hpos : 0 < partialFluxNeg g) :
    -1 ≤ factorCNeg g := by
  rw [factorCNeg_def, le_div_iff₀ hpos, partialFluxNeg_def, partialCurrentNeg_def,
    ← intervalIntegral.integral_const_mul (-1) g]
  exact intervalIntegral.integral_mono_on (by norm_num) (hint.const_mul _)
    (intervalIntegrable_mul_id hint) (fun μ hμ => mul_le_mul_of_nonneg_right hμ.1 (hg μ hμ))

lemma factorCNeg_neg {g : ℝ → ℝ} (hint : IntervalIntegrable g volume (-1) 0)
    (hg : ∀ μ ∈ Icc (-1 : ℝ) 0, 0 ≤ g μ) (hpos : 0 < partialFluxNeg g) :
    factorCNeg g < 0 := by
  rw [factorCNeg_def]
  refine div_neg_of_neg_of_pos ?_ hpos
  rw [partialCurrentNeg_def, ← neg_pos, ← intervalIntegral.integral_neg]
  have h := neg_weighted_integral_pos hint continuous_neg.continuousOn
    (fun _ hμ => neg_nonneg.mpr hμ.2) (fun _ hμ => neg_pos.mpr hμ.2) hg hpos
  refine h.trans_eq (intervalIntegral.integral_congr fun μ _ => ?_)
  ring

lemma factorCPlus_sub_factorCNeg_pos {g : ℝ → ℝ} (hint : IntervalIntegrable g volume (-1) 1)
    (hg : ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ g μ) (hpos : 0 < partialFluxPos g)
    (hneg : 0 < partialFluxNeg g) :
    0 < factorCPlus g - factorCNeg g := by
  have hCp := factorCPlus_pos (intervalIntegrable_zero_one_of_neg_one_one hint)
    (fun μ hμ => hg μ ⟨by linarith [hμ.1], hμ.2⟩) hpos
  have hCn := factorCNeg_neg (intervalIntegrable_neg_one_zero_of_neg_one_one hint)
    (fun μ hμ => hg μ ⟨hμ.1, by linarith [hμ.2]⟩) hneg
  linarith

lemma factorEPlus_nonneg {g : ℝ → ℝ} (hg : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ g μ) : 0 ≤ factorEPlus g :=
  div_nonneg (partialSecondMomentPos_nonneg hg) (partialFluxPos_nonneg hg)

lemma factorEPlus_le_one {g : ℝ → ℝ} (hint : IntervalIntegrable g volume 0 1)
    (hg : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ g μ) (hpos : 0 < partialFluxPos g) :
    factorEPlus g ≤ 1 := by
  rw [factorEPlus_def, div_le_one hpos]
  exact intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_mul_sq hint) hint
    (fun μ hμ => mul_le_of_le_one_left (hg μ hμ) (by nlinarith [hμ.1, hμ.2]))

lemma factorEPlus_pos {g : ℝ → ℝ} (hint : IntervalIntegrable g volume 0 1)
    (hg : ∀ μ ∈ Icc (0 : ℝ) 1, 0 ≤ g μ) (hpos : 0 < partialFluxPos g) :
    0 < factorEPlus g :=
  div_pos (pos_weighted_integral_pos hint (continuousOn_id.pow 2)
    (fun _ hμ => sq_pos_of_pos hμ.1) hg hpos) hpos

lemma factorENeg_nonneg {g : ℝ → ℝ} (hg : ∀ μ ∈ Icc (-1 : ℝ) 0, 0 ≤ g μ) : 0 ≤ factorENeg g :=
  div_nonneg (partialSecondMomentNeg_nonneg hg) (partialFluxNeg_nonneg hg)

lemma factorENeg_le_one {g : ℝ → ℝ} (hint : IntervalIntegrable g volume (-1) 0)
    (hg : ∀ μ ∈ Icc (-1 : ℝ) 0, 0 ≤ g μ) (hpos : 0 < partialFluxNeg g) :
    factorENeg g ≤ 1 := by
  rw [factorENeg_def, div_le_one hpos]
  exact intervalIntegral.integral_mono_on (by norm_num) (intervalIntegrable_mul_sq hint) hint
    (fun μ hμ => mul_le_of_le_one_left (hg μ hμ) (by nlinarith [hμ.1, hμ.2]))

lemma factorENeg_pos {g : ℝ → ℝ} (hint : IntervalIntegrable g volume (-1) 0)
    (hg : ∀ μ ∈ Icc (-1 : ℝ) 0, 0 ≤ g μ) (hpos : 0 < partialFluxNeg g) :
    0 < factorENeg g :=
  div_pos (neg_weighted_integral_pos hint (continuousOn_id.pow 2) (fun μ _ => sq_nonneg μ)
    (fun _ hμ => sq_pos_of_neg hμ.2) hg hpos) hpos

end FactorBounds

section IsotropicBenchmarks

@[simp] lemma partialFluxPos_const (c : ℝ) : partialFluxPos (fun _ => c) = c := by
  simp [partialFluxPos_def]

@[simp] lemma partialFluxNeg_const (c : ℝ) : partialFluxNeg (fun _ => c) = c := by
  simp [partialFluxNeg_def]

@[simp] lemma scalarFluxMoment_const (c : ℝ) : scalarFluxMoment (fun _ => c) = 2 * c := by
  rw [scalarFluxMoment_def, intervalIntegral.integral_const, smul_eq_mul]; ring

@[simp] lemma partialCurrentPos_const (c : ℝ) : partialCurrentPos (fun _ => c) = c / 2 := by
  rw [partialCurrentPos_def, intervalIntegral.integral_mul_const, integral_id]; ring

@[simp] lemma partialCurrentNeg_const (c : ℝ) :
    partialCurrentNeg (fun _ => c) = -(c / 2) := by
  rw [partialCurrentNeg_def, intervalIntegral.integral_mul_const, integral_id]; ring

@[simp] lemma partialSecondMomentPos_const (c : ℝ) :
    partialSecondMomentPos (fun _ => c) = c / 3 := by
  rw [partialSecondMomentPos_def, intervalIntegral.integral_mul_const, integral_pow]; norm_num; ring

@[simp] lemma partialSecondMomentNeg_const (c : ℝ) :
    partialSecondMomentNeg (fun _ => c) = c / 3 := by
  rw [partialSecondMomentNeg_def, intervalIntegral.integral_mul_const, integral_pow]; norm_num; ring

@[simp] lemma factorCPlus_const {c : ℝ} (hc : c ≠ 0) :
    factorCPlus (fun _ => c) = 1 / 2 := by
  rw [factorCPlus_def, partialCurrentPos_const, partialFluxPos_const]; field_simp [hc]

@[simp] lemma factorCNeg_const {c : ℝ} (hc : c ≠ 0) :
    factorCNeg (fun _ => c) = -(1 / 2) := by
  rw [factorCNeg_def, partialCurrentNeg_const, partialFluxNeg_const]; field_simp [hc]

@[simp] lemma factorEPlus_const {c : ℝ} (hc : c ≠ 0) :
    factorEPlus (fun _ => c) = 1 / 3 := by
  rw [factorEPlus_def, partialSecondMomentPos_const, partialFluxPos_const]; field_simp [hc]

@[simp] lemma factorENeg_const {c : ℝ} (hc : c ≠ 0) :
    factorENeg (fun _ => c) = 1 / 3 := by
  rw [factorENeg_def, partialSecondMomentNeg_const, partialFluxNeg_const]; field_simp [hc]

/-- Counterexample demonstrating that the cross-material numerator $\psi_{\ell'}$ in the printed
definition of $C_\ell^\pm$ violates the closure relation $J_\ell^\pm = C_\ell^\pm \phi_\ell^\pm$:
for $\psi_1 = 1$ and $\psi_2 = 2$, the cross-material ratio times $\phi_1^+$ equals $1$, whereas
$J_1^+ = 1 / 2$. -/
theorem eq9_cross_material_typo_counterexample :
    let ψ₁ : ℝ → ℝ := fun _ => 1
    let ψ₂ : ℝ → ℝ := fun _ => 2
    ((∫ μ in (0 : ℝ)..1, μ * ψ₂ μ) / (∫ μ in (0 : ℝ)..1, ψ₁ μ)) * partialFluxPos ψ₁ ≠
      partialCurrentPos ψ₁ := by
  have h1 : (∫ μ in (0 : ℝ)..1, μ * (2 : ℝ)) = 1 := by
    rw [intervalIntegral.integral_mul_const, integral_id]; norm_num
  have h2 : (∫ μ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
  have h3 : partialFluxPos (fun _ => (1 : ℝ)) = 1 := partialFluxPos_const 1
  have h4 : partialCurrentPos (fun _ => (1 : ℝ)) = 1 / 2 := partialCurrentPos_const 1
  dsimp only; rw [h1, h2, h3, h4]; norm_num

end IsotropicBenchmarks

/-! ### Boundary Conditions and Incoming Moments -/

/-- Incoming angular boundary conditions $\psi_\ell^{in+}(\mu)$ ($\mu > 0$, at $x = 0$) and
$\psi_\ell^{in-}(\mu)$ ($\mu < 0$, at $x = X$) for a 1D slab binary stochastic transport
problem. -/
@[ext]
structure SlabBoundaryCond where
  /-- Incoming angular flux $\psi_\ell^{in+}(\mu)$ on $x = 0$ for $\mu \in (0, 1]$. -/
  psiInPos : BinaryMaterial → ℝ → ℝ
  /-- Incoming angular flux $\psi_\ell^{in-}(\mu)$ on $x = X$ for $\mu \in [-1, 0)$. -/
  psiInNeg : BinaryMaterial → ℝ → ℝ

namespace SlabBoundaryCond

variable (bc : SlabBoundaryCond)

/-- Incoming positive partial scalar flux $\phi_\ell^{in,+} = \int_0^1 \psi_\ell^{in+}(\mu)\,d\mu$.
-/
noncomputable def phiInPos (ℓ : BinaryMaterial) : ℝ := partialFluxPos (bc.psiInPos ℓ)

/-- Incoming negative partial scalar flux $\phi_\ell^{in,-} =
-\int_0^{-1} \psi_\ell^{in-}(\mu)\,d\mu = \int_{-1}^0 \psi_\ell^{in-}(\mu)\,d\mu$. -/
noncomputable def phiInNeg (ℓ : BinaryMaterial) : ℝ := partialFluxNeg (bc.psiInNeg ℓ)

/-- Incoming positive partial current $J_\ell^{in+} = \int_0^1 \mu \psi_\ell^{in+}(\mu)\,d\mu$.
-/
noncomputable def jInPos (ℓ : BinaryMaterial) : ℝ := partialCurrentPos (bc.psiInPos ℓ)

/-- Incoming negative partial current $J_\ell^{in-} =
-\int_0^{-1} \mu \psi_\ell^{in-}(\mu)\,d\mu = \int_{-1}^0 \mu \psi_\ell^{in-}(\mu)\,d\mu$. -/
noncomputable def jInNeg (ℓ : BinaryMaterial) : ℝ := partialCurrentNeg (bc.psiInNeg ℓ)

lemma phiInPos_def (ℓ : BinaryMaterial) : bc.phiInPos ℓ = partialFluxPos (bc.psiInPos ℓ) := rfl
lemma phiInNeg_def (ℓ : BinaryMaterial) : bc.phiInNeg ℓ = partialFluxNeg (bc.psiInNeg ℓ) := rfl
lemma jInPos_def (ℓ : BinaryMaterial) : bc.jInPos ℓ = partialCurrentPos (bc.psiInPos ℓ) := rfl
lemma jInNeg_def (ℓ : BinaryMaterial) : bc.jInNeg ℓ = partialCurrentNeg (bc.psiInNeg ℓ) := rfl

lemma phiInNeg_eq_neg_integral_zero_neg_one (ℓ : BinaryMaterial) :
    bc.phiInNeg ℓ = -(∫ μ in (0 : ℝ)..(-1 : ℝ), bc.psiInNeg ℓ μ) :=
  partialFluxNeg_eq_neg_integral_zero_neg_one _

lemma jInNeg_eq_neg_integral_zero_neg_one (ℓ : BinaryMaterial) :
    bc.jInNeg ℓ = -(∫ μ in (0 : ℝ)..(-1 : ℝ), μ * bc.psiInNeg ℓ μ) :=
  partialCurrentNeg_eq_neg_integral_zero_neg_one _

/-- Vacuum boundary conditions $\psi_\ell^{in+} = \psi_\ell^{in-} = 0$. -/
def vacuum : SlabBoundaryCond where
  psiInPos _ _ := 0
  psiInNeg _ _ := 0

@[simp] lemma vacuum_psiInPos (ℓ : BinaryMaterial) (μ : ℝ) : vacuum.psiInPos ℓ μ = 0 := rfl
@[simp] lemma vacuum_psiInNeg (ℓ : BinaryMaterial) (μ : ℝ) : vacuum.psiInNeg ℓ μ = 0 := rfl
@[simp] lemma vacuum_phiInPos (ℓ : BinaryMaterial) : vacuum.phiInPos ℓ = 0 := by
  simp [phiInPos_def, partialFluxPos_def]
@[simp] lemma vacuum_phiInNeg (ℓ : BinaryMaterial) : vacuum.phiInNeg ℓ = 0 := by
  simp [phiInNeg_def, partialFluxNeg_def]
@[simp] lemma vacuum_jInPos (ℓ : BinaryMaterial) : vacuum.jInPos ℓ = 0 := by
  simp [jInPos_def, partialCurrentPos_def]
@[simp] lemma vacuum_jInNeg (ℓ : BinaryMaterial) : vacuum.jInNeg ℓ = 0 := by
  simp [jInNeg_def, partialCurrentNeg_def]

lemma partialFluxPos_eq_phiInPos {ψ : ℝ → ℝ} {ℓ : BinaryMaterial}
    (hbc : ∀ μ ∈ Ioc (0 : ℝ) 1, ψ μ = bc.psiInPos ℓ μ) :
    partialFluxPos ψ = bc.phiInPos ℓ := by
  rw [partialFluxPos_def, phiInPos_def, partialFluxPos_def,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc hbc

lemma partialCurrentPos_eq_jInPos {ψ : ℝ → ℝ} {ℓ : BinaryMaterial}
    (hbc : ∀ μ ∈ Ioc (0 : ℝ) 1, ψ μ = bc.psiInPos ℓ μ) :
    partialCurrentPos ψ = bc.jInPos ℓ := by
  rw [partialCurrentPos_def, jInPos_def, partialCurrentPos_def,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_congr_fun measurableSet_Ioc (fun μ hμ => by rw [hbc μ hμ])

lemma partialFluxNeg_eq_phiInNeg {ψ : ℝ → ℝ} {ℓ : BinaryMaterial}
    (hbc : ∀ μ ∈ Ico (-1 : ℝ) 0, ψ μ = bc.psiInNeg ℓ μ) :
    partialFluxNeg ψ = bc.phiInNeg ℓ := by
  rw [partialFluxNeg_def, phiInNeg_def, partialFluxNeg_def,
    intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun μ hμ => hbc μ (Ioo_subset_Ico_self hμ))

lemma partialCurrentNeg_eq_jInNeg {ψ : ℝ → ℝ} {ℓ : BinaryMaterial}
    (hbc : ∀ μ ∈ Ico (-1 : ℝ) 0, ψ μ = bc.psiInNeg ℓ μ) :
    partialCurrentNeg ψ = bc.jInNeg ℓ := by
  rw [partialCurrentNeg_def, jInNeg_def, partialCurrentNeg_def,
    intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo (fun μ hμ => by
    rw [hbc μ (Ioo_subset_Ico_self hμ)])

end SlabBoundaryCond

/-- Counterexample showing that both printed boundary-moment slips ($\psi_\ell^{in,+}$ inside
$\phi_\ell^{in,-}$ and omitting the leading $-$ sign in $J_\ell^{in,-}$) break boundary matching at
$x = X$: for $\psi_\ell^{in+}(\mu) = 1$, $\psi_\ell^{in-}(\mu) = 2$, and $\psi_\ell(X,\mu) = 2$ on
$[-1, 0)$, the printed formulas give $1 \neq 2$ for $\phi_\ell^-(X)$ and $1 \neq -1$ for
$J_\ell^-(X)$. -/
theorem eq12_and_eq17b_sign_typo_counterexample :
    let bc : SlabBoundaryCond := ⟨fun _ _ => 1, fun _ _ => 2⟩
    let ψAtX : ℝ → ℝ := fun _ => 2
    (-(∫ μ in (0 : ℝ)..(-1 : ℝ), bc.psiInPos .mat1 μ) ≠ partialFluxNeg ψAtX) ∧
      ((∫ μ in (0 : ℝ)..(-1 : ℝ), μ * bc.psiInNeg .mat1 μ) ≠ partialCurrentNeg ψAtX) := by
  have hphi_printed : -(∫ μ in (0 : ℝ)..(-1 : ℝ), (1 : ℝ)) = 1 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  have hphi_true : partialFluxNeg (fun _ => (2 : ℝ)) = 2 := partialFluxNeg_const 2
  have hj_printed : (∫ μ in (0 : ℝ)..(-1 : ℝ), μ * (2 : ℝ)) = 1 := by
    rw [intervalIntegral.integral_mul_const, integral_id]; norm_num
  have hj_true : partialCurrentNeg (fun _ => (2 : ℝ)) = -1 := by
    rw [partialCurrentNeg_const]; norm_num
  dsimp only; refine ⟨?_, ?_⟩
  · rw [hphi_printed, hphi_true]; norm_num
  · rw [hj_printed, hj_true]; norm_num

/-! ### Transport Operator, Classical Solution Predicate, and High-Order Form -/

/-- The high-order streaming-collision-exchange transport differential operator
$\mathcal{L}_\ell u(x, \mu) = \mu \frac{\partial u}{\partial x}(x, \mu) +
(\sigma_{t,\ell} + |\mu|/\lambda_\ell) u(x, \mu)$. -/
noncomputable def transportOpL (M : BinaryStochasticMedium) (ℓ : BinaryMaterial)
    (u : ℝ → ℝ → ℝ) (x μ : ℝ) : ℝ :=
  μ * deriv (fun y => u y μ) x + (M.sigmaT ℓ + |μ| / M.chordLength ℓ) * u x μ

lemma transportOpL_def (M : BinaryStochasticMedium) (ℓ : BinaryMaterial)
    (u : ℝ → ℝ → ℝ) (x μ : ℝ) :
    transportOpL M ℓ u x μ =
      μ * deriv (fun y => u y μ) x + (M.sigmaT ℓ + |μ| / M.chordLength ℓ) * u x μ := rfl

lemma transportOpL_const_mul (M : BinaryStochasticMedium) (ℓ : BinaryMaterial)
    (c : ℝ) (u : ℝ → ℝ → ℝ) (x μ : ℝ) :
    transportOpL M ℓ (fun y ν => c * u y ν) x μ = c * transportOpL M ℓ u x μ := by
  simp only [transportOpL_def, deriv_const_mul_field]; ring

/-- Classical $C^{1,0}$ solution predicate for the 1D slab Levermore–Pomraning binary stochastic
transport problem with distributed isotropic sources $q_\ell(x)$ and boundary conditions `bc`. -/
structure IsBSMTransportSolution (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (bc : SlabBoundaryCond) (ψ : BinaryMaterial → ℝ → ℝ → ℝ) : Prop where
  /-- Continuity of $\psi_\ell(x, \mu)$ on $[0, X] \times [-1, 1]$. -/
  continuousOn_flux : ∀ ℓ, ContinuousOn (fun p : ℝ × ℝ => ψ ℓ p.1 p.2)
    (Icc 0 M.slabWidth ×ˢ Icc (-1 : ℝ) 1)
  /-- Spatial differentiability of $y \mapsto \psi_\ell(y, \mu)$ on $[0, X] \times [-1, 1]$. -/
  differentiableAt_x : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
    DifferentiableAt ℝ (fun y => ψ ℓ y μ) x
  /-- Continuity of the spatial partial derivative $\partial_x \psi_\ell(x, \mu)$ on
  $[0, X] \times [-1, 1]$. -/
  continuousOn_deriv_x : ∀ ℓ, ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => ψ ℓ y p.2) p.1)
    (Icc 0 M.slabWidth ×ˢ Icc (-1 : ℝ) 1)
  /-- Pointwise satisfaction of the LP BSM transport equation on $[0, X] \times [-1, 1]$. -/
  transport_eq : ∀ ℓ, ∀ x ∈ Icc 0 M.slabWidth, ∀ μ ∈ Icc (-1 : ℝ) 1,
    μ * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x + M.sigmaT ℓ * M.prob ℓ * ψ ℓ x μ =
      (1 / 2) * M.sigmaS ℓ * M.prob ℓ * scalarFluxMoment (ψ ℓ x) +
        (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other x μ -
        (|μ| / M.chordLength ℓ) * M.prob ℓ * ψ ℓ x μ +
        (1 / 2) * M.prob ℓ * q ℓ x
  /-- Left boundary condition at $x = 0$ for $\mu \in (0, 1]$. -/
  bc_left : ∀ ℓ, ∀ μ ∈ Ioc (0 : ℝ) 1, ψ ℓ 0 μ = bc.psiInPos ℓ μ
  /-- Right boundary condition at $x = X$ for $\mu \in [-1, 0)$. -/
  bc_right : ∀ ℓ, ∀ μ ∈ Ico (-1 : ℝ) 0, ψ ℓ M.slabWidth μ = bc.psiInNeg ℓ μ

lemma IsBSMTransportSolution.intervalIntegrable_flux {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ) (ℓ : BinaryMaterial) {x : ℝ}
    (hx : x ∈ Icc 0 M.slabWidth) :
    IntervalIntegrable (fun μ => ψ ℓ x μ) volume (-1) 1 :=
  ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    ((hsol.continuousOn_flux ℓ).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hμ => ⟨hx, hμ⟩))

lemma IsBSMTransportSolution.intervalIntegrable_deriv_x {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ) (ℓ : BinaryMaterial) {x : ℝ}
    (hx : x ∈ Icc 0 M.slabWidth) :
    IntervalIntegrable (fun μ => deriv (fun y => ψ ℓ y μ) x) volume (-1) 1 :=
  ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    ((hsol.continuousOn_deriv_x ℓ).comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hμ => ⟨hx, hμ⟩))

/-- Equivalence between the LP BSM transport equation and its high-order operator form
$\mathcal{L}_\ell(p_\ell \psi_\ell) = \frac{1}{2}\sigma_{s,\ell} p_\ell \phi_\ell +
\frac{|\mu|}{\lambda_{\ell'}} p_{\ell'} \psi_{\ell'} + \frac{1}{2} p_\ell q_\ell$. -/
theorem bsm_te_iff_highOrder (M : BinaryStochasticMedium) (q : BinaryMaterial → ℝ → ℝ)
    (ψ : BinaryMaterial → ℝ → ℝ → ℝ) (ℓ : BinaryMaterial) (x μ : ℝ) :
    (μ * deriv (fun y => M.prob ℓ * ψ ℓ y μ) x + M.sigmaT ℓ * M.prob ℓ * ψ ℓ x μ =
      (1 / 2) * M.sigmaS ℓ * M.prob ℓ * scalarFluxMoment (ψ ℓ x) +
        (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other x μ -
        (|μ| / M.chordLength ℓ) * M.prob ℓ * ψ ℓ x μ +
        (1 / 2) * M.prob ℓ * q ℓ x) ↔
    (transportOpL M ℓ (fun y ν => M.prob ℓ * ψ ℓ y ν) x μ =
      (1 / 2) * M.sigmaS ℓ * M.prob ℓ * scalarFluxMoment (ψ ℓ x) +
        (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other x μ +
        (1 / 2) * M.prob ℓ * q ℓ x) := by
  rw [transportOpL_def]; constructor <;> intro h <;> linarith

lemma IsBSMTransportSolution.highOrder_eq {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ) (ℓ : BinaryMaterial) {x : ℝ}
    (hx : x ∈ Icc 0 M.slabWidth) {μ : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    transportOpL M ℓ (fun y ν => M.prob ℓ * ψ ℓ y ν) x μ =
      (1 / 2) * M.sigmaS ℓ * M.prob ℓ * scalarFluxMoment (ψ ℓ x) +
        (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other * ψ ℓ.other x μ +
        (1 / 2) * M.prob ℓ * q ℓ x :=
  (bsm_te_iff_highOrder M q ψ ℓ x μ).mp (hsol.transport_eq ℓ x hx μ hμ)

/-! ### Parametric Differentiation Under Angular Integrals -/

/-- Differentiation under the weighted angular integral $\int_a^b w(\mu) f(x, \mu)\,d\mu$
with respect to $x \in [0, X]$ (within $[0, X]$, valid at endpoints as well as interior points). -/
theorem hasDerivWithinAt_weighted_intervalIntegral {X a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 X ×ˢ Icc (-1 : ℝ) 1))
    (hdiff : ∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ (fun y => f y μ) x)
    (hderiv : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => f y p.2) p.1)
      (Icc 0 X ×ˢ Icc (-1 : ℝ) 1))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 X) :
    HasDerivWithinAt (fun x => ∫ μ in a..b, w μ * f x μ)
      (∫ μ in a..b, w μ * deriv (fun y => f y μ) x₀) (Icc 0 X) x₀ := by
  have hsub : Icc a b ⊆ Icc (-1 : ℝ) 1 := fun μ hμ => ⟨ha.trans hμ.1, hμ.2.trans hb⟩
  have hcomp_d : IsCompact ((fun p : ℝ × ℝ => ‖deriv (fun y => f y p.2) p.1‖) ''
      (Icc 0 X ×ˢ Icc (-1 : ℝ) 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hderiv.norm
  obtain ⟨C, hC'⟩ := hcomp_d.bddAbove
  have hC : ∀ p ∈ Icc 0 X ×ˢ Icc (-1 : ℝ) 1, ‖deriv (fun y => f y p.2) p.1‖ ≤ C :=
    fun p hp => hC' (Set.mem_image_of_mem _ hp)
  have hcomp_w : IsCompact ((fun μ => ‖w μ‖) '' Icc a b) :=
    (isCompact_Icc : IsCompact (Icc a b)).image_of_continuousOn hw.norm
  obtain ⟨Cw, hCw'⟩ := hcomp_w.bddAbove
  have hCw : ∀ μ ∈ Icc a b, ‖w μ‖ ≤ Cw := fun μ hμ => hCw' (Set.mem_image_of_mem _ hμ)
  set l : Filter ℝ := 𝓝[Icc 0 X \ {x₀}] x₀
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hslice : ∀ x ∈ Icc 0 X, ContinuousOn (fun μ => f x μ) (Icc a b) := fun x hx =>
    hf.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hμ => ⟨hx, hsub hμ⟩)
  have hslope_eq : ∀ x ∈ Icc 0 X \ {x₀},
      ∫ μ in Ioc a b, w μ * slope (fun y => f y μ) x₀ x =
        slope (fun y => ∫ μ in a..b, w μ * f y μ) x₀ x := by
    intro x hx
    have hfx : IntervalIntegrable (fun μ => w μ * f x μ) volume a b :=
      (hw.mul (hslice x hx.1)).intervalIntegrable_of_Icc hab
    have hfx₀ : IntervalIntegrable (fun μ => w μ * f x₀ μ) volume a b :=
      (hw.mul (hslice x₀ hx₀)).intervalIntegrable_of_Icc hab
    rw [slope_def_module, ← intervalIntegral.integral_sub hfx hfx₀,
      ← intervalIntegral.integral_smul, intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc (fun μ _ => ?_)
    rw [slope_def_module, smul_eq_mul, smul_eq_mul]; ring
  rw [intervalIntegral.integral_of_le hab]
  refine Filter.Tendsto.congr' (eventually_mem_nhdsWithin.mono hslope_eq) ?_
  have hF_meas : ∀ᶠ x in l, AEStronglyMeasurable
      (fun μ => w μ * slope (fun y => f y μ) x₀ x) (volume.restrict (Ioc a b)) := by
    refine eventually_mem_nhdsWithin.mono (fun x hx => ?_)
    have hcont : ContinuousOn (fun μ => w μ * slope (fun y => f y μ) x₀ x) (Icc a b) := by
      refine hw.mul ?_
      simp_rw [slope_def_module, smul_eq_mul]
      exact continuousOn_const.mul ((hslice x hx.1).sub (hslice x₀ hx₀))
    exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᶠ x in l, ∀ᵐ μ ∂(volume.restrict (Ioc a b)),
      ‖w μ * slope (fun y => f y μ) x₀ x‖ ≤ Cw * C := by
    refine eventually_mem_nhdsWithin.mono (fun x hx => ?_)
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ (fun μ hμ => ?_)
    have hμI : μ ∈ Icc a b := Ioc_subset_Icc_self hμ
    have hμ1 : μ ∈ Icc (-1 : ℝ) 1 := hsub hμI
    have hmvt : ‖f x μ - f x₀ μ‖ ≤ C * ‖x - x₀‖ :=
      (convex_Icc 0 X).norm_image_sub_le_of_norm_deriv_le (fun y hy => hdiff y hy μ hμ1)
        (fun y hy => hC ⟨y, μ⟩ ⟨hy, hμ1⟩) hx₀ hx.1
    have hne0 : ‖x - x₀‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx.2)
    have hslope_bd : ‖slope (fun y => f y μ) x₀ x‖ ≤ C := by
      rw [slope_def_module, norm_smul, norm_inv]
      calc ‖x - x₀‖⁻¹ * ‖f x μ - f x₀ μ‖
          ≤ ‖x - x₀‖⁻¹ * (C * ‖x - x₀‖) :=
            mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr (norm_nonneg _))
        _ = C := by field_simp [hne0]
    rw [norm_mul]
    exact mul_le_mul (hCw μ hμI) hslope_bd (norm_nonneg _)
      (le_trans (norm_nonneg _) (hCw μ hμI))
  have h_lim : ∀ᵐ μ ∂(volume.restrict (Ioc a b)),
      Tendsto (fun x => w μ * slope (fun y => f y μ) x₀ x) l
        (𝓝 (w μ * deriv (fun y => f y μ) x₀)) := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ (fun μ hμ => ?_)
    have hd : HasDerivWithinAt (fun y => f y μ) (deriv (fun y => f y μ) x₀) (Icc 0 X) x₀ :=
      (hdiff x₀ hx₀ μ (hsub (Ioc_subset_Icc_self hμ))).hasDerivAt.hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hd
    exact tendsto_const_nhds.mul hd
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => Cw * C)
    hF_meas h_bound (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_lim

/-- Interior `HasDerivAt` version of differentiation under the weighted angular integral
for $x_0 \in (0, X)$. -/
theorem hasDerivAt_weighted_intervalIntegral {X a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 X ×ˢ Icc (-1 : ℝ) 1))
    (hdiff : ∀ x ∈ Icc 0 X, ∀ μ ∈ Icc (-1 : ℝ) 1, DifferentiableAt ℝ (fun y => f y μ) x)
    (hderiv : ContinuousOn (fun p : ℝ × ℝ => deriv (fun y => f y p.2) p.1)
      (Icc 0 X ×ˢ Icc (-1 : ℝ) 1))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 X) :
    HasDerivAt (fun x => ∫ μ in a..b, w μ * f x μ)
      (∫ μ in a..b, w μ * deriv (fun y => f y μ) x₀) x₀ :=
  (hasDerivWithinAt_weighted_intervalIntegral ha hab hb hw hf hdiff hderiv
    (Ioo_subset_Icc_self hx₀)).hasDerivAt (Icc_mem_nhds hx₀.1 hx₀.2)

lemma IsBSMTransportSolution.hasDerivWithinAt_weighted_integral {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ) (ℓ : BinaryMaterial) {a b : ℝ} (ha : -1 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc 0 M.slabWidth) :
    HasDerivWithinAt (fun x => ∫ μ in a..b, w μ * ψ ℓ x μ)
      (∫ μ in a..b, w μ * deriv (fun y => ψ ℓ y μ) x₀) (Icc 0 M.slabWidth) x₀ :=
  hasDerivWithinAt_weighted_intervalIntegral ha hab hb hw (hsol.continuousOn_flux ℓ)
    (hsol.differentiableAt_x ℓ) (hsol.continuousOn_deriv_x ℓ) hx₀

lemma IsBSMTransportSolution.hasDerivAt_weighted_integral {M : BinaryStochasticMedium}
    {q : BinaryMaterial → ℝ → ℝ} {bc : SlabBoundaryCond} {ψ : BinaryMaterial → ℝ → ℝ → ℝ}
    (hsol : IsBSMTransportSolution M q bc ψ) (ℓ : BinaryMaterial) {a b : ℝ} (ha : -1 ≤ a)
    (hab : a ≤ b) (hb : b ≤ 1) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 M.slabWidth) :
    HasDerivAt (fun x => ∫ μ in a..b, w μ * ψ ℓ x μ)
      (∫ μ in a..b, w μ * deriv (fun y => ψ ℓ y μ) x₀) x₀ :=
  hasDerivAt_weighted_intervalIntegral ha hab hb hw (hsol.continuousOn_flux ℓ)
    (hsol.differentiableAt_x ℓ) (hsol.continuousOn_deriv_x ℓ) hx₀

/-! ### Exact Non-Degenerate Analytical Solution Families -/

section LinearAnisotropicSolution

/-- Medium with distinct mean chord lengths $\lambda_1, \lambda_2 > 0$, common total cross
section $\sigma_t > 0$, and arbitrary scattering cross sections $0 \le \sigma_{s,\ell} \le
\sigma_t$. -/
def linearAnisotropicMedium (X lam1 lam2 sigT sigS1 sigS2 : ℝ)
    (hX : 0 < X) (hl1 : 0 < lam1) (hl2 : 0 < lam2) (hsT : 0 < sigT)
    (hs1 : 0 ≤ sigS1) (hs2 : 0 ≤ sigS2) (h1T : sigS1 ≤ sigT) (h2T : sigS2 ≤ sigT) :
    BinaryStochasticMedium where
  slabWidth := X
  slabWidth_pos := hX
  chordLength | .mat1 => lam1 | .mat2 => lam2
  chordLength_pos | .mat1 => hl1 | .mat2 => hl2
  sigmaT _ := sigT
  sigmaT_nonneg _ := hsT.le
  sigmaS | .mat1 => sigS1 | .mat2 => sigS2
  sigmaS_nonneg | .mat1 => hs1 | .mat2 => hs2
  sigmaS_le_sigmaT | .mat1 => h1T | .mat2 => h2T

/-- Spatially linear, angularly anisotropic exact flux
$\psi_\ell(x, \mu) = A - B x + (B / \sigma_t) \mu$. -/
noncomputable def linearAnisotropicFlux (A B sigT : ℝ) : BinaryMaterial → ℝ → ℝ → ℝ :=
  fun _ x μ => A - B * x + (B / sigT) * μ

/-- Matching distributed isotropic source $q_\ell(x) = 2 (\sigma_t - \sigma_{s,\ell}) (A - B x)$. -/
def linearAnisotropicSource (sigT sigS1 sigS2 A B : ℝ) : BinaryMaterial → ℝ → ℝ
  | .mat1, x => 2 * (sigT - sigS1) * (A - B * x)
  | .mat2, x => 2 * (sigT - sigS2) * (A - B * x)

/-- Exact incoming boundary conditions matching `linearAnisotropicFlux`. -/
noncomputable def linearAnisotropicBC (A B sigT X : ℝ) : SlabBoundaryCond where
  psiInPos _ μ := A + (B / sigT) * μ
  psiInNeg _ μ := A - B * X + (B / sigT) * μ

/-- Proof that `linearAnisotropicFlux` is a classical solution of the LP BSM transport problem
on `linearAnisotropicMedium`. -/
theorem linearAnisotropicSolution_isSolution (X lam1 lam2 sigT sigS1 sigS2 A B : ℝ)
    (hX : 0 < X) (hl1 : 0 < lam1) (hl2 : 0 < lam2) (hsT : 0 < sigT)
    (hs1 : 0 ≤ sigS1) (hs2 : 0 ≤ sigS2) (h1T : sigS1 ≤ sigT) (h2T : sigS2 ≤ sigT) :
    IsBSMTransportSolution
      (linearAnisotropicMedium X lam1 lam2 sigT sigS1 sigS2 hX hl1 hl2 hsT hs1 hs2 h1T h2T)
      (linearAnisotropicSource sigT sigS1 sigS2 A B)
      (linearAnisotropicBC A B sigT X)
      (linearAnisotropicFlux A B sigT) := by
  set M := linearAnisotropicMedium X lam1 lam2 sigT sigS1 sigS2 hX hl1 hl2 hsT hs1 hs2 h1T h2T
  have hderiv : ∀ ℓ x μ, deriv (fun y => linearAnisotropicFlux A B sigT ℓ y μ) x = -B := by
    intro ℓ x μ
    have hfun : (fun y => linearAnisotropicFlux A B sigT ℓ y μ) =
        fun y => (-B) * y + (A + (B / sigT) * μ) := by
      ext y; simp only [linearAnisotropicFlux]; ring
    rw [hfun]
    have hd : HasDerivAt (fun y => (-B) * y + (A + (B / sigT) * μ)) (-B * 1) x :=
      ((hasDerivAt_id' x).const_mul (-B)).add_const (A + (B / sigT) * μ)
    simpa only [mul_one] using hd.deriv
  have hphi : ∀ ℓ x, scalarFluxMoment (linearAnisotropicFlux A B sigT ℓ x) = 2 * (A - B * x) := by
    intro ℓ x
    simp only [scalarFluxMoment_def, linearAnisotropicFlux]
    have h1 : IntervalIntegrable (fun _ : ℝ => A - B * x) volume (-1) 1 :=
      continuousOn_const.intervalIntegrable
    have h2 : IntervalIntegrable (fun μ : ℝ => (B / sigT) * μ) volume (-1) 1 :=
      (continuous_const.mul continuous_id).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ; exact Continuous.continuousOn (by unfold linearAnisotropicFlux; continuity)
  · intro ℓ x _ μ _
    have hfun : (fun y => linearAnisotropicFlux A B sigT ℓ y μ) =
        fun y => (-B) * y + (A + (B / sigT) * μ) := by
      ext y; simp only [linearAnisotropicFlux]; ring
    rw [hfun]; exact ((differentiableAt_id).const_mul (-B)).add_const _
  · intro ℓ
    have hfun : (fun p : ℝ × ℝ => deriv (fun y => linearAnisotropicFlux A B sigT ℓ y p.2) p.1) =
        fun _ => -B := by ext p; exact hderiv ℓ p.1 p.2
    rw [hfun]; exact continuousOn_const
  · intro ℓ x _ μ _
    rw [deriv_const_mul_field, hderiv ℓ x μ, hphi ℓ x]
    have hexch := M.prob_div_chordLength_other ℓ
    have hflux_eq : linearAnisotropicFlux A B sigT ℓ.other x μ =
        linearAnisotropicFlux A B sigT ℓ x μ := rfl
    rw [hflux_eq]
    have hexch0 : (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other *
        linearAnisotropicFlux A B sigT ℓ x μ =
        (|μ| / M.chordLength ℓ) * M.prob ℓ * linearAnisotropicFlux A B sigT ℓ x μ := by
      have h1 : (|μ| / M.chordLength ℓ.other) * M.prob ℓ.other =
          |μ| * (M.prob ℓ.other / M.chordLength ℓ.other) := by ring
      have h2 : (|μ| / M.chordLength ℓ) * M.prob ℓ = |μ| * (M.prob ℓ / M.chordLength ℓ) := by ring
      rw [h1, h2, ← hexch]
    rw [hexch0]
    simp only [M, linearAnisotropicMedium, linearAnisotropicFlux, linearAnisotropicSource]
    cases ℓ <;> field_simp [hsT.ne'] <;> ring
  · intro ℓ μ _; simp [linearAnisotropicFlux, linearAnisotropicBC]
  · intro ℓ μ _; simp [M, linearAnisotropicMedium, linearAnisotropicFlux, linearAnisotropicBC]

/-- Concrete positive, spatially varying, anisotropic witness medium with distinct chord lengths
($\lambda_1 \neq \lambda_2$) and distinct scattering cross sections ($\sigma_{s,1} \neq
\sigma_{s,2}$). -/
noncomputable def linearAnisotropicWitnessMedium : BinaryStochasticMedium :=
  linearAnisotropicMedium 2 1 3 2 (1 / 2) (3 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma linearAnisotropicWitness_isSolution :
    IsBSMTransportSolution linearAnisotropicWitnessMedium
      (linearAnisotropicSource 2 (1 / 2) (3 / 2) 4 1)
      (linearAnisotropicBC 4 1 2 2)
      (linearAnisotropicFlux 4 1 2) :=
  linearAnisotropicSolution_isSolution 2 1 3 2 (1 / 2) (3 / 2) 4 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma linearAnisotropicWitness_flux_pos (ℓ : BinaryMaterial) {x μ : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 2) (hμ : μ ∈ Icc (-1 : ℝ) 1) :
    0 < linearAnisotropicFlux 4 1 2 ℓ x μ := by
  simp only [linearAnisotropicFlux]; linarith [hx.1, hx.2, hμ.1, hμ.2]

lemma linearAnisotropicWitness_current_pos (ℓ : BinaryMaterial) (x : ℝ) :
    0 < currentMoment (linearAnisotropicFlux 4 1 2 ℓ x) := by
  simp only [currentMoment_def, linearAnisotropicFlux]
  have h1 : (fun μ : ℝ => μ * (4 - 1 * x + (1 / 2 : ℝ) * μ)) =
      fun μ => (4 - x) * μ + (1 / 2) * μ ^ 2 := funext fun μ => by ring
  have hi1 : IntervalIntegrable (fun μ : ℝ => (4 - x) * μ) volume (-1) 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable (-1) 1
  have hi2 : IntervalIntegrable (fun μ : ℝ => (1 / 2 : ℝ) * μ ^ 2) volume (-1) 1 :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable (-1) 1
  rw [h1, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num

end LinearAnisotropicSolution

section HeterogeneousAbsorberSolution

/-- Purely absorbing heterogeneous binary stochastic medium with $\sigma_{t,1} \neq \sigma_{t,2}$
and $\lambda_1 \neq \lambda_2$. -/
def heterogeneousAbsorberMedium (X lam1 lam2 sigT1 sigT2 : ℝ)
    (hX : 0 < X) (hl1 : 0 < lam1) (hl2 : 0 < lam2) (ht1 : 0 < sigT1) (ht2 : 0 < sigT2) :
    BinaryStochasticMedium where
  slabWidth := X
  slabWidth_pos := hX
  chordLength | .mat1 => lam1 | .mat2 => lam2
  chordLength_pos | .mat1 => hl1 | .mat2 => hl2
  sigmaT | .mat1 => sigT1 | .mat2 => sigT2
  sigmaT_nonneg | .mat1 => ht1.le | .mat2 => ht2.le
  sigmaS _ := 0
  sigmaS_nonneg _ := le_rfl
  sigmaS_le_sigmaT | .mat1 => ht1.le | .mat2 => ht2.le

/-- Exact spatially homogeneous angular flux for a purely absorbing binary stochastic medium with
material-dependent cross sections and sources, exhibiting genuine non-polynomial $|\mu|$
dependence and $\psi_1 \neq \psi_2$. -/
noncomputable def heterogeneousAbsorberFlux (lam1 lam2 sigT1 sigT2 q1 q2 : ℝ) :
    BinaryMaterial → ℝ → ℝ → ℝ
  | .mat1, _, μ =>
      ((1 / 2) * q1 * sigT2 + (|μ| / 2) * (q1 / lam2 + q2 / lam1)) /
        (sigT1 * sigT2 + |μ| * (sigT1 / lam2 + sigT2 / lam1))
  | .mat2, _, μ =>
      ((1 / 2) * q2 * sigT1 + (|μ| / 2) * (q1 / lam2 + q2 / lam1)) /
        (sigT1 * sigT2 + |μ| * (sigT1 / lam2 + sigT2 / lam1))

/-- Constant distributed source $q_\ell(x) = q_\ell$ for the purely absorbing heterogeneous
solution. -/
def heterogeneousAbsorberSource (q1 q2 : ℝ) : BinaryMaterial → ℝ → ℝ
  | .mat1, _ => q1
  | .mat2, _ => q2

/-- Matching incoming boundary conditions for `heterogeneousAbsorberFlux`. -/
noncomputable def heterogeneousAbsorberBC (lam1 lam2 sigT1 sigT2 q1 q2 : ℝ) :
    SlabBoundaryCond where
  psiInPos ℓ μ := heterogeneousAbsorberFlux lam1 lam2 sigT1 sigT2 q1 q2 ℓ 0 μ
  psiInNeg ℓ μ := heterogeneousAbsorberFlux lam1 lam2 sigT1 sigT2 q1 q2 ℓ 0 μ

private lemma het_denom_pos {lam1 lam2 sigT1 sigT2 : ℝ}
    (hl1 : 0 < lam1) (hl2 : 0 < lam2) (ht1 : 0 < sigT1) (ht2 : 0 < sigT2) (μ : ℝ) :
    0 < sigT1 * sigT2 + |μ| * (sigT1 / lam2 + sigT2 / lam1) := by
  have h1 : 0 < sigT1 * sigT2 := mul_pos ht1 ht2
  have h2 : 0 ≤ |μ| * (sigT1 / lam2 + sigT2 / lam1) :=
    mul_nonneg (abs_nonneg μ) (add_nonneg (div_pos ht1 hl2).le (div_pos ht2 hl1).le)
  linarith

/-- Proof that `heterogeneousAbsorberFlux` is a genuine classical solution of the LP BSM
transport problem with $\sigma_{t,1} \neq \sigma_{t,2}$, $\lambda_1 \neq \lambda_2$, and
$\psi_1 \neq \psi_2$. -/
theorem heterogeneousAbsorberSolution_isSolution (X lam1 lam2 sigT1 sigT2 q1 q2 : ℝ)
    (hX : 0 < X) (hl1 : 0 < lam1) (hl2 : 0 < lam2) (ht1 : 0 < sigT1) (ht2 : 0 < sigT2) :
    IsBSMTransportSolution
      (heterogeneousAbsorberMedium X lam1 lam2 sigT1 sigT2 hX hl1 hl2 ht1 ht2)
      (heterogeneousAbsorberSource q1 q2)
      (heterogeneousAbsorberBC lam1 lam2 sigT1 sigT2 q1 q2)
      (heterogeneousAbsorberFlux lam1 lam2 sigT1 sigT2 q1 q2) := by
  set M := heterogeneousAbsorberMedium X lam1 lam2 sigT1 sigT2 hX hl1 hl2 ht1 ht2
  have hden : ∀ μ : ℝ, sigT1 * sigT2 + |μ| * (sigT1 / lam2 + sigT2 / lam1) ≠ 0 :=
    fun μ => (het_denom_pos hl1 hl2 ht1 ht2 μ).ne'
  have hderiv : ∀ ℓ x μ,
      deriv (fun y => heterogeneousAbsorberFlux lam1 lam2 sigT1 sigT2 q1 q2 ℓ y μ) x = 0 := by
    intro ℓ x μ; cases ℓ <;> simp [heterogeneousAbsorberFlux]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ
    refine Continuous.continuousOn ?_
    cases ℓ <;> refine Continuous.div
      (continuous_const.add (((continuous_abs.comp continuous_snd).div_const 2).mul
        continuous_const))
      (continuous_const.add ((continuous_abs.comp continuous_snd).mul continuous_const))
      (fun p => hden p.2)
  · intro ℓ x _ μ _; cases ℓ <;> exact differentiableAt_const _
  · intro ℓ
    have hfun : (fun p : ℝ × ℝ =>
        deriv (fun y => heterogeneousAbsorberFlux lam1 lam2 sigT1 sigT2 q1 q2 ℓ y p.2) p.1) =
        fun _ => 0 := by ext p; exact hderiv ℓ p.1 p.2
    rw [hfun]; exact continuousOn_const
  · intro ℓ x _ μ _
    rw [deriv_const_mul_field, hderiv ℓ x μ]
    have hdenμ := hden μ
    have hlam1 : lam1 ≠ 0 := hl1.ne'
    have hlam2 : lam2 ≠ 0 := hl2.ne'
    have hsum : lam1 + lam2 ≠ 0 := (add_pos hl1 hl2).ne'
    cases ℓ <;> simp only [M, heterogeneousAbsorberMedium, heterogeneousAbsorberFlux,
        heterogeneousAbsorberSource, BinaryMaterial.other_mat1, BinaryMaterial.other_mat2,
        BinaryStochasticMedium.prob_def] <;>
      field_simp [hdenμ, hlam1, hlam2, hsum] <;> ring
  · intro ℓ μ _; cases ℓ <;> rfl
  · intro ℓ μ _; cases ℓ <;> rfl

/-- Concrete heterogeneous purely absorbing witness with $\sigma_{t,1} = 1 \neq 3 = \sigma_{t,2}$,
$\lambda_1 = 1 \neq 2 = \lambda_2$, $q_1 = 1, q_2 = 2$, strictly positive fluxes, and
$\psi_1 \neq \psi_2$. -/
noncomputable def heterogeneousAbsorberWitnessMedium : BinaryStochasticMedium :=
  heterogeneousAbsorberMedium 2 1 2 1 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma heterogeneousAbsorberWitness_isSolution :
    IsBSMTransportSolution heterogeneousAbsorberWitnessMedium
      (heterogeneousAbsorberSource 1 2)
      (heterogeneousAbsorberBC 1 2 1 3 1 2)
      (heterogeneousAbsorberFlux 1 2 1 3 1 2) :=
  heterogeneousAbsorberSolution_isSolution 2 1 2 1 3 1 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma heterogeneousAbsorberWitness_flux_pos (ℓ : BinaryMaterial) (x μ : ℝ) :
    0 < heterogeneousAbsorberFlux 1 2 1 3 1 2 ℓ x μ := by
  have hd : 0 < (1 : ℝ) * 3 + |μ| * (1 / 2 + 3 / 1) :=
    het_denom_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) μ
  cases ℓ <;> simp only [heterogeneousAbsorberFlux] <;> refine div_pos ?_ hd
  · have h : 0 ≤ (|μ| / 2) * (1 / 2 + 2 / 1) := by positivity
    linarith
  · have h : 0 ≤ (|μ| / 2) * (1 / 2 + 2 / 1) := by positivity
    linarith

lemma heterogeneousAbsorberWitness_distinct_materials (x : ℝ) :
    heterogeneousAbsorberFlux 1 2 1 3 1 2 .mat1 x 0 ≠
      heterogeneousAbsorberFlux 1 2 1 3 1 2 .mat2 x 0 := by
  simp [heterogeneousAbsorberFlux]

end HeterogeneousAbsorberSolution

end Papers.arxiv_2104_01141
