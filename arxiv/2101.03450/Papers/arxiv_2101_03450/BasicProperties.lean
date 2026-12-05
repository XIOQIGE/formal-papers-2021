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

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2101_03450.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2101_03450.ODETools
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Basic Properties, Solution Splitting, and Reduced-System Calculus

Fundamental invariants and ODE calculus for the Lohe hermitian sphere model with adaptive
couplings (LHS-AC) and its Stuart–Landau (`IsSLSol`) and asymptotically Stuart–Landau
(`IsAsympSLSol`) reductions under standard Lean axioms.

## Main declarations

- `lhs_norm_sq_const`, `lhs_norm_eq_one`: conservation of state modulus under skew-Hermitian free
  flow (`L2.2`).
- `lhs_kappa_pos`, `lhs_positivity_of_init_pos`, `lhs_symmetry_of_init_symm`: positivity and
  symmetry preservation of adaptive coupling gains (`L2.1`).
- `exp_smul_skewHermitian_unitary`, `lhs_solution_splitting`, `isLHSSol_of_isNonlinearFlowSol`,
  `antiHebbianLaw_exp_skewHermitian`, `hebbianLaw_exp_skewHermitian`: unitary flow identities and
  the solution splitting correspondence (`L2.3`).
- `isAsympSLSol_of_isSLSol`, `isAsympSLSol_of_isLHSSol`, `norm_eq_one_of_isAsympSLSol`,
  `norm_eq_one_of_isSLSol`, `kappa_pos_of_isAsympSLSol`, `kappa_pos_of_isSLSol`: reductions and
  unit-sphere / gain-positivity invariants for the reduced systems.
- `hasDerivAt_rePair_asympSL`, `hasDerivAt_rePair_sl`, `hasDerivAt_pairDistSqHalf_asympSL`,
  `hasDerivAt_pairDistSqHalf_sl`: pairwise inner-product and squared-distance evolution
  identities.

## Source correspondence

- `arXiv:2101.03450v1`, `main.tex`:
  - Section 2.1 (`L2.1`, `L2.2`, `L2.3`, `N-B-1`, `B-0`, `B-1-1`, `B-1-2`, `B-1-3`)
  - Section 3.2 (`E-1`–`E-1-7`)
  - Section 4 (`D-1-4`, `D-2-1`)
  - Section 5 (`E-2-2`, `NE-5-1`)

## Formalization Notes

- Lemma 2.1(2) (`lhs_symmetry_of_init_symm`) includes the sphere-restricted symmetry hypotheses
  `Γ₀ u v = Γ₀ v u` and `Γ₁ u v = Γ₁ v u` used in the compiled proof (`main.tex:284`).
- Lemma 2.3 (`lhs_solution_splitting`) includes unitary invariance of `Γ₀` and `Γ₁` along
  `exp (t • Ω)` on the unit sphere (`antiHebbianLaw_exp_skewHermitian` and
  `hebbianLaw_exp_skewHermitian` verify this automatically for both canonical coupling laws).
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2101_03450

open Filter Matrix Set Topology
open scoped ComplexConjugate InnerProductSpace Matrix

section InnerProductCalculusHelpers

private lemma hasDerivAt_re_inner_complex {d : ℕ}
    {f g : ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {f' g' : EuclideanSpace ℂ (Fin (d + 1))} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (inner ℂ (f s) (g s)).re)
      ((inner ℂ (f t) g').re + (inner ℂ (g t) f').re) t := by
  have hinner : HasDerivAt (fun s ↦ inner ℂ (f s) (g s))
      (inner ℂ (f t) g' + inner ℂ f' (g t)) t :=
    hf.inner ℂ hg
  have hre : HasDerivAt (fun s ↦ (inner ℂ (f s) (g s)).re)
      (Complex.reCLM (inner ℂ (f t) g' + inner ℂ f' (g t))) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  have hswap : (inner ℂ f' (g t)).re = (inner ℂ (g t) f').re := by
    rw [← inner_conj_symm f' (g t), Complex.conj_re]
  convert hre using 1
  simp [Complex.reCLM_apply, hswap]

private lemma hasDerivAt_norm_sq_complex {d : ℕ}
    {f : ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {f' : EuclideanSpace ℂ (Fin (d + 1))} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (inner ℂ (f t) f').re) t := by
  have h := hasDerivAt_re_inner_complex hf hf
  have heq : (fun s ↦ (inner ℂ (f s) (f s)).re) = fun s ↦ ‖f s‖ ^ 2 := by
    ext s
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) (f s)).symm
  rw [heq] at h
  convert h using 1
  ring

private lemma continuousOn_sum {ι E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] {S : Set ℝ} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun t ↦ ∑ i ∈ s, f i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s has ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) =
        fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t
      exact Finset.sum_insert has
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → ℝ → E} {f' : ι → E} {t : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun r ↦ ∑ i ∈ s, f i r) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : E)
  | insert a s has ih =>
    have hfun : (fun r ↦ ∑ i ∈ insert a s, f i r) =
        fun r ↦ f a r + ∑ i ∈ s, f i r := by
      ext r
      exact Finset.sum_insert has
    rw [hfun, Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma re_natCast_inv_mul (N : ℕ) (w : ℂ) :
    ((N : ℂ)⁻¹ * w).re = (N : ℝ)⁻¹ * w.re := by
  have h : (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.re_ofReal_mul]

private lemma inner_self_eq_ofReal_norm_sq {d : ℕ}
    (u : EuclideanSpace ℂ (Fin (d + 1))) :
    inner ℂ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma re_mul_ofReal (w : ℂ) (r : ℝ) :
    (w * (r : ℂ)).re = w.re * r := by
  rw [mul_comm, Complex.re_ofReal_mul, mul_comm]

private lemma norm_eq_one_of_norm_sq_ode {d : ℕ}
    {f : ℝ → EuclideanSpace ℂ (Fin (d + 1))} {a : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0))
    (hf0 : ‖f 0‖ = 1)
    (ha : ContinuousOn a (Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (a t * (1 - ‖f t‖ ^ 2)) t) :
    ∀ t ≥ 0, ‖f t‖ = 1 := by
  intro T hT
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact hf0
  · set E : ℝ → ℝ := fun s ↦ (‖f s‖ ^ 2 - 1) ^ 2
    have hnsq_cont : ContinuousOn (fun s ↦ ‖f s‖ ^ 2) (Icc 0 T) :=
      ((continuous_pow 2).comp_continuousOn hf.norm).mono Icc_subset_Ici_self
    have hE_cont : ContinuousOn E (Icc 0 T) :=
      (continuous_pow 2).comp_continuousOn (hnsq_cont.sub continuousOn_const)
    have hE0 : E 0 = 0 := by
      simp [E, hf0]
    have hEnn : ∀ s ∈ Icc 0 T, 0 ≤ E s := fun s _ ↦ sq_nonneg _
    have hcomp : IsCompact ((fun s ↦ |a s|) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn (ha.abs.mono Icc_subset_Ici_self)
    obtain ⟨M, hM⟩ := hcomp.bddAbove
    set C : ℝ := 2 * max M 0
    have hEd : ∀ t ∈ Ioo 0 T, HasDerivAt E ((-2 * a t) * E t) t := fun t ht ↦ by
      have h1 : HasDerivAt (fun s ↦ ‖f s‖ ^ 2 - 1) (a t * (1 - ‖f t‖ ^ 2)) t :=
        (hderiv t ht.1).sub_const 1
      exact (h1.pow 2).congr_deriv (by simp only [E]; ring)
    have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (C := C)
      hE_cont (fun t ht ↦ (hEd t ht).differentiableAt) hE0 hEnn
      (fun t ht ↦ by
        rw [(hEd t ht).deriv]
        have ha_le : |a t| ≤ max M 0 :=
          le_trans (hM ⟨t, Ioo_subset_Icc_self ht, rfl⟩) (le_max_left M 0)
        have hneg : -2 * a t ≤ C := by
          dsimp [C]
          linarith [(abs_le.mp ha_le).1]
        exact mul_le_mul_of_nonneg_right hneg (sq_nonneg _))
    have hET : E T = 0 := hE_zero ⟨hT_pos.le, le_rfl⟩
    have hsq1 : ‖f T‖ ^ 2 = 1 := by
      dsimp [E] at hET
      nlinarith
    nlinarith [norm_nonneg (f T)]

end InnerProductCalculusHelpers

section ConservationAndCouplingGains

variable {N d : ℕ}

private lemma re_inner_lhsStateRHS_eq_zero
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hΩ : Ωᴴ = -Ω)
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lam : Fin N → Fin N → ℝ) (i : Fin N) :
    (inner ℂ (z i) (lhsStateRHS Ω z κ lam i)).re = 0 := by
  rw [lhsStateRHS_def, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re]
  have h1 : (inner ℂ (z i) (Matrix.toLpLin 2 2 Ω (z i))).re = 0 :=
    re_inner_toLpLin_skewHermitian_eq_zero hΩ (z i)
  have h2 : (inner ℂ (z i)
      ((N : ℂ)⁻¹ • ∑ k : Fin N, (κ i k : ℂ) •
        (inner ℂ (z i) (z i) • z k - inner ℂ (z k) (z i) • z i))).re = 0 := by
    rw [inner_smul_right, re_natCast_inv_mul, inner_sum, Complex.re_sum]
    have hzero : ∑ k : Fin N,
        (inner ℂ (z i) ((κ i k : ℂ) •
          (inner ℂ (z i) (z i) • z k - inner ℂ (z k) (z i) • z i))).re = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hswap : (inner ℂ (z k) (z i)).re = (inner ℂ (z i) (z k)).re := by
        rw [← inner_conj_symm (z k) (z i), Complex.conj_re]
      rw [inner_smul_right, Complex.re_ofReal_mul, inner_sub_right,
        inner_smul_right, inner_smul_right, inner_self_eq_ofReal_norm_sq,
        Complex.sub_re, Complex.re_ofReal_mul, re_mul_ofReal, hswap]
      ring
    rw [hzero, mul_zero]
  have h3 : (inner ℂ (z i)
      ((N : ℂ)⁻¹ • ∑ k : Fin N, (lam i k : ℂ) •
        ((inner ℂ (z i) (z k) - inner ℂ (z k) (z i)) • z i))).re = 0 := by
    rw [inner_smul_right, re_natCast_inv_mul, inner_sum, Complex.re_sum]
    have hzero : ∑ k : Fin N,
        (inner ℂ (z i) ((lam i k : ℂ) •
          ((inner ℂ (z i) (z k) - inner ℂ (z k) (z i)) • z i))).re = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hswap : (inner ℂ (z k) (z i)).re = (inner ℂ (z i) (z k)).re := by
        rw [← inner_conj_symm (z k) (z i), Complex.conj_re]
      rw [inner_smul_right, Complex.re_ofReal_mul, inner_smul_right,
        inner_self_eq_ofReal_norm_sq, re_mul_ofReal, Complex.sub_re, hswap]
      ring
    rw [hzero, mul_zero]
  linarith

/-- Conservation of squared state modulus along classical solutions of the LHS-AC system with
skew-Hermitian frequency matrix `Ω`. -/
theorem lhs_norm_sq_const
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {γ₀ γ₁ μ₀ μ₁ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol Ω γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ z κ lam)
    (hΩ : Ωᴴ = -Ω) :
    ∀ i : Fin N, ∀ t ≥ 0, ‖z i t‖ ^ 2 = ‖z i 0‖ ^ 2 := by
  rw [isLHSSol_iff] at hsol
  obtain ⟨hz_cont, _, _, hz_deriv, _, _⟩ := hsol
  intro i
  refine eq_on_Ici_of_hasDerivAt_zero
    ((continuous_pow 2).comp_continuousOn (hz_cont i).norm) fun t ht ↦ ?_
  have hd := hasDerivAt_norm_sq_complex (hz_deriv i t ht)
  have h0 := re_inner_lhsStateRHS_eq_zero hΩ (fun l ↦ z l t)
    (fun a b ↦ κ a b t) (fun a b ↦ lam a b t) i
  rw [h0, mul_zero] at hd
  exact hd

/-- Unit-modulus invariance along classical solutions of the LHS-AC system with skew-Hermitian
frequency matrix `Ω`. -/
theorem lhs_norm_eq_one
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {γ₀ γ₁ μ₀ μ₁ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol Ω γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ z κ lam)
    (hΩ : Ωᴴ = -Ω)
    (hz0 : ∀ i : Fin N, ‖z i 0‖ = 1) :
    ∀ i : Fin N, ∀ t ≥ 0, ‖z i t‖ = 1 := by
  intro i t ht
  have hsq := lhs_norm_sq_const hsol hΩ i t ht
  rw [hz0 i, one_pow] at hsq
  nlinarith [norm_nonneg (z i t)]

/-- Preservation of strict positivity of the Lohe sphere coupling gains `κ` along solutions on
the unit sphere when `Γ₀` is nonnegative on the unit sphere and `μ₀ ≥ 0`. -/
theorem lhs_kappa_pos
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {γ₀ γ₁ μ₀ μ₁ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol Ω γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ z κ lam)
    (hΩ : Ωᴴ = -Ω)
    (hz0 : ∀ i : Fin N, ‖z i 0‖ = 1)
    (hμ₀ : 0 ≤ μ₀)
    (hΓ₀ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → 0 ≤ Γ₀ u v)
    (hκ0 : ∀ i j : Fin N, 0 < κ i j 0) :
    ∀ i j : Fin N, ∀ t ≥ 0, 0 < κ i j t := by
  have hnorm := lhs_norm_eq_one hsol hΩ hz0
  obtain ⟨_, hκ_cont, _, _, hκ_deriv, _⟩ := (isLHSSol_iff _ _ _ _ _ _ _ _ _ _).mp hsol
  intro i j t ht
  have hlow := linear_ode_lower_exp (hκ_cont i j) (fun s hs ↦ hκ_deriv i j s hs)
    (fun s hs ↦ by
      have hnn : 0 ≤ μ₀ * Γ₀ (z i s) (z j s) :=
        mul_nonneg hμ₀ (hΓ₀ _ _ (hnorm i s hs.le) (hnorm j s hs.le))
      linarith) t ht
  exact lt_of_lt_of_le (mul_pos (hκ0 i j) (Real.exp_pos _)) hlow

private lemma lhs_lam_pos
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {γ₀ γ₁ μ₀ μ₁ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol Ω γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ z κ lam)
    (hΩ : Ωᴴ = -Ω)
    (hz0 : ∀ i : Fin N, ‖z i 0‖ = 1)
    (hμ₁ : 0 ≤ μ₁)
    (hΓ₁ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → 0 ≤ Γ₁ u v)
    (hlam0 : ∀ i j : Fin N, 0 < lam i j 0) :
    ∀ i j : Fin N, ∀ t ≥ 0, 0 < lam i j t := by
  have hnorm := lhs_norm_eq_one hsol hΩ hz0
  obtain ⟨_, _, hlam_cont, _, _, hlam_deriv⟩ := (isLHSSol_iff _ _ _ _ _ _ _ _ _ _).mp hsol
  intro i j t ht
  have hlow := linear_ode_lower_exp (hlam_cont i j) (fun s hs ↦ hlam_deriv i j s hs)
    (fun s hs ↦ by
      have hnn : 0 ≤ μ₁ * Γ₁ (z i s) (z j s) :=
        mul_nonneg hμ₁ (hΓ₁ _ _ (hnorm i s hs.le) (hnorm j s hs.le))
      linarith) t ht
  exact lt_of_lt_of_le (mul_pos (hlam0 i j) (Real.exp_pos _)) hlow

/-- Positivity preservation for both adaptive coupling gain matrices `κ` and `lam` when the
coupling laws take nonnegative values on the hermitian unit sphere. -/
theorem lhs_positivity_of_init_pos
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {γ₀ γ₁ μ₀ μ₁ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol Ω γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ z κ lam)
    (hΩ : Ωᴴ = -Ω)
    (hz0 : ∀ i : Fin N, ‖z i 0‖ = 1)
    (hμ₀ : 0 ≤ μ₀) (hμ₁ : 0 ≤ μ₁)
    (hΓ₀ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → 0 ≤ Γ₀ u v)
    (hΓ₁ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → 0 ≤ Γ₁ u v)
    (hκ0 : ∀ i j : Fin N, 0 < κ i j 0)
    (hlam0 : ∀ i j : Fin N, 0 < lam i j 0) :
    ∀ t > 0, ∀ i j : Fin N, 0 < κ i j t ∧ 0 < lam i j t := by
  intro t ht i j
  exact ⟨lhs_kappa_pos hsol hΩ hz0 hμ₀ hΓ₀ hκ0 i j t ht.le,
    lhs_lam_pos hsol hΩ hz0 hμ₁ hΓ₁ hlam0 i j t ht.le⟩

/-- Symmetry preservation for both adaptive coupling gain matrices `κ` and `lam` when the
coupling laws `Γ₀` and `Γ₁` are symmetric on the hermitian unit sphere. -/
theorem lhs_symmetry_of_init_symm
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {γ₀ γ₁ μ₀ μ₁ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol Ω γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ z κ lam)
    (hΩ : Ωᴴ = -Ω)
    (hz0 : ∀ i : Fin N, ‖z i 0‖ = 1)
    (hΓ₀_symm : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → Γ₀ u v = Γ₀ v u)
    (hΓ₁_symm : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → Γ₁ u v = Γ₁ v u)
    (hκ0 : ∀ i j : Fin N, κ i j 0 = κ j i 0)
    (hlam0 : ∀ i j : Fin N, lam i j 0 = lam j i 0) :
    ∀ t ≥ 0, ∀ i j : Fin N, κ i j t = κ j i t ∧ lam i j t = lam j i t := by
  have hnorm := lhs_norm_eq_one hsol hΩ hz0
  rw [isLHSSol_iff] at hsol
  obtain ⟨_, hκ_cont, hlam_cont, _, hκ_deriv, hlam_deriv⟩ := hsol
  intro t ht i j
  constructor
  · have hdiff := linear_ode_eq_exp (y := fun s ↦ κ i j s - κ j i s) (γ := γ₀)
      ((hκ_cont i j).sub (hκ_cont j i))
      (fun s hs ↦ ((hκ_deriv i j s hs).sub (hκ_deriv j i s hs)).congr_deriv (by
        rw [hΓ₀_symm _ _ (hnorm i s hs.le) (hnorm j s hs.le)]
        ring)) t ht
    rw [hκ0 i j, sub_self, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff
  · have hdiff := linear_ode_eq_exp (y := fun s ↦ lam i j s - lam j i s) (γ := γ₁)
      ((hlam_cont i j).sub (hlam_cont j i))
      (fun s hs ↦ ((hlam_deriv i j s hs).sub (hlam_deriv j i s hs)).congr_deriv (by
        rw [hΓ₁_symm _ _ (hnorm i s hs.le) (hnorm j s hs.le)]
        ring)) t ht
    rw [hlam0 i j, sub_self, zero_mul] at hdiff
    exact sub_eq_zero.mp hdiff

end ConservationAndCouplingGains

section SolutionSplitting

variable {N d : ℕ}

/-- Left-inverse identity `exp (-(t • Ω)) * exp (t • Ω) = 1` for matrix exponentials. -/
theorem exp_neg_smul_mul_exp_smul (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (t : ℝ) :
    NormedSpace.exp (-(t • Ω)) * NormedSpace.exp (t • Ω) = 1 := by
  have h := (Matrix.exp_add_of_commute (-(t • Ω)) (t • Ω) (Commute.refl (t • Ω)).neg_left).symm
  rwa [neg_add_cancel, NormedSpace.exp_zero] at h

/-- Right-inverse identity `exp (t • Ω) * exp (-(t • Ω)) = 1` for matrix exponentials. -/
theorem exp_smul_mul_exp_neg_smul (Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) (t : ℝ) :
    NormedSpace.exp (t • Ω) * NormedSpace.exp (-(t • Ω)) = 1 := by
  have h := (Matrix.exp_add_of_commute (t • Ω) (-(t • Ω)) (Commute.refl (t • Ω)).neg_right).symm
  rwa [add_neg_cancel, NormedSpace.exp_zero] at h

/-- Conjugate transpose of `exp (t • Ω)` when `Ω` is skew-Hermitian. -/
theorem exp_smul_skewHermitian_conjTranspose
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hΩ : Ωᴴ = -Ω) (t : ℝ) :
    (NormedSpace.exp (t • Ω))ᴴ = NormedSpace.exp (-(t • Ω)) := by
  rw [← Matrix.exp_conjTranspose]
  congr 1
  ext α β
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.neg_apply,
    Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hentry : (starRingEnd ℂ) (Ω β α) = -Ω α β := by
    have h := congr_fun (congr_fun hΩ α) β
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using h
  rw [hentry]
  ring

/-- Unitarity `(exp (t • Ω))ᴴ * exp (t • Ω) = 1` when `Ω` is skew-Hermitian. -/
theorem exp_smul_skewHermitian_unitary
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hΩ : Ωᴴ = -Ω) (t : ℝ) :
    (NormedSpace.exp (t • Ω))ᴴ * NormedSpace.exp (t • Ω) = 1 := by
  rw [exp_smul_skewHermitian_conjTranspose hΩ t]
  exact exp_neg_smul_mul_exp_smul Ω t

/-- Unitary invariance of `antiHebbianLaw` under the flow `exp (t • Ω)` generated by a
skew-Hermitian matrix `Ω`. -/
theorem antiHebbianLaw_exp_skewHermitian
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hΩ : Ωᴴ = -Ω) (t : ℝ)
    (u v : EuclideanSpace ℂ (Fin (d + 1))) :
    antiHebbianLaw (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) u)
      (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) v) = antiHebbianLaw u v := by
  rw [antiHebbianLaw_apply, antiHebbianLaw_apply, ← map_sub,
    norm_toLpLin_unitary (exp_smul_skewHermitian_unitary hΩ t)]

/-- Unitary invariance of `hebbianLaw` under the flow `exp (t • Ω)` generated by a
skew-Hermitian matrix `Ω`. -/
theorem hebbianLaw_exp_skewHermitian
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} (hΩ : Ωᴴ = -Ω) (t : ℝ)
    (u v : EuclideanSpace ℂ (Fin (d + 1))) :
    hebbianLaw (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) u)
      (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) v) = hebbianLaw u v := by
  rw [hebbianLaw_apply, hebbianLaw_apply, ← map_sub,
    norm_toLpLin_unitary (exp_smul_skewHermitian_unitary hΩ t)]

private lemma euclidean_eq_sum_single (x : EuclideanSpace ℂ (Fin (d + 1))) :
    x = ∑ α : Fin (d + 1), x α • EuclideanSpace.single α (1 : ℂ) := by
  ext γ
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma coord_eq_inner_single (x : EuclideanSpace ℂ (Fin (d + 1)))
    (β : Fin (d + 1)) :
    x β = inner ℂ (EuclideanSpace.single β (1 : ℂ)) x := by
  rw [EuclideanSpace.inner_single_left, map_one, one_mul]

private lemma toLpLin_eq_sum_single (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (x : EuclideanSpace ℂ (Fin (d + 1))) :
    Matrix.toLpLin 2 2 A x =
      ∑ α : Fin (d + 1), (∑ β : Fin (d + 1), A α β * x β) • EuclideanSpace.single α (1 : ℂ) := by
  conv_lhs => rw [euclidean_eq_sum_single (Matrix.toLpLin 2 2 A x)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

section ExpDerivativeHelpers

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_exp_smul_entry (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (α β : Fin (d + 1)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) α β)
      ((NormedSpace.exp (t • M) * M) α β) t := by
  let evalCLM : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →L[ℝ] ℂ :=
    (Matrix.entryLinearMap ℝ ℂ α β).mkContinuous 1 fun A ↦ by
      simpa using Matrix.norm_apply_le_linfty_opNorm A α β
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M))
      (NormedSpace.exp (t • M) * M) t :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) M t
  exact evalCLM.hasFDerivAt.comp_hasDerivAt t hexp

private lemma hasDerivAt_exp_smul_entry' (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (α β : Fin (d + 1)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) α β)
      ((M * NormedSpace.exp (t • M)) α β) t := by
  let evalCLM : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ →L[ℝ] ℂ :=
    (Matrix.entryLinearMap ℝ ℂ α β).mkContinuous 1 fun A ↦ by
      simpa using Matrix.norm_apply_le_linfty_opNorm A α β
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M))
      (M * NormedSpace.exp (t • M)) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) M t
  exact evalCLM.hasFDerivAt.comp_hasDerivAt t hexp

end ExpDerivativeHelpers

private lemma toLpLin_fun_eq_sum_single
    (A : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    (v : ℝ → EuclideanSpace ℂ (Fin (d + 1))) :
    (fun s ↦ Matrix.toLpLin 2 2 (A s) (v s)) =
      fun s ↦ ∑ α : Fin (d + 1),
        (∑ β : Fin (d + 1), A s α β * v s β) • EuclideanSpace.single α (1 : ℂ) := by
  ext s γ
  exact congr_arg (fun u ↦ u γ) (toLpLin_eq_sum_single (A s) (v s))

private lemma continuousOn_toLpLin_exp_smul (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    {v : ℝ → EuclideanSpace ℂ (Fin (d + 1))} {S : Set ℝ}
    (hv : ContinuousOn v S) :
    ContinuousOn (fun s ↦ Matrix.toLpLin 2 2 (NormedSpace.exp (s • M)) (v s)) S := by
  rw [toLpLin_fun_eq_sum_single (fun s ↦ NormedSpace.exp (s • M)) v]
  refine continuousOn_sum Finset.univ fun α _ ↦ ?_
  have hβ_sum : ContinuousOn
      (fun s : ℝ ↦ ∑ β : Fin (d + 1), NormedSpace.exp (s • M) α β * v s β) S := by
    refine continuousOn_sum Finset.univ fun β _ ↦ ?_
    have hentry : Continuous (fun s : ℝ ↦ NormedSpace.exp (s • M) α β) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_exp_smul_entry M α β t).continuousAt
    have hvβ : ContinuousOn (fun s ↦ v s β) S := by
      have heqβ : (fun s ↦ v s β) =
          fun s ↦ inner ℂ (EuclideanSpace.single β (1 : ℂ)) (v s) :=
        funext fun s ↦ coord_eq_inner_single (v s) β
      rw [heqβ]
      exact (continuousOn_const (c := EuclideanSpace.single β (1 : ℂ))).inner hv
    exact hentry.continuousOn.mul hvβ
  exact hβ_sum.smul continuousOn_const

private lemma hasDerivAt_toLpLin_matrix
    {A : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {A' : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {v : ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {v' : EuclideanSpace ℂ (Fin (d + 1))} {t : ℝ}
    (hA : ∀ α β, HasDerivAt (fun s ↦ A s α β) (A' α β) t)
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ Matrix.toLpLin 2 2 (A s) (v s))
      (Matrix.toLpLin 2 2 A' (v t) + Matrix.toLpLin 2 2 (A t) v') t := by
  rw [toLpLin_fun_eq_sum_single A v]
  have hsum : HasDerivAt
      (fun s : ℝ ↦ ∑ α : Fin (d + 1),
        (∑ β : Fin (d + 1), A s α β * v s β) • EuclideanSpace.single α (1 : ℂ))
      (∑ α : Fin (d + 1),
        (∑ β : Fin (d + 1), (A' α β * v t β + A t α β * v' β)) •
          EuclideanSpace.single α (1 : ℂ)) t := by
    refine hasDerivAt_finset_sum Finset.univ fun α _ ↦ ?_
    have hβ_sum : HasDerivAt
        (fun s : ℝ ↦ ∑ β : Fin (d + 1), A s α β * v s β)
        (∑ β : Fin (d + 1), (A' α β * v t β + A t α β * v' β)) t := by
      refine hasDerivAt_finset_sum Finset.univ fun β _ ↦ ?_
      have hvβ : HasDerivAt (fun s ↦ v s β) (v' β) t := by
        have heqβ : (fun s ↦ v s β) =
            fun s ↦ inner ℂ (EuclideanSpace.single β (1 : ℂ)) (v s) :=
          funext fun s ↦ coord_eq_inner_single (v s) β
        rw [heqβ, coord_eq_inner_single v' β]
        simpa using (hasDerivAt_const t (EuclideanSpace.single β (1 : ℂ))).inner ℂ hv
      exact (hA α β).mul hvβ
    exact hβ_sum.smul_const (EuclideanSpace.single α (1 : ℂ))
  convert hsum using 1
  rw [toLpLin_eq_sum_single, toLpLin_eq_sum_single, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← add_smul, ← Finset.sum_add_distrib]

private lemma hasDerivAt_toLpLin_exp_smul (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    {v : ℝ → EuclideanSpace ℂ (Fin (d + 1))} {v' : EuclideanSpace ℂ (Fin (d + 1))} {t : ℝ}
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ Matrix.toLpLin 2 2 (NormedSpace.exp (s • M)) (v s))
      (Matrix.toLpLin 2 2 (NormedSpace.exp (t • M) * M) (v t) +
        Matrix.toLpLin 2 2 (NormedSpace.exp (t • M)) v') t :=
  hasDerivAt_toLpLin_matrix (fun α β ↦ hasDerivAt_exp_smul_entry M α β t) hv

private lemma hasDerivAt_toLpLin_exp_smul' (M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
    {v : ℝ → EuclideanSpace ℂ (Fin (d + 1))} {v' : EuclideanSpace ℂ (Fin (d + 1))} {t : ℝ}
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ Matrix.toLpLin 2 2 (NormedSpace.exp (s • M)) (v s))
      (Matrix.toLpLin 2 2 (M * NormedSpace.exp (t • M)) (v t) +
        Matrix.toLpLin 2 2 (NormedSpace.exp (t • M)) v') t :=
  hasDerivAt_toLpLin_matrix (fun α β ↦ hasDerivAt_exp_smul_entry' M α β t) hv

/-- Solution splitting for the LHS-AC system: pulling a classical unit-sphere solution back
along `exp ((-t) • Ω)` produces a unit-sphere solution of the zero-frequency nonlinear flow,
assuming the coupling laws are invariant under `exp (t • Ω)` on the unit sphere. -/
theorem lhs_solution_splitting
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {γ₀ γ₁ μ₀ μ₁ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol Ω γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ z κ lam)
    (hΩ : Ωᴴ = -Ω)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hΓ₀_inv : ∀ t : ℝ, t > 0 → ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 →
      Γ₀ (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) u)
        (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) v) = Γ₀ u v)
    (hΓ₁_inv : ∀ t : ℝ, t > 0 → ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 →
      Γ₁ (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) u)
        (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) v) = Γ₁ u v) :
    let w : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)) :=
      fun j t ↦ Matrix.toLpLin 2 2 (NormedSpace.exp ((-t) • Ω)) (z j t)
    (∀ j : Fin N, w j 0 = z j 0) ∧
    (∀ j : Fin N, ∀ t ≥ 0, ‖w j t‖ = 1) ∧
    IsNonlinearFlowSol γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ w κ lam ∧
    (∀ j : Fin N, ∀ t ≥ 0, z j t = Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) (w j t)) := by
  have hznorm := lhs_norm_eq_one hsol hΩ hz0
  rw [isLHSSol_iff] at hsol
  obtain ⟨hz_cont, hκ_cont, hlam_cont, hz_deriv, hκ_deriv, hlam_deriv⟩ := hsol
  set w : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)) :=
    fun j t ↦ Matrix.toLpLin 2 2 (NormedSpace.exp ((-t) • Ω)) (z j t)
  have hw_eq : ∀ j : Fin N, w j =
      fun s ↦ Matrix.toLpLin 2 2 (NormedSpace.exp (s • (-Ω))) (z j s) := fun j ↦ by
    dsimp [w]
    ext s α
    rw [neg_smul, smul_neg]
  have hw0 : ∀ j : Fin N, w j 0 = z j 0 := fun j ↦ by
    simp [w, NormedSpace.exp_zero, Matrix.toLpLin_one]
  have hwnorm : ∀ j : Fin N, ∀ t ≥ 0, ‖w j t‖ = 1 := fun j t ht ↦ by
    dsimp [w]
    rw [norm_toLpLin_unitary (exp_smul_skewHermitian_unitary hΩ (-t)), hznorm j t ht]
  have hz_rec : ∀ j : Fin N, ∀ t : ℝ,
      z j t = Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) (w j t) := fun j t ↦ by
    dsimp [w]
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, neg_smul,
      exp_smul_mul_exp_neg_smul, Matrix.toLpLin_one, LinearMap.id_apply]
  refine ⟨hw0, hwnorm, ?_, fun j t _ ↦ hz_rec j t⟩
  rw [isNonlinearFlowSol_iff]
  refine ⟨?_, hκ_cont, hlam_cont, ?_, ?_, ?_⟩
  · intro j
    rw [hw_eq j]
    exact continuousOn_toLpLin_exp_smul (-Ω) (hz_cont j)
  · intro j t ht
    have hd : HasDerivAt (w j)
        (Matrix.toLpLin 2 2 (NormedSpace.exp (t • (-Ω)) * (-Ω)) (z j t) +
          Matrix.toLpLin 2 2 (NormedSpace.exp (t • (-Ω)))
            (lhsStateRHS Ω (fun i ↦ z i t) (fun i k ↦ κ i k t) (fun i k ↦ lam i k t) j)) t := by
      rw [hw_eq j]
      exact hasDerivAt_toLpLin_exp_smul (-Ω) (hz_deriv j t ht)
    convert hd using 1
    have hsmul : t • (-Ω) = (-t) • Ω := by rw [smul_neg, neg_smul]
    rw [hsmul, mul_neg, map_neg, LinearMap.neg_apply, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply, lhsStateRHS_def, map_add, map_add]
    have hcancel : ∀ a b c : EuclideanSpace ℂ (Fin (d + 1)), -a + (a + b + c) = b + c :=
      fun a b c ↦ by abel
    rw [hcancel, nonlinearFlowStateRHS_def]
    have hinner_eq : ∀ u v : EuclideanSpace ℂ (Fin (d + 1)),
        inner ℂ (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) u)
          (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) v) = inner ℂ u v :=
      inner_toLpLin_unitary (exp_smul_skewHermitian_unitary hΩ t)
    congr 1
    · rw [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_self_eq_one_of_norm_eq_one (hznorm j t ht.le), one_smul,
        map_smul, map_sub, map_smul]
      have hzk : Matrix.toLpLin 2 2 (NormedSpace.exp ((-t) • Ω)) (z k t) = w k t := rfl
      have hzj : Matrix.toLpLin 2 2 (NormedSpace.exp ((-t) • Ω)) (z j t) = w j t := rfl
      have hip : inner ℂ (z k t) (z j t) = inner ℂ (w k t) (w j t) := by
        rw [hz_rec k t, hz_rec j t, hinner_eq]
      rw [hzk, hzj, hip]
    · rw [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_smul]
      have hzj : Matrix.toLpLin 2 2 (NormedSpace.exp ((-t) • Ω)) (z j t) = w j t := rfl
      have hip1 : inner ℂ (z j t) (z k t) = inner ℂ (w j t) (w k t) := by
        rw [hz_rec j t, hz_rec k t, hinner_eq]
      have hip2 : inner ℂ (z k t) (z j t) = inner ℂ (w k t) (w j t) := by
        rw [hz_rec k t, hz_rec j t, hinner_eq]
      rw [hzj, hip1, hip2]
  · intro j k t ht
    have hΓeq : Γ₀ (z j t) (z k t) = Γ₀ (w j t) (w k t) := by
      rw [hz_rec j t, hz_rec k t]
      exact hΓ₀_inv t ht (w j t) (w k t) (hwnorm j t ht.le) (hwnorm k t ht.le)
    rw [← hΓeq]
    exact hκ_deriv j k t ht
  · intro j k t ht
    have hΓeq : Γ₁ (z j t) (z k t) = Γ₁ (w j t) (w k t) := by
      rw [hz_rec j t, hz_rec k t]
      exact hΓ₁_inv t ht (w j t) (w k t) (hwnorm j t ht.le) (hwnorm k t ht.le)
    rw [← hΓeq]
    exact hlam_deriv j k t ht

private lemma re_inner_nonlinearFlowStateRHS
    (w : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lam : Fin N → Fin N → ℝ) (j : Fin N) :
    (inner ℂ (w j) (nonlinearFlowStateRHS w κ lam j)).re =
      ((N : ℝ)⁻¹ * ∑ k : Fin N, κ j k * rePair w j k) * (1 - ‖w j‖ ^ 2) := by
  rw [nonlinearFlowStateRHS_def, inner_add_right, Complex.add_re]
  have h1 : (inner ℂ (w j)
      ((N : ℂ)⁻¹ • ∑ k : Fin N, (κ j k : ℂ) • (w k - inner ℂ (w k) (w j) • w j))).re =
      ((N : ℝ)⁻¹ * ∑ k : Fin N, κ j k * rePair w j k) * (1 - ‖w j‖ ^ 2) := by
    rw [inner_smul_right, re_natCast_inv_mul, inner_sum, Complex.re_sum]
    have hterms : ∑ k : Fin N,
        (inner ℂ (w j) ((κ j k : ℂ) • (w k - inner ℂ (w k) (w j) • w j))).re =
        ∑ k : Fin N, κ j k * rePair w j k * (1 - ‖w j‖ ^ 2) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hre_swap : (inner ℂ (w k) (w j)).re = (inner ℂ (w j) (w k)).re := by
        rw [← inner_conj_symm (w k) (w j), Complex.conj_re]
      rw [inner_smul_right, Complex.re_ofReal_mul, inner_sub_right, inner_smul_right,
        inner_self_eq_ofReal_norm_sq, Complex.sub_re, re_mul_ofReal, hre_swap, rePair_apply]
      ring
    rw [hterms, ← Finset.sum_mul, mul_assoc]
  have h2 : (inner ℂ (w j)
      ((N : ℂ)⁻¹ • ∑ k : Fin N, (lam j k : ℂ) •
        ((inner ℂ (w j) (w k) - inner ℂ (w k) (w j)) • w j))).re = 0 := by
    rw [inner_smul_right, re_natCast_inv_mul, inner_sum, Complex.re_sum]
    have hzero : ∑ k : Fin N,
        (inner ℂ (w j) ((lam j k : ℂ) •
          ((inner ℂ (w j) (w k) - inner ℂ (w k) (w j)) • w j))).re = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hswap : (inner ℂ (w k) (w j)).re = (inner ℂ (w j) (w k)).re := by
        rw [← inner_conj_symm (w k) (w j), Complex.conj_re]
      rw [inner_smul_right, Complex.re_ofReal_mul, inner_smul_right,
        inner_self_eq_ofReal_norm_sq, re_mul_ofReal, Complex.sub_re, hswap]
      ring
    rw [hzero, mul_zero]
  linarith

private lemma norm_eq_one_of_isNonlinearFlowSol
    {γ₀ γ₁ μ₀ μ₁ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {w : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsNonlinearFlowSol γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ w κ lam)
    (hw0 : ∀ j : Fin N, ‖w j 0‖ = 1) :
    ∀ j : Fin N, ∀ t ≥ 0, ‖w j t‖ = 1 := by
  rw [isNonlinearFlowSol_iff] at hsol
  obtain ⟨hw_cont, hκ_cont, _, hw_deriv, _, _⟩ := hsol
  intro j
  refine norm_eq_one_of_norm_sq_ode (hw_cont j) (hw0 j)
    (a := fun s ↦ 2 * ((N : ℝ)⁻¹ * ∑ k : Fin N, κ j k s * (inner ℂ (w j s) (w k s)).re))
    ?_ ?_
  · refine continuousOn_const.mul (continuousOn_const.mul ?_)
    refine continuousOn_sum Finset.univ fun k _ ↦ (hκ_cont j k).mul ?_
    exact Complex.continuous_re.comp_continuousOn ((hw_cont j).inner (hw_cont k))
  · intro t ht
    convert hasDerivAt_norm_sq_complex (hw_deriv j t ht) using 1
    have h0 := re_inner_nonlinearFlowStateRHS (fun i ↦ w i t)
      (fun i k ↦ κ i k t) (fun i k ↦ lam i k t) j
    rw [h0]
    simp only [rePair_apply]
    ring

/-- Converse of solution splitting: pushing a unit-sphere solution `w` of the nonlinear flow
forward along `exp (t • Ω)` produces a classical solution of the full LHS-AC system. -/
theorem isLHSSol_of_isNonlinearFlowSol
    {Ω : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ}
    {γ₀ γ₁ μ₀ μ₁ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {w : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hwsol : IsNonlinearFlowSol γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁ w κ lam)
    (hΩ : Ωᴴ = -Ω)
    (hw0 : ∀ j : Fin N, ‖w j 0‖ = 1)
    (hΓ₀_inv : ∀ t : ℝ, t > 0 → ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 →
      Γ₀ (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) u)
        (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) v) = Γ₀ u v)
    (hΓ₁_inv : ∀ t : ℝ, t > 0 → ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 →
      Γ₁ (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) u)
        (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) v) = Γ₁ u v) :
    IsLHSSol Ω γ₀ γ₁ μ₀ μ₁ Γ₀ Γ₁
      (fun j t ↦ Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) (w j t)) κ lam := by
  have hwnorm := norm_eq_one_of_isNonlinearFlowSol hwsol hw0
  rw [isNonlinearFlowSol_iff] at hwsol
  obtain ⟨hw_cont, hκ_cont, hlam_cont, hw_deriv, hκ_deriv, hlam_deriv⟩ := hwsol
  set z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1)) :=
    fun j t ↦ Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) (w j t)
  have hznorm : ∀ j : Fin N, ∀ t ≥ 0, ‖z j t‖ = 1 := fun j t ht ↦ by
    dsimp [z]
    rw [norm_toLpLin_unitary (exp_smul_skewHermitian_unitary hΩ t), hwnorm j t ht]
  rw [isLHSSol_iff]
  refine ⟨fun j ↦ continuousOn_toLpLin_exp_smul Ω (hw_cont j),
    hκ_cont, hlam_cont, ?_, ?_, ?_⟩
  · intro j t ht
    have hd := hasDerivAt_toLpLin_exp_smul' Ω (hw_deriv j t ht)
    convert hd using 1
    rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply, lhsStateRHS_def,
      nonlinearFlowStateRHS_def, map_add, add_assoc]
    congr 1
    have hinner_eq : ∀ u v : EuclideanSpace ℂ (Fin (d + 1)),
        inner ℂ (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) u)
          (Matrix.toLpLin 2 2 (NormedSpace.exp (t • Ω)) v) = inner ℂ u v :=
      inner_toLpLin_unitary (exp_smul_skewHermitian_unitary hΩ t)
    congr 1
    · rw [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_self_eq_one_of_norm_eq_one (hznorm j t ht.le), one_smul,
        map_smul, map_sub, map_smul]
      dsimp [z]
      rw [hinner_eq]
    · rw [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul, map_smul]
      dsimp [z]
      rw [hinner_eq, hinner_eq]
  · intro j k t ht
    have hΓeq : Γ₀ (z j t) (z k t) = Γ₀ (w j t) (w k t) :=
      hΓ₀_inv t ht (w j t) (w k t) (hwnorm j t ht.le) (hwnorm k t ht.le)
    rw [hΓeq]
    exact hκ_deriv j k t ht
  · intro j k t ht
    have hΓeq : Γ₁ (z j t) (z k t) = Γ₁ (w j t) (w k t) :=
      hΓ₁_inv t ht (w j t) (w k t) (hwnorm j t ht.le) (hwnorm k t ht.le)
    rw [hΓeq]
    exact hlam_deriv j k t ht

end SolutionSplitting

section ReducedSystemsAPI

variable {N d : ℕ}

/-- Every solution of the Stuart–Landau reduced system `IsSLSol` embeds as a solution of the
perturbed system `IsAsympSLSol` with zero perturbation `lamTilde = 0` and `Γtilde = 0`. -/
theorem isAsympSLSol_of_isSLSol
    {γ μ : ℝ}
    {Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ Γ₀ z κ) :
    IsAsympSLSol γ μ Γ₀ (fun _ _ ↦ 0) z κ (fun _ _ _ ↦ 0) := by
  rw [isSLSol_iff] at hsol
  obtain ⟨hz_cont, hκ_cont, hz_deriv, hκ_deriv⟩ := hsol
  rw [isAsympSLSol_iff]
  refine ⟨hz_cont, hκ_cont, fun _ _ ↦ continuousOn_const, ?_, hκ_deriv, ?_⟩
  · intro j t ht
    convert hz_deriv j t ht using 1
    simp [asympSLStateRHS_def]
  · intro j k t _
    simpa using hasDerivAt_const t (0 : ℝ)

/-- Reduction of a zero-frequency unit-sphere `IsLHSSol` solution with equal damping and
adaptation rates `γ₀ = γ₁ = γ`, `μ₀ = μ₁ = μ` to `IsAsympSLSol` in terms of
`λ̃_{jk} = κ_{jk} / 2 + λ_{jk}` and `Γ̃ = Γ₀ / 2 + Γ₁`. -/
theorem isAsympSLSol_of_isLHSSol
    {γ μ : ℝ}
    {Γ₀ Γ₁ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lam : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsLHSSol (0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ) γ γ μ μ Γ₀ Γ₁ z κ lam)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1) :
    IsAsympSLSol γ μ Γ₀ (fun u v ↦ Γ₀ u v / 2 + Γ₁ u v) z κ
      (fun i j t ↦ κ i j t / 2 + lam i j t) := by
  let Z0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := 0
  have h0_skew : Z0ᴴ = -Z0 := Matrix.conjTranspose_zero.trans neg_zero.symm
  have hznorm := lhs_norm_eq_one (Ω := Z0) hsol h0_skew hz0
  have hsol' : IsLHSSol Z0 γ γ μ μ Γ₀ Γ₁ z κ lam := hsol
  rw [isLHSSol_iff] at hsol'
  obtain ⟨hz_cont, hκ_cont, hlam_cont, hz_deriv, hκ_deriv, hlam_deriv⟩ := hsol'
  rw [isAsympSLSol_iff]
  refine ⟨hz_cont, hκ_cont,
    fun i j ↦ ((hκ_cont i j).div_const 2).add (hlam_cont i j), ?_, hκ_deriv, ?_⟩
  · intro j t ht
    have hRHS := lhsStateRHS_zero_eq_asympSLStateRHS (z := fun i ↦ z i t)
      (κ := fun a b ↦ κ a b t) (lam := fun a b ↦ lam a b t) (j := j) (hznorm j t ht.le)
    exact (hz_deriv j t ht).congr_deriv hRHS
  · intro j k t ht
    exact (((hκ_deriv j k t ht).div_const 2).add (hlam_deriv j k t ht)).congr_deriv (by ring)

private lemma re_inner_asympSLStateRHS
    (z : Fin N → EuclideanSpace ℂ (Fin (d + 1)))
    (κ lamTilde : Fin N → Fin N → ℝ) (i j : Fin N) :
    (inner ℂ (z i) (asympSLStateRHS z κ lamTilde j)).re =
      (N : ℝ)⁻¹ * (∑ k : Fin N, κ j k * (rePair z i k - rePair z j k * rePair z i j)) -
        2 * (N : ℝ)⁻¹ * imPair z i j * ∑ k : Fin N, lamTilde j k * imPair z j k := by
  rw [asympSLStateRHS_eq_rePair_imPair, inner_add_right, Complex.add_re]
  have h1 : (inner ℂ (z i)
      ((N : ℂ)⁻¹ • ∑ k : Fin N, (κ j k : ℂ) • (z k - (rePair z j k : ℂ) • z j))).re =
      (N : ℝ)⁻¹ * ∑ k : Fin N, κ j k * (rePair z i k - rePair z j k * rePair z i j) := by
    rw [inner_smul_right, re_natCast_inv_mul, inner_sum, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, inner_sub_right, inner_smul_right,
      Complex.re_ofReal_mul, Complex.sub_re, Complex.re_ofReal_mul]
    simp only [rePair_apply]
  have h2 : (inner ℂ (z i)
      ((N : ℂ)⁻¹ • ∑ k : Fin N, (lamTilde j k : ℂ) •
        ((((2 * imPair z j k : ℝ) : ℂ) * Complex.I) • z j))).re =
      -(2 * (N : ℝ)⁻¹ * imPair z i j * ∑ k : Fin N, lamTilde j k * imPair z j k) := by
    rw [inner_smul_right, re_natCast_inv_mul, inner_sum, Complex.re_sum]
    have hterms : ∑ k : Fin N,
        (inner ℂ (z i) ((lamTilde j k : ℂ) •
          ((((2 * imPair z j k : ℝ) : ℂ) * Complex.I) • z j))).re =
        ∑ k : Fin N, (-(2 * imPair z i j * (lamTilde j k * imPair z j k))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, Complex.re_ofReal_mul, inner_smul_right, mul_assoc,
        Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im]
      simp only [imPair_apply, zero_mul, one_mul, zero_sub]
      ring
    rw [hterms, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [h1, h2]
  ring

/-- Unit-modulus preservation along classical solutions of `IsAsympSLSol` starting on the
hermitian unit sphere. -/
theorem norm_eq_one_of_isAsympSLSol
    {γ μ : ℝ}
    {Γ₀ Γtilde : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsAsympSLSol γ μ Γ₀ Γtilde z κ lamTilde)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1) :
    ∀ j : Fin N, ∀ t ≥ 0, ‖z j t‖ = 1 := by
  rw [isAsympSLSol_iff] at hsol
  obtain ⟨hz_cont, hκ_cont, _, hz_deriv, _, _⟩ := hsol
  intro j
  refine norm_eq_one_of_norm_sq_ode (hz_cont j) (hz0 j)
    (a := fun s ↦ 2 * ((N : ℝ)⁻¹ * ∑ k : Fin N, κ j k s * (inner ℂ (z j s) (z k s)).re))
    ?_ ?_
  · refine continuousOn_const.mul (continuousOn_const.mul ?_)
    refine continuousOn_sum Finset.univ fun k _ ↦ (hκ_cont j k).mul ?_
    exact Complex.continuous_re.comp_continuousOn ((hz_cont j).inner (hz_cont k))
  · intro t ht
    convert hasDerivAt_norm_sq_complex (hz_deriv j t ht) using 1
    have h0 := re_inner_asympSLStateRHS (fun i ↦ z i t)
      (fun i k ↦ κ i k t) (fun i k ↦ lamTilde i k t) j j
    rw [h0, imPair_self, rePair_self]
    simp only [rePair_apply, mul_zero, zero_mul, sub_zero]
    rw [mul_assoc, mul_assoc, Finset.sum_mul]
    congr 2
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Unit-modulus preservation along classical solutions of `IsSLSol` starting on the hermitian
unit sphere. -/
theorem norm_eq_one_of_isSLSol
    {γ μ : ℝ}
    {Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ Γ₀ z κ)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1) :
    ∀ j : Fin N, ∀ t ≥ 0, ‖z j t‖ = 1 :=
  norm_eq_one_of_isAsympSLSol (isAsympSLSol_of_isSLSol hsol) hz0

/-- Strict positivity preservation of `κ` along unit-sphere solutions of `IsAsympSLSol` when `Γ₀`
is nonnegative on the unit sphere and `μ ≥ 0`. -/
theorem kappa_pos_of_isAsympSLSol
    {γ μ : ℝ}
    {Γ₀ Γtilde : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsAsympSLSol γ μ Γ₀ Γtilde z κ lamTilde)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hμ : 0 ≤ μ)
    (hΓ₀ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → 0 ≤ Γ₀ u v)
    (hκ0 : ∀ i j : Fin N, 0 < κ i j 0) :
    ∀ i j : Fin N, ∀ t ≥ 0, 0 < κ i j t := by
  have hnorm := norm_eq_one_of_isAsympSLSol hsol hz0
  rw [isAsympSLSol_iff] at hsol
  obtain ⟨_, hκ_cont, _, _, hκ_deriv, _⟩ := hsol
  intro i j t ht
  have hlow := linear_ode_lower_exp (hκ_cont i j) (fun s hs ↦ hκ_deriv i j s hs)
    (fun s hs ↦ by
      have hnn : 0 ≤ μ * Γ₀ (z i s) (z j s) :=
        mul_nonneg hμ (hΓ₀ _ _ (hnorm i s hs.le) (hnorm j s hs.le))
      linarith) t ht
  exact lt_of_lt_of_le (mul_pos (hκ0 i j) (Real.exp_pos _)) hlow

/-- Strict positivity preservation of `κ` along unit-sphere solutions of `IsSLSol` when `Γ₀` is
nonnegative on the unit sphere and `μ ≥ 0`. -/
theorem kappa_pos_of_isSLSol
    {γ μ : ℝ}
    {Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ Γ₀ z κ)
    (hz0 : ∀ j : Fin N, ‖z j 0‖ = 1)
    (hμ : 0 ≤ μ)
    (hΓ₀ : ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → 0 ≤ Γ₀ u v)
    (hκ0 : ∀ i j : Fin N, 0 < κ i j 0) :
    ∀ i j : Fin N, ∀ t ≥ 0, 0 < κ i j t :=
  kappa_pos_of_isAsympSLSol (isAsympSLSol_of_isSLSol hsol) hz0 hμ hΓ₀ hκ0

/-- Time derivative of the real inner product `rePair` along solutions of the perturbed
asymptotically Stuart–Landau system `IsAsympSLSol`. -/
theorem hasDerivAt_rePair_asympSL
    {γ μ : ℝ}
    {Γ₀ Γtilde : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsAsympSLSol γ μ Γ₀ Γtilde z κ lamTilde)
    (i j : Fin N) {t : ℝ} (ht : t > 0) :
    HasDerivAt (fun s ↦ rePair (fun l ↦ z l s) i j)
      (((N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ j k t * (rePair (fun l ↦ z l t) i k -
              rePair (fun l ↦ z l t) j k * rePair (fun l ↦ z l t) i j) +
            κ i k t * (rePair (fun l ↦ z l t) j k -
              rePair (fun l ↦ z l t) i k * rePair (fun l ↦ z l t) i j))) +
        (2 * (N : ℝ)⁻¹ * imPair (fun l ↦ z l t) i j * ∑ k : Fin N,
          (lamTilde i k t * imPair (fun l ↦ z l t) i k -
            lamTilde j k t * imPair (fun l ↦ z l t) j k))) t := by
  rw [isAsympSLSol_iff] at hsol
  obtain ⟨_, _, _, hz_deriv, _, _⟩ := hsol
  have hd := hasDerivAt_re_inner_complex (hz_deriv i t ht) (hz_deriv j t ht)
  have heq : (fun s ↦ (inner ℂ (z i s) (z j s)).re) = fun s ↦ rePair (fun l ↦ z l s) i j := by
    ext s
    rw [rePair_apply]
  rw [heq] at hd
  convert hd using 1
  have hij := re_inner_asympSLStateRHS (fun l ↦ z l t)
    (fun a b ↦ κ a b t) (fun a b ↦ lamTilde a b t) i j
  have hji := re_inner_asympSLStateRHS (fun l ↦ z l t)
    (fun a b ↦ κ a b t) (fun a b ↦ lamTilde a b t) j i
  rw [hij, hji, rePair_symm (fun l ↦ z l t) j i, imPair_antisymm (fun l ↦ z l t) j i]
  have hsum1 :
      (N : ℝ)⁻¹ * (∑ k : Fin N, κ j k t *
          (rePair (fun l ↦ z l t) i k -
            rePair (fun l ↦ z l t) j k * rePair (fun l ↦ z l t) i j)) +
        (N : ℝ)⁻¹ * (∑ k : Fin N, κ i k t *
          (rePair (fun l ↦ z l t) j k -
            rePair (fun l ↦ z l t) i k * rePair (fun l ↦ z l t) i j)) =
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (κ j k t * (rePair (fun l ↦ z l t) i k -
            rePair (fun l ↦ z l t) j k * rePair (fun l ↦ z l t) i j) +
          κ i k t * (rePair (fun l ↦ z l t) j k -
            rePair (fun l ↦ z l t) i k * rePair (fun l ↦ z l t) i j)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
  have hsum2 :
      2 * (N : ℝ)⁻¹ * imPair (fun l ↦ z l t) i j *
          ∑ k : Fin N, lamTilde i k t * imPair (fun l ↦ z l t) i k -
        2 * (N : ℝ)⁻¹ * imPair (fun l ↦ z l t) i j *
          ∑ k : Fin N, lamTilde j k t * imPair (fun l ↦ z l t) j k =
      2 * (N : ℝ)⁻¹ * imPair (fun l ↦ z l t) i j * ∑ k : Fin N,
        (lamTilde i k t * imPair (fun l ↦ z l t) i k -
          lamTilde j k t * imPair (fun l ↦ z l t) j k) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
  linarith

/-- Time derivative of the real inner product `rePair` along solutions of the Stuart–Landau
reduced system `IsSLSol`. -/
theorem hasDerivAt_rePair_sl
    {γ μ : ℝ}
    {Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ Γ₀ z κ)
    (i j : Fin N) {t : ℝ} (ht : t > 0) :
    HasDerivAt (fun s ↦ rePair (fun l ↦ z l s) i j)
      ((N : ℝ)⁻¹ * ∑ k : Fin N,
        ((κ i k t - κ j k t) *
            (rePair (fun l ↦ z l t) j k - rePair (fun l ↦ z l t) i k) +
          (κ i k t * rePair (fun l ↦ z l t) i k +
            κ j k t * rePair (fun l ↦ z l t) j k) *
            (1 - rePair (fun l ↦ z l t) i j))) t := by
  have hd := hasDerivAt_rePair_asympSL (isAsympSLSol_of_isSLSol hsol) i j ht
  convert hd using 1
  simp only [zero_mul, sub_zero, Finset.sum_const_zero, mul_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Time derivative of the half squared pairwise state distance `pairDistSqHalf` along unit-sphere
solutions of `IsAsympSLSol`. -/
theorem hasDerivAt_pairDistSqHalf_asympSL
    {γ μ : ℝ}
    {Γ₀ Γtilde : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ lamTilde : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsAsympSLSol γ μ Γ₀ Γtilde z κ lamTilde)
    (hz0 : ∀ l : Fin N, ‖z l 0‖ = 1)
    (i j : Fin N) {t : ℝ} (ht : t > 0) :
    HasDerivAt (fun s ↦ pairDistSqHalf (fun l ↦ z l s) i j)
      (-(N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ i k t + κ j k t) * pairDistSqHalf (fun l ↦ z l t) i j +
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ i k t * pairDistSqHalf (fun l ↦ z l t) i k +
            κ j k t * pairDistSqHalf (fun l ↦ z l t) j k) *
            pairDistSqHalf (fun l ↦ z l t) i j +
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ i k t - κ j k t) *
            (pairDistSqHalf (fun l ↦ z l t) j k - pairDistSqHalf (fun l ↦ z l t) i k) +
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          2 * (lamTilde j k t * imPair (fun l ↦ z l t) j k * imPair (fun l ↦ z l t) i j +
            lamTilde i k t * imPair (fun l ↦ z l t) k i * imPair (fun l ↦ z l t) i j)) t := by
  have hnorm := norm_eq_one_of_isAsympSLSol hsol hz0
  have hev : (fun s ↦ 1 - rePair (fun l ↦ z l s) i j) =ᶠ[𝓝 t]
      (fun s ↦ pairDistSqHalf (fun l ↦ z l s) i j) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (pairDistSqHalf_eq_one_sub_rePair (z := fun l ↦ z l s)
      (hnorm i s hs.le) (hnorm j s hs.le)).symm
  have hd := ((hasDerivAt_rePair_asympSL hsol i j ht).const_sub 1).congr_of_eventuallyEq hev.symm
  convert hd using 1
  have hR_eq : ∀ a b : Fin N,
      rePair (fun l ↦ z l t) a b = 1 - pairDistSqHalf (fun l ↦ z l t) a b := fun a b ↦ by
    have h := pairDistSqHalf_eq_one_sub_rePair (z := fun l ↦ z l t)
      (hnorm a t ht.le) (hnorm b t ht.le)
    linarith
  have hpart1 : -(N : ℝ)⁻¹ * ∑ k : Fin N,
        (κ i k t + κ j k t) * pairDistSqHalf (fun l ↦ z l t) i j +
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (κ i k t * pairDistSqHalf (fun l ↦ z l t) i k +
          κ j k t * pairDistSqHalf (fun l ↦ z l t) j k) *
          pairDistSqHalf (fun l ↦ z l t) i j +
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        (κ i k t - κ j k t) *
          (pairDistSqHalf (fun l ↦ z l t) j k - pairDistSqHalf (fun l ↦ z l t) i k) =
      -((N : ℝ)⁻¹ * ∑ k : Fin N,
        (κ j k t * (rePair (fun l ↦ z l t) i k -
            rePair (fun l ↦ z l t) j k * rePair (fun l ↦ z l t) i j) +
          κ i k t * (rePair (fun l ↦ z l t) j k -
            rePair (fun l ↦ z l t) i k * rePair (fun l ↦ z l t) i j))) := by
    have hneg : -(N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ i k t + κ j k t) * pairDistSqHalf (fun l ↦ z l t) i j =
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          -((κ i k t + κ j k t) * pairDistSqHalf (fun l ↦ z l t) i j) := by
      rw [Finset.sum_neg_distrib]
      ring
    rw [hneg, ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hsum : ∑ k : Fin N,
        (-((κ i k t + κ j k t) * pairDistSqHalf (fun l ↦ z l t) i j) +
          (κ i k t * pairDistSqHalf (fun l ↦ z l t) i k +
            κ j k t * pairDistSqHalf (fun l ↦ z l t) j k) *
            pairDistSqHalf (fun l ↦ z l t) i j +
          (κ i k t - κ j k t) *
            (pairDistSqHalf (fun l ↦ z l t) j k - pairDistSqHalf (fun l ↦ z l t) i k)) =
        -∑ k : Fin N,
          (κ j k t * (rePair (fun l ↦ z l t) i k -
              rePair (fun l ↦ z l t) j k * rePair (fun l ↦ z l t) i j) +
            κ i k t * (rePair (fun l ↦ z l t) j k -
              rePair (fun l ↦ z l t) i k * rePair (fun l ↦ z l t) i j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hR_eq i k, hR_eq j k, hR_eq i j]
      ring
    rw [hsum]
    ring
  have hpart2 : (N : ℝ)⁻¹ * ∑ k : Fin N,
        2 * (lamTilde j k t * imPair (fun l ↦ z l t) j k * imPair (fun l ↦ z l t) i j +
          lamTilde i k t * imPair (fun l ↦ z l t) k i * imPair (fun l ↦ z l t) i j) =
      -(2 * (N : ℝ)⁻¹ * imPair (fun l ↦ z l t) i j * ∑ k : Fin N,
        (lamTilde i k t * imPair (fun l ↦ z l t) i k -
          lamTilde j k t * imPair (fun l ↦ z l t) j k)) := by
    have hsum : ∑ k : Fin N,
        2 * (lamTilde j k t * imPair (fun l ↦ z l t) j k * imPair (fun l ↦ z l t) i j +
          lamTilde i k t * imPair (fun l ↦ z l t) k i * imPair (fun l ↦ z l t) i j) =
        ∑ k : Fin N, (-2 * imPair (fun l ↦ z l t) i j *
          (lamTilde i k t * imPair (fun l ↦ z l t) i k -
            lamTilde j k t * imPair (fun l ↦ z l t) j k)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [imPair_antisymm (fun l ↦ z l t) k i]
      ring
    rw [hsum, ← Finset.mul_sum]
    ring
  rw [hpart1, hpart2]
  ring

/-- Time derivative of the half squared pairwise state distance `pairDistSqHalf` along unit-sphere
solutions of `IsSLSol`. -/
theorem hasDerivAt_pairDistSqHalf_sl
    {γ μ : ℝ}
    {Γ₀ : EuclideanSpace ℂ (Fin (d + 1)) → EuclideanSpace ℂ (Fin (d + 1)) → ℝ}
    {z : Fin N → ℝ → EuclideanSpace ℂ (Fin (d + 1))}
    {κ : Fin N → Fin N → ℝ → ℝ}
    (hsol : IsSLSol γ μ Γ₀ z κ)
    (hz0 : ∀ l : Fin N, ‖z l 0‖ = 1)
    (i j : Fin N) {t : ℝ} (ht : t > 0) :
    HasDerivAt (fun s ↦ pairDistSqHalf (fun l ↦ z l s) i j)
      (-(N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ i k t + κ j k t) * pairDistSqHalf (fun l ↦ z l t) i j +
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ i k t * pairDistSqHalf (fun l ↦ z l t) i k +
            κ j k t * pairDistSqHalf (fun l ↦ z l t) j k) *
            pairDistSqHalf (fun l ↦ z l t) i j +
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          (κ i k t - κ j k t) *
            (pairDistSqHalf (fun l ↦ z l t) j k - pairDistSqHalf (fun l ↦ z l t) i k)) t := by
  have hd := hasDerivAt_pairDistSqHalf_asympSL (isAsympSLSol_of_isSLSol hsol) hz0 i j ht
  convert hd using 1
  simp

end ReducedSystemsAPI

end Papers.arxiv_2101_03450
