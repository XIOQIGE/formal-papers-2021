module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Belabbas Madani, Zohra Bendaoud,
   "Exponential stability of c0-semigroup via Lyapunov inequality in Banach space",
   arXiv:2104.01424, https://arxiv.org/abs/2104.01424. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.DatkoPazy
public import Papers.arxiv_2104_01424.ConjugateDual

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Semigroups.Generator.Invariance
import TauCeti.Analysis.Semigroups.Generator.OrbitDerivative
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Exponential Stability of `C₀`-Semigroups via Lyapunov Operator Inequalities

This module formalizes Section 3 (`Exponential stability`, Theorem `\label{1,ineq1}`, the
arbitrary-Banach-space remark, properties of the Lyapunov solution set `L_A`, and the bounded
perturbation corollary) of Belabbas Madani and Zohra Bendaoud, *Exponential stability of
C0-Semigroup via Lyapunov inequality in Banach space* (`arXiv:2104.01424`):

1. **Lyapunov operator inequality and solution set `L_A`**:
   `SatisfiesLyapunovIneq`, `lyapunovSolutionSet` (on real Banach spaces) and
   `SatisfiesComplexLyapunovIneq`, `complexLyapunovSolutionSet` (on complex Banach spaces),
   requiring `Q ∈ B⁺(X, X^*)` and `⟨Q A x, x⟩ + ⟨Q x, A x⟩ ≤ -‖x‖²` on `D(A)`.
2. **Sufficiency on arbitrary Banach spaces (Remark following Theorem `\label{1}`)**:
   If `L_A` is nonempty on any Banach space `X` (without assuming `X` is isomorphic to a Hilbert
   space), integrating `(d/dt) ⟨Q T(t) x, T(t) x⟩ ≤ -‖T(t) x‖²` on `D(A)`, extending by density to
   `X`, and applying the quantitative Datko–Pazy theorem proves that `T` is uniformly
   exponentially stable (`isUniformlyExponentiallyStable_of_nonempty_lyapunovSolutionSet`,
   `isUniformlyExponentiallyStable_of_nonempty_complexLyapunovSolutionSet`).
3. **Necessity and equivalence on Hilbert-isomorphic Banach spaces (Theorem `\label{1}`)**:
   When `X` is topologically isomorphic to a Hilbert space and `T` is uniformly exponentially
   stable, integrating `θ⁻¹ ∫₀^∞ ⟨P T(t) x, T(t) y⟩ dt` from Theorem `\label{Lin}` yields an
   explicit symmetric element `lyapunovGramianOp` in `L_A`, establishing the equivalence
   `isUniformlyExponentiallyStable_iff_nonempty_lyapunovSolutionSet` (and complex counterpart).
4. **Properties of `L_A` and bounded perturbations (lines 124–142)**:
   Super-unit scalar invariance (`c • Q ∈ L_A` for `1 ≤ c`), topological closedness of `L_A` in
   `B(X, X^*)`, and stability under bounded perturbations `B` satisfying `2 * α * ‖Q‖ * ‖B‖ ≤ 1`
   (`α > 1`) with `(α / (α - 1)) • Q ∈ L_{A + B}`.

## Main declarations

* `SatisfiesLyapunovIneq`, `lyapunovSolutionSet` — real Lyapunov operator inequality and `L_A`.
* `SatisfiesComplexLyapunovIneq`, `complexLyapunovSolutionSet` — complex Lyapunov operator
  inequality and `L_A`.
* `isUniformlyExponentiallyStable_of_nonempty_lyapunovSolutionSet`,
  `isUniformlyExponentiallyStable_of_nonempty_complexLyapunovSolutionSet` — sufficiency on
  arbitrary Banach spaces (Remark after Theorem `\label{1}`).
* `lyapunovGramianOp`, `complexLyapunovGramianOp` — explicit Lyapunov Gramian integral operator.
* `isUniformlyExponentiallyStable_iff_nonempty_lyapunovSolutionSet`,
  `isUniformlyExponentiallyStable_iff_nonempty_complexLyapunovSolutionSet` — Theorem `\label{1}`.
* `smul_mem_lyapunovSolutionSet`, `isClosed_lyapunovSolutionSet`,
  `boundedPerturb_isUniformlyExponentiallyStable_of_lyapunovSolution`,
  `complexPerturb_isUniformlyExponentiallyStable_of_complexLyapunovSolution` — cone/closedness
  properties of `L_A` and bounded perturbation stability.

## Source correspondence

* `MADANI,_EXPONENTIAL_STABILITY_OF_C0-SEMIGROUP_VIA_LYAPUNOV.tex`
  (Section 3, lines 82–142):
  - Theorem `\label{1,ineq1}` (lines 83–118) —
    `isUniformlyExponentiallyStable_iff_nonempty_lyapunovSolutionSet`,
    `isUniformlyExponentiallyStable_iff_nonempty_complexLyapunovSolutionSet`.
  - Remark (lines 120–122) — `isUniformlyExponentiallyStable_of_nonempty_lyapunovSolutionSet`,
    `isUniformlyExponentiallyStable_of_nonempty_complexLyapunovSolutionSet`.
  - Cone & closedness of `L_A` (lines 124–129) — `smul_mem_lyapunovSolutionSet`,
    `isClosed_lyapunovSolutionSet`, `smul_mem_complexLyapunovSolutionSet`,
    `isClosed_complexLyapunovSolutionSet`.
  - Corollary (lines 130–142) —
    `boundedPerturb_isUniformlyExponentiallyStable_of_lyapunovSolution`,
    `complexPerturb_isUniformlyExponentiallyStable_of_complexLyapunovSolution`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2104_01424/Errata.lean` for the
rescaling condition `1 ≤ c` (versus `0 < c` on line 125) and the factor `α / (α - 1)` in
`L_{A + B}` (Corollary, line 131).
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.Semigroups
open scoped NNReal Topology

namespace Papers.arxiv_2104_01424

/-! ### Section 1: Sesquilinear orbit product rule and Gramian Bochner integrals -/

section BilinearOrbitCalculus

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X]

private lemma hasDerivWithinAt_conjugateDualOp_Ici (Q : ConjugateDualOp 𝕜 X)
    {u v : ℝ → X} {u' v' : X} {t : ℝ}
    (hu : HasDerivWithinAt u u' (Set.Ici 0) t)
    (hv : HasDerivWithinAt v v' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ Q (u s) (v s)) (Q u' (v t) + Q (u t) v') (Set.Ici 0) t := by
  have hcont_u : ContinuousWithinAt u (Set.Ici 0) t := hu.continuousWithinAt
  have hcont_v : ContinuousWithinAt v (Set.Ici 0) t := hv.continuousWithinAt
  rw [hasDerivWithinAt_iff_tendsto_slope] at hu hv ⊢
  have hlim1 : Tendsto (fun s ↦ Q (slope u t s) (v s)) (𝓝[Set.Ici 0 \ {t}] t)
      (𝓝 (Q u' (v t))) := by
    have heval : Continuous (fun p : ConjugateDual 𝕜 X × X ↦ p.1 p.2) :=
      IsBoundedBilinearMap.continuous (𝕜 := ℝ)
        { add_left := fun _ _ _ ↦ add_apply _ _ _
          smul_left := fun _ _ _ ↦ smul_apply _ _ _
          add_right := fun _ _ _ ↦ map_add _ _ _
          smul_right := fun c (f : ConjugateDual 𝕜 X) (x : X) ↦ by
            dsimp
            rw [← algebraMap_smul 𝕜 c x, map_smulₛₗ, RCLike.algebraMap_eq_ofReal,
              RCLike.conj_ofReal, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
          bound := ⟨1, zero_lt_one, fun (f : ConjugateDual 𝕜 X) (y : X) ↦ by
            simpa only [one_mul] using f.le_opNorm y⟩ }
    have hpair : Tendsto (fun s ↦ (Q (slope u t s), v s)) (𝓝[Set.Ici 0 \ {t}] t)
        (𝓝 (Q u', v t)) :=
      (Q.continuous.tendsto u' |>.comp hu).prodMk_nhds
        (hcont_v.tendsto.mono_left (nhdsWithin_mono t Set.sdiff_subset))
    exact heval.tendsto (Q u', v t) |>.comp hpair
  have hlim2 : Tendsto (fun s ↦ Q (u t) (slope v t s)) (𝓝[Set.Ici 0 \ {t}] t)
      (𝓝 (Q (u t) v')) :=
    (Q (u t)).continuous.tendsto v' |>.comp hv
  have hsum := hlim1.add hlim2
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hst : s - t ≠ 0 := sub_ne_zero.mpr hs.2
  rw [slope_def_module u t s, slope_def_module v t s,
    slope_def_module (fun s ↦ Q (u s) (v s)) t s,
    ← algebraMap_smul 𝕜 (s - t)⁻¹ (u s - u t), map_smul, map_sub,
    smul_apply, sub_apply, smul_eq_mul,
    ← algebraMap_smul 𝕜 (s - t)⁻¹ (v s - v t), map_smulₛₗ, map_sub,
    RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal, smul_eq_mul,
    ← algebraMap_smul 𝕜 (s - t)⁻¹ (Q (u s) (v s) - Q (u t) (v t)),
    RCLike.algebraMap_eq_ofReal, smul_eq_mul]
  field_simp [hst]
  ring

private lemma hasDerivWithinAt_conjugateDualOp_self_Ici (Q : ConjugateDualOp 𝕜 X)
    {u : ℝ → X} {u' : X} {t : ℝ}
    (hu : HasDerivWithinAt u u' (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ Q (u s) (u s)) (Q u' (u t) + Q (u t) u') (Set.Ici 0) t :=
  hasDerivWithinAt_conjugateDualOp_Ici Q hu hu

end BilinearOrbitCalculus

/-! ### Section 2: Lyapunov inequality and solution set `L_A` (real and complex) -/

section LyapunovDefinitions

section RealDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A bounded operator `Q : ConjugateDualOp ℝ X` satisfies the **Lyapunov operator inequality**
for a `C₀`-semigroup `S` with generator `A` if `⟨Q A x, x⟩ + ⟨Q x, A x⟩ ≤ -‖x‖²` for every
`x ∈ D(A)`. -/
def SatisfiesLyapunovIneq (S : StronglyContinuousSemigroup X) (Q : ConjugateDualOp ℝ X) : Prop :=
  ∀ x : S.domain,
    Q (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) x +
      Q x (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) ≤ -‖(x : X)‖ ^ 2

/-- Definitional unfolding of `SatisfiesLyapunovIneq`. -/
theorem satisfiesLyapunovIneq_def (S : StronglyContinuousSemigroup X) (Q : ConjugateDualOp ℝ X) :
    SatisfiesLyapunovIneq S Q =
      (∀ x : S.domain,
        Q (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) x +
          Q x (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) ≤
          -‖(x : X)‖ ^ 2) := by
  dsimp only [SatisfiesLyapunovIneq]

/-- Logical unfolding of `SatisfiesLyapunovIneq`. -/
@[simp, grind =]
theorem satisfiesLyapunovIneq_iff (S : StronglyContinuousSemigroup X) (Q : ConjugateDualOp ℝ X) :
    SatisfiesLyapunovIneq S Q ↔
      ∀ x : S.domain,
        Q (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) x +
          Q x (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) ≤ -‖(x : X)‖ ^ 2 :=
  Iff.rfl

/-- The set `L_A` of all positive bounded operators `Q ∈ B⁺(X, X^*)` satisfying the Lyapunov
operator inequality for `S`. -/
def lyapunovSolutionSet (S : StronglyContinuousSemigroup X) : Set (ConjugateDualOp ℝ X) :=
  {Q | IsPositiveOp Q ∧ SatisfiesLyapunovIneq S Q}

/-- Logical characterization of membership in `lyapunovSolutionSet S`. -/
@[simp, grind =]
theorem mem_lyapunovSolutionSet_iff (S : StronglyContinuousSemigroup X)
    (Q : ConjugateDualOp ℝ X) :
    Q ∈ lyapunovSolutionSet S ↔ IsPositiveOp Q ∧ SatisfiesLyapunovIneq S Q := by
  simp [lyapunovSolutionSet]

end RealDefs

section ComplexDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A bounded operator `Q : ConjugateDualOp ℂ X` satisfies the **complex Lyapunov operator
inequality** for a complex-linear `C₀`-semigroup `S` with complex generator `A_ℂ` if
`RCLike.re (⟨Q A_ℂ x, x⟩ + ⟨Q x, A_ℂ x⟩) ≤ -‖x‖²` for every `x ∈ D(A_ℂ)`. When `Q` is
symmetric (Hermitian), `⟨Q A_ℂ x, x⟩ + ⟨Q x, A_ℂ x⟩` is automatically real. -/
def SatisfiesComplexLyapunovIneq (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (Q : ConjugateDualOp ℂ X) : Prop :=
  ∀ x : S.complexDomain hS,
    RCLike.re
        (Q (S.complexGenerator hS ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩) x +
          Q x (S.complexGenerator hS ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩)) ≤
      -‖(x : X)‖ ^ 2

/-- Definitional unfolding of `SatisfiesComplexLyapunovIneq`. -/
theorem satisfiesComplexLyapunovIneq_def (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (Q : ConjugateDualOp ℂ X) :
    SatisfiesComplexLyapunovIneq S hS Q =
      (∀ x : S.complexDomain hS,
        RCLike.re
            (Q (S.complexGenerator hS
                  ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩) x +
              Q x (S.complexGenerator hS
                  ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩)) ≤
          -‖(x : X)‖ ^ 2) := by
  dsimp only [SatisfiesComplexLyapunovIneq]

/-- Logical unfolding of `SatisfiesComplexLyapunovIneq`. -/
@[simp, grind =]
theorem satisfiesComplexLyapunovIneq_iff (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (Q : ConjugateDualOp ℂ X) :
    SatisfiesComplexLyapunovIneq S hS Q ↔
      ∀ x : S.complexDomain hS,
        RCLike.re
            (Q (S.complexGenerator hS
                  ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩) x +
              Q x (S.complexGenerator hS
                  ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩)) ≤
          -‖(x : X)‖ ^ 2 :=
  Iff.rfl

/-- The set `L_A` of all positive bounded operators `Q ∈ B⁺(X, X^*)` satisfying the complex
Lyapunov operator inequality for `(S, hS)`. -/
def complexLyapunovSolutionSet (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    Set (ConjugateDualOp ℂ X) :=
  {Q | IsPositiveOp Q ∧ SatisfiesComplexLyapunovIneq S hS Q}

/-- Logical characterization of membership in `complexLyapunovSolutionSet S hS`. -/
@[simp, grind =]
theorem mem_complexLyapunovSolutionSet_iff (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (Q : ConjugateDualOp ℂ X) :
    Q ∈ complexLyapunovSolutionSet S hS ↔
      IsPositiveOp Q ∧ SatisfiesComplexLyapunovIneq S hS Q := by
  simp [complexLyapunovSolutionSet]

end ComplexDefs

end LyapunovDefinitions

/-! ### Section 3: Sufficiency on arbitrary Banach spaces (`2. ⇒ 1.` & Remark) -/

section ArbitraryBanachSufficiency

section RealSufficiency

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Orbit energy inequality for `x ∈ D(A)` under `Q ∈ lyapunovSolutionSet S`:
`∫ t in (0, s], ‖S.realOperator t x‖² ≤ Q x x - Q (S.realOperator s x) (S.realOperator s x)`. -/
theorem setIntegral_Ioc_norm_sq_le_sub_of_mem_lyapunovSolutionSet
    {S : StronglyContinuousSemigroup X} {Q : ConjugateDualOp ℝ X}
    (hQ : Q ∈ lyapunovSolutionSet S) (x : S.domain) {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ioc 0 s, ‖S.realOperator t (x : X)‖ ^ 2 ≤
      Q (x : X) (x : X) - Q (S.realOperator s (x : X)) (S.realOperator s (x : X)) := by
  obtain ⟨_, hlyap⟩ := (mem_lyapunovSolutionSet_iff S Q).mp hQ
  let f : ℝ → ℝ := fun t ↦ Q (S.realOperator t (x : X)) (S.realOperator t (x : X))
  let f' : ℝ → ℝ := fun t ↦
    Q (S.generator ⟨S.realOperator t (x : X),
        by rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩)
      (S.realOperator t (x : X)) +
    Q (S.realOperator t (x : X))
      (S.generator ⟨S.realOperator t (x : X),
        by rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩)
  have hderiv_Ici : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f (f' t) (Set.Ici 0) t := by
    intro t ht
    have horb := S.realOperator_hasDerivWithinAt_Ici x (Set.mem_Ici.mp ht)
    have h1 := hasDerivWithinAt_conjugateDualOp_self_Ici Q horb
    convert h1 using 2
  have hcont_f : ContinuousOn f (Set.Icc 0 s) := fun t ht ↦
    (hderiv_Ici t ht.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  have hderiv_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) s, HasDerivAt f (f' t) t := fun t ht ↦
    (hderiv_Ici t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
  have hf'_eq : ∀ t : ℝ, f' t =
      Q (S.realOperator t (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩))
        (S.realOperator t (x : X)) +
      Q (S.realOperator t (x : X))
        (S.realOperator t (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩)) := by
    intro t
    have hcomm : S.generator ⟨S.realOperator t (x : X),
          by rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩ =
        S.realOperator t (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) :=
      S.realOperator_generator_map x
    dsimp only [f']
    rw [hcomm]
  have hint_f' : IntervalIntegrable f' volume 0 s := by
    have hcont_f' : Continuous f' := by
      have heq : f' = fun t ↦
          Q (S.realOperator t (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩))
            (S.realOperator t (x : X)) +
          Q (S.realOperator t (x : X))
            (S.realOperator t (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩)) :=
        funext hf'_eq
      rw [heq]
      have heval : Continuous (fun p : ConjugateDual ℝ X × X ↦ p.1 p.2) :=
        continuous_fst.clm_apply continuous_snd
      exact (heval.comp ((Q.continuous.comp (S.continuous_realOperator_apply _)).prodMk
          (S.continuous_realOperator_apply _))).add
        (heval.comp ((Q.continuous.comp (S.continuous_realOperator_apply _)).prodMk
          (S.continuous_realOperator_apply _)))
    exact hcont_f'.intervalIntegrable 0 s
  have hftc : ∫ t in (0 : ℝ)..s, f' t = f s - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right (by rwa [Set.uIcc_of_le hs.le])
      (fun t ht ↦ by
        rw [min_eq_left hs.le, max_eq_right hs.le] at ht
        exact (hderiv_Ioo t ht).hasDerivWithinAt)
      hint_f'
  have hint_norm : IntervalIntegrable (fun t : ℝ ↦ ‖S.realOperator t (x : X)‖ ^ 2) volume 0 s :=
    ((S.continuous_realOperator_apply (x : X)).norm.pow 2).intervalIntegrable 0 s
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) s, ‖S.realOperator t (x : X)‖ ^ 2 ≤ -f' t := by
    intro t _
    have hdom : S.realOperator t (x : X) ∈ S.domain := S.realOperator_mem_domain x.property
    have hstep := hlyap ⟨S.realOperator t (x : X), hdom⟩
    dsimp only [f']
    linarith
  have hmono : ∫ t in (0 : ℝ)..s, ‖S.realOperator t (x : X)‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..s, -f' t :=
    intervalIntegral.integral_mono_on hs.le hint_norm hint_f'.neg hpt
  rw [intervalIntegral.integral_of_le hs.le] at hmono
  rw [intervalIntegral.integral_neg, hftc] at hmono
  have hf0 : f 0 = Q (x : X) (x : X) := by
    dsimp only [f]
    rw [S.realOperator_zero, ContinuousLinearMap.id_apply]
  rw [hf0] at hmono
  linarith

/-- Uniform `L²` finite-horizon bound on all of `X` from `Q ∈ lyapunovSolutionSet S` by
density of `D(A)`. -/
theorem setIntegral_Ioc_norm_sq_le_of_mem_lyapunovSolutionSet
    {S : StronglyContinuousSemigroup X} {Q : ConjugateDualOp ℝ X}
    (hQ : Q ∈ lyapunovSolutionSet S) (x : X) {s : ℝ} (hs : 0 < s) :
    ∫ t in Set.Ioc 0 s, ‖S.realOperator t x‖ ^ 2 ≤ ‖Q‖ * ‖x‖ ^ 2 := by
  obtain ⟨hpos, _⟩ := (mem_lyapunovSolutionSet_iff S Q).mp hQ
  have hdom_bound : ∀ y : S.domain,
      ∫ t in Set.Ioc 0 s, ‖S.realOperator t (y : X)‖ ^ 2 ≤ ‖Q‖ * ‖(y : X)‖ ^ 2 := by
    intro y
    have h1 := setIntegral_Ioc_norm_sq_le_sub_of_mem_lyapunovSolutionSet hQ y hs
    have h2 : 0 ≤ Q (S.realOperator s (y : X)) (S.realOperator s (y : X)) :=
      (isPositiveOp_real_iff Q).mp hpos _
    have h3 : Q (y : X) (y : X) ≤ ‖Q‖ * ‖(y : X)‖ ^ 2 :=
      re_conjugateDualOp_self_le Q (y : X)
    linarith
  have hcont_lhs : Continuous (fun z : X ↦ ∫ t in Set.Ioc 0 s, ‖S.realOperator t z‖ ^ 2) := by
    obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
    set B : ℝ := M * Real.exp (max ω 0 * s)
    rw [continuous_iff_continuousAt]
    intro x₀
    refine continuousAt_of_dominated (μ := volume.restrict (Set.Ioc 0 s))
      (bound := fun _ : ℝ ↦ (B * (‖x₀‖ + 1)) ^ 2) ?_ ?_ ?_ ?_
    · refine .of_forall fun z ↦
        ((S.continuous_realOperator_apply z).norm.pow 2).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with z hz
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hz_le : ‖z‖ ≤ ‖x₀‖ + 1 := by
        have hdist : ‖z - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith [norm_sub_norm_le z x₀]
      have hBt : ‖S.realOperator t‖ ≤ B := hb.norm_le_mul_exp_max_zero_mul_of_le ht.1.le ht.2
      have hnorm : ‖S.realOperator t z‖ ≤ B * (‖x₀‖ + 1) := by
        calc ‖S.realOperator t z‖
            ≤ ‖S.realOperator t‖ * ‖z‖ := (S.realOperator t).le_opNorm z
          _ ≤ B * (‖x₀‖ + 1) :=
              mul_le_mul hBt hz_le (norm_nonneg z) (by positivity [hb.one_le])
      exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    · exact integrableOn_const measure_Ioc_lt_top.ne
    · refine .of_forall fun t ↦
        ((S.realOperator t).continuous.continuousAt.norm.pow 2)
  have hcont_rhs : Continuous (fun z : X ↦ ‖Q‖ * ‖z‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have hclosed : IsClosed {z : X | ∫ t in Set.Ioc 0 s, ‖S.realOperator t z‖ ^ 2 ≤ ‖Q‖ * ‖z‖ ^ 2} :=
    isClosed_le hcont_lhs hcont_rhs
  have hsub : (S.domain : Set X) ⊆
      {z : X | ∫ t in Set.Ioc 0 s, ‖S.realOperator t z‖ ^ 2 ≤ ‖Q‖ * ‖z‖ ^ 2} :=
    fun y hy ↦ hdom_bound ⟨y, hy⟩
  have huniv : {z : X | ∫ t in Set.Ioc 0 s, ‖S.realOperator t z‖ ^ 2 ≤ ‖Q‖ * ‖z‖ ^ 2} = Set.univ :=
    Set.eq_univ_of_forall fun z ↦
      hclosed.closure_subset_iff.mpr hsub (S.dense_domain z)
  exact Set.eq_univ_iff_forall.mp huniv x

/-- **Remark following Theorem `\label{1}` (arbitrary Banach space sufficiency)**: if `L_A` is
nonempty on any real Banach space `X` (without assuming `X` is isomorphic to a Hilbert space),
then the `C₀`-semigroup `S` is uniformly exponentially stable. -/
theorem isUniformlyExponentiallyStable_of_nonempty_lyapunovSolutionSet
    {S : StronglyContinuousSemigroup X} (hne : (lyapunovSolutionSet S).Nonempty) :
    S.IsUniformlyExponentiallyStable := by
  obtain ⟨Q, hQ⟩ := hne
  exact S.isUniformlyExponentiallyStable_of_setIntegral_Ioc_norm_sq_le (norm_nonneg Q)
    fun x s hs ↦ setIntegral_Ioc_norm_sq_le_of_mem_lyapunovSolutionSet hQ x hs

end RealSufficiency

section ComplexSufficiency

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Complex Remark following Theorem `\label{1}`**: if `complexLyapunovSolutionSet S hS` is
nonempty on any complex Banach space `X`, then `S` is uniformly exponentially stable. -/
theorem isUniformlyExponentiallyStable_of_nonempty_complexLyapunovSolutionSet
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (hne : (complexLyapunovSolutionSet S hS).Nonempty) :
    S.IsUniformlyExponentiallyStable := by
  obtain ⟨Q, hQ⟩ := hne
  let Q_real : ConjugateDualOp ℝ X :=
    LinearMap.mkContinuous
      { toFun := fun x ↦
          LinearMap.mkContinuous
            { toFun := fun y ↦ RCLike.re (Q x y)
              map_add' := fun y₁ y₂ ↦ by simp [map_add]
              map_smul' := fun r y ↦ by
                have hsmul : (Q x) (r • y) = ((r : ℂ)) * (Q x y) := by
                  have h1 : (Q x) ((r : ℂ) • y) = starRingEnd ℂ (r : ℂ) • (Q x y) :=
                    map_smulₛₗ (Q x) (r : ℂ) y
                  simpa [RCLike.conj_ofReal, smul_eq_mul] using h1
                change ((Q x) (r • y)).re = r * (Q x y).re
                rw [hsmul, Complex.re_ofReal_mul] }
            (‖Q‖ * ‖x‖)
            (fun y ↦ by
              change |RCLike.re (Q x y)| ≤ ‖Q‖ * ‖x‖ * ‖y‖
              exact (RCLike.abs_re_le_norm (Q x y)).trans (norm_conjugateDualOp_apply_le Q x y))
        map_add' := fun x₁ x₂ ↦ by
          ext y
          change RCLike.re (Q (x₁ + x₂) y) = RCLike.re (Q x₁ y) + RCLike.re (Q x₂ y)
          simp [map_add]
        map_smul' := fun r x ↦ by
          ext y
          have hsmul : Q ((r : ℂ) • x) y = ((r : ℂ)) * Q x y := by
            rw [map_smul]
            rfl
          change (Q ((r : ℂ) • x) y).re = r * (Q x y).re
          rw [hsmul, Complex.re_ofReal_mul] }
      ‖Q‖
      (fun x ↦ by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
        change |RCLike.re (Q x y)| ≤ ‖Q‖ * ‖x‖ * ‖y‖
        exact (RCLike.abs_re_le_norm (Q x y)).trans (norm_conjugateDualOp_apply_le Q x y))
  obtain ⟨hpos, hlyap⟩ := (mem_complexLyapunovSolutionSet_iff S hS Q).mp hQ
  have hmem_real : Q_real ∈ lyapunovSolutionSet S := by
    rw [mem_lyapunovSolutionSet_iff]
    refine ⟨?_, ?_⟩
    · rw [isPositiveOp_real_iff]
      intro x
      exact hpos.re_nonneg x
    · intro x
      have hxC : (x : X) ∈ S.complexDomain hS := (S.mem_complexDomain_iff hS x).mpr x.property
      have hgen : S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩ =
          S.complexGenerator hS ⟨x, by rw [S.complexGenerator_domain hS]; exact hxC⟩ :=
        (S.complexGenerator_apply hS ⟨x, by rw [S.complexGenerator_domain hS]; exact hxC⟩).symm
      have hstep := hlyap ⟨x, hxC⟩
      change RCLike.re (Q (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) x) +
        RCLike.re (Q x (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩)) ≤
        -‖(x : X)‖ ^ 2
      rw [hgen, ← map_add]
      exact hstep
  exact isUniformlyExponentiallyStable_of_nonempty_lyapunovSolutionSet ⟨Q_real, hmem_real⟩

end ComplexSufficiency

end ArbitraryBanachSufficiency

/-! ### Section 4: Necessity and Theorem `\label{1}` via the Lyapunov Gramian integral -/

section LyapunovGramian

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedSpace 𝕜 X] [CompleteSpace X]

omit [CompleteSpace X] in
private lemma realOperator_smul_of_smul {S : StronglyContinuousSemigroup X}
    (hS : ∀ (t : ℝ≥0) (c : 𝕜) (x : X), S t (c • x) = c • S t x)
    (t : ℝ) (c : 𝕜) (x : X) :
    S.realOperator t (c • x) = c • S.realOperator t x := by
  rw [StronglyContinuousSemigroup.realOperator_def]
  exact hS _ c x

private lemma integrableOn_Ioi_gramian_integrand
    {S : StronglyContinuousSemigroup X} (P : ConjugateDualOp 𝕜 X)
    {ε M : ℝ} (hb : S.HasGrowthBound (-ε) M) (hε : 0 < ε) (x y : X) :
    IntegrableOn (fun t : ℝ ↦ P (S.realOperator t x) (S.realOperator t y)) (Set.Ioi 0) := by
  have hcont : Continuous (fun t : ℝ ↦ P (S.realOperator t x) (S.realOperator t y)) := by
    have heval : Continuous (fun p : ConjugateDual 𝕜 X × X ↦ p.1 p.2) :=
      IsBoundedBilinearMap.continuous (𝕜 := ℝ)
        { add_left := fun _ _ _ ↦ add_apply _ _ _
          smul_left := fun _ _ _ ↦ smul_apply _ _ _
          add_right := fun _ _ _ ↦ map_add _ _ _
          smul_right := fun c (f : ConjugateDual 𝕜 X) (x : X) ↦ by
            dsimp
            rw [← algebraMap_smul 𝕜 c x, map_smulₛₗ, RCLike.algebraMap_eq_ofReal,
              RCLike.conj_ofReal, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul]
          bound := ⟨1, zero_lt_one, fun (f : ConjugateDual 𝕜 X) (y : X) ↦ by
            simpa only [one_mul] using f.le_opNorm y⟩ }
    exact heval.comp ((P.continuous.comp (S.continuous_realOperator_apply x)).prodMk
      (S.continuous_realOperator_apply y))
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (‖P‖ * M ^ 2 * ‖x‖ * ‖y‖) * Real.exp ((-2 * ε) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -2 * ε) (by linarith) 0).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
  have hM : 0 ≤ M := zero_le_one.trans hb.one_le
  have hx : ‖S.realOperator t x‖ ≤ M * Real.exp (-ε * t) * ‖x‖ :=
    ((S.realOperator t).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hb.bound t ht0) (norm_nonneg x))
  have hy : ‖S.realOperator t y‖ ≤ M * Real.exp (-ε * t) * ‖y‖ :=
    ((S.realOperator t).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (hb.bound t ht0) (norm_nonneg y))
  have hexp : Real.exp (-ε * t) * Real.exp (-ε * t) = Real.exp ((-2 * ε) * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc ‖P (S.realOperator t x) (S.realOperator t y)‖
      ≤ ‖P‖ * ‖S.realOperator t x‖ * ‖S.realOperator t y‖ :=
        norm_conjugateDualOp_apply_le P _ _
    _ ≤ ‖P‖ * (M * Real.exp (-ε * t) * ‖x‖) * (M * Real.exp (-ε * t) * ‖y‖) := by
        gcongr
    _ = (‖P‖ * M ^ 2 * ‖x‖ * ‖y‖) * (Real.exp (-ε * t) * Real.exp (-ε * t)) := by ring
    _ = (‖P‖ * M ^ 2 * ‖x‖ * ‖y‖) * Real.exp ((-2 * ε) * t) := by rw [hexp]

private lemma norm_setIntegral_Ioi_gramian_le
    {S : StronglyContinuousSemigroup X} (P : ConjugateDualOp 𝕜 X)
    {ε M : ℝ} (hb : S.HasGrowthBound (-ε) M) (hε : 0 < ε) (x y : X) :
    ‖∫ t in Set.Ioi (0 : ℝ), P (S.realOperator t x) (S.realOperator t y)‖ ≤
      (‖P‖ * M ^ 2 / (2 * ε)) * ‖x‖ * ‖y‖ := by
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (‖P‖ * M ^ 2 * ‖x‖ * ‖y‖) * Real.exp ((-2 * ε) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -2 * ε) (by linarith) 0).const_mul _
  calc ‖∫ t in Set.Ioi (0 : ℝ), P (S.realOperator t x) (S.realOperator t y)‖
      ≤ ∫ t in Set.Ioi (0 : ℝ), ‖P (S.realOperator t x) (S.realOperator t y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (0 : ℝ), (‖P‖ * M ^ 2 * ‖x‖ * ‖y‖) * Real.exp ((-2 * ε) * t) := by
        refine setIntegral_mono_on
          (integrableOn_Ioi_gramian_integrand P hb hε x y).norm hdom measurableSet_Ioi fun t ht ↦ ?_
        have ht0 : 0 ≤ t := (Set.mem_Ioi.mp ht).le
        have hM : 0 ≤ M := zero_le_one.trans hb.one_le
        have hx : ‖S.realOperator t x‖ ≤ M * Real.exp (-ε * t) * ‖x‖ :=
          ((S.realOperator t).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hb.bound t ht0) (norm_nonneg x))
        have hy : ‖S.realOperator t y‖ ≤ M * Real.exp (-ε * t) * ‖y‖ :=
          ((S.realOperator t).le_opNorm y).trans
            (mul_le_mul_of_nonneg_right (hb.bound t ht0) (norm_nonneg y))
        have hexp : Real.exp (-ε * t) * Real.exp (-ε * t) = Real.exp ((-2 * ε) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ‖P (S.realOperator t x) (S.realOperator t y)‖
            ≤ ‖P‖ * ‖S.realOperator t x‖ * ‖S.realOperator t y‖ :=
              norm_conjugateDualOp_apply_le P _ _
          _ ≤ ‖P‖ * (M * Real.exp (-ε * t) * ‖x‖) * (M * Real.exp (-ε * t) * ‖y‖) := by gcongr
          _ = (‖P‖ * M ^ 2 * ‖x‖ * ‖y‖) * Real.exp ((-2 * ε) * t) := by rw [← hexp]; ring
    _ = (‖P‖ * M ^ 2 * ‖x‖ * ‖y‖) * ∫ t in Set.Ioi (0 : ℝ), Real.exp ((-2 * ε) * t) :=
        integral_const_mul _ _
    _ = (‖P‖ * M ^ 2 / (2 * ε)) * ‖x‖ * ‖y‖ := by
        rw [integral_exp_mul_Ioi (a := -2 * ε) (by linarith) 0, mul_zero, Real.exp_zero]
        have hε0 : ε ≠ 0 := hε.ne'
        field_simp [hε0]

/-- The **Lyapunov Gramian operator** `Q₀ ∈ B(X, X^*)` constructed in Theorem `\label{1}` from
a uniformly exponentially stable `C₀`-semigroup `S` (`hstab : S.IsUniformlyExponentiallyStable`)
acting `𝕜`-linearly (`hS`), an operator `P : ConjugateDualOp 𝕜 X`, and `θ > 0`:
`⟨Q₀ x, y⟩ = θ⁻¹ ∫₀^∞ ⟨P T(t) x, T(t) y⟩ dt`. -/
def lyapunovGramianOp (S : StronglyContinuousSemigroup X)
    (hS : ∀ (t : ℝ≥0) (c : 𝕜) (x : X), S t (c • x) = c • S t x)
    (hstab : S.IsUniformlyExponentiallyStable) (P : ConjugateDualOp 𝕜 X) (θ : ℝ) :
    ConjugateDualOp 𝕜 X :=
  let ε := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose
  let hε := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.1
  let M := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.2.choose
  let hb := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.2.choose_spec
  LinearMap.mkContinuous
    { toFun := fun x ↦
        LinearMap.mkContinuous
          { toFun := fun y ↦
              ((θ⁻¹ : ℝ) : 𝕜) *
                ∫ t in Set.Ioi (0 : ℝ), P (S.realOperator t x) (S.realOperator t y)
            map_add' := fun y₁ y₂ ↦ by
              have hfun : (fun t : ℝ ↦ P (S.realOperator t x) (S.realOperator t (y₁ + y₂))) =
                  fun t : ℝ ↦ P (S.realOperator t x) (S.realOperator t y₁) +
                    P (S.realOperator t x) (S.realOperator t y₂) := by
                ext t
                rw [map_add, map_add]
              rw [hfun, integral_add (integrableOn_Ioi_gramian_integrand P hb hε x y₁)
                (integrableOn_Ioi_gramian_integrand P hb hε x y₂), mul_add]
            map_smul' := fun c y ↦ by
              have hfun : (fun t : ℝ ↦ P (S.realOperator t x) (S.realOperator t (c • y))) =
                  fun t : ℝ ↦ starRingEnd 𝕜 c •
                    P (S.realOperator t x) (S.realOperator t y) := by
                ext t
                rw [realOperator_smul_of_smul hS, map_smulₛₗ]
              rw [hfun, integral_smul, smul_eq_mul, smul_eq_mul, mul_left_comm] }
          (|θ⁻¹| * (‖P‖ * M ^ 2 / (2 * ε)) * ‖x‖)
          (fun y ↦ by
            change ‖((θ⁻¹ : ℝ) : 𝕜) *
              ∫ t in Set.Ioi (0 : ℝ), P (S.realOperator t x) (S.realOperator t y)‖ ≤
              (|θ⁻¹| * (‖P‖ * M ^ 2 / (2 * ε)) * ‖x‖) * ‖y‖
            rw [norm_mul, RCLike.norm_ofReal]
            calc |θ⁻¹| * ‖∫ t in Set.Ioi (0 : ℝ), P (S.realOperator t x) (S.realOperator t y)‖
                ≤ |θ⁻¹| * ((‖P‖ * M ^ 2 / (2 * ε)) * ‖x‖ * ‖y‖) :=
                  mul_le_mul_of_nonneg_left (norm_setIntegral_Ioi_gramian_le P hb hε x y)
                    (abs_nonneg _)
              _ = (|θ⁻¹| * (‖P‖ * M ^ 2 / (2 * ε)) * ‖x‖) * ‖y‖ := by ring)
      map_add' := fun x₁ x₂ ↦ by
        ext y
        rw [add_apply]
        dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have hfun : (fun t : ℝ ↦ P (S.realOperator t (x₁ + x₂)) (S.realOperator t y)) =
            fun t : ℝ ↦ P (S.realOperator t x₁) (S.realOperator t y) +
              P (S.realOperator t x₂) (S.realOperator t y) := by
          ext t
          rw [map_add, map_add, add_apply]
        rw [hfun, integral_add (integrableOn_Ioi_gramian_integrand P hb hε x₁ y)
          (integrableOn_Ioi_gramian_integrand P hb hε x₂ y), mul_add]
      map_smul' := fun c x ↦ by
        ext y
        rw [smul_apply, RingHom.id_apply, smul_eq_mul]
        dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        have hfun : (fun t : ℝ ↦ P (S.realOperator t (c • x)) (S.realOperator t y)) =
            fun t : ℝ ↦ c • P (S.realOperator t x) (S.realOperator t y) := by
          ext t
          rw [realOperator_smul_of_smul hS, map_smul, smul_apply]
        rw [hfun, integral_smul, smul_eq_mul, mul_left_comm] }
    (|θ⁻¹| * (‖P‖ * M ^ 2 / (2 * ε)))
    (fun x ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      change ‖((θ⁻¹ : ℝ) : 𝕜) *
        ∫ t in Set.Ioi (0 : ℝ), P (S.realOperator t x) (S.realOperator t y)‖ ≤
        (|θ⁻¹| * (‖P‖ * M ^ 2 / (2 * ε))) * ‖x‖ * ‖y‖
      rw [norm_mul, RCLike.norm_ofReal]
      calc |θ⁻¹| * ‖∫ t in Set.Ioi (0 : ℝ), P (S.realOperator t x) (S.realOperator t y)‖
          ≤ |θ⁻¹| * ((‖P‖ * M ^ 2 / (2 * ε)) * ‖x‖ * ‖y‖) :=
            mul_le_mul_of_nonneg_left (norm_setIntegral_Ioi_gramian_le P hb hε x y) (abs_nonneg _)
        _ = (|θ⁻¹| * (‖P‖ * M ^ 2 / (2 * ε))) * ‖x‖ * ‖y‖ := by ring)

/-- Evaluation formula for `lyapunovGramianOp`. -/
@[simp]
theorem lyapunovGramianOp_apply (S : StronglyContinuousSemigroup X)
    (hS : ∀ (t : ℝ≥0) (c : 𝕜) (x : X), S t (c • x) = c • S t x)
    (hstab : S.IsUniformlyExponentiallyStable) (P : ConjugateDualOp 𝕜 X) (θ : ℝ) (x y : X) :
    lyapunovGramianOp S hS hstab P θ x y =
      ((θ⁻¹ : ℝ) : 𝕜) *
        ∫ t in Set.Ioi (0 : ℝ), P (S.realOperator t x) (S.realOperator t y) := by
  dsimp only [lyapunovGramianOp, LinearMap.mkContinuous_apply]
  rfl

/-- `lyapunovGramianOp` is positive when `P` is positive and `0 < θ`. -/
theorem isPositiveOp_lyapunovGramianOp (S : StronglyContinuousSemigroup X)
    (hS : ∀ (t : ℝ≥0) (c : 𝕜) (x : X), S t (c • x) = c • S t x)
    (hstab : S.IsUniformlyExponentiallyStable) {P : ConjugateDualOp 𝕜 X} (hP : IsPositiveOp P)
    {θ : ℝ} (hθ : 0 < θ) :
    IsPositiveOp (lyapunovGramianOp S hS hstab P θ) := by
  let ε := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose
  let hε := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.1
  let M := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.2.choose
  let hb := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.2.choose_spec
  rw [isPositiveOp_def]
  intro x
  rw [lyapunovGramianOp_apply, RCLike.re_ofReal_mul, RCLike.im_ofReal_mul]
  have hint := integrableOn_Ioi_gramian_integrand P hb hε x x
  have hre_eq : RCLike.re (∫ t in Set.Ioi (0 : ℝ), P (S.realOperator t x) (S.realOperator t x)) =
      ∫ t in Set.Ioi (0 : ℝ), RCLike.re (P (S.realOperator t x) (S.realOperator t x)) :=
    (RCLike.reCLM.integral_comp_comm hint).symm
  have him_eq : RCLike.im (∫ t in Set.Ioi (0 : ℝ), P (S.realOperator t x) (S.realOperator t x)) =
      ∫ t in Set.Ioi (0 : ℝ), RCLike.im (P (S.realOperator t x) (S.realOperator t x)) :=
    (RCLike.imCLM.integral_comp_comm hint).symm
  refine ⟨?_, ?_⟩
  · rw [hre_eq]
    refine mul_nonneg (inv_nonneg.mpr hθ.le) ?_
    exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ hP.re_nonneg _
  · rw [him_eq]
    have hzero : (fun t : ℝ ↦ RCLike.im (P (S.realOperator t x) (S.realOperator t x))) = 0 := by
      ext t
      exact hP.im_eq_zero _
    rw [hzero, Pi.zero_def, integral_zero, mul_zero]

/-- Fundamental Lyapunov identity for `lyapunovGramianOp` on `x ∈ D(A)`:
`⟨Q₀ A x, x⟩ + ⟨Q₀ x, A x⟩ = -θ⁻¹ ⟨P x, x⟩`. -/
theorem lyapunovGramianOp_generator_add (S : StronglyContinuousSemigroup X)
    (hS : ∀ (t : ℝ≥0) (c : 𝕜) (x : X), S t (c • x) = c • S t x)
    (hstab : S.IsUniformlyExponentiallyStable) (P : ConjugateDualOp 𝕜 X) (θ : ℝ) (x : S.domain) :
    lyapunovGramianOp S hS hstab P θ
        (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) x +
      lyapunovGramianOp S hS hstab P θ x
        (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) =
      -((θ⁻¹ : ℝ) : 𝕜) * P (x : X) (x : X) := by
  let ε := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose
  let hε := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.1
  let M := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.2.choose
  let hb := (S.isUniformlyExponentiallyStable_iff.mp hstab).choose_spec.2.choose_spec
  set Ax : X := S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩
  let g : ℝ → 𝕜 := fun t ↦ P (S.realOperator t (x : X)) (S.realOperator t (x : X))
  let g' : ℝ → 𝕜 := fun t ↦
    P (S.realOperator t Ax) (S.realOperator t (x : X)) +
      P (S.realOperator t (x : X)) (S.realOperator t Ax)
  have hderiv_Ici : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Set.Ici 0) t := by
    intro t ht
    have horb := S.realOperator_hasDerivWithinAt_Ici x (Set.mem_Ici.mp ht)
    have h1 := hasDerivWithinAt_conjugateDualOp_self_Ici P horb
    have hcomm : S.generator ⟨S.realOperator t (x : X),
          by rw [S.generator_domain]; exact S.realOperator_mem_domain x.property⟩ =
        S.realOperator t Ax :=
      S.realOperator_generator_map x
    convert h1 using 2 <;> rw [hcomm]
  have hcont_g : ContinuousWithinAt g (Set.Ici 0) 0 :=
    (hderiv_Ici 0 Set.self_mem_Ici).continuousWithinAt
  have hderiv_Ioi : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦
    (hderiv_Ici t ht.le).hasDerivAt (Ici_mem_nhds ht)
  have hint1 := integrableOn_Ioi_gramian_integrand P hb hε Ax (x : X)
  have hint2 := integrableOn_Ioi_gramian_integrand P hb hε (x : X) Ax
  have hint_g' : IntegrableOn g' (Set.Ioi 0) := hint1.add hint2
  have htendsto : Tendsto g atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun t : ℝ ↦ (‖P‖ * M ^ 2 * ‖(x : X)‖ ^ 2) * Real.exp ((-2 * ε) * max t 0))
      (fun t ↦ ?_) ?_
    · change ‖P (S.realOperator t (x : X)) (S.realOperator t (x : X))‖ ≤
        (‖P‖ * M ^ 2 * ‖(x : X)‖ ^ 2) * Real.exp ((-2 * ε) * max t 0)
      have hM : 0 ≤ M := zero_le_one.trans hb.one_le
      by_cases ht : 0 ≤ t
      · rw [max_eq_left ht]
        have hx : ‖S.realOperator t (x : X)‖ ≤ M * Real.exp (-ε * t) * ‖(x : X)‖ :=
          ((S.realOperator t).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg _))
        have hexp : Real.exp (-ε * t) * Real.exp (-ε * t) = Real.exp ((-2 * ε) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        calc ‖P (S.realOperator t (x : X)) (S.realOperator t (x : X))‖
            ≤ ‖P‖ * ‖S.realOperator t (x : X)‖ * ‖S.realOperator t (x : X)‖ :=
              norm_conjugateDualOp_apply_le P _ _
          _ ≤ ‖P‖ * (M * Real.exp (-ε * t) * ‖(x : X)‖) *
                (M * Real.exp (-ε * t) * ‖(x : X)‖) := by gcongr
          _ = (‖P‖ * M ^ 2 * ‖(x : X)‖ ^ 2) * Real.exp ((-2 * ε) * t) := by rw [← hexp]; ring
      · push Not at ht
        rw [max_eq_right ht.le, S.realOperator_of_nonpos ht.le, ContinuousLinearMap.id_apply,
          mul_zero, Real.exp_zero, mul_one]
        have hM2 : (1 : ℝ) ≤ M ^ 2 := by nlinarith [hb.one_le]
        calc ‖P (x : X) (x : X)‖
            ≤ ‖P‖ * ‖(x : X)‖ * ‖(x : X)‖ := norm_conjugateDualOp_apply_le P _ _
          _ = ‖P‖ * 1 * ‖(x : X)‖ ^ 2 := by ring
          _ ≤ ‖P‖ * M ^ 2 * ‖(x : X)‖ ^ 2 := by gcongr
    · have h1 : Tendsto (fun t : ℝ ↦ Real.exp ((-2 * ε) * max t 0)) atTop (𝓝 0) :=
        (Real.tendsto_exp_atBot.comp
          ((Filter.Tendsto.const_mul_atTop_of_neg (by linarith : -2 * ε < 0)
            (tendsto_atTop_mono (fun t ↦ le_max_left t 0) tendsto_id))))
      simpa only [mul_zero] using h1.const_mul (‖P‖ * M ^ 2 * ‖(x : X)‖ ^ 2)
  have himp :=
    MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont_g hderiv_Ioi hint_g' htendsto
  have hg0 : g 0 = P (x : X) (x : X) := by
    dsimp only [g]
    rw [S.realOperator_zero, ContinuousLinearMap.id_apply]
  rw [hg0, zero_sub] at himp
  rw [lyapunovGramianOp_apply, lyapunovGramianOp_apply, ← mul_add, ← integral_add hint1 hint2]
  change ((θ⁻¹ : ℝ) : 𝕜) * ∫ t in Set.Ioi (0 : ℝ), g' t = -((θ⁻¹ : ℝ) : 𝕜) * P (x : X) (x : X)
  rw [himp]
  ring

end LyapunovGramian

/-! ### Section 5: Theorem `\label{1}` — equivalence on Hilbert-isomorphic Banach spaces -/

universe u

section Theorem1Equivalence

section RealTheorem1

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Theorem `\label{1}` (`1. ⇒ 2.`, real Banach space)**: if `X` is topologically isomorphic to a
real Hilbert space and `S` is uniformly exponentially stable, then `lyapunovSolutionSet S` is
nonempty. -/
theorem nonempty_lyapunovSolutionSet_of_isUniformlyExponentiallyStable
    (hhilb : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (X ≃L[ℝ] H))
    {S : StronglyContinuousSemigroup X} (hstab : S.IsUniformlyExponentiallyStable) :
    (lyapunovSolutionSet S).Nonempty := by
  obtain ⟨P, hP⟩ := exists_stronglyPositiveOp_iff_isomorphic_hilbert.mpr hhilb
  obtain ⟨θ, hθ, hbound⟩ := (isStronglyPositiveOp_def P).mp hP
  let hS : ∀ (t : ℝ≥0) (c : ℝ) (x : X), S t (c • x) = c • S t x :=
    fun t c x ↦ map_smul (S t) c x
  refine ⟨lyapunovGramianOp S hS hstab P θ, ?_⟩
  rw [mem_lyapunovSolutionSet_iff]
  refine ⟨isPositiveOp_lyapunovGramianOp S hS hstab hP.isPositiveOp hθ, fun x ↦ ?_⟩
  have hadd := lyapunovGramianOp_generator_add S hS hstab P θ x
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hadd
  rw [hadd]
  have h1 : ‖(x : X)‖ ^ 2 ≤ θ⁻¹ * P (x : X) (x : X) := by
    rw [inv_mul_eq_div, le_div_iff₀' hθ]
    exact (hbound (x : X)).1
  linarith

/-- **Theorem `\label{1}` (real Banach space)**: on a real Banach space `X` topologically
isomorphic to a Hilbert space, a `C₀`-semigroup `S` is uniformly exponentially stable if and only
if `lyapunovSolutionSet S` is nonempty. -/
theorem isUniformlyExponentiallyStable_iff_nonempty_lyapunovSolutionSet
    (hhilb : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H), Nonempty (X ≃L[ℝ] H))
    (S : StronglyContinuousSemigroup X) :
    S.IsUniformlyExponentiallyStable ↔ (lyapunovSolutionSet S).Nonempty :=
  ⟨nonempty_lyapunovSolutionSet_of_isUniformlyExponentiallyStable hhilb,
    isUniformlyExponentiallyStable_of_nonempty_lyapunovSolutionSet⟩

end RealTheorem1

section ComplexTheorem1

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- **Theorem `\label{1}` (`1. ⇒ 2.`, complex Banach space)**: if `X` is topologically isomorphic
to a complex Hilbert space and `S` is complex-linear and uniformly exponentially stable, then
`complexLyapunovSolutionSet S hS` is nonempty. -/
theorem nonempty_complexLyapunovSolutionSet_of_isUniformlyExponentiallyStable
    (hhilb : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (X ≃L[ℂ] H))
    {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    (hstab : S.IsUniformlyExponentiallyStable) :
    (complexLyapunovSolutionSet S hS).Nonempty := by
  obtain ⟨P, hP⟩ := exists_stronglyPositiveOp_iff_isomorphic_hilbert.mpr hhilb
  obtain ⟨θ, hθ, hbound⟩ := (isStronglyPositiveOp_def P).mp hP
  let hSC : ∀ (t : ℝ≥0) (c : ℂ) (x : X), S t (c • x) = c • S t x := S.isComplexLinear_iff.mp hS
  refine ⟨lyapunovGramianOp S hSC hstab P θ, ?_⟩
  rw [mem_complexLyapunovSolutionSet_iff]
  refine ⟨isPositiveOp_lyapunovGramianOp S hSC hstab hP.isPositiveOp hθ, fun x ↦ ?_⟩
  have hxR : (x : X) ∈ S.domain := (S.mem_complexDomain_iff hS x).mp x.property
  have hgen : S.complexGenerator hS ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩ =
      S.generator ⟨x, by rw [S.generator_domain]; exact hxR⟩ :=
    S.complexGenerator_apply hS ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩
  rw [hgen]
  have hadd := lyapunovGramianOp_generator_add S hSC hstab P θ ⟨x, hxR⟩
  rw [hadd]
  have hcoe : ((RCLike.re (P (x : X) (x : X)) : ℝ) : ℂ) = P (x : X) (x : X) :=
    hP.isPositiveOp.coe_re_eq (x : X)
  rw [← hcoe]
  change (-((θ⁻¹ : ℝ) : ℂ) * ((RCLike.re (P (x : X) (x : X)) : ℝ) : ℂ)).re ≤ -‖(x : X)‖ ^ 2
  rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h1 : ‖(x : X)‖ ^ 2 ≤ θ⁻¹ * RCLike.re (P (x : X) (x : X)) := by
    rw [inv_mul_eq_div, le_div_iff₀' hθ]
    exact (hbound (x : X)).1
  linarith

/-- **Theorem `\label{1}` (complex Banach space)**: on a complex Banach space `X` topologically
isomorphic to a Hilbert space, a complex-linear `C₀`-semigroup `S` is uniformly exponentially
stable if and only if `complexLyapunovSolutionSet S hS` is nonempty. -/
theorem isUniformlyExponentiallyStable_iff_nonempty_complexLyapunovSolutionSet
    (hhilb : ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H), Nonempty (X ≃L[ℂ] H))
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.IsUniformlyExponentiallyStable ↔ (complexLyapunovSolutionSet S hS).Nonempty :=
  ⟨nonempty_complexLyapunovSolutionSet_of_isUniformlyExponentiallyStable hhilb hS,
    isUniformlyExponentiallyStable_of_nonempty_complexLyapunovSolutionSet hS⟩

end ComplexTheorem1

end Theorem1Equivalence

/-! ### Section 6: Properties of `L_A` and bounded perturbations (Corollary, lines 124–142) -/

section ConeClosednessAndPerturbation

section RealProperties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Super-unit scaling invariance of `lyapunovSolutionSet S`: if `Q ∈ L_A` and `1 ≤ c`, then
`c • Q ∈ L_A`. (See `Errata.lean` for failure when `0 < c < 1`.) -/
theorem smul_mem_lyapunovSolutionSet {S : StronglyContinuousSemigroup X}
    {Q : ConjugateDualOp ℝ X} (hQ : Q ∈ lyapunovSolutionSet S) {c : ℝ} (hc : 1 ≤ c) :
    c • Q ∈ lyapunovSolutionSet S := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨hpos, hlyap⟩ := (mem_lyapunovSolutionSet_iff S Q).mp hQ
  rw [mem_lyapunovSolutionSet_iff]
  refine ⟨hpos.smul_real hc_pos.le, fun x ↦ ?_⟩
  have h1 : (c • Q) (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) x +
      (c • Q) x (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) =
      c * (Q (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) x +
        Q x (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩)) := by
    change c * Q _ _ + c * Q _ _ = _
    ring
  rw [h1]
  calc c * (Q (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) x +
        Q x (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩))
      ≤ c * (-‖(x : X)‖ ^ 2) := mul_le_mul_of_nonneg_left (hlyap x) hc_pos.le
    _ ≤ 1 * (-‖(x : X)‖ ^ 2) := by nlinarith [sq_nonneg ‖(x : X)‖]
    _ = -‖(x : X)‖ ^ 2 := one_mul _

/-- `lyapunovSolutionSet S` is closed in `ConjugateDualOp ℝ X` (lines 125–129). -/
theorem isClosed_lyapunovSolutionSet (S : StronglyContinuousSemigroup X) :
    IsClosed (lyapunovSolutionSet S) := by
  have heq : lyapunovSolutionSet S =
      (⋂ x : X, {Q : ConjugateDualOp ℝ X | 0 ≤ Q x x}) ∩
        (⋂ x : S.domain, {Q : ConjugateDualOp ℝ X |
          Q (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) x +
            Q x (S.generator ⟨x, by rw [S.generator_domain]; exact x.property⟩) ≤
              -‖(x : X)‖ ^ 2}) := by
    ext Q
    simp [lyapunovSolutionSet, SatisfiesLyapunovIneq]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun x ↦ ?_) (isClosed_iInter fun x ↦ ?_)
  · exact isClosed_le continuous_const
      ((ContinuousLinearMap.apply ℝ ℝ x).continuous.comp
        (ContinuousLinearMap.apply ℝ (ConjugateDual ℝ X) x).continuous)
  · have heval (u v : X) : Continuous (fun Q : ConjugateDualOp ℝ X ↦ Q u v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        (ContinuousLinearMap.apply ℝ (ConjugateDual ℝ X) u).continuous
    exact isClosed_le ((heval _ _).add (heval _ _)) continuous_const

/-- **Corollary (lines 130–142, real Banach space)**: if `Q ∈ L_A`, `α > 1`, and
`2 * α * ‖Q‖ * ‖B‖ ≤ 1` (equivalently `‖B‖ ≤ (2 * α * ‖Q‖)⁻¹` when `‖Q‖ > 0`), then
`(α / (α - 1)) • Q ∈ L_{A + B}` and `S.boundedPerturb B` is uniformly exponentially stable on any
real Banach space `X`. -/
theorem boundedPerturb_isUniformlyExponentiallyStable_of_lyapunovSolution [CompleteSpace X]
    {S : StronglyContinuousSemigroup X} {Q : ConjugateDualOp ℝ X}
    (hQ : Q ∈ lyapunovSolutionSet S) {B : X →L[ℝ] X} {α : ℝ} (hα : 1 < α)
    (hB : 2 * α * ‖Q‖ * ‖B‖ ≤ 1) :
    (α / (α - 1)) • Q ∈ lyapunovSolutionSet (S.boundedPerturb B) ∧
      (S.boundedPerturb B).IsUniformlyExponentiallyStable := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hscale_pos : 0 < α / (α - 1) := div_pos hα0 hα1
  obtain ⟨hpos, hlyap⟩ := (mem_lyapunovSolutionSet_iff S Q).mp hQ
  have hmem : (α / (α - 1)) • Q ∈ lyapunovSolutionSet (S.boundedPerturb B) := by
    rw [mem_lyapunovSolutionSet_iff]
    refine ⟨hpos.smul_real hscale_pos.le, fun x ↦ ?_⟩
    have hx_dom : (x : X) ∈ S.domain := by
      rw [← S.generator_domain, ← LinearPMap.vadd_domain (B : X →ₗ[ℝ] X) S.generator,
        ← S.boundedPerturb_generator B, (S.boundedPerturb B).generator_domain]
      exact x.property
    have hgen_eq : (S.boundedPerturb B).generator
          ⟨x, by rw [(S.boundedPerturb B).generator_domain]; exact x.property⟩ =
        B (x : X) + S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩ := by
      have h1 := (LinearPMap.ext_iff.mp (S.boundedPerturb_generator B)).2
        (hf := by rw [(S.boundedPerturb B).generator_domain]; exact x.property)
        (hg := by rw [LinearPMap.vadd_domain, S.generator_domain]; exact hx_dom)
      rw [h1, LinearPMap.vadd_apply]
      rfl
    have hstep1 : Q (B (x : X) + S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩) x +
        Q x (B (x : X) + S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩) ≤
        -((α - 1) / α) * ‖(x : X)‖ ^ 2 := by
      rw [map_add, add_apply, map_add]
      have hA := hlyap ⟨x, hx_dom⟩
      have hB1 : Q (B (x : X)) x ≤ ‖Q‖ * ‖B‖ * ‖(x : X)‖ ^ 2 := by
        calc Q (B (x : X)) x
            ≤ ‖Q (B (x : X)) x‖ := le_abs_self _
          _ ≤ ‖Q‖ * ‖B (x : X)‖ * ‖(x : X)‖ := norm_conjugateDualOp_apply_le Q _ _
          _ ≤ ‖Q‖ * (‖B‖ * ‖(x : X)‖) * ‖(x : X)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg Q)) (norm_nonneg _)
          _ = ‖Q‖ * ‖B‖ * ‖(x : X)‖ ^ 2 := by ring
      have hB2 : Q x (B (x : X)) ≤ ‖Q‖ * ‖B‖ * ‖(x : X)‖ ^ 2 := by
        calc Q x (B (x : X))
            ≤ ‖Q x (B (x : X))‖ := le_abs_self _
          _ ≤ ‖Q‖ * ‖(x : X)‖ * ‖B (x : X)‖ := norm_conjugateDualOp_apply_le Q _ _
          _ ≤ ‖Q‖ * ‖(x : X)‖ * (‖B‖ * ‖(x : X)‖) :=
              mul_le_mul_of_nonneg_left (B.le_opNorm _) (by positivity)
          _ = ‖Q‖ * ‖B‖ * ‖(x : X)‖ ^ 2 := by ring
      have hcoeff : 2 * ‖Q‖ * ‖B‖ ≤ 1 / α := by
        rw [le_div_iff₀ hα0]
        linarith
      calc Q (B (x : X)) x + Q (S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩) x +
            (Q x (B (x : X)) + Q x (S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩))
          = (Q (S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩) x +
              Q x (S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩)) +
            Q (B (x : X)) x + Q x (B (x : X)) := by ring
        _ ≤ -‖(x : X)‖ ^ 2 + ‖Q‖ * ‖B‖ * ‖(x : X)‖ ^ 2 + ‖Q‖ * ‖B‖ * ‖(x : X)‖ ^ 2 := by
            linarith
        _ = (-1 + 2 * ‖Q‖ * ‖B‖) * ‖(x : X)‖ ^ 2 := by ring
        _ ≤ (-1 + 1 / α) * ‖(x : X)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = -((α - 1) / α) * ‖(x : X)‖ ^ 2 := by field_simp [hα0.ne']; ring
    rw [hgen_eq]
    have hsmul_apply :
        ((α / (α - 1)) • Q)
            (B (x : X) + S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩) x +
          ((α / (α - 1)) • Q) x
            (B (x : X) + S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩) =
        (α / (α - 1)) *
          (Q (B (x : X) + S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩) x +
            Q x (B (x : X) + S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩)) := by
      change (α / (α - 1)) * Q _ _ + (α / (α - 1)) * Q _ _ = _
      ring
    rw [hsmul_apply]
    calc (α / (α - 1)) *
            (Q (B (x : X) + S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩) x +
              Q x (B (x : X) + S.generator ⟨x, by rw [S.generator_domain]; exact hx_dom⟩))
        ≤ (α / (α - 1)) * (-((α - 1) / α) * ‖(x : X)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hstep1 hscale_pos.le
      _ = -‖(x : X)‖ ^ 2 := by field_simp [hα0.ne', hα1.ne']
  exact ⟨hmem, isUniformlyExponentiallyStable_of_nonempty_lyapunovSolutionSet ⟨_, hmem⟩⟩

end RealProperties

section ComplexProperties

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Super-unit scaling invariance of `complexLyapunovSolutionSet S hS` for `1 ≤ c`. -/
theorem smul_mem_complexLyapunovSolutionSet {S : StronglyContinuousSemigroup X}
    (hS : S.IsComplexLinear) {Q : ConjugateDualOp ℂ X}
    (hQ : Q ∈ complexLyapunovSolutionSet S hS) {c : ℝ} (hc : 1 ≤ c) :
    ((c : ℂ) • Q) ∈ complexLyapunovSolutionSet S hS := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  obtain ⟨hpos, hlyap⟩ := (mem_complexLyapunovSolutionSet_iff S hS Q).mp hQ
  rw [mem_complexLyapunovSolutionSet_iff]
  refine ⟨hpos.smul_real hc_pos.le, fun x ↦ ?_⟩
  change (((c : ℂ) *
      Q (S.complexGenerator hS ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩) x) +
    ((c : ℂ) *
      Q x (S.complexGenerator hS ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩))).re ≤
    -‖(x : X)‖ ^ 2
  rw [← mul_add, Complex.re_ofReal_mul]
  calc c * RCLike.re
          (Q (S.complexGenerator hS ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩) x +
            Q x (S.complexGenerator hS ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩))
      ≤ c * (-‖(x : X)‖ ^ 2) := mul_le_mul_of_nonneg_left (hlyap x) hc_pos.le
    _ ≤ 1 * (-‖(x : X)‖ ^ 2) := by nlinarith [sq_nonneg ‖(x : X)‖]
    _ = -‖(x : X)‖ ^ 2 := one_mul _

/-- `complexLyapunovSolutionSet S hS` is closed in `ConjugateDualOp ℂ X` (lines 125–129). -/
theorem isClosed_complexLyapunovSolutionSet (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) :
    IsClosed (complexLyapunovSolutionSet S hS) := by
  have heq : complexLyapunovSolutionSet S hS =
      (⋂ x : X, {Q : ConjugateDualOp ℂ X | (Q x x).im = 0 ∧ 0 ≤ (Q x x).re}) ∩
        (⋂ x : S.complexDomain hS, {Q : ConjugateDualOp ℂ X |
          RCLike.re
              (Q (S.complexGenerator hS
                  ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩) x +
                Q x (S.complexGenerator hS
                  ⟨x, by rw [S.complexGenerator_domain hS]; exact x.property⟩)) ≤
            -‖(x : X)‖ ^ 2}) := by
    ext Q
    simp only [complexLyapunovSolutionSet, SatisfiesComplexLyapunovIneq, isPositiveOp_iff,
      mem_inter_iff, mem_iInter, mem_ofPred_eq, RCLike.re_to_complex, RCLike.im_to_complex]
    exact ⟨fun ⟨hpos, hlyap⟩ ↦ ⟨fun x ↦ ⟨(hpos x).2, (hpos x).1⟩, hlyap⟩,
      fun ⟨hpos, hlyap⟩ ↦ ⟨fun x ↦ ⟨(hpos x).2, (hpos x).1⟩, hlyap⟩⟩
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun x ↦ ?_) (isClosed_iInter fun x ↦ ?_)
  · have heval : Continuous (fun Q : ConjugateDualOp ℂ X ↦ Q x x) :=
      (ContinuousLinearMap.apply' ℂ (starRingEnd ℂ) x).continuous.comp
        (ContinuousLinearMap.apply ℂ (ConjugateDual ℂ X) x).continuous
    exact (isClosed_eq (Complex.continuous_im.comp heval) continuous_const).inter
      (isClosed_le continuous_const (Complex.continuous_re.comp heval))
  · have heval (u v : X) : Continuous (fun Q : ConjugateDualOp ℂ X ↦ Q u v) :=
      (ContinuousLinearMap.apply' ℂ (starRingEnd ℂ) v).continuous.comp
        (ContinuousLinearMap.apply ℂ (ConjugateDual ℂ X) u).continuous
    exact isClosed_le (Complex.continuous_re.comp ((heval _ _).add (heval _ _))) continuous_const

/-- **Complex Corollary (lines 130–142)**: if `Q ∈ complexLyapunovSolutionSet S hS`, `α > 1`, and
`2 * α * ‖Q‖ * ‖B‖ ≤ 1`, then `((α / (α - 1) : ℝ) : ℂ) • Q` belongs to
`complexLyapunovSolutionSet (S.complexPerturb B) (S.isComplexLinear_complexPerturb hS B)` and
`S.complexPerturb B` is uniformly exponentially stable. -/
theorem complexPerturb_isUniformlyExponentiallyStable_of_complexLyapunovSolution
    [CompleteSpace X] {S : StronglyContinuousSemigroup X} (hS : S.IsComplexLinear)
    {Q : ConjugateDualOp ℂ X} (hQ : Q ∈ complexLyapunovSolutionSet S hS)
    {B : X →L[ℂ] X} {α : ℝ} (hα : 1 < α) (hB : 2 * α * ‖Q‖ * ‖B‖ ≤ 1) :
    (((α / (α - 1) : ℝ) : ℂ) • Q) ∈
        complexLyapunovSolutionSet (S.complexPerturb B)
          (S.isComplexLinear_complexPerturb hS B) ∧
      (S.complexPerturb B).IsUniformlyExponentiallyStable := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hscale_pos : 0 < α / (α - 1) := div_pos hα0 hα1
  let hSB : (S.complexPerturb B).IsComplexLinear := S.isComplexLinear_complexPerturb hS B
  obtain ⟨hpos, hlyap⟩ := (mem_complexLyapunovSolutionSet_iff S hS Q).mp hQ
  have hmem : (((α / (α - 1) : ℝ) : ℂ) • Q) ∈
      complexLyapunovSolutionSet (S.complexPerturb B) hSB := by
    rw [mem_complexLyapunovSolutionSet_iff]
    refine ⟨hpos.smul_real hscale_pos.le, fun x ↦ ?_⟩
    have hx_dom : (x : X) ∈ S.complexDomain hS := by
      have h1 : (x : X) ∈ ((S.complexPerturb B).complexGenerator hSB).domain := by
        rw [(S.complexPerturb B).complexGenerator_domain hSB]
        exact x.property
      rw [S.complexGenerator_complexPerturb hS B, LinearPMap.vadd_domain,
        S.complexGenerator_domain hS] at h1
      exact h1
    have hgen_eq : (S.complexPerturb B).complexGenerator hSB
          ⟨x, by rw [(S.complexPerturb B).complexGenerator_domain hSB]; exact x.property⟩ =
        B (x : X) +
          S.complexGenerator hS ⟨x, by rw [S.complexGenerator_domain hS]; exact hx_dom⟩ := by
      have h1 := (LinearPMap.ext_iff.mp (S.complexGenerator_complexPerturb hS B)).2
        (hf := by rw [(S.complexPerturb B).complexGenerator_domain hSB]; exact x.property)
        (hg := by rw [LinearPMap.vadd_domain, S.complexGenerator_domain hS]; exact hx_dom)
      rw [h1, LinearPMap.vadd_apply]
      rfl
    set Ax : X := S.complexGenerator hS ⟨x, by rw [S.complexGenerator_domain hS]; exact hx_dom⟩
    have hstep1 : RCLike.re (Q (B (x : X) + Ax) x + Q x (B (x : X) + Ax)) ≤
        -((α - 1) / α) * ‖(x : X)‖ ^ 2 := by
      have hlin : RCLike.re (Q (B (x : X) + Ax) x + Q x (B (x : X) + Ax)) =
          RCLike.re (Q (B (x : X)) x) + RCLike.re (Q Ax x) +
            (RCLike.re (Q x (B (x : X))) + RCLike.re (Q x Ax)) := by
        simp only [map_add, add_apply]
      rw [hlin]
      have hA : RCLike.re (Q Ax x) + RCLike.re (Q x Ax) ≤ -‖(x : X)‖ ^ 2 := by
        simpa only [map_add] using hlyap ⟨x, hx_dom⟩
      have hB1 : RCLike.re (Q (B (x : X)) x) ≤ ‖Q‖ * ‖B‖ * ‖(x : X)‖ ^ 2 := by
        calc RCLike.re (Q (B (x : X)) x)
            ≤ ‖Q (B (x : X)) x‖ := RCLike.re_le_norm _
          _ ≤ ‖Q‖ * ‖B (x : X)‖ * ‖(x : X)‖ := norm_conjugateDualOp_apply_le Q _ _
          _ ≤ ‖Q‖ * (‖B‖ * ‖(x : X)‖) * ‖(x : X)‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg Q)) (norm_nonneg _)
          _ = ‖Q‖ * ‖B‖ * ‖(x : X)‖ ^ 2 := by ring
      have hB2 : RCLike.re (Q x (B (x : X))) ≤ ‖Q‖ * ‖B‖ * ‖(x : X)‖ ^ 2 := by
        calc RCLike.re (Q x (B (x : X)))
            ≤ ‖Q x (B (x : X))‖ := RCLike.re_le_norm _
          _ ≤ ‖Q‖ * ‖(x : X)‖ * ‖B (x : X)‖ := norm_conjugateDualOp_apply_le Q _ _
          _ ≤ ‖Q‖ * ‖(x : X)‖ * (‖B‖ * ‖(x : X)‖) :=
              mul_le_mul_of_nonneg_left (B.le_opNorm _) (by positivity)
          _ = ‖Q‖ * ‖B‖ * ‖(x : X)‖ ^ 2 := by ring
      have hcoeff : 2 * ‖Q‖ * ‖B‖ ≤ 1 / α := by
        rw [le_div_iff₀ hα0]
        linarith
      calc RCLike.re (Q (B (x : X)) x) + RCLike.re (Q Ax x) +
            (RCLike.re (Q x (B (x : X))) + RCLike.re (Q x Ax))
          = (RCLike.re (Q Ax x) + RCLike.re (Q x Ax)) +
            RCLike.re (Q (B (x : X)) x) + RCLike.re (Q x (B (x : X))) := by ring
        _ ≤ -‖(x : X)‖ ^ 2 + ‖Q‖ * ‖B‖ * ‖(x : X)‖ ^ 2 + ‖Q‖ * ‖B‖ * ‖(x : X)‖ ^ 2 := by
            linarith
        _ = (-1 + 2 * ‖Q‖ * ‖B‖) * ‖(x : X)‖ ^ 2 := by ring
        _ ≤ (-1 + 1 / α) * ‖(x : X)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = -((α - 1) / α) * ‖(x : X)‖ ^ 2 := by field_simp [hα0.ne']; ring
    rw [hgen_eq]
    change (((α / (α - 1) : ℝ) : ℂ) * Q (B (x : X) + Ax) x +
      ((α / (α - 1) : ℝ) : ℂ) * Q x (B (x : X) + Ax)).re ≤ -‖(x : X)‖ ^ 2
    rw [← mul_add, Complex.re_ofReal_mul]
    calc (α / (α - 1)) * RCLike.re (Q (B (x : X) + Ax) x + Q x (B (x : X) + Ax))
        ≤ (α / (α - 1)) * (-((α - 1) / α) * ‖(x : X)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hstep1 hscale_pos.le
      _ = -‖(x : X)‖ ^ 2 := by field_simp [hα0.ne', hα1.ne']
  exact ⟨hmem, isUniformlyExponentiallyStable_of_nonempty_complexLyapunovSolutionSet hSB ⟨_, hmem⟩⟩

end ComplexProperties

end ConeClosednessAndPerturbation

end Papers.arxiv_2104_01424

end
