module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sansit Patnaik, Sai Sidhardh, Fabio
   Semperlotti, "Displacement-Driven Approach to Nonlocal Elasticity", arXiv:2104.05818,
   https://arxiv.org/abs/2104.05818, DOI: https://doi.org/10.1016/j.euromechsol.2021.104434.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05818.FaceGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Piecewise Right-Differentiable Adjoint Integration by Parts and Hamilton First Variation

Extends nonlocal 1D and multi-dimensional box-domain integration by parts (`Eq. (54)`) and the
Gateaux first variation of Hamilton's action (`Eqs. (27)–(30)`) to piecewise right-differentiable
adjoint integral operators (`HasDerivWithinAt ... (Ioi s)`), accommodating stress cutoffs
(`zeroOutsideBox a b σ`) that create one-sided derivative jumps across `∂Ω`.

## Main declarations

- `integral_mul_nonlocalPartDeriv1D_eq_ibp_of_hasDerivRight`,
  `box_inner_stress_nonlocalStrain_eq_ibp_of_hasDerivRight`,
  `hasDerivAt_boxHamiltonAction_eq_ibp_of_hasDerivRight`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, `\label{sec: GDE}`
  (`Main.tex:347–380`, Eqs. (27)–(33)) and `\label{sec: Appendix_B}` (`Main.tex:657–710`,
  Eqs. (48)–(54)).
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Matrix MeasureTheory
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Piecewise Right-Differentiable Adjoint IBP and Hamilton First Variation -/

section PiecewiseAdjointIBP

private lemma integrableOn_finset_sum_bc {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x ↦ ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_bc {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    (∫ x in s, ∑ i ∈ t, f i x ∂μ) = ∑ i ∈ t, ∫ x in s, f i x ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    rw [MeasureTheory.integral_add (hf k (Finset.mem_insert_self k t))
      (integrableOn_finset_sum_bc t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma continuousOn_finset_sum_bc {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} {T : Set X} (hf : ∀ i ∈ s, ContinuousOn (f i) T) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_bc {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) volume a b ∧
      (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨IntervalIntegrable.zero, by simp⟩
  | @insert k s hk ih =>
    have hrest := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hkInt := hf k (Finset.mem_insert_self k s)
    simp_rw [Finset.sum_insert hk]
    exact ⟨hkInt.add hrest.1, by rw [intervalIntegral.integral_add hkInt hrest.1, hrest.2]⟩

private lemma nonlocalPartDeriv_insertCoord_bc {m : ℕ}
    (K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (ℓMinus ℓPlus : ℝ) (cMinus cPlus : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (j : Fin (m + 1)) (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    nonlocalPartDeriv K (fun _ ↦ ℓMinus) (fun _ ↦ ℓPlus) cMinus cPlus j φ
        (insertCoord j u s) =
      nonlocalPartDeriv1D (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
        ℓMinus ℓPlus (fun t ↦ cMinus (insertCoord j u t))
        (fun t ↦ cPlus (insertCoord j u t)) (fun t ↦ φ (insertCoord j u t)) s := by
  rw [nonlocalPartDeriv_def, nonlocalPartDeriv1D_def]
  simp only [insertCoord_apply_same, updateCoord_insertCoord]
  have hder : ∀ t : ℝ, coordDeriv j φ (insertCoord j u t) =
      deriv (fun τ ↦ φ (insertCoord j u τ)) t := fun t ↦ by
    rw [coordDeriv_def]
    simp only [updateCoord_insertCoord, insertCoord_apply_same]
  simp_rw [hder]

private lemma adjointNonlocalIntOp_insertCoord_bc {m : ℕ}
    (K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (ℓMinus ℓPlus : ℝ) (cMinus cPlus : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (j : Fin (m + 1)) (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    adjointNonlocalIntOp K (fun _ ↦ ℓMinus) (fun _ ↦ ℓPlus) cMinus cPlus j ψ
        (insertCoord j u s) =
      adjointNonlocalIntOp1D (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
        ℓMinus ℓPlus (fun t ↦ cMinus (insertCoord j u t))
        (fun t ↦ cPlus (insertCoord j u t)) (fun t ↦ ψ (insertCoord j u t)) s := by
  rw [adjointNonlocalIntOp_def, adjointNonlocalIntOp1D_def]
  simp only [insertCoord_apply_same, updateCoord_insertCoord]

private lemma adjointNonlocalPartDeriv_insertCoord_bc {m : ℕ}
    (K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (ℓMinus ℓPlus : ℝ) (cMinus cPlus : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (j : Fin (m + 1)) (ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus) (fun _ ↦ ℓPlus) cMinus cPlus j ψ
        (insertCoord j u s) =
      deriv (adjointNonlocalIntOp1D (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
        ℓMinus ℓPlus (fun t ↦ cMinus (insertCoord j u t))
        (fun t ↦ cPlus (insertCoord j u t)) (fun t ↦ ψ (insertCoord j u t))) s := by
  rw [adjointNonlocalPartDeriv_def, coordDeriv_def]
  simp only [updateCoord_insertCoord, insertCoord_apply_same]
  have hfun : (fun τ ↦ adjointNonlocalIntOp K (fun _ ↦ ℓMinus) (fun _ ↦ ℓPlus)
      cMinus cPlus j ψ (insertCoord j u τ)) =
      adjointNonlocalIntOp1D (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
        ℓMinus ℓPlus (fun t ↦ cMinus (insertCoord j u t))
        (fun t ↦ cPlus (insertCoord j u t)) (fun t ↦ ψ (insertCoord j u t)) :=
    funext fun τ ↦ adjointNonlocalIntOp_insertCoord_bc K ℓMinus ℓPlus cMinus cPlus j ψ u τ
  rw [hfun]

/-- 1D nonlocal IBP generalized to continuous-on-`[a, b]`, right-differentiable adjoint integral
operators (`HasDerivWithinAt ... (Ioi s)` on `(a, b)`), allowing slope kinks at `a, b` and
finitely many interior horizon transitions. -/
theorem integral_mul_nonlocalPartDeriv1D_eq_ibp_of_hasDerivRight
    {a b ℓMinus ℓPlus : ℝ} (hab : a ≤ b) (hℓM : 0 ≤ ℓMinus) (hℓP : 0 ≤ ℓPlus)
    {K1 : ℝ → ℝ → ℝ} {cMinus cPlus σ η : ℝ → ℝ}
    (hK : Continuous (Function.uncurry K1))
    (hcM : Continuous cMinus) (hcP : Continuous cPlus)
    (hσ : ContinuousOn σ (Set.Icc a b)) (hσOut : ∀ x ∉ Set.Icc a b, σ x = 0)
    (hη : ContDiff ℝ 1 η) (hηDerivOut : ∀ s ∉ Set.Ioo a b, deriv η s = 0)
    (hAdjCont : ContinuousOn (adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ)
      (Set.Icc a b))
    {I' : ℝ → ℝ}
    (hAdjDerivRight : ∀ s ∈ Set.Ioo a b, HasDerivWithinAt
      (adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ) (I' s) (Set.Ioi s) s)
    (hI'Int : IntervalIntegrable I' volume a b)
    (hI'ae : I' =ᵐ[volume.restrict (Set.Ioo a b)]
      deriv (adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ)) :
    (∫ x in a..b, σ x * nonlocalPartDeriv1D K1 ℓMinus ℓPlus cMinus cPlus η x) =
      -(∫ s in a..b, deriv (adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ) s * η s) +
        (adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ b * η b -
          adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ a * η a) := by
  let I : ℝ → ℝ := adjointNonlocalIntOp1D K1 ℓMinus ℓPlus cMinus cPlus σ
  have hFub := integral_mul_nonlocalPartDeriv1D_eq_fubini hab hℓM hℓP hK hcM hcP hσ hσOut hη
  have hIntOuter :
      IntervalIntegrable (fun s ↦ deriv η s * I s) volume (a - ℓMinus) (b + ℓPlus) := by
    have hzeroL : Set.EqOn (fun s ↦ deriv η s * I s) (fun _ ↦ 0) (Set.uIcc (a - ℓMinus) a) :=
      fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hs
        have hnot : s ∉ Set.Ioo a b := fun h ↦ by linarith [hs.2, h.1]
        simp [hηDerivOut s hnot]
    have hzeroR : Set.EqOn (fun s ↦ deriv η s * I s) (fun _ ↦ 0) (Set.uIcc b (b + ℓPlus)) :=
      fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hs
        have hnot : s ∉ Set.Ioo a b := fun h ↦ by linarith [hs.1, h.2]
        simp [hηDerivOut s hnot]
    have hIntL : IntervalIntegrable (fun s ↦ deriv η s * I s) volume (a - ℓMinus) a :=
      (IntervalIntegrable.zero : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume
        (a - ℓMinus) a).congr fun s hs ↦ (hzeroL (Set.uIoc_subset_uIcc hs)).symm
    have hIntM : IntervalIntegrable (fun s ↦ deriv η s * I s) volume a b :=
      ((hη.continuous_deriv le_rfl).continuousOn.mul hAdjCont).intervalIntegrable_of_Icc hab
    have hIntR : IntervalIntegrable (fun s ↦ deriv η s * I s) volume b (b + ℓPlus) :=
      (IntervalIntegrable.zero : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume
        b (b + ℓPlus)).congr fun s hs ↦ (hzeroR (Set.uIoc_subset_uIcc hs)).symm
    exact (hIntL.trans hIntM).trans hIntR
  have hbMem : b ∈ Set.uIcc (a - ℓMinus) (b + ℓPlus) :=
    Set.mem_uIcc_of_le (by linarith) (by linarith)
  have haMem : a ∈ Set.uIcc (a - ℓMinus) b :=
    Set.mem_uIcc_of_le (by linarith) (by linarith)
  have hsplit1 : (∫ s in (a - ℓMinus)..(b + ℓPlus), deriv η s * I s) =
      (∫ s in (a - ℓMinus)..b, deriv η s * I s) +
        (∫ s in b..(b + ℓPlus), deriv η s * I s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hIntOuter.mono_set (Set.uIcc_subset_uIcc_left hbMem))
      (hIntOuter.mono_set (Set.uIcc_subset_uIcc_right hbMem))).symm
  have hIntLeft : IntervalIntegrable (fun s ↦ deriv η s * I s) volume (a - ℓMinus) b :=
    hIntOuter.mono_set (Set.uIcc_subset_uIcc_left hbMem)
  have hsplit2 : (∫ s in (a - ℓMinus)..b, deriv η s * I s) =
      (∫ s in (a - ℓMinus)..a, deriv η s * I s) + (∫ s in a..b, deriv η s * I s) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hIntLeft.mono_set (Set.uIcc_subset_uIcc_left haMem))
      (hIntLeft.mono_set (Set.uIcc_subset_uIcc_right haMem))).symm
  have hleft_zero : (∫ s in (a - ℓMinus)..a, deriv η s * I s) = 0 := by
    have hz : Set.EqOn (fun s ↦ deriv η s * I s) (fun _ ↦ 0) (Set.uIcc (a - ℓMinus) a) :=
      fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith : a - ℓMinus ≤ a)] at hs
        have hnot : s ∉ Set.Ioo a b := fun h ↦ by linarith [hs.2, h.1]
        simp [hηDerivOut s hnot]
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  have hright_zero : (∫ s in b..(b + ℓPlus), deriv η s * I s) = 0 := by
    have hz : Set.EqOn (fun s ↦ deriv η s * I s) (fun _ ↦ 0) (Set.uIcc b (b + ℓPlus)) :=
      fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith : b ≤ b + ℓPlus)] at hs
        have hnot : s ∉ Set.Ioo a b := fun h ↦ by linarith [hs.1, h.2]
        simp [hηDerivOut s hnot]
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
  have hmain_I' : (∫ s in a..b, deriv η s * I s) =
      I b * η b - I a * η a - ∫ s in a..b, I' s * η s := by
    have hcongr : (∫ s in a..b, deriv η s * I s) = ∫ s in a..b, I s * deriv η s :=
      intervalIntegral.integral_congr fun s _ ↦ mul_comm _ _
    rw [hcongr]
    exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
      (by rwa [Set.uIcc_of_le hab]) hη.continuous.continuousOn
      (fun s hs ↦ hAdjDerivRight s (by rwa [min_eq_left hab, max_eq_right hab] at hs))
      (fun s _ ↦ (hη.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt)
      hI'Int ((hη.continuous_deriv le_rfl).intervalIntegrable a b)
  have hae_Ioc : (fun s ↦ I' s * η s) =ᵐ[volume.restrict (Set.Ioc a b)]
      fun s ↦ deriv I s * η s := by
    have hIoo_ae : volume.restrict (Set.Ioc a b) = volume.restrict (Set.Ioo a b) :=
      Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm
    rw [hIoo_ae]
    filter_upwards [hI'ae] with s hs
    dsimp only [I]
    rw [hs]
  have hIntEq : (∫ s in a..b, I' s * η s) = ∫ s in a..b, deriv I s * η s := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact MeasureTheory.integral_congr_ae hae_Ioc
  rw [hFub, hsplit1, hsplit2, hleft_zero, hright_zero, hmain_I', hIntEq]
  ring

/-- Multi-dimensional box-domain integration by parts (`Eq. (54)`) generalized to
right-differentiable
adjoint integral operators and integrable adjoint partial derivatives, accommodating stress cutoffs
across `∂Ω`. -/
theorem box_inner_stress_nonlocalStrain_eq_ibp_of_hasDerivRight {m : ℕ}
    {a b : Fin (m + 1) → ℝ} (hab : ∀ k, a k ≤ b k)
    {ℓMinus ℓPlus : Fin (m + 1) → ℝ}
    (hℓM : ∀ j, 0 ≤ ℓMinus j) (hℓP : ∀ j, 0 ≤ ℓPlus j)
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {σ : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {η : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hK : Continuous (Function.uncurry K))
    (hcM : ∀ j, Continuous (cMinus j)) (hcP : ∀ j, Continuous (cPlus j))
    (hσSymm : ∀ x, (σ x).IsSymm)
    (hσCont : ContinuousOn σ (boxDomain a b))
    (hσOut : ∀ x ∉ boxDomain a b, σ x = 0)
    (hη : ContDiff ℝ 1 η)
    (hηDerivOut : ∀ (i j : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))),
      x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η y i) x = 0)
    (hAdjCont : ∀ (i j : Fin (m + 1)),
      ContinuousOn (adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ σ y i j)) (boxDomain a b))
    (hAdjDerivRight : ∀ (i j : Fin (m + 1)) (u : EuclideanSpace ℝ (Fin m)),
      u ∈ faceBoxDomain a b j →
        ∃ I' : ℝ → ℝ,
          (∀ s ∈ Set.Ioo (a j) (b j), HasDerivWithinAt (adjointNonlocalIntOp1D
            (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
            (ℓMinus j) (ℓPlus j) (fun t ↦ cMinus j (insertCoord j u t))
            (fun t ↦ cPlus j (insertCoord j u t)) (fun t ↦ σ (insertCoord j u t) i j))
            (I' s) (Set.Ioi s) s) ∧
          IntervalIntegrable I' volume (a j) (b j) ∧
          (I' =ᵐ[volume.restrict (Set.Ioo (a j) (b j))] fun s ↦
            adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (insertCoord j u s)))
    (hPartDerivInt : ∀ (i j : Fin (m + 1)),
      IntegrableOn (adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ σ y i j)) (boxDomain a b)) :
    (∫ x in boxDomain a b,
        ⟪σ x, nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus η x⟫_ℝ) =
      -(∫ x in boxDomain a b,
          ⟪adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus σ x, η x⟫_ℝ) +
        boxBoundaryFluxInner a b K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
          cMinus cPlus σ η := by
  have hcomp : IsCompact (boxDomain a b) := isCompact_boxDomain a b
  have hcompFace : ∀ j : Fin (m + 1), IsCompact (faceBoxDomain a b j) := isCompact_faceBoxDomain a b
  have hStrainCont : ∀ (i j : Fin (m + 1)),
      ContinuousOn (nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ η y i)) (boxDomain a b) := fun i j ↦ by
    have hηi : ContDiff ℝ 1 (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ η y i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hη
    exact (continuous_nonlocalPartDeriv hK (hcM j) (hcP j) j hηi).continuousOn
  have hlhs_sum :
      (∫ x in boxDomain a b,
        ⟪σ x, nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus η x⟫_ℝ) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ∫ x in boxDomain a b, σ x i j *
          nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ η y i) x := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
        ⟪σ x, nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus η x⟫_ℝ =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), σ x i j *
          nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ η y i) x := fun x ↦
      frobenius_inner_stress_nonlocalStrain_eq_sum (hσSymm x) K
        (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus η x
    simp_rw [hpt]
    rw [setIntegral_finset_sum_bc Finset.univ]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [setIntegral_finset_sum_bc Finset.univ]
      intro j _
      exact (((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hσCont)).mul
        (hStrainCont i j)).integrableOn_compact hcomp
    · intro i _
      refine integrableOn_finset_sum_bc Finset.univ fun j _ ↦ ?_
      exact (((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hσCont)).mul
        (hStrainCont i j)).integrableOn_compact hcomp
  have hint_rhs_ij : ∀ i j : Fin (m + 1), IntegrableOn (fun x ↦
      adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ σ y i j) x * η x i) (boxDomain a b) := fun i j ↦ by
    have hmul : IntegrableOn (fun x ↦ η x i *
        adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
          (cMinus j) (cPlus j) j (fun y ↦ σ y i j) x) (boxDomain a b) :=
      (hPartDerivInt i j).continuousOn_mul
        ((PiLp.continuous_apply 2 _ i).comp hη.continuous).continuousOn hcomp
    exact hmul.congr_fun (fun x _ ↦ mul_comm _ _) (measurableSet_boxDomain a b)
  have hrhs_vol :
      (∫ x in boxDomain a b,
        ⟪adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus σ x,
          η x⟫_ℝ) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ∫ x in boxDomain a b,
          adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) x * η x i := by
    have hpt : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
        ⟪adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus σ x,
          η x⟫_ℝ =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) x * η x i := fun x ↦ by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [adjointNonlocalDiv_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp_rw [hpt]
    rw [setIntegral_finset_sum_bc Finset.univ]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [setIntegral_finset_sum_bc Finset.univ]
      intro j _
      exact hint_rhs_ij i j
    · intro i _
      exact integrableOn_finset_sum_bc Finset.univ fun j _ ↦ hint_rhs_ij i j
  have hrhs_bdry :
      boxBoundaryFluxInner a b K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus σ η =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ((∫ u in faceBoxDomain a b j,
            adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j true u) *
              η (faceParam a b j true u) i) -
          (∫ u in faceBoxDomain a b j,
            adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j false u) *
              η (faceParam a b j false u) i)) := by
    rw [boxBoundaryFluxInner_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have htrue :
        (∫ u in faceBoxDomain a b j,
          ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus (outwardFaceNormal j true) σ (faceParam a b j true u),
            η (faceParam a b j true u)⟫_ℝ) =
        ∑ i : Fin (m + 1), ∫ u in faceBoxDomain a b j,
          adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j true u) *
            η (faceParam a b j true u) i := by
      have hpt : ∀ u : EuclideanSpace ℝ (Fin m),
          ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus (outwardFaceNormal j true) σ (faceParam a b j true u),
            η (faceParam a b j true u)⟫_ℝ =
          ∑ i : Fin (m + 1),
            adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j true u) *
              η (faceParam a b j true u) i := fun u ↦ by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [adjointNonlocalNormalTraction_apply, RCLike.inner_apply, conj_trivial,
          Finset.sum_eq_single j]
        · simp [outwardFaceNormal_def, mul_comm]
        · intro k _ hkj; simp [outwardFaceNormal_def, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [hpt]
      rw [setIntegral_finset_sum_bc Finset.univ]
      intro i _
      exact (((hAdjCont i j).comp (continuous_faceParam a b j true).continuousOn
          fun u hu ↦ faceParam_mem_boxDomain hab j true hu).mul
        ((PiLp.continuous_apply 2 _ i).comp
          (hη.continuous.comp (continuous_faceParam a b j true))).continuousOn).integrableOn_compact
          (hcompFace j)
    have hfalse :
        (∫ u in faceBoxDomain a b j,
          ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus (outwardFaceNormal j false) σ (faceParam a b j false u),
            η (faceParam a b j false u)⟫_ℝ) =
        -(∑ i : Fin (m + 1), ∫ u in faceBoxDomain a b j,
          adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j false u) *
            η (faceParam a b j false u) i) := by
      have hpt : ∀ u : EuclideanSpace ℝ (Fin m),
          ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
            cMinus cPlus (outwardFaceNormal j false) σ (faceParam a b j false u),
            η (faceParam a b j false u)⟫_ℝ =
          ∑ i : Fin (m + 1),
            -(adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j false u) *
              η (faceParam a b j false u) i) := fun u ↦ by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [adjointNonlocalNormalTraction_apply, RCLike.inner_apply, conj_trivial,
          Finset.sum_eq_single j]
        · simp [outwardFaceNormal_def]; ring
        · intro k _ hkj; simp [outwardFaceNormal_def, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp_rw [hpt]
      rw [setIntegral_finset_sum_bc Finset.univ]
      · simp_rw [MeasureTheory.integral_neg]; rw [Finset.sum_neg_distrib]
      · intro i _
        exact ((((hAdjCont i j).comp (continuous_faceParam a b j false).continuousOn
            fun u hu ↦ faceParam_mem_boxDomain hab j false hu).mul
          ((PiLp.continuous_apply 2 _ i).comp
            (hη.continuous.comp
              (continuous_faceParam a b j false))).continuousOn).neg).integrableOn_compact
            (hcompFace j)
    rw [htrue, hfalse, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  rw [hlhs_sum, hrhs_vol, hrhs_bdry, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hint_lhs : IntegrableOn (fun x ↦ σ x i j *
      nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ η y i) x) (boxDomain a b) :=
    (((continuous_apply j).comp_continuousOn
      ((continuous_apply i).comp_continuousOn hσCont)).mul
      (hStrainCont i j)).integrableOn_compact hcomp
  rcases setIntegral_and_integrableOn_boxDomain_face_interval hab j hint_lhs with ⟨hlhs_eq, _⟩
  rcases setIntegral_and_integrableOn_boxDomain_face_interval hab j (hint_rhs_ij i j) with
    ⟨hrhs_eq, hint_rhs_slice⟩
  have hslice_ibp : ∀ u ∈ faceBoxDomain a b j,
      (∫ s in (a j)..(b j), σ (insertCoord j u s) i j *
        nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
          (cMinus j) (cPlus j) j (fun y ↦ η y i) (insertCoord j u s)) =
      -(∫ s in (a j)..(b j),
          adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (insertCoord j u s) *
            η (insertCoord j u s) i) +
        (adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j true u) *
            η (faceParam a b j true u) i -
          adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j false u) *
            η (faceParam a b j false u) i) := fun u hu ↦ by
    have hK1 : Continuous (Function.uncurry
        fun t t' : ℝ ↦ K (insertCoord j u t) (insertCoord j u t')) :=
      hK.comp (((continuous_insertCoord j).comp (continuous_const.prodMk continuous_fst)).prodMk
        ((continuous_insertCoord j).comp (continuous_const.prodMk continuous_snd)))
    have hcM1 : Continuous (fun t : ℝ ↦ cMinus j (insertCoord j u t)) :=
      (hcM j).comp ((continuous_insertCoord j).comp (continuous_const.prodMk continuous_id))
    have hcP1 : Continuous (fun t : ℝ ↦ cPlus j (insertCoord j u t)) :=
      (hcP j).comp ((continuous_insertCoord j).comp (continuous_const.prodMk continuous_id))
    have hσ1 : ContinuousOn (fun t : ℝ ↦ σ (insertCoord j u t) i j) (Set.Icc (a j) (b j)) :=
      ((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hσCont)).comp
        ((continuous_insertCoord j).comp (continuous_const.prodMk continuous_id)).continuousOn
        fun t ht ↦ (insertCoord_mem_boxDomain_iff j u t).mpr ⟨hu, ht⟩
    have hσ1Out : ∀ t ∉ Set.Icc (a j) (b j), σ (insertCoord j u t) i j = 0 := fun t ht ↦ by
      have hxout : insertCoord j u t ∉ boxDomain a b := fun h ↦
        ht ((insertCoord_mem_boxDomain_iff j u t).mp h).2
      simp [hσOut _ hxout]
    have hη1 : ContDiff ℝ 1 (fun t : ℝ ↦ η (insertCoord j u t) i) := by
      have hcoord : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x i) :=
        ((ContinuousLinearMap.proj i).comp
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m + 1) ↦ ℝ)).toContinuousLinearMap).contDiff
      have hins : ContDiff ℝ 1 (fun t : ℝ ↦ insertCoord j u t) := by
        have heq : (fun t : ℝ ↦ insertCoord j u t) =
            fun t : ℝ ↦ insertCoord j u 0 + t • EuclideanSpace.single j (1 : ℝ) := by
          ext t k
          refine Fin.succAboveCases j ?_ ?_ k
          · simp [insertCoord_def]
          · intro r; simp [insertCoord_def]
        rw [heq]
        exact contDiff_const.add (contDiff_id.smul contDiff_const)
      exact hcoord.comp (hη.comp hins)
    have hη1DerivOut : ∀ s ∉ Set.Ioo (a j) (b j),
        deriv (fun t : ℝ ↦ η (insertCoord j u t) i) s = 0 := fun s hs ↦ by
      have h1 := hηDerivOut i j (insertCoord j u s) (by simpa using hs)
      rw [coordDeriv_def] at h1
      simpa only [updateCoord_insertCoord, insertCoord_apply_same] using h1
    have hAdjCont1 : ContinuousOn (adjointNonlocalIntOp1D
        (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
        (ℓMinus j) (ℓPlus j) (fun t ↦ cMinus j (insertCoord j u t))
        (fun t ↦ cPlus j (insertCoord j u t)) (fun t ↦ σ (insertCoord j u t) i j))
        (Set.Icc (a j) (b j)) := by
      have hfun : adjointNonlocalIntOp1D
          (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
          (ℓMinus j) (ℓPlus j) (fun t ↦ cMinus j (insertCoord j u t))
          (fun t ↦ cPlus j (insertCoord j u t)) (fun t ↦ σ (insertCoord j u t) i j) =
          fun t ↦ adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
            (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (insertCoord j u t) :=
        funext fun t ↦ (adjointNonlocalIntOp_insertCoord_bc K (ℓMinus j) (ℓPlus j)
          (cMinus j) (cPlus j) j (fun y ↦ σ y i j) u t).symm
      rw [hfun]
      exact (hAdjCont i j).comp
        ((continuous_insertCoord j).comp (continuous_const.prodMk continuous_id)).continuousOn
        fun t ht ↦ (insertCoord_mem_boxDomain_iff j u t).mpr ⟨hu, ht⟩
    rcases hAdjDerivRight i j u hu with ⟨I', hDR, hIntI', haeI'⟩
    have hae_deriv : I' =ᵐ[volume.restrict (Set.Ioo (a j) (b j))]
        deriv (adjointNonlocalIntOp1D
          (fun t t' ↦ K (insertCoord j u t) (insertCoord j u t'))
          (ℓMinus j) (ℓPlus j) (fun t ↦ cMinus j (insertCoord j u t))
          (fun t ↦ cPlus j (insertCoord j u t)) (fun t ↦ σ (insertCoord j u t) i j)) := by
      filter_upwards [haeI'] with s hs
      rw [hs, adjointNonlocalPartDeriv_insertCoord_bc]
    have h1d := integral_mul_nonlocalPartDeriv1D_eq_ibp_of_hasDerivRight (hab j) (hℓM j) (hℓP j)
      hK1 hcM1 hcP1 hσ1 hσ1Out hη1 hη1DerivOut hAdjCont1 hDR hIntI' hae_deriv
    simpa only [nonlocalPartDeriv_insertCoord_bc, adjointNonlocalPartDeriv_insertCoord_bc,
      adjointNonlocalIntOp_insertCoord_bc, faceParam_def, ↓reduceIte,
      Bool.false_eq_true] using h1d
  have hint_bdry_true : IntegrableOn (fun u ↦
      adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j true u) *
        η (faceParam a b j true u) i) (faceBoxDomain a b j) :=
    (((hAdjCont i j).comp (continuous_faceParam a b j true).continuousOn
        fun u hu ↦ faceParam_mem_boxDomain hab j true hu).mul
      ((PiLp.continuous_apply 2 _ i).comp
        (hη.continuous.comp (continuous_faceParam a b j true))).continuousOn).integrableOn_compact
        (hcompFace j)
  have hint_bdry_false : IntegrableOn (fun u ↦
      adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ σ y i j) (faceParam a b j false u) *
        η (faceParam a b j false u) i) (faceBoxDomain a b j) :=
    (((hAdjCont i j).comp (continuous_faceParam a b j false).continuousOn
        fun u hu ↦ faceParam_mem_boxDomain hab j false hu).mul
      ((PiLp.continuous_apply 2 _ i).comp
        (hη.continuous.comp (continuous_faceParam a b j false))).continuousOn).integrableOn_compact
        (hcompFace j)
  rw [hlhs_eq, hrhs_eq,
    MeasureTheory.setIntegral_congr_fun (measurableSet_faceBoxDomain a b j) hslice_ibp,
    ← MeasureTheory.integral_neg, ← MeasureTheory.integral_sub hint_bdry_true hint_bdry_false]
  exact MeasureTheory.integral_add hint_rhs_slice.neg (hint_bdry_true.sub hint_bdry_false)

/-- Gateaux first variation of Hamilton's action functional (`Eqs. (27)–(30)`) under
right-differentiable adjoint integral operators and integrable adjoint divergence. -/
theorem hasDerivAt_boxHamiltonAction_eq_ibp_of_hasDerivRight {m : ℕ} {t1 t2 : ℝ} (ht12 : t1 ≤ t2)
    {a b : Fin (m + 1) → ℝ} (hab : ∀ k, a k ≤ b k)
    {C : FourthOrderTensor (Fin (m + 1))} (hC : IsHookeTensor C)
    {K : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {ℓMinus ℓPlus : Fin (m + 1) → ℝ}
    (hℓM : ∀ j, 0 ≤ ℓMinus j) (hℓP : ∀ j, 0 ≤ ℓPlus j)
    {cMinus cPlus : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hK : Continuous (Function.uncurry K))
    (hcM : ∀ j, Continuous (cMinus j)) (hcP : ∀ j, Continuous (cPlus j))
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hρ : ContinuousOn ρ (boxDomain a b))
    {bodyForce : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {surfaceTraction : ℝ → Fin (m + 1) → Bool → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin (m + 1))}
    {u η : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (huAdm : ∀ t ∈ Set.Icc t1 t2,
      IsAdmissibleNonlocalDisp K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) (u t))
    (hηAdm : ∀ t ∈ Set.Icc t1 t2,
      IsAdmissibleNonlocalDisp K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) (η t))
    (huDiffT : ∀ t ∈ Set.Icc t1 t2, ∀ x, DifferentiableAt ℝ (fun τ ↦ u τ x) t)
    (hηDiffT : ∀ t ∈ Set.Icc t1 t2, ∀ x, DifferentiableAt ℝ (fun τ ↦ η τ x) t)
    (hUuu : ContinuousOn (fun t ↦ nonlocalTotalEnergy C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (boxDomain a b) (u t))
      (Set.Icc t1 t2))
    (hUηη : ContinuousOn (fun t ↦ nonlocalTotalEnergy C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (boxDomain a b) (η t))
      (Set.Icc t1 t2))
    (hUu_int : ∀ t ∈ Set.Icc t1 t2, IntegrableOn (nonlocalEnergyDensity C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (boxDomain a b))
    (hUη_int : ∀ t ∈ Set.Icc t1 t2, IntegrableOn (nonlocalEnergyDensity C K
      (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (η t)) (boxDomain a b))
    (hVu : ContinuousOn (fun t ↦ boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t))
      (Set.Icc t1 t2))
    (hVη : ContinuousOn (fun t ↦ boxExternalWork a b (bodyForce t) (surfaceTraction t) (η t))
      (Set.Icc t1 t2))
    (hbfCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ bodyForce p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (htracCont : ∀ j upper, ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ surfaceTraction p.1 j upper p.2)
      (Set.Icc t1 t2 ×ˢ faceBoxDomain a b j))
    (huCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hηCont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ η p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hu1Cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ timeDeriv u p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hu2Cont : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ timeDeriv (timeDeriv u) p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hu2Diff : ∀ x ∈ boxDomain a b, ∀ t ∈ Set.uIcc t1 t2,
      HasDerivAt (fun τ ↦ timeDeriv u τ x) (timeDeriv (timeDeriv u) t x) t)
    (hη1Cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ timeDeriv η p.1 p.2)
      (Set.Icc t1 t2 ×ˢ boxDomain a b))
    (hη1Diff : ∀ x ∈ boxDomain a b, ∀ t ∈ Set.uIcc t1 t2,
      HasDerivAt (fun τ ↦ η τ x) (timeDeriv η t x) t)
    (hη_t1 : ∀ x ∈ boxDomain a b, η t1 x = 0) (hη_t2 : ∀ x ∈ boxDomain a b, η t2 x = 0)
    (hσCont : ∀ t ∈ Set.Icc t1 t2, ContinuousOn
      (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))
      (boxDomain a b))
    (hηSmoothX : ∀ t ∈ Set.Icc t1 t2, ContDiff ℝ 1 (η t))
    (hηDerivOut : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1))
      (x : EuclideanSpace ℝ (Fin (m + 1))),
      x j ∉ Set.Ioo (a j) (b j) → coordDeriv j (fun y ↦ η t y i) x = 0)
    (hAdjCont : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)),
      ContinuousOn (adjointNonlocalIntOp K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j
        (fun y ↦ zeroOutsideBox a b
          (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j))
        (boxDomain a b))
    (hAdjDerivRight : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)) (w : EuclideanSpace ℝ (Fin m)),
      w ∈ faceBoxDomain a b j →
        ∃ I' : ℝ → ℝ,
          (∀ s ∈ Set.Ioo (a j) (b j), HasDerivWithinAt (adjointNonlocalIntOp1D
            (fun s₁ s₂ ↦ K (insertCoord j w s₁) (insertCoord j w s₂))
            (ℓMinus j) (ℓPlus j) (fun s₁ ↦ cMinus j (insertCoord j w s₁))
            (fun s₁ ↦ cPlus j (insertCoord j w s₁))
            (fun s₁ ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
              (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) (insertCoord j w s₁) i j))
            (I' s) (Set.Ioi s) s) ∧
          IntervalIntegrable I' volume (a j) (b j) ∧
          (I' =ᵐ[volume.restrict (Set.Ioo (a j) (b j))] fun s ↦
            adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j
              (fun y ↦ zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j) (insertCoord j w s)))
    (hPartDerivInt : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)),
      IntegrableOn (adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j
        (fun y ↦ zeroOutsideBox a b
          (nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)) y i j))
        (boxDomain a b))
    (hStressVarCont : ContinuousOn (fun t ↦ ∫ x in boxDomain a b,
      ⟪nonlocalStress C K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (u t) x,
        nonlocalStrain K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus (η t) x⟫_ℝ)
      (Set.Icc t1 t2)) :
    HasDerivAt
      (fun ε : ℝ ↦ boxHamiltonAction t1 t2 a b C K
        (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus ρ bodyForce surfaceTraction
        (fun t x ↦ u t x + ε • η t x))
      (∫ t in t1..t2,
        ((∫ x in boxDomain a b,
            ⟪ρ x • timeDeriv (timeDeriv u) t x -
              adjointNonlocalDiv K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j) cMinus cPlus
                (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                  (fun j _ ↦ ℓPlus j) cMinus cPlus (u t))) x -
              bodyForce t x, η t x⟫_ℝ) +
          ∑ j : Fin (m + 1),
            ((∫ w in faceBoxDomain a b j,
                ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                  cMinus cPlus (outwardFaceNormal j true)
                  (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                    (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
                  (faceParam a b j true w) - surfaceTraction t j true w,
                  η t (faceParam a b j true w)⟫_ℝ) +
              (∫ w in faceBoxDomain a b j,
                ⟪adjointNonlocalNormalTraction K (fun j _ ↦ ℓMinus j) (fun j _ ↦ ℓPlus j)
                  cMinus cPlus (outwardFaceNormal j false)
                  (zeroOutsideBox a b (nonlocalStress C K (fun j _ ↦ ℓMinus j)
                    (fun j _ ↦ ℓPlus j) cMinus cPlus (u t)))
                  (faceParam a b j false w) - surfaceTraction t j false w,
                  η t (faceParam a b j false w)⟫_ℝ))))
      0 := by
  have hcompBox := isCompact_boxDomain a b
  have hcompFace := isCompact_faceBoxDomain a b
  let lM : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun j _ ↦ ℓMinus j
  let lP : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun j _ ↦ ℓPlus j
  let A0 : ℝ := boxHamiltonAction t1 t2 a b C K lM lP cMinus cPlus ρ bodyForce surfaceTraction u
  let L_strain : ℝ → ℝ := fun t ↦ ∫ x in boxDomain a b,
    ⟪nonlocalStress C K lM lP cMinus cPlus (u t) x,
      nonlocalStrain K lM lP cMinus cPlus (η t) x⟫_ℝ
  let L_work : ℝ → ℝ := fun t ↦ boxExternalWork a b (bodyForce t) (surfaceTraction t) (η t)
  let L_kin : ℝ → ℝ := fun t ↦ ∫ x in boxDomain a b, ρ x * ⟪timeDeriv u t x, timeDeriv η t x⟫_ℝ
  let Q2 : ℝ → ℝ := fun t ↦
    nonlocalTotalEnergy C K lM lP cMinus cPlus (boxDomain a b) (η t) -
      nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv η t)
  let B1 : ℝ := ∫ t in t1..t2, (L_strain t - L_work t - L_kin t)
  let C2 : ℝ := ∫ t in t1..t2, Q2 t
  have hT_cont : ∀ v : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)),
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ v p.1 p.2)
        (Set.Icc t1 t2 ×ˢ boxDomain a b) →
      ContinuousOn (fun t ↦ ∫ x in boxDomain a b, ρ x * ⟪v t x, v t x⟫_ℝ) (Set.Icc t1 t2) :=
    fun v hv ↦ continuousOn_setIntegral_of_isCompact_box hcompBox ht12
      ((hρ.comp continuousOn_snd fun _ (hp : _ ∈ Set.Icc t1 t2 ×ˢ boxDomain a b) ↦ hp.2).mul
        (hv.inner hv))
  have hL_kin_cont : ContinuousOn L_kin (Set.Icc t1 t2) :=
    continuousOn_setIntegral_of_isCompact_box hcompBox ht12
      ((hρ.comp continuousOn_snd fun _ (hp : _ ∈ Set.Icc t1 t2 ×ˢ boxDomain a b) ↦ hp.2).mul
        (hu1Cont.inner hη1Cont))
  have hKu_cont : ContinuousOn (fun t ↦ nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv u t))
      (Set.Icc t1 t2) := by
    simp only [nonlocalKineticEnergy_def]
    exact continuousOn_const.mul (hT_cont _ hu1Cont)
  have hKη_cont : ContinuousOn (fun t ↦ nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv η t))
      (Set.Icc t1 t2) := by
    simp only [nonlocalKineticEnergy_def]
    exact continuousOn_const.mul (hT_cont _ hη1Cont)
  have hQ2_cont : ContinuousOn Q2 (Set.Icc t1 t2) := hUηη.sub hKη_cont
  have hA0_cont : ContinuousOn (fun t ↦
      nonlocalTotalEnergy C K lM lP cMinus cPlus (boxDomain a b) (u t) -
        boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t) -
        nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv u t)) (Set.Icc t1 t2) :=
    (hUuu.sub hVu).sub hKu_cont
  have hL_cont : ContinuousOn (fun t ↦ L_strain t - L_work t - L_kin t) (Set.Icc t1 t2) :=
    (hStressVarCont.sub hVη).sub hL_kin_cont
  have hbf_x : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (bodyForce t) (boxDomain a b) := fun t ht ↦
    hbfCont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ Set.mk_mem_prod ht hx
  have hu_x : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (u t) (boxDomain a b) := fun t ht ↦
    huCont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ Set.mk_mem_prod ht hx
  have hη_x : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (η t) (boxDomain a b) := fun t ht ↦
    hηCont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ Set.mk_mem_prod ht hx
  have hu1_x : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (timeDeriv u t) (boxDomain a b) := fun t ht ↦
    hu1Cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ Set.mk_mem_prod ht hx
  have hu2_x : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (timeDeriv (timeDeriv u) t) (boxDomain a b) :=
    fun t ht ↦ hu2Cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ Set.mk_mem_prod ht hx
  have hη1_x : ∀ t ∈ Set.Icc t1 t2, ContinuousOn (timeDeriv η t) (boxDomain a b) := fun t ht ↦
    hη1Cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx ↦ Set.mk_mem_prod ht hx
  have hStrainCont : ∀ t ∈ Set.Icc t1 t2, ∀ (i j : Fin (m + 1)),
      ContinuousOn (nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
        (cMinus j) (cPlus j) j (fun y ↦ η t y i)) (boxDomain a b) := fun t ht i j ↦
    (continuous_nonlocalPartDeriv hK (hcM j) (hcP j) j
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hηSmoothX t ht))).continuousOn
  have hpoly : ∀ ε : ℝ, boxHamiltonAction t1 t2 a b C K lM lP cMinus cPlus ρ bodyForce
      surfaceTraction (fun t x ↦ u t x + ε • η t x) = A0 + ε * B1 + ε ^ 2 * C2 := fun ε ↦ by
    have hpt : ∀ t ∈ Set.uIcc t1 t2,
        (nonlocalTotalEnergy C K lM lP cMinus cPlus (boxDomain a b) (fun x ↦ u t x + ε • η t x) -
          boxExternalWork a b (bodyForce t) (surfaceTraction t) (fun x ↦ u t x + ε • η t x) -
          nonlocalKineticEnergy (boxDomain a b) ρ
            (timeDeriv (fun τ x ↦ u τ x + ε • η τ x) t)) =
        (nonlocalTotalEnergy C K lM lP cMinus cPlus (boxDomain a b) (u t) -
          boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t) -
          nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv u t)) +
          ε * (L_strain t - L_work t - L_kin t) + ε ^ 2 * Q2 t := fun t ht ↦ by
      rw [Set.uIcc_of_le ht12] at ht
      have hstrainη : ContinuousOn (nonlocalStrain K lM lP cMinus cPlus (η t)) (boxDomain a b) := by
        refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
        have hsum : (fun x ↦ nonlocalStrain K lM lP cMinus cPlus (η t) x i j) = fun x ↦
            (1 / 2 : ℝ) * (nonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
                (cMinus j) (cPlus j) j (fun y ↦ η t y i) x +
              nonlocalPartDeriv K (fun _ ↦ ℓMinus i) (fun _ ↦ ℓPlus i)
                (cMinus i) (cPlus i) i (fun y ↦ η t y j) x) :=
          funext fun x ↦ nonlocalStrain_apply K lM lP cMinus cPlus (η t) x i j
        rw [hsum]
        exact continuousOn_const.mul ((hStrainCont t ht i j).add (hStrainCont t ht j i))
      have hint_uη : IntegrableOn (fun x ↦
          ⟪nonlocalStress C K lM lP cMinus cPlus (u t) x,
            nonlocalStrain K lM lP cMinus cPlus (η t) x⟫_ℝ) (boxDomain a b) :=
        ((hσCont t ht).inner hstrainη).integrableOn_compact hcompBox
      have hE := nonlocalTotalEnergy_add_smul hC (huAdm t ht) (hηAdm t ht) (hUu_int t ht)
        hint_uη (hUη_int t ht) ε
      have hint_bu : IntegrableOn (fun x ↦ ⟪bodyForce t x, u t x⟫_ℝ) (boxDomain a b) :=
        ((hbf_x t ht).inner (hu_x t ht)).integrableOn_compact hcompBox
      have hint_bη : IntegrableOn (fun x ↦ ⟪bodyForce t x, η t x⟫_ℝ) (boxDomain a b) :=
        ((hbf_x t ht).inner (hη_x t ht)).integrableOn_compact hcompBox
      have hint_tu : ∀ j upper, IntegrableOn
          (fun w ↦ ⟪surfaceTraction t j upper w, u t (faceParam a b j upper w)⟫_ℝ)
          (faceBoxDomain a b j) := fun j upper ↦
        (((htracCont j upper).comp (continuous_const.prodMk continuous_id).continuousOn
            fun w hw ↦ Set.mk_mem_prod ht hw).inner
          ((hu_x t ht).comp (continuous_faceParam a b j upper).continuousOn
            fun _ hw ↦ faceParam_mem_boxDomain hab j upper hw)).integrableOn_compact
          (hcompFace j)
      have hint_tη : ∀ j upper, IntegrableOn
          (fun w ↦ ⟪surfaceTraction t j upper w, η t (faceParam a b j upper w)⟫_ℝ)
          (faceBoxDomain a b j) := fun j upper ↦
        (((htracCont j upper).comp (continuous_const.prodMk continuous_id).continuousOn
            fun w hw ↦ Set.mk_mem_prod ht hw).inner
          ((hη_x t ht).comp (continuous_faceParam a b j upper).continuousOn
            fun _ hw ↦ faceParam_mem_boxDomain hab j upper hw)).integrableOn_compact
          (hcompFace j)
      have hV := boxExternalWork_add_smul hint_bu hint_bη hint_tu hint_tη ε
      have hint_kuu : IntegrableOn
          (fun x ↦ ρ x * ⟪timeDeriv u t x, timeDeriv u t x⟫_ℝ) (boxDomain a b) :=
        (hρ.mul ((hu1_x t ht).inner (hu1_x t ht))).integrableOn_compact hcompBox
      have hint_kuη : IntegrableOn
          (fun x ↦ ρ x * ⟪timeDeriv u t x, timeDeriv η t x⟫_ℝ) (boxDomain a b) :=
        (hρ.mul ((hu1_x t ht).inner (hη1_x t ht))).integrableOn_compact hcompBox
      have hint_kηη : IntegrableOn
          (fun x ↦ ρ x * ⟪timeDeriv η t x, timeDeriv η t x⟫_ℝ) (boxDomain a b) :=
        (hρ.mul ((hη1_x t ht).inner (hη1_x t ht))).integrableOn_compact hcompBox
      have hK_exp := nonlocalKineticEnergy_add_smul (huDiffT t ht) (hηDiffT t ht)
        hint_kuu hint_kuη hint_kηη ε
      rw [hE, hV, hK_exp]
      dsimp only [L_strain, L_work, L_kin, Q2]
      ring
    rw [boxHamiltonAction_def, intervalIntegral.integral_congr hpt]
    have hI0 : IntervalIntegrable _ MeasureTheory.volume t1 t2 :=
      hA0_cont.intervalIntegrable_of_Icc ht12
    have hI1 : IntervalIntegrable _ MeasureTheory.volume t1 t2 :=
      (hL_cont.const_mul ε).intervalIntegrable_of_Icc ht12
    have hI2 : IntervalIntegrable _ MeasureTheory.volume t1 t2 :=
      (hQ2_cont.const_mul (ε ^ 2)).intervalIntegrable_of_Icc ht12
    have hI01 : IntervalIntegrable (fun t ↦
        (nonlocalTotalEnergy C K lM lP cMinus cPlus (boxDomain a b) (u t) -
          boxExternalWork a b (bodyForce t) (surfaceTraction t) (u t) -
          nonlocalKineticEnergy (boxDomain a b) ρ (timeDeriv u t)) +
        ε * (L_strain t - L_work t - L_kin t)) volume t1 t2 := hI0.add hI1
    rw [intervalIntegral.integral_add hI01 hI2, intervalIntegral.integral_add hI0 hI1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    dsimp only [A0, B1, C2]
    rw [boxHamiltonAction_def]
  have hderivPoly : HasDerivAt (fun ε : ℝ ↦ A0 + ε * B1 + ε ^ 2 * C2) B1 0 := by
    have hd : HasDerivAt (fun ε : ℝ ↦ A0 + ε * B1 + ε ^ 2 * C2)
        (0 + 1 * B1 + 2 * (0 : ℝ) ^ 1 * C2) 0 :=
      ((hasDerivAt_const 0 A0).add ((hasDerivAt_id' (0 : ℝ)).mul_const B1)).add
        ((hasDerivAt_pow 2 (0 : ℝ)).mul_const C2)
    exact hd.congr_deriv (by ring)
  have hderivAct : HasDerivAt
      (fun ε : ℝ ↦ boxHamiltonAction t1 t2 a b C K lM lP cMinus cPlus ρ bodyForce surfaceTraction
        (fun t x ↦ u t x + ε • η t x)) B1 0 := by
    rw [show (fun ε : ℝ ↦ boxHamiltonAction t1 t2 a b C K lM lP cMinus cPlus ρ bodyForce
          surfaceTraction (fun t x ↦ u t x + ε • η t x)) =
        fun ε : ℝ ↦ A0 + ε * B1 + ε ^ 2 * C2 from funext hpoly]
    exact hderivPoly
  have hkin_ibp : (∫ t in t1..t2, L_kin t) =
      -(∫ t in t1..t2, ∫ x in boxDomain a b, ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ) :=
    kinetic_variation_time_ibp hcompBox ht12 hρ hu1Cont hu2Cont hu2Diff hηCont hη1Cont hη1Diff
      hη_t1 hη_t2
  have hB1_eq : B1 = ∫ t in t1..t2,
      ((∫ x in boxDomain a b,
          ⟪ρ x • timeDeriv (timeDeriv u) t x -
            adjointNonlocalDiv K lM lP cMinus cPlus
              (zeroOutsideBox a b (nonlocalStress C K lM lP cMinus cPlus (u t))) x -
            bodyForce t x, η t x⟫_ℝ) +
        ∑ j : Fin (m + 1),
          ((∫ w in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus (outwardFaceNormal j true)
                (zeroOutsideBox a b (nonlocalStress C K lM lP cMinus cPlus (u t)))
                (faceParam a b j true w) - surfaceTraction t j true w,
                η t (faceParam a b j true w)⟫_ℝ) +
            (∫ w in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus (outwardFaceNormal j false)
                (zeroOutsideBox a b (nonlocalStress C K lM lP cMinus cPlus (u t)))
                (faceParam a b j false w) - surfaceTraction t j false w,
                η t (faceParam a b j false w)⟫_ℝ))) := by
    have hsplit_t : B1 = (∫ t in t1..t2, (L_strain t - L_work t)) - (∫ t in t1..t2, L_kin t) :=
      intervalIntegral.integral_sub ((hStressVarCont.sub hVη).intervalIntegrable_of_Icc ht12)
        (hL_kin_cont.intervalIntegrable_of_Icc ht12)
    have hacc_cont : ContinuousOn
        (fun t ↦ ∫ x in boxDomain a b, ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ)
        (Set.Icc t1 t2) :=
      continuousOn_setIntegral_of_isCompact_box hcompBox ht12
        (((hρ.comp continuousOn_snd
          fun _ (hp : _ ∈ Set.Icc t1 t2 ×ˢ boxDomain a b) ↦ hp.2).smul hu2Cont).inner hηCont)
    have hcombine_t :
        (∫ t in t1..t2, (L_strain t - L_work t)) - (∫ t in t1..t2, L_kin t) =
        ∫ t in t1..t2, ((L_strain t - L_work t) +
          ∫ x in boxDomain a b, ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ) := by
      rw [hkin_ibp, sub_neg_eq_add]
      exact (intervalIntegral.integral_add
        ((hStressVarCont.sub hVη).intervalIntegrable_of_Icc ht12)
        (hacc_cont.intervalIntegrable_of_Icc ht12)).symm
    rw [hsplit_t, hcombine_t]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le ht12] at ht
    let σt := zeroOutsideBox a b (nonlocalStress C K lM lP cMinus cPlus (u t))
    have hσSymm : ∀ x, (σt x).IsSymm := fun x ↦ by
      by_cases hx : x ∈ boxDomain a b
      · simpa only [σt, zeroOutsideBox_eq_of_mem _ hx] using
          isSymm_nonlocalStress (isHookeTensor_iff.mp hC).1 (u t) x
      · simp only [σt, zeroOutsideBox_eq_zero_of_notMem _ hx]; exact Matrix.isSymm_zero
    have hσCont_t : ContinuousOn σt (boxDomain a b) :=
      (hσCont t ht).congr fun x hx ↦ zeroOutsideBox_eq_of_mem _ hx
    have hσOut_t : ∀ x ∉ boxDomain a b, σt x = 0 := fun x hx ↦
      zeroOutsideBox_eq_zero_of_notMem _ hx
    have hLstrain_eq : L_strain t =
        ∫ x in boxDomain a b, ⟪σt x, nonlocalStrain K lM lP cMinus cPlus (η t) x⟫_ℝ :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_boxDomain a b) fun x hx ↦ by
        simp only [σt, zeroOutsideBox_eq_of_mem _ hx]
    have hibp_x := box_inner_stress_nonlocalStrain_eq_ibp_of_hasDerivRight hab hℓM hℓP hK hcM hcP
      hσSymm hσCont_t hσOut_t (hηSmoothX t ht) (hηDerivOut t ht) (hAdjCont t ht)
      (hAdjDerivRight t ht) (hPartDerivInt t ht)
    rw [boxBoundaryFluxInner_def] at hibp_x
    have hint_div : IntegrableOn (fun x ↦
        ⟪adjointNonlocalDiv K lM lP cMinus cPlus σt x, η t x⟫_ℝ) (boxDomain a b) := by
      have hpt : ∀ x, ⟪adjointNonlocalDiv K lM lP cMinus cPlus σt x, η t x⟫_ℝ =
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            η t x i * adjointNonlocalPartDeriv K (fun _ ↦ ℓMinus j) (fun _ ↦ ℓPlus j)
              (cMinus j) (cPlus j) j (fun y ↦ σt y i j) x := fun x ↦ by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [adjointNonlocalDiv_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      simp_rw [hpt]
      refine integrableOn_finset_sum_bc Finset.univ fun i _ ↦
        integrableOn_finset_sum_bc Finset.univ fun j _ ↦ ?_
      exact (hPartDerivInt t ht i j).continuousOn_mul
        ((PiLp.continuous_apply 2 _ i).comp_continuousOn (hη_x t ht)) hcompBox
    have hint_bf : IntegrableOn (fun x ↦ ⟪bodyForce t x, η t x⟫_ℝ) (boxDomain a b) :=
      ((hbf_x t ht).inner (hη_x t ht)).integrableOn_compact hcompBox
    have hint_acc : IntegrableOn (fun x ↦
        ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ) (boxDomain a b) :=
      ((hρ.smul (hu2_x t ht)).inner (hη_x t ht)).integrableOn_compact hcompBox
    have hbulk : -(∫ x in boxDomain a b,
          ⟪adjointNonlocalDiv K lM lP cMinus cPlus σt x, η t x⟫_ℝ) -
        (∫ x in boxDomain a b, ⟪bodyForce t x, η t x⟫_ℝ) +
        (∫ x in boxDomain a b, ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ) =
        ∫ x in boxDomain a b,
          ⟪ρ x • timeDeriv (timeDeriv u) t x -
            adjointNonlocalDiv K lM lP cMinus cPlus σt x -
            bodyForce t x, η t x⟫_ℝ := by
      have hpt : (fun x ↦
          ⟪ρ x • timeDeriv (timeDeriv u) t x -
            adjointNonlocalDiv K lM lP cMinus cPlus σt x -
            bodyForce t x, η t x⟫_ℝ) =
          fun x ↦ ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ -
            ⟪adjointNonlocalDiv K lM lP cMinus cPlus σt x, η t x⟫_ℝ -
            ⟪bodyForce t x, η t x⟫_ℝ := funext fun x ↦ by
        simp only [inner_sub_left]
      have hint_sub : IntegrableOn (fun x ↦
          ⟪ρ x • timeDeriv (timeDeriv u) t x, η t x⟫_ℝ -
            ⟪adjointNonlocalDiv K lM lP cMinus cPlus σt x, η t x⟫_ℝ) (boxDomain a b) :=
        hint_acc.sub hint_div
      rw [hpt, MeasureTheory.integral_sub hint_sub hint_bf,
        MeasureTheory.integral_sub hint_acc hint_div]
      ring
    have htrac_cont : ∀ j upper, ContinuousOn
        (fun w ↦ adjointNonlocalNormalTraction K lM lP cMinus cPlus
          (outwardFaceNormal j upper) σt (faceParam a b j upper w)) (faceBoxDomain a b j) :=
      fun j upper ↦ by
        refine (PiLp.continuous_toLp 2 _).continuousOn.comp (continuousOn_pi.mpr fun i ↦ ?_)
          fun _ _ ↦ Set.mem_univ _
        have hsum : (fun w ↦ adjointNonlocalNormalTraction K lM lP cMinus cPlus
            (outwardFaceNormal j upper) σt (faceParam a b j upper w) i) =
            fun w ↦ ∑ k : Fin (m + 1),
              outwardFaceNormal j upper k * adjointNonlocalIntOp K (fun _ ↦ ℓMinus k)
                (fun _ ↦ ℓPlus k) (cMinus k) (cPlus k) k (fun y ↦ σt y i k)
                (faceParam a b j upper w) := funext fun w ↦
          adjointNonlocalNormalTraction_apply K lM lP cMinus cPlus
            (outwardFaceNormal j upper) σt (faceParam a b j upper w) i
        rw [hsum]
        refine continuousOn_finset_sum_bc Finset.univ fun k _ ↦ continuousOn_const.mul ?_
        exact (hAdjCont t ht i k).comp (continuous_faceParam a b j upper).continuousOn
          fun w hw ↦ faceParam_mem_boxDomain hab j upper hw
    have hint_trac : ∀ j upper, IntegrableOn (fun w ↦
        ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
          (outwardFaceNormal j upper) σt (faceParam a b j upper w),
          η t (faceParam a b j upper w)⟫_ℝ) (faceBoxDomain a b j) := fun j upper ↦
      ((htrac_cont j upper).inner ((hη_x t ht).comp (continuous_faceParam a b j upper).continuousOn
        fun _ hw ↦ faceParam_mem_boxDomain hab j upper hw)).integrableOn_compact (hcompFace j)
    have hint_surf : ∀ j upper, IntegrableOn (fun w ↦
        ⟪surfaceTraction t j upper w, η t (faceParam a b j upper w)⟫_ℝ)
        (faceBoxDomain a b j) := fun j upper ↦
      (((htracCont j upper).comp (continuous_const.prodMk continuous_id).continuousOn
          fun w hw ↦ Set.mk_mem_prod ht hw).inner
        ((hη_x t ht).comp (continuous_faceParam a b j upper).continuousOn
          fun _ hw ↦ faceParam_mem_boxDomain hab j upper hw)).integrableOn_compact (hcompFace j)
    have hface_sub : ∀ j upper,
        (∫ w in faceBoxDomain a b j,
          ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
            (outwardFaceNormal j upper) σt (faceParam a b j upper w),
            η t (faceParam a b j upper w)⟫_ℝ) -
        (∫ w in faceBoxDomain a b j,
          ⟪surfaceTraction t j upper w, η t (faceParam a b j upper w)⟫_ℝ) =
        ∫ w in faceBoxDomain a b j,
          ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
            (outwardFaceNormal j upper) σt (faceParam a b j upper w) -
            surfaceTraction t j upper w,
            η t (faceParam a b j upper w)⟫_ℝ := fun j upper ↦ by
      simp_rw [inner_sub_left]
      exact (MeasureTheory.integral_sub (hint_trac j upper) (hint_surf j upper)).symm
    have hbdry :
        (∑ j : Fin (m + 1),
          ((∫ w in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
                (outwardFaceNormal j true) σt (faceParam a b j true w),
                η t (faceParam a b j true w)⟫_ℝ) +
            (∫ w in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
                (outwardFaceNormal j false) σt (faceParam a b j false w),
                η t (faceParam a b j false w)⟫_ℝ))) -
        (∑ j : Fin (m + 1),
          ((∫ w in faceBoxDomain a b j,
              ⟪surfaceTraction t j true w, η t (faceParam a b j true w)⟫_ℝ) +
            (∫ w in faceBoxDomain a b j,
              ⟪surfaceTraction t j false w, η t (faceParam a b j false w)⟫_ℝ))) =
        ∑ j : Fin (m + 1),
          ((∫ w in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
                (outwardFaceNormal j true) σt (faceParam a b j true w) -
                surfaceTraction t j true w,
                η t (faceParam a b j true w)⟫_ℝ) +
            (∫ w in faceBoxDomain a b j,
              ⟪adjointNonlocalNormalTraction K lM lP cMinus cPlus
                (outwardFaceNormal j false) σt (faceParam a b j false w) -
                surfaceTraction t j false w,
                η t (faceParam a b j false w)⟫_ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hface_sub j true, ← hface_sub j false]
      ring
    rw [hLstrain_eq, hibp_x]
    dsimp only [L_work]
    rw [boxExternalWork_def]
    linarith [hbulk, hbdry]
  exact hderivAct.congr_deriv hB1_eq

end PiecewiseAdjointIBP

end Papers.arxiv_2104_05818
