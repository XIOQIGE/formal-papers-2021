module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Alexander Zuyev, "Asymptotic
   Stabilization of a Flexible Beam with an Attached Mass", arXiv:2105.08439,
   https://arxiv.org/abs/2105.08439, DOI: https://doi.org/10.1007/s11253-022-02012-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08439.Defs
public import Papers.arxiv_2105_08439.Operators
public import Papers.arxiv_2105_08439.Poincare
public import Papers.arxiv_2105_08439.Sobolev4

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Iterated Interval Primitives and Endpoint Moment Identities

This module defines the four-fold left and right interval primitives `prim1Left`–`prim4Left` and
`prim1Right`–`prim4Right` for `L²(a, b)` source terms, lifts them into `W^{4,2}(a, b)` as
`prim4Wkp4Left` and `prim4Wkp4Right`, and establishes the endpoint moment identities used to solve
the fourth-order boundary value problem in Lemma 1 (`arXiv:2105.08439`, Section 3).

## Main declarations

* `Papers.arxiv_2105_08439.prim1Left`, `Papers.arxiv_2105_08439.prim2Left`,
  `Papers.arxiv_2105_08439.prim3Left`, `Papers.arxiv_2105_08439.prim4Left`,
  `Papers.arxiv_2105_08439.prim1Right`, `Papers.arxiv_2105_08439.prim2Right`,
  `Papers.arxiv_2105_08439.prim3Right`, `Papers.arxiv_2105_08439.prim4Right`: four-fold
  iterated interval primitives and endpoint moment identities.
* `Papers.arxiv_2105_08439.prim4Wkp4Left`, `Papers.arxiv_2105_08439.prim4Wkp4Right`: lifts
  of four-fold primitives into `W^{4,2}(a, b)`.

## Source correspondence

* `Asymptotic.tex`:
  * Lemma 1 (``, `lines 253–288`): `prim4Wkp4Left`, `prim4Wkp4Right`,
    `prim4Left_end_b`, `prim4Right_end_a`.

## Formalization Notes

None.
-/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2105_08439

open TauCeti

public section

/-! ### Section 1: Iterated primitives on `(a, b)` and `W^{4,2}` lifts -/

section IteratedPrimitives

variable (a b : ℝ) (g : Lp ℝ 2 (volume.restrict (Ioo a b)))

/-- First left primitive `∫_a^x g(s) ds`. -/
def prim1Left (x : ℝ) : ℝ := ∫ s in a..x, (g : ℝ → ℝ) s
/-- Second left primitive `∫_a^x prim1Left(s) ds`. -/
def prim2Left (x : ℝ) : ℝ := ∫ s in a..x, prim1Left a b g s
/-- Third left primitive `∫_a^x prim2Left(s) ds`. -/
def prim3Left (x : ℝ) : ℝ := ∫ s in a..x, prim2Left a b g s
/-- Fourth left primitive `∫_a^x prim3Left(s) ds`. -/
def prim4Left (x : ℝ) : ℝ := ∫ s in a..x, prim3Left a b g s

/-- First right primitive `∫_b^x g(s) ds`. -/
def prim1Right (x : ℝ) : ℝ := ∫ s in b..x, (g : ℝ → ℝ) s
/-- Second right primitive `∫_b^x prim1Right(s) ds`. -/
def prim2Right (x : ℝ) : ℝ := ∫ s in b..x, prim1Right a b g s
/-- Third right primitive `∫_b^x prim2Right(s) ds`. -/
def prim3Right (x : ℝ) : ℝ := ∫ s in b..x, prim2Right a b g s
/-- Fourth right primitive `∫_b^x prim3Right(s) ds`. -/
def prim4Right (x : ℝ) : ℝ := ∫ s in b..x, prim3Right a b g s

theorem prim1Left_def (x : ℝ) : prim1Left a b g x = ∫ s in a..x, (g : ℝ → ℝ) s := (rfl)
theorem prim2Left_def (x : ℝ) : prim2Left a b g x = ∫ s in a..x, prim1Left a b g s := (rfl)
theorem prim3Left_def (x : ℝ) : prim3Left a b g x = ∫ s in a..x, prim2Left a b g s := (rfl)
theorem prim4Left_def (x : ℝ) : prim4Left a b g x = ∫ s in a..x, prim3Left a b g s := (rfl)

theorem prim1Right_def (x : ℝ) : prim1Right a b g x = ∫ s in b..x, (g : ℝ → ℝ) s := (rfl)
theorem prim2Right_def (x : ℝ) : prim2Right a b g x = ∫ s in b..x, prim1Right a b g s := (rfl)
theorem prim3Right_def (x : ℝ) : prim3Right a b g x = ∫ s in b..x, prim2Right a b g s := (rfl)
theorem prim4Right_def (x : ℝ) : prim4Right a b g x = ∫ s in b..x, prim3Right a b g s := (rfl)

@[simp] theorem prim1Left_left : prim1Left a b g a = 0 := integral_same
@[simp] theorem prim2Left_left : prim2Left a b g a = 0 := integral_same
@[simp] theorem prim3Left_left : prim3Left a b g a = 0 := integral_same
@[simp] theorem prim4Left_left : prim4Left a b g a = 0 := integral_same

@[simp] theorem prim1Right_right : prim1Right a b g b = 0 := integral_same
@[simp] theorem prim2Right_right : prim2Right a b g b = 0 := integral_same
@[simp] theorem prim3Right_right : prim3Right a b g b = 0 := integral_same
@[simp] theorem prim4Right_right : prim4Right a b g b = 0 := integral_same

private lemma integrableOn_lp_Ioo : IntegrableOn (g : ℝ → ℝ) (Ioo a b) volume :=
  (Lp.memLp g).integrable (by norm_num)

theorem continuousOn_prim1Left (hab : a ≤ b) : ContinuousOn (prim1Left a b g) (Icc a b) :=
  TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    (integrableOn_lp_Ioo a b g) (left_mem_Icc.2 hab)

theorem continuousOn_prim2Left (hab : a ≤ b) : ContinuousOn (prim2Left a b g) (Icc a b) :=
  TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    ((continuousOn_prim1Left a b g hab).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (left_mem_Icc.2 hab)

theorem continuousOn_prim3Left (hab : a ≤ b) : ContinuousOn (prim3Left a b g) (Icc a b) :=
  TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    ((continuousOn_prim2Left a b g hab).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (left_mem_Icc.2 hab)

theorem continuousOn_prim4Left (hab : a ≤ b) : ContinuousOn (prim4Left a b g) (Icc a b) :=
  TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    ((continuousOn_prim3Left a b g hab).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (left_mem_Icc.2 hab)

theorem continuousOn_prim1Right (hab : a ≤ b) : ContinuousOn (prim1Right a b g) (Icc a b) :=
  TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    (integrableOn_lp_Ioo a b g) (right_mem_Icc.2 hab)

theorem continuousOn_prim2Right (hab : a ≤ b) : ContinuousOn (prim2Right a b g) (Icc a b) :=
  TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    ((continuousOn_prim1Right a b g hab).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (right_mem_Icc.2 hab)

theorem continuousOn_prim3Right (hab : a ≤ b) : ContinuousOn (prim3Right a b g) (Icc a b) :=
  TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    ((continuousOn_prim2Right a b g hab).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (right_mem_Icc.2 hab)

theorem continuousOn_prim4Right (hab : a ≤ b) : ContinuousOn (prim4Right a b g) (Icc a b) :=
  TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    ((continuousOn_prim3Right a b g hab).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
    (right_mem_Icc.2 hab)

private lemma intervalIntegrable_lp (hab : a ≤ b) : IntervalIntegrable (g : ℝ → ℝ) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (integrableOn_lp_Ioo a b g)

theorem prim4Left_add (hab : a ≤ b) (g₁ g₂ : Lp ℝ 2 (volume.restrict (Ioo a b)))
    {x : ℝ} (hx : x ∈ Icc a b) :
    prim4Left a b (g₁ + g₂) x = prim4Left a b g₁ x + prim4Left a b g₂ x := by
  have h1 : ∀ t ∈ Icc a b, prim1Left a b (g₁ + g₂) t = prim1Left a b g₁ t + prim1Left a b g₂ t :=
    fun t ht ↦ by
      dsimp only [prim1Left]
      rw [← intervalIntegral.integral_add
        ((intervalIntegrable_lp a b g₁ hab).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
        ((intervalIntegrable_lp a b g₂ hab).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))]
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 (Lp.coeFn_add g₁ g₂)
      filter_upwards [hae, volume.ae_ne t] with s hs hnet hmem
      rw [uIoc_of_le ht.1] at hmem
      exact hs ⟨hmem.1, (lt_of_le_of_ne hmem.2 hnet).trans_le ht.2⟩
  have h2 : ∀ t ∈ Icc a b, prim2Left a b (g₁ + g₂) t = prim2Left a b g₁ t + prim2Left a b g₂ t :=
    fun t ht ↦ by
      dsimp only [prim2Left]
      have hc : ∫ s in a..t, prim1Left a b (g₁ + g₂) s =
          ∫ s in a..t, (prim1Left a b g₁ s + prim1Left a b g₂ s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs; exact h1 s ⟨hs.1, hs.2.trans ht.2⟩
      rw [hc, intervalIntegral.integral_add
        (((continuousOn_prim1Left a b g₁ hab).intervalIntegrable_of_Icc hab).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
        (((continuousOn_prim1Left a b g₂ hab).intervalIntegrable_of_Icc hab).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))]
  have h3 : ∀ t ∈ Icc a b, prim3Left a b (g₁ + g₂) t = prim3Left a b g₁ t + prim3Left a b g₂ t :=
    fun t ht ↦ by
      dsimp only [prim3Left]
      have hc : ∫ s in a..t, prim2Left a b (g₁ + g₂) s =
          ∫ s in a..t, (prim2Left a b g₁ s + prim2Left a b g₂ s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs; exact h2 s ⟨hs.1, hs.2.trans ht.2⟩
      rw [hc, intervalIntegral.integral_add
        (((continuousOn_prim2Left a b g₁ hab).intervalIntegrable_of_Icc hab).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
        (((continuousOn_prim2Left a b g₂ hab).intervalIntegrable_of_Icc hab).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))]
  dsimp only [prim4Left]
  have hc4 : ∫ s in a..x, prim3Left a b (g₁ + g₂) s =
      ∫ s in a..x, (prim3Left a b g₁ s + prim3Left a b g₂ s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx.1] at hs; exact h3 s ⟨hs.1, hs.2.trans hx.2⟩
  rw [hc4, intervalIntegral.integral_add
    (((continuousOn_prim3Left a b g₁ hab).intervalIntegrable_of_Icc hab).mono_set
      (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hx)))
    (((continuousOn_prim3Left a b g₂ hab).intervalIntegrable_of_Icc hab).mono_set
      (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hx)))]

theorem prim4Left_smul (_hab : a ≤ b) (c : ℝ) (g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    {x : ℝ} (hx : x ∈ Icc a b) :
    prim4Left a b (c • g) x = c * prim4Left a b g x := by
  have h1 : ∀ t ∈ Icc a b, prim1Left a b (c • g) t = c * prim1Left a b g t := fun t ht ↦ by
    dsimp only [prim1Left]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1 (Lp.coeFn_smul c g)
    filter_upwards [hae, volume.ae_ne t] with s hs hnet hmem
    rw [uIoc_of_le ht.1] at hmem
    rw [hs ⟨hmem.1, (lt_of_le_of_ne hmem.2 hnet).trans_le ht.2⟩, Pi.smul_apply, smul_eq_mul]
  have h2 : ∀ t ∈ Icc a b, prim2Left a b (c • g) t = c * prim2Left a b g t := fun t ht ↦ by
    dsimp only [prim2Left]
    have hc : ∫ s in a..t, prim1Left a b (c • g) s = ∫ s in a..t, c * prim1Left a b g s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; exact h1 s ⟨hs.1, hs.2.trans ht.2⟩
    rw [hc, intervalIntegral.integral_const_mul]
  have h3 : ∀ t ∈ Icc a b, prim3Left a b (c • g) t = c * prim3Left a b g t := fun t ht ↦ by
    dsimp only [prim3Left]
    have hc : ∫ s in a..t, prim2Left a b (c • g) s = ∫ s in a..t, c * prim2Left a b g s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; exact h2 s ⟨hs.1, hs.2.trans ht.2⟩
    rw [hc, intervalIntegral.integral_const_mul]
  dsimp only [prim4Left]
  have hc4 : ∫ s in a..x, prim3Left a b (c • g) s = ∫ s in a..x, c * prim3Left a b g s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hx.1] at hs; exact h3 s ⟨hs.1, hs.2.trans hx.2⟩
  rw [hc4, intervalIntegral.integral_const_mul]

theorem prim4Right_add (hab : a ≤ b) (g₁ g₂ : Lp ℝ 2 (volume.restrict (Ioo a b)))
    {x : ℝ} (hx : x ∈ Icc a b) :
    prim4Right a b (g₁ + g₂) x = prim4Right a b g₁ x + prim4Right a b g₂ x := by
  have h1 : ∀ t ∈ Icc a b, prim1Right a b (g₁ + g₂) t = prim1Right a b g₁ t + prim1Right a b g₂ t :=
    fun t ht ↦ by
      dsimp only [prim1Right]
      rw [← intervalIntegral.integral_add
        ((intervalIntegrable_lp a b g₁ hab).mono_set
          (uIcc_subset_uIcc right_mem_uIcc (Icc_subset_uIcc ht)))
        ((intervalIntegrable_lp a b g₂ hab).mono_set
          (uIcc_subset_uIcc right_mem_uIcc (Icc_subset_uIcc ht)))]
      refine intervalIntegral.integral_congr_ae ?_
      have hae := (ae_restrict_iff' measurableSet_Ioo).1 (Lp.coeFn_add g₁ g₂)
      filter_upwards [hae, volume.ae_ne b] with s hs hneb hmem
      rw [uIoc_of_ge ht.2] at hmem
      exact hs ⟨ht.1.trans_lt hmem.1, lt_of_le_of_ne hmem.2 hneb⟩
  have h2 : ∀ t ∈ Icc a b, prim2Right a b (g₁ + g₂) t = prim2Right a b g₁ t + prim2Right a b g₂ t :=
    fun t ht ↦ by
      dsimp only [prim2Right]
      have hc : ∫ s in b..t, prim1Right a b (g₁ + g₂) s =
          ∫ s in b..t, (prim1Right a b g₁ s + prim1Right a b g₂ s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_ge ht.2] at hs; exact h1 s ⟨ht.1.trans hs.1, hs.2⟩
      rw [hc, intervalIntegral.integral_add
        (((continuousOn_prim1Right a b g₁ hab).intervalIntegrable_of_Icc hab).mono_set
          (uIcc_subset_uIcc right_mem_uIcc (Icc_subset_uIcc ht)))
        (((continuousOn_prim1Right a b g₂ hab).intervalIntegrable_of_Icc hab).mono_set
          (uIcc_subset_uIcc right_mem_uIcc (Icc_subset_uIcc ht)))]
  have h3 : ∀ t ∈ Icc a b, prim3Right a b (g₁ + g₂) t = prim3Right a b g₁ t + prim3Right a b g₂ t :=
    fun t ht ↦ by
      dsimp only [prim3Right]
      have hc : ∫ s in b..t, prim2Right a b (g₁ + g₂) s =
          ∫ s in b..t, (prim2Right a b g₁ s + prim2Right a b g₂ s) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_ge ht.2] at hs; exact h2 s ⟨ht.1.trans hs.1, hs.2⟩
      rw [hc, intervalIntegral.integral_add
        (((continuousOn_prim2Right a b g₁ hab).intervalIntegrable_of_Icc hab).mono_set
          (uIcc_subset_uIcc right_mem_uIcc (Icc_subset_uIcc ht)))
        (((continuousOn_prim2Right a b g₂ hab).intervalIntegrable_of_Icc hab).mono_set
          (uIcc_subset_uIcc right_mem_uIcc (Icc_subset_uIcc ht)))]
  dsimp only [prim4Right]
  have hc4 : ∫ s in b..x, prim3Right a b (g₁ + g₂) s =
      ∫ s in b..x, (prim3Right a b g₁ s + prim3Right a b g₂ s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_ge hx.2] at hs; exact h3 s ⟨hx.1.trans hs.1, hs.2⟩
  rw [hc4, intervalIntegral.integral_add
    (((continuousOn_prim3Right a b g₁ hab).intervalIntegrable_of_Icc hab).mono_set
      (uIcc_subset_uIcc right_mem_uIcc (Icc_subset_uIcc hx)))
    (((continuousOn_prim3Right a b g₂ hab).intervalIntegrable_of_Icc hab).mono_set
      (uIcc_subset_uIcc right_mem_uIcc (Icc_subset_uIcc hx)))]

theorem prim4Right_smul (_hab : a ≤ b) (c : ℝ) (g : Lp ℝ 2 (volume.restrict (Ioo a b)))
    {x : ℝ} (hx : x ∈ Icc a b) :
    prim4Right a b (c • g) x = c * prim4Right a b g x := by
  have h1 : ∀ t ∈ Icc a b, prim1Right a b (c • g) t = c * prim1Right a b g t := fun t ht ↦ by
    dsimp only [prim1Right]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    have hae := (ae_restrict_iff' measurableSet_Ioo).1 (Lp.coeFn_smul c g)
    filter_upwards [hae, volume.ae_ne b] with s hs hneb hmem
    rw [uIoc_of_ge ht.2] at hmem
    rw [hs ⟨ht.1.trans_lt hmem.1, lt_of_le_of_ne hmem.2 hneb⟩, Pi.smul_apply, smul_eq_mul]
  have h2 : ∀ t ∈ Icc a b, prim2Right a b (c • g) t = c * prim2Right a b g t := fun t ht ↦ by
    dsimp only [prim2Right]
    have hc : ∫ s in b..t, prim1Right a b (c • g) s = ∫ s in b..t, c * prim1Right a b g s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_ge ht.2] at hs; exact h1 s ⟨ht.1.trans hs.1, hs.2⟩
    rw [hc, intervalIntegral.integral_const_mul]
  have h3 : ∀ t ∈ Icc a b, prim3Right a b (c • g) t = c * prim3Right a b g t := fun t ht ↦ by
    dsimp only [prim3Right]
    have hc : ∫ s in b..t, prim2Right a b (c • g) s = ∫ s in b..t, c * prim2Right a b g s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_ge ht.2] at hs; exact h2 s ⟨ht.1.trans hs.1, hs.2⟩
    rw [hc, intervalIntegral.integral_const_mul]
  dsimp only [prim4Right]
  have hc4 : ∫ s in b..x, prim3Right a b (c • g) s = ∫ s in b..x, c * prim3Right a b g s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_ge hx.2] at hs; exact h3 s ⟨hx.1.trans hs.1, hs.2⟩
  rw [hc4, intervalIntegral.integral_const_mul]

/-- A function continuous on `[a, b]` belongs to `L²(a, b)`. -/
theorem memLp_of_continuousOn_Icc {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hmeas : AEStronglyMeasurable f (volume.restrict (Ioo a b)) :=
    (hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hfin : Fact (volume (Ioo a b) < ⊤) := ⟨measure_Ioo_lt_top⟩
  refine MeasureTheory.MemLp.of_bound hmeas C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact hC x (Ioo_subset_Icc_self hx)

private lemma hasWeakLineDerivOn_right_primitive {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo a b) volume)
    (hab : a ≤ b) :
    HasWeakLineDerivOn volume (subInterval a b) (fun t ↦ ∫ s in b..t, f s) f 1 := by
  have hint : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hf
  have hbase : HasWeakLineDerivOn volume (subInterval a b)
      (fun t ↦ (∫ s in a..t, f s) - ∫ s in a..b, f s) f 1 :=
    ((hasWeakLineDerivOn_intervalIntegral_left hf).sub
      (hasWeakLineDerivOn_const _)).congr_ae_deriv (EventuallyEq.of_eq (sub_zero f))
  refine hbase.congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htab : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc htab)))
    (hint.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc htab) right_mem_uIcc))
  rw [← hsum, sub_add_cancel_left, intervalIntegral.integral_symm, neg_neg]

/-- Pointwise evaluation of `W1p.intervalRepresentativeL` for a function continuous on `[a, b]`. -/
theorem intervalRepresentativeL_eq_of_continuousOn {u : W1p volume (subInterval a b) 2}
    (hab : a < b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hae : (W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] f) (t : Icc a b) :
    W1p.intervalRepresentativeL hab u t = f t := by
  let fc : C(Icc a b, ℝ) := ⟨fun x : Icc a b ↦ f x.1, hf.domRestrict⟩
  have heq : W1p.intervalRepresentativeL hab u = fc := by
    apply (W1p.intervalRepresentativeL_eq_iff hab u fc).2
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, projIcc_of_mem hab.le (Ioo_subset_Icc_self hmem)]
    rfl
  exact congrArg (fun h : C(Icc a b, ℝ) ↦ h t) heq

private def prim4Wkp4Left_hm2 (hab : a < b) : Wkp volume (subInterval a b) 2 2 :=
  (Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_of_continuousOn_Icc a b (continuousOn_prim2Left a b g hab.le))
    (memLp_of_continuousOn_Icc a b (continuousOn_prim1Left a b g hab.le))
    (Lp.memLp g)
    (hasWeakLineDerivOn_intervalIntegral_left
      ((continuousOn_prim1Left a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self))
    (hasWeakLineDerivOn_intervalIntegral_left (integrableOn_lp_Ioo a b g))).choose

private lemma prim4Wkp4Left_hm2_spec (hab : a < b) :
    (Wkp.value 2 (prim4Wkp4Left_hm2 a b g hab) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        prim2Left a b g ∧
      (W1p.gradient (Wkp.lowerOrder 1 (prim4Wkp4Left_hm2 a b g hab)) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo a b)] prim1Left a b g ∧
      (fun x ↦ Wkp.iteratedGradient 1 (prim4Wkp4Left_hm2 a b g hab) x 1) =ᵐ[
          volume.restrict (Ioo a b)] (g : ℝ → ℝ) :=
  (Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_of_continuousOn_Icc a b (continuousOn_prim2Left a b g hab.le))
    (memLp_of_continuousOn_Icc a b (continuousOn_prim1Left a b g hab.le))
    (Lp.memLp g)
    (hasWeakLineDerivOn_intervalIntegral_left
      ((continuousOn_prim1Left a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self))
    (hasWeakLineDerivOn_intervalIntegral_left (integrableOn_lp_Ioo a b g))).choose_spec

private def prim4Wkp4Left_hu2 (hab : a < b) : Wkp volume (subInterval a b) 2 2 :=
  (Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_of_continuousOn_Icc a b (continuousOn_prim4Left a b g hab.le))
    (memLp_of_continuousOn_Icc a b (continuousOn_prim3Left a b g hab.le))
    (memLp_of_continuousOn_Icc a b (continuousOn_prim2Left a b g hab.le))
    (hasWeakLineDerivOn_intervalIntegral_left
      ((continuousOn_prim3Left a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self))
    (hasWeakLineDerivOn_intervalIntegral_left
      ((continuousOn_prim2Left a b g hab.le).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self))).choose

private lemma prim4Wkp4Left_hu2_spec (hab : a < b) :
    (Wkp.value 2 (prim4Wkp4Left_hu2 a b g hab) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        prim4Left a b g ∧
      (W1p.gradient (Wkp.lowerOrder 1 (prim4Wkp4Left_hu2 a b g hab)) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo a b)] prim3Left a b g ∧
      (fun x ↦ Wkp.iteratedGradient 1 (prim4Wkp4Left_hu2 a b g hab) x 1) =ᵐ[
          volume.restrict (Ioo a b)] prim2Left a b g :=
  (Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_of_continuousOn_Icc a b (continuousOn_prim4Left a b g hab.le))
    (memLp_of_continuousOn_Icc a b (continuousOn_prim3Left a b g hab.le))
    (memLp_of_continuousOn_Icc a b (continuousOn_prim2Left a b g hab.le))
    (hasWeakLineDerivOn_intervalIntegral_left
      ((continuousOn_prim3Left a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self))
    (hasWeakLineDerivOn_intervalIntegral_left
      ((continuousOn_prim2Left a b g hab.le).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self))).choose_spec

/-- Lift of the four-fold left primitive `prim4Left a b g` into `W^{4,2}(a, b)`. -/
def prim4Wkp4Left (hab : a < b) : Wkp volume (subInterval a b) 2 4 :=
  (wkp4_of_secondDeriv_mem_wkp2 (prim4Wkp4Left_hu2 a b g hab) (prim4Wkp4Left_hm2 a b g hab)
    ((prim4Wkp4Left_hu2_spec a b g hab).2.2.trans
      (prim4Wkp4Left_hm2_spec a b g hab).1.symm)).choose

private lemma prim4Wkp4Left_spec (hab : a < b) :
    Wkp.value 4 (prim4Wkp4Left a b g hab) = Wkp.value 2 (prim4Wkp4Left_hu2 a b g hab) ∧
      wkp4SecondDerivW1p (prim4Wkp4Left a b g hab) =
        Wkp.lowerOrder 1 (prim4Wkp4Left_hm2 a b g hab) ∧
      wkp4ThirdDerivW1p (prim4Wkp4Left a b g hab) =
        Wkp.derivW1pL a b 2 (prim4Wkp4Left_hm2 a b g hab) ∧
      wkp4FourthDeriv (prim4Wkp4Left a b g hab) =
        (evalIG 1).compLpL 2 (volume.restrict (Ioo a b))
          (Wkp.iteratedGradient 1 (prim4Wkp4Left_hm2 a b g hab)) :=
  (wkp4_of_secondDeriv_mem_wkp2 (prim4Wkp4Left_hu2 a b g hab) (prim4Wkp4Left_hm2 a b g hab)
    ((prim4Wkp4Left_hu2_spec a b g hab).2.2.trans
      (prim4Wkp4Left_hm2_spec a b g hab).1.symm)).choose_spec

theorem prim4Wkp4Left_value_ae (hab : a < b) :
    (Wkp.value 4 (prim4Wkp4Left a b g hab) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      prim4Left a b g :=
  (EventuallyEq.of_eq
    (congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ))
      (prim4Wkp4Left_spec a b g hab).1)).trans
    (prim4Wkp4Left_hu2_spec a b g hab).1

theorem prim4Wkp4Left_fourthDeriv (hab : a < b) :
    wkp4FourthDeriv (prim4Wkp4Left a b g hab) = g := by
  rw [(prim4Wkp4Left_spec a b g hab).2.2.2]
  apply Lp.ext
  filter_upwards [(evalIG 1).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
    (Wkp.iteratedGradient 1 (prim4Wkp4Left_hm2 a b g hab)),
    (prim4Wkp4Left_hm2_spec a b g hab).2.2] with x hx1 hx2
  rw [hx1, evalIG_one_apply, hx2]

theorem prim4Wkp4Left_rep_apply (hab : a < b) (t : Icc a b) :
    W1p.intervalRepresentativeL hab
        (Wkp.lowerOrder 1 (wkp4Order2 a b (prim4Wkp4Left a b g hab))) t =
      prim4Left a b g t := by
  refine intervalRepresentativeL_eq_of_continuousOn a b hab
    (continuousOn_prim4Left a b g hab.le) ?_ t
  rw [Wkp.value_lowerOrder_one, wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
  exact prim4Wkp4Left_value_ae a b g hab

theorem prim4Wkp4Left_derivRep_apply (hab : a < b) (t : Icc a b) :
    Wkp.derivIntervalRepresentativeL hab (wkp4Order2 a b (prim4Wkp4Left a b g hab)) t =
      prim3Left a b g t := by
  rw [Wkp.derivIntervalRepresentativeL_def]
  refine intervalRepresentativeL_eq_of_continuousOn a b hab
    (continuousOn_prim3Left a b g hab.le) ?_ t
  rw [Wkp.value_derivW1pL]
  have hord2 : wkp4Order2 a b (prim4Wkp4Left a b g hab) = prim4Wkp4Left_hu2 a b g hab := by
    apply Wkp.ext 2
    rw [wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
    exact (prim4Wkp4Left_spec a b g hab).1
  rw [hord2]
  exact (prim4Wkp4Left_hu2_spec a b g hab).2.1

theorem prim4Wkp4Left_secondRep_apply (hab : a < b) (t : Icc a b) :
    W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p (prim4Wkp4Left a b g hab)) t =
      prim2Left a b g t := by
  refine intervalRepresentativeL_eq_of_continuousOn a b hab
    (continuousOn_prim2Left a b g hab.le) ?_ t
  rw [(prim4Wkp4Left_spec a b g hab).2.1, Wkp.value_lowerOrder_one]
  exact (prim4Wkp4Left_hm2_spec a b g hab).1

theorem prim4Wkp4Left_thirdRep_apply (hab : a < b) (t : Icc a b) :
    W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p (prim4Wkp4Left a b g hab)) t =
      prim1Left a b g t := by
  refine intervalRepresentativeL_eq_of_continuousOn a b hab
    (continuousOn_prim1Left a b g hab.le) ?_ t
  rw [(prim4Wkp4Left_spec a b g hab).2.2.1, Wkp.value_derivW1pL]
  exact (prim4Wkp4Left_hm2_spec a b g hab).2.1

private def prim4Wkp4Right_hm2 (hab : a < b) : Wkp volume (subInterval a b) 2 2 :=
  (Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_of_continuousOn_Icc a b (continuousOn_prim2Right a b g hab.le))
    (memLp_of_continuousOn_Icc a b (continuousOn_prim1Right a b g hab.le))
    (Lp.memLp g)
    (hasWeakLineDerivOn_right_primitive a b
      ((continuousOn_prim1Right a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hab.le)
    (hasWeakLineDerivOn_right_primitive a b (integrableOn_lp_Ioo a b g) hab.le)).choose

private lemma prim4Wkp4Right_hm2_spec (hab : a < b) :
    (Wkp.value 2 (prim4Wkp4Right_hm2 a b g hab) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        prim2Right a b g ∧
      (W1p.gradient (Wkp.lowerOrder 1 (prim4Wkp4Right_hm2 a b g hab)) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo a b)] prim1Right a b g ∧
      (fun x ↦ Wkp.iteratedGradient 1 (prim4Wkp4Right_hm2 a b g hab) x 1) =ᵐ[
          volume.restrict (Ioo a b)] (g : ℝ → ℝ) :=
  (Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_of_continuousOn_Icc a b (continuousOn_prim2Right a b g hab.le))
    (memLp_of_continuousOn_Icc a b (continuousOn_prim1Right a b g hab.le))
    (Lp.memLp g)
    (hasWeakLineDerivOn_right_primitive a b
      ((continuousOn_prim1Right a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hab.le)
    (hasWeakLineDerivOn_right_primitive a b (integrableOn_lp_Ioo a b g) hab.le)).choose_spec

private def prim4Wkp4Right_hu2 (hab : a < b) : Wkp volume (subInterval a b) 2 2 :=
  (Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_of_continuousOn_Icc a b (continuousOn_prim4Right a b g hab.le))
    (memLp_of_continuousOn_Icc a b (continuousOn_prim3Right a b g hab.le))
    (memLp_of_continuousOn_Icc a b (continuousOn_prim2Right a b g hab.le))
    (hasWeakLineDerivOn_right_primitive a b
      ((continuousOn_prim3Right a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hab.le)
    (hasWeakLineDerivOn_right_primitive a b
      ((continuousOn_prim2Right a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hab.le)).choose

private lemma prim4Wkp4Right_hu2_spec (hab : a < b) :
    (Wkp.value 2 (prim4Wkp4Right_hu2 a b g hab) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        prim4Right a b g ∧
      (W1p.gradient (Wkp.lowerOrder 1 (prim4Wkp4Right_hu2 a b g hab)) : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo a b)] prim3Right a b g ∧
      (fun x ↦ Wkp.iteratedGradient 1 (prim4Wkp4Right_hu2 a b g hab) x 1) =ᵐ[
          volume.restrict (Ioo a b)] prim2Right a b g :=
  (Wkp.exists_two_of_hasWeakLineDerivOn
    (memLp_of_continuousOn_Icc a b (continuousOn_prim4Right a b g hab.le))
    (memLp_of_continuousOn_Icc a b (continuousOn_prim3Right a b g hab.le))
    (memLp_of_continuousOn_Icc a b (continuousOn_prim2Right a b g hab.le))
    (hasWeakLineDerivOn_right_primitive a b
      ((continuousOn_prim3Right a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hab.le)
    (hasWeakLineDerivOn_right_primitive a b
      ((continuousOn_prim2Right a b g hab.le).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      hab.le)).choose_spec

/-- Lift of the four-fold right primitive `prim4Right a b g` into `W^{4,2}(a, b)`. -/
def prim4Wkp4Right (hab : a < b) : Wkp volume (subInterval a b) 2 4 :=
  (wkp4_of_secondDeriv_mem_wkp2 (prim4Wkp4Right_hu2 a b g hab) (prim4Wkp4Right_hm2 a b g hab)
    ((prim4Wkp4Right_hu2_spec a b g hab).2.2.trans
      (prim4Wkp4Right_hm2_spec a b g hab).1.symm)).choose

private lemma prim4Wkp4Right_spec (hab : a < b) :
    Wkp.value 4 (prim4Wkp4Right a b g hab) = Wkp.value 2 (prim4Wkp4Right_hu2 a b g hab) ∧
      wkp4SecondDerivW1p (prim4Wkp4Right a b g hab) =
        Wkp.lowerOrder 1 (prim4Wkp4Right_hm2 a b g hab) ∧
      wkp4ThirdDerivW1p (prim4Wkp4Right a b g hab) =
        Wkp.derivW1pL a b 2 (prim4Wkp4Right_hm2 a b g hab) ∧
      wkp4FourthDeriv (prim4Wkp4Right a b g hab) =
        (evalIG 1).compLpL 2 (volume.restrict (Ioo a b))
          (Wkp.iteratedGradient 1 (prim4Wkp4Right_hm2 a b g hab)) :=
  (wkp4_of_secondDeriv_mem_wkp2 (prim4Wkp4Right_hu2 a b g hab) (prim4Wkp4Right_hm2 a b g hab)
    ((prim4Wkp4Right_hu2_spec a b g hab).2.2.trans
      (prim4Wkp4Right_hm2_spec a b g hab).1.symm)).choose_spec

theorem prim4Wkp4Right_value_ae (hab : a < b) :
    (Wkp.value 4 (prim4Wkp4Right a b g hab) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      prim4Right a b g :=
  (EventuallyEq.of_eq
    (congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ))
      (prim4Wkp4Right_spec a b g hab).1)).trans
    (prim4Wkp4Right_hu2_spec a b g hab).1

theorem prim4Wkp4Right_fourthDeriv (hab : a < b) :
    wkp4FourthDeriv (prim4Wkp4Right a b g hab) = g := by
  rw [(prim4Wkp4Right_spec a b g hab).2.2.2]
  apply Lp.ext
  filter_upwards [(evalIG 1).coeFn_compLpL (μ := volume.restrict (Ioo a b)) (p := 2)
    (Wkp.iteratedGradient 1 (prim4Wkp4Right_hm2 a b g hab)),
    (prim4Wkp4Right_hm2_spec a b g hab).2.2] with x hx1 hx2
  rw [hx1, evalIG_one_apply, hx2]

theorem prim4Wkp4Right_rep_apply (hab : a < b) (t : Icc a b) :
    W1p.intervalRepresentativeL hab
        (Wkp.lowerOrder 1 (wkp4Order2 a b (prim4Wkp4Right a b g hab))) t =
      prim4Right a b g t := by
  refine intervalRepresentativeL_eq_of_continuousOn a b hab
    (continuousOn_prim4Right a b g hab.le) ?_ t
  rw [Wkp.value_lowerOrder_one, wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
  exact prim4Wkp4Right_value_ae a b g hab

theorem prim4Wkp4Right_derivRep_apply (hab : a < b) (t : Icc a b) :
    Wkp.derivIntervalRepresentativeL hab (wkp4Order2 a b (prim4Wkp4Right a b g hab)) t =
      prim3Right a b g t := by
  rw [Wkp.derivIntervalRepresentativeL_def]
  refine intervalRepresentativeL_eq_of_continuousOn a b hab
    (continuousOn_prim3Right a b g hab.le) ?_ t
  rw [Wkp.value_derivW1pL]
  have hord2 : wkp4Order2 a b (prim4Wkp4Right a b g hab) = prim4Wkp4Right_hu2 a b g hab := by
    apply Wkp.ext 2
    rw [wkp4Order2_def, ← Wkp.value_succ 2, ← Wkp.value_succ 3]
    exact (prim4Wkp4Right_spec a b g hab).1
  rw [hord2]
  exact (prim4Wkp4Right_hu2_spec a b g hab).2.1

theorem prim4Wkp4Right_secondRep_apply (hab : a < b) (t : Icc a b) :
    W1p.intervalRepresentativeL hab (wkp4SecondDerivW1p (prim4Wkp4Right a b g hab)) t =
      prim2Right a b g t := by
  refine intervalRepresentativeL_eq_of_continuousOn a b hab
    (continuousOn_prim2Right a b g hab.le) ?_ t
  rw [(prim4Wkp4Right_spec a b g hab).2.1, Wkp.value_lowerOrder_one]
  exact (prim4Wkp4Right_hm2_spec a b g hab).1

theorem prim4Wkp4Right_thirdRep_apply (hab : a < b) (t : Icc a b) :
    W1p.intervalRepresentativeL hab (wkp4ThirdDerivW1p (prim4Wkp4Right a b g hab)) t =
      prim1Right a b g t := by
  refine intervalRepresentativeL_eq_of_continuousOn a b hab
    (continuousOn_prim1Right a b g hab.le) ?_ t
  rw [(prim4Wkp4Right_spec a b g hab).2.2.1, Wkp.value_derivW1pL]
  exact (prim4Wkp4Right_hm2_spec a b g hab).2.1

/-! ### Section 2: Endpoint moment formulas for iterated primitives -/

private lemma integral_b_sub_pow_primitive (n : ℕ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume a b) (hab : a ≤ b) :
    ∫ t in a..b, (b - t) ^ n * ∫ s in a..t, f s =
      (1 / ((n : ℝ) + 1)) * ∫ t in a..b, (b - t) ^ (n + 1) * f t := by
  have hφ : ContDiff ℝ 1 (fun t : ℝ ↦ -(1 / ((n : ℝ) + 1)) * (b - t) ^ (n + 1)) :=
    contDiff_const.mul ((contDiff_const.sub contDiff_id).pow (n + 1))
  have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hab hφ hf
  have hderiv : deriv (fun t : ℝ ↦ -(1 / ((n : ℝ) + 1)) * (b - t) ^ (n + 1)) =
      fun t : ℝ ↦ (b - t) ^ n := by
    ext t
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hd : HasDerivAt (fun x : ℝ ↦ -(1 / ((n : ℝ) + 1)) * (b - x) ^ (n + 1))
        ((b - t) ^ n) t := by
      convert (HasDerivAt.pow ((hasDerivAt_id t).const_sub b) (n + 1)).const_mul
        (-(1 / ((n : ℝ) + 1))) using 1
      · ext x; dsimp
      · dsimp only [id_eq]
        push_cast
        have hmul : (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = 1 := one_div_mul_cancel hn1
        linear_combination -((b - t) ^ n) * hmul
    exact hd.deriv
  rw [hderiv] at hibp
  simp only [smul_eq_mul, sub_self, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, mul_zero, zero_mul, zero_sub] at hibp
  rw [hibp, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ by ring

theorem prim1Left_end_b : prim1Left a b g b = ∫ s in a..b, (g : ℝ → ℝ) s := by
  dsimp only [prim1Left]

theorem prim2Left_end_b (hab : a ≤ b) :
    prim2Left a b g b = ∫ s in a..b, (b - s) * (g : ℝ → ℝ) s := by
  have hint : IntervalIntegrable (g : ℝ → ℝ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (integrableOn_lp_Ioo a b g)
  have h0 := integral_b_sub_pow_primitive a b 0 (g : ℝ → ℝ) hint hab
  dsimp only [prim2Left, prim1Left]
  simpa using h0

theorem prim3Left_end_b (hab : a ≤ b) :
    prim3Left a b g b = (1 / 2) * ∫ s in a..b, (b - s) ^ 2 * (g : ℝ → ℝ) s := by
  have hint1 : IntervalIntegrable (prim1Left a b g) volume a b :=
    (continuousOn_prim1Left a b g hab).intervalIntegrable_of_Icc hab
  have hint0 : IntervalIntegrable (g : ℝ → ℝ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (integrableOn_lp_Ioo a b g)
  have h0 := integral_b_sub_pow_primitive a b 0 (prim1Left a b g) hint1 hab
  have h1 := integral_b_sub_pow_primitive a b 1 (g : ℝ → ℝ) hint0 hab
  have h0' : prim3Left a b g b = ∫ t in a..b, (b - t) ^ 1 * prim1Left a b g t := by
    dsimp only [prim3Left, prim2Left]
    simpa using h0
  dsimp only [prim1Left] at h0'
  rw [h0', h1]
  norm_num

theorem prim4Left_end_b (hab : a ≤ b) :
    prim4Left a b g b = (1 / 6) * ∫ s in a..b, (b - s) ^ 3 * (g : ℝ → ℝ) s := by
  have hint2 : IntervalIntegrable (prim2Left a b g) volume a b :=
    (continuousOn_prim2Left a b g hab).intervalIntegrable_of_Icc hab
  have hint1 : IntervalIntegrable (prim1Left a b g) volume a b :=
    (continuousOn_prim1Left a b g hab).intervalIntegrable_of_Icc hab
  have hint0 : IntervalIntegrable (g : ℝ → ℝ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (integrableOn_lp_Ioo a b g)
  have h0 := integral_b_sub_pow_primitive a b 0 (prim2Left a b g) hint2 hab
  have h1 := integral_b_sub_pow_primitive a b 1 (prim1Left a b g) hint1 hab
  have h2 := integral_b_sub_pow_primitive a b 2 (g : ℝ → ℝ) hint0 hab
  have h0' : prim4Left a b g b = ∫ t in a..b, (b - t) ^ 1 * prim2Left a b g t := by
    dsimp only [prim4Left, prim3Left]
    simpa using h0
  dsimp only [prim2Left, prim1Left] at h0'
  dsimp only [prim1Left] at h1
  rw [h0', h1, ← intervalIntegral.integral_const_mul]
  norm_num
  rw [h2]
  ring

theorem prim1Right_end_a : prim1Right a b g a = -∫ s in a..b, (g : ℝ → ℝ) s :=
  intervalIntegral.integral_symm a b

private lemma intervalIntegrable_sub_end (c : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ t - c) volume a b :=
  (continuous_id.sub continuous_const).intervalIntegrable a b

private lemma intervalIntegrable_sub_end_sq (c : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (t - c) ^ 2) volume a b :=
  ((continuous_id.sub continuous_const).pow 2).intervalIntegrable a b

private lemma integral_sub_end_eq (c : ℝ) :
    ∫ t in a..b, (t - c) = (b - c) ^ 2 / 2 - (a - c) ^ 2 / 2 := by
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ (x - c) ^ 2 / 2) (t - c) t := by
    intro t _
    convert (HasDerivAt.pow ((hasDerivAt_id t).sub_const c) 2).div_const 2 using 1
    · ext x; dsimp
    · simp
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_sub_end a b c)

private lemma intervalIntegrable_poly_mul {p : ℝ → ℝ} (hp : Continuous p)
    (h1 : IntervalIntegrable (g : ℝ → ℝ) volume a b) :
    IntervalIntegrable (fun s ↦ p s * (g : ℝ → ℝ) s) volume a b :=
  h1.continuousOn_mul hp.continuousOn

theorem prim2Right_end_a (hab : a ≤ b) :
    prim2Right a b g a = ∫ s in a..b, (s - a) * (g : ℝ → ℝ) s := by
  have h1 : IntervalIntegrable (g : ℝ → ℝ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (integrableOn_lp_Ioo a b g)
  have hrel : ∀ t ∈ Icc a b, prim1Right a b g t = prim1Left a b g t - prim1Left a b g b := by
    intro t ht
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (h1.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
      (h1.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ht) right_mem_uIcc))
    dsimp only [prim1Right, prim1Left]
    rw [← hsum, sub_add_cancel_left, intervalIntegral.integral_symm]
  have h2 : prim2Right a b g a = -(∫ t in a..b, prim1Left a b g t - prim1Left a b g b) := by
    dsimp only [prim2Right]
    rw [intervalIntegral.integral_symm]
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht
    exact hrel t ht
  have hp2 : ∫ t in a..b, prim1Left a b g t = prim2Left a b g b := by dsimp only [prim2Left]
  have hsub := intervalIntegral.integral_sub
    (intervalIntegrable_poly_mul a b g ((continuous_const (y := b)).sub continuous_id) h1)
    (h1.const_mul (b - a))
  dsimp only [Pi.sub_apply, id_eq] at hsub
  rw [h2, intervalIntegral.integral_sub
    ((continuousOn_prim1Left a b g hab).intervalIntegrable_of_Icc hab)
    (intervalIntegrable_const (a := a) (b := b) (μ := volume)),
    intervalIntegral.integral_const, smul_eq_mul,
    hp2, prim2Left_end_b a b g hab,
    prim1Left_end_b, ← intervalIntegral.integral_const_mul, ← hsub,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ by ring

theorem prim3Right_end_a (hab : a ≤ b) :
    prim3Right a b g a = -(1 / 2) * ∫ s in a..b, (s - a) ^ 2 * (g : ℝ → ℝ) s := by
  have h1 : IntervalIntegrable (g : ℝ → ℝ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (integrableOn_lp_Ioo a b g)
  have hφ : ContDiff ℝ 1 (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - a) ^ 2) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)
  have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hab hφ h1
  have hderiv : deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - a) ^ 2) = fun t : ℝ ↦ t - a := by
    ext t
    have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (x - a) ^ 2) (t - a) t := by
      convert (HasDerivAt.pow ((hasDerivAt_id t).sub_const a) 2).const_mul (1 / 2 : ℝ) using 1
      · ext x; dsimp
      · simp
    exact hd.deriv
  rw [hderiv] at hibp
  simp only [smul_eq_mul] at hibp
  have hrel2 : ∀ t ∈ Icc a b, prim2Right a b g t =
      (prim2Left a b g t - prim2Left a b g b) - prim1Left a b g b * (t - b) := by
    intro t ht
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (((continuousOn_prim1Right a b g hab).intervalIntegrable_of_Icc (μ := volume) hab).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
      (((continuousOn_prim1Right a b g hab).intervalIntegrable_of_Icc (μ := volume) hab).mono_set
        (uIcc_subset_uIcc (Icc_subset_uIcc ht) right_mem_uIcc))
    have hsym : prim2Right a b g t =
        -(∫ s in a..b, prim1Right a b g s) + ∫ s in a..t, prim1Right a b g s := by
      have hsw := intervalIntegral.integral_symm b t (f := prim1Right a b g) (μ := volume)
      dsimp only [prim2Right]
      linarith
    rw [hsym]
    have hrel1 : ∀ s ∈ Icc a b, prim1Right a b g s = prim1Left a b g s - prim1Left a b g b := by
      intro s hs
      have hs2 := intervalIntegral.integral_add_adjacent_intervals
        (h1.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hs)))
        (h1.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hs) right_mem_uIcc))
      dsimp only [prim1Right, prim1Left]
      rw [← hs2, sub_add_cancel_left, intervalIntegral.integral_symm]
    have hint_diff : ∀ u ∈ Icc a b, ∫ s in a..u, prim1Right a b g s =
        prim2Left a b g u - prim1Left a b g b * (u - a) := by
      intro u hu
      have hc : ∫ s in a..u, prim1Right a b g s =
          ∫ s in a..u, (prim1Left a b g s - prim1Left a b g b) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le hu.1] at hs
        exact hrel1 s ⟨hs.1, hs.2.trans hu.2⟩
      rw [hc, intervalIntegral.integral_sub
        (((continuousOn_prim1Left a b g hab).intervalIntegrable_of_Icc (μ := volume) hab).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hu)))
        (intervalIntegrable_const (a := a) (b := u) (μ := volume)),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rfl
    rw [hint_diff b ⟨hab, le_rfl⟩, hint_diff t ht]
    ring
  have h3 : prim3Right a b g a = -(∫ t in a..b, prim2Right a b g t) := by
    dsimp only [prim3Right]; rw [intervalIntegral.integral_symm]
  rw [h3]
  have hc3 : ∫ t in a..b, prim2Right a b g t =
      ∫ t in a..b, ((prim2Left a b g t - prim2Left a b g b) - prim1Left a b g b * (t - b)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht; exact hrel2 t ht
  rw [hc3]
  have hint_t : ∫ t in a..b, ((prim2Left a b g t - prim2Left a b g b) -
      prim1Left a b g b * (t - b)) =
      prim3Left a b g b - prim2Left a b g b * (b - a) +
        (1 / 2 : ℝ) * prim1Left a b g b * (b - a) ^ 2 := by
    have hterm1 : IntervalIntegrable (fun t ↦ prim2Left a b g t - prim2Left a b g b) volume a b :=
      ((continuousOn_prim2Left a b g hab).intervalIntegrable_of_Icc hab).sub
        (intervalIntegrable_const (a := a) (b := b) (μ := volume))
    have hterm2 : IntervalIntegrable (fun t ↦ prim1Left a b g b * (t - b)) volume a b :=
      (intervalIntegrable_sub_end a b b).const_mul _
    rw [intervalIntegral.integral_sub hterm1 hterm2,
      intervalIntegral.integral_sub
        ((continuousOn_prim2Left a b g hab).intervalIntegrable_of_Icc hab)
        (intervalIntegrable_const (a := a) (b := b) (μ := volume)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      integral_sub_end_eq a b b]
    dsimp only [prim3Left]
    ring
  have hi3 : IntervalIntegrable (fun x : ℝ ↦ (1 / 2 : ℝ) * ((b - x) ^ 2 * (g : ℝ → ℝ) x))
      volume a b :=
    (intervalIntegrable_poly_mul a b g ((continuous_const.sub continuous_id).pow 2) h1).const_mul _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ (b - a) * ((b - x) * (g : ℝ → ℝ) x))
      volume a b :=
    (intervalIntegrable_poly_mul a b g (continuous_const.sub continuous_id) h1).const_mul _
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ (b - a) ^ 2 * ((1 / 2 : ℝ) * (g : ℝ → ℝ) x))
      volume a b :=
    (h1.const_mul _).const_mul _
  rw [hint_t, prim3Left_end_b a b g hab, prim2Left_end_b a b g hab, prim1Left_end_b,
    mul_comm _ (b - a), mul_comm _ ((b - a) ^ 2),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hi3 hi2,
    ← intervalIntegral.integral_add (hi3.sub hi2) hi1,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s _ ↦ by ring

theorem prim4Right_end_a (hab : a ≤ b) :
    prim4Right a b g a = (1 / 6) * ∫ s in a..b, (s - a) ^ 3 * (g : ℝ → ℝ) s := by
  have hint : IntervalIntegrable (prim2Right a b g) volume a b :=
    (continuousOn_prim2Right a b g hab).intervalIntegrable_of_Icc hab
  have h1 : IntervalIntegrable (g : ℝ → ℝ) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (integrableOn_lp_Ioo a b g)
  have hφ : ContDiff ℝ 1 (fun t : ℝ ↦ t - a) := contDiff_id.sub contDiff_const
  have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hab hφ hint
  have hderiv : deriv (fun t : ℝ ↦ t - a) = fun _ : ℝ ↦ (1 : ℝ) := by
    ext t; exact (hasDerivAt_id t |>.sub_const a).deriv
  rw [hderiv] at hibp
  simp only [smul_eq_mul, one_mul] at hibp
  have hrel1 : ∀ t ∈ Icc a b, prim1Right a b g t = prim1Left a b g t - prim1Left a b g b := by
    intro t ht
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (h1.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
      (h1.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ht) right_mem_uIcc))
    dsimp only [prim1Right, prim1Left]
    rw [← hs, sub_add_cancel_left, intervalIntegral.integral_symm]
  have hrel2 : ∀ t ∈ Icc a b, prim2Right a b g t =
      (prim2Left a b g t - prim2Left a b g b) - prim1Left a b g b * (t - b) := by
    intro t ht
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (((continuousOn_prim1Right a b g hab).intervalIntegrable_of_Icc (μ := volume) hab).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
      (((continuousOn_prim1Right a b g hab).intervalIntegrable_of_Icc (μ := volume) hab).mono_set
        (uIcc_subset_uIcc (Icc_subset_uIcc ht) right_mem_uIcc))
    have hsym : prim2Right a b g t =
        -(∫ s in a..b, prim1Right a b g s) + ∫ s in a..t, prim1Right a b g s := by
      have hsw := intervalIntegral.integral_symm b t (f := prim1Right a b g) (μ := volume)
      dsimp only [prim2Right]
      linarith
    have hint_diff : ∀ u ∈ Icc a b, ∫ s in a..u, prim1Right a b g s =
        prim2Left a b g u - prim1Left a b g b * (u - a) := by
      intro u hu
      have hc' : ∫ s in a..u, prim1Right a b g s =
          ∫ s in a..u, (prim1Left a b g s - prim1Left a b g b) := by
        refine intervalIntegral.integral_congr fun s hs' ↦ ?_
        rw [uIcc_of_le hu.1] at hs'
        exact hrel1 s ⟨hs'.1, hs'.2.trans hu.2⟩
      rw [hc', intervalIntegral.integral_sub
        (((continuousOn_prim1Left a b g hab).intervalIntegrable_of_Icc (μ := volume) hab).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hu)))
        (intervalIntegrable_const (a := a) (b := u) (μ := volume)),
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]; rfl
    rw [hsym, hint_diff b ⟨hab, le_rfl⟩, hint_diff t ht]; ring
  have hrel3 : ∀ t ∈ Icc a b, prim3Right a b g t =
      (prim3Left a b g t - prim3Left a b g b) - prim2Left a b g b * (t - b) -
        (1 / 2 : ℝ) * prim1Left a b g b * (t - b) ^ 2 := by
    intro t ht
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (((continuousOn_prim2Right a b g hab).intervalIntegrable_of_Icc (μ := volume) hab).mono_set
        (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)))
      (((continuousOn_prim2Right a b g hab).intervalIntegrable_of_Icc (μ := volume) hab).mono_set
        (uIcc_subset_uIcc (Icc_subset_uIcc ht) right_mem_uIcc))
    have hsym : prim3Right a b g t =
        -(∫ s in a..b, prim2Right a b g s) + ∫ s in a..t, prim2Right a b g s := by
      have hsw := intervalIntegral.integral_symm b t (f := prim2Right a b g) (μ := volume)
      dsimp only [prim3Right]
      linarith
    have hint_diff2 : ∀ u ∈ Icc a b, ∫ s in a..u, prim2Right a b g s =
        prim3Left a b g u - prim2Left a b g b * (u - a) -
          (1 / 2 : ℝ) * prim1Left a b g b * ((u - b) ^ 2 - (a - b) ^ 2) := by
      intro u hu
      have hc' : ∫ s in a..u, prim2Right a b g s =
          ∫ s in a..u, ((prim2Left a b g s - prim2Left a b g b) - prim1Left a b g b * (s - b)) := by
        refine intervalIntegral.integral_congr fun s hs' ↦ ?_
        rw [uIcc_of_le hu.1] at hs'
        exact hrel2 s ⟨hs'.1, hs'.2.trans hu.2⟩
      have hterm1 : IntervalIntegrable (fun s ↦ prim2Left a b g s - prim2Left a b g b) volume a u :=
        (((continuousOn_prim2Left a b g hab).intervalIntegrable_of_Icc (μ := volume) hab).mono_set
          (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hu))).sub
          (intervalIntegrable_const (a := a) (b := u) (μ := volume))
      have hterm2 : IntervalIntegrable (fun s ↦ prim1Left a b g b * (s - b)) volume a u :=
        (intervalIntegrable_sub_end a u b).const_mul _
      rw [hc', intervalIntegral.integral_sub hterm1 hterm2,
        intervalIntegral.integral_sub
          (((continuousOn_prim2Left a b g hab).intervalIntegrable_of_Icc (μ := volume) hab).mono_set
            (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hu)))
          (intervalIntegrable_const (a := a) (b := u) (μ := volume)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        integral_sub_end_eq a u b]
      change prim3Left a b g u - (u - a) * prim2Left a b g b -
        prim1Left a b g b * ((u - b) ^ 2 / 2 - (a - b) ^ 2 / 2) = _
      ring
    rw [hsym, hint_diff2 b ⟨hab, le_rfl⟩, hint_diff2 t ht]
    ring
  have h4 : prim4Right a b g a = -(∫ t in a..b, prim3Right a b g t) := by
    dsimp only [prim4Right]; rw [intervalIntegral.integral_symm]
  have hc4 : ∫ t in a..b, prim3Right a b g t =
      ∫ t in a..b, ((prim3Left a b g t - prim3Left a b g b) - prim2Left a b g b * (t - b) -
        (1 / 2 : ℝ) * prim1Left a b g b * (t - b) ^ 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le hab] at ht; exact hrel3 t ht
  rw [h4, hc4]
  have hsq_int : ∫ t in a..b, (t - b) ^ 2 = (b - a) ^ 3 / 3 := by
    have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ (x - b) ^ 3 / 3) ((t - b) ^ 2) t := by
      intro t _
      convert (HasDerivAt.pow ((hasDerivAt_id t).sub_const b) 3).div_const 3 using 1
      · ext x; dsimp
      · simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_sub_end_sq a b b)]
    ring
  have hint4 : ∫ t in a..b, ((prim3Left a b g t - prim3Left a b g b) - prim2Left a b g b * (t - b) -
      (1 / 2 : ℝ) * prim1Left a b g b * (t - b) ^ 2) =
      prim4Left a b g b - prim3Left a b g b * (b - a) +
        (1 / 2 : ℝ) * prim2Left a b g b * (b - a) ^ 2 -
        (1 / 6 : ℝ) * prim1Left a b g b * (b - a) ^ 3 := by
    have hterm1 : IntervalIntegrable (fun t ↦ prim3Left a b g t - prim3Left a b g b) volume a b :=
      ((continuousOn_prim3Left a b g hab).intervalIntegrable_of_Icc hab).sub
        (intervalIntegrable_const (a := a) (b := b) (μ := volume))
    have hterm2 : IntervalIntegrable (fun t ↦ prim2Left a b g b * (t - b)) volume a b :=
      (intervalIntegrable_sub_end a b b).const_mul _
    have hterm3 : IntervalIntegrable
        (fun t ↦ (1 / 2 : ℝ) * prim1Left a b g b * (t - b) ^ 2) volume a b :=
      (intervalIntegrable_sub_end_sq a b b).const_mul _
    rw [intervalIntegral.integral_sub (hterm1.sub hterm2) hterm3,
      intervalIntegral.integral_sub hterm1 hterm2,
      intervalIntegral.integral_sub
        ((continuousOn_prim3Left a b g hab).intervalIntegrable_of_Icc hab)
        (intervalIntegrable_const (a := a) (b := b) (μ := volume)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, integral_sub_end_eq a b b, hsq_int]
    dsimp only [prim4Left]
    ring
  have hj4 : IntervalIntegrable (fun x : ℝ ↦ (1 / 6 : ℝ) * ((b - x) ^ 3 * (g : ℝ → ℝ) x))
      volume a b :=
    (intervalIntegrable_poly_mul a b g ((continuous_const.sub continuous_id).pow 3) h1).const_mul _
  have hj3 : IntervalIntegrable
      (fun x : ℝ ↦ (b - a) * ((1 / 2 : ℝ) * ((b - x) ^ 2 * (g : ℝ → ℝ) x))) volume a b :=
    (intervalIntegrable_poly_mul a b g ((continuous_const.sub continuous_id).pow 2) h1).const_mul _
      |>.const_mul _
  have hj2 : IntervalIntegrable
      (fun x : ℝ ↦ (b - a) ^ 2 * ((1 / 2 : ℝ) * ((b - x) * (g : ℝ → ℝ) x))) volume a b :=
    (intervalIntegrable_poly_mul a b g (continuous_const.sub continuous_id) h1).const_mul _
      |>.const_mul _
  have hj1 : IntervalIntegrable (fun x : ℝ ↦ (b - a) ^ 3 * ((1 / 6 : ℝ) * (g : ℝ → ℝ) x))
      volume a b :=
    (h1.const_mul _).const_mul _
  have h4L := prim4Left_end_b a b g hab
  have h3L := prim3Left_end_b a b g hab
  have h2L := prim2Left_end_b a b g hab
  have h1L := prim1Left_end_b a b g
  rw [hint4, h4L, h3L, h2L, h1L,
    mul_comm _ (b - a), mul_comm _ ((b - a) ^ 2), mul_comm _ ((b - a) ^ 3),
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hj4 hj3,
    ← intervalIntegral.integral_add (hj4.sub hj3) hj2,
    ← intervalIntegral.integral_sub ((hj4.sub hj3).add hj2) hj1,
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ by ring

end IteratedPrimitives

end

end Papers.arxiv_2105_08439

end
