module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cutler, Dmitriy Drusvyatskiy, Zaid
   Harchaoui, "Stochastic Optimization under Distributional Drift", arXiv:2108.07356,
   https://arxiv.org/abs/2108.07356. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Filtration

/-!
# Generalized Freedman Inequality Consequence (`arxiv-2108.07356`)

Formalizes the generalized Freedman tail bound (`Theorem 37` / `thmfreed`, originally from
Harvey, Liaw, Plan, and Randhawa 2019, Lemma C.3) for Joshua Cutler, Dmitriy Drusvyatskiy, and
Zaid Harchaoui, *Stochastic Optimization under Distributional Drift* (`arXiv:2108.07356`,
JMLR 24(147):1–56, 2023), proved under standard Lean axioms.

## Main declarations

* `lintegral_mul_le_of_setLIntegral_le`: tower multiplication monotonicity for `ℝ≥0∞`-valued
  Lebesgue integrals from sub-σ-algebra set-integral bounds.
* `setLIntegral_exp_le_of_condExp_le`: bridge from standard `MeasureTheory.condExp` exponential
  moment bounds to set Lebesgue integral inequalities.
* `freedman_consequence_lintegral`: generalized Freedman tail bound in set Lebesgue integral
  conditional-MGF form.
* `freedman_consequence`: generalized Freedman tail bound in standard `MeasureTheory.condExp` form.

## Source correspondence

From `main.tex` (`arXiv:2108.07356`):

* Section 6.3 (`thmfreed`): `freedman_consequence_lintegral` and `freedman_consequence`, supported
  by `lintegral_mul_le_of_setLIntegral_le` and `setLIntegral_exp_le_of_condExp_le`. Note that
  `freedman_consequence` omits the redundant integrability/centering assumptions on `D` and `δ ∈
  [0, 1]` (which are unused by the exponential supermartingale proof once the conditional MGF
  bound holds for `λ ≥ 0`), and `setLIntegral_exp_le_of_condExp_le` omits integrability of the
  upper bound `exp (λ² V / 2)`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2108_07356

/-! ### Conditional Lebesgue Integral Tower and MGF Bridge Helpers -/

/-- If `m ≤ mΩ`, `W : Ω → ℝ≥0∞` is `m`-measurable, `f, g : Ω → ℝ≥0∞` are a.e.-measurable for
`P`, and `∫⁻ ω in s, f ω ∂P ≤ ∫⁻ ω in s, g ω ∂P` for every `m`-measurable set `s`, then
`∫⁻ ω, W ω * f ω ∂P ≤ ∫⁻ ω, W ω * g ω ∂P`. -/
theorem lintegral_mul_le_of_setLIntegral_le
    {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} (hm : m ≤ mΩ)
    {W f g : Ω → ℝ≥0∞} (hW : Measurable[m] W) (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hfg : ∀ s : Set Ω, MeasurableSet[m] s → ∫⁻ ω in s, f ω ∂P ≤ ∫⁻ ω in s, g ω ∂P) :
    ∫⁻ ω, W ω * f ω ∂P ≤ ∫⁻ ω, W ω * g ω ∂P := by
  refine @Measurable.ennreal_induction Ω m
    (fun W ↦ ∫⁻ ω, W ω * f ω ∂P ≤ ∫⁻ ω, W ω * g ω ∂P) ?_ ?_ ?_ W hW
  · intro c s hs
    have hind (h : Ω → ℝ≥0∞) :
        (fun ω ↦ (s.indicator fun _ ↦ c) ω * h ω) = s.indicator (fun ω ↦ c * h ω) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    rw [hind f, hind g, lintegral_indicator (hm s hs), lintegral_indicator (hm s hs),
      lintegral_const_mul'' c hf.restrict, lintegral_const_mul'' c hg.restrict]
    exact mul_le_mul_of_nonneg_left (hfg s hs) zero_le
  · intro w₁ w₂ _ hw₁ hw₂ ih₁ ih₂
    have hw₁f : AEMeasurable (fun ω ↦ w₁ ω * f ω) P :=
      (hw₁.mono hm le_rfl).aemeasurable.mul hf
    have hw₁g : AEMeasurable (fun ω ↦ w₁ ω * g ω) P :=
      (hw₁.mono hm le_rfl).aemeasurable.mul hg
    simp only [Pi.add_apply, add_mul]
    rw [lintegral_add_left' hw₁f, lintegral_add_left' hw₁g]
    exact add_le_add ih₁ ih₂
  · intro w hw hmono ih
    have hwf : ∀ n, AEMeasurable (fun ω ↦ w n ω * f ω) P := fun n ↦
      ((hw n).mono hm le_rfl).aemeasurable.mul hf
    have hwg : ∀ n, AEMeasurable (fun ω ↦ w n ω * g ω) P := fun n ↦
      ((hw n).mono hm le_rfl).aemeasurable.mul hg
    simp only [ENNReal.iSup_mul]
    rw [lintegral_iSup' hwf (ae_of_all P fun ω _ _ hnm ↦ mul_le_mul_of_nonneg_right (hmono hnm ω)
        zero_le),
      lintegral_iSup' hwg (ae_of_all P fun ω _ _ hnm ↦ mul_le_mul_of_nonneg_right (hmono hnm ω)
        zero_le)]
    exact iSup_mono ih

/-- On a finite measure space, a `condExp` exponential upper bound
`P[exp (lam * D) | m] ≤ᵐ[P] exp (lam ^ 2 * V / 2)` implies the set Lebesgue integral bound on every
`m`-measurable set `s`, without requiring integrability of `exp (lam ^ 2 * V / 2)`. -/
theorem setLIntegral_exp_le_of_condExp_le
    {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    (hm : m ≤ mΩ) {lam : ℝ} {D V : Ω → ℝ}
    (hf_int : Integrable (fun ω ↦ Real.exp (lam * D ω)) P)
    (hce : P[fun ω ↦ Real.exp (lam * D ω) | m] ≤ᵐ[P]
      fun ω ↦ Real.exp (lam ^ 2 * V ω / 2))
    {s : Set Ω} (hs : MeasurableSet[m] s) :
    ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam * D ω)) ∂P ≤
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam ^ 2 * V ω / 2)) ∂P := by
  let f : Ω → ℝ := fun ω ↦ Real.exp (lam * D ω)
  have hf_nn : 0 ≤ᵐ[P] f := ae_of_all P fun ω ↦ (Real.exp_pos _).le
  have hce_nn : 0 ≤ᵐ[P] P[f | m] := condExp_nonneg hf_nn
  have hset_eq : ∫ ω in s, (P[f | m]) ω ∂P = ∫ ω in s, f ω ∂P :=
    setIntegral_condExp hm hf_int hs
  have hlint_eq :
      ∫⁻ ω in s, ENNReal.ofReal (f ω) ∂P =
        ∫⁻ ω in s, ENNReal.ofReal ((P[f | m]) ω) ∂P := by
    have h1 := ofReal_integral_eq_lintegral_ofReal (hf_int.integrableOn (s := s))
      (ae_restrict_of_ae hf_nn)
    have h2 := ofReal_integral_eq_lintegral_ofReal (integrable_condExp.integrableOn (s := s))
      (ae_restrict_of_ae hce_nn)
    rw [← h1, ← h2, hset_eq]
  rw [hlint_eq]
  exact setLIntegral_mono_ae' (hm s hs) (hce.mono fun ω hω _ ↦ ENNReal.ofReal_le_ofReal hω)

/-! ### Generalized Freedman Tail Bound -/

/-- Generalized Freedman tail bound in set Lebesgue integral conditional-MGF form: if `(D i)` is
`ℱ (i + 1)`-measurable, `(V i)` is nonnegative and `ℱ i`-measurable, each `D i` satisfies the
one-sided conditional MGF inequality `∫⁻ in s, ofReal (exp (lam * D i)) ≤ ∫⁻ in s, ofReal (exp
(lam^2 * V i / 2))` for `lam ≥ 0` and `s` `ℱ i`-measurable, and
`1 - δ ≤ P.real {ω | ∑ V_i ≤ ∑ α_i D_i + β}` for `α_i ≥ 0` and `β ≥ 0`, then for all `τ > 0`,
`P.real {ω | τ ≤ ∑ D_i} ≤ δ + exp (-(τ / (4 * αMax + 8 * β / τ)))`. -/
theorem freedman_consequence_lintegral
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {D V : ℕ → Ω → ℝ} {α : ℕ → ℝ} {β δ τ : ℝ}
    (hD_meas : ∀ i ≤ n, Measurable[ℱ (i + 1)] (D i))
    (hV_nn : ∀ i ≤ n, ∀ ω, 0 ≤ V i ω)
    (hV_meas : ∀ i ≤ n, Measurable[ℱ i] (V i))
    (hMGF : ∀ i ≤ n, ∀ lam : ℝ, 0 ≤ lam → ∀ s : Set Ω, MeasurableSet[ℱ i] s →
      ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam * D i ω)) ∂P ≤
        ∫⁻ ω in s, ENNReal.ofReal (Real.exp (lam ^ 2 * V i ω / 2)) ∂P)
    (hα_nn : ∀ i ≤ n, 0 ≤ α i)
    (hβ_nn : 0 ≤ β)
    (hE : 1 - δ ≤ P.real
      {ω | ∑ i ∈ Finset.range (n + 1), V i ω ≤
        ∑ i ∈ Finset.range (n + 1), α i * D i ω + β})
    (hτ : 0 < τ) :
    let αMax := (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩ α
    P.real {ω | τ ≤ ∑ i ∈ Finset.range (n + 1), D i ω} ≤
      δ + Real.exp (-(τ / (4 * αMax + 8 * β / τ))) := by
  intro αMax
  set A : Set Ω := {ω | τ ≤ ∑ i ∈ Finset.range (n + 1), D i ω}
  set E : Set Ω :=
    {ω | ∑ i ∈ Finset.range (n + 1), V i ω ≤ ∑ i ∈ Finset.range (n + 1), α i * D i ω + β}
  have hαMax_nn : 0 ≤ αMax :=
    le_trans (hα_nn 0 (Nat.zero_le n))
      (Finset.le_sup' α (Finset.mem_range.2 (Nat.succ_pos n)))
  have hden_nn : 0 ≤ 4 * αMax + 8 * β / τ := by positivity
  have hδ_nn : 0 ≤ δ := by
    have hE1 : P.real E ≤ 1 := measureReal_le_one
    linarith
  by_cases hden_zero : 4 * αMax + 8 * β / τ = 0
  · rw [hden_zero, div_zero, neg_zero, Real.exp_zero]
    exact le_trans measureReal_le_one (by linarith)
  · have hden_pos : 0 < 4 * αMax + 8 * β / τ :=
      lt_of_le_of_ne hden_nn (Ne.symm hden_zero)
    set M : ℝ := 2 * αMax + 4 * β / τ
    have hden_eq : 4 * αMax + 8 * β / τ = 2 * M := by dsimp only [M]; ring
    have hM_pos : 0 < M := by linarith [hden_pos, hden_eq]
    set r : ℝ := 1 / M
    set s : ℝ := 2 * r ^ 2
    have hr_pos : 0 < r := one_div_pos.2 hM_pos
    have hs_pos : 0 < s := by positivity
    let lam : ℕ → ℝ := fun i ↦ r + s * α i
    have hlam_nn : ∀ i ≤ n, 0 ≤ lam i := fun i hi ↦ by
      dsimp only [lam]
      exact add_nonneg hr_pos.le (mul_nonneg hs_pos.le (hα_nn i hi))
    have hlam_sq : ∀ i ≤ n, lam i ^ 2 / 2 ≤ s := fun i hi ↦ by
      have hα_le : α i ≤ αMax :=
        Finset.le_sup' α (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      have h2rα : 2 * r * α i ≤ 1 := by
        rw [show 2 * r * α i = (2 * α i) / M by dsimp only [r]; ring]
        rw [div_le_one hM_pos]
        change 2 * α i ≤ 2 * αMax + 4 * β / τ
        linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hβ_nn) hτ.le]
      have hsα : s * α i ≤ r := by
        dsimp only [s]
        nlinarith [hr_pos]
      have hlam_le : lam i ≤ 2 * r := by dsimp only [lam]; linarith
      have hsq : lam i ^ 2 ≤ (2 * r) ^ 2 :=
        sq_le_sq' (by linarith [hlam_nn i hi, hr_pos]) hlam_le
      dsimp only [s]
      linarith
    let Z : ℕ → Ω → ℝ≥0∞ := fun k ω ↦
      ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range k, (lam i * D i ω - s * V i ω)))
    have hZ_meas : ∀ k ≤ n + 1, Measurable[ℱ k] (Z k) := fun k hk ↦ by
      let _ : MeasurableSpace Ω := ℱ k
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
      refine Finset.measurable_sum (Finset.range k) fun i hi ↦ ?_
      have hik : i < k := Finset.mem_range.1 hi
      have hDi : Measurable[ℱ k] (D i) :=
        (hD_meas i (by omega)).mono (ℱ.mono (by omega)) le_rfl
      have hVi : Measurable[ℱ k] (V i) :=
        (hV_meas i (by omega)).mono (ℱ.mono (by omega)) le_rfl
      exact (measurable_const.mul hDi).sub (measurable_const.mul hVi)
    have hZ_int : ∀ k ≤ n + 1, ∫⁻ ω, Z k ω ∂P ≤ 1 := by
      intro k hk
      induction k with
      | zero =>
          simp [Z]
      | succ k ih =>
          have hk_le_n : k ≤ n := Nat.lt_succ_iff.1 hk
          let W : Ω → ℝ≥0∞ := fun ω ↦ Z k ω * ENNReal.ofReal (Real.exp (-s * V k ω))
          have hW_meas : Measurable[ℱ k] W := by
            let _ : MeasurableSpace Ω := ℱ k
            refine (hZ_meas k (Nat.le_succ_of_le hk_le_n)).mul ?_
            exact ENNReal.measurable_ofReal.comp
              (Real.continuous_exp.measurable.comp (measurable_const.mul (hV_meas k hk_le_n)))
          let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (lam k * D k ω))
          let g : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (lam k ^ 2 * V k ω / 2))
          have hf_meas : Measurable f :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul ((hD_meas k hk_le_n).mono (ℱ.le (k + 1)) le_rfl)))
          have hg_meas : Measurable g :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul ((hV_meas k hk_le_n).mono (ℱ.le k) le_rfl) |>.div_const 2))
          have hZ_eq : ∀ ω, Z (k + 1) ω = W ω * f ω := fun ω ↦ by
            simp only [Z, W, f, Finset.sum_range_succ,
              ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2
            ring
          have hstep : ∫⁻ ω, Z (k + 1) ω ∂P ≤ ∫⁻ ω, W ω * g ω ∂P := by
            simp_rw [hZ_eq]
            exact lintegral_mul_le_of_setLIntegral_le (ℱ.le k) hW_meas hf_meas.aemeasurable
              hg_meas.aemeasurable (hMGF k hk_le_n (lam k) (hlam_nn k hk_le_n))
          have hWg_le : ∀ ω, W ω * g ω ≤ Z k ω := fun ω ↦ by
            simp only [W, g]
            rw [mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            have hexp_le : Real.exp (-s * V k ω + lam k ^ 2 * V k ω / 2) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              have hcoef : -s + lam k ^ 2 / 2 ≤ 0 := by linarith [hlam_sq k hk_le_n]
              have hprod := mul_nonpos_of_nonpos_of_nonneg hcoef (hV_nn k hk_le_n ω)
              linarith
            calc Z k ω * ENNReal.ofReal (Real.exp (-s * V k ω + lam k ^ 2 * V k ω / 2))
                ≤ Z k ω * ENNReal.ofReal 1 := by gcongr
              _ = Z k ω := by simp
          exact hstep.trans ((lintegral_mono hWg_le).trans (ih (Nat.le_succ_of_le hk_le_n)))
    have hSD_meas : Measurable (fun ω ↦ ∑ i ∈ Finset.range (n + 1), D i ω) :=
      Finset.measurable_sum (Finset.range (n + 1)) fun i hi ↦
        (hD_meas i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).mono (ℱ.le (i + 1)) le_rfl
    have hSV_meas : Measurable (fun ω ↦ ∑ i ∈ Finset.range (n + 1), V i ω) :=
      Finset.measurable_sum (Finset.range (n + 1)) fun i hi ↦
        (hV_meas i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).mono (ℱ.le i) le_rfl
    have hSαD_meas : Measurable (fun ω ↦ ∑ i ∈ Finset.range (n + 1), α i * D i ω + β) :=
      (Finset.measurable_sum (Finset.range (n + 1)) fun i hi ↦
        measurable_const.mul ((hD_meas i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).mono
          (ℱ.le (i + 1)) le_rfl)).add measurable_const
    have hA_meas : MeasurableSet A := measurableSet_le measurable_const hSD_meas
    have hE_meas : MeasurableSet E := measurableSet_le hSV_meas hSαD_meas
    set c : ℝ := τ / (4 * αMax + 8 * β / τ)
    have hc_le : c ≤ r * τ - s * β := by
      have hdiff : (r * τ - s * β) - c = αMax * τ / M ^ 2 := by
        dsimp only [c, r, s]
        rw [hden_eq]
        have hM_ne : M ≠ 0 := hM_pos.ne'
        have hτ_ne : τ ≠ 0 := hτ.ne'
        have hMτ : M * τ - 4 * β = 2 * αMax * τ := by
          dsimp only [M]
          field_simp [hτ_ne]
          ring
        calc (1 / M * τ - 2 * (1 / M) ^ 2 * β) - τ / (2 * M)
            = (M * τ - 4 * β) / (2 * M ^ 2) := by field_simp [hM_ne]; ring
          _ = (2 * αMax * τ) / (2 * M ^ 2) := by rw [hMτ]
          _ = αMax * τ / M ^ 2 := by
              rw [show (2 : ℝ) * αMax * τ = 2 * (αMax * τ) by ring,
                mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      have hpos_diff : 0 ≤ αMax * τ / M ^ 2 := by positivity
      linarith
    have hZ_on_AE : ∀ ω ∈ A ∩ E, ENNReal.ofReal (Real.exp c) ≤ Z (n + 1) ω := by
      intro ω ⟨hωA, hωE⟩
      simp only [A, Set.mem_ofPred_eq] at hωA
      simp only [E, Set.mem_ofPred_eq] at hωE
      have hexp_ge :
          c ≤ ∑ i ∈ Finset.range (n + 1), (lam i * D i ω - s * V i ω) := by
        have hsum_id :
            ∑ i ∈ Finset.range (n + 1), (lam i * D i ω - s * V i ω) =
              r * ∑ i ∈ Finset.range (n + 1), D i ω +
                s * (∑ i ∈ Finset.range (n + 1), α i * D i ω -
                  ∑ i ∈ Finset.range (n + 1), V i ω) := by
          simp only [lam, Finset.sum_sub_distrib, Finset.mul_sum, mul_sub]
          have h1 :
              ∑ i ∈ Finset.range (n + 1), (r + s * α i) * D i ω =
                ∑ i ∈ Finset.range (n + 1), r * D i ω +
                  ∑ i ∈ Finset.range (n + 1), s * (α i * D i ω) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
          rw [h1]
          ring
        have hr_ge : r * τ ≤ r * ∑ i ∈ Finset.range (n + 1), D i ω :=
          mul_le_mul_of_nonneg_left hωA hr_pos.le
        have hs_ge :
            s * (-β) ≤
              s * (∑ i ∈ Finset.range (n + 1), α i * D i ω -
                ∑ i ∈ Finset.range (n + 1), V i ω) :=
          mul_le_mul_of_nonneg_left (by linarith) hs_pos.le
        linarith
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp_ge)
    have hP_AE_enn : ENNReal.ofReal (Real.exp c) * P (A ∩ E) ≤ 1 := by
      calc ENNReal.ofReal (Real.exp c) * P (A ∩ E)
          = ∫⁻ _ in A ∩ E, ENNReal.ofReal (Real.exp c) ∂P := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ ω in A ∩ E, Z (n + 1) ω ∂P := setLIntegral_mono' (hA_meas.inter hE_meas) hZ_on_AE
        _ ≤ ∫⁻ ω, Z (n + 1) ω ∂P := setLIntegral_le_lintegral _ _
        _ ≤ 1 := hZ_int (n + 1) le_rfl
    have hP_AE_real : P.real (A ∩ E) ≤ Real.exp (-c) := by
      have htoReal := ENNReal.toReal_mono ENNReal.one_ne_top hP_AE_enn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos c).le,
        ENNReal.toReal_one] at htoReal
      change Real.exp c * P.real (A ∩ E) ≤ 1 at htoReal
      rw [Real.exp_neg, ← inv_mul_cancel_left₀ (Real.exp_pos c).ne' (P.real (A ∩ E))]
      calc (Real.exp c)⁻¹ * (Real.exp c * P.real (A ∩ E))
          ≤ (Real.exp c)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left htoReal (inv_nonneg.2 (Real.exp_pos c).le)
        _ = (Real.exp c)⁻¹ := mul_one _
    have hP_Ec : P.real Eᶜ ≤ δ := by
      rw [measureReal_compl hE_meas, probReal_univ]
      linarith
    have hA_sub : A ⊆ (A ∩ E) ∪ Eᶜ := fun ω hω ↦ by
      by_cases hEω : ω ∈ E
      · exact Or.inl ⟨hω, hEω⟩
      · exact Or.inr hEω
    have hP_A : P.real A ≤ P.real (A ∩ E) + P.real Eᶜ :=
      (measureReal_mono hA_sub).trans (measureReal_union_le _ _)
    have hfinal : P.real A ≤ δ + Real.exp (-c) := by linarith
    exact hfinal

/-- Generalized Freedman tail bound in standard `MeasureTheory.condExp` form.

Note: compared with the paper statement, this formulation omits the redundant integrability and
conditional-centering assumptions on `D i` and `δ ∈ [0, 1]` (since the exponential supermartingale
proof uses only the one-sided conditional MGF bound for `λ ≥ 0`), while explicitly guarding
`hMGF` with `hMGF_int` against Mathlib's non-integrability totalization of `condExp`. -/
theorem freedman_consequence
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {n : ℕ} {D V : ℕ → Ω → ℝ} {α : ℕ → ℝ} {β δ τ : ℝ}
    (hD_meas : ∀ i ≤ n, Measurable[ℱ (i + 1)] (D i))
    (hV_nn : ∀ i ≤ n, ∀ ω, 0 ≤ V i ω)
    (hV_meas : ∀ i ≤ n, Measurable[ℱ i] (V i))
    (hMGF_int : ∀ i ≤ n, ∀ lam : ℝ, 0 ≤ lam →
      Integrable (fun ω ↦ Real.exp (lam * D i ω)) P)
    (hMGF : ∀ i ≤ n, ∀ lam : ℝ, 0 ≤ lam →
      P[fun ω ↦ Real.exp (lam * D i ω) | ℱ i] ≤ᵐ[P]
        fun ω ↦ Real.exp (lam ^ 2 * V i ω / 2))
    (hα_nn : ∀ i ≤ n, 0 ≤ α i)
    (hβ_nn : 0 ≤ β)
    (hE : 1 - δ ≤ P.real
      {ω | ∑ i ∈ Finset.range (n + 1), V i ω ≤
        ∑ i ∈ Finset.range (n + 1), α i * D i ω + β})
    (hτ : 0 < τ) :
    let αMax := (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩ α
    P.real {ω | τ ≤ ∑ i ∈ Finset.range (n + 1), D i ω} ≤
      δ + Real.exp (-(τ / (4 * αMax + 8 * β / τ))) := by
  refine freedman_consequence_lintegral hD_meas hV_nn hV_meas ?_ hα_nn hβ_nn hE hτ
  intro i hi lam hlam s hs
  exact setLIntegral_exp_le_of_condExp_le (ℱ.le i)
    (hMGF_int i hi lam hlam) (hMGF i hi lam hlam) hs

end Papers.arxiv_2108_07356
