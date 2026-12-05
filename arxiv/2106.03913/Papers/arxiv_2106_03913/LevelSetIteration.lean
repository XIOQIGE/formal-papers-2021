module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Guo, Duong H. Phong, Freid Tong,
   "Stability estimates for the complex Monge-Ampère and Hessian equations", arXiv:2106.03913,
   https://arxiv.org/abs/2106.03913, DOI: https://doi.org/10.1007/s00526-022-02344-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_03913.AuxiliaryMA

import Mathlib.Analysis.MeanInequalities

/-!
# Generalized Young–Hölder Energy Bounds and Level-Set Iteration (`arXiv:2106.03913`, Section 3)

Formalizes the generalized Young–Hölder energy estimates and geometric level-set iteration of
Guo–Phong–Tong
(`arXiv:2106.03913`, Section 3, lines 472–665):

1. Additive normalization shift `shiftBySupOne u = u - (sup_M u + 1)` and weighted sublevel measure
   $\phi(s) = \frac{c_t^{n/k}}{V_t} \int_{\Omega_s} e^{\frac{n}{k}h}\,d\mu_\omega$.
2. Step inequality $s' \phi(s + s') \le A_s$ and uniform energy cap $A_s \le \beta_0 \phi(0)$.
3. Elementary generalized Young's inequality for $\eta(x) = (\log(e + x))^p$ and Hölder's
   inequality yielding $A_s \le B_0 \phi(s)^{1 + \delta_0}$ with $\delta_0 = \frac{p - n}{p n}$.
4. Geometric level-set iteration `levelset_iteration_vanishes` showing
   $\phi(2 B_0 \phi(0)^{\delta_0} / (1 - 2^{-\delta_0})) = 0$ when
   $B_0 \phi(0)^{\delta_0} \le 1/2$.

## Main declarations

* `Papers.arxiv_2106_03913.shiftBySupOne` and
  `Papers.arxiv_2106_03913.shiftBySupOne_properties`:
  additive normalization shift preserving PDE solutions and supremum difference normalization.
* `Papers.arxiv_2106_03913.gptSublevelMass`: weighted sublevel measure $\phi(s)$.
* `Papers.arxiv_2106_03913.mul_gptSublevelMass_add_le_gptEnergy`: step inequality
  $s' \phi(s + s') \le A_s$.
* `Papers.arxiv_2106_03913.young_log_rpow_exp_bound` and
  `Papers.arxiv_2106_03913.gpt_energy_le_sublevelMass_rpow`: equations `\label{eqn:final 1}` and
  `\label{eqn:1.21}`.
* `Papers.arxiv_2106_03913.levelset_iteration_vanishes`: geometric level-set iteration
  `\label{eqn:iteration}`.

## Source correspondence

* `main.tex` (`arXiv:2106.03913`): Section 3, lines 472–665,
  `\label{eqn:iteration}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle Filter Finset MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2106_03913

/-! ### Part 1: Additive Normalization Shift and Weighted Sublevel Measure $\phi(s)$ -/

section NormalizationAndIteration

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private lemma continuous_gptSurplus (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ) :
    Continuous (gptSurplus u v β₀ r s) := by
  rw [show gptSurplus u v β₀ r s =
      fun x ↦ -v x + (1 - r) * u x - 3 * β₀ * r - s from funext fun _ ↦ gptSurplus_def _ _ _ _ _ _]
  exact ((v.contMDiff.continuous.neg.add
    (continuous_const.mul u.contMDiff.continuous)).sub continuous_const).sub continuous_const

/-- Additive shift `u - const (sSup (Set.range u) + 1)` (`main.tex` line 400). -/
def shiftBySupOne (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  u - ContMDiffMap.const (sSup (Set.range u) + 1)

/-- Shifting `u` and `v` by `sSup u + 1` preserves `u - v`, `{v < u}`, `IsSupDiffNormalized`,
`IsKHessianDensitySol`, and yields `1 - (β₀ + 2) ≤ u₁ ≤ 0` and `-(2 * β₀ + 2) ≤ v₁ ≤ 2 * β₀ + 2`. -/
theorem shiftBySupOne_properties [MeasurableSpace M] [CompactSpace M]
    [Nonempty M] {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (χ : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) (k : ℕ)
    (u v f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {β₀ : ℝ}
    (hu_sol : IsKHessianDensitySol hω hn χ t k u f)
    (hv_sol : IsKHessianDensitySol hω hn χ t k v h)
    (hnorm : IsSupDiffNormalized u v)
    (hu_osc : oscillationOn u ≤ β₀) (hv_osc : oscillationOn v ≤ β₀) :
    let u₁ := shiftBySupOne u
    let v₁ := shiftBySupOne u - (u - v)
    IsKHessianDensitySol hω hn χ t k u₁ f ∧
      IsKHessianDensitySol hω hn χ t k v₁ h ∧
      IsSupDiffNormalized u₁ v₁ ∧
      (∀ x : M, u₁ x - v₁ x = u x - v x) ∧
      ({y : M | v₁ y < u₁ y} = {y : M | v y < u y}) ∧
      (∀ x : M, 1 - (β₀ + 2) ≤ u₁ x ∧ u₁ x ≤ 0) ∧
      (∀ x : M, -(2 * β₀ + 2) ≤ v₁ x ∧ v₁ x ≤ 2 * β₀ + 2) := by
  intro u₁ v₁
  have hdiff_eq : ∀ x : M, u₁ x - v₁ x = u x - v x := fun x ↦ by
    change u x - (sSup (Set.range u) + 1) - (u x - (sSup (Set.range u) + 1) - (u x - v x)) =
      u x - v x
    ring
  have hv₁_shift : v₁ = v - ContMDiffMap.const (sSup (Set.range u) + 1) := by
    ext x
    change u x - (sSup (Set.range u) + 1) - (u x - v x) = v x - (sSup (Set.range u) + 1)
    ring
  have hu₁_form : (degeneratingForm χ «ω» t).perturbedForm u₁ =
      (degeneratingForm χ «ω» t).perturbedForm u := by
    dsimp only [u₁, shiftBySupOne]
    rw [SmoothTwoForm.perturbedForm_def, SmoothTwoForm.perturbedForm_def,
      map_sub, realIDelDelBar_const, sub_zero]
  have hv₁_form : (degeneratingForm χ «ω» t).perturbedForm v₁ =
      (degeneratingForm χ «ω» t).perturbedForm v := by
    rw [hv₁_shift, SmoothTwoForm.perturbedForm_def, SmoothTwoForm.perturbedForm_def,
      map_sub, realIDelDelBar_const, sub_zero]
  have hu₁_sol : IsKHessianDensitySol hω hn χ t k u₁ f := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [hu₁_form]; exact hu_sol.1
    · rw [hu₁_form]; exact hu_sol.2 x
  have hv₁_sol : IsKHessianDensitySol hω hn χ t k v₁ h := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [hv₁_form]; exact hv_sol.1
    · rw [hv₁_form]; exact hv_sol.2 x
  have hnorm₁ : IsSupDiffNormalized u₁ v₁ := by
    rw [IsSupDiffNormalized_def] at hnorm ⊢
    have hr1 : (Set.range fun x : M ↦ u₁ x - v₁ x) = Set.range fun x : M ↦ u x - v x := by
      ext z; simp [hdiff_eq]
    have hr2 : (Set.range fun x : M ↦ v₁ x - u₁ x) = Set.range fun x : M ↦ v x - u x := by
      ext z; simp [show ∀ x : M, v₁ x - u₁ x = v x - u x from fun x ↦ by linarith [hdiff_eq x]]
    rw [hr1, hr2, hnorm]
  have hsub_eq : {y : M | v₁ y < u₁ y} = {y : M | v y < u y} := by
    ext y; simp only [Set.mem_ofPred_eq]
    constructor <;> intro hy <;> linarith [hdiff_eq y]
  have hu_bdd : BddAbove (Set.range u) ∧ BddBelow (Set.range u) :=
    ⟨(isCompact_range u.contMDiff.continuous).bddAbove,
     (isCompact_range u.contMDiff.continuous).bddBelow⟩
  have hv_bdd : BddAbove (Set.range v) ∧ BddBelow (Set.range v) :=
    ⟨(isCompact_range v.contMDiff.continuous).bddAbove,
     (isCompact_range v.contMDiff.continuous).bddBelow⟩
  have hu₁_bounds : ∀ x : M, 1 - (β₀ + 2) ≤ u₁ x ∧ u₁ x ≤ 0 := fun x ↦ by
    have hle : u x ≤ sSup (Set.range u) := le_csSup hu_bdd.1 ⟨x, rfl⟩
    have hge : sInf (Set.range u) ≤ u x := csInf_le hu_bdd.2 ⟨x, rfl⟩
    change 1 - (β₀ + 2) ≤ u x - (sSup (Set.range u) + 1) ∧ u x - (sSup (Set.range u) + 1) ≤ 0
    rw [oscillationOn_def] at hu_osc
    constructor <;> linarith
  have hex_le : ∃ y₀ : M, v₁ y₀ ≤ u₁ y₀ := by
    by_contra hall
    push Not at hall
    have hcont : Continuous (fun x : M ↦ v₁ x - u₁ x) :=
      v₁.contMDiff.continuous.sub u₁.contMDiff.continuous
    obtain ⟨x_min, _, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    set δ := v₁ x_min - u₁ x_min
    have hδ_pos : 0 < δ := sub_pos.mpr (hall x_min)
    have hsup1 : sSup (Set.range fun x : M ↦ u₁ x - v₁ x) ≤ -δ := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      have := hmin (Set.mem_univ x)
      change δ ≤ v₁ x - u₁ x at this
      linarith
    have hsup2 : δ ≤ sSup (Set.range fun x : M ↦ v₁ x - u₁ x) :=
      le_csSup (isCompact_range hcont).bddAbove ⟨x_min, rfl⟩
    rw [IsSupDiffNormalized_def] at hnorm₁
    linarith
  have hex_ge : ∃ z₀ : M, u₁ z₀ ≤ v₁ z₀ := by
    by_contra hall
    push Not at hall
    have hcont : Continuous (fun x : M ↦ u₁ x - v₁ x) :=
      u₁.contMDiff.continuous.sub v₁.contMDiff.continuous
    obtain ⟨x_min, _, hmin⟩ :=
      isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
    set δ := u₁ x_min - v₁ x_min
    have hδ_pos : 0 < δ := sub_pos.mpr (hall x_min)
    have hsup1 : sSup (Set.range fun x : M ↦ v₁ x - u₁ x) ≤ -δ := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      have := hmin (Set.mem_univ x)
      change δ ≤ u₁ x - v₁ x at this
      linarith
    have hsup2 : δ ≤ sSup (Set.range fun x : M ↦ u₁ x - v₁ x) :=
      le_csSup (isCompact_range hcont).bddAbove ⟨x_min, rfl⟩
    rw [IsSupDiffNormalized_def] at hnorm₁
    linarith
  obtain ⟨y₀, hy₀⟩ := hex_le
  obtain ⟨z₀, hz₀⟩ := hex_ge
  have hv₁_bounds : ∀ x : M, -(2 * β₀ + 2) ≤ v₁ x ∧ v₁ x ≤ 2 * β₀ + 2 := fun x ↦ by
    have hle : v x ≤ sSup (Set.range v) := le_csSup hv_bdd.1 ⟨x, rfl⟩
    have hge : sInf (Set.range v) ≤ v x := csInf_le hv_bdd.2 ⟨x, rfl⟩
    have hy₀_ge : sInf (Set.range v) ≤ v y₀ := csInf_le hv_bdd.2 ⟨y₀, rfl⟩
    have hz₀_le : v z₀ ≤ sSup (Set.range v) := le_csSup hv_bdd.1 ⟨z₀, rfl⟩
    have hy₀_v : v y₀ - (sSup (Set.range u) + 1) ≤ 0 := by
      have h1 : v₁ y₀ ≤ 0 := hy₀.trans (hu₁_bounds y₀).2
      rw [hv₁_shift] at h1
      exact h1
    have hz₀_v : 1 - (β₀ + 2) ≤ v z₀ - (sSup (Set.range u) + 1) := by
      have h1 : 1 - (β₀ + 2) ≤ v₁ z₀ := (hu₁_bounds z₀).1.trans hz₀
      rw [hv₁_shift] at h1
      exact h1
    have hv_osc' : sSup (Set.range v) - sInf (Set.range v) ≤ β₀ := by
      rw [oscillationOn_def] at hv_osc
      exact hv_osc
    have hβ₀_nn : 0 ≤ β₀ := by linarith
    rw [hv₁_shift]
    change -(2 * β₀ + 2) ≤ v x - (sSup (Set.range u) + 1) ∧
      v x - (sSup (Set.range u) + 1) ≤ 2 * β₀ + 2
    constructor <;> linarith
  exact ⟨hu₁_sol, hv₁_sol, hnorm₁, hdiff_eq, hsub_eq, hu₁_bounds, hv₁_bounds⟩

/-- Weighted sublevel measure $\phi(s) = \frac{c_t^{n/k}}{V_t} \int_{\Omega_s} e^{\frac{n}{k} h}
\, d\mu_\omega$ (`main.tex` line 600). -/
def gptSublevelMass [MeasurableSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (χ : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) (k : ℕ)
    (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ) : ℝ :=
  (kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t) *
    ∫ x in gptSublevel u v β₀ r s, Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure

/-- Definitional unfolding of `gptSublevelMass`. -/
theorem gptSublevelMass_def [MeasurableSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (χ : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) (k : ℕ)
    (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ) :
    gptSublevelMass hω hn χ t k u v h β₀ r s =
      (kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t) *
        ∫ x in gptSublevel u v β₀ r s, Real.exp (((n : ℝ) / (k : ℝ)) * h x)
          ∂hω.kahlerVolMeasure := rfl

/-- Nonnegativity of `gptSublevelMass`. -/
theorem gptSublevelMass_nonneg [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [Nonempty M] {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht0 : 0 < t) (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ) :
    0 ≤ gptSublevelMass hω hn χ t k u v h β₀ r s := by
  have hct_pos := kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
  have hVt_pos := kahlerFamilyVol_pos hω hn hχ_closed hχ_inv hχ_nn ht0
  unfold gptSublevelMass
  refine mul_nonneg (by positivity) ?_
  refine setIntegral_nonneg (measurableSet_gptSublevel u v β₀ r s) fun x _ ↦ Real.exp_nonneg _

/-- Antitonicity of `gptSublevelMass` in `s`: if `s₁ ≤ s₂`, then `φ(s₂) ≤ φ(s₁)`. -/
theorem gptSublevelMass_anti [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    [Nonempty M] {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht0 : 0 < t) (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r : ℝ)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    gptSublevelMass hω hn χ t k u v h β₀ r s₂ ≤ gptSublevelMass hω hn χ t k u v h β₀ r s₁ := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  have hct_pos := kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
  have hVt_pos := kahlerFamilyVol_pos hω hn hχ_closed hχ_inv hχ_nn ht0
  have heh_int : Integrable (fun x : M ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x))
      hω.kahlerVolMeasure :=
    (Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold gptSublevelMass
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_set heh_int.integrableOn (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
    (Eventually.of_forall (gptSublevel_anti hs))

private lemma integrable_exp_nk_mul [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    (n k : ℕ) (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    Integrable (fun x : M ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x)) hω.kahlerVolMeasure :=
  (Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma integrable_gptSurplus_mul_exp_nk [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    (n k : ℕ) (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ) :
    Integrable (fun x : M ↦ gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x))
      hω.kahlerVolMeasure :=
  ((continuous_gptSurplus u v β₀ r s).mul
    (Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous)))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Step inequality `s' * φ(s + s') ≤ A_s` for all `s, s' ≥ 0` (`main.tex` line 601). -/
theorem mul_gptSublevelMass_add_le_gptEnergy [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht0 : 0 < t) (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r : ℝ)
    {s s' : ℝ} (hs' : 0 ≤ s') :
    s' * gptSublevelMass hω hn χ t k u v h β₀ r (s + s') ≤
      gptEnergy hω hn χ t k u v h β₀ r s := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  have hct_pos := kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
  have hVt_pos := kahlerFamilyVol_pos hω hn hχ_closed hχ_inv hχ_nn ht0
  have heh_int := integrable_exp_nk_mul hω n k h
  have hwe_int := integrable_gptSurplus_mul_exp_nk hω n k u v h β₀ r s
  unfold gptSublevelMass
  rw [gptEnergy_def]
  set c_mass := kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t
  have hmul : s' * (c_mass *
        ∫ x in gptSublevel u v β₀ r (s + s'),
          Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure) =
      c_mass *
        ∫ x in gptSublevel u v β₀ r (s + s'),
          s' * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure := by
    rw [integral_const_mul]
    ring
  rw [hmul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub : gptSublevel u v β₀ r (s + s') ⊆ gptSublevel u v β₀ r s :=
    gptSublevel_anti (by linarith)
  have h1 : ∫ x in gptSublevel u v β₀ r (s + s'),
        s' * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure ≤
      ∫ x in gptSublevel u v β₀ r (s + s'),
        gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure := by
    refine setIntegral_mono_on (heh_int.const_mul s').integrableOn hwe_int.integrableOn
      (measurableSet_gptSublevel u v β₀ r (s + s')) fun x hx ↦ ?_
    have hx_mem : 0 ≤ gptSurplus u v β₀ r (s + s') x := mem_gptSublevel_iff.mp hx
    have hs'_le : s' ≤ gptSurplus u v β₀ r s x := by
      rw [gptSurplus_def] at hx_mem ⊢; linarith
    exact mul_le_mul_of_nonneg_right hs'_le (Real.exp_nonneg _)
  have h2 : ∫ x in gptSublevel u v β₀ r (s + s'),
        gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure ≤
      ∫ x in gptSublevel u v β₀ r s,
        gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure :=
    setIntegral_mono_set hwe_int.integrableOn
      ((ae_restrict_iff' (measurableSet_gptSublevel u v β₀ r s)).mpr
        (ae_of_all _ fun x hx ↦ mul_nonneg (mem_gptSublevel_iff.mp hx) (Real.exp_nonneg _)))
      (Eventually.of_forall hsub)
  exact h1.trans h2

/-- Upper bound `gptEnergy ≤ β₀ * gptSublevelMass (s = 0)` when `0 ≤ s`, `0 < r ≤ 1`, and
`-\beta_0 \le u \le 0`, `-\beta_0 \le v`. -/
theorem gptEnergy_le_mul_gptSublevelMass_zero [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht0 : 0 < t)
    (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {β₀ r s : ℝ}
    (hβ₀ : 0 ≤ β₀) (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s)
    (hu_hi : ∀ x : M, u x ≤ 0) (hv_lo : ∀ x : M, -β₀ ≤ v x) :
    gptEnergy hω hn χ t k u v h β₀ r s ≤
      β₀ * gptSublevelMass hω hn χ t k u v h β₀ r 0 := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  have hct_pos := kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
  have hVt_pos := kahlerFamilyVol_pos hω hn hχ_closed hχ_inv hχ_nn ht0
  have heh_int := integrable_exp_nk_mul hω n k h
  have hwe_int := integrable_gptSurplus_mul_exp_nk hω n k u v h β₀ r s
  rw [gptEnergy_def]
  unfold gptSublevelMass
  have h1 : ∫ x in gptSublevel u v β₀ r s,
        gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure ≤
      ∫ x in gptSublevel u v β₀ r 0,
        β₀ * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure := by
    have hpt : ∫ x in gptSublevel u v β₀ r s,
          gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure ≤
        ∫ x in gptSublevel u v β₀ r s,
          β₀ * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure := by
      refine setIntegral_mono_on hwe_int.integrableOn (heh_int.const_mul β₀).integrableOn
        (measurableSet_gptSublevel u v β₀ r s) fun x _ ↦ ?_
      have hw_le : gptSurplus u v β₀ r s x ≤ β₀ := by
        rw [gptSurplus_def]
        have h1 := hv_lo x
        have h2 := hu_hi x
        have h3 : (1 - r) * u x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
        nlinarith
      exact mul_le_mul_of_nonneg_right hw_le (Real.exp_nonneg _)
    have hset : ∫ x in gptSublevel u v β₀ r s,
          β₀ * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure ≤
        ∫ x in gptSublevel u v β₀ r 0,
          β₀ * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure :=
      setIntegral_mono_set (heh_int.const_mul β₀).integrableOn
        (ae_of_all _ fun _ ↦ mul_nonneg hβ₀ (Real.exp_nonneg _))
        (Eventually.of_forall (gptSublevel_anti hs))
    exact hpt.trans hset
  rw [integral_const_mul] at h1
  calc (kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t) *
        ∫ x in gptSublevel u v β₀ r s,
          gptSurplus u v β₀ r s x * Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure
      ≤ (kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t) *
          (β₀ * ∫ x in gptSublevel u v β₀ r 0,
            Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = β₀ * ((kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t) *
          ∫ x in gptSublevel u v β₀ r 0,
            Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure) := by ring

/-- **Geometric level-set iteration** (`main.tex` lines 653–663): if `φ : ℝ → ℝ` is antitone and
nonnegative on `[0, ∞)`, `B₀ > 0`, `δ₀ > 0`, `B₀ * φ(0)^δ₀ ≤ 1 / 2`, and
`∀ s ≥ 0, ∀ s' ≥ 0, s' * φ(s + s') ≤ B₀ * φ(s)^(1 + δ₀)`, then for
`S_∞ := 2 * B₀ * φ(0)^δ₀ / (1 - 2 ^ (-δ₀))`, we have `φ(S_∞) = 0`. -/
theorem levelset_iteration_vanishes {φ : ℝ → ℝ}
    (hφ_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ φ s)
    (hφ_anti : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → φ s₂ ≤ φ s₁)
    {B₀ δ₀ : ℝ} (hB₀ : 0 < B₀) (hδ₀ : 0 < δ₀)
    (_hsmall : B₀ * φ 0 ^ δ₀ ≤ 1 / 2)
    (hiter : ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' → s' * φ (s + s') ≤ B₀ * φ s ^ (1 + δ₀)) :
    φ (2 * B₀ * φ 0 ^ δ₀ / (1 - (2 : ℝ) ^ (-δ₀))) = 0 := by
  have h2neg_lt1 : (2 : ℝ) ^ (-δ₀) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hδ₀)
  have hdenom_pos : 0 < 1 - (2 : ℝ) ^ (-δ₀) := sub_pos.mpr h2neg_lt1
  set S_inf : ℝ := 2 * B₀ * φ 0 ^ δ₀ / (1 - (2 : ℝ) ^ (-δ₀))
  have hS_nn : 0 ≤ S_inf := by
    have := Real.rpow_nonneg (hφ_nn 0 le_rfl) δ₀
    positivity
  by_cases hφ0 : φ 0 = 0
  · have hS0 : S_inf = 0 := by
      dsimp only [S_inf]
      rw [hφ0, Real.zero_rpow hδ₀.ne', mul_zero, zero_div]
    rw [hS0, hφ0]
  · have hφ0_pos : 0 < φ 0 := lt_of_le_of_ne (hφ_nn 0 le_rfl) (Ne.symm hφ0)
    let Δ : ℕ → ℝ := fun i ↦ 2 * B₀ * ((2 : ℝ) ^ (-(i : ℝ)) * φ 0) ^ δ₀
    let s_seq : ℕ → ℝ := fun j ↦ ∑ i ∈ Finset.range j, Δ i
    have hΔ_pos : ∀ i : ℕ, 0 < Δ i := fun i ↦ by dsimp only [Δ]; positivity
    have hs_nn : ∀ j : ℕ, 0 ≤ s_seq j := fun j ↦
      Finset.sum_nonneg fun i _ ↦ (hΔ_pos i).le
    have hdecay : ∀ j : ℕ, φ (s_seq j) ≤ (2 : ℝ) ^ (-(j : ℝ)) * φ 0 := by
      intro j
      induction j with
      | zero => simp [s_seq]
      | succ j ih =>
        have hs_succ : s_seq (j + 1) = s_seq j + Δ j := Finset.sum_range_succ Δ j
        rw [hs_succ]
        have hstep := hiter (s_seq j) (Δ j) (hs_nn j) (hΔ_pos j).le
        have hpow_le : φ (s_seq j) ^ (1 + δ₀) ≤ ((2 : ℝ) ^ (-(j : ℝ)) * φ 0) ^ (1 + δ₀) :=
          Real.rpow_le_rpow (hφ_nn _ (hs_nn j)) ih (by positivity)
        have hsplit : B₀ * ((2 : ℝ) ^ (-(j : ℝ)) * φ 0) ^ (1 + δ₀) =
            Δ j * ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) * φ 0) := by
          have hb_pos : 0 < (2 : ℝ) ^ (-(j : ℝ)) * φ 0 := by positivity
          rw [Real.rpow_add hb_pos, Real.rpow_one]
          dsimp only [Δ]
          have hhalf : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) =
              (1 / 2 : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) := by
            push_cast
            rw [show -((j : ℝ) + 1) = -(1 : ℝ) + -(j : ℝ) by ring,
              Real.rpow_add (by norm_num), Real.rpow_neg_one]
            norm_num
          rw [hhalf]
          ring
        have hcomb : Δ j * φ (s_seq j + Δ j) ≤ Δ j * ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) * φ 0) :=
          hstep.trans ((mul_le_mul_of_nonneg_left hpow_le hB₀.le).trans_eq hsplit)
        exact le_of_mul_le_mul_left hcomb (hΔ_pos j)
    have hs_le_S : ∀ j : ℕ, s_seq j ≤ S_inf := by
      intro j
      have hgeom : s_seq j =
          (2 * B₀ * φ 0 ^ δ₀) * ∑ i ∈ Finset.range j, ((2 : ℝ) ^ (-δ₀)) ^ i := by
        dsimp only [s_seq, Δ]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.mul_rpow (by positivity) hφ0_pos.le, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast ((2 : ℝ) ^ (-δ₀)) i, ← Real.rpow_mul (by norm_num)]
        have heq : -(i : ℝ) * δ₀ = -δ₀ * (i : ℝ) := by ring
        rw [heq]
        ring
      rw [hgeom]
      have hsum_le : ∑ i ∈ Finset.range j, ((2 : ℝ) ^ (-δ₀)) ^ i ≤
          1 / (1 - (2 : ℝ) ^ (-δ₀)) := by
        rw [geom_sum_eq h2neg_lt1.ne]
        have hr_nn : 0 ≤ ((2 : ℝ) ^ (-δ₀)) ^ j := by positivity
        have h1 : (((2 : ℝ) ^ (-δ₀)) ^ j - 1) / ((2 : ℝ) ^ (-δ₀) - 1) =
            (1 - ((2 : ℝ) ^ (-δ₀)) ^ j) / (1 - (2 : ℝ) ^ (-δ₀)) := by
          rw [← neg_div_neg_eq]; ring_nf
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith) hdenom_pos.le
      calc (2 * B₀ * φ 0 ^ δ₀) * ∑ i ∈ Finset.range j, ((2 : ℝ) ^ (-δ₀)) ^ i
          ≤ (2 * B₀ * φ 0 ^ δ₀) * (1 / (1 - (2 : ℝ) ^ (-δ₀))) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = S_inf := by dsimp only [S_inf]; ring
    have hφS_le : ∀ j : ℕ, φ S_inf ≤ (2 : ℝ) ^ (-(j : ℝ)) * φ 0 := fun j ↦
      (hφ_anti (s_seq j) S_inf (hs_nn j) (hs_le_S j)).trans (hdecay j)
    have hlim : Tendsto (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℝ)) * φ 0) atTop (𝓝 0) := by
      have h1 : (fun j : ℕ ↦ (2 : ℝ) ^ (-(j : ℝ)) * φ 0) =
          fun j : ℕ ↦ ((1 / 2 : ℝ) ^ j) * φ 0 := by
        funext j
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
      rw [h1]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (φ 0)
    exact le_antisymm (ge_of_tendsto' hlim hφS_le) (hφ_nn S_inf hS_nn)

/-- Vanishing of `gptSublevelMass` at `S` implies `gptSurplus ≤ 0` everywhere on `M`. -/
theorem gptSurplus_nonpos_of_gptSublevelMass_eq_zero [MeasurableSpace M] [BorelSpace M]
    [CompactSpace M] [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht0 : 0 < t)
    (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r S : ℝ)
    (hzero : gptSublevelMass hω hn χ t k u v h β₀ r S = 0) :
    ∀ x : M, gptSurplus u v β₀ r S x ≤ 0 := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  let _ : Measure.IsOpenPosMeasure hω.kahlerVolMeasure := hω.isOpenPosMeasure_kahlerVolMeasure
  have hct_pos := kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
  have hVt_pos := kahlerFamilyVol_pos hω hn hχ_closed hχ_inv hχ_nn ht0
  by_contra hall
  push Not at hall
  obtain ⟨x₀, hx₀⟩ := hall
  let U : Set M := {x : M | 0 < gptSurplus u v β₀ r S x}
  have hw_cont := continuous_gptSurplus u v β₀ r S
  have hU_open : IsOpen U := isOpen_lt continuous_const hw_cont
  have hU_meas_pos : 0 < hω.kahlerVolMeasure U :=
    hU_open.measure_pos hω.kahlerVolMeasure ⟨x₀, hx₀⟩
  have hU_sub : U ⊆ gptSublevel u v β₀ r S := fun x hx ↦ mem_gptSublevel_iff.mpr hx.le
  have heh_int := integrable_exp_nk_mul hω n k h
  have hU_int_pos : 0 < ∫ x in U, Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _) heh_int.integrableOn]
    have hsupp : Function.support
        (fun x : M ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x)) = Set.univ := by
      ext x; simp [Function.mem_support, (Real.exp_pos _).ne']
    rw [hsupp, Set.univ_inter]
    exact hU_meas_pos
  have hΩ_ge : ∫ x in U, Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure ≤
      ∫ x in gptSublevel u v β₀ r S,
        Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure :=
    setIntegral_mono_set heh_int.integrableOn (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      (Eventually.of_forall hU_sub)
  unfold gptSublevelMass at hzero
  have hpos : 0 < (kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t) *
      ∫ x in gptSublevel u v β₀ r S, Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure :=
    mul_pos (by positivity) (hU_int_pos.trans_le hΩ_ge)
  linarith

end NormalizationAndIteration

/-! ### Part 2: Generalized Young and Hölder -/

section YoungAndHolder

/-- Elementary generalized Young inequality (`main.tex` lines 538–544): for `0 ≤ ψ`, `0 ≤ z`,
and `0 < p`,
`ψ ^ p * z ≤
  z * (Real.log (Real.exp 1 + z)) ^ p + (⌈p⌉₊.factorial * Real.exp 1) * Real.exp (2 * ψ)`. -/
theorem young_log_rpow_exp_bound {ψ z p : ℝ} (hψ : 0 ≤ ψ) (hz : 0 ≤ z) (hp : 0 < p) :
    ψ ^ p * z ≤
      z * (Real.log (Real.exp 1 + z)) ^ p +
        ((Nat.ceil p).factorial : ℝ) * Real.exp 1 * Real.exp (2 * ψ) := by
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 + z) :=
    Real.log_nonneg (by linarith [Real.one_le_exp zero_le_one])
  rcases le_or_gt ψ (Real.log (Real.exp 1 + z)) with hle | hgt
  · have h1 : ψ ^ p * z ≤ z * (Real.log (Real.exp 1 + z)) ^ p := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hψ hle hp.le) hz
    have h2 : 0 ≤ ((Nat.ceil p).factorial : ℝ) * Real.exp 1 * Real.exp (2 * ψ) := by positivity
    linarith
  · have hz_lt : z < Real.exp ψ := by
      have h1 : Real.exp (Real.log (Real.exp 1 + z)) < Real.exp ψ := Real.exp_lt_exp.mpr hgt
      rw [Real.exp_log (by linarith)] at h1
      linarith
    set m : ℕ := Nat.ceil p
    have hm_ge : p ≤ (m : ℝ) := Nat.le_ceil p
    have h1ψ_ge1 : 1 ≤ 1 + ψ := by linarith
    have hψ_pow : ψ ^ p ≤ (1 + ψ) ^ m := by
      calc ψ ^ p ≤ (1 + ψ) ^ p := Real.rpow_le_rpow hψ (by linarith) hp.le
        _ ≤ (1 + ψ) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le h1ψ_ge1 hm_ge
        _ = (1 + ψ) ^ m := Real.rpow_natCast _ m
    have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have htaylor : (1 + ψ) ^ m ≤ (m.factorial : ℝ) * Real.exp (1 + ψ) := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 1 + ψ) (m + 1)
      have hterm : (1 + ψ) ^ m / (m.factorial : ℝ) ≤
          ∑ i ∈ Finset.range (m + 1), (1 + ψ) ^ i / (i.factorial : ℝ) :=
        Finset.single_le_sum (f := fun i : ℕ ↦ (1 + ψ) ^ i / (i.factorial : ℝ))
          (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
      exact ((div_le_iff₀ hfact_pos).mp (hterm.trans hsum)).trans_eq (mul_comm _ _)
    have h2ψ : Real.exp (1 + ψ) * Real.exp ψ = Real.exp 1 * Real.exp (2 * ψ) := by
      rw [Real.exp_add, show (2 : ℝ) * ψ = ψ + ψ by ring, Real.exp_add]
      ring
    have hbound : ψ ^ p * z ≤
        ((m.factorial : ℝ) * Real.exp 1) * Real.exp (2 * ψ) := by
      calc ψ ^ p * z ≤ ((m.factorial : ℝ) * Real.exp (1 + ψ)) * Real.exp ψ :=
            mul_le_mul (hψ_pow.trans htaylor) hz_lt.le hz (by positivity)
        _ = ((m.factorial : ℝ) * Real.exp 1) * Real.exp (2 * ψ) := by
            rw [mul_assoc, h2ψ]; ring
    have h1 : 0 ≤ z * (Real.log (Real.exp 1 + z)) ^ p :=
      mul_nonneg hz (Real.rpow_nonneg hlog_nn _)
    linarith

/-- Orlicz $L^1(\log L)^{n^2+1}$ bound on $e^{\frac{n}{k} h}$ from $L^{p_a}$ bound on $e^h$
for Cases II & III (`main.tex` line 548). -/
theorem l1LogLPNorm_rpow_le_of_lpDensityNorm {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p_a K : ℝ} (hpa : (n : ℝ) / (k : ℝ) < p_a) (hK : 0 < K)
    (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hK_le : lpDensityNorm p_a (fun x ↦ Real.exp (h x)) hω.kahlerVolMeasure ≤ K) :
    l1LogLPNorm ((n : ℝ) ^ 2 + (n : ℝ)) (fun x ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x))
        hω.kahlerVolMeasure ≤
      (1 + (((n : ℝ) ^ 2 + (n : ℝ)) / ((p_a - (n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))))) ^
          ((n : ℝ) ^ 2 + (n : ℝ)) *
        (2 : ℝ) ^ ((p_a - (n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))) *
        ((hω.kahlerVolMeasure Set.univ).toReal + 2 * K ^ p_a) + 1 := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  have hn0 : 0 < n := Nat.lt_of_lt_of_le hk1 hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnk_pos : (0 : ℝ) < (n : ℝ) / (k : ℝ) := by positivity
  have hpa_pos : 0 < p_a := hnk_pos.trans hpa
  have hK_nn : 0 ≤ K := hK.le
  set μ := hω.kahlerVolMeasure
  have hh_cont : Continuous h := h.contMDiff.continuous
  set p_exp : ℝ := (n : ℝ) ^ 2 + (n : ℝ)
  have hp_exp_pos : 0 < p_exp := by positivity
  set ε_a : ℝ := (p_a - (n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))
  have hε_pos : 0 < ε_a := div_pos (sub_pos.mpr hpa) hnk_pos
  set θ : ℝ := ε_a / p_exp
  have hθ_pos : 0 < θ := by positivity
  have hθ_inv : θ⁻¹ = p_exp / ε_a := inv_div _ _
  have hlog_pt : ∀ y : ℝ, 0 ≤ y →
      y * (Real.log (Real.exp 1 + y)) ^ p_exp ≤
        (1 + θ⁻¹) ^ p_exp * (2 : ℝ) ^ ε_a * (y + y ^ (1 + ε_a)) := by
    intro y hy
    have hlog_le : Real.log (Real.exp 1 + y) ≤ (1 + θ⁻¹) * (1 + y) ^ θ := by
      have h1 : Real.exp 1 + y ≤ Real.exp 1 * (1 + y) := by
        have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        nlinarith
      have h2 : Real.log (Real.exp 1 + y) ≤ 1 + Real.log (1 + y) := by
        calc Real.log (Real.exp 1 + y)
            ≤ Real.log (Real.exp 1 * (1 + y)) := Real.log_le_log (by positivity) h1
          _ = Real.log (Real.exp 1) + Real.log (1 + y) :=
              Real.log_mul (Real.exp_ne_zero 1) (by positivity)
          _ = 1 + Real.log (1 + y) := by rw [Real.log_exp]
      have h3 : θ * Real.log (1 + y) ≤ (1 + y) ^ θ := by
        rw [← Real.log_rpow (by positivity)]
        exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity) _)).trans
          (by linarith)
      have h4 : Real.log (1 + y) ≤ θ⁻¹ * (1 + y) ^ θ := by
        rw [inv_mul_eq_div, le_div_iff₀ hθ_pos, mul_comm]; exact h3
      have h5 : (1 : ℝ) ≤ (1 + y) ^ θ := Real.one_le_rpow (by linarith) hθ_pos.le
      nlinarith
    have hpow : (Real.log (Real.exp 1 + y)) ^ p_exp ≤
        (1 + θ⁻¹) ^ p_exp * (1 + y) ^ ε_a := by
      have hlog_nn : 0 ≤ Real.log (Real.exp 1 + y) :=
        Real.log_nonneg (by linarith [Real.one_le_exp zero_le_one])
      calc (Real.log (Real.exp 1 + y)) ^ p_exp
          ≤ ((1 + θ⁻¹) * (1 + y) ^ θ) ^ p_exp :=
            Real.rpow_le_rpow hlog_nn hlog_le hp_exp_pos.le
        _ = (1 + θ⁻¹) ^ p_exp * ((1 + y) ^ θ) ^ p_exp :=
            Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _)
        _ = (1 + θ⁻¹) ^ p_exp * (1 + y) ^ ε_a := by
            rw [← Real.rpow_mul (by positivity)]
            have heq : θ * p_exp = ε_a := by
              dsimp only [θ]; field_simp [hp_exp_pos.ne']
            rw [heq]
    have h1y_pow : (1 + y) ^ ε_a ≤ (2 : ℝ) ^ ε_a * (1 + y ^ ε_a) := by
      rcases le_or_gt y 1 with hy1 | hy1
      · have h1 : (1 + y) ^ ε_a ≤ (2 : ℝ) ^ ε_a :=
          Real.rpow_le_rpow (by positivity) (by linarith) hε_pos.le
        have h2 : 0 ≤ y ^ ε_a := Real.rpow_nonneg hy _
        nlinarith [show (0 : ℝ) < (2 : ℝ) ^ ε_a by positivity]
      · have h1 : (1 + y) ^ ε_a ≤ (2 * y) ^ ε_a :=
          Real.rpow_le_rpow (by positivity) (by linarith) hε_pos.le
        rw [Real.mul_rpow (by norm_num) hy] at h1
        have h2 : 0 ≤ (2 : ℝ) ^ ε_a := by positivity
        nlinarith
    calc y * (Real.log (Real.exp 1 + y)) ^ p_exp
        ≤ y * ((1 + θ⁻¹) ^ p_exp * ((2 : ℝ) ^ ε_a * (1 + y ^ ε_a))) :=
          mul_le_mul_of_nonneg_left
            (hpow.trans (mul_le_mul_of_nonneg_left h1y_pow (by positivity))) hy
      _ = (1 + θ⁻¹) ^ p_exp * (2 : ℝ) ^ ε_a * (y + y * y ^ ε_a) := by ring
      _ = (1 + θ⁻¹) ^ p_exp * (2 : ℝ) ^ ε_a * (y + y ^ (1 + ε_a)) := by
          rcases eq_or_lt_of_le hy with rfl | hy_pos
          · simp [Real.zero_rpow (by positivity : 1 + ε_a ≠ 0)]
          · rw [Real.rpow_add hy_pos, Real.rpow_one]
  have hint_pa : ∫ x, Real.exp (p_a * h x) ∂μ ≤ K ^ p_a := by
    rw [lpDensityNorm_def] at hK_le
    have hnn : 0 ≤ ∫ x, |Real.exp (h x)| ^ p_a ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hK_le hpa_pos.le
    rw [← Real.rpow_mul hnn, one_div_mul_cancel hpa_pos.ne', Real.rpow_one] at hpow
    have heq : (∫ x, Real.exp (p_a * h x) ∂μ) = ∫ x, |Real.exp (h x)| ^ p_a ∂μ := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [abs_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]
    rwa [heq]
  have hint_nk : ∫ x, Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂μ ≤
      (μ Set.univ).toReal + K ^ p_a := by
    have hpt : ∀ x : M, Real.exp (((n : ℝ) / (k : ℝ)) * h x) ≤ 1 + Real.exp (p_a * h x) := by
      intro x
      rcases le_or_gt (h x) 0 with hx | hx
      · have h1 : Real.exp (((n : ℝ) / (k : ℝ)) * h x) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hnk_pos.le hx)
        linarith [Real.exp_pos (p_a * h x)]
      · have h1 : Real.exp (((n : ℝ) / (k : ℝ)) * h x) ≤ Real.exp (p_a * h x) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hpa.le hx.le)
        linarith
    have hint1 : Integrable (fun x : M ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x)) μ :=
      (Real.continuous_exp.comp (continuous_const.mul hh_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_const : Integrable (fun _ : M ↦ (1 : ℝ)) μ := integrable_const _
    have hint_pa_int : Integrable (fun x : M ↦ Real.exp (p_a * h x)) μ :=
      (Real.continuous_exp.comp (continuous_const.mul hh_cont)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x : M ↦ 1 + Real.exp (p_a * h x)) μ :=
      hint_const.add hint_pa_int
    calc ∫ x, Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂μ
        ≤ ∫ x, (1 + Real.exp (p_a * h x)) ∂μ := integral_mono hint1 hint2 hpt
      _ = (μ Set.univ).toReal + ∫ x, Real.exp (p_a * h x) ∂μ := by
          rw [integral_add hint_const hint_pa_int]
          simp [measureReal_def]
      _ ≤ (μ Set.univ).toReal + K ^ p_a := by linarith
  have hlog_cont1 : Continuous (fun x : M ↦
      Real.log (Real.exp 1 + |Real.exp (((n : ℝ) / (k : ℝ)) * h x)|)) :=
    (continuous_const.add
      (Real.continuous_exp.comp (continuous_const.mul hh_cont)).abs).log
      (fun x ↦ by
        dsimp only [Pi.add_apply, Function.comp_apply, Pi.mul_apply]
        linarith [Real.exp_pos 1, abs_nonneg (Real.exp (((n : ℝ) / (k : ℝ)) * h x))])
  have hint_lhs : Integrable
      (fun x : M ↦ |Real.exp (((n : ℝ) / (k : ℝ)) * h x)| *
        (Real.log (Real.exp 1 + |Real.exp (((n : ℝ) / (k : ℝ)) * h x)|)) ^ p_exp) μ :=
    ((Real.continuous_exp.comp (continuous_const.mul hh_cont)).abs.mul
      (hlog_cont1.rpow_const fun _ ↦ Or.inr hp_exp_pos.le)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable
      (fun x : M ↦ (1 + θ⁻¹) ^ p_exp * (2 : ℝ) ^ ε_a *
        (Real.exp (((n : ℝ) / (k : ℝ)) * h x) + Real.exp (p_a * h x))) μ :=
    (((Real.continuous_exp.comp (continuous_const.mul hh_cont)).add
      (Real.continuous_exp.comp (continuous_const.mul hh_cont))).const_mul _)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmono : l1LogLPNorm p_exp (fun x ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x)) μ ≤
      ∫ x, (1 + θ⁻¹) ^ p_exp * (2 : ℝ) ^ ε_a *
        (Real.exp (((n : ℝ) / (k : ℝ)) * h x) + Real.exp (p_a * h x)) ∂μ := by
    rw [l1LogLPNorm_def]
    refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
    rw [abs_of_pos (Real.exp_pos _)]
    have hp_eq : (Real.exp (((n : ℝ) / (k : ℝ)) * h x)) ^ (1 + ε_a) = Real.exp (p_a * h x) := by
      rw [← Real.exp_mul]
      congr 1; dsimp only [ε_a]; field_simp [hn_pos.ne', hk_pos.ne']; ring
    have hpt := hlog_pt (Real.exp (((n : ℝ) / (k : ℝ)) * h x)) (Real.exp_nonneg _)
    rwa [hp_eq] at hpt
  have hint_nk_inst : Integrable (fun x : M ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul hh_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_pa_inst : Integrable (fun x : M ↦ Real.exp (p_a * h x)) μ :=
    (Real.continuous_exp.comp (continuous_const.mul hh_cont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_const_mul, integral_add hint_nk_inst hint_pa_inst] at hmono
  have hK_pow_nn : 0 ≤ K ^ p_a := Real.rpow_nonneg hK_nn _
  have hconst_nn : 0 ≤ (1 + θ⁻¹) ^ p_exp * (2 : ℝ) ^ ε_a := by positivity
  calc l1LogLPNorm p_exp (fun x ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x)) μ
      ≤ (1 + θ⁻¹) ^ p_exp * (2 : ℝ) ^ ε_a *
          (((μ Set.univ).toReal + K ^ p_a) + K ^ p_a) :=
        hmono.trans (mul_le_mul_of_nonneg_left (add_le_add hint_nk hint_pa) hconst_nn)
    _ ≤ (1 + (((n : ℝ) ^ 2 + (n : ℝ)) / ((p_a - (n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))))) ^
          ((n : ℝ) ^ 2 + (n : ℝ)) *
          (2 : ℝ) ^ ((p_a - (n : ℝ) / (k : ℝ)) / ((n : ℝ) / (k : ℝ))) *
          ((μ Set.univ).toReal + 2 * K ^ p_a) + 1 := by
        rw [hθ_inv]; dsimp only [p_exp, ε_a]; linarith

/-- **Equations `\label{eqn:final 1}` and `\label{eqn:1.21}`**: from exponential integrability
`\label{eqn:useful 1}`, an Orlicz $L^1(\log L)^p$ bound on $e^{\frac{n}{k} h}$ ($p > n$), and
$c_t^{n/k} / V_t \le C_{\mathrm{mass}}$, deduce $A_s \le B_0 \phi(s)^{1 + \delta_0}$ with
$\delta_0 = \frac{p - n}{p n} > 0$. -/
theorem gpt_energy_le_sublevelMass_rpow {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht0 : 0 < t) {c₀ C_exp C_mass p K_orlicz : ℝ}
    (hc₀ : 0 < c₀) (hC_exp : 0 < C_exp) (hC_mass : 0 < C_mass)
    (hp : (n : ℝ) < p) (hK_orlicz : 0 < K_orlicz)
    (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hmass_le : kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t ≤ C_mass)
    (horlicz : l1LogLPNorm p (fun x ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x))
      hω.kahlerVolMeasure ≤ K_orlicz) :
    ∀ (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r s : ℝ),
      (∫ x in gptSublevel u v β₀ r s,
          Real.exp (c₀ *
            (gptSurplus u v β₀ r s x /
              gptEnergy hω hn χ t k u v h β₀ r s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
              (((n : ℝ) + 1) / (n : ℝ))) ∂hω.kahlerVolMeasure ≤ C_exp) →
      gptEnergy hω hn χ t k u v h β₀ r s ≤
        (C_mass * ((2 / c₀) ^ p *
          (K_orlicz + ((Nat.ceil p).factorial : ℝ) * Real.exp 1 * C_exp))) ^ ((1 : ℝ) / p) *
          gptSublevelMass hω hn χ t k u v h β₀ r s ^
            (1 + (p - (n : ℝ)) / (p * (n : ℝ))) := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  have hn0 : 0 < n := Nat.lt_of_lt_of_le hk1 hkn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hp_pos : 0 < p := hn_pos.trans hp
  have hct_pos := kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
  have hVt_pos := kahlerFamilyVol_pos hω hn hχ_closed hχ_inv hχ_nn ht0
  set r₁ : ℝ := (((n : ℝ) + 1) * p) / (n : ℝ)
  have hr₁_gt1 : 1 < r₁ := by
    dsimp only [r₁]; rw [one_lt_div hn_pos]; nlinarith
  set q : ℝ := (((n : ℝ) + 1) * p) / (((n : ℝ) + 1) * p - (n : ℝ))
  have hq_gt1 : 1 < q := by
    dsimp only [q]; rw [one_lt_div (by nlinarith)]; linarith
  have hpq : r₁.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr₁_gt1, ?_⟩
    dsimp only [r₁, q]
    field_simp [hn_pos.ne', hn1_pos.ne', hp_pos.ne']
    ring
  set C_Y : ℝ := ((Nat.ceil p).factorial : ℝ) * Real.exp 1
  set C_final : ℝ := (2 / c₀) ^ p * (K_orlicz + C_Y * C_exp)
  have hC_final_pos : 0 < C_final := by positivity
  set B₀ : ℝ := (C_mass * C_final) ^ ((1 : ℝ) / p)
  intro u v β₀ r s hexp_bound
  let Ω_s := gptSublevel u v β₀ r s
  have hΩ_meas : MeasurableSet Ω_s := measurableSet_gptSublevel u v β₀ r s
  set A_s : ℝ := gptEnergy hω hn χ t k u v h β₀ r s
  have hAs_nn : 0 ≤ A_s := gptEnergy_nonneg hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0 u v h β₀ r s
  rcases eq_or_lt_of_le hAs_nn with hAs0 | hAs_pos
  · rw [← hAs0]
    have hφ_nn := gptSublevelMass_nonneg hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0 u v h β₀ r s
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hφ_nn _)
  · have hw_cont := continuous_gptSurplus u v β₀ r s
    have heh_cont : Continuous (fun x : M ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x)) :=
      Real.continuous_exp.comp (continuous_const.mul h.contMDiff.continuous)
    have hlog_cont2 : Continuous (fun x : M ↦
        Real.log (Real.exp 1 + Real.exp (((n : ℝ) / (k : ℝ)) * h x))) :=
      (continuous_const.add heh_cont).log
        (fun x ↦ by
          dsimp only [Pi.add_apply]
          linarith [Real.exp_pos 1, Real.exp_pos (((n : ℝ) / (k : ℝ)) * h x)])
    have hfinal1 :
        ∫ x in Ω_s, gptSurplus u v β₀ r s x ^ r₁ * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
          ∂hω.kahlerVolMeasure ≤ C_final * A_s ^ (p / (n : ℝ)) := by
      have hscale :
          ((c₀ / 2) ^ p / A_s ^ (p / (n : ℝ))) *
            (∫ x in Ω_s, gptSurplus u v β₀ r s x ^ r₁ * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
              ∂hω.kahlerVolMeasure) ≤ K_orlicz + C_Y * C_exp := by
        rw [← integral_const_mul]
        have hint1 : Integrable (fun x : M ↦
            ((c₀ / 2) ^ p / A_s ^ (p / (n : ℝ))) *
              (gptSurplus u v β₀ r s x ^ r₁ * Real.exp (((n : ℝ) / (k : ℝ)) * h x)))
            (hω.kahlerVolMeasure.restrict Ω_s) :=
          (((hw_cont.rpow_const fun _ ↦ Or.inr (by positivity)).mul heh_cont).const_mul _)
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint2 : Integrable (fun x : M ↦
            Real.exp (((n : ℝ) / (k : ℝ)) * h x) *
              (Real.log (Real.exp 1 + Real.exp (((n : ℝ) / (k : ℝ)) * h x))) ^ p +
            C_Y * Real.exp (c₀ *
              (gptSurplus u v β₀ r s x / A_s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
                (((n : ℝ) + 1) / (n : ℝ))))
            (hω.kahlerVolMeasure.restrict Ω_s) :=
          ((heh_cont.mul (hlog_cont2.rpow_const fun _ ↦ Or.inr hp_pos.le)).add
            ((Real.continuous_exp.comp (continuous_const.mul
              ((hw_cont.div_const _).rpow_const fun _ ↦ Or.inr (by positivity)))).const_mul _))
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hmono := integral_mono_ae hint1 hint2 ((ae_restrict_iff' hΩ_meas).mpr
          (ae_of_all _ fun x hx ↦ ?_))
        · have hint2a : IntegrableOn (fun x : M ↦
              Real.exp (((n : ℝ) / (k : ℝ)) * h x) *
                (Real.log (Real.exp 1 + Real.exp (((n : ℝ) / (k : ℝ)) * h x))) ^ p)
              Ω_s hω.kahlerVolMeasure :=
            ((heh_cont.mul (hlog_cont2.rpow_const fun _ ↦ Or.inr hp_pos.le))
              |>.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
          have hint2b : IntegrableOn (fun x : M ↦
              C_Y * Real.exp (c₀ *
                (gptSurplus u v β₀ r s x / A_s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
                  (((n : ℝ) + 1) / (n : ℝ))))
              Ω_s hω.kahlerVolMeasure :=
            (((Real.continuous_exp.comp (continuous_const.mul
              ((hw_cont.div_const _).rpow_const fun _ ↦ Or.inr (by positivity)))).const_mul _)
              |>.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).integrableOn
          have hsplit :
              ∫ x in Ω_s,
                (Real.exp (((n : ℝ) / (k : ℝ)) * h x) *
                  (Real.log (Real.exp 1 + Real.exp (((n : ℝ) / (k : ℝ)) * h x))) ^ p +
                C_Y * Real.exp (c₀ *
                  (gptSurplus u v β₀ r s x / A_s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
                    (((n : ℝ) + 1) / (n : ℝ)))) ∂hω.kahlerVolMeasure =
              (∫ x in Ω_s, Real.exp (((n : ℝ) / (k : ℝ)) * h x) *
                  (Real.log (Real.exp 1 + Real.exp (((n : ℝ) / (k : ℝ)) * h x))) ^ p
                  ∂hω.kahlerVolMeasure) +
                C_Y * ∫ x in Ω_s, Real.exp (c₀ *
                  (gptSurplus u v β₀ r s x / A_s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
                    (((n : ℝ) + 1) / (n : ℝ))) ∂hω.kahlerVolMeasure := by
            rw [integral_add hint2a hint2b, integral_const_mul]
          have horlicz_Ω :
              ∫ x in Ω_s, Real.exp (((n : ℝ) / (k : ℝ)) * h x) *
                  (Real.log (Real.exp 1 + Real.exp (((n : ℝ) / (k : ℝ)) * h x))) ^ p
                  ∂hω.kahlerVolMeasure ≤ K_orlicz := by
            have h1 : (∫ x in Ω_s, Real.exp (((n : ℝ) / (k : ℝ)) * h x) *
                  (Real.log (Real.exp 1 + Real.exp (((n : ℝ) / (k : ℝ)) * h x))) ^ p
                  ∂hω.kahlerVolMeasure) ≤
                ∫ x, Real.exp (((n : ℝ) / (k : ℝ)) * h x) *
                  (Real.log (Real.exp 1 + Real.exp (((n : ℝ) / (k : ℝ)) * h x))) ^ p
                  ∂hω.kahlerVolMeasure :=
              setIntegral_le_integral (μ := hω.kahlerVolMeasure) (s := Ω_s)
                ((heh_cont.mul (hlog_cont2.rpow_const fun _ ↦ Or.inr hp_pos.le))
                  |>.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                (ae_of_all _ fun x ↦ mul_nonneg (Real.exp_nonneg _)
                  (Real.rpow_nonneg (Real.log_nonneg
                    (by linarith [Real.one_le_exp zero_le_one,
                      Real.exp_nonneg (((n : ℝ) / (k : ℝ)) * h x)])) _))
            have heq : (∫ x, Real.exp (((n : ℝ) / (k : ℝ)) * h x) *
                  (Real.log (Real.exp 1 + Real.exp (((n : ℝ) / (k : ℝ)) * h x))) ^ p
                  ∂hω.kahlerVolMeasure) =
                l1LogLPNorm p (fun x ↦ Real.exp (((n : ℝ) / (k : ℝ)) * h x))
                  hω.kahlerVolMeasure := by
              rw [l1LogLPNorm_def]
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              dsimp only
              rw [abs_of_pos (Real.exp_pos _)]
            rw [heq] at h1
            exact h1.trans horlicz
          rw [hsplit] at hmono
          nlinarith [show (0 : ℝ) ≤ C_Y by positivity]
        · have hw_nn : 0 ≤ gptSurplus u v β₀ r s x := mem_gptSublevel_iff.mp hx
          set ψ : ℝ := (c₀ / 2) *
            (gptSurplus u v β₀ r s x / A_s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
              (((n : ℝ) + 1) / (n : ℝ))
          have hψ_nn : 0 ≤ ψ := by positivity
          have hyoung :=
            young_log_rpow_exp_bound hψ_nn (Real.exp_nonneg (((n : ℝ) / (k : ℝ)) * h x)) hp_pos
          have hψp_eq : ψ ^ p = ((c₀ / 2) ^ p / A_s ^ (p / (n : ℝ))) *
              gptSurplus u v β₀ r s x ^ r₁ := by
            dsimp only [ψ]
            rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
              ← Real.rpow_mul (by positivity),
              Real.div_rpow hw_nn (by positivity),
              ← Real.rpow_mul hAs_pos.le]
            have he1 : (((n : ℝ) + 1) / (n : ℝ)) * p = r₁ := by dsimp only [r₁]; ring
            have he2 : ((1 : ℝ) / ((n : ℝ) + 1)) * r₁ = p / (n : ℝ) := by
              dsimp only [r₁]; field_simp [hn1_pos.ne', hn_pos.ne']
            rw [he1, he2]; ring
          have h2ψ_eq : 2 * ψ = c₀ *
              (gptSurplus u v β₀ r s x / A_s ^ ((1 : ℝ) / ((n : ℝ) + 1))) ^
                (((n : ℝ) + 1) / (n : ℝ)) := by dsimp only [ψ]; ring
          rw [hψp_eq, h2ψ_eq] at hyoung
          linarith [show ((c₀ / 2) ^ p / A_s ^ (p / (n : ℝ))) *
              (gptSurplus u v β₀ r s x ^ r₁ * Real.exp (((n : ℝ) / (k : ℝ)) * h x)) =
              ((c₀ / 2) ^ p / A_s ^ (p / (n : ℝ))) * gptSurplus u v β₀ r s x ^ r₁ *
                Real.exp (((n : ℝ) / (k : ℝ)) * h x) by ring]
      have hmul_inv : ((2 / c₀) ^ p * A_s ^ (p / (n : ℝ))) *
          (((c₀ / 2) ^ p / A_s ^ (p / (n : ℝ))) *
            ∫ x in Ω_s, gptSurplus u v β₀ r s x ^ r₁ * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
              ∂hω.kahlerVolMeasure) =
          ∫ x in Ω_s, gptSurplus u v β₀ r s x ^ r₁ * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
            ∂hω.kahlerVolMeasure := by
        have hc : (2 / c₀) ^ p * (c₀ / 2) ^ p = 1 := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
          have : (2 / c₀) * (c₀ / 2) = 1 := by field_simp [hc₀.ne']
          rw [this, Real.one_rpow]
        calc ((2 / c₀) ^ p * A_s ^ (p / (n : ℝ))) *
              (((c₀ / 2) ^ p / A_s ^ (p / (n : ℝ))) *
                ∫ x in Ω_s, gptSurplus u v β₀ r s x ^ r₁ * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
                  ∂hω.kahlerVolMeasure)
            = ((2 / c₀) ^ p * (c₀ / 2) ^ p) *
                (A_s ^ (p / (n : ℝ)) / A_s ^ (p / (n : ℝ))) *
                ∫ x in Ω_s, gptSurplus u v β₀ r s x ^ r₁ * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
                  ∂hω.kahlerVolMeasure := by ring
          _ = 1 * 1 * ∫ x in Ω_s, gptSurplus u v β₀ r s x ^ r₁ *
                Real.exp (((n : ℝ) / (k : ℝ)) * h x) ∂hω.kahlerVolMeasure := by
              rw [hc, div_self (by positivity)]
          _ = _ := by ring
      rw [← hmul_inv]
      calc ((2 / c₀) ^ p * A_s ^ (p / (n : ℝ))) *
            (((c₀ / 2) ^ p / A_s ^ (p / (n : ℝ))) *
              ∫ x in Ω_s, gptSurplus u v β₀ r s x ^ r₁ * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
                ∂hω.kahlerVolMeasure)
          ≤ ((2 / c₀) ^ p * A_s ^ (p / (n : ℝ))) * (K_orlicz + C_Y * C_exp) :=
            mul_le_mul_of_nonneg_left hscale (by positivity)
        _ = C_final * A_s ^ (p / (n : ℝ)) := by dsimp only [C_final]; ring
    set α_mass : ℝ := kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t
    have hα_pos : 0 < α_mass := by positivity
    let μ_h : Measure M :=
      (hω.kahlerVolMeasure.restrict Ω_s).withDensity
        (fun x ↦ ENNReal.ofReal (α_mass * Real.exp (((n : ℝ) / (k : ℝ)) * h x)))
    let _ : IsFiniteMeasure μ_h := isFiniteMeasure_withDensity_ofReal
      (((heh_cont.const_mul α_mass).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn.hasFiniteIntegral)
    let w_pos : M → ℝ := fun x ↦ max (gptSurplus u v β₀ r s x) 0
    have hw_pos_cont : Continuous w_pos := hw_cont.max continuous_const
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ_h) hpq
      (ae_of_all _ fun _ ↦ le_max_right _ _) (ae_of_all _ fun _ ↦ zero_le_one)
      (MeasureTheory.memLp_of_bounded
        (ae_of_all _ fun x ↦ ⟨le_max_right _ _,
          le_csSup (isCompact_range hw_pos_cont).bddAbove ⟨x, rfl⟩⟩)
        hw_pos_cont.aestronglyMeasurable _)
      (memLp_const (1 : ℝ))
    have hμh_eq : ∀ φ_fn : M → ℝ, Continuous φ_fn →
        (∫ x, φ_fn x ∂μ_h) =
          α_mass * ∫ x in Ω_s, φ_fn x * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
            ∂hω.kahlerVolMeasure := by
      intro φ_fn hφ_cont
      dsimp only [μ_h]
      rw [integral_withDensity_eq_integral_toReal_smul
        ((heh_cont.const_mul α_mass).measurable.ennreal_ofReal)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
      ring
    have hlhs_As : ∫ x, w_pos x * 1 ∂μ_h = A_s := by
      rw [hμh_eq (fun x ↦ w_pos x * 1) (hw_pos_cont.mul continuous_const)]
      dsimp only [A_s, α_mass]
      rw [gptEnergy_def]
      congr 1
      refine setIntegral_congr_fun hΩ_meas fun x hx ↦ ?_
      simp [w_pos, max_eq_left (mem_gptSublevel_iff.mp hx)]
    have hrhs1 : (∫ x, w_pos x ^ r₁ ∂μ_h) ^ (1 / r₁) ≤
        (α_mass * (C_final * A_s ^ (p / (n : ℝ)))) ^ (1 / r₁) := by
      refine Real.rpow_le_rpow
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (le_max_right _ _) _) ?_ (by positivity)
      have heq : (∫ x, w_pos x ^ r₁ ∂μ_h) =
          α_mass * ∫ x in Ω_s, gptSurplus u v β₀ r s x ^ r₁ * Real.exp (((n : ℝ) / (k : ℝ)) * h x)
            ∂hω.kahlerVolMeasure := by
        rw [hμh_eq _ (hw_pos_cont.rpow_const fun _ ↦ Or.inr (by positivity))]
        congr 1
        refine setIntegral_congr_fun hΩ_meas fun x hx ↦ ?_
        simp [w_pos, max_eq_left (mem_gptSublevel_iff.mp hx)]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hfinal1 hα_pos.le
    have hrhs2 : (∫ x, (1 : ℝ) ^ q ∂μ_h) ^ (1 / q) =
        gptSublevelMass hω hn χ t k u v h β₀ r s ^ (1 / q) := by
      simp only [Real.one_rpow]
      congr 1
      have h1 := hμh_eq (fun _ ↦ (1 : ℝ)) continuous_const
      simp only [one_mul] at h1
      exact h1
    simp only [Pi.zero_apply] at hholder
    rw [hlhs_As, hrhs2] at hholder
    have hφ_nn := gptSublevelMass_nonneg hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0 u v h β₀ r s
    have hstep1 : A_s ≤
        (α_mass * C_final) ^ (1 / r₁) * A_s ^ ((1 : ℝ) / ((n : ℝ) + 1)) *
          gptSublevelMass hω hn χ t k u v h β₀ r s ^ (1 / q) := by
      have hsplit : (α_mass * (C_final * A_s ^ (p / (n : ℝ)))) ^ (1 / r₁) =
          (α_mass * C_final) ^ (1 / r₁) * A_s ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
        rw [← mul_assoc, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hAs_pos.le]
        have heq : (p / (n : ℝ)) * (1 / r₁) = 1 / ((n : ℝ) + 1) := by
          dsimp only [r₁]; field_simp [hn_pos.ne', hn1_pos.ne', hp_pos.ne']
        rw [heq]
      have hprod := mul_le_mul_of_nonneg_right hrhs1 (Real.rpow_nonneg hφ_nn (1 / q))
      rw [hsplit] at hprod
      exact hholder.trans hprod
    have hAs_split : A_s = A_s ^ ((n : ℝ) / ((n : ℝ) + 1)) * A_s ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add hAs_pos]
      have heq : (n : ℝ) / ((n : ℝ) + 1) + (1 : ℝ) / ((n : ℝ) + 1) = 1 := by
        field_simp [hn1_pos.ne']
      rw [heq, Real.rpow_one]
    have hdiv : A_s ^ ((n : ℝ) / ((n : ℝ) + 1)) ≤
        (α_mass * C_final) ^ (1 / r₁) * gptSublevelMass hω hn χ t k u v h β₀ r s ^ (1 / q) := by
      have h1 : A_s ^ ((n : ℝ) / ((n : ℝ) + 1)) * A_s ^ ((1 : ℝ) / ((n : ℝ) + 1)) ≤
          ((α_mass * C_final) ^ (1 / r₁) * gptSublevelMass hω hn χ t k u v h β₀ r s ^ (1 / q)) *
            A_s ^ ((1 : ℝ) / ((n : ℝ) + 1)) := by
        linarith [hAs_split, hstep1]
      exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hAs_pos _)
    have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hAs_pos.le _) hdiv
      (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ))
    rw [← Real.rpow_mul hAs_pos.le,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hφ_nn _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hφ_nn] at hraise
    have he_lhs : ((n : ℝ) / ((n : ℝ) + 1)) * (((n : ℝ) + 1) / (n : ℝ)) = 1 := by
      field_simp [hn_pos.ne', hn1_pos.ne']
    have he_const : (1 / r₁) * (((n : ℝ) + 1) / (n : ℝ)) = 1 / p := by
      dsimp only [r₁]; field_simp [hn_pos.ne', hn1_pos.ne', hp_pos.ne']
    have he_φ : (1 / q) * (((n : ℝ) + 1) / (n : ℝ)) = 1 + (p - (n : ℝ)) / (p * (n : ℝ)) := by
      dsimp only [q]; field_simp [hn_pos.ne', hn1_pos.ne', hp_pos.ne']; ring
    rw [he_lhs, Real.rpow_one, he_const, he_φ] at hraise
    have hα_le_B₀ : (α_mass * C_final) ^ (1 / p) ≤ B₀ :=
      Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_right hmass_le hC_final_pos.le) (by positivity)
    exact hraise.trans (mul_le_mul_of_nonneg_right hα_le_B₀ (Real.rpow_nonneg hφ_nn _))

end YoungAndHolder

end Papers.arxiv_2106_03913
