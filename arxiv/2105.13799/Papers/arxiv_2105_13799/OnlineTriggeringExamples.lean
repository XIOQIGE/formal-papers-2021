module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar J. Faqir, Eric C. Kerrigan,
   "Inaccuracy matters: accounting for solution accuracy in event-triggered nonlinear model
   predictive control", arXiv:2105.13799 (v1), https://arxiv.org/abs/2105.13799. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13799.OnlineTriggering

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section IV: Online Inter-Update Time Witnesses and Source-Errata Counterexamples

Non-vacuity witness and literal-source counterexamples complementing
`Papers.arxiv_2105_13799.OnlineTriggering` for Section IV (`\label{sec:OnlineTrig}`,
lines 539–647) of Omar J. Faqir and Eric C. Kerrigan, *"Inaccuracy matters: accounting for
solution accuracy in event-triggered nonlinear model predictive control"* (`arXiv:2105.13799v1`),
under standard Lean axioms:

- Joint non-vacuity witness (`th:CollTrig`, `th:QET`, `th:QET` vs `th:MinIUTRel`):
  `witness_onlineTriggering`.
- Missing `(w_i + 1)` scaling counterexamples (`main.tex:553,581,589,598,610`):
  `counterexample_th3_missing_w_plus_one`, `counterexample_th2_missing_w_plus_one`.
- Coordinatewise vs. vector Lipschitz norm counterexample (`th:CollTrig`, `main.tex:553,575`):
  `counterexample_th2_coord_vs_vector_lipschitz`.
- Time- and input-variation counterexample when segmentwise invariance is omitted in `th:CollTrig`
  (`main.tex:548-603`): `counterexample_th2_time_and_input_variation`.
-/

@[expose] public section

namespace Papers.arxiv_2105_13799

open MeasureTheory Set

section WitnessAndCounterexamples

private lemma continuous_weightedNorm_local {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (M : Fin n → ℝ) :
    Continuous (weightedNorm p M) :=
  Continuous.rpow_const (Finset.induction_on (Finset.univ : Finset (Fin n))
    (by simp [continuous_const]) fun i s his hs ↦ by
      simp_rw [Finset.sum_insert his]
      exact (continuous_const.mul ((continuous_abs.comp (continuous_apply i)).rpow_const
        (fun _ ↦ Or.inr (zero_le_one.trans hp)))).add hs)
    (fun _ ↦ Or.inr (one_div_nonneg.mpr (zero_le_one.trans hp)))

private lemma continuous_lpVecNorm_local {n : ℕ} {p : ℝ} (hp : 1 ≤ p) :
    Continuous (lpVecNorm (n := n) p) :=
  (funext fun y ↦ (lpVecNorm_def p y).trans (weightedNorm_def p _ y).symm :
    lpVecNorm (n := n) p = weightedNorm p (fun _ ↦ 1)) ▸
    continuous_weightedNorm_local hp (fun _ ↦ 1)

private lemma natDegree_quad_le (a b c : ℝ) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree ≤
      2 := by compute_degree!
private lemma deriv_quad_fn (a b c t : ℝ) :
    deriv (fun s : ℝ ↦ a * s ^ 2 + b * s + c) t = 2 * a * t + b :=
  (((((hasDerivAt_pow 2 t).const_mul a).add ((hasDerivAt_id t).const_mul b)).add
    (hasDerivAt_const t c)).congr_deriv (by ring)).deriv
private lemma isPlantTrajectory_const_zero {n m : ℕ} {t₀ t_f : ℝ} (c : Fin n → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (hf : ∀ t i, f t c 0 i = 0) :
    IsPlantTrajectory f (fun _ ↦ c) (fun _ ↦ 0) (fun _ ↦ 0) t₀ t_f ∅ :=
  ⟨continuousOn_const, fun t _ i ↦ by simpa [hf t i] using hasDerivAt_const t (c i), fun i ↦
    (show (fun t ↦ deriv (fun _ : ℝ ↦ c i) t) = fun _ ↦ 0 from funext fun _ ↦
      deriv_const _ _) ▸ intervalIntegrable_const⟩
private lemma isBoundedSignal_zero {n : ℕ} {p t₀ t_f : ℝ} (hp : 0 < p) :
    IsBoundedSignal p 0 (fun _ ↦ (0 : Fin n → ℝ)) t₀ t_f := fun _ _ ↦
  (lpVecNorm_zero (n := n) hp).le
private lemma isStateLipschitz_zero {n m : ℕ} {p t₀ t_f : ℝ} (hp : 0 < p)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (hf : ∀ t x₁ x₂ u, f t x₁ u = f t x₂ u) :
    IsStateLipschitz p 0 f t₀ t_f := fun t _ x₁ x₂ u ↦ by
  rw [hf t x₁ x₂ u, sub_self, lpVecNorm_zero hp, zero_mul]
private lemma weightedNorm_one_fin1 (x : Fin 1 → ℝ) : weightedNorm 1 ![1] x = |x 0| := by
  rw [weightedNorm_def, weightedLpNorm_def]; simp
private lemma weightedNorm_one_fin2 (x : Fin 2 → ℝ) :
    weightedNorm 1 (![1, 1] : Fin 2 → ℝ) x = |x 0| + |x 1| := by
  rw [weightedNorm_def, weightedLpNorm_def]; simp [Fin.sum_univ_two]
private lemma diagRootInducedNorm_one_fin1 : diagRootInducedNorm 1 (![1] : Fin 1 → ℝ) = 1 := by
  rw [diagRootInducedNorm_def]; simp
private lemma minRootWeight_one_fin1 : minRootWeight 1 (![1] : Fin 1 → ℝ) = 1 := by
  rw [minRootWeight_def]; simp
private lemma diagRootInducedNorm_one_fin2 : diagRootInducedNorm 1 (![1, 1] : Fin 2 → ℝ) = 1 := by
  rw [diagRootInducedNorm_def]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> simp) (by simp)
private lemma minRootWeight_one_fin2 : minRootWeight 1 (![1, 1] : Fin 2 → ℝ) = 1 := by
  rw [minRootWeight_def]
  exact le_antisymm (by simp) (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> simp)
private lemma integral_mul_sub_eq (a b c : ℝ) :
    ∫ ξ in a..b, c * (ξ - a) = c * (b - a) ^ 2 / 2 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ (((((hasDerivAt_id ξ).sub_const
    a).pow 2).const_mul c).div_const 2).congr_deriv (by norm_num; ring))
    ((by fun_prop : Continuous fun ξ : ℝ ↦ c * (ξ - a)).intervalIntegrable a b)]; dsimp; ring
private lemma integral_mul_sq_eq (a b c : ℝ) :
    ∫ ξ in a..b, c * ξ ^ 2 = c * (b ^ 3 - a ^ 3) / 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ (((hasDerivAt_pow 3 ξ).const_mul
    c).div_const 3).congr_deriv (by norm_num; ring))
    ((by fun_prop : Continuous fun ξ : ℝ ↦ c * ξ ^ 2).intervalIntegrable a b)]; ring
private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  rw [← inv_inv (Real.exp x), ← Real.exp_neg]
  exact inv_anti₀ (sub_pos.mpr hx) (by linarith [Real.add_one_le_exp (-x)])
private lemma quad_piecewise_fin1 {K : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f) (a b c : ℝ) :
    IsPiecewisePolyOnMesh mesh 2 (fun t : ℝ ↦ ![a * t ^ 2 + b * t + c]) := fun _ i ↦
  Fin.eq_zero i ▸ ⟨Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X +
    Polynomial.C c, natDegree_quad_le a b c, fun t _ ↦ by simp⟩
private lemma sSup_Icc_eq_of_le_of_gt {T r Δ : ℝ} (h0 : 0 ≤ r) (hr : r ≤ T) {F : ℝ → ℝ}
    (hFr : F r ≤ Δ) (hgt : ∀ τ ∈ Ioc r T, Δ < F τ) : sSup {τ | τ ∈ Icc 0 T ∧ F τ ≤ Δ} = r :=
  le_antisymm (csSup_le ⟨r, ⟨⟨h0, hr⟩, hFr⟩⟩ fun τ ⟨hτ, hle⟩ ↦ le_of_not_gt fun h ↦
    (hgt τ ⟨h, hτ.2⟩).not_ge hle) (le_csSup ⟨T, fun _ hs ↦ hs.1.2⟩ ⟨⟨h0, hr⟩, hFr⟩)
private lemma collocationSegBound_nonneg {K n : ℕ} {t₀ t_f : ℝ} (mesh : Mesh K t₀ t_f)
    (tCol Lderiv : Fin K → ℝ) (xTilde : ℝ → (Fin n → ℝ)) (p Lx : ℝ)
    (hLx : 0 ≤ Lx) (hLderiv : ∀ k, 0 ≤ Lderiv k) (k : Fin K) :
    0 ≤ collocationSegBound mesh tCol Lderiv xTilde p Lx k :=
  (collocationSegBound_apply mesh tCol Lderiv xTilde p Lx k).symm ▸
    intervalIntegral.integral_nonneg (mesh.leftNode_le_rightNode k) fun _ _ ↦
      add_nonneg (mul_nonneg (hLderiv k) (abs_nonneg _)) (mul_nonneg hLx (lpVecNorm_nonneg p _))

/-- **Joint non-vacuity witness (`th:CollTrig`, `th:QET`, `th:QET` vs `th:MinIUTRel`):**
On `ẋ = -x + u` over `[0, 1]` (`K = 1`), `x(t) = e⁻ᵗ`, `x̃(t) = 1 - t + t²/2`, `M = ![1]`,
`tCol = ![0]`, `Lderiv = ![1]`, `ε̂ = ![1/2]`, `ŵ = ![1]`, and `Δ = 10`, all standing and local
hypotheses hold simultaneously and `0 < τ^CT`, `0 < minIUTRel ≤ τ^QET`. -/
theorem witness_onlineTriggering :
    let mesh := Mesh.uniform 1 Nat.one_pos 0 1 zero_lt_one
    let M : Fin 1 → ℝ := ![1]; let z : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ x u ↦ ![-x 0 + u 0]
    let x : ℝ → (Fin 1 → ℝ) := fun t ↦ ![Real.exp (-t)]
    let xTilde : ℝ → (Fin 1 → ℝ) := fun t ↦ ![(1 / 2) * t ^ 2 + (-1) * t + 1]
    let tCol : Fin 1 → ℝ := ![0]; let Lderiv : Fin 1 → ℝ := ![1]
    let epsHat : Fin 1 → ℝ := ![1 / 2]; let wHat : Fin 1 → ℝ := ![1]
    IsMeshQuasiUniform mesh 1 1 ∧ IsPlantTrajectory f x z z 0 1 ∅ ∧
    IsPiecewisePolyOnMesh mesh 2 xTilde ∧
    (∀ k : Fin 1, tCol k ∈ Icc (mesh.leftNode k) (mesh.rightNode k)) ∧
    (∀ k i, deriv (fun s ↦ xTilde s i) (tCol k) = f (tCol k) (xTilde (tCol k)) (z (tCol k)) i) ∧
    (∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k), ∀ i,
      |deriv (fun s ↦ xTilde s i) ξ - deriv (fun s ↦ xTilde s i) (tCol k)| ≤
        Lderiv k * |ξ - tCol k|) ∧
    (∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k),
      f ξ (xTilde ξ) (z ξ) = f (tCol k) (xTilde ξ) (z (tCol k))) ∧
    IsStateLipschitz 1 1 f 0 1 ∧ xTilde 0 = measuredState x z 0 ∧ IsBoundedSignal 1 0 z 0 1 ∧
    RelErrorBounded mesh f xTilde z epsHat ∧ (∀ i, relErrorScale mesh xTilde i ≤ wHat i) ∧
    0 < collocationTriggerIUT mesh tCol Lderiv xTilde 1 M 1 0 0 10 ∧
    0 < minIUTRel 1 M epsHat wHat 1 1 1 0 0 10 ∧
    minIUTRel 1 M epsHat wHat 1 1 1 0 0 10 ≤ qetIUT mesh f xTilde z 1 M 1 0 0 10 := by
  intro mesh M z f x xTilde tCol Lderiv epsHat wHat
  have hM_pos : ∀ i : Fin 1, 0 < M i := fun i ↦ by obtain rfl := Fin.eq_zero i; norm_num [M]
  have hqu : IsMeshQuasiUniform mesh 1 1 := by rw [isMeshQuasiUniform_def]; simp [mesh]
  have ⟨hl0, hr0⟩ : mesh.leftNode 0 = 0 ∧ mesh.rightNode 0 = 1 := by dsimp [mesh]; norm_num
  have hxT_poly : IsPiecewisePolyOnMesh mesh 2 xTilde := quad_piecewise_fin1 mesh (1 / 2) (-1) 1
  have hderiv_eq : ∀ s : ℝ, deriv (fun t ↦ xTilde t 0) s = s - 1 := fun s ↦ by
    rw [show (fun t ↦ xTilde t 0) = fun t ↦ (1 / 2 : ℝ) * t ^ 2 + (-1) * t + 1 from rfl,
      deriv_quad_fn]; ring
  have hw_bnd : ∀ i, relErrorScale mesh xTilde i ≤ wHat i := fun i ↦ by
    obtain rfl := Fin.eq_zero i; rw [relErrorScale_apply, Finset.sup'_le_iff]; intro j _
    obtain ⟨hj0, hj1⟩ := mem_Icc.mp (mesh.nodes_mem_Icc j)
    rw [hderiv_eq]; dsimp only [xTilde, wHat, Matrix.cons_val_zero]
    have hsq := sq_nonneg (mesh.nodes j)
    exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by nlinarith, by nlinarith⟩)
  have hrel_bnd : RelErrorBounded mesh f xTilde z epsHat := fun k i ↦ by
    obtain rfl := Fin.eq_zero k; obtain rfl := Fin.eq_zero i
    rw [relLocalError_apply, div_le_iff₀ (relErrorScale_add_one_pos mesh xTilde 0),
      quadratureError_def]
    have hres : ∀ τ ∈ Icc (mesh.leftNode 0) (mesh.rightNode 0),
        |odeResidual f xTilde z τ 0| ≤ 1 / 2 := fun τ hτ ↦ by
      have hτm := mesh.Icc_seg_subset_Icc 0 hτ
      rw [odeResidual_apply, hderiv_eq]
      simp only [f, xTilde, z, Matrix.cons_val_zero, Pi.zero_apply]
      rw [show (τ - 1 : ℝ) - (-((1 / 2) * τ ^ 2 + (-1) * τ + 1) + 0) = (1 / 2) * τ ^ 2 by ring,
        abs_mul, abs_of_pos (by norm_num), abs_sq]; nlinarith [hτm.1, hτm.2]
    have hlen : mesh.segLen 0 = 1 :=
      (Mesh.uniform_segLen 1 Nat.one_pos 0 1 zero_lt_one 0).trans (by norm_num)
    have hint0 : IntervalIntegrable (fun τ ↦ |odeResidual f xTilde z τ 0|) volume
        (mesh.leftNode 0) (mesh.rightNode 0) := by
      have hfn : (fun τ ↦ |odeResidual f xTilde z τ 0|) = fun τ ↦ |(1 / 2 : ℝ) * τ ^ 2| :=
        funext fun τ ↦ by
          rw [odeResidual_apply, hderiv_eq]
          simp only [f, xTilde, z, Matrix.cons_val_zero, Pi.zero_apply]
          rw [show (τ - 1 : ℝ) - (-((1 / 2) * τ ^ 2 + (-1) * τ + 1) + 0) = (1 / 2) * τ ^ 2 by ring]
      rw [hfn]
      exact (continuous_const.mul (continuous_pow 2)).abs.intervalIntegrable _ _
    have hq_le : segQuadratureError mesh f xTilde z 0 0 ≤ 1 / 2 :=
      (segQuadratureError_le_segLen_mul hres hint0).trans (by rw [hlen]; norm_num)
    dsimp only [epsHat, Matrix.cons_val_zero]
    nlinarith [relErrorScale_nonneg mesh xTilde 0]
  have hct_pos : 0 < collocationTriggerIUT mesh tCol Lderiv xTilde 1 M 1 0 0 10 := by
    have hseg_le : collocationSegBound mesh tCol Lderiv xTilde 1 1 0 ≤ 3 := by
      have hxT_cont : Continuous xTilde := continuous_pi fun i ↦ by
        obtain rfl := Fin.eq_zero i; dsimp [xTilde]; continuity
      have hint : IntervalIntegrable (fun ξ ↦ Lderiv 0 * |ξ - tCol 0| +
          1 * lpVecNorm 1 (xTilde (tCol 0) - xTilde ξ)) volume 0 1 :=
        ((continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))).add
          (continuous_const.mul ((continuous_lpVecNorm_local le_rfl).comp
            (continuous_const.sub hxT_cont)))).intervalIntegrable 0 1
      rw [collocationSegBound_apply, hl0, hr0]
      refine (intervalIntegral.integral_mono_on zero_le_one hint
        (intervalIntegrable_const (c := (3 : ℝ))) fun ξ hξ ↦ ?_).trans (by simp)
      have hlp : lpVecNorm 1 (xTilde 0 - xTilde ξ) = |(1 / 2 : ℝ) * ξ ^ 2 - ξ| := by
        rw [lpVecNorm_def, weightedLpNorm_def, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Pi.sub_apply, one_mul, Real.rpow_one, div_one, Real.rpow_one]
        dsimp only [xTilde, Matrix.cons_val_zero]
        rw [show (1 / 2 : ℝ) * 0 ^ 2 + -1 * 0 + 1 - (1 / 2 * ξ ^ 2 + -1 * ξ + 1) =
          -((1 / 2 : ℝ) * ξ ^ 2 - ξ) by ring, abs_neg]
      simp only [tCol, Lderiv, Matrix.cons_val_zero, sub_zero, one_mul, hlp, abs_of_nonneg hξ.1]
      linarith [hξ.2, (abs_le.mpr ⟨by nlinarith [hξ.1, hξ.2], by nlinarith [hξ.1, hξ.2]⟩ :
        |(1 / 2 : ℝ) * ξ ^ 2 - ξ| ≤ 2)]
    have hseg_nn : ∀ k : Fin 1, 0 ≤ collocationSegBound mesh tCol Lderiv xTilde 1 1 k := fun k ↦
      collocationSegBound_nonneg mesh tCol Lderiv xTilde 1 1 zero_le_one
        (fun k ↦ by obtain rfl := Fin.eq_zero k; norm_num [Lderiv]) k
    refine (by norm_num : (0 : ℝ) < 1 / 4).trans_le
      (le_csSup ⟨(1 - 0 : ℝ), fun _ hs ↦ hs.1.2⟩ ⟨⟨by norm_num, by norm_num⟩, ?_⟩)
    rw [collocationTriggerRHS_apply, collocationActiveBound_apply, weightedNorm_one_fin1,
      diagRootInducedNorm_one_fin1, minRootWeight_one_fin1]
    simp only [div_one, one_mul, mul_zero, add_zero]
    have hsum_le : |∑ k ∈ mesh.activeSegs (0 + 1 / 4),
        collocationSegBound mesh tCol Lderiv xTilde 1 1 k| ≤ 3 :=
      (abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hseg_nn k)).trans_le
        ((Finset.sum_le_sum_of_subset_of_nonneg (fun k _ ↦ Finset.mem_singleton.mpr
          (Fin.eq_zero k)) fun k _ _ ↦ hseg_nn k).trans
          (by simp only [Finset.sum_singleton]; exact hseg_le))
    nlinarith [hsum_le, Real.exp_pos (1 / 4 : ℝ),
      (exp_le_inv_one_sub (by norm_num)).trans (by norm_num : (1 - (1 / 4 : ℝ))⁻¹ ≤ 2)]
  have hW : weightedNorm 1 M (fun i ↦ (wHat i + 1) * epsHat i) = 1 := by
    rw [weightedNorm_one_fin1]; simp [wHat, epsHat]; norm_num
  have hmin_eq : minIUTRel 1 M epsHat wHat 1 1 1 0 0 10 = 9 / 11 := by
    rw [minIUTRel_apply, hW, diagRootInducedNorm_one_fin1, minRootWeight_one_fin1]; norm_num
  have hx_traj : IsPlantTrajectory f x z z 0 1 ∅ :=
    ⟨continuousOn_pi.mpr fun i ↦ by obtain rfl := Fin.eq_zero i; exact
        (Real.continuous_exp.comp continuous_neg).continuousOn,
      fun t _ i ↦ by obtain rfl := Fin.eq_zero i; simpa [f, x, z] using (hasDerivAt_id t).neg.exp,
      fun i ↦ by
        obtain rfl := Fin.eq_zero i
        rw [show (fun t ↦ deriv (fun s ↦ x s 0) t) = fun t ↦ -Real.exp (-t) from
          funext fun t ↦ ((hasDerivAt_id t).neg.exp.congr_deriv (by simp)).deriv]
        exact (Real.continuous_exp.comp continuous_neg).neg.intervalIntegrable 0 1⟩
  refine ⟨hqu, hx_traj, hxT_poly,
    fun k ↦ by obtain rfl := Fin.eq_zero k; rw [hl0, hr0]; norm_num [tCol],
    fun k i ↦ by obtain rfl := Fin.eq_zero k; obtain rfl := Fin.eq_zero i
                 rw [hderiv_eq]; norm_num [tCol, f, xTilde, z],
    fun k ξ _ i ↦ by obtain rfl := Fin.eq_zero k; obtain rfl := Fin.eq_zero i
                     rw [hderiv_eq, hderiv_eq]; norm_num [tCol, Lderiv],
    fun _ _ _ ↦ rfl, fun _ _ x₁ x₂ u₀ ↦ by
      rw [show f 0 x₁ u₀ - f 0 x₂ u₀ = -(x₁ - x₂) from by
        ext i; obtain rfl := Fin.eq_zero i; simp [f]; ring, lpVecNorm_neg, one_mul],
    (by ext i; obtain rfl := Fin.eq_zero i; simp [xTilde, measuredState_apply, x, z]),
    isBoundedSignal_zero zero_lt_one, hrel_bnd, hw_bnd, hct_pos, (by rw [hmin_eq]; norm_num),
    minIUTRel_le_qetIUT mesh zero_lt_one hM_pos zero_le_one hqu hrel_bnd hw_bnd le_rfl le_rfl
      (by rw [hW, diagRootInducedNorm_one_fin1]; norm_num) (by rw [hmin_eq]; norm_num)⟩

/-- **Counterexample to omitting `(w_i + 1)` in Theorem 3 (`th:QET`, eq. 28).**
On `ẋ = 0` over `[0, 19]` (`K = 19`), `x(t) = 0`, `x̃(t) = t`, `M = ![1]`, and `Δ = 1 / 10`,
all standing and local hypotheses of Theorem 3 hold, `relErrorScale mesh xTilde 0 = 19`, and
omitting `(w + 1)` yields literal `τ^QET = 2`, whereas at `t = 1 < 2` the weighted prediction
error norm is `1 > 1 / 10 = Δ` (repaired `qetIUT = 0`). -/
theorem counterexample_th3_missing_w_plus_one :
    let mesh := Mesh.uniform 19 (by omega) 0 19 (by norm_num)
    let M : Fin 1 → ℝ := ![1]; let Δ : ℝ := 1 / 10
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
    let z : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let xTilde : ℝ → (Fin 1 → ℝ) := fun t ↦ ![0 * t ^ 2 + 1 * t + 0]
    let literalQetRHS : ℝ → ℝ := fun τ ↦ (weightedNorm 1 M (fun i ↦ ∑ k ∈ mesh.activeSegs (0 + τ),
      relLocalError mesh f xTilde z k i) + diagRootInducedNorm 1 M * (2 * 0 + τ * 0)) *
      Real.exp ((diagRootInducedNorm 1 M / minRootWeight 1 M) * 0 * τ)
    let literalQetIUT : ℝ := sSup {τ | τ ∈ Icc 0 (19 - 0) ∧ literalQetRHS τ ≤ Δ}
    IsPlantTrajectory f z z z 0 19 ∅ ∧ IsPiecewisePolyOnMesh mesh 2 xTilde ∧
    xTilde 0 = measuredState z z 0 ∧ IsBoundedSignal 1 0 z 0 19 ∧
    IsStateLipschitz 1 0 f 0 19 ∧ relErrorScale mesh xTilde 0 = 19 ∧ literalQetIUT = 2 ∧
    (1 : ℝ) ∈ Ico 0 literalQetIUT ∧
    Δ < weightedNorm 1 M (measuredPredictionError xTilde z z 1) ∧
    qetIUT mesh f xTilde z 1 M 0 0 0 Δ = 0 := by
  intro mesh M Δ f z xTilde literalQetRHS literalQetIUT
  have hderiv1 : ∀ s : ℝ, deriv (fun t ↦ xTilde t 0) s = 1 := fun s ↦ by
    rw [show (fun t ↦ xTilde t 0) = fun t ↦ (0 : ℝ) * t ^ 2 + 1 * t + 0 from rfl,
      deriv_quad_fn]; ring
  have hw_eq : relErrorScale mesh xTilde 0 = 19 := by
    rw [relErrorScale_apply]; refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) ?_
    · obtain ⟨hj0, hj1⟩ := mem_Icc.mp (mesh.nodes_mem_Icc j)
      rw [hderiv1]; dsimp only [xTilde, Matrix.cons_val_zero]
      exact max_le (by norm_num) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · have h19 : mesh.nodes ⟨19, by omega⟩ = 19 := by dsimp [mesh]; norm_num
      refine le_trans ?_ (Finset.le_sup' (fun j : Fin 20 ↦
        max |deriv (fun s ↦ xTilde s 0) (mesh.nodes j)| |xTilde (mesh.nodes j) 0|)
        (Finset.mem_univ (⟨19, by omega⟩ : Fin 20)))
      rw [h19]; simp [xTilde]
  have hq_eq : ∀ k : Fin 19, quadratureError mesh f xTilde z k 0 = 1 := fun k ↦ by
    rw [quadratureError_apply, show (fun τ : ℝ ↦ |absLocalError f xTilde z τ 0|) = fun _ ↦ 1 from
      funext fun τ ↦ by rw [absLocalError_apply, hderiv1]; simp [f, z],
      intervalIntegral.integral_const, smul_eq_mul, mul_one,
      Mesh.rightNode_apply, Mesh.leftNode_apply]
    dsimp [mesh]; simp
  have hrel_eq : ∀ k : Fin 19, relLocalError mesh f xTilde z k 0 = 1 / 20 := fun k ↦
    (relLocalError_apply mesh f xTilde z k 0).symm ▸ (hq_eq k).symm ▸ (by rw [hw_eq]; norm_num)
  have hrhs_eq : ∀ τ : ℝ, literalQetRHS τ = ((mesh.activeSegs τ).card : ℝ) * (1 / 20) := fun τ ↦ by
    dsimp only [literalQetRHS, M]
    simp only [zero_add, mul_zero, zero_mul, add_zero, Real.exp_zero, mul_one,
      weightedNorm_one_fin1, hrel_eq, Finset.sum_const, nsmul_eq_mul]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num))]
  have hleft_eq : ∀ k : Fin 19, mesh.leftNode k = (k : ℝ) := fun k ↦ by
    rw [Mesh.leftNode_apply]; dsimp [mesh]; simp
  have hlit_eq : literalQetIUT = 2 := by
    refine sSup_Icc_eq_of_le_of_gt (by norm_num) (by norm_num) ?_ fun τ ⟨hgt, _⟩ ↦ ?_
    · rw [hrhs_eq]
      have hsub : mesh.activeSegs 2 ⊆ ({(0 : Fin 19), 1} : Finset (Fin 19)) := fun k hk ↦ by
        rw [mesh.mem_activeSegs_iff, hleft_eq k] at hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp (by exact_mod_cast hk : (k : ℕ) < 2) with h | h
        · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by omega)))
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext h))
      linarith [show ((mesh.activeSegs 2).card : ℝ) ≤ 2 from
        by exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_le_two]
    · rw [hrhs_eq]
      have hsub : ({(0 : Fin 19), 1, 2} : Finset (Fin 19)) ⊆ mesh.activeSegs τ := fun k hk ↦ by
        rw [mesh.mem_activeSegs_iff, hleft_eq k]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl | rfl <;> norm_num <;> linarith
      linarith [show (3 : ℝ) ≤ ((mesh.activeSegs τ).card : ℝ) from by
        exact_mod_cast (by decide : ({(0 : Fin 19), 1, 2} : Finset (Fin 19)).card = 3) ▸
          Finset.card_le_card hsub]
  have hrep_zero : qetIUT mesh f xTilde z 1 M 0 0 0 Δ = 0 := by
    rw [qetIUT_eq_qetAbsIUT, qetAbsIUT_apply]
    refine sSup_Icc_eq_of_le_of_gt le_rfl (by norm_num) ?_ fun τ ⟨hpos, _⟩ ↦ ?_
    · have hemp : mesh.activeSegs (0 + 0) = ∅ := Finset.eq_empty_of_forall_notMem fun k hk ↦ by
        rw [zero_add, mesh.mem_activeSegs_iff, hleft_eq k] at hk
        exact (Nat.cast_nonneg (k : ℕ)).not_gt hk
      rw [qetAbsRHS_apply, hemp]; simp [M, weightedNorm_one_fin1, Δ]
    · rw [qetAbsRHS_apply, weightedNorm_one_fin1, abs_of_nonneg (Finset.sum_nonneg
        fun k _ ↦ quadratureError_nonneg mesh f xTilde z k 0)]
      nlinarith [(hq_eq ⟨0, by omega⟩).ge.trans (Finset.single_le_sum (fun k _ ↦
          quadratureError_nonneg mesh f xTilde z k 0) (by
            rw [mesh.mem_activeSegs_iff, hleft_eq ⟨0, by omega⟩]; simpa using hpos :
            (⟨0, by omega⟩ : Fin 19) ∈ mesh.activeSegs (0 + τ))),
        show (1 : ℝ) ≤ Real.exp ((diagRootInducedNorm 1 M / minRootWeight 1 M) * 0 * τ) from by
          norm_num, show 0 ≤ diagRootInducedNorm 1 M * (2 * 0 + τ * 0) from by norm_num]
  refine ⟨isPlantTrajectory_const_zero 0 f fun _ _ ↦ rfl, quad_piecewise_fin1 mesh 0 1 0,
    by ext i; obtain rfl := Fin.eq_zero i; simp [xTilde, measuredState_apply, z],
    isBoundedSignal_zero zero_lt_one, isStateLipschitz_zero zero_lt_one f fun _ _ _ _ ↦ rfl,
    hw_eq, hlit_eq, ⟨by norm_num, by rw [hlit_eq]; norm_num⟩, ?_, hrep_zero⟩
  rw [weightedNorm_one_fin1]; simp [measuredPredictionError_apply, xTilde, measuredState_apply, z,
    Δ]; norm_num

/-- **Counterexample to omitting `(w_i + 1)` in Theorem 2 (`th:CollTrig`, eq. 20).**
On `ẋ = 0` over `[0, 2]` (`K = 2`), `x(t) = 0`, `x̃(t) = 0` on `[0, 1]` and `9 (t - 1)²`
on `(1, 2]`, `tCol = ![0, 1]`, `Lderiv = ![0, 18]`, `M = ![1]`, and `Δ = 2`, all Theorem 2
hypotheses hold, yet dividing the segment bound by `(w_0 + 1) ≥ 10` gives literal `τ^CT = 2`,
while at `t = 7 / 4 < 2` the weighted prediction error norm is `81 / 16 > 2 = Δ` (repaired
`collocationTriggerIUT = 1`). -/
theorem counterexample_th2_missing_w_plus_one :
    let mesh := Mesh.uniform 2 (by omega) 0 2 (by norm_num)
    let M : Fin 1 → ℝ := ![1]; let Δ : ℝ := 2
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 0
    let z : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0; let tCol : Fin 2 → ℝ := ![0, 1]
    let xTilde : ℝ → (Fin 1 → ℝ) := fun t ↦ ![if t ≤ 1 then 0 else 9 * (t - 1) ^ 2]
    let Lderiv : Fin 2 → ℝ := ![0, 18]
    let literalCollRHS : ℝ → ℝ := fun τ ↦ weightedNorm 1 M (fun i ↦ ∑ k ∈ mesh.activeSegs
      (0 + τ), (∫ ξ in mesh.leftNode k..mesh.rightNode k, (Lderiv k * |ξ - tCol k| +
        0 * lpVecNorm 1 (xTilde (tCol k) - xTilde ξ))) / (relErrorScale mesh xTilde i + 1))
    let literalCollIUT : ℝ := sSup {τ | τ ∈ Icc 0 (2 - 0) ∧ literalCollRHS τ ≤ Δ}
    IsPlantTrajectory f z z z 0 2 ∅ ∧ IsPiecewisePolyOnMesh mesh 2 xTilde ∧
    (∀ k : Fin 2, tCol k ∈ Icc (mesh.leftNode k) (mesh.rightNode k)) ∧
    (∀ k i, deriv (fun s ↦ xTilde s i) (tCol k) = f (tCol k) (xTilde (tCol k)) (z (tCol k)) i) ∧
    (∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k), ∀ i,
      |deriv (fun s ↦ xTilde s i) ξ - deriv (fun s ↦ xTilde s i) (tCol k)| ≤
        Lderiv k * |ξ - tCol k|) ∧
    (∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k),
      f ξ (xTilde ξ) (z ξ) = f (tCol k) (xTilde ξ) (z (tCol k))) ∧
    IsStateLipschitz 1 0 f 0 2 ∧ xTilde 0 = measuredState z z 0 ∧
    IsBoundedSignal 1 0 z 0 2 ∧ literalCollIUT = 2 ∧ (7 / 4 : ℝ) ∈ Ico 0 literalCollIUT ∧
    Δ < weightedNorm 1 M (measuredPredictionError xTilde z z (7 / 4)) ∧
    collocationTriggerIUT mesh tCol Lderiv xTilde 1 M 0 0 0 Δ = 1 := by
  intro mesh M Δ f z tCol xTilde Lderiv literalCollRHS literalCollIUT
  have ⟨hl0, hr0, hl1, hr1, hn0, hn1, hn2⟩ : mesh.leftNode 0 = 0 ∧ mesh.rightNode 0 = 1 ∧
      mesh.leftNode 1 = 1 ∧ mesh.rightNode 1 = 2 ∧ mesh.nodes 0 = 0 ∧ mesh.nodes 1 = 1 ∧
      mesh.nodes 2 = 2 := by dsimp [mesh]; norm_num
  have hderiv_lt1 : ∀ s < (1 : ℝ), deriv (fun t ↦ xTilde t 0) s = 0 := fun s hs ↦
    ((Filter.eventuallyEq_of_mem (Iio_mem_nhds hs) fun t ht ↦ by simp [xTilde, ht.le] :
      (fun t ↦ xTilde t 0) =ᶠ[nhds s] fun _ ↦ 0).deriv_eq).trans (deriv_const _ _)
  have hderiv_gt1 : ∀ s > (1 : ℝ), deriv (fun t ↦ xTilde t 0) s = 18 * s - 18 := fun s hs ↦ by
    rw [(Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) fun t ht ↦ by
      simp [xTilde, not_le.mpr ht]; ring :
      (fun t ↦ xTilde t 0) =ᶠ[nhds s] fun t ↦ 9 * t ^ 2 + (-18) * t + 9).deriv_eq,
      deriv_quad_fn]; ring
  have hderiv_at1 : deriv (fun t ↦ xTilde t 0) 1 = 0 :=
    HasDerivAt.deriv (hasDerivAt_iff_tendsto_slope.mpr (Metric.tendsto_nhdsWithin_nhds.mpr
      fun ε hε ↦ ⟨ε / 9, div_pos hε (by norm_num), fun {t} hne hd ↦ by
        rw [Real.dist_eq] at hd ⊢; rw [sub_zero, slope_def_field]; by_cases ht1 : t ≤ 1
        · simp [xTilde, ht1, hε]
        · have hne' : t - 1 ≠ 0 := sub_ne_zero.mpr hne
          have hslope : (xTilde t 0 - xTilde 1 0) / (t - 1) = 9 * (t - 1) := by
            simp [xTilde, ht1]; field_simp
          rw [hslope, abs_mul, abs_of_pos (by norm_num)]; linarith⟩))
  have hseg0 : collocationSegBound mesh tCol Lderiv xTilde 1 0 0 = 0 := by
    rw [collocationSegBound_apply, hl0, hr0]; simp [tCol, Lderiv]
  have hseg1 : collocationSegBound mesh tCol Lderiv xTilde 1 0 1 = 9 := by
    rw [collocationSegBound_apply, hl1, hr1]
    trans (∫ ξ in (1 : ℝ)..2, (18 : ℝ) * (ξ - 1))
    · refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hξ; simp [tCol, Lderiv, abs_of_nonneg (sub_nonneg.mpr hξ.1)]
    · rw [integral_mul_sub_eq 1 2 18]; norm_num
  have hw_ge : (9 : ℝ) ≤ relErrorScale mesh xTilde 0 := by
    rw [relErrorScale_apply]
    refine le_trans ?_ (Finset.le_sup' (fun j : Fin 3 ↦
      max |deriv (fun s ↦ xTilde s 0) (mesh.nodes j)| |xTilde (mesh.nodes j) 0|)
      (Finset.mem_univ 2))
    rw [hn2]; simp [xTilde]; norm_num
  have hseg_nn : ∀ k : Fin 2, 0 ≤ collocationSegBound mesh tCol Lderiv xTilde 1 0 k := fun k ↦
    collocationSegBound_nonneg mesh tCol Lderiv xTilde 1 0 le_rfl
      (fun k ↦ by fin_cases k <;> dsimp <;> norm_num [Lderiv]) k
  have hlit_eq : literalCollIUT = 2 := by
    refine sSup_Icc_eq_of_le_of_gt (by norm_num) (by norm_num) ?_ fun τ h ↦ by linarith [h.1, h.2]
    dsimp only [literalCollRHS, M]
    simp only [zero_add, ← collocationSegBound_apply, weightedNorm_one_fin1]
    rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ div_nonneg (hseg_nn k)
      (relErrorScale_add_one_pos mesh xTilde 0).le), ← Finset.sum_div]
    exact (div_le_div_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg (fun k _ ↦
      Finset.mem_univ k : mesh.activeSegs 2 ⊆ Finset.univ) fun k _ _ ↦ hseg_nn k).trans
      (by rw [Fin.sum_univ_two, hseg0, hseg1]; norm_num : (∑ k : Fin 2,
        collocationSegBound mesh tCol Lderiv xTilde 1 0 k) ≤ 9)) (by linarith)).trans
      ((div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 9) (by norm_num : (0 : ℝ) < 10)
        (by linarith)).trans (by norm_num [Δ]))
  have hrep_eq : collocationTriggerIUT mesh tCol Lderiv xTilde 1 M 0 0 0 Δ = 1 := by
    rw [collocationTriggerIUT_apply]
    refine sSup_Icc_eq_of_le_of_gt (by norm_num) (by norm_num) ?_ fun τ ⟨hgt, _⟩ ↦ ?_
    · rw [collocationTriggerRHS_apply, collocationActiveBound_apply, weightedNorm_one_fin1,
        abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hseg_nn k), show Real.exp
        ((diagRootInducedNorm 1 M / minRootWeight 1 M) * 0 * 1) = 1 from by norm_num, show
        diagRootInducedNorm 1 M * (2 * 0 + 1 * 0) = 0 from by norm_num]
      have hsub : mesh.activeSegs (0 + 1) ⊆ ({0} : Finset (Fin 2)) := fun k hk ↦ by
        rw [zero_add, mesh.mem_activeSegs_iff] at hk
        fin_cases k
        · exact Finset.mem_singleton_self 0
        · exfalso; dsimp at hk; linarith [hn1]
      linarith [(Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hseg_nn k).trans
        (by simp only [Finset.sum_singleton, hseg0]; exact le_rfl),
        show (0 : ℝ) ≤ Δ from by norm_num [Δ]]
    · rw [collocationTriggerRHS_apply, collocationActiveBound_apply, weightedNorm_one_fin1,
        abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hseg_nn k)]
      nlinarith [hseg1.ge.trans (Finset.single_le_sum (fun k _ ↦ hseg_nn k) (by
        rw [mesh.mem_activeSegs_iff, hl1]; linarith : (1 : Fin 2) ∈ mesh.activeSegs (0 + τ))),
        show (1 : ℝ) ≤ Real.exp ((diagRootInducedNorm 1 M / minRootWeight 1 M) * 0 * τ) from by
          norm_num, show 0 ≤ diagRootInducedNorm 1 M * (2 * 0 + τ * 0) from by norm_num]
  refine ⟨isPlantTrajectory_const_zero 0 f fun _ _ ↦ rfl, fun k i ↦ by
      obtain rfl := Fin.eq_zero i; fin_cases k <;> dsimp
      · refine ⟨0, by simp, fun t ht ↦ ?_⟩; rw [hn0, hn1] at ht; simp [xTilde, ht.2]
      · refine ⟨Polynomial.C 9 * Polynomial.X ^ 2 + Polynomial.C (-18) * Polynomial.X +
          Polynomial.C 9, natDegree_quad_le 9 (-18) 9, fun t ht ↦ ?_⟩
        rw [hn1, hn2] at ht; rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · simp [xTilde]; norm_num
        · simp [xTilde, not_le.mpr hgt]; ring,
    fun k ↦ by fin_cases k <;> dsimp <;> [rw [hn0, hn1]; rw [hn1, hn2]] <;> norm_num [tCol],
    fun k i ↦ by obtain rfl := Fin.eq_zero i; fin_cases k <;> dsimp <;>
      [simp [tCol, hderiv_lt1 0 zero_lt_one, f]; simp [tCol, hderiv_at1, f]],
    fun k ξ hξ i ↦ by
      obtain rfl := Fin.eq_zero i; fin_cases k
      · dsimp at hξ ⊢; rw [hn0, hn1] at hξ
        simp [tCol, Lderiv, hderiv_lt1 ξ hξ.2, hderiv_lt1 0 zero_lt_one]
      · dsimp at hξ ⊢; rw [hn1, hn2] at hξ
        simp only [tCol, Lderiv, hderiv_gt1 ξ hξ.1, hderiv_at1, abs_of_pos (sub_pos.mpr hξ.1),
          Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
        rw [abs_of_pos (by linarith [hξ.1])]; linarith,
    fun _ _ _ ↦ rfl, isStateLipschitz_zero zero_lt_one f fun _ _ _ _ ↦ rfl,
    (by ext i; obtain rfl := Fin.eq_zero i; simp [xTilde, measuredState_apply, z]),
    isBoundedSignal_zero zero_lt_one, hlit_eq, ⟨by norm_num, by rw [hlit_eq]; norm_num⟩,
    ?_, hrep_eq⟩
  rw [weightedNorm_one_fin1]; simp [measuredPredictionError_apply, xTilde, measuredState_apply, z,
    Δ]; norm_num

/-- **Counterexample to the coordinatewise state-difference bound in Theorem 2 (`th:CollTrig`):**
On the 2D coupled linear system `ẋ₁ = x₂, ẋ₂ = 0` (`L_x = 1` in `ℓ¹`) over `[0, 6]` (`K = 1`),
`x(t) = (100000, 0)`, `x̃(t) = (100000, 100 t²)`, `tCol = ![0]`, `Lderiv = ![200]`,
`M = ![1, 1]`, and `Δ = 10`, all Theorem 2 hypotheses hold, yet:
1. Even without `1 / (w_i + 1)`, the coordinatewise local residual integral in coordinate `0`
   is `3600 < 7200 = quadratureError mesh f xTilde u 0 0`.
2. The literal eq. (20) trigger time satisfies `3 / 5 ≤ literalCollIUT`, yet at `t = 1 / 2 < 3 / 5`
   the weighted prediction error norm is `25 > 10 = Δ` (repaired `collocationTriggerIUT = 0`). -/
theorem counterexample_th2_coord_vs_vector_lipschitz :
    let mesh := Mesh.uniform 1 Nat.one_pos 0 6 (by norm_num)
    let M : Fin 2 → ℝ := ![1, 1]; let Δ : ℝ := 10
    let f : ℝ → (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun _ x _ ↦ ![x 1, 0]
    let x : ℝ → (Fin 2 → ℝ) := fun _ ↦ ![100000, 0]
    let xTilde : ℝ → (Fin 2 → ℝ) := fun t ↦ ![100000, 100 * t ^ 2]
    let z2 : ℝ → (Fin 2 → ℝ) := fun _ ↦ 0; let u : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let tCol : Fin 1 → ℝ := ![0]; let Lderiv : Fin 1 → ℝ := ![200]
    let coordSegBound : Fin 1 → Fin 2 → ℝ := fun k i ↦ ∫ ξ in mesh.leftNode k..mesh.rightNode k,
      (Lderiv k * |ξ - tCol k| + 1 * |xTilde (tCol k) i - xTilde ξ i|)
    let literalCollRHS : ℝ → ℝ := fun τ ↦ (weightedNorm 1 M (fun i ↦ ∑ k ∈ mesh.activeSegs
      (0 + τ), coordSegBound k i / (relErrorScale mesh xTilde i + 1)) + diagRootInducedNorm 1 M *
      (2 * 0 + τ * 0)) * Real.exp ((diagRootInducedNorm 1 M / minRootWeight 1 M) * 1 * τ)
    let literalCollIUT : ℝ := sSup {τ | τ ∈ Icc 0 (6 - 0) ∧ literalCollRHS τ ≤ Δ}
    IsPlantTrajectory f x u z2 0 6 ∅ ∧ IsPiecewisePolyOnMesh mesh 2 xTilde ∧
    (∀ k : Fin 1, tCol k ∈ Icc (mesh.leftNode k) (mesh.rightNode k)) ∧
    (∀ k i, deriv (fun s ↦ xTilde s i) (tCol k) = f (tCol k) (xTilde (tCol k)) (u (tCol k)) i) ∧
    (∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k), ∀ i,
      |deriv (fun s ↦ xTilde s i) ξ - deriv (fun s ↦ xTilde s i) (tCol k)| ≤
        Lderiv k * |ξ - tCol k|) ∧
    (∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k),
      f ξ (xTilde ξ) (u ξ) = f (tCol k) (xTilde ξ) (u (tCol k))) ∧
    IsStateLipschitz 1 1 f 0 6 ∧ xTilde 0 = measuredState x z2 0 ∧ IsBoundedSignal 1 0 z2 0 6 ∧
    coordSegBound 0 0 < quadratureError mesh f xTilde u 0 0 ∧
    (1 / 2 : ℝ) ∈ Ico 0 literalCollIUT ∧
    Δ < weightedNorm 1 M (measuredPredictionError xTilde x z2 (1 / 2)) ∧
    collocationTriggerIUT mesh tCol Lderiv xTilde 1 M 1 0 0 Δ = 0 := by
  intro mesh M Δ f x xTilde z2 u tCol Lderiv coordSegBound literalCollRHS literalCollIUT
  have ⟨hl0, hr0, hn6⟩ : mesh.leftNode 0 = 0 ∧ mesh.rightNode 0 = 6 ∧ mesh.nodes 1 = 6 := by
    dsimp [mesh]; norm_num
  have hderiv0 : ∀ s : ℝ, deriv (fun t ↦ xTilde t 0) s = 0 := fun s ↦ by
    rw [show (fun t ↦ xTilde t 0) = fun _ ↦ (100000 : ℝ) from rfl, deriv_const]
  have hderiv1 : ∀ s : ℝ, deriv (fun t ↦ xTilde t 1) s = 200 * s := fun s ↦ by
    rw [show (fun t ↦ xTilde t 1) = fun t ↦ (100 : ℝ) * t ^ 2 + 0 * t + 0 from
      funext fun t ↦ by simp [xTilde], deriv_quad_fn]; ring
  have hcoord0 : coordSegBound 0 0 = 3600 := by
    dsimp only [coordSegBound]; rw [hl0, hr0]
    trans (∫ ξ in (0 : ℝ)..6, (200 : ℝ) * (ξ - 0))
    · refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hξ; simp [tCol, Lderiv, xTilde, abs_of_nonneg hξ.1]
    · rw [integral_mul_sub_eq 0 6 200]; norm_num
  have hquad0 : quadratureError mesh f xTilde u 0 0 = 7200 := by
    rw [quadratureError_apply, hl0, hr0, show (fun τ : ℝ ↦ |absLocalError f xTilde u τ 0|) =
      fun τ ↦ 100 * τ ^ 2 from funext fun τ ↦ by rw [absLocalError_apply, hderiv0]; simp [f,
      xTilde], integral_mul_sq_eq 0 6 100]; norm_num
  have hcoord1 : coordSegBound 0 1 = 10800 := by
    dsimp only [coordSegBound]; rw [hl0, hr0]
    trans (∫ ξ in (0 : ℝ)..6, ((200 : ℝ) * (ξ - 0) + 100 * ξ ^ 2))
    · refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hξ; simp [tCol, Lderiv, xTilde, abs_of_nonneg hξ.1]
    · rw [intervalIntegral.integral_add
        ((by fun_prop : Continuous fun ξ : ℝ ↦ (200 : ℝ) * (ξ - 0)).intervalIntegrable 0 6)
        ((by fun_prop : Continuous fun ξ : ℝ ↦ (100 : ℝ) * ξ ^ 2).intervalIntegrable 0 6),
        integral_mul_sub_eq 0 6 200, integral_mul_sq_eq 0 6 100]; norm_num
  have hw0 : (100000 : ℝ) ≤ relErrorScale mesh xTilde 0 := by
    rw [relErrorScale_apply]
    refine le_trans ?_ (Finset.le_sup' (fun j : Fin 2 ↦
      max |deriv (fun s ↦ xTilde s 0) (mesh.nodes j)| |xTilde (mesh.nodes j) 0|)
      (Finset.mem_univ 0))
    simp [xTilde]
  have hw1 : (3600 : ℝ) ≤ relErrorScale mesh xTilde 1 := by
    rw [relErrorScale_apply]
    refine le_trans ?_ (Finset.le_sup' (fun j : Fin 2 ↦
      max |deriv (fun s ↦ xTilde s 1) (mesh.nodes j)| |xTilde (mesh.nodes j) 1|)
      (Finset.mem_univ 1))
    rw [hn6]; simp [xTilde]; norm_num
  have hlit_le : literalCollRHS (3 / 5) ≤ Δ := by
    dsimp only [literalCollRHS, M]
    rw [diagRootInducedNorm_one_fin2, minRootWeight_one_fin2, div_one, one_mul,
      weightedNorm_one_fin2]
    simp only [mul_zero, add_zero]
    have hterm : ∀ i : Fin 2, |∑ k ∈ mesh.activeSegs (0 + 3 / 5), coordSegBound k i /
        (relErrorScale mesh xTilde i + 1)| ≤ coordSegBound 0 i /
        (relErrorScale mesh xTilde i + 1) := fun i ↦ by
      have hnn : 0 ≤ coordSegBound 0 i / (relErrorScale mesh xTilde i + 1) := by
        fin_cases i <;> dsimp <;> [rw [hcoord0]; rw [hcoord1]] <;>
          exact div_nonneg (by norm_num) (relErrorScale_add_one_pos mesh xTilde _).le
      rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ by obtain rfl := Fin.eq_zero k; exact hnn)]
      exact (Finset.sum_le_sum_of_subset_of_nonneg (fun k _ ↦ Finset.mem_singleton.mpr
        (Fin.eq_zero k)) fun k _ _ ↦ by obtain rfl := Fin.eq_zero k; exact hnn).trans (by simp)
    nlinarith [hterm 0, hterm 1, Real.exp_pos (1 * (3 / 5) : ℝ), (exp_le_inv_one_sub
      (by norm_num : (1 * (3 / 5) : ℝ) < 1)).trans (by norm_num : (1 - (1 * (3 / 5) : ℝ))⁻¹ ≤
      5 / 2), show coordSegBound 0 0 / (relErrorScale mesh xTilde 0 + 1) ≤ 3600 / 100001 from by
        rw [hcoord0]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith),
      show coordSegBound 0 1 / (relErrorScale mesh xTilde 1 + 1) ≤ 10800 / 3601 from by
        rw [hcoord1]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith),
      abs_nonneg (∑ k ∈ mesh.activeSegs (0 + 3 / 5), coordSegBound k 0 /
        (relErrorScale mesh xTilde 0 + 1)), abs_nonneg (∑ k ∈ mesh.activeSegs (0 + 3 / 5),
        coordSegBound k 1 / (relErrorScale mesh xTilde 1 + 1))]
  have hrep_zero : collocationTriggerIUT mesh tCol Lderiv xTilde 1 M 1 0 0 Δ = 0 := by
    rw [collocationTriggerIUT_apply]
    refine sSup_Icc_eq_of_le_of_gt le_rfl (by norm_num) ?_ fun τ ⟨hpos, _⟩ ↦ ?_
    · have hemp : mesh.activeSegs (0 + 0) = ∅ := Finset.eq_empty_of_forall_notMem fun k hk ↦ by
        obtain rfl := Fin.eq_zero k; rw [zero_add, mesh.mem_activeSegs_iff, hl0] at hk
        exact hk.false
      rw [collocationTriggerRHS_apply, collocationActiveBound_apply, hemp]
      simp [M, weightedNorm_one_fin2, Δ]
    · have hseg_nn : ∀ k : Fin 1, 0 ≤ collocationSegBound mesh tCol Lderiv xTilde 1 1 k :=
        fun k ↦ collocationSegBound_nonneg mesh tCol Lderiv xTilde 1 1 zero_le_one
          (fun k ↦ by obtain rfl := Fin.eq_zero k; norm_num [Lderiv]) k
      have hseg_ge : (3600 : ℝ) ≤ collocationSegBound mesh tCol Lderiv xTilde 1 1 0 := by
        have hxT_cont : Continuous xTilde := continuous_pi fun i ↦ by
          fin_cases i <;> dsimp [xTilde] <;> continuity
        have hint1 : IntervalIntegrable (fun ξ ↦ Lderiv 0 * |ξ - tCol 0| +
            1 * |xTilde (tCol 0) 0 - xTilde ξ 0|) volume 0 6 :=
          (by dsimp [xTilde]; fun_prop : Continuous fun ξ ↦ Lderiv 0 * |ξ - tCol 0| +
            1 * |xTilde (tCol 0) 0 - xTilde ξ 0|).intervalIntegrable 0 6
        have hint2 : IntervalIntegrable (fun ξ ↦ Lderiv 0 * |ξ - tCol 0| +
            1 * lpVecNorm 1 (xTilde (tCol 0) - xTilde ξ)) volume 0 6 :=
          ((continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))).add
            (continuous_const.mul ((continuous_lpVecNorm_local le_rfl).comp
              (continuous_const.sub hxT_cont)))).intervalIntegrable 0 6
        rw [collocationSegBound_apply, ← hcoord0]; dsimp only [coordSegBound]; rw [hl0, hr0]
        exact intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun ξ _ ↦
          add_le_add_right (mul_le_mul_of_nonneg_left (abs_coord_le_lpVecNorm zero_lt_one
            (xTilde (tCol 0) - xTilde ξ) 0) zero_le_one) _
      rw [collocationTriggerRHS_apply, collocationActiveBound_apply, weightedNorm_one_fin2,
        diagRootInducedNorm_one_fin2, minRootWeight_one_fin2]
      nlinarith [(hseg_ge.trans (Finset.single_le_sum (fun k _ ↦ hseg_nn k) (by
        rw [mesh.mem_activeSegs_iff, hl0]; linarith : (0 : Fin 1) ∈ mesh.activeSegs
        (0 + τ)))).trans (le_abs_self _), show (1 : ℝ) ≤ Real.exp ((1 / 1 : ℝ) * 1 * τ) from
          Real.one_le_exp (by positivity)]
  refine ⟨isPlantTrajectory_const_zero ![100000, 0] f fun _ i ↦ by fin_cases i <;> rfl,
    fun _ i ↦ by fin_cases i <;> dsimp <;> [exact ⟨Polynomial.C 100000, by simp, fun t _ ↦ by
      simp [xTilde]⟩; exact ⟨Polynomial.C 100 * Polynomial.X ^ 2 + Polynomial.C 0 *
      Polynomial.X + Polynomial.C 0, natDegree_quad_le 100 0 0, fun t _ ↦ by simp [xTilde]⟩],
    fun k ↦ by obtain rfl := Fin.eq_zero k; rw [hl0, hr0]; norm_num [tCol],
    fun k i ↦ by obtain rfl := Fin.eq_zero k; fin_cases i <;> dsimp <;> simp [tCol, f, xTilde],
    fun k ξ hξ i ↦ by obtain rfl := Fin.eq_zero k; fin_cases i <;> dsimp <;> [simp [tCol,
      Lderiv, hderiv0]; (rw [hl0, hr0] at hξ; simp [tCol, Lderiv, hderiv1, abs_of_pos hξ.1])],
    fun _ _ _ ↦ rfl, fun _ _ x₁ x₂ _ ↦ by rw [lpVecNorm_def, weightedLpNorm_def,
      lpVecNorm_def, weightedLpNorm_def]; simp [f], by ext i; fin_cases i <;> simp
      [xTilde, measuredState_apply, x, z2], isBoundedSignal_zero zero_lt_one, by
      rw [hcoord0, hquad0]; norm_num, ⟨by norm_num, (by norm_num : (1 / 2 : ℝ) < 3 / 5).trans_le
      (le_csSup ⟨(6 - 0 : ℝ), fun _ hs ↦ hs.1.2⟩ ⟨⟨by norm_num, by norm_num⟩, hlit_le⟩)⟩,
    ?_, hrep_zero⟩
  rw [weightedNorm_one_fin2]; simp [measuredPredictionError_apply, xTilde, measuredState_apply, x,
    z2, Δ]; norm_num

/-- **Counterexample showing `th:CollTrig` fails without segmentwise time/input invariance:**
On the 1D time- and input-varying system `ẋ = f(t, x, u) = 2 t + 2 u(t)` over `[0, 1]` (`K = 1`)
with `u(t) = t`, exact solution `x(t) = 2 t²`, `x̃(t) = 0`, `θ = 0`, `v = 0`, `tCol = ![0]`,
`Lderiv = ![0]`, `M = ![1]`, and `Δ = 1 / 2`, all hypotheses of Theorem 2 except segmentwise
time/input invariance hold (`L_x = 0`, `x̃` is polynomial and exact-collocated at `tCol 0 = 0`),
`collocationSegBound` vanishes so both the literal eq. (20) trigger time and repaired
`collocationTriggerIUT` equal `1`, yet at `t = 3 / 4 ∈ [0, 1)` the weighted prediction error
norm is `9 / 8 > 1 / 2 = Δ`. -/
theorem counterexample_th2_time_and_input_variation :
    let mesh := Mesh.uniform 1 Nat.one_pos 0 1 zero_lt_one
    let M : Fin 1 → ℝ := ![1]; let Δ : ℝ := 1 / 2
    let f : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun t _ u ↦ ![2 * t + 2 * u 0]
    let u : ℝ → (Fin 1 → ℝ) := fun t ↦ ![t]
    let x : ℝ → (Fin 1 → ℝ) := fun t ↦ ![2 * t ^ 2]
    let xTilde : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let z : ℝ → (Fin 1 → ℝ) := fun _ ↦ 0
    let tCol : Fin 1 → ℝ := ![0]; let Lderiv : Fin 1 → ℝ := ![0]
    let literalCollRHS : ℝ → ℝ := fun τ ↦ (weightedNorm 1 M (fun i ↦ ∑ k ∈ mesh.activeSegs
      (0 + τ), (∫ ξ in mesh.leftNode k..mesh.rightNode k, (Lderiv k * |ξ - tCol k| +
        0 * |xTilde (tCol k) i - xTilde ξ i|)) / (relErrorScale mesh xTilde i + 1)) +
      diagRootInducedNorm 1 M * (2 * 0 + τ * 0)) *
      Real.exp ((diagRootInducedNorm 1 M / minRootWeight 1 M) * 0 * τ)
    let literalCollIUT : ℝ := sSup {τ | τ ∈ Icc 0 (1 - 0) ∧ literalCollRHS τ ≤ Δ}
    IsPlantTrajectory f x u z 0 1 ∅ ∧ IsPiecewisePolyOnMesh mesh 2 xTilde ∧
    (∀ k : Fin 1, tCol k ∈ Icc (mesh.leftNode k) (mesh.rightNode k)) ∧
    (∀ k i, deriv (fun s ↦ xTilde s i) (tCol k) = f (tCol k) (xTilde (tCol k)) (u (tCol k)) i) ∧
    (∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k), ∀ i,
      |deriv (fun s ↦ xTilde s i) ξ - deriv (fun s ↦ xTilde s i) (tCol k)| ≤
        Lderiv k * |ξ - tCol k|) ∧
    IsStateLipschitz 1 0 f 0 1 ∧ xTilde 0 = measuredState x z 0 ∧
    IsBoundedSignal 1 0 z 0 1 ∧
    ¬ (∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k),
      f ξ (xTilde ξ) (u ξ) = f (tCol k) (xTilde ξ) (u (tCol k))) ∧
    literalCollIUT = 1 ∧
    collocationTriggerIUT mesh tCol Lderiv xTilde 1 M 0 0 0 Δ = 1 ∧
    (3 / 4 : ℝ) ∈ Ico 0 literalCollIUT ∧
    (3 / 4 : ℝ) ∈ Ico 0 (collocationTriggerIUT mesh tCol Lderiv xTilde 1 M 0 0 0 Δ) ∧
    Δ < weightedNorm 1 M (measuredPredictionError xTilde x z (3 / 4)) := by
  intro mesh M Δ f u x xTilde z tCol Lderiv literalCollRHS literalCollIUT
  have ⟨hl0, hr0⟩ : mesh.leftNode 0 = 0 ∧ mesh.rightNode 0 = 1 := by dsimp [mesh]; norm_num
  have hx_traj : IsPlantTrajectory f x u z 0 1 ∅ :=
    ⟨continuousOn_pi.mpr fun i ↦ by
        obtain rfl := Fin.eq_zero i; dsimp [x]; fun_prop,
      fun t _ i ↦ by
        obtain rfl := Fin.eq_zero i
        simpa [f, x, u, z, two_mul] using ((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).congr_deriv
          (by ring),
      fun i ↦ by
        obtain rfl := Fin.eq_zero i
        have hfn : (fun t ↦ deriv (fun s ↦ x s 0) t) = fun t ↦ 4 * t := funext fun t ↦
          (((hasDerivAt_pow 2 t).const_mul (2 : ℝ)).congr_deriv (by ring)).deriv
        rw [hfn]; exact (continuous_const.mul continuous_id).intervalIntegrable 0 1⟩
  have hxT_poly : IsPiecewisePolyOnMesh mesh 2 xTilde := fun _ i ↦
    Fin.eq_zero i ▸ ⟨0, by simp, fun _ _ ↦ by simp [xTilde]⟩
  have hnot_seg : ¬ (∀ k, ∀ ξ ∈ Ioo (mesh.leftNode k) (mesh.rightNode k),
      f ξ (xTilde ξ) (u ξ) = f (tCol k) (xTilde ξ) (u (tCol k))) := by
    intro h
    have h12 := congrFun (h 0 (1 / 2) ⟨by rw [hl0]; norm_num, by rw [hr0]; norm_num⟩) 0
    simp [f, u, tCol] at h12
  have hlit_rhs : ∀ τ : ℝ, literalCollRHS τ = 0 := fun τ ↦ by
    dsimp [literalCollRHS, M]
    simp [Lderiv, weightedNorm_one_fin1]
  have hlit_eq : literalCollIUT = 1 :=
    le_antisymm
      (csSup_le ⟨1, ⟨by norm_num, by norm_num⟩, by rw [hlit_rhs]; norm_num [Δ]⟩
        fun _ hs ↦ by linarith [hs.1.2])
      (le_csSup ⟨1, fun _ hs ↦ by linarith [hs.1.2]⟩
        ⟨⟨by norm_num, by norm_num⟩, by rw [hlit_rhs]; norm_num [Δ]⟩)
  have hrep_rhs : ∀ τ : ℝ,
      collocationTriggerRHS mesh tCol Lderiv xTilde 1 M 0 0 0 τ = 0 := fun τ ↦ by
    rw [collocationTriggerRHS_apply, collocationActiveBound_apply, weightedNorm_one_fin1]
    simp [Lderiv, xTilde]
  have hrep_eq : collocationTriggerIUT mesh tCol Lderiv xTilde 1 M 0 0 0 Δ = 1 := by
    rw [collocationTriggerIUT_apply]
    exact le_antisymm
      (csSup_le ⟨1, ⟨by norm_num, by norm_num⟩, by rw [hrep_rhs]; norm_num [Δ]⟩
        fun _ hs ↦ by linarith [hs.1.2])
      (le_csSup ⟨1, fun _ hs ↦ by linarith [hs.1.2]⟩
        ⟨⟨by norm_num, by norm_num⟩, by rw [hrep_rhs]; norm_num [Δ]⟩)
  refine ⟨hx_traj, hxT_poly,
    fun k ↦ by obtain rfl := Fin.eq_zero k; rw [hl0, hr0]; norm_num [tCol],
    fun k i ↦ by obtain rfl := Fin.eq_zero k; obtain rfl := Fin.eq_zero i
                 simp [tCol, f, u, xTilde],
    fun k _ _ i ↦ by obtain rfl := Fin.eq_zero k; obtain rfl := Fin.eq_zero i
                     simp [tCol, Lderiv, xTilde],
    isStateLipschitz_zero zero_lt_one f fun _ _ _ _ ↦ rfl,
    by ext i; obtain rfl := Fin.eq_zero i; simp [xTilde, measuredState_apply, x, z],
    isBoundedSignal_zero zero_lt_one, hnot_seg, hlit_eq, hrep_eq,
    ⟨by norm_num, by rw [hlit_eq]; norm_num⟩, ⟨by norm_num, by rw [hrep_eq]; norm_num⟩, ?_⟩
  rw [weightedNorm_one_fin1]
  simp [measuredPredictionError_apply, xTilde, measuredState_apply, x, z, Δ]; norm_num

end WitnessAndCounterexamples

end Papers.arxiv_2105_13799
