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

public import PaperLib.Geometry.ComplexGeometricAnalysis.HessianSublevelComparison
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejYau

/-!
# Setup, Degenerating Background Forms, and Case Constants (`arXiv:2106.03913`, Section 2)

Foundational definitions, PDE predicates, Orlicz/Lebesgue density functionals, case exponents
`γ₁, γ₂, γ₃`, and external background hypotheses for Guo–Phong–Tong's uniform stability
estimates for the complex Monge–Ampère and $k$-Hessian equations.

## Main declarations

* `Papers.arxiv_2106_03913.degeneratingForm`: $\omega_t = \chi + t\omega$ ($t \in (0, 1]$).
* `Papers.arxiv_2106_03913.kHessianMass` and `Papers.arxiv_2106_03913.kahlerFamilyVol`:
  normalized mass $c_t / \binom{n}{k}$ and volume $V_t$.
* `Papers.arxiv_2106_03913.IsKHessianDensitySol` and
  `Papers.arxiv_2106_03913.IsSupDiffNormalized`: smooth $k$-Hessian equations and symmetric
  supremum difference normalization $\max_X (u_t - v_t) = \max_X (v_t - u_t)$.
* `Papers.arxiv_2106_03913.l1LogLPNorm` and `Papers.arxiv_2106_03913.lpDensityNorm`:
  $L^1(\log L)^{p_1}$ and $L^{p_a}$ density norms.
* `Papers.arxiv_2106_03913.delta1`, `Papers.arxiv_2106_03913.q2`,
  `Papers.arxiv_2106_03913.q3`,
  `Papers.arxiv_2106_03913.sigma1`, `Papers.arxiv_2106_03913.sigma2`,
  `Papers.arxiv_2106_03913.sigma3`, `Papers.arxiv_2106_03913.gamma1`,
  `Papers.arxiv_2106_03913.gamma2`, `Papers.arxiv_2106_03913.gamma3`: case exponents and rate
  functions.
* `Papers.arxiv_2106_03913.TwistedKHessianSolvable`,
  `Papers.arxiv_2106_03913.HasCaseIOscBound`,
  `Papers.arxiv_2106_03913.HasCaseIIOscBound`,
  `Papers.arxiv_2106_03913.HasCaseIIIOscBound`: explicit background existence and uniform
  $L^\infty$ oscillation bounds cited in Section 2.

## Source correspondence

* `main.tex` (`arXiv:2106.03913`): Section 2, `\label{cases}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2106_03913

/-! ### Part 1: Degenerating Kähler Family and Complex $k$-Hessian PDE Setup -/

section DegeneratingFamily

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The degenerating family of background $(1, 1)$-forms $\omega_t = \chi + t \omega$. -/
def degeneratingForm (χ «ω» : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) : SmoothTwoForm 𝓘(ℝ, E) M :=
  χ + t • «ω»

omit [FiniteDimensional ℂ E] in
/-- Definitional unfolding of `degeneratingForm`. -/
theorem degeneratingForm_def (χ «ω» : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) :
    degeneratingForm χ «ω» t = χ + t • «ω» := rfl

omit [FiniteDimensional ℂ E] in
/-- When `χ` is closed, $J_M$-invariant, and nonnegative, `ω` is Kähler, and `0 < t`,
`ω_t = χ + t • ω` is Kähler. -/
theorem isKahler_degeneratingForm {χ «ω» : SmoothTwoForm 𝓘(ℝ, E) M}
    (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ x v, 0 ≤ χ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v))
    (hω : «ω».IsKahler E) {t : ℝ} (ht : 0 < t) :
    (degeneratingForm χ «ω» t).IsKahler E := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have htω : (t • «ω»).IsKahler E := hω.smul_of_pos ht
  rw [degeneratingForm_def, SmoothTwoForm.isKahler_iff]
  refine ⟨hχ_closed.add htω.isClosed, ⟨hχ_inv.add htω.invariant, ?_⟩⟩
  rw [SmoothTwoForm.tames_iff]
  intro x v hv
  have h1 : 0 ≤ χ.eval₂ x v (J x v) := hχ_nn x v
  have h2 : 0 < (t • «ω»).eval₂ x v (J x v) := SmoothTwoForm.tames_iff.mp htω.tames x v hv
  have hadd : (χ + t • «ω»).eval₂ x v (J x v) =
      χ.eval₂ x v (J x v) + (t • «ω»).eval₂ x v (J x v) := by
    simp [SmoothBundleForm.eval₂_apply]
  linarith

/-- Normalized mass constant
$m_t = \frac{1}{V_\omega}\int_M F_k(\omega_t)\,d\mu_\omega$ (`main.tex` line 77). -/
def kHessianMass [MeasurableSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (χ : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) (k : ℕ) : ℝ :=
  (∫ x, wedgePowerRatio hω hn (degeneratingForm χ «ω» t) k x ∂hω.kahlerVolMeasure) /
    (hω.kahlerVolMeasure Set.univ).toReal

/-- Definitional unfolding of `kHessianMass`. -/
theorem kHessianMass_def [MeasurableSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (χ : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) (k : ℕ) :
    kHessianMass hω hn χ t k =
      (∫ x, wedgePowerRatio hω hn (degeneratingForm χ «ω» t) k x ∂hω.kahlerVolMeasure) /
        (hω.kahlerVolMeasure Set.univ).toReal := rfl

/-- Total volume $V_t = \int_M (\omega_t^n / \omega^n)\,d\mu_\omega$ of $\omega_t$. -/
def kahlerFamilyVol [MeasurableSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (χ : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) : ℝ :=
  ∫ x, hω.maRatio (degeneratingForm χ «ω» t) hn x ∂hω.kahlerVolMeasure

/-- Definitional unfolding of `kahlerFamilyVol`. -/
theorem kahlerFamilyVol_def [MeasurableSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (χ : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) :
    kahlerFamilyVol hω hn χ t =
      ∫ x, hω.maRatio (degeneratingForm χ «ω» t) hn x ∂hω.kahlerVolMeasure := rfl

/-- Smooth admissible solution `u` to the complex $k$-Hessian equation
$(\omega_t + i\partial\bar\partial u)^k \wedge \omega^{n-k} = c_t e^f \omega^n$ (`eqn:main`). -/
def IsKHessianDensitySol [MeasurableSpace M] [CompactSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (χ : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) (k : ℕ)
    (u f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : Prop :=
  IsKPositive hω hn k ((degeneratingForm χ «ω» t).perturbedForm u) ∧
    ∀ x : M, wedgePowerRatio hω hn ((degeneratingForm χ «ω» t).perturbedForm u) k x =
      kHessianMass hω hn χ t k * Real.exp (f x)

/-- Symmetric supremum difference normalization $\max_X (u - v) = \max_X (v - u)$. -/
def IsSupDiffNormalized (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : Prop :=
  sSup (Set.range fun x : M ↦ u x - v x) = sSup (Set.range fun x : M ↦ v x - u x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Definitional unfolding of `IsSupDiffNormalized`. -/
theorem IsSupDiffNormalized_def (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    IsSupDiffNormalized u v ↔
      sSup (Set.range fun x : M ↦ u x - v x) = sSup (Set.range fun x : M ↦ v x - u x) := Iff.rfl

/-- Oscillation $\mathrm{osc}_X u = \sup_X u - \inf_X u$ of a continuous function on $M$. -/
def oscillationOn (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) : ℝ :=
  sSup (Set.range u) - sInf (Set.range u)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Definitional unfolding of `oscillationOn`. -/
theorem oscillationOn_def (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    oscillationOn u = sSup (Set.range u) - sInf (Set.range u) := rfl

/-- Orlicz $L^1(\log L)^p(\mu)$ functional $\int_M |g| (\log(e + |g|))^p \, d\mu$. -/
def l1LogLPNorm [MeasurableSpace M] (p : ℝ) (g : M → ℝ) (μ : Measure M) : ℝ :=
  ∫ x, |g x| * (Real.log (Real.exp 1 + |g x|)) ^ p ∂μ

omit [TopologicalSpace M] in
/-- Definitional unfolding of `l1LogLPNorm`. -/
theorem l1LogLPNorm_def [MeasurableSpace M] (p : ℝ) (g : M → ℝ) (μ : Measure M) :
    l1LogLPNorm p g μ = ∫ x, |g x| * (Real.log (Real.exp 1 + |g x|)) ^ p ∂μ := rfl

/-- $L^p(\mu)$ integral functional $\left(\int_M |g|^p \, d\mu\right)^{1/p}$. -/
def lpDensityNorm [MeasurableSpace M] (p : ℝ) (g : M → ℝ) (μ : Measure M) : ℝ :=
  (∫ x, |g x| ^ p ∂μ) ^ ((1 : ℝ) / p)

omit [TopologicalSpace M] in
/-- Definitional unfolding of `lpDensityNorm`. -/
theorem lpDensityNorm_def [MeasurableSpace M] (p : ℝ) (g : M → ℝ) (μ : Measure M) :
    lpDensityNorm p g μ = (∫ x, |g x| ^ p ∂μ) ^ ((1 : ℝ) / p) := rfl

end DegeneratingFamily

/-! ### Part 2: Ratio Bounds for $m_t / V_t$ in Cases I, II, and III -/

section MassVolumeRatios

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

private lemma tendsto_finset_sum_of_mem {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun m : ℕ ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih =>
    have hfun : (fun m : ℕ ↦ ∑ i ∈ insert b s, f i m) = fun m ↦ f b m + ∑ i ∈ s, f i m := by
      funext m; exact Finset.sum_insert hb
    rw [hfun, Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [BorelSpace M] [T2Space M] in
/-- In Case I ($k = n$), `kHessianMass hω hn χ t n = kahlerFamilyVol hω hn χ t / V_ω`. -/
theorem kHessianMass_n_eq_kahlerFamilyVol {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (χ : SmoothTwoForm 𝓘(ℝ, E) M) (t : ℝ) :
    kHessianMass hω hn χ t n =
      kahlerFamilyVol hω hn χ t / (hω.kahlerVolMeasure Set.univ).toReal := by
  simp only [kHessianMass, kahlerFamilyVol, wedgePowerRatio_n_eq_maRatio]

omit [T2Space M] in
/-- Positivity of `kahlerFamilyVol hω hn χ t` when `χ` is closed, invariant, nonnegative and
`0 < t`. -/
theorem kahlerFamilyVol_pos [Nonempty M] {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) {χ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht : 0 < t) :
    0 < kahlerFamilyVol hω hn χ t := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  let _ : Measure.IsOpenPosMeasure hω.kahlerVolMeasure := hω.isOpenPosMeasure_kahlerVolMeasure
  have hωt := isKahler_degeneratingForm hχ_closed hχ_inv hχ_nn hω ht
  have hcont : Continuous (hω.maRatio (degeneratingForm χ «ω» t) hn) :=
    (hω.contMDiff_maRatio _ hn).continuous
  have hpos : ∀ x : M, 0 < hω.maRatio (degeneratingForm χ «ω» t) hn x :=
    fun x ↦ hω.maRatio_pos hωt hn x
  have hint : Integrable (hω.maRatio (degeneratingForm χ «ω» t) hn) hω.kahlerVolMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hint).mpr ?_
  have hsupp : Function.support (hω.maRatio (degeneratingForm χ «ω» t) hn) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (hpos x).ne'
  rw [hsupp]
  exact hω.kahlerVolMeasure_univ_pos

omit [T2Space M] in
/-- Positivity of `kHessianMass hω hn χ t k` for `1 ≤ k ≤ n`, closed invariant nonnegative `χ`,
and `0 < t`. -/
theorem kHessianMass_pos [Nonempty M] {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht : 0 < t) :
    0 < kHessianMass hω hn χ t k := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  let _ : Measure.IsOpenPosMeasure hω.kahlerVolMeasure := hω.isOpenPosMeasure_kahlerVolMeasure
  have hVω_pos : 0 < (hω.kahlerVolMeasure Set.univ).toReal :=
    ENNReal.toReal_pos hω.kahlerVolMeasure_univ_pos.ne' (measure_ne_top _ _)
  have hωt := isKahler_degeneratingForm hχ_closed hχ_inv hχ_nn hω ht
  have hωt_kpos : IsKPositive hω hn k (degeneratingForm χ «ω» t) :=
    isKPositive_mono hω hn hkn ((isKPositive_n_iff_isKahler hω hn hωt.isClosed).mpr hωt)
  have hcont : Continuous (wedgePowerRatio hω hn (degeneratingForm χ «ω» t) k) :=
    (contMDiff_wedgePowerRatio hω hn _ k).continuous
  have hpos : ∀ x : M, 0 < wedgePowerRatio hω hn (degeneratingForm χ «ω» t) k x :=
    fun x ↦ hωt_kpos.2 x k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)
  have hint : Integrable (wedgePowerRatio hω hn (degeneratingForm χ «ω» t) k) hω.kahlerVolMeasure :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold kHessianMass
  refine div_pos ((integral_pos_iff_support_of_nonneg (fun x ↦ (hpos x).le) hint).mpr ?_) hVω_pos
  have hsupp : Function.support (wedgePowerRatio hω hn (degeneratingForm χ «ω» t) k) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ (hpos x).ne'
  rw [hsupp]
  exact hω.kahlerVolMeasure_univ_pos

omit [T2Space M] in
/-- In Case II (`χ = 0`, `t = 1`, `k ≤ n`), `kHessianMass = 1`. -/
theorem kHessianMass_caseII [Nonempty M] {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hkn : k ≤ n) :
    kHessianMass hω hn 0 1 k = 1 := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  have hVω_pos : 0 < (hω.kahlerVolMeasure Set.univ).toReal :=
    ENNReal.toReal_pos hω.kahlerVolMeasure_univ_pos.ne' (measure_ne_top _ _)
  have hω1 : degeneratingForm (0 : SmoothTwoForm 𝓘(ℝ, E) M) «ω» 1 = «ω» := by
    simp [degeneratingForm_def]
  simp only [kHessianMass, hω1, wedgePowerRatio_self hω hn hkn, integral_const, measureReal_def,
    smul_eq_mul, mul_one]
  exact div_self hVω_pos.ne'

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
/-- Pointwise monotonicity `maRatio χ ≤ maRatio (χ + t • ω)` for closed nonnegative `χ` and `t > 0`.
-/
theorem maRatio_le_degeneratingForm {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht : 0 < t) (x : M) :
    hω.maRatio χ hn x ≤ hω.maRatio (degeneratingForm χ «ω» t) hn x := by
  let _ := kahlerRiemannianBundle hω
  have hω_nn : ∀ y v, 0 ≤ «ω».eval₂ y v
      (SmoothAlmostComplexStructure.ofComplexManifold E M y v) := fun y v ↦ by
    by_cases hv : v = 0
    · simp [hv]
    · exact (SmoothTwoForm.tames_iff.mp hω.tames y v hv).le
  have hstep : ∀ s : ℝ, 0 < s →
      hω.maRatio (degeneratingForm χ «ω» s) hn x ≤
        hω.maRatio (degeneratingForm χ «ω» (s + t)) hn x := by
    intro s hs
    have hωs := isKahler_degeneratingForm hχ_closed hχ_inv hχ_nn hω hs
    have hωs_kpos : IsKPositive hω hn n (degeneratingForm χ «ω» s) :=
      (isKPositive_n_iff_isKahler hω hn hωs.isClosed).mpr hωs
    have htω_nn : ∀ y v, 0 ≤ (t • «ω»).eval₂ y v
        (SmoothAlmostComplexStructure.ofComplexManifold E M y v) := fun y v ↦ by
      have h0 := hω_nn y v
      simp only [SmoothBundleForm.eval₂_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h0 ⊢
      exact mul_nonneg ht.le h0
    have hsum : degeneratingForm χ «ω» s + t • «ω» = degeneratingForm χ «ω» (s + t) := by
      simp only [degeneratingForm_def, add_smul]; abel
    have hle := wedgePowerRatio_le_add_of_isNonneg hω hn hn0 le_rfl hωs_kpos
      (hω.invariant.smul t) htω_nn x
    rwa [hsum, wedgePowerRatio_n_eq_maRatio, wedgePowerRatio_n_eq_maRatio] at hle
  have hlim_lhs : Tendsto (fun m : ℕ ↦ hω.maRatio (degeneratingForm χ «ω» (1 / ((m : ℝ) + 1))) hn x)
      atTop (𝓝 (hω.maRatio χ hn x)) := by
    have hpoly : ∀ m : ℕ,
        hω.maRatio (degeneratingForm χ «ω» (1 / ((m : ℝ) + 1))) hn x =
          ∑ r ∈ Finset.range (n + 1), (Nat.choose n r : ℝ) * (1 / ((m : ℝ) + 1)) ^ r *
            kahlerFormRatio hω hn (mixedBinomTopForm «ω» χ «ω» le_rfl r) x := fun m ↦ by
      rw [← wedgePowerRatio_n_eq_maRatio, degeneratingForm_def,
        wedgePowerRatio_add_smul_eq_sum hω hn le_rfl χ «ω» _ x]
    simp_rw [hpoly]
    have hsum_lim : Tendsto (fun m : ℕ ↦ ∑ r ∈ Finset.range (n + 1),
        (Nat.choose n r : ℝ) * (1 / ((m : ℝ) + 1)) ^ r *
          kahlerFormRatio hω hn (mixedBinomTopForm «ω» χ «ω» le_rfl r) x)
        atTop (𝓝 (∑ r ∈ Finset.range (n + 1),
          (Nat.choose n r : ℝ) * (0 : ℝ) ^ r *
            kahlerFormRatio hω hn (mixedBinomTopForm «ω» χ «ω» le_rfl r) x)) :=
      tendsto_finset_sum_of_mem _ _ _ fun r _ ↦ ((tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat.pow r)).mul tendsto_const_nhds)
    have h0_eq : (∑ r ∈ Finset.range (n + 1),
        (Nat.choose n r : ℝ) * (0 : ℝ) ^ r *
          kahlerFormRatio hω hn (mixedBinomTopForm «ω» χ «ω» le_rfl r) x) =
        hω.maRatio χ hn x := by
      have h1 := wedgePowerRatio_add_smul_eq_sum hω hn le_rfl χ «ω» 0 x
      rw [zero_smul, add_zero, wedgePowerRatio_n_eq_maRatio] at h1
      exact h1.symm
    rwa [h0_eq] at hsum_lim
  have hlim_rhs : Tendsto (fun m : ℕ ↦
      hω.maRatio (degeneratingForm χ «ω» (1 / ((m : ℝ) + 1) + t)) hn x)
      atTop (𝓝 (hω.maRatio (degeneratingForm χ «ω» t) hn x)) := by
    have hpoly : ∀ m : ℕ,
        hω.maRatio (degeneratingForm χ «ω» (1 / ((m : ℝ) + 1) + t)) hn x =
          ∑ r ∈ Finset.range (n + 1), (Nat.choose n r : ℝ) * (1 / ((m : ℝ) + 1) + t) ^ r *
            kahlerFormRatio hω hn (mixedBinomTopForm «ω» χ «ω» le_rfl r) x := fun m ↦ by
      rw [← wedgePowerRatio_n_eq_maRatio, degeneratingForm_def,
        wedgePowerRatio_add_smul_eq_sum hω hn le_rfl χ «ω» _ x]
    simp_rw [hpoly]
    have ht_lim : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1) + t) atTop (𝓝 t) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add_const t
    have hsum_lim : Tendsto (fun m : ℕ ↦ ∑ r ∈ Finset.range (n + 1),
        (Nat.choose n r : ℝ) * (1 / ((m : ℝ) + 1) + t) ^ r *
          kahlerFormRatio hω hn (mixedBinomTopForm «ω» χ «ω» le_rfl r) x)
        atTop (𝓝 (∑ r ∈ Finset.range (n + 1),
          (Nat.choose n r : ℝ) * t ^ r *
            kahlerFormRatio hω hn (mixedBinomTopForm «ω» χ «ω» le_rfl r) x)) :=
      tendsto_finset_sum_of_mem _ _ _ fun r _ ↦
        ((tendsto_const_nhds.mul (ht_lim.pow r)).mul tendsto_const_nhds)
    have ht_eq : (∑ r ∈ Finset.range (n + 1),
        (Nat.choose n r : ℝ) * t ^ r *
          kahlerFormRatio hω hn (mixedBinomTopForm «ω» χ «ω» le_rfl r) x) =
        hω.maRatio (degeneratingForm χ «ω» t) hn x := by
      have h1 := wedgePowerRatio_add_smul_eq_sum hω hn le_rfl χ «ω» t x
      rw [← degeneratingForm_def, wedgePowerRatio_n_eq_maRatio] at h1
      exact h1.symm
    rwa [ht_eq] at hsum_lim
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Eventually.of_forall fun m ↦ hstep (1 / ((m : ℝ) + 1)) (by positivity))

omit [T2Space M] in
/-- In Case III (`χ` big: `0 < ∫ maRatio χ dμ_ω`, `t ∈ (0, 1]`),
`kHessianMass^(n/k) / kahlerFamilyVol` is uniformly bounded above in `t ∈ (0, 1]`. -/
theorem exists_kHessianMass_rpow_div_vol_bound_caseIII [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    (hχ_big : 0 < ∫ x, hω.maRatio χ hn x ∂hω.kahlerVolMeasure) :
    ∃ C_ωχ : ℝ, 0 < C_ωχ ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      kHessianMass hω hn χ t k ^ ((n : ℝ) / (k : ℝ)) / kahlerFamilyVol hω hn χ t ≤ C_ωχ := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  have hn0 : 0 < n := lt_of_lt_of_le hk1 hkn
  set Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
  have hVω_pos : 0 < Vω :=
    ENNReal.toReal_pos hω.kahlerVolMeasure_univ_pos.ne' (measure_ne_top _ _)
  set V₀ : ℝ := ∫ x, hω.maRatio χ hn x ∂hω.kahlerVolMeasure
  set M₁ : ℝ := (∫ x, wedgePowerRatio hω hn (χ + «ω») k x ∂hω.kahlerVolMeasure) / Vω
  have hM₁_pos : 0 < M₁ := by
    have h1 := kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn zero_lt_one
    simpa [kHessianMass, degeneratingForm_def, Vω, M₁] using h1
  refine ⟨M₁ ^ ((n : ℝ) / (k : ℝ)) / V₀, by positivity, fun t ht0 ht1 ↦ ?_⟩
  have hωt := isKahler_degeneratingForm hχ_closed hχ_inv hχ_nn hω ht0
  have hωt_kpos : IsKPositive hω hn k (degeneratingForm χ «ω» t) :=
    isKPositive_mono hω hn hkn ((isKPositive_n_iff_isKahler hω hn hωt.isClosed).mpr hωt)
  have hmass_nn : 0 ≤ kHessianMass hω hn χ t k :=
    (kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0).le
  have hmass_le : kHessianMass hω hn χ t k ≤ M₁ := by
    unfold kHessianMass
    refine div_le_div_of_nonneg_right ?_ hVω_pos.le
    refine integral_mono
      ((contMDiff_wedgePowerRatio hω hn _ k).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((contMDiff_wedgePowerRatio hω hn _ k).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun x ↦ ?_
    have hrem : ∀ y v, 0 ≤ ((1 - t) • «ω»).eval₂ y v
        (SmoothAlmostComplexStructure.ofComplexManifold E M y v) := fun y v ↦ by
      have hω_nn : 0 ≤ «ω».eval₂ y v
          (SmoothAlmostComplexStructure.ofComplexManifold E M y v) := by
        by_cases hv : v = 0
        · simp [hv]
        · exact (SmoothTwoForm.tames_iff.mp hω.tames y v hv).le
      simp only [SmoothBundleForm.eval₂_apply, SmoothForm.smul_toRoughForm, Pi.smul_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul] at hω_nn ⊢
      exact mul_nonneg (sub_nonneg.mpr ht1) hω_nn
    have hsum_eq : degeneratingForm χ «ω» t + (1 - t) • «ω» = χ + «ω» := by
      simp only [degeneratingForm_def, sub_smul, one_smul]; abel
    simpa only [hsum_eq] using
      wedgePowerRatio_le_add_of_isNonneg hω hn hk1 hkn hωt_kpos
        (hω.invariant.smul (1 - t)) hrem x
  have hvol_ge : V₀ ≤ kahlerFamilyVol hω hn χ t := by
    refine integral_mono
      ((hω.contMDiff_maRatio χ hn).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((hω.contMDiff_maRatio _ hn).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun x ↦ ?_
    exact maRatio_le_degeneratingForm hω hn hn0 hχ_closed hχ_inv hχ_nn ht0 x
  exact div_le_div₀ (by positivity)
    (Real.rpow_le_rpow hmass_nn hmass_le (by positivity)) hχ_big hvol_ge

end MassVolumeRatios

/-! ### Part 3: Case Exponents and Rate Functions (`cases`) -/

section CaseConstants

/-- Exponent $\delta_1 = (p_1 - n) / (p_1 n)$ in Case I ($p_1 > n$). -/
def delta1 (p1 : ℝ) (n : ℕ) : ℝ :=
  (p1 - (n : ℝ)) / (p1 * (n : ℝ))

/-- Definitional unfolding of `delta1`. -/
theorem delta1_def (p1 : ℝ) (n : ℕ) : delta1 p1 n = (p1 - (n : ℝ)) / (p1 * (n : ℝ)) := rfl

/-- Conjugate-type exponent $q_2 = (p_2 - 1) / (p_2 - n/k)$ in Case II ($p_2 > n/k$). -/
def q2 (p2 : ℝ) (n k : ℕ) : ℝ :=
  (p2 - 1) / (p2 - (n : ℝ) / (k : ℝ))

/-- Definitional unfolding of `q2`. -/
theorem q2_def (p2 : ℝ) (n k : ℕ) : q2 p2 n k = (p2 - 1) / (p2 - (n : ℝ) / (k : ℝ)) := rfl

/-- Conjugate-type exponent $q_3 = (p_3 - 1) / (p_3 - n/k)$ in Case III ($p_3 > n^2/k$). -/
def q3 (p3 : ℝ) (n k : ℕ) : ℝ :=
  (p3 - 1) / (p3 - (n : ℝ) / (k : ℝ))

/-- Definitional unfolding of `q3`. -/
theorem q3_def (p3 : ℝ) (n k : ℕ) : q3 p3 n k = (p3 - 1) / (p3 - (n : ℝ) / (k : ℝ)) := rfl

/-- Power exponent $\sigma_1 = 1/\delta_1 - n + 1$ in Case I (`cases`). -/
def sigma1 (p1 : ℝ) (n : ℕ) : ℝ :=
  1 / delta1 p1 n - (n : ℝ) + 1

/-- Definitional unfolding of `sigma1`. -/
theorem sigma1_def (p1 : ℝ) (n : ℕ) : sigma1 p1 n = 1 / delta1 p1 n - (n : ℝ) + 1 := rfl

/-- Power exponent $\sigma_2 = (n + 1) q_2 - n$ in Case II (`cases`). -/
def sigma2 (p2 : ℝ) (n k : ℕ) : ℝ :=
  ((n : ℝ) + 1) * q2 p2 n k - (n : ℝ)

/-- Definitional unfolding of `sigma2`. -/
theorem sigma2_def (p2 : ℝ) (n k : ℕ) : sigma2 p2 n k = ((n : ℝ) + 1) * q2 p2 n k - (n : ℝ) := rfl

/-- Power exponent $\sigma_3 = (n + 1) q_3 - n$ in Case III (`cases`). -/
def sigma3 (p3 : ℝ) (n k : ℕ) : ℝ :=
  ((n : ℝ) + 1) * q3 p3 n k - (n : ℝ)

/-- Definitional unfolding of `sigma3`. -/
theorem sigma3_def (p3 : ℝ) (n k : ℕ) : sigma3 p3 n k = ((n : ℝ) + 1) * q3 p3 n k - (n : ℝ) := rfl

/-- Rate function $\gamma_1(r) = r^{\sigma_1}$ in Case I (`cases`). -/
def gamma1 (p1 : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  r ^ sigma1 p1 n

/-- Rate function $\gamma_2(r) = r^{\sigma_2}$ in Case II (`cases`). -/
def gamma2 (p2 : ℝ) (n k : ℕ) (r : ℝ) : ℝ :=
  r ^ sigma2 p2 n k

/-- Rate function $\gamma_3(r) = r^{\sigma_3}$ in Case III (`cases`). -/
def gamma3 (p3 : ℝ) (n k : ℕ) (r : ℝ) : ℝ :=
  r ^ sigma3 p3 n k

/-- In Case I (`0 < n`, `(n : ℝ) < p1`), `0 < delta1 p1 n`. -/
theorem delta1_pos {p1 : ℝ} {n : ℕ} (hn0 : 0 < n) (hp1 : (n : ℝ) < p1) :
    0 < delta1 p1 n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hp_pos : 0 < p1 := hn_pos.trans hp1
  unfold delta1
  exact div_pos (sub_pos.mpr hp1) (mul_pos hp_pos hn_pos)

/-- In Case I (`0 < n`, `(n : ℝ) < p1`), `delta1 p1 n < 1 / n`. -/
theorem delta1_lt_inv_n {p1 : ℝ} {n : ℕ} (hn0 : 0 < n) (hp1 : (n : ℝ) < p1) :
    delta1 p1 n < 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hp_pos : 0 < p1 := hn_pos.trans hp1
  unfold delta1
  rw [div_lt_div_iff₀ (mul_pos hp_pos hn_pos) hn_pos]
  nlinarith

/-- In Case I (`0 < n`, `(n : ℝ) < p1`), `0 < sigma1 p1 n`. -/
theorem sigma1_pos {p1 : ℝ} {n : ℕ} (hn0 : 0 < n) (hp1 : (n : ℝ) < p1) :
    0 < sigma1 p1 n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hd_pos : 0 < delta1 p1 n := delta1_pos hn0 hp1
  have hd_lt : delta1 p1 n < 1 / (n : ℝ) := delta1_lt_inv_n hn0 hp1
  have hn_lt : (n : ℝ) < 1 / delta1 p1 n := by
    rw [lt_div_iff₀ hd_pos]
    have h1 := (lt_div_iff₀ hn_pos).mp hd_lt
    linarith
  unfold sigma1
  linarith

/-- In Case II (`1 ≤ k`, `k < n`, `(n : ℝ) / k < p2`), `1 < q2 p2 n k`. -/
theorem q2_gt_one {p2 : ℝ} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hp2 : (n : ℝ) / (k : ℝ) < p2) :
    1 < q2 p2 n k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_lt_n : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hkn
  have hnk_gt1 : 1 < (n : ℝ) / (k : ℝ) := (one_lt_div hk_pos).mpr hk_lt_n
  unfold q2
  rw [one_lt_div (sub_pos.mpr hp2)]
  linarith

/-- In Case II (`1 ≤ k`, `k < n`, `(n : ℝ) / k < p2`), `0 < sigma2 p2 n k`. -/
theorem sigma2_pos {p2 : ℝ} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) (hp2 : (n : ℝ) / (k : ℝ) < p2) :
    0 < sigma2 p2 n k := by
  have hq : 1 < q2 p2 n k := q2_gt_one hk1 hkn hp2
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold sigma2
  nlinarith

/-- In Case III (`1 ≤ k`, `k < n`, `(n : ℝ) ^ 2 / k < p3`), `(n : ℝ) / k < p3`. -/
theorem caseIII_p3_gt_div {p3 : ℝ} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hp3 : (n : ℝ) ^ 2 / (k : ℝ) < p3) :
    (n : ℝ) / (k : ℝ) < p3 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
    have : 2 ≤ n := by omega
    exact_mod_cast this
  have hle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  exact (div_le_div_of_nonneg_right hle hk_pos.le).trans_lt hp3

/-- In Case III (`1 ≤ k`, `k < n`, `(n : ℝ) ^ 2 / k < p3`), `1 < q3 p3 n k`. -/
theorem q3_gt_one {p3 : ℝ} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hp3 : (n : ℝ) ^ 2 / (k : ℝ) < p3) :
    1 < q3 p3 n k :=
  q2_gt_one hk1 hkn (caseIII_p3_gt_div hk1 hkn hp3)

/-- In Case III (`1 ≤ k`, `k < n`, `(n : ℝ) ^ 2 / k < p3`), `0 < sigma3 p3 n k`. -/
theorem sigma3_pos {p3 : ℝ} {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    (hp3 : (n : ℝ) ^ 2 / (k : ℝ) < p3) :
    0 < sigma3 p3 n k :=
  sigma2_pos hk1 hkn (caseIII_p3_gt_div hk1 hkn hp3)

end CaseConstants

/-! ### Part 4: Cited External Existence & Oscillation Hypotheses (`\cite{DK1}`, `\cite{GPT}`) -/

section BackgroundHypotheses

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

/-- Smooth solvability of the twisted complex $k$-Hessian equation on $(M, \omega)$ with
reference Kähler form $\omega_0$ (Dinew–Kołodziej 2017, *Amer. J. Math.* 139, 403–415;
Székelyhidi 2018, *J. Differential Geom.* 109, 337–378). Proved unconditionally for $k = n$ via
Yau's theorem (`smoothYau_exists`). -/
def TwistedKHessianSolvable {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ)
    (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M) : Prop :=
  ∀ F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
    (∀ x : M, 0 < F x) →
    (∫ x, F x ∂hω.kahlerVolMeasure = ∫ x, wedgePowerRatio hω hn ω₀ k x ∂hω.kahlerVolMeasure) →
    ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      IsKPositive hω hn k (ω₀.perturbedForm φ) ∧
      sSup (Set.range φ) = 0 ∧
      ∀ x : M, wedgePowerRatio hω hn (ω₀.perturbedForm φ) k x = F x

/-- At $k = n$, `TwistedKHessianSolvable` holds unconditionally on any compact connected
Kähler manifold of positive complex dimension by Yau's smooth Calabi–Yau theorem. -/
theorem twistedKHessianSolvable_n [ConnectedSpace M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} (hω₀ : ω₀.IsKahler E) :
    TwistedKHessianSolvable hω hn n ω₀ := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  intro F hF_pos hF_int
  have hρ_cont : Continuous (hω.maRatio ω₀ hn) := (hω.contMDiff_maRatio ω₀ hn).continuous
  have hρ_pos : ∀ x : M, 0 < hω.maRatio ω₀ hn x := fun x ↦ hω.maRatio_pos hω₀ hn x
  let F_tilde : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ F x / hω.maRatio ω₀ hn x,
      F.contMDiff.div₀ (hω.contMDiff_maRatio ω₀ hn) fun x ↦ (hρ_pos x).ne'⟩
  have hF_tilde_apply : ∀ x : M, F_tilde x = F x / hω.maRatio ω₀ hn x := fun _ ↦ rfl
  have hF_tilde_pos : ∀ x : M, 0 < F_tilde x := fun x ↦ div_pos (hF_pos x) (hρ_pos x)
  have hF_tilde_int :
      ∫ x, F_tilde x ∂hω₀.kahlerVolMeasure = (hω₀.kahlerVolMeasure Set.univ).toReal := by
    have hwd := hω.kahlerVolMeasure_eq_withDensity_maRatio hω₀ hn
    rw [hwd, integral_withDensity_eq_integral_toReal_smul
      (hρ_cont.measurable.ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have h1 : (∫ x, ENNReal.toReal (ENNReal.ofReal (hω.maRatio ω₀ hn x)) • F_tilde x
          ∂hω.kahlerVolMeasure) =
        ∫ x, F x ∂hω.kahlerVolMeasure := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hF_tilde_apply, ENNReal.toReal_ofReal (hρ_pos x).le, smul_eq_mul,
        mul_div_cancel₀ _ (hρ_pos x).ne']
    have h2 : (∫⁻ x, ENNReal.ofReal (hω.maRatio ω₀ hn x) ∂hω.kahlerVolMeasure).toReal =
        ∫ x, wedgePowerRatio hω hn ω₀ n x ∂hω.kahlerVolMeasure := by
      have hint_ρ : Integrable (hω.maRatio ω₀ hn) hω.kahlerVolMeasure :=
        hρ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ρ (ae_of_all _ fun x ↦ (hρ_pos x).le),
        ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (hρ_pos x).le)]
      simp only [wedgePowerRatio_n_eq_maRatio]
    rw [h1, h2, hF_int]
  obtain ⟨φ, hφ_mem, hφ_sup, hφ_ma⟩ := hω₀.smoothYau_exists hn hn0 F_tilde hF_tilde_pos hF_tilde_int
  refine ⟨φ, ?_, hφ_sup, fun x ↦ ?_⟩
  · have hω₀φ : (ω₀.perturbedForm φ).IsKahler E := hω₀.isKahler_perturbedForm_of_mem hφ_mem
    exact (isKPositive_n_iff_isKahler hω hn hω₀φ.isClosed).mpr hω₀φ
  · rw [wedgePowerRatio_n_eq_maRatio]
    have hchain : hω.maRatio (ω₀.perturbedForm φ) hn x =
        hω₀.maRatio (ω₀.perturbedForm φ) hn x * hω.maRatio ω₀ hn x :=
      hω.maRatio_eq_of_wedgePow_eq hn
        (fun y ↦ by
          rw [hω₀.wedgePow_eq_maRatio_smul (ω₀.perturbedForm φ) hn y,
            hω.wedgePow_eq_maRatio_smul ω₀ hn y, mul_smul]) x
    rw [hφ_ma x, hF_tilde_apply, div_mul_cancel₀ _ (hρ_pos x).ne'] at hchain
    exact hchain

/-- Uniform $L^\infty$ oscillation bound $\beta_0 > 1$ in Case I ($k = n$, $t \in (0, 1]$,
$\|e^g\|_{L^1(\log L)^{p_1}(\omega^n)} \le B$) from Guo–Phong–Tong (*Ann. of Math.* 198 (2023),
393–418). -/
def HasCaseIOscBound {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (χ : SmoothTwoForm 𝓘(ℝ, E) M)
    (p1 B β₀ : ℝ) : Prop :=
  ∀ (t : ℝ), 0 < t → t ≤ 1 →
    ∀ (u g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
      IsKHessianDensitySol hω hn χ t n u g →
      (∫ x, Real.exp (g x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
      l1LogLPNorm p1 (fun x ↦ Real.exp (g x)) hω.kahlerVolMeasure ≤ B →
      oscillationOn u ≤ β₀

/-- Uniform $L^\infty$ oscillation bound $\beta_0 > 1$ in Case II ($1 \le k < n$, $\chi = 0$,
$t = 1$, $\|e^g\|_{L^{p_2}(\omega^n)} \le B$) from Guo–Phong–Tong / Dinew–Kołodziej. -/
def HasCaseIIOscBound {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ)
    (p2 B β₀ : ℝ) : Prop :=
  ∀ (u g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
    IsKHessianDensitySol hω hn 0 1 k u g →
    (∫ x, Real.exp (g x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
    lpDensityNorm p2 (fun x ↦ Real.exp (g x)) hω.kahlerVolMeasure ≤ B →
    oscillationOn u ≤ β₀

/-- Uniform $L^\infty$ oscillation bound $\beta_0 > 1$ in Case III ($1 \le k < n$,
$t \in (0, 1]$, $\chi$ big, $\|e^g\|_{L^{p_3}(\omega^n)} \le B$) from Guo–Phong–Tong
(*Ann. of Math.* 198 (2023), 393–418). -/
def HasCaseIIIOscBound {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (k : ℕ) (χ : SmoothTwoForm 𝓘(ℝ, E) M)
    (p3 B β₀ : ℝ) : Prop :=
  ∀ (t : ℝ), 0 < t → t ≤ 1 →
    ∀ (u g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
      IsKHessianDensitySol hω hn χ t k u g →
      (∫ x, Real.exp (g x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal) →
      lpDensityNorm p3 (fun x ↦ Real.exp (g x)) hω.kahlerVolMeasure ≤ B →
      oscillationOn u ≤ β₀

end BackgroundHypotheses

end Papers.arxiv_2106_03913
