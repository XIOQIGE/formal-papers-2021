module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Floridia, H. Takase, M. Yamamoto, "A
   Carleman estimate and an energy method for a first-order symmetric hyperbolic system",
   arXiv:2110.12465, https://arxiv.org/abs/2110.12465, DOI: https://doi.org/10.3934/ipi.2022016.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SingularSPDE.WholeLineSHE.VolterraGronwall
public import Papers.arxiv_2110_12465.SpaceIBP

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Energy Estimate for the Initial Value Problem (Lemma 1, `(3.1)`)

Establishes the time-slice energy identity `integral_cylOpenSet_norm_sq_eq_integral_timeTrace`
relating `∫_{Ω × (0, t)} |u|²` to `∫_0^t ‖u(·, τ)‖²_{L²(Ω)} dτ`, and proves Lemma 1
(`energy_estimate_initial`, `(3.1)` in `main.tex:713–806`) via `time_ibp_h1Cyl`,
`space_ibp_h1Cyl`, `continuous_energy_h1TimeTrace`, and `ProbabilityTheory.gronwall_linear_Ioc`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12465

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

section TimeSliceFubini

private theorem testFunction_cylOpenSet_norm_sq_fubini {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ioc 0 T)
    (φ : Fin N → 𝓓((⊤ : Opens (SpaceTime d)), ℝ)) :
    let u : H1Cyl hΩ.isOpen T N := WithLp.toLp 2 fun i =>
      TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (φ i))
    (∫ z in cylOpenSet Ω t, ‖h1ValVec u z‖ ^ 2) =
      ∫ τ in Ioo 0 t, ∫ x in Ω, ‖h1TimeTrace hΩ T τ u x‖ ^ 2 := by
  intro u
  let φVec : SpaceTime d → EuclideanSpace ℝ (Fin N) := fun z =>
    WithLp.toLp 2 fun i => (φ i : SpaceTime d → ℝ) z
  have hval_ae : h1ValVec u =ᵐ[volume.restrict (cylOpenSet Ω t)] φVec :=
    ae_restrict_of_ae_restrict_of_subset (cylOpenSet_mono_time Ω ht.2)
      (h1ValVec_ofTestFunction_ae hΩ.isOpen T φ)
  have htr_ae : ∀ τ ∈ Ioo 0 t, h1TimeTrace hΩ T τ u =ᵐ[volume.restrict Ω]
      fun x => φVec (mkST x τ) := fun τ hτ =>
    h1TimeTrace_ofTestFunction_ae hΩ hT ⟨hτ.1.le, hτ.2.le.trans ht.2⟩ φ
  have hmem : MemLp φVec 2 (volume.restrict (cylOpenSet Ω t)) :=
    MemLp.ae_eq hval_ae
      ((h1ValVec_memLp u).mono_measure (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl))
  have hint : IntegrableOn (fun z => ‖φVec z‖ ^ 2) (cylOpenSet Ω t) volume := by
    rw [IntegrableOn]
    simpa using hmem.integrable_norm_pow two_ne_zero
  have hfub := setIntegral_cylOpenSet_fubini_time_space hint
  have hL : (∫ z in cylOpenSet Ω t, ‖h1ValVec u z‖ ^ 2) =
      ∫ z in cylOpenSet Ω t, ‖φVec z‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hval_ae] with z hz
    rw [hz]
  have hR : (∫ τ in Ioo 0 t, ∫ x in Ω, ‖h1TimeTrace hΩ T τ u x‖ ^ 2) =
      ∫ τ in Ioo 0 t, ∫ x in Ω, ‖φVec (mkST x τ)‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ => ?_
    refine integral_congr_ae ?_
    filter_upwards [htr_ae τ hτ] with x hx
    rw [hx]
  rw [hL, hR, hfub]

/-- For every `u ∈ H¹(Q; ℝ^N)` and `t ∈ (0, T]`, the cylinder `L²` norm equals the time
integral of the `L²(Ω)` energy of the time-slice trace `γ_τ u`. -/
theorem integral_cylOpenSet_norm_sq_eq_integral_timeTrace {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Ioc 0 T) (u : H1Cyl hΩ.isOpen T N) :
    (∫ z in cylOpenSet Ω t, ‖h1ValVec u z‖ ^ 2) =
      ∫ τ in Ioo 0 t, ∫ x in Ω, ‖h1TimeTrace hΩ T τ u x‖ ^ 2 := by
  obtain ⟨ψ, hψ⟩ := exists_testFunction_seq_tendsto_h1Cyl hΩ T u
  let uₙ : ℕ → H1Cyl hΩ.isOpen T N := fun n => WithLp.toLp 2 fun i =>
    TauCeti.W1p.restrictL (le_top : cylOpen hΩ.isOpen T ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (ψ n i))
  have huₙ : ∀ i : Fin N, Tendsto (fun n => uₙ n i) atTop (𝓝 (u i)) := hψ
  have hval_sub_tend : Tendsto (fun n => ∫ z in cylOpenSet Ω t,
      ‖h1ValVec (uₙ n) z - h1ValVec u z‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_h1ValVec_L2 huₙ) (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
    have hint : IntegrableOn (fun z => ‖h1ValVec (uₙ n) z - h1ValVec u z‖ ^ 2)
        (cylOpenSet Ω T) volume := by
      rw [IntegrableOn]
      simpa using ((h1ValVec_memLp (uₙ n)).sub (h1ValVec_memLp u)).integrable_norm_pow two_ne_zero
    exact setIntegral_mono_set hint (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall (cylOpenSet_mono_time Ω ht.2))
  have h1_meas : ∀ i j : Fin N, AEStronglyMeasurable
      (fun _ : SpaceTime d => (1 : Matrix (Fin N) (Fin N) ℝ) i j)
      (volume.restrict (cylOpenSet Ω t)) := fun _ _ => aestronglyMeasurable_const
  have h1_bd : ∀ᵐ _ : SpaceTime d ∂volume.restrict (cylOpenSet Ω t),
      ∀ v : EuclideanSpace ℝ (Fin N),
        ‖(1 : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin v‖ ≤ (1 : ℝ) * ‖v‖ :=
    Eventually.of_forall fun _ v => by rw [one_toEuclideanLin, one_mul]
  have hval_sub_mem : ∀ v : H1Cyl hΩ.isOpen T N,
      MemLp (h1ValVec v) 2 (volume.restrict (cylOpenSet Ω t)) := fun v =>
    (h1ValVec_memLp v).mono_measure (Measure.restrict_mono (cylOpenSet_mono_time Ω ht.2) le_rfl)
  have hL_tend : Tendsto (fun n => ∫ z in cylOpenSet Ω t, ‖h1ValVec (uₙ n) z‖ ^ 2) atTop
      (𝓝 (∫ z in cylOpenSet Ω t, ‖h1ValVec u z‖ ^ 2)) := by
    have hinner := tendsto_integral_inner_matrix (volume.restrict (cylOpenSet Ω t)) 1 zero_le_one
      h1_bd (fun n => hval_sub_mem (uₙ n)) (fun n => hval_sub_mem (uₙ n))
      (hval_sub_mem u) (hval_sub_mem u) h1_meas hval_sub_tend hval_sub_tend
    simpa only [one_toEuclideanLin, real_inner_self_eq_norm_sq] using hinner
  let fₙ : ℕ → ℝ → ℝ := fun n τ => ∫ x in Ω, ‖h1TimeTrace hΩ T τ (uₙ n) x‖ ^ 2
  let f : ℝ → ℝ := fun τ => ∫ x in Ω, ‖h1TimeTrace hΩ T τ u x‖ ^ 2
  have hsum_tend : Tendsto (fun n => ∑ i : Fin N, ‖uₙ n i‖ ^ 2) atTop
      (𝓝 (∑ i : Fin N, ‖u i‖ ^ 2)) :=
    tendsto_finsetSum Finset.univ fun i _ => ((huₙ i).norm).pow 2
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hsum_tend) 1 one_pos
  let Bsum : ℝ := max (∑ i : Fin N, ‖u i‖ ^ 2 + 1)
    (∑ n ∈ Finset.range (N₀ + 1), ∑ i : Fin N, ‖uₙ n i‖ ^ 2)
  have hBsum_nn : 0 ≤ Bsum := by
    refine le_max_iff.mpr (Or.inl ?_)
    positivity
  have hBn : ∀ n, ∑ i : Fin N, ‖uₙ n i‖ ^ 2 ≤ Bsum := by
    intro n
    by_cases hn : n < N₀ + 1
    · have hle : ∑ i : Fin N, ‖uₙ n i‖ ^ 2 ≤
          ∑ k ∈ Finset.range (N₀ + 1), ∑ i : Fin N, ‖uₙ k i‖ ^ 2 :=
        Finset.single_le_sum (f := fun k => ∑ i : Fin N, ‖uₙ k i‖ ^ 2)
          (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_range.mpr hn)
      exact hle.trans (le_max_right _ _)
    · have hn' : N₀ ≤ n := by omega
      have hdist := hN₀ n hn'
      rw [Real.dist_eq, abs_lt] at hdist
      have hle : ∑ i : Fin N, ‖uₙ n i‖ ^ 2 ≤ ∑ i : Fin N, ‖u i‖ ^ 2 + 1 := by linarith
      exact hle.trans (le_max_left _ _)
  let Mbound : ℝ := (4 / T + 1) * Bsum
  have hMbound_nn : 0 ≤ Mbound := by positivity
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (Metric.isBounded_Ioo (0 : ℝ) t).measure_lt_top⟩
  have hR_tend : Tendsto (fun n => ∫ τ in Ioo 0 t, fₙ n τ) atTop (𝓝 (∫ τ in Ioo 0 t, f τ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Mbound) (fun n => ?_)
      (integrable_const _) (fun n => ?_) ?_
    · have hcont_Icc : ContinuousOn (fun τ : ℝ => fₙ n τ) (Icc 0 T) := by
        have hc := continuous_energy_h1TimeTrace hΩ hT (uₙ n)
        rw [continuousOn_iff_continuous_domRestrict]
        exact hc
      exact ((hcont_Icc.mono (Ioo_subset_Ioo_right ht.2 |>.trans
        Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hτ_Icc : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans ht.2⟩
      have hf_nn : 0 ≤ fₙ n τ := integral_nonneg fun _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hf_nn]
      dsimp only [fₙ]
      rw [integral_norm_sq_h1TimeTrace_eq_sum hΩ T τ (uₙ n)]
      have hterm : ∀ i : Fin N, ‖timeTraceL hΩ T τ (uₙ n i)‖ ^ 2 ≤ (4 / T + 1) * ‖uₙ n i‖ ^ 2 :=
        fun i => by
          have h1 : ‖timeTraceL hΩ T τ (uₙ n i)‖ ≤ ‖timeTraceL hΩ T τ‖ * ‖uₙ n i‖ :=
            ContinuousLinearMap.le_opNorm _ _
          have h2 : ‖timeTraceL hΩ T τ‖ ≤ Real.sqrt (4 / T + 1) :=
            opNorm_timeTraceL_le hΩ hT τ hτ_Icc
          have h3 : ‖timeTraceL hΩ T τ (uₙ n i)‖ ≤ Real.sqrt (4 / T + 1) * ‖uₙ n i‖ :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h3 2
          rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      calc
        ∑ i : Fin N, ‖timeTraceL hΩ T τ (uₙ n i)‖ ^ 2
          ≤ ∑ i : Fin N, (4 / T + 1) * ‖uₙ n i‖ ^ 2 := Finset.sum_le_sum fun i _ => hterm i
        _ = (4 / T + 1) * ∑ i : Fin N, ‖uₙ n i‖ ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ (4 / T + 1) * Bsum := mul_le_mul_of_nonneg_left (hBn n) (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
      dsimp only [fₙ, f]
      simp_rw [integral_norm_sq_h1TimeTrace_eq_sum]
      exact tendsto_finsetSum Finset.univ fun i _ =>
        (((timeTraceL hΩ T τ).continuous.tendsto (u i)).comp (huₙ i)).norm.pow 2
  have hEq : (fun n => ∫ z in cylOpenSet Ω t, ‖h1ValVec (uₙ n) z‖ ^ 2) =
      fun n => ∫ τ in Ioo 0 t, fₙ n τ := by
    funext n
    exact testFunction_cylOpenSet_norm_sq_fubini hΩ hT ht (ψ n)
  rw [hEq] at hL_tend
  exact tendsto_nhds_unique hL_tend hR_tend

end TimeSliceFubini

section EnergyEstimate

private theorem isC1MatrixOnClosure_mono_time {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {t T : ℝ} (htT : t ≤ T)
    {M : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hM : IsC1MatrixOnClosure (cylOpenSet Ω T) M) :
    IsC1MatrixOnClosure (cylOpenSet Ω t) M := by
  rw [isC1MatrixOnClosure_def]
  intro i j
  obtain ⟨W, hW, hSW, hcd⟩ := (isC1OnClosure_iff _ _).mp ((isC1MatrixOnClosure_def _ _).mp hM i j)
  exact (isC1OnClosure_iff _ _).mpr
    ⟨W, hW, (closure_mono (cylOpenSet_mono_time Ω htT)).trans hSW, hcd⟩

private theorem h0Coercive_on_closure {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ℝ} (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH0_c1 : IsC1MatrixOnClosure (cylOpenSet Ω T) (H 0))
    {δ₁ M : ℝ} (hH0 : H0CoerciveCond Ω T H δ₁ M)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ closure Ω) {t : ℝ} (ht : t ∈ Icc 0 T)
    (v : EuclideanSpace ℝ (Fin N)) :
    δ₁ * ‖v‖ ^ 2 ≤ ⟪(H 0 (mkST x t)).toEuclideanLin v, v⟫_ℝ ∧
      ⟪(H 0 (mkST x t)).toEuclideanLin v, v⟫_ℝ ≤ M * ‖v‖ ^ 2 := by
  let f : SpaceTime d → ℝ := fun z => ⟪(H 0 z).toEuclideanLin v, v⟫_ℝ
  have hf_eq : f = fun z => ∑ i : Fin N, ∑ j : Fin N, H 0 z i j * v j * v i := by
    funext z
    dsimp only [f]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, toEuclideanLin_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hf_cont : ContinuousOn f (closure (cylOpenSet Ω T)) := by
    rw [hf_eq]
    refine continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ => ?_
    exact ((isC1OnClosure_continuousOn ((isC1MatrixOnClosure_def _ _).mp hH0_c1 i j)).mul
      continuousOn_const).mul continuousOn_const
  have hz_cl : mkST x t ∈ closure (cylOpenSet Ω T) := mkST_mem_closure_cylOpenSet hT hx ht
  have : (𝓝[cylOpenSet Ω T] mkST x t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
  have htend : ContinuousWithinAt f (cylOpenSet Ω T) (mkST x t) :=
    (hf_cont (mkST x t) hz_cl).mono subset_closure
  exact isClosed_Icc.mem_of_tendsto htend
    (eventually_nhdsWithin_of_forall fun z hz => ((h0CoerciveCond_def _ _ _ _ _).mp hH0).2.2 z hz v)

private theorem energy_slice_ineq {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ} (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    (hSymm : ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
    {P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hP : IsLInfMatrixOn (cylOpenSet Ω T) P)
    {δ₁ M Kd KP KB : ℝ} (hH0 : H0CoerciveCond Ω T H δ₁ M)
    (hKd : ∀ k j : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T),
      ∀ v : EuclideanSpace ℝ (Fin N),
        ‖(stMatrixDeriv j (H k) z).toEuclideanLin v‖ ≤ Kd * ‖v‖)
    (hKP : ∀ᵐ z ∂volume.restrict (cylOpenSet Ω T),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(P z).toEuclideanLin v‖ ≤ KP * ‖v‖)
    (hKB_nn : 0 ≤ KB)
    (hKB : ∀ᵐ p : ℝ × EuclideanSpace ℝ (Fin d) ∂latMeasure Ω T,
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(bdryMatrix Ω H p.2 p.1).toEuclideanLin v‖ ≤ KB * ‖v‖)
    {u : H1Cyl hΩ.isOpen T N} (hsys : SatisfiesSystem hΩ.isOpen T H P 0 u)
    {τ : ℝ} (hτ : τ ∈ Ioc 0 T) :
    δ₁ * (∫ x in Ω, ‖h1TimeTrace hΩ T τ u x‖ ^ 2) +
      (∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
          p.1 ∈ Ioo 0 τ ∧ p.2 ∈ posBoundary Ω H p.1},
          ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
            h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω T) ≤
      M * (∫ x in Ω, ‖h1TimeTrace hΩ T 0 u x‖ ^ 2) +
        KB * (∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
            p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ posBoundary Ω H p.1},
            ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T) +
        (((d : ℝ) + 1) * Kd + 2 * KP) *
          (∫ r in Ioo 0 τ, ∫ x in Ω, ‖h1TimeTrace hΩ T r u x‖ ^ 2) := by
  have hτ_meas : MeasurableSet (cylOpenSet Ω τ) := (isOpen_cylOpenSet hΩ.isOpen τ).measurableSet
  have hsys_τ : hyperbolicOp H P u =ᵐ[volume.restrict (cylOpenSet Ω τ)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (cylOpenSet_mono_time Ω hτ.2)
      ((satisfiesSystem_iff hΩ.isOpen T H P 0 u).mp hsys)
  obtain ⟨KH, _, hKH⟩ := exists_opNorm_bound_of_isC1Matrix_family hΩ hH
  have hHm : ∀ k : Fin (d + 1), ∀ i j, AEStronglyMeasurable (fun z => H k z i j)
      (volume.restrict (cylOpenSet Ω τ)) := fun k i j =>
    (aestronglyMeasurable_isC1Matrix_cylOpenSet hΩ (hH k) i j).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω hτ.2) le_rfl)
  have hKH_τ : ∀ k : Fin (d + 1), ∀ᵐ z ∂volume.restrict (cylOpenSet Ω τ),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(H k z).toEuclideanLin v‖ ≤ KH * ‖v‖ := fun k => by
    filter_upwards [ae_restrict_mem hτ_meas] with z hz v
    exact hKH k z (subset_closure (cylOpenSet_mono_time Ω hτ.2 hz)) v
  have hval_τ : MemLp (h1ValVec u) 2 (volume.restrict (cylOpenSet Ω τ)) :=
    (h1ValVec_memLp u).mono_measure (Measure.restrict_mono (cylOpenSet_mono_time Ω hτ.2) le_rfl)
  have hpar_τ : ∀ k : Fin (d + 1),
      MemLp (h1PartialVec u k) 2 (volume.restrict (cylOpenSet Ω τ)) := fun k =>
    (h1PartialVec_memLp u k).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω hτ.2) le_rfl)
  have hHk_int : ∀ k : Fin (d + 1), Integrable
      (fun z => ⟪(H k z).toEuclideanLin (h1PartialVec u k z), h1ValVec u z⟫_ℝ)
      (volume.restrict (cylOpenSet Ω τ)) := fun k =>
    integrable_inner_bounded_matrix _ (hHm k) (hKH_τ k) (hpar_τ k) hval_τ
  have hPm : ∀ i j, AEStronglyMeasurable (fun z => P z i j)
      (volume.restrict (cylOpenSet Ω τ)) := fun i j =>
    (aestronglyMeasurable_isLInfMatrix_cylOpenSet hP i j).mono_measure
      (Measure.restrict_mono (cylOpenSet_mono_time Ω hτ.2) le_rfl)
  have hKP_τ : ∀ᵐ z ∂volume.restrict (cylOpenSet Ω τ),
      ∀ v : EuclideanSpace ℝ (Fin N), ‖(P z).toEuclideanLin v‖ ≤ KP * ‖v‖ :=
    ae_restrict_of_ae_restrict_of_subset (cylOpenSet_mono_time Ω hτ.2) hKP
  have hP_int : Integrable (fun z => ⟪(P z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ)
      (volume.restrict (cylOpenSet Ω τ)) :=
    integrable_inner_bounded_matrix _ hPm hKP_τ hval_τ hval_τ
  have hLu_zero : (∫ z in cylOpenSet Ω τ,
        ⟪(H 0 z).toEuclideanLin (h1PartialVec u 0 z), h1ValVec u z⟫_ℝ) +
      (∑ k : Fin d, ∫ z in cylOpenSet Ω τ,
        ⟪(H k.succ z).toEuclideanLin (h1PartialVec u k.succ z), h1ValVec u z⟫_ℝ) +
      (∫ z in cylOpenSet Ω τ, ⟪(P z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ) = 0 := by
    have hsum_int : (∫ z in cylOpenSet Ω τ,
          ∑ k : Fin (d + 1), ⟪(H k z).toEuclideanLin (h1PartialVec u k z), h1ValVec u z⟫_ℝ) +
        (∫ z in cylOpenSet Ω τ, ⟪(P z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ) =
        ∫ z in cylOpenSet Ω τ, ⟪hyperbolicOp H P u z, h1ValVec u z⟫_ℝ := by
      rw [← integral_add (MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hHk_int k)
        hP_int]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [hyperbolicOp_def, inner_add_left, sum_inner]
    have hzero : ∫ z in cylOpenSet Ω τ, ⟪hyperbolicOp H P u z, h1ValVec u z⟫_ℝ = 0 := by
      have hae : (fun z => ⟪hyperbolicOp H P u z, h1ValVec u z⟫_ℝ) =ᵐ[
          volume.restrict (cylOpenSet Ω τ)] fun _ => (0 : ℝ) := by
        filter_upwards [hsys_τ] with z hz
        simp [hz]
      rw [integral_congr_ae hae, integral_zero]
    rw [hzero] at hsum_int
    rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ => hHk_int k,
      Fin.sum_univ_succ] at hsum_int
    exact hsum_int
  have htime := time_ibp_h1Cyl hΩ hT hτ (hH 0) (hSymm 0) u
  have hspace := space_ibp_h1Cyl hΩ hT hτ hH hSymm u
  let S_pos_τ : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 ∈ Ioo 0 τ ∧ p.2 ∈ posBoundary Ω H p.1}
  let S_rem_τ : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    {p : ℝ × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ Ioo 0 τ ∧ p.2 ∈ frontier Ω \ posBoundary Ω H p.1}
  let S_rem : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    {p : ℝ × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ posBoundary Ω H p.1}
  have hS_pos_τ_meas : MeasurableSet S_pos_τ :=
    measurableSet_posBoundary_prod hΩ τ fun k => isC1MatrixOnClosure_mono_time hτ.2 (hH k)
  have hS_rem_τ_meas : MeasurableSet S_rem_τ := by
    have heq : S_rem_τ = (Ioo 0 τ ×ˢ frontier Ω) \ S_pos_τ := by
      ext ⟨ξ, x⟩
      simp only [S_rem_τ, S_pos_τ, mem_ofPred_eq, Set.mem_sdiff, mem_prod]
      tauto
    rw [heq]
    exact (measurableSet_Ioo.prod isClosed_frontier.measurableSet).diff hS_pos_τ_meas
  have hS_disj_τ : Disjoint S_pos_τ S_rem_τ := by
    rw [Set.disjoint_left]
    intro p h1 h2
    exact h2.2.2 h1.2
  have hBm : ∀ i j, AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      bdryMatrix Ω H p.2 p.1 i j) (latMeasure Ω T) := fun i j =>
    aestronglyMeasurable_bdryMatrix hΩ hT hH i j
  have hlat_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
        h1LatTrace hΩ T u p⟫_ℝ) (latMeasure Ω T) :=
    integrable_inner_bounded_matrix _ hBm hKB (h1LatTrace_memLp hΩ T u)
      (h1LatTrace_memLp hΩ T u)
  have hlat_τ_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
      ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
        h1LatTrace hΩ T u p⟫_ℝ) (latMeasure Ω τ) := by
    rw [← latMeasure_restrict_Ioo_eq hΩ hτ.2]
    exact hlat_int.restrict
  have hlat_τ_split : ∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
        h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω τ =
      (∫ p in S_pos_τ, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
        h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω T) +
      (∫ p in S_rem_τ, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
        h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω T) := by
    have hunion : S_pos_τ ∪ S_rem_τ = Ioo 0 τ ×ˢ frontier Ω := by
      ext ⟨ξ, x⟩
      simp only [S_pos_τ, S_rem_τ, mem_union, mem_ofPred_eq, mem_prod, Set.mem_sdiff]
      refine ⟨?_, fun ⟨hξ, hx⟩ => ?_⟩
      · rintro (⟨hξ, hx⟩ | ⟨hξ, hx, _⟩)
        · exact ⟨hξ, posBoundary_subset_frontier Ω H ξ hx⟩
        · exact ⟨hξ, hx⟩
      · by_cases h : x ∈ posBoundary Ω H ξ
        · exact Or.inl ⟨hξ, h⟩
        · exact Or.inr ⟨hξ, hx, h⟩
    have hfull : ∫ p in S_pos_τ ∪ S_rem_τ,
        ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
          h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω τ =
        ∫ p, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
          h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω τ := by
      rw [hunion, Measure.restrict_eq_self_of_ae_mem (ae_latMeasure_Ioo_prod_frontier hΩ τ)]
    have hsplit_τ := setIntegral_union hS_disj_τ hS_rem_τ_meas hlat_τ_int.integrableOn
      hlat_τ_int.integrableOn
    rw [hfull] at hsplit_τ
    have hpos_sub : S_pos_τ ⊆ Ioo 0 τ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) :=
      fun p hp => ⟨hp.1, mem_univ _⟩
    have hrem_sub : S_rem_τ ⊆ Ioo 0 τ ×ˢ (univ : Set (EuclideanSpace ℝ (Fin d))) :=
      fun p hp => ⟨hp.1, mem_univ _⟩
    have hrest_pos : (latMeasure Ω τ).restrict S_pos_τ = (latMeasure Ω T).restrict S_pos_τ := by
      rw [← latMeasure_restrict_Ioo_eq hΩ hτ.2, Measure.restrict_restrict hS_pos_τ_meas,
        inter_eq_self_of_subset_left hpos_sub]
    have hrest_rem : (latMeasure Ω τ).restrict S_rem_τ = (latMeasure Ω T).restrict S_rem_τ := by
      rw [← latMeasure_restrict_Ioo_eq hΩ hτ.2, Measure.restrict_restrict hS_rem_τ_meas,
        inter_eq_self_of_subset_left hrem_sub]
    rw [hsplit_τ, hrest_pos, hrest_rem]
  have hH0_slice_int : ∀ ξ ∈ Icc 0 T, Integrable (fun x =>
      ⟪(H 0 (mkST x ξ)).toEuclideanLin (h1TimeTrace hΩ T ξ u x),
        h1TimeTrace hΩ T ξ u x⟫_ℝ) (volume.restrict Ω) := fun ξ hξ => by
    refine integrable_inner_bounded_matrix (volume.restrict Ω) (K := KH)
      (fun i j => aestronglyMeasurable_isC1Matrix_timeSlice hΩ hT hξ (hH 0) i j)
      ?_ (h1TimeTrace_memLp hΩ T ξ u) (h1TimeTrace_memLp hΩ T ξ u)
    filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx v
    exact hKH 0 _ (mkST_mem_closure_cylOpenSet hT (subset_closure hx) hξ) v
  have hH0_τ_low : δ₁ * (∫ x in Ω, ‖h1TimeTrace hΩ T τ u x‖ ^ 2) ≤ ∫ x in Ω,
      ⟪(H 0 (mkST x τ)).toEuclideanLin (h1TimeTrace hΩ T τ u x),
        h1TimeTrace hΩ T τ u x⟫_ℝ := by
    have h1_int : Integrable (fun x => δ₁ * ‖h1TimeTrace hΩ T τ u x‖ ^ 2)
        (volume.restrict Ω) :=
      ((h1TimeTrace_memLp hΩ T τ u).integrable_norm_pow two_ne_zero).const_mul δ₁
    have hmono := integral_mono_ae h1_int (hH0_slice_int τ ⟨hτ.1.le, hτ.2⟩) (by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      exact (h0Coercive_on_closure hT (hH 0) hH0 (subset_closure hx) ⟨hτ.1.le, hτ.2⟩
        (h1TimeTrace hΩ T τ u x)).1)
    rwa [integral_const_mul] at hmono
  have hH0_0_up : ∫ x in Ω, ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
        h1TimeTrace hΩ T 0 u x⟫_ℝ ≤ M * (∫ x in Ω, ‖h1TimeTrace hΩ T 0 u x‖ ^ 2) := by
    have h2_int : Integrable (fun x => M * ‖h1TimeTrace hΩ T 0 u x‖ ^ 2)
        (volume.restrict Ω) :=
      ((h1TimeTrace_memLp hΩ T 0 u).integrable_norm_pow two_ne_zero).const_mul M
    have hmono := integral_mono_ae (hH0_slice_int 0 ⟨le_rfl, hT.le⟩) h2_int (by
      filter_upwards [ae_restrict_mem hΩ.isOpen.measurableSet] with x hx
      exact (h0Coercive_on_closure hT (hH 0) hH0 (subset_closure hx) ⟨le_rfl, hT.le⟩
        (h1TimeTrace hΩ T 0 u x)).2)
    rwa [integral_const_mul] at hmono
  have hrem_bd : - (∫ p in S_rem_τ,
        ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
          h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω T) ≤
      KB * (∫ p in S_rem, ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T) := by
    have h1 : - (∫ p in S_rem_τ,
          ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
            h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω T) ≤
        KB * (∫ p in S_rem_τ, ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T) := by
      rw [← integral_neg, ← integral_const_mul]
      have hdom : IntegrableOn (fun p => KB * ‖h1LatTrace hΩ T u p‖ ^ 2)
          S_rem_τ (latMeasure Ω T) :=
        (((h1LatTrace_memLp hΩ T u).integrable_norm_pow two_ne_zero).const_mul KB).integrableOn
      refine integral_mono_ae hlat_int.integrableOn.neg hdom ?_
      filter_upwards [ae_restrict_of_ae hKB] with p hp
      have hcs : -⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
          h1LatTrace hΩ T u p⟫_ℝ ≤
          |⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
            h1LatTrace hΩ T u p⟫_ℝ| := neg_le_abs _
      have hcs2 := abs_real_inner_le_norm
        ((bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p)) (h1LatTrace hΩ T u p)
      have ha := mul_le_mul_of_nonneg_right (hp (h1LatTrace hΩ T u p))
        (norm_nonneg (h1LatTrace hΩ T u p))
      have h3 : ‖(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p)‖ *
          ‖h1LatTrace hΩ T u p‖ ≤ KB * ‖h1LatTrace hΩ T u p‖ ^ 2 := by
        simpa only [mul_assoc, sq] using ha
      exact hcs.trans (hcs2.trans h3)
    have h2 : ∫ p in S_rem_τ, ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T ≤
        ∫ p in S_rem, ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T := by
      refine setIntegral_mono_set
        ((h1LatTrace_memLp hΩ T u).integrable_norm_pow two_ne_zero).integrableOn
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_le hτ.2⟩, hp.2⟩)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hKB_nn)
  have hu_sq_int : Integrable (fun z => ‖h1ValVec u z‖ ^ 2)
      (volume.restrict (cylOpenSet Ω τ)) := by
    simpa using hval_τ.integrable_norm_pow two_ne_zero
  have hderiv_bd : (∫ z in cylOpenSet Ω τ,
        ⟪(stMatrixDeriv 0 (H 0) z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ) +
      (∑ k : Fin d, ∫ z in cylOpenSet Ω τ,
        ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (h1ValVec u z),
          h1ValVec u z⟫_ℝ) ≤
      ((d : ℝ) + 1) * Kd * (∫ z in cylOpenSet Ω τ, ‖h1ValVec u z‖ ^ 2) := by
    have hterm : ∀ k : Fin (d + 1), (∫ z in cylOpenSet Ω τ,
          ⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ) ≤
        Kd * (∫ z in cylOpenSet Ω τ, ‖h1ValVec u z‖ ^ 2) := fun k => by
      have hkm : ∀ i j, AEStronglyMeasurable (fun z => stMatrixDeriv k (H k) z i j)
          (volume.restrict (cylOpenSet Ω τ)) := fun i j =>
        (aestronglyMeasurable_deriv_isC1Matrix_cylOpenSet hΩ (hH k) k i j).mono_measure
          (Measure.restrict_mono (cylOpenSet_mono_time Ω hτ.2) le_rfl)
      have hkbd : ∀ᵐ z ∂volume.restrict (cylOpenSet Ω τ),
          ∀ v : EuclideanSpace ℝ (Fin N),
            ‖(stMatrixDeriv k (H k) z).toEuclideanLin v‖ ≤ Kd * ‖v‖ := by
        filter_upwards [ae_restrict_mem hτ_meas] with z hz v
        exact hKd k k z (subset_closure (cylOpenSet_mono_time Ω hτ.2 hz)) v
      have hk_int : Integrable (fun z =>
          ⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ)
          (volume.restrict (cylOpenSet Ω τ)) :=
        integrable_inner_bounded_matrix _ hkm hkbd hval_τ hval_τ
      rw [← integral_const_mul]
      refine integral_mono_ae hk_int (hu_sq_int.const_mul _) ?_
      filter_upwards [hkbd] with z hz
      have hcs := (le_abs_self _).trans (abs_real_inner_le_norm
        ((stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec u z)) (h1ValVec u z))
      have ha := mul_le_mul_of_nonneg_right (hz (h1ValVec u z)) (norm_nonneg (h1ValVec u z))
      have h3 : ‖(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec u z)‖ * ‖h1ValVec u z‖ ≤
          Kd * ‖h1ValVec u z‖ ^ 2 := by
        simpa only [mul_assoc, sq] using ha
      exact hcs.trans h3
    calc
      (∫ z in cylOpenSet Ω τ,
          ⟪(stMatrixDeriv 0 (H 0) z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ) +
        (∑ k : Fin d, ∫ z in cylOpenSet Ω τ,
          ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (h1ValVec u z),
            h1ValVec u z⟫_ℝ)
        = ∑ k : Fin (d + 1), ∫ z in cylOpenSet Ω τ,
            ⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ :=
          (Fin.sum_univ_succ fun k => ∫ z in cylOpenSet Ω τ,
            ⟪(stMatrixDeriv k (H k) z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ).symm
      _ ≤ ∑ _k : Fin (d + 1), Kd * (∫ z in cylOpenSet Ω τ, ‖h1ValVec u z‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = ((d : ℝ) + 1) * Kd * (∫ z in cylOpenSet Ω τ, ‖h1ValVec u z‖ ^ 2) := by
          simp; ring
  have hP_bd : - (2 * ∫ z in cylOpenSet Ω τ,
        ⟪(P z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ) ≤
      2 * KP * (∫ z in cylOpenSet Ω τ, ‖h1ValVec u z‖ ^ 2) := by
    have h1 : - ∫ z in cylOpenSet Ω τ, ⟪(P z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ ≤
        KP * (∫ z in cylOpenSet Ω τ, ‖h1ValVec u z‖ ^ 2) := by
      rw [← integral_neg, ← integral_const_mul]
      refine integral_mono_ae hP_int.neg (hu_sq_int.const_mul _) ?_
      filter_upwards [hKP_τ] with z hz
      have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm
        ((P z).toEuclideanLin (h1ValVec u z)) (h1ValVec u z))
      have ha := mul_le_mul_of_nonneg_right (hz (h1ValVec u z)) (norm_nonneg (h1ValVec u z))
      have h3 : ‖(P z).toEuclideanLin (h1ValVec u z)‖ * ‖h1ValVec u z‖ ≤
          KP * ‖h1ValVec u z‖ ^ 2 := by
        simpa only [mul_assoc, sq] using ha
      exact hcs.trans h3
    linarith only [h1]
  have hcomb : (∫ x in Ω, ⟪(H 0 (mkST x τ)).toEuclideanLin (h1TimeTrace hΩ T τ u x),
        h1TimeTrace hΩ T τ u x⟫_ℝ) +
      (∫ p in S_pos_τ, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
        h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω T) =
      (∫ x in Ω, ⟪(H 0 (mkST x 0)).toEuclideanLin (h1TimeTrace hΩ T 0 u x),
        h1TimeTrace hΩ T 0 u x⟫_ℝ) -
      (∫ p in S_rem_τ, ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
        h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω T) +
      ((∫ z in cylOpenSet Ω τ,
        ⟪(stMatrixDeriv 0 (H 0) z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ) +
        ∑ k : Fin d, ∫ z in cylOpenSet Ω τ,
          ⟪(stMatrixDeriv k.succ (H k.succ) z).toEuclideanLin (h1ValVec u z),
            h1ValVec u z⟫_ℝ) -
      2 * ∫ z in cylOpenSet Ω τ, ⟪(P z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ := by
    have h2 : 2 * ((∫ z in cylOpenSet Ω τ,
          ⟪(H 0 z).toEuclideanLin (h1PartialVec u 0 z), h1ValVec u z⟫_ℝ) +
        (∑ k : Fin d, ∫ z in cylOpenSet Ω τ,
          ⟪(H k.succ z).toEuclideanLin (h1PartialVec u k.succ z), h1ValVec u z⟫_ℝ) +
        (∫ z in cylOpenSet Ω τ, ⟪(P z).toEuclideanLin (h1ValVec u z), h1ValVec u z⟫_ℝ)) = 0 := by
      rw [hLu_zero, mul_zero]
    rw [htime, hspace, hlat_τ_split] at h2
    linarith only [h2]
  have hvol_eq := integral_cylOpenSet_norm_sq_eq_integral_timeTrace hΩ hT hτ u
  have hrew : (((d : ℝ) + 1) * Kd + 2 * KP) *
        (∫ z in cylOpenSet Ω τ, ‖h1ValVec u z‖ ^ 2) =
      ((d : ℝ) + 1) * Kd * (∫ z in cylOpenSet Ω τ, ‖h1ValVec u z‖ ^ 2) +
        2 * KP * (∫ z in cylOpenSet Ω τ, ‖h1ValVec u z‖ ^ 2) := by ring
  rw [← hvol_eq, hrew]
  linarith only [hcomb, hH0_τ_low, hH0_0_up, hrem_bd, hderiv_bd, hP_bd]

/-- Lemma 1 (`main.tex:713–806`, `(3.1)`): energy estimate for the homogeneous symmetric
hyperbolic initial-boundary value problem `H⁰ ∂_t u + ∑ H^k ∂_k u + P u = 0` under `(1.7)`. -/
theorem energy_estimate_initial {d N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : TauCeti.PDE.IsSmoothBoundedDomain Ω)
    {T : ℝ} (hT : 0 < T)
    {H : Fin (d + 1) → SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hH : ∀ k : Fin (d + 1), IsC1MatrixOnClosure (cylOpenSet Ω T) (H k))
    (hSymm : ∀ k : Fin (d + 1), ∀ z ∈ closure (cylOpenSet Ω T), (H k z).IsSymm)
    {P : SpaceTime d → Matrix (Fin N) (Fin N) ℝ}
    (hP : IsLInfMatrixOn (cylOpenSet Ω T) P)
    {δ₁ M : ℝ} (hH0 : H0CoerciveCond Ω T H δ₁ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : H1Cyl hΩ.isOpen T N,
      SatisfiesSystem hΩ.isOpen T H P 0 u →
      ∀ t ∈ Icc 0 T,
        (∫ x in Ω, ‖h1TimeTrace hΩ T t u x‖ ^ 2) +
          (∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
              p.1 ∈ Ioo 0 T ∧ p.2 ∈ posBoundary Ω H p.1},
            ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
              h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω T) ≤
        C * ((∫ x in Ω, ‖h1TimeTrace hΩ T 0 u x‖ ^ 2) +
          ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
            p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ posBoundary Ω H p.1},
            ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T) := by
  have hδ₁ : 0 < δ₁ := ((h0CoerciveCond_def _ _ _ _ _).mp hH0).1
  have hM : 0 < M := ((h0CoerciveCond_def _ _ _ _ _).mp hH0).2.1
  obtain ⟨Kd, _, hKd⟩ := exists_deriv_opNorm_bound_of_isC1Matrix_family hΩ hH
  obtain ⟨KP, _, hKP⟩ := exists_opNorm_bound_of_isLInfMatrix hP
  obtain ⟨KB, hKB_nn, hKB⟩ := exists_opNorm_bound_of_bdryMatrix hΩ hT hH
  let Kvol : ℝ := ((d : ℝ) + 1) * Kd + 2 * KP
  have hKvol_nn : 0 ≤ Kvol := by positivity
  let C_init : ℝ := max M KB / δ₁
  have hC_init_pos : 0 < C_init := div_pos (lt_max_iff.mpr (Or.inl hM)) hδ₁
  let K_gron : ℝ := Kvol / δ₁
  have hK_gron_nn : 0 ≤ K_gron := div_nonneg hKvol_nn hδ₁.le
  let C_e : ℝ := C_init * Real.exp (K_gron * T)
  have hC_e_pos : 0 < C_e := mul_pos hC_init_pos (Real.exp_pos _)
  let C_bdry : ℝ := max M KB + Kvol * T * C_e
  have hC_bdry_pos : 0 < C_bdry := by positivity
  let C : ℝ := max (1 + C_bdry) (C_e + C_bdry)
  have hC_pos : 0 < C := lt_max_iff.mpr (Or.inl (by positivity))
  refine ⟨C, hC_pos, fun u hsys t ht_Icc => ?_⟩
  let E : ℝ → ℝ := fun τ => ∫ x in Ω, ‖h1TimeTrace hΩ T τ u x‖ ^ 2
  let S_pos : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    {p : ℝ × EuclideanSpace ℝ (Fin d) | p.1 ∈ Ioo 0 T ∧ p.2 ∈ posBoundary Ω H p.1}
  let S_rem : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    {p : ℝ × EuclideanSpace ℝ (Fin d) |
      p.1 ∈ Ioo 0 T ∧ p.2 ∈ frontier Ω \ posBoundary Ω H p.1}
  let B_pos : ℝ := ∫ p in S_pos,
    ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
      h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω T
  let B_rem : ℝ := ∫ p in S_rem, ‖h1LatTrace hΩ T u p‖ ^ 2 ∂latMeasure Ω T
  have hE_nn : ∀ τ : ℝ, 0 ≤ E τ := fun _ => integral_nonneg fun _ => sq_nonneg _
  have hB_rem_nn : 0 ≤ B_rem := integral_nonneg fun _ => sq_nonneg _
  have hMKB : M * E 0 + KB * B_rem ≤ max M KB * (E 0 + B_rem) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left M KB) (hE_nn 0)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right M KB) hB_rem_nn
    linarith only [h1, h2]
  have hgron_in : ∀ τ ∈ Ioc 0 T,
      E τ ≤ C_init * (E 0 + B_rem) + K_gron * ∫ r in Ioo 0 τ, E r := by
    intro τ hτ
    have hs := energy_slice_ineq hΩ hT hH hSymm hP hH0 hKd hKP hKB_nn hKB hsys hτ
    have hpos_τ_nn : 0 ≤ ∫ p in {p : ℝ × EuclideanSpace ℝ (Fin d) |
        p.1 ∈ Ioo 0 τ ∧ p.2 ∈ posBoundary Ω H p.1},
        ⟪(bdryMatrix Ω H p.2 p.1).toEuclideanLin (h1LatTrace hΩ T u p),
          h1LatTrace hΩ T u p⟫_ℝ ∂latMeasure Ω T := by
      refine setIntegral_nonneg
        (measurableSet_posBoundary_prod hΩ τ fun k => isC1MatrixOnClosure_mono_time hτ.2 (hH k))
        fun p hp => ?_
      by_cases hv : h1LatTrace hΩ T u p = 0
      · simp [hv]
      · exact ((mem_posBoundary_iff.mp hp.2).2 (h1LatTrace hΩ T u p) hv).le
    have hle1 : δ₁ * E τ ≤ max M KB * (E 0 + B_rem) + Kvol * ∫ r in Ioo 0 τ, E r := by
      change δ₁ * E τ + _ ≤ M * E 0 + KB * B_rem + Kvol * ∫ r in Ioo 0 τ, E r at hs
      linarith only [hs, hpos_τ_nn, hMKB]
    have hle2 := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hδ₁.le)
    have hL : δ₁⁻¹ * (δ₁ * E τ) = E τ := by field_simp [hδ₁.ne']
    have hR : δ₁⁻¹ * (max M KB * (E 0 + B_rem) + Kvol * ∫ r in Ioo 0 τ, E r) =
        C_init * (E 0 + B_rem) + K_gron * ∫ r in Ioo 0 τ, E r := by
      dsimp only [C_init, K_gron]
      field_simp [hδ₁.ne']
    linarith only [hle2, hL, hR]
  have hE_cont_Icc : ContinuousOn E (Icc 0 T) := by
    have hc := continuous_energy_h1TimeTrace hΩ hT u
    rw [continuousOn_iff_continuous_domRestrict]
    exact hc
  obtain ⟨M_E, hM_E⟩ := isCompact_Icc.exists_bound_of_continuousOn hE_cont_Icc
  have hgron := ProbabilityTheory.gronwall_linear_Ioc (mul_nonneg hC_init_pos.le
      (add_nonneg (hE_nn 0) hB_rem_nn)) hK_gron_nn
    ((hE_cont_Icc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    (fun τ _ => hE_nn τ)
    (fun τ hτ => (le_abs_self (E τ)).trans (hM_E τ (Ioc_subset_Icc_self hτ)))
    hgron_in
  have hE_bound : ∀ τ ∈ Ioc 0 T, E τ ≤ C_e * (E 0 + B_rem) := fun τ hτ => by
    have h1 := hgron τ hτ
    have hexp : Real.exp (K_gron * τ) ≤ Real.exp (K_gron * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ.2 hK_gron_nn)
    have h2 : C_init * (E 0 + B_rem) * Real.exp (K_gron * τ) ≤
        C_init * (E 0 + B_rem) * Real.exp (K_gron * T) :=
      mul_le_mul_of_nonneg_left hexp (mul_nonneg hC_init_pos.le (add_nonneg (hE_nn 0) hB_rem_nn))
    have h3 : C_init * (E 0 + B_rem) * Real.exp (K_gron * T) = C_e * (E 0 + B_rem) := by
      dsimp only [C_e]; ring
    linarith only [h1, h2, h3]
  have hB_pos_le : B_pos ≤ C_bdry * (E 0 + B_rem) := by
    have hT_slice := energy_slice_ineq hΩ hT hH hSymm hP hH0 hKd hKP hKB_nn hKB hsys
      ⟨hT, le_rfl⟩
    have hδE_nn : 0 ≤ δ₁ * E T := mul_nonneg hδ₁.le (hE_nn T)
    have hE_int : IntegrableOn E (Ioo 0 T) volume :=
      hE_cont_Icc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hconst_int : IntegrableOn (fun _ : ℝ => C_e * (E 0 + B_rem)) (Ioo 0 T) volume :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have hvol_le : ∫ r in Ioo 0 T, E r ≤ ∫ _ in Ioo 0 T, C_e * (E 0 + B_rem) :=
      setIntegral_mono_on hE_int hconst_int measurableSet_Ioo fun r hr =>
        hE_bound r (Ioo_subset_Ioc_self hr)
    have hvol_eq : ∫ _ in Ioo 0 T, C_e * (E 0 + B_rem) = T * (C_e * (E 0 + B_rem)) := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT.le]
    have hKvol_int : Kvol * ∫ r in Ioo 0 T, E r ≤ Kvol * T * C_e * (E 0 + B_rem) := by
      have h1 := mul_le_mul_of_nonneg_left (hvol_le.trans_eq hvol_eq) hKvol_nn
      linarith only [h1]
    change δ₁ * E T + B_pos ≤ M * E 0 + KB * B_rem + Kvol * ∫ r in Ioo 0 T, E r at hT_slice
    have hCbd_eq : C_bdry * (E 0 + B_rem) =
        max M KB * (E 0 + B_rem) + Kvol * T * C_e * (E 0 + B_rem) := by
      dsimp only [C_bdry]; ring
    linarith only [hT_slice, hδE_nn, hMKB, hKvol_int, hCbd_eq]
  change E t + B_pos ≤ C * (E 0 + B_rem)
  have hsum_nn : 0 ≤ E 0 + B_rem := add_nonneg (hE_nn 0) hB_rem_nn
  rcases eq_or_lt_of_le ht_Icc.1 with rfl | ht0
  · have h1 : (1 + C_bdry) * (E 0 + B_rem) ≤ C * (E 0 + B_rem) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hsum_nn
    linarith only [hB_pos_le, h1, hB_rem_nn]
  · have hEt := hE_bound t ⟨ht0, ht_Icc.2⟩
    have h1 : (C_e + C_bdry) * (E 0 + B_rem) ≤ C * (E 0 + B_rem) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nn
    linarith only [hEt, hB_pos_le, h1]

end EnergyEstimate

end Papers.arxiv_2110_12465
