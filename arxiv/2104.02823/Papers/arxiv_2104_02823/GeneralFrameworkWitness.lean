module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. G. Birgin, J. M. Martínez, "Accelerated
   derivative-free nonlinear least-squares applied to the estimation of Manning coefficients",
   arXiv:2104.02823, https://arxiv.org/abs/2104.02823, DOI:
   https://doi.org/10.1007/s10589-021-00344-w. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02823.GeneralFramework

/-!
# Spherical Random-Direction Plausibility and Constrained Ball Witness

This module formalizes the almost-sure spherical subsequence alignment remark (`bmsesem.tex`,
lines 573–582) and constructs an explicit two-dimensional constrained closed-ball trajectory
witness (`Papers.arxiv_2104_02823.exists_alg21_constrained_ball_witness`) verifying joint
non-vacuity of the global convergence theory in `Papers.arxiv_2104_02823.GeneralFramework`
(Section 2 of E. G. Birgin and J. M. Martínez, *Accelerated derivative-free nonlinear
least-squares applied to the estimation of Manning coefficients*, `arXiv:2104.02823v1`), proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_02823.ae_exists_infinite_subseq_tendsto_sphere`: almost-sure subsequence
  alignment of i.i.d. uniform random directions on the Euclidean unit sphere.
- `Papers.arxiv_2104_02823.constrainedBallObj`,
  `Papers.arxiv_2104_02823.hasGradientAt_constrainedBallObj`,
  `Papers.arxiv_2104_02823.gradient_constrainedBallObj`,
  `Papers.arxiv_2104_02823.gradient_constrainedBallObj_ne_zero_of_mem_closedBall`,
  `Papers.arxiv_2104_02823.eq_east_pole_of_stationary_constrainedBallObj`,
  `Papers.arxiv_2104_02823.exists_alg21_constrained_ball_witness`: concrete 2D closed-disk
  non-vacuity witness for Algorithm 2.1.

## Source correspondence

Anchored to `bmsesem.tex` (``, lines 573–583):
- Plausibility remark on ``:
  `Papers.arxiv_2104_02823.ae_exists_infinite_subseq_tendsto_sphere`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Gradient InnerProductSpace Topology

namespace Papers.arxiv_2104_02823

/-! ### Plausibility of asymptotic gradient alignment for i.i.d. uniform sphere directions -/

section RandomSpherePlausibility

private lemma exists_infinite_subset_tendsto_zero_of_forall {K : Set ℕ} {g : ℕ → ℝ}
    (hg_nonneg : ∀ k, 0 ≤ g k)
    (hstep : ∀ m N : ℕ, ∃ k ≥ N, k ∈ K ∧ g k < 1 / ((m : ℝ) + 1)) :
    ∃ K' ⊆ K, K'.Infinite ∧ Tendsto g (atTop ⊓ 𝓟 K') (𝓝 0) := by
  classical
  let nextIdx : ℕ → ℕ → ℕ := fun m prev ↦ (hstep (m + 1) (prev + 1)).choose
  let φ : ℕ → ℕ := Nat.rec (hstep 0 0).choose nextIdx
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun m ↦ (hstep (m + 1) (φ m + 1)).choose_spec.1
  have hφ_mem : ∀ m, φ m ∈ K := fun m ↦ by
    cases m with
    | zero => exact (hstep 0 0).choose_spec.2.1
    | succ m => exact (hstep (m + 1) (φ m + 1)).choose_spec.2.1
  have hφ_lt : ∀ m, g (φ m) < 1 / ((m : ℝ) + 1) := fun m ↦ by
    cases m with
    | zero => exact (hstep 0 0).choose_spec.2.2
    | succ m => exact (hstep (m + 1) (φ m + 1)).choose_spec.2.2
  refine ⟨Set.range φ, ?_, Set.infinite_range_of_injective hφ_mono.injective, ?_⟩
  · rintro _ ⟨m, rfl⟩; exact hφ_mem m
  · rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    rw [Filter.eventually_inf_principal]
    filter_upwards [Filter.mem_atTop (φ M)] with k hkN hk_mem
    rcases hk_mem with ⟨m, rfl⟩
    have hMm : M ≤ m := hφ_mono.le_iff_le.mp hkN
    have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hMm 1)
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hg_nonneg (φ m))]
    exact (hφ_lt m).trans_le (hdiv.trans hM.le)

/-- In positive dimension `0 < n`, for any sequence of target unit vectors
`u : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`, independent uniformly distributed random
directions `v : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1` (under `Measure.infinitePi` of
`TauCeti.Probability.uniformSphereMeasure`) almost surely admit an infinite index subset `K₁ ⊆ ℕ`
along which `‖(v k : EuclideanSpace ℝ (Fin n)) - (u k : EuclideanSpace ℝ (Fin n))‖ → 0`. -/
theorem ae_exists_infinite_subseq_tendsto_sphere {n : ℕ} (hn : 0 < n)
    (u : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ∀ᵐ v ∂Measure.infinitePi (ι := ℕ)
        (fun _ ↦ TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))),
      ∃ K₁ : Set ℕ, K₁.Infinite ∧
        Tendsto
          (fun k ↦ ‖(v k : EuclideanSpace ℝ (Fin n)) - (u k : EuclideanSpace ℝ (Fin n))‖)
          (atTop ⊓ 𝓟 K₁) (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let P : Measure (ℕ → S) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  obtain ⟨e₀, he₀_norm⟩ :=
    exists_seminorm_eq_one hn (normSeminorm ℝ E) (fun _ hz ↦ norm_eq_zero.mp hz)
  rw [coe_normSeminorm] at he₀_norm
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀_norm
  have hNontriv : Nontrivial E := ⟨⟨e₀, 0, he₀_ne⟩⟩
  have hProb : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformSphereMeasure
  have hComp : IsCompact (Set.univ : Set S) := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    exact isCompact_univ
  have hNonemptyS : (Set.univ : Set S).Nonempty :=
    ⟨⟨e₀, mem_sphere_zero_iff_norm.mpr he₀_norm⟩, mem_univ _⟩
  have hae_radius : ∀ {r : ℝ}, 0 < r →
      ∀ᵐ v ∂P, ∃ᶠ k in atTop, dist (v k) (u k) < r := by
    intro r hr
    obtain ⟨F, hF_cover⟩ := hComp.elim_finite_subcover
      (fun w : S ↦ Metric.ball w (r / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun w _ ↦ mem_iUnion.mpr ⟨w, Metric.mem_ball_self (half_pos hr)⟩)
    have hF_ne : F.Nonempty := by
      rcases hNonemptyS with ⟨w₀, hw₀⟩
      obtain ⟨w, hwF, -⟩ := mem_iUnion₂.mp (hF_cover hw₀)
      exact ⟨w, hwF⟩
    have hpos_ball : ∀ w ∈ F, 0 < μ (Metric.ball w (r / 2)) := by
      intro w _
      have hw_supp : w ∈ μ.support := by
        rw [TauCeti.Probability.support_uniformSphereMeasure]; exact mem_univ w
      exact (Measure.mem_support_iff_forall w).mp hw_supp _
        (Metric.ball_mem_nhds w (half_pos hr))
    let δ : ℝ≥0∞ := F.inf' hF_ne (fun w ↦ μ (Metric.ball w (r / 2)))
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr hpos_ball
    have hμ_ge : ∀ k : ℕ, δ ≤ μ (Metric.ball (u k) r) := by
      intro k
      obtain ⟨w, hwF, hdist⟩ := mem_iUnion₂.mp (hF_cover (mem_univ (u k)))
      have hsub : Metric.ball w (r / 2) ⊆ Metric.ball (u k) r := by
        intro y hy
        rw [Metric.mem_ball] at hy hdist ⊢
        have htri : dist y (u k) ≤ dist y w + dist w (u k) := dist_triangle y w (u k)
        rw [dist_comm] at hdist
        linarith
      exact (Finset.inf'_le _ hwF).trans (measure_mono hsub)
    rw [ae_iff]
    have hset_eq : {v : ℕ → S | ¬ ∃ᶠ k in atTop, dist (v k) (u k) < r} =
        ⋃ N : ℕ, {v : ℕ → S | ∀ k ≥ N, v k ∈ (Metric.ball (u k) r)ᶜ} := by
      ext v; simp [Filter.frequently_atTop]
    rw [hset_eq, measure_iUnion_null_iff]
    intro N
    have hcompl_le : ∀ k : ℕ, μ (Metric.ball (u k) r)ᶜ ≤ 1 - δ := fun k ↦ by
      rw [prob_compl_eq_one_sub Metric.isOpen_ball.measurableSet]
      exact tsub_le_tsub_left (hμ_ge k) 1
    have hbound : ∀ M : ℕ,
        P {v : ℕ → S | ∀ k ≥ N, v k ∈ (Metric.ball (u k) r)ᶜ} ≤ (1 - δ) ^ M := fun M ↦ by
      have hsub : {v : ℕ → S | ∀ k ≥ N, v k ∈ (Metric.ball (u k) r)ᶜ} ⊆
          (Finset.Ico N (N + M) : Set ℕ).pi (fun k ↦ (Metric.ball (u k) r)ᶜ) :=
        fun v hv k hk ↦ hv k (Finset.mem_Ico.mp hk).1
      calc
        P {v : ℕ → S | ∀ k ≥ N, v k ∈ (Metric.ball (u k) r)ᶜ} ≤
            P ((Finset.Ico N (N + M) : Set ℕ).pi (fun k ↦ (Metric.ball (u k) r)ᶜ)) :=
          measure_mono hsub
        _ = ∏ k ∈ Finset.Ico N (N + M), μ (Metric.ball (u k) r)ᶜ :=
          Measure.infinitePi_pi _ fun _ _ ↦ Metric.isOpen_ball.measurableSet.compl
        _ ≤ ∏ _k ∈ Finset.Ico N (N + M), (1 - δ) :=
          Finset.prod_le_prod fun k _ ↦ hcompl_le k
        _ = (1 - δ) ^ M := by simp
    have hlt_one : 1 - δ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hδ_pos.ne'
    have hpow0 : Tendsto (fun M : ℕ ↦ (1 - δ) ^ M) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt_one
    exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hpow0 hbound)
  have hae_all : ∀ᵐ v ∂P, ∀ m : ℕ, ∃ᶠ k in atTop, dist (v k) (u k) < 1 / ((m : ℝ) + 1) :=
    ae_all_iff.mpr fun m ↦ hae_radius (by positivity)
  filter_upwards [hae_all] with v hv
  have hstep : ∀ m N : ℕ,
      ∃ k ≥ N, k ∈ (Set.univ : Set ℕ) ∧
        ‖(v k : E) - (u k : E)‖ < 1 / ((m : ℝ) + 1) := by
    intro m N
    have hfreq := hv m
    rw [Filter.frequently_atTop] at hfreq
    obtain ⟨k, hkN, hklt⟩ := hfreq N
    refine ⟨k, hkN, mem_univ k, ?_⟩
    rwa [Subtype.dist_eq, dist_eq_norm] at hklt
  obtain ⟨K₁, -, hK₁_inf, htend⟩ :=
    exists_infinite_subset_tendsto_zero_of_forall (fun _ ↦ norm_nonneg _) hstep
  exact ⟨K₁, hK₁_inf, htend⟩

end RandomSpherePlausibility

/-! ### Concrete two-dimensional constrained non-vacuity witness -/

section ConstrainedBallWitness

/-- Concrete quadratic objective `f(z) = (1 / 2) * ‖z - (3, 0)‖^2 + 1` on
`EuclideanSpace ℝ (Fin 2)` for testing constrained minimization over the closed unit disk
`Metric.closedBall 0 1`. -/
def constrainedBallObj (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 ![3, 0]‖ ^ 2 + 1

theorem constrainedBallObj_def (z : EuclideanSpace ℝ (Fin 2)) :
    constrainedBallObj z = (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 ![3, 0]‖ ^ 2 + 1 := by
  rw [constrainedBallObj]

@[simp, grind =]
theorem constrainedBallObj_apply (z : EuclideanSpace ℝ (Fin 2)) :
    constrainedBallObj z = (1 / 2 : ℝ) * ‖z - WithLp.toLp 2 ![3, 0]‖ ^ 2 + 1 := by
  rw [constrainedBallObj]

/-- Smoothness (`ContDiff ℝ ⊤`) of `constrainedBallObj` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_constrainedBallObj : ContDiff ℝ ⊤ constrainedBallObj := by
  have heq : constrainedBallObj =
      fun z : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ⟪z - WithLp.toLp 2 ![3, 0], z - WithLp.toLp 2 ![3, 0]⟫_ℝ + 1 := by
    ext z
    rw [constrainedBallObj_def, ← real_inner_self_eq_norm_sq]
  rw [heq]
  have hsub : ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z - WithLp.toLp 2 ![3, 0]) :=
    contDiff_id.sub contDiff_const
  exact (contDiff_const.mul (hsub.inner ℝ hsub)).add contDiff_const

/-- Explicit gradient formula `HasGradientAt constrainedBallObj (z - (3, 0)) z`. -/
theorem hasGradientAt_constrainedBallObj (z : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt constrainedBallObj (z - WithLp.toLp 2 ![3, 0]) z := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hexpand :
      (fun h : EuclideanSpace ℝ (Fin 2) ↦
        constrainedBallObj (z + h) - constrainedBallObj z -
          ⟪z - WithLp.toLp 2 ![3, 0], h⟫_ℝ) =
      fun h ↦ (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    ext h
    have hshift : z + h - WithLp.toLp 2 ![3, 0] = (z - WithLp.toLp 2 ![3, 0]) + h := by abel
    simp only [constrainedBallObj_apply, hshift, norm_add_sq_real]
    ring
  rw [hexpand, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (by positivity : 0 < 2 * c)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

@[simp, grind =]
theorem gradient_constrainedBallObj (z : EuclideanSpace ℝ (Fin 2)) :
    ∇ constrainedBallObj z = z - WithLp.toLp 2 ![3, 0] :=
  (hasGradientAt_constrainedBallObj z).gradient

/-- On the closed unit disk `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)`, the gradient of
`constrainedBallObj` is nowhere zero. -/
theorem gradient_constrainedBallObj_ne_zero_of_mem_closedBall
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∇ constrainedBallObj z ≠ 0 := by
  rw [gradient_constrainedBallObj]
  intro h0
  have hz_norm : ‖z‖ ≤ 1 := by simpa using hz
  have hz0 : |z 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le z 0).trans hz_norm
  have hcoord : (z - WithLp.toLp 2 ![3, 0]).ofLp 0 = 0 := congrArg (fun w ↦ w.ofLp 0) h0
  simp only [PiLp.sub_apply, Matrix.cons_val_zero] at hcoord
  linarith [abs_le.mp hz0]

/-- Every point of `Metric.closedBall 0 1` satisfying the first-order constrained variational
inequality for `constrainedBallObj` equals the east boundary point `(1, 0)`, where the gradient is
`(-2, 0) ≠ 0`. -/
theorem eq_east_pole_of_stationary_constrainedBallObj
    {xStar : EuclideanSpace ℝ (Fin 2)}
    (hxStar : xStar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hstat : ∀ d' : EuclideanSpace ℝ (Fin 2),
      xStar + d' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      0 ≤ ⟪∇ constrainedBallObj xStar, d'⟫_ℝ) :
    xStar = WithLp.toLp 2 ![1, 0] := by
  let east : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have heast_mem : east ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp [east, Fin.sum_univ_two]
  have hadd_mem : xStar + (east - xStar) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    simpa using heast_mem
  have hineq := hstat (east - xStar) hadd_mem
  rw [gradient_constrainedBallObj, PiLp.inner_apply, Fin.sum_univ_two] at hineq
  simp only [east, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    RCLike.inner_apply, conj_trivial] at hineq
  have hx_norm : ‖xStar‖ ≤ 1 := by simpa using hxStar
  have hx0_abs : |xStar 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le xStar 0).trans hx_norm
  have hx0_le : xStar 0 ≤ 1 := (abs_le.mp hx0_abs).2
  have hterm0 : (1 - xStar 0) * (xStar 0 - 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hsq1 : 0 ≤ (xStar 1) ^ 2 := sq_nonneg (xStar 1)
  have hx0_eq : xStar 0 = 1 := by nlinarith
  have hx1_eq : xStar 1 = 0 := by nlinarith
  ext i
  fin_cases i
  · simpa [east] using hx0_eq
  · simpa [east] using hx1_eq

/-- Joint multi-dimensional constrained non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for any
positive-definite seminorm `p` (applicable in particular to `normSeminorm` and `linfSeminorm 2`):
for `Ω = Metric.closedBall 0 1`, `f = constrainedBallObj`, `fTarget = 0`, `Δ = 1`, `γ = 1 / 2`, and
`η k = (1 / 2) ^ (k + 1)`, there exists an infinite trajectory `(x, v, d, α)` starting at `0 ∈ Ω`
with `v k = (p (∇ f (x k)))⁻¹ • ∇ f (x k)` that simultaneously inhabits all hypotheses of the
section's well-definedness, step-size, and global convergence theorems while strictly excluding the
`f (x k) ≤ fTarget + 1 / 2` branch, forcing convergence to the unique active boundary stationary
point `(1, 0)`. -/
theorem exists_alg21_constrained_ball_witness
    (p : Seminorm ℝ (EuclideanSpace ℝ (Fin 2))) (hp : ∀ z, p z = 0 → z = 0) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let η : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    (∀ z ∈ Ω, ∇ constrainedBallObj z ≠ 0) ∧
      ∃ x v d : ℕ → EuclideanSpace ℝ (Fin 2), ∃ α : ℕ → ℝ,
        x 0 = 0 ∧
        IsAlg21Run p Ω constrainedBallObj 0 1 (1 / 2) η x v d α ∧
        (∀ k, v k = (p (∇ constrainedBallObj (x k)))⁻¹ • ∇ constrainedBallObj (x k)) ∧
        (∀ k, 1 ≤ constrainedBallObj (x k) - 0) ∧
        (¬ ∃ k, constrainedBallObj (x k) ≤ 0 + (1 / 2 : ℝ)) ∧
        Tendsto
          (fun k ↦
            p (v k - (p (∇ constrainedBallObj (x k)))⁻¹ • ∇ constrainedBallObj (x k)))
          (atTop ⊓ 𝓟 Set.univ) (𝓝 0) ∧
        ∃ xStar ∈ Ω, xStar = WithLp.toLp 2 ![1, 0] ∧ MapClusterPt xStar atTop x ∧
          ∀ d' : EuclideanSpace ℝ (Fin 2),
            xStar + d' ∈ Ω → 0 ≤ ⟪∇ constrainedBallObj xStar, d'⟫_ℝ := by
  intro Ω η
  refine ⟨fun z hz ↦ gradient_constrainedBallObj_ne_zero_of_mem_closedBall hz, ?_⟩
  have hΩ_closed : IsClosed Ω := Metric.isClosed_closedBall
  have hΩ_conv : Convex ℝ Ω := convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hf_diff : ContDiffOn ℝ 1 constrainedBallObj Set.univ :=
    (contDiff_constrainedBallObj.of_le (by simp)).contDiffOn
  have hη_pos : ∀ k, 0 < η k := fun k ↦ by dsimp only [η]; positivity
  have hη_sum : Summable η := by
    have heq : η = fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
      ext k; dsimp only [η]; ring
    rw [heq]
    exact summable_geometric_two.mul_left (1 / 2)
  have hx0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := Metric.mem_closedBall_self zero_le_one
  let V : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ z ↦
    (p (∇ constrainedBallObj z))⁻¹ • ∇ constrainedBallObj z
  have hV_unit : ∀ k z, z ∈ Ω → 0 < constrainedBallObj z → p (V k z) = 1 := by
    intro k z hz _
    have hne := gradient_constrainedBallObj_ne_zero_of_mem_closedBall hz
    have hp_pos : 0 < p (∇ constrainedBallObj z) :=
      lt_of_le_of_ne (apply_nonneg p _) (fun h ↦ hne (hp _ h.symm))
    dsimp only [V]
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le),
      inv_mul_cancel₀ hp_pos.ne']
  have hf_contOn : ContinuousOn constrainedBallObj Ω :=
    contDiff_constrainedBallObj.continuous.continuousOn
  obtain ⟨x, v, d, α, hx0, hv_eq, hRun⟩ :=
    exists_isAlg21Run_of_direction (fTarget := 0) (Δ := 1) (γ := 1 / 2)
      hp hΩ_closed hΩ_conv hf_contOn zero_lt_one ⟨by norm_num, by norm_num⟩
      hη_pos hη_sum hx0_mem V hV_unit
  have hge1 : ∀ k, 1 ≤ constrainedBallObj (x k) - 0 := by
    intro k
    rw [sub_zero, constrainedBallObj_apply]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖x k - WithLp.toLp 2 ![3, 0]‖ ^ 2 := by positivity
    linarith
  have hnot_tol : ¬ ∃ k, constrainedBallObj (x k) ≤ 0 + (1 / 2 : ℝ) := by
    rintro ⟨k, hk⟩
    linarith [hge1 k]
  have hv_tendsto :
      Tendsto
        (fun k ↦ p (v k - (p (∇ constrainedBallObj (x k)))⁻¹ • ∇ constrainedBallObj (x k)))
        (atTop ⊓ 𝓟 Set.univ) (𝓝 0) := by
    have hzero :
        (fun k ↦ p (v k - (p (∇ constrainedBallObj (x k)))⁻¹ • ∇ constrainedBallObj (x k))) =
          fun _ ↦ (0 : ℝ) := by
      ext k; rw [hv_eq k]; simp [V]
    rw [hzero]
    exact tendsto_const_nhds
  have hBounded :
      Bornology.IsBounded {z ∈ Ω | constrainedBallObj z ≤ constrainedBallObj (x 0) + ∑' k, η k} :=
    Metric.isBounded_closedBall.subset fun _ hz ↦ hz.1
  have hconv :=
    alg21_global_convergence hp hΩ_closed hΩ_conv isOpen_univ (subset_univ Ω) hf_diff hRun
      hBounded Set.infinite_univ hv_tendsto (by norm_num : (0 : ℝ) < 1 / 2)
  rcases hconv with htol | ⟨xStar, hxStar_mem, hxStar_cl, hxStar_stat⟩
  · exact False.elim (hnot_tol htol)
  · refine ⟨x, v, d, α, hx0, hRun, hv_eq, hge1, hnot_tol, hv_tendsto,
      xStar, hxStar_mem, eq_east_pole_of_stationary_constrainedBallObj hxStar_mem hxStar_stat,
      hxStar_cl, hxStar_stat⟩

end ConstrainedBallWitness

end Papers.arxiv_2104_02823

end
