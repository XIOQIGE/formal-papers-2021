module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Chen, Andrew L. Liu, "Distributed and
   Asynchronous Algorithms for N-block Convex Optimization with Coupling Constraints",
   arXiv:2103.13560 (v1), https://arxiv.org/abs/2103.13560. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_13560.AsynchronousPCPM

/-!
# Counterexamples for Asynchronous N-Block PCPM Theorem 3.2

This module provides explicit Lean counterexamples (proved under standard Lean axioms) establishing
two source discrepancies in `arXiv:2103.13560v1` Section 3.2 (`\label{thm: sub-linear convergence}`)
and Appendix B:

1. `Papers.«arxiv-2103.13560».exists_counterexample_printed_async_stepSize`: a 1-block synchronous
   strongly convex problem satisfying all standing assumptions and the literal printed Equation (28)
   step-size bound (`main.tex` lines 551–553) with $A_{\max}$ in the denominator, whose iterates
   diverge exponentially.
2. `Papers.«arxiv-2103.13560».exists_counterexample_timeVarying_async_delays`: a 2-block $\tau = 4$
   bounded-delay strongly convex instance satisfying all standing assumptions, printed
   Equation (28), and the corrected Appendix B $A_{\max}^2$ step-size bound, where alternating
   delay regimes (`1` vs `4`) violate `HasNonincreasingDelays` and cause exponential divergence by
   factor $\ge 5/4$ every 6,144 steps.

## Main declarations

- `Papers.«arxiv-2103.13560».exists_counterexample_printed_async_stepSize`
- `Papers.«arxiv-2103.13560».exists_counterexample_timeVarying_async_delays`
-/

@[expose] public section

open Filter Function Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2103_13560

private lemma mem_intrinsicInterior_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : x ∈ intrinsicInterior ℝ (Set.univ : Set E) := by
  refine mem_intrinsicInterior.mpr ⟨⟨x, subset_affineSpan ℝ Set.univ (mem_univ x)⟩, ?_, rfl⟩
  have hpre : (Subtype.val ⁻¹' (Set.univ : Set E) : Set (affineSpan ℝ (Set.univ : Set E))) =
      Set.univ := rfl
  rw [hpre, interior_univ]
  trivial

/-! ### 1. Counterexample to Printed Equation (28) ($A_{\max}$ vs $A_{\max}^2$) -/

/-- **Counterexample to the asynchronous step-size bound with first power $A_{\max}$**:
there exists a 1-block strongly convex problem satisfying nonempty closed convex domains,
`HasLinearSlaterCQ`, `IsLinearSaddlePoint`, `HasStrongConvexObjectives`, `HasBoundedDelay 2`, and
$25 N (2 - 1)^2 A_{\max} \rho \le \sigma_{\min}$ whose ergodic coupling residual grows
geometrically and violates every $C_1 / K$ bound. -/
theorem exists_counterexample_printed_async_stepSize :
    ∃ (X : ∀ _ : Fin 1, Set (EuclideanSpace ℝ (Fin 1)))
      (f : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ)
      (A : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 1))
      (σ : Fin 1 → ℝ)
      (xStar : BlockVec (fun _ : Fin 1 ↦ 1))
      (lamStar : EuclideanSpace ℝ (Fin 1))
      (active : ℕ → Finset (Fin 1))
      (ρ : ℝ) (x₀ : BlockVec (fun _ : Fin 1 ↦ 1)) (lam₀ : EuclideanSpace ℝ (Fin 1)),
      (∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i)) ∧
      HasLinearSlaterCQ X A b ∧
      IsLinearSaddlePoint X f A b xStar lamStar ∧
      HasStrongConvexObjectives X f σ ∧
      HasBoundedDelay 2 active ∧
      0 < ρ ∧
      (25 * (1 : ℝ) * ((2 : ℝ) - 1) ^ 2 * aMax A) * ρ ≤ sigmaMin σ ∧
      (∀ i, x₀ i ∈ X i) ∧
      ∀ C₁ : ℝ, ∃ K : ℕ, 0 < K ∧
        C₁ / (K : ℝ) <
          ‖linearCoupling A (asyncErgodicAvg X f A b ρ active
            (asyncPCPMInit A b ρ x₀ lam₀) K) - b‖ := by
  let X : ∀ _ : Fin 1, Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Set.univ
  let f : ∀ _ : Fin 1, EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ xi ↦ (50 : ℝ) * (xi.ofLp 0) ^ 2
  let A : ∀ _ : Fin 1, Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ ↦ (100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let σ : Fin 1 → ℝ := fun _ ↦ 100
  let xStar : BlockVec (fun _ : Fin 1 ↦ 1) := 0
  let lamStar : EuclideanSpace ℝ (Fin 1) := 0
  let active : ℕ → Finset (Fin 1) := fun _ ↦ Finset.univ
  let ρ : ℝ := 1 / 25
  let x₀ : BlockVec (fun _ : Fin 1 ↦ 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let lam₀ : EuclideanSpace ℝ (Fin 1) := 0
  have hf_sc : StrongConvexOn Set.univ 100 (f 0) := by
    refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
    dsimp only [f]
    simp only [smul_eq_mul]
    have hsq : ((a • x + c • y).ofLp 0) ^ 2 =
        a * (x.ofLp 0) ^ 2 + c * (y.ofLp 0) ^ 2 - a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      have hid : (a • x + c • y).ofLp 0 = a * x.ofLp 0 + c * y.ofLp 0 := rfl
      rw [hid]
      calc (a * x.ofLp 0 + c * y.ofLp 0) ^ 2
          = (a + c) * (a * (x.ofLp 0) ^ 2 + c * (y.ofLp 0) ^ 2) -
              a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by ring
        _ = 1 * (a * (x.ofLp 0) ^ 2 + c * (y.ofLp 0) ^ 2) -
              a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by rw [hac]
        _ = a * (x.ofLp 0) ^ 2 + c * (y.ofLp 0) ^ 2 -
              a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by ring
    have hnorm : ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hsq, hnorm]; linarith
  have haMax : aMax A = 100 := by
    rw [aMax_def]
    have h1 : ‖toEuclideanCLM (A 0)‖ = 100 := by
      have hclm : toEuclideanCLM (A 0) = (100 : ℝ) • ContinuousLinearMap.id ℝ _ := by
        ext z j; simp [A]
      rw [hclm, norm_smul, Real.norm_of_nonneg (by norm_num),
        ContinuousLinearMap.norm_id, mul_one]
    have hsup : (Finset.univ.sup fun i : Fin 1 ↦ ‖toEuclideanCLM (A i)‖₊) =
        ‖toEuclideanCLM (A 0)‖₊ := by
      simp [Finset.univ_unique]
    rw [hsup, coe_nnNorm, h1]
  have hsigma : sigmaMin σ = 100 := by
    rw [sigmaMin_eq_inf']
    simp [σ]
  have hbd2 : HasBoundedDelay 2 active :=
    ⟨by norm_num, fun k i ↦ ⟨k, le_rfl, by omega, Finset.mem_univ i⟩⟩
  refine ⟨X, f, A, b, σ, xStar, lamStar, active, ρ, x₀, lam₀,
    fun _ ↦ ⟨⟨0, mem_univ _⟩, isClosed_univ, convex_univ⟩,
    ⟨0, fun _ ↦ mem_intrinsicInterior_univ _, by simp [b]⟩,
    ⟨fun _ ↦ mem_univ _, fun _ ↦ by simp [linearLagrangian_def, b, xStar, lamStar],
      fun x _ ↦ by
        simp only [linearLagrangian_def, b, xStar, lamStar, Fin.sum_univ_one, Pi.zero_apply,
          WithLp.ofLp_zero, sq, mul_zero, inner_zero_left, add_zero, f]
        exact mul_nonneg (by norm_num) (mul_self_nonneg _)⟩,
    fun i ↦ ⟨by simp [σ], by fin_cases i; exact hf_sc,
      Continuous.continuousOn (by dsimp [f]; fun_prop)⟩,
    hbd2, by norm_num [ρ], by rw [haMax, hsigma]; norm_num [ρ], fun _ ↦ mem_univ _, ?_⟩
  let s₀ := asyncPCPMInit A b ρ x₀ lam₀
  let traj := asyncPCPMIter X f A b ρ active s₀
  let xv : ℕ → ℝ := fun k ↦ ((traj k).x 0).ofLp 0
  let lv : ℕ → ℝ := fun k ↦ ((traj k).lam).ofLp 0
  let gv : ℕ → ℝ := fun k ↦ ((traj k).gamHat 0).ofLp 0
  have hstep_eq : ∀ k : ℕ,
      xv (k + 1) = (1 / 5 : ℝ) * (xv k - 4 * gv k) ∧
      lv (k + 1) = lv k + 4 * xv (k + 1) ∧
      gv (k + 1) = 2 * lv (k + 1) - lv k := by
    intro k
    have hxHat_eq : ((traj k).xHat 0).ofLp 0 = xv k := by
      induction k with
      | zero => rfl
      | succ k _ =>
        have hstep : (traj (k + 1)).xHat 0 = (traj (k + 1)).x 0 := by
          have ha : (0 : Fin 1) ∈ active k := Finset.mem_univ 0
          change (if (0 : Fin 1) ∈ active k then (traj (k + 1)).x 0 else (traj k).xHat 0) =
            (traj (k + 1)).x 0
          exact ite_eq_left ha
        rw [hstep]
    let zVal : ℝ := (1 / 5 : ℝ) * (xv k - 4 * gv k)
    let zVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ zVal)
    have hz_min : IsMinOn (asyncWorkerProxObj f A ρ ((traj k).gamHat 0) 0 ((traj k).xHat 0))
        (X 0) zVec := by
      intro z _
      change asyncWorkerProxObj f A ρ ((traj k).gamHat 0) 0 ((traj k).xHat 0) zVec ≤
        asyncWorkerProxObj f A ρ ((traj k).gamHat 0) 0 ((traj k).xHat 0) z
      rw [asyncWorkerProxObj_def, asyncWorkerProxObj_def]
      dsimp only [f, A, ρ]
      have hA_z : (toEuclideanCLM ((100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) z).ofLp 0 =
          100 * z.ofLp 0 := by simp
      have hA_zV : (toEuclideanCLM ((100 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) zVec).ofLp 0 =
          100 * zVal := by simp [zVec]
      simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hzV_sub : (zVec - (traj k).xHat 0).ofLp 0 = zVal - xv k := by
        change zVec.ofLp 0 - ((traj k).xHat 0).ofLp 0 = zVal - xv k
        rw [hxHat_eq]
      have hz_sub : (z - (traj k).xHat 0).ofLp 0 = z.ofLp 0 - xv k := by
        change z.ofLp 0 - ((traj k).xHat 0).ofLp 0 = z.ofLp 0 - xv k
        rw [hxHat_eq]
      change (50 : ℝ) * (zVec.ofLp 0) ^ 2 +
          (toEuclideanCLM ((100 : ℝ) • 1) zVec).ofLp 0 * ((traj k).gamHat 0).ofLp 0 +
          1 / (2 * (1 / 25 : ℝ)) * ((zVec - (traj k).xHat 0).ofLp 0) ^ 2 ≤
        (50 : ℝ) * (z.ofLp 0) ^ 2 +
          (toEuclideanCLM ((100 : ℝ) • 1) z).ofLp 0 * ((traj k).gamHat 0).ofLp 0 +
          1 / (2 * (1 / 25 : ℝ)) * ((z - (traj k).xHat 0).ofLp 0) ^ 2
      rw [hA_zV, hA_z, hzV_sub, hz_sub]
      have hzV0 : zVec.ofLp 0 = zVal := rfl
      have hgv : ((traj k).gamHat 0).ofLp 0 = gv k := rfl
      rw [hzV0, hgv]
      have hid : (50 : ℝ) * (z.ofLp 0) ^ 2 + 100 * z.ofLp 0 * gv k +
          1 / (2 * (1 / 25 : ℝ)) * (z.ofLp 0 - xv k) ^ 2 -
          ((50 : ℝ) * zVal ^ 2 + 100 * zVal * gv k +
            1 / (2 * (1 / 25 : ℝ)) * (zVal - xv k) ^ 2) =
          (125 / 2 : ℝ) * (z.ofLp 0 - zVal) ^ 2 := by
        dsimp only [zVal]; ring
      linarith [sq_nonneg (z.ofLp 0 - zVal)]
    have hx_eq : (traj (k + 1)).x 0 = zVec := by
      have hstep_x : (traj (k + 1)).x 0 =
          asyncWorkerProxStep X f A ρ ((traj k).gamHat 0) 0 ((traj k).xHat 0) := by
        dsimp only [traj]
        rw [asyncPCPMIter_succ, asyncPCPMStep_x]
        exact ite_eq_left (Finset.mem_univ 0)
      rw [hstep_x]
      have hf_conv0 : ConvexOn ℝ (X 0) (f 0) :=
        hf_sc.convexOn (fun r ↦ mul_nonneg (by norm_num) (sq_nonneg r))
      exact asyncWorkerProxStep_eq_of_isMinOn (X := X) (f := f) A ((traj k).gamHat 0) 0
        ((traj k).xHat 0) ⟨0, mem_univ _⟩ isClosed_univ hf_conv0
        (Continuous.continuousOn (by dsimp [f]; fun_prop)) (by norm_num [ρ])
        (mem_univ _) hz_min
    have hxv1 : xv (k + 1) = zVal := by dsimp only [xv]; rw [hx_eq]
    have hlam1 : lv (k + 1) = lv k + 4 * xv (k + 1) := by
      change ((traj k).lam + ρ • (linearCoupling A (traj (k + 1)).x - b)).ofLp 0 = _
      have hlin : (linearCoupling A (traj (k + 1)).x - b).ofLp 0 = 100 * xv (k + 1) := by
        rw [sub_zero, linearCoupling_def, Fin.sum_univ_one]
        simp [A, xv]
      have hid : ((traj k).lam + ρ • (linearCoupling A (traj (k + 1)).x - b)).ofLp 0 =
          lv k + ρ * (linearCoupling A (traj (k + 1)).x - b).ofLp 0 := rfl
      rw [hid, hlin]
      dsimp only [ρ]; ring
    have hgam1 : gv (k + 1) = 2 * lv (k + 1) - lv k := by
      have h := asyncPCPMStep_gamBroadcast_eq X f A b ρ (active k) (traj k)
      have hgam_mem : (traj (k + 1)).gamHat 0 =
          (traj (k + 1)).lam + ρ • (linearCoupling A (traj (k + 1)).x - b) := by
        dsimp only [traj]
        rw [asyncPCPMIter_succ, asyncPCPMStep_gamHat, ite_eq_left (Finset.mem_univ 0),
          ← asyncPCPMIter_succ]
      have hgam_eq2 : (traj (k + 1)).gamHat 0 = 2 • (traj (k + 1)).lam - (traj k).lam := by
        simpa only [traj, asyncPCPMIter_succ] using hgam_mem.trans h
      change ((traj (k + 1)).gamHat 0).ofLp 0 =
        2 * ((traj (k + 1)).lam).ofLp 0 - ((traj k).lam).ofLp 0
      rw [hgam_eq2, two_nsmul]
      have hid : ((traj (k + 1)).lam + (traj (k + 1)).lam - (traj k).lam).ofLp 0 =
          ((traj (k + 1)).lam).ofLp 0 + ((traj (k + 1)).lam).ofLp 0 -
            ((traj k).lam).ofLp 0 := rfl
      rw [hid]; ring
    exact ⟨hxv1, hlam1, hgam1⟩
  let u : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * xv k
  let v : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * lv k
  let w : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * gv k
  have hinit0 : xv 0 = 1 ∧ lv 0 = 0 ∧ gv 0 = 4 := by
    refine ⟨rfl, rfl, ?_⟩
    change (lam₀ + ρ • (linearCoupling A x₀ - b)).ofLp 0 = 4
    have hlin : (linearCoupling A x₀ - b).ofLp 0 = 100 := by
      rw [sub_zero, linearCoupling_def, Fin.sum_univ_one]
      simp [A, x₀]
    change lam₀.ofLp 0 + ρ * (linearCoupling A x₀ - b).ofLp 0 = 4
    rw [hlin]; norm_num [lam₀, ρ]
  have hrec_uv : ∀ k : ℕ, 1 ≤ k →
      u (k + 1) = 3 * u k + (4 / 5 : ℝ) * v k ∧
      v (k + 1) = 12 * u k + (11 / 5 : ℝ) * v k ∧
      w k = v k + 4 * u k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨hx1, hl1, hg1⟩ := hstep_eq 0
      obtain ⟨hx2, hl2, hg2⟩ := hstep_eq 1
      have hu1 : u 1 = 3 := by dsimp [u]; linarith [hinit0.1, hinit0.2.2, hx1]
      have hv1 : v 1 = 12 := by dsimp [v]; linarith [hinit0.2.1, hx1, hl1, hu1]
      have hw1 : w 1 = 24 := by dsimp [w]; linarith [hinit0.2.1, hx1, hl1, hg1]
      have hu2 : u 2 = 93 / 5 := by dsimp [u]; rw [pow_two]; norm_num; linarith [hx2, hu1, hw1]
      have hv2 : v 2 = 312 / 5 := by dsimp [v]; rw [pow_two]; norm_num; linarith [hl2, hv1, hu2]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    | succ k hk ih =>
      obtain ⟨_, _, hg_k⟩ := hstep_eq k
      obtain ⟨hx_s, hl_s, _⟩ := hstep_eq (k + 1)
      have hw_next : w (k + 1) = v (k + 1) + 4 * u (k + 1) := by
        have hv_rel : v (k + 1) = 4 * u (k + 1) - v k := by
          have hp : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ, mul_neg_one]
          have hlk := (hstep_eq k).2.1
          calc v (k + 1) = (-1 : ℝ) ^ (k + 1) * lv (k + 1) := rfl
            _ = (-1 : ℝ) ^ (k + 1) * (lv k + 4 * xv (k + 1)) := by rw [hlk]
            _ = 4 * ((-1 : ℝ) ^ (k + 1) * xv (k + 1)) - (-1 : ℝ) ^ k * lv k := by
                rw [hp]; ring
            _ = 4 * u (k + 1) - v k := rfl
        have hgk' : (-1 : ℝ) ^ (k + 1) * gv (k + 1) =
            2 * ((-1 : ℝ) ^ (k + 1) * lv (k + 1)) + (-1 : ℝ) ^ k * lv k := by
          have hp : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ, mul_neg_one]
          calc (-1 : ℝ) ^ (k + 1) * gv (k + 1)
              = (-1 : ℝ) ^ (k + 1) * (2 * lv (k + 1) - lv k) := by rw [hg_k]
            _ = 2 * ((-1 : ℝ) ^ (k + 1) * lv (k + 1)) - (-1 : ℝ) ^ (k + 1) * lv k := by ring
            _ = 2 * ((-1 : ℝ) ^ (k + 1) * lv (k + 1)) + (-1 : ℝ) ^ k * lv k := by rw [hp]; ring
        have hws : w (k + 1) = (-1 : ℝ) ^ (k + 1) * gv (k + 1) := rfl
        have hvs : v (k + 1) = (-1 : ℝ) ^ (k + 1) * lv (k + 1) := rfl
        have hvk : v k = (-1 : ℝ) ^ k * lv k := rfl
        linarith
      have hu_next : u (k + 2) = 3 * u (k + 1) + (4 / 5 : ℝ) * v (k + 1) := by
        have hp : (-1 : ℝ) ^ (k + 2) = -((-1 : ℝ) ^ (k + 1)) := by
          rw [pow_succ (-1 : ℝ) (k + 1), mul_neg_one]
        calc u (k + 2) = (-1 : ℝ) ^ (k + 2) * xv (k + 2) := rfl
          _ = -((-1 : ℝ) ^ (k + 1) * (1 / 5 * (xv (k + 1) - 4 * gv (k + 1)))) := by
              rw [hp, hx_s]; ring
          _ = -(1 / 5) * u (k + 1) + (4 / 5) * w (k + 1) := by
              have hus : u (k + 1) = (-1 : ℝ) ^ (k + 1) * xv (k + 1) := rfl
              have hws : w (k + 1) = (-1 : ℝ) ^ (k + 1) * gv (k + 1) := rfl
              rw [hus, hws]; ring
          _ = 3 * u (k + 1) + (4 / 5 : ℝ) * v (k + 1) := by rw [hw_next]; ring
      have hv_next : v (k + 2) = 12 * u (k + 1) + (11 / 5 : ℝ) * v (k + 1) := by
        have hp : (-1 : ℝ) ^ (k + 2) = -((-1 : ℝ) ^ (k + 1)) := by
          rw [pow_succ (-1 : ℝ) (k + 1), mul_neg_one]
        calc v (k + 2) = (-1 : ℝ) ^ (k + 2) * lv (k + 2) := rfl
          _ = -((-1 : ℝ) ^ (k + 1) * (lv (k + 1) + 4 * xv (k + 2))) := by
              rw [hp, hl_s]; ring
          _ = -v (k + 1) + 4 * u (k + 2) := by
              have hvs : v (k + 1) = (-1 : ℝ) ^ (k + 1) * lv (k + 1) := rfl
              have hu2 : u (k + 2) = (-1 : ℝ) ^ (k + 2) * xv (k + 2) := rfl
              rw [hvs, hu2, hp]; ring
          _ = 12 * u (k + 1) + (11 / 5 : ℝ) * v (k + 1) := by rw [hu_next]; ring
      exact ⟨hu_next, hv_next, hw_next⟩
  have huv_lb : ∀ k : ℕ, 1 ≤ k → (3 : ℝ) ^ k ≤ u k ∧ (3 : ℝ) ^ k ≤ v k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      obtain ⟨hx1, hl1, _⟩ := hstep_eq 0
      have hu1 : u 1 = 3 := by dsimp [u]; linarith [hinit0.1, hinit0.2.2, hx1]
      have hv1 : v 1 = 12 := by dsimp [v]; linarith [hinit0.2.1, hx1, hl1]
      rw [pow_one, hu1, hv1]; constructor <;> norm_num
    | succ k hk ih =>
      obtain ⟨hu_rec, hv_rec, _⟩ := hrec_uv k hk
      have h3p : (0 : ℝ) ≤ (3 : ℝ) ^ k := by positivity
      rw [pow_succ', hu_rec, hv_rec]
      constructor <;> linarith [ih.1, ih.2]
  intro C₁
  obtain ⟨K, hK1, hKC⟩ : ∃ K : ℕ, 1 ≤ K ∧ C₁ < 25 * (3 : ℝ) ^ K := by
    have hpow : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hpow.eventually_ge_atTop ((max C₁ 0) / 25 + 1))
    refine ⟨max 1 K₀, le_max_left _ _, ?_⟩
    have h := hK₀ (max 1 K₀) (le_max_right _ _)
    have hmax := le_max_left C₁ 0
    linarith
  have hK_pos : 0 < K := hK1
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have havg_eq := linearCoupling_asyncErgodicAvg_sub_b X f A b (by norm_num [ρ] : ρ ≠ 0)
    active s₀ hK_pos
  have hnorm_eq : ‖linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b‖ =
      25 * v K / (K : ℝ) := by
    have heq : linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b =
        (25 / (K : ℝ)) • (traj K).lam := by
      have hne : (K : ℝ) ≠ 0 := hK_real.ne'
      have hk1 : (K : ℝ)⁻¹ • (K : ℝ) •
          (linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b) =
          linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      have h2 := congrArg (fun z ↦ (K : ℝ)⁻¹ • z) havg_eq
      rw [hk1, smul_smul, sub_zero] at h2
      rw [h2]
      have hs0l : s₀.lam = 0 := rfl
      rw [hs0l, sub_zero, sub_zero]
      congr 1; dsimp [ρ]; field_simp [hne]
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hlam_norm : ‖(traj K).lam‖ = |lv K| := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rfl
    have hv_nn : 0 ≤ v K := (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ K).trans (huv_lb K hK1).2
    have habs_v : |lv K| = v K := by
      have h1 : |lv K| = |(-1 : ℝ) ^ K * lv K| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [h1]; exact abs_of_nonneg hv_nn
    rw [hlam_norm, habs_v]; ring
  refine ⟨K, hK_pos, ?_⟩
  rw [hnorm_eq]
  refine div_lt_div_of_pos_right ?_ hK_real
  nlinarith [(huv_lb K hK1).2]

/-! ### 2. Interval Matrix Arithmetic and Time-Varying Bounded Delay Counterexample -/

private structure IvMat3 where
  l00 : Int
  u00 : Int
  l01 : Int
  u01 : Int
  l02 : Int
  u02 : Int
  l10 : Int
  u10 : Int
  l11 : Int
  u11 : Int
  l12 : Int
  u12 : Int
  l20 : Int
  u20 : Int
  l21 : Int
  u21 : Int
  l22 : Int
  u22 : Int
  deriving DecidableEq

private def ivMin (a1 b1 a2 b2 : Int) : Int :=
  min (min (a1 * a2) (a1 * b2)) (min (b1 * a2) (b1 * b2))

private def ivMax (a1 b1 a2 b2 : Int) : Int :=
  max (max (a1 * a2) (a1 * b2)) (max (b1 * a2) (b1 * b2))

private def sc : Int := 100000000

private def fDiv (x : Int) : Int := x.ediv sc
private def cDiv (x : Int) : Int := -((-x).ediv sc)

private def ivMul (A B : IvMat3) : IvMat3 where
  l00 := fDiv (ivMin A.l00 A.u00 B.l00 B.u00 + ivMin A.l01 A.u01 B.l10 B.u10 +
    ivMin A.l02 A.u02 B.l20 B.u20)
  u00 := cDiv (ivMax A.l00 A.u00 B.l00 B.u00 + ivMax A.l01 A.u01 B.l10 B.u10 +
    ivMax A.l02 A.u02 B.l20 B.u20)
  l01 := fDiv (ivMin A.l00 A.u00 B.l01 B.u01 + ivMin A.l01 A.u01 B.l11 B.u11 +
    ivMin A.l02 A.u02 B.l21 B.u21)
  u01 := cDiv (ivMax A.l00 A.u00 B.l01 B.u01 + ivMax A.l01 A.u01 B.l11 B.u11 +
    ivMax A.l02 A.u02 B.l21 B.u21)
  l02 := fDiv (ivMin A.l00 A.u00 B.l02 B.u02 + ivMin A.l01 A.u01 B.l12 B.u12 +
    ivMin A.l02 A.u02 B.l22 B.u22)
  u02 := cDiv (ivMax A.l00 A.u00 B.l02 B.u02 + ivMax A.l01 A.u01 B.l12 B.u12 +
    ivMax A.l02 A.u02 B.l22 B.u22)
  l10 := fDiv (ivMin A.l10 A.u10 B.l00 B.u00 + ivMin A.l11 A.u11 B.l10 B.u10 +
    ivMin A.l12 A.u12 B.l20 B.u20)
  u10 := cDiv (ivMax A.l10 A.u10 B.l00 B.u00 + ivMax A.l11 A.u11 B.l10 B.u10 +
    ivMax A.l12 A.u12 B.l20 B.u20)
  l11 := fDiv (ivMin A.l10 A.u10 B.l01 B.u01 + ivMin A.l11 A.u11 B.l11 B.u11 +
    ivMin A.l12 A.u12 B.l21 B.u21)
  u11 := cDiv (ivMax A.l10 A.u10 B.l01 B.u01 + ivMax A.l11 A.u11 B.l11 B.u11 +
    ivMax A.l12 A.u12 B.l21 B.u21)
  l12 := fDiv (ivMin A.l10 A.u10 B.l02 B.u02 + ivMin A.l11 A.u11 B.l12 B.u12 +
    ivMin A.l12 A.u12 B.l22 B.u22)
  u12 := cDiv (ivMax A.l10 A.u10 B.l02 B.u02 + ivMax A.l11 A.u11 B.l12 B.u12 +
    ivMax A.l12 A.u12 B.l22 B.u22)
  l20 := fDiv (ivMin A.l20 A.u20 B.l00 B.u00 + ivMin A.l21 A.u21 B.l10 B.u10 +
    ivMin A.l22 A.u22 B.l20 B.u20)
  u20 := cDiv (ivMax A.l20 A.u20 B.l00 B.u00 + ivMax A.l21 A.u21 B.l10 B.u10 +
    ivMax A.l22 A.u22 B.l20 B.u20)
  l21 := fDiv (ivMin A.l20 A.u20 B.l01 B.u01 + ivMin A.l21 A.u21 B.l11 B.u11 +
    ivMin A.l22 A.u22 B.l21 B.u21)
  u21 := cDiv (ivMax A.l20 A.u20 B.l01 B.u01 + ivMax A.l21 A.u21 B.l11 B.u11 +
    ivMax A.l22 A.u22 B.l21 B.u21)
  l22 := fDiv (ivMin A.l20 A.u20 B.l02 B.u02 + ivMin A.l21 A.u21 B.l12 B.u12 +
    ivMin A.l22 A.u22 B.l22 B.u22)
  u22 := cDiv (ivMax A.l20 A.u20 B.l02 B.u02 + ivMax A.l21 A.u21 B.l12 B.u12 +
    ivMax A.l22 A.u22 B.l22 B.u22)

private def S1_0 : IvMat3 :=
  ⟨99987794, 99987795, 0, 0, -48823, -48822,
   97644, 97645, 100000000, 100000000, -48, -47,
   195288, 195289, 100000000, 100000000, -96, -95⟩
private def S1_1 : IvMat3 :=
  ⟨99975494, 99975497, -48823, -48822, -48817, -48815,
   195275, 195278, 99999952, 99999953, -96, -94,
   292907, 292910, 99999904, 99999905, -144, -142⟩
private theorem hS1_iv_0 : ivMul S1_0 S1_0 = S1_1 := by decide
private def S1_2 : IvMat3 :=
  ⟨99950755, 99950762, -146451, -146446, -48805, -48802,
   390501, 390508, 99999712, 99999717, -192, -189,
   488109, 488116, 99999568, 99999573, -239, -236⟩
private theorem hS1_iv_1 : ivMul S1_1 S1_1 = S1_2 := by decide
private def S1_3 : IvMat3 :=
  ⟨99900724, 99900739, -341635, -341621, -48781, -48777,
   780807, 780822, 99998660, 99998674, -383, -379,
   878366, 878381, 99998326, 99998340, -431, -427⟩
private theorem hS1_iv_2 : ivMul S1_2 S1_2 = S1_3 := by decide
private def S1_4 : IvMat3 :=
  ⟨99798450, 99798481, -731707, -731674, -48732, -48727,
   1560825, 1560856, 99994269, 99994302, -764, -759,
   1658284, 1658315, 99993554, 99993587, -812, -807⟩
private theorem hS1_iv_3 : ivMul S1_3 S1_3 = S1_4 := by decide
private def S1_5 : IvMat3 :=
  ⟨99585077, 99585140, -1510627, -1510555, -48628, -48622,
   3118402, 3118466, 99976353, 99976426, -1525, -1519,
   3215652, 3215716, 99974877, 99974950, -1573, -1566⟩
private theorem hS1_iv_4 : ivMul S1_4 S1_4 = S1_5 := by decide
private def S1_6 : IvMat3 :=
  ⟨99123203, 99123333, -3063247, -3063094, -48403, -48396,
   6223078, 6223211, 99904078, 99904234, -3042, -3034,
   6319877, 6320010, 99901085, 99901243, -3089, -3082⟩
private theorem hS1_iv_5 : ivMul S1_5 S1_5 = S1_6 := by decide
private def S1_7 : IvMat3 :=
  ⟨98060402, 98060675, -6145062, -6144740, -47885, -47876,
   12385430, 12385714, 99614576, 99614910, -6052, -6042,
   12481191, 12481475, 99608574, 99608909, -6098, -6089⟩
private theorem hS1_iv_6 : ivMul S1_6 S1_6 = S1_7 := by decide
private def S1_8 : IvMat3 :=
  ⟨95391337, 95391932, -12194985, -12194302, -46583, -46572,
   24482140, 24482779, 98463499, 98464233, -11960, -11947,
   24575295, 24575934, 98451590, 98452324, -12005, -11993⟩
private theorem hS1_iv_7 : ivMul S1_7 S1_7 = S1_8 := by decide
private def S1_9 : IvMat3 :=
  ⟨87997952, 87999336, -23686593, -23685095, -42974, -42961,
   47456873, 47458441, 93953160, 93954864, -23180, -23163,
   47542808, 47544376, 93930029, 93931733, -23222, -23205⟩
private theorem hS1_iv_8 : ivMul S1_8 S1_8 = S1_9 := by decide
private def S1_10 : IvMat3 :=
  ⟨66174676, 66178202, -43139118, -43135647, -32321, -32304,
   86337287, 86341615, 77008901, 77013203, -42169, -42144,
   86401911, 86406239, 76966774, 76971077, -42200, -42176⟩
private theorem hS1_iv_9 : ivMul S1_9 S1_9 = S1_10 := by decide
private def S1_11 : IvMat3 :=
  ⟨6515938, 6525486, -61796387, -61788025, -3197, -3172,
   123584379, 123597359, 22024239, 22035751, -60365, -60327,
   123590745, 123603726, 21963895, 21975407, -60368, -60330⟩
private theorem hS1_iv_10 : ivMul S1_10 S1_10 = S1_11 := by decide
private def S4_0 : IvMat3 :=
  ⟨99987794, 99987795, 0, 0, -48823, -48822,
   390577, 390578, 100000000, 100000000, -191, -190,
   195288, 195289, 100000000, 100000000, -96, -95⟩
private def S4_1 : IvMat3 :=
  ⟨99975494, 99975497, -48823, -48822, -48817, -48815,
   781105, 781108, 99999809, 99999810, -382, -380,
   585840, 585843, 99999904, 99999905, -287, -285⟩
private theorem hS4_iv_0 : ivMul S4_0 S4_0 = S4_1 := by decide
private def S4_2 : IvMat3 :=
  ⟨99950326, 99950333, -146451, -146446, -48805, -48802,
   1562014, 1562021, 99998854, 99998859, -764, -761,
   1366799, 1366806, 99999139, 99999144, -668, -665⟩
private theorem hS4_iv_1 : ivMul S4_1 S4_1 = S4_2 := by decide
private def S4_3 : IvMat3 :=
  ⟨99897722, 99897737, -341633, -341619, -48780, -48776,
   3123223, 3123238, 99994656, 99994670, -1527, -1523,
   2928111, 2928126, 99995323, 99995337, -1432, -1428⟩
private theorem hS4_iv_2 : ivMul S4_2 S4_2 = S4_3 := by decide
private def S4_4 : IvMat3 :=
  ⟨99783450, 99783481, -731677, -731644, -48725, -48720,
   6243040, 6243072, 99977115, 99977148, -3051, -3046,
   6048151, 6048183, 99978543, 99978577, -2956, -2951⟩
private theorem hS4_iv_3 : ivMul S4_3 S4_3 = S4_4 := by decide
private def S4_5 : IvMat3 :=
  ⟨99518742, 99518808, -1510318, -1510245, -48596, -48590,
   12470947, 12471016, 99905505, 99905580, -6093, -6086,
   12276575, 12276644, 99908454, 99908529, -5998, -5991⟩
private theorem hS4_iv_4 : ivMul S4_4 S4_4 = S4_5 := by decide
private def S4_6 : IvMat3 :=
  ⟨98845482, 98845625, -3060494, -3060340, -48268, -48261,
   24869344, 24869501, 99616659, 99616827, -12148, -12139,
   24676286, 24676443, 99622636, 99622804, -12054, -12045⟩
private theorem hS4_iv_5 : ivMul S4_5 S4_5 = S4_6 := by decide
private def S4_7 : IvMat3 :=
  ⟨96931252, 96931581, -6122018, -6121695, -47334, -47326,
   49353234, 49353627, 98461555, 98461943, -24105, -24093,
   49163915, 49164307, 98473512, 98473899, -24012, -24000⟩
private theorem hS4_iv_6 : ivMul S4_6 S4_6 = S4_7 := by decide
private def S4_8 : IvMat3 :=
  ⟨90911966, 90912793, -12008639, -12007955, -44396, -44386,
   96420818, 96421946, 93901603, 93902563, -47090, -47073,
   96243255, 96244382, 93925057, 93926016, -47003, -46986⟩
private theorem hS4_iv_7 : ivMul S4_7 S4_7 = S4_8 := by decide
private def S4_9 : IvMat3 :=
  ⟨71028163, 71030473, -22235509, -22234019, -34689, -34676,
   178153433, 178157259, 76551917, 76554532, -87005, -86977,
   178014705, 178018528, 76595345, 76597958, -86937, -86909⟩
private theorem hS4_iv_8 : ivMul S4_8 S4_8 = S4_9 := by decide
private def S4_10 : IvMat3 :=
  ⟨10774073, 10780885, -32842849, -32839543, -5272, -5253,
   262764093, 262778568, 18921142, 18928676, -128332, -128283,
   262743047, 262757515, 18985287, 18992817, -128322, -128273⟩
private theorem hS4_iv_9 : ivMul S4_9 S4_9 = S4_10 := by decide
private def M_iv : IvMat3 :=
  ⟨-39897379, -39887532, -13900525, -13890900, 19469, 19488,
   40346498, 40384377, -158248625, -158213843, -19750, -19671,
   40424412, 40462292, -158221486, -158186703, -19788, -19709⟩
private theorem hM_iv_eq : ivMul S4_10 S1_11 = M_iv := by decide

private def IvInMat3 (iv : IvMat3) (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ((iv.l00 : ℝ) / (sc : ℝ) ≤ M 0 0 ∧ M 0 0 ≤ (iv.u00 : ℝ) / (sc : ℝ)) ∧
  ((iv.l01 : ℝ) / (sc : ℝ) ≤ M 0 1 ∧ M 0 1 ≤ (iv.u01 : ℝ) / (sc : ℝ)) ∧
  ((iv.l02 : ℝ) / (sc : ℝ) ≤ M 0 2 ∧ M 0 2 ≤ (iv.u02 : ℝ) / (sc : ℝ)) ∧
  ((iv.l10 : ℝ) / (sc : ℝ) ≤ M 1 0 ∧ M 1 0 ≤ (iv.u10 : ℝ) / (sc : ℝ)) ∧
  ((iv.l11 : ℝ) / (sc : ℝ) ≤ M 1 1 ∧ M 1 1 ≤ (iv.u11 : ℝ) / (sc : ℝ)) ∧
  ((iv.l12 : ℝ) / (sc : ℝ) ≤ M 1 2 ∧ M 1 2 ≤ (iv.u12 : ℝ) / (sc : ℝ)) ∧
  ((iv.l20 : ℝ) / (sc : ℝ) ≤ M 2 0 ∧ M 2 0 ≤ (iv.u20 : ℝ) / (sc : ℝ)) ∧
  ((iv.l21 : ℝ) / (sc : ℝ) ≤ M 2 1 ∧ M 2 1 ≤ (iv.u21 : ℝ) / (sc : ℝ)) ∧
  ((iv.l22 : ℝ) / (sc : ℝ) ≤ M 2 2 ∧ M 2 2 ≤ (iv.u22 : ℝ) / (sc : ℝ))

private lemma ivProd_bounds {a b c d : ℤ} {x y : ℝ}
    (hx : (a : ℝ) / (sc : ℝ) ≤ x ∧ x ≤ (b : ℝ) / (sc : ℝ))
    (hy : (c : ℝ) / (sc : ℝ) ≤ y ∧ y ≤ (d : ℝ) / (sc : ℝ)) :
    (ivMin a b c d : ℝ) / (sc : ℝ) ^ 2 ≤ x * y ∧ x * y ≤ (ivMax a b c d : ℝ) / (sc : ℝ) ^ 2 := by
  have hsc : (0 : ℝ) < (sc : ℝ) := by norm_num [sc]
  have hsc2 : (0 : ℝ) < (sc : ℝ) ^ 2 := by positivity
  have hx' : (a : ℝ) ≤ x * (sc : ℝ) ∧ x * (sc : ℝ) ≤ (b : ℝ) :=
    ⟨(div_le_iff₀ hsc).mp hx.1, (le_div_iff₀ hsc).mp hx.2⟩
  have hy' : (c : ℝ) ≤ y * (sc : ℝ) ∧ y * (sc : ℝ) ≤ (d : ℝ) :=
    ⟨(div_le_iff₀ hsc).mp hy.1, (le_div_iff₀ hsc).mp hy.2⟩
  have hmin : (ivMin a b c d : ℝ) ≤ (x * (sc : ℝ)) * (y * (sc : ℝ)) := by
    have hxy_min : min ((a : ℝ) * (y * (sc : ℝ))) ((b : ℝ) * (y * (sc : ℝ))) ≤
        (x * (sc : ℝ)) * (y * (sc : ℝ)) := by
      by_cases hy0 : 0 ≤ y * (sc : ℝ)
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hx'.1 hy0)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hx'.2 (le_of_not_ge hy0))
    have ha_min : min ((a : ℝ) * c) ((a : ℝ) * d) ≤ (a : ℝ) * (y * (sc : ℝ)) := by
      by_cases ha0 : (0 : ℝ) ≤ a
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy'.1 ha0)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy'.2 (le_of_not_ge ha0))
    have hb_min : min ((b : ℝ) * c) ((b : ℝ) * d) ≤ (b : ℝ) * (y * (sc : ℝ)) := by
      by_cases hb0 : (0 : ℝ) ≤ b
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy'.1 hb0)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy'.2 (le_of_not_ge hb0))
    dsimp only [ivMin]
    push_cast
    exact (min_le_min ha_min hb_min).trans hxy_min
  have hmax : (x * (sc : ℝ)) * (y * (sc : ℝ)) ≤ (ivMax a b c d : ℝ) := by
    have hxy_max : (x * (sc : ℝ)) * (y * (sc : ℝ)) ≤
        max ((a : ℝ) * (y * (sc : ℝ))) ((b : ℝ) * (y * (sc : ℝ))) := by
      by_cases hy0 : 0 ≤ y * (sc : ℝ)
      · exact (mul_le_mul_of_nonneg_right hx'.2 hy0).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hx'.1 (le_of_not_ge hy0)).trans (le_max_left _ _)
    have ha_max : (a : ℝ) * (y * (sc : ℝ)) ≤ max ((a : ℝ) * c) ((a : ℝ) * d) := by
      by_cases ha0 : (0 : ℝ) ≤ a
      · exact (mul_le_mul_of_nonneg_left hy'.2 ha0).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left hy'.1 (le_of_not_ge ha0)).trans (le_max_left _ _)
    have hb_max : (b : ℝ) * (y * (sc : ℝ)) ≤ max ((b : ℝ) * c) ((b : ℝ) * d) := by
      by_cases hb0 : (0 : ℝ) ≤ b
      · exact (mul_le_mul_of_nonneg_left hy'.2 hb0).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_left hy'.1 (le_of_not_ge hb0)).trans (le_max_left _ _)
    dsimp only [ivMax]
    push_cast
    exact hxy_max.trans (max_le_max ha_max hb_max)
  constructor
  · rw [div_le_iff₀ hsc2]; linarith
  · rw [le_div_iff₀ hsc2]; linarith

private lemma fDiv_le_real (z : ℤ) : ((fDiv z : ℝ) / (sc : ℝ)) ≤ (z : ℝ) / (sc : ℝ) ^ 2 := by
  have hsc_pos : (0 : ℤ) < sc := by norm_num [sc]
  have hsc_r : (0 : ℝ) < (sc : ℝ) := by norm_num [sc]
  have hmul : fDiv z * sc ≤ z := by
    change (z / sc) * sc ≤ z
    have hdiv := Int.mul_ediv_add_emod z sc
    have hmod := Int.emod_nonneg z hsc_pos.ne'
    linarith [mul_comm sc (z / sc)]
  have hmul_r : (fDiv z : ℝ) * (sc : ℝ) ≤ (z : ℝ) := by exact_mod_cast hmul
  rw [div_le_div_iff₀ hsc_r (by positivity)]
  nlinarith

private lemma real_le_cDiv (z : ℤ) : (z : ℝ) / (sc : ℝ) ^ 2 ≤ (cDiv z : ℝ) / (sc : ℝ) := by
  have hsc_pos : (0 : ℤ) < sc := by norm_num [sc]
  have hsc_r : (0 : ℝ) < (sc : ℝ) := by norm_num [sc]
  have hmul : z ≤ cDiv z * sc := by
    change z ≤ -((-z) / sc) * sc
    have hdiv := Int.mul_ediv_add_emod (-z) sc
    have hmod := Int.emod_nonneg (-z) hsc_pos.ne'
    linarith [mul_comm sc ((-z) / sc)]
  have hmul_r : (z : ℝ) ≤ (cDiv z : ℝ) * (sc : ℝ) := by exact_mod_cast hmul
  rw [div_le_div_iff₀ (by positivity) hsc_r]
  nlinarith

private lemma ivDot_bounds {a0 b0 a1 b1 a2 b2 c0 d0 c1 d1 c2 d2 : ℤ}
    {x0 x1 x2 y0 y1 y2 : ℝ}
    (hx0 : (a0 : ℝ) / (sc : ℝ) ≤ x0 ∧ x0 ≤ (b0 : ℝ) / (sc : ℝ))
    (hx1 : (a1 : ℝ) / (sc : ℝ) ≤ x1 ∧ x1 ≤ (b1 : ℝ) / (sc : ℝ))
    (hx2 : (a2 : ℝ) / (sc : ℝ) ≤ x2 ∧ x2 ≤ (b2 : ℝ) / (sc : ℝ))
    (hy0 : (c0 : ℝ) / (sc : ℝ) ≤ y0 ∧ y0 ≤ (d0 : ℝ) / (sc : ℝ))
    (hy1 : (c1 : ℝ) / (sc : ℝ) ≤ y1 ∧ y1 ≤ (d1 : ℝ) / (sc : ℝ))
    (hy2 : (c2 : ℝ) / (sc : ℝ) ≤ y2 ∧ y2 ≤ (d2 : ℝ) / (sc : ℝ)) :
    (fDiv (ivMin a0 b0 c0 d0 + ivMin a1 b1 c1 d1 + ivMin a2 b2 c2 d2) : ℝ) / (sc : ℝ) ≤
      x0 * y0 + x1 * y1 + x2 * y2 ∧
    x0 * y0 + x1 * y1 + x2 * y2 ≤
      (cDiv (ivMax a0 b0 c0 d0 + ivMax a1 b1 c1 d1 + ivMax a2 b2 c2 d2) : ℝ) / (sc : ℝ) := by
  obtain ⟨hl0, hu0⟩ := ivProd_bounds hx0 hy0
  obtain ⟨hl1, hu1⟩ := ivProd_bounds hx1 hy1
  obtain ⟨hl2, hu2⟩ := ivProd_bounds hx2 hy2
  have hlo := fDiv_le_real (ivMin a0 b0 c0 d0 + ivMin a1 b1 c1 d1 + ivMin a2 b2 c2 d2)
  have hhi := real_le_cDiv (ivMax a0 b0 c0 d0 + ivMax a1 b1 c1 d1 + ivMax a2 b2 c2 d2)
  push_cast at hlo hhi
  constructor
  · calc _ ≤ ((ivMin a0 b0 c0 d0 : ℝ) + ivMin a1 b1 c1 d1 + ivMin a2 b2 c2 d2) / (sc : ℝ) ^ 2 :=
          hlo
      _ = (ivMin a0 b0 c0 d0 : ℝ) / (sc : ℝ) ^ 2 + (ivMin a1 b1 c1 d1 : ℝ) / (sc : ℝ) ^ 2 +
            (ivMin a2 b2 c2 d2 : ℝ) / (sc : ℝ) ^ 2 := by ring
      _ ≤ x0 * y0 + x1 * y1 + x2 * y2 := by linarith
  · calc x0 * y0 + x1 * y1 + x2 * y2 ≤
          (ivMax a0 b0 c0 d0 : ℝ) / (sc : ℝ) ^ 2 + (ivMax a1 b1 c1 d1 : ℝ) / (sc : ℝ) ^ 2 +
            (ivMax a2 b2 c2 d2 : ℝ) / (sc : ℝ) ^ 2 := by linarith
      _ = ((ivMax a0 b0 c0 d0 : ℝ) + ivMax a1 b1 c1 d1 + ivMax a2 b2 c2 d2) / (sc : ℝ) ^ 2 := by
          ring
      _ ≤ _ := hhi

private lemma ivInMat3_mul {ivA ivB : IvMat3} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : IvInMat3 ivA A) (hB : IvInMat3 ivB B) :
    IvInMat3 (ivMul ivA ivB) (A * B) := by
  rcases hA with ⟨a00, a01, a02, a10, a11, a12, a20, a21, a22⟩
  rcases hB with ⟨b00, b01, b02, b10, b11, b12, b20, b21, b22⟩
  have hmul : ∀ i j : Fin 3, (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j :=
    fun i j ↦ by simp [Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul 0 0]; exact ivDot_bounds a00 a01 a02 b00 b10 b20
  · rw [hmul 0 1]; exact ivDot_bounds a00 a01 a02 b01 b11 b21
  · rw [hmul 0 2]; exact ivDot_bounds a00 a01 a02 b02 b12 b22
  · rw [hmul 1 0]; exact ivDot_bounds a10 a11 a12 b00 b10 b20
  · rw [hmul 1 1]; exact ivDot_bounds a10 a11 a12 b01 b11 b21
  · rw [hmul 1 2]; exact ivDot_bounds a10 a11 a12 b02 b12 b22
  · rw [hmul 2 0]; exact ivDot_bounds a20 a21 a22 b00 b10 b20
  · rw [hmul 2 1]; exact ivDot_bounds a20 a21 a22 b01 b11 b21
  · rw [hmul 2 2]; exact ivDot_bounds a20 a21 a22 b02 b12 b22

private lemma ivInMat3_pow_double {k : ℕ} {iv : IvMat3} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IvInMat3 iv (A ^ k)) : IvInMat3 (ivMul iv iv) (A ^ (2 * k)) := by
  rw [two_mul, pow_add]
  exact ivInMat3_mul h h

private lemma ivInMat3_sq {iv : IvMat3} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (h : IvInMat3 iv A) : IvInMat3 (ivMul iv iv) (A ^ 2) := by
  rw [pow_two]
  exact ivInMat3_mul h h

private lemma ivInMat3_M_iv_bounds {M : Matrix (Fin 3) (Fin 3) ℝ} (hm : IvInMat3 M_iv M) :
    ((-0.399 : ℝ) ≤ M 0 0 ∧ M 0 0 ≤ -0.398) ∧
    ((-0.1391 : ℝ) ≤ M 0 1 ∧ M 0 1 ≤ -0.1389) ∧
    ((0.00019 : ℝ) ≤ M 0 2 ∧ M 0 2 ≤ 0.00020) ∧
    ((0.4034 : ℝ) ≤ M 1 0 ∧ M 1 0 ≤ 0.4039) ∧
    ((-1.5825 : ℝ) ≤ M 1 1 ∧ M 1 1 ≤ -1.5821) ∧
    ((-0.00020 : ℝ) ≤ M 1 2 ∧ M 1 2 ≤ -0.00019) ∧
    ((0.4042 : ℝ) ≤ M 2 0 ∧ M 2 0 ≤ 0.4047) ∧
    ((-1.5823 : ℝ) ≤ M 2 1 ∧ M 2 1 ≤ -1.5818) ∧
    ((-0.00020 : ℝ) ≤ M 2 2 ∧ M 2 2 ≤ -0.00019) ∧
    ((0.0003 : ℝ) ≤ M 2 0 - M 1 0 ∧ M 2 0 - M 1 0 ≤ 0.0012) ∧
    ((-0.0002 : ℝ) ≤ M 2 1 - M 1 1 ∧ M 2 1 - M 1 1 ≤ 0.0007) ∧
    ((-0.0001 : ℝ) ≤ M 2 2 - M 1 2 ∧ M 2 2 - M 1 2 ≤ 0.0001) := by
  rcases hm with ⟨⟨m00l, m00u⟩, ⟨m01l, m01u⟩, ⟨m02l, m02u⟩, ⟨m10l, m10u⟩, ⟨m11l, m11u⟩,
    ⟨m12l, m12u⟩, ⟨m20l, m20u⟩, ⟨m21l, m21u⟩, ⟨m22l, m22u⟩⟩
  change (((-39897379 : ℤ) : ℝ) / (100000000 : ℝ)) ≤ M 0 0 at m00l
  change M 0 0 ≤ (((-39887532 : ℤ) : ℝ) / (100000000 : ℝ)) at m00u
  change (((-13900525 : ℤ) : ℝ) / (100000000 : ℝ)) ≤ M 0 1 at m01l
  change M 0 1 ≤ (((-13890900 : ℤ) : ℝ) / (100000000 : ℝ)) at m01u
  change (((19469 : ℤ) : ℝ) / (100000000 : ℝ)) ≤ M 0 2 at m02l
  change M 0 2 ≤ (((19488 : ℤ) : ℝ) / (100000000 : ℝ)) at m02u
  change (((40346498 : ℤ) : ℝ) / (100000000 : ℝ)) ≤ M 1 0 at m10l
  change M 1 0 ≤ (((40384377 : ℤ) : ℝ) / (100000000 : ℝ)) at m10u
  change (((-158248625 : ℤ) : ℝ) / (100000000 : ℝ)) ≤ M 1 1 at m11l
  change M 1 1 ≤ (((-158213843 : ℤ) : ℝ) / (100000000 : ℝ)) at m11u
  change (((-19750 : ℤ) : ℝ) / (100000000 : ℝ)) ≤ M 1 2 at m12l
  change M 1 2 ≤ (((-19671 : ℤ) : ℝ) / (100000000 : ℝ)) at m12u
  change (((40424412 : ℤ) : ℝ) / (100000000 : ℝ)) ≤ M 2 0 at m20l
  change M 2 0 ≤ (((40462292 : ℤ) : ℝ) / (100000000 : ℝ)) at m20u
  change (((-158221486 : ℤ) : ℝ) / (100000000 : ℝ)) ≤ M 2 1 at m21l
  change M 2 1 ≤ (((-158186703 : ℤ) : ℝ) / (100000000 : ℝ)) at m21u
  change (((-19788 : ℤ) : ℝ) / (100000000 : ℝ)) ≤ M 2 2 at m22l
  change M 2 2 ≤ (((-19709 : ℤ) : ℝ) / (100000000 : ℝ)) at m22u
  have e00 : (-0.399 : ℝ) ≤ M 0 0 ∧ M 0 0 ≤ -0.398 :=
    ⟨le_trans (by norm_num) m00l, le_trans m00u (by norm_num)⟩
  have e01 : (-0.1391 : ℝ) ≤ M 0 1 ∧ M 0 1 ≤ -0.1389 :=
    ⟨le_trans (by norm_num) m01l, le_trans m01u (by norm_num)⟩
  have e02 : (0.00019 : ℝ) ≤ M 0 2 ∧ M 0 2 ≤ 0.00020 :=
    ⟨le_trans (by norm_num) m02l, le_trans m02u (by norm_num)⟩
  have e10 : (0.4034 : ℝ) ≤ M 1 0 ∧ M 1 0 ≤ 0.4039 :=
    ⟨le_trans (by norm_num) m10l, le_trans m10u (by norm_num)⟩
  have e11 : (-1.5825 : ℝ) ≤ M 1 1 ∧ M 1 1 ≤ -1.5821 :=
    ⟨le_trans (by norm_num) m11l, le_trans m11u (by norm_num)⟩
  have e12 : (-0.00020 : ℝ) ≤ M 1 2 ∧ M 1 2 ≤ -0.00019 :=
    ⟨le_trans (by norm_num) m12l, le_trans m12u (by norm_num)⟩
  have e20 : (0.4042 : ℝ) ≤ M 2 0 ∧ M 2 0 ≤ 0.4047 :=
    ⟨le_trans (by norm_num) m20l, le_trans m20u (by norm_num)⟩
  have e21 : (-1.5823 : ℝ) ≤ M 2 1 ∧ M 2 1 ≤ -1.5818 :=
    ⟨le_trans (by norm_num) m21l, le_trans m21u (by norm_num)⟩
  have e22 : (-0.00020 : ℝ) ≤ M 2 2 ∧ M 2 2 ≤ -0.00019 :=
    ⟨le_trans (by norm_num) m22l, le_trans m22u (by norm_num)⟩
  have d20 : (0.0003 : ℝ) ≤ M 2 0 - M 1 0 ∧ M 2 0 - M 1 0 ≤ 0.0012 :=
    ⟨by linarith [e20.1, e10.2], by linarith [e20.2, e10.1]⟩
  have d21 : (-0.0002 : ℝ) ≤ M 2 1 - M 1 1 ∧ M 2 1 - M 1 1 ≤ 0.0007 :=
    ⟨by linarith [e21.1, e11.2], by linarith [e21.2, e11.1]⟩
  have d22 : (-0.0001 : ℝ) ≤ M 2 2 - M 1 2 ∧ M 2 2 - M 1 2 ≤ 0.0001 :=
    ⟨by linarith [e22.1, e12.2], by linarith [e22.2, e12.1]⟩
  exact ⟨e00, e01, e02, e10, e11, e12, e20, e21, e22, d20, d21, d22⟩

private lemma mul_bounds_nonneg {a b u x : ℝ}
    (ha : a ≤ u) (hb : u ≤ b) (hx : 0 ≤ x) : a * x ≤ u * x ∧ u * x ≤ b * x :=
  ⟨mul_le_mul_of_nonneg_right ha hx, mul_le_mul_of_nonneg_right hb hx⟩

private lemma cone_cycle_step_aux {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hm : IvInMat3 M_iv M)
    {xt lt gt x1 l1 g1 : ℝ}
    (hx1 : x1 = M 0 0 * xt + M 0 1 * lt + M 0 2 * gt)
    (hl1 : l1 = M 1 0 * xt + M 1 1 * lt + M 1 2 * gt)
    (hg1 : g1 = M 2 0 * xt + M 2 1 * lt + M 2 2 * gt)
    (hlt_nn : 0 ≤ lt) (hxt_bd : |xt| ≤ (1 / 4 : ℝ) * lt)
    (hgt_bd : |gt - lt| ≤ (1 / 100 : ℝ) * lt) :
    (5 / 4 : ℝ) * lt ≤ -l1 ∧ |-x1| ≤ (1 / 4 : ℝ) * (-l1) ∧
      |-g1 - (-l1)| ≤ (1 / 100 : ℝ) * (-l1) := by
  obtain ⟨⟨m00l, m00u⟩, ⟨m01l, m01u⟩, ⟨m02l, m02u⟩, ⟨m10l, m10u⟩, ⟨m11l, m11u⟩,
    ⟨m12l, m12u⟩, _, _, _, ⟨d0l, d0u⟩, ⟨d1l, d1u⟩, ⟨d2l, d2u⟩⟩ := ivInMat3_M_iv_bounds hm
  have hgt_range : lt - (1 / 100 : ℝ) * lt ≤ gt ∧ gt ≤ lt + (1 / 100 : ℝ) * lt := by
    have h := abs_le.mp hgt_bd; constructor <;> linarith
  have hgt_nn : 0 ≤ gt := by linarith
  have h_mul_abs_le : ∀ {a u b : ℝ}, |a| ≤ u → |xt| ≤ b → -(u * b) ≤ a * xt ∧ a * xt ≤ u * b := by
    intro a u b ha hb
    rw [← abs_le, abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) (le_trans (abs_nonneg _) ha)
  have h_m10 : -(0.102 : ℝ) * lt ≤ M 1 0 * xt ∧ M 1 0 * xt ≤ (0.102 : ℝ) * lt := by
    have h1 : |M 1 0| ≤ 0.408 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := h_mul_abs_le h1 hxt_bd
    constructor <;> linarith
  have h_m11 := mul_bounds_nonneg m11l m11u hlt_nn
  have h_m12 : (-0.001 : ℝ) * lt ≤ M 1 2 * gt ∧ M 1 2 * gt ≤ (0 : ℝ) := by
    have hm12_lo : (-0.00020 : ℝ) ≤ M 1 2 := m12l
    have hm12_hi : M 1 2 ≤ (0 : ℝ) := by linarith
    have h1 := mul_bounds_nonneg hm12_lo hm12_hi hgt_nn
    have h2 : (-0.00020 : ℝ) * (lt + (1 / 100 : ℝ) * lt) ≤ (-0.00020 : ℝ) * gt := by
      have hm := mul_le_mul_of_nonpos_left hgt_range.2 (by norm_num : (-0.00020 : ℝ) ≤ 0)
      linarith
    constructor <;> linarith
  have h_l_lb : (1.37 : ℝ) * lt ≤ -l1 := by rw [hl1]; linarith
  have h_m00 : -(0.101 : ℝ) * lt ≤ M 0 0 * xt ∧ M 0 0 * xt ≤ (0.101 : ℝ) * lt := by
    have h1 : |M 0 0| ≤ 0.404 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := h_mul_abs_le h1 hxt_bd
    constructor <;> linarith
  have h_m01 := mul_bounds_nonneg m01l m01u hlt_nn
  have h_m02 : (0 : ℝ) ≤ M 0 2 * gt ∧ M 0 2 * gt ≤ (0.001 : ℝ) * lt := by
    have hm02_lo : (0 : ℝ) ≤ M 0 2 := by linarith
    have h1 := mul_bounds_nonneg hm02_lo m02u hgt_nn
    have h2 : (0.00020 : ℝ) * gt ≤ (0.00020 : ℝ) * (lt + (1 / 100 : ℝ) * lt) :=
      mul_le_mul_of_nonneg_left hgt_range.2 (by norm_num)
    constructor <;> linarith
  have h_x_abs : |-x1| ≤ (0.242 : ℝ) * lt := by
    rw [hx1, abs_le]; constructor <;> linarith
  have h_d0 : -(0.0005 : ℝ) * lt ≤ (M 2 0 - M 1 0) * xt ∧
      (M 2 0 - M 1 0) * xt ≤ (0.0005 : ℝ) * lt := by
    have h1 : |M 2 0 - M 1 0| ≤ 0.002 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 := h_mul_abs_le h1 hxt_bd
    constructor <;> linarith
  have h_d1 := mul_bounds_nonneg d1l d1u hlt_nn
  have h_d2 : -(0.0005 : ℝ) * lt ≤ (M 2 2 - M 1 2) * gt ∧
      (M 2 2 - M 1 2) * gt ≤ (0.0005 : ℝ) * lt := by
    have h1 : |M 2 2 - M 1 2| ≤ 0.0001 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : -(0.0001 * gt) ≤ (M 2 2 - M 1 2) * gt ∧
        (M 2 2 - M 1 2) * gt ≤ 0.0001 * gt := by
      rw [← abs_le, abs_mul, abs_of_nonneg hgt_nn]
      exact mul_le_mul_of_nonneg_right h1 hgt_nn
    have h3 : (0.0001 : ℝ) * gt ≤ (0.0001 : ℝ) * (lt + (1 / 100 : ℝ) * lt) :=
      mul_le_mul_of_nonneg_left hgt_range.2 (by norm_num)
    constructor <;> linarith
  have h_gl_abs : |-g1 - (-l1)| ≤ (0.002 : ℝ) * lt := by
    have hdiff : -g1 - (-l1) = -((M 2 0 - M 1 0) * xt +
        (M 2 1 - M 1 1) * lt + (M 2 2 - M 1 2) * gt) := by
      rw [hg1, hl1]; ring
    rw [hdiff, abs_le]; constructor <;> linarith
  refine ⟨by linarith, h_x_abs.trans (by linarith), h_gl_abs.trans (by linarith)⟩

private lemma cone_cycle_base2_aux {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hm : IvInMat3 M_iv M) {x1 l1 g1 x2 l2 g2 : ℝ}
    (hx1 : x1 = M 0 0 * 1 + M 0 1 * 0 + M 0 2 * (1 / 1024))
    (hl1 : l1 = M 1 0 * 1 + M 1 1 * 0 + M 1 2 * (1 / 1024))
    (hg1 : g1 = M 2 0 * 1 + M 2 1 * 0 + M 2 2 * (1 / 1024))
    (hx2 : x2 = M 0 0 * x1 + M 0 1 * l1 + M 0 2 * g1)
    (hl2 : l2 = M 1 0 * x1 + M 1 1 * l1 + M 1 2 * g1)
    (hg2 : g2 = M 2 0 * x1 + M 2 1 * l1 + M 2 2 * g1) :
    (1 / 2 : ℝ) ≤ (-1 : ℝ) ^ 3 * l2 ∧
      |(-1 : ℝ) ^ 3 * x2| ≤ (1 / 4 : ℝ) * ((-1 : ℝ) ^ 3 * l2) ∧
      |(-1 : ℝ) ^ 3 * g2 - (-1 : ℝ) ^ 3 * l2| ≤ (1 / 100 : ℝ) * ((-1 : ℝ) ^ 3 * l2) := by
  obtain ⟨⟨m00l, m00u⟩, ⟨m01l, m01u⟩, ⟨m02l, m02u⟩, ⟨m10l, m10u⟩, ⟨m11l, m11u⟩,
    ⟨m12l, m12u⟩, ⟨m20l, m20u⟩, ⟨m21l, m21u⟩, ⟨m22l, m22u⟩, ⟨d0l, d0u⟩, ⟨d1l, d1u⟩,
    ⟨d2l, d2u⟩⟩ := ivInMat3_M_iv_bounds hm
  have hx1_bd : (-0.399 : ℝ) ≤ x1 ∧ x1 ≤ (-0.397 : ℝ) := by
    rw [hx1]; constructor <;> linarith [m00l, m00u, m02l, m02u]
  have hl1_bd : (0.403 : ℝ) ≤ l1 ∧ l1 ≤ (0.404 : ℝ) := by
    rw [hl1]; constructor <;> linarith [m10l, m10u, m12l, m12u]
  have hg1_bd : (0.404 : ℝ) ≤ g1 ∧ g1 ≤ (0.405 : ℝ) := by
    rw [hg1]; constructor <;> linarith [m20l, m20u, m22l, m22u]
  have hmul_neg_pos : ∀ {a b c d x y : ℝ},
      a ≤ x → x ≤ b → c ≤ y → y ≤ d → a ≤ 0 → b ≤ 0 → 0 ≤ c → 0 ≤ d →
      a * d ≤ x * y ∧ x * y ≤ b * c := by
    intro a b c d x y hax hxb hcy hyd ha0 hb0 hc0 hd0
    have hy0 : 0 ≤ y := hc0.trans hcy
    constructor
    · calc a * d ≤ a * y := mul_le_mul_of_nonpos_left hyd ha0
        _ ≤ x * y := mul_le_mul_of_nonneg_right hax hy0
    · calc x * y ≤ b * y := mul_le_mul_of_nonneg_right hxb hy0
        _ ≤ b * c := mul_le_mul_of_nonpos_left hcy hb0
  have hmul_pos_neg : ∀ {a b c d x y : ℝ},
      a ≤ x → x ≤ b → c ≤ y → y ≤ d → 0 ≤ a → 0 ≤ b → c ≤ 0 → d ≤ 0 →
      b * c ≤ x * y ∧ x * y ≤ a * d := by
    intro a b c d x y hax hxb hcy hyd ha0 hb0 hc0 hd0
    have hx0 : 0 ≤ x := ha0.trans hax
    constructor
    · calc b * c ≤ x * c := mul_le_mul_of_nonpos_right hxb hc0
        _ ≤ x * y := mul_le_mul_of_nonneg_left hcy hx0
    · calc x * y ≤ x * d := mul_le_mul_of_nonneg_left hyd hx0
        _ ≤ a * d := mul_le_mul_of_nonpos_right hax hd0
  have hmul_neg_neg : ∀ {a b c d x y : ℝ},
      a ≤ x → x ≤ b → c ≤ y → y ≤ d → a ≤ 0 → b ≤ 0 → c ≤ 0 → d ≤ 0 →
      b * d ≤ x * y ∧ x * y ≤ a * c := by
    intro a b c d x y hax hxb hcy hyd ha0 hb0 hc0 hd0
    have hx0 : x ≤ 0 := hxb.trans hb0
    have hy0 : y ≤ 0 := hyd.trans hd0
    constructor
    · calc b * d ≤ x * d := mul_le_mul_of_nonpos_right hxb hd0
        _ ≤ x * y := mul_le_mul_of_nonpos_left hyd hx0
    · calc x * y ≤ x * c := mul_le_mul_of_nonpos_left hcy hx0
        _ ≤ a * c := mul_le_mul_of_nonpos_right hax hc0
  have hmul_pos_pos : ∀ {a b c d x y : ℝ},
      a ≤ x → x ≤ b → c ≤ y → y ≤ d → 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d →
      a * c ≤ x * y ∧ x * y ≤ b * d := by
    intro a b c d x y hax hxb hcy hyd ha0 hb0 hc0 hd0
    have hx0 : 0 ≤ x := ha0.trans hax
    have hy0 : 0 ≤ y := hc0.trans hcy
    constructor
    · exact mul_le_mul hax hcy hc0 hx0
    · exact mul_le_mul hxb hyd hy0 hb0
  have hx2_bd : (0.101 : ℝ) ≤ x2 ∧ x2 ≤ (0.105 : ℝ) := by
    have p0 := hmul_neg_neg m00l m00u hx1_bd.1 hx1_bd.2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have p1 := hmul_neg_pos m01l m01u hl1_bd.1 hl1_bd.2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have p2 := hmul_pos_pos m02l m02u hg1_bd.1 hg1_bd.2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    rw [hx2]; constructor <;> linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2]
  have hl2_bd : (-0.805 : ℝ) ≤ l2 ∧ l2 ≤ (-0.795 : ℝ) := by
    have p0 := hmul_pos_neg m10l m10u hx1_bd.1 hx1_bd.2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have p1 := hmul_neg_pos m11l m11u hl1_bd.1 hl1_bd.2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have p2 := hmul_neg_pos m12l m12u hg1_bd.1 hg1_bd.2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    rw [hl2]; constructor <;> linarith [p0.1, p0.2, p1.1, p1.2, p2.1, p2.2]
  have hg_diff_bd : (-0.002 : ℝ) ≤ g2 - l2 ∧ g2 - l2 ≤ (0.002 : ℝ) := by
    have ha0 : |(M 2 0 - M 1 0) * x1| ≤ 0.0012 * 0.4 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
    have ha1 : |(M 2 1 - M 1 1) * l1| ≤ 0.0007 * 0.5 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
    have ha2 : |(M 2 2 - M 1 2) * g1| ≤ 0.0001 * 0.5 := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
    have hdiff : g2 - l2 =
        (M 2 0 - M 1 0) * x1 + (M 2 1 - M 1 1) * l1 + (M 2 2 - M 1 2) * g1 := by
      rw [hg2, hl2]; ring
    rw [hdiff]
    have h0 := abs_le.mp ha0
    have h1 := abs_le.mp ha1
    have h2 := abs_le.mp ha2
    constructor <;> linarith
  have hpow3 : (-1 : ℝ) ^ 3 = -1 := by norm_num
  rw [hpow3]
  refine ⟨by linarith [hl2_bd.2], abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith [hg_diff_bd.1, hg_diff_bd.2, hl2_bd.2],
      by linarith [hg_diff_bd.1, hg_diff_bd.2, hl2_bd.2]⟩⟩

/-- **Counterexample to asynchronous $O(1/K)$ convergence under unmonotone time-varying bounded
delays**: there exists a 2-block strongly convex problem satisfying nonempty closed convex domains,
`HasLinearSlaterCQ`, `IsLinearSaddlePoint`, `HasStrongConvexObjectives`, `HasBoundedDelay 4`, and
both $25 N (\tau - 1)^2 A_{\max} \rho \le \sigma_{\min}$ and
$25 N (\tau - 1)^2 A_{\max}^2 \rho \le \sigma_{\min}$ whose ergodic coupling residual diverges
exponentially along an alternating bounded-delay schedule and violates every $C_1 / K$ bound. -/
theorem exists_counterexample_timeVarying_async_delays :
    ∃ (X : ∀ _ : Fin 2, Set (EuclideanSpace ℝ (Fin 1)))
      (f : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) → ℝ)
      (A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ)
      (b : EuclideanSpace ℝ (Fin 1))
      (σ : Fin 2 → ℝ)
      (xStar : BlockVec (fun _ : Fin 2 ↦ 1))
      (lamStar : EuclideanSpace ℝ (Fin 1))
      (active : ℕ → Finset (Fin 2))
      (ρ : ℝ) (x₀ : BlockVec (fun _ : Fin 2 ↦ 1)) (lam₀ : EuclideanSpace ℝ (Fin 1)),
      (∀ i, (X i).Nonempty ∧ IsClosed (X i) ∧ Convex ℝ (X i)) ∧
      HasLinearSlaterCQ X A b ∧
      IsLinearSaddlePoint X f A b xStar lamStar ∧
      HasStrongConvexObjectives X f σ ∧
      HasBoundedDelay 4 active ∧
      0 < ρ ∧
      (25 * (2 : ℝ) * ((4 : ℝ) - 1) ^ 2 * aMax A) * ρ ≤ sigmaMin σ ∧
      (25 * (2 : ℝ) * ((4 : ℝ) - 1) ^ 2 * aMax A ^ 2) * ρ ≤ sigmaMin σ ∧
      (∀ i, x₀ i ∈ X i) ∧
      ∀ C₁ : ℝ, ∃ K : ℕ, 0 < K ∧
        C₁ / (K : ℝ) <
          ‖linearCoupling A (asyncErgodicAvg X f A b ρ active
            (asyncPCPMInit A b ρ x₀ lam₀) K) - b‖ := by
  let X : ∀ _ : Fin 2, Set (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Set.univ
  let f : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ xi ↦ (1 / 2 : ℝ) * (xi.ofLp 0) ^ 2
  let A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ ↦ (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let σ : Fin 2 → ℝ := fun _ ↦ 1
  let xStar : BlockVec (fun _ : Fin 2 ↦ 1) := 0
  let lamStar : EuclideanSpace ℝ (Fin 1) := 0
  let active : ℕ → Finset (Fin 2) :=
    fun k ↦ if k % 6144 < 2048 ∨ k % 4 = 0 then Finset.univ else ∅
  let ρ : ℝ := 1 / 8192
  let x₀ : BlockVec (fun _ : Fin 2 ↦ 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let lam₀ : EuclideanSpace ℝ (Fin 1) := 0
  have hf_sc : ∀ i : Fin 2, StrongConvexOn Set.univ 1 (f i) := fun _ ↦ by
    refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
    dsimp only [f]
    simp only [smul_eq_mul]
    have hsq : ((a • x + c • y).ofLp 0) ^ 2 =
        a * (x.ofLp 0) ^ 2 + c * (y.ofLp 0) ^ 2 - a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      have hid : (a • x + c • y).ofLp 0 = a * x.ofLp 0 + c * y.ofLp 0 := rfl
      rw [hid]
      calc (a * x.ofLp 0 + c * y.ofLp 0) ^ 2
          = (a + c) * (a * (x.ofLp 0) ^ 2 + c * (y.ofLp 0) ^ 2) -
              a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by ring
        _ = 1 * (a * (x.ofLp 0) ^ 2 + c * (y.ofLp 0) ^ 2) -
              a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by rw [hac]
        _ = a * (x.ofLp 0) ^ 2 + c * (y.ofLp 0) ^ 2 -
              a * c * (x.ofLp 0 - y.ofLp 0) ^ 2 := by ring
    have hnorm : ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hsq, hnorm]; linarith
  have hf_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (f i) := fun _ ↦ by
    refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩
    have h1 := (hf_sc 0).2 (mem_univ x) (mem_univ y) ha hc hac
    have hnn : 0 ≤ 1 / 2 * a * c * ‖x - y‖ ^ 2 := by positivity
    dsimp only [f] at h1 ⊢
    simp only [smul_eq_mul] at h1 ⊢
    linarith
  have haMax : aMax A = 4 := by
    rw [aMax_def]
    have hnorm : ∀ i : Fin 2, ‖toEuclideanCLM (A i)‖ = 4 := fun i ↦ by
      have hclm : toEuclideanCLM (A i) = (4 : ℝ) • ContinuousLinearMap.id ℝ _ := by
        ext z j; simp [A]
      rw [hclm, norm_smul, Real.norm_of_nonneg (by norm_num),
        ContinuousLinearMap.norm_id, mul_one]
    have hsup : (Finset.univ.sup fun i : Fin 2 ↦ ‖toEuclideanCLM (A i)‖₊) =
        ‖toEuclideanCLM (A 0)‖₊ := by
      apply le_antisymm
      · refine Finset.sup_le fun i _ ↦ ?_
        change (‖toEuclideanCLM (A i)‖₊ : ℝ) ≤ ‖toEuclideanCLM (A 0)‖₊
        simp only [coe_nnNorm, hnorm i, hnorm 0, le_refl]
      · exact Finset.le_sup (f := fun i : Fin 2 ↦ ‖toEuclideanCLM (A i)‖₊) (Finset.mem_univ 0)
    rw [hsup, coe_nnNorm, hnorm 0]
  have hsigma : sigmaMin σ = 1 := by
    rw [sigmaMin_eq_inf']
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 2 ↦ OrderDual.toDual (σ i)) =
        OrderDual.toDual (1 : ℝ) := by
      simp [σ]
    exact congrArg OrderDual.ofDual hsup
  have hbd4 : HasBoundedDelay 4 active := by
    refine ⟨by norm_num, fun k i ↦ ⟨(k / 4) * 4, Nat.div_mul_le_self k 4, ?_, ?_⟩⟩
    · have hlt := Nat.lt_div_mul_add (a := k) (by norm_num : 0 < 4)
      omega
    · dsimp only [active]
      rw [ite_eq_left (Or.inr (Nat.mul_mod_left (k / 4) 4))]
      exact Finset.mem_univ i
  refine ⟨X, f, A, b, σ, xStar, lamStar, active, ρ, x₀, lam₀,
    fun _ ↦ ⟨⟨0, mem_univ _⟩, isClosed_univ, convex_univ⟩,
    ⟨0, fun _ ↦ mem_intrinsicInterior_univ _, by simp [b]⟩,
    ⟨fun _ ↦ mem_univ _, fun _ ↦ by simp [linearLagrangian_def, b, xStar, lamStar],
      fun x _ ↦ ?_⟩,
    fun i ↦ ⟨by simp [σ], hf_sc i, Continuous.continuousOn (by dsimp [f]; fun_prop)⟩,
    hbd4, by norm_num [ρ], by rw [haMax, hsigma]; norm_num [ρ],
    by rw [haMax, hsigma]; norm_num [ρ], fun _ ↦ mem_univ _, ?_⟩
  · simp only [linearLagrangian_def, b, xStar, lamStar, Fin.sum_univ_two, Pi.zero_apply,
      WithLp.ofLp_zero, sq, mul_zero, inner_zero_left, add_zero, f]
    have h0 : 0 ≤ (1 / 2 : ℝ) * ((x 0).ofLp 0) ^ 2 := by positivity
    have h1 : 0 ≤ (1 / 2 : ℝ) * ((x 1).ofLp 0) ^ 2 := by positivity
    linarith
  let s₀ := asyncPCPMInit A b ρ x₀ lam₀
  let traj := asyncPCPMIter X f A b ρ active s₀
  let xv : ℕ → ℝ := fun k ↦ ((traj k).x 0).ofLp 0
  let lv : ℕ → ℝ := fun k ↦ ((traj k).lam).ofLp 0
  let gv : ℕ → ℝ := fun k ↦ ((traj k).gamHat 0).ofLp 0
  have hsymm : ∀ k : ℕ, (traj k).x 1 = (traj k).x 0 ∧
      (traj k).xHat 0 = (traj k).x 0 ∧ (traj k).xHat 1 = (traj k).x 0 ∧
      (traj k).gamHat 1 = (traj k).gamHat 0 := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨hx10, hxHat0, hxHat1, hgam10⟩
      by_cases hact : k % 6144 < 2048 ∨ k % 4 = 0
      · have ha : active k = Finset.univ := ite_eq_left hact
        have hmin01 : ∀ i : Fin 2, asyncWorkerProxStep X f A ρ ((traj k).gamHat i) i
            ((traj k).xHat i) =
            asyncWorkerProxStep X f A ρ ((traj k).gamHat 0) 0 ((traj k).xHat 0) := by
          intro i; fin_cases i
          · rfl
          · exact asyncWorkerProxStep_eq_of_isMinOn (X := X) (f := f) A ((traj k).gamHat 1) 1
              ((traj k).xHat 1) ⟨0, mem_univ _⟩ isClosed_univ (hf_conv 1)
              (Continuous.continuousOn (by dsimp [f]; fun_prop)) (by norm_num [ρ])
              (mem_univ _) (by
                have hst := asyncWorkerProxStep_mem_and_isMinOn (X := X) (f := f) A
                  ((traj k).gamHat 0) 0 ((traj k).xHat 0) ⟨0, mem_univ _⟩ isClosed_univ
                  (hf_conv 0) (Continuous.continuousOn (by dsimp [f]; fun_prop))
                  (by norm_num [ρ] : 0 < ρ)
                intro z hz
                have heq_f : f 1 = f 0 := rfl
                have heq_A : A 1 = A 0 := rfl
                have hobj : asyncWorkerProxObj f A ρ ((traj k).gamHat 1) 1 ((traj k).xHat 1) =
                    asyncWorkerProxObj f A ρ ((traj k).gamHat 0) 0 ((traj k).xHat 0) := by
                  ext w
                  rw [asyncWorkerProxObj_def, asyncWorkerProxObj_def,
                    hgam10, hxHat1, ← hxHat0, heq_f, heq_A]
                rw [hobj]
                exact hst.2 (by simp [X]))
        have hstep_x : ∀ i : Fin 2, (traj (k + 1)).x i =
            asyncWorkerProxStep X f A ρ ((traj k).gamHat 0) 0 ((traj k).xHat 0) := by
          intro i
          change (if i ∈ active k then _ else _) = _
          rw [ha]
          simp only [Finset.mem_univ, ↓reduceIte]
          exact hmin01 i
        have hstep_xHat : ∀ i : Fin 2, (traj (k + 1)).xHat i = (traj (k + 1)).x i := by
          intro i
          change (if i ∈ active k then _ else _) = _
          rw [ha]
          simp only [Finset.mem_univ, ↓reduceIte]
          change _ = (if i ∈ active k then _ else _)
          rw [ha]
          simp only [Finset.mem_univ, ↓reduceIte]
        have hstep_gamHat : ∀ i : Fin 2, (traj (k + 1)).gamHat i =
            (traj (k + 1)).lam + ρ • (linearCoupling A (traj (k + 1)).x - b) := by
          intro i
          dsimp only [traj]
          rw [asyncPCPMIter_succ, asyncPCPMStep_gamHat, ha]
          simp only [Finset.mem_univ, ↓reduceIte]
        refine ⟨(hstep_x 1).trans (hstep_x 0).symm, hstep_xHat 0,
          (hstep_xHat 1).trans ((hstep_x 1).trans (hstep_x 0).symm),
          (hstep_gamHat 1).trans (hstep_gamHat 0).symm⟩
      · have ha : active k = ∅ := ite_eq_right hact
        have hx_eq : ∀ i : Fin 2, (traj (k + 1)).x i = (traj k).x i := fun i ↦ by
          change (if i ∈ active k then _ else _) = _
          rw [ha, ite_eq_right (Finset.notMem_empty i)]
        have hxHat_eq : ∀ i : Fin 2, (traj (k + 1)).xHat i = (traj k).xHat i := fun i ↦ by
          change (if i ∈ active k then _ else _) = _
          rw [ha, ite_eq_right (Finset.notMem_empty i)]
        have hgam_eq : ∀ i : Fin 2, (traj (k + 1)).gamHat i = (traj k).gamHat i := fun i ↦ by
          change (if i ∈ active k then _ else _) = _
          rw [ha, ite_eq_right (Finset.notMem_empty i)]
        rw [hx_eq 1, hx_eq 0, hxHat_eq 0, hxHat_eq 1, hgam_eq 1, hgam_eq 0]
        exact ⟨hx10, hxHat0, hxHat1, hgam10⟩
  have hS1_step : ∀ k : ℕ, active k = Finset.univ →
      let c := (8192 : ℝ) / 8193
      let bs := (4 : ℝ) / 8192
      xv (k + 1) = c * xv k - bs * c * gv k ∧
      lv (k + 1) = 2 * bs * c * xv k + lv k - 2 * bs ^ 2 * c * gv k ∧
      gv (k + 1) = 4 * bs * c * xv k + lv k - 4 * bs ^ 2 * c * gv k := by
    intro k ha c bs
    let zVal : ℝ := c * xv k - bs * c * gv k
    let zVec : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ zVal)
    have hxHat0 : ((traj k).xHat 0).ofLp 0 = xv k := by
      rw [(hsymm k).2.1]
    have hz_min : IsMinOn (asyncWorkerProxObj f A ρ ((traj k).gamHat 0) 0 ((traj k).xHat 0))
        (X 0) zVec := by
      intro z _
      change asyncWorkerProxObj f A ρ ((traj k).gamHat 0) 0 ((traj k).xHat 0) zVec ≤
        asyncWorkerProxObj f A ρ ((traj k).gamHat 0) 0 ((traj k).xHat 0) z
      rw [asyncWorkerProxObj_def, asyncWorkerProxObj_def]
      dsimp only [f, A, ρ]
      have hA_z : (toEuclideanCLM ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) z).ofLp 0 =
          4 * z.ofLp 0 := by simp
      have hA_zV : (toEuclideanCLM ((4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) zVec).ofLp 0 =
          4 * zVal := by simp [zVec]
      simp only [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      have hzV_sub : (zVec - (traj k).xHat 0).ofLp 0 = zVal - xv k := by
        change zVec.ofLp 0 - ((traj k).xHat 0).ofLp 0 = zVal - xv k
        rw [hxHat0]
      have hz_sub : (z - (traj k).xHat 0).ofLp 0 = z.ofLp 0 - xv k := by
        change z.ofLp 0 - ((traj k).xHat 0).ofLp 0 = z.ofLp 0 - xv k
        rw [hxHat0]
      change (1 / 2 : ℝ) * (zVec.ofLp 0) ^ 2 +
          (toEuclideanCLM ((4 : ℝ) • 1) zVec).ofLp 0 * ((traj k).gamHat 0).ofLp 0 +
          1 / (2 * (1 / 8192 : ℝ)) * ((zVec - (traj k).xHat 0).ofLp 0) ^ 2 ≤
        (1 / 2 : ℝ) * (z.ofLp 0) ^ 2 +
          (toEuclideanCLM ((4 : ℝ) • 1) z).ofLp 0 * ((traj k).gamHat 0).ofLp 0 +
          1 / (2 * (1 / 8192 : ℝ)) * ((z - (traj k).xHat 0).ofLp 0) ^ 2
      rw [hA_zV, hA_z, hzV_sub, hz_sub]
      have hzV0 : zVec.ofLp 0 = zVal := rfl
      have hgv : ((traj k).gamHat 0).ofLp 0 = gv k := rfl
      rw [hzV0, hgv]
      have hid : (1 / 2 : ℝ) * (z.ofLp 0) ^ 2 + 4 * z.ofLp 0 * gv k +
          1 / (2 * (1 / 8192 : ℝ)) * (z.ofLp 0 - xv k) ^ 2 -
          ((1 / 2 : ℝ) * zVal ^ 2 + 4 * zVal * gv k +
            1 / (2 * (1 / 8192 : ℝ)) * (zVal - xv k) ^ 2) =
          (8193 / 2 : ℝ) * (z.ofLp 0 - zVal) ^ 2 := by
        dsimp only [zVal, c, bs]; ring
      linarith [sq_nonneg (z.ofLp 0 - zVal)]
    have hx_eq : (traj (k + 1)).x 0 = zVec := by
      have hstep_x : (traj (k + 1)).x 0 =
          asyncWorkerProxStep X f A ρ ((traj k).gamHat 0) 0 ((traj k).xHat 0) := by
        dsimp only [traj]
        rw [asyncPCPMIter_succ, asyncPCPMStep_x, ha, ite_eq_left (Finset.mem_univ 0)]
      rw [hstep_x]
      exact asyncWorkerProxStep_eq_of_isMinOn (X := X) (f := f) A ((traj k).gamHat 0) 0
        ((traj k).xHat 0) ⟨0, mem_univ _⟩ isClosed_univ (hf_conv 0)
        (Continuous.continuousOn (by dsimp [f]; fun_prop)) (by norm_num [ρ])
        (mem_univ _) hz_min
    have hxv1 : xv (k + 1) = zVal := by dsimp only [xv]; rw [hx_eq]
    have hlin_next : (linearCoupling A (traj (k + 1)).x - b).ofLp 0 = 8 * xv (k + 1) := by
      rw [sub_zero, linearCoupling_def, Fin.sum_univ_two]
      have hx10 : (traj (k + 1)).x 1 = (traj (k + 1)).x 0 := (hsymm (k + 1)).1
      rw [hx10]
      simp [A, xv]; ring
    have hlam1 : lv (k + 1) = lv k + 2 * bs * xv (k + 1) := by
      change ((traj k).lam + ρ • (linearCoupling A (traj (k + 1)).x - b)).ofLp 0 = _
      have hid : ((traj k).lam + ρ • (linearCoupling A (traj (k + 1)).x - b)).ofLp 0 =
          lv k + ρ * (linearCoupling A (traj (k + 1)).x - b).ofLp 0 := rfl
      rw [hid, hlin_next]
      dsimp only [ρ, bs]; ring
    have hgam1 : gv (k + 1) = lv k + 4 * bs * xv (k + 1) := by
      have h := asyncPCPMStep_gamBroadcast_eq X f A b ρ (active k) (traj k)
      have hgam_mem : (traj (k + 1)).gamHat 0 =
          (traj (k + 1)).lam + ρ • (linearCoupling A (traj (k + 1)).x - b) := by
        dsimp only [traj]
        rw [asyncPCPMIter_succ, asyncPCPMStep_gamHat, ha]
        simp only [Finset.mem_univ, ↓reduceIte]
      have hgam_eq2 : (traj (k + 1)).gamHat 0 = 2 • (traj (k + 1)).lam - (traj k).lam := by
        simpa only [traj, asyncPCPMIter_succ] using hgam_mem.trans h
      change ((traj (k + 1)).gamHat 0).ofLp 0 = _
      rw [hgam_eq2]
      have hsub : (2 • (traj (k + 1)).lam - (traj k).lam).ofLp 0 = 2 * lv (k + 1) - lv k := by
        rw [two_nsmul]
        have hid : ((traj (k + 1)).lam + (traj (k + 1)).lam - (traj k).lam).ofLp 0 =
            lv (k + 1) + lv (k + 1) - lv k := rfl
        rw [hid]; ring
      rw [hsub, hlam1]; ring
    refine ⟨hxv1, ?_, ?_⟩
    · rw [hlam1, hxv1]; dsimp only [zVal]; ring
    · rw [hgam1, hxv1]; dsimp only [zVal]; ring
  have hidle_step : ∀ k : ℕ, active k = ∅ →
      xv (k + 1) = xv k ∧ lv (k + 1) = lv k + (8 : ℝ) / 8192 * xv k ∧ gv (k + 1) = gv k := by
    intro k ha
    have hxk : (traj (k + 1)).x 0 = (traj k).x 0 := by
      change (if (0 : Fin 2) ∈ active k then _ else _) = _
      rw [ha, ite_eq_right (Finset.notMem_empty 0)]
    have hgk : (traj (k + 1)).gamHat 0 = (traj k).gamHat 0 := by
      change (if (0 : Fin 2) ∈ active k then _ else _) = _
      rw [ha, ite_eq_right (Finset.notMem_empty 0)]
    have hxv1 : xv (k + 1) = xv k := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hxk
    have hgv1 : gv (k + 1) = gv k := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) hgk
    have hlin : (linearCoupling A (traj (k + 1)).x - b).ofLp 0 = 8 * xv k := by
      rw [sub_zero, linearCoupling_def, Fin.sum_univ_two, (hsymm (k + 1)).1]
      simp [A, xv, hxv1]; ring
    have hlam1 : lv (k + 1) = lv k + (8 : ℝ) / 8192 * xv k := by
      change ((traj k).lam + ρ • (linearCoupling A (traj (k + 1)).x - b)).ofLp 0 = _
      have hid : ((traj k).lam + ρ • (linearCoupling A (traj (k + 1)).x - b)).ofLp 0 =
          lv k + ρ * (linearCoupling A (traj (k + 1)).x - b).ofLp 0 := rfl
      rw [hid, hlin]
      dsimp only [ρ]; ring
    exact ⟨hxv1, hlam1, hgv1⟩
  let S1_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
    ![(8192 : ℝ) / 8193, 0, -((4 : ℝ) / 8192) * ((8192 : ℝ) / 8193)],
    ![2 * ((4 : ℝ) / 8192) * ((8192 : ℝ) / 8193), 1,
      -2 * ((4 : ℝ) / 8192) ^ 2 * ((8192 : ℝ) / 8193)],
    ![4 * ((4 : ℝ) / 8192) * ((8192 : ℝ) / 8193), 1,
      -4 * ((4 : ℝ) / 8192) ^ 2 * ((8192 : ℝ) / 8193)]]
  let S4_mat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![
    ![(8192 : ℝ) / 8193, 0, -((4 : ℝ) / 8192) * ((8192 : ℝ) / 8193)],
    ![8 * ((4 : ℝ) / 8192) * ((8192 : ℝ) / 8193), 1,
      -8 * ((4 : ℝ) / 8192) ^ 2 * ((8192 : ℝ) / 8193)],
    ![4 * ((4 : ℝ) / 8192) * ((8192 : ℝ) / 8193), 1,
      -4 * ((4 : ℝ) / 8192) ^ 2 * ((8192 : ℝ) / 8193)]]
  let vec3 : ℕ → Fin 3 → ℝ := fun k i ↦ match i with | 0 => xv k | 1 => lv k | 2 => gv k
  have hS1_vec : ∀ k : ℕ, active k = Finset.univ → vec3 (k + 1) = S1_mat *ᵥ vec3 k := by
    intro k ha
    obtain ⟨hx1, hl1, hg1⟩ := hS1_step k ha
    ext i; fin_cases i <;>
      simp [vec3, S1_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
  have hS4_vec : ∀ k : ℕ, 2048 ≤ k % 6144 → k % 4 = 0 →
      vec3 (k + 4) = S4_mat *ᵥ vec3 k := by
    intro k hk_ge hk4
    have hact0 : active k = Finset.univ := ite_eq_left (Or.inr hk4)
    have hmod_lt : k % 6144 ≤ 6140 := by
      have hlt : k % 6144 < 6144 := Nat.mod_lt k (by norm_num)
      have h4 : (k % 6144) % 4 = 0 := by omega
      omega
    have hact_idle : ∀ r ∈ ({1, 2, 3} : Finset ℕ), active (k + r) = ∅ := by
      intro r hr
      dsimp only [active]
      refine ite_eq_right ?_
      have hr_bd : r = 1 ∨ r = 2 ∨ r = 3 := by simpa using hr
      have hmod6144 : (k + r) % 6144 = k % 6144 + r := by omega
      have hmod4 : (k + r) % 4 = r := by omega
      omega
    obtain ⟨hx1, hl1, hg1⟩ := hS1_step k hact0
    obtain ⟨hx2, hl2, hg2⟩ := hidle_step (k + 1) (hact_idle 1 (by simp))
    obtain ⟨hx3, hl3, hg3⟩ := hidle_step (k + 2) (hact_idle 2 (by simp))
    obtain ⟨hx4, hl4, hg4⟩ := hidle_step (k + 3) (hact_idle 3 (by simp))
    ext i; fin_cases i <;>
      simp [vec3, S4_mat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · linarith
    · linarith
    · linarith
  let M_mat : Matrix (Fin 3) (Fin 3) ℝ := S4_mat ^ 1024 * S1_mat ^ 2048
  have hcycle_vec : ∀ c : ℕ, vec3 (6144 * (c + 1)) = M_mat *ᵥ vec3 (6144 * c) := by
    intro c
    have hphase1 : ∀ t ≤ 2048, vec3 (6144 * c + t) = (S1_mat ^ t) *ᵥ vec3 (6144 * c) := by
      intro t ht
      induction t with
      | zero => simp [Matrix.one_mulVec]
      | succ t ih =>
        have hact : active (6144 * c + t) = Finset.univ := by
          dsimp only [active]
          refine ite_eq_left (Or.inl ?_)
          omega
        rw [← add_assoc, hS1_vec (6144 * c + t) hact, ih (by omega), pow_succ',
          Matrix.mulVec_mulVec]
    have hphase2 : ∀ q ≤ 1024,
        vec3 (6144 * c + 2048 + 4 * q) = (S4_mat ^ q) *ᵥ vec3 (6144 * c + 2048) := by
      intro q hq
      induction q with
      | zero => simp [Matrix.one_mulVec]
      | succ q ih =>
        have hge : 2048 ≤ (6144 * c + 2048 + 4 * q) % 6144 := by omega
        have hm4 : (6144 * c + 2048 + 4 * q) % 4 = 0 := by omega
        have heq_step : 6144 * c + 2048 + 4 * (q + 1) = (6144 * c + 2048 + 4 * q) + 4 := by
          ring
        rw [heq_step, hS4_vec (6144 * c + 2048 + 4 * q) hge hm4, ih (by omega), pow_succ',
          Matrix.mulVec_mulVec]
    have h1 := hphase1 2048 le_rfl
    have h2 := hphase2 1024 le_rfl
    have h6144 : 6144 * (c + 1) = 6144 * c + 2048 + 4 * 1024 := by ring
    rw [h6144, h2, h1, ← Matrix.mulVec_mulVec]
  -- Interval arithmetic verification of `M_mat`
  have hS1_0 : IvInMat3 S1_0 S1_mat := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [S1_0, S1_mat, sc]
  have hS1_1 : IvInMat3 S1_1 (S1_mat ^ 2) := hS1_iv_0 ▸ ivInMat3_sq hS1_0
  have hS1_2 : IvInMat3 S1_2 (S1_mat ^ 4) := hS1_iv_1 ▸ ivInMat3_pow_double hS1_1
  have hS1_3 : IvInMat3 S1_3 (S1_mat ^ 8) := hS1_iv_2 ▸ ivInMat3_pow_double hS1_2
  have hS1_4 : IvInMat3 S1_4 (S1_mat ^ 16) := hS1_iv_3 ▸ ivInMat3_pow_double hS1_3
  have hS1_5 : IvInMat3 S1_5 (S1_mat ^ 32) := hS1_iv_4 ▸ ivInMat3_pow_double hS1_4
  have hS1_6 : IvInMat3 S1_6 (S1_mat ^ 64) := hS1_iv_5 ▸ ivInMat3_pow_double hS1_5
  have hS1_7 : IvInMat3 S1_7 (S1_mat ^ 128) := hS1_iv_6 ▸ ivInMat3_pow_double hS1_6
  have hS1_8 : IvInMat3 S1_8 (S1_mat ^ 256) := hS1_iv_7 ▸ ivInMat3_pow_double hS1_7
  have hS1_9 : IvInMat3 S1_9 (S1_mat ^ 512) := hS1_iv_8 ▸ ivInMat3_pow_double hS1_8
  have hS1_10 : IvInMat3 S1_10 (S1_mat ^ 1024) := hS1_iv_9 ▸ ivInMat3_pow_double hS1_9
  have hS1_11 : IvInMat3 S1_11 (S1_mat ^ 2048) := hS1_iv_10 ▸ ivInMat3_pow_double hS1_10
  have hS4_0 : IvInMat3 S4_0 S4_mat := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [S4_0, S4_mat, sc]
  have hS4_1 : IvInMat3 S4_1 (S4_mat ^ 2) := hS4_iv_0 ▸ ivInMat3_sq hS4_0
  have hS4_2 : IvInMat3 S4_2 (S4_mat ^ 4) := hS4_iv_1 ▸ ivInMat3_pow_double hS4_1
  have hS4_3 : IvInMat3 S4_3 (S4_mat ^ 8) := hS4_iv_2 ▸ ivInMat3_pow_double hS4_2
  have hS4_4 : IvInMat3 S4_4 (S4_mat ^ 16) := hS4_iv_3 ▸ ivInMat3_pow_double hS4_3
  have hS4_5 : IvInMat3 S4_5 (S4_mat ^ 32) := hS4_iv_4 ▸ ivInMat3_pow_double hS4_4
  have hS4_6 : IvInMat3 S4_6 (S4_mat ^ 64) := hS4_iv_5 ▸ ivInMat3_pow_double hS4_5
  have hS4_7 : IvInMat3 S4_7 (S4_mat ^ 128) := hS4_iv_6 ▸ ivInMat3_pow_double hS4_6
  have hS4_8 : IvInMat3 S4_8 (S4_mat ^ 256) := hS4_iv_7 ▸ ivInMat3_pow_double hS4_7
  have hS4_9 : IvInMat3 S4_9 (S4_mat ^ 512) := hS4_iv_8 ▸ ivInMat3_pow_double hS4_8
  have hS4_10 : IvInMat3 S4_10 (S4_mat ^ 1024) := hS4_iv_9 ▸ ivInMat3_pow_double hS4_9
  have hM_iv : IvInMat3 M_iv M_mat := hM_iv_eq ▸ ivInMat3_mul hS4_10 hS1_11
  have hcone_step : ∀ c : ℕ,
      let sc_sign : ℝ := (-1 : ℝ) ^ (c + 1)
      let xt := sc_sign * xv (6144 * c)
      let lt := sc_sign * lv (6144 * c)
      let gt := sc_sign * gv (6144 * c)
      (0 ≤ lt ∧ |xt| ≤ (1 / 4 : ℝ) * lt ∧ |gt - lt| ≤ (1 / 100 : ℝ) * lt) →
      let lt' := (-1 : ℝ) ^ (c + 2) * lv (6144 * (c + 1))
      let xt' := (-1 : ℝ) ^ (c + 2) * xv (6144 * (c + 1))
      let gt' := (-1 : ℝ) ^ (c + 2) * gv (6144 * (c + 1))
      (5 / 4 : ℝ) * lt ≤ lt' ∧ |xt'| ≤ (1 / 4 : ℝ) * lt' ∧ |gt' - lt'| ≤ (1 / 100 : ℝ) * lt' := by
    intro c sc_sign xt lt gt ⟨hlt_nn, hxt_bd, hgt_bd⟩ lt' xt' gt'
    have hv := hcycle_vec c
    have hx_eq : vec3 (6144 * (c + 1)) 0 =
        M_mat 0 0 * xv (6144 * c) + M_mat 0 1 * lv (6144 * c) + M_mat 0 2 * gv (6144 * c) := by
      rw [hv]; simp [vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hl_eq : vec3 (6144 * (c + 1)) 1 =
        M_mat 1 0 * xv (6144 * c) + M_mat 1 1 * lv (6144 * c) + M_mat 1 2 * gv (6144 * c) := by
      rw [hv]; simp [vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hg_eq : vec3 (6144 * (c + 1)) 2 =
        M_mat 2 0 * xv (6144 * c) + M_mat 2 1 * lv (6144 * c) + M_mat 2 2 * gv (6144 * c) := by
      rw [hv]; simp [vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hx_s : sc_sign * xv (6144 * (c + 1)) =
        M_mat 0 0 * xt + M_mat 0 1 * lt + M_mat 0 2 * gt := by
      have h0 : xv (6144 * (c + 1)) = vec3 (6144 * (c + 1)) 0 := rfl
      rw [h0, hx_eq, mul_add, mul_add]
      dsimp only [xt, lt, gt]
      simp only [mul_left_comm sc_sign]
    have hl_s : sc_sign * lv (6144 * (c + 1)) =
        M_mat 1 0 * xt + M_mat 1 1 * lt + M_mat 1 2 * gt := by
      have h1 : lv (6144 * (c + 1)) = vec3 (6144 * (c + 1)) 1 := rfl
      rw [h1, hl_eq, mul_add, mul_add]
      dsimp only [xt, lt, gt]
      simp only [mul_left_comm sc_sign]
    have hg_s : sc_sign * gv (6144 * (c + 1)) =
        M_mat 2 0 * xt + M_mat 2 1 * lt + M_mat 2 2 * gt := by
      have h2 : gv (6144 * (c + 1)) = vec3 (6144 * (c + 1)) 2 := rfl
      rw [h2, hg_eq, mul_add, mul_add]
      dsimp only [xt, lt, gt]
      simp only [mul_left_comm sc_sign]
    have hres := cone_cycle_step_aux hM_iv hx_s hl_s hg_s hlt_nn hxt_bd hgt_bd
    have hlt'_eq : lt' = -(sc_sign * lv (6144 * (c + 1))) := by
      dsimp only [lt', sc_sign]; rw [pow_succ', neg_one_mul, neg_mul]
    have hxt'_eq : xt' = -(sc_sign * xv (6144 * (c + 1))) := by
      dsimp only [xt', sc_sign]; rw [pow_succ', neg_one_mul, neg_mul]
    have hgt'_eq : gt' = -(sc_sign * gv (6144 * (c + 1))) := by
      dsimp only [gt', sc_sign]; rw [pow_succ', neg_one_mul, neg_mul]
    rw [hlt'_eq, hxt'_eq, hgt'_eq]
    exact hres
  have hbase2 :
      let xt2 := (-1 : ℝ) ^ 3 * xv (6144 * 2)
      let lt2 := (-1 : ℝ) ^ 3 * lv (6144 * 2)
      let gt2 := (-1 : ℝ) ^ 3 * gv (6144 * 2)
      (1 / 2 : ℝ) ≤ lt2 ∧ |xt2| ≤ (1 / 4 : ℝ) * lt2 ∧ |gt2 - lt2| ≤ (1 / 100 : ℝ) * lt2 := by
    have hinit0 : xv 0 = 1 ∧ lv 0 = 0 ∧ gv 0 = (1 / 1024 : ℝ) := by
      refine ⟨rfl, rfl, ?_⟩
      change (lam₀ + ρ • (linearCoupling A x₀ - b)).ofLp 0 = 1 / 1024
      have hlin : (linearCoupling A x₀ - b).ofLp 0 = 8 := by
        rw [sub_zero, linearCoupling_def, Fin.sum_univ_two]
        simp [A, x₀]; norm_num
      change lam₀.ofLp 0 + ρ * (linearCoupling A x₀ - b).ofLp 0 = 1 / 1024
      rw [hlin]; norm_num [lam₀, ρ]
    have hv1 := hcycle_vec 0
    have hv2 := hcycle_vec 1
    rw [mul_zero] at hv1
    rw [mul_one] at hv2
    have hx1_eq : xv 6144 = M_mat 0 0 * 1 + M_mat 0 1 * 0 + M_mat 0 2 * (1 / 1024) := by
      have h : xv 6144 = vec3 (6144 * (0 + 1)) 0 := rfl
      rw [h, hv1]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3,
        hinit0.1, hinit0.2.1, hinit0.2.2]
    have hl1_eq : lv 6144 = M_mat 1 0 * 1 + M_mat 1 1 * 0 + M_mat 1 2 * (1 / 1024) := by
      have h : lv 6144 = vec3 (6144 * (0 + 1)) 1 := rfl
      rw [h, hv1]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3,
        hinit0.1, hinit0.2.1, hinit0.2.2]
    have hg1_eq : gv 6144 = M_mat 2 0 * 1 + M_mat 2 1 * 0 + M_mat 2 2 * (1 / 1024) := by
      have h : gv 6144 = vec3 (6144 * (0 + 1)) 2 := rfl
      rw [h, hv1]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, vec3,
        hinit0.1, hinit0.2.1, hinit0.2.2]
    have hx2_eq : xv (6144 * 2) =
        M_mat 0 0 * xv 6144 + M_mat 0 1 * lv 6144 + M_mat 0 2 * gv 6144 := by
      have h : xv (6144 * 2) = vec3 (6144 * (1 + 1)) 0 := rfl
      rw [h, hv2]; simp [vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hl2_eq : lv (6144 * 2) =
        M_mat 1 0 * xv 6144 + M_mat 1 1 * lv 6144 + M_mat 1 2 * gv 6144 := by
      have h : lv (6144 * 2) = vec3 (6144 * (1 + 1)) 1 := rfl
      rw [h, hv2]; simp [vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hg2_eq : gv (6144 * 2) =
        M_mat 2 0 * xv 6144 + M_mat 2 1 * lv 6144 + M_mat 2 2 * gv 6144 := by
      have h : gv (6144 * 2) = vec3 (6144 * (1 + 1)) 2 := rfl
      rw [h, hv2]; simp [vec3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact cone_cycle_base2_aux hM_iv hx1_eq hl1_eq hg1_eq hx2_eq hl2_eq hg2_eq
  have hcone_lb : ∀ c : ℕ, 2 ≤ c →
      (1 / 2 : ℝ) * (5 / 4 : ℝ) ^ (c - 2) ≤ (-1 : ℝ) ^ (c + 1) * lv (6144 * c) ∧
      |(-1 : ℝ) ^ (c + 1) * xv (6144 * c)| ≤ (1 / 4 : ℝ) * ((-1 : ℝ) ^ (c + 1) * lv (6144 * c)) ∧
      |(-1 : ℝ) ^ (c + 1) * gv (6144 * c) - (-1 : ℝ) ^ (c + 1) * lv (6144 * c)| ≤
        (1 / 100 : ℝ) * ((-1 : ℝ) ^ (c + 1) * lv (6144 * c)) := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base => simpa only [Nat.sub_self, pow_zero, mul_one] using hbase2
    | succ c hc ih =>
      have hnn : 0 ≤ (-1 : ℝ) ^ (c + 1) * lv (6144 * c) :=
        le_trans (by positivity) ih.1
      obtain ⟨hstep_l, hstep_x, hstep_g⟩ := hcone_step c ⟨hnn, ih.2.1, ih.2.2⟩
      have hexp : c + 1 - 2 = (c - 2) + 1 := by omega
      rw [hexp, pow_succ']
      refine ⟨by linarith [ih.1], hstep_x, hstep_g⟩
  intro C₁
  obtain ⟨c, hc2, hcC⟩ : ∃ c : ℕ, 2 ≤ c ∧ C₁ < 8192 * ((1 / 2 : ℝ) * (5 / 4 : ℝ) ^ (c - 2)) := by
    have hpow : Tendsto (fun n : ℕ ↦ (5 / 4 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
      (hpow.eventually_ge_atTop ((max C₁ 0) / 4096 + 1))
    refine ⟨n₀ + 2, by omega, ?_⟩
    have h := hn₀ n₀ le_rfl
    have hmax := le_max_left C₁ 0
    simp only [Nat.add_sub_cancel]
    linarith
  let K : ℕ := 6144 * c
  have hK_pos : 0 < K := by omega
  have hK_real : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have havg_eq := linearCoupling_asyncErgodicAvg_sub_b X f A b (by norm_num [ρ] : ρ ≠ 0)
    active s₀ hK_pos
  have hnorm_eq : ‖linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b‖ =
      8192 * ((-1 : ℝ) ^ (c + 1) * lv (6144 * c)) / (K : ℝ) := by
    have heq : linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b =
        (8192 / (K : ℝ)) • (traj K).lam := by
      have hne : (K : ℝ) ≠ 0 := hK_real.ne'
      have hk1 : (K : ℝ)⁻¹ • (K : ℝ) •
          (linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b) =
          linearCoupling A (asyncErgodicAvg X f A b ρ active s₀ K) - b := by
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      have h2 := congrArg (fun z ↦ (K : ℝ)⁻¹ • z) havg_eq
      rw [hk1, smul_smul, sub_zero] at h2
      rw [h2]
      have hs0l : s₀.lam = 0 := rfl
      rw [hs0l, sub_zero, sub_zero]
      congr 1; dsimp [ρ]; field_simp [hne]
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hlam_norm : ‖(traj K).lam‖ = |lv K| := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
      rfl
    have hv_nn : 0 ≤ (-1 : ℝ) ^ (c + 1) * lv (6144 * c) :=
      le_trans (by positivity) (hcone_lb c hc2).1
    have habs_v : |lv K| = (-1 : ℝ) ^ (c + 1) * lv (6144 * c) := by
      have h1 : |lv K| = |(-1 : ℝ) ^ (c + 1) * lv (6144 * c)| := by
        dsimp only [K]
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      rw [h1]; exact abs_of_nonneg hv_nn
    rw [hlam_norm, habs_v]; ring
  refine ⟨K, hK_pos, ?_⟩
  rw [hnorm_eq]
  refine div_lt_div_of_pos_right ?_ hK_real
  nlinarith [(hcone_lb c hc2).1]

end Papers.arxiv_2103_13560
