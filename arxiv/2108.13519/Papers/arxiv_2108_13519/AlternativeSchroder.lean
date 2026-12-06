module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James David Nixon, "Infinite Compositions
   and Complex Dynamics; Generalizing Schr\"{o}der and Abel Functions", arXiv:2108.13519,
   https://arxiv.org/abs/2108.13519. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13519.RiemannSphereComposition
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Papers.arxiv_2108_13519.InfiniteComposition
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The Alternative Schröder Theorem

This module formalizes Theorem 4.1 of Nixon (`arXiv:2108.13519`) on the
Alternative Schröder Function $\Phi_\lambda(w) = P_\lambda(w) + v(w)$ solving
$\Phi_\lambda(\lambda w) = f(\Phi_\lambda(w))$.

Using the weighted Banach fixed-point theorem on `BoundedContinuousFunction W ℂ` and the
localized logarithmic-reciprocal inverse bound on the escaping region $\mathcal{A}$, we prove
existence, uniqueness, continuity, holomorphy on open invariant domains, and uniform convergence
(both in $w$ and jointly in $(\lambda, w)$) of the inverse perturbations
$v_n(w) = g^{\circ n}(P_\lambda(\lambda^n w)) - P_\lambda(w)$ on $\lambda$-invariant sets
$W \subseteq \mathrm{sphereSchroderDomain}\ \lambda$ where $P_\lambda$ stays inside $\mathcal{A}$.
We also formalize a genuine-carrier counterexample on $f = \exp$ showing that the literal
punctured-disk domain statement fails when the escaping target $\mathcal{A}$ is real, and
instantiate the theorem along the positive real ray $(0, \delta]$ for both $f(z) = e^z$ and
$f(z) = e^z + 1$ (which satisfies the logarithmic-reciprocal bound on a right half-plane/strip
$\mathcal{A}$ while failing it globally). All results are proved under standard Lean axioms.

## Main declarations

* `alternativeSchroder_exists_of_invariant_domain`: weighted Banach fixed-point construction of
  the alternative Schröder function $\Phi_\lambda$ on a $\lambda$-invariant set $W$ with
  $|f(u)| \le b |f'(u)|$ assumed only on $\mathcal{A}$.
* `alternativeSchroder_differentiableOn_of_isOpen`: holomorphy (`DifferentiableOn ℂ`) of $v$ and
  $\Phi_\lambda$ when $W$ is open and $g$ is holomorphic on $B_{\mathrm{dom}}$.
* `alternativeSchroder_tendstoUniformlyOn_param`: joint uniform convergence of $v_n$ in
  $(\lambda, w)$ over uniformly contractive parameter sets $\Lambda$.
* `alternativeSchroder_counterexample_punctured_disk`: genuine-carrier counterexample on
  $f = \exp$ and $\mathcal{A} = [2, \infty)$ refuting existence on the full punctured disk.
* `alternativeSchroder_exp_real_ray`, `alternativeSchroder_exp_add_one_real_ray`: concrete
  non-vacuous instantiations on $f(z) = e^z$ and $f(z) = e^z + 1$ producing real-valued solutions
  $\Phi_\lambda : (0, \delta] \to [2, \infty)$ with $\Phi_\lambda(x) \to +\infty$ as $x \to 0^+$.

## Source correspondence

* `main.tex`, Section 4, lines 413–469: Theorem 4.1
  (lines 421–465) and exponential ray example (lines 413–415, 469).

## Formalization Notes

* In Section 4, Theorem 4.1 (lines 421–433 of `arXiv:2108.13519`), the domain
  of the constructed solution $\Phi_\lambda : \mathcal{U} \to \mathcal{A}$ is stated literally as
  the full punctured disk $\mathcal{U} = \{w \in \mathbb{C} \mid 0 < |w| < \delta,\ w \neq
  -\lambda^j\}$, whereas the preceding discussion (lines 364–365, 383, 413–414) restricts $w \to 0$
  to a $\lambda$-invariant asymptotic path or ray $\mathcal{W}$ along which $P_\lambda(w)$
  diverges into the escaping target region $\mathcal{A}$. On the prototypical example $f(z) = e^z$
  with real escaping ray $\mathcal{A} = [2, \infty)$ (lines 413–415, 469), no holomorphic function
  on the open punctured disk $\mathcal{U}$ can map into $\mathcal{A} \subseteq \mathbb{R}$ and
  satisfy $\Phi_\lambda(\lambda w) = e^{\Phi_\lambda(w)}$, because a real-valued holomorphic
  function is locally constant (`alternativeSchroder_counterexample_punctured_disk`). Formulating
  Theorem 4.1 on any $\lambda$-invariant subset $W \subseteq \mathcal{U}$ on which $P_\lambda(w)$
  enters the contraction region $\mathcal{A}$ of $f^{-1}$ yields the general Banach fixed-point
  theorem (`alternativeSchroder_exists_of_invariant_domain`), its holomorphic open-domain version
  (`alternativeSchroder_differentiableOn_of_isOpen`), joint uniform convergence in $(\lambda, w)$
  (`alternativeSchroder_tendstoUniformlyOn_param`), and the intended positive-real-ray solutions
  on $f(z) = e^z$ (`alternativeSchroder_exp_real_ray`) and $f(z) = e^z + 1$
  (`alternativeSchroder_exp_add_one_real_ray`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2108_13519

private lemma exists_weighted_contraction_fixedPoint
    {P g : ℂ → ℂ} {lam : ℂ} {b ε : ℝ} {W B_dom : Set ℂ}
    (hb : 0 < b) (hlam_pos : 0 < ‖lam‖) (hε_nn : 0 ≤ ε) (hq_lt : (1 + ε) * ‖lam‖ < 1)
    (hW_ne : ∀ w ∈ W, w ≠ 0) (hW_inv : MapsTo (fun w ↦ lam * w) W W)
    (hP_cont : ContinuousOn P W) (hg_cont : ContinuousOn g B_dom)
    (hg_lip : ∀ u ∈ B_dom, ∀ u' ∈ B_dom, ‖g u - g u'‖ ≤ (1 + ε) * ‖u - u'‖)
    (hbase : ∀ w ∈ W, ‖g (P (lam * w)) - P w‖ ≤ 2 * b * ‖w‖)
    (hB_ball : ∀ w ∈ W,
      closedBall (P (lam * w)) ((2 * b / (1 - (1 + ε) * ‖lam‖)) * ‖lam * w‖) ⊆ B_dom) :
    let q := (1 + ε) * ‖lam‖
    let M_v := 2 * b / (1 - q)
    ∃ h_star : BoundedContinuousFunction W ℂ,
      ‖h_star‖ ≤ M_v ∧
      (∀ w : W, h_star w = (g (P (lam * w.1) + (lam * w.1) * h_star ⟨lam * w.1, hW_inv w.2⟩) -
        P w.1) / w.1) ∧
      (∀ h' : BoundedContinuousFunction W ℂ, ‖h'‖ ≤ M_v →
        (∀ w : W, h' w = (g (P (lam * w.1) + (lam * w.1) * h' ⟨lam * w.1, hW_inv w.2⟩) -
          P w.1) / w.1) → h' = h_star) ∧
      ∃ T : {h : BoundedContinuousFunction W ℂ // ‖h‖ ≤ M_v} →
          {h : BoundedContinuousFunction W ℂ // ‖h‖ ≤ M_v},
        ∃ z₀ : {h : BoundedContinuousFunction W ℂ // ‖h‖ ≤ M_v},
          z₀.1 = 0 ∧
          (∀ s w, (T s).1 w =
            (g (P (lam * w.1) + (lam * w.1) * s.1 ⟨lam * w.1, hW_inv w.2⟩) - P w.1) / w.1) ∧
          (∀ (n : ℕ) (w : W), ‖(T^[n] z₀).1 w - h_star w‖ ≤ M_v * q ^ n) := by
  set q : ℝ := (1 + ε) * ‖lam‖
  have hq_pos : 0 < q := mul_pos (by linarith) hlam_pos
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  set M_v : ℝ := 2 * b / (1 - q)
  have hMv_pos : 0 < M_v := div_pos (by positivity) h1q_pos
  have hMv_eq : q * M_v + 2 * b = M_v := by dsimp only [M_v]; field_simp [h1q_pos.ne']; ring
  let S_ball : Set (BoundedContinuousFunction W ℂ) := closedBall 0 M_v
  have hS_comp : IsComplete S_ball := isClosed_closedBall.isComplete
  have := hS_comp.completeSpace_coe
  let scaleMap : W → W := fun w ↦ ⟨lam * w.1, hW_inv w.2⟩
  have hscale_cont : Continuous scaleMap :=
    (continuous_const.mul continuous_subtype_val).subtype_mk fun w ↦ hW_inv w.2
  let Y : S_ball → W → ℂ := fun h w ↦ P (lam * w.1) + (lam * w.1) * h.1 (scaleMap w)
  have hY_mem : ∀ (h : S_ball) (w : W), Y h w ∈ B_dom := fun h w ↦ by
    refine hB_ball w.1 w.2 (mem_closedBall.mpr ?_)
    rw [dist_eq_norm]
    have hv_le : ‖h.1 (scaleMap w)‖ ≤ M_v :=
      (h.1.norm_coe_le_norm _).trans (mem_closedBall_zero_iff.mp h.2)
    simpa [Y, mul_comm] using mul_le_mul_of_nonneg_left hv_le (norm_nonneg (lam * w.1))
  let F_raw : S_ball → W → ℂ := fun h w ↦ (g (Y h w) - P w.1) / w.1
  have hF_cont : ∀ h : S_ball, Continuous (F_raw h) := fun h ↦ by
    have hY_c : Continuous (Y h) :=
      (hP_cont.comp_continuous (continuous_const.mul continuous_subtype_val) fun w ↦ hW_inv w.2).add
        ((continuous_const.mul continuous_subtype_val).mul (h.1.continuous.comp hscale_cont))
    exact ((hg_cont.comp_continuous hY_c (hY_mem h)).sub
      (hP_cont.comp_continuous continuous_subtype_val fun w ↦ w.2)).div
      continuous_subtype_val fun w ↦ hW_ne w.1 w.2
  have hF_bound : ∀ (h : S_ball) (w : W), ‖F_raw h w‖ ≤ M_v := fun h w ↦ by
    have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr (hW_ne w.1 w.2)
    have hv_le : ‖h.1 (scaleMap w)‖ ≤ M_v :=
      (h.1.norm_coe_le_norm _).trans (mem_closedBall_zero_iff.mp h.2)
    dsimp only [F_raw]; rw [norm_div, div_le_iff₀ hw_pos]
    have htri := norm_sub_le_norm_sub_add_norm_sub (g (Y h w)) (g (P (lam * w.1))) (P w.1)
    have hlip_s : ‖g (Y h w) - g (P (lam * w.1))‖ ≤ q * M_v * ‖w.1‖ := by
      calc
        ‖g (Y h w) - g (P (lam * w.1))‖ ≤ (1 + ε) * ‖Y h w - P (lam * w.1)‖ :=
          hg_lip _ (hY_mem h w) _ (hB_ball w.1 w.2 (mem_closedBall_self (by positivity)))
        _ = (1 + ε) * (‖lam‖ * ‖w.1‖ * ‖h.1 (scaleMap w)‖) := by simp [Y, mul_assoc]
        _ ≤ (1 + ε) * (‖lam‖ * ‖w.1‖ * M_v) := by gcongr
        _ = q * M_v * ‖w.1‖ := by dsimp only [q]; ring
    nlinarith [hbase w.1 w.2, hMv_eq]
  let T : S_ball → S_ball := fun h ↦
    ⟨BoundedContinuousFunction.ofNormedAddCommGroup (F_raw h) (hF_cont h) M_v (hF_bound h),
      mem_closedBall_zero_iff.mpr <| BoundedContinuousFunction.norm_ofNormedAddCommGroup_le
        (hF_cont h) hMv_pos.le (hF_bound h)⟩
  let K : NNReal := ⟨q, hq_pos.le⟩
  have hT_lip : LipschitzWith K T := LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ by
    change dist (T h₁).1 (T h₂).1 ≤ q * dist h₁.1 h₂.1
    rw [dist_eq_norm, dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun w ↦ ?_
    have hw_pos : 0 < ‖w.1‖ := norm_pos_iff.mpr (hW_ne w.1 w.2)
    change ‖F_raw h₁ w - F_raw h₂ w‖ ≤ q * ‖h₁.1 - h₂.1‖
    rw [show F_raw h₁ w - F_raw h₂ w = (g (Y h₁ w) - g (Y h₂ w)) / w.1 by dsimp [F_raw]; ring,
      norm_div, div_le_iff₀ hw_pos]
    have hdY : Y h₁ w - Y h₂ w = (lam * w.1) * ((h₁.1 - h₂.1) (scaleMap w)) := by
      simp only [Y, FunLike.coe_sub, Pi.sub_apply]; ring
    calc
      ‖g (Y h₁ w) - g (Y h₂ w)‖ ≤ (1 + ε) * ‖Y h₁ w - Y h₂ w‖ :=
        hg_lip _ (hY_mem h₁ w) _ (hY_mem h₂ w)
      _ = (1 + ε) * (‖lam‖ * ‖w.1‖ * ‖(h₁.1 - h₂.1) (scaleMap w)‖) := by
          rw [hdY, norm_mul, norm_mul, mul_assoc]
      _ ≤ (1 + ε) * (‖lam‖ * ‖w.1‖ * ‖h₁.1 - h₂.1‖) := by
          gcongr; exact (h₁.1 - h₂.1).norm_coe_le_norm _
      _ = q * ‖h₁.1 - h₂.1‖ * ‖w.1‖ := by dsimp only [q]; ring
  have hT_contr : ContractingWith K T := ⟨hq_lt, hT_lip⟩
  let z₀ : S_ball := ⟨0, mem_closedBall_zero_iff.mpr (by simpa using hMv_pos.le)⟩
  have : Nonempty S_ball := ⟨z₀⟩
  let h_star : S_ball := ContractingWith.fixedPoint T hT_contr
  have hh_fix : T h_star = h_star := hT_contr.fixedPoint_isFixedPt
  have hdist_z0 : dist z₀ (T z₀) ≤ 2 * b := by
    change dist (0 : BoundedContinuousFunction W ℂ) (T z₀).1 ≤ 2 * b; rw [dist_zero_left]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun w ↦ ?_
    change ‖F_raw z₀ w‖ ≤ 2 * b; dsimp only [F_raw, Y, z₀]
    simp only [FunLike.coe_zero, Pi.zero_apply, mul_zero, add_zero]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hW_ne w.1 w.2))]; exact hbase w.1 w.2
  refine ⟨h_star.1, mem_closedBall_zero_iff.mp h_star.2,
    fun w ↦ (congr_arg (fun s : S_ball ↦ s.1 w) hh_fix).symm, fun h' hh'_le hh'_eq ↦ ?_, ?_⟩
  · let s' : S_ball := ⟨h', mem_closedBall_zero_iff.mpr hh'_le⟩
    have hs'_fix : T s' = s' := by ext w; exact (hh'_eq w).symm
    exact congr_arg Subtype.val (hT_contr.fixedPoint_unique hs'_fix)
  · refine ⟨fun s ↦ ⟨(T ⟨s.1, mem_closedBall_zero_iff.mpr s.2⟩).1,
        mem_closedBall_zero_iff.mp (T ⟨s.1, mem_closedBall_zero_iff.mpr s.2⟩).2⟩,
      ⟨0, by simpa using hMv_pos.le⟩, rfl, fun _ _ ↦ rfl, fun n w ↦ ?_⟩
    let T_sub : {h : BoundedContinuousFunction W ℂ // ‖h‖ ≤ M_v} →
        {h : BoundedContinuousFunction W ℂ // ‖h‖ ≤ M_v} :=
      fun s ↦ ⟨(T ⟨s.1, mem_closedBall_zero_iff.mpr s.2⟩).1,
        mem_closedBall_zero_iff.mp (T ⟨s.1, mem_closedBall_zero_iff.mpr s.2⟩).2⟩
    have hit : ∀ k, (T_sub^[k] ⟨0, by simpa using hMv_pos.le⟩).1 = (T^[k] z₀).1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        simp only [Function.iterate_succ_apply', T_sub]
        exact congr_arg (fun s : S_ball ↦ (T s).1) (Subtype.ext ih)
    rw [hit n]
    have h1 : ‖(T^[n] z₀).1 w - h_star.1 w‖ ≤ dist (T^[n] z₀) h_star := by
      simpa [Subtype.dist_eq, dist_eq_norm] using ((T^[n] z₀).1 - h_star.1).norm_coe_le_norm w
    refine h1.trans ((hT_contr.apriori_dist_iterate_fixedPoint_le z₀ n).trans ?_)
    change dist z₀ (T z₀) * q ^ n / (1 - q) ≤ M_v * q ^ n
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdist_z0 (pow_nonneg hq_pos.le n))
      h1q_pos.le).trans_eq (by dsimp only [M_v]; ring)

/-- Weighted Banach fixed-point construction of the alternative Schröder function on any
`lam`-invariant subset `W ⊆ sphereSchroderDomain lam` with `‖w‖ ≤ δ ≤ min (1 / 16) (r_A / (96 * b))`
along which `sphereSchroder lam f w` stays inside the escaping contraction region `A` where
`‖f u‖ ≤ b * ‖deriv f u‖` for `R ≤ ‖u‖` and `ball (sphereSchroder lam f w) r_A ⊆ A`. -/
theorem alternativeSchroder_exists_of_invariant_domain
    {f g : ℂ → ℂ} {lam : ℂ} {b R r_A δ ε : ℝ} {W A B_dom : Set ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hrA : 0 < r_A)
    (hbound : ∀ u ∈ A, R ≤ ‖u‖ → ‖f u‖ ≤ b * ‖deriv f u‖)
    (hlam_pos : 0 < ‖lam‖) (hδ_le : δ ≤ min (1 / 16) (r_A / (96 * b)))
    (hε_nonneg : 0 ≤ ε) (hq_lt : (1 + ε) * ‖lam‖ < 1)
    (hW_dom : W ⊆ sphereSchroderDomain lam)
    (hW_norm : ∀ w ∈ W, ‖w‖ ≤ δ)
    (hW_inv : MapsTo (fun w ↦ lam * w) W W)
    (hg_cont : ContinuousOn g B_dom)
    (hg_left : ∀ u ∈ A, g (f u) = u)
    (hg_right : ∀ y ∈ B_dom, f (g y) = y)
    (hg_lip : ∀ u ∈ B_dom, ∀ u' ∈ B_dom, ‖g u - g u'‖ ≤ (1 + ε) * ‖u - u'‖)
    (hP_norm : ∀ w ∈ W, R + r_A ≤ ‖sphereSchroder lam f w‖)
    (hA_cauchy : ∀ w ∈ W, ball (sphereSchroder lam f w) r_A ⊆ A)
    (hfP_ne : ∀ w ∈ W, f (sphereSchroder lam f w) ≠ 0)
    (hA_ball : ∀ w ∈ W,
      closedBall (sphereSchroder lam f w) ((2 * b / (1 - (1 + ε) * ‖lam‖)) * ‖w‖) ⊆ A)
    (hB_ball : ∀ w ∈ W,
      closedBall (sphereSchroder lam f (lam * w))
        ((2 * b / (1 - (1 + ε) * ‖lam‖)) * ‖lam * w‖) ⊆ B_dom) :
    let M_v := 2 * b / (1 - (1 + ε) * ‖lam‖)
    ∃ v : ℂ → ℂ,
      ContinuousOn v W ∧
      (∀ w ∈ W, ‖v w‖ ≤ M_v * ‖w‖) ∧
      (∀ w ∈ W, v w = g (sphereSchroder lam f (lam * w) + v (lam * w)) - sphereSchroder lam f w) ∧
      (∀ v' : ℂ → ℂ, ContinuousOn v' W → (∀ w ∈ W, ‖v' w‖ ≤ M_v * ‖w‖) →
        (∀ w ∈ W,
          v' w = g (sphereSchroder lam f (lam * w) + v' (lam * w)) - sphereSchroder lam f w) →
        EqOn v' v W) ∧
      (∀ n : ℕ, ∀ w ∈ W, ‖sphereSchroderPerturb lam f g n w‖ ≤ M_v * ‖w‖) ∧
      (∀ n : ℕ, ∀ w ∈ W,
        ‖sphereSchroderPerturb lam f g n w - v w‖ ≤ M_v * ((1 + ε) * ‖lam‖) ^ n * ‖w‖) ∧
      TendstoUniformlyOn (sphereSchroderPerturb lam f g) v atTop W ∧
      ContinuousOn (fun w ↦ sphereSchroder lam f w + v w) W ∧
      MapsTo (fun w ↦ sphereSchroder lam f w + v w) W A ∧
      (∀ w ∈ W,
        sphereSchroder lam f (lam * w) + v (lam * w) =
          f (sphereSchroder lam f w + v w)) := by
  classical
  set q : ℝ := (1 + ε) * ‖lam‖
  have hq_pos : 0 < q := mul_pos (by linarith) hlam_pos
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt
  have hlam_lt : ‖lam‖ < 1 := by nlinarith
  set M_v : ℝ := 2 * b / (1 - q)
  have hMv_pos : 0 < M_v := div_pos (by positivity) h1q_pos
  have h2b_le_Mv : 2 * b ≤ M_v := by rw [le_div_iff₀ h1q_pos]; nlinarith
  have hP_cont : ContinuousOn (sphereSchroder lam f) W :=
    ((sphereSchroder_tendstoLocallyUniformlyOn_and_differentiableOn
      hf hlam_pos hlam_lt).2.1.mono hW_dom).continuousOn
  have hbase : ∀ w ∈ W, ‖g (sphereSchroder lam f (lam * w)) - sphereSchroder lam f w‖ ≤
      2 * b * ‖w‖ := fun w hw ↦ by
    have hsub_A : closedBall (sphereSchroder lam f w) (2 * b * ‖w‖) ⊆ A :=
      (closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_right h2b_le_Mv (norm_nonneg w))).trans (hA_ball w hw)
    exact (sphereSchroder_local_inv_sub_bound_on hf hb hrA hbound hlam_pos hlam_lt
      (hW_dom hw) ((hW_norm w hw).trans hδ_le) (hP_norm w hw) (hA_cauchy w hw) (hfP_ne w hw)
      (fun z hz ↦ hg_left z (hsub_A hz))).2
  obtain ⟨h_star, hh_star_le, hh_fix, hh_uniq, T, z₀, hz₀_zero, hT_app, hT_rate⟩ :=
    exists_weighted_contraction_fixedPoint hb hlam_pos hε_nonneg hq_lt
      (fun _ hw ↦ (mem_sphereSchroderDomain_iff.mp (hW_dom hw)).1) hW_inv hP_cont hg_cont hg_lip
      hbase hB_ball
  have hiter_eq : ∀ (n : ℕ) (w : W),
      sphereSchroderPerturb lam f g n w.1 = w.1 * (T^[n] z₀).1 w := by
    intro n; induction n with
    | zero => intro w; simp [hz₀_zero]
    | succ n ih =>
      intro w
      rw [Function.iterate_succ_apply' T n z₀, hT_app,
        mul_div_cancel₀ _ (mem_sphereSchroderDomain_iff.mp (hW_dom w.2)).1,
        ← ih ⟨lam * w.1, hW_inv w.2⟩, sphereSchroderPerturb_succ]
  let v : ℂ → ℂ := fun w ↦ if hw : w ∈ W then w * h_star ⟨w, hw⟩ else 0
  have hv_apply : ∀ w (hw : w ∈ W), v w = w * h_star ⟨w, hw⟩ := fun w hw ↦ by simp [v, hw]
  have hv_cont : ContinuousOn v W := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show W.domRestrict v = fun w : W ↦ w.1 * h_star w by ext w; exact hv_apply w.1 w.2]
    exact continuous_subtype_val.mul h_star.continuous
  have hv_bound : ∀ w ∈ W, ‖v w‖ ≤ M_v * ‖w‖ := fun w hw ↦ by
    rw [hv_apply w hw, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((h_star.norm_coe_le_norm _).trans hh_star_le) (norm_nonneg w)
  have hv_fix : ∀ w ∈ W,
      v w = g (sphereSchroder lam f (lam * w) + v (lam * w)) - sphereSchroder lam f w := by
    intro w hw
    rw [hv_apply w hw, hh_fix ⟨w, hw⟩,
      mul_div_cancel₀ _ (mem_sphereSchroderDomain_iff.mp (hW_dom hw)).1,
      hv_apply (lam * w) (hW_inv hw)]
  have hv_uniq : ∀ v' : ℂ → ℂ, ContinuousOn v' W → (∀ w ∈ W, ‖v' w‖ ≤ M_v * ‖w‖) →
      (∀ w ∈ W,
        v' w = g (sphereSchroder lam f (lam * w) + v' (lam * w)) - sphereSchroder lam f w) →
      EqOn v' v W := by
    intro v' hv'_c hv'_b hv'_eq
    have hh'_c : Continuous (fun w : W ↦ v' w.1 / w.1) :=
      (hv'_c.comp_continuous continuous_subtype_val fun w ↦ w.2).div
        continuous_subtype_val fun w ↦ (mem_sphereSchroderDomain_iff.mp (hW_dom w.2)).1
    have hh'_b : ∀ w : W, ‖v' w.1 / w.1‖ ≤ M_v := fun w ↦ by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (mem_sphereSchroderDomain_iff.mp (hW_dom w.2)).1)]
      exact hv'_b w.1 w.2
    let h' := BoundedContinuousFunction.ofNormedAddCommGroup _ hh'_c M_v hh'_b
    have hh'_eq : h' = h_star := hh_uniq h'
      (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hh'_c hMv_pos.le hh'_b) fun w ↦ by
        change v' w.1 / w.1 = _
        have hlw : (lam * w.1) * (v' (lam * w.1) / (lam * w.1)) = v' (lam * w.1) :=
          mul_div_cancel₀ _ (mem_sphereSchroderDomain_iff.mp (hW_dom (hW_inv w.2))).1
        change v' w.1 / w.1 = (g (sphereSchroder lam f (lam * w.1) +
          (lam * w.1) * (v' (lam * w.1) / (lam * w.1))) - sphereSchroder lam f w.1) / w.1
        rw [hlw, ← hv'_eq w.1 w.2]
    intro w hw
    have hval : v' w / w = h_star ⟨w, hw⟩ := congr_arg (fun s ↦ s ⟨w, hw⟩) hh'_eq
    rw [hv_apply w hw, ← hval,
      mul_div_cancel₀ _ (mem_sphereSchroderDomain_iff.mp (hW_dom hw)).1]
  have hpert_bdd : ∀ n : ℕ, ∀ w ∈ W, ‖sphereSchroderPerturb lam f g n w‖ ≤ M_v * ‖w‖ := by
    intro n w hw; rw [hiter_eq n ⟨w, hw⟩, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (((T^[n] z₀).1.norm_coe_le_norm _).trans (T^[n] z₀).2) (norm_nonneg w)
  have hpert_rate : ∀ n : ℕ, ∀ w ∈ W,
      ‖sphereSchroderPerturb lam f g n w - v w‖ ≤ M_v * q ^ n * ‖w‖ := fun n w hw ↦ by
    rw [hiter_eq n ⟨w, hw⟩, hv_apply w hw, ← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hT_rate n ⟨w, hw⟩) (norm_nonneg w)).trans_eq (by ring)
  have hunif : TendstoUniformlyOn (sphereSchroderPerturb lam f g) v atTop W := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε_u hε_u
    have hpow : Tendsto (fun n : ℕ ↦ M_v * (1 / 16) * q ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).const_mul (M_v * (1 / 16))
    filter_upwards [hpow.eventually (Iio_mem_nhds hε_u)] with n hn w hw
    rw [dist_eq_norm, norm_sub_rev]
    have hw16 : ‖w‖ ≤ 1 / 16 := (hW_norm w hw).trans (hδ_le.trans (min_le_left _ _))
    exact ((hpert_rate n w hw).trans (mul_le_mul_of_nonneg_left hw16
      (by positivity))).trans_lt (by linarith)
  refine ⟨v, hv_cont, hv_bound, hv_fix, hv_uniq, hpert_bdd, hpert_rate, hunif,
    hP_cont.add hv_cont, fun w hw ↦ hA_ball w hw (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hv_bound w hw),
    fun w hw ↦ ?_⟩
  rw [show sphereSchroder lam f w + v w = g (sphereSchroder lam f (lam * w) + v (lam * w)) by
    rw [hv_fix w hw, add_sub_cancel]]
  exact (hg_right _ <| hB_ball w hw <| by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hv_bound _ (hW_inv hw)).symm

/-- Holomorphic variant of `alternativeSchroder_exists_of_invariant_domain`: when the
`lam`-invariant domain `W` is open and `g` is holomorphic (`DifferentiableOn ℂ g B_dom`), both
the perturbation `v` and the alternative Schröder function `Φ = sphereSchroder lam f + v` are
holomorphic (`DifferentiableOn ℂ`) on `W`. -/
theorem alternativeSchroder_differentiableOn_of_isOpen
    {f g : ℂ → ℂ} {lam : ℂ} {b R r_A δ ε : ℝ} {W A B_dom : Set ℂ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hrA : 0 < r_A)
    (hbound : ∀ u ∈ A, R ≤ ‖u‖ → ‖f u‖ ≤ b * ‖deriv f u‖)
    (hlam_pos : 0 < ‖lam‖) (hδ_le : δ ≤ min (1 / 16) (r_A / (96 * b)))
    (hε_nonneg : 0 ≤ ε) (hq_lt : (1 + ε) * ‖lam‖ < 1)
    (hW_open : IsOpen W)
    (hW_dom : W ⊆ sphereSchroderDomain lam)
    (hW_norm : ∀ w ∈ W, ‖w‖ ≤ δ)
    (hW_inv : MapsTo (fun w ↦ lam * w) W W)
    (hg_diff : DifferentiableOn ℂ g B_dom)
    (hg_left : ∀ u ∈ A, g (f u) = u)
    (hg_right : ∀ y ∈ B_dom, f (g y) = y)
    (hg_lip : ∀ u ∈ B_dom, ∀ u' ∈ B_dom, ‖g u - g u'‖ ≤ (1 + ε) * ‖u - u'‖)
    (hP_norm : ∀ w ∈ W, R + r_A ≤ ‖sphereSchroder lam f w‖)
    (hA_cauchy : ∀ w ∈ W, ball (sphereSchroder lam f w) r_A ⊆ A)
    (hfP_ne : ∀ w ∈ W, f (sphereSchroder lam f w) ≠ 0)
    (hA_ball : ∀ w ∈ W,
      closedBall (sphereSchroder lam f w) ((2 * b / (1 - (1 + ε) * ‖lam‖)) * ‖w‖) ⊆ A)
    (hB_ball : ∀ w ∈ W,
      closedBall (sphereSchroder lam f (lam * w))
        ((2 * b / (1 - (1 + ε) * ‖lam‖)) * ‖lam * w‖) ⊆ B_dom) :
    let M_v := 2 * b / (1 - (1 + ε) * ‖lam‖)
    ∃ v : ℂ → ℂ,
      DifferentiableOn ℂ v W ∧
      (∀ w ∈ W, ‖v w‖ ≤ M_v * ‖w‖) ∧
      (∀ w ∈ W, v w = g (sphereSchroder lam f (lam * w) + v (lam * w)) - sphereSchroder lam f w) ∧
      (∀ v' : ℂ → ℂ, ContinuousOn v' W → (∀ w ∈ W, ‖v' w‖ ≤ M_v * ‖w‖) →
        (∀ w ∈ W,
          v' w = g (sphereSchroder lam f (lam * w) + v' (lam * w)) - sphereSchroder lam f w) →
        EqOn v' v W) ∧
      (∀ n : ℕ, DifferentiableOn ℂ (sphereSchroderPerturb lam f g n) W) ∧
      TendstoUniformlyOn (sphereSchroderPerturb lam f g) v atTop W ∧
      DifferentiableOn ℂ (fun w ↦ sphereSchroder lam f w + v w) W ∧
      MapsTo (fun w ↦ sphereSchroder lam f w + v w) W A ∧
      (∀ w ∈ W,
        sphereSchroder lam f (lam * w) + v (lam * w) =
          f (sphereSchroder lam f w + v w)) := by
  have hlam_lt : ‖lam‖ < 1 := by nlinarith
  obtain ⟨v, _, hv_bound, hv_fix, hv_uniq, hpert_bdd, _, hunif, _, hΦ_maps, hΦ_eq⟩ :=
    alternativeSchroder_exists_of_invariant_domain hf hb hrA hbound hlam_pos hδ_le hε_nonneg hq_lt
      hW_dom hW_norm hW_inv hg_diff.continuousOn hg_left hg_right hg_lip hP_norm hA_cauchy hfP_ne
      hA_ball hB_ball
  have hpert_mem : ∀ n : ℕ, ∀ w ∈ W,
      sphereSchroder lam f (lam * w) + sphereSchroderPerturb lam f g n (lam * w) ∈ B_dom := by
    intro n w hw
    refine hB_ball w hw ?_
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hpert_bdd n (lam * w) (hW_inv hw)
  have hpert_diff : ∀ n : ℕ, DifferentiableOn ℂ (sphereSchroderPerturb lam f g n) W :=
    sphereSchroderPerturb_differentiableOn hf hlam_pos hlam_lt hW_dom hW_inv hg_diff hpert_mem
  have hv_diff : DifferentiableOn ℂ v W :=
    hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall hpert_diff) hW_open
  have hP_diff : DifferentiableOn ℂ (sphereSchroder lam f) W :=
    (sphereSchroder_tendstoLocallyUniformlyOn_and_differentiableOn hf hlam_pos hlam_lt).2.1.mono
      hW_dom
  exact ⟨v, hv_diff, hv_bound, hv_fix, hv_uniq, hpert_diff, hunif, hP_diff.add hv_diff, hΦ_maps,
    hΦ_eq⟩

/-- Joint uniform convergence in `(lam, w)` for `alternativeSchroder_exists_of_invariant_domain`:
if `lam` varies over a parameter set `Λ` with `(1 + ε) * ‖lam‖ ≤ q₀ < 1` and each `W lam`
satisfies the invariant-domain hypotheses, then `sphereSchroderPerturb p.1 f g n p.2` converges
uniformly on `{p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ W p.1}` to `p ↦ v p.1 p.2`. -/
theorem alternativeSchroder_tendstoUniformlyOn_param
    {f g : ℂ → ℂ} {Λ : Set ℂ} {W : ℂ → Set ℂ} {A B_dom : Set ℂ} {b R r_A δ ε q₀ : ℝ}
    (hf : Differentiable ℂ f) (hb : 0 < b) (hrA : 0 < r_A)
    (hbound : ∀ u ∈ A, R ≤ ‖u‖ → ‖f u‖ ≤ b * ‖deriv f u‖)
    (hq₀_lt : q₀ < 1) (hδ_le : δ ≤ min (1 / 16) (r_A / (96 * b))) (hε_nonneg : 0 ≤ ε)
    (hΛ_pos : ∀ lam ∈ Λ, 0 < ‖lam‖)
    (hΛ_contr : ∀ lam ∈ Λ, (1 + ε) * ‖lam‖ ≤ q₀)
    (hW_dom : ∀ lam ∈ Λ, W lam ⊆ sphereSchroderDomain lam)
    (hW_norm : ∀ lam ∈ Λ, ∀ w ∈ W lam, ‖w‖ ≤ δ)
    (hW_inv : ∀ lam ∈ Λ, MapsTo (fun w ↦ lam * w) (W lam) (W lam))
    (hg_cont : ContinuousOn g B_dom)
    (hg_left : ∀ u ∈ A, g (f u) = u)
    (hg_right : ∀ y ∈ B_dom, f (g y) = y)
    (hg_lip : ∀ u ∈ B_dom, ∀ u' ∈ B_dom, ‖g u - g u'‖ ≤ (1 + ε) * ‖u - u'‖)
    (hP_norm : ∀ lam ∈ Λ, ∀ w ∈ W lam, R + r_A ≤ ‖sphereSchroder lam f w‖)
    (hA_cauchy : ∀ lam ∈ Λ, ∀ w ∈ W lam, ball (sphereSchroder lam f w) r_A ⊆ A)
    (hfP_ne : ∀ lam ∈ Λ, ∀ w ∈ W lam, f (sphereSchroder lam f w) ≠ 0)
    (hA_ball : ∀ lam ∈ Λ, ∀ w ∈ W lam,
      closedBall (sphereSchroder lam f w) ((2 * b / (1 - (1 + ε) * ‖lam‖)) * ‖w‖) ⊆ A)
    (hB_ball : ∀ lam ∈ Λ, ∀ w ∈ W lam,
      closedBall (sphereSchroder lam f (lam * w))
        ((2 * b / (1 - (1 + ε) * ‖lam‖)) * ‖lam * w‖) ⊆ B_dom) :
    ∃ v : ℂ → ℂ → ℂ,
      (∀ lam ∈ Λ,
        let M_v := 2 * b / (1 - (1 + ε) * ‖lam‖)
        ContinuousOn (v lam) (W lam) ∧
        (∀ w ∈ W lam, ‖v lam w‖ ≤ M_v * ‖w‖) ∧
        (∀ w ∈ W lam,
          v lam w = g (sphereSchroder lam f (lam * w) + v lam (lam * w)) - sphereSchroder lam f w) ∧
        ContinuousOn (fun w ↦ sphereSchroder lam f w + v lam w) (W lam) ∧
        MapsTo (fun w ↦ sphereSchroder lam f w + v lam w) (W lam) A ∧
        (∀ w ∈ W lam,
          sphereSchroder lam f (lam * w) + v lam (lam * w) =
            f (sphereSchroder lam f w + v lam w))) ∧
      TendstoUniformlyOn
        (fun (n : ℕ) (p : ℂ × ℂ) ↦ sphereSchroderPerturb p.1 f g n p.2)
        (fun p ↦ v p.1 p.2) atTop {p : ℂ × ℂ | p.1 ∈ Λ ∧ p.2 ∈ W p.1} := by
  classical
  have hsingle : ∀ lam ∈ Λ,
      ∃ v_lam : ℂ → ℂ,
        ContinuousOn v_lam (W lam) ∧
        (∀ w ∈ W lam, ‖v_lam w‖ ≤ (2 * b / (1 - (1 + ε) * ‖lam‖)) * ‖w‖) ∧
        (∀ w ∈ W lam,
          v_lam w = g (sphereSchroder lam f (lam * w) + v_lam (lam * w)) -
            sphereSchroder lam f w) ∧
        (∀ n : ℕ, ∀ w ∈ W lam,
          ‖sphereSchroderPerturb lam f g n w - v_lam w‖ ≤
            (2 * b / (1 - (1 + ε) * ‖lam‖)) * ((1 + ε) * ‖lam‖) ^ n * ‖w‖) ∧
        ContinuousOn (fun w ↦ sphereSchroder lam f w + v_lam w) (W lam) ∧
        MapsTo (fun w ↦ sphereSchroder lam f w + v_lam w) (W lam) A ∧
        (∀ w ∈ W lam,
          sphereSchroder lam f (lam * w) + v_lam (lam * w) =
            f (sphereSchroder lam f w + v_lam w)) := by
    intro lam hlam
    obtain ⟨v_lam, hv_cont, hv_bound, hv_fix, _, _, hpert_rate, _, hΦ_cont, hΦ_maps, hΦ_eq⟩ :=
      alternativeSchroder_exists_of_invariant_domain hf hb hrA hbound (hΛ_pos lam hlam) hδ_le
        hε_nonneg ((hΛ_contr lam hlam).trans_lt hq₀_lt) (hW_dom lam hlam) (hW_norm lam hlam)
        (hW_inv lam hlam) hg_cont hg_left hg_right hg_lip (hP_norm lam hlam) (hA_cauchy lam hlam)
        (hfP_ne lam hlam) (hA_ball lam hlam) (hB_ball lam hlam)
    exact ⟨v_lam, hv_cont, hv_bound, hv_fix, hpert_rate, hΦ_cont, hΦ_maps, hΦ_eq⟩
  let v : ℂ → ℂ → ℂ := fun lam ↦ if hlam : lam ∈ Λ then (hsingle lam hlam).choose else 0
  refine ⟨v, fun lam hlam ↦ ?_, ?_⟩
  · obtain ⟨hv_c, hv_b, hv_f, _, hΦ_c, hΦ_m, hΦ_e⟩ := (hsingle lam hlam).choose_spec
    have hv_eq : v lam = (hsingle lam hlam).choose := by simp [v, hlam]
    rw [hv_eq]
    exact ⟨hv_c, hv_b, hv_f, hΦ_c, hΦ_m, hΦ_e⟩
  · set q_sup : ℝ := max q₀ 0
    have hq_sup_nn : 0 ≤ q_sup := le_max_right _ _
    have hq_sup_lt : q_sup < 1 := max_lt hq₀_lt zero_lt_one
    set M_sup : ℝ := 2 * b / (1 - q_sup)
    have hM_sup_nn : 0 ≤ M_sup := div_nonneg (by positivity) (sub_pos.mpr hq_sup_lt).le
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε_u hε_u
    have hpow : Tendsto (fun n : ℕ ↦ M_sup * (1 / 16) * q_sup ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_sup_nn hq_sup_lt).const_mul
        (M_sup * (1 / 16))
    filter_upwards [hpow.eventually (Iio_mem_nhds hε_u)] with n hn p hp
    rcases hp with ⟨hlam, hw⟩
    obtain ⟨_, _, _, hpert_rate, _, _, _⟩ := (hsingle p.1 hlam).choose_spec
    have hv_eq : v p.1 p.2 = (hsingle p.1 hlam).choose p.2 := by simp [v, hlam]
    have hq_le : (1 + ε) * ‖p.1‖ ≤ q_sup := (hΛ_contr p.1 hlam).trans (le_max_left _ _)
    have hq_nn : 0 ≤ (1 + ε) * ‖p.1‖ := mul_nonneg (by linarith) (norm_nonneg _)
    have hM_le : 2 * b / (1 - (1 + ε) * ‖p.1‖) ≤ M_sup :=
      div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr hq_sup_lt) (by linarith)
    have hpow_le : ((1 + ε) * ‖p.1‖) ^ n ≤ q_sup ^ n := pow_le_pow_left₀ hq_nn hq_le n
    have hw16 : ‖p.2‖ ≤ 1 / 16 := (hW_norm p.1 hlam p.2 hw).trans (hδ_le.trans (min_le_left _ _))
    rw [dist_eq_norm, norm_sub_rev, hv_eq]
    calc
      ‖sphereSchroderPerturb p.1 f g n p.2 - (hsingle p.1 hlam).choose p.2‖
        ≤ (2 * b / (1 - (1 + ε) * ‖p.1‖)) * ((1 + ε) * ‖p.1‖) ^ n * ‖p.2‖ :=
          hpert_rate n p.2 hw
      _ ≤ M_sup * q_sup ^ n * (1 / 16) := by gcongr
      _ = M_sup * (1 / 16) * q_sup ^ n := by ring
      _ < ε_u := by linarith

/-! ### 4. Punctured-Disk Counterexample and Positive-Real-Ray Instantiation on $\exp$ -/

private lemma isPreconnected_thickening {K : Set ℂ} {ε : ℝ}
    (hK : IsPreconnected K) (hε : 0 < ε) : IsPreconnected (thickening ε K) := by
  intro u v hu hv hTuv hTu hTv
  have hKT : K ⊆ thickening ε K := self_subset_thickening hε K
  have hball_sub : ∀ x ∈ K, ball x ε ⊆ thickening ε K := fun x hx z hz ↦
    mem_thickening_iff.mpr ⟨x, hx, hz⟩
  by_cases hKu : (K ∩ u).Nonempty
  · by_cases hKv : (K ∩ v).Nonempty
    · exact (hK u v hu hv (hKT.trans hTuv) hKu hKv).mono (inter_subset_inter_left _ hKT)
    · have hK_sub_u : K ⊆ u := fun x hx ↦
        (hTuv (hKT hx)).resolve_right fun hxv ↦ hKv ⟨x, hx, hxv⟩
      obtain ⟨z, hzT, hzv⟩ := hTv
      obtain ⟨x, hxK, hzx⟩ := mem_thickening_iff.mp hzT
      exact ((convex_ball x ε).isPreconnected u v hu hv ((hball_sub x hxK).trans hTuv)
        ⟨x, mem_ball_self hε, hK_sub_u hxK⟩ ⟨z, hzx, hzv⟩).mono
        (inter_subset_inter_left _ (hball_sub x hxK))
  · have hK_sub_v : K ⊆ v := fun x hx ↦
      (hTuv (hKT hx)).resolve_left fun hxu ↦ hKu ⟨x, hx, hxu⟩
    obtain ⟨z, hzT, hzu⟩ := hTu
    obtain ⟨x, hxK, hzx⟩ := mem_thickening_iff.mp hzT
    exact ((convex_ball x ε).isPreconnected u v hu hv ((hball_sub x hxK).trans hTuv)
      ⟨z, hzx, hzu⟩ ⟨x, mem_ball_self hε, hK_sub_v hxK⟩).mono
      (inter_subset_inter_left _ (hball_sub x hxK))

private lemma deriv_eq_zero_of_im_eq_zero {V : Set ℂ} {Φ : ℂ → ℂ}
    (hV : IsOpen V) (hΦ : DifferentiableOn ℂ Φ V) (him : ∀ w ∈ V, (Φ w).im = 0) :
    ∀ w ∈ V, deriv Φ w = 0 := by
  intro w hw
  have hd : HasDerivAt Φ (deriv Φ w) w := (hΦ.differentiableAt (hV.mem_nhds hw)).hasDerivAt
  have hdir : ∀ dir : ℂ, (deriv Φ w * dir).im = 0 := by
    intro dir
    have hg : HasDerivAt (fun z : ℂ ↦ w + z * dir) dir 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const dir).const_add w
    have hd0 : HasDerivAt Φ (deriv Φ w) (w + (0 : ℂ) * dir) := by simpa using hd
    have hsl := (hd0.comp (0 : ℂ) hg).tendsto_slope_zero
    let rseq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let seq : ℕ → ℂ := fun n ↦ (rseq n : ℂ)
    have hseq0 : Tendsto seq atTop (𝓝 0) := by
      rw [← Complex.ofReal_zero]
      exact (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq_nhds : Tendsto seq atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hseq0, Eventually.of_forall fun n ↦
        mem_compl_singleton_iff.mpr
          (Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Nat.cast_add_one_ne_zero n)))⟩
    have hlim := (Complex.continuous_im.tendsto _).comp (hsl.comp hseq_nhds)
    have hpt0 : Tendsto (fun n : ℕ ↦ w + seq n * dir) atTop (𝓝 w) := by
      simpa using tendsto_const_nhds.add (hseq0.mul_const dir)
    refine tendsto_nhds_unique hlim ((tendsto_const_nhds (x := (0 : ℝ))).congr' ?_)
    filter_upwards [hpt0.eventually (hV.mem_nhds hw)] with n hn
    dsimp only [Function.comp_apply, seq]
    rw [zero_add, zero_mul, add_zero, smul_eq_mul, ← Complex.ofReal_inv, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, him _ hn, him w hw]
    ring
  exact Complex.ext (by simpa using hdir Complex.I) (by simpa using hdir 1)

private lemma exists_preconnected_open_subset_punctured_disk
    {δ : ℝ} {lam : ℂ} (hδ : 0 < δ) (hlam_pos : 0 < ‖lam‖) (hlam_lt : ‖lam‖ < 1) :
    ∃ (T : Set ℂ) (z₀ : ℂ), IsOpen T ∧ IsPreconnected T ∧
      T ⊆ {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < δ ∧ ∀ j : ℕ, w ≠ -lam ^ (j + 1)} ∧
      z₀ ∈ T ∧ lam * z₀ ∈ T := by
  have hlam_ne : lam ≠ 0 := norm_ne_zero_iff.mp hlam_pos.ne'
  obtain ⟨N, hN_δ⟩ := exists_pow_lt_of_lt_one hδ hlam_lt
  let r : ℝ := ‖lam‖ ^ N * (1 + ‖lam‖) / 2
  have hpow_pos : 0 < ‖lam‖ ^ N := pow_pos hlam_pos N
  have hr_gt : ‖lam‖ ^ (N + 1) < r := by dsimp only [r]; rw [pow_succ]; nlinarith
  have hr_lt : r < ‖lam‖ ^ N := by dsimp only [r]; nlinarith
  have hr_pos : 0 < r := lt_trans (pow_pos hlam_pos (N + 1)) hr_gt
  let p_bad : ℂ := -lam ^ (N + 1)
  let U_ann : Set ℂ := {w : ℂ | ‖lam‖ ^ (N + 2) < ‖w‖ ∧ ‖w‖ < ‖lam‖ ^ N ∧ w ≠ p_bad}
  have hU_ann_open : IsOpen U_ann :=
    (isOpen_lt continuous_const continuous_norm).inter
      ((isOpen_lt continuous_norm continuous_const).inter isOpen_ne)
  have hU_ann_sub : U_ann ⊆ {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < δ ∧ ∀ j : ℕ, w ≠ -lam ^ (j + 1)} := by
    intro w ⟨hw_lo, hw_hi, hw_ne_bad⟩
    refine ⟨lt_trans (pow_pos hlam_pos (N + 2)) hw_lo, lt_trans hw_hi hN_δ, fun j hj_eq ↦ ?_⟩
    rcases lt_trichotomy j N with hj_lt | rfl | hj_gt
    · have hle : ‖lam‖ ^ N ≤ ‖w‖ := by
        rw [hj_eq, norm_neg, norm_pow]
        exact pow_le_pow_of_le_one hlam_pos.le hlam_lt.le (by omega)
      linarith
    · exact hw_ne_bad hj_eq
    · have hle : ‖w‖ ≤ ‖lam‖ ^ (N + 2) := by
        rw [hj_eq, norm_neg, norm_pow]
        exact pow_le_pow_of_le_one hlam_pos.le hlam_lt.le (by omega)
      linarith
  let γ : ℂ → ℝ → ℂ := fun u t ↦ u * (r : ℂ) * Complex.exp ((t : ℂ) * Complex.log lam)
  have hγ_norm : ∀ u : ℂ, ‖u‖ = 1 → ∀ t : ℝ, ‖γ u t‖ = r * Real.exp (t * Real.log ‖lam‖) := by
    intro u hu t
    dsimp only [γ]
    rw [norm_mul, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
      Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.log_re]
  have hlog_neg : Real.log ‖lam‖ < 0 := Real.log_neg hlam_pos hlam_lt
  have hexists_u : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ u t ≠ p_bad := by
    by_contra hnone
    push Not at hnone
    obtain ⟨t₁, _, ht₁_eq⟩ := hnone 1 norm_one
    obtain ⟨t₂, _, ht₂_eq⟩ := hnone Complex.I Complex.norm_I
    have hn1 : r * Real.exp (t₁ * Real.log ‖lam‖) = ‖p_bad‖ := by
      rw [← hγ_norm 1 norm_one t₁, ht₁_eq]
    have hn2 : r * Real.exp (t₂ * Real.log ‖lam‖) = ‖p_bad‖ := by
      rw [← hγ_norm Complex.I Complex.norm_I t₂, ht₂_eq]
    have ht_eq : t₁ = t₂ := mul_right_cancel₀ hlog_neg.ne
      (Real.exp_injective (mul_left_cancel₀ hr_pos.ne' (hn1.trans hn2.symm)))
    have hrel : γ Complex.I t₁ = Complex.I * γ 1 t₁ := by dsimp only [γ]; ring
    rw [← ht_eq, hrel, ht₁_eq] at ht₂_eq
    have hp_ne : p_bad ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ hlam_ne)
    have hI1 : Complex.I = 1 := mul_right_cancel₀ hp_ne (by simpa using ht₂_eq)
    simpa using congr_arg Complex.im hI1
  obtain ⟨u, hu_norm, hu_avoid⟩ := hexists_u
  have hγ_cont : Continuous (γ u) :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul
      continuous_const))
  let K : Set ℂ := γ u '' Icc (0 : ℝ) 1
  have hK_sub : K ⊆ U_ann := by
    rintro _ ⟨t, ht, rfl⟩
    have hexp_lo : ‖lam‖ ≤ Real.exp (t * Real.log ‖lam‖) := by
      calc
        ‖lam‖ = Real.exp (Real.log ‖lam‖) := (Real.exp_log hlam_pos).symm
        _ ≤ Real.exp (t * Real.log ‖lam‖) := Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hexp_hi : Real.exp (t * Real.log ‖lam‖) ≤ 1 := by
      rw [← Real.exp_zero, Real.exp_le_exp]; nlinarith [ht.1]
    refine ⟨?_, ?_, hu_avoid t ht⟩
    · rw [hγ_norm u hu_norm t]
      have hlam_r : ‖lam‖ ^ (N + 2) < r * ‖lam‖ := by
        have : ‖lam‖ ^ (N + 2) = ‖lam‖ ^ (N + 1) * ‖lam‖ := pow_succ _ _
        rw [this]
        exact mul_lt_mul_of_pos_right hr_gt hlam_pos
      exact lt_of_lt_of_le hlam_r (mul_le_mul_of_nonneg_left hexp_lo hr_pos.le)
    · rw [hγ_norm u hu_norm t]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hr_pos.le hexp_hi) hr_lt
  obtain ⟨ε_th, hε_th, hT_ann⟩ :=
    (isCompact_Icc.image hγ_cont).exists_thickening_subset_open hU_ann_open hK_sub
  have hγ1_eq : γ u 1 = lam * γ u 0 := by
    dsimp only [γ]
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_one, one_mul,
      Complex.exp_log hlam_ne]
    ring
  refine ⟨thickening ε_th K, γ u 0, isOpen_thickening,
    isPreconnected_thickening (isPreconnected_Icc.image (γ u) hγ_cont.continuousOn) hε_th,
    hT_ann.trans hU_ann_sub,
    self_subset_thickening hε_th K (mem_image_of_mem (γ u) (left_mem_Icc.mpr zero_le_one)), ?_⟩
  rw [← hγ1_eq]
  exact self_subset_thickening hε_th K (mem_image_of_mem (γ u) (right_mem_Icc.mpr zero_le_one))

/-- Genuine-carrier counterexample on $f = \exp$, $g = \log$, $b = 2$, and the real escaping ray
$A = \{u \in \mathbb{C} \mid \mathrm{Im}(u) = 0 \wedge 2 \le \mathrm{Re}(u)\}$: all hypotheses on
$(f, b, A, g)$ hold, yet for every $\delta > 0$ and $0 < \|\lambda\| < 1$ there exists no
holomorphic map $\Phi$ on the punctured disk
$\{w \in \mathbb{C} \mid 0 < \|w\| < \delta \wedge \forall j,\ w \neq -\lambda^{j+1}\}$ mapping
into $A$ and satisfying $\Phi(\lambda w) = \exp(\Phi(w))$. -/
theorem alternativeSchroder_counterexample_punctured_disk :
    let f : ℂ → ℂ := Complex.exp
    let g : ℂ → ℂ := Complex.log
    let b : ℝ := 2
    let A : Set ℂ := {u : ℂ | u.im = 0 ∧ 2 ≤ u.re}
    Differentiable ℂ f ∧
    0 < b ∧
    (∀ u ∈ A, ‖f u‖ / ‖deriv f u‖ < b) ∧
    MapsTo f A A ∧
    (∀ u ∈ A, Tendsto (fun n : ℕ ↦ ‖f^[n] u‖) atTop atTop) ∧
    (∀ u ∈ A, g (f u) = u ∧ f (g u) = u) ∧
    (∀ ε > 0, ∃ M > 0, ∀ u ∈ A, ∀ u' ∈ A,
      M ≤ ‖u‖ → M ≤ ‖u'‖ → ‖g u - g u'‖ ≤ (1 + ε) * ‖u - u'‖) ∧
    (∀ (δ : ℝ) (lam : ℂ), 0 < δ → 0 < ‖lam‖ → ‖lam‖ < 1 →
      ¬ ∃ Φ : ℂ → ℂ,
        DifferentiableOn ℂ Φ {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < δ ∧ ∀ j : ℕ, w ≠ -lam ^ (j + 1)} ∧
        MapsTo Φ {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < δ ∧ ∀ j : ℕ, w ≠ -lam ^ (j + 1)} A ∧
        (∀ w ∈ {w : ℂ | 0 < ‖w‖ ∧ ‖w‖ < δ ∧ ∀ j : ℕ, w ≠ -lam ^ (j + 1)},
          Φ (lam * w) = f (Φ w))) := by
  let A : Set ℂ := {u : ℂ | u.im = 0 ∧ 2 ≤ u.re}
  have hA_eq_re : ∀ u ∈ A, (u.re : ℂ) = u := fun u hu ↦ Complex.ext rfl (by simpa using hu.1.symm)
  have hA_maps : MapsTo Complex.exp A A := by
    intro u hu
    rw [← hA_eq_re u hu, ← Complex.ofReal_exp]
    exact ⟨Complex.ofReal_im _, by
      rw [Complex.ofReal_re]; linarith [Real.add_one_le_exp u.re, hu.2]⟩
  have hA_iter : ∀ (n : ℕ), ∀ u ∈ A,
      Complex.exp^[n] u ∈ A ∧ 2 + (n : ℝ) ≤ (Complex.exp^[n] u).re := by
    intro n
    induction n with
    | zero => exact fun u hu ↦ ⟨hu, by simpa using hu.2⟩
    | succ n ih =>
      intro u hu
      obtain ⟨hmem, hre⟩ := ih u hu
      rw [Function.iterate_succ_apply']
      refine ⟨hA_maps hmem, ?_⟩
      rw [← hA_eq_re _ hmem, ← Complex.ofReal_exp, Complex.ofReal_re]
      push_cast; linarith [Real.add_one_le_exp (Complex.exp^[n] u).re]
  refine ⟨Complex.differentiable_exp, by norm_num, ?_, hA_maps, ?_, ?_, ?_, ?_⟩
  · intro u _
    rw [Complex.deriv_exp, div_self (norm_ne_zero_iff.mpr (Complex.exp_ne_zero u))]
    norm_num
  · intro u hu
    refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    have h1 := (hA_iter n u hu).2
    have h2 := (le_abs_self _).trans (Complex.abs_re_le_norm (Complex.exp^[n] u))
    linarith
  · intro u hu
    have hpi : 0 < Real.pi := Real.pi_pos
    refine ⟨Complex.log_exp (by linarith [hu.1]) (by linarith [hu.1]), ?_⟩
    apply Complex.exp_log
    intro h0
    have hre0 := congr_arg Complex.re h0
    rw [Complex.zero_re] at hre0
    linarith [hu.2, hre0]
  · intro ε hε
    refine ⟨2, by norm_num, fun u hu u' hu' _ _ ↦ ?_⟩
    rw [← hA_eq_re u hu, ← hA_eq_re u' hu', ← Complex.ofReal_log (by linarith [hu.2]),
      ← Complex.ofReal_log (by linarith [hu'.2]), ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real]
    have hmv := (convex_Ici (2 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.log) (f' := fun x : ℝ ↦ x⁻¹) (C := 1)
      (fun x hx ↦ (Real.hasDerivAt_log (by linarith [mem_Ici.mp hx])).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith [mem_Ici.mp hx])]
        exact inv_le_one_of_one_le₀ (by linarith [mem_Ici.mp hx]))
      hu'.2 hu.2
    exact hmv.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · intro δ lam hδ hlam_pos hlam_lt ⟨Φ, hΦ_diff, hΦ_maps, hΦ_eq⟩
    obtain ⟨T, z₀, hT_open, hT_pre, hTU, hz₀T, hlam_z₀T⟩ :=
      exists_preconnected_open_subset_punctured_disk hδ hlam_pos hlam_lt
    have hderiv0 : EqOn (deriv Φ) (deriv fun _ : ℂ ↦ Φ z₀) T := fun w hw ↦ by
      rw [deriv_const]
      exact deriv_eq_zero_of_im_eq_zero hT_open (hΦ_diff.mono hTU)
        (fun ζ hζ ↦ (hΦ_maps (hTU hζ)).1) w hw
    have hconst := hT_open.eqOn_of_deriv_eq hT_pre (hΦ_diff.mono hTU)
      (differentiableOn_const (Φ z₀)) hderiv0 hz₀T rfl
    have hexp_fix : Complex.exp (Φ z₀) = Φ z₀ :=
      (hΦ_eq z₀ (hTU hz₀T)).symm.trans (hconst hlam_z₀T)
    have hz₀A : Φ z₀ ∈ A := hΦ_maps (hTU hz₀T)
    have hexp_re : ((Real.exp (Φ z₀).re : ℝ) : ℂ) = ((Φ z₀).re : ℂ) := by
      rw [Complex.ofReal_exp, hA_eq_re _ hz₀A, hexp_fix]
    have hre_fix : Real.exp (Φ z₀).re = (Φ z₀).re := Complex.ofReal_injective hexp_re
    linarith [Real.add_one_le_exp (Φ z₀).re]

private lemma sphereSchroder_exp_pos_real {lam_r : ℝ} (hlam_pos : 0 < lam_r) (hlam_lt : lam_r < 1) :
    let lam : ℂ := (lam_r : ℂ)
    (∀ x : ℝ, 0 < x →
      (x : ℂ) ∈ sphereSchroderDomain lam ∧
        (sphereSchroder lam Complex.exp (x : ℂ)).im = 0 ∧
        0 ≤ (sphereSchroder lam Complex.exp (x : ℂ)).re) ∧
    Tendsto (fun x : ℝ ↦ (sphereSchroder lam Complex.exp (x : ℂ)).re) (𝓝[>] 0) atTop := by
  set lam : ℂ := (lam_r : ℂ)
  have hlam_norm : ‖lam‖ = lam_r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
  obtain ⟨hP_loc, _, hP_feq⟩ :=
    sphereSchroder_tendstoLocallyUniformlyOn_and_differentiableOn
      Complex.differentiable_exp (by rwa [hlam_norm]) (by rwa [hlam_norm])
  have hreal_dom : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ sphereSchroderDomain lam := by
    intro x hx
    rw [mem_sphereSchroderDomain_iff]
    refine ⟨Complex.ofReal_ne_zero.mpr hx.ne', fun j hj ↦ ?_⟩
    have hre := congr_arg Complex.re hj
    have hneg : (-lam ^ (j + 1)).re = -(lam_r ^ (j + 1)) := by dsimp only [lam]; norm_cast
    rw [Complex.ofReal_re, hneg] at hre
    linarith [pow_pos hlam_pos (j + 1)]
  have happrox_real : ∀ (n k : ℕ) (x : ℝ), 0 < x → ∀ z : ℂ, z.im = 0 → 0 ≤ z.re →
      (omegaCompParam (fun j ↦ riemannSphereSchroderTerm sphereSchroderWeight Complex.exp lam
        (k + j)) n (x : ℂ) z).im = 0 ∧
      0 ≤ (omegaCompParam (fun j ↦ riemannSphereSchroderTerm sphereSchroderWeight Complex.exp lam
        (k + j)) n (x : ℂ) z).re := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ hzim hzre ↦ by simpa using ⟨hzim, hzre⟩
    | succ n ih =>
      intro k x hx z hzim hzre
      rw [omegaCompParam_succ]
      have hsh : (fun j ↦ riemannSphereSchroderTerm sphereSchroderWeight Complex.exp lam
          (k + (j + 1))) =
        (fun j ↦ riemannSphereSchroderTerm sphereSchroderWeight Complex.exp lam ((k + 1) + j)) := by
        ext j w u; ring_nf
      rw [hsh]
      obtain ⟨him_t, _⟩ := ih (k + 1) x hx z hzim hzre
      set tail := omegaCompParam (fun j ↦ riemannSphereSchroderTerm sphereSchroderWeight
        Complex.exp lam ((k + 1) + j)) n (x : ℂ) z
      have htail_eq : tail = (tail.re : ℂ) := Complex.ext rfl (by simpa using him_t)
      have harg_eq : lam ^ (-(k + 1 : ℤ)) * (x : ℂ) + 1 =
          ((lam_r ^ (-(k + 1 : ℤ)) * x + 1 : ℝ) : ℂ) := by dsimp only [lam]; push_cast; rfl
      have hden_pos : 0 < lam_r ^ (-(k + 1 : ℤ)) * x + 1 := by
        have : 0 < lam_r ^ (-(k + 1 : ℤ)) := zpow_pos hlam_pos _
        positivity
      rw [Nat.add_zero, riemannSphereSchroderTerm_apply, sphereSchroderWeight_apply, harg_eq,
        htail_eq, ← Complex.ofReal_exp, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  have hP_real : ∀ x : ℝ, 0 < x →
      (sphereSchroder lam Complex.exp (x : ℂ)).im = 0 ∧
        0 ≤ (sphereSchroder lam Complex.exp (x : ℂ)).re := by
    intro x hx
    have hmem_prod : ((x : ℂ), (0 : ℂ)) ∈ sphereSchroderDomain lam ×ˢ (Set.univ : Set ℂ) :=
      ⟨hreal_dom x hx, mem_univ 0⟩
    have hopen_prod : IsOpen (sphereSchroderDomain lam ×ˢ (Set.univ : Set ℂ)) :=
      (isOpen_sphereSchroderDomain (by rwa [hlam_norm]) (by rwa [hlam_norm])).prod isOpen_univ
    have hlim := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hopen_prod).mp hP_loc
      {((x : ℂ), (0 : ℂ))} (singleton_subset_iff.mpr hmem_prod) isCompact_singleton).tendsto_at
      (mem_singleton _)
    have him0 : ∀ n, (omegaCompParam
        (riemannSphereSchroderTerm sphereSchroderWeight Complex.exp lam) n (x : ℂ) 0).im = 0 :=
      fun n ↦ by simpa using (happrox_real n 0 x hx 0 (by simp) (by simp)).1
    have hre0 : ∀ n, 0 ≤ (omegaCompParam
        (riemannSphereSchroderTerm sphereSchroderWeight Complex.exp lam) n (x : ℂ) 0).re :=
      fun n ↦ by simpa using (happrox_real n 0 x hx 0 (by simp) (by simp)).2
    exact ⟨tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim)
        ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (him0 n).symm),
      ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hlim) hre0⟩
  have hP_step : ∀ x ∈ Ioc (0 : ℝ) 1,
      (sphereSchroder lam Complex.exp (x : ℂ)).re + 1 / 4 ≤
        (sphereSchroder lam Complex.exp ((lam_r * x : ℝ) : ℂ)).re := by
    intro x ⟨hx_pos, hx_le⟩
    have hx1_ne : (x : ℂ) + 1 ≠ 0 := fun h0 ↦ by
      have := congr_arg Complex.re h0; simp at this; linarith
    have hfeq := (hP_feq (x : ℂ) (hreal_dom x hx_pos) hx1_ne).2
    obtain ⟨him_x, hre_x⟩ := hP_real x hx_pos
    set u : ℝ := (sphereSchroder lam Complex.exp (x : ℂ)).re
    have hPx_eq : sphereSchroder lam Complex.exp (x : ℂ) = (u : ℂ) :=
      Complex.ext rfl (by simpa using him_x)
    have hlhs_eq : (sphereSchroder lam Complex.exp ((lam_r * x : ℝ) : ℂ)).re =
        Real.exp u / (x + 1) := by
      have hmul_cast : ((lam_r * x : ℝ) : ℂ) = lam * (x : ℂ) := by dsimp only [lam]; push_cast; rfl
      have hden : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hmul_cast, hfeq, hPx_eq, ← Complex.ofReal_exp, hden, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rw [hlhs_eq]
    have hsum3 := Real.sum_le_exp_of_nonneg hre_x 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum3
    have hhalf_le : Real.exp u / 2 ≤ Real.exp u / (x + 1) :=
      div_le_div_of_nonneg_left (Real.exp_pos u).le (by linarith) (by linarith)
    have hquad : u + 1 / 4 ≤ Real.exp u / 2 := by nlinarith [sq_nonneg (u - 1)]
    exact hquad.trans hhalf_le
  have hP_iter_re : ∀ (k : ℕ), ∀ x ∈ Ioc (0 : ℝ) 1,
      (k : ℝ) / 4 ≤ (sphereSchroder lam Complex.exp ((lam_r ^ k * x : ℝ) : ℂ)).re := by
    intro k
    induction k with
    | zero => exact fun x hx ↦ by simpa using (hP_real x hx.1).2
    | succ k ih =>
      intro x hx
      have hkx_mem : lam_r ^ k * x ∈ Ioc (0 : ℝ) 1 :=
        ⟨mul_pos (pow_pos hlam_pos k) hx.1,
          (mul_le_of_le_one_left hx.1.le (pow_le_one₀ hlam_pos.le hlam_lt.le)).trans hx.2⟩
      have hmul_eq : lam_r ^ (k + 1) * x = lam_r * (lam_r ^ k * x) := by ring
      rw [hmul_eq]
      have hst := hP_step (lam_r ^ k * x) hkx_mem
      have hih := ih x hx
      have hk1 : ((k + 1 : ℕ) : ℝ) / 4 = (k : ℝ) / 4 + 1 / 4 := by push_cast; ring
      rw [hk1]
      linarith
  refine ⟨fun x hx ↦ ⟨hreal_dom x hx, hP_real x hx⟩, ?_⟩
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨k, hk⟩ := exists_nat_ge (4 * M)
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hlam_pos k)] with y ⟨hy_pos, hy_lt⟩
  have hpk_pos : 0 < lam_r ^ k := pow_pos hlam_pos k
  have hx_mem : y / lam_r ^ k ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos hy_pos hpk_pos, (div_le_one hpk_pos).mpr hy_lt.le⟩
  have hy_eq : lam_r ^ k * (y / lam_r ^ k) = y := mul_div_cancel₀ y hpk_pos.ne'
  have hle := hP_iter_re k (y / lam_r ^ k) hx_mem
  rw [hy_eq] at hle
  linarith

/-- Concrete intended-domain instantiation on $f = \exp$ for any positive real multiplier
$0 < \lambda < 1$: $P_\lambda(x)$ is real, nonnegative, and diverges to $+\infty$ as $x \to 0^+$,
and the weighted Banach fixed-point theorem produces a real-valued Schröder coordinate
$\Phi : (0, \delta] \to [2, \infty)$ solving $\Phi(\lambda x) = \exp(\Phi(x))$ with
$\|\Phi(x) - P_\lambda(x)\| \le \frac{4}{1 - \lambda} x$ and $\Phi(x) \to +\infty$ as
$x \to 0^+$. -/
theorem alternativeSchroder_exp_real_ray {lam_r : ℝ} (hlam_pos : 0 < lam_r) (hlam_lt : lam_r < 1) :
    let lam : ℂ := (lam_r : ℂ)
    (∀ x : ℝ, 0 < x →
      (x : ℂ) ∈ sphereSchroderDomain lam ∧
        (sphereSchroder lam Complex.exp (x : ℂ)).im = 0 ∧
        0 ≤ (sphereSchroder lam Complex.exp (x : ℂ)).re) ∧
    Tendsto (fun x : ℝ ↦ (sphereSchroder lam Complex.exp (x : ℂ)).re) (𝓝[>] 0) atTop ∧
    ∃ δ > 0, ∃ Φ : ℂ → ℂ,
      ContinuousOn Φ ((fun x : ℝ ↦ (x : ℂ)) '' Ioc 0 δ) ∧
      (∀ x ∈ Ioc 0 δ, (Φ (x : ℂ)).im = 0 ∧ 2 ≤ (Φ (x : ℂ)).re) ∧
      (∀ x ∈ Ioc 0 δ,
        ‖Φ (x : ℂ) - sphereSchroder lam Complex.exp (x : ℂ)‖ ≤ (4 / (1 - lam_r)) * x) ∧
      (∀ x ∈ Ioc 0 δ, Φ (lam * (x : ℂ)) = Complex.exp (Φ (x : ℂ))) ∧
      Tendsto (fun x : ℝ ↦ (Φ (x : ℂ)).re) (𝓝[>] 0) atTop := by
  obtain ⟨hP_ray, hP_top⟩ := sphereSchroder_exp_pos_real hlam_pos hlam_lt
  set lam : ℂ := (lam_r : ℂ)
  change (∀ x : ℝ, 0 < x →
      (x : ℂ) ∈ sphereSchroderDomain lam ∧
        (sphereSchroder lam Complex.exp (x : ℂ)).im = 0 ∧
        0 ≤ (sphereSchroder lam Complex.exp (x : ℂ)).re) at hP_ray
  change Tendsto (fun x : ℝ ↦ (sphereSchroder lam Complex.exp (x : ℂ)).re) (𝓝[>] 0) atTop at hP_top
  have hlam_norm : ‖lam‖ = lam_r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
  refine ⟨hP_ray, hP_top, ?_⟩
  let M_v : ℝ := 4 / (1 - lam_r)
  have hMv_pos : 0 < M_v := div_pos (by norm_num) (sub_pos.mpr hlam_lt)
  have hev_big : ∀ᶠ (y : ℝ) in 𝓝[>] 0,
      (19 : ℝ) ≤ (sphereSchroder lam Complex.exp (y : ℂ)).re :=
    hP_top.eventually (Ici_mem_atTop (19 : ℝ))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_big
  let δ : ℝ := min (min (δ₁ / 2) (1 / 192)) (1 / (M_v + 1))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hδ₁_pos) (by norm_num)) (div_pos zero_lt_one (by positivity))
  have hδ_lt_δ₁ : δ < δ₁ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
  have hδ_192 : δ ≤ min (1 / 16) ((1 : ℝ) / (96 * 2)) := by
    have h192 : δ ≤ 1 / 192 := (min_le_left _ _).trans (min_le_right _ _)
    norm_num at h192 ⊢
    exact h192
  have hMv_δ_le : M_v * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hMv_pos.le).trans <|
      (mul_one_div M_v (M_v + 1)).trans_le ((div_le_one (by positivity)).mpr (by linarith))
  let W : Set ℂ := (fun x : ℝ ↦ (x : ℂ)) '' Ioc 0 δ
  let A_strip : Set ℂ := {z : ℂ | 2 ≤ z.re ∧ |z.im| ≤ 1}
  have hH_conv : Convex ℝ {z : ℂ | 1 < z.re} := fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
    have hz₁_lt : 1 < z₁.re := hz₁; have hz₂_lt : 1 < z₂.re := hz₂
    change 1 < (a • z₁ + b • z₂).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; linarith
    · linarith [mul_pos ha_pos (sub_pos.mpr hz₁_lt), mul_nonneg hb (sub_nonneg.mpr hz₂_lt.le)]
  have hlog_diff_H : ∀ z : ℂ, 1 < z.re →
      DifferentiableAt ℂ Complex.log z ∧ ‖deriv Complex.log z‖ ≤ 1 := fun z hz ↦ by
    have hd := Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, norm_inv]
    exact inv_le_one_of_one_le₀ (by linarith [(le_abs_self z.re).trans (Complex.abs_re_le_norm z)])
  have hg_lip : ∀ u ∈ A_strip, ∀ u' ∈ A_strip,
      ‖Complex.log u - Complex.log u'‖ ≤ (1 + 0) * ‖u - u'‖ := fun u hu u' hu' ↦ by
    simpa using hH_conv.norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hlog_diff_H z hz).1) (fun z hz ↦ (hlog_diff_H z hz).2)
      (show 1 < u'.re by linarith [hu'.1]) (show 1 < u.re by linarith [hu.1])
  have hg_left : ∀ u ∈ A_strip, Complex.log (Complex.exp u) = u := fun u ⟨_, hu_im⟩ ↦ by
    have habs := abs_le.mp hu_im
    exact Complex.log_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have hg_right : ∀ y ∈ A_strip, Complex.exp (Complex.log y) = y := fun y hy ↦
    Complex.exp_log fun h0 ↦ by
      have hre0 := congr_arg Complex.re h0; rw [Complex.zero_re] at hre0; linarith [hy.1, hre0]
  have hW_inv : MapsTo (fun w ↦ lam * w) W W := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨lam_r * x,
      ⟨mul_pos hlam_pos hx.1, (mul_le_of_le_one_left hx.1.le hlam_lt.le).trans hx.2⟩,
      by dsimp only [lam]; push_cast; rfl⟩
  have hMv_match : 2 * (2 : ℝ) / (1 - (1 + 0) * ‖lam‖) = M_v := by
    rw [hlam_norm]; dsimp only [M_v]; ring
  have hW_P_re : ∀ x ∈ Ioc 0 δ, (19 : ℝ) ≤ (sphereSchroder lam Complex.exp (x : ℂ)).re :=
    fun x hx ↦ hδ₁_sub ⟨hx.1, lt_of_le_of_lt hx.2 hδ_lt_δ₁⟩
  have hball_strip_one : ∀ w ∈ W,
      closedBall (sphereSchroder lam Complex.exp w) 1 ⊆ A_strip := by
    rintro _ ⟨x, hx, rfl⟩ z hz; rw [mem_closedBall, dist_eq_norm] at hz
    have hre_d := (Complex.abs_re_le_norm (z - sphereSchroder lam Complex.exp (x : ℂ))).trans hz
    have him_d := (Complex.abs_im_le_norm (z - sphereSchroder lam Complex.exp (x : ℂ))).trans hz
    simp only [Complex.sub_re, Complex.sub_im, (hP_ray x hx.1).2.1, sub_zero] at hre_d him_d
    exact ⟨by linarith [(abs_le.mp hre_d).1, hW_P_re x hx], him_d⟩
  have hball_strip : ∀ w ∈ W,
      closedBall (sphereSchroder lam Complex.exp w)
        ((2 * (2 : ℝ) / (1 - (1 + 0) * ‖lam‖)) * ‖w‖) ⊆ A_strip := by
    rw [hMv_match]; rintro _ ⟨x, hx, rfl⟩
    refine (closedBall_subset_closedBall ?_).trans (hball_strip_one _ ⟨x, hx, rfl⟩)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
    exact (mul_le_mul_of_nonneg_left hx.2 hMv_pos.le).trans hMv_δ_le
  obtain ⟨v, _, hv_bound, _, _, hpert_bdd, _, hunif, hΦ_cont, hΦ_maps, hΦ_eq⟩ :=
    alternativeSchroder_exists_of_invariant_domain
      (f := Complex.exp) (g := Complex.log) (lam := lam) (b := 2) (R := 1) (r_A := 1)
      (δ := δ) (ε := 0) (W := W) (A := A_strip) (B_dom := A_strip)
      Complex.differentiable_exp (by norm_num) (by norm_num)
      (fun u _ _ ↦ by rw [Complex.deriv_exp]; nlinarith [norm_nonneg (Complex.exp u)])
      (by rwa [hlam_norm]) hδ_192 le_rfl (by simpa [hlam_norm] using hlam_lt)
      (by rintro _ ⟨x, hx, rfl⟩; exact (hP_ray x hx.1).1)
      (by rintro _ ⟨x, hx, rfl⟩; simpa [Complex.norm_real, abs_of_pos hx.1] using hx.2)
      hW_inv
      (fun z hz ↦ (hlog_diff_H z (by linarith [hz.1])).1.continuousAt.continuousWithinAt)
      hg_left hg_right hg_lip
      (by
        rintro _ ⟨x, hx, rfl⟩
        linarith [hW_P_re x hx,
          (le_abs_self _).trans (Complex.abs_re_le_norm (sphereSchroder lam Complex.exp (x : ℂ)))])
      (fun w hw ↦ ball_subset_closedBall.trans (hball_strip_one w hw))
      (fun _ _ ↦ Complex.exp_ne_zero _) hball_strip (fun w hw ↦ hball_strip (lam * w) (hW_inv hw))
  rw [hMv_match] at hv_bound hpert_bdd
  have hpert_im : ∀ (n : ℕ), ∀ x ∈ Ioc 0 δ,
      (sphereSchroderPerturb lam Complex.exp Complex.log n (x : ℂ)).im = 0 := by
    intro n; induction n with
    | zero => exact fun _ _ ↦ by simp
    | succ n ih =>
      intro x hx; rw [sphereSchroderPerturb_succ]
      have hlx : lam_r * x ∈ Ioc 0 δ :=
        ⟨mul_pos hlam_pos hx.1, (mul_le_of_le_one_left hx.1.le hlam_lt.le).trans hx.2⟩
      have hcast_lx : lam * (x : ℂ) = ((lam_r * x : ℝ) : ℂ) := by dsimp only [lam]; push_cast; rfl
      set Y_n : ℂ := sphereSchroder lam Complex.exp (lam * (x : ℂ)) +
        sphereSchroderPerturb lam Complex.exp Complex.log n (lam * (x : ℂ))
      have hYn_im : Y_n.im = 0 := by
        dsimp only [Y_n]
        rw [Complex.add_im, hcast_lx, (hP_ray (lam_r * x) hlx.1).2.1, ih (lam_r * x) hlx, add_zero]
      have hYn_strip : Y_n ∈ A_strip := by
        have hsub := hball_strip (lam * (x : ℂ)) (hW_inv ⟨x, hx, rfl⟩)
        rw [hMv_match] at hsub; refine hsub (mem_closedBall.mpr ?_)
        rw [dist_eq_norm]; simpa [Y_n] using hpert_bdd n (lam * (x : ℂ)) (hW_inv ⟨x, hx, rfl⟩)
      have hlog_im : (Complex.log Y_n).im = 0 := by
        rw [show Y_n = (Y_n.re : ℂ) from Complex.ext rfl (by simpa using hYn_im),
          ← Complex.ofReal_log (by linarith [hYn_strip.1])]
        exact Complex.ofReal_im _
      rw [Complex.sub_im, hlog_im, (hP_ray x hx.1).2.1, sub_zero]
  let Φ : ℂ → ℂ := fun w ↦ sphereSchroder lam Complex.exp w + v w
  refine ⟨δ, hδ_pos, Φ, hΦ_cont, ?_, fun x hx ↦ by
    simpa [Φ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1] using
      hv_bound (x : ℂ) ⟨x, hx, rfl⟩, fun x hx ↦ hΦ_eq (x : ℂ) ⟨x, hx, rfl⟩, ?_⟩
  · intro x hx
    have hwW : (x : ℂ) ∈ W := ⟨x, hx, rfl⟩
    have hvim : (v (x : ℂ)).im = 0 := tendsto_nhds_unique
      ((Complex.continuous_im.tendsto _).comp (hunif.tendsto_at hwW))
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (hpert_im n x hx).symm)
    exact ⟨by simp [Φ, (hP_ray x hx.1).2.1, hvim], (hΦ_maps hwW).1⟩
  · rw [Filter.tendsto_atTop]; intro M
    filter_upwards [hP_top.eventually (Ici_mem_atTop (M + 1)), Ioo_mem_nhdsGT hδ_pos]
      with y hy_P ⟨hy_pos, hy_lt⟩
    have hy_Ioc : y ∈ Ioc 0 δ := ⟨hy_pos, hy_lt.le⟩
    have hb_y := hv_bound (y : ℂ) ⟨y, hy_Ioc, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos] at hb_y
    have habs := (Complex.abs_re_le_norm (v (y : ℂ))).trans
      (hb_y.trans ((mul_le_mul_of_nonneg_left hy_Ioc.2 hMv_pos.le).trans hMv_δ_le))
    dsimp only [Φ]; rw [Complex.add_re]; linarith [(abs_le.mp habs).1]

private lemma sphereSchroder_exp_add_one_pos_real {lam_r : ℝ}
    (hlam_pos : 0 < lam_r) (hlam_lt : lam_r < 1) :
    let lam : ℂ := (lam_r : ℂ)
    let f : ℂ → ℂ := fun z ↦ Complex.exp z + 1
    (∀ x : ℝ, 0 < x →
      (x : ℂ) ∈ sphereSchroderDomain lam ∧
        (sphereSchroder lam f (x : ℂ)).im = 0 ∧
        0 ≤ (sphereSchroder lam f (x : ℂ)).re) ∧
    Tendsto (fun x : ℝ ↦ (sphereSchroder lam f (x : ℂ)).re) (𝓝[>] 0) atTop := by
  set lam : ℂ := (lam_r : ℂ)
  set f : ℂ → ℂ := fun z ↦ Complex.exp z + 1
  have hf_diff : Differentiable ℂ f := Complex.differentiable_exp.add (differentiable_const 1)
  have hlam_norm : ‖lam‖ = lam_r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
  obtain ⟨hP_loc, _, hP_feq⟩ :=
    sphereSchroder_tendstoLocallyUniformlyOn_and_differentiableOn
      hf_diff (by rwa [hlam_norm]) (by rwa [hlam_norm])
  have hreal_dom : ∀ x : ℝ, 0 < x → (x : ℂ) ∈ sphereSchroderDomain lam := by
    intro x hx
    rw [mem_sphereSchroderDomain_iff]
    refine ⟨Complex.ofReal_ne_zero.mpr hx.ne', fun j hj ↦ ?_⟩
    have hre := congr_arg Complex.re hj
    have hneg : (-lam ^ (j + 1)).re = -(lam_r ^ (j + 1)) := by dsimp only [lam]; norm_cast
    rw [Complex.ofReal_re, hneg] at hre
    linarith [pow_pos hlam_pos (j + 1)]
  have happrox_real : ∀ (n k : ℕ) (x : ℝ), 0 < x → ∀ z : ℂ, z.im = 0 → 0 ≤ z.re →
      (omegaCompParam (fun j ↦ riemannSphereSchroderTerm sphereSchroderWeight f lam (k + j))
        n (x : ℂ) z).im = 0 ∧
      0 ≤ (omegaCompParam (fun j ↦ riemannSphereSchroderTerm sphereSchroderWeight f lam (k + j))
        n (x : ℂ) z).re := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ hzim hzre ↦ by simpa using ⟨hzim, hzre⟩
    | succ n ih =>
      intro k x hx z hzim hzre
      rw [omegaCompParam_succ]
      have hsh : (fun j ↦ riemannSphereSchroderTerm sphereSchroderWeight f lam (k + (j + 1))) =
          (fun j ↦ riemannSphereSchroderTerm sphereSchroderWeight f lam ((k + 1) + j)) := by
        ext j w u; ring_nf
      rw [hsh]
      obtain ⟨him_t, _⟩ := ih (k + 1) x hx z hzim hzre
      set tail := omegaCompParam
        (fun j ↦ riemannSphereSchroderTerm sphereSchroderWeight f lam ((k + 1) + j)) n (x : ℂ) z
      have htail_eq : tail = (tail.re : ℂ) := Complex.ext rfl (by simpa using him_t)
      have harg_eq : lam ^ (-(k + 1 : ℤ)) * (x : ℂ) + 1 =
          ((lam_r ^ (-(k + 1 : ℤ)) * x + 1 : ℝ) : ℂ) := by dsimp only [lam]; push_cast; rfl
      have hden_pos : 0 < lam_r ^ (-(k + 1 : ℤ)) * x + 1 := by
        have : 0 < lam_r ^ (-(k + 1 : ℤ)) := zpow_pos hlam_pos _
        positivity
      rw [Nat.add_zero, riemannSphereSchroderTerm_apply, sphereSchroderWeight_apply, harg_eq]
      change (((lam_r ^ (-(k + 1 : ℤ)) * x + 1 : ℝ) : ℂ)⁻¹ * (Complex.exp tail + 1)).im = 0 ∧
        0 ≤ (((lam_r ^ (-(k + 1 : ℤ)) * x + 1 : ℝ) : ℂ)⁻¹ * (Complex.exp tail + 1)).re
      rw [htail_eq, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  have hP_real : ∀ x : ℝ, 0 < x →
      (sphereSchroder lam f (x : ℂ)).im = 0 ∧ 0 ≤ (sphereSchroder lam f (x : ℂ)).re := by
    intro x hx
    have hmem_prod : ((x : ℂ), (0 : ℂ)) ∈ sphereSchroderDomain lam ×ˢ (Set.univ : Set ℂ) :=
      ⟨hreal_dom x hx, mem_univ 0⟩
    have hopen_prod : IsOpen (sphereSchroderDomain lam ×ˢ (Set.univ : Set ℂ)) :=
      (isOpen_sphereSchroderDomain (by rwa [hlam_norm]) (by rwa [hlam_norm])).prod isOpen_univ
    have hlim := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hopen_prod).mp hP_loc
      {((x : ℂ), (0 : ℂ))} (singleton_subset_iff.mpr hmem_prod) isCompact_singleton).tendsto_at
      (mem_singleton _)
    have him0 : ∀ n, (omegaCompParam
        (riemannSphereSchroderTerm sphereSchroderWeight f lam) n (x : ℂ) 0).im = 0 :=
      fun n ↦ by simpa using (happrox_real n 0 x hx 0 (by simp) (by simp)).1
    have hre0 : ∀ n, 0 ≤ (omegaCompParam
        (riemannSphereSchroderTerm sphereSchroderWeight f lam) n (x : ℂ) 0).re :=
      fun n ↦ by simpa using (happrox_real n 0 x hx 0 (by simp) (by simp)).2
    exact ⟨tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim)
        ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (him0 n).symm),
      ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hlim) hre0⟩
  have hP_step : ∀ x ∈ Ioc (0 : ℝ) 1,
      (sphereSchroder lam f (x : ℂ)).re + 1 / 4 ≤
        (sphereSchroder lam f ((lam_r * x : ℝ) : ℂ)).re := by
    intro x ⟨hx_pos, hx_le⟩
    have hx1_ne : (x : ℂ) + 1 ≠ 0 := fun h0 ↦ by
      have := congr_arg Complex.re h0; simp at this; linarith
    have hfeq := (hP_feq (x : ℂ) (hreal_dom x hx_pos) hx1_ne).2
    obtain ⟨him_x, hre_x⟩ := hP_real x hx_pos
    set u : ℝ := (sphereSchroder lam f (x : ℂ)).re
    have hPx_eq : sphereSchroder lam f (x : ℂ) = (u : ℂ) :=
      Complex.ext rfl (by simpa using him_x)
    have hlhs_eq : (sphereSchroder lam f ((lam_r * x : ℝ) : ℂ)).re =
        (Real.exp u + 1) / (x + 1) := by
      have hmul_cast : ((lam_r * x : ℝ) : ℂ) = lam * (x : ℂ) := by dsimp only [lam]; push_cast; rfl
      have hden : (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [hmul_cast, hfeq, hPx_eq]
      dsimp only [f]
      rw [hden, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hlhs_eq]
    have hsum3 := Real.sum_le_exp_of_nonneg hre_x 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hsum3
    have hhalf_le : Real.exp u / 2 ≤ (Real.exp u + 1) / (x + 1) :=
      div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)
    have hquad : u + 1 / 4 ≤ Real.exp u / 2 := by nlinarith [sq_nonneg (u - 1)]
    exact hquad.trans hhalf_le
  have hP_iter_re : ∀ (k : ℕ), ∀ x ∈ Ioc (0 : ℝ) 1,
      (k : ℝ) / 4 ≤ (sphereSchroder lam f ((lam_r ^ k * x : ℝ) : ℂ)).re := by
    intro k
    induction k with
    | zero => exact fun x hx ↦ by simpa using (hP_real x hx.1).2
    | succ k ih =>
      intro x hx
      have hkx_mem : lam_r ^ k * x ∈ Ioc (0 : ℝ) 1 :=
        ⟨mul_pos (pow_pos hlam_pos k) hx.1,
          (mul_le_of_le_one_left hx.1.le (pow_le_one₀ hlam_pos.le hlam_lt.le)).trans hx.2⟩
      have hmul_eq : lam_r ^ (k + 1) * x = lam_r * (lam_r ^ k * x) := by ring
      rw [hmul_eq]
      have hst := hP_step (lam_r ^ k * x) hkx_mem
      have hih := ih x hx
      have hk1 : ((k + 1 : ℕ) : ℝ) / 4 = (k : ℝ) / 4 + 1 / 4 := by push_cast; ring
      rw [hk1]
      linarith
  refine ⟨fun x hx ↦ ⟨hreal_dom x hx, hP_real x hx⟩, ?_⟩
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨k, hk⟩ := exists_nat_ge (4 * M)
  filter_upwards [Ioo_mem_nhdsGT (pow_pos hlam_pos k)] with y ⟨hy_pos, hy_lt⟩
  have hpk_pos : 0 < lam_r ^ k := pow_pos hlam_pos k
  have hx_mem : y / lam_r ^ k ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos hy_pos hpk_pos, (div_le_one hpk_pos).mpr hy_lt.le⟩
  have hy_eq : lam_r ^ k * (y / lam_r ^ k) = y := mul_div_cancel₀ y hpk_pos.ne'
  have hle := hP_iter_re k (y / lam_r ^ k) hx_mem
  rw [hy_eq] at hle
  linarith

/-- Non-vacuous positive-real-ray instantiation on $f(z) = e^z + 1$ for any $0 < \lambda < 1$:
since $f(z) = e^z + 1$ fails $|f(u)| \le b |f'(u)|$ on the left half-plane (as $\mathrm{Re}(u) \to
-\infty$) yet satisfies it on the escaping right half-plane/strip
$\mathcal{A} = \{z \in \mathbb{C} \mid 2 \le \mathrm{Re}(z) \wedge |\mathrm{Im}(z)| \le 1\}$,
`alternativeSchroder_exists_of_invariant_domain` produces a real-valued solution
$\Phi : (0, \delta] \to [2, \infty)$ to $\Phi(\lambda x) = e^{\Phi(x)} + 1$ with
$\Phi(x) \to +\infty$ as $x \to 0^+$. -/
theorem alternativeSchroder_exp_add_one_real_ray {lam_r : ℝ}
    (hlam_pos : 0 < lam_r) (hlam_lt : lam_r < 1) :
    let lam : ℂ := (lam_r : ℂ)
    let f : ℂ → ℂ := fun z ↦ Complex.exp z + 1
    (∀ x : ℝ, 0 < x →
      (x : ℂ) ∈ sphereSchroderDomain lam ∧
        (sphereSchroder lam f (x : ℂ)).im = 0 ∧
        0 ≤ (sphereSchroder lam f (x : ℂ)).re) ∧
    Tendsto (fun x : ℝ ↦ (sphereSchroder lam f (x : ℂ)).re) (𝓝[>] 0) atTop ∧
    ∃ δ > 0, ∃ Φ : ℂ → ℂ,
      ContinuousOn Φ ((fun x : ℝ ↦ (x : ℂ)) '' Ioc 0 δ) ∧
      (∀ x ∈ Ioc 0 δ, (Φ (x : ℂ)).im = 0 ∧ 2 ≤ (Φ (x : ℂ)).re) ∧
      (∀ x ∈ Ioc 0 δ,
        ‖Φ (x : ℂ) - sphereSchroder lam f (x : ℂ)‖ ≤ (4 / (1 - lam_r)) * x) ∧
      (∀ x ∈ Ioc 0 δ, Φ (lam * (x : ℂ)) = f (Φ (x : ℂ))) ∧
      Tendsto (fun x : ℝ ↦ (Φ (x : ℂ)).re) (𝓝[>] 0) atTop := by
  obtain ⟨hP_ray, hP_top⟩ := sphereSchroder_exp_add_one_pos_real hlam_pos hlam_lt
  set lam : ℂ := (lam_r : ℂ)
  set f : ℂ → ℂ := fun z ↦ Complex.exp z + 1
  set g : ℂ → ℂ := fun y ↦ Complex.log (y - 1)
  change (∀ x : ℝ, 0 < x →
      (x : ℂ) ∈ sphereSchroderDomain lam ∧
        (sphereSchroder lam f (x : ℂ)).im = 0 ∧
        0 ≤ (sphereSchroder lam f (x : ℂ)).re) at hP_ray
  change Tendsto (fun x : ℝ ↦ (sphereSchroder lam f (x : ℂ)).re) (𝓝[>] 0) atTop at hP_top
  have hlam_norm : ‖lam‖ = lam_r := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
  refine ⟨hP_ray, hP_top, ?_⟩
  let M_v : ℝ := 4 / (1 - lam_r)
  have hMv_pos : 0 < M_v := div_pos (by norm_num) (sub_pos.mpr hlam_lt)
  have hev_big : ∀ᶠ (y : ℝ) in 𝓝[>] 0,
      (19 : ℝ) ≤ (sphereSchroder lam f (y : ℂ)).re :=
    hP_top.eventually (Ici_mem_atTop (19 : ℝ))
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev_big
  let δ : ℝ := min (min (δ₁ / 2) (1 / 192)) (1 / (M_v + 1))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (half_pos hδ₁_pos) (by norm_num)) (div_pos zero_lt_one (by positivity))
  have hδ_lt_δ₁ : δ < δ₁ :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
  have hδ_192 : δ ≤ min (1 / 16) ((1 : ℝ) / (96 * 2)) := by
    have h192 : δ ≤ 1 / 192 := (min_le_left _ _).trans (min_le_right _ _)
    norm_num at h192 ⊢
    exact h192
  have hMv_δ_le : M_v * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hMv_pos.le).trans <|
      (mul_one_div M_v (M_v + 1)).trans_le ((div_le_one (by positivity)).mpr (by linarith))
  let W : Set ℂ := (fun x : ℝ ↦ (x : ℂ)) '' Ioc 0 δ
  let A_strip : Set ℂ := {z : ℂ | 2 ≤ z.re ∧ |z.im| ≤ 1}
  let B_dom : Set ℂ := {y : ℂ | 3 ≤ y.re}
  have hf_diff : Differentiable ℂ f := Complex.differentiable_exp.add (differentiable_const 1)
  have hf_deriv : ∀ u : ℂ, deriv f u = Complex.exp u := fun u ↦
    ((Complex.hasDerivAt_exp u).add_const (1 : ℂ)).deriv
  have hbound : ∀ u ∈ A_strip, (1 : ℝ) ≤ ‖u‖ → ‖f u‖ ≤ 2 * ‖deriv f u‖ := by
    intro u hu _
    rw [hf_deriv u]
    have h1_le_exp : (1 : ℝ) ≤ ‖Complex.exp u‖ := by
      rw [Complex.norm_exp, Real.one_le_exp_iff]; linarith [hu.1]
    calc
      ‖Complex.exp u + 1‖ ≤ ‖Complex.exp u‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ = ‖Complex.exp u‖ + 1 := by rw [norm_one]
      _ ≤ 2 * ‖Complex.exp u‖ := by linarith
  have hH_conv : Convex ℝ {y : ℂ | 2 < y.re} := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
    have hy₁_lt : 2 < y₁.re := hy₁; have hy₂_lt : 2 < y₂.re := hy₂
    change 2 < (a • y₁ + b • y₂).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; linarith
    · linarith [mul_pos ha_pos (sub_pos.mpr hy₁_lt), mul_nonneg hb (sub_nonneg.mpr hy₂_lt.le)]
  have hg_diff_H : ∀ y : ℂ, 2 < y.re → DifferentiableAt ℂ g y ∧ ‖deriv g y‖ ≤ 1 := by
    intro y hy
    have hslit : y - 1 ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
    have hsub : HasDerivAt (fun z : ℂ ↦ z - 1) 1 y := (hasDerivAt_id y).sub_const 1
    have hlog : HasDerivAt Complex.log (y - 1)⁻¹ (y - 1) := Complex.hasDerivAt_log hslit
    have hd : HasDerivAt g (y - 1)⁻¹ y := by
      simpa only [g, mul_one, Function.comp_def] using hlog.comp y hsub
    refine ⟨hd.differentiableAt, ?_⟩
    rw [hd.deriv, norm_inv]
    exact inv_le_one_of_one_le₀ (by
      have hre : 1 ≤ (y - 1).re := by simp; linarith
      exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm (y - 1))))
  have hg_lip : ∀ u ∈ B_dom, ∀ u' ∈ B_dom, ‖g u - g u'‖ ≤ (1 + 0) * ‖u - u'‖ :=
    fun u hu u' hu' ↦ by
      simpa using hH_conv.norm_image_sub_le_of_norm_deriv_le
        (fun z hz ↦ (hg_diff_H z hz).1) (fun z hz ↦ (hg_diff_H z hz).2)
        (show 2 < u'.re by linarith [show (3 : ℝ) ≤ u'.re from hu'])
        (show 2 < u.re by linarith [show (3 : ℝ) ≤ u.re from hu])
  have hg_left : ∀ u ∈ A_strip, g (f u) = u := fun u ⟨_, hu_im⟩ ↦ by
    have habs := abs_le.mp hu_im
    dsimp only [g, f]
    rw [add_sub_cancel_right]
    exact Complex.log_exp (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have hg_right : ∀ y ∈ B_dom, f (g y) = y := fun y hy ↦ by
    have hy1_ne : y - 1 ≠ 0 := fun h0 ↦ by
      have hre := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
      linarith [show (3 : ℝ) ≤ y.re from hy]
    dsimp only [g, f]
    rw [Complex.exp_log hy1_ne, sub_add_cancel]
  have hW_inv : MapsTo (fun w ↦ lam * w) W W := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨lam_r * x,
      ⟨mul_pos hlam_pos hx.1, (mul_le_of_le_one_left hx.1.le hlam_lt.le).trans hx.2⟩,
      by dsimp only [lam]; push_cast; rfl⟩
  have hMv_match : 2 * (2 : ℝ) / (1 - (1 + 0) * ‖lam‖) = M_v := by
    rw [hlam_norm]; dsimp only [M_v]; ring
  have hW_P_re : ∀ x ∈ Ioc 0 δ, (19 : ℝ) ≤ (sphereSchroder lam f (x : ℂ)).re :=
    fun x hx ↦ hδ₁_sub ⟨hx.1, lt_of_le_of_lt hx.2 hδ_lt_δ₁⟩
  have hball_strip_one : ∀ w ∈ W, closedBall (sphereSchroder lam f w) 1 ⊆ A_strip := by
    rintro _ ⟨x, hx, rfl⟩ z hz; rw [mem_closedBall, dist_eq_norm] at hz
    have hre_d := (Complex.abs_re_le_norm (z - sphereSchroder lam f (x : ℂ))).trans hz
    have him_d := (Complex.abs_im_le_norm (z - sphereSchroder lam f (x : ℂ))).trans hz
    simp only [Complex.sub_re, Complex.sub_im, (hP_ray x hx.1).2.1, sub_zero] at hre_d him_d
    exact ⟨by linarith [(abs_le.mp hre_d).1, hW_P_re x hx], him_d⟩
  have hball_strip : ∀ w ∈ W,
      closedBall (sphereSchroder lam f w)
        ((2 * (2 : ℝ) / (1 - (1 + 0) * ‖lam‖)) * ‖w‖) ⊆ A_strip := by
    rw [hMv_match]; rintro _ ⟨x, hx, rfl⟩
    refine (closedBall_subset_closedBall ?_).trans (hball_strip_one _ ⟨x, hx, rfl⟩)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
    exact (mul_le_mul_of_nonneg_left hx.2 hMv_pos.le).trans hMv_δ_le
  have hball_B : ∀ w ∈ W,
      closedBall (sphereSchroder lam f (lam * w))
        ((2 * (2 : ℝ) / (1 - (1 + 0) * ‖lam‖)) * ‖lam * w‖) ⊆ B_dom := by
    rw [hMv_match]
    rintro _ ⟨x, hx, rfl⟩ z hz
    have hlx_mem : lam_r * x ∈ Ioc 0 δ :=
      ⟨mul_pos hlam_pos hx.1, (mul_le_of_le_one_left hx.1.le hlam_lt.le).trans hx.2⟩
    have hcast : lam * (x : ℂ) = ((lam_r * x : ℝ) : ℂ) := by dsimp only [lam]; push_cast; rfl
    rw [hcast, mem_closedBall, dist_eq_norm] at hz
    have hdiff_le : ‖z - sphereSchroder lam f ((lam_r * x : ℝ) : ℂ)‖ ≤ 1 := hz.trans <| by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlx_mem.1]
      exact (mul_le_mul_of_nonneg_left hlx_mem.2 hMv_pos.le).trans hMv_δ_le
    have hre_d :=
      (Complex.abs_re_le_norm (z - sphereSchroder lam f ((lam_r * x : ℝ) : ℂ))).trans hdiff_le
    simp only [Complex.sub_re] at hre_d
    change (3 : ℝ) ≤ z.re
    linarith [(abs_le.mp hre_d).1, hW_P_re (lam_r * x) hlx_mem]
  have hfP_ne : ∀ w ∈ W, f (sphereSchroder lam f w) ≠ 0 := by
    rintro _ ⟨x, hx, rfl⟩ h0
    have hre0 := congr_arg Complex.re h0
    have him_x := (hP_ray x hx.1).2.1
    set u : ℝ := (sphereSchroder lam f (x : ℂ)).re
    have hPx_eq : sphereSchroder lam f (x : ℂ) = (u : ℂ) := Complex.ext rfl (by simpa using him_x)
    dsimp only [f] at hre0
    rw [hPx_eq, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_re, Complex.zero_re] at hre0
    linarith [Real.exp_pos u]
  obtain ⟨v, _, hv_bound, _, _, hpert_bdd, _, hunif, hΦ_cont, hΦ_maps, hΦ_eq⟩ :=
    alternativeSchroder_exists_of_invariant_domain
      (f := f) (g := g) (lam := lam) (b := 2) (R := 1) (r_A := 1) (δ := δ) (ε := 0)
      (W := W) (A := A_strip) (B_dom := B_dom)
      hf_diff (by norm_num) (by norm_num) hbound
      (by rwa [hlam_norm]) hδ_192 le_rfl (by simpa [hlam_norm] using hlam_lt)
      (by rintro _ ⟨x, hx, rfl⟩; exact (hP_ray x hx.1).1)
      (by rintro _ ⟨x, hx, rfl⟩; simpa [Complex.norm_real, abs_of_pos hx.1] using hx.2)
      hW_inv (fun z hz ↦ (hg_diff_H z (by linarith [show (3 : ℝ) ≤ z.re from hz])).1.continuousAt
        |>.continuousWithinAt)
      hg_left hg_right hg_lip
      (by
        rintro _ ⟨x, hx, rfl⟩
        linarith [hW_P_re x hx,
          (le_abs_self _).trans (Complex.abs_re_le_norm (sphereSchroder lam f (x : ℂ)))])
      (fun w hw ↦ ball_subset_closedBall.trans (hball_strip_one w hw))
      hfP_ne hball_strip hball_B
  rw [hMv_match] at hv_bound hpert_bdd
  have hpert_im : ∀ (n : ℕ), ∀ x ∈ Ioc 0 δ,
      (sphereSchroderPerturb lam f g n (x : ℂ)).im = 0 := by
    intro n; induction n with
    | zero => exact fun _ _ ↦ by simp
    | succ n ih =>
      intro x hx; rw [sphereSchroderPerturb_succ]
      have hlx : lam_r * x ∈ Ioc 0 δ :=
        ⟨mul_pos hlam_pos hx.1, (mul_le_of_le_one_left hx.1.le hlam_lt.le).trans hx.2⟩
      have hcast_lx : lam * (x : ℂ) = ((lam_r * x : ℝ) : ℂ) := by dsimp only [lam]; push_cast; rfl
      set Y_n : ℂ := sphereSchroder lam f (lam * (x : ℂ)) +
        sphereSchroderPerturb lam f g n (lam * (x : ℂ))
      have hYn_im : Y_n.im = 0 := by
        dsimp only [Y_n]
        rw [Complex.add_im, hcast_lx, (hP_ray (lam_r * x) hlx.1).2.1, ih (lam_r * x) hlx, add_zero]
      have hYn_B : Y_n ∈ B_dom := by
        have hsub := hball_B (x : ℂ) ⟨x, hx, rfl⟩
        rw [hMv_match] at hsub; refine hsub (mem_closedBall.mpr ?_)
        rw [dist_eq_norm]; simpa [Y_n] using hpert_bdd n (lam * (x : ℂ)) (hW_inv ⟨x, hx, rfl⟩)
      have hlog_im : (g Y_n).im = 0 := by
        dsimp only [g]
        rw [show Y_n - 1 = ((Y_n.re - 1 : ℝ) : ℂ) from Complex.ext rfl (by simpa using hYn_im),
          ← Complex.ofReal_log (by linarith [show (3 : ℝ) ≤ Y_n.re from hYn_B])]
        exact Complex.ofReal_im _
      rw [Complex.sub_im, hlog_im, (hP_ray x hx.1).2.1, sub_zero]
  let Φ : ℂ → ℂ := fun w ↦ sphereSchroder lam f w + v w
  refine ⟨δ, hδ_pos, Φ, hΦ_cont, ?_, fun x hx ↦ by
    simpa [Φ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1] using
      hv_bound (x : ℂ) ⟨x, hx, rfl⟩, fun x hx ↦ hΦ_eq (x : ℂ) ⟨x, hx, rfl⟩, ?_⟩
  · intro x hx
    have hwW : (x : ℂ) ∈ W := ⟨x, hx, rfl⟩
    have hvim : (v (x : ℂ)).im = 0 := tendsto_nhds_unique
      ((Complex.continuous_im.tendsto _).comp (hunif.tendsto_at hwW))
      ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ (hpert_im n x hx).symm)
    exact ⟨by simp [Φ, (hP_ray x hx.1).2.1, hvim], (hΦ_maps hwW).1⟩
  · rw [Filter.tendsto_atTop]; intro M
    filter_upwards [hP_top.eventually (Ici_mem_atTop (M + 1)), Ioo_mem_nhdsGT hδ_pos]
      with y hy_P ⟨hy_pos, hy_lt⟩
    have hy_Ioc : y ∈ Ioc 0 δ := ⟨hy_pos, hy_lt.le⟩
    have hb_y := hv_bound (y : ℂ) ⟨y, hy_Ioc, rfl⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy_pos] at hb_y
    have habs := (Complex.abs_re_le_norm (v (y : ℂ))).trans
      (hb_y.trans ((mul_le_mul_of_nonneg_left hy_Ioc.2 hMv_pos.le).trans hMv_δ_le))
    dsimp only [Φ]; rw [Complex.add_re]; linarith [(abs_le.mp habs).1]

end Papers.arxiv_2108_13519
