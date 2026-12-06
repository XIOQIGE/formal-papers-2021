module

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2112_12806.PicardDelaySub

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Picard Contractivity and Short-Time Well-Posedness

Contractivity of the Picard operator $\Upsilon$ on $\mathbb{W}_{\mathfrak{m}}^T$ for
$0 < T \le T_{\mathrm{loc}}(\mathfrak{s}, \mathfrak{m}, \mathfrak{c}, L_\psi)$ and local existence
and uniqueness of solutions to the delayed Cucker–Smale particle system.

## Main declarations

* `picardOp_dist_le`, `contractingWith_picardOp`: `1 / 2`-contractivity of `picardOp` on
  `velBall v₀ m T hT` when `T ≤ localPicardTime s m c Lψ`.
* `isDiscreteSolOn_vel_lip`: every solution in `InVelSpace m T` automatically has `2m`-Lipschitz
  velocities on `[0, T]`.
* `exists_localDiscreteSol`, `eqOn_of_isDiscreteSolOn_short`, `existsUnique_localDiscreteSol`:
  local existence and uniqueness of Lipschitz velocity solutions.

## Source correspondence (`arXiv:2112.12806`, compiled `main.tex`)

* Section 3 (`\label{sec:ex}`, L652–840): `\label{lem:local}` and contractivity estimate
  `\eqref{contractivity}`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace Papers.arxiv_2112_12806

section ContractionEstimates

private lemma intervalIntegral_sum_pair {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Finset ι) {f : ι → ℝ → E} {a b : ℝ}
    (hf : ∀ j ∈ S, IntervalIntegrable (f j) volume a b) :
    IntervalIntegrable (fun r ↦ ∑ j ∈ S, f j r) volume a b ∧
      (∫ r in a..b, ∑ j ∈ S, f j r) = ∑ j ∈ S, ∫ r in a..b, f j r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert j₀ S' hj₀ ih =>
      have h0 : IntervalIntegrable (f j₀) volume a b := hf j₀ (Finset.mem_insert_self j₀ S')
      obtain ⟨hS', heq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hcongr : (fun r ↦ ∑ j ∈ insert j₀ S', f j r) =
          fun r ↦ f j₀ r + ∑ j ∈ S', f j r := funext fun r ↦ Finset.sum_insert hj₀
      rw [hcongr]
      exact ⟨h0.add hS',
        (intervalIntegral.integral_add h0 hS').trans (by rw [heq, Finset.sum_insert hj₀])⟩

private lemma invSubDelay_integrand_sub_le {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T t₁ : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T} (hT1 : T ≤ 1)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω κ : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (hκ : κ ∈ velBall v₀ m T hT)
    (i j : Fin N) (ht₁ : t₁ ∈ Set.Icc 0 T)
    (hu₁_np : subDelayOfVel c x₀ v₀ hT ω i j t₁ ≤ 0)
    (_hu₂_np : subDelayOfVel c x₀ v₀ hT κ i j t₁ ≤ 0)
    {u : ℝ} (hu1 : u ∈ Ioo (subDelayOfVel c x₀ v₀ hT ω i j 0) (subDelayOfVel c x₀ v₀ hT ω i j t₁))
    (hu2 : u ∈ Ioo (subDelayOfVel c x₀ v₀ hT κ i j 0) (subDelayOfVel c x₀ v₀ hT κ i j t₁)) :
    let q : ℝ := (c - m)⁻¹
    let Ce : ℝ := 2 * c⁻¹ * (c + m) ^ 2 * q ^ 2 * (m * (c + m) * q ^ 2 + 1)
    let Cs : ℝ := m * q * Ce + (c + m) * q ^ 2 * (m * Ce + 2 * m * (c + m) * q ^ 2 + 1)
    let s₁ := invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT ω i j)
    let s₂ := invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT κ i j)
    ‖(ψ (c * (s₁ u - u)) * invSubDeriv c x₀ v₀ hT ω i j s₁ u -
        ψ (c * (s₂ u - u)) * invSubDeriv c x₀ v₀ hT κ i j s₂ u) • v₀ j u‖ ≤
      m * (Lψ * c * (c + m) ^ 2 * q ^ 3 + Cs) * dist ω κ := by
  intro q Ce Cs s₁ s₂
  have hm0 : 0 ≤ m := hs0.trans hsm
  have hc0 : 0 < c := hm0.trans_lt hmc
  have hcm : 0 < c - m := sub_pos.mpr hmc
  have hcp : 0 < c + m := by linarith
  have hq0 : 0 < q := inv_pos.mpr hcm
  have hLψ : 0 ≤ Lψ := hψ.nonneg_lip
  have hCe_nn : 0 ≤ Ce := by dsimp only [Ce]; positivity
  have hCs_nn : 0 ≤ Cs := by dsimp only [Cs]; positivity
  set u₁ := subDelayOfVel c x₀ v₀ hT ω i j; set u₂ := subDelayOfVel c x₀ v₀ hT κ i j
  obtain ⟨hr₁, hr₁_eq⟩ := invSubDelay_mem_Ioo hsm hmc hic hv₀ hω i j ht₁ hu1
  obtain ⟨hr₂, hr₂_eq⟩ := invSubDelay_mem_Ioo hsm hmc hic hv₀ hκ i j ht₁ hu2
  set r₁ := s₁ u; set r₂ := s₂ u
  have hr₁_pos : 0 < r₁ := hr₁.1
  have hr₂_pos : 0 < r₂ := hr₂.1
  have hr₁T : r₁ ∈ Set.Icc 0 T := ⟨hr₁_pos.le, hr₁.2.le.trans ht₁.2⟩
  have hr₂T : r₂ ∈ Set.Icc 0 T := ⟨hr₂_pos.le, hr₂.2.le.trans ht₁.2⟩
  have hr₁_1 : r₁ ≤ 1 := hr₁T.2.trans hT1
  have hu_np : u ≤ 0 := hu1.2.le.trans hu₁_np
  have hr₁_eq' : subDelayOfVel c x₀ v₀ hT ω i j r₁ = u := hr₁_eq
  have hr₂_eq' : subDelayOfVel c x₀ v₀ hT κ i j r₂ = u := hr₂_eq
  have hr_ratio : r₁ ≤ (c + m) ^ 2 * q ^ 2 * r₂ := by
    have hb₁ := (subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hω i j (left_mem_Icc.mpr hT) hr₁T
      hr₁_pos.le).1
    have hb₂ := (subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hκ i j (left_mem_Icc.mpr hT) hr₂T
      hr₂_pos.le).2
    have h0 := subDelayOfVel_zero_congr hsm hmc hic hv₀ hω hκ i j
    rw [sub_zero, hr₁_eq'] at hb₁
    rw [sub_zero, hr₂_eq', ← h0] at hb₂
    have hle : ((c - m) / (c + m)) * r₁ ≤ ((c + m) / (c - m)) * r₂ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg hcp.le hcm.le)
    have hcan : ((c + m) / (c - m)) * (((c - m) / (c + m)) * r₁) = r₁ := by
      field_simp [hcm.ne', hcp.ne']
    rw [hcan] at hmul
    exact hmul.trans_eq (by dsimp only [q]; field_simp [hcm.ne'])
  have hr_diff : |r₁ - r₂| ≤ (c + m) * q ^ 2 * r₁ * dist ω κ := by
    have hbi : ((c - m) / (c + m)) * |r₁ - r₂| ≤ |u₂ r₁ - u₂ r₂| := by
      rcases le_total r₁ r₂ with h | h
      · rw [abs_sub_comm r₁ r₂, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (u₂ r₁) (u₂ r₂)]
        exact (subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hκ i j hr₁T hr₂T h).1.trans (le_abs_self _)
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        exact (subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hκ i j hr₂T hr₁T h).1.trans (le_abs_self _)
    have hub : |u₁ r₁ - u₂ r₁| ≤ r₁ * q * dist ω κ :=
      (subDelayOfVel_abs_sub_le hsm hmc hic hv₀ hω hκ i j hr₁T).1
        (by rw [hr₁_eq']; exact hu_np)
    have hub' : |u₂ r₁ - u₂ r₂| ≤ r₁ * q * dist ω κ := by
      change |subDelayOfVel c x₀ v₀ hT κ i j r₁ - subDelayOfVel c x₀ v₀ hT κ i j r₂| ≤ _
      rw [hr₂_eq', ← hr₁_eq', abs_sub_comm]
      exact hub
    have hmul := mul_le_mul_of_nonneg_left (hbi.trans hub') (div_nonneg hcp.le hcm.le)
    rw [show ((c + m) / (c - m)) * (((c - m) / (c + m)) * |r₁ - r₂|) = |r₁ - r₂|
      from by field_simp [hcm.ne', hcp.ne']] at hmul
    exact hmul.trans_eq (by dsimp only [q]; ring)
  set z₁ := x₀ j u - extPos x₀ v₀ hT ω i r₁; set e₁ := ‖z₁‖⁻¹ • z₁
  set z₂ := x₀ j u - extPos x₀ v₀ hT κ i r₂; set e₂ := ‖z₂‖⁻¹ • z₂
  have hb₁ := subDelay_denom_bounds hs0 hsm hmc hic hv₀ hω i j hr₁T hr₁_pos hr₁_eq hu_np
  have hb₂ := subDelay_denom_bounds hs0 hsm hmc hic hv₀ hκ i j hr₂T hr₂_pos hr₂_eq hu_np
  have hz_diff : ‖z₁ - z₂‖ ≤ (m * (c + m) * q ^ 2 + 1) * r₁ * dist ω κ := by
    have hzx : z₁ - z₂ = (extPos x₀ v₀ hT κ i r₂ - extPos x₀ v₀ hT κ i r₁) +
        (extPos x₀ v₀ hT κ i r₁ - extPos x₀ v₀ hT ω i r₁) := by dsimp only [z₁, z₂]; abel
    have h2 : ‖extPos x₀ v₀ hT κ i r₁ - extPos x₀ v₀ hT ω i r₁‖ ≤ r₁ * dist ω κ :=
      (extPos_sub_norm_le hic hv₀.continuousOn hκ hω i hr₁T.2).trans_eq
        (by rw [max_eq_left hr₁_pos.le, dist_comm])
    rw [hzx]
    calc
      ‖_ + _‖ ≤ ‖extPos x₀ v₀ hT κ i r₂ - extPos x₀ v₀ hT κ i r₁‖ +
          ‖extPos x₀ v₀ hT κ i r₁ - extPos x₀ v₀ hT ω i r₁‖ := norm_add_le _ _
      _ ≤ m * |r₁ - r₂| + r₁ * dist ω κ := by
          rw [abs_sub_comm r₁ r₂]
          exact add_le_add (extPos_lip hsm hic hv₀ hκ i r₂ hr₂T.2 r₁ hr₁T.2) h2
      _ ≤ m * ((c + m) * q ^ 2 * r₁ * dist ω κ) + r₁ * dist ω κ :=
          add_le_add (mul_le_mul_of_nonneg_left hr_diff hm0) le_rfl
      _ = (m * (c + m) * q ^ 2 + 1) * r₁ * dist ω κ := by ring
  have he_diff : ‖e₁ - e₂‖ ≤ Ce * dist ω κ := by
    have hz₂_lb : c * r₂ ≤ ‖z₂‖ := by rw [hb₂.1]; nlinarith
    have hz_le : ‖z₁ - z₂‖ ≤
        (m * (c + m) * q ^ 2 + 1) * ((c + m) ^ 2 * q ^ 2 * r₂) * dist ω κ :=
      hz_diff.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hr_ratio (by positivity)) dist_nonneg)
    refine (unitVec_sub_norm_le hb₂.2.1).trans ?_
    calc
      2 * ‖z₁ - z₂‖ / ‖z₂‖
          ≤ 2 * ((m * (c + m) * q ^ 2 + 1) * ((c + m) ^ 2 * q ^ 2 * r₂) * dist ω κ) / (c * r₂) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hz_le zero_le_two)
              (mul_pos hc0 hr₂_pos) hz₂_lb
      _ = Ce * dist ω κ := by dsimp only [Ce]; field_simp [hc0.ne', hr₂_pos.ne']
  have hr_bd : |r₁ - r₂| ≤ (c + m) * q ^ 2 * dist ω κ := hr_diff.trans (by
    have hle1 := mul_le_mul_of_nonneg_left hr₁_1 (by positivity : 0 ≤ (c + m) * q ^ 2)
    have hle2 := mul_le_mul_of_nonneg_right hle1 (dist_nonneg (x := ω) (y := κ))
    linarith)
  have hsd_diff : |invSubDeriv c x₀ v₀ hT ω i j s₁ u -
      invSubDeriv c x₀ v₀ hT κ i j s₂ u| ≤ Cs * dist ω κ := by
    set n₁ := c + inner ℝ e₁ (v₀ j u); set d₁ := c + inner ℝ e₁ (extVel v₀ hT ω i r₁)
    set n₂ := c + inner ℝ e₂ (v₀ j u); set d₂ := c + inner ℝ e₂ (extVel v₀ hT κ i r₂)
    have hd₁ : 0 < d₁ := by linarith [hb₁.2.2.2.2.1]
    have hd₂ : 0 < d₂ := by linarith [hb₂.2.2.2.2.1]
    have hn₂_nn : 0 ≤ n₂ := by linarith [hb₂.2.2.2.1.1]
    have heq_sd : invSubDeriv c x₀ v₀ hT ω i j s₁ u - invSubDeriv c x₀ v₀ hT κ i j s₂ u =
        (n₁ - n₂) / d₁ + n₂ * (d₂ - d₁) / (d₁ * d₂) := by
      have hi1 : invSubDeriv c x₀ v₀ hT ω i j s₁ u = n₁ / d₁ := by
        rw [invSubDeriv_def]
      have hi2 : invSubDeriv c x₀ v₀ hT κ i j s₂ u = n₂ / d₂ := by
        rw [invSubDeriv_def]
      rw [hi1, hi2]
      field_simp [hd₁.ne', hd₂.ne']; ring
    have hn_diff : |n₁ - n₂| ≤ m * Ce * dist ω κ := by
      rw [show n₁ - n₂ = inner ℝ (e₁ - e₂) (v₀ j u) from by
        dsimp only [n₁, n₂]; rw [inner_sub_left]; ring]
      exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul he_diff
        ((hv₀.norm_le j hu_np).trans hsm) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hv_diff : ‖extVel v₀ hT ω i r₁ - extVel v₀ hT κ i r₂‖ ≤
        (2 * m * (c + m) * q ^ 2 + 1) * dist ω κ := by
      rw [show extVel v₀ hT ω i r₁ - extVel v₀ hT κ i r₂ =
        (extVel v₀ hT ω i r₁ - extVel v₀ hT ω i r₂) +
          (extVel v₀ hT ω i r₂ - extVel v₀ hT κ i r₂) from by abel]
      exact ((norm_add_le _ _).trans (add_le_add ((extVel_norm_sub_le hω i hr₁T hr₂T).trans
        (mul_le_mul_of_nonneg_left hr_bd (by positivity)))
        (velBall_dist_apply hω hκ i hr₂T))).trans_eq (by ring)
    have hd_diff : |d₂ - d₁| ≤ (m * Ce + 2 * m * (c + m) * q ^ 2 + 1) * dist ω κ := by
      rw [show d₂ - d₁ = -(inner ℝ (e₁ - e₂) (extVel v₀ hT ω i r₁) +
        inner ℝ e₂ (extVel v₀ hT ω i r₁ - extVel v₀ hT κ i r₂)) from by
        dsimp only [d₁, d₂]; rw [inner_sub_left, inner_sub_right]; ring, abs_neg]
      have hi1 : |inner ℝ (e₁ - e₂) (extVel v₀ hT ω i r₁)| ≤ m * Ce * dist ω κ :=
        (abs_real_inner_le_norm _ _).trans ((mul_le_mul he_diff
          ((extVel_inVelSpace hsm hv₀ hω).norm_le i hr₁T.2) (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
      have hi2 : |inner ℝ e₂ (extVel v₀ hT ω i r₁ - extVel v₀ hT κ i r₂)| ≤
          (2 * m * (c + m) * q ^ 2 + 1) * dist ω κ :=
        (abs_real_inner_le_norm _ _).trans (by rw [hb₂.2.2.1, one_mul]; exact hv_diff)
      exact ((abs_add_le _ _).trans (add_le_add hi1 hi2)).trans_eq (by ring)
    have hterm1 : |(n₁ - n₂) / d₁| ≤ m * q * Ce * dist ω κ := by
      rw [abs_div, abs_of_pos hd₁, div_eq_mul_inv]
      exact (mul_le_mul hn_diff (inv_anti₀ hcm hb₁.2.2.2.2.1) (inv_nonneg.mpr hd₁.le)
        (by positivity)).trans_eq (by dsimp only [q]; ring)
    have hterm2 : |n₂ * (d₂ - d₁) / (d₁ * d₂)| ≤
        (c + m) * q ^ 2 * (m * Ce + 2 * m * (c + m) * q ^ 2 + 1) * dist ω κ := by
      rw [abs_div, abs_mul, abs_of_nonneg hn₂_nn, abs_of_pos (mul_pos hd₁ hd₂), div_eq_mul_inv]
      have hinv : (d₁ * d₂)⁻¹ ≤ q ^ 2 := by
        rw [show q ^ 2 = ((c - m) * (c - m))⁻¹ from by dsimp only [q]; rw [inv_pow, sq]]
        exact inv_anti₀ (mul_pos hcm hcm) (mul_le_mul hb₁.2.2.2.2.1 hb₂.2.2.2.2.1 hcm.le hd₁.le)
      exact (mul_le_mul (mul_le_mul hb₂.2.2.2.1.2 hd_diff (abs_nonneg _) hcp.le) hinv
        (inv_nonneg.mpr (mul_pos hd₁ hd₂).le) (by positivity)).trans_eq (by ring)
    rw [heq_sd]
    exact ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by dsimp only [Cs]; ring)
  have hsd₁ := invSubDeriv_bounds hs0 hsm hmc hic hv₀ hω i j ht₁ hu₁_np hu1
  have hr₁_sub : 0 ≤ r₁ - u := by linarith [hr₁.1, hu_np]
  have hr₂_sub : 0 ≤ r₂ - u := by linarith [hr₂.1, hu_np]
  have hψ_diff : |ψ (c * (r₁ - u)) - ψ (c * (r₂ - u))| ≤ Lψ * c * (c + m) * q ^ 2 * dist ω κ := by
    have h1 := hψ.abs_sub_le (mul_nonneg hc0.le hr₁_sub) (mul_nonneg hc0.le hr₂_sub)
    rw [show c * (r₁ - u) - c * (r₂ - u) = c * (r₁ - r₂) from by ring, abs_mul, abs_of_pos hc0]
      at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_bd hc0.le)
      hLψ).trans_eq (by ring))
  have hψ₂_le : |ψ (c * (r₂ - u))| ≤ 1 := by
    have hnn : 0 ≤ c * (r₂ - u) := mul_nonneg hc0.le hr₂_sub
    rw [abs_of_nonneg (hψ.nonneg hnn)]; exact hψ.le_one hnn
  have hcoef : |ψ (c * (r₁ - u)) * invSubDeriv c x₀ v₀ hT ω i j s₁ u -
      ψ (c * (r₂ - u)) * invSubDeriv c x₀ v₀ hT κ i j s₂ u| ≤
      (Lψ * c * (c + m) ^ 2 * q ^ 3 + Cs) * dist ω κ := by
    set sd₁ := invSubDeriv c x₀ v₀ hT ω i j s₁ u
    set sd₂ := invSubDeriv c x₀ v₀ hT κ i j s₂ u
    rw [show ψ (c * (r₁ - u)) * sd₁ - ψ (c * (r₂ - u)) * sd₂ =
      (ψ (c * (r₁ - u)) - ψ (c * (r₂ - u))) * sd₁ + ψ (c * (r₂ - u)) * (sd₁ - sd₂) from by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hsd₁.1]
    have hsd₁_le : sd₁ ≤ (c + m) * q :=
      hsd₁.2.trans_eq (by dsimp only [q]; rw [div_eq_mul_inv])
    exact (add_le_add (mul_le_mul hψ_diff hsd₁_le hsd₁.1 (by positivity))
      (mul_le_mul hψ₂_le hsd_diff (abs_nonneg _) zero_le_one)).trans_eq (by ring)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul hcoef ((hv₀.norm_le j hu_np).trans hsm) (norm_nonneg _)
    (by positivity)).trans_eq (by ring)

private lemma integral_ic_sub_norm_le {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T t₁ : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T} (hT1 : T ≤ 1)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω κ : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (hκ : κ ∈ velBall v₀ m T hT)
    (i j : Fin N) (ht₁ : t₁ ∈ Set.Icc 0 T)
    (hu₁_np : subDelayOfVel c x₀ v₀ hT ω i j t₁ ≤ 0)
    (hu₂_np : subDelayOfVel c x₀ v₀ hT κ i j t₁ ≤ 0) :
    let q : ℝ := (c - m)⁻¹
    let Ce : ℝ := 2 * c⁻¹ * (c + m) ^ 2 * q ^ 2 * (m * (c + m) * q ^ 2 + 1)
    let Cs : ℝ := m * q * Ce + (c + m) * q ^ 2 * (m * Ce + 2 * m * (c + m) * q ^ 2 + 1)
    ‖(∫ r in (0 : ℝ)..t₁,
        ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ •
          v₀ j (subDelayOfVel c x₀ v₀ hT ω i j r)) -
      (∫ r in (0 : ℝ)..t₁,
        ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extPos x₀ v₀ hT κ i r‖ •
          v₀ j (subDelayOfVel c x₀ v₀ hT κ i j r))‖ ≤
      (m * (c + m) * q ^ 2 + m * (c + m) * q * (Lψ * c * (c + m) ^ 2 * q ^ 3 + Cs)) * T *
        dist ω κ := by
  intro q Ce Cs
  have hm0 : 0 ≤ m := hs0.trans hsm; have hc0 : 0 < c := hm0.trans_lt hmc
  have hcm : 0 < c - m := sub_pos.mpr hmc; have hcp : 0 < c + m := by linarith
  have hq0 : 0 < q := inv_pos.mpr hcm
  set u₁ := subDelayOfVel c x₀ v₀ hT ω i j; set u₂ := subDelayOfVel c x₀ v₀ hT κ i j
  set s₁ := invSubDelay t₁ u₁; set s₂ := invSubDelay t₁ u₂
  let f₁ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ (ψ (c * (s₁ u - u)) * invSubDeriv c x₀ v₀ hT ω i j s₁ u) • v₀ j u
  let f₂ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun u ↦ (ψ (c * (s₂ u - u)) * invSubDeriv c x₀ v₀ hT κ i j s₂ u) • v₀ j u
  rw [integral_delayed_vel_ic hs0 hsm hmc hic hv₀ hω i j ht₁ hu₁_np,
    integral_delayed_vel_ic hs0 hsm hmc hic hv₀ hκ i j ht₁ hu₂_np]
  have hint₁ : IntervalIntegrable f₁ volume (u₁ 0) (u₁ t₁) :=
    intervalIntegrable_delayed_vel_ic hψ hs0 hsm hmc hic hv₀ hω i j ht₁ hu₁_np
  have hint₂ : IntervalIntegrable f₂ volume (u₂ 0) (u₂ t₁) :=
    intervalIntegrable_delayed_vel_ic hψ hs0 hsm hmc hic hv₀ hκ i j ht₁ hu₂_np
  change ‖(∫ u in (u₁ 0)..(u₁ t₁), f₁ u) - (∫ u in (u₂ 0)..(u₂ t₁), f₂ u)‖ ≤ _
  have hu0_eq : u₂ 0 = u₁ 0 := (subDelayOfVel_zero_congr hsm hmc hic hv₀ hω hκ i j).symm
  rw [hu0_eq] at hint₂ ⊢
  set a := u₁ 0; set b₁ := u₁ t₁; set b₂ := u₂ t₁; set b := min b₁ b₂
  have hu01 : a ≤ b₁ := by
    have hb := (subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hω i j (left_mem_Icc.mpr hT) ht₁ ht₁.1).1
    nlinarith [div_nonneg hcm.le hcp.le, sub_nonneg.mpr ht₁.1]
  have hu02 : a ≤ b₂ := by
    have hb := (subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hκ i j (left_mem_Icc.mpr hT) ht₁ ht₁.1).1
    nlinarith [div_nonneg hcm.le hcp.le, sub_nonneg.mpr ht₁.1, hu0_eq]
  have hab : a ≤ b := le_min hu01 hu02
  have hint₁_ab : IntervalIntegrable f₁ volume a b :=
    hint₁.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hu01]; exact ⟨hab, min_le_left _ _⟩))
  have hint₁_bb : IntervalIntegrable f₁ volume b b₁ := hint₁.mono_set
    (uIcc_subset_uIcc (by rw [uIcc_of_le hu01]; exact ⟨hab, min_le_left _ _⟩) right_mem_uIcc)
  have hint₂_ab : IntervalIntegrable f₂ volume a b :=
    hint₂.mono_set (uIcc_subset_uIcc_left (by rw [uIcc_of_le hu02]; exact ⟨hab, min_le_right _ _⟩))
  have hint₂_bb : IntervalIntegrable f₂ volume b b₂ := hint₂.mono_set
    (uIcc_subset_uIcc (by rw [uIcc_of_le hu02]; exact ⟨hab, min_le_right _ _⟩) right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint₁_ab hint₁_bb,
    ← intervalIntegral.integral_add_adjacent_intervals hint₂_ab hint₂_bb,
    show (∫ u in a..b, f₁ u) + (∫ u in b..b₁, f₁ u) - ((∫ u in a..b, f₂ u) + (∫ u in b..b₂, f₂ u))
      = (∫ u in a..b, (f₁ u - f₂ u)) + ((∫ u in b..b₁, f₁ u) - (∫ u in b..b₂, f₂ u)) from by
        rw [intervalIntegral.integral_sub hint₁_ab hint₂_ab]; abel]
  have hmain : ‖∫ u in a..b, (f₁ u - f₂ u)‖ ≤
      m * (c + m) * q * (Lψ * c * (c + m) ^ 2 * q ^ 3 + Cs) * T * dist ω κ := by
    have hCe : 0 ≤ Ce := by dsimp only [Ce]; positivity
    have hCs : 0 ≤ Cs := by dsimp only [Cs]; positivity
    have hC_nn : 0 ≤ m * (Lψ * c * (c + m) ^ 2 * q ^ 3 + Cs) * dist ω κ := by
      have := hψ.nonneg_lip; positivity
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := b)
      (f := fun u ↦ f₁ u - f₂ u) (C := m * (Lψ * c * (c + m) ^ 2 * q ^ 3 + Cs) * dist ω κ) ?_
    · have hlen : |b - a| ≤ (c + m) * q * T := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]
        have hb1 := (subDelayOfVel_biLip hs0 hsm hmc hic hv₀ hω i j (left_mem_Icc.mpr hT) ht₁
          ht₁.1).2
        calc
          b - a ≤ b₁ - a := sub_le_sub_right (min_le_left _ _) a
          _ ≤ ((c + m) / (c - m)) * (t₁ - 0) := hb1
          _ ≤ (c + m) * q * T := by
              rw [sub_zero, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left ht₁.2 (by positivity)
      exact (hbd.trans (mul_le_mul_of_nonneg_left hlen hC_nn)).trans_eq (by ring)
    · rw [uIoc_of_le hab]
      filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬ u ≠ b} = 0)] with u hu hmem
      dsimp only [f₁, f₂]
      rw [← sub_smul]
      exact invSubDelay_integrand_sub_le hT1 hψ hs0 hsm hmc hic hv₀ hω hκ i j ht₁ hu₁_np hu₂_np
        ⟨hmem.1, (lt_of_le_of_ne hmem.2 hu).trans_le (min_le_left _ _)⟩
        ⟨hu0_eq.trans_lt hmem.1, (lt_of_le_of_ne hmem.2 hu).trans_le (min_le_right _ _)⟩
  have htail : ‖(∫ u in b..b₁, f₁ u) - (∫ u in b..b₂, f₂ u)‖ ≤
      m * (c + m) * q ^ 2 * T * dist ω κ := by
    have hb_diff : |b₁ - b₂| ≤ T * q * dist ω κ :=
      ((subDelayOfVel_abs_sub_le hsm hmc hic hv₀ hω hκ i j ht₁).1 hu₁_np).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht₁.2 hq0.le) dist_nonneg)
    have hfk : ∀ {κ₀ : VelMap N d T} (hκ₀ : κ₀ ∈ velBall v₀ m T hT)
        (hu₀_np : subDelayOfVel c x₀ v₀ hT κ₀ i j t₁ ≤ 0) {u : ℝ},
        u ∈ Ioo (subDelayOfVel c x₀ v₀ hT κ₀ i j 0) (subDelayOfVel c x₀ v₀ hT κ₀ i j t₁) →
        ‖(ψ (c * (invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT κ₀ i j) u - u)) *
          invSubDeriv c x₀ v₀ hT κ₀ i j (invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT κ₀ i j)) u) •
          v₀ j u‖ ≤ m * (c + m) * q := fun {κ₀} hκ₀ hu₀_np {u} hu ↦ by
      obtain ⟨hr, _⟩ := invSubDelay_mem_Ioo hsm hmc hic hv₀ hκ₀ i j ht₁ hu
      have hsd := invSubDeriv_bounds hs0 hsm hmc hic hv₀ hκ₀ i j ht₁ hu₀_np hu
      have hc1 : 0 ≤ c * (invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT κ₀ i j) u - u) :=
        mul_nonneg (hm0.trans hmc.le) (by linarith [hr.1, hu.2, hu₀_np])
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hψ.nonneg hc1) hsd.1)]
      have hsd_q : invSubDeriv c x₀ v₀ hT κ₀ i j
          (invSubDelay t₁ (subDelayOfVel c x₀ v₀ hT κ₀ i j)) u ≤ (c + m) * q :=
        hsd.2.trans_eq (div_eq_mul_inv (c + m) (c - m))
      exact (mul_le_mul (mul_le_mul (hψ.le_one hc1) hsd_q hsd.1 zero_le_one)
        ((hv₀.norm_le j (hu.2.le.trans hu₀_np)).trans hsm)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    rcases le_total b₁ b₂ with h12 | h21
    · dsimp only [b]
      rw [min_eq_left h12, intervalIntegral.integral_same, zero_sub, norm_neg]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := b₁) (b := b₂)
        (f := f₂) (C := m * (c + m) * q) ?_
      · rw [abs_sub_comm b₁ b₂] at hb_diff
        exact (hbd.trans (mul_le_mul_of_nonneg_left hb_diff (by positivity))).trans_eq (by ring)
      · rw [uIoc_of_le h12]
        filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬ u ≠ b₂} = 0)] with u hu hmem
        exact hfk hκ hu₂_np ⟨hu0_eq.trans_lt (hu01.trans_lt hmem.1), lt_of_le_of_ne hmem.2 hu⟩
    · dsimp only [b]
      rw [min_eq_right h21, intervalIntegral.integral_same, sub_zero]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := b₂) (b := b₁)
        (f := f₁) (C := m * (c + m) * q) ?_
      · exact (hbd.trans (mul_le_mul_of_nonneg_left hb_diff (by positivity))).trans_eq (by ring)
      · rw [uIoc_of_le h21]
        filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬ u ≠ b₁} = 0)] with u hu hmem
        exact hfk hω hu₁_np ⟨hu02.trans_lt hmem.1, lt_of_le_of_ne hmem.2 hu⟩
  exact ((norm_add_le _ _).trans (add_le_add hmain htail)).trans_eq (by ring)

private lemma picardOp_vj_diff_le {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} {hT : 0 ≤ T} (hT1 : T ≤ 1)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsm : s < m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω κ : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (hκ : κ ∈ velBall v₀ m T hT)
    (i j : Fin N) (t : Set.Icc (0 : ℝ) T)
    (hψD : ∀ {r : ℝ}, r ∈ Set.Icc 0 T →
      |ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ -
        ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extPos x₀ v₀ hT κ i r‖| ≤
        2 * Lψ * c * (c - m)⁻¹ * T * dist ω κ) :
    let q : ℝ := (c - m)⁻¹
    let Ce : ℝ := 2 * c⁻¹ * (c + m) ^ 2 * q ^ 2 * (m * (c + m) * q ^ 2 + 1)
    let Cs : ℝ := m * q * Ce + (c + m) * q ^ 2 * (m * Ce + 2 * m * (c + m) * q ^ 2 + 1)
    ‖(∫ r in (0 : ℝ)..(t : ℝ),
        ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ •
          extVel v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r)) -
      (∫ r in (0 : ℝ)..(t : ℝ),
        ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extPos x₀ v₀ hT κ i r‖ •
          extVel v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r))‖ ≤
      (2 + 4 * m * q + 4 * m * Lψ * c * q + 10 * m * (c + m) * q ^ 2 +
        m * (c + m) * q * (Lψ * c * (c + m) ^ 2 * q ^ 3 + Cs)) * T * dist ω κ := by
  intro q Ce Cs
  have hm0 : 0 ≤ m := hs0.trans hsm.le; have hc0 : 0 < c := hm0.trans_lt hmc
  have hcm : 0 < c - m := sub_pos.mpr hmc; have hcp : 0 < c + m := by linarith
  have hq0 : 0 < q := inv_pos.mpr hcm
  have h_nonpos : ∀ {κ₀ : VelMap N d T} (hκ₀ : κ₀ ∈ velBall v₀ m T hT),
      let S := {r ∈ Set.Icc 0 (t : ℝ) | subDelayOfVel c x₀ v₀ hT κ₀ i j r ≤ 0}
      sSup S ∈ Set.Icc 0 (t : ℝ) ∧ subDelayOfVel c x₀ v₀ hT κ₀ i j (sSup S) ≤ 0 ∧
        (sSup S < (t : ℝ) → subDelayOfVel c x₀ v₀ hT κ₀ i j (sSup S) = 0) := by
    intro κ₀ hκ₀ S
    have hcont : ContinuousOn (subDelayOfVel c x₀ v₀ hT κ₀ i j) (Set.Icc 0 (t : ℝ)) :=
      (continuousOn_subDelay_parts hψ hsm.le hmc hic hv₀ hκ₀ i j).1.mono
        (Icc_subset_Icc_right t.2.2)
    have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, t.2.1⟩, by
      have hd0 := delayTime_nonneg c (extPos x₀ v₀ hT κ₀ j) (extPos x₀ v₀ hT κ₀ i 0) 0
      change 0 - delayTime c (extPos x₀ v₀ hT κ₀ j) (extPos x₀ v₀ hT κ₀ i 0) 0 ≤ 0
      linarith⟩
    have hs_mem : sSup S ∈ S :=
      (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
        ⟨0, h0_mem⟩ ⟨(t : ℝ), fun _ hr ↦ hr.1.2⟩
    refine ⟨hs_mem.1, hs_mem.2, fun hlt ↦ le_antisymm hs_mem.2 ?_⟩
    by_contra hneg
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      (((hcont (sSup S) hs_mem.1).mono (Icc_subset_Icc_left hs_mem.1.1)).eventually
        (gt_mem_nhds (lt_of_not_ge hneg))))
    let r₀ := min (sSup S + δ / 2) (t : ℝ)
    have hr₀_gt : sSup S < r₀ := lt_min (by linarith) hlt
    exact hr₀_gt.not_ge (le_csSup ⟨(t : ℝ), fun _ hr ↦ hr.1.2⟩
      ⟨⟨hs_mem.1.1.trans hr₀_gt.le, min_le_right _ _⟩, (hball (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr₀_gt.le)]
        linarith [min_le_left (sSup S + δ / 2) (t : ℝ)]) ⟨hr₀_gt.le, min_le_right _ _⟩).le⟩)
  let t₁ := sSup {r ∈ Set.Icc 0 (t : ℝ) | subDelayOfVel c x₀ v₀ hT ω i j r ≤ 0}
  let t₂ := sSup {r ∈ Set.Icc 0 (t : ℝ) | subDelayOfVel c x₀ v₀ hT κ i j r ≤ 0}
  wlog h12 : t₁ ≤ t₂ generalizing ω κ
  · rw [norm_sub_rev, dist_comm]
    exact this hκ hω (fun {r} hr ↦ by rw [abs_sub_comm, dist_comm]; exact hψD hr)
      (le_of_not_ge h12)
  have ht₁_spec := h_nonpos hω; have ht₂_spec := h_nonpos hκ
  have ht₁Icc : t₁ ∈ Set.Icc 0 T := Icc_subset_Icc_right t.2.2 ht₁_spec.1
  have ht₂Icc : t₂ ∈ Set.Icc 0 T := Icc_subset_Icc_right t.2.2 ht₂_spec.1
  have hu₂_t₁_np : subDelayOfVel c x₀ v₀ hT κ i j t₁ ≤ 0 := by
    have hb := (subDelayOfVel_biLip hs0 hsm.le hmc hic hv₀ hκ i j ht₁Icc ht₂Icc h12).1
    have : 0 ≤ ((c - m) / (c + m)) * (t₂ - t₁) :=
      mul_nonneg (div_nonneg hcm.le hcp.le) (sub_nonneg.mpr h12)
    linarith [ht₂_spec.2.1]
  let F : VelMap N d T → ℝ → EuclideanSpace ℝ (Fin d) := fun κ₀ r ↦
    ψ ‖extPos x₀ v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r) - extPos x₀ v₀ hT κ₀ i r‖ •
      extVel v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r)
  have hI : ∀ {κ₀ : VelMap N d T} (hκ₀ : κ₀ ∈ velBall v₀ m T hT) {a b : ℝ},
      0 ≤ a → a ≤ b → b ≤ (t : ℝ) → IntervalIntegrable (F κ₀) volume a b :=
    fun {κ₀} hκ₀ {a b} ha hab hb ↦
      have hp := continuousOn_subDelay_parts hψ hsm.le hmc hic hv₀ hκ₀ i j
      ((hp.2.1.smul hp.2.2).mono (by
        rw [uIcc_of_le hab]
        exact fun x hx ↦ ⟨ha.trans hx.1, hx.2.trans (hb.trans t.2.2)⟩)).intervalIntegrable
  have hsplit : ∀ {κ₀ : VelMap N d T} (hκ₀ : κ₀ ∈ velBall v₀ m T hT),
      ∫ r in (0 : ℝ)..(t : ℝ), F κ₀ r =
        (∫ r in (0 : ℝ)..t₁, F κ₀ r) + (∫ r in t₁..t₂, F κ₀ r) +
          (∫ r in t₂..(t : ℝ), F κ₀ r) := fun {κ₀} hκ₀ ↦ by
    have h01 := hI hκ₀ le_rfl ht₁_spec.1.1 (h12.trans ht₂_spec.1.2)
    have h12i := hI hκ₀ ht₁_spec.1.1 h12 ht₂_spec.1.2
    rw [intervalIntegral.integral_add_adjacent_intervals h01 h12i,
      intervalIntegral.integral_add_adjacent_intervals (h01.trans h12i)
        (hI hκ₀ ht₂_spec.1.1 ht₂_spec.1.2 le_rfl)]
  change ‖(∫ r in (0 : ℝ)..(t : ℝ), F ω r) - (∫ r in (0 : ℝ)..(t : ℝ), F κ r)‖ ≤ _
  rw [hsplit hω, hsplit hκ,
    show ((∫ r in (0 : ℝ)..t₁, F ω r) + (∫ r in t₁..t₂, F ω r) + (∫ r in t₂..(t : ℝ), F ω r)) -
      ((∫ r in (0 : ℝ)..t₁, F κ r) + (∫ r in t₁..t₂, F κ r) + (∫ r in t₂..(t : ℝ), F κ r)) =
      ((∫ r in (0 : ℝ)..t₁, F ω r) - (∫ r in (0 : ℝ)..t₁, F κ r)) +
      ((∫ r in t₁..t₂, F ω r) - (∫ r in t₁..t₂, F κ r)) +
      ((∫ r in t₂..(t : ℝ), F ω r) - (∫ r in t₂..(t : ℝ), F κ r)) from by abel]
  have hp1 : ‖(∫ r in (0 : ℝ)..t₁, F ω r) - (∫ r in (0 : ℝ)..t₁, F κ r)‖ ≤
      (m * (c + m) * q ^ 2 + m * (c + m) * q * (Lψ * c * (c + m) ^ 2 * q ^ 3 + Cs)) * T *
        dist ω κ := by
    have hcongr : ∀ {κ₀ : VelMap N d T} (hκ₀ : κ₀ ∈ velBall v₀ m T hT),
        subDelayOfVel c x₀ v₀ hT κ₀ i j t₁ ≤ 0 →
        ∫ r in (0 : ℝ)..t₁, F κ₀ r = ∫ r in (0 : ℝ)..t₁,
          ψ ‖extPos x₀ v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r) -
              extPos x₀ v₀ hT κ₀ i r‖ •
            v₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r) := fun {κ₀} hκ₀ hnp ↦
      intervalIntegral.integral_congr fun r hr ↦ by
        rw [uIcc_of_le ht₁_spec.1.1] at hr
        have hrT : r ∈ Set.Icc 0 T :=
          Icc_subset_Icc_right t.2.2 ⟨hr.1, hr.2.trans (h12.trans ht₂_spec.1.2)⟩
        have hb := (subDelayOfVel_biLip hs0 hsm.le hmc hic hv₀ hκ₀ i j hrT ht₁Icc hr.2).1
        have : 0 ≤ ((c - m) / (c + m)) * (t₁ - r) :=
          mul_nonneg (div_nonneg hcm.le hcp.le) (sub_nonneg.mpr hr.2)
        dsimp only [F]; rw [extVel_of_nonpos v₀ hT κ₀ j (by linarith)]
    rw [hcongr hω ht₁_spec.2.1, hcongr hκ hu₂_t₁_np]
    exact integral_ic_sub_norm_le hT1 hψ hs0 hsm.le hmc hic hv₀ hω hκ i j ht₁Icc ht₁_spec.2.1
      hu₂_t₁_np
  have hp2 : ‖(∫ r in t₁..t₂, F ω r) - (∫ r in t₁..t₂, F κ r)‖ ≤
      2 * m * (c + m) * q ^ 2 * T * dist ω κ := by
    have hlen : t₂ - t₁ ≤ (c + m) * q ^ 2 * T * dist ω κ := by
      rcases eq_or_lt_of_le h12 with heq | hlt
      · rw [heq, sub_self]; positivity
      · have hu1_0 := ht₁_spec.2.2 (hlt.trans_le ht₂_spec.1.2)
        have hb := (subDelayOfVel_biLip hs0 hsm.le hmc hic hv₀ hκ i j ht₁Icc ht₂Icc h12).1
        have hub := (subDelayOfVel_abs_sub_le hsm.le hmc hic hv₀ hω hκ i j ht₁Icc).1 ht₁_spec.2.1
        have hle_diff : ((c - m) / (c + m)) * (t₂ - t₁) ≤ T * q * dist ω κ := by
          have hneg_le : -subDelayOfVel c x₀ v₀ hT κ i j t₁ ≤
              |subDelayOfVel c x₀ v₀ hT ω i j t₁ - subDelayOfVel c x₀ v₀ hT κ i j t₁| := by
            rw [hu1_0, zero_sub]; exact le_abs_self _
          have ht1_le : t₁ * q * dist ω κ ≤ T * q * dist ω κ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht₁Icc.2 hq0.le) dist_nonneg
          linarith [ht₂_spec.2.1]
        have hmul := mul_le_mul_of_nonneg_left hle_diff (div_nonneg hcp.le hcm.le)
        rw [show ((c + m) / (c - m)) * (((c - m) / (c + m)) * (t₂ - t₁)) = t₂ - t₁
          from by field_simp [hcm.ne', hcp.ne']] at hmul
        exact hmul.trans_eq (by dsimp only [q]; ring)
    have hF : ∀ {κ₀ : VelMap N d T} (hκ₀ : κ₀ ∈ velBall v₀ m T hT),
        ‖∫ r in t₁..t₂, F κ₀ r‖ ≤ m * (t₂ - t₁) := fun {κ₀} hκ₀ ↦ by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₁) (b := t₂)
        (f := F κ₀) (C := m) fun r hr ↦ by
          rw [uIoc_of_le h12] at hr
          have hrT : r ∈ Set.Icc 0 T := ⟨ht₁_spec.1.1.trans hr.1.le, hr.2.trans ht₂Icc.2⟩
          dsimp only [F]; rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg (norm_nonneg _))]
          exact (mul_le_mul (hψ.le_one (norm_nonneg _))
            ((extVel_inVelSpace hsm.le hv₀ hκ₀).norm_le j ((sub_delayTime_le c _ _ r).trans hrT.2))
            (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rwa [abs_of_nonneg (sub_nonneg.mpr h12)] at hbd
    exact ((norm_sub_le _ _).trans (add_le_add (hF hω) (hF hκ))).trans
      ((mul_le_mul_of_nonneg_left hlen (by positivity : 0 ≤ m + m)).trans_eq' (by ring) |>.trans_eq
        (by ring))
  have hp3 : ‖(∫ r in t₂..(t : ℝ), F ω r) - (∫ r in t₂..(t : ℝ), F κ r)‖ ≤
      (1 + 4 * m * q + 2 * m * Lψ * c * q) * T * dist ω κ := by
    rw [← intervalIntegral.integral_sub (hI hω ht₂_spec.1.1 ht₂_spec.1.2 le_rfl)
      (hI hκ ht₂_spec.1.1 ht₂_spec.1.2 le_rfl)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := t₂) (b := (t : ℝ))
      (C := (1 + 4 * m * q + 2 * m * Lψ * c * q) * dist ω κ) fun r hr ↦ ?_).trans ?_
    · rw [uIoc_of_le ht₂_spec.1.2] at hr
      have hrT : r ∈ Set.Icc 0 T := ⟨ht₂_spec.1.1.trans hr.1.le, hr.2.trans t.2.2⟩
      have hr_gt : ∀ {κ₀ : VelMap N d T} {t₀ : ℝ},
          t₀ = sSup {u ∈ Set.Icc 0 (t : ℝ) | subDelayOfVel c x₀ v₀ hT κ₀ i j u ≤ 0} →
          t₀ < r → subDelayOfVel c x₀ v₀ hT κ₀ i j r ∈ Set.Icc 0 T := fun {κ₀ t₀} ht₀ hgt ↦ by
        refine ⟨le_of_not_gt fun hlt ↦ ?_, (sub_delayTime_le c _ _ r).trans hrT.2⟩
        have hbdd : BddAbove {u ∈ Set.Icc 0 (t : ℝ) | subDelayOfVel c x₀ v₀ hT κ₀ i j u ≤ 0} :=
          ⟨(t : ℝ), fun _ h ↦ h.1.2⟩
        have hle := le_csSup hbdd ⟨⟨hrT.1, hr.2⟩, hlt.le⟩
        linarith
      have hu1_mem := hr_gt (κ₀ := ω) rfl (h12.trans_lt hr.1)
      have hu2_mem := hr_gt (κ₀ := κ) rfl hr.1
      dsimp only [F]
      let pω := ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖
      let pκ := ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extPos x₀ v₀ hT κ i r‖
      let vω := extVel v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r)
      let vκ := extVel v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r)
      change ‖pω • vω - pκ • vκ‖ ≤ _
      rw [show pω • vω - pκ • vκ = (pω - pκ) • vω + pκ • (vω - vκ) from by
        simp only [smul_sub, sub_smul]; abel]
      have h1 : ‖(pω - pκ) • vω‖ ≤ 2 * m * Lψ * c * q * dist ω κ := by
        rw [norm_smul, Real.norm_eq_abs]
        have hLψ : 0 ≤ Lψ := hψ.nonneg_lip
        have hψ1 : |pω - pκ| ≤ 2 * Lψ * c * q * dist ω κ :=
          (hψD hrT).trans (by
            dsimp only [q]
            have := mul_le_mul_of_nonneg_left hT1
              (by positivity : 0 ≤ 2 * Lψ * c * (c - m)⁻¹ * dist ω κ)
            linarith)
        exact (mul_le_mul hψ1 ((extVel_inVelSpace hsm.le hv₀ hω).norm_le j hu1_mem.2)
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      have h2 : ‖pκ • (vω - vκ)‖ ≤ (1 + 4 * m * q) * dist ω κ := by
        rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg (norm_nonneg _))]
        have hv_diff : ‖vω - vκ‖ ≤ (1 + 4 * m * q) * dist ω κ := by
          let vωκ := extVel v₀ hT ω j (subDelayOfVel c x₀ v₀ hT κ i j r)
          rw [show vω - vκ = (vω - vωκ) + (vωκ - vκ) from by abel]
          have hub : |subDelayOfVel c x₀ v₀ hT ω i j r - subDelayOfVel c x₀ v₀ hT κ i j r| ≤
              2 * q * dist ω κ :=
            (subDelayOfVel_abs_sub_le hsm.le hmc hic hv₀ hω hκ i j hrT).2.trans (by
              dsimp only [q]
              have := mul_le_mul_of_nonneg_left (hrT.2.trans hT1)
                (by positivity : 0 ≤ 2 * (c - m)⁻¹ * dist ω κ)
              linarith)
          exact ((norm_add_le _ _).trans
            (add_le_add ((extVel_norm_sub_le hω j hu1_mem hu2_mem).trans
              (mul_le_mul_of_nonneg_left hub (by positivity)))
              (velBall_dist_apply hω hκ j hu2_mem))).trans_eq (by ring)
        exact (mul_le_mul (hψ.le_one (norm_nonneg _)) hv_diff (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
    · rw [abs_of_nonneg (sub_nonneg.mpr ht₂_spec.1.2)]
      have hlen : (t : ℝ) - t₂ ≤ T := by linarith [ht₂_spec.1.1, t.2.2]
      exact (mul_le_mul_of_nonneg_left hlen
        (by have := hψ.nonneg_lip; positivity)).trans_eq (by ring)
  have hsum := (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hp1 hp2)) hp3)
  have hCe : 0 ≤ Ce := by dsimp only [Ce]; positivity
  have hCs : 0 ≤ Cs := by dsimp only [Cs]; positivity
  have hLψ : 0 ≤ Lψ := hψ.nonneg_lip
  have hrest : 0 ≤ (1 + 2 * m * Lψ * c * q + 7 * m * (c + m) * q ^ 2) * T * dist ω κ := by
    positivity
  linarith

/-- Contractivity bound `dist (picardOp ω) (picardOp κ) ≤ (1 / 2) * dist ω κ` on `velBall`. -/
theorem picardOp_dist_le {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hTL : T ≤ localPicardTime s m c Lψ)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsm : s < m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    {ω κ : VelMap N d T} (hω : ω ∈ velBall v₀ m T hT) (hκ : κ ∈ velBall v₀ m T hT) :
    dist (picardOp ψ x₀ v₀ hT hψ hsm.le hmc hic hv₀ ω)
        (picardOp ψ x₀ v₀ hT hψ hsm.le hmc hic hv₀ κ) ≤ (1 / 2 : ℝ) * dist ω κ := by
  have hm0 : 0 < m := hs0.trans_lt hsm; have hc0 : 0 < c := hm0.trans hmc
  have hcm : 0 < c - m := sub_pos.mpr hmc; have hcp : 0 < c + m := by linarith
  have hLψ : 0 ≤ Lψ := hψ.nonneg_lip
  set q : ℝ := (c - m)⁻¹
  set Ce : ℝ := 2 * c⁻¹ * (c + m) ^ 2 * q ^ 2 * (m * (c + m) * q ^ 2 + 1)
  set Cs : ℝ := m * q * Ce + (c + m) * q ^ 2 * (m * Ce + 2 * m * (c + m) * q ^ 2 + 1)
  set K₀ : ℝ := 3 + 4 * m * q + 6 * m * Lψ * c * q + 10 * m * (c + m) * q ^ 2 +
    m * (c + m) * q * (Lψ * c * (c + m) ^ 2 * q ^ 3 + Cs)
  have hT8 : T ≤ 1 / 8 := hTL.trans (by
    rw [localPicardTime_def]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hT1 : T ≤ 1 := by linarith
  have hT_K : T ≤ 1 / (2 * K₀) := hTL.trans (by
    rw [localPicardTime_def]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hCe_nn : 0 ≤ Ce := by dsimp only [Ce]; positivity
  have hCs_nn : 0 ≤ Cs := by dsimp only [Cs]; positivity
  have hK₀_pos : 0 < K₀ := by dsimp only [K₀]; positivity
  have hK₀T : K₀ * T ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hT_K hK₀_pos.le).trans_eq (by field_simp [hK₀_pos.ne'])
  rw [BoundedContinuousFunction.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
  intro t
  rw [dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)]
  intro i
  rw [dist_eq_norm, picardOp_apply hT hψ hsm.le hmc hic hv₀ hω,
    picardOp_apply hT hψ hsm.le hmc hic hv₀ hκ, add_sub_add_left_eq_sub, ← smul_sub]
  rcases Nat.lt_trichotomy N 1 with hN0 | rfl | hN2
  · have : N = 0 := by omega
    subst this; exact Fin.elim0 i
  · simp only [Nat.cast_one, sub_self, div_zero, zero_smul, norm_zero]; positivity
  · have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    have hint_T : ∀ {κ₀ : VelMap N d T}, κ₀ ∈ velBall v₀ m T hT →
        IntervalIntegrable (picardIntegrand ψ c x₀ v₀ hT κ₀ i) volume 0 (t : ℝ) :=
      fun {κ₀} hκ₀ ↦ ((continuousOn_picardIntegrand hψ hsm.le hmc hic hv₀ hκ₀ i).mono
        (by rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)).intervalIntegrable
    rw [← intervalIntegral.integral_sub (hint_T hω) (hint_T hκ)]
    have hterm_int : ∀ {κ₀ : VelMap N d T} (hκ₀ : κ₀ ∈ velBall v₀ m T hT) (j : Fin N),
        IntervalIntegrable (fun r ↦ ψ ‖extPos x₀ v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r) -
            extPos x₀ v₀ hT κ₀ i r‖ •
          (extVel v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r) - extVel v₀ hT κ₀ i r))
          volume 0 (t : ℝ) := fun {κ₀} hκ₀ j ↦
      have hp := continuousOn_subDelay_parts hψ hsm.le hmc hic hv₀ hκ₀ i j
      ((hp.2.1.smul (hp.2.2.sub (continuous_extVel hv₀.continuousOn hκ₀ i).continuousOn)).mono
        (by rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)).intervalIntegrable
    have hsum_eq : (∫ r in (0 : ℝ)..(t : ℝ),
        picardIntegrand ψ c x₀ v₀ hT ω i r - picardIntegrand ψ c x₀ v₀ hT κ i r) =
        ∑ j ∈ Finset.univ.erase i, ((∫ r in (0 : ℝ)..(t : ℝ),
          ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ •
            (extVel v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extVel v₀ hT ω i r)) -
          (∫ r in (0 : ℝ)..(t : ℝ),
          ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extPos x₀ v₀ hT κ i r‖ •
            (extVel v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extVel v₀ hT κ i r))) := by
      have hcongr : EqOn (fun r ↦ picardIntegrand ψ c x₀ v₀ hT ω i r -
          picardIntegrand ψ c x₀ v₀ hT κ i r) (fun r ↦ ∑ j ∈ Finset.univ.erase i,
          (ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ •
            (extVel v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extVel v₀ hT ω i r) -
          ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extPos x₀ v₀ hT κ i r‖ •
            (extVel v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extVel v₀ hT κ i r)))
          (uIcc (0 : ℝ) (t : ℝ)) := fun r hr ↦ by
        rw [uIcc_of_le t.2.1] at hr
        have hiω := subDelayOfVel_self hsm.le hmc hic hv₀ hω i (hr.2.trans t.2.2)
        have hiκ := subDelayOfVel_self hsm.le hmc hic hv₀ hκ i (hr.2.trans t.2.2)
        rw [subDelayOfVel_def] at hiω hiκ
        dsimp only
        rw [picardIntegrand_def, picardIntegrand_def,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [← subDelayOfVel_def]
        rw [subDelayOfVel_def c x₀ v₀ hT ω i i r, subDelayOfVel_def c x₀ v₀ hT κ i i r,
          hiω, hiκ, sub_self (extVel v₀ hT ω i r), smul_zero, zero_add,
          sub_self (extVel v₀ hT κ i r), smul_zero, zero_add, ← Finset.sum_sub_distrib]
      rw [intervalIntegral.integral_congr hcongr,
        (intervalIntegral_sum_pair (Finset.univ.erase i)
          fun j _ ↦ (hterm_int hω j).sub (hterm_int hκ j)).2]
      exact Finset.sum_congr rfl fun j _ ↦
        intervalIntegral.integral_sub (hterm_int hω j) (hterm_int hκ j)
    have hj_bd : ∀ j : Fin N,
        ‖(∫ r in (0 : ℝ)..(t : ℝ),
          ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ •
            (extVel v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extVel v₀ hT ω i r)) -
          (∫ r in (0 : ℝ)..(t : ℝ),
          ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extPos x₀ v₀ hT κ i r‖ •
            (extVel v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extVel v₀ hT κ i r))‖ ≤
          K₀ * T * dist ω κ := fun j ↦ by
      have hsub_term : ∀ {κ₀ : VelMap N d T} (hκ₀ : κ₀ ∈ velBall v₀ m T hT),
          (∫ r in (0 : ℝ)..(t : ℝ),
            ψ ‖extPos x₀ v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r) - extPos x₀ v₀ hT κ₀ i r‖ •
              (extVel v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r) - extVel v₀ hT κ₀ i r)) =
          (∫ r in (0 : ℝ)..(t : ℝ),
            ψ ‖extPos x₀ v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r) - extPos x₀ v₀ hT κ₀ i r‖ •
              extVel v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r)) -
          (∫ r in (0 : ℝ)..(t : ℝ),
            ψ ‖extPos x₀ v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r) - extPos x₀ v₀ hT κ₀ i r‖ •
              extVel v₀ hT κ₀ i r) := fun {κ₀} hκ₀ ↦ by
        have hp := continuousOn_subDelay_parts hψ hsm.le hmc hic hv₀ hκ₀ i j
        have h1 : IntervalIntegrable
            (fun r ↦ ψ ‖extPos x₀ v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r) -
              extPos x₀ v₀ hT κ₀ i r‖ • extVel v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r))
            volume 0 (t : ℝ) :=
          ((hp.2.1.smul hp.2.2).mono (by
            rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)).intervalIntegrable
        have h2 : IntervalIntegrable
            (fun r ↦ ψ ‖extPos x₀ v₀ hT κ₀ j (subDelayOfVel c x₀ v₀ hT κ₀ i j r) -
              extPos x₀ v₀ hT κ₀ i r‖ • extVel v₀ hT κ₀ i r)
            volume 0 (t : ℝ) :=
          ((hp.2.1.smul (continuous_extVel hv₀.continuousOn hκ₀ i).continuousOn).mono
            (by rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)).intervalIntegrable
        rw [← intervalIntegral.integral_sub h1 h2]
        exact intervalIntegral.integral_congr fun r _ ↦ smul_sub _ _ _
      have hψD : ∀ {r : ℝ}, r ∈ Set.Icc 0 T →
          |ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ -
            ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extPos x₀ v₀ hT κ i r‖| ≤
          2 * Lψ * c * q * T * dist ω κ := fun {r} hr ↦ by
        have h1 := hψ.abs_sub_le
          (norm_nonneg (extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) -
            extPos x₀ v₀ hT ω i r))
          (norm_nonneg (extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) -
            extPos x₀ v₀ hT κ i r))
        have hm1 := mul_delayTime_eq (extPos x₀ v₀ hT ω i r) hmc fun a ha b hb ↦
          extPos_lip hsm.le hic hv₀ hω j a (ha.trans hr.2) b (hb.trans hr.2)
        have hm2 := mul_delayTime_eq (extPos x₀ v₀ hT κ i r) hmc fun a ha b hb ↦
          extPos_lip hsm.le hic hv₀ hκ j a (ha.trans hr.2) b (hb.trans hr.2)
        have hrhs :
            |‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ -
              ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extPos x₀ v₀ hT κ i r‖| =
            c * |subDelayOfVel c x₀ v₀ hT ω i j r - subDelayOfVel c x₀ v₀ hT κ i j r| := by
          simp only [subDelayOfVel_def, delayOfVel_def]
          rw [norm_sub_rev (extPos x₀ v₀ hT ω j _), norm_sub_rev (extPos x₀ v₀ hT κ j _),
            ← hm1, ← hm2, ← mul_sub, abs_mul, abs_of_pos hc0]
          let τ₁ := delayTime c (extPos x₀ v₀ hT ω j) (extPos x₀ v₀ hT ω i r) r
          let τ₂ := delayTime c (extPos x₀ v₀ hT κ j) (extPos x₀ v₀ hT κ i r) r
          rw [show τ₁ - τ₂ = -((r - τ₁) - (r - τ₂)) from by ring, abs_neg]
        rw [hrhs] at h1
        have hu_bd : |subDelayOfVel c x₀ v₀ hT ω i j r - subDelayOfVel c x₀ v₀ hT κ i j r| ≤
            2 * T * q * dist ω κ :=
          (subDelayOfVel_abs_sub_le hsm.le hmc hic hv₀ hω hκ i j hr).2.trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2
              zero_le_two) (inv_nonneg.mpr hcm.le)) dist_nonneg)
        calc
          |ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ -
              ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) -
                extPos x₀ v₀ hT κ i r‖|
              ≤ Lψ * (c * |subDelayOfVel c x₀ v₀ hT ω i j r -
                  subDelayOfVel c x₀ v₀ hT κ i j r|) := h1
          _ ≤ Lψ * (c * (2 * T * q * dist ω κ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_bd hc0.le) hψ.nonneg_lip
          _ = 2 * Lψ * c * q * T * dist ω κ := by ring
      have hvi_bd : ‖(∫ r in (0 : ℝ)..(t : ℝ),
          ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ •
            extVel v₀ hT ω i r) -
          (∫ r in (0 : ℝ)..(t : ℝ),
          ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extPos x₀ v₀ hT κ i r‖ •
            extVel v₀ hT κ i r)‖ ≤ (1 + 2 * m * Lψ * c * q) * T * dist ω κ := by
        have hint_vi : ∀ {κ₀ : VelMap N d T} (hκ₀ : κ₀ ∈ velBall v₀ m T hT),
            IntervalIntegrable (fun r ↦ ψ ‖extPos x₀ v₀ hT κ₀ j
              (subDelayOfVel c x₀ v₀ hT κ₀ i j r) - extPos x₀ v₀ hT κ₀ i r‖ •
              extVel v₀ hT κ₀ i r) volume 0 (t : ℝ) := fun {κ₀} hκ₀ ↦
          have hp := continuousOn_subDelay_parts hψ hsm.le hmc hic hv₀ hκ₀ i j
          ((hp.2.1.smul (continuous_extVel hv₀.continuousOn hκ₀ i).continuousOn).mono
            (by rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)).intervalIntegrable
        rw [← intervalIntegral.integral_sub (hint_vi hω) (hint_vi hκ)]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := (1 + 2 * m * Lψ * c * q) * dist ω κ) fun r hr ↦ ?_).trans ?_
        · rw [uIoc_of_le t.2.1] at hr
          have hrT : r ∈ Set.Icc 0 T := ⟨hr.1.le, hr.2.trans t.2.2⟩
          let pω := ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) -
            extPos x₀ v₀ hT ω i r‖
          let pκ := ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) -
            extPos x₀ v₀ hT κ i r‖
          change ‖pω • extVel v₀ hT ω i r - pκ • extVel v₀ hT κ i r‖ ≤ _
          rw [show pω • extVel v₀ hT ω i r - pκ • extVel v₀ hT κ i r =
            (pω - pκ) • extVel v₀ hT ω i r + pκ • (extVel v₀ hT ω i r - extVel v₀ hT κ i r)
            from by simp only [smul_sub, sub_smul]; abel]
          have h1 : ‖(pω - pκ) • extVel v₀ hT ω i r‖ ≤ 2 * m * Lψ * c * q * dist ω κ := by
            rw [norm_smul, Real.norm_eq_abs]
            have hT_one : |pω - pκ| ≤ 2 * Lψ * c * q * dist ω κ :=
              (hψD hrT).trans (by
                have := mul_le_mul_of_nonneg_left hT1
                  (by positivity : 0 ≤ 2 * Lψ * c * q * dist ω κ)
                linarith)
            exact (mul_le_mul hT_one ((extVel_inVelSpace hsm.le hv₀ hω).norm_le i hrT.2)
              (norm_nonneg _) (by positivity)).trans_eq (by ring)
          have h2 : ‖pκ • (extVel v₀ hT ω i r - extVel v₀ hT κ i r)‖ ≤ dist ω κ := by
            rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg (norm_nonneg _))]
            exact (mul_le_mul (hψ.le_one (norm_nonneg _)) (velBall_dist_apply hω hκ i hrT)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
          exact ((norm_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring)
        · rw [sub_zero, abs_of_nonneg t.2.1]
          exact (mul_le_mul_of_nonneg_left t.2.2 (by positivity)).trans_eq (by ring)
      have hvj_bd := picardOp_vj_diff_le hT1 hψ hs0 hsm hmc hic hv₀ hω hκ i j t hψD
      let Ivj_ω := ∫ r in (0 : ℝ)..(t : ℝ),
        ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ •
          extVel v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r)
      let Ivi_ω := ∫ r in (0 : ℝ)..(t : ℝ),
        ψ ‖extPos x₀ v₀ hT ω j (subDelayOfVel c x₀ v₀ hT ω i j r) - extPos x₀ v₀ hT ω i r‖ •
          extVel v₀ hT ω i r
      let Ivj_κ := ∫ r in (0 : ℝ)..(t : ℝ),
        ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extPos x₀ v₀ hT κ i r‖ •
          extVel v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r)
      let Ivi_κ := ∫ r in (0 : ℝ)..(t : ℝ),
        ψ ‖extPos x₀ v₀ hT κ j (subDelayOfVel c x₀ v₀ hT κ i j r) - extPos x₀ v₀ hT κ i r‖ •
          extVel v₀ hT κ i r
      rw [hsub_term hω, hsub_term hκ,
        show (Ivj_ω - Ivi_ω) - (Ivj_κ - Ivi_κ) = (Ivj_ω - Ivj_κ) - (Ivi_ω - Ivi_κ) from by abel]
      exact ((norm_sub_le _ _).trans (add_le_add hvj_bd hvi_bd)).trans_eq
        (by dsimp only [K₀]; ring)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hN1.le), hsum_eq]
    have hcard : ((Finset.univ.erase i : Finset (Fin N)).card : ℝ) = (N : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      ((Finset.sum_le_card_nsmul _ _ (K₀ * T * dist ω κ) fun j _ ↦ hj_bd j).trans_eq
        (by rw [nsmul_eq_mul, hcard]))) (div_nonneg zero_le_one hN1.le)).trans ?_
    rw [show 1 / ((N : ℝ) - 1) * (((N : ℝ) - 1) * (K₀ * T * dist ω κ)) = K₀ * T * dist ω κ
      from by field_simp [hN1.ne']]
    exact mul_le_mul_of_nonneg_right hK₀T dist_nonneg

end ContractionEstimates

section LocalWellPosedness

/-- `picardOp` restricts to a `1 / 2`-contraction on `velBall v₀ m T hT` when
`T ≤ localPicardTime s m c Lψ`. -/
theorem contractingWith_picardOp {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hTL : T ≤ localPicardTime s m c Lψ)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsm : s < m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀) :
    let hmaps := picardOp_mapsTo (c := c) hT hψ hs0 hsm.le hmc
      (hTL.trans (localPicardTime_le hs0 hsm hmc hψ.nonneg_lip).1) (hs0.trans_lt hsm) hic hv₀
    ContractingWith (1 / 2 : ℝ≥0)
      (hmaps.restrict (picardOp ψ x₀ v₀ hT hψ hsm.le hmc hic hv₀)
        (velBall v₀ m T hT) (velBall v₀ m T hT)) := by
  intro hmaps
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ω κ ↦ ?_⟩
  change dist (picardOp ψ x₀ v₀ hT hψ hsm.le hmc hic hv₀ ω.1)
      (picardOp ψ x₀ v₀ hT hψ hsm.le hmc hic hv₀ κ.1) ≤
    ((1 / 2 : ℝ≥0) : ℝ) * dist ω.1 κ.1
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  exact picardOp_dist_le hT hTL hψ hs0 hsm hmc hic hv₀ ω.2 κ.2

/-- Every discrete solution on `(-∞, T]` with velocity trajectories bounded by `m ≥ 0` is
automatically `2m`-Lipschitz in velocity on `[0, T]`. -/
theorem isDiscreteSolOn_vel_lip {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c m T : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hm0 : 0 ≤ m)
    (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v) (hv : InVelSpace m T v) :
    ∀ i : Fin N, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
      ‖v i t₁ - v i t₂‖ ≤ 2 * m * |t₁ - t₂| := by
  obtain ⟨τ, hτ, hv_deriv⟩ := hsol.exists_delay
  intro i t₁ ht₁ t₂ ht₂
  have hbd : ∀ r ∈ Set.Icc 0 T,
      ‖(1 / ((N : ℝ) - 1)) • ∑ j : Fin N,
        ψ ‖x j (r - τ i j r) - x i r‖ • (v j (r - τ i j r) - v i r)‖ ≤ 2 * m := fun r hr ↦ by
    rcases Nat.lt_trichotomy N 1 with hN0 | rfl | hN2
    · have : N = 0 := by omega
      subst this; exact Fin.elim0 i
    · simp only [Nat.cast_one, sub_self, div_zero, zero_smul, norm_zero]; positivity
    · have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
      have hτ_ii : τ i i r = 0 :=
        ((hτ i i r hr).2.2 0 le_rfl (stateDelayEq_self_zero c (x i) r)).symm
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      change ‖(1 / ((N : ℝ) - 1)) •
        (ψ ‖x i (r - τ i i r) - x i r‖ • (v i (r - τ i i r) - v i r) +
          ∑ j ∈ Finset.univ.erase i,
            ψ ‖x j (r - τ i j r) - x i r‖ • (v j (r - τ i j r) - v i r))‖ ≤ 2 * m
      rw [hτ_ii, sub_zero, sub_self (v i r), smul_zero, zero_add, norm_smul,
        Real.norm_of_nonneg (div_nonneg zero_le_one hN1.le)]
      have hcard : ((Finset.univ.erase i : Finset (Fin N)).card : ℝ) = (N : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin,
          Nat.cast_sub (by omega), Nat.cast_one]
      refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ (2 * m) fun j _ ↦ ?_).trans_eq
          (by rw [nsmul_eq_mul, hcard]))) (div_nonneg zero_le_one hN1.le)).trans_eq
        (by field_simp [hN1.ne'])
      rw [norm_smul, Real.norm_of_nonneg (hψ.nonneg (norm_nonneg _))]
      have hτj := (hτ i j r hr).1
      have hdiff : ‖v j (r - τ i j r) - v i r‖ ≤ 2 * m := ((norm_sub_le _ _).trans
        (add_le_add (hv.norm_le j (by linarith [hr.2])) (hv.norm_le i hr.2))).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right (hψ.le_one (norm_nonneg _)) (norm_nonneg _)).trans
        (by simpa only [one_mul] using hdiff)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le (hv_deriv i) hbd ht₂ ht₁

private lemma sol_velMap_mem_and_fixed {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T : ℝ}
    {x₀ v₀ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsm : s ≤ m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    (hsol : IsDiscreteSolOn ψ c x₀ v₀ T x v) (hv : InVelSpace m T v) :
    ∃ ω : VelMap N d T, ω ∈ velBall v₀ m T hT ∧
      (∀ i : Fin N, EqOn (v i) (extVel v₀ hT ω i) (Iic T)) ∧
      (∀ i : Fin N, EqOn (x i) (extPos x₀ v₀ hT ω i) (Iic T)) ∧
      picardOp ψ x₀ v₀ hT hψ hsm hmc hic hv₀ ω = ω := by
  have hm0 : 0 ≤ m := hs0.trans hsm
  have hv_lip := isDiscreteSolOn_vel_lip hψ hm0 hsol hv
  let ω : VelMap N d T := BoundedContinuousFunction.mkOfCompact
    ⟨fun t i ↦ v i t, continuous_pi fun i ↦
      ((hsol.continuousOn_vel i).mono Icc_subset_Iic_self).domRestrict⟩
  have hω_apply : ∀ (t : Set.Icc (0 : ℝ) T) (i : Fin N), ω t i = v i t := fun _ _ ↦ rfl
  have hω : ω ∈ velBall v₀ m T hT := ⟨fun i ↦ hsol.vel_eq_ic i le_rfl,
    fun i t ↦ hv.norm_le i t.2.2, fun i t₁ t₂ ↦ hv_lip i t₁ t₁.2 t₂ t₂.2⟩
  have hv_eq : ∀ i : Fin N, EqOn (v i) (extVel v₀ hT ω i) (Iic T) := fun i u hu ↦ by
    by_cases hu0 : u ≤ 0
    · rw [hsol.vel_eq_ic i hu0, extVel_of_nonpos v₀ hT ω i hu0]
    · have hu_mem : u ∈ Set.Icc 0 T := ⟨(not_le.mp hu0).le, hu⟩
      rw [extVel_of_mem_Icc hω i hu_mem, hω_apply]
  have hx_eq : ∀ i : Fin N, EqOn (x i) (extPos x₀ v₀ hT ω i) (Iic T) := fun i u hu ↦ by
    by_cases hu0 : u ≤ 0
    · rw [hsol.pos_eq_ic i hu0, extPos_of_nonpos hT hic ω i hu0]
    · have hu_mem : u ∈ Set.Icc 0 T := ⟨(not_le.mp hu0).le, hu⟩
      have hint_v : IntervalIntegrable (v i) volume 0 u :=
        ((hsol.continuousOn_vel i).mono (by
          rw [uIcc_of_le hu_mem.1]
          exact Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hu))).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu_mem.1
        ((hsol.continuousOn_pos i).mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hu)))
        (fun r hr ↦ ((hsol.hasDerivWithinAt_pos i ⟨hr.1.le, hr.2.le.trans hu⟩).hasDerivAt
          (Icc_mem_nhds hr.1 (hr.2.trans_le hu))).hasDerivWithinAt) hint_v
      rw [extPos_def, show x₀ i 0 = x i 0 from (hsol.pos_eq_ic i le_rfl).symm,
        intervalIntegral.integral_congr fun r hr ↦ (hv_eq i (by
          rw [uIcc_of_le hu_mem.1] at hr; exact hr.2.trans hu)).symm, hftc]
      abel
  refine ⟨ω, hω, hv_eq, hx_eq, ?_⟩
  obtain ⟨τ, hτ, hv_deriv⟩ := hsol.exists_delay
  ext t i
  rw [picardOp_apply hT hψ hsm hmc hic hv₀ hω t i, hω_apply]
  have hcongr_int : EqOn (picardIntegrand ψ c x₀ v₀ hT ω i)
      (fun r ↦ ∑ j : Fin N, ψ ‖x j (r - τ i j r) - x i r‖ • (v j (r - τ i j r) - v i r))
      (Set.Icc 0 (t : ℝ)) := fun r hr ↦ by
    have hrT : r ∈ Set.Icc 0 T := ⟨hr.1, hr.2.trans t.2.2⟩
    rw [picardIntegrand_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hτ_nn : 0 ≤ τ i j r := (hτ i j r hrT).1
    have hrrT : r ≤ T := hrT.2
    have hret_le : r - τ i j r ≤ T := by linarith
    have hτ_eq : delayOfVel c x₀ v₀ hT ω i j r = τ i j r := by
      have hst := (hτ i j r hrT).2.1
      rw [stateDelayEq_iff, hx_eq i hrrT, hx_eq j hret_le] at hst
      exact (eq_delayTime_of_stateDelayEq hmc (fun a ha b hb ↦
        extPos_lip hsm hic hv₀ hω j a (ha.trans hrrT) b (hb.trans hrrT))
        hτ_nn hst).symm
    rw [hτ_eq, ← hx_eq j hret_le, ← hx_eq i hrrT, ← hv_eq j hret_le, ← hv_eq i hrrT]
  have hint_rhs : IntervalIntegrable
      (fun r ↦ (1 / ((N : ℝ) - 1)) • picardIntegrand ψ c x₀ v₀ hT ω i r) volume 0 (t : ℝ) :=
    (((continuousOn_picardIntegrand hψ hsm hmc hic hv₀ hω i).const_smul
      (1 / ((N : ℝ) - 1))).mono
      (by rw [uIcc_of_le t.2.1]; exact Icc_subset_Icc_right t.2.2)).intervalIntegrable
  have hcongr_smul : EqOn
      (fun r ↦ (1 / ((N : ℝ) - 1)) • ∑ j : Fin N,
        ψ ‖x j (r - τ i j r) - x i r‖ • (v j (r - τ i j r) - v i r))
      (fun r ↦ (1 / ((N : ℝ) - 1)) • picardIntegrand ψ c x₀ v₀ hT ω i r)
      (uIcc 0 (t : ℝ)) := fun r hr ↦ by
    rw [uIcc_of_le t.2.1] at hr; exact congrArg _ (hcongr_int hr).symm
  have hftc_v := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.2.1
    ((hsol.continuousOn_vel i).mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr t.2.2)))
    (fun r hr ↦ ((hv_deriv i r ⟨hr.1.le, hr.2.le.trans t.2.2⟩).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le t.2.2))).hasDerivWithinAt)
    (hint_rhs.congr (hcongr_smul.symm.mono uIoc_subset_uIcc))
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_congr hcongr_smul, hftc_v,
    ← hsol.vel_eq_ic i le_rfl]
  abel_nf

/-- Short-time uniqueness on `(-∞, T]` when `T ≤ localPicardTime s m c Lψ`. -/
theorem eqOn_of_isDiscreteSolOn_short {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T : ℝ}
    {x₀ v₀ x₁ v₁ x₂ v₂ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hTL : T ≤ localPicardTime s m c Lψ)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsm : s < m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀)
    (hsol₁ : IsDiscreteSolOn ψ c x₀ v₀ T x₁ v₁) (hv₁ : InVelSpace m T v₁)
    (hsol₂ : IsDiscreteSolOn ψ c x₀ v₀ T x₂ v₂) (hv₂ : InVelSpace m T v₂) :
    ∀ i : Fin N, EqOn (x₁ i) (x₂ i) (Iic T) ∧ EqOn (v₁ i) (v₂ i) (Iic T) := by
  obtain ⟨ω₁, hω₁, hv₁_eq, hx₁_eq, hfix₁⟩ :=
    sol_velMap_mem_and_fixed hT hψ hs0 hsm.le hmc hic hv₀ hsol₁ hv₁
  obtain ⟨ω₂, hω₂, hv₂_eq, hx₂_eq, hfix₂⟩ :=
    sol_velMap_mem_and_fixed hT hψ hs0 hsm.le hmc hic hv₀ hsol₂ hv₂
  have hdist : dist ω₁ ω₂ ≤ (1 / 2 : ℝ) * dist ω₁ ω₂ :=
    calc
      dist ω₁ ω₂ = dist (picardOp ψ x₀ v₀ hT hψ hsm.le hmc hic hv₀ ω₁)
          (picardOp ψ x₀ v₀ hT hψ hsm.le hmc hic hv₀ ω₂) := by rw [hfix₁, hfix₂]
      _ ≤ (1 / 2 : ℝ) * dist ω₁ ω₂ := picardOp_dist_le hT hTL hψ hs0 hsm hmc hic hv₀ hω₁ hω₂
  have hω_eq : ω₁ = ω₂ :=
    eq_of_dist_eq_zero (le_antisymm (by linarith [dist_nonneg (x := ω₁) (y := ω₂)]) dist_nonneg)
  subst hω_eq
  exact fun i ↦ ⟨fun u hu ↦ (hx₁_eq i hu).trans (hx₂_eq i hu).symm,
    fun u hu ↦ (hv₁_eq i hu).trans (hv₂_eq i hu).symm⟩

/-- Local existence of a discrete Cucker–Smale solution on `[0, T]` for
`0 ≤ T ≤ localPicardTime s m c Lψ`. -/
theorem exists_localDiscreteSol {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m T : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)} (hT : 0 ≤ T)
    (hTL : T ≤ localPicardTime s m c Lψ)
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsm : s < m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀) :
    ∃ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
      IsDiscreteSolOn ψ c x₀ v₀ T x v ∧ InVelSpace m T v ∧
        ∀ i : Fin N, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
          ‖v i t₁ - v i t₂‖ ≤ 2 * m * |t₁ - t₂| := by
  have hm_pos : 0 < m := hs0.trans_lt hsm
  have hmaps := picardOp_mapsTo (c := c) hT hψ hs0 hsm.le hmc
    (hTL.trans (localPicardTime_le hs0 hsm hmc hψ.nonneg_lip).1) hm_pos hic hv₀
  have hcontr := contractingWith_picardOp (x₀ := x₀) (v₀ := v₀) hT hTL hψ hs0 hsm hmc hic hv₀
  obtain ⟨ω, hω, hfix, _⟩ := hcontr.exists_fixedPoint' (isComplete_velBall v₀ m T hT) hmaps
    (constVelMap_mem_velBall hs0 hsm.le hT hv₀) (edist_ne_top _ _)
  refine ⟨extPos x₀ v₀ hT ω, extVel v₀ hT ω, ?_, extVel_inVelSpace hsm.le hv₀ hω,
    fun i _ ht₁ _ ht₂ ↦ extVel_norm_sub_le hω i ht₁ ht₂⟩
  refine ⟨fun i t ht ↦ ⟨extPos_of_nonpos hT hic ω i ht, extVel_of_nonpos v₀ hT ω i ht⟩,
    fun i ↦ extPos_continuousOn hv₀.continuousOn hω i,
    fun i ↦ (continuous_extVel hv₀.continuousOn hω i).continuousOn,
    fun i t _ ↦ (extPos_hasDerivAt hv₀.continuousOn hω i t).hasDerivWithinAt,
    delayOfVel c x₀ v₀ hT ω, ?_, ?_⟩
  · intro i j t ht
    have hlip_j : ∀ u ≤ t, ∀ w ≤ t,
        ‖extPos x₀ v₀ hT ω j u - extPos x₀ v₀ hT ω j w‖ ≤ m * |u - w| :=
      fun u hu w hw ↦ extPos_lip hsm.le hic hv₀ hω j u (hu.trans ht.2) w (hw.trans ht.2)
    exact ⟨delayTime_nonneg _ _ _ _, stateDelayEq_delayTime _ hmc hlip_j,
      fun τ' hτ' hst ↦ eq_delayTime_of_stateDelayEq hmc hlip_j hτ' hst⟩
  · intro i t ht
    have hder := ((integral_hasDerivWithinAt_Icc hT
      (continuousOn_picardIntegrand hψ hsm.le hmc hic hv₀ hω i) ht).const_smul
      (1 / ((N : ℝ) - 1))).const_add (v₀ i 0)
    have hcongr : EqOn (extVel v₀ hT ω i)
        (fun x ↦ v₀ i 0 + ((1 / ((N : ℝ) - 1)) •
          fun y ↦ ∫ s in (0 : ℝ)..y, picardIntegrand ψ c x₀ v₀ hT ω i s) x)
        (Set.Icc 0 T) := fun y hy ↦ by
      rw [extVel_of_mem_Icc hω i hy]
      exact (congrArg (fun κ : VelMap N d T ↦ κ ⟨y, hy⟩ i) hfix.eq).symm.trans
        (picardOp_apply hT hψ hsm.le hmc hic hv₀ hω ⟨y, hy⟩ i)
    rw [← picardIntegrand_def]
    exact hder.congr hcongr (hcongr ht)

/-- Local existence and uniqueness of Lipschitz velocity solutions. -/
theorem existsUnique_localDiscreteSol {N d : ℕ} {ψ : ℝ → ℝ} {Lψ c s m : ℝ}
    {x₀ v₀ : Fin N → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ : IsInfluenceFn ψ Lψ) (hs0 : 0 ≤ s) (hsm : s < m) (hmc : m < c)
    (hic : IsCompatibleIC x₀ v₀) (hv₀ : InVelSpace s 0 v₀) :
    ∃ T > 0, (∃ x v : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
        IsDiscreteSolOn ψ c x₀ v₀ T x v ∧ InVelSpace m T v ∧
          ∀ i : Fin N, ∀ t₁ ∈ Set.Icc 0 T, ∀ t₂ ∈ Set.Icc 0 T,
            ‖v i t₁ - v i t₂‖ ≤ 2 * m * |t₁ - t₂|) ∧
      ∀ x₁ v₁ x₂ v₂ : Fin N → ℝ → EuclideanSpace ℝ (Fin d),
        IsDiscreteSolOn ψ c x₀ v₀ T x₁ v₁ → InVelSpace m T v₁ →
        IsDiscreteSolOn ψ c x₀ v₀ T x₂ v₂ → InVelSpace m T v₂ →
        ∀ i : Fin N, EqOn (x₁ i) (x₂ i) (Iic T) ∧ EqOn (v₁ i) (v₂ i) (Iic T) := by
  let T := localPicardTime s m c Lψ
  have hT_pos : 0 < T := localPicardTime_pos hs0 hsm hmc hψ.nonneg_lip
  exact ⟨T, hT_pos, exists_localDiscreteSol hT_pos.le le_rfl hψ hs0 hsm hmc hic hv₀,
    fun _ _ _ _ h1 hv1 h2 hv2 ↦
      eqOn_of_isDiscreteSolOn_short hT_pos.le le_rfl hψ hs0 hsm hmc hic hv₀ h1 hv1 h2 hv2⟩

end LocalWellPosedness

end Papers.arxiv_2112_12806
