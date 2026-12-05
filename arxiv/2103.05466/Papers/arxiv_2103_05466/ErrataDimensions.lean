module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adel Farhat, Anouar Ben Mabrouk, "A mixed
   multifractal analysis for quasi Ahlfors vector-valued measures", arXiv:2103.05466,
   https://arxiv.org/abs/2103.05466. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_05466.ConvexityAndBounds

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Discrepancy Counterexamples: Regularity, Dimensions, and Density Bounds

Explicit counterexamples under standard Lean axioms on genuine Borel probability measures in
`EuclideanSpace ℝ (Fin d)` for the first four mathematical discrepancies in `arXiv:2103.05466v1`:

1. **Unbounded-slope Hausdorff finiteness** (`\label{coupures-1}`, Lemma 3.1): an atomless Borel
   probability measure `superpolyDecayMeasure` with full support `closedBall 0 (1 / 2)` equal to
   `ν₀.support` for which the negative-exponent mixed Hausdorff measure at $q = -e_0$ is $\top$ for
   every $t \in \mathbb{R}$.
2. **Negative dimensions for $q_j < 1$ when $k \ge 2$** (`\label{coupures-inequalities}`,
   Theorem 3.3 item 1): for $k = 2$ and $q = (4/5, 4/5)$, $b_\xi(q) = -3/5 < 0$.
3. **Lower bound for $q_j \ge 1$ when $k \ge 2$** (`\label{corollaire-1-coupures}` and
   `\label{corollaire-2-coupures}`, Theorems 3.4 and 3.5 item 3): for $k = 2$ and $q = (2, 2)$,
   $b_\xi(q) = B_\xi(q) = -3 < -1 = \frac{\beta}{\beta - 1}\dim_\nu(S)$.
4. **Lebesgue density lower bound on split supports** (`\label{lowerboundbmunu}`,
   Proposition 3.3): two disjointly supported Lebesgue densities on $[-1, 0]$ and $[0, 1]$ meeting
   only at $\{0\}$ give $b_\xi(E, (1/4, 1/4)) = -1/2 \le 0 < (1 - 1/2) / 1$.

## Main declarations

- `support_volume_restrict_closedBall_fin1`
- `superpolyDecayWeight`, `superpolyDecayMeasure`, `erratum_lemma3_1_atomless_counterexample`
- `erratum_theorem3_3_item1_counterexample`, `erratum_theorem3_4_3_5_item3_counterexample`,
  `erratum_theorem3_4_3_5_item3_proper_subset_fin1_counterexample`
- `erratum_prop3_3_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2103.05466v1`): lines 219--263, 468--529,
  and 636--728.
-/

@[expose] public section

open Filter Function Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_05466

/-! ### Private Measure, Support, Volume, and Exponential Helpers -/

private lemma gamma_fin1 : √Real.pi / Real.Gamma ((1 : ℝ) / 2 + 1) = 2 := by
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma volume_closedBall_fin1 (x : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (2 * r) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, pow_one, Nat.cast_one, gamma_fin1, ← ENNReal.ofReal_mul hr,
    mul_comm]

private lemma volume_ball_fin1 (x : EuclideanSpace ℝ (Fin 1)) {r : ℝ} (hr : 0 ≤ r) :
    volume (ball x r) = ENNReal.ofReal (2 * r) := by
  rw [EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, pow_one, Nat.cast_one, gamma_fin1, ← ENNReal.ofReal_mul hr,
    mul_comm]

/-- Topological support of Lebesgue measure restricted to `closedBall c R` in `ℝ¹`. -/
theorem support_volume_restrict_closedBall_fin1 (c : EuclideanSpace ℝ (Fin 1))
    {R : ℝ} (hR : 0 < R) :
    (volume.restrict (closedBall c R)).support = closedBall c R := by
  refine subset_antisymm ?_ fun x hx ↦ ?_
  · simpa [Metric.isClosed_closedBall.closure_eq] using
      (Measure.support_restrict_subset (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
        (s := closedBall c R)).trans inter_subset_left
  · rw [Measure.mem_support_iff_forall]
    intro U hUx
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hUx
    let r' : ℝ := min r R
    have hr' : 0 < r' := lt_min hr hR
    have hx_le : |x.ofLp 0 - c.ofLp 0| ≤ R := by
      rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq] at hx
      simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply] using hx
    let s : ℝ := if x.ofLp 0 ≤ c.ofLp 0 then 1 else -1
    let z : EuclideanSpace ℝ (Fin 1) := x + EuclideanSpace.single 0 (s * r' / 4)
    have hsub : ball z (r' / 4) ⊆ U ∩ closedBall c R := fun y hy ↦ by
      rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq] at hy
      have hyz : |y.ofLp 0 - z.ofLp 0| < r' / 4 := by
        simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply] using hy
      have hz0 : z.ofLp 0 = x.ofLp 0 + s * r' / 4 := by simp [z]
      have hyx : |y.ofLp 0 - x.ofLp 0| < r := by
        have hs1 : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
        have htri : |y.ofLp 0 - x.ofLp 0| ≤ |y.ofLp 0 - z.ofLp 0| + |z.ofLp 0 - x.ofLp 0| :=
          abs_sub_le _ _ _
        have hzx : |z.ofLp 0 - x.ofLp 0| = r' / 4 := by
          rw [hz0, add_sub_cancel_left, abs_div, abs_mul, hs1, one_mul,
            abs_of_pos hr', abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [min_le_left r R]
      have hyU : y ∈ U := hball (by
        rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
        simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply] using hyx)
      have hyc : |y.ofLp 0 - c.ofLp 0| ≤ R := by
        have hr'R : r' ≤ R := min_le_right r R
        rcases abs_le.mp hx_le with ⟨hlow, hup⟩
        rcases abs_lt.mp hyz with ⟨hyzl, hyzu⟩
        rw [hz0] at hyzl hyzu
        refine abs_le.mpr ?_
        by_cases hxc : x.ofLp 0 ≤ c.ofLp 0
        · have hs_eq : s = 1 := ite_eq_left hxc
          rw [hs_eq] at hyzl hyzu
          constructor <;> linarith
        · have hs_eq : s = -1 := ite_eq_right hxc
          rw [hs_eq] at hyzl hyzu
          have hc_lt : c.ofLp 0 < x.ofLp 0 := lt_of_not_ge hxc
          constructor <;> linarith
      exact ⟨hyU, by
        rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
        simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply] using hyc⟩
    have hvol_pos : 0 < volume (ball z (r' / 4)) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by positivity))
    have hle : volume (ball z (r' / 4)) ≤ volume.restrict (closedBall c R) U := by
      rw [Measure.restrict_apply' measurableSet_closedBall]
      exact measure_mono hsub
    exact hvol_pos.trans_le hle

private lemma support_smul_eq {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    (μ : Measure α) {c : ℝ≥0∞} (hc0 : c ≠ 0) :
    (c • μ).support = μ.support := by
  ext x
  simp [Measure.mem_support_iff_forall, pos_iff_ne_zero.mpr hc0]

private lemma isAhlforsMeasure_smul_volume_restrict_closedBall_fin1
    (c₀ : EuclideanSpace ℝ (Fin 1)) {R α₀ : ℝ} (hR : 0 < R) (hα₀ : 0 < α₀) :
    IsAhlforsMeasure (ENNReal.ofReal α₀ • volume.restrict (closedBall c₀ R)) 1 := by
  let ν := ENNReal.ofReal α₀ • volume.restrict (closedBall c₀ R)
  have hqa : IsQuasiAhlforsMeasure ν 1 := by
    refine ⟨zero_lt_one, 2 * α₀, by positivity, 1, zero_lt_one, fun U hU ↦ ?_⟩
    rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    have hU_top : Metric.ediam U ≠ ⊤ := (hU.trans ENNReal.ofReal_lt_top).ne
    let r : ℝ := (Metric.ediam U).toReal
    have hU_sub : U ⊆ closedBall x₀ r := fun y hy ↦ by
      rw [mem_closedBall, dist_edist]
      exact ENNReal.toReal_mono hU_top (Metric.edist_le_ediam_of_mem hy hx₀)
    calc ν U = ENNReal.ofReal α₀ * volume.restrict (closedBall c₀ R) U := rfl
      _ ≤ ENNReal.ofReal α₀ * volume (closedBall x₀ r) :=
          mul_le_mul' le_rfl ((Measure.restrict_apply_le _ _).trans (measure_mono hU_sub))
      _ = ENNReal.ofReal α₀ * ENNReal.ofReal (2 * r) := by
          rw [volume_closedBall_fin1 x₀ ENNReal.toReal_nonneg]
      _ = ENNReal.ofReal (2 * α₀) * (Metric.ediam U) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one, ← ENNReal.ofReal_toReal hU_top,
            ← ENNReal.ofReal_mul (mul_nonneg zero_le_two hα₀.le),
            ← ENNReal.ofReal_mul hα₀.le]
          congr 1; dsimp [r]; ring
  refine ⟨hqa, α₀ / 2, by positivity, R, hR, fun x hx r hr hrR ↦ ?_⟩
  have hxK : x ∈ closedBall c₀ R := by
    have hsup : ν.support = closedBall c₀ R := by
      rw [support_smul_eq _ (ENNReal.ofReal_pos.mpr hα₀).ne',
        support_volume_restrict_closedBall_fin1 c₀ hR]
    rwa [hsup] at hx
  have hx0 : x.ofLp 0 ∈ Icc (c₀.ofLp 0 - R) (c₀.ofLp 0 + R) := by
    rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq] at hxK
    have habs : |x.ofLp 0 - c₀.ofLp 0| ≤ R := by
      simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply] using hxK
    rcases abs_le.mp habs with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  let a : ℝ := min (x.ofLp 0) (c₀.ofLp 0 + R - r / 2)
  let box_pi : Set (Fin 1 → ℝ) := univ.pi fun _ ↦ Icc a (a + r / 2)
  let box_L2 : Set (EuclideanSpace ℝ (Fin 1)) := (@WithLp.ofLp 2 (Fin 1 → ℝ)) ⁻¹' box_pi
  have hbox_sub : box_L2 ⊆ ball x r ∩ closedBall c₀ R := fun y hy ↦ by
    have hy0 : y.ofLp 0 ∈ Icc a (a + r / 2) := hy 0 (mem_univ 0)
    have ha_ge : c₀.ofLp 0 - R ≤ a := le_min hx0.1 (by linarith)
    have ha_le : a + r / 2 ≤ c₀.ofLp 0 + R := by
      linarith [min_le_right (x.ofLp 0) (c₀.ofLp 0 + R - r / 2)]
    have hy_in : |y.ofLp 0 - c₀.ofLp 0| ≤ R :=
      abs_le.mpr ⟨by linarith [hy0.1], by linarith [hy0.2]⟩
    have hx_sub_lt : x.ofLp 0 - r < a := lt_min (by linarith) (by linarith [hx0.2])
    have hy_dist : |y.ofLp 0 - x.ofLp 0| < r := abs_lt.mpr
      ⟨by linarith [hy0.1], by linarith [hy0.2, min_le_left (x.ofLp 0) (c₀.ofLp 0 + R - r / 2)]⟩
    refine ⟨?_, ?_⟩
    · rw [mem_ball, EuclideanSpace.dist_eq]
      simpa [Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs] using hy_dist
    · rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
      simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply] using hy_in
  have hvol_box : volume box_L2 = ENNReal.ofReal (r / 2) := by
    rw [(PiLp.volume_preserving_ofLp (Fin 1)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    simp only [Fin.prod_univ_one, Real.volume_Icc, add_sub_cancel_left]
  calc ENNReal.ofReal (α₀ / 2 * r ^ (1 : ℝ))
      = ENNReal.ofReal α₀ * ENNReal.ofReal (r / 2) := by
          rw [← ENNReal.ofReal_mul hα₀.le, Real.rpow_one]; congr 1; ring
    _ = ENNReal.ofReal α₀ * volume box_L2 := by rw [hvol_box]
    _ ≤ ENNReal.ofReal α₀ * volume (ball x r ∩ closedBall c₀ R) :=
        mul_le_mul' le_rfl (measure_mono hbox_sub)
    _ = ν (ball x r) := by
        change ENNReal.ofReal α₀ * volume (ball x r ∩ closedBall c₀ R) =
          ENNReal.ofReal α₀ * volume.restrict (closedBall c₀ R) (ball x r)
        rw [Measure.restrict_apply measurableSet_ball]

private lemma rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {p : ℝ} (hp : p ≤ 0) (hab : a ≤ b) :
    b ^ p ≤ a ^ p := by
  simpa [ENNReal.rpow_neg] using
    ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hp))

private lemma ahlfors_ball_rpow_lower {d : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hν : IsAhlforsMeasure ν α) (t : ℝ) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ ν.support, ∀ r : ℝ, 0 < r → r < δ →
      ENNReal.ofReal (c * r ^ (α * t)) ≤ (ν (ball x r)) ^ t := by
  obtain ⟨hqa, c₁, hc₁, δ₂, hδ₂, hlow⟩ := hν
  obtain ⟨M, hM, δ₁, hδ₁, hball⟩ := hqa.exists_bound_ball
  let c₂ : ℝ := M * (2 : ℝ) ^ α
  have hc₂ : 0 < c₂ := mul_pos hM (Real.rpow_pos_of_pos zero_lt_two _)
  refine ⟨min (c₁ ^ t) (c₂ ^ t), lt_min (Real.rpow_pos_of_pos hc₁ _)
    (Real.rpow_pos_of_pos hc₂ _), min (δ₁ / 2) δ₂, lt_min (half_pos hδ₁) hδ₂,
    fun x hx r hr hrδ ↦ ?_⟩
  have hlo := hlow x hx r hr (hrδ.trans_le (min_le_right _ _))
  have hhi : ν (ball x r) ≤ ENNReal.ofReal (c₂ * r ^ α) :=
    (hball x r hr (by linarith [hrδ.trans_le (min_le_left _ _)])).trans_eq (by
      rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.mul_rpow zero_le_two hr.le,
        ← ENNReal.ofReal_mul hM.le]
      congr 1; dsimp [c₂]; ring)
  have hpow : ∀ c : ℝ, 0 < c → (ENNReal.ofReal (c * r ^ α)) ^ t =
      ENNReal.ofReal (c ^ t * r ^ (α * t)) := fun c hc ↦ by
    rw [ENNReal.ofReal_rpow_of_pos (mul_pos hc (Real.rpow_pos_of_pos hr _)),
      Real.mul_rpow hc.le (Real.rpow_nonneg hr.le _), ← Real.rpow_mul hr.le]
  rcases le_or_gt 0 t with ht | ht
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (Real.rpow_nonneg hr.le _))).trans ((hpow c₁ hc₁).symm.trans_le
      (ENNReal.rpow_le_rpow hlo ht))
  · exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (Real.rpow_nonneg hr.le _))).trans ((hpow c₂ hc₂).symm.trans_le
      (rpow_le_rpow_of_nonpos ht.le hhi))

private lemma exists_radius_rpow_mul_exp_ge {C : ℝ} (N : ℝ) (hC : 0 < C) (s : ℝ) :
    ∃ r₀ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < r₀ →
      N ≤ C * r ^ s * Real.exp (1 / (2 * r)) := by
  let m : ℕ := Nat.ceil (max 0 s)
  have hs_le : s ≤ (m : ℝ) := (le_max_right 0 s).trans (Nat.le_ceil _)
  let K : ℝ := (2 : ℝ) ^ m * ((Nat.factorial (m + 1) : ℕ) : ℝ)
  have hK : 0 < K := by positivity
  let U : ℝ := max 1 (N * K / C)
  have hU : 1 ≤ U := le_max_left _ _
  refine ⟨1 / (2 * U), by positivity, fun r hr hrr₀ ↦ ?_⟩
  let u : ℝ := 1 / (2 * r)
  have hu_ge_U : U ≤ u := by
    have h1 : r * (2 * U) < 1 := (lt_div_iff₀ (by positivity)).mp hrr₀
    dsimp [u]; exact (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hu1 : 1 ≤ u := hU.trans hu_ge_U
  have h2u1 : 1 ≤ 2 * u := by linarith
  have hpow_ge : (2 * u) ^ (-(m : ℝ)) ≤ r ^ s := by
    have hr_eq : r = (2 * u)⁻¹ := by dsimp [u]; field_simp [hr.ne']
    rw [hr_eq, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le h2u1 (by linarith)
  have hexp_ge : u ^ (m + 1) / ((Nat.factorial (m + 1) : ℕ) : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp (x := u) (by positivity) (m + 1)
  have h2u_pow : (2 * u) ^ (-(m : ℝ)) = ((2 : ℝ) ^ m * u ^ m)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow]
  have hprod_ge : u / K ≤ r ^ s * Real.exp u := by
    have h1 : ((2 : ℝ) ^ m * u ^ m)⁻¹ * (u ^ (m + 1) / ((Nat.factorial (m + 1) : ℕ) : ℝ)) ≤
        r ^ s * Real.exp u :=
      mul_le_mul (h2u_pow ▸ hpow_ge) hexp_ge (by positivity) (Real.rpow_nonneg hr.le _)
    have h_eq : ((2 : ℝ) ^ m * u ^ m)⁻¹ * (u ^ (m + 1) / ((Nat.factorial (m + 1) : ℕ) : ℝ)) =
        u / K := by
      dsimp [K]; rw [pow_succ]; field_simp [(by positivity : u ≠ 0)]
    exact h_eq ▸ h1
  calc N = C * ((N * K / C) / K) := by field_simp [hC.ne', hK.ne']
    _ ≤ C * (U / K) := by gcongr; exact le_max_right _ _
    _ ≤ C * (u / K) := by gcongr
    _ ≤ C * (r ^ s * Real.exp (1 / (2 * r))) := by
        simpa [u] using mul_le_mul_of_nonneg_left hprod_ge hC.le
    _ = C * r ^ s * Real.exp (1 / (2 * r)) := by ring

private lemma ennreal_eq_top_of_forall_ofReal_le {a : ℝ≥0∞}
    (h : ∀ M : ℝ, 0 < M → ENNReal.ofReal M ≤ a) : a = ⊤ := by
  by_contra hne
  have hM := h (a.toReal + 1) (by positivity)
  conv_rhs at hM => rw [← ENNReal.ofReal_toReal hne]
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hM
  linarith

private lemma mixedHausdorffDim_le_of_forall_gt {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin k)) (E : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (h : ∀ t : ℝ, c < t → mixedHausdorffMeasure μ ν q t E = 0) :
    mixedHausdorffDim μ ν q E ≤ (c : EReal) := by
  generalize hd : mixedHausdorffDim μ ν q E = d₀
  induction d₀ using EReal.rec with
  | bot => exact bot_le
  | coe y =>
    refine EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hcy ↦ ?_)
    have h0 := h ((c + y) / 2) (by linarith)
    have hle : mixedHausdorffDim μ ν q E ≤ (((c + y) / 2 : ℝ) : EReal) :=
      sInf_le ⟨(c + y) / 2, h0, rfl⟩
    rw [hd, EReal.coe_le_coe_iff] at hle
    linarith
  | top =>
    have hle : mixedHausdorffDim μ ν q E ≤ ((c + 1 : ℝ) : EReal) :=
      sInf_le ⟨c + 1, h (c + 1) (by linarith), rfl⟩
    rw [hd] at hle
    exact (not_le.mpr (EReal.coe_lt_top (c + 1)) hle).elim

private lemma coe_le_mixedHausdorffDim_of_forall_lt {d k : ℕ}
    (μ : Fin k → Measure (EuclideanSpace ℝ (Fin d))) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin k)) (E : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (h : ∀ t : ℝ, t < c → mixedHausdorffMeasure μ ν q t E = ⊤) :
    (c : EReal) ≤ mixedHausdorffDim μ ν q E := by
  rw [mixedHausdorffDim_def]
  refine le_sInf ?_
  rintro _ ⟨t, ht0, rfl⟩
  rw [EReal.coe_le_coe_iff]
  refine le_of_not_gt fun htc ↦ ?_
  have htop := h t htc
  rw [ht0] at htop
  exact ENNReal.zero_ne_top htop

/-! ### Lemma 3.1: Atomless Counterexample at Negative Exponents -/

section Lemma31Counterexample

/-- Superpolynomially decaying nonnegative weight `x ↦ exp (-1 / ‖x‖)` (`0` at `0`) on
`EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def superpolyDecayWeight (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if x = 0 then 0 else Real.exp (-1 / ‖x‖)

/-- Definitional unfolding of `superpolyDecayWeight`. -/
theorem superpolyDecayWeight_def (x : EuclideanSpace ℝ (Fin 1)) :
    superpolyDecayWeight x = if x = 0 then 0 else Real.exp (-1 / ‖x‖) := rfl

private lemma superpolyDecayWeight_le_one (x : EuclideanSpace ℝ (Fin 1)) :
    superpolyDecayWeight x ≤ 1 := by
  rw [superpolyDecayWeight_def]; split_ifs
  · exact zero_le_one
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (norm_nonneg x)

private lemma measurable_superpolyDecayWeight : Measurable superpolyDecayWeight :=
  Measurable.ite (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin 1))) measurable_const
    (Real.continuous_exp.measurable.comp (measurable_const.div continuous_norm.measurable))

private lemma superpolyDecayWeight_le_exp_ball {r : ℝ} (_hr : 0 < r)
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin 1)) r) :
    superpolyDecayWeight y ≤ Real.exp (-1 / r) := by
  rw [superpolyDecayWeight_def]; split_ifs with h0
  · positivity
  · rw [mem_ball, dist_zero_right] at hy
    have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr h0
    rw [Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff]
    exact one_div_le_one_div_of_le hnorm hy.le

/-- Atomless Borel probability measure on `EuclideanSpace ℝ (Fin 1)` obtained by normalizing
`superpolyDecayWeight` against Lebesgue measure restricted to `closedBall 0 (1 / 2)`. -/
noncomputable def superpolyDecayMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  (∫⁻ x, ENNReal.ofReal (superpolyDecayWeight x) ∂ν₀)⁻¹ •
    ν₀.withDensity (fun x ↦ ENNReal.ofReal (superpolyDecayWeight x))

/-- Definitional unfolding of `superpolyDecayMeasure`. -/
theorem superpolyDecayMeasure_def :
    superpolyDecayMeasure =
      let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
        volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
      (∫⁻ x, ENNReal.ofReal (superpolyDecayWeight x) ∂ν₀)⁻¹ •
        ν₀.withDensity (fun x ↦ ENNReal.ofReal (superpolyDecayWeight x)) := rfl

private lemma lintegral_superpolyDecayWeight_pos_and_le_one :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    0 < ∫⁻ x, ENNReal.ofReal (superpolyDecayWeight x) ∂ν₀ ∧
      ∫⁻ x, ENNReal.ofReal (superpolyDecayWeight x) ∂ν₀ ≤ 1 := by
  intro ν₀
  have _ : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  constructor
  · let c₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 4 : ℝ)
    let B₀ : Set (EuclideanSpace ℝ (Fin 1)) := ball c₀ (1 / 8 : ℝ)
    have hB₀_sub : B₀ ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := fun x hx ↦ by
      rw [mem_ball, EuclideanSpace.dist_eq] at hx
      have hx0 : |x.ofLp 0 - 1 / 4| < 1 / 8 := by
        simpa [c₀, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs] using hx
      rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      have habs : |x.ofLp 0| ≤ 1 / 2 := abs_le.mpr (by
        rcases abs_lt.mp hx0 with ⟨h1, h2⟩; constructor <;> linarith)
      simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs] using habs
    have hB₀_val : ∀ x ∈ B₀, ENNReal.ofReal (Real.exp (-8)) ≤
        ENNReal.ofReal (superpolyDecayWeight x) := fun x hx ↦ by
      rw [mem_ball, EuclideanSpace.dist_eq] at hx
      have hx0 : |x.ofLp 0 - 1 / 4| < 1 / 8 := by
        simpa [c₀, Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq_eq_abs] using hx
      rcases abs_lt.mp hx0 with ⟨h1, h2⟩
      have hx_pos : 1 / 8 < x.ofLp 0 := by linarith
      have hnorm : ‖x‖ = |x.ofLp 0| := by
        rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
      have hne0 : x ≠ 0 := by
        intro h0; subst h0; simp at hx_pos; norm_num at hx_pos
      have hnorm_gt : 1 / 8 < ‖x‖ := by
        rw [hnorm, abs_of_pos (by linarith)]; exact hx_pos
      have hexp : Real.exp (-8) ≤ superpolyDecayWeight x := by
        rw [superpolyDecayWeight_def, ite_eq_right hne0, Real.exp_le_exp]
        have hinv : 1 / ‖x‖ ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
        rw [neg_div]; linarith
      exact ENNReal.ofReal_le_ofReal hexp
    have hvol_pos : 0 < ν₀ B₀ := by
      rw [show ν₀ = volume.restrict (closedBall 0 (1 / 2)) from rfl,
        Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_left hB₀_sub]
      exact Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))
    calc (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-8)) * ν₀ B₀ :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' hvol_pos.ne'
      _ = ∫⁻ _ in B₀, ENNReal.ofReal (Real.exp (-8)) ∂ν₀ := (setLIntegral_const B₀ _).symm
      _ ≤ ∫⁻ x in B₀, ENNReal.ofReal (superpolyDecayWeight x) ∂ν₀ :=
          setLIntegral_mono' measurableSet_ball hB₀_val
      _ ≤ ∫⁻ x, ENNReal.ofReal (superpolyDecayWeight x) ∂ν₀ := setLIntegral_le_lintegral _ _
  · calc ∫⁻ x, ENNReal.ofReal (superpolyDecayWeight x) ∂ν₀
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂ν₀ := lintegral_mono fun x ↦
          ENNReal.ofReal_le_one.mpr (superpolyDecayWeight_le_one x)
      _ = ν₀ univ := by simp
      _ = 1 := measure_univ

/-- `superpolyDecayMeasure` is a Borel probability measure. -/
instance instIsProbabilityMeasureSuperpolyDecayMeasure :
    IsProbabilityMeasure superpolyDecayMeasure := by
  refine ⟨?_⟩
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  obtain ⟨hpos, hle⟩ := lintegral_superpolyDecayWeight_pos_and_le_one
  rw [superpolyDecayMeasure_def]; dsimp only
  rw [smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact ENNReal.inv_mul_cancel hpos.ne' (hle.trans_lt ENNReal.one_lt_top).ne

/-- `superpolyDecayMeasure` is atomless and has support matching `ν₀`. -/
theorem superpolyDecayMeasure_atomless_and_support :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    superpolyDecayMeasure.support = ν₀.support ∧ ∀ x, superpolyDecayMeasure {x} = 0 := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := isQuasiAhlforsMeasure_volume_restrict_closedBall
  obtain ⟨hpos, hle⟩ := lintegral_superpolyDecayWeight_pos_and_le_one
  have hZ_netop : (∫⁻ x, ENNReal.ofReal (superpolyDecayWeight x) ∂ν₀) ≠ ⊤ :=
    (hle.trans_lt ENNReal.one_lt_top).ne
  have hAtom : ∀ x, superpolyDecayMeasure {x} = 0 := fun x ↦ by
    rw [superpolyDecayMeasure_def]; dsimp only
    rw [smul_apply, smul_eq_mul,
      withDensity_apply _ (measurableSet_singleton x),
      Measure.restrict_eq_zero.mpr (hqa.measure_singleton_eq_zero x), lintegral_zero_measure,
      mul_zero]
  refine ⟨subset_antisymm ?_ ?_, hAtom⟩
  · intro x hx
    rw [Measure.mem_support_iff_forall] at hx ⊢
    intro U hUx
    by_contra hU0
    have hU_null : ν₀ U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hU0)
    obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hUx
    have hV_null : ν₀ V = 0 := measure_mono_null hVU hU_null
    have hμV : superpolyDecayMeasure V = 0 := by
      rw [superpolyDecayMeasure_def]; dsimp only
      rw [smul_apply, smul_eq_mul, withDensity_apply _ hVopen.measurableSet,
        Measure.restrict_eq_zero.mpr hV_null, lintegral_zero_measure, mul_zero]
    exact (hx V (hVopen.mem_nhds hxV)).ne' hμV
  · intro x hx
    rw [Measure.mem_support_iff_forall] at hx ⊢
    intro U hUx
    by_contra hU0
    have hμU0 : superpolyDecayMeasure U = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hU0)
    obtain ⟨V, hVU, hVopen, hxV⟩ := _root_.mem_nhds_iff.mp hUx
    have hμV0 : superpolyDecayMeasure V = 0 := measure_mono_null hVU hμU0
    rw [superpolyDecayMeasure_def] at hμV0; dsimp only at hμV0
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hVopen.measurableSet,
      mul_eq_zero] at hμV0
    have hlint0 : (∫⁻ y in V, ENNReal.ofReal (superpolyDecayWeight y) ∂ν₀) = 0 :=
      hμV0.resolve_left (ENNReal.inv_ne_zero.mpr hZ_netop)
    rw [lintegral_eq_zero_iff measurable_superpolyDecayWeight.ennreal_ofReal] at hlint0
    have hV0_null : ν₀ (V \ {0}) = 0 := by
      have hae : ∀ᵐ y ∂(ν₀.restrict V), y ∉ V \ {0} := by
        filter_upwards [hlint0] with y hy hy_mem
        have hpos_w : 0 < superpolyDecayWeight y := by
          rw [superpolyDecayWeight_def, ite_eq_right (mem_singleton_iff.not.mp hy_mem.2)]
          exact Real.exp_pos _
        exact (ENNReal.ofReal_pos.mpr hpos_w).ne' hy
      have hres := ae_iff.mp hae
      simp only [not_not, Set.ofPred_mem_eq] at hres
      rw [Measure.restrict_apply (hVopen.measurableSet.diff (measurableSet_singleton 0)),
        inter_eq_self_of_subset_left sdiff_subset] at hres
      exact hres
    have hV_null : ν₀ V = 0 := by
      have hsub : V ⊆ (V \ {0}) ∪ {0} := fun y hy ↦ by
        by_cases h0 : y = 0 <;> simp [hy, h0]
      exact measure_mono_null hsub (measure_union_null hV0_null (hqa.measure_singleton_eq_zero 0))
    exact (hx V (hVopen.mem_nhds hxV)).ne' hV_null

/-- Atomless Borel probability counterexample to unbounded-slope mixed Hausdorff finiteness at
negative exponent `q = -e₀`, with full support equal to the Ahlfors gauge support. -/
theorem erratum_lemma3_1_atomless_counterexample :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) := superpolyDecayMeasure
    IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure ν₀ ∧ IsAhlforsMeasure ν₀ 1 ∧
      μ₀.support = ν₀.support ∧ (∀ x, μ₀ {x} = 0) ∧
      (∀ t : ℝ, mixedHausdorffMeasure (fun _ : Fin 1 ↦ μ₀) ν₀
        (EuclideanSpace.single 0 (-1 : ℝ)) t ν₀.support = ⊤) ∧
      {t : ℝ | mixedHausdorffMeasure (fun _ : Fin 1 ↦ μ₀) ν₀
        (EuclideanSpace.single 0 (-1 : ℝ)) t (jointSupport (fun _ : Fin 1 ↦ μ₀) ν₀) < ⊤} =
        ∅ ∧
      ¬ Set.Nonempty {t : ℝ | mixedHausdorffMeasure (fun _ : Fin 1 ↦ μ₀) ν₀
        (EuclideanSpace.single 0 (-1 : ℝ)) t (jointSupport (fun _ : Fin 1 ↦ μ₀) ν₀) < ⊤} ∧
      ¬ ∃ t : ℝ, mixedHausdorffMeasure (fun _ : Fin 1 ↦ μ₀) ν₀
        (EuclideanSpace.single 0 (-1 : ℝ)) t (jointSupport (fun _ : Fin 1 ↦ μ₀) ν₀) < ⊤ := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  let μ₀ : Measure (EuclideanSpace ℝ (Fin 1)) := superpolyDecayMeasure
  have hprob_μ : IsProbabilityMeasure μ₀ := instIsProbabilityMeasureSuperpolyDecayMeasure
  have hprob_ν : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hahl_ν : IsAhlforsMeasure ν₀ 1 := isAhlforsMeasure_volume_restrict_closedBall
  obtain ⟨hsup, hatom⟩ := superpolyDecayMeasure_atomless_and_support
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ν₀.support := by
    rw [support_volume_restrict_closedBall_fin1 0 (by norm_num)]
    exact Metric.mem_closedBall_self (by norm_num)
  obtain ⟨hZ_pos, hZ_le1⟩ := lintegral_superpolyDecayWeight_pos_and_le_one
  let Z : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (superpolyDecayWeight x) ∂ν₀
  have hZ_ne0 : Z ≠ 0 := hZ_pos.ne'
  have hZ_netop : Z ≠ ⊤ := (hZ_le1.trans_lt ENNReal.one_lt_top).ne
  have hZ_real_pos : 0 < Z.toReal := ENNReal.toReal_pos hZ_ne0 hZ_netop
  have hdiv_top : ∀ t : ℝ, mixedHausdorffMeasure (fun _ : Fin 1 ↦ μ₀) ν₀
      (EuclideanSpace.single 0 (-1 : ℝ)) t ν₀.support = ⊤ := fun t ↦ by
    refine ennreal_eq_top_of_forall_ofReal_le fun M hM ↦ ?_
    obtain ⟨cν, hcν, δν, hδν, hν_low⟩ := ahlfors_ball_rpow_lower hahl_ν t
    let C_tot : ℝ := Z.toReal / 4 * cν
    have hC_tot : 0 < C_tot := by positivity
    obtain ⟨r₀, hr₀, hr_exp⟩ := exists_radius_rpow_mul_exp_ge M hC_tot (t - 1)
    let ε : ℝ := min δν r₀
    have hε : 0 < ε := lt_min hδν hr₀
    refine le_trans ?_ ((mixedHausdorffPreAux_le_mixedHausdorffPre _ _ _ _ hε _).trans
      (mixedHausdorffPre_le_mixedHausdorffMeasure _ _ _ _ _))
    refine le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_
    obtain ⟨i, hiS, h0_ball⟩ := mem_iUnion₂.mp (hc.2 h0_mem)
    obtain ⟨hxi_sup, hri_pos, h2ri_lt⟩ := hc.1 i hiS
    let ρ : ℝ := r i
    have hρ_pos : 0 < ρ := hri_pos
    have hρ_δν : ρ < δν := by linarith [h2ri_lt, min_le_left δν r₀]
    have hρ_r₀ : ρ < r₀ := by linarith [h2ri_lt, min_le_right δν r₀]
    have hball_sub : ball (x i) ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin 1)) (2 * ρ) := fun y hy ↦ by
      rw [mem_ball] at hy h0_ball ⊢
      have htri := dist_triangle y (x i) 0
      rw [dist_comm (x i) 0] at htri
      linarith
    have hμ_le : μ₀ (ball (x i) ρ) ≤
        ENNReal.ofReal (Z.toReal⁻¹ * (4 * ρ * Real.exp (-1 / (2 * ρ)))) := by
      have hball_bd : (∫⁻ y in ball 0 (2 * ρ), ENNReal.ofReal (superpolyDecayWeight y) ∂ν₀) ≤
          ENNReal.ofReal (Real.exp (-1 / (2 * ρ))) * ν₀ (ball 0 (2 * ρ)) := by
        calc ∫⁻ y in ball 0 (2 * ρ), ENNReal.ofReal (superpolyDecayWeight y) ∂ν₀
            ≤ ∫⁻ _ in ball 0 (2 * ρ), ENNReal.ofReal (Real.exp (-1 / (2 * ρ))) ∂ν₀ :=
              setLIntegral_mono' measurableSet_ball fun y hy ↦
                ENNReal.ofReal_le_ofReal (superpolyDecayWeight_le_exp_ball (by positivity) hy)
          _ = ENNReal.ofReal (Real.exp (-1 / (2 * ρ))) * ν₀ (ball 0 (2 * ρ)) :=
              setLIntegral_const _ _
      have hν_le_vol : ν₀ (ball 0 (2 * ρ)) ≤ ENNReal.ofReal (4 * ρ) := by
        calc ν₀ (ball 0 (2 * ρ))
            ≤ volume (ball (0 : EuclideanSpace ℝ (Fin 1)) (2 * ρ)) :=
              Measure.restrict_apply_le _ _
          _ = ENNReal.ofReal (4 * ρ) := by
              rw [volume_ball_fin1 0 (by positivity), show 2 * (2 * ρ) = 4 * ρ by ring]
      calc μ₀ (ball (x i) ρ) ≤ μ₀ (ball 0 (2 * ρ)) := measure_mono hball_sub
        _ = Z⁻¹ * ∫⁻ y in ball 0 (2 * ρ), ENNReal.ofReal (superpolyDecayWeight y) ∂ν₀ := by
            dsimp [μ₀]; rw [superpolyDecayMeasure_def]; dsimp only
            rw [smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_ball]
        _ ≤ Z⁻¹ * (ENNReal.ofReal (Real.exp (-1 / (2 * ρ))) * ENNReal.ofReal (4 * ρ)) :=
            mul_le_mul' le_rfl (hball_bd.trans (mul_le_mul' le_rfl hν_le_vol))
        _ = ENNReal.ofReal (Z.toReal⁻¹ * (4 * ρ * Real.exp (-1 / (2 * ρ)))) := by
            conv_lhs =>
              rw [← ENNReal.ofReal_toReal hZ_netop,
                ← ENNReal.ofReal_inv_of_pos hZ_real_pos,
                ← ENNReal.ofReal_mul (Real.exp_pos _).le,
                ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ_real_pos.le)]
            congr 1; ring
    have hμ_rpow : ENNReal.ofReal (Z.toReal / 4 * ρ ^ (-1 : ℝ) * Real.exp (1 / (2 * ρ))) ≤
        (μ₀ (ball (x i) ρ)) ^ (-1 : ℝ) := by
      have hpos_a : 0 < Z.toReal⁻¹ * (4 * ρ * Real.exp (-1 / (2 * ρ))) := by positivity
      have hinv_eq : (Z.toReal⁻¹ * (4 * ρ * Real.exp (-1 / (2 * ρ))))⁻¹ =
          Z.toReal / 4 * ρ ^ (-1 : ℝ) * Real.exp (1 / (2 * ρ)) := by
        rw [Real.rpow_neg_one, mul_inv, mul_inv, inv_inv, ← Real.exp_neg, neg_div, neg_neg]
        ring
      refine (le_of_eq ?_).trans (rpow_le_rpow_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) hμ_le)
      rw [ENNReal.rpow_neg_one, ← hinv_eq, ENNReal.ofReal_inv_of_pos hpos_a]
    have hν_rpow : ENNReal.ofReal (cν * ρ ^ t) ≤ (ν₀ (ball (x i) ρ)) ^ t := by
      simpa using hν_low (x i) hxi_sup ρ hρ_pos hρ_δν
    have hwt : ENNReal.ofReal M ≤
        mixedBallWeight (fun _ : Fin 1 ↦ μ₀) ν₀ (EuclideanSpace.single 0 (-1 : ℝ)) t (x i) ρ := by
      rw [mixedBallWeight_single]
      calc ENNReal.ofReal M
          ≤ ENNReal.ofReal (C_tot * ρ ^ (t - 1) * Real.exp (1 / (2 * ρ))) :=
            ENNReal.ofReal_le_ofReal (hr_exp ρ hρ_pos hρ_r₀)
        _ = ENNReal.ofReal (Z.toReal / 4 * ρ ^ (-1 : ℝ) * Real.exp (1 / (2 * ρ))) *
              ENNReal.ofReal (cν * ρ ^ t) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hrt : ρ ^ (t - 1) = ρ ^ (-1 : ℝ) * ρ ^ t := by
              rw [← Real.rpow_add hρ_pos, sub_eq_neg_add]
            dsimp [C_tot]; rw [hrt]; ring
        _ ≤ (μ₀ (ball (x i) ρ)) ^ (-1 : ℝ) * (ν₀ (ball (x i) ρ)) ^ t :=
            mul_le_mul' hμ_rpow hν_rpow
    exact hwt.trans (le_tsum (fun j : ↥S ↦ mixedBallWeight (fun _ : Fin 1 ↦ μ₀) ν₀
      (EuclideanSpace.single 0 (-1 : ℝ)) t (x j.1) (r j.1)) ⟨i, hiS⟩)
  have hempty : {t : ℝ | mixedHausdorffMeasure (fun _ : Fin 1 ↦ μ₀) ν₀
      (EuclideanSpace.single 0 (-1 : ℝ)) t (jointSupport (fun _ : Fin 1 ↦ μ₀) ν₀) < ⊤} =
      ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
    have hmono : mixedHausdorffMeasure (fun _ : Fin 1 ↦ μ₀) ν₀
        (EuclideanSpace.single 0 (-1 : ℝ)) t ν₀.support ≤
        mixedHausdorffMeasure (fun _ : Fin 1 ↦ μ₀) ν₀
          (EuclideanSpace.single 0 (-1 : ℝ)) t (jointSupport (fun _ : Fin 1 ↦ μ₀) ν₀) :=
      mixedHausdorffMeasure_mono _ _ _ _ fun _ hx ↦ Or.inr hx
    rw [hdiv_top t, top_le_iff] at hmono
    exact ht.ne hmono
  refine ⟨hprob_μ, hprob_ν, hahl_ν, hsup, hatom, hdiv_top, hempty,
    Set.not_nonempty_iff_eq_empty.mpr hempty, fun ⟨t, ht⟩ ↦ ?_⟩
  have hmem : t ∈ {t : ℝ | mixedHausdorffMeasure (fun _ : Fin 1 ↦ μ₀) ν₀
      (EuclideanSpace.single 0 (-1 : ℝ)) t (jointSupport (fun _ : Fin 1 ↦ μ₀) ν₀) < ⊤} := ht
  rw [hempty] at hmem
  exact hmem

end Lemma31Counterexample

/-! ### Theorem 3.3 Item 1 and Theorems 3.4–3.5 Item 3 Counterexamples -/

section SignRegimeCounterexamples

/-- Explicit $k = 2, d = 1$ counterexample showing $b_\xi(q)$, $B_\xi(q)$, and $\Lambda_\xi(q)$ can
all equal $-3/5 < 0$ even when $q_j < 1$ for every coordinate $j$. -/
theorem erratum_theorem3_3_item1_counterexample :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
    let q : EuclideanSpace ℝ (Fin 2) :=
      (4 / 5 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
    (∀ j, IsProbabilityMeasure (μ j)) ∧ IsProbabilityMeasure ν₀ ∧ IsAhlforsMeasure ν₀ 1 ∧
      (∀ j : Fin 2, q.ofLp j < 1) ∧
      mixedHausdorffDim μ ν₀ q (jointSupport μ ν₀) = ((-3 / 5 : ℝ) : EReal) ∧
      mixedHausdorffDim μ ν₀ q (jointSupport μ ν₀) < 0 ∧
      mixedPackingDim μ ν₀ q (jointSupport μ ν₀) = ((-3 / 5 : ℝ) : EReal) ∧
      mixedPackingDim μ ν₀ q (jointSupport μ ν₀) < 0 ∧
      mixedPackingPreDim μ ν₀ q (jointSupport μ ν₀) = ((-3 / 5 : ℝ) : EReal) ∧
      mixedPackingPreDim μ ν₀ q (jointSupport μ ν₀) < 0 := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
  let q : EuclideanSpace ℝ (Fin 2) :=
    (4 / 5 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
  have hprob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hahl : IsAhlforsMeasure ν₀ 1 := isAhlforsMeasure_volume_restrict_closedBall
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := hahl.isQuasiAhlforsMeasure
  have hsup : jointSupport μ ν₀ = ν₀.support := by
    ext x; simp [μ, jointSupport_def, vectorSupport_eq_iUnion]
  have hsum : (∑ j : Fin 2, q.ofLp j) = 8 / 5 := by
    rw [Fin.sum_univ_two]; simp [q]; norm_num
  have hq_lt : ∀ j : Fin 2, q.ofLp j < 1 := fun j ↦ by
    fin_cases j <;> simp [q] <;> norm_num
  have hlt : ((-3 / 5 : ℝ) : EReal) < 0 := by
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num
  have hb : mixedHausdorffDim μ ν₀ q (jointSupport μ ν₀) = ((-3 / 5 : ℝ) : EReal) := by
    rw [hsup, mixedHausdorffDim_const_support ν₀ hqa q, hsum]; norm_num
  have hB : mixedPackingDim μ ν₀ q (jointSupport μ ν₀) = ((-3 / 5 : ℝ) : EReal) := by
    rw [hsup, mixedPackingDim_const_support ν₀ hqa q, hsum]; norm_num
  have hΔ : mixedPackingPreDim μ ν₀ q (jointSupport μ ν₀) = ((-3 / 5 : ℝ) : EReal) := by
    rw [hsup, mixedPackingPreDim_const_support ν₀ hqa q, hsum]; norm_num
  exact ⟨fun _ ↦ hprob, hprob, hahl, hq_lt, hb, hb ▸ hlt, hB, hB ▸ hlt, hΔ, hΔ ▸ hlt⟩

/-- Explicit $k = 2, d = 1$ counterexample to the $q_j \ge 1$ dimension lower bounds, showing
$b_\xi(S, q) = B_\xi(S, q) = -3 < -1 = \frac{\beta}{\beta - 1}\dim_\nu(S)$ at $q = (2, 2)$. -/
theorem erratum_theorem3_4_3_5_item3_counterexample :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
    let q : EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
    let β : ℝ := max (1 - 1 / q.ofLp 0) (1 - 1 / q.ofLp 1)
    (∀ j, IsProbabilityMeasure (μ j)) ∧ IsProbabilityMeasure ν₀ ∧ IsQuasiAhlforsDoubling ν₀ 1 ∧
      (∀ j : Fin 2, 1 ≤ q.ofLp j) ∧ β = 1 / 2 ∧
      mixedHausdorffDim μ ν₀ q (jointSupport μ ν₀) = ((-3 : ℝ) : EReal) ∧
      mixedPackingDim μ ν₀ q (jointSupport μ ν₀) = ((-3 : ℝ) : EReal) ∧
      ((β / (β - 1) : ℝ) : EReal) * nuHausdorffDim ν₀ (jointSupport μ ν₀) = ((-1 : ℝ) : EReal) ∧
      ((β / (β - 1) : ℝ) : EReal) * nuPackingDim ν₀ (jointSupport μ ν₀) = ((-1 : ℝ) : EReal) ∧
      mixedHausdorffDim μ ν₀ q (jointSupport μ ν₀) <
        ((β / (β - 1) : ℝ) : EReal) * nuHausdorffDim ν₀ (jointSupport μ ν₀) ∧
      mixedPackingDim μ ν₀ q (jointSupport μ ν₀) <
        ((β / (β - 1) : ℝ) : EReal) * nuPackingDim ν₀ (jointSupport μ ν₀) := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
  let q : EuclideanSpace ℝ (Fin 2) :=
    (2 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
  let β : ℝ := max (1 - 1 / q.ofLp 0) (1 - 1 / q.ofLp 1)
  have hprob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hahl : IsAhlforsMeasure ν₀ 1 := isAhlforsMeasure_volume_restrict_closedBall
  have hqad : IsQuasiAhlforsDoubling ν₀ 1 := hahl.isQuasiAhlforsDoubling
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := hahl.isQuasiAhlforsMeasure
  have hsup : jointSupport μ ν₀ = ν₀.support := by
    ext x; simp [μ, jointSupport_def, vectorSupport_eq_iUnion]
  have hsum : (∑ j : Fin 2, q.ofLp j) = 4 := by rw [Fin.sum_univ_two]; simp [q]; norm_num
  have hq_ge : ∀ j : Fin 2, 1 ≤ q.ofLp j := fun j ↦ by fin_cases j <;> simp [q]
  have hβ : β = 1 / 2 := by dsimp [β]; simp [q]; norm_num
  have hb : mixedHausdorffDim μ ν₀ q (jointSupport μ ν₀) = ((-3 : ℝ) : EReal) := by
    rw [hsup, mixedHausdorffDim_const_support ν₀ hqa q, hsum]; norm_num
  have hB : mixedPackingDim μ ν₀ q (jointSupport μ ν₀) = ((-3 : ℝ) : EReal) := by
    rw [hsup, mixedPackingDim_const_support ν₀ hqa q, hsum]; norm_num
  have hdim_rhs :
      ((β / (β - 1) : ℝ) : EReal) * nuHausdorffDim ν₀ (jointSupport μ ν₀) = ((-1 : ℝ) : EReal) := by
    rw [hsup, nuHausdorffDim_support ν₀ hqa, hβ]; norm_num [← EReal.coe_one]
  have hDim_rhs :
      ((β / (β - 1) : ℝ) : EReal) * nuPackingDim ν₀ (jointSupport μ ν₀) = ((-1 : ℝ) : EReal) := by
    rw [hsup, nuPackingDim_support ν₀ hqa, hβ]; norm_num [← EReal.coe_one]
  obtain ⟨hlt1, hlt2⟩ := counterexample_signRegime_ge_one_fin2
  rw [← hsup] at hlt1 hlt2
  exact ⟨fun _ ↦ hprob, hprob, hqad, hq_ge, hβ, hb, hB, hdim_rhs, hDim_rhs, hlt1, hlt2⟩

private lemma volume_restrict_closedBall_half_ball_eq_fin1 {r : ℝ} (hr : 0 < r) (hr1 : r < 1 / 2) :
    (volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))) (ball 0 r) =
      ENNReal.ofReal (2 * r) := by
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 1)) r ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) := fun y hy ↦ by
    rw [mem_ball] at hy; rw [mem_closedBall]; exact (hy.trans hr1).le
  rw [Measure.restrict_apply measurableSet_ball, inter_eq_self_of_subset_left hsub,
    volume_ball_fin1 0 hr.le]

private lemma mixedBallWeight_const_zero_fin1 {k : ℕ}
    (q : EuclideanSpace ℝ (Fin k)) (t : ℝ) {r : ℝ} (hr : 0 < r) (hr1 : r < 1 / 2) :
    let ν₀ := volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    mixedBallWeight (fun _ : Fin k ↦ ν₀) ν₀ q t 0 r =
      ENNReal.ofReal ((2 * r) ^ ((∑ j : Fin k, q.ofLp j) + t)) := by
  let ν₀ := volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  have hv : ν₀ (ball 0 r) = ENNReal.ofReal (2 * r) :=
    volume_restrict_closedBall_half_ball_eq_fin1 hr hr1
  have h2r : 0 < 2 * r := by positivity
  dsimp only [ν₀]
  rw [mixedBallWeight_def, hv]
  have hprod : (∏ j : Fin k, (ENNReal.ofReal (2 * r)) ^ (q.ofLp j)) =
      ENNReal.ofReal ((2 * r) ^ (∑ j : Fin k, q.ofLp j)) := by
    classical
    suffices ∀ s : Finset (Fin k),
        (∏ j ∈ s, (ENNReal.ofReal (2 * r)) ^ (q.ofLp j)) =
          ENNReal.ofReal ((2 * r) ^ (∑ j ∈ s, q.ofLp j)) from this Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ENNReal.ofReal_rpow_of_pos h2r,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg h2r.le _), Real.rpow_add h2r]
  rw [hprod, ENNReal.ofReal_rpow_of_pos h2r,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg h2r.le _), Real.rpow_add h2r]

private lemma dims_singleton_zero_const {k : ℕ} (q : EuclideanSpace ℝ (Fin k)) :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let μ : Fin k → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
    let σ : ℝ := ∑ j : Fin k, q.ofLp j
    mixedHausdorffDim μ ν₀ q {0} = ((-σ : ℝ) : EReal) ∧
      mixedPackingDim μ ν₀ q {0} = ((-σ : ℝ) : EReal) := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  let μ : Fin k → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
  let σ : ℝ := ∑ j : Fin k, q.ofLp j
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := isQuasiAhlforsMeasure_volume_restrict_closedBall
  have hle_pre_t : ∀ t : ℝ, -σ < t → mixedPackingPreDim μ ν₀ q {0} ≤ (t : EReal) := fun t ht ↦ by
    have hexp : 0 < σ + t := by linarith
    have hpre_le1 : mixedPackingPre μ ν₀ q t {0} ≤ 1 := by
      refine (mixedPackingPre_le_mixedPackingPreAux μ ν₀ q t (by norm_num : (0 : ℝ) < 1 / 2)
        {0}).trans (iSup₂_le fun S x ↦ iSup₂_le fun r hpck ↦ ?_)
      have hsub : S.Subsingleton := fun i hi j hj ↦ by
        by_contra hij
        have hdisj := hpck.2 hi hj hij
        have hxi : x i = 0 := mem_singleton_iff.mp (hpck.1 i hi).1
        have hxj : x j = 0 := mem_singleton_iff.mp (hpck.1 j hj).1
        have h0i : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ball (x i) (r i) := by
          rw [hxi, mem_ball, dist_self]; exact (hpck.1 i hi).2.1
        have h0j : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ball (x j) (r j) := by
          rw [hxj, mem_ball, dist_self]; exact (hpck.1 j hj).2.1
        exact Set.disjoint_left.mp hdisj h0i h0j
      rcases hsub.eq_empty_or_singleton with rfl | ⟨i₀, rfl⟩
      · simp
      · have hi₀ := hpck.1 i₀ (mem_singleton i₀)
        have hxi₀ : x i₀ = 0 := mem_singleton_iff.mp hi₀.1
        have hri₀_pos : 0 < r i₀ := hi₀.2.1
        have hri₀_lt : r i₀ < 1 / 2 := by linarith [hi₀.2.2]
        rw [tsum_eq_single (⟨i₀, mem_singleton i₀⟩ : ↥({i₀} : Set ℕ))
          (fun j hj ↦ (hj (Subtype.ext (mem_singleton_iff.mp j.2))).elim), hxi₀,
          mixedBallWeight_const_zero_fin1 q t hri₀_pos hri₀_lt]
        exact ENNReal.ofReal_le_one.mpr
          (Real.rpow_le_one (by positivity) (by linarith [hi₀.2.2]) hexp.le)
    exact mixedPackingPreDim_le_of_mixedPackingPre_lt_top μ ν₀ q hqa
      (hpre_le1.trans_lt ENNReal.one_lt_top)
  have hle_pre : mixedPackingPreDim μ ν₀ q {0} ≤ ((-σ : ℝ) : EReal) := by
    generalize hd : mixedPackingPreDim μ ν₀ q {0} = d₀ at hle_pre_t ⊢
    induction d₀ using EReal.rec with
    | bot => exact bot_le
    | coe y =>
      refine EReal.coe_le_coe_iff.mpr (le_of_not_gt fun hlt ↦ ?_)
      have hle := EReal.coe_le_coe_iff.mp (hle_pre_t ((-σ + y) / 2) (by linarith))
      linarith
    | top =>
      exact (not_le.mpr (EReal.coe_lt_top (-σ + 1)) (hle_pre_t (-σ + 1) (by linarith))).elim
  have hge_haus : ((-σ : ℝ) : EReal) ≤ mixedHausdorffDim μ ν₀ q {0} := by
    refine coe_le_mixedHausdorffDim_of_forall_lt μ ν₀ q {0} (-σ) fun t ht ↦ ?_
    have he_neg : σ + t < 0 := by linarith
    refine ennreal_eq_top_of_forall_ofReal_le fun M hM ↦ ?_
    let ε : ℝ := min (1 / 2) ((M : ℝ) ^ (1 / (σ + t)))
    have hε : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos hM _)
    refine le_trans ?_ ((mixedHausdorffPreAux_le_mixedHausdorffPre μ ν₀ q t hε {0}).trans
      (mixedHausdorffPre_le_mixedHausdorffMeasure μ ν₀ q t {0}))
    refine le_iInf₂ fun S x ↦ le_iInf₂ fun r hcov ↦ ?_
    obtain ⟨i, hiS, _⟩ := mem_iUnion₂.mp (hcov.2 (mem_singleton 0))
    have hi := hcov.1 i hiS
    have hxi : x i = 0 := mem_singleton_iff.mp hi.1
    have hri_pos : 0 < r i := hi.2.1
    have hri_lt : r i < 1 / 2 := by linarith [hi.2.2, min_le_left (1 / 2) ((M : ℝ) ^ (1 / (σ + t)))]
    have h2r_le : 2 * r i ≤ (M : ℝ) ^ (1 / (σ + t)) :=
      (hi.2.2.trans_le (min_le_right _ _)).le
    have hpow_ge : M ≤ (2 * r i) ^ (σ + t) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 2 * r i) h2r_le he_neg.le
      rw [← Real.rpow_mul hM.le, one_div_mul_cancel he_neg.ne, Real.rpow_one] at h1
      exact h1
    have hwt : ENNReal.ofReal M ≤ mixedBallWeight μ ν₀ q t (x i) (r i) := by
      rw [hxi, mixedBallWeight_const_zero_fin1 q t hri_pos hri_lt]
      exact ENNReal.ofReal_le_ofReal hpow_ge
    exact hwt.trans (le_tsum (fun j : ↥S ↦ mixedBallWeight μ ν₀ q t (x j.1) (r j.1)) ⟨i, hiS⟩)
  have hb : mixedHausdorffDim μ ν₀ q {0} = ((-σ : ℝ) : EReal) :=
    le_antisymm ((mixedHausdorffDim_le_mixedPackingPreDim μ ν₀ q {0}).trans hle_pre) hge_haus
  have hB : mixedPackingDim μ ν₀ q {0} = ((-σ : ℝ) : EReal) :=
    le_antisymm ((mixedPackingDim_le_mixedPackingPreDim μ ν₀ q {0}).trans hle_pre)
      (hge_haus.trans (mixedHausdorffDim_le_mixedPackingDim μ ν₀ q {0}))
  exact ⟨hb, hB⟩

/-- Explicit $k = 1, d = 1$ proper-subset counterexample to the literal $q_j \ge 1$ lower bounds
of Theorems 3.4 and 3.5 item (3): for $\mu_0 = \nu = \mathrm{vol}|_{[-1/2, 1/2]}$, $q_0 = 2$, and
$E = \{0\} \subsetneq S_\xi = [-1/2, 1/2]$, we have $\beta = 1/2$,
$\beta / (\beta - 1) = 1 - q_0 = -1$, $b_\xi(E, q) = B_\xi(E, q) = -2 < 0 = -1 \cdot \dim_\nu(E)$
(and $-2 < -1 = -1 \cdot \dim_\nu(S_\xi)$). -/
theorem erratum_theorem3_4_3_5_item3_proper_subset_fin1_counterexample :
    let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
      volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
    let μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {0}
    let q : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
    let β : ℝ := 1 - 1 / q.ofLp 0
    (∀ j, IsProbabilityMeasure (μ j)) ∧ IsProbabilityMeasure ν₀ ∧
      IsQuasiAhlforsDoubling ν₀ 1 ∧ IsDoublingMeasure (μ 0) ∧
      E ⊂ jointSupport μ ν₀ ∧ E ⊆ (μ 0).support ∩ ν₀.support ∧
      (∀ j : Fin 1, 1 ≤ q.ofLp j) ∧ β = 1 / 2 ∧
      β / (β - 1) = 1 - ∑ j : Fin 1, q.ofLp j ∧
      mixedHausdorffDim μ ν₀ q E = ((-2 : ℝ) : EReal) ∧
      mixedPackingDim μ ν₀ q E = ((-2 : ℝ) : EReal) ∧
      ((β / (β - 1) : ℝ) : EReal) * nuHausdorffDim ν₀ E = 0 ∧
      ((β / (β - 1) : ℝ) : EReal) * nuPackingDim ν₀ E = 0 ∧
      ((1 - ∑ j : Fin 1, q.ofLp j : ℝ) : EReal) * nuHausdorffDim ν₀ E = 0 ∧
      ((1 - ∑ j : Fin 1, q.ofLp j : ℝ) : EReal) * nuPackingDim ν₀ E = 0 ∧
      mixedHausdorffDim μ ν₀ q E <
        ((β / (β - 1) : ℝ) : EReal) * nuHausdorffDim ν₀ E ∧
      mixedPackingDim μ ν₀ q E <
        ((β / (β - 1) : ℝ) : EReal) * nuPackingDim ν₀ E ∧
      mixedHausdorffDim μ ν₀ q E <
        ((1 - ∑ j : Fin 1, q.ofLp j : ℝ) : EReal) * nuHausdorffDim ν₀ (jointSupport μ ν₀) ∧
      mixedPackingDim μ ν₀ q E <
        ((1 - ∑ j : Fin 1, q.ofLp j : ℝ) : EReal) * nuPackingDim ν₀ (jointSupport μ ν₀) := by
  let ν₀ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2))
  let μ : Fin 1 → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ ν₀
  let E : Set (EuclideanSpace ℝ (Fin 1)) := {0}
  let q : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
  let β : ℝ := 1 - 1 / q.ofLp 0
  have hprob : IsProbabilityMeasure ν₀ := isProbabilityMeasure_volume_restrict_closedBall
  have hahl : IsAhlforsMeasure ν₀ 1 := isAhlforsMeasure_volume_restrict_closedBall
  have hqa : IsQuasiAhlforsMeasure ν₀ 1 := hahl.isQuasiAhlforsMeasure
  have hqad : IsQuasiAhlforsDoubling ν₀ 1 := hahl.isQuasiAhlforsDoubling
  have hdbl : IsDoublingMeasure ν₀ := hahl.isDoublingMeasure
  have hsup : jointSupport μ ν₀ = ν₀.support := by
    ext x; simp [μ, jointSupport_def, vectorSupport_eq_iUnion]
  have hsup_ball : ν₀.support = closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 2) :=
    support_volume_restrict_closedBall_fin1 0 (by norm_num)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ν₀.support := by
    rw [hsup_ball]; exact Metric.mem_closedBall_self (by norm_num)
  have hp_mem : EuclideanSpace.single 0 (1 / 2 : ℝ) ∈ ν₀.support := by
    rw [hsup_ball, mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    simp
  have hp_ne0 : (EuclideanSpace.single 0 (1 / 2 : ℝ) : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro h0
    have := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h0
    simp at this
  have hssub : E ⊂ jointSupport μ ν₀ := by
    rw [hsup, ssubset_iff_subset_ne]
    refine ⟨singleton_subset_iff.mpr h0_mem, fun heq ↦ hp_ne0 ?_⟩
    have : EuclideanSpace.single 0 (1 / 2 : ℝ) ∈ E := heq ▸ hp_mem
    exact mem_singleton_iff.mp this
  have hE_inter : E ⊆ (μ 0).support ∩ ν₀.support :=
    singleton_subset_iff.mpr ⟨h0_mem, h0_mem⟩
  have hq_ge : ∀ j : Fin 1, 1 ≤ q.ofLp j := fun j ↦ by fin_cases j; simp [q]
  have hq0 : q.ofLp 0 = 2 := by simp [q]
  have hsum : (∑ j : Fin 1, q.ofLp j) = 2 := by rw [Fin.sum_univ_one, hq0]
  have hβ : β = 1 / 2 := by dsimp [β]; rw [hq0]; norm_num
  have hβ_eq : β / (β - 1) = 1 - ∑ j : Fin 1, q.ofLp j := by rw [hβ, hsum]; norm_num
  obtain ⟨hb_raw, hB_raw⟩ := dims_singleton_zero_const q
  have hb : mixedHausdorffDim μ ν₀ q E = ((-2 : ℝ) : EReal) := by
    simpa [E, μ, ν₀, hsum, hq0] using hb_raw
  have hB : mixedPackingDim μ ν₀ q E = ((-2 : ℝ) : EReal) := by
    simpa [E, μ, ν₀, hsum, hq0] using hB_raw
  obtain ⟨hnu_h_raw, hnu_p_raw⟩ := dims_singleton_zero_const (0 : EuclideanSpace ℝ (Fin 0))
  have hnu_sub : (fun _ : Fin 0 ↦ ν₀) = Fin.elim0 := funext fun j ↦ j.elim0
  have hnu_h : nuHausdorffDim ν₀ E = 0 := by
    rw [nuHausdorffDim_def, ← hnu_sub]
    simpa [E, ν₀] using hnu_h_raw
  have hnu_p : nuPackingDim ν₀ E = 0 := by
    rw [nuPackingDim_def, ← hnu_sub]
    simpa [E, ν₀] using hnu_p_raw
  have hrhs_h : ((β / (β - 1) : ℝ) : EReal) * nuHausdorffDim ν₀ E = 0 := by
    rw [hnu_h, mul_zero]
  have hrhs_p : ((β / (β - 1) : ℝ) : EReal) * nuPackingDim ν₀ E = 0 := by
    rw [hnu_p, mul_zero]
  have hrhs_h' : ((1 - ∑ j : Fin 1, q.ofLp j : ℝ) : EReal) * nuHausdorffDim ν₀ E = 0 := by
    rw [hnu_h, mul_zero]
  have hrhs_p' : ((1 - ∑ j : Fin 1, q.ofLp j : ℝ) : EReal) * nuPackingDim ν₀ E = 0 := by
    rw [hnu_p, mul_zero]
  have hlt_h : mixedHausdorffDim μ ν₀ q E <
      ((β / (β - 1) : ℝ) : EReal) * nuHausdorffDim ν₀ E := by
    rw [hb, hrhs_h, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num
  have hlt_p : mixedPackingDim μ ν₀ q E <
      ((β / (β - 1) : ℝ) : EReal) * nuPackingDim ν₀ E := by
    rw [hB, hrhs_p, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; norm_num
  have hlt_sh : mixedHausdorffDim μ ν₀ q E <
      ((1 - ∑ j : Fin 1, q.ofLp j : ℝ) : EReal) * nuHausdorffDim ν₀ (jointSupport μ ν₀) := by
    rw [hb, hsup, nuHausdorffDim_support ν₀ hqa, hsum]
    norm_num [← EReal.coe_one]
  have hlt_sp : mixedPackingDim μ ν₀ q E <
      ((1 - ∑ j : Fin 1, q.ofLp j : ℝ) : EReal) * nuPackingDim ν₀ (jointSupport μ ν₀) := by
    rw [hB, hsup, nuPackingDim_support ν₀ hqa, hsum]
    norm_num [← EReal.coe_one]
  exact ⟨fun _ ↦ hprob, hprob, hqad, hdbl, hssub, hE_inter, hq_ge, hβ, hβ_eq, hb, hB,
    hrhs_h, hrhs_p, hrhs_h', hrhs_p', hlt_h, hlt_p, hlt_sh, hlt_sp⟩

end SignRegimeCounterexamples

/-! ### Proposition 3.3: Lebesgue Density Lower Bound on Split Supports ($k = 2$) -/

section Prop33Counterexample

/-- Explicit $k = 2, d = 1$ counterexample with two compactly supported Lebesgue-absolutely
continuous probability measures on $[-1, 0]$ and $[0, 1]$ and Ahlfors $1$-regular gauge $\nu$ on
$[-1, 1]$, giving $b_\xi(E, (1/4, 1/4)) = -1/2 \le 0 < (1 - 1/2) / 1$. -/
theorem erratum_prop3_3_counterexample :
    let p₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 / 2 : ℝ)
    let p₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)) := fun j ↦
      if j = 0 then volume.restrict (closedBall p₁ (1 / 2))
      else volume.restrict (closedBall p₂ (1 / 2))
    let ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
      (1 / 2 : ℝ≥0∞) • volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
    let E : Set (EuclideanSpace ℝ (Fin 1)) := closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
    let q : EuclideanSpace ℝ (Fin 2) :=
      (1 / 4 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
    (∀ j, IsProbabilityMeasure (μ j)) ∧ IsProbabilityMeasure ν ∧
      IsAhlforsMeasure ν 1 ∧ IsDoublingMeasure ν ∧
      (∀ j, IsCompact (μ j).support) ∧ IsCompact ν.support ∧ vectorSupport μ = ν.support ∧
      (∃ g : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞, ∀ j, μ j = volume.withDensity (g j)) ∧
      (∀ j, μ j ≪ volume) ∧
      MeasurableSet E ∧ E ⊆ vectorSupport μ ∧ (∀ j, 0 < μ j E) ∧
      (∀ j, 0 ≤ q.ofLp j) ∧ (∑ j, q.ofLp j) = 1 / 2 ∧
      mixedHausdorffDim μ ν q E = ((-1 / 2 : ℝ) : EReal) ∧
      mixedHausdorffDim μ ν q E ≤ 0 ∧
      mixedHausdorffDim μ ν q E < ((1 - ∑ j, q.ofLp j : ℝ) : EReal) := by
  let p₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1 / 2 : ℝ)
  let p₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let μ : Fin 2 → Measure (EuclideanSpace ℝ (Fin 1)) := fun j ↦
    if j = 0 then volume.restrict (closedBall p₁ (1 / 2))
    else volume.restrict (closedBall p₂ (1 / 2))
  let ν : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • volume.restrict (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
  let E : Set (EuclideanSpace ℝ (Fin 1)) := closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  let q : EuclideanSpace ℝ (Fin 2) :=
    (1 / 4 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ))
  have hμ_prob : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ ⟨by
    fin_cases j
    · dsimp [μ]; rw [Measure.restrict_apply_univ, volume_closedBall_fin1 _ (by norm_num)]; norm_num
    · dsimp [μ]; rw [Measure.restrict_apply_univ, volume_closedBall_fin1 _ (by norm_num)]; norm_num⟩
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]; rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      volume_closedBall_fin1 _ (by norm_num)]
    simp [ENNReal.inv_mul_cancel]⟩
  have hν_eq : ν = ENNReal.ofReal (1 / 2) • volume.restrict (closedBall 0 1) := by
    dsimp [ν]; congr 1; simp [one_div]
  have hν_ahl : IsAhlforsMeasure ν 1 :=
    hν_eq ▸ isAhlforsMeasure_smul_volume_restrict_closedBall_fin1 0 zero_lt_one (by norm_num)
  have hμ_ahl0 : IsAhlforsMeasure (μ 0) 1 := by
    simpa [μ] using
      isAhlforsMeasure_smul_volume_restrict_closedBall_fin1 p₁ (by norm_num) zero_lt_one
  have hμ_ahl1 : IsAhlforsMeasure (μ 1) 1 := by
    simpa [μ] using
      isAhlforsMeasure_smul_volume_restrict_closedBall_fin1 p₂ (by norm_num) zero_lt_one
  have hν_dbl : IsDoublingMeasure ν := hν_ahl.isDoublingMeasure
  have hsup0 : (μ 0).support = closedBall p₁ (1 / 2) :=
    support_volume_restrict_closedBall_fin1 p₁ (by norm_num)
  have hsup1 : (μ 1).support = closedBall p₂ (1 / 2) :=
    support_volume_restrict_closedBall_fin1 p₂ (by norm_num)
  have hsupν : ν.support = closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [hν_eq, support_smul_eq _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne',
      support_volume_restrict_closedBall_fin1 0 zero_lt_one]
  have hsup_eq : vectorSupport μ = ν.support := by
    rw [vectorSupport_eq_iUnion, hsupν]
    ext x
    simp only [mem_iUnion, Fin.exists_fin_two, hsup0, hsup1, mem_closedBall, dist_eq_norm,
      EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply,
      Real.norm_eq_abs, PiLp.zero_apply, abs_abs]
    simp only [p₁, p₂, PiLp.single_apply, ↓reduceIte, sub_zero]
    constructor
    · rintro (h | h) <;> rcases abs_le.mp h with ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · intro h; rcases abs_le.mp h with ⟨h1, h2⟩
      by_cases hx0 : x.ofLp 0 ≤ 0
      · exact Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)
      · exact Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hcomp_μ : ∀ j, IsCompact (μ j).support := fun j ↦ by
    fin_cases j <;> dsimp
    · rw [hsup0]; exact isCompact_closedBall p₁ (1 / 2)
    · rw [hsup1]; exact isCompact_closedBall p₂ (1 / 2)
  have hcomp_ν : IsCompact ν.support := by rw [hsupν]; exact isCompact_closedBall 0 1
  have hdens : ∃ g : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ≥0∞,
      ∀ j, μ j = volume.withDensity (g j) := by
    refine ⟨fun j ↦ if j = 0 then (closedBall p₁ (1 / 2)).indicator 1
      else (closedBall p₂ (1 / 2)).indicator 1, fun j ↦ ?_⟩
    fin_cases j <;> dsimp <;> simp [μ, withDensity_indicator_one measurableSet_closedBall]
  have hac : ∀ j, μ j ≪ volume := fun j ↦ by
    fin_cases j <;> dsimp [μ] <;> exact Measure.absolutelyContinuous_restrict
  have hE_sub : E ⊆ vectorSupport μ := by rw [hsup_eq, hsupν]
  have hsub_E : vectorSupport μ ⊆ E := by rw [hsup_eq, hsupν]
  have hμE_pos : ∀ j, 0 < μ j E := fun j ↦ by
    have hsub : closedBall (if j = 0 then p₁ else p₂) (1 / 2) ⊆ E := fun x hx ↦ by
      fin_cases j <;> dsimp at hx ⊢
      · exact hsub_E (by rw [vectorSupport_eq_iUnion]; exact mem_iUnion.mpr ⟨0, hsup0 ▸ hx⟩)
      · exact hsub_E (by rw [vectorSupport_eq_iUnion]; exact mem_iUnion.mpr ⟨1, hsup1 ▸ hx⟩)
    have h1 : μ j E = 1 := by
      refine le_antisymm prob_le_one ?_
      fin_cases j <;> dsimp
      · calc (1 : ℝ≥0∞) = μ 0 univ := measure_univ.symm
          _ = μ 0 (closedBall p₁ (1 / 2)) := by
              dsimp [μ]; rw [Measure.restrict_apply_univ,
                Measure.restrict_apply' measurableSet_closedBall, inter_self]
          _ ≤ μ 0 E := measure_mono hsub
      · calc (1 : ℝ≥0∞) = μ 1 univ := measure_univ.symm
          _ = μ 1 (closedBall p₂ (1 / 2)) := by
              dsimp [μ]; rw [Measure.restrict_apply_univ,
                Measure.restrict_apply' measurableSet_closedBall, inter_self]
          _ ≤ μ 1 E := measure_mono hsub
    rw [h1]; exact zero_lt_one
  have hq_nn : ∀ j : Fin 2, 0 ≤ q.ofLp j := fun j ↦ by fin_cases j <;> simp [q]
  have hq_sum : (∑ j : Fin 2, q.ofLp j) = 1 / 2 := by
    rw [Fin.sum_univ_two]; simp [q]; norm_num
  have hdim_le : mixedHausdorffDim μ ν q E ≤ ((-1 / 2 : ℝ) : EReal) := by
    refine mixedHausdorffDim_le_of_forall_gt μ ν q E (-1 / 2) fun t ht ↦ ?_
    refine le_antisymm (iSup₂_le fun F hFE ↦ ?_) zero_le
    have hF_eq : F = (F \ {0}) ∪ (F ∩ {0}) := by
      ext x; by_cases hx : x = 0 <;> simp [hx]
    have hF_diff : mixedHausdorffPre μ ν q t (F \ {0}) = 0 := by
      refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) zero_le
      let rad : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ min (|x.ofLp 0| / 2) (ε / 4)
      have hrad : ∀ x ∈ F \ {0}, 0 < rad x ∧ 2 * rad x < ε := fun x hx ↦ by
        have hx0 : x.ofLp 0 ≠ 0 := fun h0 ↦ hx.2 (WithLp.ofLp_injective 2 (funext fun i ↦ by
          fin_cases i; exact h0))
        have hpos : 0 < |x.ofLp 0| := abs_pos.mpr hx0
        exact ⟨lt_min (by positivity) (by positivity),
          by linarith [min_le_right (|x.ofLp 0| / 2) (ε / 4)]⟩
      obtain ⟨S, cx, cr, hpack, hrad_eq, _, _, hinf⟩ := iInf_isCenteredCovering_le_besicovitch_sum
        (F \ {0}) rad hε hrad (mixedBallWeight μ ν q t)
      have hzero_term : ∀ (m : Fin (Besicovitch.multiplicity (EuclideanSpace ℝ (Fin 1))))
          (i : ↥(S m)), mixedBallWeight μ ν q t (cx m i.1) (cr m i.1) = 0 := fun m i ↦ by
        obtain ⟨hxi_mem, hri_pos, _⟩ := (hpack m).1 i.1 i.2
        have hx0 : (cx m i.1).ofLp 0 ≠ 0 := fun h0 ↦
          hxi_mem.2 (WithLp.ofLp_injective 2 (funext fun j ↦ by fin_cases j; exact h0))
        have hcr_le : cr m i.1 ≤ |(cx m i.1).ofLp 0| / 2 :=
          (hrad_eq m i.1 i.2).symm ▸ min_le_left _ _
        rw [mixedBallWeight_def]
        rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
        · have hdisj : Disjoint (ball (cx m i.1) (cr m i.1)) (closedBall p₂ (1 / 2)) :=
            disjoint_left.mpr fun z hzb hzc ↦ by
              rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq] at hzb
              have hz_lt : |z.ofLp 0 - (cx m i.1).ofLp 0| < cr m i.1 := by
                simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply] using hzb
              rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq] at hzc
              have hzc_le : |z.ofLp 0 - 1 / 2| ≤ 1 / 2 := by
                simpa [p₂, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply] using hzc
              have hcr_neg : cr m i.1 ≤ -(cx m i.1).ofLp 0 / 2 := by
                simpa [abs_of_neg hxneg] using hcr_le
              linarith [(abs_lt.mp hz_lt).2, (abs_le.mp hzc_le).1]
          have hμ1 : μ 1 (ball (cx m i.1) (cr m i.1)) = 0 := by
            dsimp [μ]; rw [Measure.restrict_apply' measurableSet_closedBall, hdisj.inter_eq,
              measure_empty]
          have hq1 : 0 < q.ofLp 1 := by simp [q]
          rw [Fin.prod_univ_two, hμ1, ENNReal.zero_rpow_of_pos hq1, mul_zero, zero_mul]
        · have hdisj : Disjoint (ball (cx m i.1) (cr m i.1)) (closedBall p₁ (1 / 2)) :=
            disjoint_left.mpr fun z hzb hzc ↦ by
              rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq] at hzb
              have hz_lt : |z.ofLp 0 - (cx m i.1).ofLp 0| < cr m i.1 := by
                simpa [Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply] using hzb
              rw [mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq] at hzc
              have hzc_le : |z.ofLp 0 + 1 / 2| ≤ 1 / 2 := by
                simpa [p₁, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, PiLp.sub_apply, neg_div,
                  sub_neg_eq_add] using hzc
              have hcr_pos : cr m i.1 ≤ (cx m i.1).ofLp 0 / 2 := by
                simpa [abs_of_pos hxpos] using hcr_le
              linarith [(abs_lt.mp hz_lt).1, (abs_le.mp hzc_le).2]
          have hμ0 : μ 0 (ball (cx m i.1) (cr m i.1)) = 0 := by
            dsimp [μ]; rw [Measure.restrict_apply' measurableSet_closedBall, hdisj.inter_eq,
              measure_empty]
          have hq0 : 0 < q.ofLp 0 := by simp [q]
          rw [Fin.prod_univ_two, hμ0, ENNReal.zero_rpow_of_pos hq0, zero_mul, zero_mul]
      calc mixedHausdorffPreAux μ ν q t ε (F \ {0})
          ≤ ∑ m, ∑' i : S m, mixedBallWeight μ ν q t (cx m i.1) (cr m i.1) := hinf
        _ = 0 := by simp [hzero_term]
    have hF_zero : mixedHausdorffPre μ ν q t (F ∩ {0}) = 0 := by
      by_cases h0F : (0 : EuclideanSpace ℝ (Fin 1)) ∈ F
      · have hF0 : F ∩ {0} = {0} :=
          subset_antisymm inter_subset_right (singleton_subset_iff.mpr ⟨h0F, mem_singleton 0⟩)
        rw [hF0]
        refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) zero_le
        refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_; rw [zero_add]
        obtain ⟨cν, hcν, δν, hδν, hν_bd⟩ := ahlfors_ball_rpow_lower hν_ahl (-t)
        have hC_pos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) * (if 0 ≤ t then (1 : ℝ) else cν⁻¹) := by
          split_ifs <;> positivity
        let C₁ : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ) * (if 0 ≤ t then (1 : ℝ) else cν⁻¹)
        let exp_ht : ℝ := 1 / 2 + t
        have hexp_pos : 0 < exp_ht := by dsimp [exp_ht]; linarith
        let ρ₀ : ℝ := (((η : ℝ) / (2 * C₁)) ^ (1 / exp_ht))
        have hρ₀_pos : 0 < ρ₀ :=
          Real.rpow_pos_of_pos (div_pos (NNReal.coe_pos.mpr hη) (by positivity)) _
        let ρ : ℝ := min (ε / 4) (min (δν / 2) ρ₀)
        have hρ_pos : 0 < ρ := lt_min (by positivity) (lt_min (half_pos hδν) hρ₀_pos)
        have h2ρ_lt : 2 * ρ < ε := by linarith [min_le_left (ε / 4) (min (δν / 2) ρ₀)]
        have hρ_δν : ρ < δν := by
          linarith [min_le_right (ε / 4) (min (δν / 2) ρ₀), min_le_left (δν / 2) ρ₀]
        have hcov : IsCenteredCovering ε ({0} : Set (EuclideanSpace ℝ (Fin 1))) {0}
            (fun _ ↦ 0) (fun _ ↦ ρ) :=
          ⟨fun _ _ ↦ ⟨mem_singleton 0, hρ_pos, h2ρ_lt⟩,
            fun y hy ↦ mem_iUnion₂.mpr ⟨0, mem_singleton 0, by simpa [mem_singleton_iff.mp hy]⟩⟩
        have hwt_le : mixedBallWeight μ ν q t 0 ρ ≤ ENNReal.ofReal (C₁ * ρ ^ exp_ht) := by
          have hμ_le : ∀ j : Fin 2, μ j (ball 0 ρ) ≤ ENNReal.ofReal (2 * ρ) := fun j ↦ by
            fin_cases j <;> dsimp <;>
              exact (Measure.restrict_apply_le _ _).trans_eq (volume_ball_fin1 0 hρ_pos.le)
          have hprod_le : (∏ j : Fin 2, (μ j (ball 0 ρ)) ^ (q.ofLp j)) ≤
              ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ)) := by
            have hq0 : q.ofLp 0 = 1 / 4 := by simp [q]
            have hq1 : q.ofLp 1 = 1 / 4 := by simp [q]
            rw [Fin.prod_univ_two, hq0, hq1]
            calc (μ 0 (ball 0 ρ)) ^ (1 / 4 : ℝ) * (μ 1 (ball 0 ρ)) ^ (1 / 4 : ℝ)
                ≤ (ENNReal.ofReal (2 * ρ)) ^ (1 / 4 : ℝ) *
                    (ENNReal.ofReal (2 * ρ)) ^ (1 / 4 : ℝ) :=
                  mul_le_mul' (ENNReal.rpow_le_rpow (hμ_le 0) (by norm_num))
                    (ENNReal.rpow_le_rpow (hμ_le 1) (by norm_num))
              _ = ENNReal.ofReal ((2 * ρ) ^ (1 / 4 : ℝ) * (2 * ρ) ^ (1 / 4 : ℝ)) := by
                  rw [ENNReal.ofReal_rpow_of_pos (by positivity),
                    ← ENNReal.ofReal_mul (by positivity)]
              _ = ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ)) := by
                  rw [← Real.rpow_add (by positivity : (0 : ℝ) < 2 * ρ),
                    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
                    Real.mul_rpow zero_le_two hρ_pos.le]
          have hν_le : (ν (ball 0 ρ)) ^ t ≤
              ENNReal.ofReal ((if 0 ≤ t then (1 : ℝ) else cν⁻¹) * ρ ^ t) := by
            by_cases ht0 : 0 ≤ t
            · rw [ite_eq_left ht0, one_mul]
              have hν_ball : ν (ball 0 ρ) ≤ ENNReal.ofReal ρ := by
                have hv : ν (ball 0 ρ) ≤ ENNReal.ofReal (1 / 2) *
                    (volume : Measure (EuclideanSpace ℝ (Fin 1))) (ball 0 ρ) := by
                  rw [hν_eq]; exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)
                refine hv.trans (le_of_eq ?_)
                rw [volume_ball_fin1 0 hρ_pos.le, ← ENNReal.ofReal_mul (by norm_num)]
                congr 1; ring
              calc (ν (ball 0 ρ)) ^ t ≤ (ENNReal.ofReal ρ) ^ t := ENNReal.rpow_le_rpow hν_ball ht0
                _ = ENNReal.ofReal (ρ ^ t) := ENNReal.ofReal_rpow_of_pos hρ_pos
            · rw [ite_eq_right ht0]
              have h0_supp : (0 : EuclideanSpace ℝ (Fin 1)) ∈ ν.support := by
                rw [hsupν]; exact Metric.mem_closedBall_self zero_le_one
              have hlow := hν_bd 0 h0_supp ρ hρ_pos hρ_δν
              simp only [one_mul, Real.rpow_neg hρ_pos.le] at hlow
              have hinv_le := ENNReal.inv_le_inv.mpr hlow
              rw [← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul,
                show (-t) * (-1 : ℝ) = t by ring] at hinv_le
              refine hinv_le.trans_eq ?_
              have hpos_cr : 0 < cν * (ρ ^ t)⁻¹ := by positivity
              rw [← ENNReal.ofReal_inv_of_pos hpos_cr, mul_inv, inv_inv]
          rw [mixedBallWeight_def]
          calc (∏ j : Fin 2, (μ j (ball 0 ρ)) ^ (q.ofLp j)) * (ν (ball 0 ρ)) ^ t
              ≤ ENNReal.ofReal ((2 : ℝ) ^ (1 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ)) *
                  ENNReal.ofReal ((if 0 ≤ t then (1 : ℝ) else cν⁻¹) * ρ ^ t) :=
                mul_le_mul' hprod_le hν_le
            _ = ENNReal.ofReal (C₁ * ρ ^ exp_ht) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [show ρ ^ exp_ht = ρ ^ (1 / 2 : ℝ) * ρ ^ t from Real.rpow_add hρ_pos _ _]
                dsimp [C₁]; ring
        have hC_lt : C₁ * ρ ^ exp_ht < (η : ℝ) := by
          have hρ_le_ρ₀ : ρ ≤ ρ₀ := (min_le_right _ _).trans (min_le_right _ _)
          have hpow : ρ ^ exp_ht ≤ ρ₀ ^ exp_ht := Real.rpow_le_rpow hρ_pos.le hρ_le_ρ₀ hexp_pos.le
          have hρ₀_pow : ρ₀ ^ exp_ht = (η : ℝ) / (2 * C₁) := by
            dsimp [ρ₀]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hexp_pos.ne',
              Real.rpow_one]
          have hle_half : C₁ * ρ ^ exp_ht ≤ (η : ℝ) / 2 := by
            have hcancel : C₁ * ((η : ℝ) / (2 * C₁)) = (C₁ / C₁) * ((η : ℝ) / 2) := by ring
            calc C₁ * ρ ^ exp_ht ≤ C₁ * ((η : ℝ) / (2 * C₁)) :=
                  mul_le_mul_of_nonneg_left (hpow.trans_eq hρ₀_pow) hC_pos.le
              _ = (η : ℝ) / 2 := by rw [hcancel, div_self hC_pos.ne', one_mul]
          linarith [NNReal.coe_pos.mpr hη]
        have haux_le : mixedHausdorffPreAux μ ν q t ε {0} ≤ ENNReal.ofReal (C₁ * ρ ^ exp_ht) := by
          refine ((iInf₂_le ({0} : Set ℕ) (fun _ ↦ 0)).trans (iInf₂_le (fun _ ↦ ρ) hcov)).trans ?_
          rw [tsum_singleton (0 : ℕ) (fun _ ↦ mixedBallWeight μ ν q t 0 ρ)]
          exact hwt_le
        exact haux_le.trans ((ENNReal.ofReal_le_ofReal hC_lt.le).trans_eq ENNReal.ofReal_coe_nnreal)
      · have hF0 : F ∩ {0} = ∅ := eq_empty_iff_forall_notMem.mpr fun x ⟨hxF, hx0⟩ ↦
          h0F (mem_singleton_iff.mp hx0 ▸ hxF)
        rw [hF0, mixedHausdorffPre_empty]
    rw [hF_eq]
    exact (mixedHausdorffPre_union_le μ ν q t (F \ {0}) (F ∩ {0})).trans_eq
      (by rw [hF_diff, hF_zero, add_zero])
  have hdim_ge : ((-1 / 2 : ℝ) : EReal) ≤ mixedHausdorffDim μ ν q E := by
    refine coe_le_mixedHausdorffDim_of_forall_lt μ ν q E (-1 / 2) fun t ht ↦ ?_
    have h0E : ({0} : Set (EuclideanSpace ℝ (Fin 1))) ⊆ E :=
      singleton_subset_iff.mpr (Metric.mem_closedBall_self zero_le_one)
    rw [eq_top_iff]
    refine le_trans ?_ (mixedHausdorffMeasure_mono μ ν q t h0E)
    refine le_of_eq (ennreal_eq_top_of_forall_ofReal_le fun M hM ↦ ?_).symm
    obtain ⟨c₀, hc₀, δ₀, hδ₀, hbd₀⟩ := ahlfors_ball_rpow_lower hμ_ahl0 (1 / 4)
    obtain ⟨c₁, hc₁, δ₁, hδ₁, hbd₁⟩ := ahlfors_ball_rpow_lower hμ_ahl1 (1 / 4)
    have h0_sup0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (μ 0).support := by
      rw [hsup0, mem_closedBall, dist_zero_left, EuclideanSpace.norm_eq]
      simp [p₁, Real.sqrt_sq_eq_abs]; norm_num
    have h0_sup1 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ (μ 1).support := by
      rw [hsup1, mem_closedBall, dist_zero_left, EuclideanSpace.norm_eq]
      simp [p₂]
    let C₀ : ℝ := c₀ * c₁
    have hC₀ : 0 < C₀ := mul_pos hc₀ hc₁
    let e : ℝ := 1 / 2 + t
    have he_neg : e < 0 := by dsimp [e]; linarith
    let r_bound : ℝ := (M / C₀) ^ (1 / e)
    have hr_bound : 0 < r_bound := Real.rpow_pos_of_pos (div_pos hM hC₀) _
    let ε : ℝ := min (min δ₀ δ₁) r_bound
    have hε : 0 < ε := lt_min (lt_min hδ₀ hδ₁) hr_bound
    refine le_trans ?_ ((mixedHausdorffPreAux_le_mixedHausdorffPre _ _ _ _ hε _).trans
      (mixedHausdorffPre_le_mixedHausdorffMeasure _ _ _ _ _))
    refine le_iInf₂ fun S x ↦ le_iInf₂ fun r hc ↦ ?_
    obtain ⟨i, hiS, _⟩ := mem_iUnion₂.mp (hc.2 (mem_singleton 0))
    obtain ⟨hxi_eq, hri_pos, h2ri_lt⟩ := hc.1 i hiS
    have hxi0 : x i = 0 := mem_singleton_iff.mp hxi_eq
    let ρ : ℝ := r i
    have hρ_pos : 0 < ρ := hri_pos
    have hρ_δ₀ : ρ < δ₀ := by
      linarith [h2ri_lt, min_le_left (min δ₀ δ₁) r_bound, min_le_left δ₀ δ₁]
    have hρ_δ₁ : ρ < δ₁ := by
      linarith [h2ri_lt, min_le_left (min δ₀ δ₁) r_bound, min_le_right δ₀ δ₁]
    have hρ_rb : ρ ≤ r_bound := by linarith [h2ri_lt, min_le_right (min δ₀ δ₁) r_bound]
    have hμ0_lb : ENNReal.ofReal (c₀ * ρ ^ (1 / 4 : ℝ)) ≤ (μ 0 (ball 0 ρ)) ^ (1 / 4 : ℝ) := by
      simpa using hbd₀ 0 h0_sup0 ρ hρ_pos hρ_δ₀
    have hμ1_lb : ENNReal.ofReal (c₁ * ρ ^ (1 / 4 : ℝ)) ≤ (μ 1 (ball 0 ρ)) ^ (1 / 4 : ℝ) := by
      simpa using hbd₁ 0 h0_sup1 ρ hρ_pos hρ_δ₁
    have hν_lb : ENNReal.ofReal (ρ ^ t) ≤ (ν (ball 0 ρ)) ^ t := by
      have ht_neg : t ≤ 0 := by linarith
      have hν_ball : ν (ball 0 ρ) ≤ ENNReal.ofReal ρ := by
        have hv : ν (ball 0 ρ) ≤ ENNReal.ofReal (1 / 2) *
            (volume : Measure (EuclideanSpace ℝ (Fin 1))) (ball 0 ρ) := by
          rw [hν_eq]; exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)
        refine hv.trans (le_of_eq ?_)
        rw [volume_ball_fin1 0 hρ_pos.le, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring
      exact (ENNReal.ofReal_rpow_of_pos hρ_pos).symm.trans_le
        (rpow_le_rpow_of_nonpos ht_neg hν_ball)
    have hM_le : M ≤ C₀ * ρ ^ e := by
      have hpow_le : r_bound ^ e ≤ ρ ^ e :=
        Real.rpow_le_rpow_of_nonpos hρ_pos hρ_rb he_neg.le
      have hrb_pow : r_bound ^ e = M / C₀ := by
        dsimp [r_bound]; rw [← Real.rpow_mul (div_pos hM hC₀).le, one_div_mul_cancel he_neg.ne,
          Real.rpow_one]
      calc M = C₀ * (M / C₀) := by field_simp [hC₀.ne']
        _ = C₀ * r_bound ^ e := by rw [hrb_pow]
        _ ≤ C₀ * ρ ^ e := mul_le_mul_of_nonneg_left hpow_le hC₀.le
    have hwt : ENNReal.ofReal M ≤ mixedBallWeight μ ν q t (x i) (r i) := by
      rw [hxi0, mixedBallWeight_def, Fin.prod_univ_two]
      have hq0 : q.ofLp 0 = 1 / 4 := by simp [q]
      have hq1 : q.ofLp 1 = 1 / 4 := by simp [q]
      rw [hq0, hq1]
      calc ENNReal.ofReal M ≤ ENNReal.ofReal (C₀ * ρ ^ e) := ENNReal.ofReal_le_ofReal hM_le
        _ = ENNReal.ofReal (c₀ * ρ ^ (1 / 4 : ℝ)) * ENNReal.ofReal (c₁ * ρ ^ (1 / 4 : ℝ)) *
              ENNReal.ofReal (ρ ^ t) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hpow_e : ρ ^ e = ρ ^ (1 / 4 : ℝ) * ρ ^ (1 / 4 : ℝ) * ρ ^ t := by
              rw [← Real.rpow_add hρ_pos, ← Real.rpow_add hρ_pos]
              congr 1; dsimp [e]; ring
            dsimp [C₀]; rw [hpow_e]; ring
        _ ≤ (μ 0 (ball 0 ρ)) ^ (1 / 4 : ℝ) * (μ 1 (ball 0 ρ)) ^ (1 / 4 : ℝ) *
              (ν (ball 0 ρ)) ^ t :=
            mul_le_mul' (mul_le_mul' hμ0_lb hμ1_lb) hν_lb
    exact hwt.trans (le_tsum (fun j : ↥S ↦ mixedBallWeight μ ν q t (x j.1) (r j.1)) ⟨i, hiS⟩)
  have hdim_eq : mixedHausdorffDim μ ν q E = ((-1 / 2 : ℝ) : EReal) :=
    le_antisymm hdim_le hdim_ge
  refine ⟨hμ_prob, hν_prob, hν_ahl, hν_dbl, hcomp_μ, hcomp_ν, hsup_eq, hdens, hac,
    measurableSet_closedBall, hE_sub, hμE_pos, hq_nn, hq_sum, hdim_eq, ?_, ?_⟩
  · rw [hdim_eq, ← EReal.coe_zero, EReal.coe_le_coe_iff]; norm_num
  · rw [hdim_eq, hq_sum, EReal.coe_lt_coe_iff]; norm_num

end Prop33Counterexample


end Papers.arxiv_2103_05466
