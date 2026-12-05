module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dario Benedetto, Emanuele Caglioti, Stefano
   Rossi, "Mean-field limit for particle systems with topological interactions",
   arXiv:2110.08099 (v1, 2021-10-15), https://arxiv.org/abs/2110.08099. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2110_08099.AgentSingularNullity

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Section 3: Spherical-Shell and Velocity-Slab Volume Estimates
Near $\mathcal{S} \setminus \mathcal{S}_r^*$

This module proves quantitative Euclidean and phase-space Lebesgue volume bounds for metric
neighborhoods of the singular iso-rank locus $(\mathcal{S} \setminus \mathcal{S}_r^*) \cap
\overline{B}(0, R_{\max})$ (and of two-particle spatial collisions in dimension $d \ge 2$).
Combining a Householder-reflection slab estimate in velocity space with a spherical-shell estimate
in position space yields the fourth-order bound
$$\mathrm{volume}(W_n) \le C_{\mathrm{bad}} \left(\rho_n^2 + \frac{r_n^2}{\rho_n}\right),$$
which equals $O(n^{-4})$ at $r_n \asymp n^{-3}$, $\rho_n \asymp n^{-2}$, summable over $n^3$ time
slices with residual $O(n^{-1}) \to 0$.

## Main declarations

* `exists_badSetNeighborhood_volume_le`
* `exists_collisionNeighborhood_volume_le_of_two_le_dim`
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_08099

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev AgentPos (N d : ℕ) := Fin N → Space d
private abbrev AgentState (N d : ℕ) := AgentPos N d × AgentPos N d

section EuclideanShellAndSlab

private lemma pow_sub_pow_le_of_le_aux {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbR : b ≤ R)
    (d : ℕ) : b ^ d - a ^ d ≤ (d : ℝ) * R ^ (d - 1) * (b - a) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  have hR0 : 0 ≤ R := ha.trans (hab.trans hbR)
  have hgeom : b ^ d - a ^ d = (∑ k ∈ Finset.range d, b ^ k * a ^ (d - 1 - k)) * (b - a) := by
    induction d with
    | zero => simp
    | succ m ihm =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · rw [Finset.sum_range_succ]
        simp only [Nat.add_sub_cancel]
        have hstep : ∑ x ∈ Finset.range m, b ^ x * a ^ (m - x) =
            a * ∑ x ∈ Finset.range m, b ^ x * a ^ (m - 1 - x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxm : x < m := Finset.mem_range.mp hx
          have hexp : m - x = (m - 1 - x) + 1 := by omega
          rw [hexp, pow_succ]; ring
        rw [hstep, Nat.sub_self, pow_zero, mul_one]
        have hm_eq := ihm hm0
        calc b ^ (m + 1) - a ^ (m + 1)
            = b ^ m * (b - a) + a * (b ^ m - a ^ m) := by ring
          _ = b ^ m * (b - a) +
                a * ((∑ k ∈ Finset.range m, b ^ k * a ^ (m - 1 - k)) * (b - a)) := by rw [hm_eq]
          _ = (a * ∑ x ∈ Finset.range m, b ^ x * a ^ (m - 1 - x) + b ^ m) * (b - a) := by ring
  rw [hgeom]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hab)
  calc ∑ k ∈ Finset.range d, b ^ k * a ^ (d - 1 - k)
      ≤ ∑ k ∈ Finset.range d, R ^ k * R ^ (d - 1 - k) := by
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul
          (pow_le_pow_left₀ (ha.trans hab) hbR k)
          (pow_le_pow_left₀ ha (hab.trans hbR) _)
          (pow_nonneg ha _) (pow_nonneg hR0 _)
    _ = ∑ k ∈ Finset.range d, R ^ (d - 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← pow_add]
        congr 1
        have hkd : k < d := Finset.mem_range.mp hk
        omega
    _ = (d : ℝ) * R ^ (d - 1) := by simp

/-- Householder linear isometry sending any unit vector $e \in \mathbb{R}^d$ to the first standard
basis vector $e_0$. -/
private lemma exists_linearIsometryEquiv_map_unit {d : ℕ} [NeZero d] {e : Space d}
    (he : ‖e‖ = 1) :
    ∃ R : Space d ≃ₗᵢ[ℝ] Space d, R e = EuclideanSpace.single (0 : Fin d) 1 := by
  let e₀ : Space d := EuclideanSpace.single (0 : Fin d) 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  by_cases heq : e = e₀
  · exact ⟨LinearIsometryEquiv.refl ℝ (Space d), heq⟩
  · let w : Space d := e - e₀
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr heq
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let u : Space d := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
    have huu : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    let L : Space d →ₗ[ℝ] Space d :=
      { toFun := fun x ↦ x - (2 * inner ℝ u x) • u
        map_add' := fun x y ↦ by rw [inner_add_right, mul_add, add_smul]; abel
        map_smul' := fun r x ↦ by
          rw [inner_smul_right, RingHom.id_apply]
          ext m; simp [PiLp.smul_apply, smul_eq_mul]; ring }
    have hL_inv : Function.Involutive L := fun x ↦ by
      dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sub_right, inner_smul_right, huu, mul_one]
      have hc : 2 * (inner ℝ u x - 2 * inner ℝ u x) = -(2 * inner ℝ u x) := by ring
      rw [hc, neg_smul]; abel
    have hL_norm (x : Space d) : ‖L x‖ = ‖x‖ := by
      have hsq : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          conj_trivial, real_inner_comm x u, huu]
        ring
      have h1 : 0 ≤ ‖L x‖ := norm_nonneg _
      have h2 : 0 ≤ ‖x‖ := norm_nonneg _
      nlinarith
    let R : Space d ≃ₗᵢ[ℝ] Space d :=
      { toLinearEquiv := LinearEquiv.ofInvolutive L hL_inv
        norm_map' := hL_norm }
    refine ⟨R, ?_⟩
    change e - (2 * inner ℝ u e) • u = e₀
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 - inner ℝ e₀ e) := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [w]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm e e₀,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he, he₀]
      ring
    have hwe : inner ℝ w e = (1 / 2 : ℝ) * ‖w‖ ^ 2 := by
      dsimp only [w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, he, hw_sq]
      ring
    have hue : 2 * inner ℝ u e = ‖w‖ := by
      dsimp only [u]
      rw [inner_smul_left, conj_trivial, hwe]
      field_simp [hw_pos.ne']
    rw [hue]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
    dsimp only [w]; abel

/-- Volume of a slab $\{v \in \overline{B}(0, B) \mid |\langle v, e \rangle - c_0| \le \delta\}$ in
$\mathbb{R}^d$ ($d \ge 1$, $\|e\| = 1$) is at most $2 \delta (2 B)^{d - 1}$. -/
private lemma volume_slab_closedBall_le {d : ℕ} [NeZero d] {e : Space d} (he : ‖e‖ = 1)
    (c₀ : ℝ) {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) :
    volume {v : Space d | ‖v‖ ≤ B ∧ |inner ℝ v e - c₀| ≤ δ} ≤
      ENNReal.ofReal (2 * δ * (2 * B) ^ (d - 1)) := by
  classical
  let i₀ : Fin d := 0
  obtain ⟨R, hRe⟩ := exists_linearIsometryEquiv_map_unit he
  let Box : Set (Fin d → ℝ) :=
    Set.pi univ fun m : Fin d ↦ if m = i₀ then Icc (c₀ - δ) (c₀ + δ) else Icc (-B) B
  have hBox_meas : MeasurableSet Box :=
    MeasurableSet.univ_pi fun m ↦ by split_ifs <;> exact measurableSet_Icc
  let f : Space d → (Fin d → ℝ) := fun v ↦ WithLp.ofLp (R v)
  have hf_mp : MeasurePreserving f volume volume :=
    (PiLp.volume_preserving_ofLp (Fin d)).comp R.measurePreserving
  have hsub : {v : Space d | ‖v‖ ≤ B ∧ |inner ℝ v e - c₀| ≤ δ} ⊆ f ⁻¹' Box := by
    rintro v ⟨hvB, hve⟩ m -
    dsimp only [f]
    split_ifs with hm
    · subst hm
      have hin : inner ℝ v e = (WithLp.ofLp (R v)) i₀ := by
        rw [← R.inner_map_map v e, hRe, PiLp.inner_apply]
        simp [i₀]
      rw [hin] at hve
      obtain ⟨hl, hu⟩ := abs_le.mp hve
      exact ⟨by linarith, by linarith⟩
    · have hcoord : |(WithLp.ofLp (R v)) m| ≤ B := by
        calc |(WithLp.ofLp (R v)) m| = ‖(R v) m‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖R v‖ := PiLp.norm_apply_le (R v) m
          _ = ‖v‖ := R.norm_map v
          _ ≤ B := hvB
      exact abs_le.mp hcoord
  calc volume {v : Space d | ‖v‖ ≤ B ∧ |inner ℝ v e - c₀| ≤ δ}
      ≤ volume (f ⁻¹' Box) := measure_mono hsub
    _ = volume Box := hf_mp.measure_preimage hBox_meas.nullMeasurableSet
    _ = ∏ m : Fin d, volume (if m = i₀ then Icc (c₀ - δ) (c₀ + δ) else Icc (-B) B) :=
        volume_pi_pi _
    _ = ENNReal.ofReal (2 * δ * (2 * B) ^ (d - 1)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp only [↓reduceIte, Real.volume_Icc]
        have hcard : (Finset.univ.erase i₀).card = d - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        have hprod : ∏ x ∈ Finset.univ.erase i₀,
            volume (if x = i₀ then Icc (c₀ - δ) (c₀ + δ) else Icc (-B) B) =
            ENNReal.ofReal ((2 * B) ^ (d - 1)) := by
          have hcongr : ∀ x ∈ Finset.univ.erase i₀,
              volume (if x = i₀ then Icc (c₀ - δ) (c₀ + δ) else Icc (-B) B) =
              ENNReal.ofReal (2 * B) := by
            intro x hx
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hx),
              Real.volume_Icc]
            ring_nf
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const, hcard,
            ← ENNReal.ofReal_pow (by positivity)]
        rw [hprod, show c₀ + δ - (c₀ - δ) = 2 * δ by ring,
          ← ENNReal.ofReal_mul (by positivity)]

/-- Volume of a spherical shell $\{y \in \overline{B}(0, B) \mid |\mathrm{dist}(y, c) - R_0|
\le \delta\}$ in $\mathbb{R}^d$ ($d \ge 1$, $R_0 \le 3 B$) is bounded by $O(\delta)$. -/
private lemma volume_shell_closedBall_le {d : ℕ} [NeZero d] (c : Space d)
    {R₀ B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hR₀ : R₀ ≤ 3 * B) :
    volume {y : Space d | ‖y‖ ≤ B ∧ |dist y c - R₀| ≤ δ} ≤
      ENNReal.ofReal (2 * (d : ℝ) * (3 * B + δ) ^ (d - 1) *
        (volume : Measure (Space d)).real (Metric.closedBall 0 1) * δ) := by
  set S := {y : Space d | ‖y‖ ≤ B ∧ |dist y c - R₀| ≤ δ}
  rcases S.eq_empty_or_nonempty with hS_emp | ⟨y₀, hy₀⟩
  · simp [hS_emp]
  have hr₂_nn : 0 ≤ R₀ + δ := by
    have h1 := (abs_le.mp hy₀.2).2
    have h2 : 0 ≤ dist y₀ c := dist_nonneg
    linarith
  let r₁ : ℝ := max 0 (R₀ - δ)
  let r₂ : ℝ := R₀ + δ
  have hr₁_nn : 0 ≤ r₁ := le_max_left _ _
  have hr₁₂ : r₁ ≤ r₂ := max_le hr₂_nn (by linarith)
  have hsub : S ⊆ (Metric.closedBall c r₂ \ Metric.closedBall c r₁) ∪ Metric.sphere c r₁ := by
    rintro y ⟨_, hdy⟩
    obtain ⟨hl, hu⟩ := abs_le.mp hdy
    have hle₂ : dist y c ≤ r₂ := by dsimp only [r₂]; linarith
    have hge₁ : r₁ ≤ dist y c := max_le dist_nonneg (by linarith)
    rcases eq_or_lt_of_le hge₁ with heq | hlt
    · exact Or.inr (Metric.mem_sphere.mpr heq.symm)
    · exact Or.inl ⟨Metric.mem_closedBall.mpr hle₂, fun hm ↦ not_le_of_gt hlt hm⟩
  have hsph0 : volume (Metric.sphere c r₁) = 0 := Measure.addHaar_sphere volume c r₁
  have hvol_ball (r : ℝ) (hr : 0 ≤ r) :
      (volume : Measure (Space d)).real (Metric.closedBall c r) =
        (volume : Measure (Space d)).real (Metric.closedBall 0 1) * r ^ d := by
    rw [Measure.real_def, Measure.addHaar_closedBall' volume c hr, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr d), ← Measure.real_def, mul_comm]
  have hm1 : NullMeasurableSet (Metric.closedBall c r₁) (volume : Measure (Space d)) :=
    Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
  have hadd := measure_add_sdiff (μ := (volume : Measure (Space d))) hm1 (Metric.closedBall c r₂)
  rw [Set.union_eq_right.mpr (Metric.closedBall_subset_closedBall hr₁₂)] at hadd
  have hsdiff_fin : volume (Metric.closedBall c r₂ \ Metric.closedBall c r₁) ≠ ∞ :=
    ((isCompact_closedBall c r₂).measure_lt_top.trans_le' (measure_mono sdiff_subset)).ne
  have htr := congrArg ENNReal.toReal hadd.symm
  rw [ENNReal.toReal_add (isCompact_closedBall c r₁).measure_lt_top.ne hsdiff_fin] at htr
  have hsdiff_real :
      (volume : Measure (Space d)).real (Metric.closedBall c r₂ \ Metric.closedBall c r₁) =
        (volume : Measure (Space d)).real (Metric.closedBall 0 1) * (r₂ ^ d - r₁ ^ d) := by
    change (volume (Metric.closedBall c r₂ \ Metric.closedBall c r₁)).toReal = _
    have hc1 : (volume (Metric.closedBall c r₁)).toReal =
        (volume : Measure (Space d)).real (Metric.closedBall 0 1) * r₁ ^ d := hvol_ball r₁ hr₁_nn
    have hc2 : (volume (Metric.closedBall c r₂)).toReal =
        (volume : Measure (Space d)).real (Metric.closedBall 0 1) * r₂ ^ d := hvol_ball r₂ hr₂_nn
    linarith
  have hr₂_le : r₂ ≤ 3 * B + δ := by dsimp only [r₂]; linarith
  have hr₂₁_diff : r₂ - r₁ ≤ 2 * δ := by
    dsimp only [r₁, r₂]
    have hle : R₀ - δ ≤ max 0 (R₀ - δ) := le_max_right _ _
    linarith
  have hpow_diff : r₂ ^ d - r₁ ^ d ≤ 2 * (d : ℝ) * (3 * B + δ) ^ (d - 1) * δ := by
    calc r₂ ^ d - r₁ ^ d
        ≤ (d : ℝ) * (3 * B + δ) ^ (d - 1) * (r₂ - r₁) :=
          pow_sub_pow_le_of_le_aux hr₁_nn hr₁₂ hr₂_le d
      _ ≤ (d : ℝ) * (3 * B + δ) ^ (d - 1) * (2 * δ) :=
          mul_le_mul_of_nonneg_left hr₂₁_diff (by positivity)
      _ = 2 * (d : ℝ) * (3 * B + δ) ^ (d - 1) * δ := by ring
  calc volume S
      ≤ volume ((Metric.closedBall c r₂ \ Metric.closedBall c r₁) ∪ Metric.sphere c r₁) :=
        measure_mono hsub
    _ ≤ volume (Metric.closedBall c r₂ \ Metric.closedBall c r₁) + volume (Metric.sphere c r₁) :=
        measure_union_le _ _
    _ = ENNReal.ofReal ((volume : Measure (Space d)).real
          (Metric.closedBall c r₂ \ Metric.closedBall c r₁)) := by
        rw [hsph0, add_zero, Measure.real_def, ENNReal.ofReal_toReal hsdiff_fin]
    _ ≤ ENNReal.ofReal (2 * (d : ℝ) * (3 * B + δ) ^ (d - 1) *
          (volume : Measure (Space d)).real (Metric.closedBall 0 1) * δ) := by
        rw [hsdiff_real]
        refine ENNReal.ofReal_le_ofReal ?_
        have hv0 : 0 ≤ (volume : Measure (Space d)).real (Metric.closedBall 0 1) :=
          ENNReal.toReal_nonneg
        calc (volume : Measure (Space d)).real (Metric.closedBall 0 1) * (r₂ ^ d - r₁ ^ d)
            ≤ (volume : Measure (Space d)).real (Metric.closedBall 0 1) *
                (2 * (d : ℝ) * (3 * B + δ) ^ (d - 1) * δ) :=
              mul_le_mul_of_nonneg_left hpow_diff hv0
          _ = 2 * (d : ℝ) * (3 * B + δ) ^ (d - 1) *
                (volume : Measure (Space d)).real (Metric.closedBall 0 1) * δ := by ring

end EuclideanShellAndSlab

section ProductFiberTools

private lemma prod_measure_le_of_fiber_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    {s : Set (α × β)} (hs : MeasurableSet s) (K : Set α) {M : ℝ≥0∞}
    (hout : ∀ x, x ∉ K → Prod.mk x ⁻¹' s = ∅)
    (hfib : ∀ x ∈ K, ν (Prod.mk x ⁻¹' s) ≤ M) :
    (μ.prod ν) s ≤ M * μ K := by
  rw [Measure.prod_apply hs]
  calc (∫⁻ x, ν (Prod.mk x ⁻¹' s) ∂μ)
      ≤ ∫⁻ x, K.indicator (fun _ ↦ M) x ∂μ := lintegral_mono fun x ↦ by
        by_cases hx : x ∈ K
        · simp [hx, hfib x hx]
        · simp [hx, hout x hx]
    _ ≤ M * μ K := lintegral_indicator_const_le K M

private lemma prod_measure_le_of_snd_fiber_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {s : Set (α × β)} (hs : MeasurableSet s) (K : Set β) {M : ℝ≥0∞}
    (hout : ∀ y, y ∉ K → (fun x ↦ (x, y)) ⁻¹' s = ∅)
    (hfib : ∀ y ∈ K, μ ((fun x ↦ (x, y)) ⁻¹' s) ≤ M) :
    (μ.prod ν) s ≤ M * ν K := by
  rw [Measure.prod_apply_symm hs]
  calc (∫⁻ y, μ ((fun x ↦ (x, y)) ⁻¹' s) ∂ν)
      ≤ ∫⁻ y, K.indicator (fun _ ↦ M) y ∂ν := lintegral_mono fun y ↦ by
        by_cases hy : y ∈ K
        · simp [hy, hfib y hy]
        · simp [hy, hout y hy]
    _ ≤ M * ν K := lintegral_indicator_const_le K M

/-- Single-coordinate Fubini bound on `AgentPos N d = Fin N → Space d`. -/
private lemma volume_agentPos_single_fiber_le {N d : ℕ} (m₀ : Fin N) {B : ℝ} (hB : 0 ≤ B)
    {S : Set (AgentPos N d)} (hS : MeasurableSet S) {M : ℝ≥0∞}
    (hB_all : ∀ X ∈ S, ∀ m : Fin N, ‖X m‖ ≤ B)
    (hfib : ∀ X_rest : {m : Fin N // m ≠ m₀} → Space d,
      (∀ m, ‖X_rest m‖ ≤ B) →
      volume {x : Space d |
        ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Space d) (· = m₀)).symm
          (fun _ ↦ x, X_rest)) ∈ S} ≤ M) :
    volume S ≤ M *
      ENNReal.ofReal (((volume : Measure (Space d)).real (Metric.closedBall 0 1) * B ^ d) ^
        (N - 1)) := by
  classical
  let P : Fin N → Prop := (· = m₀)
  let e₁ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Space d) P
  have : Unique {m : Fin N // P m} :=
    { default := ⟨m₀, rfl⟩
      uniq := fun ⟨m, hm⟩ ↦ Subtype.ext hm }
  let e₂ := (MeasurableEquiv.funUnique {m : Fin N // P m} (Space d)).prodCongr
    (MeasurableEquiv.refl ({m : Fin N // ¬ P m} → Space d))
  let e := e₁.trans e₂
  have hms_eq (i1 i2 : Fintype {m : Fin N // P m}) :
      @MeasureSpace.pi {m : Fin N // P m} i1 (fun _ ↦ Space d) inferInstance =
        @MeasureSpace.pi {m : Fin N // P m} i2 (fun _ ↦ Space d) inferInstance := by
    congr; exact Subsingleton.elim i1 i2
  have he_mp : MeasurePreserving e volume volume := by
    have h1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ Space d) P
    have h2 := (volume_preserving_funUnique {m : Fin N // P m} (Space d)).prod
      (MeasurePreserving.id (volume : Measure ({m : Fin N // ¬ P m} → Space d)))
    rw [hms_eq Unique.fintype (Subtype.fintype P)] at h2
    exact h1.trans h2
  have he_symm_mp : MeasurePreserving e.symm volume volume := he_mp.symm
  let K_rest : Set ({m : Fin N // ¬ P m} → Space d) :=
    Set.pi univ fun _ ↦ Metric.closedBall (0 : Space d) B
  have hpre_meas : MeasurableSet (e.symm ⁻¹' S) := hS.preimage e.symm.measurable
  have hvol_eq : volume S = volume (e.symm ⁻¹' S) :=
    (he_symm_mp.measure_preimage hS.nullMeasurableSet).symm
  rw [hvol_eq]
  have he_symm_eq (x : Space d) (X_rest : {m : Fin N // ¬ P m} → Space d) :
      e.symm (x, X_rest) =
        (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Space d) (· = m₀)).symm
          (fun _ ↦ x, X_rest) := by
    change e₁.symm ((MeasurableEquiv.funUnique {m : Fin N // P m} (Space d)).symm x, X_rest) = _
    rfl
  have hle := prod_measure_le_of_snd_fiber_le
    (volume : Measure (Space d)) (volume : Measure ({m : Fin N // ¬ P m} → Space d))
    hpre_meas K_rest
    (fun X_rest hnot ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hnot fun m _ ↦ by
      have hm_le := hB_all (e.symm (x, X_rest)) hx m.1
      have happ : (e.symm (x, X_rest)) m.1 = X_rest m := by
        rw [he_symm_eq]
        simp only [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, Subtype.coe_eta,
          dite_eq_ite, ite_eq_right_iff]
        exact fun h ↦ absurd h m.2
      rw [happ] at hm_le
      simpa using hm_le)
    (fun X_rest hK ↦ by
      have hK' : ∀ m : {m : Fin N // m ≠ m₀}, ‖X_rest m‖ ≤ B := fun m ↦ by
        simpa using hK m (mem_univ m)
      refine (measure_mono fun x hx ↦ ?_).trans (hfib X_rest hK')
      change e.symm (x, X_rest) ∈ S at hx
      rwa [he_symm_eq] at hx)
  refine hle.trans ?_
  have hcard : Fintype.card {m : Fin N // ¬ P m} = N - 1 := by
    simp only [P, Fintype.card_subtype_compl, Fintype.card_fin]
    have h1 : Fintype.card {x : Fin N // x = m₀} = 1 := Fintype.card_unique
    rw [h1]
  have hball_vol : volume (Metric.closedBall (0 : Space d) B) =
      ENNReal.ofReal ((volume : Measure (Space d)).real (Metric.closedBall 0 1) * B ^ d) := by
    rw [Measure.addHaar_closedBall' volume (0 : Space d) hB, finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_toReal (isCompact_closedBall (0 : Space d) 1).measure_lt_top.ne,
      ← ENNReal.ofReal_mul (pow_nonneg hB d), mul_comm, ← Measure.real_def]
  have hkr_vol : volume K_rest =
      ENNReal.ofReal (((volume : Measure (Space d)).real (Metric.closedBall 0 1) * B ^ d) ^
        (N - 1)) := by
    rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, hcard, hball_vol,
      ← ENNReal.ofReal_pow (by positivity)]
  rw [hkr_vol]

/-- Two-coordinate Fubini bound on `AgentPos N d` for `i ≠ j` and `k ∉ {i, j}`. -/
private lemma volume_agentPos_double_ball_le {N d : ℕ} {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {B r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) :
    volume {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ dist (X i) (X k) ≤ r ∧ dist (X j) (X k) ≤ r} ≤
      ENNReal.ofReal ((((volume : Measure (Space d)).real (Metric.closedBall 0 1) * r ^ d) ^ 2) *
        (((volume : Measure (Space d)).real (Metric.closedBall 0 1) * B ^ d) ^ (N - 2))) := by
  classical
  let P : Fin N → Prop := fun m ↦ m = i ∨ m = j
  let S : Set (AgentPos N d) :=
    {X | (∀ m, ‖X m‖ ≤ B) ∧ dist (X i) (X k) ≤ r ∧ dist (X j) (X k) ≤ r}
  have hS_closed : IsClosed S := by
    have hc (m : Fin N) : Continuous (fun X : AgentPos N d ↦ X m) := continuous_apply m
    have heq : S = (⋂ m : Fin N, {X : AgentPos N d | ‖X m‖ ≤ B}) ∩
        ({X : AgentPos N d | dist (X i) (X k) ≤ r} ∩
          {X : AgentPos N d | dist (X j) (X k) ≤ r}) := by
      ext X; simp [S]
    rw [heq]
    exact (isClosed_iInter fun m ↦ isClosed_le (hc m).norm continuous_const).inter
      ((isClosed_le ((hc i).dist (hc k)) continuous_const).inter
        (isClosed_le ((hc j).dist (hc k)) continuous_const))
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Space d) P
  have he_symm_mp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N ↦ Space d) P).symm
  rw [← he_symm_mp.measure_preimage hS_closed.measurableSet.nullMeasurableSet]
  let K_rest : Set ({m : Fin N // ¬ P m} → Space d) :=
    Set.pi univ fun _ ↦ Metric.closedBall (0 : Space d) B
  let M_fib : ℝ≥0∞ :=
    ENNReal.ofReal (((volume : Measure (Space d)).real (Metric.closedBall 0 1) * r ^ d) ^ 2)
  have hk_notP : ¬ P k := by dsimp only [P]; push Not; exact ⟨hik.symm, hjk.symm⟩
  have hcard_P : Fintype.card {m : Fin N // P m} = 2 := by
    have hset : (Finset.univ.filter P) = {i, j} := by
      ext m; simp [P]
    rw [Fintype.card_of_subtype (Finset.univ.filter P) (fun _ ↦ Finset.mem_filter_univ _),
      hset, Finset.card_pair hij]
  have hle := prod_measure_le_of_snd_fiber_le
    (volume : Measure ({m : Fin N // P m} → Space d))
    (volume : Measure ({m : Fin N // ¬ P m} → Space d))
    (hS_closed.measurableSet.preimage e.symm.measurable) K_rest
    (fun X_rest hnot ↦ Set.eq_empty_iff_forall_notMem.mpr fun X_ij hx ↦ hnot fun m _ ↦ by
      have hm_le := hx.1 m.1
      have happ : (e.symm (X_ij, X_rest)) m.1 = X_rest m := by
        simp [e, P, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, m.2]
      rw [happ] at hm_le
      simpa using hm_le)
    (fun X_rest _ ↦ by
      let c_k : Space d := X_rest ⟨k, hk_notP⟩
      have hsub_ij : (fun X_ij ↦ (X_ij, X_rest)) ⁻¹' (e.symm ⁻¹' S) ⊆
          Set.pi univ fun _ : {m : Fin N // P m} ↦ Metric.closedBall c_k r := by
        rintro X_ij hx ⟨m, hmP⟩ -
        have hck : (e.symm (X_ij, X_rest)) k = c_k := by
          simp [e, c_k, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd, hk_notP]
        rcases hmP with rfl | rfl
        · have hi_eq : (e.symm (X_ij, X_rest)) m = X_ij ⟨m, Or.inl rfl⟩ := by
            simp [e, P, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
          have hd := hx.2.1
          rw [hi_eq, hck] at hd
          exact Metric.mem_closedBall.mpr hd
        · have hj_eq : (e.symm (X_ij, X_rest)) m = X_ij ⟨m, Or.inr rfl⟩ := by
            simp [e, P, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
          have hd := hx.2.2
          rw [hj_eq, hck] at hd
          exact Metric.mem_closedBall.mpr hd
      have hball_r : volume (Metric.closedBall c_k r) =
          ENNReal.ofReal ((volume : Measure (Space d)).real (Metric.closedBall 0 1) * r ^ d) := by
        rw [Measure.addHaar_closedBall' volume c_k hr, finrank_euclideanSpace_fin,
          ← ENNReal.ofReal_toReal (isCompact_closedBall (0 : Space d) 1).measure_lt_top.ne,
          ← ENNReal.ofReal_mul (pow_nonneg hr d), mul_comm, ← Measure.real_def]
      calc volume ((fun X_ij ↦ (X_ij, X_rest)) ⁻¹' (e.symm ⁻¹' S))
          ≤ volume (Set.pi univ fun _ : {m : Fin N // P m} ↦ Metric.closedBall c_k r) :=
            measure_mono hsub_ij
        _ = M_fib := by
            rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, hcard_P, hball_r,
              ← ENNReal.ofReal_pow (by positivity)])
  have hcard_notP : Fintype.card {m : Fin N // ¬ P m} = N - 2 := by
    simp only [Fintype.card_subtype_compl, Fintype.card_fin, hcard_P]
  have hball_B : volume (Metric.closedBall (0 : Space d) B) =
      ENNReal.ofReal ((volume : Measure (Space d)).real (Metric.closedBall 0 1) * B ^ d) := by
    rw [Measure.addHaar_closedBall' volume (0 : Space d) hB, finrank_euclideanSpace_fin,
      ← ENNReal.ofReal_toReal (isCompact_closedBall (0 : Space d) 1).measure_lt_top.ne,
      ← ENNReal.ofReal_mul (pow_nonneg hB d), mul_comm, ← Measure.real_def]
  have hrest_vol : volume K_rest =
      ENNReal.ofReal (((volume : Measure (Space d)).real (Metric.closedBall 0 1) * B ^ d) ^
        (N - 2)) := by
    rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, hcard_notP, hball_B,
      ← ENNReal.ofReal_pow (by positivity)]
  calc volume (e.symm ⁻¹' S) ≤ M_fib * volume K_rest := hle
    _ = ENNReal.ofReal ((((volume : Measure (Space d)).real (Metric.closedBall 0 1) * r ^ d) ^ 2) *
          (((volume : Measure (Space d)).real (Metric.closedBall 0 1) * B ^ d) ^ (N - 2))) := by
        rw [hrest_vol, ← ENNReal.ofReal_mul (by positivity)]

end ProductFiberTools

section BadSetNeighborhoodBounds

private lemma norm_unit_sub_unit_le {d : ℕ} {u v : Space d} {ρ r : ℝ}
    (hρ : 0 < ρ) (hu : ρ / 2 ≤ ‖u‖) (hv : ρ ≤ ‖v‖) (huv : ‖u - v‖ ≤ 2 * r) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 8 * (r / ρ) := by
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (half_pos hρ) hu
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hρ hv
  have hdecomp : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v =
      ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]; abel
  have hinv_diff : |‖u‖⁻¹ - ‖v‖⁻¹| * ‖v‖ ≤ ‖u‖⁻¹ * ‖u - v‖ := by
    have heq : (‖u‖⁻¹ - ‖v‖⁻¹) * ‖v‖ = ‖u‖⁻¹ * (‖v‖ - ‖u‖) := by
      field_simp [hu_pos.ne', hv_pos.ne']
    calc |‖u‖⁻¹ - ‖v‖⁻¹| * ‖v‖ = |(‖u‖⁻¹ - ‖v‖⁻¹) * ‖v‖| := by
          rw [abs_mul, abs_of_pos hv_pos]
      _ = ‖u‖⁻¹ * |‖v‖ - ‖u‖| := by
          rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hu_pos)]
      _ ≤ ‖u‖⁻¹ * ‖u - v‖ :=
          mul_le_mul_of_nonneg_left
            ((abs_norm_sub_norm_le v u).trans_eq (norm_sub_rev v u))
            (inv_nonneg.mpr hu_pos.le)
  have hu_inv_le : ‖u‖⁻¹ ≤ 2 / ρ := by
    rw [le_div_iff₀ hρ, inv_mul_le_iff₀ hu_pos]
    linarith
  calc ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖
      ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ :=
        hdecomp ▸ norm_add_le _ _
    _ = ‖u‖⁻¹ * ‖u - v‖ + |‖u‖⁻¹ - ‖v‖⁻¹| * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), Real.norm_eq_abs]
    _ ≤ 2 * (‖u‖⁻¹ * ‖u - v‖) := by linarith
    _ ≤ 2 * ((2 / ρ) * (2 * r)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hu_inv_le huv (norm_nonneg _) (by positivity)) zero_le_two
    _ = 8 * (r / ρ) := by ring

/-- **Fourth-order neighborhood volume estimate around $(\mathcal{S} \setminus \mathcal{S}_r^*)
\cap \overline{B}(0, R_{\max})$**:
for every $N \ge 1$, $d \ge 1$, and $R_{\max} \ge 1$, there exists a constant
$C_{\mathrm{bad}} \ge 0$ such that for all $0 < r_n$ and $4 r_n \le \rho_n \le 1$, there is a
measurable superset $W_n$ of the $r_n$-neighborhood of $(\mathcal{S} \setminus \mathcal{S}_r^*)
\cap \overline{B}(0, R_{\max})$ satisfying
$\mathrm{volume}(W_n) \le C_{\mathrm{bad}} (\rho_n^2 + r_n^2 / \rho_n)$. -/
theorem exists_badSetNeighborhood_volume_le {N d : ℕ} [NeZero d]
    {R_max : ℝ} (hR : 1 ≤ R_max) :
    ∃ C_bad : ℝ, 0 ≤ C_bad ∧
      ∀ {r_n ρ_n : ℝ}, 0 < r_n → 4 * r_n ≤ ρ_n → ρ_n ≤ 1 →
        ∃ W_n : Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))),
          MeasurableSet W_n ∧
          (∀ w zStar : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)),
            ‖zStar‖ ≤ R_max → dist w zStar ≤ r_n →
            isIsoRankState zStar.1 zStar.2 → ¬ isIsoRankRegularStateExt zStar.1 zStar.2 →
            w ∈ W_n) ∧
          volume W_n ≤ ENNReal.ofReal (C_bad * (ρ_n ^ 2 + r_n ^ 2 / ρ_n)) := by
  classical
  have hd_pos : 1 ≤ d := NeZero.one_le
  have hR_pos : 0 < R_max := by linarith
  set B : ℝ := R_max + 1
  have hB_pos : 0 < B := by positivity
  set v₁ : ℝ := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hv₁_nn : 0 ≤ v₁ := ENNReal.toReal_nonneg
  set C_vel : ℝ := 4 + 32 * R_max
  have hCvel_nn : 0 ≤ C_vel := by positivity
  set C₁_piece : ℝ := (v₁ * 3 ^ d) ^ 2 * (v₁ * B ^ d) ^ (N - 2) * (v₁ * B ^ d) ^ N
  set C₂_V : ℝ := 2 * C_vel * (2 * B) ^ (d - 1) * (v₁ * B ^ d) ^ (N - 1)
  set C₂_X : ℝ := 8 * (d : ℝ) * (3 * B + 1) ^ (d - 1) * v₁ * (v₁ * B ^ d) ^ (N - 1)
  set C_bad : ℝ := (N ^ 3 : ℝ) * (C₁_piece + C₂_V * C₂_X)
  refine ⟨C_bad, by positivity, fun {r_n ρ_n} hr_pos h4r hρ1 ↦ ?_⟩
  have hρ_pos : 0 < ρ_n := by linarith
  have hr_le_ρ : r_n ≤ ρ_n := by linarith
  have hr_le1 : r_n ≤ 1 := hr_le_ρ.trans hρ1
  let T₁ (i j k : Fin N) : Set (AgentState N d) :=
    {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ dist (X i) (X k) ≤ 3 * ρ_n ∧
      dist (X j) (X k) ≤ 3 * ρ_n} ×ˢ
      (Set.pi univ fun _ : Fin N ↦ Metric.closedBall (0 : Space d) B)
  let K_X (i j k : Fin N) : Set (AgentPos N d) :=
    {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ ρ_n / 2 ≤ dist (X i) (X k) ∧
      ρ_n / 2 ≤ dist (X j) (X k) ∧ |dist (X j) (X k) - dist (X i) (X k)| ≤ 4 * r_n}
  let velGap (i j k : Fin N) (w : AgentState N d) : ℝ :=
    inner ℝ (w.2 i - w.2 k) ((dist (w.1 i) (w.1 k))⁻¹ • (w.1 i - w.1 k)) -
      inner ℝ (w.2 j - w.2 k) ((dist (w.1 j) (w.1 k))⁻¹ • (w.1 j - w.1 k))
  let T₂ (i j k : Fin N) : Set (AgentState N d) :=
    {w : AgentState N d | w.1 ∈ K_X i j k ∧ (∀ m, ‖w.2 m‖ ≤ B) ∧
      |velGap i j k w| ≤ C_vel * (r_n / ρ_n)}
  let Triples : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2
  let W_n : Set (AgentState N d) :=
    ⋃ p ∈ Triples, (T₁ p.1 p.2.1 p.2.2 ∪ T₂ p.1 p.2.1 p.2.2)
  have hT₁_closed (i j k : Fin N) : IsClosed (T₁ i j k) := by
    have hc (m : Fin N) : Continuous (fun X : AgentPos N d ↦ X m) := continuous_apply m
    have hX_cl : IsClosed {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ dist (X i) (X k) ≤ 3 * ρ_n ∧
        dist (X j) (X k) ≤ 3 * ρ_n} := by
      have heq : {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ dist (X i) (X k) ≤ 3 * ρ_n ∧
          dist (X j) (X k) ≤ 3 * ρ_n} =
          (⋂ m : Fin N, {X : AgentPos N d | ‖X m‖ ≤ B}) ∩
            ({X : AgentPos N d | dist (X i) (X k) ≤ 3 * ρ_n} ∩
              {X : AgentPos N d | dist (X j) (X k) ≤ 3 * ρ_n}) := by
        ext X; simp
      rw [heq]
      exact (isClosed_iInter fun m ↦ isClosed_le (hc m).norm continuous_const).inter
        ((isClosed_le ((hc i).dist (hc k)) continuous_const).inter
          (isClosed_le ((hc j).dist (hc k)) continuous_const))
    have hV_cl : IsClosed (Set.pi univ fun _ : Fin N ↦ Metric.closedBall (0 : Space d) B) :=
      isClosed_set_pi fun _ _ ↦ Metric.isClosed_closedBall
    exact hX_cl.prod hV_cl
  have hKX_closed (i j k : Fin N) : IsClosed (K_X i j k) := by
    have hc (m : Fin N) : Continuous (fun X : AgentPos N d ↦ X m) := continuous_apply m
    have heq : K_X i j k = (⋂ m : Fin N, {X : AgentPos N d | ‖X m‖ ≤ B}) ∩
        ({X : AgentPos N d | ρ_n / 2 ≤ dist (X i) (X k)} ∩
          ({X : AgentPos N d | ρ_n / 2 ≤ dist (X j) (X k)} ∩
            {X : AgentPos N d | |dist (X j) (X k) - dist (X i) (X k)| ≤ 4 * r_n})) := by
      ext X; simp [K_X]
    rw [heq]
    exact (isClosed_iInter fun m ↦ isClosed_le (hc m).norm continuous_const).inter
      ((isClosed_le continuous_const ((hc i).dist (hc k))).inter
        ((isClosed_le continuous_const ((hc j).dist (hc k))).inter
          (isClosed_le (((hc j).dist (hc k)).sub ((hc i).dist (hc k))).abs continuous_const)))
  have hT₂_closed (i j k : Fin N) : IsClosed (T₂ i j k) := by
    let S_base : Set (AgentState N d) :=
      {w | w.1 ∈ K_X i j k ∧ ∀ m, ‖w.2 m‖ ≤ B}
    have hSb_closed : IsClosed S_base := by
      have hv (m : Fin N) : Continuous (fun w : AgentState N d ↦ w.2 m) :=
        (continuous_apply m).comp continuous_snd
      have heq : S_base = (Prod.fst ⁻¹' K_X i j k) ∩
          (⋂ m : Fin N, {w : AgentState N d | ‖w.2 m‖ ≤ B}) := by
        ext w; simp [S_base]
      rw [heq]
      exact ((hKX_closed i j k).preimage continuous_fst).inter
        (isClosed_iInter fun m ↦ isClosed_le (hv m).norm continuous_const)
    let vg_reg (w : AgentState N d) : ℝ :=
      |inner ℝ (w.2 i - w.2 k) ((max (ρ_n / 4) (dist (w.1 i) (w.1 k)))⁻¹ • (w.1 i - w.1 k)) -
        inner ℝ (w.2 j - w.2 k) ((max (ρ_n / 4) (dist (w.1 j) (w.1 k)))⁻¹ • (w.1 j - w.1 k))|
    have hvg_cont : Continuous vg_reg := by
      have hp (m : Fin N) : Continuous (fun w : AgentState N d ↦ w.1 m) :=
        (continuous_apply m).comp continuous_fst
      have hv (m : Fin N) : Continuous (fun w : AgentState N d ↦ w.2 m) :=
        (continuous_apply m).comp continuous_snd
      have hd_inv (m : Fin N) :
          Continuous (fun w : AgentState N d ↦ (max (ρ_n / 4) (dist (w.1 m) (w.1 k)))⁻¹) :=
        (continuous_const.max ((hp m).dist (hp k))).inv₀ fun w ↦
          (lt_of_lt_of_le (by positivity) (le_max_left _ _)).ne'
      exact (((hv i).sub (hv k)).inner ((hd_inv i).smul ((hp i).sub (hp k))) |>.sub
        (((hv j).sub (hv k)).inner ((hd_inv j).smul ((hp j).sub (hp k))))).abs
    have heq : T₂ i j k = S_base ∩ {w | vg_reg w ≤ C_vel * (r_n / ρ_n)} := by
      ext w
      refine ⟨fun ⟨hwK, hwB, hvg⟩ ↦ ⟨⟨hwK, hwB⟩, ?_⟩, fun ⟨⟨hwK, hwB⟩, hvg⟩ ↦ ⟨hwK, hwB, ?_⟩⟩
      · have h1 : max (ρ_n / 4) (dist (w.1 i) (w.1 k)) = dist (w.1 i) (w.1 k) :=
          max_eq_right (by linarith [hwK.2.1])
        have h2 : max (ρ_n / 4) (dist (w.1 j) (w.1 k)) = dist (w.1 j) (w.1 k) :=
          max_eq_right (by linarith [hwK.2.2.1])
        simpa only [vg_reg, velGap, Set.mem_ofPred_eq, h1, h2] using hvg
      · have h1 : max (ρ_n / 4) (dist (w.1 i) (w.1 k)) = dist (w.1 i) (w.1 k) :=
          max_eq_right (by linarith [hwK.2.1])
        have h2 : max (ρ_n / 4) (dist (w.1 j) (w.1 k)) = dist (w.1 j) (w.1 k) :=
          max_eq_right (by linarith [hwK.2.2.1])
        simpa only [vg_reg, velGap, Set.mem_ofPred_eq, h1, h2] using hvg
    rw [heq]
    exact hSb_closed.inter (isClosed_le hvg_cont continuous_const)
  have hW_meas : MeasurableSet W_n :=
    Finset.measurableSet_biUnion Triples fun p _ ↦
      ((hT₁_closed p.1 p.2.1 p.2.2).union (hT₂_closed p.1 p.2.1 p.2.2)).measurableSet
  refine ⟨W_n, hW_meas, ?_, ?_⟩
  · -- Containment: every `w` at distance `≤ r_n` from `zStar ∈ (𝒮 \ 𝒮_r^*) ∩ closedBall 0 R_max`
    intro w zStar hz_norm hw_dist hiso hnot_ext
    rw [isIsoRankRegularStateExt_iff, not_and] at hnot_ext
    have hbad := hnot_ext hiso
    push Not at hbad
    obtain ⟨i, j, k, hij, hik, hjk, hd_eq, hfail⟩ := hbad
    have hw_B (m : Fin N) : ‖w.1 m‖ ≤ B ∧ ‖w.2 m‖ ≤ B := by
      have hw_norm : ‖w‖ ≤ R_max + r_n := by
        calc ‖w‖ ≤ ‖zStar‖ + ‖w - zStar‖ := norm_le_insert' w zStar
          _ ≤ R_max + r_n := add_le_add hz_norm (dist_eq_norm w zStar ▸ hw_dist)
      have hw_normB : ‖w‖ ≤ B :=
        hw_norm.trans (by dsimp [B]; linarith)
      exact ⟨(norm_le_pi_norm w.1 m).trans ((le_max_left _ _).trans hw_normB),
        (norm_le_pi_norm w.2 m).trans ((le_max_right _ _).trans hw_normB)⟩
    have hd_pos_m (m : Fin N) : dist (w.1 m) (zStar.1 m) ≤ r_n :=
      (dist_eq_norm _ _).trans_le ((norm_le_pi_norm (w.1 - zStar.1) m).trans
        ((le_max_left _ _).trans (dist_eq_norm w zStar ▸ hw_dist)))
    have hd_vel_m (m : Fin N) : ‖w.2 m - zStar.2 m‖ ≤ r_n :=
      (norm_le_pi_norm (w.2 - zStar.2) m).trans
        ((le_max_right _ _).trans (dist_eq_norm w zStar ▸ hw_dist))
    have hd_ik_diff : |dist (w.1 i) (w.1 k) - dist (zStar.1 i) (zStar.1 k)| ≤ 2 * r_n := by
      have h1 := hd_pos_m i; have h2 := hd_pos_m k
      have h3 := dist_triangle4 (w.1 i) (zStar.1 i) (zStar.1 k) (w.1 k)
      have h4 := dist_triangle4 (zStar.1 i) (w.1 i) (w.1 k) (zStar.1 k)
      rw [dist_comm (zStar.1 k) (w.1 k)] at h3
      rw [dist_comm (zStar.1 i) (w.1 i)] at h4
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hd_jk_diff : |dist (w.1 j) (w.1 k) - dist (zStar.1 j) (zStar.1 k)| ≤ 2 * r_n := by
      have h1 := hd_pos_m j; have h2 := hd_pos_m k
      have h3 := dist_triangle4 (w.1 j) (zStar.1 j) (zStar.1 k) (w.1 k)
      have h4 := dist_triangle4 (zStar.1 j) (w.1 j) (w.1 k) (zStar.1 k)
      rw [dist_comm (zStar.1 k) (w.1 k)] at h3
      rw [dist_comm (zStar.1 j) (w.1 j)] at h4
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j, k), hij, hik, hjk⟩) ?_
    rcases le_or_gt (dist (zStar.1 i) (zStar.1 k)) ρ_n with hsmall | hlarge
    · left
      refine ⟨⟨fun m ↦ (hw_B m).1, ?_, ?_⟩,
        fun m _ ↦ Metric.mem_closedBall.mpr (by simpa using (hw_B m).2)⟩
      · linarith [(abs_le.mp hd_ik_diff).2]
      · rw [hd_eq] at hsmall; linarith [(abs_le.mp hd_jk_diff).2]
    · right
      have hxik_ne : zStar.1 i ≠ zStar.1 k := dist_ne_zero.mp (hρ_pos.trans hlarge).ne'
      have hxjk_ne : zStar.1 j ≠ zStar.1 k :=
        dist_ne_zero.mp (hρ_pos.trans (hd_eq ▸ hlarge)).ne'
      have hvg_z : velGap i j k zStar = 0 := sub_eq_zero.mpr (hfail hxik_ne hxjk_ne)
      have hwik_ge : ρ_n / 2 ≤ dist (w.1 i) (w.1 k) := by
        linarith [(abs_le.mp hd_ik_diff).1]
      have hwjk_ge : ρ_n / 2 ≤ dist (w.1 j) (w.1 k) := by
        have hlarge' : ρ_n < dist (zStar.1 j) (zStar.1 k) := hd_eq ▸ hlarge
        linarith [(abs_le.mp hd_jk_diff).1]
      have hshell_ij : |dist (w.1 j) (w.1 k) - dist (w.1 i) (w.1 k)| ≤ 4 * r_n := by
        obtain ⟨l1, u1⟩ := abs_le.mp hd_ik_diff
        obtain ⟨l2, u2⟩ := abs_le.mp hd_jk_diff
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      refine ⟨⟨fun m ↦ (hw_B m).1, hwik_ge, hwjk_ge, hshell_ij⟩, fun m ↦ (hw_B m).2, ?_⟩
      -- Bound `|velGap i j k w - velGap i j k zStar|`
      have hterm (a : Fin N) (hwa : ρ_n / 2 ≤ dist (w.1 a) (w.1 k))
          (hza : ρ_n ≤ dist (zStar.1 a) (zStar.1 k)) :
          |inner ℝ (w.2 a - w.2 k) ((dist (w.1 a) (w.1 k))⁻¹ • (w.1 a - w.1 k)) -
            inner ℝ (zStar.2 a - zStar.2 k)
              ((dist (zStar.1 a) (zStar.1 k))⁻¹ • (zStar.1 a - zStar.1 k))| ≤
            (2 + 16 * R_max) * (r_n / ρ_n) := by
        let n_w : Space d := ‖w.1 a - w.1 k‖⁻¹ • (w.1 a - w.1 k)
        let n_z : Space d := ‖zStar.1 a - zStar.1 k‖⁻¹ • (zStar.1 a - zStar.1 k)
        have hnw_norm : ‖n_w‖ = 1 := by
          have hp : 0 < ‖w.1 a - w.1 k‖ :=
            lt_of_lt_of_le (half_pos hρ_pos) (dist_eq_norm (w.1 a) (w.1 k) ▸ hwa)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']
        have hpos_diff : ‖(w.1 a - w.1 k) - (zStar.1 a - zStar.1 k)‖ ≤ 2 * r_n := by
          calc ‖(w.1 a - w.1 k) - (zStar.1 a - zStar.1 k)‖
              = ‖(w.1 a - zStar.1 a) - (w.1 k - zStar.1 k)‖ := by congr 1; abel
            _ ≤ ‖w.1 a - zStar.1 a‖ + ‖w.1 k - zStar.1 k‖ := norm_sub_le _ _
            _ ≤ 2 * r_n := by
                linarith [dist_eq_norm (w.1 a) (zStar.1 a) ▸ hd_pos_m a,
                  dist_eq_norm (w.1 k) (zStar.1 k) ▸ hd_pos_m k]
        have hn_diff : ‖n_w - n_z‖ ≤ 8 * (r_n / ρ_n) :=
          norm_unit_sub_unit_le hρ_pos (dist_eq_norm (w.1 a) (w.1 k) ▸ hwa)
            (dist_eq_norm (zStar.1 a) (zStar.1 k) ▸ hza) hpos_diff
        have hv_diff : ‖(w.2 a - w.2 k) - (zStar.2 a - zStar.2 k)‖ ≤ 2 * r_n := by
          calc ‖(w.2 a - w.2 k) - (zStar.2 a - zStar.2 k)‖
              = ‖(w.2 a - zStar.2 a) - (w.2 k - zStar.2 k)‖ := by congr 1; abel
            _ ≤ ‖w.2 a - zStar.2 a‖ + ‖w.2 k - zStar.2 k‖ := norm_sub_le _ _
            _ ≤ 2 * r_n := by linarith [hd_vel_m a, hd_vel_m k]
        have hvz_norm : ‖zStar.2 a - zStar.2 k‖ ≤ 2 * R_max := by
          calc ‖zStar.2 a - zStar.2 k‖ ≤ ‖zStar.2 a‖ + ‖zStar.2 k‖ := norm_sub_le _ _
            _ ≤ 2 * R_max := by
                have ha := (norm_le_pi_norm zStar.2 a).trans ((le_max_right _ _).trans hz_norm)
                have hk := (norm_le_pi_norm zStar.2 k).trans ((le_max_right _ _).trans hz_norm)
                linarith
        have hsplit_in :
            inner ℝ (w.2 a - w.2 k) n_w - inner ℝ (zStar.2 a - zStar.2 k) n_z =
              inner ℝ ((w.2 a - w.2 k) - (zStar.2 a - zStar.2 k)) n_w +
                inner ℝ (zStar.2 a - zStar.2 k) (n_w - n_z) := by
          simp only [inner_sub_left, inner_sub_right]; ring
        have hr_le_div : r_n ≤ r_n / ρ_n := by
          rw [le_div_iff₀ hρ_pos]
          exact mul_le_of_le_one_right hr_pos.le hρ1
        simp only [dist_eq_norm]
        change |inner ℝ (w.2 a - w.2 k) n_w - inner ℝ (zStar.2 a - zStar.2 k) n_z| ≤ _
        rw [hsplit_in]
        calc |inner ℝ ((w.2 a - w.2 k) - (zStar.2 a - zStar.2 k)) n_w +
              inner ℝ (zStar.2 a - zStar.2 k) (n_w - n_z)|
            ≤ |inner ℝ ((w.2 a - w.2 k) - (zStar.2 a - zStar.2 k)) n_w| +
                |inner ℝ (zStar.2 a - zStar.2 k) (n_w - n_z)| := abs_add_le _ _
          _ ≤ ‖(w.2 a - w.2 k) - (zStar.2 a - zStar.2 k)‖ * ‖n_w‖ +
                ‖zStar.2 a - zStar.2 k‖ * ‖n_w - n_z‖ :=
              add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          _ ≤ 2 * r_n * 1 + (2 * R_max) * (8 * (r_n / ρ_n)) := by
              rw [hnw_norm]
              exact add_le_add (by linarith)
                (mul_le_mul hvz_norm hn_diff (norm_nonneg _) (by positivity))
          _ ≤ 2 * (r_n / ρ_n) + 16 * R_max * (r_n / ρ_n) := by linarith
          _ = (2 + 16 * R_max) * (r_n / ρ_n) := by ring
      have hti := hterm i hwik_ge hlarge.le
      have htj := hterm j hwjk_ge (hd_eq ▸ hlarge.le)
      calc |velGap i j k w| = |velGap i j k w - velGap i j k zStar| := by rw [hvg_z, sub_zero]
        _ ≤ |inner ℝ (w.2 i - w.2 k) ((dist (w.1 i) (w.1 k))⁻¹ • (w.1 i - w.1 k)) -
              inner ℝ (zStar.2 i - zStar.2 k)
                ((dist (zStar.1 i) (zStar.1 k))⁻¹ • (zStar.1 i - zStar.1 k))| +
            |inner ℝ (w.2 j - w.2 k) ((dist (w.1 j) (w.1 k))⁻¹ • (w.1 j - w.1 k)) -
              inner ℝ (zStar.2 j - zStar.2 k)
                ((dist (zStar.1 j) (zStar.1 k))⁻¹ • (zStar.1 j - zStar.1 k))| := by
            dsimp only [velGap]
            rw [show (inner ℝ (w.2 i - w.2 k) ((dist (w.1 i) (w.1 k))⁻¹ • (w.1 i - w.1 k)) -
                  inner ℝ (w.2 j - w.2 k) ((dist (w.1 j) (w.1 k))⁻¹ • (w.1 j - w.1 k))) -
                (inner ℝ (zStar.2 i - zStar.2 k)
                    ((dist (zStar.1 i) (zStar.1 k))⁻¹ • (zStar.1 i - zStar.1 k)) -
                  inner ℝ (zStar.2 j - zStar.2 k)
                    ((dist (zStar.1 j) (zStar.1 k))⁻¹ • (zStar.1 j - zStar.1 k))) =
              (inner ℝ (w.2 i - w.2 k) ((dist (w.1 i) (w.1 k))⁻¹ • (w.1 i - w.1 k)) -
                inner ℝ (zStar.2 i - zStar.2 k)
                  ((dist (zStar.1 i) (zStar.1 k))⁻¹ • (zStar.1 i - zStar.1 k))) -
              (inner ℝ (w.2 j - w.2 k) ((dist (w.1 j) (w.1 k))⁻¹ • (w.1 j - w.1 k)) -
                inner ℝ (zStar.2 j - zStar.2 k)
                  ((dist (zStar.1 j) (zStar.1 k))⁻¹ • (zStar.1 j - zStar.1 k))) by ring]
            exact abs_sub _ _
        _ ≤ C_vel * (r_n / ρ_n) := by dsimp only [C_vel]; linarith
  · -- Volume bound on `W_n`
    have hpiece_vol : ∀ p ∈ Triples,
        volume (T₁ p.1 p.2.1 p.2.2 ∪ T₂ p.1 p.2.1 p.2.2) ≤
          ENNReal.ofReal ((C₁_piece + C₂_V * C₂_X) * (ρ_n ^ 2 + r_n ^ 2 / ρ_n)) := by
      intro p hp
      obtain ⟨hij, hik, hjk⟩ := (Finset.mem_filter.mp hp).2
      -- 1. Volume of `T₁`
      have hvol_T₁ : volume (T₁ p.1 p.2.1 p.2.2) ≤ ENNReal.ofReal (C₁_piece * ρ_n ^ 2) := by
        dsimp only [T₁]
        change (volume.prod volume) (_ ×ˢ _) ≤ _
        rw [Measure.prod_prod]
        have hV_vol : volume (Set.pi univ fun _ : Fin N ↦ Metric.closedBall (0 : Space d) B) =
            ENNReal.ofReal ((v₁ * B ^ d) ^ N) := by
          have hb : volume (Metric.closedBall (0 : Space d) B) = ENNReal.ofReal (v₁ * B ^ d) := by
            rw [Measure.addHaar_closedBall' volume (0 : Space d) hB_pos.le,
              finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal
                (isCompact_closedBall (0 : Space d) 1).measure_lt_top.ne,
              ← ENNReal.ofReal_mul (pow_nonneg hB_pos.le d), mul_comm]; rfl
          rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hb,
            ← ENNReal.ofReal_pow (by positivity)]
        have hX_vol := volume_agentPos_double_ball_le (d := d) hij hik hjk hB_pos.le
          (show 0 ≤ 3 * ρ_n by positivity)
        have hρ_pow : ρ_n ^ d ≤ ρ_n := by
          have hd_split : d = 1 + (d - 1) := by omega
          calc ρ_n ^ d = ρ_n ^ 1 * ρ_n ^ (d - 1) := by
                conv_lhs => rw [hd_split]
                exact pow_add _ _ _
            _ ≤ ρ_n * 1 := by
                rw [pow_one]
                exact mul_le_mul_of_nonneg_left (pow_le_one₀ hρ_pos.le hρ1) hρ_pos.le
            _ = ρ_n := mul_one _
        calc volume {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ dist (X p.1) (X p.2.2) ≤ 3 * ρ_n ∧
              dist (X p.2.1) (X p.2.2) ≤ 3 * ρ_n} *
              volume (Set.pi univ fun _ : Fin N ↦ Metric.closedBall (0 : Space d) B)
            ≤ ENNReal.ofReal (((v₁ * (3 * ρ_n) ^ d) ^ 2) * ((v₁ * B ^ d) ^ (N - 2))) *
                ENNReal.ofReal ((v₁ * B ^ d) ^ N) := by
              rw [hV_vol]
              gcongr
          _ = ENNReal.ofReal (((v₁ * (3 * ρ_n) ^ d) ^ 2) * ((v₁ * B ^ d) ^ (N - 2)) *
                ((v₁ * B ^ d) ^ N)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
          _ ≤ ENNReal.ofReal (C₁_piece * ρ_n ^ 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have h3ρ : v₁ * (3 * ρ_n) ^ d ≤ (v₁ * 3 ^ d) * ρ_n := by
                rw [mul_pow, ← mul_assoc]
                exact mul_le_mul_of_nonneg_left hρ_pow (by positivity)
              have hsq_le : (v₁ * (3 * ρ_n) ^ d) ^ 2 ≤ ((v₁ * 3 ^ d) * ρ_n) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h3ρ 2
              dsimp only [C₁_piece]
              calc ((v₁ * (3 * ρ_n) ^ d) ^ 2) * ((v₁ * B ^ d) ^ (N - 2)) * ((v₁ * B ^ d) ^ N)
                  ≤ (((v₁ * 3 ^ d) * ρ_n) ^ 2) * ((v₁ * B ^ d) ^ (N - 2)) * ((v₁ * B ^ d) ^ N) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hsq_le (by positivity)) (by positivity)
                _ = (v₁ * 3 ^ d) ^ 2 * (v₁ * B ^ d) ^ (N - 2) * (v₁ * B ^ d) ^ N * ρ_n ^ 2 := by
                    ring
      -- 2. Volume of `T₂`
      have hvol_T₂ : volume (T₂ p.1 p.2.1 p.2.2) ≤
          ENNReal.ofReal ((C₂_V * C₂_X) * (r_n ^ 2 / ρ_n)) := by
        let δ_v : ℝ := C_vel * (r_n / ρ_n)
        have hδv_nn : 0 ≤ δ_v := by positivity
        -- Outer X-volume of `K_X`: split at `p.2.1` (`j`)
        have hvol_KX : volume (K_X p.1 p.2.1 p.2.2) ≤ ENNReal.ofReal (C₂_X * r_n) := by
          have h1 := volume_agentPos_single_fiber_le p.2.1 hB_pos.le
            (hKX_closed p.1 p.2.1 p.2.2).measurableSet
            (M := ENNReal.ofReal (8 * (d : ℝ) * (3 * B + 1) ^ (d - 1) * v₁ * r_n))
            (fun X hX ↦ hX.1)
            (fun X_rest hXr ↦ by
              let x_i : Space d := X_rest ⟨p.1, hij⟩
              let x_k : Space d := X_rest ⟨p.2.2, hjk.symm⟩
              have hR₀_le : dist x_i x_k ≤ 3 * B := by
                calc dist x_i x_k = ‖x_i - x_k‖ := dist_eq_norm _ _
                  _ ≤ ‖x_i‖ + ‖x_k‖ := norm_sub_le _ _
                  _ ≤ B + B := add_le_add (hXr _) (hXr _)
                  _ ≤ 3 * B := by linarith
              let S_fib := {y : Space d | ‖y‖ ≤ B ∧ |dist y x_k - dist x_i x_k| ≤ 4 * r_n}
              have hsub_f : {y : Space d |
                  ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Space d) (· = p.2.1)).symm
                    (fun _ ↦ y, X_rest)) ∈ K_X p.1 p.2.1 p.2.2} ⊆ S_fib := by
                intro y hy
                set X_y := (MeasurableEquiv.piEquivPiSubtypeProd
                  (fun _ : Fin N ↦ Space d) (· = p.2.1)).symm (fun _ ↦ y, X_rest)
                change X_y ∈ K_X p.1 p.2.1 p.2.2 at hy
                have hy_eq : X_y p.2.1 = y := by simp [X_y]
                have hi_eq : X_y p.1 = x_i := by simp [X_y, x_i, hij]
                have hk_eq : X_y p.2.2 = x_k := by simp [X_y, x_k, hjk.symm]
                have hnorm_y := hy.1 p.2.1
                have hsh_y := hy.2.2.2
                rw [hy_eq] at hnorm_y
                rw [hy_eq, hi_eq, hk_eq] at hsh_y
                exact ⟨hnorm_y, hsh_y⟩
              have hsh_vol := volume_shell_closedBall_le x_k hB_pos.le
                (show 0 ≤ 4 * r_n by positivity) hR₀_le
              refine (measure_mono hsub_f).trans (hsh_vol.trans (ENNReal.ofReal_le_ofReal ?_))
              have h4r_le1 : 4 * r_n ≤ 1 := h4r.trans hρ1
              have hpow_le : (3 * B + 4 * r_n) ^ (d - 1) ≤ (3 * B + 1) ^ (d - 1) :=
                pow_le_pow_left₀ (by positivity) (by linarith) _
              change 2 * (d : ℝ) * (3 * B + 4 * r_n) ^ (d - 1) * v₁ * (4 * r_n) ≤ _
              calc 2 * (d : ℝ) * (3 * B + 4 * r_n) ^ (d - 1) * v₁ * (4 * r_n)
                  ≤ 2 * (d : ℝ) * (3 * B + 1) ^ (d - 1) * v₁ * (4 * r_n) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hv₁_nn) (by positivity)
                _ = 8 * (d : ℝ) * (3 * B + 1) ^ (d - 1) * v₁ * r_n := by ring)
          refine h1.trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [C₂_X, v₁]; ring_nf; exact le_rfl)
        -- Inner V-volume for each `X ∈ K_X`: split at `p.1` (`i`)
        have hfib_V : ∀ X ∈ K_X p.1 p.2.1 p.2.2,
            volume (Prod.mk X ⁻¹' T₂ p.1 p.2.1 p.2.2) ≤
              ENNReal.ofReal (C₂_V * (r_n / ρ_n)) := by
          intro X hX
          let e_ik : Space d := (dist (X p.1) (X p.2.2))⁻¹ • (X p.1 - X p.2.2)
          have he_norm : ‖e_ik‖ = 1 := by
            have hp_d : 0 < dist (X p.1) (X p.2.2) :=
              lt_of_lt_of_le (half_pos hρ_pos) hX.2.1
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_d.le), ← dist_eq_norm,
              inv_mul_cancel₀ hp_d.ne']
          have hfib_meas : MeasurableSet (Prod.mk X ⁻¹' T₂ p.1 p.2.1 p.2.2) :=
            (hT₂_closed p.1 p.2.1 p.2.2).measurableSet.preimage measurable_prodMk_left
          have h1 := volume_agentPos_single_fiber_le p.1 hB_pos.le hfib_meas
            (fun V hV ↦ hV.2.1)
            (fun V_rest _ ↦ by
              let v_j : Space d := V_rest ⟨p.2.1, hij.symm⟩
              let v_k : Space d := V_rest ⟨p.2.2, hik.symm⟩
              let c₀ : ℝ := inner ℝ v_k e_ik +
                inner ℝ (v_j - v_k) ((dist (X p.2.1) (X p.2.2))⁻¹ • (X p.2.1 - X p.2.2))
              have hsub_v : {v : Space d |
                  ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Space d) (· = p.1)).symm
                    (fun _ ↦ v, V_rest)) ∈ Prod.mk X ⁻¹' T₂ p.1 p.2.1 p.2.2} ⊆
                  {v : Space d | ‖v‖ ≤ B ∧ |inner ℝ v e_ik - c₀| ≤ δ_v} := by
                intro v hv
                set V_v := (MeasurableEquiv.piEquivPiSubtypeProd
                  (fun _ : Fin N ↦ Space d) (· = p.1)).symm (fun _ ↦ v, V_rest)
                change (X, V_v) ∈ T₂ p.1 p.2.1 p.2.2 at hv
                have hvi : V_v p.1 = v := by simp [V_v]
                have hvj : V_v p.2.1 = v_j := by simp [V_v, v_j, hij.symm]
                have hvk : V_v p.2.2 = v_k := by simp [V_v, v_k, hik.symm]
                have hn_v : ‖V_v p.1‖ ≤ B := hv.2.1 p.1
                rw [hvi] at hn_v
                have hvg_v := hv.2.2
                change |velGap p.1 p.2.1 p.2.2 (X, V_v)| ≤ δ_v at hvg_v
                dsimp only [velGap] at hvg_v
                rw [hvi, hvj, hvk] at hvg_v
                have heq_in : inner ℝ (v - v_k) e_ik -
                    inner ℝ (v_j - v_k) ((dist (X p.2.1) (X p.2.2))⁻¹ • (X p.2.1 - X p.2.2)) =
                    inner ℝ v e_ik - c₀ := by
                  dsimp only [c₀]; rw [inner_sub_left]; ring
                change |inner ℝ (v - v_k) e_ik -
                  inner ℝ (v_j - v_k) ((dist (X p.2.1) (X p.2.2))⁻¹ • (X p.2.1 - X p.2.2))| ≤
                    δ_v at hvg_v
                rw [heq_in] at hvg_v
                exact ⟨hn_v, hvg_v⟩
              exact (measure_mono hsub_v).trans
                (volume_slab_closedBall_le he_norm c₀ hB_pos.le hδv_nn))
          refine h1.trans ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [C₂_V, δ_v, v₁]; ring_nf; exact le_rfl)
        have hprod := prod_measure_le_of_fiber_le
          (volume : Measure (AgentPos N d)) (volume : Measure (AgentPos N d))
          (hT₂_closed p.1 p.2.1 p.2.2).measurableSet (K_X p.1 p.2.1 p.2.2)
          (fun X hnot ↦ Set.eq_empty_iff_forall_notMem.mpr fun V hV ↦ hnot hV.1)
          hfib_V
        calc volume (T₂ p.1 p.2.1 p.2.2)
            ≤ ENNReal.ofReal (C₂_V * (r_n / ρ_n)) * volume (K_X p.1 p.2.1 p.2.2) := hprod
          _ ≤ ENNReal.ofReal (C₂_V * (r_n / ρ_n)) * ENNReal.ofReal (C₂_X * r_n) := by gcongr
          _ = ENNReal.ofReal ((C₂_V * C₂_X) * (r_n ^ 2 / ρ_n)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
      calc volume (T₁ p.1 p.2.1 p.2.2 ∪ T₂ p.1 p.2.1 p.2.2)
          ≤ volume (T₁ p.1 p.2.1 p.2.2) + volume (T₂ p.1 p.2.1 p.2.2) := measure_union_le _ _
        _ ≤ ENNReal.ofReal (C₁_piece * ρ_n ^ 2) +
              ENNReal.ofReal ((C₂_V * C₂_X) * (r_n ^ 2 / ρ_n)) := add_le_add hvol_T₁ hvol_T₂
        _ = ENNReal.ofReal (C₁_piece * ρ_n ^ 2 + (C₂_V * C₂_X) * (r_n ^ 2 / ρ_n)) :=
            (ENNReal.ofReal_add (by positivity) (by positivity)).symm
        _ ≤ ENNReal.ofReal ((C₁_piece + C₂_V * C₂_X) * (ρ_n ^ 2 + r_n ^ 2 / ρ_n)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h1_nn : 0 ≤ C₁_piece := by positivity
            have h2_nn : 0 ≤ C₂_V * C₂_X := by positivity
            have hr2_nn : 0 ≤ r_n ^ 2 / ρ_n := by positivity
            have hρ2_nn : 0 ≤ ρ_n ^ 2 := sq_nonneg _
            nlinarith
    have hcard_T : (Triples.card : ℝ) ≤ (N : ℝ) ^ 3 := by
      have hc : Triples.card ≤ N * (N * N) := by
        calc Triples.card ≤ (Finset.univ : Finset (Fin N × Fin N × Fin N)).card :=
              Finset.card_filter_le _ _
          _ = N * (N * N) := by simp
      exact_mod_cast (by simpa [pow_three, mul_assoc] using hc)
    calc volume W_n
        ≤ ∑ p ∈ Triples, volume (T₁ p.1 p.2.1 p.2.2 ∪ T₂ p.1 p.2.1 p.2.2) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Triples,
            ENNReal.ofReal ((C₁_piece + C₂_V * C₂_X) * (ρ_n ^ 2 + r_n ^ 2 / ρ_n)) :=
          Finset.sum_le_sum hpiece_vol
      _ = (Triples.card : ℝ≥0∞) *
            ENNReal.ofReal ((C₁_piece + C₂_V * C₂_X) * (ρ_n ^ 2 + r_n ^ 2 / ρ_n)) := by
          simp
      _ = ENNReal.ofReal ((Triples.card : ℝ) *
            ((C₁_piece + C₂_V * C₂_X) * (ρ_n ^ 2 + r_n ^ 2 / ρ_n))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C_bad * (ρ_n ^ 2 + r_n ^ 2 / ρ_n)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [C_bad]
          have hfac_nn : 0 ≤ (C₁_piece + C₂_V * C₂_X) * (ρ_n ^ 2 + r_n ^ 2 / ρ_n) := by
            positivity
          calc (Triples.card : ℝ) * ((C₁_piece + C₂_V * C₂_X) * (ρ_n ^ 2 + r_n ^ 2 / ρ_n))
              ≤ (N : ℝ) ^ 3 * ((C₁_piece + C₂_V * C₂_X) * (ρ_n ^ 2 + r_n ^ 2 / ρ_n)) :=
                mul_le_mul_of_nonneg_right hcard_T hfac_nn
            _ = (N ^ 3 : ℝ) * (C₁_piece + C₂_V * C₂_X) * (ρ_n ^ 2 + r_n ^ 2 / ρ_n) := by ring

/-- **Spatial-collision neighborhood volume bound in dimension $d \ge 2$**:
when $2 \le d$, the $r_n$-neighborhood of $\{z \in \overline{B}(0, R_{\max}) \mid \exists a \ne b,
X_a = X_b\}$ has volume $O(r_n^2)$ for $0 < r_n \le 1 / 2$. -/
theorem exists_collisionNeighborhood_volume_le_of_two_le_dim {N d : ℕ}
    (hd2 : 2 ≤ d) {R_max : ℝ} (hR : 1 ≤ R_max) :
    ∃ C_col : ℝ, 0 ≤ C_col ∧
      ∀ {r_n : ℝ}, 0 < r_n → 2 * r_n ≤ 1 →
        ∃ W_col : Set ((Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d))),
          MeasurableSet W_col ∧
          (∀ w zStar : (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → EuclideanSpace ℝ (Fin d)),
            ‖zStar‖ ≤ R_max → dist w zStar ≤ r_n →
            (∃ a b : Fin N, a ≠ b ∧ zStar.1 a = zStar.1 b) → w ∈ W_col) ∧
          volume W_col ≤ ENNReal.ofReal (C_col * r_n ^ 2) := by
  classical
  have : NeZero d := ⟨by omega⟩
  have hR_pos : 0 < R_max := by linarith
  set B : ℝ := R_max + 1
  have hB_pos : 0 < B := by positivity
  set v₁ : ℝ := (volume : Measure (Space d)).real (Metric.closedBall 0 1)
  have hv₁_nn : 0 ≤ v₁ := ENNReal.toReal_nonneg
  set C_pair : ℝ := (v₁ * 4) * (v₁ * B ^ d) ^ (N - 1) * (v₁ * B ^ d) ^ N
  set C_col : ℝ := (N ^ 2 : ℝ) * C_pair
  refine ⟨C_col, by positivity, fun {r_n} hr_pos h2r ↦ ?_⟩
  let Pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let P_set (a b : Fin N) : Set (AgentState N d) :=
    {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ dist (X a) (X b) ≤ 2 * r_n} ×ˢ
      (Set.pi univ fun _ : Fin N ↦ Metric.closedBall (0 : Space d) B)
  let W_col : Set (AgentState N d) := ⋃ p ∈ Pairs, P_set p.1 p.2
  have hP_closed (a b : Fin N) : IsClosed (P_set a b) := by
    have hc (m : Fin N) : Continuous (fun X : AgentPos N d ↦ X m) := continuous_apply m
    have hX_cl : IsClosed {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ dist (X a) (X b) ≤ 2 * r_n} := by
      have heq : {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ dist (X a) (X b) ≤ 2 * r_n} =
          (⋂ m : Fin N, {X : AgentPos N d | ‖X m‖ ≤ B}) ∩
            {X : AgentPos N d | dist (X a) (X b) ≤ 2 * r_n} := by
        ext X; simp
      rw [heq]
      exact (isClosed_iInter fun m ↦ isClosed_le (hc m).norm continuous_const).inter
        (isClosed_le ((hc a).dist (hc b)) continuous_const)
    have hV_cl : IsClosed (Set.pi univ fun _ : Fin N ↦ Metric.closedBall (0 : Space d) B) :=
      isClosed_set_pi fun _ _ ↦ Metric.isClosed_closedBall
    exact hX_cl.prod hV_cl
  refine ⟨W_col, Finset.measurableSet_biUnion Pairs fun p _ ↦ (hP_closed p.1 p.2).measurableSet,
    ?_, ?_⟩
  · rintro w zStar hz_norm hw_dist ⟨a, b, hab, heq⟩
    have hw_norm : ‖w‖ ≤ B := by
      calc ‖w‖ ≤ ‖zStar‖ + ‖w - zStar‖ := norm_le_insert' w zStar
        _ ≤ R_max + r_n := add_le_add hz_norm (dist_eq_norm w zStar ▸ hw_dist)
        _ ≤ B := by dsimp [B]; linarith
    have hd_pos_m (m : Fin N) : dist (w.1 m) (zStar.1 m) ≤ r_n :=
      (dist_eq_norm _ _).trans_le ((norm_le_pi_norm (w.1 - zStar.1) m).trans
        ((le_max_left _ _).trans (dist_eq_norm w zStar ▸ hw_dist)))
    refine mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)
      ⟨⟨fun m ↦ (norm_le_pi_norm w.1 m).trans ((le_max_left _ _).trans hw_norm), ?_⟩,
        fun m _ ↦ Metric.mem_closedBall.mpr
          (by simpa using (norm_le_pi_norm w.2 m).trans ((le_max_right _ _).trans hw_norm))⟩
    have h3 := dist_triangle4 (w.1 a) (zStar.1 a) (zStar.1 b) (w.1 b)
    rw [heq, dist_self, dist_comm (zStar.1 b) (w.1 b)] at h3
    have hda : dist (w.1 a) (zStar.1 b) ≤ r_n := heq ▸ hd_pos_m a
    dsimp only
    linarith [hda, hd_pos_m b, h3]
  · have hpair_vol : ∀ p ∈ Pairs, volume (P_set p.1 p.2) ≤ ENNReal.ofReal (C_pair * r_n ^ 2) := by
      intro p hp
      have hab : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      dsimp only [P_set]
      change (volume.prod volume) (_ ×ˢ _) ≤ _
      rw [Measure.prod_prod]
      have hV_vol : volume (Set.pi univ fun _ : Fin N ↦ Metric.closedBall (0 : Space d) B) =
          ENNReal.ofReal ((v₁ * B ^ d) ^ N) := by
        have hb : volume (Metric.closedBall (0 : Space d) B) = ENNReal.ofReal (v₁ * B ^ d) := by
          rw [Measure.addHaar_closedBall' volume (0 : Space d) hB_pos.le,
            finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal
              (isCompact_closedBall (0 : Space d) 1).measure_lt_top.ne,
            ← ENNReal.ofReal_mul (pow_nonneg hB_pos.le d), mul_comm]; rfl
        rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hb,
          ← ENNReal.ofReal_pow (by positivity)]
      have hX_meas : MeasurableSet
          {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ dist (X p.1) (X p.2) ≤ 2 * r_n} := by
        have hc (m : Fin N) : Continuous (fun X : AgentPos N d ↦ X m) := continuous_apply m
        have heq : {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ dist (X p.1) (X p.2) ≤ 2 * r_n} =
            (⋂ m : Fin N, {X : AgentPos N d | ‖X m‖ ≤ B}) ∩
              {X : AgentPos N d | dist (X p.1) (X p.2) ≤ 2 * r_n} := by
          ext X; simp
        rw [heq]
        exact ((isClosed_iInter fun m ↦ isClosed_le (hc m).norm continuous_const).inter
          (isClosed_le ((hc p.1).dist (hc p.2)) continuous_const)).measurableSet
      have hX_vol := volume_agentPos_single_fiber_le p.1 hB_pos.le hX_meas
        (fun X hX ↦ hX.1)
        (fun X_rest _ ↦ by
          let x_b : Space d := X_rest ⟨p.2, hab.symm⟩
          have hsub : {x : Space d |
              ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Space d) (· = p.1)).symm
                (fun _ ↦ x, X_rest)) ∈
              {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ dist (X p.1) (X p.2) ≤ 2 * r_n}} ⊆
              Metric.closedBall x_b (2 * r_n) := by
            intro x hx
            set X_x := (MeasurableEquiv.piEquivPiSubtypeProd
              (fun _ : Fin N ↦ Space d) (· = p.1)).symm (fun _ ↦ x, X_rest)
            change (∀ m, ‖X_x m‖ ≤ B) ∧ dist (X_x p.1) (X_x p.2) ≤ 2 * r_n at hx
            have hx1 : X_x p.1 = x := by simp [X_x]
            have hx2 : X_x p.2 = x_b := by simp [X_x, x_b, hab.symm]
            have hd := hx.2
            rw [hx1, hx2] at hd
            exact Metric.mem_closedBall.mpr hd
          have hb_r : volume (Metric.closedBall x_b (2 * r_n)) =
              ENNReal.ofReal (v₁ * (2 * r_n) ^ d) := by
            rw [Measure.addHaar_closedBall' volume x_b (by positivity),
              finrank_euclideanSpace_fin, ← ENNReal.ofReal_toReal
                (isCompact_closedBall (0 : Space d) 1).measure_lt_top.ne,
              ← ENNReal.ofReal_mul (by positivity), mul_comm]; rfl
          have hpow_le : (2 * r_n) ^ d ≤ 4 * r_n ^ 2 := by
            have hd_split : d = 2 + (d - 2) := by omega
            calc (2 * r_n) ^ d = (2 * r_n) ^ 2 * (2 * r_n) ^ (d - 2) := by
                  conv_lhs => rw [hd_split]
                  exact pow_add _ _ _
              _ ≤ (2 * r_n) ^ 2 * 1 :=
                  mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) h2r) (by positivity)
              _ = 4 * r_n ^ 2 := by ring
          exact (measure_mono hsub).trans
            (hb_r ▸ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow_le hv₁_nn)))
      rw [hV_vol]
      calc volume {X : AgentPos N d | (∀ m, ‖X m‖ ≤ B) ∧ dist (X p.1) (X p.2) ≤ 2 * r_n} *
            ENNReal.ofReal ((v₁ * B ^ d) ^ N)
          ≤ (ENNReal.ofReal (v₁ * (4 * r_n ^ 2)) *
              ENNReal.ofReal ((v₁ * B ^ d) ^ (N - 1))) *
            ENNReal.ofReal ((v₁ * B ^ d) ^ N) := by gcongr
        _ = ENNReal.ofReal (C_pair * r_n ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; dsimp only [C_pair]; ring
    have hcard_P : (Pairs.card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hc : Pairs.card ≤ N * N :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast (by simpa [sq] using hc)
    calc volume W_col
        ≤ ∑ p ∈ Pairs, volume (P_set p.1 p.2) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ Pairs, ENNReal.ofReal (C_pair * r_n ^ 2) := Finset.sum_le_sum hpair_vol
      _ = (Pairs.card : ℝ≥0∞) * ENNReal.ofReal (C_pair * r_n ^ 2) := by simp
      _ = ENNReal.ofReal ((Pairs.card : ℝ) * (C_pair * r_n ^ 2)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal (C_col * r_n ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          dsimp only [C_col]
          calc (Pairs.card : ℝ) * (C_pair * r_n ^ 2)
              ≤ (N : ℝ) ^ 2 * (C_pair * r_n ^ 2) :=
                mul_le_mul_of_nonneg_right hcard_P (by positivity)
            _ = (N ^ 2 : ℝ) * C_pair * r_n ^ 2 := by ring

end BadSetNeighborhoodBounds

end Papers.arxiv_2110_08099
end
