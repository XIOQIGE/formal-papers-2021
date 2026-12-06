module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Penghui Zhang, Zhiqing Han, "Normalized
   ground states for Kirchhoff equations in R3 with a critical nonlinearity", arXiv:2103.07174,
   https://arxiv.org/abs/2103.07174, DOI: https://doi.org/10.1063/5.0067520. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07174.FiberGeometry

/-!
# Mountain-Pass Barrier Geometry and Minimax Level Equivalence

Establishes the separating gradient barrier $K_c > 0$ (Lemma 3.2), nonemptiness and lower
boundedness of the full and radial mountain-pass path classes, and the minimax level equivalences
$\widetilde{\gamma}_c = \gamma_c$ and $\widetilde{\gamma}_{c,r} = \gamma_{c,r}$ (Proposition 3.3).

## Main declarations

* `barrierK`, `barrierK_pos`, `barrierK_spec`, `lemma_3_2`: canonical barrier $K_c$ (Lemma 3.2).
* `fiberSegmentPath`, `fiberSegmentPath_mem`, `nonempty_mountainPassPaths`,
  `nonempty_radialMountainPassPaths`, `nonempty_auxMountainPassPaths`,
  `nonempty_radialAuxMountainPassPaths`: mountain-pass path constructions and nonemptiness.
* `bddBelow_mountainPassPaths`, `bddBelow_radialMountainPassPaths`,
  `bddBelow_auxMountainPassPaths`, `bddBelow_radialAuxMountainPassPaths`: path-supremum lower
  bounds.
* `pro_3_3`, `radial_pro_3_3`: $\widetilde{\gamma}_c = \gamma_c$ and
  $\widetilde{\gamma}_{c,r} = \gamma_{c,r}$ (Proposition 3.3).

## Source correspondence

Corresponds to Section 3, Lemma 3.2 and Proposition 3.3.

## Formalization notes

* `main.tex:271, 275` (Lemma 3.2): display typos `$b K^2 / 2$`, `$K^{p \gamma_p / 2}$`, and
  `$x \in A_c$`.
-/

public section
noncomputable section
namespace Papers.arxiv_2103_07174
open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology
attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace
private lemma ae_eq_top_iff {F : Type*} {f g : R3 → F} :
    (f =ᵐ[(volume : Measure R3).restrict ((⊤ : Opens R3) : Set R3)] g) ↔ (f =ᵐ[volume] g) := by
  simp only [Opens.coe_top, Measure.restrict_univ]
section MountainPassGeometry
/-- Canonical gradient barrier $K_c > 0$ witnessing the mountain-pass geometry on $S(c)$. -/
def barrierK (a b p c : ℝ) : ℝ :=
  let cp := gnsBestConst p * (c ^ 2) ^ ((1 - betaP p) * p / 2)
  let c6 := sobolevBestConstS ^ (-3 : ℝ)
  let denom := max (4 * (betaP p * cp + c6)) (16 * ((1 / p) * cp + (1 / 6) * c6)) + |b| + 1
  min (1 / 4 : ℝ) (a / denom)
theorem barrierK_def (a b p c : ℝ) :
    barrierK a b p c =
      (let cp := gnsBestConst p * (c ^ 2) ^ ((1 - betaP p) * p / 2)
      let c6 := sobolevBestConstS ^ (-3 : ℝ)
      let denom := max (4 * (betaP p * cp + c6)) (16 * ((1 / p) * cp + (1 / 6) * c6)) + |b| + 1
      min (1 / 4 : ℝ) (a / denom)) := by rfl
/-- Positivity of the canonical barrier `barrierK`. -/
theorem barrierK_pos {a b p c : ℝ} (ha : 0 < a) (hp14 : 14 / 3 ≤ p) : 0 < barrierK a b p c := by
  rw [barrierK_def]; dsimp only
  have hp0 : 0 < p := by linarith only [hp14]
  have hbp := betaP_pos (p := p) (by linarith only [hp14])
  have hcp : 0 ≤ gnsBestConst p * (c ^ 2) ^ ((1 - betaP p) * p / 2) := by
    rw [gnsBestConst_def]
    exact mul_nonneg (Real.sInf_nonneg fun _ hC ↦ hC.1) (Real.rpow_nonneg (sq_nonneg c) _)
  have hc6 : 0 < sobolevBestConstS ^ (-3 : ℝ) := Real.rpow_pos_of_pos sobolevBestConstS_pos _
  set denom := max (4 * (betaP p * (gnsBestConst p * (c ^ 2) ^ ((1 - betaP p) * p / 2)) +
      sobolevBestConstS ^ (-3 : ℝ)))
    (16 * ((1 / p) * (gnsBestConst p * (c ^ 2) ^ ((1 - betaP p) * p / 2)) +
      (1 / 6) * sobolevBestConstS ^ (-3 : ℝ))) + |b| + 1
  have hmax : 0 ≤ max (4 * (betaP p * (gnsBestConst p * (c ^ 2) ^ ((1 - betaP p) * p / 2)) +
      sobolevBestConstS ^ (-3 : ℝ)))
      (16 * ((1 / p) * (gnsBestConst p * (c ^ 2) ^ ((1 - betaP p) * p / 2)) +
        (1 / 6) * sobolevBestConstS ^ (-3 : ℝ))) :=
    le_max_of_le_left (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hbp.le hcp) hc6.le))
  have hdenom : 0 < denom := by
    have habs := abs_nonneg b
    dsimp only [denom]
    linarith only [hmax, habs]
  exact lt_min (by norm_num) (div_pos ha hdenom)
private lemma lpIntegral_le_of_mem_massSphereS {p c : ℝ} (hp14 : 14 / 3 ≤ p) (hp6 : p < 6)
    {u : H1R3} (hu : u ∈ massSphereS c) (hx1 : gradNormSq u ≤ 1) :
    lpIntegral p u ≤ gnsBestConst p * (c ^ 2) ^ ((1 - betaP p) * p / 2) * (gradNormSq u) ^ 2 ∧
    lpIntegral 6 u ≤ sobolevBestConstS ^ (-3 : ℝ) * (gradNormSq u) ^ 2 := by
  have hp2 : 2 ≤ p := by linarith only [hp14]
  have hgns := gns_inequality_sq hp2 hp6.le u
  rw [mem_massSphereS_iff_l2NormSq.mp hu] at hgns
  have hx_rpow_p : gradNormSq u ^ (betaP p * p / 2) ≤ gradNormSq u ^ 2 := by
    rcases eq_or_lt_of_le (gradNormSq_nonneg u) with hx0 | hx_pos
    · rw [← hx0, Real.zero_rpow (by linarith only [p_mul_betaP_ge_four hp14]),
        zero_pow two_ne_zero]
    · rw [← Real.rpow_natCast (gradNormSq u) 2]
      exact Real.rpow_le_rpow_of_exponent_ge hx_pos hx1
        (by norm_num; linarith only [p_mul_betaP_ge_four hp14])
  have hp_le := hgns.trans (mul_le_mul_of_nonneg_left hx_rpow_p
    (mul_nonneg (gnsBestConst_pos hp2 hp6.le).le (Real.rpow_nonneg (sq_nonneg c) _)))
  have h6_sq := (lpIntegral_six_le_sobolev u).trans (mul_le_mul_of_nonneg_left (by
    calc (gradNormSq u) ^ 3 = (gradNormSq u) ^ 2 * gradNormSq u := by ring
      _ ≤ (gradNormSq u) ^ 2 * 1 := mul_le_mul_of_nonneg_left hx1 (sq_nonneg _)
      _ = (gradNormSq u) ^ 2 := mul_one _) (Real.rpow_nonneg sobolevBestConstS_pos.le _))
  exact ⟨hp_le, h6_sq⟩
/-- For every $c > 0$ and $K > 0$, $A_c \cap H^1_r(\mathbb{R}^3)$ is nonempty. -/
theorem nonempty_setA_inter_radial {a b p c K : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hc : 0 < c) (hK : 0 < K) :
    (setA c K ∩ (radialSubmodule : Set H1R3)).Nonempty := by
  obtain ⟨u, hu⟩ := exists_mem_radialMassSphere hc; rw [mem_radialMassSphere_iff] at hu
  obtain ⟨s, hs⟩ := ((lemma_3_1 ha hb hp14 hp6 hc hu.1).1.1.eventually (Iio_mem_nhds hK)).exists
  exact ⟨fiberMap u s, mem_setA_iff.mpr ⟨fiberMap_mem_massSphereS_iff.mpr hu.1, hs.le⟩,
    SetLike.mem_coe.mpr (mem_radialSubmodule_iff.mpr (fiberMap_isRadial_iff.mpr hu.2))⟩
/-- For every $c > 0$ and $K > 0$, $A_c$ is nonempty. -/
theorem nonempty_setA {a b p c K : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hc : 0 < c) (hK : 0 < K) : (setA c K).Nonempty :=
  let ⟨u, hu, _⟩ := nonempty_setA_inter_radial ha hb hp14 hp6 hc hK; ⟨u, hu⟩
/-- For every $c > 0$ and $K > 0$, $B_c \cap H^1_r(\mathbb{R}^3)$ is nonempty. -/
theorem nonempty_setB_inter_radial {c K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    (setB c K ∩ (radialSubmodule : Set H1R3)).Nonempty := by
  obtain ⟨u, hu⟩ := exists_mem_radialMassSphere hc; rw [mem_radialMassSphere_iff] at hu
  have hg_pos := gradNormSq_pos_of_mem_massSphereS hc hu.1
  let s : ℝ := (1 / 2 : ℝ) * Real.log (2 * K / gradNormSq u)
  refine ⟨fiberMap u s, mem_setB_iff.mpr ⟨fiberMap_mem_massSphereS_iff.mpr hu.1, ?_⟩,
    SetLike.mem_coe.mpr (mem_radialSubmodule_iff.mpr (fiberMap_isRadial_iff.mpr hu.2))⟩
  rw [fiberMap_gradNormSq, show 2 * s = Real.log (2 * K / gradNormSq u) by dsimp only [s]; ring,
    Real.exp_log (by positivity), div_mul_cancel₀ _ hg_pos.ne']
/-- For every $c > 0$ and $K > 0$, $B_c$ is nonempty. -/
theorem nonempty_setB {c K : ℝ} (hc : 0 < c) (hK : 0 < K) : (setB c K).Nonempty :=
  let ⟨u, hu, _⟩ := nonempty_setB_inter_radial hc hK; ⟨u, hu⟩
/-- The radial sublevel set $E^0 \cap H^1_r(\mathbb{R}^3)$ is nonempty for $c > 0$. -/
theorem nonempty_sublevelSet_zero_inter_radial {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    (sublevelSet a b p c 0 ∩ (radialSubmodule : Set H1R3)).Nonempty := by
  have hp0 : p ≠ 0 := by linarith only [hp14]
  obtain ⟨u, hu⟩ := exists_mem_radialMassSphere hc; rw [mem_radialMassSphere_iff] at hu
  obtain ⟨s, hs⟩ := ((lemma_3_1 ha hb hp14 hp6 hc hu.1).2.2.eventually
    (eventually_le_atBot 0)).exists
  refine ⟨fiberMap u s, mem_sublevelSet_iff.mpr ⟨fiberMap_mem_massSphereS_iff.mpr hu.1, ?_⟩,
    SetLike.mem_coe.mpr (mem_radialSubmodule_iff.mpr (fiberMap_isRadial_iff.mpr hu.2))⟩
  rw [← fiberEnergyPhi_eq_kirchhoffEnergy_fiberMap a b hp0, fiberEnergyPhi_def]; exact hs
/-- The sublevel set $E^0$ is nonempty for $c > 0$. -/
theorem nonempty_sublevelSet_zero {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) : (sublevelSet a b p c 0).Nonempty :=
  let ⟨u, hu, _⟩ := nonempty_sublevelSet_zero_inter_radial ha hb hp14 hp6 hc; ⟨u, hu⟩
/-- Upper boundedness of $E$ on $A_c$. -/
theorem bddAbove_energy_setA {a b p c K : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) :
    BddAbove (kirchhoffEnergy a b p '' setA c K) := by
  refine ⟨(a / 2) * K + (b / 4) * K ^ 2, ?_⟩
  rintro _ ⟨u, hu, rfl⟩; rw [mem_setA_iff] at hu; rw [kirchhoffEnergy_def]
  have hp_nn : 0 ≤ (1 / p) * lpIntegral p u := mul_nonneg (by positivity) (lpIntegral_nonneg p u)
  have h6_nn : 0 ≤ (1 / 6) * lpIntegral 6 u := mul_nonneg (by norm_num) (lpIntegral_nonneg 6 u)
  linarith only [hp_nn, h6_nn,
    mul_le_mul_of_nonneg_left hu.2 (by linarith only [ha] : 0 ≤ a / 2),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gradNormSq_nonneg u) hu.2 2)
      (by linarith only [hb] : 0 ≤ b / 4)]
/-- Lower boundedness of $E$ on $B_c$. -/
theorem bddBelow_energy_setB {a b p c K : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hK : 0 < K) : BddBelow (kirchhoffEnergy a b p '' setB c K) := by
  have _ := hK
  have hp2 : 2 ≤ p := by linarith only [hp14]
  set cp := gnsBestConst p * (c ^ 2) ^ ((1 - betaP p) * p / 2)
  set c6 := sobolevBestConstS ^ (-3 : ℝ)
  refine ⟨-(1 / p * cp * (2 * K) ^ (betaP p * p / 2) + 1 / 6 * c6 * (2 * K) ^ 3), ?_⟩
  rintro _ ⟨u, hu, rfl⟩; rw [mem_setB_iff] at hu
  have hgns := gns_inequality_sq hp2 hp6.le u
  rw [mem_massSphereS_iff_l2NormSq.mp hu.1, hu.2] at hgns
  have h6_le := (lpIntegral_six_le_sobolev u).trans_eq (by rw [hu.2])
  rw [kirchhoffEnergy_def]
  have hpos_grad : 0 ≤ (a / 2) * gradNormSq u + (b / 4) * (gradNormSq u) ^ 2 :=
    add_nonneg (mul_nonneg (by linarith only [ha]) (gradNormSq_nonneg u))
      (mul_nonneg (by linarith only [hb]) (sq_nonneg _))
  have h1 : (1 / p) * lpIntegral p u ≤ 1 / p * cp * (2 * K) ^ (betaP p * p / 2) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hgns (div_nonneg zero_le_one (by linarith only [hp14]))
  have h2 : (1 / 6) * lpIntegral 6 u ≤ 1 / 6 * c6 * (2 * K) ^ 3 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h6_le (by norm_num)
  calc -(1 / p * cp * (2 * K) ^ (betaP p * p / 2) + 1 / 6 * c6 * (2 * K) ^ 3)
      = -(1 / p * cp * (2 * K) ^ (betaP p * p / 2)) - 1 / 6 * c6 * (2 * K) ^ 3 := by ring
    _ ≤ -((1 / p) * lpIntegral p u) - (1 / 6) * lpIntegral 6 u := sub_le_sub (neg_le_neg h1) h2
    _ = 0 - (1 / p) * lpIntegral p u - (1 / 6) * lpIntegral 6 u := by ring
    _ ≤ _ := sub_le_sub (sub_le_sub hpos_grad le_rfl) le_rfl
/-- Full specification of `barrierK`: positive lower bounds for $P$ and $E$ on
$\{\|\nabla u\|_2^2 \le 2 K_c\} \cap S(c)$, strict positivity of $\sup_{A_c} E$, and the
mountain-pass gap $\sup_{A_c} E < \inf_{B_c} E$. -/
theorem barrierK_spec {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hc : 0 < c) :
    let K := barrierK a b p c
    (∀ u ∈ massSphereS c, gradNormSq u ≤ 2 * K →
      0 < kirchhoffP a b p u ∧ 0 < kirchhoffEnergy a b p u) ∧
    (∀ u ∈ setA c K, 0 < kirchhoffP a b p u ∧ 0 < kirchhoffEnergy a b p u) ∧
    BddAbove (kirchhoffEnergy a b p '' setA c K) ∧
    BddBelow (kirchhoffEnergy a b p '' setB c K) ∧
    0 < sSup (kirchhoffEnergy a b p '' setA c K) ∧
    sSup (kirchhoffEnergy a b p '' setA c K) < sInf (kirchhoffEnergy a b p '' setB c K) := by
  intro K
  have hp0 : 0 < p := by linarith only [hp14]
  have hp2 : 2 ≤ p := by linarith only [hp14]
  have hK_pos := barrierK_pos (b := b) (c := c) ha hp14
  have h2K_le : 2 * K ≤ 1 := by
    have : K ≤ 1 / 4 := by dsimp only [K]; rw [barrierK_def]; exact min_le_left _ _
    linarith only [this]
  set cp := gnsBestConst p * (c ^ 2) ^ ((1 - betaP p) * p / 2)
  set c6 := sobolevBestConstS ^ (-3 : ℝ)
  set denom := max (4 * (betaP p * cp + c6)) (16 * ((1 / p) * cp + (1 / 6) * c6)) + |b| + 1
  have hcp_nn : 0 ≤ cp :=
    mul_nonneg (gnsBestConst_pos hp2 hp6.le).le (Real.rpow_nonneg (sq_nonneg c) _)
  have hc6_pos : 0 < c6 := Real.rpow_pos_of_pos sobolevBestConstS_pos _
  have hbp_pos := betaP_pos (p := p) (by linarith only [hp14])
  have h4_pos : 0 < 4 * (betaP p * cp + c6) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (mul_nonneg hbp_pos.le hcp_nn) hc6_pos)
  have h16_pos : 0 < 16 * ((1 / p) * cp + (1 / 6) * c6) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos
      (mul_nonneg (div_nonneg zero_le_one hp0.le) hcp_nn)
      (mul_pos (by norm_num) hc6_pos))
  have hK_div : K ≤ a / denom := by dsimp only [K]; rw [barrierK_def]; exact min_le_right _ _
  have h_p_ctrl : (betaP p * cp + c6) * (2 * K) ≤ a / 2 := by
    have hle : 4 * (betaP p * cp + c6) ≤ denom := by
      dsimp only [denom]; exact (le_max_left _ _).trans (by linarith only [abs_nonneg b])
    have hK_p := hK_div.trans (div_le_div_of_nonneg_left ha.le h4_pos hle)
    rw [le_div_iff₀ h4_pos] at hK_p
    calc (betaP p * cp + c6) * (2 * K)
        = (K * (4 * (betaP p * cp + c6))) / 2 := by ring
      _ ≤ a / 2 := div_le_div_of_nonneg_right hK_p (by norm_num)
  have h_e_ctrl : ((1 / p) * cp + (1 / 6) * c6) * (2 * K) ≤ a / 8 := by
    have hle : 16 * ((1 / p) * cp + (1 / 6) * c6) ≤ denom := by
      dsimp only [denom]; exact (le_max_right _ _).trans (by linarith only [abs_nonneg b])
    have hK_e := hK_div.trans (div_le_div_of_nonneg_left ha.le h16_pos hle)
    rw [le_div_iff₀ h16_pos] at hK_e
    calc ((1 / p) * cp + (1 / 6) * c6) * (2 * K)
        = (K * (16 * ((1 / p) * cp + (1 / 6) * c6))) / 8 := by ring
      _ ≤ a / 8 := div_le_div_of_nonneg_right hK_e (by norm_num)
  have h_energy_gap : ∀ u ∈ massSphereS c, gradNormSq u ≤ 2 * K →
      kirchhoffEnergy a b p u ≥ (3 * a / 8) * gradNormSq u + (b / 4) * (gradNormSq u) ^ 2 := by
    intro u hu hux
    obtain ⟨hp_le, h6_sq⟩ := lpIntegral_le_of_mem_massSphereS hp14 hp6 hu (hux.trans h2K_le)
    change lpIntegral p u ≤ cp * (gradNormSq u) ^ 2 at hp_le
    change lpIntegral 6 u ≤ c6 * (gradNormSq u) ^ 2 at h6_sq
    have he_nn : 0 ≤ (1 / p) * cp + (1 / 6) * c6 :=
      add_nonneg (mul_nonneg (div_nonneg zero_le_one hp0.le) hcp_nn)
        (mul_nonneg (by norm_num) hc6_pos.le)
    have hctrl_e := (mul_le_mul_of_nonneg_left hux he_nn).trans h_e_ctrl
    rw [kirchhoffEnergy_def]
    have h1 : (1 / p) * lpIntegral p u ≤ (1 / p) * (cp * (gradNormSq u) ^ 2) :=
      mul_le_mul_of_nonneg_left hp_le (div_nonneg zero_le_one hp0.le)
    have h2 : (1 / 6) * lpIntegral 6 u ≤ (1 / 6) * (c6 * (gradNormSq u) ^ 2) :=
      mul_le_mul_of_nonneg_left h6_sq (show (0 : ℝ) ≤ (1 / 6 : ℝ) by norm_num)
    have hsum := (add_le_add h1 h2).trans (by
      calc _ = (((1 / p) * cp + (1 / 6) * c6) * gradNormSq u) * gradNormSq u := by ring
        _ ≤ (a / 8) * gradNormSq u := mul_le_mul_of_nonneg_right hctrl_e (gradNormSq_nonneg u))
    calc (3 * a / 8) * gradNormSq u + (b / 4) * (gradNormSq u) ^ 2
        = (a / 2) * gradNormSq u + (b / 4) * (gradNormSq u) ^ 2 - (a / 8) * gradNormSq u := by ring
      _ ≤ (a / 2) * gradNormSq u + (b / 4) * (gradNormSq u) ^ 2 -
          ((1 / p) * lpIntegral p u + (1 / 6) * lpIntegral 6 u) := sub_le_sub_left hsum _
      _ = _ := by ring
  have hsmall : ∀ u ∈ massSphereS c, gradNormSq u ≤ 2 * K →
      0 < kirchhoffP a b p u ∧ 0 < kirchhoffEnergy a b p u := by
    intro u hu hux
    have hx_pos := gradNormSq_pos_of_mem_massSphereS hc hu
    obtain ⟨hp_le, h6_sq⟩ := lpIntegral_le_of_mem_massSphereS hp14 hp6 hu (hux.trans h2K_le)
    change lpIntegral p u ≤ cp * (gradNormSq u) ^ 2 at hp_le
    change lpIntegral 6 u ≤ c6 * (gradNormSq u) ^ 2 at h6_sq
    have hp_nn : 0 ≤ betaP p * cp + c6 := add_nonneg (mul_nonneg hbp_pos.le hcp_nn) hc6_pos.le
    have hctrl_p := (mul_le_mul_of_nonneg_left hux hp_nn).trans h_p_ctrl
    refine ⟨?_, ?_⟩
    · rw [kirchhoffP_def]; have h1 := mul_le_mul_of_nonneg_left hp_le hbp_pos.le
      have hsub : betaP p * (cp * (gradNormSq u) ^ 2) + c6 * (gradNormSq u) ^ 2 ≤
          (a / 2) * gradNormSq u := by
        calc _ = ((betaP p * cp + c6) * gradNormSq u) * gradNormSq u := by ring
          _ ≤ (a / 2) * gradNormSq u := mul_le_mul_of_nonneg_right hctrl_p hx_pos.le
      have ha_pos : 0 < (a / 2) * gradNormSq u := mul_pos (half_pos ha) hx_pos
      have hb_nn : 0 ≤ b * (gradNormSq u) ^ 2 := mul_nonneg hb.le (sq_nonneg _)
      linarith only [h1, h6_sq, hsub, ha_pos, hb_nn]
    · have hge := h_energy_gap u hu hux
      have ha_pos : 0 < (3 * a / 8) * gradNormSq u := mul_pos (by linarith only [ha]) hx_pos
      have hb_nn : 0 ≤ (b / 4) * (gradNormSq u) ^ 2 :=
        mul_nonneg (by linarith only [hb]) (sq_nonneg _)
      linarith only [hge, ha_pos, hb_nn]
  have hA_pos : ∀ u ∈ setA c K, 0 < kirchhoffP a b p u ∧ 0 < kirchhoffEnergy a b p u :=
    fun u hu ↦ hsmall u (mem_setA_iff.mp hu).1
      ((mem_setA_iff.mp hu).2.trans (by linarith only [hK_pos]))
  have hbddA := bddAbove_energy_setA (c := c) (K := K) ha hb hp0
  have hbddB := bddBelow_energy_setB (c := c) ha hb hp14 hp6 hK_pos
  obtain ⟨u₀, hu₀⟩ := nonempty_setA ha hb hp14 hp6 hc hK_pos
  have hsup_pos : 0 < sSup (kirchhoffEnergy a b p '' setA c K) :=
    (hA_pos u₀ hu₀).2.trans_le (le_csSup hbddA ⟨u₀, hu₀, rfl⟩)
  have hsup_le : sSup (kirchhoffEnergy a b p '' setA c K) ≤ (a / 2) * K + (b / 4) * K ^ 2 := by
    refine csSup_le ⟨_, u₀, hu₀, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩; rw [mem_setA_iff] at hu; rw [kirchhoffEnergy_def]
    have hp_nn : 0 ≤ (1 / p) * lpIntegral p u := mul_nonneg (by positivity) (lpIntegral_nonneg p u)
    have h6_nn : 0 ≤ (1 / 6) * lpIntegral 6 u := mul_nonneg (by norm_num) (lpIntegral_nonneg 6 u)
    have h1 := mul_le_mul_of_nonneg_left hu.2 (by linarith only [ha] : 0 ≤ a / 2)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gradNormSq_nonneg u) hu.2 2)
      (by linarith only [hb] : 0 ≤ b / 4)
    calc _ ≤ (a / 2) * gradNormSq u + (b / 4) * (gradNormSq u) ^ 2 - 0 - 0 :=
          sub_le_sub (sub_le_sub le_rfl hp_nn) h6_nn
      _ ≤ (a / 2) * K + (b / 4) * K ^ 2 := by linarith only [h1, h2]
  have hinf_ge : (3 * a / 4) * K + b * K ^ 2 ≤ sInf (kirchhoffEnergy a b p '' setB c K) := by
    refine le_csInf ((nonempty_setB hc hK_pos).image _) ?_
    rintro _ ⟨v, hv, rfl⟩; rw [mem_setB_iff] at hv
    have hge := h_energy_gap v hv.1 hv.2.le
    rw [hv.2] at hge; linarith only [hge]
  have hgap : (a / 2) * K + (b / 4) * K ^ 2 < (3 * a / 4) * K + b * K ^ 2 := by
    have h1 : 0 < (a / 4) * K := mul_pos (by linarith only [ha]) hK_pos
    have h2 : 0 ≤ (3 * b / 4) * K ^ 2 := mul_nonneg (by linarith only [hb]) (sq_nonneg K)
    linarith only [h1, h2]
  exact ⟨hsmall, hA_pos, hbddA, hbddB, hsup_pos, hsup_le.trans_lt (lt_of_lt_of_le hgap hinf_ge)⟩
/-- Existence of a separating barrier $K_c > 0$ (Lemma 3.2). -/
theorem lemma_3_2 {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p) (hp6 : p < 6)
    (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ (∀ u ∈ setA c K, 0 < kirchhoffP a b p u ∧ 0 < kirchhoffEnergy a b p u) ∧
      0 < sSup (kirchhoffEnergy a b p '' setA c K) ∧
      sSup (kirchhoffEnergy a b p '' setA c K) < sInf (kirchhoffEnergy a b p '' setB c K) :=
  have hs := barrierK_spec ha hb hp14 hp6 hc
  ⟨barrierK a b p c, barrierK_pos ha hp14, hs.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
/-- Affine fiber-dilation path $t \in [0, 1] \mapsto H(u, (1 - t) s_0 + t s_1)$. -/
noncomputable def fiberSegmentPath {u : H1R3} (s₀ s₁ : ℝ) : C(Icc (0 : ℝ) 1, H1R3) where
  toFun t := fiberMap u ((1 - (t : ℝ)) * s₀ + (t : ℝ) * s₁)
  continuous_toFun := continuous_fiberMap.comp <|
    (WithLp.prodContinuousLinearEquiv 2 ℝ H1R3 ℝ).symm.continuous.comp
      (continuous_const.prodMk (((continuous_const.sub continuous_subtype_val).mul
        continuous_const).add (continuous_subtype_val.mul continuous_const)))
@[simp, grind =]
theorem fiberSegmentPath_apply (u : H1R3) (s₀ s₁ : ℝ) (t : Icc (0 : ℝ) 1) :
    fiberSegmentPath (u := u) s₀ s₁ t = fiberMap u ((1 - (t : ℝ)) * s₀ + (t : ℝ) * s₁) := by rfl
/-- Existence of fiber endpoints $s_0, s_1$ placing `fiberSegmentPath` inside $\Gamma_c$. -/
theorem fiberSegmentPath_mem {a b p c K : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hc : 0 < c) (hK : 0 < K) {u : H1R3} (hu : u ∈ massSphereS c) :
    ∃ s₀ s₁ : ℝ, fiberSegmentPath (u := u) s₀ s₁ ∈ mountainPassPaths a b p c K ∧
      ∀ t : Icc (0 : ℝ) 1, ∃ s : ℝ, fiberSegmentPath (u := u) s₀ s₁ t = fiberMap u s := by
  have hp0 : p ≠ 0 := by linarith only [hp14]
  obtain ⟨s₀, hs₀⟩ := ((lemma_3_1 ha hb hp14 hp6 hc hu).1.1.eventually (Iio_mem_nhds hK)).exists
  obtain ⟨s₁, hs₁⟩ := ((lemma_3_1 ha hb hp14 hp6 hc hu).2.2.eventually
    (eventually_le_atBot 0)).exists
  refine ⟨s₀, s₁, ?_, fun t ↦ ⟨_, rfl⟩⟩; rw [mountainPassPaths_def]
  refine ⟨fun t ↦ fiberMap_mem_massSphereS_iff.mpr hu, ?_, ?_⟩
  · rw [mem_setA_iff, fiberSegmentPath_apply]
    exact ⟨fiberMap_mem_massSphereS_iff.mpr hu, by simpa only [sub_zero, one_mul, zero_mul,
      add_zero] using hs₀.le⟩
  · rw [mem_sublevelSet_iff, fiberSegmentPath_apply]
    refine ⟨fiberMap_mem_massSphereS_iff.mpr hu, ?_⟩
    simp only [sub_self, zero_mul, one_mul, zero_add]
    rw [← fiberEnergyPhi_eq_kirchhoffEnergy_fiberMap a b hp0, fiberEnergyPhi_def]; exact hs₁
/-- Nonemptiness of the radial mountain-pass path class $\Gamma_{c,r}$ for $c, K > 0$. -/
theorem nonempty_radialMountainPassPaths {a b p c K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) (hK : 0 < K) :
    (radialMountainPassPaths a b p c K).Nonempty := by
  obtain ⟨u, hu⟩ := exists_mem_radialMassSphere hc; rw [mem_radialMassSphere_iff] at hu
  obtain ⟨s₀, s₁, hh, _⟩ := fiberSegmentPath_mem (K := K) ha hb hp14 hp6 hc hK hu.1
  rw [radialMountainPassPaths_def]
  exact ⟨fiberSegmentPath s₀ s₁, hh, fun t ↦ fiberMap_isRadial_iff.mpr hu.2⟩
/-- Nonemptiness of the mountain-pass path class $\Gamma_c$ for $c, K > 0$. -/
theorem nonempty_mountainPassPaths {a b p c K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) (hK : 0 < K) :
    (mountainPassPaths a b p c K).Nonempty :=
  let ⟨h, hh⟩ := nonempty_radialMountainPassPaths (a := a) (b := b) (p := p) (c := c) (K := K)
    ha hb hp14 hp6 hc hK
  ⟨h, (radialMountainPassPaths_def _ _ _ _ _ ▸ hh).1⟩
private noncomputable def liftPathToAux (h : C(Icc (0 : ℝ) 1, H1R3)) :
    C(Icc (0 : ℝ) 1, ProductH) where
  toFun t := WithLp.toLp 2 (h t, (0 : ℝ))
  continuous_toFun :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ H1R3 ℝ).symm.continuous.comp
      (h.continuous.prodMk continuous_const)
private lemma liftPathToAux_apply (h : C(Icc (0 : ℝ) 1, H1R3)) (t : Icc (0 : ℝ) 1) :
    liftPathToAux h t = WithLp.toLp 2 (h t, (0 : ℝ)) := rfl
private lemma liftPathToAux_mem {a b p c K : ℝ} {h : C(Icc (0 : ℝ) 1, H1R3)}
    (hh : h ∈ mountainPassPaths a b p c K) : liftPathToAux h ∈ auxMountainPassPaths a b p c K := by
  rw [mountainPassPaths_def] at hh; rw [auxMountainPassPaths_def]
  exact ⟨fun t ↦ hh.1 t, hh.2.1, rfl, hh.2.2, rfl⟩
/-- Nonemptiness of the radial auxiliary mountain-pass path class $\widetilde{\Gamma}_{c,r}$ for
$c, K > 0$. -/
theorem nonempty_radialAuxMountainPassPaths {a b p c K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) (hK : 0 < K) :
    (radialAuxMountainPassPaths a b p c K).Nonempty := by
  obtain ⟨h, hh⟩ := nonempty_radialMountainPassPaths (a := a) (b := b) (p := p) (c := c) (K := K)
    ha hb hp14 hp6 hc hK
  rw [radialMountainPassPaths_def] at hh; rw [radialAuxMountainPassPaths_def]
  exact ⟨liftPathToAux h, liftPathToAux_mem hh.1, fun t ↦ hh.2 t⟩
/-- Nonemptiness of the auxiliary mountain-pass path class $\widetilde{\Gamma}_c$ for
$c, K > 0$. -/
theorem nonempty_auxMountainPassPaths {a b p c K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) (hK : 0 < K) :
    (auxMountainPassPaths a b p c K).Nonempty :=
  let ⟨h, hh⟩ := nonempty_radialAuxMountainPassPaths (a := a) (b := b) (p := p) (c := c)
    (K := K) ha hb hp14 hp6 hc hK
  ⟨h, (radialAuxMountainPassPaths_def _ _ _ _ _ ▸ hh).1⟩
/-- Nonemptiness of the radial Pohozaev manifold $V(c) \cap H^1_r(\mathbb{R}^3)$ for $c > 0$. -/
theorem nonempty_pohozaevManifold_inter_radial {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp14 : 14 / 3 ≤ p) (hp6 : p < 6) (hc : 0 < c) :
    (pohozaevManifold a b p c ∩ (radialSubmodule : Set H1R3)).Nonempty := by
  obtain ⟨u, hu⟩ := exists_mem_radialMassSphere hc; rw [mem_radialMassSphere_iff] at hu
  exact ⟨fiberMap u (fiberMaxTime a b p u), (fiberMaxTime_spec ha hb hp14 hp6 hc hu.1).1,
    SetLike.mem_coe.mpr (mem_radialSubmodule_iff.mpr (fiberMap_isRadial_iff.mpr hu.2))⟩
/-- Nonemptiness of the Pohozaev manifold $V(c)$ for $c > 0$. -/
theorem nonempty_pohozaevManifold {a b p c : ℝ} (ha : 0 < a) (hb : 0 < b) (hp14 : 14 / 3 ≤ p)
    (hp6 : p < 6) (hc : 0 < c) : (pohozaevManifold a b p c).Nonempty :=
  let ⟨u, hu, _⟩ := nonempty_pohozaevManifold_inter_radial ha hb hp14 hp6 hc; ⟨u, hu⟩
/-- Boundedness above of $E \circ h$ along any continuous path $h : C([0, 1], H^1)$. -/
theorem bddAbove_range_energy_path {a b p : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6)
    (h : C(Icc (0 : ℝ) 1, H1R3)) : BddAbove (range (fun t ↦ kirchhoffEnergy a b p (h t))) := by
  have hcont := (continuous_kirchhoffEnergy (a := a) (b := b) hp2 hp6).comp h.continuous
  exact (isCompact_univ.image hcont).bddAbove.mono (by rintro _ ⟨t, rfl⟩; exact ⟨t, trivial, rfl⟩)
private lemma bddBelow_energy_setA_general {a b p c K : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    BddBelow (kirchhoffEnergy a b p '' setA c K) := by
  have hp0 : 0 < p := by linarith only [hp2]
  set Kpos := max K 0; set cp := gnsBestConst p * (|c| ^ ((1 - betaP p) * p))
  set c6 := sobolevBestConstS ^ (-3 : ℝ)
  refine ⟨-(|a| / 2 * Kpos + |b| / 4 * Kpos ^ 2 +
    1 / p * cp * Kpos ^ (betaP p * p / 2) + 1 / 6 * c6 * Kpos ^ 3), ?_⟩
  rintro _ ⟨u, hu, rfl⟩; rw [mem_setA_iff] at hu
  have hx_nn := gradNormSq_nonneg u
  have hx_le : gradNormSq u ≤ Kpos := hu.2.trans (le_max_left K 0)
  have hl2_eq : ‖TauCeti.W1p.value u.1‖ = |c| := by
    have hsq := mem_massSphereS_iff_l2NormSq.mp hu.1; rw [l2NormSq_def] at hsq
    calc ‖TauCeti.W1p.value u.1‖
        = √(‖TauCeti.W1p.value u.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = √(c ^ 2) := congrArg Real.sqrt hsq
      _ = |c| := Real.sqrt_sq_eq_abs c
  have hgns := gns_inequality hp2 hp6 u
  rw [hl2_eq, show ‖TauCeti.W1p.gradient u.1‖ ^ (betaP p * p) =
      gradNormSq u ^ (betaP p * p / 2) by
    rw [gradNormSq_def, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring]
    at hgns
  have hbp_nn : 0 ≤ betaP p := by rw [betaP_def]; exact div_nonneg (by linarith) (by positivity)
  have hp_le := hgns.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hx_nn hx_le (div_nonneg (mul_nonneg hbp_nn hp0.le) zero_le_two))
    (mul_nonneg (gnsBestConst_pos hp2 hp6).le (Real.rpow_nonneg (abs_nonneg c) _)))
  have h6_le := (lpIntegral_six_le_sobolev u).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hx_nn hx_le 3) (Real.rpow_nonneg sobolevBestConstS_pos.le _))
  rw [kirchhoffEnergy_def]
  have ha_ge : -(|a| / 2 * Kpos) ≤ (a / 2) * gradNormSq u := neg_le_of_abs_le <| by
    rw [abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg hx_nn]
    exact mul_le_mul_of_nonneg_left hx_le (div_nonneg (abs_nonneg a) two_pos.le)
  have hb_ge : -(|b| / 4 * Kpos ^ 2) ≤ (b / 4) * (gradNormSq u) ^ 2 := neg_le_of_abs_le <| by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_nonneg (sq_nonneg (gradNormSq u))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx_nn hx_le 2)
      (div_nonneg (abs_nonneg b) (by norm_num))
  have h1 := mul_le_mul_of_nonneg_left hp_le (div_nonneg zero_le_one hp0.le)
  have h2 := mul_le_mul_of_nonneg_left h6_le (show (0 : ℝ) ≤ (1 / 6 : ℝ) by norm_num)
  rw [← mul_assoc] at h1 h2
  linarith only [ha_ge, hb_ge, h1, h2]
/-- Lower boundedness of the path-supremum functional on $\Gamma_c$. -/
theorem bddBelow_mountainPassPaths {a b p c K : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    BddBelow ((fun h : C(Icc (0 : ℝ) 1, H1R3) ↦
      sSup (range (fun t ↦ kirchhoffEnergy a b p (h t)))) '' mountainPassPaths a b p c K) := by
  obtain ⟨L, hL⟩ := bddBelow_energy_setA_general (a := a) (b := b) (c := c) (K := K) hp2 hp6
  refine ⟨L, ?_⟩
  rintro _ ⟨h, hh, rfl⟩; rw [mountainPassPaths_def] at hh
  exact (hL ⟨_, hh.2.1, rfl⟩).trans
    (le_csSup (bddAbove_range_energy_path hp2 hp6 h) ⟨⟨0, by norm_num, by norm_num⟩, rfl⟩)
/-- Lower boundedness of the path-supremum functional on $\Gamma_{c,r}$. -/
theorem bddBelow_radialMountainPassPaths {a b p c K : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    BddBelow ((fun h : C(Icc (0 : ℝ) 1, H1R3) ↦
      sSup (range (fun t ↦ kirchhoffEnergy a b p (h t)))) '' radialMountainPassPaths a b p c K) :=
  (bddBelow_mountainPassPaths (a := a) (b := b) (c := c) (K := K) hp2 hp6).mono
    (image_mono (fun _ hh ↦ (radialMountainPassPaths_def _ _ _ _ _ ▸ hh).1))
private lemma image_auxMountainPassPaths_eq {a b p c K : ℝ} (hp : p ≠ 0)
    (P : H1R3 → Prop) (hP : ∀ u s, P (fiberMap u s) ↔ P u) :
    ((fun h : C(Icc (0 : ℝ) 1, ProductH) ↦
        sSup (range (fun t ↦ auxiliaryFunctionalI a b p (h t)))) ''
        {h ∈ auxMountainPassPaths a b p c K | ∀ t, P (h t).fst}) =
      ((fun h : C(Icc (0 : ℝ) 1, H1R3) ↦
        sSup (range (fun t ↦ kirchhoffEnergy a b p (h t)))) ''
        {h ∈ mountainPassPaths a b p c K | ∀ t, P (h t)}) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨hAux, hhAux, rfl⟩; rw [mem_sep_iff, auxMountainPassPaths_def] at hhAux
    let h : C(Icc (0 : ℝ) 1, H1R3) :=
      ⟨fun t ↦ fiberMap (hAux t).fst (hAux t).snd, continuous_fiberMap.comp hAux.continuous⟩
    refine ⟨h, ⟨?_, fun t ↦ (hP (hAux t).fst (hAux t).snd).mpr (hhAux.2 t)⟩, ?_⟩
    · rw [mountainPassPaths_def]
      refine ⟨fun t ↦ fiberMap_mem_massSphereS_iff.mpr (hhAux.1.1 t), ?_, ?_⟩
      · simpa only [h, ContinuousMap.coe_mk, hhAux.1.2.2.1, fiberMap_zero_s] using hhAux.1.2.1
      · simpa only [h, ContinuousMap.coe_mk, hhAux.1.2.2.2.2, fiberMap_zero_s] using
          hhAux.1.2.2.2.1
    · exact congrArg (fun f ↦ sSup (range f)) (funext fun y ↦
        (auxiliaryFunctionalI_eq_kirchhoffEnergy_fiberMap a b hp (hAux y)).symm)
  · rintro _ ⟨h, hh, rfl⟩; rw [mem_sep_iff] at hh
    refine ⟨liftPathToAux h, ⟨liftPathToAux_mem hh.1, fun t ↦ hh.2 t⟩, ?_⟩
    refine congrArg (fun f ↦ sSup (range f)) (funext fun y ↦ ?_)
    rw [auxiliaryFunctionalI_eq_kirchhoffEnergy_fiberMap a b hp, liftPathToAux_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, fiberMap_zero_s]
private lemma image_auxMountainPassPaths_eq_top {a b p c K : ℝ} (hp : p ≠ 0) :
    ((fun h : C(Icc (0 : ℝ) 1, ProductH) ↦
        sSup (range (fun t ↦ auxiliaryFunctionalI a b p (h t)))) ''
        auxMountainPassPaths a b p c K) =
      ((fun h : C(Icc (0 : ℝ) 1, H1R3) ↦
        sSup (range (fun t ↦ kirchhoffEnergy a b p (h t)))) '' mountainPassPaths a b p c K) := by
  have heq := image_auxMountainPassPaths_eq (a := a) (b := b) (c := c) (K := K) hp
    (fun _ ↦ True) (fun _ _ ↦ Iff.rfl)
  have h1 : {h | h ∈ auxMountainPassPaths a b p c K ∧ ∀ (_ : Icc (0 : ℝ) 1), True} =
      auxMountainPassPaths a b p c K := by ext; simp only [mem_ofPred_eq, implies_true, and_true]
  have h2 : {h | h ∈ mountainPassPaths a b p c K ∧ ∀ (_ : Icc (0 : ℝ) 1), True} =
      mountainPassPaths a b p c K := by ext; simp only [mem_ofPred_eq, implies_true, and_true]
  rwa [h1, h2] at heq
/-- Minimax level equivalence $\widetilde{\gamma}_c = \gamma_c$ (`Proposition \ref{pro3.3}`). -/
theorem pro_3_3 {a b p c K : ℝ} (hp : p ≠ 0) :
    auxMountainPassLevel a b p c K = mountainPassLevel a b p c K := by
  rw [auxMountainPassLevel_def, mountainPassLevel_def]
  exact congrArg sInf (image_auxMountainPassPaths_eq_top hp)
/-- Radial minimax level equivalence $\widetilde{\gamma}_{c,r} = \gamma_{c,r}$. -/
theorem radial_pro_3_3 {a b p c K : ℝ} (hp : p ≠ 0) :
    radialAuxMountainPassLevel a b p c K = radialMountainPassLevel a b p c K := by
  rw [radialAuxMountainPassLevel_def, radialMountainPassLevel_def,
    radialAuxMountainPassPaths_def, radialMountainPassPaths_def]
  exact congrArg sInf (image_auxMountainPassPaths_eq hp (fun u ↦ TauCeti.IsRadialW1p u.1)
    (fun _ _ ↦ fiberMap_isRadial_iff))
/-- Lower boundedness of the auxiliary path-supremum functional on $\widetilde{\Gamma}_c$. -/
theorem bddBelow_auxMountainPassPaths {a b p c K : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    BddBelow ((fun h : C(Icc (0 : ℝ) 1, ProductH) ↦
      sSup (range (fun t ↦ auxiliaryFunctionalI a b p (h t)))) ''
      auxMountainPassPaths a b p c K) := by
  rw [image_auxMountainPassPaths_eq_top (by linarith only [hp2])]
  exact bddBelow_mountainPassPaths hp2 hp6
/-- Lower boundedness of the radial auxiliary path-supremum functional on
$\widetilde{\Gamma}_{c,r}$. -/
theorem bddBelow_radialAuxMountainPassPaths {a b p c K : ℝ} (hp2 : 2 ≤ p) (hp6 : p ≤ 6) :
    BddBelow ((fun h : C(Icc (0 : ℝ) 1, ProductH) ↦
      sSup (range (fun t ↦ auxiliaryFunctionalI a b p (h t)))) ''
      radialAuxMountainPassPaths a b p c K) :=
  (bddBelow_auxMountainPassPaths (a := a) (b := b) (c := c) (K := K) hp2 hp6).mono
    (image_mono (fun _ hh ↦ (radialAuxMountainPassPaths_def _ _ _ _ _ ▸ hh).1))
end MountainPassGeometry
end Papers.arxiv_2103_07174
