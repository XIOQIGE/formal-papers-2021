module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2106_01646.MeshSpaces
public import Papers.arxiv_2106_01646.HilbertKernel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Discrete Inverse Inequality for Piecewise-Constant Boundary Element Spaces `S_h^0`

This module proves the discrete inverse inequality
`‖v_h‖_{L^2} \le c_{\mathrm{inv}} h^{-1/2} ‖v_h‖_{[H^{1/2}_{,0}]'}` on quasi-uniform meshes for
both `S_h^0(0, T)` and `S_h^0(\Sigma)` from Section 4 (`line 978`) of Steinbach, Urzúa-Torres, and
Zank (`arXiv:2106.01646v1`), proved under standard Lean axioms.

The proof constructs element-supported piecewise-linear tent bubble functions in `H^1_{,0}(0, T)`,
maps them continuously into `H^{1/2}_{,0}(0, T)` via `h1RightZeroToHHalf` and the interpolation
bound `norm_sq_hHalfRightZero_le_mul_h1`, and pairs them with `v_h`.

## Main declarations

* `Papers.arxiv_2106_01646.IsQuasiUniformSigmaMesh`,
  `Papers.arxiv_2106_01646.isQuasiUniformSigmaMesh_self`,
  `Papers.arxiv_2106_01646.isQuasiUniformSigmaMesh_uniform`: global quasi-uniformity on `\Sigma`.
* `Papers.arxiv_2106_01646.norm_sq_l2ToHHalfRightZeroSigmaDual`: exact dual product norm identity
  in `[H^{1/2}_{,0}(\Sigma)]'`.
* `Papers.arxiv_2106_01646.inverse_ineq_piecewiseConstSubmoduleL2`,
  `Papers.arxiv_2106_01646.inverse_ineq_piecewiseConstSubmoduleSigmaL2`,
  `Papers.arxiv_2106_01646.inverse_ineq_piecewiseConstSpaceSigma`: discrete inverse
  inequalities on `(0, T)` and `\Sigma`.

## Source correspondence & errata

`paper.tex`, Section 4 (`lines 978–982`). Source discrepancies: None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real InnerProductSpace Interval Topology

namespace Papers.arxiv_2106_01646

/-! ### 1. Global Quasi-Uniformity on `\Sigma` -/

/-- Global quasi-uniformity on `\Sigma = \{0, L\} \times (0, T)`: there exists `c_{\mathrm{qu}} > 0`
such that `c_{\mathrm{qu}} h \le |\tau_i|` for every element on `M₀` and `ML`, where
`h = \max(h_0, h_L)` is the maximal mesh size on `\Sigma`. -/
def IsQuasiUniformSigmaMesh {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (c_qu : ℝ) : Prop :=
  0 < c_qu ∧
    (∀ i : Fin N₀,
      c_qu * max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT)) ≤
        M₀.elemLen i) ∧
    (∀ j : Fin NL,
      c_qu * max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT)) ≤
        ML.elemLen j)

/-- Definitional expansion of `IsQuasiUniformSigmaMesh`. -/
theorem isQuasiUniformSigmaMesh_def {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (c_qu : ℝ) :
    IsQuasiUniformSigmaMesh hT M₀ ML c_qu ↔
      0 < c_qu ∧
        (∀ i : Fin N₀,
          c_qu * max (M₀.maxMeshSize (M₀.numElem_pos hT))
              (ML.maxMeshSize (ML.numElem_pos hT)) ≤ M₀.elemLen i) ∧
        (∀ j : Fin NL,
          c_qu * max (M₀.maxMeshSize (M₀.numElem_pos hT))
              (ML.maxMeshSize (ML.numElem_pos hT)) ≤ ML.elemLen j) := by
  rfl

/-- Using the same quasi-uniform mesh `M` on both sides `\{0\} \times (0, T)` and
`\{L\} \times (0, T)` yields `IsQuasiUniformSigmaMesh`. -/
theorem isQuasiUniformSigmaMesh_self {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) {c_qu : ℝ} (hq : IsQuasiUniformMesh hT M c_qu) :
    IsQuasiUniformSigmaMesh hT M M c_qu := by
  refine ⟨hq.pos, ?_, ?_⟩ <;> simpa [max_self] using hq.le_elemLen

/-- Identical uniform partitions of `(0, T)` into `N` elements on both lateral sides are globally
quasi-uniform with constant `c_{\mathrm{qu}} = 1`. -/
theorem isQuasiUniformSigmaMesh_uniform {T : ℝ} (hT : 0 < T) (N : ℕ) (hN : 0 < N) :
    IsQuasiUniformSigmaMesh hT (uniformTimeMesh hT N hN) (uniformTimeMesh hT N hN) 1 :=
  isQuasiUniformSigmaMesh_self hT (uniformTimeMesh hT N hN)
    (isQuasiUniformMesh_uniformTimeMesh hT N hN)

/-! ### 2. Element-Supported Tent Bubble Functions in `H^1_{,0}(0, T)` -/

private def elemMid {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) : ℝ :=
  (M.nodes i.castSucc + M.nodes i.succ) / 2

private def elemLeftHalf {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) : Set ℝ :=
  Set.Ioo (M.nodes i.castSucc) (elemMid M i)

private def elemRightHalf {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) : Set ℝ :=
  Set.Ioo (elemMid M i) (M.nodes i.succ)

private lemma nodes_castSucc_lt_elemMid {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) :
    M.nodes i.castSucc < elemMid M i := by
  have h := M.strictMono_nodes (Fin.castSucc_lt_succ (i := i))
  dsimp only [elemMid]; linarith

private lemma elemMid_lt_nodes_succ {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) :
    elemMid M i < M.nodes i.succ := by
  have h := M.strictMono_nodes (Fin.castSucc_lt_succ (i := i))
  dsimp only [elemMid]; linarith

private lemma elemLeftHalf_subset_elemInterval {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N)
    (i : Fin N) : elemLeftHalf M i ⊆ M.elemInterval i := fun _ hs ↦ by
  rw [TimeIntervalMesh.elemInterval_def]
  exact ⟨hs.1, hs.2.trans (elemMid_lt_nodes_succ M i)⟩

private lemma elemRightHalf_subset_elemInterval {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N)
    (i : Fin N) : elemRightHalf M i ⊆ M.elemInterval i := fun _ hs ↦ by
  rw [TimeIntervalMesh.elemInterval_def]
  exact ⟨(nodes_castSucc_lt_elemMid M i).trans hs.1, hs.2⟩

private lemma disjoint_elemLeftHalf_elemRightHalf {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N)
    (i : Fin N) : Disjoint (elemLeftHalf M i) (elemRightHalf M i) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans h2.1).false

private lemma integrable_Ioo_indicator_one (a b : ℝ) :
    Integrable ((Set.Ioo a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
  (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top :
    volume (Set.Ioo a b) ≠ ⊤)).integrable_indicator measurableSet_Ioo

private def elemTentDerivRaw {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N)
    (s : ℝ) : ℝ :=
  (4 / M.elemLen i) * (elemLeftHalf M i).indicator (fun _ : ℝ ↦ (1 : ℝ)) s -
    (4 / M.elemLen i) * (elemRightHalf M i).indicator (fun _ : ℝ ↦ (1 : ℝ)) s

private def elemTentRaw {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) (t : ℝ) : ℝ :=
  if M.nodes i.castSucc < t ∧ t ≤ elemMid M i then
    (4 / M.elemLen i) * (t - M.nodes i.castSucc)
  else if elemMid M i < t ∧ t < M.nodes i.succ then
    (4 / M.elemLen i) * (M.nodes i.succ - t)
  else 0

private lemma elemTentRaw_nonneg {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N)
    (t : ℝ) : 0 ≤ elemTentRaw M i t := by
  dsimp only [elemTentRaw]
  have hlen := M.elemLen_pos i
  split_ifs with h1 h2
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr h1.1.le)
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr h2.2.le)
  · exact le_rfl

private lemma elemTentRaw_le_two {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N)
    (t : ℝ) : elemTentRaw M i t ≤ 2 := by
  dsimp only [elemTentRaw]
  have hlen := M.elemLen_pos i
  split_ifs with h1 h2
  · have hdiff : t - M.nodes i.castSucc ≤ M.elemLen i / 2 := by
      dsimp only [elemMid] at h1; rw [TimeIntervalMesh.elemLen_def]; linarith [h1.2]
    calc (4 / M.elemLen i) * (t - M.nodes i.castSucc)
        ≤ (4 / M.elemLen i) * (M.elemLen i / 2) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 2 := by field_simp [hlen.ne']; ring
  · have hdiff : M.nodes i.succ - t ≤ M.elemLen i / 2 := by
      dsimp only [elemMid] at h2; rw [TimeIntervalMesh.elemLen_def]; linarith [h2.1]
    calc (4 / M.elemLen i) * (M.nodes i.succ - t)
        ≤ (4 / M.elemLen i) * (M.elemLen i / 2) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 2 := by field_simp [hlen.ne']; ring
  · norm_num

private lemma elemTentRaw_eq_zero_of_notMem {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N)
    {t : ℝ} (ht : t ∉ M.elemInterval i) : elemTentRaw M i t = 0 := by
  dsimp only [elemTentRaw]
  rw [TimeIntervalMesh.elemInterval_def, Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
  split_ifs with h1 h2
  · rcases ht with hle | hge
    · linarith [h1.1]
    · linarith [h1.2, elemMid_lt_nodes_succ M i]
  · rcases ht with hle | hge
    · linarith [h2.1, nodes_castSucc_lt_elemMid M i]
    · linarith [h2.2]
  · rfl

private lemma elemTentDerivRaw_eq_zero_of_notMem {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N)
    (i : Fin N) {s : ℝ} (hs : s ∉ M.elemInterval i) : elemTentDerivRaw M i s = 0 := by
  have h1 : s ∉ elemLeftHalf M i := fun h ↦ hs (elemLeftHalf_subset_elemInterval M i h)
  have h2 : s ∉ elemRightHalf M i := fun h ↦ hs (elemRightHalf_subset_elemInterval M i h)
  simp [elemTentDerivRaw, h1, h2]

private lemma memLp_elemTentDerivRaw {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N) (i : Fin N) :
    MemLp (elemTentDerivRaw M i) 2 (volume.restrict (Set.Ioo 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hmL : MeasurableSet (elemLeftHalf M i) := measurableSet_Ioo
  have hmR : MeasurableSet (elemRightHalf M i) := measurableSet_Ioo
  have hL : MemLp ((elemLeftHalf M i).indicator (fun _ : ℝ ↦ (1 : ℝ))) 2
      (volume.restrict (Set.Ioo 0 T)) :=
    (memLp_const (1 : ℝ)).indicator hmL.nullMeasurableSet
  have hR : MemLp ((elemRightHalf M i).indicator (fun _ : ℝ ↦ (1 : ℝ))) 2
      (volume.restrict (Set.Ioo 0 T)) :=
    (memLp_const (1 : ℝ)).indicator hmR.nullMeasurableSet
  exact (hL.const_mul (4 / M.elemLen i)).sub (hR.const_mul (4 / M.elemLen i))

private def elemTentDerivL2 {T : ℝ} (_hT : 0 < T) {N : ℕ} (M : TimeIntervalMesh T N)
    (i : Fin N) : L2Interval T :=
  (memLp_elemTentDerivRaw M i).toLp (elemTentDerivRaw M i)

private lemma coeFn_elemTentDerivL2 {T : ℝ} (_hT : 0 < T) {N : ℕ} (M : TimeIntervalMesh T N)
    (i : Fin N) :
    (elemTentDerivL2 _hT M i : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      elemTentDerivRaw M i :=
  MemLp.coeFn_toLp (memLp_elemTentDerivRaw M i)

private lemma integral_indicator_Ioo_tail {u v t T : ℝ} (_huv : u ≤ v) (hvT : v ≤ T)
    (htT : t ≤ T) :
    ∫ s in t..T, (Set.Ioo u v).indicator (fun _ : ℝ ↦ (1 : ℝ)) s = max 0 (v - max u t) := by
  rw [intervalIntegral.integral_of_le htT, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.Ioo_inter_Ioo, min_eq_left hvT, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Real.volume_Ioo, ENNReal.toReal_ofReal']
  simp [max_comm 0 (v - max u t)]

private lemma neg_integral_elemTentDerivRaw_eq {T : ℝ} {N : ℕ} (M : TimeIntervalMesh T N)
    (i : Fin N) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    -∫ s in t..T, elemTentDerivRaw M i s = elemTentRaw M i t := by
  have hint_l : IntervalIntegrable
      (fun s ↦ (4 / M.elemLen i) * (elemLeftHalf M i).indicator (fun _ : ℝ ↦ (1 : ℝ)) s)
      volume t T :=
    ((integrable_Ioo_indicator_one _ _).const_mul _).intervalIntegrable
  have hint_r : IntervalIntegrable
      (fun s ↦ (4 / M.elemLen i) * (elemRightHalf M i).indicator (fun _ : ℝ ↦ (1 : ℝ)) s)
      volume t T :=
    ((integrable_Ioo_indicator_one _ _).const_mul _).intervalIntegrable
  have ha_mid : M.nodes i.castSucc ≤ elemMid M i := (nodes_castSucc_lt_elemMid M i).le
  have hmid_b : elemMid M i ≤ M.nodes i.succ := (elemMid_lt_nodes_succ M i).le
  have hmid_T : elemMid M i ≤ T := hmid_b.trans (M.nodes_mem_Icc i.succ).2
  have hb_T : M.nodes i.succ ≤ T := (M.nodes_mem_Icc i.succ).2
  dsimp only [elemTentDerivRaw]
  rw [intervalIntegral.integral_sub hint_l hint_r, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  dsimp only [elemLeftHalf, elemRightHalf]
  rw [integral_indicator_Ioo_tail ha_mid hmid_T ht.2.le,
    integral_indicator_Ioo_tail hmid_b hb_T ht.2.le]
  change -((4 / M.elemLen i) * max 0 (elemMid M i - max (M.nodes i.castSucc) t) -
    (4 / M.elemLen i) * max 0 (M.nodes i.succ - max (elemMid M i) t)) = elemTentRaw M i t
  dsimp only [elemTentRaw]
  rcases le_or_gt t (M.nodes i.castSucc) with hta | hta
  · split_ifs with h1 h2
    · exfalso; linarith [hta, h1.1]
    · exfalso; linarith [hta, ha_mid, h2.1]
    · rw [max_eq_left hta, max_eq_left (hta.trans ha_mid),
        max_eq_right (sub_nonneg.mpr ha_mid), max_eq_right (sub_nonneg.mpr hmid_b)]
      dsimp only [elemMid]; ring
  · rcases le_or_gt t (elemMid M i) with htm | htm
    · split_ifs with h1 h2
      · rw [max_eq_right hta.le, max_eq_left htm, max_eq_right (sub_nonneg.mpr htm),
          max_eq_right (sub_nonneg.mpr hmid_b)]
        dsimp only [elemMid]; ring
      · exact absurd ⟨hta, htm⟩ h1
      · exact absurd ⟨hta, htm⟩ h1
    · rcases lt_or_ge t (M.nodes i.succ) with htb | htb
      · split_ifs with h1 h2
        · exfalso; linarith [htm, h1.2]
        · rw [max_eq_right hta.le, max_eq_right htm.le,
            max_eq_left (sub_nonpos.mpr htm.le), max_eq_right (sub_nonneg.mpr htb.le)]
          ring
        · exact absurd ⟨htm, htb⟩ h2
      · split_ifs with h1 h2
        · exfalso; linarith [htm, h1.2]
        · exfalso; linarith [htb, h2.2]
        · rw [max_eq_right hta.le, max_eq_right htm.le,
            max_eq_left (sub_nonpos.mpr htm.le), max_eq_left (sub_nonpos.mpr htb)]
          ring

private def elemTentH1RightZero {T : ℝ} (hT : 0 < T) {N : ℕ} (M : TimeIntervalMesh T N)
    (i : Fin N) : H1RightZero hT :=
  (H1RightZero.timeDeriv (hT := hT)).symm (elemTentDerivL2 hT M i)

private lemma coeFn_elemTentH1RightZero_val {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) (i : Fin N) :
    ((elemTentH1RightZero hT M i).val : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      elemTentRaw M i := by
  have hval : (elemTentH1RightZero hT M i).val = backwardVolterraL2 hT (elemTentDerivL2 hT M i) :=
    H1RightZero.timeDeriv_symm_val _
  filter_upwards [hval ▸ coeFn_backwardVolterraL2 hT (elemTentDerivL2 hT M i),
    ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  have hae : (elemTentDerivL2 hT M i : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioc 0 T)]
      elemTentDerivRaw M i := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact coeFn_elemTentDerivL2 hT M i
  have hcongr : ∫ s in t..T, (elemTentDerivL2 hT M i : ℝ → ℝ) s =
      ∫ s in t..T, elemTentDerivRaw M i s := by
    rw [intervalIntegral.integral_of_le ht_mem.2.le, intervalIntegral.integral_of_le ht_mem.2.le]
    exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc_left ht_mem.1.le) hae)
  rw [ht, hcongr, neg_integral_elemTentDerivRaw_eq M i ht_mem]

private lemma inner_elemTentDerivL2 {T : ℝ} (hT : 0 < T) {N : ℕ} (M : TimeIntervalMesh T N)
    (i j : Fin N) :
    ⟪elemTentDerivL2 hT M i, elemTentDerivL2 hT M j⟫_ℝ =
      if i = j then 16 / M.elemLen i else 0 := by
  rw [inner_l2Interval]
  have hae : (fun s ↦ (elemTentDerivL2 hT M j : ℝ → ℝ) s * (elemTentDerivL2 hT M i : ℝ → ℝ) s)
      =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun s ↦ elemTentDerivRaw M j s * elemTentDerivRaw M i s := by
    filter_upwards [coeFn_elemTentDerivL2 hT M i, coeFn_elemTentDerivL2 hT M j] with s h1 h2
    rw [h1, h2]
  rw [integral_congr_ae hae]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hdisj := disjoint_elemLeftHalf_elemRightHalf M i
    have hpt : (fun s ↦ elemTentDerivRaw M i s * elemTentDerivRaw M i s) =
        fun s ↦ (16 / (M.elemLen i) ^ 2) *
          ((elemLeftHalf M i).indicator (fun _ : ℝ ↦ (1 : ℝ)) s +
            (elemRightHalf M i).indicator (fun _ : ℝ ↦ (1 : ℝ)) s) := by
      ext s
      dsimp only [elemTentDerivRaw]
      by_cases hl : s ∈ elemLeftHalf M i <;> by_cases hr : s ∈ elemRightHalf M i
      · exact absurd hl (Set.disjoint_right.mp hdisj hr)
      · simp only [hl, hr, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
          mul_one, mul_zero, sub_zero, add_zero]
        ring
      · simp only [hl, hr, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
          mul_one, mul_zero, zero_sub, zero_add]
        ring
      · simp [hl, hr]
    rw [hpt, integral_const_mul]
    have hiL : IntegrableOn ((elemLeftHalf M i).indicator (fun _ : ℝ ↦ (1 : ℝ)))
        (Set.Ioo 0 T) volume :=
      (integrable_Ioo_indicator_one _ _).integrableOn
    have hiR : IntegrableOn ((elemRightHalf M i).indicator (fun _ : ℝ ↦ (1 : ℝ)))
        (Set.Ioo 0 T) volume :=
      (integrable_Ioo_indicator_one _ _).integrableOn
    rw [MeasureTheory.integral_add hiL hiR]
    have hvL : ∫ s in Set.Ioo 0 T, (elemLeftHalf M i).indicator (fun _ : ℝ ↦ (1 : ℝ)) s =
        M.elemLen i / 2 := by
      have hsub := (elemLeftHalf_subset_elemInterval M i).trans (M.elemInterval_subset_Ioo i)
      rw [elemLeftHalf, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, ← elemLeftHalf,
        Set.inter_eq_left.mpr hsub, elemLeftHalf, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (nodes_castSucc_lt_elemMid M i).le)]
      dsimp only [elemMid]; rw [TimeIntervalMesh.elemLen_def]; ring
    have hvR : ∫ s in Set.Ioo 0 T, (elemRightHalf M i).indicator (fun _ : ℝ ↦ (1 : ℝ)) s =
        M.elemLen i / 2 := by
      have hsub := (elemRightHalf_subset_elemInterval M i).trans (M.elemInterval_subset_Ioo i)
      rw [elemRightHalf, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, ← elemRightHalf,
        Set.inter_eq_left.mpr hsub, elemRightHalf, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (elemMid_lt_nodes_succ M i).le)]
      dsimp only [elemMid]; rw [TimeIntervalMesh.elemLen_def]; ring
    rw [hvL, hvR]
    field_simp [(M.elemLen_pos i).ne']
    ring
  · simp only [hij, ↓reduceIte]
    have hzero : (fun s ↦ elemTentDerivRaw M j s * elemTentDerivRaw M i s) = fun _ ↦ 0 := by
      ext s
      by_cases hsi : s ∈ M.elemInterval i
      · have hsj : s ∉ M.elemInterval j :=
          Set.disjoint_left.mp (M.pairwiseDisjoint_elemInterval hij) hsi
        rw [elemTentDerivRaw_eq_zero_of_notMem M j hsj, zero_mul]
      · rw [elemTentDerivRaw_eq_zero_of_notMem M i hsi, mul_zero]
    rw [hzero, integral_zero]

private lemma inner_elemTentVal_disjoint {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) {i j : Fin N} (hij : i ≠ j) :
    ⟪(elemTentH1RightZero hT M i).val, (elemTentH1RightZero hT M j).val⟫_ℝ = 0 := by
  rw [inner_l2Interval]
  have hae : (fun t ↦ ((elemTentH1RightZero hT M j).val : ℝ → ℝ) t *
      ((elemTentH1RightZero hT M i).val : ℝ → ℝ) t) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [coeFn_elemTentH1RightZero_val hT M i,
      coeFn_elemTentH1RightZero_val hT M j] with t h1 h2
    rw [h1, h2]
    by_cases hti : t ∈ M.elemInterval i
    · have htj : t ∉ M.elemInterval j :=
        Set.disjoint_left.mp (M.pairwiseDisjoint_elemInterval hij) hti
      rw [elemTentRaw_eq_zero_of_notMem M j htj, zero_mul]
    · rw [elemTentRaw_eq_zero_of_notMem M i hti, mul_zero]
  rw [integral_congr_ae hae, integral_zero]

private lemma norm_sq_elemTentVal_le {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) (i : Fin N) :
    ‖(elemTentH1RightZero hT M i).val‖ ^ 2 ≤ 4 * M.elemLen i := by
  rw [norm_sq_l2Interval]
  have hae : (fun t ↦ (((elemTentH1RightZero hT M i).val : ℝ → ℝ) t) ^ 2)
      =ᵐ[volume.restrict (Set.Ioo 0 T)] fun t ↦ (elemTentRaw M i t) ^ 2 := by
    filter_upwards [coeFn_elemTentH1RightZero_val hT M i] with t ht
    rw [ht]
  rw [integral_congr_ae hae]
  have hpt : (fun t ↦ (elemTentRaw M i t) ^ 2) ≤
      fun t ↦ (4 : ℝ) * (M.elemInterval i).indicator (fun _ : ℝ ↦ (1 : ℝ)) t := fun t ↦ by
    dsimp only
    by_cases hti : t ∈ M.elemInterval i
    · rw [Set.indicator_of_mem hti, mul_one]
      have h0 := elemTentRaw_nonneg M i t
      have h2 := elemTentRaw_le_two M i t
      nlinarith
    · rw [elemTentRaw_eq_zero_of_notMem M i hti, Set.indicator_of_notMem hti]
      norm_num
  have hint_l : IntegrableOn (fun t ↦ (elemTentRaw M i t) ^ 2) (Set.Ioo 0 T) volume :=
    ((Lp.memLp (elemTentH1RightZero hT M i).val).integrable_sq).congr hae
  have hint_r : IntegrableOn (fun t ↦ (4 : ℝ) * (M.elemInterval i).indicator (fun _ ↦ (1 : ℝ)) t)
      (Set.Ioo 0 T) volume := by
    rw [TimeIntervalMesh.elemInterval_def]
    exact ((integrable_Ioo_indicator_one _ _).const_mul 4).integrableOn
  refine (setIntegral_mono_on hint_l hint_r measurableSet_Ioo fun t _ ↦ hpt t).trans_eq ?_
  rw [MeasureTheory.integral_const_mul, TimeIntervalMesh.elemInterval_def,
    integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    ← TimeIntervalMesh.elemInterval_def, Set.inter_eq_left.mpr (M.elemInterval_subset_Ioo i),
    TimeIntervalMesh.elemInterval_def, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Real.volume_Ioo, ← TimeIntervalMesh.elemLen_def,
    ENNReal.toReal_ofReal (M.elemLen_pos i).le]

private lemma inner_piecewiseConstBasisL2_elemTentVal {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) (i j : Fin N) :
    ⟪piecewiseConstBasisL2 hT M j, (elemTentH1RightZero hT M i).val⟫_ℝ =
      if j = i then M.elemLen i else 0 := by
  rw [inner_l2Interval]
  have hae : (fun t ↦ ((elemTentH1RightZero hT M i).val : ℝ → ℝ) t *
      (piecewiseConstBasisL2 hT M j : ℝ → ℝ) t) =ᵐ[volume.restrict (Set.Ioo 0 T)]
      fun t ↦ elemTentRaw M i t * (M.elemInterval j).indicator (fun _ : ℝ ↦ (1 : ℝ)) t := by
    filter_upwards [coeFn_elemTentH1RightZero_val hT M i,
      coeFn_piecewiseConstBasisL2 hT M j] with t h1 h2
    rw [h1, h2]
  rw [integral_congr_ae hae]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte]
    have heq_ind : (fun t ↦ elemTentRaw M j t * (M.elemInterval j).indicator (fun _ ↦ (1 : ℝ)) t) =
        (M.elemInterval j).indicator (elemTentRaw M j) := by
      ext t
      by_cases ht : t ∈ M.elemInterval j <;> simp [ht]
    rw [heq_ind, TimeIntervalMesh.elemInterval_def, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, ← TimeIntervalMesh.elemInterval_def,
      Set.inter_eq_left.mpr (M.elemInterval_subset_Ioo j), TimeIntervalMesh.elemInterval_def,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (M.strictMono_nodes (Fin.castSucc_lt_succ (i := j))).le]
    let a := M.nodes j.castSucc; let b := M.nodes j.succ; let m := elemMid M j
    have ha_m : a ≤ m := (nodes_castSucc_lt_elemMid M j).le
    have hm_b : m ≤ b := (elemMid_lt_nodes_succ M j).le
    have hi1 : IntervalIntegrable (elemTentRaw M j) volume a m := by
      have hint_lin : IntervalIntegrable (fun t ↦ (4 / M.elemLen j) * (t - a)) volume a m :=
        (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a m
      refine hint_lin.congr_ae ?_
      change ∀ᵐ t ∂volume.restrict (Set.uIoc a m),
        (4 / M.elemLen j) * (t - a) = elemTentRaw M j t
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le ha_m]
      refine Eventually.of_forall fun t ht ↦ ?_
      dsimp only [elemTentRaw]
      split_ifs with h1 h2
      · rfl
      · exact absurd ⟨ht.1, ht.2⟩ h1
      · exact absurd ⟨ht.1, ht.2⟩ h1
    have hi2 : IntervalIntegrable (elemTentRaw M j) volume m b := by
      have hint_lin : IntervalIntegrable (fun t ↦ (4 / M.elemLen j) * (b - t)) volume m b :=
        (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable m b
      refine hint_lin.congr_ae ?_
      change ∀ᵐ t ∂volume.restrict (Set.uIoc m b),
        (4 / M.elemLen j) * (b - t) = elemTentRaw M j t
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hm_b]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton b)] with t htb ht_ioc
      dsimp only [elemTentRaw]
      split_ifs with h1 h2
      · exfalso; linarith [ht_ioc.1, h1.2]
      · rfl
      · exact absurd ⟨ht_ioc.1, lt_of_le_of_ne ht_ioc.2 htb⟩ h2
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hleft : ∫ t in a..m, elemTentRaw M j t = M.elemLen j / 2 := by
      have heq_l : ∫ t in a..m, elemTentRaw M j t =
          ∫ t in a..m, (4 / M.elemLen j) * (t - a) := by
        rw [intervalIntegral.integral_of_le ha_m, intervalIntegral.integral_of_le ha_m]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        dsimp only [elemTentRaw]
        split_ifs with h1 h2
        · rfl
        · exact absurd ⟨ht.1, ht.2⟩ h1
        · exact absurd ⟨ht.1, ht.2⟩ h1
      rw [heq_l]
      have hderiv : ∀ t ∈ Set.uIcc a m,
          HasDerivAt (fun x : ℝ ↦ (2 / M.elemLen j) * (x - a) ^ 2)
            ((4 / M.elemLen j) * (t - a)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ (x - a) ^ 2) (2 * (t - a) ^ 1 * 1) t :=
          ((hasDerivAt_id t).sub_const a).fun_pow 2
        convert h1.const_mul (2 / M.elemLen j) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a m)]
      have hma : m - a = M.elemLen j / 2 := by
        dsimp only [m, a, elemMid]; rw [TimeIntervalMesh.elemLen_def]; ring
      rw [sub_self, zero_pow two_ne_zero, mul_zero, sub_zero, hma]
      field_simp [(M.elemLen_pos j).ne']
    have hright : ∫ t in m..b, elemTentRaw M j t = M.elemLen j / 2 := by
      have heq_r : ∫ t in m..b, elemTentRaw M j t =
          ∫ t in m..b, (4 / M.elemLen j) * (b - t) := by
        rw [intervalIntegral.integral_of_le hm_b, intervalIntegral.integral_of_le hm_b,
          Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [elemTentRaw]
        split_ifs with h1 h2
        · exfalso; linarith [ht.1, h1.2]
        · rfl
        · exact absurd ht h2
      rw [heq_r]
      have hderiv : ∀ t ∈ Set.uIcc m b,
          HasDerivAt (fun x : ℝ ↦ -(2 / M.elemLen j) * (b - x) ^ 2)
            ((4 / M.elemLen j) * (b - t)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ b - x) (-1) t := by
          simpa using (hasDerivAt_const t b).fun_sub (hasDerivAt_id t)
        have h2 : HasDerivAt (fun x : ℝ ↦ (b - x) ^ 2) (2 * (b - t) ^ 1 * (-1)) t :=
          h1.fun_pow 2
        convert h2.const_mul (-(2 / M.elemLen j)) using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable m b)]
      have hbm : b - m = M.elemLen j / 2 := by
        dsimp only [m, b, elemMid]; rw [TimeIntervalMesh.elemLen_def]; ring
      rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_sub, hbm]
      field_simp [(M.elemLen_pos j).ne']
    rw [hleft, hright]
    ring
  · simp only [hji, ↓reduceIte]
    have hzero : (fun t ↦ elemTentRaw M i t *
        (M.elemInterval j).indicator (fun _ : ℝ ↦ (1 : ℝ)) t) = fun _ ↦ 0 := by
      ext t
      by_cases htj : t ∈ M.elemInterval j
      · have hti : t ∉ M.elemInterval i :=
          Set.disjoint_right.mp (M.pairwiseDisjoint_elemInterval (Ne.symm hji)) htj
        rw [elemTentRaw_eq_zero_of_notMem M i hti, zero_mul]
      · rw [Set.indicator_of_notMem htj, mul_zero]
    rw [hzero, integral_zero]

/-! ### 3. Discrete Inverse Inequalities on `(0, T)` and `\Sigma` -/

/-- Exact Pythagorean squared-norm identity in `[H^{1/2}_{,0}(\Sigma)]'` for functionals in
`L^2(\Sigma)`: `‖z‖_{[H^{1/2}_{,0}(\Sigma)]'}^2 = ‖z_0‖_{[H^{1/2}_{,0}(0, T)]'}^2 +
‖z_L‖_{[H^{1/2}_{,0}(0, T)]'}^2`. -/
theorem norm_sq_l2ToHHalfRightZeroSigmaDual {T : ℝ} (hT : 0 < T) (z : L2Sigma T) :
    ‖l2ToHHalfRightZeroSigmaDual hT z‖ ^ 2 =
      ‖l2ToHHalfRightZeroDual hT (WithLp.fst z)‖ ^ 2 +
        ‖l2ToHHalfRightZeroDual hT (WithLp.snd z)‖ ^ 2 := by
  let d₀ := l2ToHHalfRightZeroDual hT (WithLp.fst z)
  let dL := l2ToHHalfRightZeroDual hT (WithLp.snd z)
  refine le_antisymm ?_ ?_
  · have hbound : ‖l2ToHHalfRightZeroSigmaDual hT z‖ ≤ Real.sqrt (‖d₀‖ ^ 2 + ‖dL‖ ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun φ ↦ ?_
      rw [Real.norm_eq_abs, l2ToHHalfRightZeroSigmaDual_apply]
      have h1 : |⟪(WithLp.ofLp z).1, (WithLp.ofLp φ).1.val⟫_ℝ| ≤ ‖d₀‖ * ‖WithLp.fst φ‖ := by
        rw [WithLp.ofLp_fst z, WithLp.ofLp_fst φ, ← l2ToHHalfRightZeroDual_apply hT]
        exact (Real.norm_eq_abs _).symm.trans_le (d₀.le_opNorm (WithLp.fst φ))
      have h2 : |⟪(WithLp.ofLp z).2, (WithLp.ofLp φ).2.val⟫_ℝ| ≤ ‖dL‖ * ‖WithLp.snd φ‖ := by
        rw [WithLp.ofLp_snd z, WithLp.ofLp_snd φ, ← l2ToHHalfRightZeroDual_apply hT]
        exact (Real.norm_eq_abs _).symm.trans_le (dL.le_opNorm (WithLp.snd φ))
      have hcs : (‖d₀‖ * ‖WithLp.fst φ‖ + ‖dL‖ * ‖WithLp.snd φ‖) ^ 2 ≤
          (Real.sqrt (‖d₀‖ ^ 2 + ‖dL‖ ^ 2) * ‖φ‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), WithLp.prod_norm_sq_eq_of_L2 φ]
        change (‖d₀‖ * ‖WithLp.fst φ‖ + ‖dL‖ * ‖WithLp.snd φ‖) ^ 2 ≤
          (‖d₀‖ ^ 2 + ‖dL‖ ^ 2) * (‖WithLp.fst φ‖ ^ 2 + ‖WithLp.snd φ‖ ^ 2)
        nlinarith [sq_nonneg (‖d₀‖ * ‖WithLp.snd φ‖ - ‖dL‖ * ‖WithLp.fst φ‖)]
      exact ((abs_add_le _ _).trans (add_le_add h1 h2)).trans
        ((pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hcs)
    exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq (Real.sq_sqrt (by positivity))
  · let u₀ := (InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm d₀
    let uL := (InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm dL
    let φ : HHalfRightZeroSigma hT := WithLp.toLp 2 (u₀, uL)
    have hφ_sq : ‖φ‖ ^ 2 = ‖d₀‖ ^ 2 + ‖dL‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖u₀‖ ^ 2 + ‖uL‖ ^ 2 = _
      rw [(InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm.norm_map d₀,
        (InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm.norm_map dL]
    have heval : l2ToHHalfRightZeroSigmaDual hT z φ = ‖φ‖ ^ 2 := by
      rw [l2ToHHalfRightZeroSigmaDual_apply, WithLp.ofLp_fst z, WithLp.ofLp_snd z,
        ← l2ToHHalfRightZeroDual_apply hT (WithLp.fst z),
        ← l2ToHHalfRightZeroDual_apply hT (WithLp.snd z)]
      change d₀ ((InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm d₀) +
          dL ((InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm dL) = _
      rw [← InnerProductSpace.toDual_symm_apply, ← InnerProductSpace.toDual_symm_apply,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        (InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm.norm_map d₀,
        (InnerProductSpace.toDual ℝ (HHalfRightZero hT)).symm.norm_map dL, hφ_sq]
    rw [← hφ_sq]
    by_cases hφ0 : φ = 0
    · rw [hφ0, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
    · have hle : ‖φ‖ * ‖φ‖ ≤ ‖l2ToHHalfRightZeroSigmaDual hT z‖ * ‖φ‖ := by
        rw [← sq, ← heval]
        exact (le_abs_self _).trans
          ((Real.norm_eq_abs _).symm.trans_le ((l2ToHHalfRightZeroSigmaDual hT z).le_opNorm φ))
      exact pow_le_pow_left₀ (norm_nonneg _) (le_of_mul_le_mul_right hle (norm_pos_iff.mpr hφ0)) 2

private lemma inverse_ineq_piecewiseConstSubmoduleL2_elemLen {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) {hmin : ℝ} (hhmin : 0 < hmin)
    (hge : ∀ i : Fin N, hmin ≤ M.elemLen i)
    {v_h : L2Interval T} (hv : v_h ∈ piecewiseConstSubmoduleL2 hT M) :
    ‖v_h‖ ≤ Real.sqrt (8 / hmin) * ‖l2ToHHalfRightZeroDual hT v_h‖ := by
  rw [piecewiseConstSubmoduleL2_def, Submodule.mem_span_range_iff_exists_fun] at hv
  rcases hv with ⟨a, rfl⟩
  let v : L2Interval T := ∑ i : Fin N, a i • piecewiseConstBasisL2 hT M i
  let ψ : H1RightZero hT := ∑ i : Fin N, a i • elemTentH1RightZero hT M i
  let φ : HHalfRightZero hT := h1RightZeroToHHalf hT ψ
  have hv_sq : ‖v‖ ^ 2 = ∑ i : Fin N, a i ^ 2 * M.elemLen i := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [v]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    simp_rw [inner_smul_left, RCLike.conj_to_real, inner_smul_right,
      inner_piecewiseConstBasisL2 hT M]
    rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp only [↓reduceIte]; ring
  have hinner_v_ψ : ⟪v, ψ.val⟫_ℝ = ‖v‖ ^ 2 := by
    have hψ_val : ψ.val = ∑ i : Fin N, a i • (elemTentH1RightZero hT M i).val := by
      simp only [ψ, ← H1RightZero.coeL2_apply, map_sum, map_smul]
    rw [hψ_val, hv_sq]
    dsimp only [v]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    simp_rw [inner_smul_left, RCLike.conj_to_real, inner_smul_right,
      inner_piecewiseConstBasisL2_elemTentVal hT M]
    rw [Finset.sum_eq_single j (fun _ _ hij ↦ by simp [hij.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp only [↓reduceIte]; ring
  have hψ_val_sq : ‖ψ.val‖ ^ 2 ≤ 4 * ‖v‖ ^ 2 := by
    have hψ_val : ψ.val = ∑ i : Fin N, a i • (elemTentH1RightZero hT M i).val := by
      simp only [ψ, ← H1RightZero.coeL2_apply, map_sum, map_smul]
    rw [← real_inner_self_eq_norm_sq, hψ_val, sum_inner]
    have hsum : ∑ i : Fin N, ⟪a i • (elemTentH1RightZero hT M i).val,
        ∑ j : Fin N, a j • (elemTentH1RightZero hT M j).val⟫_ℝ =
        ∑ i : Fin N, a i ^ 2 * ‖(elemTentH1RightZero hT M i).val‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      simp_rw [inner_smul_left, RCLike.conj_to_real, inner_smul_right]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [inner_elemTentVal_disjoint hT M hji.symm, mul_zero, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), real_inner_self_eq_norm_sq]
      ring
    rw [hsum, hv_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc a i ^ 2 * ‖(elemTentH1RightZero hT M i).val‖ ^ 2
        ≤ a i ^ 2 * (4 * M.elemLen i) :=
          mul_le_mul_of_nonneg_left (norm_sq_elemTentVal_le hT M i) (sq_nonneg _)
      _ = 4 * (a i ^ 2 * M.elemLen i) := by ring
  have hψ_h1_sq : ‖ψ‖ ^ 2 ≤ (16 / hmin ^ 2) * ‖v‖ ^ 2 := by
    have hψ_deriv : ψ.derivVal = ∑ i : Fin N, a i • elemTentDerivL2 hT M i := by
      simp only [ψ, ← H1RightZero.timeDeriv_apply, map_sum, map_smul, elemTentH1RightZero,
        LinearIsometryEquiv.apply_symm_apply]
    rw [H1RightZero.norm_eq, ← real_inner_self_eq_norm_sq, hψ_deriv, sum_inner]
    have hsum : ∑ i : Fin N, ⟪a i • elemTentDerivL2 hT M i,
        ∑ j : Fin N, a j • elemTentDerivL2 hT M j⟫_ℝ =
        ∑ i : Fin N, a i ^ 2 * (16 / M.elemLen i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      simp_rw [inner_smul_left, RCLike.conj_to_real, inner_smul_right, inner_elemTentDerivL2 hT M]
      rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Ne.symm hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simp only [↓reduceIte]; ring
    rw [hsum, hv_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlen_pos : 0 < M.elemLen i := M.elemLen_pos i
    have hsq_le : hmin ^ 2 ≤ (M.elemLen i) ^ 2 := pow_le_pow_left₀ hhmin.le (hge i) 2
    have hdiv : 16 / M.elemLen i ≤ (16 / hmin ^ 2) * M.elemLen i := by
      rw [div_le_iff₀ hlen_pos, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hhmin)]
      nlinarith
    calc a i ^ 2 * (16 / M.elemLen i)
        ≤ a i ^ 2 * ((16 / hmin ^ 2) * M.elemLen i) :=
          mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
      _ = (16 / hmin ^ 2) * (a i ^ 2 * M.elemLen i) := by ring
  have hψ_val_norm : ‖ψ.val‖ ≤ 2 * ‖v‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp <| by
      rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]; exact hψ_val_sq
  have hψ_h1_norm : ‖ψ‖ ≤ (4 / hmin) * ‖v‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp <| by
      rw [mul_pow, div_pow, show (4 : ℝ) ^ 2 = 16 by norm_num]; exact hψ_h1_sq
  have hφ_sq : ‖φ‖ ^ 2 ≤ (8 / hmin) * ‖v‖ ^ 2 := by
    calc ‖φ‖ ^ 2 ≤ ‖ψ.val‖ * ‖ψ‖ := norm_sq_hHalfRightZero_le_mul_h1 hT ψ
      _ ≤ (2 * ‖v‖) * ((4 / hmin) * ‖v‖) :=
          mul_le_mul hψ_val_norm hψ_h1_norm (norm_nonneg _) (by positivity)
      _ = (8 / hmin) * ‖v‖ ^ 2 := by ring
  have hφ_norm : ‖φ‖ ≤ Real.sqrt (8 / hmin) * ‖v‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp <| by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hφ_sq
  by_cases hv0 : v = 0
  · change ‖v‖ ≤ Real.sqrt (8 / hmin) * ‖l2ToHHalfRightZeroDual hT v‖
    rw [hv0, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hpair : ‖v‖ ^ 2 ≤ ‖l2ToHHalfRightZeroDual hT v‖ * (Real.sqrt (8 / hmin) * ‖v‖) := by
      have h1 : ‖v‖ ^ 2 = l2ToHHalfRightZeroDual hT v φ := by
        rw [l2ToHHalfRightZeroDual_apply, h1RightZeroToHHalf_val, hinner_v_ψ]
      have h2 : |l2ToHHalfRightZeroDual hT v φ| ≤ ‖l2ToHHalfRightZeroDual hT v‖ * ‖φ‖ :=
        (Real.norm_eq_abs _).symm.trans_le ((l2ToHHalfRightZeroDual hT v).le_opNorm φ)
      calc ‖v‖ ^ 2 = l2ToHHalfRightZeroDual hT v φ := h1
        _ ≤ |l2ToHHalfRightZeroDual hT v φ| := le_abs_self _
        _ ≤ ‖l2ToHHalfRightZeroDual hT v‖ * ‖φ‖ := h2
        _ ≤ ‖l2ToHHalfRightZeroDual hT v‖ * (Real.sqrt (8 / hmin) * ‖v‖) :=
            mul_le_mul_of_nonneg_left hφ_norm (norm_nonneg _)
    have hmul : ‖v‖ * ‖v‖ ≤ (Real.sqrt (8 / hmin) * ‖l2ToHHalfRightZeroDual hT v‖) * ‖v‖ := by
      simpa only [sq, mul_assoc, mul_left_comm] using hpair
    exact le_of_mul_le_mul_right hmul hv_pos

private lemma sqrt_div_mul_eq_rpow {c h : ℝ} (_hc : 0 < c) (hh : 0 < h) :
    Real.sqrt (8 / (c * h)) = Real.sqrt (8 / c) * h ^ (-(1 / 2 : ℝ)) := by
  rw [show 8 / (c * h) = (8 / c) * h⁻¹ by ring, Real.sqrt_mul (by positivity),
    Real.sqrt_eq_rpow h⁻¹, Real.inv_rpow hh.le, ← Real.rpow_neg hh.le]

/-- **Discrete inverse inequality on `(0, T)` (`paper.tex:978`)**: for a quasi-uniform mesh `M`
with constant `c_{\mathrm{qu}} > 0` and maximal mesh size `h`, every `v_h \in S_h^0(0, T)`
satisfies
`‖v_h‖_{L^2(0, T)} \le \sqrt{8 / c_{\mathrm{qu}}} \, h^{-1/2} \, ‖v_h‖_{[H^{1/2}_{,0}(0, T)]'}`. -/
theorem inverse_ineq_piecewiseConstSubmoduleL2 {T : ℝ} (hT : 0 < T) {N : ℕ}
    (M : TimeIntervalMesh T N) {c_qu : ℝ} (hq : IsQuasiUniformMesh hT M c_qu)
    {v_h : L2Interval T} (hv : v_h ∈ piecewiseConstSubmoduleL2 hT M) :
    ‖v_h‖ ≤ Real.sqrt (8 / c_qu) *
      (M.maxMeshSize (M.numElem_pos hT)) ^ (-(1 / 2 : ℝ)) *
      ‖l2ToHHalfRightZeroDual hT v_h‖ := by
  let h := M.maxMeshSize (M.numElem_pos hT)
  have hh : 0 < h := M.maxMeshSize_pos (M.numElem_pos hT)
  have h1 := inverse_ineq_piecewiseConstSubmoduleL2_elemLen hT M (mul_pos hq.pos hh)
    hq.le_elemLen hv
  rwa [sqrt_div_mul_eq_rpow hq.pos hh] at h1

/-- **Discrete inverse inequality on `\Sigma` (`paper.tex:978`)**: for a globally quasi-uniform
mesh pair `(M₀, M_L)` with constant `c_{\mathrm{qu}} > 0` and maximal mesh size `h = \max(h_0,
h_L)`, every `v_h \in S_h^0(\Sigma)` satisfies
`‖v_h‖_{L^2(\Sigma)} \le \sqrt{8 / c_{\mathrm{qu}}} \, h^{-1/2} \,
‖v_h‖_{[H^{1/2}_{,0}(\Sigma)]'}`. -/
theorem inverse_ineq_piecewiseConstSubmoduleSigmaL2 {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) {c_qu : ℝ}
    (hq : IsQuasiUniformSigmaMesh hT M₀ ML c_qu)
    {v_h : L2Sigma T} (hv : v_h ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML) :
    ‖v_h‖ ≤ Real.sqrt (8 / c_qu) *
      (max (M₀.maxMeshSize (M₀.numElem_pos hT))
        (ML.maxMeshSize (ML.numElem_pos hT))) ^ (-(1 / 2 : ℝ)) *
      ‖l2ToHHalfRightZeroSigmaDual hT v_h‖ := by
  let h := max (M₀.maxMeshSize (M₀.numElem_pos hT)) (ML.maxMeshSize (ML.numElem_pos hT))
  have hh : 0 < h := lt_of_lt_of_le (M₀.maxMeshSize_pos _) (le_max_left _ _)
  obtain ⟨hc, h0, hL⟩ := hq
  obtain ⟨hv0, hvL⟩ := (mem_piecewiseConstSubmoduleSigmaL2_iff hT M₀ ML v_h).mp hv
  have hinv0 := inverse_ineq_piecewiseConstSubmoduleL2_elemLen hT M₀ (mul_pos hc hh) h0 hv0
  have hinvL := inverse_ineq_piecewiseConstSubmoduleL2_elemLen hT ML (mul_pos hc hh) hL hvL
  have hsq0 : ‖WithLp.fst v_h‖ ^ 2 ≤
      (8 / (c_qu * h)) * ‖l2ToHHalfRightZeroDual hT (WithLp.fst v_h)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hinv0 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hsqL : ‖WithLp.snd v_h‖ ^ 2 ≤
      (8 / (c_qu * h)) * ‖l2ToHHalfRightZeroDual hT (WithLp.snd v_h)‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hinvL 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  have hsq_sum : ‖v_h‖ ^ 2 ≤
      (Real.sqrt (8 / (c_qu * h)) * ‖l2ToHHalfRightZeroSigmaDual hT v_h‖) ^ 2 := by
    rw [norm_sq_l2Sigma, mul_pow, Real.sq_sqrt (by positivity),
      norm_sq_l2ToHHalfRightZeroSigmaDual hT v_h, mul_add]
    exact add_le_add hsq0 hsqL
  have hle : ‖v_h‖ ≤ Real.sqrt (8 / (c_qu * h)) * ‖l2ToHHalfRightZeroSigmaDual hT v_h‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq_sum
  rwa [sqrt_div_mul_eq_rpow hc hh] at hle

/-- Injectivity of the canonical pairing embedding `l2ToHHalfRightZeroSigmaDual hT`. -/
theorem l2ToHHalfRightZeroSigmaDual_injective {T : ℝ} (hT : 0 < T) :
    Function.Injective (l2ToHHalfRightZeroSigmaDual hT) := fun u v huv ↦ by
  have h1 : WithLp.fst u = WithLp.fst v := volterraL2_injective hT (by
    rw [← volterraSigma_fst, ← volterraSigma_fst,
      ← volterraHHalf_l2_fst_val, ← volterraHHalf_l2_fst_val, huv])
  have h2 : WithLp.snd u = WithLp.snd v := volterraL2_injective hT (by
    rw [← volterraSigma_snd, ← volterraSigma_snd,
      ← volterraHHalf_l2_snd_val, ← volterraHHalf_l2_snd_val, huv])
  exact WithLp.ofLp_injective (p := 2) (Prod.ext h1 h2)

/-- Membership in `piecewiseConstSpaceSigma hT M₀ ML` for an embedded `L^2(\Sigma)` function
is equivalent to membership in `piecewiseConstSubmoduleSigmaL2 hT M₀ ML`. -/
theorem l2ToHHalfRightZeroSigmaDual_mem_piecewiseConstSpaceSigma_iff {T : ℝ} (hT : 0 < T)
    {N₀ NL : ℕ} (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) (v_h : L2Sigma T) :
    l2ToHHalfRightZeroSigmaDual hT v_h ∈ piecewiseConstSpaceSigma hT M₀ ML ↔
      v_h ∈ piecewiseConstSubmoduleSigmaL2 hT M₀ ML := by
  constructor
  · intro hv
    rw [piecewiseConstSpaceSigma_def, Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, hc⟩
    have hmap : ∑ k : Fin (N₀ + NL), c k • piecewiseConstBasisDual hT M₀ ML k =
        l2ToHHalfRightZeroSigmaDual hT
          (∑ k : Fin (N₀ + NL), c k • piecewiseConstBasisSigmaL2 hT M₀ ML k) := by
      simp only [map_sum, map_smul, piecewiseConstBasisDual_def]
    rw [hmap] at hc
    have heq : ∑ k : Fin (N₀ + NL), c k • piecewiseConstBasisSigmaL2 hT M₀ ML k = v_h :=
      l2ToHHalfRightZeroSigmaDual_injective hT hc
    rw [piecewiseConstSubmoduleSigmaL2_def, Submodule.mem_span_range_iff_exists_fun]
    exact ⟨c, heq⟩
  · intro hv
    rw [piecewiseConstSubmoduleSigmaL2_def] at hv
    induction hv using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨k, rfl⟩
      rw [← piecewiseConstBasisDual_def]
      exact piecewiseConstBasisDual_mem_space hT M₀ ML k
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- **Discrete inverse inequality on `S_h^0(\Sigma) \subset [H^{1/2}_{,0}(\Sigma)]'`**:
`‖v_h‖_{L^2(\Sigma)} \le \sqrt{8 / c_{\mathrm{qu}}} \, h^{-1/2} \,
‖v_h‖_{[H^{1/2}_{,0}(\Sigma)]'}` for all `v_h \in L^2(\Sigma)` embedded in `S_h^0(\Sigma)`. -/
theorem inverse_ineq_piecewiseConstSpaceSigma {T : ℝ} (hT : 0 < T) {N₀ NL : ℕ}
    (M₀ : TimeIntervalMesh T N₀) (ML : TimeIntervalMesh T NL) {c_qu : ℝ}
    (hq : IsQuasiUniformSigmaMesh hT M₀ ML c_qu) {v_h : L2Sigma T}
    (hv : l2ToHHalfRightZeroSigmaDual hT v_h ∈ piecewiseConstSpaceSigma hT M₀ ML) :
    ‖v_h‖ ≤ Real.sqrt (8 / c_qu) *
      (max (M₀.maxMeshSize (M₀.numElem_pos hT))
        (ML.maxMeshSize (ML.numElem_pos hT))) ^ (-(1 / 2 : ℝ)) *
      ‖l2ToHHalfRightZeroSigmaDual hT v_h‖ :=
  inverse_ineq_piecewiseConstSubmoduleSigmaL2 hT M₀ ML hq
    ((l2ToHHalfRightZeroSigmaDual_mem_piecewiseConstSpaceSigma_iff hT M₀ ML v_h).mp hv)

end Papers.arxiv_2106_01646
