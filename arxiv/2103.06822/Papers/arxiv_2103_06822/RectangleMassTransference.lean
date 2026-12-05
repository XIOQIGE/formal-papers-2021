module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demi Allen, Baowei Wang, "A note on
   weighted simultaneous Diophantine approximation on manifolds", arXiv:2103.06822
   (arXiv:2103.06822v1), https://arxiv.org/abs/2103.06822, DOI:
   https://doi.org/10.5802/jtnb.1263. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Covering.RectangleUbiquity
public import PaperLib.MeasureTheory.Geometric.WeightedJarnikDim
public import Papers.arxiv_2103_06822.ManifoldPreparations

import PaperLib.MeasureTheory.Geometric.RectangleVitaliPacking
import Mathlib.Data.Nat.Nth
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Papers.arxiv_2103_06822.DyadicRectangles

/-!
# Wang--Wu Rectangle Mass Transference on Resonant and Rational Sets

This module establishes under standard Lean axioms the Wang--Wu rectangle-to-rectangle Mass
Transference Principle in `Fin d → ℝ` and `EuclideanSpace ℝ (Fin d)` for positive constants
`c, c' > 0` and nonnegative increments `t_i ≥ 0`, together with its resonant-set and rational
rectangle specializations in Demi Allen and Baowei Wang, *A note on weighted simultaneous
Diophantine approximation on manifolds* (`arXiv:2103.06822v1`,
`main.tex`, Section 2 `\label{rectangles mtp}` lines 274–292 and
Subsection 3.3 lines 483–495):

1. **Sequence theorem in `Fin d → ℝ`** (`le_dimH_ball_inter_limsup_openAxisRect`): translates a
   sub-ball into `[0, 1]^d`, perturbs `(a, t)` to `(a - η, t + 2η)` to absorb `c, c' > 0` via
   `le_dimH_ball_inter_limsup_openAxisRect_of_pos_shift`, and takes `η → 0⁺`.
2. **Resonant-set Mass Transference in `EuclideanSpace ℝ (Fin d)`**
   (`le_dimH_manifoldResonantApproxSet_of_volume_sdiff_eq_zero`): localizes in `interior U`,
   bijectively enumerates ball-hitting pairs in `N` via `Nat.nth` so `1 / q_k → 0`, and transfers
   `dimH` back along `EuclideanSpace.equiv`.
3. **Wang--Wu rational rectangle theorems (`\label{rectangles mtp}`)**
   (`le_dimH_rationalRectShrunkSet_of_volume_sdiff_eq_zero`, `le_dimH_rationalRectShrunkSet`,
   `le_dimH_rationalRectShrunkSet_pi`, `le_dimH_rationalRectShrunkSet_Icc`).

## Main declarations

- `Papers.«arxiv-2103.06822».le_dimH_ball_inter_limsup_openAxisRect`
- `Papers.«arxiv-2103.06822».inter_manifoldResonantApproxSet`,
  `Papers.«arxiv-2103.06822».le_dimH_manifoldResonantApproxSet_of_volume_sdiff_eq_zero`
- `Papers.«arxiv-2103.06822».rationalRectApproxSet_eq_manifoldResonantApproxSet`,
  `Papers.«arxiv-2103.06822».measurableSet_rationalRectApproxSet`,
  `Papers.«arxiv-2103.06822».volume_rationalRectApproxSet_univ_eq_zero_or_compl_eq_zero`,
  `Papers.«arxiv-2103.06822».le_dimH_rationalRectShrunkSet_of_volume_sdiff_eq_zero`,
  `Papers.«arxiv-2103.06822».le_dimH_rationalRectShrunkSet`,
  `Papers.«arxiv-2103.06822».le_dimH_rationalRectShrunkSet_pi`,
  `Papers.«arxiv-2103.06822».le_dimH_rationalRectShrunkSet_Icc`

## Source correspondence

- `main.tex` (`arXiv:2103.06822v1`): Section 2, Theorem
  `\label{rectangles mtp}` (lines 274–292), and Subsection 3.3 (lines 483–495).

## Formalization notes

In Section 2 (`\label{rectangles mtp}`, lines 274–292), the statement requires
`(interior U).Nonempty` (or `∀ i, (interior (U_coord i)).Nonempty` on product domains); see
`Papers.«arxiv-2103.06822».exists_compact_pos_volume_rationalRectShrunkSet_lt_wangWuDim` for
a positive-measure compact domain with empty interior and empty shrunk set.
-/

public section

namespace Papers.arxiv_2103_06822

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

/-! ### General Sequence Rectangle Mass Transference in `Fin d → ℝ` -/

section SequenceMassTransference

private lemma limsup_subset_of_eventually_subset {α : Type*} {A B : ℕ → Set α}
    (h : ∀ᶠ k in Filter.atTop, A k ⊆ B k) :
    Filter.limsup A Filter.atTop ⊆ Filter.limsup B Filter.atTop := fun x hx ↦ by
  rw [Filter.mem_limsup_iff_frequently_mem] at hx ⊢
  exact (hx.and_eventually h).mono fun _ ⟨hxA, hAB⟩ ↦ hAB hxA

private lemma preimage_add_right_limsup_openAxisRect {d : ℕ} (v : Fin d → ℝ)
    (y R : ℕ → Fin d → ℝ) :
    (· + v) ⁻¹' Filter.limsup (fun k ↦ openAxisRect (y k) (R k)) Filter.atTop =
      Filter.limsup (fun k ↦ openAxisRect (y k - v) (R k)) Filter.atTop := by
  ext x
  simp only [Set.mem_preimage, Filter.mem_limsup_iff_frequently_mem, mem_openAxisRect_iff,
    Pi.add_apply, Pi.sub_apply]
  refine Filter.frequently_congr (Filter.Eventually.of_forall fun k ↦ forall_congr' fun i ↦ ?_)
  rw [show x i + v i - y k i = x i - (y k i - v i) by ring]

private lemma wangWuDim_eq_inf'_min {d : ℕ} (hd : 1 ≤ d) (a t : Fin d → ℝ) :
    have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    wangWuDim a t = Finset.univ.inf' Finset.univ_nonempty fun l : Fin d ↦
      min (wangWuCandidate a t (a l)) (wangWuCandidate a t (a l + t l)) := by
  have hd0 : d ≠ 0 := by omega
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine le_antisymm
    (Finset.le_inf' Finset.univ_nonempty _ fun l _ ↦
      le_min (wangWuDim_le_candidate_apply a t l) (wangWuDim_le_candidate_add_apply a t l)) ?_
  simp only [wangWuDim_def, hd0, ↓reduceDIte, Finset.le_inf'_iff]
  intro A hA
  rcases Finset.mem_union.mp hA with h | h <;> rcases Finset.mem_image.mp h with ⟨l, -, rfl⟩
  · exact (Finset.inf'_le _ (Finset.mem_univ l)).trans (min_le_left _ _)
  · exact (Finset.inf'_le _ (Finset.mem_univ l)).trans (min_le_right _ _)

private lemma tendsto_finset_inf'_real {ι α : Type*} {l : Filter α} {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun x ↦ s.inf' hs fun i ↦ f i x) l (𝓝 (s.inf' hs g)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using hf i (Finset.mem_singleton_self i)
  | cons i t _ hne ih =>
    simp only [Finset.inf'_cons hne]
    exact (hf i (Finset.mem_cons_self i t)).min (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [tendsto_const_nhds]
  | cons i t _ ih =>
    simp only [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma tendsto_wangWuDim_perturb {d : ℕ} (hd : 1 ≤ d) {a t : Fin d → ℝ}
    (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i) :
    Filter.Tendsto (fun η : ℝ ↦ wangWuDim (fun i ↦ a i - η) (fun i ↦ t i + 2 * η))
      (𝓝[>] 0) (𝓝 (wangWuDim a t)) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let F : (ℝ → ℝ) → ℝ → ℝ := fun g η ↦
    ∑ j : Fin d, min 1 (max ((a j - η) / g η) (1 - (t j + 2 * η) / g η))
  have hF_tend : ∀ (g : ℝ → ℝ), Filter.Tendsto g (𝓝 0) (𝓝 (g 0)) → 0 < g 0 →
      Filter.Tendsto (F g) (𝓝 0) (𝓝 (wangWuCandidate a t (g 0))) := fun g hg hg0 ↦ by
    rw [wangWuCandidate_eq_sum_min_max hg0 ht]
    refine tendsto_finset_sum_real Finset.univ fun j _ ↦ ?_
    simpa using tendsto_const_nhds.min
      (((tendsto_const_nhds.sub tendsto_id).div hg hg0.ne').max
        (tendsto_const_nhds.sub ((tendsto_const_nhds.add
          (tendsto_const_nhds.mul tendsto_id)).div hg hg0.ne')))
  have htend_min : Filter.Tendsto
      (fun η : ℝ ↦ Finset.univ.inf' Finset.univ_nonempty fun l : Fin d ↦
        min (F (fun u ↦ a l - u) η) (F (fun u ↦ a l + t l + u) η))
      (𝓝[>] 0) (𝓝 (Finset.univ.inf' Finset.univ_nonempty fun l : Fin d ↦
        min (wangWuCandidate a t (a l)) (wangWuCandidate a t (a l + t l)))) := by
    refine tendsto_finset_inf'_real Finset.univ_nonempty fun l _ ↦ ?_
    have h1 := hF_tend (fun u ↦ a l - u) (tendsto_const_nhds.sub tendsto_id) (by linarith [ha l])
    have h2 := hF_tend (fun u ↦ a l + t l + u) (tendsto_const_nhds.add tendsto_id)
      (by linarith [ha l, ht l])
    simpa using (h1.min h2).mono_left nhdsWithin_le_nhds
  rw [wangWuDim_eq_inf'_min hd a t]
  refine htend_min.congr' ?_
  have ha_min : 0 < Finset.univ.inf' Finset.univ_nonempty a :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha i
  filter_upwards [Ioo_mem_nhdsGT ha_min] with η ⟨hη_pos, hη_lt⟩
  rw [wangWuDim_eq_inf'_min hd (fun i ↦ a i - η) (fun i ↦ t i + 2 * η)]
  refine Finset.inf'_congr Finset.univ_nonempty rfl fun l _ ↦ ?_
  have hal_pos : 0 < a l - η :=
    sub_pos.mpr (hη_lt.trans_le (Finset.inf'_le a (Finset.mem_univ l)))
  have ht'_nn : ∀ j : Fin d, 0 ≤ t j + 2 * η := fun j ↦ by linarith [ht j]
  rw [wangWuCandidate_eq_sum_min_max hal_pos ht'_nn,
    wangWuCandidate_eq_sum_min_max (by linarith [ha l, ht l] : 0 < (a l - η) + (t l + 2 * η))
      ht'_nn]
  simp only [F, show (a l - η) + (t l + 2 * η) = a l + t l + η by ring]

private lemma le_dimH_ball_inter_limsup_openAxisRect_perturbation {d : ℕ} (hd : 1 ≤ d)
    {a t : Fin d → ℝ} (ht : ∀ i, 0 ≤ t i) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    {y : ℕ → Fin d → ℝ} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0)) {x₀ : Fin d → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hB_sub : Metric.ball x₀ r₀ ⊆ Set.Icc (0 : Fin d → ℝ) 1)
    (hnull : volume (Metric.ball x₀ r₀ \
      Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ c * (r k) ^ (a i)))
        Filter.atTop) = 0)
    {η : ℝ} (hη_pos : 0 < η) (hη_lt : ∀ i, η < a i) :
    ENNReal.ofReal (wangWuDim (fun i ↦ a i - η) (fun i ↦ t i + 2 * η)) ≤
      dimH (Metric.ball x₀ r₀ ∩
        Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ c' * (r k) ^ (a i + t i)))
          Filter.atTop) := by
  let a' : Fin d → ℝ := fun i ↦ a i - η
  let t' : Fin d → ℝ := fun i ↦ t i + 2 * η
  have hrη_tend : Filter.Tendsto (fun k ↦ (r k) ^ η) Filter.atTop (𝓝 0) :=
    (by simpa [Real.zero_rpow hη_pos.ne'] using
      (Real.continuous_rpow_const hη_pos.le).tendsto 0 :
      Filter.Tendsto (fun u : ℝ ↦ u ^ η) (𝓝 0) (𝓝 0)).comp hr_tend
  have hev : ∀ᶠ k in Filter.atTop, (r k) ^ η < min c⁻¹ c' :=
    hrη_tend.eventually (gt_mem_nhds (lt_min (inv_pos.mpr hc) hc'))
  have hbase_sub :
      Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ c * (r k) ^ (a i))) Filter.atTop ⊆
        Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ (r k) ^ (a' i))) Filter.atTop := by
    refine limsup_subset_of_eventually_subset (hev.mono fun k hk ↦ openAxisRect_mono (y k)
      fun i ↦ ?_)
    have hmul_le : c * (r k) ^ η ≤ 1 := by
      simpa [mul_inv_cancel₀ hc.ne'] using
        mul_le_mul_of_nonneg_left (hk.le.trans (min_le_left _ _)) hc.le
    calc c * (r k) ^ (a i)
        = (c * (r k) ^ η) * (r k) ^ (a' i) := by
            dsimp only [a']; rw [mul_assoc, ← Real.rpow_add (hr_pos k)]; ring_nf
      _ ≤ 1 * (r k) ^ (a' i) :=
            mul_le_mul_of_nonneg_right hmul_le (Real.rpow_pos_of_pos (hr_pos k) _).le
      _ = (r k) ^ (a' i) := one_mul _
  have htgt_sub :
      Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ (r k) ^ (a' i + t' i))) Filter.atTop ⊆
        Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ c' * (r k) ^ (a i + t i)))
          Filter.atTop := by
    refine limsup_subset_of_eventually_subset (hev.mono fun k hk ↦ openAxisRect_mono (y k)
      fun i ↦ ?_)
    calc (r k) ^ (a' i + t' i)
        = (r k) ^ η * (r k) ^ (a i + t i) := by
            dsimp only [a', t']; rw [← Real.rpow_add (hr_pos k)]; ring_nf
      _ ≤ c' * (r k) ^ (a i + t i) :=
            mul_le_mul_of_nonneg_right (hk.le.trans (min_le_right _ _))
              (Real.rpow_pos_of_pos (hr_pos k) _).le
  exact (le_dimH_ball_inter_limsup_openAxisRect_of_pos_shift hd (fun i ↦ sub_pos.mpr (hη_lt i))
    (fun i ↦ by linarith [ht i]) hr_pos hr_tend hr₀ hB_sub
    (measure_mono_null (sdiff_subset_sdiff_right hbase_sub) hnull)).trans
    (dimH_mono (inter_subset_inter_right _ htgt_sub))

/-- **Wang--Wu rectangle-to-rectangle Mass Transference Principle in `Fin d → ℝ`**:
for `1 ≤ d`, positive base exponents `a_i > 0`, nonnegative shrinking increments `t_i ≥ 0`,
positive constants `c, c' > 0`, and radii `r_k > 0` with `r_k → 0`, if
`openAxisRect (y k) (fun i ↦ c * (r k) ^ a i)` covers `Metric.ball x₀ r₀` (`r₀ > 0`) up to
Lebesgue measure zero, then
`ENNReal.ofReal (wangWuDim a t) ≤ dimH (Metric.ball x₀ r₀ ∩ limsup ...)`. -/
theorem le_dimH_ball_inter_limsup_openAxisRect {d : ℕ} (hd : 1 ≤ d)
    {a t : Fin d → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    {y : ℕ → Fin d → ℝ} {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    {x₀ : Fin d → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hnull : MeasureTheory.volume (Metric.ball x₀ r₀ \
      Filter.limsup
        (fun k ↦ MeasureTheory.openAxisRect (y k) (fun i ↦ c * (r k) ^ (a i)))
        Filter.atTop) = 0) :
    ENNReal.ofReal (MeasureTheory.wangWuDim a t) ≤ dimH (Metric.ball x₀ r₀ ∩
      Filter.limsup
        (fun k ↦ MeasureTheory.openAxisRect (y k) (fun i ↦ c' * (r k) ^ (a i + t i)))
        Filter.atTop) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let r₁ : ℝ := min r₀ (1 / 4)
  have hr₁_pos : 0 < r₁ := lt_min hr₀ (by norm_num)
  have hr₁_le_r₀ : r₁ ≤ r₀ := min_le_left _ _
  have hr₁_le_q : r₁ ≤ 1 / 4 := min_le_right _ _
  let mid : Fin d → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let v : Fin d → ℝ := x₀ - mid
  have hB_pre : (· + v) ⁻¹' Metric.ball x₀ r₁ = Metric.ball mid r₁ := by
    ext z; simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm]
    rw [show z + v - x₀ = z - mid by dsimp only [v]; abel]
  have hB_sub_Icc : Metric.ball mid r₁ ⊆ Set.Icc (0 : Fin d → ℝ) 1 := fun z hz ↦ by
    have hcoord := (dist_pi_lt_iff hr₁_pos).mp (Metric.mem_ball.mp hz)
    simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      · have hi := abs_lt.mp (by simpa [Real.dist_eq, mid] using hcoord i); linarith
  have hnull_mid : volume (Metric.ball mid r₁ \
      Filter.limsup (fun k ↦ openAxisRect (y k - v) (fun i ↦ c * (r k) ^ (a i)))
        Filter.atTop) = 0 := by
    rw [← hB_pre, ← preimage_add_right_limsup_openAxisRect, ← Set.preimage_sdiff]
    exact (measurePreserving_add_right volume v).preimage_null
      (measure_mono_null (sdiff_subset_sdiff_left (Metric.ball_subset_ball hr₁_le_r₀)) hnull)
  let S_mid : Set (Fin d → ℝ) := Metric.ball mid r₁ ∩
    Filter.limsup (fun k ↦ openAxisRect (y k - v) (fun i ↦ c' * (r k) ^ (a i + t i)))
      Filter.atTop
  have hdim_mid_le : dimH S_mid ≤ dimH (Metric.ball x₀ r₀ ∩
      Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ c' * (r k) ^ (a i + t i)))
        Filter.atTop) := by
    rw [← (IsometryEquiv.addRight v).dimH_image S_mid]
    refine dimH_mono ?_
    rintro _ ⟨z, ⟨hzB, hzL⟩, rfl⟩
    have hzB' : z ∈ (· + v) ⁻¹' Metric.ball x₀ r₁ := hB_pre.symm ▸ hzB
    have hzL' : z ∈ (· + v) ⁻¹' Filter.limsup
        (fun k ↦ openAxisRect (y k) (fun i ↦ c' * (r k) ^ (a i + t i))) Filter.atTop :=
      (preimage_add_right_limsup_openAxisRect v y
        (fun k i ↦ c' * (r k) ^ (a i + t i))).symm ▸ hzL
    exact ⟨Metric.ball_subset_ball hr₁_le_r₀ hzB', hzL'⟩
  have ha_min : 0 < Finset.univ.inf' Finset.univ_nonempty a :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha i
  refine (le_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp
      (tendsto_wangWuDim_perturb hd ha ht)) ?_).trans hdim_mid_le
  filter_upwards [Ioo_mem_nhdsGT ha_min] with η ⟨hη_pos, hη_lt⟩
  exact le_dimH_ball_inter_limsup_openAxisRect_perturbation hd ht hc hc' hr_pos hr_tend
    hr₁_pos hB_sub_Icc hnull_mid hη_pos
    fun i ↦ hη_lt.trans_le (Finset.inf'_le a (Finset.mem_univ i))

end SequenceMassTransference

/-! ### Resonant-Set Mass Transference in `EuclideanSpace ℝ (Fin d)` -/

section ResonantMassTransference

/-- Intersecting `manifoldResonantApproxSet U N a c` on the left with a set `I` restricts the
ambient domain to `I ∩ U`. -/
@[simp]
theorem inter_manifoldResonantApproxSet {d : ℕ}
    (I U : Set (EuclideanSpace ℝ (Fin d))) (N : Set ((Fin d → ℤ) × ℕ))
    (a : Fin d → ℝ) (c : ℝ) :
    I ∩ manifoldResonantApproxSet U N a c = manifoldResonantApproxSet (I ∩ U) N a c := by
  ext x
  simp [and_assoc]

private lemma exists_bijective_nat_enum_of_infinite {α : Type*} [Countable α] {S : Set α}
    (hS : S.Infinite) :
    ∃ enum : ℕ → α, Function.Injective enum ∧ Set.range enum = S := by
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat α
  let p : ℕ → Prop := fun n ↦ n ∈ enc '' S
  have hM : (Set.ofPred p).Infinite := hS.image henc.injOn
  have hex : ∀ k : ℕ, ∃ x ∈ S, enc x = Nat.nth p k :=
    fun k ↦ Nat.nth_mem_of_infinite hM k
  choose enum henum_mem henum_eq using hex
  refine ⟨enum, fun k₁ k₂ hk ↦ (Nat.nth_strictMono hM).injective ?_,
    Set.Subset.antisymm (by rintro _ ⟨k, rfl⟩; exact henum_mem k) fun x hx ↦ ?_⟩
  · rw [← henum_eq k₁, ← henum_eq k₂, hk]
  · have hmem : enc x ∈ Set.range (Nat.nth p) := by
      rw [Nat.range_nth_of_infinite hM]; exact ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := hmem
    exact ⟨k, henc ((henum_eq k).trans hk)⟩

private lemma finite_resonant_bounded_den {d : ℕ}
    {N : Set ((Fin d → ℤ) × ℕ)} (hN_den : ∀ pq ∈ N, 1 ≤ pq.2)
    {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) {C : ℝ} (hC : 0 < C)
    (x₀ : Fin d → ℝ) {r₀ : ℝ} (hr₀ : 0 < r₀) (Q : ℕ) :
    {pq : (Fin d → ℤ) × ℕ |
      (pq ∈ N ∧ (openAxisRect (fun i ↦ (pq.1 i : ℝ) / (pq.2 : ℝ))
        (fun i ↦ C / (pq.2 : ℝ) ^ (a i)) ∩ Metric.ball x₀ r₀).Nonempty) ∧
      pq.2 ≤ Q}.Finite := by
  let box : ℕ → Set (Fin d → ℤ) := fun q ↦
    Set.univ.pi fun i : Fin d ↦
      Set.Icc ⌊(q : ℝ) * (x₀ i - r₀ - C)⌋ ⌈(q : ℝ) * (x₀ i + r₀ + C)⌉
  have hbox_fin : ∀ q : ℕ, (box q).Finite := fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  have hsub : {pq : (Fin d → ℤ) × ℕ |
      (pq ∈ N ∧ (openAxisRect (fun i ↦ (pq.1 i : ℝ) / (pq.2 : ℝ))
        (fun i ↦ C / (pq.2 : ℝ) ^ (a i)) ∩ Metric.ball x₀ r₀).Nonempty) ∧ pq.2 ≤ Q} ⊆
      ⋃ q ∈ Set.Iic Q, box q ×ˢ ({q} : Set ℕ) := by
    rintro ⟨p, q⟩ ⟨⟨hpqN, ⟨w, hw_rect, hw_ball⟩⟩, hqQ⟩
    have hq1 : 1 ≤ q := hN_den (p, q) hpqN
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    refine Set.mem_biUnion hqQ ⟨fun i _ ↦ ?_, rfl⟩
    have hwi_ball := abs_lt.mp (by
      simpa [Real.dist_eq] using (dist_pi_lt_iff hr₀).mp (Metric.mem_ball.mp hw_ball) i)
    have hrad_le : C / (q : ℝ) ^ (a i) ≤ C :=
      div_le_self hC.le (Real.one_le_rpow (Nat.one_le_cast.mpr hq1) (ha i).le)
    have hwi_rect := abs_lt.mp ((mem_openAxisRect_iff.mp hw_rect i).trans_le hrad_le)
    have hlo : (q : ℝ) * (x₀ i - r₀ - C) ≤ (p i : ℝ) := by
      have h := mul_lt_mul_of_pos_left (show x₀ i - r₀ - C < (p i : ℝ) / (q : ℝ) by linarith)
        hq_pos
      rw [mul_div_cancel₀ _ hq_pos.ne'] at h; exact h.le
    have hhi : (p i : ℝ) ≤ (q : ℝ) * (x₀ i + r₀ + C) := by
      have h := mul_lt_mul_of_pos_left (show (p i : ℝ) / (q : ℝ) < x₀ i + r₀ + C by linarith)
        hq_pos
      rw [mul_div_cancel₀ _ hq_pos.ne'] at h; exact h.le
    exact ⟨(Int.floor_mono hlo).trans_eq (Int.floor_intCast (p i)),
      (Int.ceil_intCast (p i)).symm.trans_le (Int.ceil_mono hhi)⟩
  exact ((Set.finite_Iic Q).biUnion fun q _ ↦
    (hbox_fin q).prod (Set.finite_singleton q)).subset hsub

private lemma mem_limsup_atTop_iff_infinite {α : Type*} {A : ℕ → Set α} {x : α} :
    x ∈ Filter.limsup A Filter.atTop ↔ {k : ℕ | x ∈ A k}.Infinite := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [Set.iInf_eq_iInter, Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion]
  refine ⟨fun h hfin ↦ ?_, fun hinf K ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hfin.bddAbove; obtain ⟨k, hk_ge, hxk⟩ := h (M + 1)
    exact absurd (hM hxk) (by omega)
  · by_contra! hnone
    exact hinf ((Finset.range K).finite_toSet.subset fun k hk ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr (by by_contra hle; exact hnone k (by omega) hk)))

/-- **Resonant-set Mass Transference Principle in `EuclideanSpace ℝ (Fin d)`**:
for `1 ≤ d`, `U ⊆ EuclideanSpace ℝ (Fin d)` with `(interior U).Nonempty`, `N ⊆ ℤ^d × ℕ` with
`1 ≤ pq.2`, `a_i > 0`, `t_i ≥ 0`, `c, c' > 0`, and
`volume (U \ manifoldResonantApproxSet U N a c) = 0`, we have
`ENNReal.ofReal (wangWuDim a t) ≤ dimH (manifoldResonantApproxSet U N (fun i ↦ a i + t i) c')`. -/
theorem le_dimH_manifoldResonantApproxSet_of_volume_sdiff_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_int : (interior U).Nonempty)
    {N : Set ((Fin d → ℤ) × ℕ)} (hN_den : ∀ pq ∈ N, 1 ≤ pq.2)
    {a t : Fin d → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hnull : MeasureTheory.volume (U \ manifoldResonantApproxSet U N a c) = 0) :
    ENNReal.ofReal (MeasureTheory.wangWuDim a t) ≤
      dimH (manifoldResonantApproxSet U N (fun i ↦ a i + t i) c') := by
  obtain ⟨z₀, hz₀⟩ := hU_int
  let eL : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  obtain ⟨r₀, hr₀, hB₀_int⟩ := Metric.isOpen_iff.mp
    (isOpen_interior.preimage eL.symm.continuous) z₀.ofLp hz₀
  let B₀ : Set (Fin d → ℝ) := Metric.ball z₀.ofLp r₀
  have hB₀_U : ∀ w ∈ B₀, (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) ∈ U :=
    fun w hw ↦ interior_subset (hB₀_int hw)
  let N₀ : Set ((Fin d → ℤ) × ℕ) := {pq ∈ N |
    (openAxisRect (fun i ↦ (pq.1 i : ℝ) / (pq.2 : ℝ))
      (fun i ↦ max c c' / (pq.2 : ℝ) ^ (a i)) ∩ B₀).Nonempty}
  have hhit_N₀ : ∀ w ∈ B₀,
      (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d)) ∈ manifoldResonantApproxSet U N a c →
      {pq : (Fin d → ℤ) × ℕ | pq ∈ N₀ ∧
        w ∈ openAxisRect (fun i ↦ (pq.1 i : ℝ) / (pq.2 : ℝ))
          (fun i ↦ c / (pq.2 : ℝ) ^ (a i))}.Infinite := by
    intro w hwB₀ hw_mem
    refine (mem_manifoldResonantApproxSet_iff.mp hw_mem).2.mono ?_
    rintro pq ⟨hpqN, hpq_box⟩
    refine ⟨⟨hpqN, ⟨w, fun i ↦ (hpq_box i).trans_le (div_le_div_of_nonneg_right (le_max_left c c')
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hN_den pq hpqN)) _).le), hwB₀⟩⟩, fun i ↦ hpq_box i⟩
  have hpre_null : volume ((WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
      (U \ manifoldResonantApproxSet U N a c)) = 0 :=
    (PiLp.volume_preserving_toLp (ι := Fin d)).preimage_null hnull
  have hN₀_inf : N₀.Infinite := fun hN₀_fin ↦ by
    have hB₀_sub : B₀ ⊆ (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
        (U \ manifoldResonantApproxSet U N a c) := fun w hwB₀ ↦
      ⟨hB₀_U w hwB₀, fun hw_mem ↦ (hhit_N₀ w hwB₀ hw_mem) (hN₀_fin.subset fun _ h ↦ h.1)⟩
    exact (Metric.isOpen_ball.measure_pos volume ⟨z₀.ofLp, Metric.mem_ball_self hr₀⟩).ne'
      (measure_mono_null hB₀_sub hpre_null)
  obtain ⟨enum, henum_inj, henum_range⟩ := exists_bijective_nat_enum_of_infinite hN₀_inf
  have henum_N₀ : ∀ k, enum k ∈ N₀ := fun k ↦ henum_range ▸ Set.mem_range_self k
  let y : ℕ → Fin d → ℝ := fun k i ↦ ((enum k).1 i : ℝ) / ((enum k).2 : ℝ)
  let r : ℕ → ℝ := fun k ↦ ((enum k).2 : ℝ)⁻¹
  have hr_pos : ∀ k, 0 < r k :=
    fun k ↦ inv_pos.mpr (Nat.cast_pos.mpr (hN_den (enum k) (henum_N₀ k).1))
  have hq_atTop : Filter.Tendsto (fun k ↦ (enum k).2) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro Q
    obtain ⟨K, hK⟩ := ((finite_resonant_bounded_den hN_den ha (hc.trans_le (le_max_left c c'))
      z₀.ofLp hr₀ Q).preimage henum_inj.injOn).bddAbove
    refine ⟨K + 1, fun k hk ↦ ?_⟩
    by_contra! hlt; exact absurd (hK ⟨henum_N₀ k, hlt.le⟩) (by omega)
  have hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hq_atTop)
  have hrad_eq : ∀ (κ : ℝ) (e : Fin d → ℝ) (k : ℕ) (i : Fin d),
      κ * (r k) ^ (e i) = κ / ((enum k).2 : ℝ) ^ (e i) := fun κ e k i ↦ by
    dsimp only [r]; rw [Real.inv_rpow (Nat.cast_nonneg _), div_eq_mul_inv]
  have hB₀_null : volume (B₀ \
      Filter.limsup (fun k ↦ openAxisRect (y k) (fun i ↦ c * (r k) ^ (a i)))
        Filter.atTop) = 0 := by
    have hsub : B₀ \ Filter.limsup
          (fun k ↦ openAxisRect (y k) (fun i ↦ c * (r k) ^ (a i))) Filter.atTop ⊆
        (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ⁻¹'
          (U \ manifoldResonantApproxSet U N a c) := by
      rintro w ⟨hwB₀, hw_not⟩
      refine ⟨hB₀_U w hwB₀, fun hw_mem ↦ hw_not (mem_limsup_atTop_iff_infinite.mpr ?_)⟩
      let S_w : Set ((Fin d → ℤ) × ℕ) := {pq | pq ∈ N₀ ∧
        w ∈ openAxisRect (fun i ↦ (pq.1 i : ℝ) / (pq.2 : ℝ)) (fun i ↦ c / (pq.2 : ℝ) ^ (a i))}
      have hpre_inf : (enum ⁻¹' S_w).Infinite := fun hfin ↦ (hhit_N₀ w hwB₀ hw_mem) <| by
        have himg : enum '' (enum ⁻¹' S_w) = S_w := by
          rw [Set.image_preimage_eq_inter_range, henum_range,
            Set.inter_eq_self_of_subset_left (show S_w ⊆ N₀ from fun _ h ↦ h.1)]
        change S_w.Finite; rw [← himg]; exact hfin.image enum
      refine hpre_inf.mono fun M hM i ↦ ?_
      dsimp only; rw [hrad_eq c a M i]; exact hM.2 i
    exact measure_mono_null hsub hpre_null
  have himg_sub : eL.symm '' (B₀ ∩ Filter.limsup
      (fun k ↦ openAxisRect (y k) (fun i ↦ c' * (r k) ^ (a i + t i))) Filter.atTop) ⊆
      manifoldResonantApproxSet U N (fun i ↦ a i + t i) c' := by
    rintro _ ⟨w, ⟨hwB₀, hw_lim⟩, rfl⟩
    refine mem_manifoldResonantApproxSet_iff.mpr ⟨hB₀_U w hwB₀, ?_⟩
    refine ((mem_limsup_atTop_iff_infinite.mp hw_lim).image henum_inj.injOn).mono ?_
    rintro _ ⟨k, hwk, rfl⟩
    refine ⟨(henum_N₀ k).1, fun i ↦ ?_⟩
    have hwi : |w i - y k i| < c' * (r k) ^ (a i + t i) := hwk i
    rw [hrad_eq c' (fun j ↦ a j + t j) k i] at hwi
    simpa [eL] using hwi
  calc ENNReal.ofReal (wangWuDim a t)
      ≤ dimH (B₀ ∩ Filter.limsup
          (fun k ↦ openAxisRect (y k) (fun i ↦ c' * (r k) ^ (a i + t i))) Filter.atTop) :=
        le_dimH_ball_inter_limsup_openAxisRect hd ha ht hc hc' hr_pos hr_tend hr₀ hB₀_null
    _ = dimH (eL.symm '' (B₀ ∩ Filter.limsup
          (fun k ↦ openAxisRect (y k) (fun i ↦ c' * (r k) ^ (a i + t i))) Filter.atTop)) :=
        (eL.symm.dimH_image _).symm
    _ ≤ dimH (manifoldResonantApproxSet U N (fun i ↦ a i + t i) c') := dimH_mono himg_sub

end ResonantMassTransference

/-! ### Wang--Wu Rational Rectangle Theorems (`\label{rectangles mtp}`) -/

section RationalRectangles

/-- `rationalRectApproxSet U a c` is the special case of `manifoldResonantApproxSet` over all
integer numerators and positive denominators `{pq | 1 ≤ pq.2}`. -/
theorem rationalRectApproxSet_eq_manifoldResonantApproxSet {n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin n))) (a : Fin n → ℝ) (c : ℝ) :
    rationalRectApproxSet U a c = manifoldResonantApproxSet U {pq | 1 ≤ pq.2} a c := by
  ext x; simp

/-- Whenever `U ⊆ EuclideanSpace ℝ (Fin n)` is measurable, `rationalRectApproxSet U a c` is Borel
measurable. -/
theorem measurableSet_rationalRectApproxSet {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : MeasurableSet U)
    (a : Fin n → ℝ) (c : ℝ) :
    MeasurableSet (rationalRectApproxSet U a c) := by
  rw [rationalRectApproxSet_eq_manifoldResonantApproxSet]
  exact measurableSet_manifoldResonantApproxSet hU {pq | 1 ≤ pq.2} a c

private def piRationalRectSet {n : ℕ} (a : Fin n → ℝ) (c : ℝ) : Set (Fin n → ℝ) :=
  {w | {pq : (Fin n → ℤ) × ℕ |
    1 ≤ pq.2 ∧ w ∈ openAxisRect (fun i ↦ (pq.1 i : ℝ) / (pq.2 : ℝ))
      (fun i ↦ c / (pq.2 : ℝ) ^ (a i))}.Infinite}

private lemma preimage_toLp_rationalRectApproxSet_univ {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
      rationalRectApproxSet Set.univ a c = piRationalRectSet a c := by
  ext w; simp [piRationalRectSet]

private lemma measurableSet_piRationalRectSet {n : ℕ} (a : Fin n → ℝ) (c : ℝ) :
    MeasurableSet (piRationalRectSet a c) := by
  rw [← preimage_toLp_rationalRectApproxSet_univ]
  exact (measurableSet_rationalRectApproxSet MeasurableSet.univ a c).preimage
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable

private lemma finite_rat_rect_vitali_three {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    {c : ℝ} (hc : 0 < c) :
    ∀ m : ℕ, ∀ I : Finset ((Fin n → ℤ) × ℕ), I.card ≤ m → (∀ pq ∈ I, 1 ≤ pq.2) →
      ∃ G ⊆ I,
        (G : Set ((Fin n → ℤ) × ℕ)).PairwiseDisjoint (fun pq ↦
          closedAxisRect (fun i ↦ (pq.1 i : ℝ) / (pq.2 : ℝ))
            (fun i ↦ c / (pq.2 : ℝ) ^ (a i))) ∧
        ⋃ pq ∈ I, closedAxisRect (fun i ↦ (pq.1 i : ℝ) / (pq.2 : ℝ))
            (fun i ↦ c / (pq.2 : ℝ) ^ (a i)) ⊆
          ⋃ g ∈ G, closedAxisRect (fun i ↦ (g.1 i : ℝ) / (g.2 : ℝ))
            ((3 : ℝ) • fun i ↦ c / (g.2 : ℝ) ^ (a i)) := by
  classical
  let cen : (Fin n → ℤ) × ℕ → Fin n → ℝ := fun pq i ↦ (pq.1 i : ℝ) / (pq.2 : ℝ)
  let rad : (Fin n → ℤ) × ℕ → Fin n → ℝ := fun pq i ↦ c / (pq.2 : ℝ) ^ (a i)
  intro m; induction m with
  | zero =>
    intro I hm _; obtain rfl := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
    exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  | succ m ih =>
    intro I hm hden; rcases I.eq_empty_or_nonempty with rfl | hIne
    · exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
    obtain ⟨pq₁, hpq₁I, hpq₁_min⟩ := Finset.exists_min_image I Prod.snd hIne
    let I' := I.filter fun pq ↦
      Disjoint (closedAxisRect (cen pq) (rad pq)) (closedAxisRect (cen pq₁) (rad pq₁))
    have hpq₁_not : pq₁ ∉ I' := fun hmem ↦ Set.disjoint_left.mp (Finset.mem_filter.mp hmem).2
      (self_mem_closedAxisRect fun i ↦ div_nonneg hc.le
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hden pq₁ hpq₁I)) _).le)
      (self_mem_closedAxisRect fun i ↦ div_nonneg hc.le
        (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hden pq₁ hpq₁I)) _).le)
    have hI'_card : I'.card ≤ m := by
      have h1 := Finset.card_le_card fun pq hpq ↦
        Finset.mem_erase.mpr ⟨ne_of_mem_of_not_mem hpq hpq₁_not, (Finset.mem_filter.mp hpq).1⟩
      have h2 := Finset.card_erase_of_mem hpq₁I; omega
    obtain ⟨G', hG'I', hG'disj, hG'cov⟩ :=
      ih I' hI'_card fun pq hpq ↦ hden pq (Finset.mem_filter.mp hpq).1
    refine ⟨insert pq₁ G',
      Finset.insert_subset_iff.mpr ⟨hpq₁I, hG'I'.trans (Finset.filter_subset _ _)⟩,
      Finset.coe_insert pq₁ G' ▸ hG'disj.insert
        fun g hg _ ↦ ((Finset.mem_filter.mp (hG'I' hg)).2).symm,
      Set.iUnion₂_subset fun pq hpq x hx ↦ ?_⟩
    by_cases hpq' : pq ∈ I'
    · exact (Set.iUnion₂_subset fun g hg z hz ↦
        Set.mem_iUnion₂.mpr ⟨g, Finset.mem_insert_of_mem hg, hz⟩)
        (hG'cov (Set.mem_biUnion hpq' hx))
    · obtain ⟨z, hz_pq, hz_pq₁⟩ :=
        Set.not_disjoint_iff.mp fun hd ↦ hpq' (Finset.mem_filter.mpr ⟨hpq, hd⟩)
      refine Set.mem_iUnion₂.mpr
        ⟨pq₁, Finset.mem_insert_self _ _, mem_closedAxisRect_iff.mpr fun i ↦ ?_⟩
      have hq₁_pos : (0 : ℝ) < (pq₁.2 : ℝ) := Nat.cast_pos.mpr (hden pq₁ hpq₁I)
      have hrad_le : rad pq i ≤ rad pq₁ i := div_le_div_of_nonneg_left hc.le
        (Real.rpow_pos_of_pos hq₁_pos _)
        (Real.rpow_le_rpow hq₁_pos.le (Nat.cast_le.mpr (hpq₁_min pq hpq)) (ha i).le)
      have := abs_le.mp (mem_closedAxisRect_iff.mp hx i)
      have := abs_le.mp (mem_closedAxisRect_iff.mp hz_pq i)
      have := abs_le.mp (mem_closedAxisRect_iff.mp hz_pq₁ i)
      rw [Pi.smul_apply, smul_eq_mul, abs_le]; constructor <;> linarith

private lemma exists_ball_margin_of_isCompact_subset_isOpen {α : Type*} [PseudoMetricSpace α]
    {K W : Set α} (hK : IsCompact K) (hKne : K.Nonempty) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, Metric.ball y δ ⊆ W := by
  classical
  have hrad : ∀ x : K, ∃ r : ℝ, 0 < r ∧ Metric.ball x.1 r ⊆ W :=
    fun x ↦ Metric.isOpen_iff.mp hW x.1 (hKW x.2)
  choose rad hrad_pos hrad_sub using hrad
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (rad x / 2))
    (fun _ ↦ Metric.isOpen_ball) fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hrad_pos ⟨y, hy⟩))⟩
  have hF_ne : F.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hKne
    obtain ⟨x, hxF, _⟩ := Set.mem_iUnion₂.mp (hF_cov hy₀)
    exact ⟨x, hxF⟩
  refine ⟨F.inf' hF_ne (fun x ↦ rad x / 2),
    (Finset.lt_inf'_iff hF_ne).mpr fun x _ ↦ half_pos (hrad_pos x), fun y hy z hz ↦ ?_⟩
  obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF_cov hy)
  have hδ_le : F.inf' hF_ne (fun u ↦ rad u / 2) ≤ rad x / 2 := Finset.inf'_le _ hxF
  exact hrad_sub x (Metric.mem_ball.mpr ((dist_triangle z y x.1).trans_lt
    (by linarith [Metric.mem_ball.mp hz, Metric.mem_ball.mp hyx])))

private lemma volume_piRationalRectSet_sdiff_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    MeasureTheory.volume (piRationalRectSet a c₁ \ piRationalRectSet a c₂) = 0 := by
  rcases le_or_gt c₁ c₂ with hle | hgt
  · have hsub : piRationalRectSet a c₁ ⊆ piRationalRectSet a c₂ := fun w hw ↦ by
      refine hw.mono ?_
      rintro pq ⟨hq, hpq⟩
      exact ⟨hq, mem_openAxisRect_iff.mpr fun i ↦ (mem_openAxisRect_iff.mp hpq i).trans_le
        (div_le_div_of_nonneg_right hle (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hq) _).le)⟩
    rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  let cen : (Fin n → ℤ) × ℕ → Fin n → ℝ := fun pq i ↦ (pq.1 i : ℝ) / (pq.2 : ℝ)
  let A : ℕ → Set (Fin n → ℝ) := fun N ↦
    ⋃ pq ∈ {pq : (Fin n → ℤ) × ℕ | N + 1 ≤ pq.2},
      openAxisRect (cen pq) (fun i ↦ c₂ / (pq.2 : ℝ) ^ (a i))
  have hA_open : ∀ N, IsOpen (A N) := fun _ ↦ isOpen_biUnion fun _ _ ↦ isOpen_openAxisRect _ _
  have hInter_sub : (⋂ N : ℕ, A N) ⊆ piRationalRectSet a c₂ := by
    intro w hw; rw [piRationalRectSet, Set.mem_ofPred_eq]; intro hfin
    obtain ⟨B, hB⟩ := (hfin.image Prod.snd).bddAbove
    obtain ⟨pq, hpqN, hwpq⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hw B)
    have hpqN' : B + 1 ≤ pq.2 := hpqN
    have hpqB : pq.2 ≤ B := hB ⟨pq, ⟨Nat.one_le_of_lt hpqN', hwpq⟩, rfl⟩
    omega
  have hsdiff_cov : piRationalRectSet a c₁ \ piRationalRectSet a c₂ ⊆
      ⋃ N : ℕ, ⋃ M : ℕ,
        (Metric.ball (0 : Fin n → ℝ) ((M : ℝ) + 1) ∩ piRationalRectSet a c₁) \ A N := by
    rintro w ⟨hw₁, hw₂⟩
    have hw_not_inter : w ∉ ⋂ N : ℕ, A N := fun h ↦ hw₂ (hInter_sub h)
    rw [Set.mem_iInter, not_forall] at hw_not_inter
    obtain ⟨N, hwN⟩ := hw_not_inter
    obtain ⟨M, hM⟩ := exists_nat_gt (dist w 0)
    exact Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨M, ⟨⟨Metric.mem_ball.mpr
      (hM.trans (by linarith)), hw₁⟩, hwN⟩⟩⟩
  refine measure_mono_null hsdiff_cov (measure_iUnion_null fun N ↦ measure_iUnion_null fun M ↦ ?_)
  let B_M : Set (Fin n → ℝ) := Metric.ball 0 ((M : ℝ) + 1)
  let S : Set (Fin n → ℝ) := (B_M ∩ piRationalRectSet a c₁) \ A N
  have hS_meas : MeasurableSet S :=
    (Metric.isOpen_ball.measurableSet.inter (measurableSet_piRationalRectSet a c₁)).diff
      (hA_open N).measurableSet
  have hS_fin : volume S < ⊤ := (measure_mono (Set.sdiff_subset.trans
    (Set.inter_subset_left.trans Metric.ball_subset_closedBall))).trans_lt
    (isCompact_closedBall (0 : Fin n → ℝ) ((M : ℝ) + 1)).measure_lt_top
  by_contra hS_ne
  obtain ⟨K, hKS, hK_cpt, hK_gt⟩ := hS_meas.exists_lt_isCompact
    (ENNReal.half_lt_self hS_ne hS_fin.ne)
  have hK_pos : 0 < volume K := (ENNReal.half_pos hS_ne).trans hK_gt
  have hK_ne : K.Nonempty := nonempty_of_measure_ne_zero hK_pos.ne'
  let θ : ℝ := (c₂ / (3 * c₁)) ^ n
  have hθ_pos : 0 < θ := pow_pos (div_pos hc₂ (by positivity)) n
  let ε : ℝ≥0∞ := ENNReal.ofReal (θ / 2) * volume K
  have hε_ne : ε ≠ 0 :=
    (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hθ_pos)).ne' hK_pos.ne').ne'
  obtain ⟨W, hKW, hW_open, hW_lt⟩ :=
    hK_cpt.exists_isOpen_lt_add (μ := MeasureTheory.volume) hε_ne
  have hWK_lt : volume (W \ K) < ε :=
    measure_sdiff_lt_of_lt_add hK_cpt.isClosed.nullMeasurableSet hKW hK_cpt.measure_lt_top.ne hW_lt
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    exists_ball_margin_of_isCompact_subset_isOpen hK_cpt hK_ne hW_open hKW
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let a₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty a
  have ha₀_pos : 0 < a₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ ha i
  let N₁ : ℕ := max (N + 1) (⌈(2 * c₁ / δ) ^ (1 / a₀)⌉₊ + 1)
  have hrad_lt_δ : ∀ q : ℕ, N₁ ≤ q → ∀ i : Fin n, 2 * c₁ / (q : ℝ) ^ (a i) < δ := by
    intro q hq i
    have hq1 : 1 ≤ q := (Nat.succ_le_succ (Nat.zero_le N)).trans ((le_max_left _ _).trans hq)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hgt_ceil : (2 * c₁ / δ) ^ (1 / a₀) < (q : ℝ) :=
      (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_right _ _).trans hq)))
    have hpow_gt : 2 * c₁ / δ < (q : ℝ) ^ a₀ := by
      have h := Real.rpow_lt_rpow (by positivity) hgt_ceil ha₀_pos
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel ha₀_pos.ne', Real.rpow_one] at h
    have hqa_ge : (q : ℝ) ^ a₀ ≤ (q : ℝ) ^ (a i) :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hq1)
        (Finset.inf'_le a (Finset.mem_univ i))
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos hq_pos _)).mpr
      (((div_lt_iff₀ hδ_pos).mp (hpow_gt.trans_le hqa_ge)).trans_eq (mul_comm _ _))
  let P : Set ((Fin n → ℤ) × ℕ) := {pq | N₁ ≤ pq.2 ∧
    (openAxisRect (cen pq) (fun i ↦ c₁ / (pq.2 : ℝ) ^ (a i)) ∩ K).Nonempty}
  have hK_cov_P : K ⊆ ⋃ pq : P,
      openAxisRect (cen pq.1) (fun i ↦ c₁ / (pq.1.2 : ℝ) ^ (a i)) := by
    intro y hyK
    have hyS := hKS hyK
    have hyB : y ∈ B_M := hyS.1.1
    have hy₁ : y ∈ piRationalRectSet a c₁ := hyS.1.2
    have hfin_low := finite_resonant_bounded_den (N := {pq | 1 ≤ pq.2}) (fun _ h ↦ h) ha hc₁
      0 (by positivity : (0 : ℝ) < (M : ℝ) + 1) N₁
    have hnot_sub : ¬ {pq : (Fin n → ℤ) × ℕ | 1 ≤ pq.2 ∧
        y ∈ openAxisRect (cen pq) (fun i ↦ c₁ / (pq.2 : ℝ) ^ (a i))} ⊆
        {pq | (pq ∈ {pq : (Fin n → ℤ) × ℕ | 1 ≤ pq.2} ∧
          (openAxisRect (cen pq) (fun i ↦ c₁ / (pq.2 : ℝ) ^ (a i)) ∩ B_M).Nonempty) ∧
          pq.2 ≤ N₁} := fun hsub ↦ hy₁ (hfin_low.subset hsub)
    rw [Set.not_subset] at hnot_sub
    obtain ⟨pq, ⟨hq1, hypq⟩, hnot_low⟩ := hnot_sub
    have hq_gt : N₁ < pq.2 := by
      by_contra hle; exact hnot_low ⟨⟨hq1, ⟨y, hypq, hyB⟩⟩, not_lt.mp hle⟩
    exact Set.mem_iUnion.mpr ⟨⟨pq, hq_gt.le, ⟨y, hypq, hyK⟩⟩, hypq⟩
  classical
  obtain ⟨F_P, hFP_cov⟩ := hK_cpt.elim_finite_subcover
    (fun pq : P ↦ openAxisRect (cen pq.1) (fun i ↦ c₁ / (pq.1.2 : ℝ) ^ (a i)))
    (fun _ ↦ isOpen_openAxisRect _ _) hK_cov_P
  let I : Finset ((Fin n → ℤ) × ℕ) := F_P.image Subtype.val
  have hI_P : ∀ pq ∈ I, pq ∈ P := by
    rintro _ hpq; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hpq; exact u.2
  have hI_den : ∀ pq ∈ I, 1 ≤ pq.2 := fun pq hpq ↦
    (Nat.succ_le_succ (Nat.zero_le N)).trans ((le_max_left _ _).trans (hI_P pq hpq).1)
  obtain ⟨G, hGI, hG_disj, hG_cov⟩ := finite_rat_rect_vitali_three a ha hc₁ I.card I le_rfl hI_den
  have hK_sub_G : K ⊆ ⋃ g ∈ G,
      closedAxisRect (cen g) ((3 : ℝ) • fun i ↦ c₁ / (g.2 : ℝ) ^ (a i)) := by
    refine (hFP_cov.trans ?_).trans hG_cov
    rintro x hx; obtain ⟨u, hu, hxu⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_biUnion (Finset.mem_image_of_mem Subtype.val hu)
      (openAxisRect_subset_closedAxisRect _ _ hxu)
  let mass : ℝ := ∑ g ∈ G, ∏ i : Fin n, ((g.2 : ℝ) ^ (a i))⁻¹
  have hK_le : volume K ≤ ENNReal.ofReal ((6 * c₁) ^ n * mass) := by
    refine (measure_mono hK_sub_G).trans ((measure_biUnion_finset_le G _).trans ?_)
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun g _ ↦ mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    refine Finset.sum_le_sum fun g hg ↦ ?_
    have hg_pos : ∀ i, 0 ≤ ((3 : ℝ) • fun i ↦ c₁ / (g.2 : ℝ) ^ (a i)) i := fun i ↦
      mul_nonneg (by norm_num) (div_nonneg hc₁.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    rw [volume_closedAxisRect (cen g) hg_pos]
    refine le_of_eq (congr_arg ENNReal.ofReal ?_)
    simp_rw [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, ← mul_assoc, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h6 : (6 * c₁) ^ n = (2 : ℝ) ^ n * (3 : ℝ) ^ n * c₁ ^ n := by
      rw [← mul_pow, ← mul_pow]; ring_nf
    rw [h6]; ring
  have hcore_disj : (G : Set ((Fin n → ℤ) × ℕ)).PairwiseDisjoint
      (fun g ↦ openAxisRect (cen g) (fun i ↦ c₂ / (g.2 : ℝ) ^ (a i))) :=
    hG_disj.mono fun g ↦ (openAxisRect_mono (cen g) fun i ↦ div_le_div_of_nonneg_right hgt.le
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans (openAxisRect_subset_closedAxisRect _ _)
  have hcore_sub_WK : (⋃ g ∈ G, openAxisRect (cen g) (fun i ↦ c₂ / (g.2 : ℝ) ^ (a i))) ⊆
      W \ K := by
    refine Set.iUnion₂_subset fun g hg z hz ↦ ?_
    have hgP := hI_P g (hGI hg)
    obtain ⟨y, hyg, hyK⟩ := hgP.2
    have hdist : dist z y < δ := by
      refine (dist_pi_lt_iff hδ_pos).mpr fun i ↦ ?_
      rw [Real.dist_eq]
      obtain ⟨hz₁_lo, hz₁_hi⟩ := abs_lt.mp ((mem_openAxisRect_iff.mp hz i).trans
        (div_lt_div_of_pos_right hgt
          (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hI_den g (hGI hg))) _)))
      obtain ⟨hy₁_lo, hy₁_hi⟩ := abs_lt.mp (mem_openAxisRect_iff.mp hyg i)
      have hbd := hrad_lt_δ g.2 hgP.1 i
      rw [mul_div_assoc] at hbd
      rw [abs_lt]; constructor <;> linarith
    refine ⟨hδ_sub y hyK (Metric.mem_ball.mpr hdist), fun hzK ↦ (hKS hzK).2 ?_⟩
    exact Set.mem_iUnion₂.mpr ⟨g, (le_max_left _ _).trans hgP.1, hz⟩
  have hWK_ge : ENNReal.ofReal ((2 * c₂) ^ n * mass) ≤ volume (W \ K) := by
    refine le_trans ?_ (measure_mono hcore_sub_WK)
    rw [measure_biUnion_finset hcore_disj (fun _ _ ↦ measurableSet_openAxisRect _ _),
      Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun g _ ↦ mul_nonneg (by positivity)
        (Finset.prod_nonneg fun i _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))]
    refine le_of_eq (Finset.sum_congr rfl fun g _ ↦ ?_)
    rw [volume_openAxisRect (cen g) fun i ↦
      div_nonneg hc₂.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    congr 1
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    ring
  have hθ_K_le : ENNReal.ofReal θ * volume K ≤ ENNReal.ofReal ((2 * c₂) ^ n * mass) := by
    calc ENNReal.ofReal θ * volume K
        ≤ ENNReal.ofReal θ * ENNReal.ofReal ((6 * c₁) ^ n * mass) :=
          mul_le_mul_of_nonneg_left hK_le zero_le
      _ = ENNReal.ofReal ((2 * c₂) ^ n * mass) := by
          rw [← ENNReal.ofReal_mul hθ_pos.le]; congr 1
          dsimp only [θ]; rw [div_pow]
          have hc₁_ne : (3 * c₁) ^ n ≠ 0 := pow_ne_zero n (by positivity)
          have h6 : (6 * c₁) ^ n = (2 : ℝ) ^ n * (3 * c₁) ^ n := by rw [← mul_pow]; ring_nf
          rw [h6]; field_simp [hc₁_ne]; ring
  have hε_lt : ε < ENNReal.ofReal θ * volume K := by
    dsimp only [ε]
    rw [mul_comm, mul_comm (ENNReal.ofReal θ)]
    exact ENNReal.mul_lt_mul_right hK_pos.ne' hK_cpt.measure_lt_top.ne
      ((ENNReal.ofReal_lt_ofReal_iff hθ_pos).mpr (half_lt_self hθ_pos))
  exact not_lt_of_ge (hθ_K_le.trans hWK_ge) (hWK_lt.trans hε_lt)

private lemma exists_ball_compl_piRationalRectSet_lt {n : ℕ} {a : Fin n → ℝ} {c η : ℝ}
    (hη : 0 < η) (hpos : 0 < MeasureTheory.volume (piRationalRectSet a c)) :
    ∃ (x₀ : Fin n → ℝ) (r : ℝ), 0 < r ∧ r ≤ 1 / 2 ∧
      MeasureTheory.volume ((piRationalRectSet a c)ᶜ ∩ Metric.ball x₀ r) <
        ENNReal.ofReal η * MeasureTheory.volume (Metric.ball x₀ r) := by
  by_contra! hall
  have hball_zero : ∀ m : ℕ,
      volume (Metric.ball (0 : Fin n → ℝ) ((m : ℝ) + 1) ∩ piRationalRectSet a c) = 0 := by
    intro m
    let B : Set (Fin n → ℝ) := Metric.ball 0 ((m : ℝ) + 1)
    let μ : Measure (Fin n → ℝ) := volume.restrict B
    have hB_fin : volume B < ⊤ := (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : Fin n → ℝ) ((m : ℝ) + 1)).measure_lt_top
    have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin⟩
    have hdoub : IsLocallyDoublingOn μ B := by
      refine ⟨(2 : ℝ) ^ n, by positivity, fun x hx ↦ ?_⟩
      let r₀ : ℝ := ((m : ℝ) + 1 - dist x 0) / 4
      have hr₀ : 0 < r₀ := div_pos (sub_pos.mpr (Metric.mem_ball.mp hx)) (by norm_num)
      refine ⟨r₀, hr₀, fun r hr hle ↦ ?_⟩
      have hsub1 : Metric.ball x r ⊆ B := fun z hz ↦ Metric.mem_ball.mpr <| by
        have := dist_triangle z x 0; have := Metric.mem_ball.mp hx
        have := Metric.mem_ball.mp hz; dsimp only [r₀] at hle; linarith
      have hsub2 : Metric.ball x (2 * r) ⊆ B := fun z hz ↦ Metric.mem_ball.mpr <| by
        have := dist_triangle z x 0; have := Metric.mem_ball.mp hx
        have := Metric.mem_ball.mp hz; dsimp only [r₀] at hle; linarith
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_self_of_subset_left hsub1, Set.inter_eq_self_of_subset_left hsub2,
        Real.volume_pi_ball x (by positivity), Real.volume_pi_ball x hr, Fintype.card_fin,
        ← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← mul_assoc]
    have hdens : ∀ x ∈ B, ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
        ENNReal.ofReal η * μ (Metric.ball x r) ≤
          μ ((piRationalRectSet a c)ᶜ ∩ Metric.ball x r) := by
      intro x hx
      let r₁ : ℝ := min (1 / 2) (((m : ℝ) + 1 - dist x 0) / 2)
      have hr₁ : 0 < r₁ :=
        lt_min (by norm_num) (half_pos (sub_pos.mpr (Metric.mem_ball.mp hx)))
      refine ⟨r₁, hr₁, fun r hr hle ↦ ?_⟩
      have hsub : Metric.ball x r ⊆ B := fun z hz ↦ Metric.mem_ball.mpr <| by
        have := dist_triangle z x 0; have := Metric.mem_ball.mp hx
        have := Metric.mem_ball.mp hz
        have := hle.trans (min_le_right _ _)
        linarith
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_self_of_subset_left hsub,
        Measure.restrict_apply' Metric.isOpen_ball.measurableSet,
        show ((piRationalRectSet a c)ᶜ ∩ Metric.ball x r) ∩ B =
          (piRationalRectSet a c)ᶜ ∩ Metric.ball x r from
          Set.inter_eq_self_of_subset_left (Set.inter_subset_right.trans hsub)]
      exact hall x r hr (hle.trans (min_le_left _ _))
    have hdiff := measure_diff_eq_zero_of_forall_pos_density hdoub
      (measurableSet_piRationalRectSet a c).compl.nullMeasurableSet hη hdens
    rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at hdiff
    have heq : (B \ (piRationalRectSet a c)ᶜ) ∩ B = B ∩ piRationalRectSet a c := by
      ext z; simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff, not_not]; tauto
    rwa [heq] at hdiff
  have huniv : piRationalRectSet a c ⊆ ⋃ m : ℕ,
      Metric.ball (0 : Fin n → ℝ) ((m : ℝ) + 1) ∩ piRationalRectSet a c := fun w hw ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt (dist w 0)
    exact Set.mem_iUnion.mpr ⟨m, Metric.mem_ball.mpr (hm.trans (by linarith)), hw⟩
  exact hpos.ne' (measure_mono_null huniv (measure_iUnion_null hball_zero))

private lemma volume_compl_piRationalRectSet_eq_zero_of_pos {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {c : ℝ} (hc : 0 < c)
    (hpos : 0 < MeasureTheory.volume (piRationalRectSet a c)) :
    MeasureTheory.volume (Set.univ \ piRationalRectSet a c) = 0 := by
  have hcov : Set.univ \ piRationalRectSet a c ⊆
      ⋃ k : ℕ, Metric.ball (0 : Fin n → ℝ) ((k : ℝ) + 1) \ piRationalRectSet a c := fun w hw ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt (dist w 0)
    exact Set.mem_iUnion.mpr ⟨k, Metric.mem_ball.mpr (hk.trans (by linarith)), hw.2⟩
  refine measure_mono_null hcov (measure_iUnion_null fun k ↦ ?_)
  let R : ℝ := (k : ℝ) + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε_nn hε_nn _ ↦ ?_) zero_le
  rw [zero_add]
  let ε : ℝ := (ε_nn : ℝ)
  have hε : 0 < ε := NNReal.coe_pos.mpr hε_nn
  let η : ℝ := ε / (8 * R) ^ n
  have hη : 0 < η := div_pos hε (pow_pos (by positivity) n)
  obtain ⟨x₀, r, hr_pos, hr_half, hball_lt⟩ := exists_ball_compl_piRationalRectSet_lt hη hpos
  let M : ℕ := ⌈2 * R / r⌉₊ + 1
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have h2R_lt_Mr : 2 * R < (M : ℝ) * r := by
    have hlt : 2 * R / r < (M : ℝ) :=
      (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _))
    exact (div_lt_iff₀ hr_pos).mp hlt
  have hMr_le_4R : (M : ℝ) * r ≤ 4 * R := by
    have hceil : (⌈2 * R / r⌉₊ : ℝ) < 2 * R / r + 1 := Nat.ceil_lt_add_one (by positivity)
    have hM_lt : (M : ℝ) < 2 * R / r + 2 := by push_cast [M]; linarith
    have hmul := mul_lt_mul_of_pos_right hM_lt hr_pos
    rw [add_mul, div_mul_cancel₀ _ hr_pos.ne'] at hmul
    linarith
  let m : Fin n → ℤ := fun i ↦ ⌊(M : ℝ) * x₀ i⌋
  let q_M : Fin n → ℝ := fun i ↦ (m i : ℝ) / (M : ℝ)
  let T : Set (Fin n → ℝ) := Metric.ball 0 R \ piRationalRectSet a ((M : ℝ) * c)
  have himg_sub : (q_M + ·) '' ((M : ℝ)⁻¹ • T) ⊆
      (piRationalRectSet a c)ᶜ ∩ Metric.ball x₀ r := by
    rintro _ ⟨_, ⟨y, ⟨hyR, hy_not⟩, rfl⟩, rfl⟩
    refine ⟨fun hw_mem ↦ hy_not ?_, Metric.mem_ball.mpr <| (dist_pi_lt_iff hr_pos).mpr fun i ↦ ?_⟩
    · have hinj : Function.Injective (fun pq : (Fin n → ℤ) × ℕ ↦
          (fun i : Fin n ↦ (M : ℤ) * pq.1 i - (pq.2 : ℤ) * m i, pq.2)) := by
        rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ hEq
        have hqEq : q₁ = q₂ := (Prod.mk.inj hEq).2
        subst hqEq
        refine Prod.ext (funext fun i ↦ ?_) rfl
        have hi := congr_fun (Prod.mk.inj hEq).1 i
        dsimp only at hi
        exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Nat.succ_ne_zero _)) (by linarith)
      refine (hw_mem.image hinj.injOn).mono ?_
      rintro _ ⟨⟨p, q⟩, ⟨hq1, hpq⟩, rfl⟩
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      refine ⟨hq1, fun i ↦ ?_⟩
      have hwi := hpq i
      have hrel : y i - (((M : ℤ) * p i - (q : ℤ) * m i : ℤ) : ℝ) / (q : ℝ) =
          (M : ℝ) * ((q_M + (M : ℝ)⁻¹ • y) i - (p i : ℝ) / (q : ℝ)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, q_M]
        push_cast; field_simp [hM_pos.ne', hq_pos.ne']; ring
      dsimp only at hwi ⊢
      rw [hrel, abs_mul, abs_of_pos hM_pos, mul_div_assoc]
      exact mul_lt_mul_of_pos_left hwi hM_pos
    · rw [Real.dist_eq]; dsimp only
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hyi : |y i| < R := by
        simpa [Real.dist_eq] using (dist_pi_lt_iff hR_pos).mp (Metric.mem_ball.mp hyR) i
      have hfl1 : (m i : ℝ) ≤ (M : ℝ) * x₀ i := Int.floor_le _
      have hfl2 : (M : ℝ) * x₀ i < (m i : ℝ) + 1 := Int.lt_floor_add_one _
      have hqm_dist : |q_M i - x₀ i| ≤ 1 / (M : ℝ) := by
        dsimp only [q_M]
        rw [div_sub' hM_pos.ne', abs_div, abs_of_pos hM_pos]
        exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hM_pos.le
      have h1M_le : 1 / (M : ℝ) ≤ R / (M : ℝ) := div_le_div_of_nonneg_right hR1 hM_pos.le
      have hRM_lt : R / (M : ℝ) < r / 2 :=
        (div_lt_iff₀ hM_pos).mpr (by linarith)
      have hyM_lt : |(M : ℝ)⁻¹ * y i| < R / (M : ℝ) := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos), inv_mul_eq_div]
        exact div_lt_div_of_pos_right hyi hM_pos
      have htri : |q_M i + (M : ℝ)⁻¹ * y i - x₀ i| ≤ |q_M i - x₀ i| + |(M : ℝ)⁻¹ * y i| := by
        rw [show q_M i + (M : ℝ)⁻¹ * y i - x₀ i = (q_M i - x₀ i) + (M : ℝ)⁻¹ * y i by ring]
        exact abs_add_le _ _
      linarith
  have himg_vol : volume ((q_M + ·) '' ((M : ℝ)⁻¹ • T)) =
      ENNReal.ofReal (((M : ℝ)⁻¹) ^ n) * volume T := by
    rw [Set.image_add_left, measure_preimage_add,
      volume.addHaar_smul_of_nonneg (inv_nonneg.mpr hM_pos.le), Module.finrank_fin_fun]
  have hT_le : volume T ≤ ENNReal.ofReal ε := by
    have hmul_le : ENNReal.ofReal (((M : ℝ)⁻¹) ^ n) * volume T ≤
        ENNReal.ofReal (η * (2 * r) ^ n) := by
      calc ENNReal.ofReal (((M : ℝ)⁻¹) ^ n) * volume T
          = volume ((q_M + ·) '' ((M : ℝ)⁻¹ • T)) := himg_vol.symm
        _ ≤ volume ((piRationalRectSet a c)ᶜ ∩ Metric.ball x₀ r) := measure_mono himg_sub
        _ ≤ ENNReal.ofReal η * volume (Metric.ball x₀ r) := hball_lt.le
        _ = ENNReal.ofReal (η * (2 * r) ^ n) := by
            rw [Real.volume_pi_ball x₀ hr_pos, Fintype.card_fin, ← ENNReal.ofReal_mul hη.le]
    have hscale := mul_le_mul_of_nonneg_left hmul_le (zero_le (a := ENNReal.ofReal ((M : ℝ) ^ n)))
    have hcancel : ENNReal.ofReal ((M : ℝ) ^ n) * ENNReal.ofReal (((M : ℝ)⁻¹) ^ n) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_inv_cancel₀ hM_pos.ne', one_pow,
        ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul, ← ENNReal.ofReal_mul (by positivity)] at hscale
    refine hscale.trans (ENNReal.ofReal_le_ofReal ?_)
    have hprod_le : (M : ℝ) ^ n * (2 * r) ^ n ≤ (8 * R) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) n
    calc (M : ℝ) ^ n * (η * (2 * r) ^ n)
        = η * ((M : ℝ) ^ n * (2 * r) ^ n) := by ring
      _ ≤ η * (8 * R) ^ n := mul_le_mul_of_nonneg_left hprod_le hη.le
      _ = ε := div_mul_cancel₀ ε (pow_ne_zero n (by positivity))
  have hsdiff_sub : Metric.ball 0 R \ piRationalRectSet a c ⊆
      T ∪ (piRationalRectSet a ((M : ℝ) * c) \ piRationalRectSet a c) := fun w ⟨hwR, hw_not⟩ ↦ by
    by_cases hwM : w ∈ piRationalRectSet a ((M : ℝ) * c)
    · exact Or.inr ⟨hwM, hw_not⟩
    · exact Or.inl ⟨hwR, hwM⟩
  calc volume (Metric.ball 0 R \ piRationalRectSet a c)
      ≤ volume T + volume (piRationalRectSet a ((M : ℝ) * c) \ piRationalRectSet a c) :=
        (measure_mono hsdiff_sub).trans (measure_union_le _ _)
    _ = volume T := by
        rw [volume_piRationalRectSet_sdiff_eq_zero hn ha (mul_pos hM_pos hc) hc, add_zero]
    _ ≤ (ε_nn : ℝ≥0∞) := by simpa [ε] using hT_le

/-- **Cassels--Gallagher zero-one law for weighted rational rectangles**: for `1 ≤ n`, `a_i > 0`,
and `c > 0`, `rationalRectApproxSet Set.univ a c` either has Lebesgue measure zero or has null
complement in `EuclideanSpace ℝ (Fin n)`. -/
theorem volume_rationalRectApproxSet_univ_eq_zero_or_compl_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) {c : ℝ} (hc : 0 < c) :
    MeasureTheory.volume (rationalRectApproxSet Set.univ a c) = 0 ∨
      MeasureTheory.volume (Set.univ \ rationalRectApproxSet Set.univ a c) = 0 := by
  have hmp := PiLp.volume_preserving_toLp (ι := Fin n)
  have hvol_eq : volume (piRationalRectSet a c) = volume (rationalRectApproxSet Set.univ a c) := by
    rw [← preimage_toLp_rationalRectApproxSet_univ]
    exact hmp.measure_preimage
      (measurableSet_rationalRectApproxSet MeasurableSet.univ a c).nullMeasurableSet
  rcases eq_or_lt_of_le (zero_le (a := volume (rationalRectApproxSet Set.univ a c))) with
    hzero | hpos
  · exact Or.inl hzero.symm
  · refine Or.inr ?_
    have hcompl_pre : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹'
        (Set.univ \ rationalRectApproxSet Set.univ a c) = Set.univ \ piRationalRectSet a c := by
      rw [Set.preimage_sdiff, Set.preimage_univ, preimage_toLp_rationalRectApproxSet_univ]
    have hcompl_meas : MeasurableSet (Set.univ \ rationalRectApproxSet Set.univ a c) :=
      MeasurableSet.univ.diff (measurableSet_rationalRectApproxSet MeasurableSet.univ a c)
    rw [← hmp.measure_preimage hcompl_meas.nullMeasurableSet, hcompl_pre]
    exact volume_compl_piRationalRectSet_eq_zero_of_pos hn ha hc (hvol_eq.symm ▸ hpos)

/-- **Wang--Wu rational rectangle Mass Transference Principle (null-complement form)**:
for `1 ≤ n`, `(interior U).Nonempty`, `a_i > 0`, `t_i ≥ 0`, `c, c' > 0`, and
`volume (U \ rationalRectApproxSet U a c) = 0`, we have
`ENNReal.ofReal (wangWuDim a t) ≤ dimH (rationalRectShrunkSet U a t c')`. -/
theorem le_dimH_rationalRectShrunkSet_of_volume_sdiff_eq_zero {n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_int : (interior U).Nonempty)
    {a t : Fin n → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hnull : MeasureTheory.volume (U \ rationalRectApproxSet U a c) = 0) :
    ENNReal.ofReal (MeasureTheory.wangWuDim a t) ≤ dimH (rationalRectShrunkSet U a t c') := by
  rw [rationalRectShrunkSet_def, rationalRectApproxSet_eq_manifoldResonantApproxSet]
  rw [rationalRectApproxSet_eq_manifoldResonantApproxSet] at hnull
  exact le_dimH_manifoldResonantApproxSet_of_volume_sdiff_eq_zero hn hU_int
    (fun _ hpq ↦ hpq) ha ht hc hc' hnull

/-- **Wang--Wu rational rectangle Mass Transference Principle (`\label{rectangles mtp}`)**:
for `1 ≤ n`, `(interior U).Nonempty`, `a_i > 0`, `t_i ≥ 0`, `c, c' > 0`, and
`volume (rationalRectApproxSet U a c) = volume U` (allowing both finite and infinite `volume U`
and requiring no measurability assumption on `U`),
`ENNReal.ofReal (wangWuDim a t) ≤ dimH (rationalRectShrunkSet U a t c')`. -/
theorem le_dimH_rationalRectShrunkSet {n : ℕ} (hn : 1 ≤ n)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_int : (interior U).Nonempty)
    {a t : Fin n → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hvol : MeasureTheory.volume (rationalRectApproxSet U a c) = MeasureTheory.volume U) :
    ENNReal.ofReal (MeasureTheory.wangWuDim a t) ≤ dimH (rationalRectShrunkSet U a t c') := by
  have hU_pos : 0 < MeasureTheory.volume U :=
    (isOpen_interior.measure_pos MeasureTheory.volume hU_int).trans_le
      (measure_mono interior_subset)
  have hsub_univ : rationalRectApproxSet U a c ⊆ rationalRectApproxSet Set.univ a c :=
    fun _ hx ↦ ⟨Set.mem_univ _, (mem_rationalRectApproxSet_iff.mp hx).2⟩
  have hE_pos : 0 < MeasureTheory.volume (rationalRectApproxSet Set.univ a c) :=
    (hvol ▸ hU_pos).trans_le (measure_mono hsub_univ)
  rcases volume_rationalRectApproxSet_univ_eq_zero_or_compl_eq_zero hn ha hc with hzero | hcompl
  · exact absurd hzero hE_pos.ne'
  · have hdiff_sub : U \ rationalRectApproxSet U a c ⊆
        Set.univ \ rationalRectApproxSet Set.univ a c := fun x ⟨hxU, hx_not⟩ ↦
      ⟨Set.mem_univ x, fun hxE ↦ hx_not ⟨hxU, (mem_rationalRectApproxSet_iff.mp hxE).2⟩⟩
    exact le_dimH_rationalRectShrunkSet_of_volume_sdiff_eq_zero hn hU_int ha ht hc hc'
      (measure_mono_null hdiff_sub hcompl)

/-- Coordinate-product specialization of `le_dimH_rationalRectShrunkSet` matching
`main.tex` lines 274–292 (`U = ∏_{i=1}^n U_i` with `(interior (U_coord i)).Nonempty` for each
`i : Fin n`). -/
theorem le_dimH_rationalRectShrunkSet_pi {n : ℕ} (hn : 1 ≤ n)
    {U_coord : Fin n → Set ℝ} (hU_int : ∀ i, (interior (U_coord i)).Nonempty)
    {a t : Fin n → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hvol : MeasureTheory.volume
      (rationalRectApproxSet {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ U_coord i} a c) =
      MeasureTheory.volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ U_coord i}) :
    ENNReal.ofReal (MeasureTheory.wangWuDim a t) ≤
      dimH (rationalRectShrunkSet
        {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ U_coord i} a t c') := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ i, x i ∈ U_coord i}
  have hInt : (interior U).Nonempty := by
    choose pt hpt using hU_int
    refine ⟨WithLp.toLp 2 pt, mem_interior.mpr ⟨⋂ i, (EuclideanSpace.proj i) ⁻¹'
      interior (U_coord i), fun x hx i ↦ interior_subset (Set.mem_iInter.mp hx i),
      isOpen_iInter_of_finite fun i ↦ isOpen_interior.preimage (EuclideanSpace.proj i).continuous,
      Set.mem_iInter.mpr fun i ↦ hpt i⟩⟩
  exact le_dimH_rationalRectShrunkSet hn hInt ha ht hc hc' hvol

/-- Compact coordinate-box specialization of `le_dimH_rationalRectShrunkSet` (`U = ∏_i [u_i, v_i]`
with `u_i < v_i`), used in Subsection 3.3 (`main.tex` lines 482–495). -/
theorem le_dimH_rationalRectShrunkSet_Icc {n : ℕ} (hn : 1 ≤ n) {u v : Fin n → ℝ}
    (huv : ∀ i, u i < v i) {a t : Fin n → ℝ} (ha : ∀ i, 0 < a i) (ht : ∀ i, 0 ≤ t i)
    {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hvol : MeasureTheory.volume (rationalRectApproxSet
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (u i) (v i)} a c) =
      MeasureTheory.volume {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (u i) (v i)}) :
    ENNReal.ofReal (MeasureTheory.wangWuDim a t) ≤ dimH (rationalRectShrunkSet
      {x : EuclideanSpace ℝ (Fin n) | ∀ i, x i ∈ Set.Icc (u i) (v i)} a t c') :=
  le_dimH_rationalRectShrunkSet_pi hn
    (fun i ↦ by rw [interior_Icc]; exact Set.nonempty_Ioo.mpr (huv i)) ha ht hc hc' hvol

end RationalRectangles

end Papers.arxiv_2103_06822
