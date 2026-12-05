module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dongyang Chen, Tomasz Kania, and Yingbin Ruan,
"Quantifying shrinking and boundedly complete bases",
arXiv:2104.06497 (v1), https://arxiv.org/abs/2104.06497.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.JamesSpace
public import Papers.arxiv_2104_06497.C0SummingBasis
public import TauCeti.Analysis.Normed.Module.Bases.Reflexive

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Summing Basis and Unit-Basis Block Bounds in the James Space

This module constructs the classical summing Schauder basis in the order-one quasi-reflexive James
space $\mathcal{J} = \mathrm{JamesSpace}\,\mathbb{R}\,2$, together with its bounded completeness,
non-shrinkingness, and unit-basis block-norm contraction bounds for the quantitative examples and
counterexamples of Chen, Kania, and Ruan (`arXiv:2104.06497v1`).

## Main declarations

* `Papers.«arxiv-2104.06497».JamesSpace.instFactOneLtTwoReal`:
  scoped `Fact ((1 : ℝ) < 2)` instance for `SequenceSpace.JamesSpace ℝ 2`.
* `Papers.«arxiv-2104.06497».JamesSpace.summingVec`,
  `Papers.«arxiv-2104.06497».JamesSpace.summingBasis`:
  the normalized summing vectors $s_n = \sum_{i \le n} e_i$ and summing Schauder basis of
  `SequenceSpace.JamesSpace ℝ 2` with biorthogonal functionals $x \mapsto x_n - x_{n+1}$.
* `Papers.«arxiv-2104.06497».JamesSpace.sum_range_smul_summingBasis_apply`,
  `Papers.«arxiv-2104.06497».JamesSpace.summingBasis_proj_apply`,
  `Papers.«arxiv-2104.06497».JamesSpace.isBoundedlyComplete_summingBasis`,
  `Papers.«arxiv-2104.06497».JamesSpace.not_isShrinking_summingBasis`:
  prefix-sum, projection, bounded completeness, and non-shrinking properties for `summingBasis`.
* `Papers.«arxiv-2104.06497».JamesSpace.norm_sum_Ico_smul_basisVec_le_one`,
  `Papers.«arxiv-2104.06497».JamesSpace.norm_sum_Ico_basisVec_eq_one`:
  prefix-to-block contraction bounds and block-norm identities for the canonical unit vector basis
  of `SequenceSpace.JamesSpace ℝ 2`.

## Source correspondence

* `arXiv:2104.06497v1`, Section 2.2 (lines 250–257): bounded completeness of the summing basis
  $(\sum_{i=1}^n e_i)_{n=1}^\infty$ of the James space $\mathcal{J}$
  (`Papers.«arxiv-2104.06497».JamesSpace.summingBasis`,
  `Papers.«arxiv-2104.06497».JamesSpace.isBoundedlyComplete_summingBasis`).
* `arXiv:2104.06497v1`, Section 3, Example 3.2(3) (lines 396–403): normalized summing basis of
  $\mathcal{J}$ (`Papers.«arxiv-2104.06497».JamesSpace.norm_summingVec`,
  `Papers.«arxiv-2104.06497».JamesSpace.not_isShrinking_summingBasis`).
* `arXiv:2104.06497v1`, Section 4, Example 4.2(4) (lines 482, 509–512): block norm bounds for the
  unit vector basis of $\mathcal{J}$
  (`Papers.«arxiv-2104.06497».JamesSpace.norm_sum_Ico_basisVec_eq_one`,
  `Papers.«arxiv-2104.06497».JamesSpace.norm_sum_Ico_smul_basisVec_le_one`).
-/

public section

namespace Papers.arxiv_2104_06497

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace JamesSpace

open _root_.SequenceSpace
open _root_.SequenceSpace.JamesSpace

/-- Scoped `Fact ((1 : ℝ) < 2)` instance supporting the classical order-one quasi-reflexive
James space `SequenceSpace.JamesSpace 𝕜 2`. -/
theorem instFactOneLtTwoReal : Fact ((1 : ℝ) < 2) := ⟨by norm_num⟩

scoped[Papers.arxiv_2104_06497]
  attribute [instance] Papers.arxiv_2104_06497.JamesSpace.instFactOneLtTwoReal

open scoped Papers.arxiv_2104_06497

/-- The `n`-th summing vector $s_n = \sum_{i \le n} e_i$ in `SequenceSpace.JamesSpace ℝ 2`. -/
def summingVec (n : ℕ) : SequenceSpace.JamesSpace ℝ 2 :=
  ∑ i ∈ Finset.range (n + 1), basisVec ℝ 2 i

/-- Definitional expansion of `summingVec n` in `JamesSpace ℝ 2` as a prefix sum of unit vectors. -/
theorem summingVec_def (n : ℕ) :
    summingVec n = ∑ i ∈ Finset.range (n + 1), basisVec ℝ 2 i :=
  (rfl)

@[simp]
theorem summingVec_apply (n k : ℕ) : summingVec n k = if k ≤ n then 1 else 0 := by
  rw [summingVec_def]
  simpa only [one_smul, Nat.lt_succ_iff] using
    finset_range_sum_smul_basisVec_apply ℝ 2 (n + 1) (fun _ ↦ (1 : ℝ)) k

/-- Every summing vector `summingVec n` in `JamesSpace ℝ 2` has circular $2$-variation norm `1`. -/
@[simp]
theorem norm_summingVec (n : ℕ) : ‖summingVec n‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [summingVec_def]; exact norm_sum_range_basisVec_le_one ℝ 2 (n + 1)
  · simpa [summingVec_apply] using coord_norm_le_norm (summingVec n) 0

private lemma sum_range_smul_summingVec_apply (n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range n, a i • summingVec i) k = ∑ i ∈ Finset.Ico k n, a i := by
  rw [finset_sum_apply]
  simp only [SequenceSpace.JamesSpace.smul_apply, summingVec_apply, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_comm]

private lemma tupleENorm_max_le_of_pos (x : ℕ → ℝ) (N : ℕ) {k : ℕ} (m : Fin (k + 1) ↪o ℕ)
    {r₀ : Fin (k + 1)} (hr0_pos : 0 < r₀.1) (hr₀ : N < m r₀)
    (hle_N : ∀ {i : Fin (k + 1)}, i < r₀ → m i ≤ N) :
    tupleENorm 2 m (fun n ↦ x (max n N)) ≤ varENorm 2 x := by
  let y : ℕ → ℝ := fun n ↦ x (max n N)
  change tupleENorm 2 m y ≤ varENorm 2 x
  have hgt_N {i : Fin (k + 1)} (hi : r₀ ≤ i) : N < m i := hr₀.trans_le (m.monotone hi)
  let c : ℕ := k - r₀.1
  have hrc : r₀.1 + c = k := Nat.add_sub_of_le (Fin.is_le r₀)
  let raw : Fin ((c + 1) + 1) → ℕ := fun j ↦
    if j.1 = 0 then N else m ⟨r₀.1 + (j.1 - 1), by omega⟩
  have hraw_0 : raw 0 = N := rfl
  have hraw_pos {j : Fin ((c + 1) + 1)} (hj : 0 < j.1) :
      raw j = m ⟨r₀.1 + (j.1 - 1), by omega⟩ := by
    change (if j.1 = 0 then N else _) = _; rw [ite_eq_right hj.ne']
  have hmono : StrictMono raw := Fin.strictMono_iff_lt_succ.2 fun j ↦ by
    by_cases hj0 : j.1 = 0
    · rw [show j.castSucc = 0 from Fin.ext hj0, hraw_0,
        show j.succ = ⟨1, by omega⟩ from Fin.ext (by simp [Fin.val_succ, hj0]),
        hraw_pos (show 0 < (⟨1, by omega⟩ : Fin ((c + 1) + 1)).1 from zero_lt_one)]
      simpa only [Nat.sub_self, add_zero, Fin.eta] using hr₀
    · rw [hraw_pos (by rw [Fin.val_castSucc]; exact Nat.pos_of_ne_zero hj0),
        hraw_pos (by rw [Fin.val_succ]; omega)]
      exact m.strictMono (Fin.lt_def.2 (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
  let m' : Fin ((c + 1) + 1) ↪o ℕ := OrderEmbedding.ofStrictMono raw hmono
  refine (le_of_eq ?_).trans (tupleENorm_le_varENorm 2 m' x)
  rw [tupleENorm_eq_cycleNext, tupleENorm_eq_cycleNext]; congr 2
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (k + 1) ↦ i.1 + 1 < r₀.1)]
  have hzero_part : ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 + 1 < r₀.1),
      ‖y (m (cycleNext i)) - y (m i)‖ₑ ^ (2 : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i.1 + 1 < r₀.1 := (Finset.mem_filter.1 hi).2
    have hcn : (cycleNext i).1 = i.1 + 1 := by rw [cycleNext_of_lt (by omega)]
    have hy1 : y (m i) = x N := congrArg x (max_eq_right (hle_N (Fin.lt_def.2 (by omega))))
    have hy2 : y (m (cycleNext i)) = x N :=
      congrArg x (max_eq_right (hle_N (Fin.lt_def.2 (by rw [hcn]; exact hi'))))
    rw [hy1, hy2, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]
  rw [hzero_part, zero_add]
  let φ : Fin ((c + 1) + 1) ↪ Fin (k + 1) :=
    ⟨fun j ↦ ⟨r₀.1 - 1 + j.1, by omega⟩, fun a b h ↦ Fin.ext (by
      have h1 := congrArg Fin.val h; dsimp only at h1; omega)⟩
  have hφ_val (t : Fin ((c + 1) + 1)) : (φ t).1 = r₀.1 - 1 + t.1 := rfl
  have hmap : Finset.univ.filter (fun i : Fin (k + 1) ↦ ¬i.1 + 1 < r₀.1) = Finset.univ.map φ := by
    ext i; rw [Finset.mem_filter, Finset.mem_map]; simp only [Finset.mem_univ, true_and, not_lt]
    refine ⟨fun hi ↦ ⟨⟨i.1 - (r₀.1 - 1), by omega⟩, Fin.ext ?_⟩, ?_⟩
    · rw [hφ_val]; dsimp only; omega
    · rintro ⟨j, rfl⟩; rw [hφ_val]; omega
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj0 : j.1 = 0
  · have hj_eq : j = 0 := Fin.ext hj0
    subst hj_eq
    have hcn0 : cycleNext (φ 0) = r₀ := by
      rw [cycleNext_of_lt (by rw [hφ_val, Fin.val_zero]; omega)]
      apply Fin.ext; rw [Fin.val_mk, hφ_val, Fin.val_zero]; omega
    have hcn_m' : cycleNext (0 : Fin ((c + 1) + 1)) = ⟨1, by omega⟩ := by
      rw [cycleNext_of_lt (show (0 : Fin ((c + 1) + 1)).1 < c + 1 by simp)]; rfl
    have hy_φ0 : y (m (φ 0)) = x N :=
      congrArg x (max_eq_right (hle_N (Fin.lt_def.2 (by rw [hφ_val, Fin.val_zero]; omega))))
    have hy_r0 : y (m r₀) = x (m r₀) := congrArg x (max_eq_left hr₀.le)
    have hm'_0 : m' 0 = N := by rw [OrderEmbedding.coe_ofStrictMono]; exact hraw_0
    have hm'_1 : m' ⟨1, by omega⟩ = m r₀ := by
      rw [OrderEmbedding.coe_ofStrictMono,
        hraw_pos (show 0 < (⟨1, by omega⟩ : Fin ((c + 1) + 1)).1 from zero_lt_one)]
      exact congrArg m (Fin.ext (by dsimp only; omega))
    rw [hcn0, hcn_m', hy_φ0, hy_r0, hm'_0, hm'_1]
  · by_cases hjL : j.1 < c + 1
    · have hcn_φ : cycleNext (φ j) = ⟨r₀.1 + j.1, by omega⟩ := by
        rw [cycleNext_of_lt (by rw [hφ_val]; omega)]; apply Fin.ext; dsimp only; rw [hφ_val]; omega
      have hcn_m' : cycleNext j = ⟨j.1 + 1, by omega⟩ := by rw [cycleNext_of_lt hjL]
      have hm1 : y (m (φ j)) = x (m' j) := by
        have hge : r₀ ≤ φ j := Fin.le_def.2 (by rw [hφ_val]; omega)
        rw [show y (m (φ j)) = x (m (φ j)) from congrArg x (max_eq_left (hgt_N hge).le),
          OrderEmbedding.coe_ofStrictMono, hraw_pos (Nat.pos_of_ne_zero hj0)]
        exact congrArg (fun idx ↦ x (m idx)) (Fin.ext (by rw [hφ_val]; dsimp only; omega))
      have hm2 : y (m (cycleNext (φ j))) = x (m' (cycleNext j)) := by
        rw [hcn_φ, hcn_m']
        have hge : r₀ ≤ (⟨r₀.1 + j.1, by omega⟩ : Fin (k + 1)) :=
          Fin.le_def.2 (by dsimp only; omega)
        rw [show y (m ⟨r₀.1 + j.1, by omega⟩) = x (m ⟨r₀.1 + j.1, by omega⟩) from
          congrArg x (max_eq_left (hgt_N hge).le),
          OrderEmbedding.coe_ofStrictMono, hraw_pos (by dsimp only; omega)]
        exact congrArg (fun idx ↦ x (m idx)) (Fin.ext (by dsimp only; omega))
      rw [hm1, hm2]
    · have hj_last : j = Fin.last (c + 1) :=
        Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
      subst hj_last
      have hφ_last : φ (Fin.last (c + 1)) = Fin.last k :=
        Fin.ext (by rw [hφ_val, Fin.val_last, Fin.val_last]; omega)
      rw [hφ_last, cycleNext_last, cycleNext_last]
      have hy0 : y (m 0) = x N :=
        congrArg x (max_eq_right (hle_N (Fin.lt_def.2 (by rw [Fin.val_zero]; exact hr0_pos))))
      have hyL : y (m (Fin.last k)) = x (m (Fin.last k)) :=
        congrArg x (max_eq_left (hgt_N (Fin.le_last r₀)).le)
      have hm'_0 : m' 0 = N := by rw [OrderEmbedding.coe_ofStrictMono]; exact hraw_0
      have hm'_L : m' (Fin.last (c + 1)) = m (Fin.last k) := by
        rw [OrderEmbedding.coe_ofStrictMono, hraw_pos (by rw [Fin.val_last]; omega)]
        exact congrArg m (Fin.ext (by simp [Fin.val_last, hrc]))
      rw [hy0, hyL, hm'_0, hm'_L]

/-- Clamping indices below `N` to `N` (`k ↦ x (max k N)`) does not increase `varENorm 2`. -/
private lemma varENorm_max_le (x : ℕ → ℝ) (N : ℕ) :
    varENorm 2 (fun n ↦ x (max n N)) ≤ varENorm 2 x := by
  let y : ℕ → ℝ := fun n ↦ x (max n N)
  refine varENorm_le_iff.2 fun k m ↦ ?_
  by_cases hex : ∃ i : Fin (k + 1), N < m i
  · let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ N < m i
    have hSne : S.Nonempty := let ⟨i, hi⟩ := hex; ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    let r₀ : Fin (k + 1) := S.min' hSne
    have hr₀ : N < m r₀ := (Finset.mem_filter.1 (S.min'_mem hSne)).2
    have hle_N {i : Fin (k + 1)} (hi : i < r₀) : m i ≤ N := by
      by_contra hgt
      exact not_le_of_gt hi (S.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 hgt⟩))
    by_cases hr0_zero : r₀.1 = 0
    · have hall (i : Fin (k + 1)) : y (m i) = x (m i) := by
        have h1 : N < m i := hr₀.trans_le (m.monotone (Fin.le_def.2 (by omega)))
        exact congrArg x (max_eq_left h1.le)
      exact (by simp only [tupleENorm_eq_cycleNext, hall] :
        tupleENorm 2 m y = tupleENorm 2 m x).le.trans (tupleENorm_le_varENorm 2 m x)
    · exact tupleENorm_max_le_of_pos x N m (Nat.pos_of_ne_zero hr0_zero) hr₀ hle_N
  · push Not at hex
    have hall (i : Fin (k + 1)) : y (m i) = x N := congrArg x (max_eq_right (hex i))
    have hsum0 : ∑ i : Fin (k + 1), ‖y (m (cycleNext i)) - y (m i)‖ₑ ^ (2 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hall, hall, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos two_pos]
    rw [tupleENorm_eq_cycleNext, hsum0, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    exact bot_le

private lemma norm_rem_summingVec_le (x : SequenceSpace.JamesSpace ℝ 2) (N : ℕ) :
    ‖x - ∑ i ∈ Finset.range N, (x i - x (i + 1)) • summingVec i‖ ≤ ‖x‖ := by
  let rem : SequenceSpace.JamesSpace ℝ 2 :=
    x - ∑ i ∈ Finset.range N, (x i - x (i + 1)) • summingVec i
  have hrem_eq : ⇑rem = fun k ↦ x (max k N) := by
    ext k
    rw [SequenceSpace.JamesSpace.sub_apply, sum_range_smul_summingVec_apply]
    rcases lt_or_ge k N with hkN | hNk
    · rw [sum_Ico_sub_succ (⇑x) hkN.le, max_eq_right hkN.le]; ring
    · rw [Finset.Ico_eq_empty (not_lt.2 hNk), Finset.sum_empty, sub_zero, max_eq_left hNk]
  rw [norm_def, norm_def]
  exact ENNReal.toReal_mono x.varENorm_lt_top.ne (hrem_eq ▸ varENorm_max_le (⇑x) N)

/-- The **summing Schauder basis** $(\sum_{i \le n} e_i)_{n \in \mathbb{N}}$ of
`SequenceSpace.JamesSpace ℝ 2`, with biorthogonal functionals $x \mapsto x_n - x_{n+1}$. -/
def summingBasis : SchauderBasis ℝ (SequenceSpace.JamesSpace ℝ 2) where
  basis := summingVec
  coord n := coordCLM ℝ 2 n - coordCLM ℝ 2 (n + 1)
  ortho i j := by
    simp only [_root_.sub_apply, coordCLM_apply, summingVec_apply, Pi.single_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij.le, Nat.succ_le_of_lt hij, hij.ne]
    · simp
    · simp [not_le.2 hji, not_le.2 (Nat.lt_succ_of_lt hji), hji.ne']
  expansion x := by
    rw [HasSum, SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.1 (tendsto_prefix_sum ℝ 2 x) ε hε
    refine ⟨M, fun N hN ↦ ?_⟩
    let xM : SequenceSpace.JamesSpace ℝ 2 := ∑ j ∈ Finset.range M, x j • basisVec ℝ 2 j
    have hrem_eq :
        x - (∑ i ∈ Finset.range N, (x i - x (i + 1)) • summingVec i) =
          (x - xM) - ∑ i ∈ Finset.range N, ((x - xM) i - (x - xM) (i + 1)) • summingVec i := by
      refine ext fun k ↦ ?_
      rw [SequenceSpace.JamesSpace.sub_apply, SequenceSpace.JamesSpace.sub_apply,
        sum_range_smul_summingVec_apply, sum_range_smul_summingVec_apply]
      have hxM_N : ∀ m ≥ N, xM m = 0 := fun m hm ↦ by
        dsimp only [xM]
        rw [finset_range_sum_smul_basisVec_apply, ite_eq_right (not_lt.2 (hN.trans hm))]
      rcases lt_or_ge k N with hkN | hNk
      · rw [sum_Ico_sub_succ (⇑x) hkN.le, sum_Ico_sub_succ (⇑(x - xM)) hkN.le,
          SequenceSpace.JamesSpace.sub_apply, SequenceSpace.JamesSpace.sub_apply, hxM_N N le_rfl]
        ring
      · rw [Finset.Ico_eq_empty (not_lt.2 hNk), Finset.sum_empty, Finset.sum_empty,
          sub_zero, sub_zero, SequenceSpace.JamesSpace.sub_apply, hxM_N k hNk, sub_zero]
    rw [Function.comp_apply, dist_eq_norm']
    simp only [_root_.sub_apply, coordCLM_apply]
    calc ‖x - ∑ i ∈ Finset.range N, (x i - x (i + 1)) • summingVec i‖
        = ‖(x - xM) - ∑ i ∈ Finset.range N, ((x - xM) i - (x - xM) (i + 1)) • summingVec i‖ := by
          rw [hrem_eq]
      _ ≤ ‖x - xM‖ := norm_rem_summingVec_le (x - xM) N
      _ = dist xM x := (dist_eq_norm' xM x).symm
      _ < ε := hM M le_rfl

@[simp] theorem summingBasis_apply (n : ℕ) : summingBasis n = summingVec n := (rfl)

/-- Functional formula for `summingBasis.coord n` on `JamesSpace ℝ 2`. -/
theorem summingBasis_coord (n : ℕ) :
    summingBasis.coord n = coordCLM ℝ 2 n - coordCLM ℝ 2 (n + 1) := (rfl)

@[simp]
theorem summingBasis_coord_apply (n : ℕ) (x : SequenceSpace.JamesSpace ℝ 2) :
    summingBasis.coord n x = x n - x (n + 1) := by
  rw [summingBasis_coord, _root_.sub_apply, coordCLM_apply, coordCLM_apply]

/-- Pointwise formula for a finite prefix expansion in `summingBasis` of `JamesSpace ℝ 2`. -/
theorem sum_range_smul_summingBasis_apply (n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.range n, a i • summingBasis i) k = ∑ i ∈ Finset.Ico k n, a i :=
  sum_range_smul_summingVec_apply n a k

/-- Pointwise formula for the `N`-th basis projection of `summingBasis` on `JamesSpace ℝ 2`. -/
theorem summingBasis_proj_apply (N : ℕ) (x : SequenceSpace.JamesSpace ℝ 2) (k : ℕ) :
    summingBasis.proj N x k = if k < N then x k - x N else 0 := by
  rw [SchauderBasis.proj_apply]
  simp only [summingBasis_coord_apply, sum_range_smul_summingBasis_apply]
  split_ifs with hkN
  · exact sum_Ico_sub_succ (⇑x) hkN.le
  · rw [Finset.Ico_eq_empty hkN, Finset.sum_empty]

private lemma tendsto_finset_sum_ennreal {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ≥0∞}
    {l : Filter α} {g : ι → ℝ≥0∞} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma cauchySeq_sum_range_of_summingVec_bdd {c : ℕ → ℝ} {C₀ : ℝ}
    (hs_le : ∀ N, ‖∑ i ∈ Finset.range N, c i • summingVec i‖ ≤ C₀) :
    CauchySeq (fun N ↦ ∑ i ∈ Finset.range N, c i) := by
  let s (N : ℕ) : SequenceSpace.JamesSpace ℝ 2 := ∑ i ∈ Finset.range N, c i • summingVec i
  have hC₀_nn : 0 ≤ C₀ := (norm_nonneg (s 0)).trans (hs_le 0)
  by_contra hnot
  rw [Metric.cauchySeq_iff] at hnot; push Not at hnot
  obtain ⟨δ, hδ, hbad⟩ := hnot
  have hstep (M : ℕ) : ∃ p ≥ M, ∃ q > p, δ ≤ |∑ i ∈ Finset.Ico p q, c i| := by
    obtain ⟨u, hu, v, hv, huv⟩ := hbad M
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · refine ⟨u, hu, v, hlt, ?_⟩
      rwa [Real.dist_eq, abs_sub_comm, ← sum_Ico_eq_sum_range_sub c hlt.le] at huv
    · rw [dist_self] at huv; linarith
    · refine ⟨v, hv, u, hgt, ?_⟩
      rwa [Real.dist_eq, ← sum_Ico_eq_sum_range_sub c hgt.le] at huv
  choose fp hfp fq hfq hsum_ge using hstep
  let pq : ℕ → ℕ × ℕ := fun r ↦ Nat.recOn r (fp 0, fq 0) fun _ prev ↦
    (fp (prev.2 + 1), fq (prev.2 + 1))
  have hpq_lt (r : ℕ) : (pq r).1 < (pq r).2 := by cases r <;> exact hfq _
  have hpq_ge (r : ℕ) : δ ≤ |∑ i ∈ Finset.Ico (pq r).1 (pq r).2, c i| := by
    cases r <;> exact hsum_ge _
  have hpq_sep (r : ℕ) : (pq r).2 < (pq (r + 1)).1 :=
    (Nat.lt_succ_self (pq r).2).trans_le (hfp ((pq r).2 + 1))
  have hpq_mono : ∀ {r t : ℕ}, r < t → (pq r).2 < (pq t).1 := by
    intro r t hrt; induction hrt with
    | refl => exact hpq_sep r
    | @step m _ ih => exact ih.trans ((hpq_lt m).trans (hpq_sep m))
  have hcontra_L (L : ℕ) : ((L + 1 : ℕ) : ℝ) * δ ^ (2 : ℝ) ≤ 2 * C₀ ^ (2 : ℝ) := by
    let raw : Fin ((2 * L + 1) + 1) → ℕ := fun j ↦
      if j.1 % 2 = 0 then (pq (j.1 / 2)).1 else (pq (j.1 / 2)).2
    have hmono : StrictMono raw := Fin.strictMono_iff_lt_succ.2 fun j ↦ by
      dsimp only [raw]; rw [Fin.val_castSucc, Fin.val_succ]
      rcases Nat.mod_two_eq_zero_or_one j.1 with hj0 | hj1
      · rw [ite_eq_left hj0, ite_eq_right (by omega), show (j.1 + 1) / 2 = j.1 / 2 by omega]
        exact hpq_lt (j.1 / 2)
      · rw [ite_eq_right (by omega), ite_eq_left (by omega),
          show (j.1 + 1) / 2 = j.1 / 2 + 1 by omega]
        exact hpq_sep (j.1 / 2)
    let m : Fin ((2 * L + 1) + 1) ↪o ℕ := OrderEmbedding.ofStrictMono raw hmono
    let N : ℕ := (pq L).2
    let ev : Fin (L + 1) ↪ Fin (2 * L + 1) :=
      ⟨fun r ↦ ⟨2 * r.1, Nat.lt_succ_of_le (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ r.2))⟩,
        fun a b h ↦ Fin.ext
          (Nat.eq_of_mul_eq_mul_left two_pos (by simpa using congrArg Fin.val h))⟩
    have hev_val (r : Fin (L + 1)) : (ev r).1 = 2 * r.1 := rfl
    have hsub_pair (r : Fin (L + 1)) :
        δ ^ (2 : ℝ) ≤ ‖s N (m (ev r).succ) - s N (m (ev r).castSucc)‖ ^ (2 : ℝ) := by
      have hm0 : m (ev r).castSucc = (pq r.1).1 := by
        rw [OrderEmbedding.coe_ofStrictMono]; dsimp only [raw]
        rw [Fin.val_castSucc, hev_val, ite_eq_left (Nat.mul_mod_right 2 r.1),
          Nat.mul_div_right r.1 two_pos]
      have hm1 : m (ev r).succ = (pq r.1).2 := by
        rw [OrderEmbedding.coe_ofStrictMono]; dsimp only [raw]
        rw [Fin.val_succ, hev_val, ite_eq_right (by omega), show (2 * r.1 + 1) / 2 = r.1 by omega]
      have hqN : (pq r.1).2 ≤ N := by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ r.2) with heq | hlt
        · rw [heq]
        · exact (hpq_mono hlt).le.trans (hpq_lt L).le
      have hs_diff : s N (pq r.1).1 - s N (pq r.1).2 =
          ∑ i ∈ Finset.Ico (pq r.1).1 (pq r.1).2, c i := by
        dsimp only [s]
        rw [sum_range_smul_summingVec_apply, sum_range_smul_summingVec_apply,
          sum_Ico_eq_sum_range_sub c ((hpq_lt r.1).le.trans hqN),
          sum_Ico_eq_sum_range_sub c hqN, sum_Ico_eq_sum_range_sub c (hpq_lt r.1).le]; ring
      rw [hm0, hm1, norm_sub_rev, hs_diff, Real.norm_eq_abs]
      exact Real.rpow_le_rpow hδ.le (hpq_ge r.1) zero_le_two
    calc ((L + 1 : ℕ) : ℝ) * δ ^ (2 : ℝ)
        = ∑ _r : Fin (L + 1), δ ^ (2 : ℝ) := by simp
      _ ≤ ∑ r : Fin (L + 1), ‖s N (m (ev r).succ) - s N (m (ev r).castSucc)‖ ^ (2 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ hsub_pair r
      _ = ∑ j ∈ Finset.univ.map ev, ‖s N (m j.succ) - s N (m j.castSucc)‖ ^ (2 : ℝ) :=
          (Finset.sum_map Finset.univ ev
            (fun j ↦ ‖s N (m j.succ) - s N (m j.castSucc)‖ ^ (2 : ℝ))).symm
      _ ≤ ∑ j : Fin (2 * L + 1), ‖s N (m j.succ) - s N (m j.castSucc)‖ ^ (2 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ by positivity)
      _ ≤ 2 * ‖s N‖ ^ (2 : ℝ) :=
          (le_add_of_nonneg_right (by positivity)).trans (tuple_sum_le_two_mul_norm_rpow (s N) m)
      _ ≤ 2 * C₀ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) (hs_le N) zero_le_two) zero_le_two
  have hδ2 : 0 < δ ^ (2 : ℝ) := Real.rpow_pos_of_pos hδ 2
  obtain ⟨L, hL⟩ := exists_nat_gt ((2 * C₀ ^ (2 : ℝ)) / δ ^ (2 : ℝ))
  have hgt : 2 * C₀ ^ (2 : ℝ) < (L : ℝ) * δ ^ (2 : ℝ) := (div_lt_iff₀ hδ2).1 hL
  have hle := hcontra_L L; push_cast at hle; linarith

/-- **Bounded completeness of the summing basis of the James space**: the summing basis
$(\sum_{i \le n} e_i)_{n \in \mathbb{N}}$ of `SequenceSpace.JamesSpace ℝ 2` is boundedly
complete. -/
theorem isBoundedlyComplete_summingBasis : summingBasis.IsBoundedlyComplete := by
  rw [summingBasis.isBoundedlyComplete_iff]
  intro c ⟨C₀, hC₀⟩
  let s (N : ℕ) : SequenceSpace.JamesSpace ℝ 2 := ∑ i ∈ Finset.range N, c i • summingVec i
  have hs_le (N : ℕ) : ‖s N‖ ≤ C₀ := hC₀ (mem_range_self N)
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete (cauchySeq_sum_range_of_summingVec_bdd hs_le)
  let a : ℕ → ℝ := fun k ↦ S - ∑ i ∈ Finset.range k, c i
  have ha0 : Tendsto a atTop (𝓝 0) := by rw [← sub_self S]; exact tendsto_const_nhds.sub hS
  have ha_diff (k : ℕ) : a k - a (k + 1) = c k := by
    dsimp only [a]; rw [Finset.sum_range_succ]; ring
  have hs_pt (k : ℕ) : Tendsto (fun N ↦ s N k) atTop (𝓝 (a k)) := by
    refine (hS.sub tendsto_const_nhds).congr' ?_
    filter_upwards [eventually_ge_atTop k] with N hNk
    dsimp only [s]; rw [sum_range_smul_summingVec_apply, sum_Ico_eq_sum_range_sub c hNk]
  have ha_var : varENorm 2 a ≤ ENNReal.ofReal C₀ := by
    refine varENorm_le_iff.2 fun k m ↦ ?_
    have hterm (i : Fin (k + 1)) :
        Tendsto (fun N ↦ ‖s N (m (cycleNext i)) - s N (m i)‖ₑ ^ (2 : ℝ))
          atTop (𝓝 (‖a (m (cycleNext i)) - a (m i)‖ₑ ^ (2 : ℝ))) :=
      ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto _).comp
        ((hs_pt (m (cycleNext i))).sub (hs_pt (m i))).eNorm
    have ht : Tendsto (fun N ↦ tupleENorm 2 m (⇑(s N))) atTop (𝓝 (tupleENorm 2 m a)) := by
      simp only [tupleENorm_eq_cycleNext]
      exact ((ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto _).comp
        (ENNReal.Tendsto.const_mul
          (tendsto_finset_sum_ennreal _ fun i _ ↦ hterm i) (Or.inr (by norm_num)))
    refine le_of_tendsto ht (Eventually.of_forall fun N ↦ ?_)
    exact (tupleENorm_le_varENorm 2 m ⇑(s N)).trans
      ((enorm_eq_varENorm (s N)).symm.le.trans
        (ofReal_norm (s N) ▸ ENNReal.ofReal_le_ofReal (hs_le N)))
  let x : SequenceSpace.JamesSpace ℝ 2 := ⟨a, ha0, lt_of_le_of_lt ha_var ENNReal.ofReal_lt_top⟩
  refine ⟨x, fun n ↦ ?_⟩
  rw [summingBasis_coord_apply]
  exact ha_diff n

/-- The summing basis of `SequenceSpace.JamesSpace ℝ 2` is **not** shrinking. -/
theorem not_isShrinking_summingBasis : ¬ summingBasis.IsShrinking :=
  not_isShrinking_of_forall_apply_eq_one summingBasis (fun n ↦ (norm_summingVec n).le)
    (coordCLM ℝ 2 0) fun n ↦ by simp

private lemma sum_Ico_smul_basisVec_apply (m n : ℕ) (a : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.Ico m n, a i • basisVec ℝ 2 i) k = if m ≤ k ∧ k < n then a k else 0 := by
  rw [finset_sum_apply]
  simp only [SequenceSpace.JamesSpace.smul_apply, basisVec_apply, Pi.single_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_Ico]

private lemma block_snoc_sum_le_two {a : ℕ → ℝ} {n k : ℕ}
    (hsn_le : ‖∑ i ∈ Finset.range n, a i • basisVec ℝ 2 i‖ ≤ 1)
    (μ : Fin (k + 1) ↪o ℕ) {u v : Fin (k + 1)} (huv : u ≤ v) (hvn : μ v < n) :
    (∑ j : Fin (v.1 - u.1), ‖a (μ ⟨u.1 + (j.1 + 1), by have := v.2; omega⟩) -
        a (μ ⟨u.1 + j.1, by have := v.2; omega⟩)‖ ^ (2 : ℝ)) +
      ‖a (μ v)‖ ^ (2 : ℝ) + ‖a (μ u)‖ ^ (2 : ℝ) ≤ 2 := by
  let sn : SequenceSpace.JamesSpace ℝ 2 := ∑ i ∈ Finset.range n, a i • basisVec ℝ 2 i
  let c : ℕ := v.1 - u.1
  have huvc : u.1 + c = v.1 := Nat.add_sub_of_le (Fin.le_def.1 huv)
  have hun : μ u < n := (μ.monotone huv).trans_lt hvn
  let raw : Fin ((c + 1) + 1) → ℕ := fun j ↦
    if h : j.1 ≤ c then μ ⟨u.1 + j.1, by have := v.2; omega⟩ else n
  have hraw_le {j : Fin ((c + 1) + 1)} (hj : j.1 ≤ c) :
      raw j = μ ⟨u.1 + j.1, by have := v.2; omega⟩ := dite_eq_left hj
  have hraw_last : raw (Fin.last (c + 1)) = n := dite_eq_right (by simp [Fin.val_last])
  have hmono : StrictMono raw := Fin.strictMono_iff_lt_succ.2 fun j ↦ by
    by_cases hjc : j.1 < c
    · rw [hraw_le (by rw [Fin.val_castSucc]; exact hjc.le),
        hraw_le (by rw [Fin.val_succ]; exact Nat.succ_le_of_lt hjc)]
      exact μ.strictMono (Fin.lt_def.2 (by simp only [Fin.val_castSucc, Fin.val_succ]; omega))
    · have hj_eq : j.1 = c := by have := j.2; omega
      rw [hraw_le (by rw [Fin.val_castSucc, hj_eq]),
        show j.succ = Fin.last (c + 1) from Fin.ext (by simp [Fin.val_succ, hj_eq]), hraw_last]
      have hveq :
          (⟨u.1 + j.castSucc.1, by rw [Fin.val_castSucc, hj_eq, huvc]; exact v.2⟩ : Fin (k + 1)) =
            v := Fin.ext (by rw [Fin.val_mk, Fin.val_castSucc, hj_eq, huvc])
      rwa [hveq]
  let μ' : Fin ((c + 1) + 1) ↪o ℕ := OrderEmbedding.ofStrictMono raw hmono
  have hsn_n : sn n = 0 := by
    dsimp only [sn]; rw [finset_range_sum_smul_basisVec_apply, ite_eq_right (lt_irrefl n)]
  have hsn_in {r : ℕ} (hr : r ≤ c) :
      sn (μ ⟨u.1 + r, by have := v.2; omega⟩) = a (μ ⟨u.1 + r, by have := v.2; omega⟩) := by
    have hlt_n : μ ⟨u.1 + r, by have := v.2; omega⟩ < n :=
      (μ.monotone (Fin.le_def.2 (by dsimp only; omega))).trans_lt hvn
    dsimp only [sn]; rw [finset_range_sum_smul_basisVec_apply, ite_eq_left hlt_n]
  have h1 := tuple_sum_le_two_mul_norm_rpow sn μ'
  rw [Fin.sum_univ_castSucc] at h1
  have hmid : (∑ j : Fin c, ‖sn (μ' j.castSucc.succ) - sn (μ' j.castSucc.castSucc)‖ ^ (2 : ℝ)) =
      ∑ j : Fin c, ‖a (μ ⟨u.1 + (j.1 + 1), by have := v.2; omega⟩) -
        a (μ ⟨u.1 + j.1, by have := v.2; omega⟩)‖ ^ (2 : ℝ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm1 : μ' j.castSucc.succ = μ ⟨u.1 + (j.1 + 1), by have := v.2; omega⟩ := by
      rw [OrderEmbedding.coe_ofStrictMono]
      exact hraw_le (by rw [Fin.val_succ, Fin.val_castSucc]; exact Nat.succ_le_of_lt j.2)
    have hm0 : μ' j.castSucc.castSucc = μ ⟨u.1 + j.1, by have := v.2; omega⟩ := by
      rw [OrderEmbedding.coe_ofStrictMono]
      exact hraw_le (by rw [Fin.val_castSucc, Fin.val_castSucc]; exact j.2.le)
    rw [hm1, hm0, hsn_in (Nat.succ_le_of_lt j.2), hsn_in j.2.le]
  have hend1 : ‖sn (μ' (Fin.last c).succ) - sn (μ' (Fin.last c).castSucc)‖ ^ (2 : ℝ) =
      ‖a (μ v)‖ ^ (2 : ℝ) := by
    have hmL : μ' (Fin.last c).succ = n := by
      rw [Fin.succ_last, OrderEmbedding.coe_ofStrictMono]; exact hraw_last
    have hmv : μ' (Fin.last c).castSucc = μ v := by
      rw [OrderEmbedding.coe_ofStrictMono, hraw_le (by rw [Fin.val_castSucc, Fin.val_last])]
      exact congrArg μ (Fin.ext (by simp [Fin.val_castSucc, huvc]))
    have hsn_v : sn (μ v) = a (μ v) := by
      dsimp only [sn]; rw [finset_range_sum_smul_basisVec_apply, ite_eq_left hvn]
    rw [hmL, hmv, hsn_n, hsn_v, zero_sub, norm_neg]
  have hend2 : ‖sn (μ' (Fin.last (c + 1))) - sn (μ' 0)‖ ^ (2 : ℝ) = ‖a (μ u)‖ ^ (2 : ℝ) := by
    have hmL : μ' (Fin.last (c + 1)) = n := by
      rw [OrderEmbedding.coe_ofStrictMono]; exact hraw_last
    have hmu : μ' 0 = μ u := by
      rw [OrderEmbedding.coe_ofStrictMono, hraw_le (Nat.zero_le c)]
      exact congrArg μ (Fin.ext (by simp))
    have hsn_u : sn (μ u) = a (μ u) := by
      dsimp only [sn]; rw [finset_range_sum_smul_basisVec_apply, ite_eq_left hun]
    rw [hmL, hmu, hsn_n, hsn_u, zero_sub, norm_neg]
  rw [hmid, hend1, hend2] at h1
  have h2 : 2 * ‖sn‖ ^ (2 : ℝ) ≤ 2 := by
    calc 2 * ‖sn‖ ^ (2 : ℝ) ≤ 2 * 1 ^ (2 : ℝ) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg sn) hsn_le zero_le_two) zero_le_two
      _ = 2 := by norm_num
  linarith

private lemma cycle_sum_Ico_smul_basisVec_le_two {a : ℕ → ℝ} {m n k : ℕ}
    (hsn_le : ‖∑ i ∈ Finset.range n, a i • basisVec ℝ 2 i‖ ≤ 1) (μ : Fin (k + 1) ↪o ℕ) :
    ∑ i : Fin (k + 1),
      ‖(∑ r ∈ Finset.Ico m n, a r • basisVec ℝ 2 r) (μ (cycleNext i)) -
        (∑ r ∈ Finset.Ico m n, a r • basisVec ℝ 2 r) (μ i)‖ ^ (2 : ℝ) ≤ 2 := by
  let z : SequenceSpace.JamesSpace ℝ 2 := ∑ r ∈ Finset.Ico m n, a r • basisVec ℝ 2 r
  let sn : SequenceSpace.JamesSpace ℝ 2 := ∑ r ∈ Finset.range n, a r • basisVec ℝ 2 r
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ m ≤ μ i ∧ μ i < n
  by_cases hSne : S.Nonempty
  · by_cases hall_in : ∀ i : Fin (k + 1), m ≤ μ i ∧ μ i < n
    · have heq (i : Fin (k + 1)) : z (μ i) = sn (μ i) := by
        dsimp only [z, sn]
        rw [sum_Ico_smul_basisVec_apply, finset_range_sum_smul_basisVec_apply,
          ite_eq_left (hall_in i), ite_eq_left (hall_in i).2]
      calc ∑ i : Fin (k + 1), ‖z (μ (cycleNext i)) - z (μ i)‖ ^ (2 : ℝ)
          = ∑ i : Fin (k + 1), ‖sn (μ (cycleNext i)) - sn (μ i)‖ ^ (2 : ℝ) := by simp_rw [heq]
        _ ≤ 2 * ‖sn‖ ^ (2 : ℝ) := cycle_sum_le_two_mul_norm_rpow sn μ
        _ ≤ 2 * 1 ^ (2 : ℝ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg sn) hsn_le zero_le_two) zero_le_two
        _ = 2 := by norm_num
    · obtain ⟨i₀, hi₀_out⟩ := not_forall.1 hall_in
      let u := S.min' hSne
      let v := S.max' hSne
      have hu_in : m ≤ μ u ∧ μ u < n := (Finset.mem_filter.1 (S.min'_mem hSne)).2
      have hv_in : m ≤ μ v ∧ μ v < n := (Finset.mem_filter.1 (S.max'_mem hSne)).2
      have hmem_iff (i : Fin (k + 1)) : (m ≤ μ i ∧ μ i < n) ↔ u ≤ i ∧ i ≤ v :=
        ⟨fun hi ↦ ⟨S.min'_le i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩),
          S.le_max' i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)⟩,
         fun ⟨h1, h2⟩ ↦ ⟨hu_in.1.trans (μ.monotone h1), (μ.monotone h2).trans_lt hv_in.2⟩⟩
      have hnot_both : ¬(u = 0 ∧ v = Fin.last k) := fun ⟨hu0, hvL⟩ ↦
        hi₀_out ((hmem_iff i₀).2 ⟨hu0 ▸ Fin.zero_le i₀, hvL ▸ Fin.le_last i₀⟩)
      have huv : u ≤ v := S.min'_le v (S.max'_mem hSne)
      have htuple_ub := block_snoc_sum_le_two hsn_le μ huv hv_in.2
      let innerC : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ u.1 ≤ i.1 ∧ i.1 < v.1
      let outC : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ ¬(u.1 ≤ i.1 ∧ i.1 < v.1)
      have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (k + 1) ↦ u.1 ≤ i.1 ∧ i.1 < v.1)
        (fun i ↦ ‖z (μ (cycleNext i)) - z (μ i)‖ ^ (2 : ℝ))).symm
      have hinner_eq : ∑ i ∈ innerC, ‖z (μ (cycleNext i)) - z (μ i)‖ ^ (2 : ℝ) =
          ∑ j : Fin (v.1 - u.1), ‖a (μ ⟨u.1 + (j.1 + 1), by have := v.2; omega⟩) -
            a (μ ⟨u.1 + j.1, by have := v.2; omega⟩)‖ ^ (2 : ℝ) := by
        let f : Fin (v.1 - u.1) ↪ Fin (k + 1) :=
          ⟨fun j ↦ ⟨u.1 + j.1, by have := v.2; omega⟩, fun x y h ↦ Fin.ext (by
            have h1 := congrArg Fin.val h; dsimp only at h1; omega)⟩
        have hf_val (j : Fin (v.1 - u.1)) : (f j).1 = u.1 + j.1 := rfl
        have hmap : innerC = Finset.univ.map f := by
          ext i; rw [Finset.mem_filter, Finset.mem_map]; simp only [Finset.mem_univ, true_and]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨i.1 - u.1, by omega⟩, Fin.ext ?_⟩, ?_⟩
          · rw [hf_val]; dsimp only; omega
          · rintro ⟨j, rfl⟩; rw [hf_val]; have := j.2; have := Fin.le_def.1 huv; omega
        rw [hmap, Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfk : (f j).1 < k := by rw [hf_val]; have := j.2; have := v.2; omega
        have hcn : cycleNext (f j) = ⟨u.1 + (j.1 + 1), by have := v.2; omega⟩ := by
          rw [cycleNext_of_lt hfk]; apply Fin.ext; dsimp only; rw [hf_val]; omega
        have hz1 : z (μ (f j)) = a (μ ⟨u.1 + j.1, by have := v.2; omega⟩) := by
          have hin : m ≤ μ (f j) ∧ μ (f j) < n :=
            (hmem_iff (f j)).2 ⟨Fin.le_def.2 (by rw [hf_val]; omega),
              Fin.le_def.2 (by rw [hf_val]; have := j.2; omega)⟩
          dsimp only [z]; rw [sum_Ico_smul_basisVec_apply, ite_eq_left hin]; rfl
        have hz2 : z (μ (cycleNext (f j))) = a (μ ⟨u.1 + (j.1 + 1), by have := v.2; omega⟩) := by
          rw [hcn]
          have hin : m ≤ μ ⟨u.1 + (j.1 + 1), by have := v.2; omega⟩ ∧
              μ ⟨u.1 + (j.1 + 1), by have := v.2; omega⟩ < n :=
            (hmem_iff _).2 ⟨Fin.le_def.2 (by dsimp only; omega),
              Fin.le_def.2 (by dsimp only; have := j.2; omega)⟩
          dsimp only [z]; rw [sum_Ico_smul_basisVec_apply, ite_eq_left hin]
        rw [hz1, hz2]
      let prevu : Fin (k + 1) := if _ : u.1 = 0 then Fin.last k else ⟨u.1 - 1, by omega⟩
      have hprevu_ne_v : prevu ≠ v := by
        by_cases hu0 : u.1 = 0
        · exact fun hpv ↦ hnot_both ⟨Fin.ext hu0, by simpa [prevu, hu0] using hpv.symm⟩
        · intro hpv
          have h1 := congrArg Fin.val hpv
          simp only [prevu, hu0, ↓reduceDIte] at h1
          have := Fin.le_def.1 huv; omega
      have hout_eq : ∑ i ∈ outC, ‖z (μ (cycleNext i)) - z (μ i)‖ ^ (2 : ℝ) =
          ‖a (μ u)‖ ^ (2 : ℝ) + ‖a (μ v)‖ ^ (2 : ℝ) := by
        have hsub : ({prevu, v} : Finset (Fin (k + 1))) ⊆ outC := by
          intro i hi
          rw [Finset.mem_insert, Finset.mem_singleton] at hi
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rcases hi with rfl | rfl
          · by_cases hu0 : u.1 = 0
            · simp only [prevu, hu0, ↓reduceDIte, Fin.val_last]
              intro ⟨_, hlt⟩; have := v.2; omega
            · simp only [prevu, hu0, ↓reduceDIte]; omega
          · omega
        have hzero : ∀ i ∈ outC, i ∉ ({prevu, v} : Finset (Fin (k + 1))) →
            ‖z (μ (cycleNext i)) - z (μ i)‖ ^ (2 : ℝ) = 0 := by
          intro i hi hnot
          have hnot_in := (Finset.mem_filter.1 hi).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have hi_out : ¬(u ≤ i ∧ i ≤ v) := fun ⟨h1, h2⟩ ↦
            hnot_in ⟨Fin.le_def.1 h1,
              lt_of_le_of_ne (Fin.le_def.1 h2) (fun heq ↦ hnot.2 (Fin.ext heq))⟩
          have hcn_out : ¬(u ≤ cycleNext i ∧ cycleNext i ≤ v) := by
            by_cases hik : i.1 < k
            · have hcn : (cycleNext i).1 = i.1 + 1 := by rw [cycleNext_of_lt hik]
              have hne_u : i.1 + 1 ≠ u.1 := fun h ↦ hnot.1 (Fin.ext (by
                simp only [prevu, show ¬u.1 = 0 by omega, ↓reduceDIte]; omega))
              have hne_w : i.1 ≠ v.1 := fun h ↦ hnot.2 (Fin.ext h)
              simp only [Fin.le_def, hcn] at hi_out ⊢; omega
            · have hiL : i = Fin.last k :=
                Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
              subst hiL; rw [cycleNext_last]
              have hu0 : u.1 ≠ 0 := fun h ↦ hnot.1 (by simp [prevu, h])
              simp only [Fin.le_def, Fin.val_zero]; omega
          dsimp only [z]
          rw [sum_Ico_smul_basisVec_apply, ite_eq_right (mt (hmem_iff _).1 hcn_out),
            sum_Ico_smul_basisVec_apply, ite_eq_right (mt (hmem_iff _).1 hi_out),
            sub_self, norm_zero, Real.zero_rpow two_ne_zero]
        rw [← Finset.sum_subset hsub hzero, Finset.sum_pair hprevu_ne_v]
        have hcnp : cycleNext prevu = u := by
          by_cases hu0 : u.1 = 0
          · rw [show prevu = Fin.last k by simp [prevu, hu0], cycleNext_last]
            exact Fin.ext hu0.symm
          · have hpk : prevu.1 < k := by dsimp only [prevu]; simp [hu0]; have := u.2; omega
            rw [cycleNext_of_lt hpk]; ext; dsimp only [prevu]; simp [hu0]; omega
        have hprev_out : ¬(u ≤ prevu ∧ prevu ≤ v) := by
          by_cases hu0 : u.1 = 0
          · simp only [prevu, hu0, ↓reduceDIte, Fin.le_def, Fin.val_last]
            exact fun ⟨_, h2⟩ ↦ hprevu_ne_v (Fin.ext (by simp [prevu, hu0]; omega))
          · simp only [prevu, hu0, ↓reduceDIte, Fin.le_def]; omega
        have hcnv_out : ¬(u ≤ cycleNext v ∧ cycleNext v ≤ v) := by
          by_cases hvk : v.1 < k
          · rw [cycleNext_of_lt hvk]; simp only [Fin.le_def]; omega
          · have hvL : v = Fin.last k := Fin.ext (by have := v.2; simp only [Fin.val_last]; omega)
            rw [hvL, cycleNext_last]
            exact fun ⟨h1, _⟩ ↦ hprevu_ne_v
              (by simp [prevu, Nat.eq_zero_of_le_zero (Fin.le_def.1 h1), hvL])
        dsimp only [z]
        rw [hcnp, sum_Ico_smul_basisVec_apply, ite_eq_left hu_in,
          sum_Ico_smul_basisVec_apply (k := μ prevu),
          ite_eq_right (mt (hmem_iff _).1 hprev_out), sub_zero,
          sum_Ico_smul_basisVec_apply (k := μ (cycleNext v)),
          ite_eq_right (mt (hmem_iff _).1 hcnv_out),
          sum_Ico_smul_basisVec_apply, ite_eq_left hv_in, zero_sub, norm_neg]
      linarith
  · have hz0 (i : Fin (k + 1)) : z (μ i) = 0 := by
      dsimp only [z]; rw [sum_Ico_smul_basisVec_apply, ite_eq_right]
      exact fun hi ↦ hSne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    rw [Finset.sum_eq_zero fun i _ ↦ by
      rw [hz0, hz0, sub_self, norm_zero, Real.zero_rpow two_ne_zero]]
    norm_num

/-- **Prefix-to-block contraction bound** in `SequenceSpace.JamesSpace ℝ 2`: if every initial
partial sum $\sum_{i < N} a_i e_i$ has norm at most `1`, then every block sum
$\sum_{m \le i < n} a_i e_i$ also has norm at most `1`. -/
theorem norm_sum_Ico_smul_basisVec_le_one {a : ℕ → ℝ}
    (ha : ∀ N, ‖∑ i ∈ Finset.range N, a i • basisVec ℝ 2 i‖ ≤ 1) (m n : ℕ) :
    ‖∑ i ∈ Finset.Ico m n, a i • basisVec ℝ 2 i‖ ≤ 1 := by
  let z : SequenceSpace.JamesSpace ℝ 2 := ∑ i ∈ Finset.Ico m n, a i • basisVec ℝ 2 i
  have hvar : varENorm 2 ⇑z ≤ 1 := by
    refine varENorm_le_iff.2 fun k μ ↦ ?_
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin (k + 1), ‖z (μ (cycleNext i)) - z (μ i)‖ ^ (2 : ℝ) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hconv : tupleENorm 2 μ ⇑z = ENNReal.ofReal
        (((1 / 2 : ℝ) * ∑ i : Fin (k + 1), ‖z (μ (cycleNext i)) - z (μ i)‖ ^ (2 : ℝ)) ^
          (1 / (2 : ℝ))) := by
      rw [tupleENorm_eq_cycleNext, ← ENNReal.ofReal_rpow_of_nonneg hnn (by positivity)]
      congr 1
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos two_pos,
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm]
    rw [hconv, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((1 / 2 : ℝ) * ∑ i : Fin (k + 1), ‖z (μ (cycleNext i)) - z (μ i)‖ ^ (2 : ℝ)) ^
            (1 / (2 : ℝ))
        ≤ ((1 / 2 : ℝ) * 2) ^ (1 / (2 : ℝ)) :=
          Real.rpow_le_rpow hnn
            (mul_le_mul_of_nonneg_left (cycle_sum_Ico_smul_basisVec_le_two (ha n) μ)
              (by positivity))
            (by positivity)
      _ = 1 := by norm_num
  rw [norm_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hvar

/-- Every nonempty contiguous block $\sum_{m \le i < n} e_i$ (`m < n`) of the unit vector basis in
`SequenceSpace.JamesSpace ℝ 2` has circular $2$-variation norm `1`. -/
theorem norm_sum_Ico_basisVec_eq_one {m n : ℕ} (hmn : m < n) :
    ‖∑ i ∈ Finset.Ico m n, basisVec ℝ 2 i‖ = 1 := by
  have heq : (∑ i ∈ Finset.Ico m n, basisVec ℝ 2 i) =
      ∑ i ∈ Finset.Ico m n, (1 : ℝ) • basisVec ℝ 2 i := by simp
  refine le_antisymm ?_ ?_
  · rw [heq]
    exact norm_sum_Ico_smul_basisVec_le_one
      (fun N ↦ by simpa only [one_smul] using norm_sum_range_basisVec_le_one ℝ 2 N) m n
  · have hm : (∑ i ∈ Finset.Ico m n, basisVec ℝ 2 i) m = 1 := by
      rw [heq, sum_Ico_smul_basisVec_apply, ite_eq_left ⟨le_rfl, hmn⟩]
    simpa [hm] using coord_norm_le_norm (∑ i ∈ Finset.Ico m n, basisVec ℝ 2 i) m

end JamesSpace

end

end Papers.arxiv_2104_06497
