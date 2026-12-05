module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aryaman Gupta, Simon Rubinstein-Salzedo,
   "Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$", arXiv:2102.03953,
   https://arxiv.org/abs/2102.03953. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Core Curve, Compression, Angle, and Compactness Preliminaries

Foundational definitions and elementary lemmas for Aryaman Gupta and Simon Rubinstein-Salzedo,
*Inscribed triangles of Jordan curves in $\mathbb{R}^{n}$* (`arXiv:2102.03953v1`, `CC0 1.0`).

This module establishes:
- cyclic parametrization `cyclicArc` around the basepoint `γ 0`,
- the dimensional lower bound `2 ≤ n` for any Jordan curve in `ℝ^n`,
- the last-coordinate map `lastCoord` and cylindrical compression `compressMap`,
- the local angle functions `Θ_δ` and `Θ'_δ`, their `limsup`/`liminf`, and Lemma ``,
- the positive distance separation of disjoint compact sets (Lemma ``).

## Main declarations

* `Papers.arxiv_2102_03953.cyclicArc`, `Papers.arxiv_2102_03953.two_le_of_jordanParam`.
* `Papers.arxiv_2102_03953.lastCoordIdx`, `Papers.arxiv_2102_03953.lastCoord`,
  `Papers.arxiv_2102_03953.lastBasisVec`, `Papers.arxiv_2102_03953.compressMap`.
* `Papers.arxiv_2102_03953.thetaSet`, `Papers.arxiv_2102_03953.thetaPrimeSet`,
  `Papers.arxiv_2102_03953.thetaSup`, `Papers.arxiv_2102_03953.thetaPrimeInf`,
  `Papers.arxiv_2102_03953.thetaLimsup`, `Papers.arxiv_2102_03953.thetaPrimeLiminf`,
  `Papers.arxiv_2102_03953.exists_eps_thetaSup_lt_lt_thetaPrimeInf`.
* `Papers.arxiv_2102_03953.exists_pos_le_norm_sub_of_disjoint_isCompact`.

## Source correspondence

* Section 1 (`main.tex` lines 90–100): `thetaSet`, `thetaPrimeSet`, `thetaSup`, `thetaPrimeInf`,
  `thetaLimsup`, `thetaPrimeLiminf`.
* Section 4, Lemma `` (`main.tex` lines 259–261):
  `exists_pos_le_norm_sub_of_disjoint_isCompact`.
* Section 4, Lemma `` (`main.tex` lines 265–271):
  `exists_eps_thetaSup_lt_lt_thetaPrimeInf`.
* Section 4, Definitions of `P` and `a_n` (`main.tex` lines 319–324, 352–354):
  `compressMap`, `lastCoord`.

## Formalization Notes

None.
-/

public section

open scoped EuclideanGeometry InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2102_03953

/-! ### Cyclic arc parametrization and dimension bound -/

section CyclicArc

/-- Cyclic reparametrization of a closed curve `γ : ℝ → EuclideanSpace ℝ (Fin n)` around `0`:
values at negative parameters `u < 0` wrap to `γ (u + 1)`. -/
noncomputable def cyclicArc {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  if u < 0 then γ (u + 1) else γ u

/-- Definitional unfolding of `cyclicArc`. -/
theorem cyclicArc_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    cyclicArc γ u = if u < 0 then γ (u + 1) else γ u := by
  rfl

@[simp, grind =]
theorem cyclicArc_of_nonneg {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {u : ℝ} (hu : 0 ≤ u) :
    cyclicArc γ u = γ u := by
  simp [cyclicArc, not_lt.mpr hu]

@[simp, grind =]
theorem cyclicArc_of_neg {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {u : ℝ} (hu : u < 0) :
    cyclicArc γ u = γ (u + 1) := by
  simp [cyclicArc, hu]

/-- Evaluating `cyclicArc γ` at `0` yields `γ 0`. -/
theorem cyclicArc_zero {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    cyclicArc γ 0 = γ 0 :=
  cyclicArc_of_nonneg γ le_rfl

/-- If `γ` is continuous on `[0, 1]` and satisfies `γ 0 = γ 1`, then `cyclicArc γ` is continuous
on `[-ε, ε]` whenever `0 ≤ ε ≤ 1`. -/
theorem continuousOn_cyclicArc_Icc {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1) :
    ContinuousOn (cyclicArc γ) (Set.Icc (-ε) ε) := by
  have hleft : ContinuousOn (cyclicArc γ) (Set.Icc (-ε) 0) := by
    have hshift : ContinuousOn (fun u : ℝ ↦ γ (u + 1)) (Set.Icc (-ε) 0) :=
      hcont.comp (continuous_id.add continuous_const : Continuous fun u : ℝ ↦ u + 1).continuousOn
        fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine hshift.congr fun u hu ↦ ?_
    rcases lt_or_eq_of_le hu.2 with hu_lt | rfl
    · exact cyclicArc_of_neg γ hu_lt
    · simp [hclosed]
  have hright : ContinuousOn (cyclicArc γ) (Set.Icc 0 ε) := by
    have hsub : ContinuousOn γ (Set.Icc 0 ε) := hcont.mono fun u hu ↦ ⟨hu.1, hu.2.trans hε1⟩
    exact hsub.congr fun u hu ↦ cyclicArc_of_nonneg γ hu.1
  have hunion : Set.Icc (-ε) ε = Set.Icc (-ε) 0 ∪ Set.Icc 0 ε := by
    ext u
    simp only [Set.mem_Icc, Set.mem_union]
    exact ⟨fun hu ↦ (le_total u 0).elim (fun h ↦ Or.inl ⟨hu.1, h⟩) (fun h ↦ Or.inr ⟨h, hu.2⟩),
      fun h ↦ h.elim (fun hu ↦ ⟨hu.1, hu.2.trans hε0⟩)
        (fun hu ↦ ⟨(neg_nonpos.mpr hε0).trans hu.1, hu.2⟩)⟩
  rw [hunion]
  exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc

/-- If `γ` is continuous on `[0, 1]` and `γ 0 = γ 1`, then `cyclicArc γ` is continuous on
`(-ε, ε)` for `0 < ε ≤ 1 / 2`. -/
theorem continuousOn_cyclicArc {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1) :
    ContinuousOn (cyclicArc γ) (Set.Ioo (-ε) ε) :=
  (continuousOn_cyclicArc_Icc hε0.le (by linarith) hcont hclosed).mono Set.Ioo_subset_Icc_self

/-- If `γ` is injective on `[0, 1)` and `ε ≤ 1 / 2`, then `cyclicArc γ` is injective on
`(-ε, ε)`. -/
theorem injOn_cyclicArc {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε1 : ε ≤ 1 / 2) (hinj : Set.InjOn γ (Set.Ico 0 1)) :
    Set.InjOn (cyclicArc γ) (Set.Ioo (-ε) ε) := by
  intro u hu v hv huv
  rcases le_or_gt 0 u with hu0 | hu0 <;> rcases le_or_gt 0 v with hv0 | hv0
  · simp only [cyclicArc_of_nonneg _ hu0, cyclicArc_of_nonneg _ hv0] at huv
    exact hinj ⟨hu0, by linarith [hu.2, hε1]⟩ ⟨hv0, by linarith [hv.2, hε1]⟩ huv
  · simp only [cyclicArc_of_nonneg _ hu0, cyclicArc_of_neg _ hv0] at huv
    have heq := hinj ⟨hu0, by linarith [hu.2, hε1]⟩ ⟨by linarith [hv.1, hε1], by linarith⟩ huv
    linarith [hu.2, hv.1]
  · simp only [cyclicArc_of_neg _ hu0, cyclicArc_of_nonneg _ hv0] at huv
    have heq := hinj ⟨by linarith [hu.1, hε1], by linarith⟩ ⟨hv0, by linarith [hv.2, hε1]⟩ huv
    linarith [hu.1, hv.2]
  · simp only [cyclicArc_of_neg _ hu0, cyclicArc_of_neg _ hv0] at huv
    have heq := hinj ⟨by linarith [hu.1, hε1], by linarith⟩
      ⟨by linarith [hv.1, hε1], by linarith⟩ huv
    linarith

/-- For `u ∈ (-ε, ε)` with `0 < ε ≤ 1 / 2` and `Set.InjOn γ [0, 1)`, `cyclicArc γ u = γ 0` holds
if and only if `u = 0`. -/
theorem cyclicArc_eq_zero_iff_mem_Ioo {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {ε u : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hinj : Set.InjOn γ (Set.Ico 0 1))
    (hu : u ∈ Set.Ioo (-ε) ε) : cyclicArc γ u = γ 0 ↔ u = 0 :=
  ⟨fun h ↦ injOn_cyclicArc hε1 hinj hu ⟨neg_lt_zero.mpr hε0, hε0⟩
      (h.trans (cyclicArc_zero γ).symm),
    fun h ↦ h ▸ cyclicArc_zero γ⟩

/-- For `0 < ε` and `γ 0 = γ 1`, the image `cyclicArc γ '' (-ε, ε)` coincides with
`γ '' ([0, ε) ∪ (1 - ε, 1])`. -/
theorem cyclicArc_image_Ioo {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε0 : 0 < ε) (hclosed : γ 0 = γ 1) :
    cyclicArc γ '' Set.Ioo (-ε) ε = γ '' (Set.Ico 0 ε ∪ Set.Ioc (1 - ε) 1) := by
  ext x
  simp only [Set.mem_image, Set.mem_Ioo, Set.mem_union, Set.mem_Ico, Set.mem_Ioc]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases le_or_gt 0 u with hu0 | hu0
    · exact ⟨u, Or.inl ⟨hu0, hu.2⟩, (cyclicArc_of_nonneg γ hu0).symm⟩
    · exact ⟨u + 1, Or.inr ⟨by linarith [hu.1], by linarith⟩, (cyclicArc_of_neg γ hu0).symm⟩
  · rintro ⟨t, ht | ht, rfl⟩
    · exact ⟨t, ⟨by linarith [ht.1], ht.2⟩, cyclicArc_of_nonneg γ ht.1⟩
    · rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · refine ⟨t - 1, ⟨by linarith [ht.1], by linarith⟩, ?_⟩
        rw [cyclicArc_of_neg γ (by linarith)]
        ring_nf
      · exact ⟨0, ⟨neg_lt_zero.mpr hε0, hε0⟩, by rw [cyclicArc_zero, hclosed]⟩

/-- When `0 < ε ≤ 1 / 2` and `γ` is injective on `[0, 1)`, points at parameters in `[ε, 1 - ε]`
avoid the cyclic neighborhood `cyclicArc γ '' (-ε, ε)`. -/
theorem notMem_cyclicArc_image_Ioo_of_mem_Icc {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {ε t : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hinj : Set.InjOn γ (Set.Ico 0 1))
    (ht : t ∈ Set.Icc ε (1 - ε)) : γ t ∉ cyclicArc γ '' Set.Ioo (-ε) ε := by
  rintro ⟨u, hu, hu_eq⟩
  have ht_ico : t ∈ Set.Ico 0 1 := ⟨hε0.le.trans ht.1, by linarith [ht.2]⟩
  rcases le_or_gt 0 u with hu0 | hu0
  · rw [cyclicArc_of_nonneg γ hu0] at hu_eq
    have heq := hinj ⟨hu0, by linarith [hu.2, hε1]⟩ ht_ico hu_eq
    linarith [hu.2, ht.1]
  · rw [cyclicArc_of_neg γ hu0] at hu_eq
    have heq := hinj ⟨by linarith [hu.1, hε1], by linarith⟩ ht_ico hu_eq
    linarith [hu.1, ht.2]

/-- The complement `(γ '' [0, 1]) \ (cyclicArc γ '' (-ε, ε))` equals `γ '' [ε, 1 - ε]`. -/
theorem image_Icc_diff_cyclicArc_image_Ioo {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hclosed : γ 0 = γ 1) (hinj : Set.InjOn γ (Set.Ico 0 1)) :
    (γ '' Set.Icc 0 1) \ (cyclicArc γ '' Set.Ioo (-ε) ε) = γ '' Set.Icc ε (1 - ε) := by
  ext x
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hnot⟩
    refine ⟨t, ⟨?_, ?_⟩, rfl⟩
    · by_contra! hlt
      exact hnot ⟨t, ⟨by linarith [ht.1], hlt⟩, cyclicArc_of_nonneg γ ht.1⟩
    · by_contra! hgt
      rcases lt_or_eq_of_le ht.2 with ht1 | rfl
      · refine hnot ⟨t - 1, ⟨by linarith, by linarith⟩, ?_⟩
        rw [cyclicArc_of_neg γ (by linarith)]
        ring_nf
      · exact hnot ⟨0, ⟨neg_lt_zero.mpr hε0, hε0⟩, by rw [cyclicArc_zero, hclosed]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, ⟨hε0.le.trans ht.1, by linarith [ht.2]⟩, rfl⟩,
      notMem_cyclicArc_image_Ioo_of_mem_Icc hε0 hε1 hinj ht⟩

/-- Every simple closed curve in `ℝ^n` forces `2 ≤ n` (neither `ℝ⁰` nor `ℝ¹` embeds a Jordan
curve). -/
theorem two_le_of_jordanParam {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    (hcont : ContinuousOn γ (Set.Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hinj : Set.InjOn γ (Set.Ico 0 1)) : 2 ≤ n := by
  by_contra! hlt
  have hne : γ (1 / 2) ≠ γ 0 := fun h ↦ by
    have := hinj ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_lt_one⟩ h
    norm_num at this
  interval_cases n
  · exact hne (Subsingleton.elim _ _)
  · let f : ℝ → ℝ := fun t ↦ γ t 0
    have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn hcont
    have hf01 : f 0 = f 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hclosed
    have hf_ne : f (1 / 2) ≠ f 0 := fun h ↦ hne (by ext i; fin_cases i; exact h)
    have hf_inj : Set.InjOn f (Set.Ico 0 1) := fun s hs t ht hst ↦
      hinj hs ht (by ext i; fin_cases i; exact hst)
    let m : ℝ := (f 0 + f (1 / 2)) / 2
    rcases lt_or_gt_of_ne hf_ne with hlt' | hgt'
    · have hm1 : m ∈ Set.Icc (f (1 / 2)) (f 0) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (hf_cont.mono fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩) hm1
      have hm2 : m ∈ Set.Icc (f (1 / 2)) (f 1) := by rw [← hf01]; exact hm1
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (hf_cont.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩) hm2
      have ht_ne1 : t ≠ 1 := fun h1 ↦ by rw [h1, ← hf01] at hft; dsimp [m] at hft; linarith
      have hs_ne : s ≠ 1 / 2 := fun h2 ↦ by rw [h2] at hfs; dsimp [m] at hfs; linarith
      have hst : s = t := hf_inj ⟨hs.1, by linarith [hs.2]⟩
        ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 ht_ne1⟩ (hfs.trans hft.symm)
      have hs_lt : s < 1 / 2 := lt_of_le_of_ne hs.2 hs_ne
      linarith [ht.1]
    · have hm1 : m ∈ Set.Icc (f 0) (f (1 / 2)) := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (hf_cont.mono fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩) hm1
      have hm2 : m ∈ Set.Icc (f 1) (f (1 / 2)) := by rw [← hf01]; exact hm1
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (hf_cont.mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩) hm2
      have ht_ne1 : t ≠ 1 := fun h1 ↦ by rw [h1, ← hf01] at hft; dsimp [m] at hft; linarith
      have hs_ne : s ≠ 1 / 2 := fun h2 ↦ by rw [h2] at hfs; dsimp [m] at hfs; linarith
      have hst : s = t := hf_inj ⟨hs.1, by linarith [hs.2]⟩
        ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 ht_ne1⟩ (hfs.trans hft.symm)
      have hs_lt : s < 1 / 2 := lt_of_le_of_ne hs.2 hs_ne
      linarith [ht.1]

end CyclicArc

/-! ### Last-coordinate projection and cylindrical compression map `P` -/

section CompressMap

/-- Index of the last coordinate in `Fin n` when `2 ≤ n`. -/
def lastCoordIdx {n : ℕ} (hn : 2 ≤ n) : Fin n :=
  ⟨n - 1, by omega⟩

/-- Definitional unfolding of `lastCoordIdx`. -/
theorem lastCoordIdx_def {n : ℕ} (hn : 2 ≤ n) : lastCoordIdx hn = ⟨n - 1, by omega⟩ := by
  rfl

/-- Last-coordinate map `a_n(r_1, ..., r_n) = r_n` on `ℝ^n`. -/
def lastCoord {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x (lastCoordIdx hn)

/-- Definitional unfolding of `lastCoord`. -/
theorem lastCoord_def {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    lastCoord hn x = x (lastCoordIdx hn) := by
  rfl

/-- The `n`-th standard unit basis vector `e_n = (0, ..., 0, 1)` in `ℝ^n`. -/
noncomputable def lastBasisVec {n : ℕ} (hn : 2 ≤ n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single (lastCoordIdx hn) 1

/-- Definitional unfolding of `lastBasisVec`. -/
theorem lastBasisVec_def {n : ℕ} (hn : 2 ≤ n) :
    lastBasisVec hn = EuclideanSpace.single (lastCoordIdx hn) (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem norm_lastBasisVec {n : ℕ} (hn : 2 ≤ n) : ‖lastBasisVec hn‖ = 1 := by
  simp [lastBasisVec]

@[simp, grind =]
theorem inner_lastBasisVec_right {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, lastBasisVec hn⟫_ℝ = lastCoord hn x := by
  rw [lastBasisVec, EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real]
  rfl

@[simp, grind =]
theorem lastCoord_lastBasisVec {n : ℕ} (hn : 2 ≤ n) : lastCoord hn (lastBasisVec hn) = 1 := by
  simp [lastCoord, lastBasisVec]

/-- Horizontal norm squared `∑_{i ≠ n - 1} x_i^2 = ‖x‖^2 - x_{n - 1}^2` is nonnegative. -/
theorem lastCoord_sq_le_norm_sq {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    (lastCoord hn x) ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hmem : lastCoordIdx hn ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
  exact Finset.single_le_sum (f := fun i : Fin n ↦ x i ^ 2) (fun _ _ ↦ sq_nonneg _) hmem

/-- Cylindrical compression map `P : ℝ^n → ℝ_{\ge 0} × ℝ ⊂ ℝ²` defined by
`P(x) = (√(‖x‖² - x_n²), x_n)`. -/
noncomputable def compressMap {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.sqrt (‖x‖ ^ 2 - (lastCoord hn x) ^ 2), lastCoord hn x]

/-- Definitional unfolding of `compressMap`. -/
theorem compressMap_def {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    compressMap hn x = !₂[Real.sqrt (‖x‖ ^ 2 - (lastCoord hn x) ^ 2), lastCoord hn x] := by
  rfl

@[simp, grind =]
theorem compressMap_apply_zero {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    compressMap hn x 0 = Real.sqrt (‖x‖ ^ 2 - (lastCoord hn x) ^ 2) := by
  rfl

@[simp, grind =]
theorem compressMap_apply_one {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    compressMap hn x 1 = lastCoord hn x := by
  rfl

theorem compressMap_first_nonneg {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ compressMap hn x 0 :=
  Real.sqrt_nonneg _

theorem continuous_compressMap {n : ℕ} (hn : 2 ≤ n) : Continuous (compressMap hn) := by
  have hlast : Continuous (lastCoord hn) :=
    (continuous_apply (lastCoordIdx hn)).comp (PiLp.continuous_ofLp 2 _)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((continuous_norm.pow 2).sub (hlast.pow 2)).sqrt
  · exact hlast

theorem compressMap_eq_one_zero_iff {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    compressMap hn x = !₂[1, 0] ↔ lastCoord hn x = 0 ∧ ‖x‖ = 1 := by
  constructor
  · intro h
    have h0 : Real.sqrt (‖x‖ ^ 2 - (lastCoord hn x) ^ 2) = 1 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 : lastCoord hn x = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [h1, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (norm_nonneg x)] at h0
    exact ⟨h1, h0⟩
  · rintro ⟨h1, hnorm⟩
    ext i
    fin_cases i
    · simp [h1, hnorm]
    · exact h1

end CompressMap

/-! ### Local angle functions `Θ_δ`, `Θ'_δ`, and Lemma `` -/

section LocalAngles

/-- Image set of `Θ_δ : (0, δ) × (0, δ) → ℝ` mapping `(s, s')` to `∠ (γ s) (γ 0) (γ s')`. -/
noncomputable def thetaSet {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) : Set ℝ :=
  (fun p : ℝ × ℝ ↦ ∠ (γ p.1) (γ 0) (γ p.2)) '' (Set.Ioo 0 δ ×ˢ Set.Ioo 0 δ)

/-- Definitional unfolding of `thetaSet`. -/
theorem thetaSet_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    thetaSet γ δ =
      (fun p : ℝ × ℝ ↦ ∠ (γ p.1) (γ 0) (γ p.2)) '' (Set.Ioo 0 δ ×ˢ Set.Ioo 0 δ) := by
  rfl

/-- Image set of `Θ'_δ : (1 - δ, 1) × (0, δ) → ℝ` mapping `(s, s')` to `∠ (γ s) (γ 0) (γ s')`. -/
noncomputable def thetaPrimeSet {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) : Set ℝ :=
  (fun p : ℝ × ℝ ↦ ∠ (γ p.1) (γ 0) (γ p.2)) '' (Set.Ioo (1 - δ) 1 ×ˢ Set.Ioo 0 δ)

/-- Definitional unfolding of `thetaPrimeSet`. -/
theorem thetaPrimeSet_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    thetaPrimeSet γ δ =
      (fun p : ℝ × ℝ ↦ ∠ (γ p.1) (γ 0) (γ p.2)) '' (Set.Ioo (1 - δ) 1 ×ˢ Set.Ioo 0 δ) := by
  rfl

theorem thetaSet_nonempty {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    (thetaSet γ δ).Nonempty :=
  ⟨∠ (γ (δ / 2)) (γ 0) (γ (δ / 2)), ⟨(δ / 2, δ / 2), ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩, rfl⟩⟩

theorem thetaPrimeSet_nonempty {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    (thetaPrimeSet γ δ).Nonempty :=
  ⟨∠ (γ (1 - δ / 2)) (γ 0) (γ (δ / 2)), ⟨(1 - δ / 2, δ / 2), ⟨⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩⟩, rfl⟩⟩

theorem thetaSet_bddAbove {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    BddAbove (thetaSet γ δ) :=
  ⟨Real.pi, by rintro _ ⟨p, -, rfl⟩; exact EuclideanGeometry.angle_le_pi _ _ _⟩

theorem thetaSet_bddBelow {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    BddBelow (thetaSet γ δ) :=
  ⟨0, by rintro _ ⟨p, -, rfl⟩; exact EuclideanGeometry.angle_nonneg _ _ _⟩

theorem thetaPrimeSet_bddAbove {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    BddAbove (thetaPrimeSet γ δ) :=
  ⟨Real.pi, by rintro _ ⟨p, -, rfl⟩; exact EuclideanGeometry.angle_le_pi _ _ _⟩

theorem thetaPrimeSet_bddBelow {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    BddBelow (thetaPrimeSet γ δ) :=
  ⟨0, by rintro _ ⟨p, -, rfl⟩; exact EuclideanGeometry.angle_nonneg _ _ _⟩

/-- Supremum `sup Θ_δ` of angles between pairs on `(0, δ)`. -/
noncomputable def thetaSup {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) : ℝ :=
  sSup (thetaSet γ δ)

/-- Definitional unfolding of `thetaSup`. -/
theorem thetaSup_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    thetaSup γ δ = sSup (thetaSet γ δ) := by
  rfl

/-- Infimum `inf Θ'_δ` of angles between `(1 - δ, 1)` and `(0, δ)`. -/
noncomputable def thetaPrimeInf {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) : ℝ :=
  sInf (thetaPrimeSet γ δ)

/-- Definitional unfolding of `thetaPrimeInf`. -/
theorem thetaPrimeInf_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    thetaPrimeInf γ δ = sInf (thetaPrimeSet γ δ) := by
  rfl

theorem thetaSup_nonneg {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ thetaSup γ δ := by
  obtain ⟨x, hx⟩ := thetaSet_nonempty γ hδ
  exact le_trans (by rcases hx with ⟨p, -, rfl⟩; exact EuclideanGeometry.angle_nonneg _ _ _)
    (le_csSup (thetaSet_bddAbove γ δ) hx)

theorem thetaSup_le_pi {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    thetaSup γ δ ≤ Real.pi :=
  csSup_le (thetaSet_nonempty γ hδ) fun _ ⟨_, _, h⟩ ↦ h ▸ EuclideanGeometry.angle_le_pi _ _ _

theorem thetaPrimeInf_nonneg {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ thetaPrimeInf γ δ :=
  le_csInf (thetaPrimeSet_nonempty γ hδ) fun _ ⟨_, _, h⟩ ↦
    h ▸ EuclideanGeometry.angle_nonneg _ _ _

theorem thetaPrimeInf_le_pi {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    thetaPrimeInf γ δ ≤ Real.pi := by
  obtain ⟨x, hx⟩ := thetaPrimeSet_nonempty γ hδ
  exact le_trans (csInf_le (thetaPrimeSet_bddBelow γ δ) hx)
    (by rcases hx with ⟨p, -, rfl⟩; exact EuclideanGeometry.angle_le_pi _ _ _)

theorem thetaSup_mono {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (h12 : δ₁ ≤ δ₂) : thetaSup γ δ₁ ≤ thetaSup γ δ₂ := by
  refine csSup_le_csSup (thetaSet_bddAbove γ δ₂) (thetaSet_nonempty γ hδ₁) ?_
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  exact ⟨p, ⟨⟨hp1.1, hp1.2.trans_le h12⟩, ⟨hp2.1, hp2.2.trans_le h12⟩⟩, rfl⟩

theorem thetaPrimeInf_anti {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁)
    (h12 : δ₁ ≤ δ₂) : thetaPrimeInf γ δ₂ ≤ thetaPrimeInf γ δ₁ := by
  refine csInf_le_csInf (thetaPrimeSet_bddBelow γ δ₂) (thetaPrimeSet_nonempty γ hδ₁) ?_
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  exact ⟨p, ⟨⟨by linarith [hp1.1], hp1.2⟩, ⟨hp2.1, hp2.2.trans_le h12⟩⟩, rfl⟩

theorem angle_le_thetaSup {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {δ s s' : ℝ}
    (hs : s ∈ Set.Ioo 0 δ) (hs' : s' ∈ Set.Ioo 0 δ) :
    ∠ (γ s) (γ 0) (γ s') ≤ thetaSup γ δ :=
  le_csSup (thetaSet_bddAbove γ δ) ⟨(s, s'), ⟨hs, hs'⟩, rfl⟩

theorem thetaPrimeInf_le_angle {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) {δ s s' : ℝ}
    (hs : s ∈ Set.Ioo (1 - δ) 1) (hs' : s' ∈ Set.Ioo 0 δ) :
    thetaPrimeInf γ δ ≤ ∠ (γ s) (γ 0) (γ s') :=
  csInf_le (thetaPrimeSet_bddBelow γ δ) ⟨(s, s'), ⟨hs, hs'⟩, rfl⟩

/-- `limsup_{δ → 0⁺} Θ_δ`, defined as `Filter.limsup (thetaSup γ) (nhdsWithin 0 (Set.Ioi 0))`. -/
noncomputable def thetaLimsup {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Filter.limsup (thetaSup γ) (nhdsWithin 0 (Set.Ioi 0))

/-- Definitional unfolding of `thetaLimsup`. -/
theorem thetaLimsup_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    thetaLimsup γ = Filter.limsup (thetaSup γ) (nhdsWithin 0 (Set.Ioi 0)) := by
  rfl

/-- `liminf_{δ → 0⁺} Θ'_δ`, defined as
`Filter.liminf (thetaPrimeInf γ) (nhdsWithin 0 (Set.Ioi 0))`. -/
noncomputable def thetaPrimeLiminf {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Filter.liminf (thetaPrimeInf γ) (nhdsWithin 0 (Set.Ioi 0))

/-- Definitional unfolding of `thetaPrimeLiminf`. -/
theorem thetaPrimeLiminf_def {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    thetaPrimeLiminf γ = Filter.liminf (thetaPrimeInf γ) (nhdsWithin 0 (Set.Ioi 0)) := by
  rfl

private lemma isCoboundedUnder_thetaSup {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    Filter.IsCoboundedUnder (· ≤ ·) (nhdsWithin 0 (Set.Ioi 0)) (thetaSup γ) :=
  Filter.isCoboundedUnder_le_of_eventually_le _
    (eventually_nhdsWithin_of_forall fun _ hδ ↦ thetaSup_nonneg γ hδ)

private lemma isCoboundedUnder_thetaPrimeInf {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    Filter.IsCoboundedUnder (· ≥ ·) (nhdsWithin 0 (Set.Ioi 0)) (thetaPrimeInf γ) :=
  Filter.isCoboundedUnder_ge_of_eventually_le _
    (eventually_nhdsWithin_of_forall fun _ hδ ↦ thetaPrimeInf_le_pi γ hδ)

/-- Equivalent infimum characterization: `thetaLimsup γ = sInf (thetaSup γ '' (0, 1 / 2))`. -/
theorem thetaLimsup_eq_sInf {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    thetaLimsup γ = sInf (thetaSup γ '' Set.Ioo 0 (1 / 2)) := by
  have hne : (thetaSup γ '' Set.Ioo 0 (1 / 2)).Nonempty :=
    ⟨thetaSup γ (1 / 4), ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hbdd : BddBelow (thetaSup γ '' Set.Ioo 0 (1 / 2)) :=
    ⟨0, by rintro _ ⟨δ, hδ, rfl⟩; exact thetaSup_nonneg γ hδ.1⟩
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro _ ⟨δ, hδ, rfl⟩
    refine Filter.limsup_le_of_le (isCoboundedUnder_thetaSup γ) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ.1] with x hx
    exact thetaSup_mono γ hx.1 hx.2.le
  · rw [thetaLimsup, Filter.limsup_eq]
    have hne' : {a : ℝ | ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), thetaSup γ δ ≤ a}.Nonempty :=
      ⟨Real.pi, eventually_nhdsWithin_of_forall fun _ hδ ↦ thetaSup_le_pi γ hδ⟩
    refine le_csInf hne' ?_
    intro a ha
    rcases Metric.mem_nhdsWithin_iff.mp ha with ⟨r, hr, hsub⟩
    set δ : ℝ := min (r / 2) (1 / 4)
    have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hδball : δ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδpos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact (csInf_le hbdd ⟨δ, ⟨hδpos, hδhalf⟩, rfl⟩).trans (hsub ⟨hδball, hδpos⟩)

/-- Equivalent supremum characterization:
`thetaPrimeLiminf γ = sSup (thetaPrimeInf γ '' (0, 1 / 2))`. -/
theorem thetaPrimeLiminf_eq_sSup {n : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin n)) :
    thetaPrimeLiminf γ = sSup (thetaPrimeInf γ '' Set.Ioo 0 (1 / 2)) := by
  have hne : (thetaPrimeInf γ '' Set.Ioo 0 (1 / 2)).Nonempty :=
    ⟨thetaPrimeInf γ (1 / 4), ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hbdd : BddAbove (thetaPrimeInf γ '' Set.Ioo 0 (1 / 2)) :=
    ⟨Real.pi, by rintro _ ⟨δ, hδ, rfl⟩; exact thetaPrimeInf_le_pi γ hδ.1⟩
  apply le_antisymm
  · rw [thetaPrimeLiminf, Filter.liminf_eq]
    have hne' : {a : ℝ | ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), a ≤ thetaPrimeInf γ δ}.Nonempty :=
      ⟨0, eventually_nhdsWithin_of_forall fun _ hδ ↦ thetaPrimeInf_nonneg γ hδ⟩
    refine csSup_le hne' ?_
    intro a ha
    rcases Metric.mem_nhdsWithin_iff.mp ha with ⟨r, hr, hsub⟩
    set δ : ℝ := min (r / 2) (1 / 4)
    have hδpos : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδhalf : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hδball : δ ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδpos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    exact (hsub ⟨hδball, hδpos⟩).trans (le_csSup hbdd ⟨δ, ⟨hδpos, hδhalf⟩, rfl⟩)
  · refine csSup_le hne ?_
    rintro _ ⟨δ, hδ, rfl⟩
    refine Filter.le_liminf_of_le (isCoboundedUnder_thetaPrimeInf γ) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ.1] with x hx
    exact thetaPrimeInf_anti γ hx.1 hx.2.le

/-- If `limsup_{δ → 0⁺} Θ_δ < θ < liminf_{δ → 0⁺} Θ'_δ`, there exists `ε ∈ (0, 1 / 2)` such that
`sup Θ_ε < θ < inf Θ'_ε`. -/
theorem exists_eps_thetaSup_lt_lt_thetaPrimeInf {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ}
    (h1 : thetaLimsup γ < θ) (h2 : θ < thetaPrimeLiminf γ) :
    ∃ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), thetaSup γ ε < θ ∧ θ < thetaPrimeInf γ ε := by
  rw [thetaLimsup_eq_sInf] at h1
  rw [thetaPrimeLiminf_eq_sSup] at h2
  have hne1 : (thetaSup γ '' Set.Ioo 0 (1 / 2)).Nonempty :=
    ⟨thetaSup γ (1 / 4), ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  have hne2 : (thetaPrimeInf γ '' Set.Ioo 0 (1 / 2)).Nonempty :=
    ⟨thetaPrimeInf γ (1 / 4), ⟨1 / 4, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  obtain ⟨_, ⟨ε₁, hε₁, rfl⟩, hlt1⟩ := exists_lt_of_csInf_lt hne1 h1
  obtain ⟨_, ⟨ε₂, hε₂, rfl⟩, hlt2⟩ := exists_lt_of_lt_csSup hne2 h2
  set ε : ℝ := min ε₁ ε₂
  have hε0 : 0 < ε := lt_min hε₁.1 hε₂.1
  have hεhalf : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) hε₁.2
  refine ⟨ε, ⟨hε0, hεhalf⟩, ?_, ?_⟩
  · exact (thetaSup_mono γ hε0 (min_le_left _ _)).trans_lt hlt1
  · exact hlt2.trans_le (thetaPrimeInf_anti γ hε0 (min_le_right _ _))

end LocalAngles

/-! ### Disjoint compact sets separation (Lemma ``) -/

section CompactSeparation

/-- Any two disjoint compact sets `A, B ⊂ ℝ^n` are separated by a strictly positive Euclidean
distance lower bound. -/
theorem exists_pos_le_norm_sub_of_disjoint_isCompact {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A) (hB : IsCompact B)
    (hdisj : Disjoint A B) : ∃ c > 0, ∀ a ∈ A, ∀ b ∈ B, c ≤ ‖a - b‖ := by
  by_cases hAne : A.Nonempty
  · by_cases hBne : B.Nonempty
    · obtain ⟨a₀, ha₀, hmin⟩ :=
        hA.exists_isMinOn hAne (Metric.continuous_infDist_pt B).continuousOn
      have ha₀_notMem : a₀ ∉ closure B := by
        rw [hB.isClosed.closure_eq]
        exact Set.disjoint_left.mp hdisj ha₀
      have hpos : 0 < Metric.infDist a₀ B :=
        (Metric.infDist_pos_iff_notMem_closure hBne).mp ha₀_notMem
      refine ⟨Metric.infDist a₀ B, hpos, fun a ha b hb ↦ ?_⟩
      rw [← dist_eq_norm]
      exact (hmin ha).trans (Metric.infDist_le_dist_of_mem hb)
    · exact ⟨1, zero_lt_one, fun _ _ b hb ↦ (hBne ⟨b, hb⟩).elim⟩
  · exact ⟨1, zero_lt_one, fun a ha _ _ ↦ (hAne ⟨a, ha⟩).elim⟩

end CompactSeparation

end Papers.arxiv_2102_03953
