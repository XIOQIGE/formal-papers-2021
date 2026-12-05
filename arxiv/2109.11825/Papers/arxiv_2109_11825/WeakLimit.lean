module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlheinz Gröchenig, Joaquim Ortega-Cerdà,
   "Marcinkiewicz-Zygmund inequalities for polynomials in Fock space", arXiv:2109.11825,
   https://arxiv.org/abs/2109.11825, DOI: https://doi.org/10.1007/s00209-022-03087-4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Data.Nat.Nth

/-!
# Weak Convergence of Planar Point Sets

Weak convergence of planar point sets in `ℂ` via localized Hausdorff distance on compact disks,
point lifting, bounded disk-count transfer, weighted sum bounds and subsequential multiplicity
limits, a multiplicity-limit counterexample, and diagonal weak compactness.

## Main declarations

- `Papers.arxiv_2109_11825.IsWeakLimit`, `Papers.arxiv_2109_11825.IsSubseqWeakLimit`: weak and
  subsequential weak convergence, `_def`/`_iff` APIs, `IsWeakLimit.comp_strictMono`,
  `IsWeakLimit.isSubseqWeakLimit`, `IsSubseqWeakLimit.comp_strictMono`, `isWeakLimit_const`,
  `isWeakLimit_singleton_inv_nat`, `not_isWeakLimit_alternating`.
- `Papers.arxiv_2109_11825.IsWeakLimit.exists_tendsto_of_mem`,
  `Papers.arxiv_2109_11825.IsWeakLimit.exists_tendsto_injective_on_finset`: point and finite-set
  lifting.
- `Papers.arxiv_2109_11825.IsWeakLimit.ncard_inter_closedBall_le_of_eventually_le`,
  `Papers.arxiv_2109_11825.IsWeakLimit.hasBoundedDiskCounts_of_eventually_local_le`: disk-count
  bound transfer.
- `Papers.arxiv_2109_11825.IsWeakLimit.eventually_sum_le_of_finite_union_uniformlyDiscrete`,
  `Papers.arxiv_2109_11825.IsWeakLimit.exists_subseq_tendsto_sum_mul_multiplicity`,
  `Papers.arxiv_2109_11825.isWeakLimit_erratumSeq_and_not_tendsto_sum`: weighted sum upper bound,
  repaired subsequential multiplicity limit, and counterexample to the un-subsequenced limit.
- `Papers.arxiv_2109_11825.isWeakLimit_range_of_tendsto`,
  `Papers.arxiv_2109_11825.exists_strictMono_range_tendsto_inter_closedBall`,
  `Papers.arxiv_2109_11825.exists_isSubseqWeakLimit_of_locally_bdd_ncard`: finite-tuple weak
  convergence without boundary avoidance, single-disk compactness, and diagonal extraction.

## Source correspondence

From `mz-fock-final.tex`:

- Section 5 (lines 1100–1108): `Papers.arxiv_2109_11825.IsWeakLimit`,
  `Papers.arxiv_2109_11825.IsSubseqWeakLimit`.
- `` (lines 1108–1116):
  `Papers.arxiv_2109_11825.IsWeakLimit.exists_subseq_tendsto_sum_mul_multiplicity`,
  `Papers.arxiv_2109_11825.IsWeakLimit.eventually_sum_le_of_finite_union_uniformlyDiscrete`,
  `Papers.arxiv_2109_11825.isWeakLimit_erratumSeq_and_not_tendsto_sum`.
- `` (i), (iii):
  `Papers.arxiv_2109_11825.IsWeakLimit.hasBoundedDiskCounts_of_eventually_local_le`,
  `Papers.arxiv_2109_11825.IsWeakLimit.eventually_sum_le_of_finite_union_uniformlyDiscrete`.
- ``: `Papers.arxiv_2109_11825.IsWeakLimit.exists_tendsto_of_mem`,
  `Papers.arxiv_2109_11825.IsWeakLimit.exists_tendsto_injective_on_finset`.
- Section 6 final proposition:
  `Papers.arxiv_2109_11825.exists_isSubseqWeakLimit_of_locally_bdd_ncard`.

## Formalization Notes

In `mz-fock-final.tex` (lines 1108–1116, ``), the source states full-sequence
convergence of weighted sums over `Λseq n ∩ B` to a multiplicity-weighted sum over `Λ ∩ B` with
`m(λ) ∈ {1, ..., K}`. This fails without passing to a subsequence and avoiding `Λ` on `∂B`: for
`Λseq n = if Even n then {0, (n + 1)⁻¹} else {0}`, `IsWeakLimit Λseq {0}` holds and each
`Λseq n` is a union of `2` `1`-uniformly discrete sets, yet the cardinality sum on `closedBall 0 1`
alternates between `2` and `1`
(`Papers.arxiv_2109_11825.isWeakLimit_erratumSeq_and_not_tendsto_sum`).
The repaired subsequential limit is
`Papers.arxiv_2109_11825.IsWeakLimit.exists_subseq_tendsto_sum_mul_multiplicity`, and the
full-sequence upper bound is
`Papers.arxiv_2109_11825.IsWeakLimit.eventually_sum_le_of_finite_union_uniformlyDiscrete`.
-/

public section

namespace Papers.arxiv_2109_11825

open Complex Filter Metric Set
open scoped Topology

/-! ### Private geometric, combinatorial, and summation helpers -/

private lemma sphere_nonempty_complex (w : ℂ) {r : ℝ} (hr : 0 ≤ r) : (sphere w r).Nonempty :=
  ⟨w + (r : ℂ), by simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]⟩

private lemma hausdorffEDist_disk_union_sphere_ne_top (s t : Set ℂ) (w : ℂ) {r : ℝ} (hr : 0 < r) :
    hausdorffEDist ((s ∩ closedBall w r) ∪ sphere w r)
      ((t ∩ closedBall w r) ∪ sphere w r) ≠ ⊤ :=
  hausdorffEDist_ne_top_of_nonempty_of_bounded
    ((sphere_nonempty_complex w hr.le).mono subset_union_right)
    ((sphere_nonempty_complex w hr.le).mono subset_union_right)
    (isBounded_closedBall.subset (union_subset inter_subset_right sphere_subset_closedBall))
    (isBounded_closedBall.subset (union_subset inter_subset_right sphere_subset_closedBall))

private lemma exists_mem_sphere_dist_le {c u v : ℂ} {r : ℝ}
    (hu : u ∈ closedBall c r) (hv : v ∉ closedBall c r) :
    ∃ p ∈ sphere c r, dist u p ≤ dist u v := by
  have hcont : ContinuousOn (fun t : ℝ ↦ dist ((1 - t) • u + t • v) c) (Icc 0 1) := by fun_prop
  have h0 : dist ((1 - (0 : ℝ)) • u + (0 : ℝ) • v) c ≤ r := by simpa [mem_closedBall] using hu
  have h1 : r ≤ dist ((1 - (1 : ℝ)) • u + (1 : ℝ) • v) c := by
    have hv' : r < dist v c := by simpa [mem_closedBall] using hv
    simpa using hv'.le
  obtain ⟨t, ⟨ht0, ht1⟩, htr⟩ := intermediate_value_Icc zero_le_one hcont ⟨h0, h1⟩
  refine ⟨(1 - t) • u + t • v, mem_sphere.mpr htr, ?_⟩
  have hsub : u - ((1 - t) • u + t • v) = t • (u - v) := by
    simp only [sub_smul, one_smul, smul_sub]; abel
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, ← dist_eq_norm]
  exact mul_le_of_le_one_left dist_nonneg ht1

private lemma tsum_subtype_eq_sum_toFinset {s : Set ℂ} (hs : s.Finite) (g : ℂ → ℝ) :
    (∑' x : ↥s, g x) = ∑ x ∈ hs.toFinset, g x := by
  classical
  let _ : Fintype ↥s := hs.fintype
  rw [tsum_fintype]
  exact Finset.sum_bij (fun x _ ↦ (x : ℂ)) (fun x _ ↦ hs.mem_toFinset.mpr x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, hs.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma exists_pos_le_finset_min {α : Type*} (s : Finset α) (f : α → ℝ) {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hf : ∀ x ∈ s, 0 < f x) :
    ∃ η : ℝ, 0 < η ∧ η ≤ r₀ ∧ ∀ x ∈ s, η ≤ f x := by
  classical
  let t : Finset ℝ := insert r₀ (s.image f)
  have ht_ne : t.Nonempty := Finset.insert_nonempty _ _
  refine ⟨t.min' ht_ne, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun x hx ↦
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hx))⟩
  rcases Finset.mem_insert.mp (Finset.min'_mem t ht_ne) with h | himg
  · exact h ▸ hr₀
  · obtain ⟨x, hx, hfx⟩ := Finset.mem_image.mp himg; exact hfx ▸ hf x hx

private lemma exists_pos_forall_dist_lt_of_continuous {F : Finset ℂ} {g : ℂ → ℝ}
    (hg : Continuous g) {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ r₀ ∧ ∀ y ∈ F, ∀ z : ℂ, dist z y < η → |g z - g y| < ε := by
  choose δ hδ_pos hδ using fun y : ℂ ↦ Metric.continuousAt_iff.mp (hg.continuousAt (x := y)) ε hε
  obtain ⟨η, hη_pos, hη_r₀, hη_δ⟩ := exists_pos_le_finset_min F δ hr₀ (fun y _ ↦ hδ_pos y)
  exact ⟨η, hη_pos, hη_r₀, fun y hy z hz ↦ by
    simpa [Real.dist_eq] using hδ y (hz.trans_le (hη_δ y hy))⟩

private lemma exists_pos_le_half_dist_on_finset (F : Finset ℂ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ η : ℝ, 0 < η ∧ η ≤ r₀ ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 2 * η ≤ dist x y := by
  obtain ⟨η, hη_pos, hη_r₀, hη_le⟩ :=
    exists_pos_le_finset_min F.offDiag (fun p ↦ dist p.1 p.2 / 2) hr₀
      (fun p hp ↦ half_pos (dist_pos.mpr (Finset.mem_offDiag.mp hp).2.2))
  exact ⟨η, hη_pos, hη_r₀, fun x hx y hy hxy ↦ by
    linarith [hη_le (x, y) (Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩)]⟩

private lemma finite_and_ncard_le_of_forall_finset_card_le {s : Set ℂ} {C : ℕ}
    (h : ∀ F : Finset ℂ, (F : Set ℂ) ⊆ s → F.card ≤ C) : s.Finite ∧ s.ncard ≤ C := by
  have hfin : s.Finite := by_contra fun hinf ↦ by
    obtain ⟨F, hFs, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (C + 1)
    have hle := h F hFs; omega
  exact ⟨hfin, (Set.ncard_eq_toFinset_card s hfin).trans_le (h hfin.toFinset (by simp))⟩

private lemma exists_strictMono_const_of_finite {α : Type*} [Finite α] (f : ℕ → α) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, f (φ k) = a := by
  obtain ⟨a, hinf⟩ := Finite.exists_infinite_fiber f
  have hset : {n | f n = a}.Infinite := Set.infinite_coe_iff.mp hinf
  exact ⟨a, Nat.nth (fun n ↦ f n = a), Nat.nth_strictMono hset, Nat.nth_mem_of_infinite hset⟩

private lemma finite_and_ncard_le_of_eq_iUnion_uniformlyDiscrete {A : Set ℂ} (w : ℂ) {R δ : ℝ}
    {K : ℕ} (hR : 0 ≤ R) {S : Fin K → Set ℂ} (hS : ∀ j, Metric.IsUniformlyDiscreteWith δ (S j))
    (hEq : A ∩ closedBall w R = ⋃ j, S j) :
    (A ∩ closedBall w R).Finite ∧
      (A ∩ closedBall w R).ncard ≤ ⌊∑ _j : Fin K, (2 * R / δ + 1) ^ 2⌋₊ := by
  rw [show A ∩ closedBall w R = (⋃ j, S j) ∩ closedBall w R by
    rw [← hEq, Set.inter_assoc, Set.inter_self]]
  obtain ⟨hf, hle⟩ := ncard_iUnion_inter_closedBall_le hS w hR
  exact ⟨hf, Nat.le_floor hle⟩

/-! ### Core definitions and basic API -/

/-- A sequence `Λseq : ℕ → Set ℂ` converges weakly to `Λ` if on every disk `closedBall w r`
(`0 < r`), `hausdorffDist ((Λseq n ∩ closedBall w r) ∪ sphere w r)` to
`((Λ ∩ closedBall w r) ∪ sphere w r)` tends to `0`. -/
def IsWeakLimit (Λseq : ℕ → Set ℂ) (Λ : Set ℂ) : Prop :=
  ∀ (w : ℂ) (r : ℝ), 0 < r → Tendsto (fun n ↦ Metric.hausdorffDist
    ((Λseq n ∩ Metric.closedBall w r) ∪ Metric.sphere w r)
    ((Λ ∩ Metric.closedBall w r) ∪ Metric.sphere w r)) atTop (𝓝 0)

/-- Definitional equation for `Papers.arxiv_2109_11825.IsWeakLimit`. -/
lemma isWeakLimit_def (Λseq : ℕ → Set ℂ) (Λ : Set ℂ) :
    IsWeakLimit Λseq Λ = (∀ (w : ℂ) (r : ℝ), 0 < r → Tendsto (fun n ↦ Metric.hausdorffDist
      ((Λseq n ∩ Metric.closedBall w r) ∪ Metric.sphere w r)
      ((Λ ∩ Metric.closedBall w r) ∪ Metric.sphere w r)) atTop (𝓝 0)) := by rfl

/-- Characterization of `Papers.arxiv_2109_11825.IsWeakLimit`. -/
@[simp, grind =] lemma isWeakLimit_iff {Λseq : ℕ → Set ℂ} {Λ : Set ℂ} :
    IsWeakLimit Λseq Λ ↔ ∀ (w : ℂ) (r : ℝ), 0 < r → Tendsto (fun n ↦ Metric.hausdorffDist
      ((Λseq n ∩ Metric.closedBall w r) ∪ Metric.sphere w r)
      ((Λ ∩ Metric.closedBall w r) ∪ Metric.sphere w r)) atTop (𝓝 0) := by
  exact Iff.rfl

/-- `Λ` is a subsequential weak limit of `Λseq` if `Λseq ∘ φ` converges weakly to `Λ` for some
strictly increasing `φ : ℕ → ℕ`. -/
def IsSubseqWeakLimit (Λseq : ℕ → Set ℂ) (Λ : Set ℂ) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeakLimit (Λseq ∘ φ) Λ

/-- Definitional equation for `Papers.arxiv_2109_11825.IsSubseqWeakLimit`. -/
lemma isSubseqWeakLimit_def (Λseq : ℕ → Set ℂ) (Λ : Set ℂ) :
    IsSubseqWeakLimit Λseq Λ = (∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeakLimit (Λseq ∘ φ) Λ) := by rfl

/-- Characterization of `Papers.arxiv_2109_11825.IsSubseqWeakLimit`. -/
@[simp, grind =] lemma isSubseqWeakLimit_iff {Λseq : ℕ → Set ℂ} {Λ : Set ℂ} :
    IsSubseqWeakLimit Λseq Λ ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ IsWeakLimit (Λseq ∘ φ) Λ := by
  exact Iff.rfl

/-- Passing to a strictly increasing subsequence preserves weak convergence. -/
theorem IsWeakLimit.comp_strictMono {Λseq : ℕ → Set ℂ} {Λ : Set ℂ} (h : IsWeakLimit Λseq Λ)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : IsWeakLimit (Λseq ∘ φ) Λ :=
  fun w r hr ↦ (h w r hr).comp hφ.tendsto_atTop

/-- Every weak limit is a subsequential weak limit. -/
theorem IsWeakLimit.isSubseqWeakLimit {Λseq : ℕ → Set ℂ} {Λ : Set ℂ} (h : IsWeakLimit Λseq Λ) :
    IsSubseqWeakLimit Λseq Λ := ⟨id, strictMono_id, h⟩

/-- A subsequential weak limit of `Λseq ∘ ψ` (`StrictMono ψ`) is a subsequential weak limit of
`Λseq`. -/
theorem IsSubseqWeakLimit.comp_strictMono {Λseq : ℕ → Set ℂ} {Λ : Set ℂ} {ψ : ℕ → ℕ}
    (h : IsSubseqWeakLimit (Λseq ∘ ψ) Λ) (hψ : StrictMono ψ) : IsSubseqWeakLimit Λseq Λ :=
  let ⟨φ, hφ, hlim⟩ := h; ⟨ψ ∘ φ, hψ.comp hφ, hlim⟩

/-- Coordinatewise convergence of finite point configurations `z : ℕ → Fin k → ℂ` to
`w : Fin k → ℂ` implies weak convergence of `Set.range (z n)` to `Set.range w` without any
boundary avoidance assumption. -/
theorem isWeakLimit_range_of_tendsto {k : ℕ} {z : ℕ → Fin k → ℂ} {w : Fin k → ℂ}
    (hz : ∀ i : Fin k, Tendsto (fun n ↦ z n i) atTop (𝓝 (w i))) :
    IsWeakLimit (fun n ↦ Set.range (z n)) (Set.range w) := by
  intro c r _
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
    Filter.eventually_all.mpr fun i ↦ (Metric.tendsto_nhds.mp (hz i)) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  have hside : ∀ (a b : Fin k → ℂ), (∀ i, dist (a i) (b i) ≤ ε / 2) →
      ∀ x ∈ (Set.range a ∩ closedBall c r) ∪ sphere c r,
        ∃ y ∈ (Set.range b ∩ closedBall c r) ∪ sphere c r, dist x y ≤ ε / 2 := by
    rintro a b hab x (⟨⟨i, rfl⟩, hxi⟩ | hxs)
    · by_cases hbi : b i ∈ closedBall c r
      · exact ⟨b i, Or.inl ⟨⟨i, rfl⟩, hbi⟩, hab i⟩
      · obtain ⟨p, hp, hdp⟩ := exists_mem_sphere_dist_le hxi hbi
        exact ⟨p, Or.inr hp, hdp.trans (hab i)⟩
    · exact ⟨x, Or.inr hxs, by simp [(half_pos hε).le]⟩
  have hle := Metric.hausdorffDist_le_of_mem_dist (half_pos hε).le
    (hside (z n) w fun i ↦ (hN n hn i).le)
    (hside w (z n) fun i ↦ by rw [dist_comm]; exact (hN n hn i).le)
  linarith

/-- Positive witness: every constant sequence of planar sets converges weakly to itself. -/
theorem isWeakLimit_const (Λ : Set ℂ) : IsWeakLimit (fun _ ↦ Λ) Λ := by
  intro w r _; simp [Metric.hausdorffDist_self_zero]

/-- Positive moving-sequence witness: `{((n + 1 : ℝ)⁻¹ : ℂ)}` converges weakly to `{0}`. -/
theorem isWeakLimit_singleton_inv_nat :
    IsWeakLimit (fun n ↦ {(((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)}) {(0 : ℂ)} := by
  have hrange : ∀ n : ℕ, Set.range (fun _ : Fin 1 ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)) =
      {(((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)} := fun n ↦ by ext x; simp
  have hrange0 : Set.range (fun _ : Fin 1 ↦ (0 : ℂ)) = {(0 : ℂ)} := by ext x; simp
  have hlim : Tendsto (fun n : ℕ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa [Function.comp_def, one_div, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [hrange, hrange0] using isWeakLimit_range_of_tendsto (k := 1)
    (z := fun n _ ↦ (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)) (w := fun _ ↦ (0 : ℂ)) (fun _ ↦ hlim)

/-- Negative witness: the alternating sequence `{0}, {1}, {0}, {1}, ...` does not converge weakly
to `{0}`. -/
theorem not_isWeakLimit_alternating :
    ¬ IsWeakLimit (fun n ↦ if Even n then {(0 : ℂ)} else {(1 : ℂ)}) {(0 : ℂ)} := by
  intro h
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (h 0 (1 / 2) (by norm_num))) (1 / 2) (by norm_num)
  have hodd : ¬ Even (2 * N + 1) := Nat.not_even_iff_odd.mpr ⟨N, rfl⟩
  have hlt := hN (2 * N + 1) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at hlt
  obtain ⟨x, hx, hdx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt'
    (Or.inl ⟨rfl, mem_closedBall_self (by norm_num)⟩) hlt
    (hausdorffEDist_disk_union_sphere_ne_top _ _ 0 (by norm_num))
  dsimp only at hx; rw [ite_eq_right hodd] at hx
  rcases hx with ⟨rfl, hxB⟩ | hxs
  · simp [mem_closedBall] at hxB; norm_num at hxB
  · rw [mem_sphere] at hxs; linarith

/-! ### Point lifting onto weak-limit sets -/

/-- Every point `μ` of a weak-limit set `Λ` is the limit of a sequence eventually lying in
`Λseq`. -/
theorem IsWeakLimit.exists_tendsto_of_mem {Λseq : ℕ → Set ℂ} {Λ : Set ℂ}
    (h : IsWeakLimit Λseq Λ) {μ : ℂ} (hμ : μ ∈ Λ) :
    ∃ u : ℕ → ℂ, (∀ᶠ n in atTop, u n ∈ Λseq n) ∧ Tendsto u atTop (𝓝 μ) := by
  let d : ℕ → ℝ := fun n ↦
    Metric.hausdorffDist ((Λseq n ∩ closedBall μ 1) ∪ sphere μ 1)
      ((Λ ∩ closedBall μ 1) ∪ sphere μ 1)
  choose u hu_mem hu_dist using fun n : ℕ ↦
    Metric.exists_dist_lt_of_hausdorffDist_lt' (Or.inl ⟨hμ, mem_closedBall_self zero_le_one⟩)
      (lt_add_of_pos_right (d n) (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹))
      (hausdorffEDist_disk_union_sphere_ne_top (Λseq n) Λ μ zero_lt_one)
  have hupper : Tendsto (fun n : ℕ ↦ d n + ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (h μ 1 zero_lt_one).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨u, ?_, tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hu_dist n).le) hupper)⟩
  filter_upwards [(tendsto_order.mp hupper).2 1 zero_lt_one] with n hn
  rcases hu_mem n with ⟨hmem, _⟩ | hs
  · exact hmem
  · exact absurd (mem_sphere.mp hs) ((hu_dist n).trans hn).ne

/-- Every finite subset `F ⊆ Λ` of a weak-limit set lifts to a family of convergent sequences that
are eventually in `Λseq` and eventually pairwise distinct. -/
theorem IsWeakLimit.exists_tendsto_injective_on_finset {Λseq : ℕ → Set ℂ} {Λ : Set ℂ}
    (h : IsWeakLimit Λseq Λ) (F : Finset ℂ) (hF : (F : Set ℂ) ⊆ Λ) :
    ∃ u : F → ℕ → ℂ,
      (∀ᶠ n in atTop, (∀ x : F, u x n ∈ Λseq n) ∧ Function.Injective (fun x : F ↦ u x n)) ∧
      ∀ x : F, Tendsto (u x) atTop (𝓝 (x : ℂ)) := by
  choose u hu_mem hu_lim using fun x : F ↦ h.exists_tendsto_of_mem (hF x.2)
  refine ⟨u, (Filter.eventually_all.mpr hu_mem).and ?_, hu_lim⟩
  have hpair : ∀ x y : F, ∀ᶠ n in atTop, x ≠ y → u x n ≠ u y n := fun x y ↦ by
    by_cases hxy : x = y
    · exact Eventually.of_forall fun _ hne ↦ absurd hxy hne
    · filter_upwards [(tendsto_order.mp ((hu_lim x).dist (hu_lim y))).1 0
        (dist_pos.mpr (Subtype.coe_ne_coe.mpr hxy))] with n hn _ using dist_pos.mp hn
  filter_upwards [Filter.eventually_all.mpr fun x ↦ Filter.eventually_all.mpr fun y ↦
    hpair x y] with n hn x y huxy using by_contra fun hne ↦ hn x y hne huxy

/-! ### Bounded disk-count transfer -/

/-- If the closed disk `Metric.closedBall w r₂` eventually meets `Λseq n` in at most `C` points,
then for every `0 ≤ r₁ < r₂`, the smaller closed disk `Metric.closedBall w r₁` meets the weak
limit `Λ` in finitely many points, of cardinality at most `C`. -/
theorem IsWeakLimit.ncard_inter_closedBall_le_of_eventually_le {Λseq : ℕ → Set ℂ} {Λ : Set ℂ}
    (h : IsWeakLimit Λseq Λ) {w : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) {C : ℕ}
    (hbound : ∀ᶠ n in atTop,
      (Λseq n ∩ Metric.closedBall w r₂).Finite ∧ (Λseq n ∩ Metric.closedBall w r₂).ncard ≤ C) :
    (Λ ∩ Metric.closedBall w r₁).Finite ∧ (Λ ∩ Metric.closedBall w r₁).ncard ≤ C := by
  classical
  have hr₂ : 0 < r₂ := hr₁.trans_lt hr
  refine finite_and_ncard_le_of_forall_finset_card_le fun F hF ↦ ?_
  obtain ⟨η, hη_pos, hη_gap, hη_sep⟩ := exists_pos_le_half_dist_on_finset F (sub_pos.mpr hr)
  obtain ⟨n, hhd_n, hfin_n, hcard_n⟩ :=
    (((tendsto_order.mp (h w r₂ hr₂)).2 η hη_pos).and hbound).exists
  have hpick : ∀ x : F, ∃ y ∈ Λseq n ∩ closedBall w r₂, dist y (x : ℂ) < η := fun x ↦ by
    have hxΛ : (x : ℂ) ∈ Λ ∧ dist (x : ℂ) w ≤ r₁ := hF x.2
    obtain ⟨y, hy, hdy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt'
      (Or.inl ⟨hxΛ.1, mem_closedBall.mpr (hxΛ.2.trans hr.le)⟩) hhd_n
      (hausdorffEDist_disk_union_sphere_ne_top (Λseq n) Λ w hr₂)
    rcases hy with hy' | hys
    · exact ⟨y, hy', hdy⟩
    · exact absurd (mem_sphere.mp hys)
        ((dist_triangle y (x : ℂ) w).trans_lt (by linarith [hxΛ.2])).ne
  choose g hg_mem hg_dist using hpick
  have hg_inj : Function.Injective g := fun x₁ x₂ hgx ↦ by
    by_contra hne
    have h2 : dist (g x₁) (x₂ : ℂ) < η := hgx ▸ hg_dist x₂
    linarith [dist_triangle_left (x₁ : ℂ) (x₂ : ℂ) (g x₁), hg_dist x₁,
      hη_sep x₁ x₁.2 x₂ x₂.2 (Subtype.coe_ne_coe.mpr hne)]
  have hsub : (Finset.univ.image g) ⊆ hfin_n.toFinset := fun y hy ↦ by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    exact hfin_n.mem_toFinset.mpr (hg_mem x)
  calc F.card = (Finset.univ : Finset F).card := (Fintype.card_coe F).symm
    _ = (Finset.univ.image g).card := (Finset.card_image_of_injective _ hg_inj).symm
    _ ≤ hfin_n.toFinset.card := Finset.card_le_card hsub
    _ = (Λseq n ∩ closedBall w r₂).ncard := (Set.ncard_eq_toFinset_card _ hfin_n).symm
    _ ≤ C := hcard_n

/-- If `Λseq n` satisfies a uniform closed-disk cardinality bound at radius `ρ > 0` on expanding
disks `‖w‖ ≤ R n` with `R n → ∞`, then any weak limit `Λ` has bounded closed-disk counts. -/
theorem IsWeakLimit.hasBoundedDiskCounts_of_eventually_local_le {Λseq : ℕ → Set ℂ} {Λ : Set ℂ}
    (h : IsWeakLimit Λseq Λ) {ρ : ℝ} (hρ : 0 < ρ) {C : ℕ} {R : ℕ → ℝ}
    (hR : Tendsto R atTop atTop)
    (hbound : ∀ᶠ n in atTop, ∀ w : ℂ, ‖w‖ ≤ R n →
      (Λseq n ∩ Metric.closedBall w ρ).Finite ∧ (Λseq n ∩ Metric.closedBall w ρ).ncard ≤ C) :
    HasBoundedDiskCounts Λ := by
  refine hasBoundedDiskCounts_iff.mpr ⟨ρ / 2, half_pos hρ, C, fun w ↦ ?_⟩
  refine h.ncard_inter_closedBall_le_of_eventually_le (half_pos hρ).le (half_lt_self hρ) ?_
  filter_upwards [hbound, hR.eventually_ge_atTop ‖w‖] with n hn hw using hn w hw

/-! ### Weighted sum upper bound, subsequential multiplicity limit, and erratum witness -/

/-- Upper-limit weighted sum bound on any compact disk: if `Λseq n ∩ Metric.closedBall w (R + 1)`
eventually decomposes into `K` `δ`-uniformly discrete subsets and `Λ ∩ Metric.closedBall w (R + 1)`
is finite, then for any continuous nonnegative `g : ℂ → ℝ` and `ε > 0`, eventually the sum of `g`
over `Λseq n ∩ Metric.closedBall w R` is at most
`K * (∑' y : ↥(Λ ∩ Metric.closedBall w (R + 1)), g y) + ε`. -/
theorem IsWeakLimit.eventually_sum_le_of_finite_union_uniformlyDiscrete
    {Λseq : ℕ → Set ℂ} {Λ : Set ℂ} (h : IsWeakLimit Λseq Λ)
    (w : ℂ) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) {K : ℕ}
    (hΛ_fin : (Λ ∩ Metric.closedBall w (R + 1)).Finite)
    (hsep : ∀ᶠ n in atTop, ∃ S : Fin K → Set ℂ,
      (∀ j, Metric.IsUniformlyDiscreteWith δ (S j)) ∧
      Λseq n ∩ Metric.closedBall w (R + 1) = ⋃ j, S j)
    {g : ℂ → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ z, 0 ≤ g z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, (Λseq n ∩ Metric.closedBall w R).Finite ∧
      (∑' x : ↥(Λseq n ∩ Metric.closedBall w R), g x) ≤
        (K : ℝ) * (∑' y : ↥(Λ ∩ Metric.closedBall w (R + 1)), g y) + ε := by
  classical
  let F : Finset ℂ := hΛ_fin.toFinset
  let M : ℝ := (K : ℝ) * (F.card : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨η, hη_pos, hη_le, hη_cont⟩ := exists_pos_forall_dist_lt_of_continuous (F := F)
    hg_cont (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < δ / 3))
    (div_pos hε hM_pos)
  have hη_lt1 : η < 1 := lt_of_le_of_lt (hη_le.trans (min_le_left _ _)) (by norm_num)
  have hη_sep : 2 * η < δ := by linarith [hη_le.trans (min_le_right _ _)]
  have hR1_pos : 0 < R + 1 := by linarith
  filter_upwards [hsep, (tendsto_order.mp (h w (R + 1) hR1_pos)).2 η hη_pos] with
    n ⟨S, hS_sep, hS_eq⟩ hhd_n
  have hsubR : Λseq n ∩ closedBall w R ⊆ Λseq n ∩ closedBall w (R + 1) :=
    inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith))
  have hfin_n : (Λseq n ∩ closedBall w R).Finite :=
    (finite_and_ncard_le_of_eq_iUnion_uniformlyDiscrete w hR1_pos.le hS_sep hS_eq).1.subset hsubR
  refine ⟨hfin_n, ?_⟩
  rw [tsum_subtype_eq_sum_toFinset hfin_n g, tsum_subtype_eq_sum_toFinset hΛ_fin g]
  let A : Finset ℂ := hfin_n.toFinset
  have hmatch : ∀ x : A, ∃ p : ℂ × Fin K, p.1 ∈ F ∧ dist (x : ℂ) p.1 < η ∧ (x : ℂ) ∈ S p.2 :=
    fun x ↦ by
      have hxR := hfin_n.mem_toFinset.mp x.2
      obtain ⟨j, hxj⟩ := mem_iUnion.mp (hS_eq ▸ hsubR hxR)
      obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
        (Or.inl (hsubR hxR)) hhd_n (hausdorffEDist_disk_union_sphere_ne_top _ _ w hR1_pos)
      rcases hy with hyΛ | hys
      · exact ⟨(y, j), hΛ_fin.mem_toFinset.mpr hyΛ, hxy, hxj⟩
      · have hdw : dist y w < R + 1 := (dist_triangle y x.1 w).trans_lt
          (by rw [dist_comm y x.1]; linarith [hxy.trans hη_lt1, mem_closedBall.mp hxR.2])
        exact absurd (mem_sphere.mp hys) hdw.ne
  choose fSub hf_F hf_dist hf_S using hmatch
  have hf_inj : Function.Injective fSub := fun x₁ x₂ hfeq ↦ by
    by_contra hne
    have h2 : dist (x₂ : ℂ) (fSub x₁).1 < η := hfeq ▸ hf_dist x₂
    linarith [dist_triangle_right (x₁ : ℂ) (x₂ : ℂ) (fSub x₁).1, hf_dist x₁,
      (hS_sep (fSub x₁).2).le_dist (hf_S x₁) (hfeq ▸ hf_S x₂) (Subtype.coe_ne_coe.mpr hne)]
  calc ∑ x ∈ A, g x ≤ ∑ x : A, (g (fSub x).1 + ε / M) := by
        rw [← Finset.sum_coe_sort A]
        exact Finset.sum_le_sum fun x _ ↦ by
          linarith [(abs_lt.mp (hη_cont (fSub x).1 (hf_F x) x.1 (hf_dist x))).2]
    _ = ∑ p ∈ (Finset.univ : Finset A).image fSub, (g p.1 + ε / M) :=
        (Finset.sum_image (f := fun p : ℂ × Fin K ↦ g p.1 + ε / M) fun _ _ _ _ h ↦ hf_inj h).symm
    _ ≤ ∑ p ∈ F ×ˢ (Finset.univ : Finset (Fin K)), (g p.1 + ε / M) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ by
          obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
          exact Finset.mem_product.mpr ⟨hf_F x, Finset.mem_univ _⟩)
          (fun p _ _ ↦ add_nonneg (hg_nn p.1) (by positivity))
    _ = (K : ℝ) * (∑ y ∈ F, g y) + (K : ℝ) * (F.card : ℝ) * (ε / M) := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]; ring
    _ ≤ (K : ℝ) * (∑ y ∈ F, g y) + ε := by
        have hle1 : (K : ℝ) * (F.card : ℝ) / M ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
        nlinarith [show (K : ℝ) * (F.card : ℝ) * (ε / M) = ((K : ℝ) * (F.card : ℝ) / M) * ε by ring]

private lemma exists_radius_gap_of_disjoint_sphere {Λ : Set ℂ} (w : ℂ) {R δ : ℝ} (hδ : 0 < δ)
    (hbdry : Λ ∩ sphere w R = ∅)
    (hΛ_fin : (Λ ∩ closedBall w R).Finite)
    (hΛ'_fin : (Λ ∩ closedBall w (R + 1 / 2)).Finite) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 2 ∧ 2 * r₀ < δ ∧
      (∀ μ ∈ hΛ_fin.toFinset, dist μ w + r₀ ≤ R) ∧
      (∀ y ∈ hΛ'_fin.toFinset, y ∉ hΛ_fin.toFinset → R + r₀ ≤ dist y w) ∧
      (∀ x ∈ hΛ_fin.toFinset, ∀ y ∈ hΛ_fin.toFinset, x ≠ y → 2 * r₀ ≤ dist x y) := by
  classical
  obtain ⟨r₁, hr₁_pos, hr₁_min, hr₁_gap⟩ := exists_pos_le_finset_min hΛ'_fin.toFinset
    (fun y ↦ |dist y w - R|) (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < δ / 3))
    (fun y hy ↦ abs_pos.mpr (sub_ne_zero.mpr fun hdist ↦ Set.notMem_empty y
      (hbdry ▸ ⟨(hΛ'_fin.mem_toFinset.mp hy).1,
        by simpa [mem_sphere, dist_eq_norm] using hdist⟩)))
  obtain ⟨r₀, hr₀_pos, hr₀_r₁, hr₀_sep⟩ := exists_pos_le_half_dist_on_finset hΛ_fin.toFinset hr₁_pos
  have hr₀_min := hr₀_r₁.trans hr₁_min
  refine ⟨r₀, hr₀_pos, hr₀_min.trans (min_le_left _ _),
    by linarith [hr₀_min.trans (min_le_right _ _)], fun μ hμ ↦ ?_, fun y hy hyF ↦ ?_, hr₀_sep⟩
  · have hμB : dist μ w ≤ R := by
      simpa [mem_closedBall] using (hΛ_fin.mem_toFinset.mp hμ).2
    have hμ' : μ ∈ hΛ'_fin.toFinset := hΛ'_fin.mem_toFinset.mpr
      ⟨(hΛ_fin.mem_toFinset.mp hμ).1,
        closedBall_subset_closedBall (by linarith) (hΛ_fin.mem_toFinset.mp hμ).2⟩
    have hle := hr₀_r₁.trans (hr₁_gap μ hμ')
    rw [abs_of_nonpos (sub_nonpos.mpr hμB)] at hle; linarith
  · have hgt : R < dist y w := by
      by_contra hle; push Not at hle
      exact hyF (hΛ_fin.mem_toFinset.mpr
        ⟨(hΛ'_fin.mem_toFinset.mp hy).1, by simpa [mem_closedBall] using hle⟩)
    have hle := hr₀_r₁.trans (hr₁_gap y hy)
    rw [abs_of_pos (sub_pos.mpr hgt)] at hle; linarith

private lemma exists_mem_toFinset_dist_lt_of_hausdorffDist_lt {A Λ : Set ℂ} (w : ℂ) {R r₀ η : ℝ}
    (hRhalf_pos : 0 < R + 1 / 2)
    (hΛ_fin : (Λ ∩ closedBall w R).Finite)
    (hΛ'_fin : (Λ ∩ closedBall w (R + 1 / 2)).Finite)
    (hr₀_half : r₀ ≤ 1 / 2) (hη_le : η ≤ r₀)
    (hr₀_out : ∀ y ∈ hΛ'_fin.toFinset, y ∉ hΛ_fin.toFinset → R + r₀ ≤ dist y w)
    (hhd : Metric.hausdorffDist
      ((A ∩ closedBall w (R + 1 / 2)) ∪ sphere w (R + 1 / 2))
      ((Λ ∩ closedBall w (R + 1 / 2)) ∪ sphere w (R + 1 / 2)) < η)
    {x : ℂ} (hx : x ∈ A ∩ closedBall w R) :
    ∃ μ ∈ hΛ_fin.toFinset, dist x μ < η := by
  obtain ⟨y, hy, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
    (Or.inl ⟨hx.1, closedBall_subset_closedBall (by linarith) hx.2⟩) hhd
    (hausdorffEDist_disk_union_sphere_ne_top _ _ w hRhalf_pos)
  have hxnorm : dist x w ≤ R := by simpa [mem_closedBall] using hx.2
  have hy_bound : dist y w < η + R := by
    have htri := dist_triangle y x w
    rw [dist_comm y x] at htri; linarith
  rcases hy with hyΛ | hys
  · by_cases hyF : y ∈ hΛ_fin.toFinset
    · exact ⟨y, hyF, hxy⟩
    · linarith [hr₀_out y (hΛ'_fin.mem_toFinset.mpr hyΛ) hyF]
  · rw [mem_sphere] at hys; linarith

private lemma local_ball_partition_of_hausdorffDist_lt {A Λ : Set ℂ} (w : ℂ) {R δ r₀ : ℝ} {K : ℕ}
    (hR : 0 < R) (hΛ_fin : (Λ ∩ closedBall w R).Finite)
    (hΛ'_fin : (Λ ∩ closedBall w (R + 1 / 2)).Finite)
    (hr₀_half : r₀ ≤ 1 / 2) (hr₀_δ : 2 * r₀ < δ)
    (hr₀_in : ∀ μ ∈ hΛ_fin.toFinset, dist μ w + r₀ ≤ R)
    (hr₀_out : ∀ y ∈ hΛ'_fin.toFinset, y ∉ hΛ_fin.toFinset → R + r₀ ≤ dist y w)
    {S : Fin K → Set ℂ} (hS_sep : ∀ j, Metric.IsUniformlyDiscreteWith δ (S j))
    (hS_eq : A ∩ closedBall w (R + 1) = ⋃ j, S j)
    (hhd : Metric.hausdorffDist
      ((A ∩ closedBall w (R + 1 / 2)) ∪ sphere w (R + 1 / 2))
      ((Λ ∩ closedBall w (R + 1 / 2)) ∪ sphere w (R + 1 / 2)) < r₀) :
    (A ∩ closedBall w R).Finite ∧
      (∀ μ ∈ hΛ_fin.toFinset, (A ∩ ball μ r₀).Finite ∧
        1 ≤ (A ∩ ball μ r₀).ncard ∧ (A ∩ ball μ r₀).ncard ≤ K) ∧
      (A ∩ closedBall w R = ⋃ μ ∈ hΛ_fin.toFinset, A ∩ ball μ r₀) := by
  classical
  have hR1_pos : 0 < R + 1 := by linarith
  have hRhalf_pos : 0 < R + 1 / 2 := by linarith
  have hfin_R : (A ∩ closedBall w R).Finite :=
    (finite_and_ncard_le_of_eq_iUnion_uniformlyDiscrete w hR1_pos.le hS_sep hS_eq).1.subset
      (inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith)))
  have hball_sub : ∀ μ ∈ hΛ_fin.toFinset, A ∩ ball μ r₀ ⊆ A ∩ closedBall w R :=
    fun μ hμ x hx ↦ ⟨hx.1, by
      rw [mem_closedBall]
      have htri := dist_triangle x μ w
      linarith [mem_ball.mp hx.2, hr₀_in μ hμ]⟩
  have hunion : A ∩ closedBall w R = ⋃ μ ∈ hΛ_fin.toFinset, A ∩ ball μ r₀ := by
    ext x; simp only [mem_iUnion, exists_prop]
    refine ⟨fun hx ↦ ?_, fun ⟨μ, hμ, hx⟩ ↦ hball_sub μ hμ hx⟩
    obtain ⟨μ, hμ, hdx⟩ := exists_mem_toFinset_dist_lt_of_hausdorffDist_lt w hRhalf_pos hΛ_fin
      hΛ'_fin hr₀_half le_rfl hr₀_out hhd hx
    exact ⟨μ, hμ, hx.1, mem_ball.mpr hdx⟩
  refine ⟨hfin_R, fun μ hμ ↦ ?_, hunion⟩
  have hfin_μ : (A ∩ ball μ r₀).Finite := hfin_R.subset (hball_sub μ hμ)
  refine ⟨hfin_μ, ?_, ?_⟩
  · obtain ⟨x, hx, hdx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt'
      (Or.inl ⟨(hΛ_fin.mem_toFinset.mp hμ).1,
        closedBall_subset_closedBall (by linarith) (hΛ_fin.mem_toFinset.mp hμ).2⟩) hhd
      (hausdorffEDist_disk_union_sphere_ne_top _ _ w hRhalf_pos)
    refine Nat.succ_le_iff.mpr ((Set.ncard_pos hfin_μ).mpr ⟨x, ?_⟩)
    rcases hx with ⟨hxA, _⟩ | hxs
    · exact ⟨hxA, mem_ball.mpr hdx⟩
    · have htri := dist_triangle x μ w
      rw [mem_sphere] at hxs; linarith [hr₀_in μ hμ]
  · have hsubU : A ∩ ball μ r₀ ⊆ ⋃ j, S j := hS_eq ▸ (hball_sub μ hμ).trans
      (inter_subset_inter_right _ (closedBall_subset_closedBall (by linarith)))
    choose jOf hjOf using fun x : hfin_μ.toFinset ↦
      mem_iUnion.mp (hsubU (hfin_μ.mem_toFinset.mp x.2))
    have hj_inj : Function.Injective jOf := fun x₁ x₂ hjeq ↦ by
      by_contra hne
      linarith [dist_triangle_right (x₁ : ℂ) (x₂ : ℂ) μ,
        (hS_sep (jOf x₁)).le_dist (hjOf x₁) (hjeq ▸ hjOf x₂) (Subtype.coe_ne_coe.mpr hne),
        mem_ball.mp (hfin_μ.mem_toFinset.mp x₁.2).2,
        mem_ball.mp (hfin_μ.mem_toFinset.mp x₂.2).2]
    rw [Set.ncard_eq_toFinset_card _ hfin_μ]
    calc hfin_μ.toFinset.card = Fintype.card hfin_μ.toFinset := (Fintype.card_coe _).symm
      _ ≤ Fintype.card (Fin K) := Fintype.card_le_of_injective jOf hj_inj
      _ = K := Fintype.card_fin K

/-- Repaired subsequential multiplicity limit on any compact disk: under weak convergence
`IsWeakLimit Λseq Λ`, boundary avoidance `Λ ∩ Metric.sphere w R = ∅` (`0 < R`), finiteness of
`Λ ∩ Metric.closedBall w R`, and eventual decomposition of `Λseq n ∩ Metric.closedBall w (R + 1)`
into `K` `δ`-uniformly discrete subsets, there exist a strictly increasing subsequence `φ : ℕ → ℕ`
and multiplicities `m : ℂ → ℕ` with `1 ≤ m μ ≤ K` on `Λ ∩ Metric.closedBall w R` such that for
every continuous `g : ℂ → ℝ`, the weighted sum of `g` over `Λseq (φ k) ∩ Metric.closedBall w R`
converges to `∑' y : ↥(Λ ∩ Metric.closedBall w R), (m y : ℝ) * g y`. -/
theorem IsWeakLimit.exists_subseq_tendsto_sum_mul_multiplicity
    {Λseq : ℕ → Set ℂ} {Λ : Set ℂ} (h : IsWeakLimit Λseq Λ)
    (w : ℂ) {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hbdry : Λ ∩ Metric.sphere w R = ∅)
    (hΛ_fin : (Λ ∩ Metric.closedBall w R).Finite)
    {K : ℕ}
    (hsep : ∀ᶠ n in atTop, ∃ S : Fin K → Set ℂ,
      (∀ j, Metric.IsUniformlyDiscreteWith δ (S j)) ∧
      Λseq n ∩ Metric.closedBall w (R + 1) = ⋃ j, S j) :
    ∃ (φ : ℕ → ℕ) (m : ℂ → ℕ),
      StrictMono φ ∧
      (∀ μ ∈ Λ ∩ Metric.closedBall w R, 1 ≤ m μ ∧ m μ ≤ K) ∧
      ∀ g : ℂ → ℝ, Continuous g →
        Tendsto (fun k ↦ ∑' x : ↥(Λseq (φ k) ∩ Metric.closedBall w R), g x) atTop
          (𝓝 (∑' y : ↥(Λ ∩ Metric.closedBall w R), (m y : ℝ) * g y)) := by
  classical
  have hR1_pos : 0 < R + 1 := by linarith
  have hRhalf_pos : 0 < R + 1 / 2 := by linarith
  have hΛ'_fin : (Λ ∩ closedBall w (R + 1 / 2)).Finite :=
    (h.ncard_inter_closedBall_le_of_eventually_le (r₂ := R + 1) hRhalf_pos.le (by linarith) <| by
      filter_upwards [hsep] with n ⟨S, hS_sep, hS_eq⟩ using
        finite_and_ncard_le_of_eq_iUnion_uniformlyDiscrete w hR1_pos.le hS_sep hS_eq).1
  let F : Finset ℂ := hΛ_fin.toFinset
  obtain ⟨r₀, hr₀_pos, hr₀_half, hr₀_δ, hr₀_in, hr₀_out, hr₀_sep⟩ :=
    exists_radius_gap_of_disjoint_sphere w hδ hbdry hΛ_fin hΛ'_fin
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (by
    filter_upwards [hsep, (tendsto_order.mp (h w (R + 1 / 2) hRhalf_pos)).2 r₀ hr₀_pos] with
      n ⟨S, hS_sep, hS_eq⟩ hhd_n using
      local_ball_partition_of_hausdorffDist_lt w hR hΛ_fin hΛ'_fin hr₀_half hr₀_δ hr₀_in hr₀_out
        hS_sep hS_eq hhd_n)
  obtain ⟨m₀, ψ, hψ_mono, hψ_eq⟩ := exists_strictMono_const_of_finite
    (fun t : ℕ ↦ (fun μ : F ↦ (⟨(Λseq (N₀ + t) ∩ ball (μ : ℂ) r₀).ncard,
      Nat.lt_succ_of_le ((hN₀ (N₀ + t) (Nat.le_add_right N₀ t)).2.1 μ μ.2).2.2⟩ : Fin (K + 1))))
  let φ : ℕ → ℕ := fun k ↦ N₀ + ψ k
  have hφ_mono : StrictMono φ := fun _ _ hab ↦ Nat.add_lt_add_left (hψ_mono hab) N₀
  let m : ℂ → ℕ := fun z ↦ if hz : z ∈ F then (m₀ ⟨z, hz⟩).1 else 0
  have hm_bounds : ∀ μ ∈ Λ ∩ closedBall w R, 1 ≤ m μ ∧ m μ ≤ K := fun μ hμ ↦ by
    have hμF : μ ∈ F := hΛ_fin.mem_toFinset.mpr hμ
    have hval := (congrArg (fun f : F → Fin (K + 1) ↦ (f ⟨μ, hμF⟩).1) (hψ_eq 0)).symm
    simpa only [m, dite_eq_left hμF, hval] using
      ((hN₀ (φ 0) (Nat.le_add_right N₀ (ψ 0))).2.1 μ hμF).2
  refine ⟨φ, m, hφ_mono, hm_bounds, fun g hg_cont ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := (K : ℝ) * (F.card : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨η, hη_pos, hη_le, hη_cont⟩ :=
    exists_pos_forall_dist_lt_of_continuous (F := F) hg_cont hr₀_pos (div_pos hε hM_pos)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp <|
    (tendsto_order.mp ((h w (R + 1 / 2) hRhalf_pos).comp hφ_mono.tendsto_atTop)).2 η hη_pos
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hstep := hN₀ (φ k) (Nat.le_add_right N₀ (ψ k))
  have hfin_μ : ∀ μ ∈ F, (Λseq (φ k) ∩ ball μ r₀).Finite := fun μ hμ ↦ (hstep.2.1 μ hμ).1
  rw [tsum_subtype_eq_sum_toFinset hstep.1 g,
    tsum_subtype_eq_sum_toFinset hΛ_fin (fun y ↦ (m y : ℝ) * g y)]
  let piece : F → Finset ℂ := fun μ ↦ (hfin_μ μ.1 μ.2).toFinset
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset F) piece := fun μ₁ _ μ₂ _ hne ↦
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      linarith [dist_triangle_left (μ₁ : ℂ) (μ₂ : ℂ) x,
        hr₀_sep μ₁.1 μ₁.2 μ₂.1 μ₂.2 (Subtype.coe_ne_coe.mpr hne),
        mem_ball.mp ((hfin_μ μ₁.1 μ₁.2).mem_toFinset.mp hx₁).2,
        mem_ball.mp ((hfin_μ μ₂.1 μ₂.2).mem_toFinset.mp hx₂).2]
  have hbiUnion : hstep.1.toFinset = (Finset.univ : Finset F).biUnion piece := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, piece]
    rw [hstep.2.2]; simp only [mem_iUnion, exists_prop, Subtype.exists]; rfl
  have hpiece_card : ∀ μ : F, (piece μ).card = m μ.1 := fun μ ↦ by
    have hcard_eq : (piece μ).card = (Λseq (φ k) ∩ ball (μ : ℂ) r₀).ncard :=
      (Set.ncard_eq_toFinset_card _ (hfin_μ μ.1 μ.2)).symm
    simpa only [m, dite_eq_left μ.2, hcard_eq] using
      congrArg (fun f : F → Fin (K + 1) ↦ (f μ).1) (hψ_eq k)
  have hpiece_close : ∀ (μ : F), ∀ x ∈ piece μ, dist x (μ : ℂ) < η := fun μ x hx ↦ by
    have hx_ball := (hfin_μ μ.1 μ.2).mem_toFinset.mp hx
    obtain ⟨μ', hμ'F, hdx'⟩ := exists_mem_toFinset_dist_lt_of_hausdorffDist_lt w hRhalf_pos hΛ_fin
      hΛ'_fin hr₀_half hη_le hr₀_out (hK₀ k hk)
      (hstep.2.2.symm ▸ mem_iUnion₂.mpr ⟨μ.1, μ.2, hx_ball⟩)
    have hμ_eq : μ' = μ.1 := by
      by_contra hne
      linarith [dist_triangle_left μ' (μ : ℂ) x, hr₀_sep μ' hμ'F μ.1 μ.2 hne,
        mem_ball.mp hx_ball.2]
    exact hμ_eq ▸ hdx'
  rw [Real.dist_eq, hbiUnion, Finset.sum_biUnion hdisj, ← Finset.sum_coe_sort F]
  have hdiff : ∑ μ : F, ∑ x ∈ piece μ, g x - ∑ μ : F, (m μ.1 : ℝ) * g μ.1 =
      ∑ μ : F, ∑ x ∈ piece μ, (g x - g μ.1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ ↦ by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hpiece_card μ]
  rw [hdiff]
  calc |∑ μ : F, ∑ x ∈ piece μ, (g x - g μ.1)|
      ≤ ∑ μ : F, ∑ x ∈ piece μ, |g x - g μ.1| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ μ : F, (m μ.1 : ℝ) * (ε / M) := Finset.sum_le_sum fun μ _ ↦ by
        calc ∑ x ∈ piece μ, |g x - g μ.1|
            ≤ ∑ _x ∈ piece μ, (ε / M) :=
              Finset.sum_le_sum fun x hx ↦ (hη_cont μ.1 μ.2 x (hpiece_close μ x hx)).le
          _ = (m μ.1 : ℝ) * (ε / M) := by rw [Finset.sum_const, nsmul_eq_mul, hpiece_card μ]
    _ ≤ ∑ _μ : F, (K : ℝ) * (ε / M) := Finset.sum_le_sum fun μ _ ↦
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (hm_bounds μ.1 (hΛ_fin.mem_toFinset.mp μ.2)).2) (by positivity)
    _ = (K : ℝ) * (F.card : ℝ) * (ε / M) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
    _ < ε := by
        have hlt1 : (K : ℝ) * (F.card : ℝ) / M < 1 := (div_lt_one hM_pos).mpr (by linarith)
        nlinarith [show (K : ℝ) * (F.card : ℝ) * (ε / M) = ((K : ℝ) * (F.card : ℝ) / M) * ε by ring]

/-- Counterexample refuting an un-subsequenced multiplicity limit:
for `Λseq n = if Even n then {0, (n + 1)⁻¹} else {0}`, `Λseq` converges weakly to `{0}` and every
`Λseq n` is a union of `2` `1`-uniformly discrete sets, yet the sum of `1` over
`Λseq n ∩ Metric.closedBall 0 1` oscillates between `2` and `1` and has no limit. -/
theorem isWeakLimit_erratumSeq_and_not_tendsto_sum :
    let Λseq : ℕ → Set ℂ := fun n ↦
      if Even n then {(0 : ℂ), (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)} else {(0 : ℂ)}
    IsWeakLimit Λseq {(0 : ℂ)} ∧
    (∀ n, ∃ S : Fin 2 → Set ℂ,
      (∀ j, Metric.IsUniformlyDiscreteWith 1 (S j)) ∧ Λseq n = ⋃ j, S j) ∧
    ¬ ∃ L : ℝ, Tendsto
      (fun n ↦ ∑' _x : ↥(Λseq n ∩ Metric.closedBall (0 : ℂ) 1), (1 : ℝ)) atTop (𝓝 L) := by
  intro Λseq
  refine ⟨?_, ?_, ?_⟩
  · let z : ℕ → Fin 2 → ℂ := fun n i ↦
      if i = 0 then 0 else if Even n then (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) else 0
    have hrange : ∀ n : ℕ, Set.range (z n) = Λseq n := fun n ↦ by
      by_cases he : Even n <;> ext x <;> simp [z, Λseq, he, Fin.exists_fin_two, eq_comm]
    have hrange0 : Set.range (fun _ : Fin 2 ↦ (0 : ℂ)) = {(0 : ℂ)} := by ext x; simp
    have hlim : ∀ i : Fin 2, Tendsto (fun n ↦ z n i) atTop (𝓝 (0 : ℂ)) := fun i ↦ by
      fin_cases i
      · simp [z]
      · refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat)
        change dist (if Even n then (((n + 1 : ℝ)⁻¹ : ℝ) : ℂ) else (0 : ℂ)) 0 ≤ 1 / ((n : ℝ) + 1)
        split_ifs
        · rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity), one_div]
        · rw [dist_self]; positivity
    simpa only [hrange, hrange0] using isWeakLimit_range_of_tendsto hlim
  · intro n
    let S : Fin 2 → Set ℂ := fun j ↦
      if j = 0 then {(0 : ℂ)}
      else if Even n then {(((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)} else {(0 : ℂ)}
    refine ⟨S, fun j ↦ ?_, by by_cases he : Even n <;> ext x <;>
      simp [Λseq, S, he, Fin.exists_fin_two]⟩
    fin_cases j
    · exact Metric.IsUniformlyDiscreteWith.of_subsingleton zero_lt_one Set.subsingleton_singleton
    · change Metric.IsUniformlyDiscreteWith 1
        (if Even n then {(((n + 1 : ℝ)⁻¹ : ℝ) : ℂ)} else {(0 : ℂ)})
      split_ifs <;>
        exact Metric.IsUniformlyDiscreteWith.of_subsingleton zero_lt_one Set.subsingleton_singleton
  · rintro ⟨L, hL⟩
    have heven : ∀ k : ℕ,
        (∑' _x : ↥(Λseq (2 * k) ∩ closedBall (0 : ℂ) 1), (1 : ℝ)) = 2 := fun k ↦ by
      let a : ℂ := (((((2 * k : ℕ) : ℝ) + 1)⁻¹ : ℝ) : ℂ)
      have ha_pos : (0 : ℝ) < ((((2 * k : ℕ) : ℝ) + 1)⁻¹) := by positivity
      have ha_ne : a ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      have ha_mem : a ∈ closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall, dist_zero_right]
        simp only [a, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos]
        exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)])
      have hset : Λseq (2 * k) ∩ closedBall (0 : ℂ) 1 = {0, a} := by
        have hEv : Even (2 * k) := ⟨k, two_mul k⟩
        ext x; dsimp only [Λseq]; rw [ite_eq_left hEv]
        simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (fun r ↦ r ▸ mem_closedBall_self zero_le_one)
          (fun r ↦ r ▸ ha_mem)⟩⟩
      have hfin : (Λseq (2 * k) ∩ closedBall (0 : ℂ) 1).Finite :=
        hset ▸ (Set.finite_singleton a).insert 0
      rw [tsum_subtype_eq_sum_toFinset hfin (fun _ ↦ (1 : ℝ)),
        show hfin.toFinset = {0, a} by ext x; simp [hset], Finset.sum_pair ha_ne.symm]; norm_num
    have hodd : ∀ k : ℕ,
        (∑' _x : ↥(Λseq (2 * k + 1) ∩ closedBall (0 : ℂ) 1), (1 : ℝ)) = 1 := fun k ↦ by
      have hset : Λseq (2 * k + 1) ∩ closedBall (0 : ℂ) 1 = {(0 : ℂ)} := by
        ext x; dsimp only [Λseq]; rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)]
        simp only [mem_inter_iff, mem_singleton_iff]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ mem_closedBall_self zero_le_one⟩⟩
      have hfin : (Λseq (2 * k + 1) ∩ closedBall (0 : ℂ) 1).Finite := hset ▸ Set.finite_singleton 0
      rw [tsum_subtype_eq_sum_toFinset hfin (fun _ ↦ (1 : ℝ)),
        show hfin.toFinset = {(0 : ℂ)} by ext x; simp [hset], Finset.sum_singleton]
    have h2 : StrictMono (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp only; omega
    have h1 : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp only; omega
    have hL2 : L = 2 := tendsto_nhds_unique (hL.comp h2.tendsto_atTop)
      (by simpa only [Function.comp_def, heven] using tendsto_const_nhds (x := (2 : ℝ)))
    have hL1 : L = 1 := tendsto_nhds_unique (hL.comp h1.tendsto_atTop)
      (by simpa only [Function.comp_def, hodd] using tendsto_const_nhds (x := (1 : ℝ)))
    linarith

/-! ### Weak compactness via single-disk compactness and diagonal extraction -/

/-- Single-disk compactness: if `Λseq n ∩ Metric.closedBall 0 R` is eventually finite of cardinality
at most `C`, then along a strictly increasing subsequence `φ`, the intersections
`Λseq (φ j) ∩ Metric.closedBall 0 R` are parameterized by a convergent sequence of `k`-tuples
`z : ℕ → Fin k → ℂ`. -/
theorem exists_strictMono_range_tendsto_inter_closedBall {Λseq : ℕ → Set ℂ} {R : ℝ} {C : ℕ}
    (hbound : ∀ᶠ n in atTop,
      (Λseq n ∩ Metric.closedBall (0 : ℂ) R).Finite ∧
      (Λseq n ∩ Metric.closedBall (0 : ℂ) R).ncard ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (k : ℕ) (z : ℕ → Fin k → ℂ) (w : Fin k → ℂ),
        (∀ j, Set.range (z j) = Λseq (φ j) ∩ Metric.closedBall (0 : ℂ) R) ∧
        (∀ i, Tendsto (fun j ↦ z j i) atTop (𝓝 (w i))) := by
  classical
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbound
  let cardFin : ℕ → Fin (C + 1) := fun t ↦
    ⟨(Λseq (N + t) ∩ closedBall (0 : ℂ) R).ncard,
      Nat.lt_succ_of_le (hN (N + t) (Nat.le_add_right N t)).2⟩
  obtain ⟨kFin, φ₁, hφ₁_mono, hφ₁_eq⟩ := exists_strictMono_const_of_finite cardFin
  let σ₁ : ℕ → ℕ := fun j ↦ N + φ₁ j
  have hσ₁_mono : StrictMono σ₁ := fun _ _ hab ↦ Nat.add_lt_add_left (hφ₁_mono hab) N
  have hfin₁ : ∀ j, (Λseq (σ₁ j) ∩ closedBall (0 : ℂ) R).Finite :=
    fun j ↦ (hN (σ₁ j) (Nat.le_add_right N (φ₁ j))).1
  have hcard₁ : ∀ j, (hfin₁ j).toFinset.card = kFin.1 := fun j ↦ by
    rw [← Set.ncard_eq_toFinset_card _ (hfin₁ j)]; exact congrArg Fin.val (hφ₁_eq j)
  let e : ∀ j, Fin kFin.1 ≃ (hfin₁ j).toFinset := fun j ↦
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hcard₁ j))).symm
  let z₁ : ℕ → Fin kFin.1 → ℂ := fun j i ↦ (e j i : ℂ)
  have hz₁_range : ∀ j, Set.range (z₁ j) = Λseq (σ₁ j) ∩ closedBall (0 : ℂ) R := fun j ↦ by
    ext x; simp only [Set.mem_range, z₁]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (hfin₁ j).mem_toFinset.mp (e j i).2,
      fun hx ↦ ⟨(e j).symm ⟨x, (hfin₁ j).mem_toFinset.mpr hx⟩, by simp⟩⟩
  have hK_compact : IsCompact (Set.univ.pi fun _ : Fin kFin.1 ↦ closedBall (0 : ℂ) R) :=
    isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) R
  obtain ⟨w, -, ψ, hψ_mono, hψ_tendsto⟩ :=
    hK_compact.tendsto_subseq (x := z₁) fun j i _ ↦ ((hfin₁ j).mem_toFinset.mp (e j i).2).2
  exact ⟨σ₁ ∘ ψ, hσ₁_mono.comp hψ_mono, kFin.1, z₁ ∘ ψ, w, fun j ↦ hz₁_range (ψ j),
    fun i ↦ (tendsto_pi_nhds.mp hψ_tendsto) i⟩

private lemma range_inter_ball_eq_of_range_inter_ball_eq {k₁ k₂ : ℕ}
    {z₁ : ℕ → Fin k₁ → ℂ} {w₁ : Fin k₁ → ℂ}
    {z₂ : ℕ → Fin k₂ → ℂ} {w₂ : Fin k₂ → ℂ} {R : ℝ}
    (hz₁ : ∀ i, Tendsto (fun j ↦ z₁ j i) atTop (𝓝 (w₁ i)))
    (hz₂ : ∀ i, Tendsto (fun j ↦ z₂ j i) atTop (𝓝 (w₂ i)))
    (heq : ∀ j, Set.range (z₁ j) ∩ ball (0 : ℂ) R = Set.range (z₂ j) ∩ ball (0 : ℂ) R) :
    Set.range w₁ ∩ ball (0 : ℂ) R = Set.range w₂ ∩ ball (0 : ℂ) R := by
  have hsub : ∀ {a b : ℕ} {za : ℕ → Fin a → ℂ} {wa : Fin a → ℂ}
      {zb : ℕ → Fin b → ℂ} {wb : Fin b → ℂ},
      (∀ i, Tendsto (fun j ↦ za j i) atTop (𝓝 (wa i))) →
      (∀ i, Tendsto (fun j ↦ zb j i) atTop (𝓝 (wb i))) →
      (∀ j, Set.range (za j) ∩ ball (0 : ℂ) R ⊆ Set.range (zb j) ∩ ball (0 : ℂ) R) →
      Set.range wa ∩ ball (0 : ℂ) R ⊆ Set.range wb ∩ ball (0 : ℂ) R := by
    rintro a b za wa zb wb hza hzb hsub_j _ ⟨⟨i, rfl⟩, hμB⟩
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp ((hza i).eventually (isOpen_ball.mem_nhds hμB))
    choose idx hidx_eq using fun t : ℕ ↦
      (hsub_j (J + t) ⟨⟨i, rfl⟩, hJ (J + t) (Nat.le_add_right J t)⟩).1
    obtain ⟨l₀, ψ, hψ_mono, hψ_eq⟩ := exists_strictMono_const_of_finite idx
    let α : ℕ → ℕ := fun n ↦ J + ψ n
    have hα_mono : StrictMono α := fun _ _ hmn ↦ Nat.add_lt_add_left (hψ_mono hmn) J
    have hlim_a : Tendsto (fun n ↦ za (α n) i) atTop (𝓝 (wa i)) :=
      (hza i).comp hα_mono.tendsto_atTop
    have hlim_b : Tendsto (fun n ↦ zb (α n) l₀) atTop (𝓝 (wb l₀)) :=
      (hzb l₀).comp hα_mono.tendsto_atTop
    have hfun_eq : (fun n ↦ zb (α n) l₀) = (fun n ↦ za (α n) i) := funext fun n ↦ by
      simpa only [α, hψ_eq n] using hidx_eq (ψ n)
    exact ⟨⟨l₀, (tendsto_nhds_unique hlim_a (hfun_eq ▸ hlim_b)).symm⟩, hμB⟩
  exact Set.Subset.antisymm (hsub hz₁ hz₂ fun j ↦ (heq j).subset)
    (hsub hz₂ hz₁ fun j ↦ (heq j).symm.subset)

/-- Weak compactness (diagonal extraction): if for every integer radius `m + 1`, `Λseq n`
eventually meets `Metric.closedBall 0 (m + 1)` in finitely many points of uniformly bounded
cardinality, then `Λseq` admits a subsequential weak limit `Λ`. -/
theorem exists_isSubseqWeakLimit_of_locally_bdd_ncard {Λseq : ℕ → Set ℂ}
    (hbdd : ∀ m : ℕ, ∃ C N : ℕ, ∀ n ≥ N,
      (Λseq n ∩ Metric.closedBall (0 : ℂ) (m + 1 : ℝ)).Finite ∧
      (Λseq n ∩ Metric.closedBall (0 : ℂ) (m + 1 : ℝ)).ncard ≤ C) :
    ∃ Λ : Set ℂ, IsSubseqWeakLimit Λseq Λ := by
  classical
  have hcomp_step : ∀ (m : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∃ (k : ℕ) (z : ℕ → Fin k → ℂ) (w : Fin k → ℂ),
          (∀ j, Set.range (z j) = Λseq (σ (τ j)) ∩ closedBall (0 : ℂ) (m + 1 : ℝ)) ∧
          (∀ i, Tendsto (fun j ↦ z j i) atTop (𝓝 (w i))) := fun m σ hσ ↦ by
    obtain ⟨C, N, hCN⟩ := hbdd m
    exact exists_strictMono_range_tendsto_inter_closedBall (Λseq := Λseq ∘ σ)
      (R := (m + 1 : ℝ)) (C := C)
      (Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ hCN (σ n) (hn.trans (hσ.id_le n))⟩)
  let base := hcomp_step 0 id strictMono_id
  let next (m : ℕ) (s : { σ : ℕ → ℕ // StrictMono σ }) := hcomp_step (m + 1) s.1 s.2
  let seq : ℕ → { σ : ℕ → ℕ // StrictMono σ } :=
    Nat.rec ⟨base.choose, base.choose_spec.1⟩ fun m s ↦
      ⟨s.1 ∘ (next m s).choose, s.2.comp (next m s).choose_spec.1⟩
  let σ : ℕ → ℕ → ℕ := fun m ↦ (seq m).1
  let τ : ℕ → ℕ → ℕ := fun m ↦ (next m (seq m)).choose
  have hτ_mono : ∀ m, StrictMono (τ m) := fun m ↦ (next m (seq m)).choose_spec.1
  have hstage : ∀ m : ℕ, ∃ (k : ℕ) (z : ℕ → Fin k → ℂ) (w : Fin k → ℂ),
      (∀ j, Set.range (z j) = Λseq (σ m j) ∩ closedBall (0 : ℂ) (m + 1 : ℝ)) ∧
      (∀ i, Tendsto (fun j ↦ z j i) atTop (𝓝 (w i))) := fun m ↦ by
    cases m with
    | zero => exact base.choose_spec.2
    | succ m => exact (next m (seq m)).choose_spec.2
  choose k z w hrange hlim using hstage
  let incl : ℕ → ℕ → ℕ → ℕ := fun m ↦ Nat.rec id fun d f ↦ f ∘ τ (m + d)
  have hincl_mono : ∀ m d, StrictMono (incl m d) := fun m d ↦ by
    induction d with | zero => exact strictMono_id | succ d ih => exact ih.comp (hτ_mono (m + d))
  have hincl_eq : ∀ m d, σ (m + d) = σ m ∘ incl m d := fun m d ↦ by
    induction d with | zero => rfl | succ d ih =>
      change σ (m + d) ∘ τ (m + d) = σ m ∘ (incl m d ∘ τ (m + d)); rw [ih]; rfl
  let φ : ℕ → ℕ := fun n ↦ σ n n
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ by
    change σ n n < (σ n ∘ τ n) (n + 1)
    exact (seq n).2 (lt_of_lt_of_le (Nat.lt_succ_self n) ((hτ_mono n).id_le (n + 1)))
  let α : ℕ → ℕ → ℕ := fun m j ↦ incl m j (m + j)
  have hα_mono : ∀ m, StrictMono (α m) := fun m ↦ strictMono_nat_of_lt_succ fun j ↦ by
    change incl m j (m + j) < incl m j (τ (m + j) (m + j + 1))
    exact hincl_mono m j
      (lt_of_lt_of_le (Nat.lt_succ_self (m + j)) ((hτ_mono (m + j)).id_le (m + j + 1)))
  have hφ_tail : ∀ m j, φ (j + m) = σ m (α m j) := fun m j ↦ by
    rw [add_comm j m]; change σ (m + j) (m + j) = σ m (incl m j (m + j)); rw [hincl_eq m j]; rfl
  have hcompat : ∀ {m m' : ℕ}, m ≤ m' →
      Set.range (w m) ∩ ball (0 : ℂ) (m + 1 : ℝ) =
        Set.range (w m') ∩ ball (0 : ℂ) (m + 1 : ℝ) := by
    intro m m' hmm'
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmm'
    refine range_inter_ball_eq_of_range_inter_ball_eq
      (z₁ := fun j ↦ z m (incl m d j)) (w₁ := w m) (z₂ := z (m + d)) (w₂ := w (m + d))
      (fun i ↦ (hlim m i).comp (hincl_mono m d).tendsto_atTop) (hlim (m + d)) (fun j ↦ ?_)
    rw [hrange m (incl m d j), hrange (m + d) j, hincl_eq m d, Function.comp_apply,
      Set.inter_assoc, Set.inter_assoc, Set.inter_eq_right.mpr ball_subset_closedBall,
      Set.inter_eq_right.mpr (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by push_cast; linarith)))]
  let Λ : Set ℂ := ⋃ m : ℕ, Set.range (w m) ∩ ball (0 : ℂ) (m + 1 : ℝ)
  refine ⟨Λ, φ, hφ_mono, fun c r hr ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (‖c‖ + r)
  have hB_sub : closedBall c r ⊆ ball (0 : ℂ) (m + 1 : ℝ) := fun x hx ↦ by
    rw [mem_ball, dist_zero_right]
    have htri := dist_triangle x c 0; simp only [dist_zero_right] at htri
    linarith [mem_closedBall.mp hx]
  have hΛ_eq : Λ ∩ closedBall c r = Set.range (w m) ∩ closedBall c r := by
    ext x; simp only [Λ, mem_inter_iff, mem_iUnion]
    refine ⟨fun ⟨⟨m', hxm', hxB'⟩, hxc⟩ ↦ ⟨?_, hxc⟩,
      fun ⟨hxm, hxc⟩ ↦ ⟨⟨m, hxm, hB_sub hxc⟩, hxc⟩⟩
    rcases le_total m' m with hle | hle
    · exact ((hcompat hle).subset ⟨hxm', hxB'⟩).1
    · exact ((hcompat hle).symm.subset ⟨hxm', hB_sub hxc⟩).1
  have hseq_eq : ∀ j, Λseq (φ (j + m)) ∩ closedBall c r =
      Set.range (z m (α m j)) ∩ closedBall c r := fun j ↦ by
    rw [hφ_tail m j, hrange m (α m j), Set.inter_assoc,
      Set.inter_eq_right.mpr (hB_sub.trans ball_subset_closedBall)]
  rw [← tendsto_add_atTop_iff_nat m]
  simpa only [Function.comp_apply, hseq_eq, hΛ_eq] using
    isWeakLimit_range_of_tendsto (fun i ↦ (hlim m i).comp (hα_mono m).tendsto_atTop) c r hr

end Papers.arxiv_2109_11825
