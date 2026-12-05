module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonios Antoniadis, Ruben Hoeksma, Sándor
   Kisfaludi-Bak, Kevin Schewior, "Online Search for a Hyperplane in High-Dimensional Euclidean
   Space", arXiv:2109.04340, https://arxiv.org/abs/2109.04340. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2109_04340.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Equivalence of Hyperplane Search and Sphere Inspection (Section 1, Proposition 1)

This module formalizes Proposition 1 (`prop:equivalence`) of Antoniadis, Hoeksma, Kisfaludi-Bak,
and Schewior, *"Online Search for a Hyperplane in High-Dimensional Euclidean Space"*
(`arXiv:2109.04340`), together with reusable arc-length (`eVariationOn`) identities for Euclidean
curves.

## Main results

- `Papers.arxiv_2109_04340.eVariationOn_smul`, `eVariationOn_lineSegment`,
  `eVariationOn_comp_affine`, `eVariationOn_reverse`, `eVariationOn_Icc_le_of_forall_lt`:
  arc-length identities for scaled, piecewise-linear, affine-reparametrized, and reversed curves.
- `Papers.arxiv_2109_04340.norm_start_le_length_of_inspectsSphere`: any continuous curve
  inspecting `S^{d-1}` starts within distance at most its arc length of the origin.
- `Papers.arxiv_2109_04340.exists_competitive_strategy_of_inspecting_closed_curve`: quantitative
  `(i) → (ii)` reduction yielding a `(12 * ℓ)`-competitive hyperplane search strategy (with
  additive constant `3 * ℓ`) from a closed curve of length `≤ ℓ` inspecting `S^{d-1}`.
- `Papers.arxiv_2109_04340.exists_inspecting_curve_of_competitive_strategy` and
  `exists_inspecting_closed_curve_of_competitive_strategy`: quantitative `(ii) → (i)` reduction
  yielding an inspecting curve of length `≤ c + ε` and a closed inspecting curve of length
  `≤ 2 * c + ε` from a `c`-competitive hyperplane search strategy.
- `Papers.arxiv_2109_04340.prop_equivalence` and `prop_equivalence_forall`: Proposition 1
  (`prop:equivalence`), both asymptotically (`∀ᶠ d in Filter.atTop`) and uniformly over all `d`.
-/

public section

namespace Papers.arxiv_2109_04340

open Set Filter
open scoped RealInnerProductSpace Pointwise NNReal ENNReal Topology

/-! ### Arc-Length (`eVariationOn`) Helpers for Euclidean Curves -/

/-- Scaling a curve in `ℝ^d` by `c : ℝ` scales its total variation by `|c|`. -/
theorem eVariationOn_smul {d : ℕ} (c : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d)) (s : Set ℝ) :
    eVariationOn (fun t ↦ c • γ t) s = ENNReal.ofReal |c| * eVariationOn γ s := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, abs_zero, ENNReal.ofReal_zero, zero_mul]
    exact eVariationOn.constant_on (fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ hx.symm.trans hy)
  · have hpos : 0 < |c| := abs_pos.mpr hc
    have hne0 : ENNReal.ofReal |c| ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have hnetop : ENNReal.ofReal |c| ≠ ∞ := ENNReal.ofReal_ne_top
    have hed : ∀ x y : EuclideanSpace ℝ (Fin d),
        edist (c • x) (c • y) = ENNReal.ofReal |c| * edist x y := fun x y ↦ by
      rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_eq_abs, ENNReal.ofReal_mul (abs_nonneg c)]
    apply le_antisymm
    · refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
      have hsum : ∑ i ∈ Finset.range n, edist (c • γ (u (i + 1))) (c • γ (u i)) =
          ENNReal.ofReal |c| * ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) := by
        simp_rw [hed, ← Finset.mul_sum]
      rw [hsum]
      exact mul_le_mul_right (eVariationOn.sum_le hu hus) _
    · rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop)]
      refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
      rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hnetop), mul_comm]
      have hsum : ENNReal.ofReal |c| * ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) =
          ∑ i ∈ Finset.range n, edist (c • γ (u (i + 1))) (c • γ (u i)) := by
        simp_rw [hed, ← Finset.mul_sum]
      rw [hsum]
      exact eVariationOn.sum_le (f := fun t ↦ c • γ t) hu hus

/-- The arc length of the linear interpolation from `x` to `y` on `[a, b]` (`a < b`) equals
`edist x y`. -/
theorem eVariationOn_lineSegment {d : ℕ} (x y : EuclideanSpace ℝ (Fin d))
    {a b : ℝ} (hab : a < b) :
    eVariationOn (fun t ↦ ((b - t) / (b - a)) • x + ((t - a) / (b - a)) • y) (Icc a b) =
      edist x y := by
  let f : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ ((b - t) / (b - a)) • x + ((t - a) / (b - a)) • y
  have hba : 0 < b - a := sub_pos.mpr hab
  have hfeq : ∀ t : ℝ, f t = x + ((t - a) / (b - a)) • (y - x) := fun t ↦ by
    have hcoeff : (b - t) / (b - a) = 1 - (t - a) / (b - a) := by field_simp [hba.ne']; ring
    simp only [f, hcoeff, sub_smul, one_smul, smul_sub]
    abel
  have hfa : f a = x := by simp [hfeq]
  have hfb : f b = y := by simp [hfeq, div_self hba.ne']
  apply le_antisymm
  · refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
    have hterm : ∀ i, edist (f (u (i + 1))) (f (u i)) =
        ENNReal.ofReal (((u (i + 1) - u i) / (b - a)) * ‖y - x‖) := fun i ↦ by
      rw [edist_dist, dist_eq_norm, hfeq, hfeq]
      have hsub : x + ((u (i + 1) - a) / (b - a)) • (y - x) -
          (x + ((u i - a) / (b - a)) • (y - x)) =
          ((u (i + 1) - u i) / (b - a)) • (y - x) := by
        have hc : (u (i + 1) - a) / (b - a) - (u i - a) / (b - a) =
            (u (i + 1) - u i) / (b - a) := by ring
        rw [add_sub_add_left_eq_sub, ← sub_smul, hc]
      rw [hsub, norm_smul, Real.norm_of_nonneg]
      exact div_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i))) hba.le
    calc
      ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
          = ∑ i ∈ Finset.range n, ENNReal.ofReal (((u (i + 1) - u i) / (b - a)) * ‖y - x‖) := by
            simp_rw [hterm]
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n, ((u (i + 1) - u i) / (b - a)) * ‖y - x‖) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro i _
            exact mul_nonneg (div_nonneg (sub_nonneg.mpr (hu (Nat.le_succ i))) hba.le)
              (norm_nonneg _)
      _ = ENNReal.ofReal (((u n - u 0) / (b - a)) * ‖y - x‖) := by
            congr 1
            have hfac : (∑ i ∈ Finset.range n, ((u (i + 1) - u i) / (b - a)) * ‖y - x‖) =
                (∑ i ∈ Finset.range n, (u (i + 1) - u i)) / (b - a) * ‖y - x‖ := by
              rw [← Finset.sum_mul, ← Finset.sum_div]
            rw [hfac, Finset.sum_range_sub u n]
      _ ≤ ENNReal.ofReal (1 * ‖y - x‖) := by
            apply ENNReal.ofReal_le_ofReal
            have hle1 : (u n - u 0) / (b - a) ≤ 1 := by
              rw [div_le_one hba]
              linarith [(hus n).2, (hus 0).1]
            exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
      _ = edist x y := by rw [one_mul, edist_dist, dist_eq_norm, norm_sub_rev]
  · calc
      edist x y = edist (f a) (f b) := by rw [hfa, hfb]
      _ ≤ eVariationOn f (Icc a b) :=
            eVariationOn.edist_le f (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)

/-- Affine increasing reparametrization preserves arc length. -/
theorem eVariationOn_comp_affine {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d))
    {a b c e : ℝ} (hab : a < b) (hce : c < e) :
    eVariationOn (fun t ↦ γ (c + ((t - a) / (b - a)) * (e - c))) (Icc a b) =
      eVariationOn γ (Icc c e) := by
  let φ : ℝ → ℝ := fun t ↦ c + ((t - a) / (b - a)) * (e - c)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hec : 0 < e - c := sub_pos.mpr hce
  have hmono : MonotoneOn φ (Icc a b) := by
    intro s _ t _ hst
    simp only [φ]
    have hdiv : (s - a) / (b - a) ≤ (t - a) / (b - a) :=
      div_le_div_of_nonneg_right (by linarith) hba.le
    linarith [mul_le_mul_of_nonneg_right hdiv hec.le]
  have himg : φ '' Icc a b = Icc c e := by
    ext y
    simp only [mem_image, mem_Icc, φ]
    constructor
    · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
      have h0 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr hta) hba.le
      have h1 : (t - a) / (b - a) ≤ 1 := (div_le_one hba).mpr (by linarith)
      constructor <;> nlinarith
    · rintro ⟨hcy, hye⟩
      let t : ℝ := a + ((y - c) / (e - c)) * (b - a)
      refine ⟨t, ⟨?_, ?_⟩, ?_⟩
      · have h0 : 0 ≤ (y - c) / (e - c) := div_nonneg (sub_nonneg.mpr hcy) hec.le
        nlinarith
      · have h1 : (y - c) / (e - c) ≤ 1 := (div_le_one hec).mpr (by linarith)
        nlinarith
      · simp only [t]
        field_simp [hba.ne', hec.ne']
        ring
  have hcomp := eVariationOn.comp_eq_of_monotoneOn γ φ hmono
  simpa only [Function.comp_def, himg] using hcomp

/-- Time reversal preserves arc length on `[a, b]`. -/
theorem eVariationOn_reverse {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (a b : ℝ) :
    eVariationOn (fun t ↦ γ (a + b - t)) (Icc a b) = eVariationOn γ (Icc a b) := by
  let φ : ℝ → ℝ := fun t ↦ a + b - t
  have hanti : AntitoneOn φ (Icc a b) := fun _ _ _ _ hst ↦ by simp only [φ]; linarith
  have himg : φ '' Icc a b = Icc a b := by
    ext y
    simp only [mem_image, mem_Icc, φ]
    constructor
    · rintro ⟨t, ⟨hta, htb⟩, rfl⟩; constructor <;> linarith
    · rintro ⟨hay, hyb⟩; exact ⟨a + b - y, ⟨by linarith, by linarith⟩, by ring⟩
  have hcomp := eVariationOn.comp_eq_of_antitoneOn γ φ hanti
  simpa only [Function.comp_def, himg] using hcomp

/-- If a curve is continuous on `[a, b]` (`a < b`) and its variation on `[a, u]` is bounded by `L`
for every `u ∈ [a, b)`, then its variation on `[a, b]` is also bounded by `L`. -/
theorem eVariationOn_Icc_le_of_forall_lt {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} {L : ℝ≥0∞} (hab : a < b) (hcont : ContinuousOn γ (Icc a b))
    (hbound : ∀ u ∈ Ico a b, eVariationOn γ (Icc a u) ≤ L) :
    eVariationOn γ (Icc a b) ≤ L := by
  have hleft : ContinuousWithinAt γ (Iic b) b := by
    have hsub : Icc a b ∈ 𝓝[Iic b] b := Icc_mem_nhdsLE hab
    exact (hcont b (right_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin hsub
  rw [← eVariationOn.eVariationOn_Ico_eq_Icc_of_continuousWithinAt hleft]
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  have hun : u n ∈ Ico a b := hus n
  calc
    ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i))
        ≤ eVariationOn γ (Icc a (u n)) :=
          eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _) fun i hi ↦
            ⟨(hus i).1, hu hi⟩
    _ ≤ L := hbound (u n) hun

/-! ### Starting-Point Distance Bound -/

/-- Any continuous curve `γ` on `[0, 1]` inspecting `S^{d-1}` has `‖γ 0‖ ≤ length(γ)`
(proof of Proposition 1, second bullet, `main.tex:118`). -/
theorem norm_start_le_length_of_inspectsSphere {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hinsp : InspectsSphere (γ '' Icc 0 1)) :
    ENNReal.ofReal ‖γ 0‖ ≤ eVariationOn γ (Icc 0 1) := by
  by_cases h0 : γ 0 = 0
  · simp [h0]
  · have hpos : 0 < ‖γ 0‖ := norm_pos_iff.mpr h0
    let n : EuclideanSpace ℝ (Fin d) := -(‖γ 0‖⁻¹ • γ 0)
    have hn_norm : ‖n‖ = 1 := by
      rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have hn_sph : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp [hn_norm]
    obtain ⟨_, ⟨t1, ht1, rfl⟩, hsee⟩ := setSees_iff.mp (hinsp.setSees hn_sph)
    rw [pointSees_iff_one_le_inner hn_sph] at hsee
    have hinner_t1 : ⟪γ 0, γ t1⟫ ≤ -‖γ 0‖ := by
      have h1 : ⟪γ t1, n⟫ = -(‖γ 0‖⁻¹ * ⟪γ 0, γ t1⟫) := by
        simp only [n, inner_neg_right, inner_smul_right, real_inner_comm (γ 0) (γ t1)]
      rw [h1] at hsee
      have hmul := mul_le_mul_of_nonneg_left hsee hpos.le
      rw [mul_one, mul_neg, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul
      linarith
    have hinner_0 : 0 ≤ ⟪γ 0, γ 0⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_nonneg _
    have hcont_f : ContinuousOn (fun t ↦ ⟪γ 0, γ t⟫) (Icc 0 t1) :=
      (continuous_const.inner continuous_id).comp_continuousOn
        (hcont.mono (Icc_subset_Icc_right ht1.2))
    have hzero_mem : (0 : ℝ) ∈ Icc (⟪γ 0, γ t1⟫) (⟪γ 0, γ 0⟫) :=
      ⟨by linarith, hinner_0⟩
    obtain ⟨s, hs, hgs⟩ := intermediate_value_Icc' ht1.1 hcont_f hzero_mem
    dsimp only at hgs
    have hs01 : s ∈ Icc 0 1 := ⟨hs.1, hs.2.trans ht1.2⟩
    have hdist : ‖γ 0‖ ≤ dist (γ 0) (γ s) := by
      rw [dist_eq_norm]
      have hsq : ‖γ 0‖ ^ 2 ≤ ‖γ 0‖ * ‖γ 0 - γ s‖ := by
        calc
          ‖γ 0‖ ^ 2 = ⟪γ 0, γ 0⟫ - ⟪γ 0, γ s⟫ := by rw [real_inner_self_eq_norm_sq, hgs, sub_zero]
          _ = ⟪γ 0, γ 0 - γ s⟫ := (inner_sub_right _ _ _).symm
          _ ≤ |⟪γ 0, γ 0 - γ s⟫| := le_abs_self _
          _ ≤ ‖γ 0‖ * ‖γ 0 - γ s‖ := abs_real_inner_le_norm _ _
      nlinarith
    calc
      ENNReal.ofReal ‖γ 0‖ ≤ ENNReal.ofReal (dist (γ 0) (γ s)) := ENNReal.ofReal_le_ofReal hdist
      _ = edist (γ 0) (γ s) := (edist_dist _ _).symm
      _ ≤ eVariationOn γ (Icc 0 1) :=
            eVariationOn.edist_le γ (left_mem_Icc.mpr zero_le_one) hs01

/-! ### Proposition 1, Direction `(i) → (ii)` -/

/-- Phase `k` of the doubling strategy built from a closed inspecting curve `γ` on `[0, 1]`. -/
private noncomputable def doublingPhase {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (u : ℝ) : EuclideanSpace ℝ (Fin d) :=
  if u ≤ 1 / 3 then ((3 * u) * (2 : ℝ) ^ k) • γ 0
  else if u ≤ 2 / 3 then ((2 : ℝ) ^ k) • γ (3 * u - 1)
  else ((3 - 3 * u) * (2 : ℝ) ^ k) • γ 0

private lemma doublingPhase_zero {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    doublingPhase γ k 0 = 0 := by
  dsimp only [doublingPhase]
  split_ifs with h1 h2
  · simp
  · norm_num at h1
  · norm_num at h1

private lemma doublingPhase_one {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    doublingPhase γ k 1 = 0 := by
  dsimp only [doublingPhase]
  split_ifs with h1 h2
  · norm_num at h1
  · norm_num at h2
  · norm_num

private lemma doublingPhase_eq_left {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    {u : ℝ} (hu : u ≤ 1 / 3) :
    doublingPhase γ k u = ((3 * u) * (2 : ℝ) ^ k) • γ 0 := by
  dsimp only [doublingPhase]
  split_ifs with h1
  · rfl
  · exact False.elim (h1 hu)

private lemma doublingPhase_eq_mid {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) (k : ℕ)
    {u : ℝ} (hu1 : 1 / 3 ≤ u) (hu2 : u ≤ 2 / 3) :
    doublingPhase γ k u = ((2 : ℝ) ^ k) • γ (3 * u - 1) := by
  dsimp only [doublingPhase]
  split_ifs with h1
  · have hu' : u = 1 / 3 := le_antisymm h1 hu1
    subst hu'
    norm_num
  · rfl

private lemma doublingPhase_eq_right {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hclosed : γ 0 = γ 1) (k : ℕ) {u : ℝ} (hu1 : 2 / 3 ≤ u) :
    doublingPhase γ k u = ((3 - 3 * u) * (2 : ℝ) ^ k) • γ 0 := by
  dsimp only [doublingPhase]
  split_ifs with h1 h2
  · linarith
  · have hu' : u = 2 / 3 := le_antisymm h2 hu1
    subst hu'
    have h1' : (3 : ℝ) * (2 / 3) - 1 = 1 := by ring
    have h2' : (3 : ℝ) - 3 * (2 / 3) = 1 := by ring
    rw [h1', h2', one_mul, ← hclosed]
  · rfl

private lemma continuousOn_doublingPhase {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1) (k : ℕ) :
    ContinuousOn (doublingPhase γ k) (Icc 0 1) := by
  have h1 : ContinuousOn (doublingPhase γ k) (Icc 0 (1 / 3)) := by
    refine ContinuousOn.congr ?_ (fun u hu ↦ doublingPhase_eq_left γ k hu.2)
    fun_prop
  have h2 : ContinuousOn (doublingPhase γ k) (Icc (1 / 3) (2 / 3)) := by
    refine ContinuousOn.congr ?_ (fun u hu ↦ doublingPhase_eq_mid γ k hu.1 hu.2)
    have hlin : ContinuousOn (fun u : ℝ ↦ 3 * u - 1) (Icc (1 / 3) (2 / 3)) := by fun_prop
    exact ContinuousOn.const_smul
      (hcont.comp hlin fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩) ((2 : ℝ) ^ k)
  have h3 : ContinuousOn (doublingPhase γ k) (Icc (2 / 3) 1) := by
    refine ContinuousOn.congr ?_ (fun u hu ↦ doublingPhase_eq_right hclosed k hu.1)
    fun_prop
  have h12 : ContinuousOn (doublingPhase γ k) (Icc 0 (2 / 3)) := by
    have hunion : Icc (0 : ℝ) (2 / 3) = Icc 0 (1 / 3) ∪ Icc (1 / 3) (2 / 3) :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hunion : Icc (0 : ℝ) 1 = Icc 0 (2 / 3) ∪ Icc (2 / 3) 1 :=
    (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
  rw [hunion]
  exact h12.union_of_isClosed h3 isClosed_Icc isClosed_Icc

/-- Quantitative `(i) → (ii)` direction of Proposition 1 (`prop:equivalence`): a closed curve of
length at most `ℓ` inspecting `S^{d-1}` yields a `(12 * ℓ)`-competitive strategy (with additive
constant `3 * ℓ`) for the `d`-Dimensional Hyperplane Search Problem. -/
theorem exists_competitive_strategy_of_inspecting_closed_curve {d : ℕ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hcont : ContinuousOn γ (Icc 0 1)) (hclosed : γ 0 = γ 1)
    (hinsp : InspectsSphere (γ '' Icc 0 1))
    (hlen : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal ℓ) :
    ∃ ζ : ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn ζ (Ici 0) ∧ ζ 0 = 0 ∧
      ∀ H ∈ hyperplaneSet d,
        Visits ζ H ∧
        eVariationOn ζ (Icc 0 (hittingTime ζ H)) ≤
          ENNReal.ofReal (12 * ℓ * Metric.infDist 0 H + 3 * ℓ) := by
  have hstart : ENNReal.ofReal ‖γ 0‖ ≤ ENNReal.ofReal ℓ :=
    (norm_start_le_length_of_inspectsSphere hcont hinsp).trans hlen
  have hnorm0 : ‖γ 0‖ ≤ ℓ := (ENNReal.ofReal_le_ofReal_iff hℓ).mp hstart
  let ζ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ doublingPhase γ (Nat.floor t) (t - (Nat.floor t : ℝ))
  have hζ_phase : ∀ (k : ℕ), EqOn ζ (fun t ↦ doublingPhase γ k (t - (k : ℝ)))
      (Icc (k : ℝ) ((k : ℝ) + 1)) := by
    intro k t ht
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · have hfl : Nat.floor t = k :=
        (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht.1)).mpr ⟨ht.1, hlt⟩
      simp [ζ, hfl]
    · subst heq
      have hfl : Nat.floor ((k : ℝ) + 1) = k + 1 := by
        rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
      simp [ζ, hfl, doublingPhase_zero, doublingPhase_one]
  have hζ_cont_Icc : ∀ m : ℕ, ContinuousOn ζ (Icc 0 (m : ℝ)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, Icc_self]
      exact continuousOn_singleton _ _
    | succ m ih =>
      have hunion : Icc (0 : ℝ) ((m + 1 : ℕ) : ℝ) =
          Icc 0 (m : ℝ) ∪ Icc (m : ℝ) ((m : ℝ) + 1) := by
        push_cast
        exact (Icc_union_Icc_eq_Icc (Nat.cast_nonneg m) (by linarith)).symm
      rw [hunion]
      refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      refine ContinuousOn.congr ?_ (hζ_phase m)
      refine (continuousOn_doublingPhase hcont hclosed m).comp
        (continuousOn_id.sub continuousOn_const) ?_
      intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hζ_cont : ContinuousOn ζ (Ici 0) := by
    intro t ht
    let m : ℕ := Nat.floor t + 2
    have hlt : t < (m : ℝ) := by
      have h1 : t < (Nat.floor t : ℝ) + 1 := Nat.lt_floor_add_one t
      have h2 : (m : ℝ) = (Nat.floor t : ℝ) + 2 := by simp [m]
      linarith
    have hmem : Icc (0 : ℝ) (m : ℝ) ∈ 𝓝[Ici 0] t := by
      have hIio : Iio (m : ℝ) ∈ 𝓝 t := Iio_mem_nhds hlt
      have hinter : Ici (0 : ℝ) ∩ Iio (m : ℝ) ∈ 𝓝[Ici 0] t :=
        inter_mem_nhdsWithin _ hIio
      exact Filter.mem_of_superset hinter fun x hx ↦ ⟨hx.1, hx.2.le⟩
    exact (hζ_cont_Icc m t ⟨ht, hlt.le⟩).mono_of_mem_nhdsWithin hmem
  have hζ_zero : ζ 0 = 0 := by
    simp [ζ, doublingPhase_zero]
  have hphase_var : ∀ k : ℕ,
      eVariationOn ζ (Icc (k : ℝ) ((k : ℝ) + 1)) ≤ ENNReal.ofReal (3 * (2 : ℝ) ^ k * ℓ) := by
    intro k
    rw [eVariationOn.eq_of_eqOn (hζ_phase k)]
    have hshift : eVariationOn (fun t ↦ doublingPhase γ k (t - (k : ℝ)))
        (Icc (k : ℝ) ((k : ℝ) + 1)) = eVariationOn (doublingPhase γ k) (Icc 0 1) := by
      have h := eVariationOn_comp_affine (doublingPhase γ k) (a := (k : ℝ)) (b := (k : ℝ) + 1)
        (c := 0) (e := 1) (by linarith) zero_lt_one
      simpa using h
    rw [hshift]
    have hsplit1 : eVariationOn (doublingPhase γ k) (Icc 0 1) =
        eVariationOn (doublingPhase γ k) (Icc 0 (1 / 3)) +
        eVariationOn (doublingPhase γ k) (Icc (1 / 3) (2 / 3)) +
        eVariationOn (doublingPhase γ k) (Icc (2 / 3) 1) := by
      have ha := eVariationOn.Icc_add_Icc (doublingPhase γ k) (s := univ)
        (a := (0 : ℝ)) (b := 1 / 3) (c := 2 / 3) (by norm_num) (by norm_num) (mem_univ _)
      have hb := eVariationOn.Icc_add_Icc (doublingPhase γ k) (s := univ)
        (a := (0 : ℝ)) (b := 2 / 3) (c := 1) (by norm_num) (by norm_num) (mem_univ _)
      simp only [univ_inter] at ha hb
      rw [← hb, ← ha]
    rw [hsplit1]
    have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    have hseg1 : eVariationOn (doublingPhase γ k) (Icc 0 (1 / 3)) =
        ENNReal.ofReal ((2 : ℝ) ^ k * ‖γ 0‖) := by
      have heq : EqOn (doublingPhase γ k)
          (fun u ↦ (((1 / 3 : ℝ) - u) / ((1 / 3 : ℝ) - 0)) • (0 : EuclideanSpace ℝ (Fin d)) +
            ((u - 0) / ((1 / 3 : ℝ) - 0)) • (((2 : ℝ) ^ k) • γ 0)) (Icc 0 (1 / 3)) := by
        intro u hu
        dsimp only
        rw [doublingPhase_eq_left γ k hu.2, smul_zero, zero_add, sub_zero, smul_smul]
        congr 1
        ring
      rw [eVariationOn.eq_of_eqOn heq, eVariationOn_lineSegment _ _ (by norm_num),
        edist_dist, dist_zero_left, norm_smul, Real.norm_of_nonneg hpow_nonneg]
    have hseg2 : eVariationOn (doublingPhase γ k) (Icc (1 / 3) (2 / 3)) ≤
        ENNReal.ofReal ((2 : ℝ) ^ k * ℓ) := by
      have heq : EqOn (doublingPhase γ k)
          (fun u ↦ ((2 : ℝ) ^ k) •
            γ (0 + ((u - 1 / 3) / (2 / 3 - 1 / 3)) * (1 - 0))) (Icc (1 / 3) (2 / 3)) := by
        intro u hu
        dsimp only
        have harg : 0 + (u - 1 / 3) / (2 / 3 - 1 / 3) * (1 - 0) = 3 * u - 1 := by ring
        rw [harg, doublingPhase_eq_mid γ k hu.1 hu.2]
      rw [eVariationOn.eq_of_eqOn heq, eVariationOn_smul,
        eVariationOn_comp_affine γ (by norm_num) zero_lt_one, abs_of_nonneg hpow_nonneg]
      calc
        ENNReal.ofReal ((2 : ℝ) ^ k) * eVariationOn γ (Icc 0 1)
            ≤ ENNReal.ofReal ((2 : ℝ) ^ k) * ENNReal.ofReal ℓ := mul_le_mul_right hlen _
        _ = ENNReal.ofReal ((2 : ℝ) ^ k * ℓ) := (ENNReal.ofReal_mul hpow_nonneg).symm
    have hseg3 : eVariationOn (doublingPhase γ k) (Icc (2 / 3) 1) =
        ENNReal.ofReal ((2 : ℝ) ^ k * ‖γ 0‖) := by
      have heq : EqOn (doublingPhase γ k)
          (fun u ↦ ((1 - u) / (1 - 2 / 3)) • (((2 : ℝ) ^ k) • γ 0) +
            ((u - 2 / 3) / (1 - 2 / 3)) • (0 : EuclideanSpace ℝ (Fin d))) (Icc (2 / 3) 1) := by
        intro u hu
        dsimp only
        rw [doublingPhase_eq_right hclosed k hu.1, smul_zero, add_zero, smul_smul]
        congr 1
        ring
      rw [eVariationOn.eq_of_eqOn heq, eVariationOn_lineSegment _ _ (by norm_num),
        edist_dist, dist_zero_right, norm_smul, Real.norm_of_nonneg hpow_nonneg]
    rw [hseg1, hseg3]
    have hle1 : ENNReal.ofReal ((2 : ℝ) ^ k * ‖γ 0‖) ≤ ENNReal.ofReal ((2 : ℝ) ^ k * ℓ) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnorm0 hpow_nonneg)
    calc
      ENNReal.ofReal ((2 : ℝ) ^ k * ‖γ 0‖) +
          eVariationOn (doublingPhase γ k) (Icc (1 / 3) (2 / 3)) +
          ENNReal.ofReal ((2 : ℝ) ^ k * ‖γ 0‖)
          ≤ ENNReal.ofReal ((2 : ℝ) ^ k * ℓ) + ENNReal.ofReal ((2 : ℝ) ^ k * ℓ) +
            ENNReal.ofReal ((2 : ℝ) ^ k * ℓ) := add_le_add (add_le_add hle1 hseg2) hle1
      _ = ENNReal.ofReal (3 * (2 : ℝ) ^ k * ℓ) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
  have hprefix_var : ∀ m : ℕ,
      eVariationOn ζ (Icc 0 ((m + 1 : ℕ) : ℝ)) ≤
        ENNReal.ofReal (3 * ((2 : ℝ) ^ (m + 1) - 1) * ℓ) := by
    intro m
    have hsum := eVariationOn.sum' ζ (I := fun k : ℕ ↦ (k : ℝ)) (Nat.mono_cast) (n := m + 1)
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hsum
    push_cast
    rw [← hsum]
    calc
      ∑ k ∈ Finset.range (m + 1), eVariationOn ζ (Icc (k : ℝ) ((k : ℝ) + 1))
          ≤ ∑ k ∈ Finset.range (m + 1), ENNReal.ofReal (3 * (2 : ℝ) ^ k * ℓ) :=
            Finset.sum_le_sum fun k _ ↦ hphase_var k
      _ = ENNReal.ofReal (∑ k ∈ Finset.range (m + 1), 3 * (2 : ℝ) ^ k * ℓ) := by
            rw [ENNReal.ofReal_sum_of_nonneg]
            intro k _
            positivity
      _ = ENNReal.ofReal (3 * ((2 : ℝ) ^ (m + 1) - 1) * ℓ) := by
            congr 1
            have hgeom : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (m + 1) - 1 := by
              have h := geom_sum_eq (x := (2 : ℝ)) (by norm_num) (m + 1)
              linarith
            calc
              ∑ k ∈ Finset.range (m + 1), 3 * (2 : ℝ) ^ k * ℓ
                  = (3 * ℓ) * ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k := by
                    rw [Finset.mul_sum]
                    exact Finset.sum_congr rfl fun k _ ↦ by ring
              _ = 3 * ((2 : ℝ) ^ (m + 1) - 1) * ℓ := by rw [hgeom]; ring
  have hvis_phase : ∀ (m : ℕ) (H : Set (EuclideanSpace ℝ (Fin d))),
      IsHyperplane H → Metric.infDist 0 H ≤ (2 : ℝ) ^ m →
      ∃ t ∈ Icc ((m : ℝ) + 1 / 3) ((m : ℝ) + 2 / 3), ζ t ∈ H := by
    intro m H hH hdist
    rcases isHyperplane_iff.mp hH with ⟨n, b, hn, rfl⟩
    rw [infDist_zero_hyperplane hn] at hdist
    have hn_sph : n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp [hn]
    have hneg_sph : -n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by simp [hn]
    obtain ⟨_, ⟨t1, ht1, rfl⟩, hsee1⟩ := setSees_iff.mp (hinsp.setSees hn_sph)
    obtain ⟨_, ⟨t2, ht2, rfl⟩, hsee2⟩ := setSees_iff.mp (hinsp.setSees hneg_sph)
    rw [pointSees_iff_one_le_inner hn_sph] at hsee1
    rw [pointSees_iff_one_le_inner hneg_sph] at hsee2
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    let u1 : ℝ := (m : ℝ) + (1 + t1) / 3
    let u2 : ℝ := (m : ℝ) + (1 + t2) / 3
    have hu1_mem : u1 ∈ Icc ((m : ℝ) + 1 / 3) ((m : ℝ) + 2 / 3) := by
      simp only [u1, mem_Icc]
      exact ⟨by linarith [ht1.1], by linarith [ht1.2]⟩
    have hu2_mem : u2 ∈ Icc ((m : ℝ) + 1 / 3) ((m : ℝ) + 2 / 3) := by
      simp only [u2, mem_Icc]
      exact ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
    have hζ_mid : ∀ s ∈ Icc (0 : ℝ) 1,
        ζ ((m : ℝ) + (1 + s) / 3) = ((2 : ℝ) ^ m) • γ s := by
      intro s hs
      have hmem : (m : ℝ) + (1 + s) / 3 ∈ Icc (m : ℝ) ((m : ℝ) + 1) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      rw [hζ_phase m hmem]
      dsimp only
      have hsub : (m : ℝ) + (1 + s) / 3 - (m : ℝ) = (1 + s) / 3 := by ring
      rw [hsub, doublingPhase_eq_mid γ m (by linarith [hs.1]) (by linarith [hs.2])]
      have harg : 3 * ((1 + s) / 3) - 1 = s := by ring
      rw [harg]
    have hval1 : b ≤ ⟪n, ζ u1⟫ := by
      rw [hζ_mid t1 ht1, inner_smul_right, real_inner_comm (γ t1) n]
      have hb : b ≤ (2 : ℝ) ^ m := le_trans (le_abs_self b) hdist
      nlinarith
    have hval2 : ⟪n, ζ u2⟫ ≤ b := by
      rw [hζ_mid t2 ht2, inner_smul_right, real_inner_comm (γ t2) n]
      rw [inner_neg_right] at hsee2
      have hb : -((2 : ℝ) ^ m) ≤ b := by linarith [neg_abs_le b]
      nlinarith
    have hcont_mid : ContinuousOn (fun t ↦ ⟪n, ζ t⟫) (Icc ((m : ℝ) + 1 / 3) ((m : ℝ) + 2 / 3)) :=
      (continuous_const.inner continuous_id).comp_continuousOn
        ((hζ_cont_Icc (m + 1)).mono fun x hx ↦
          ⟨by linarith [hx.1, Nat.cast_nonneg (α := ℝ) m],
            by push_cast; linarith [hx.2]⟩)
    rcases le_total u2 u1 with h21 | h12
    · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc h21
        (hcont_mid.mono (Icc_subset_Icc hu2_mem.1 hu1_mem.2)) ⟨hval2, hval1⟩
      exact ⟨t, ⟨hu2_mem.1.trans ht.1, ht.2.trans hu1_mem.2⟩, hgt⟩
    · obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' h12
        (hcont_mid.mono (Icc_subset_Icc hu1_mem.1 hu2_mem.2)) ⟨hval2, hval1⟩
      exact ⟨t, ⟨hu1_mem.1.trans ht.1, ht.2.trans hu2_mem.2⟩, hgt⟩
  refine ⟨ζ, hζ_cont, hζ_zero, fun H hH ↦ ?_⟩
  rw [mem_hyperplaneSet_iff] at hH
  let D : ℝ := Metric.infDist 0 H
  have hD_nonneg : 0 ≤ D := Metric.infDist_nonneg
  by_cases hD1 : D ≤ 1
  · obtain ⟨t, ht, htH⟩ := hvis_phase 0 H hH (by simpa [D] using hD1)
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hvis : Visits ζ H := visits_iff.mpr ⟨t, ht0, htH⟩
    have hhit : hittingTime ζ H ≤ ((0 + 1 : ℕ) : ℝ) :=
      (hittingTime_le ht0 htH).trans (by push_cast; linarith [ht.2])
    refine ⟨hvis, ?_⟩
    calc
      eVariationOn ζ (Icc 0 (hittingTime ζ H))
          ≤ eVariationOn ζ (Icc 0 ((0 + 1 : ℕ) : ℝ)) :=
            eVariationOn.mono ζ (Icc_subset_Icc_right hhit)
      _ ≤ ENNReal.ofReal (3 * ((2 : ℝ) ^ (0 + 1) - 1) * ℓ) := hprefix_var 0
      _ ≤ ENNReal.ofReal (12 * ℓ * D + 3 * ℓ) := by
            apply ENNReal.ofReal_le_ofReal
            have hmul : 0 ≤ 12 * ℓ * D := by positivity
            norm_num
            linarith
  · push Not at hD1
    have hex : ∃ m : ℕ, D ≤ (2 : ℝ) ^ m := by
      obtain ⟨m, hm⟩ := exists_nat_gt D
      refine ⟨m, hm.le.trans ?_⟩
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).le
    classical
    let m : ℕ := Nat.find hex
    have hm_le : D ≤ (2 : ℝ) ^ m := Nat.find_spec hex
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, pow_zero] at hm_le
      linarith
    have hm_min : (2 : ℝ) ^ (m - 1) < D := by
      have := Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one)
      push Not at this
      exact this
    obtain ⟨t, ht, htH⟩ := hvis_phase m H hH hm_le
    have ht0 : 0 ≤ t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) m]
    have hvis : Visits ζ H := visits_iff.mpr ⟨t, ht0, htH⟩
    have hhit : hittingTime ζ H ≤ ((m + 1 : ℕ) : ℝ) :=
      (hittingTime_le ht0 htH).trans (by push_cast; linarith [ht.2])
    refine ⟨hvis, ?_⟩
    calc
      eVariationOn ζ (Icc 0 (hittingTime ζ H))
          ≤ eVariationOn ζ (Icc 0 ((m + 1 : ℕ) : ℝ)) :=
            eVariationOn.mono ζ (Icc_subset_Icc_right hhit)
      _ ≤ ENNReal.ofReal (3 * ((2 : ℝ) ^ (m + 1) - 1) * ℓ) := hprefix_var m
      _ ≤ ENNReal.ofReal (12 * ℓ * D + 3 * ℓ) := by
            apply ENNReal.ofReal_le_ofReal
            have hpow : (2 : ℝ) ^ (m + 1) = 4 * (2 : ℝ) ^ (m - 1) := by
              have hmeq : m + 1 = (m - 1) + 2 := by omega
              rw [hmeq, pow_add]
              ring
            nlinarith

/-! ### Proposition 1, Direction `(ii) → (i)` -/

/-- For `d ≥ 1`, any `c`-competitive strategy for the `d`-Dimensional Hyperplane Search Problem
must satisfy `1 ≤ c`. -/
theorem one_le_of_isHyperplaneCompetitive {d : ℕ} (hd : 1 ≤ d)
    {ζ : ℝ → EuclideanSpace ℝ (Fin d)} {c : ℝ} (hcomp : IsHyperplaneCompetitive ζ c) :
    1 ≤ c := by
  rcases isCompetitiveFor_iff.mp (isHyperplaneCompetitive_iff.mp hcomp) with
    ⟨hcont, h0, α, hα, hbound⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  by_contra hlt
  push Not at hlt
  let R : ℝ := (α + 1) / (1 - c)
  have h1c : 0 < 1 - c := sub_pos.mpr hlt
  have hR_pos : 0 < R := div_pos (by linarith) h1c
  let H : Set (EuclideanSpace ℝ (Fin d)) := {x | ⟪e0, x⟫ = R}
  have hH : IsHyperplane H := isHyperplane_of_norm_eq_one he0_norm R
  have hdist : Metric.infDist 0 H = R := by
    rw [infDist_zero_hyperplane he0_norm R, abs_of_pos hR_pos]
  obtain ⟨hvis, hlen⟩ := hbound H (mem_hyperplaneSet_iff.mpr hH)
  obtain ⟨ht_nonneg, htH⟩ := hittingTime_mem_of_isClosed hcont hH.isClosed hvis
  have hnorm_ge : R ≤ ‖ζ (hittingTime ζ H)‖ := by
    rw [mem_ofPred_eq] at htH
    calc
      R = ⟪e0, ζ (hittingTime ζ H)⟫ := htH.symm
      _ ≤ |⟪e0, ζ (hittingTime ζ H)⟫| := le_abs_self _
      _ ≤ ‖e0‖ * ‖ζ (hittingTime ζ H)‖ := abs_real_inner_le_norm _ _
      _ = ‖ζ (hittingTime ζ H)‖ := by rw [he0_norm, one_mul]
  have hvar_ge : ENNReal.ofReal R ≤ eVariationOn ζ (Icc 0 (hittingTime ζ H)) := by
    calc
      ENNReal.ofReal R ≤ ENNReal.ofReal ‖ζ (hittingTime ζ H)‖ := ENNReal.ofReal_le_ofReal hnorm_ge
      _ = edist (ζ 0) (ζ (hittingTime ζ H)) := by rw [h0, edist_dist, dist_zero_left]
      _ ≤ eVariationOn ζ (Icc 0 (hittingTime ζ H)) :=
            eVariationOn.edist_le ζ (left_mem_Icc.mpr ht_nonneg) (right_mem_Icc.mpr ht_nonneg)
  have hle : ENNReal.ofReal R ≤ ENNReal.ofReal (c * R + α) := by
    rw [hdist] at hlen
    exact hvar_ge.trans hlen
  have hR_le : R ≤ c * R + α := by
    by_cases hpos : 0 ≤ c * R + α
    · exact (ENNReal.ofReal_le_ofReal_iff hpos).mp hle
    · push Not at hpos
      rw [ENNReal.ofReal_of_nonpos hpos.le] at hle
      have hR0 : R ≤ 0 := (ENNReal.ofReal_le_ofReal_iff le_rfl).mp (by simpa using hle)
      linarith
  have heq : (1 - c) * R = α + 1 := mul_div_cancel₀ (α + 1) h1c.ne'
  linarith

/-- Quantitative open-curve `(ii) → (i)` direction of Proposition 1 (`prop:equivalence`): any
`c`-competitive hyperplane search strategy yields, for every `ε > 0`, a continuous curve inspecting
`S^{d-1}` of arc length at most `c + ε`. -/
theorem exists_inspecting_curve_of_competitive_strategy {d : ℕ}
    {ζ : ℝ → EuclideanSpace ℝ (Fin d)} {c ε : ℝ} (hε : 0 < ε)
    (hcomp : IsHyperplaneCompetitive ζ c) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn γ (Icc 0 1) ∧
      InspectsSphere (γ '' Icc 0 1) ∧
      eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (c + ε) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ ↦ 0, continuousOn_const, ?_, ?_⟩
    · rw [inspectsSphere_iff]
      intro p hp
      rw [Metric.mem_sphere, dist_zero_right, Subsingleton.elim p 0, norm_zero] at hp
      norm_num at hp
    · rw [eVariationOn.constant_on (fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ hx.symm.trans hy)]
      exact bot_le
  have hc1 : 1 ≤ c := one_le_of_isHyperplaneCompetitive hd hcomp
  have hc0 : 0 ≤ c := by linarith
  rcases isCompetitiveFor_iff.mp (isHyperplaneCompetitive_iff.mp hcomp) with
    ⟨hcont, h0, α, hα, hbound⟩
  let α' : ℝ := max α 1
  have hα'_pos : 0 < α' := lt_of_lt_of_le zero_lt_one (le_max_right α 1)
  have hα_le : α ≤ α' := le_max_left α 1
  have hbound' : ∀ H ∈ hyperplaneSet d,
      Visits ζ H ∧
      eVariationOn ζ (Icc 0 (hittingTime ζ H)) ≤
        ENNReal.ofReal (c * Metric.infDist 0 H + α') := fun H hH ↦ by
    rcases hbound H hH with ⟨hvis, hlen⟩
    exact ⟨hvis, hlen.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  let R : ℝ := α' / ε
  have hR_pos : 0 < R := div_pos hα'_pos hε
  let L : ℝ := c * R + α'
  have hL_pos : 0 < L := by positivity
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  -- Upper bound on all hitting times of hyperplanes at distance `≤ R`.
  let Hbig : Set (EuclideanSpace ℝ (Fin d)) := {x | ⟪e0, x⟫ = L + 1}
  have hHbig : IsHyperplane Hbig := isHyperplane_of_norm_eq_one he0_norm (L + 1)
  obtain ⟨hvis_big, -⟩ := hbound' Hbig (mem_hyperplaneSet_iff.mpr hHbig)
  let T : ℝ := hittingTime ζ Hbig
  obtain ⟨hT_nonneg, hT_mem⟩ := hittingTime_mem_of_isClosed hcont hHbig.isClosed hvis_big
  have hvar_T : ENNReal.ofReal (L + 1) ≤ eVariationOn ζ (Icc 0 T) := by
    have hnorm_ge : L + 1 ≤ ‖ζ T‖ := by
      rw [mem_ofPred_eq] at hT_mem
      calc
        L + 1 = ⟪e0, ζ T⟫ := hT_mem.symm
        _ ≤ |⟪e0, ζ T⟫| := le_abs_self _
        _ ≤ ‖e0‖ * ‖ζ T‖ := abs_real_inner_le_norm _ _
        _ = ‖ζ T‖ := by rw [he0_norm, one_mul]
    calc
      ENNReal.ofReal (L + 1) ≤ ENNReal.ofReal ‖ζ T‖ := ENNReal.ofReal_le_ofReal hnorm_ge
      _ = edist (ζ 0) (ζ T) := by rw [h0, edist_dist, dist_zero_left]
      _ ≤ eVariationOn ζ (Icc 0 T) :=
            eVariationOn.edist_le ζ (left_mem_Icc.mpr hT_nonneg) (right_mem_Icc.mpr hT_nonneg)
  let Stimes : Set ℝ :=
    {t | ∃ H ∈ hyperplaneSet d, Metric.infDist 0 H ≤ R ∧ t = hittingTime ζ H}
  have hStimes_ne : Stimes.Nonempty := by
    let H0 : Set (EuclideanSpace ℝ (Fin d)) := {x | ⟪e0, x⟫ = 0}
    refine ⟨hittingTime ζ H0, H0,
      mem_hyperplaneSet_iff.mpr (isHyperplane_of_norm_eq_one he0_norm 0), ?_, rfl⟩
    rw [infDist_zero_hyperplane he0_norm 0, abs_zero]
    exact hR_pos.le
  have hStimes_bdd : BddAbove Stimes := by
    refine ⟨T, ?_⟩
    rintro t ⟨H, hH, hdistH, rfl⟩
    obtain ⟨-, hlenH⟩ := hbound' H hH
    have hleL : eVariationOn ζ (Icc 0 (hittingTime ζ H)) ≤ ENNReal.ofReal L :=
      hlenH.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    by_contra hgt
    push Not at hgt
    have hT_le : eVariationOn ζ (Icc 0 T) ≤ eVariationOn ζ (Icc 0 (hittingTime ζ H)) :=
      eVariationOn.mono ζ (Icc_subset_Icc_right hgt.le)
    have hcontra : ENNReal.ofReal (L + 1) ≤ ENNReal.ofReal L :=
      (hvar_T.trans hT_le).trans hleL
    have : L + 1 ≤ L := (ENNReal.ofReal_le_ofReal_iff hL_pos.le).mp hcontra
    linarith
  let tStar : ℝ := sSup Stimes
  -- Show `0 < tStar` by exhibiting the tangent hyperplane at `e0` scaled by `R`.
  have htStar_pos : 0 < tStar := by
    let HR : Set (EuclideanSpace ℝ (Fin d)) := {x | ⟪e0, x⟫ = R}
    have hHR : IsHyperplane HR := isHyperplane_of_norm_eq_one he0_norm R
    have hHR_dist : Metric.infDist 0 HR = R := by
      rw [infDist_zero_hyperplane he0_norm R, abs_of_pos hR_pos]
    obtain ⟨hvisR, -⟩ := hbound' HR (mem_hyperplaneSet_iff.mpr hHR)
    obtain ⟨htR_nonneg, htR_mem⟩ := hittingTime_mem_of_isClosed hcont hHR.isClosed hvisR
    have htR_pos : 0 < hittingTime ζ HR := by
      rcases eq_or_lt_of_le htR_nonneg with heq | hlt
      · rw [← heq, h0, mem_ofPred_eq, inner_zero_right] at htR_mem
        linarith
      · exact hlt
    have hmem : hittingTime ζ HR ∈ Stimes :=
      ⟨HR, mem_hyperplaneSet_iff.mpr hHR, hHR_dist.le, rfl⟩
    exact lt_of_lt_of_le htR_pos (le_csSup hStimes_bdd hmem)
  have hvar_tStar : eVariationOn ζ (Icc 0 tStar) ≤ ENNReal.ofReal L := by
    refine eVariationOn_Icc_le_of_forall_lt htStar_pos
      (hcont.mono (Icc_subset_Ici_self)) fun u hu ↦ ?_
    obtain ⟨t, ht_mem, hut⟩ := exists_lt_of_lt_csSup hStimes_ne hu.2
    rcases ht_mem with ⟨H, hH, hdistH, rfl⟩
    obtain ⟨-, hlenH⟩ := hbound' H hH
    calc
      eVariationOn ζ (Icc 0 u) ≤ eVariationOn ζ (Icc 0 (hittingTime ζ H)) :=
        eVariationOn.mono ζ (Icc_subset_Icc_right hut.le)
      _ ≤ ENNReal.ofReal (c * Metric.infDist 0 H + α') := hlenH
      _ ≤ ENNReal.ofReal L := ENNReal.ofReal_le_ofReal (by nlinarith)
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ (ε / α') • ζ (s * tStar)
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    have hmul_cont : ContinuousOn (fun s : ℝ ↦ s * tStar) (Icc 0 1) := by fun_prop
    exact ContinuousOn.const_smul
      (hcont.comp hmul_cont fun s hs ↦ mul_nonneg hs.1 htStar_pos.le) (ε / α')
  have hγ_insp : InspectsSphere (γ '' Icc 0 1) := by
    rw [inspectsSphere_iff]
    intro p hp
    have hp_norm : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
    let Hp : Set (EuclideanSpace ℝ (Fin d)) := {x | ⟪p, x⟫ = R}
    have hHp : IsHyperplane Hp := isHyperplane_of_norm_eq_one hp_norm R
    have hHp_dist : Metric.infDist 0 Hp = R := by
      rw [infDist_zero_hyperplane hp_norm R, abs_of_pos hR_pos]
    obtain ⟨hvisp, -⟩ := hbound' Hp (mem_hyperplaneSet_iff.mpr hHp)
    obtain ⟨htp_nonneg, htp_mem⟩ := hittingTime_mem_of_isClosed hcont hHp.isClosed hvisp
    have htp_le : hittingTime ζ Hp ≤ tStar :=
      le_csSup hStimes_bdd ⟨Hp, mem_hyperplaneSet_iff.mpr hHp, hHp_dist.le, rfl⟩
    let s : ℝ := hittingTime ζ Hp / tStar
    have hs_mem : s ∈ Icc 0 1 :=
      ⟨div_nonneg htp_nonneg htStar_pos.le, (div_le_one htStar_pos).mpr htp_le⟩
    rw [setSees_iff_exists_one_le_inner hp]
    refine ⟨γ s, ⟨s, hs_mem, rfl⟩, ?_⟩
    have hmul : s * tStar = hittingTime ζ Hp := div_mul_cancel₀ _ htStar_pos.ne'
    rw [mem_ofPred_eq] at htp_mem
    have hinner : ⟪γ s, p⟫ = 1 := by
      simp only [γ, hmul, real_inner_smul_left]
      rw [real_inner_comm p (ζ (hittingTime ζ Hp)), htp_mem]
      simp only [R]
      field_simp [hα'_pos.ne', hε.ne']
    linarith
  have hγ_len : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (c + ε) := by
    have hreparam : eVariationOn (fun s ↦ ζ (s * tStar)) (Icc 0 1) =
        eVariationOn ζ (Icc 0 tStar) := by
      have h := eVariationOn_comp_affine ζ (a := (0 : ℝ)) (b := 1) (c := 0) (e := tStar)
        zero_lt_one htStar_pos
      simpa using h
    have hsc : eVariationOn γ (Icc 0 1) =
        ENNReal.ofReal (ε / α') * eVariationOn ζ (Icc 0 tStar) := by
      have h := eVariationOn_smul (ε / α') (fun s ↦ ζ (s * tStar)) (Icc 0 1)
      rw [abs_of_pos (div_pos hε hα'_pos), hreparam] at h
      exact h
    rw [hsc]
    calc
      ENNReal.ofReal (ε / α') * eVariationOn ζ (Icc 0 tStar)
          ≤ ENNReal.ofReal (ε / α') * ENNReal.ofReal L := mul_le_mul_right hvar_tStar _
      _ = ENNReal.ofReal ((ε / α') * L) := (ENNReal.ofReal_mul (div_pos hε hα'_pos).le).symm
      _ = ENNReal.ofReal (c + ε) := by
            congr 1
            simp only [L, R]
            field_simp [hα'_pos.ne', hε.ne']
  exact ⟨γ, hγ_cont, hγ_insp, hγ_len⟩

/-- Quantitative closed-curve `(ii) → (i)` direction of Proposition 1 (`prop:equivalence`): any
`c`-competitive hyperplane search strategy yields, for every `ε > 0`, a closed curve inspecting
`S^{d-1}` of arc length at most `2 * c + ε`. -/
theorem exists_inspecting_closed_curve_of_competitive_strategy {d : ℕ}
    {ζ : ℝ → EuclideanSpace ℝ (Fin d)} {c ε : ℝ} (hε : 0 < ε)
    (hcomp : IsHyperplaneCompetitive ζ c) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
      ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧
      InspectsSphere (γ '' Icc 0 1) ∧
      eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (2 * c + ε) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ ↦ 0, continuousOn_const, rfl, ?_, ?_⟩
    · rw [inspectsSphere_iff]
      intro p hp
      rw [Metric.mem_sphere, dist_zero_right, Subsingleton.elim p 0, norm_zero] at hp
      norm_num at hp
    · rw [eVariationOn.constant_on (fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ hx.symm.trans hy)]
      exact bot_le
  have hc0 : 0 ≤ c := by linarith [one_le_of_isHyperplaneCompetitive hd hcomp]
  obtain ⟨γ1, hcont1, hinsp1, hlen1⟩ :=
    exists_inspecting_curve_of_competitive_strategy (half_pos hε) hcomp
  let γ : ℝ → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ if t ≤ 1 / 2 then γ1 (2 * t) else γ1 (2 - 2 * t)
  have hγ_left : ∀ {t : ℝ}, t ≤ 1 / 2 → γ t = γ1 (2 * t) := fun ht ↦ by
    dsimp only [γ]
    split_ifs
    rfl
  have hγ_right : ∀ {t : ℝ}, 1 / 2 ≤ t → γ t = γ1 (2 - 2 * t) := fun {t} ht ↦ by
    dsimp only [γ]
    split_ifs with h1
    · have ht' : t = 1 / 2 := le_antisymm h1 ht
      subst ht'
      norm_num
    · rfl
  have hcont_left : ContinuousOn γ (Icc 0 (1 / 2)) := by
    refine ContinuousOn.congr ?_ (fun _ ht ↦ hγ_left ht.2)
    refine hcont1.comp (continuousOn_const.mul continuousOn_id)
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcont_right : ContinuousOn γ (Icc (1 / 2) 1) := by
    refine ContinuousOn.congr ?_ (fun _ ht ↦ hγ_right ht.1)
    refine hcont1.comp (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hcont : ContinuousOn γ (Icc 0 1) := by
    have hunion : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Icc (1 / 2) 1 :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    rw [hunion]
    exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
  have hclosed : γ 0 = γ 1 := by
    rw [hγ_left (by norm_num), hγ_right (by norm_num)]
    norm_num
  have hinsp : InspectsSphere (γ '' Icc 0 1) := by
    refine hinsp1.mono ?_
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    rw [hγ_left (by linarith [hs.2])]
    congr 1
    ring
  have hlen : eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (2 * c + ε) := by
    have hsplit := eVariationOn.Icc_add_Icc γ (s := univ) (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
      (by norm_num) (by norm_num) (mem_univ _)
    simp only [univ_inter] at hsplit
    rw [← hsplit]
    have hvar1 : eVariationOn γ (Icc 0 (1 / 2)) = eVariationOn γ1 (Icc 0 1) := by
      have heq : EqOn γ (fun t ↦ γ1 (0 + ((t - 0) / (1 / 2 - 0)) * (1 - 0))) (Icc 0 (1 / 2)) := by
        intro t ht
        dsimp only
        have harg : 0 + (t - 0) / (1 / 2 - 0) * (1 - 0) = 2 * t := by ring
        rw [harg, hγ_left ht.2]
      rw [eVariationOn.eq_of_eqOn heq, eVariationOn_comp_affine γ1 (by norm_num) zero_lt_one]
    have hvar2 : eVariationOn γ (Icc (1 / 2) 1) = eVariationOn γ1 (Icc 0 1) := by
      have heq : EqOn γ (fun t ↦ γ1 (0 + 1 - (0 + ((t - 1 / 2) / (1 - 1 / 2)) * (1 - 0))))
          (Icc (1 / 2) 1) := by
        intro t ht
        dsimp only
        have harg : 0 + 1 - (0 + (t - 1 / 2) / (1 - 1 / 2) * (1 - 0)) = 2 - 2 * t := by ring
        rw [harg, hγ_right ht.1]
      rw [eVariationOn.eq_of_eqOn heq,
        eVariationOn_comp_affine (fun s ↦ γ1 (0 + 1 - s)) (by norm_num) zero_lt_one,
        eVariationOn_reverse γ1 0 1]
    rw [hvar1, hvar2]
    calc
      eVariationOn γ1 (Icc 0 1) + eVariationOn γ1 (Icc 0 1)
          ≤ ENNReal.ofReal (c + ε / 2) + ENNReal.ofReal (c + ε / 2) := add_le_add hlen1 hlen1
      _ = ENNReal.ofReal (2 * c + ε) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            congr 1
            ring
  exact ⟨γ, hcont, hclosed, hinsp, hlen⟩

/-! ### Proposition 1 (`prop:equivalence`) -/

/-- Proposition 1 (`prop:equivalence`) of `arXiv:2109.04340` (asymptotic `O(f(d))` formulation):
for any `f : ℕ → ℝ≥0`, the existence of a length-`O(f(d))` closed curve inspecting `S^{d-1}` is
equivalent to the existence of an `O(f(d))`-competitive strategy for the `d`-Dimensional
Hyperplane Search Problem. -/
theorem prop_equivalence (f : ℕ → ℝ≥0) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ d in atTop,
        ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
          ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧
          InspectsSphere (γ '' Icc 0 1) ∧
          eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (C * (f d : ℝ))) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ d in atTop,
        ∃ ζ : ℝ → EuclideanSpace ℝ (Fin d),
          IsHyperplaneCompetitive ζ (C * (f d : ℝ))) := by
  constructor
  · rintro ⟨C, hC, hev⟩
    refine ⟨12 * C, by linarith, hev.mono fun d ⟨γ, hcont, hclosed, hinsp, hlen⟩ ↦ ?_⟩
    have hℓ : 0 ≤ C * (f d : ℝ) := mul_nonneg hC.le (NNReal.coe_nonneg (f d))
    obtain ⟨ζ, hζ_cont, hζ_0, hζ_bound⟩ :=
      exists_competitive_strategy_of_inspecting_closed_curve hℓ hcont hclosed hinsp hlen
    refine ⟨ζ, isHyperplaneCompetitive_iff.mpr (isCompetitiveFor_iff.mpr
      ⟨hζ_cont, hζ_0, 3 * (C * (f d : ℝ)), by linarith, fun H hH ↦ ?_⟩)⟩
    have h := hζ_bound H hH
    simpa only [mul_assoc] using h
  · rintro ⟨C, hC, hev⟩
    refine ⟨3 * C, by linarith, ?_⟩
    filter_upwards [hev, eventually_ge_atTop 1] with d ⟨ζ, hcomp⟩ hd
    have hc1 : 1 ≤ C * (f d : ℝ) := one_le_of_isHyperplaneCompetitive hd hcomp
    have hε : 0 < C * (f d : ℝ) := by linarith
    obtain ⟨γ, hcont, hclosed, hinsp, hlen⟩ :=
      exists_inspecting_closed_curve_of_competitive_strategy hε hcomp
    refine ⟨γ, hcont, hclosed, hinsp, ?_⟩
    convert hlen using 2
    ring

/-- Uniform-in-dimension companion to Proposition 1 (`prop:equivalence`), holding for every
`d : ℕ` simultaneously. -/
theorem prop_equivalence_forall (f : ℕ → ℝ≥0) :
    (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
        ∃ γ : ℝ → EuclideanSpace ℝ (Fin d),
          ContinuousOn γ (Icc 0 1) ∧ γ 0 = γ 1 ∧
          InspectsSphere (γ '' Icc 0 1) ∧
          eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (C * (f d : ℝ))) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
        ∃ ζ : ℝ → EuclideanSpace ℝ (Fin d),
          IsHyperplaneCompetitive ζ (C * (f d : ℝ))) := by
  constructor
  · rintro ⟨C, hC, hall⟩
    refine ⟨12 * C, by linarith, fun d ↦ ?_⟩
    obtain ⟨γ, hcont, hclosed, hinsp, hlen⟩ := hall d
    have hℓ : 0 ≤ C * (f d : ℝ) := mul_nonneg hC.le (NNReal.coe_nonneg (f d))
    obtain ⟨ζ, hζ_cont, hζ_0, hζ_bound⟩ :=
      exists_competitive_strategy_of_inspecting_closed_curve hℓ hcont hclosed hinsp hlen
    refine ⟨ζ, isHyperplaneCompetitive_iff.mpr (isCompetitiveFor_iff.mpr
      ⟨hζ_cont, hζ_0, 3 * (C * (f d : ℝ)), by linarith, fun H hH ↦ ?_⟩)⟩
    have h := hζ_bound H hH
    simpa only [mul_assoc] using h
  · rintro ⟨C, hC, hall⟩
    refine ⟨3 * C, by linarith, fun d ↦ ?_⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine ⟨fun _ ↦ 0, continuousOn_const, rfl, ?_, ?_⟩
      · rw [inspectsSphere_iff]
        intro p hp
        rw [Metric.mem_sphere, dist_zero_right, Subsingleton.elim p 0, norm_zero] at hp
        norm_num at hp
      · rw [eVariationOn.constant_on (fun _ ⟨_, _, hx⟩ _ ⟨_, _, hy⟩ ↦ hx.symm.trans hy)]
        exact bot_le
    · obtain ⟨ζ, hcomp⟩ := hall d
      have hc1 : 1 ≤ C * (f d : ℝ) := one_le_of_isHyperplaneCompetitive hd hcomp
      have hε : 0 < C * (f d : ℝ) := by linarith
      obtain ⟨γ, hcont, hclosed, hinsp, hlen⟩ :=
        exists_inspecting_closed_curve_of_competitive_strategy hε hcomp
      refine ⟨γ, hcont, hclosed, hinsp, ?_⟩
      convert hlen using 2
      ring

end Papers.arxiv_2109_04340

end
