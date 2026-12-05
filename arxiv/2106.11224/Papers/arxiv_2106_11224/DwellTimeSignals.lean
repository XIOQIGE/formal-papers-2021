module

public import Papers.arxiv_2106_11224.DwellTimeISS
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dashkovskiy, Vitalii Slynko,
   "Dwell-time stability conditions for infinite dimensional impulsive systems",
   arXiv:2106.11224v1, https://arxiv.org/abs/2106.11224. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Concatenation-Closed Signal Spaces and Planar Comparison Flows (`arXiv:2106.11224v1`)

Genuine `L^\infty(ℝ)` bounded, shift-invariant, concatenation-closed signal spaces `LocStepSignal`
and `PiecewiseC1Signal` (induced from `lp (fun _ : ℝ ↦ ℝ) ∞`), bounded discrete signal evaluation
on `ℕ →ᵇ ℝ`, planar exponential comparison flows `diagExpFlow`, and `EuclideanSpace ℝ (Fin 2)`
norm helper `euclid2_norm_sq` used to build the statement-discrepancy counterexamples in
`DwellTimeWdotErratum.lean` and `DwellTimeErrata.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_11224

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal

/-! ### 1. Bounded Concatenation-Closed Signal Spaces (`LocStepSignal`, `PiecewiseC1Signal`) -/

section BoundedSignalSpaces

private lemma memLpInfty_shift {τ : ℝ} (f : lp (fun _ : ℝ ↦ ℝ) ∞) :
    Memℓp (fun t ↦ f (t + τ)) ∞ :=
  memℓp_infty ⟨‖f‖, by
    rintro _ ⟨t, rfl⟩
    simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (p := ∞) (by simp) f (t + τ)⟩

private lemma memLpInfty_const (ξ : ℝ) : Memℓp (fun _ : ℝ ↦ ξ) ∞ :=
  memℓp_infty ⟨|ξ|, by rintro _ ⟨_, rfl⟩; simp [Real.norm_eq_abs]⟩

private lemma memLpInfty_concat (f g : lp (fun _ : ℝ ↦ ℝ) ∞) (t : ℝ) :
    Memℓp (fun s ↦ if s ≤ t then f s else g s) ∞ :=
  memℓp_infty ⟨max ‖f‖ ‖g‖, by
    rintro _ ⟨s, rfl⟩; simp only [Real.norm_eq_abs]; split_ifs
    · exact (lp.norm_apply_le_norm (p := ∞) (by simp) f s).trans (le_max_left _ _)
    · exact (lp.norm_apply_le_norm (p := ∞) (by simp) g s).trans (le_max_right _ _)⟩

/-- Bounded piecewise-constant signals `ℝ → ℝ` (locally constant outside a finite set on each
compact interval) equipped with the supremum norm induced from `lp (fun _ : ℝ ↦ ℝ) ∞`. -/
@[ext]
structure LocStepSignal where
  /-- Underlying `L^\infty(ℝ)` bounded sequence in `lp (fun _ : ℝ ↦ ℝ) ∞`. -/
  toLp : lp (fun _ : ℝ ↦ ℝ) ∞
  bad_finite : ∀ a b : ℝ, ({t ∈ Icc a b | ¬ ∀ᶠ s in 𝓝 t, toLp s = toLp t}).Finite

private lemma bad_locStep_add (f g : lp (fun _ : ℝ ↦ ℝ) ∞) (a b : ℝ)
    (hf : ({t ∈ Icc a b | ¬ ∀ᶠ s in 𝓝 t, f s = f t}).Finite)
    (hg : ({t ∈ Icc a b | ¬ ∀ᶠ s in 𝓝 t, g s = g t}).Finite) :
    ({t ∈ Icc a b | ¬ ∀ᶠ s in 𝓝 t, (f + g) s = (f + g) t}).Finite := by
  refine (hf.union hg).subset fun t ht ↦ ?_
  by_contra hnot
  have ht1 : ∀ᶠ s in 𝓝 t, f s = f t := by
    by_contra hb; exact hnot (Or.inl ⟨ht.1, hb⟩)
  have ht2 : ∀ᶠ s in 𝓝 t, g s = g t := by
    by_contra hb; exact hnot (Or.inr ⟨ht.1, hb⟩)
  exact ht.2 ((ht1.and ht2).mono fun s ⟨hs1, hs2⟩ ↦ by simp [hs1, hs2])

private lemma bad_locStep_zero (a b : ℝ) :
    ({t ∈ Icc a b | ¬ ∀ᶠ s in 𝓝 t, (0 : lp (fun _ : ℝ ↦ ℝ) ∞) s = 0}).Finite := by
  have : {t ∈ Icc a b | ¬ ∀ᶠ s in 𝓝 t, (0 : lp (fun _ : ℝ ↦ ℝ) ∞) s = 0} = ∅ := by
    ext t; simp
  rw [this]; exact finite_empty

/-- Additive commutative group structure on `LocStepSignal`. -/
scoped instance instAddCommGroupLocStepSignal : AddCommGroup LocStepSignal where
  add f g := ⟨f.toLp + g.toLp, by
    exact fun a b ↦ bad_locStep_add f.toLp g.toLp a b (f.bad_finite a b) (g.bad_finite a b)⟩
  zero := ⟨0, by exact fun a b ↦ bad_locStep_zero a b⟩
  neg f := ⟨-f.toLp, by
    exact fun a b ↦ (f.bad_finite a b).subset fun t ht ↦
      ⟨ht.1, fun hev ↦ ht.2 (hev.mono fun s hs ↦ by simp [hs])⟩⟩
  sub f g := ⟨f.toLp - g.toLp, by
    exact fun a b ↦ by
      simpa only [sub_eq_add_neg] using bad_locStep_add f.toLp (-g.toLp) a b
        (f.bad_finite a b) ((g.bad_finite a b).subset fun t ht ↦
          ⟨ht.1, fun hev ↦ ht.2 (hev.mono fun s hs ↦ by simp [hs])⟩)⟩
  nsmul n f := ⟨n • f.toLp, by
    exact fun a b ↦ (f.bad_finite a b).subset fun t ht ↦
      ⟨ht.1, fun hev ↦ ht.2 (hev.mono fun s hs ↦ by
        have h1 : ((n • f.toLp : lp (fun _ : ℝ ↦ ℝ) ∞) s) = (n : ℝ) * f.toLp s := by
          rw [← Nat.cast_smul_eq_nsmul ℝ]; simp [lp.coeFn_smul]
        have h2 : ((n • f.toLp : lp (fun _ : ℝ ↦ ℝ) ∞) t) = (n : ℝ) * f.toLp t := by
          rw [← Nat.cast_smul_eq_nsmul ℝ]; simp [lp.coeFn_smul]
        rw [h1, h2, hs])⟩⟩
  zsmul n f := ⟨n • f.toLp, by
    exact fun a b ↦ (f.bad_finite a b).subset fun t ht ↦
      ⟨ht.1, fun hev ↦ ht.2 (hev.mono fun s hs ↦ by
        have h1 : ((n • f.toLp : lp (fun _ : ℝ ↦ ℝ) ∞) s) = (n : ℝ) * f.toLp s := by
          rw [← Int.cast_smul_eq_zsmul ℝ]; simp [lp.coeFn_smul]
        have h2 : ((n • f.toLp : lp (fun _ : ℝ ↦ ℝ) ∞) t) = (n : ℝ) * f.toLp t := by
          rw [← Int.cast_smul_eq_zsmul ℝ]; simp [lp.coeFn_smul]
        rw [h1, h2, hs])⟩⟩
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext1; exact zero_nsmul _
  nsmul_succ _ _ := by ext1; exact succ_nsmul _ _
  zsmul_zero' _ := by ext1; exact zero_zsmul _
  zsmul_succ' _ _ := by ext1; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext1; exact SubNegMonoid.zsmul_neg' _ _

/-- Supremum-normed additive commutative group structure on `LocStepSignal`. -/
scoped instance instNormedAddCommGroupLocStepSignal : NormedAddCommGroup LocStepSignal :=
  NormedAddCommGroup.induced LocStepSignal (lp (fun _ : ℝ ↦ ℝ) ∞)
    ({ toFun := LocStepSignal.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      LocStepSignal →+ lp (fun _ : ℝ ↦ ℝ) ∞)
    (fun _ _ h ↦ LocStepSignal.ext h)

lemma locStepSignal_norm_eq (d : LocStepSignal) : ‖d‖ = ‖d.toLp‖ := rfl

/-- Pointwise evaluation of a `LocStepSignal`. -/
@[expose] def locStepEval₁ (d : LocStepSignal) (t : ℝ) : ℝ := d.toLp t

@[simp] lemma locStepEval₁_apply (d : LocStepSignal) (t : ℝ) :
    locStepEval₁ d t = d.toLp t := rfl

/-- Time shift of a `LocStepSignal`. -/
@[expose] def locStepShift (τ : ℝ) (d : LocStepSignal) : LocStepSignal where
  toLp := ⟨fun t ↦ d.toLp (t + τ), by exact memLpInfty_shift d.toLp⟩
  bad_finite a b := by
    refine ((d.bad_finite (a + τ) (b + τ)).preimage
      (f := fun s : ℝ ↦ s + τ) (fun _ _ _ _ h ↦ by linarith)).subset fun t ht ↦ ?_
    refine ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, fun hev ↦ ht.2 ?_⟩
    exact ((continuous_id.add continuous_const).continuousAt (x := t)).tendsto.eventually hev

@[simp] lemma locStepShift_apply (τ : ℝ) (d : LocStepSignal) (t : ℝ) :
    (locStepShift τ d).toLp t = d.toLp (t + τ) := rfl

/-- Constant signal in `LocStepSignal`. -/
@[expose] def locStepConst (ξ : ℝ) : LocStepSignal where
  toLp := ⟨fun _ ↦ ξ, by exact memLpInfty_const ξ⟩
  bad_finite a b := by
    have : {t ∈ Icc a b | ¬ ∀ᶠ _ in 𝓝 t, ξ = ξ} = ∅ := by ext t; simp
    exact this ▸ finite_empty

lemma locStepSignal_isContinuousInputSpace :
    IsContinuousInputSpace locStepEval₁ locStepShift locStepConst := by
  refine ⟨fun _ _ _ ↦ rfl, fun d τ ↦ ?_, fun d t ↦ ?_, fun _ _ ↦ rfl, fun ξ ↦ ?_⟩
  · rw [locStepSignal_norm_eq, locStepSignal_norm_eq]
    exact lp.norm_le_of_forall_le (norm_nonneg d.toLp) fun t ↦
      lp.norm_apply_le_norm (p := ∞) (by simp) d.toLp (t + τ)
  · rw [locStepSignal_norm_eq]
    exact lp.norm_apply_le_norm (p := ∞) (by simp) d.toLp t
  · rw [locStepSignal_norm_eq]
    refine le_antisymm (lp.norm_le_of_forall_le (abs_nonneg ξ) fun _ ↦ le_rfl) ?_
    have h0 := lp.norm_apply_le_norm (p := ∞) (by simp) (locStepConst ξ).toLp 0
    simpa [locStepConst, Real.norm_eq_abs] using h0

lemma locStepSignal_isConcatClosedInputSpace :
    IsConcatClosedInputSpace locStepEval₁ := by
  intro d₁ d₂ t₀ t _
  let uf : lp (fun _ : ℝ ↦ ℝ) ∞ :=
    ⟨fun s ↦ if s ≤ t then d₁.toLp s else d₂.toLp s, memLpInfty_concat d₁.toLp d₂.toLp t⟩
  have hfin : ∀ a b : ℝ, ({x ∈ Icc a b | ¬ ∀ᶠ s in 𝓝 x, uf s = uf x}).Finite := fun a b ↦ by
    refine (((d₁.bad_finite a b).union (d₂.bad_finite a b)).insert t).subset fun x hx ↦ ?_
    rcases lt_trichotomy x t with hlt | rfl | hgt
    · refine Or.inr (Or.inl ⟨hx.1, fun hev ↦ hx.2 ?_⟩)
      have hev1 : ∀ᶠ s in 𝓝 x, d₁.toLp s = d₁.toLp x := hev
      filter_upwards [hev1, Iio_mem_nhds hlt] with s hs hs_lt
      simpa [uf, hs_lt.le, hlt.le] using hs
    · exact Or.inl rfl
    · refine Or.inr (Or.inr ⟨hx.1, fun hev ↦ hx.2 ?_⟩)
      filter_upwards [hev, Ioi_mem_nhds hgt] with s hs hs_gt
      simpa [uf, not_le.mpr hs_gt, not_le.mpr hgt] using hs
  refine ⟨⟨uf, hfin⟩, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · simp [locStepEval₁, uf, hs.2]
  · simp [locStepEval₁, uf, not_le.mpr hs]

/-- On an open interval `Ioo a b` free of discontinuity points of a `LocStepSignal`, the signal
is constant. -/
lemma locStep_const_of_no_bad (d : LocStepSignal) {a b : ℝ}
    (hno : ∀ s ∈ Ioo a b, ∀ᶠ r in 𝓝 s, d.toLp r = d.toLp s)
    {c s : ℝ} (hc : c ∈ Ioo a b) (hs : s ∈ Ioo a b) : d.toLp s = d.toLp c := by
  let S : Set ℝ := {x ∈ Ioo a b | d.toLp x = d.toLp c}
  let T : Set ℝ := {x ∈ Ioo a b | d.toLp x ≠ d.toLp c}
  have hS : IsOpen S := isOpen_iff_eventually.mpr fun x hx ↦
    ((hno x hx.1).and (isOpen_Ioo.mem_nhds hx.1)).mono fun r ⟨hr, hrI⟩ ↦ ⟨hrI, hr.trans hx.2⟩
  have hT : IsOpen T := isOpen_iff_eventually.mpr fun x hx ↦
    ((hno x hx.1).and (isOpen_Ioo.mem_nhds hx.1)).mono
      fun r ⟨hr, hrI⟩ ↦ ⟨hrI, fun heq ↦ hx.2 (hr.symm.trans heq)⟩
  have hdisj : Disjoint S T := Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ h2.2 h1.2
  have hcover : Ioo a b ⊆ S ∪ T := fun x hx ↦ by
    by_cases heq : d.toLp x = d.toLp c
    · exact Or.inl ⟨hx, heq⟩
    · exact Or.inr ⟨hx, heq⟩
  have hsub := isPreconnected_Ioo.subset_or_subset hS hT hdisj hcover
  rcases hsub with hIoo_S | hIoo_T
  · exact (hIoo_S hs).2
  · exact absurd rfl (hIoo_T hc).2

/-- Every `LocStepSignal` is locally constant on a small open interval `(t, b)` to the right of
any `t : ℝ`. -/
lemma locStep_exists_no_bad_right (d : LocStepSignal) (t : ℝ) :
    ∃ b : ℝ, t < b ∧ ∀ s ∈ Ioo t b, ∀ᶠ r in 𝓝 s, d.toLp r = d.toLp s := by
  classical
  let F : Finset ℝ := (d.bad_finite t (t + 1)).toFinset.filter (fun s ↦ t < s)
  by_cases hne : F.Nonempty
  · let m : ℝ := F.min' hne
    have hm_mem : m ∈ F := F.min'_mem hne
    have hm_gt : t < m := (Finset.mem_filter.mp hm_mem).2
    have hm_le : m ≤ t + 1 :=
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hm_mem).1).1.2
    refine ⟨m, hm_gt, fun s hs ↦ ?_⟩
    by_contra hbad
    have hsF : s ∈ F := Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨hs.1.le, hs.2.le.trans hm_le⟩, hbad⟩, hs.1⟩
    exact absurd (F.min'_le s hsF) (not_le_of_gt hs.2)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨t + 1, lt_add_one t, fun s hs ↦ ?_⟩
    by_contra hbad
    have hsF : s ∈ F := Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨hs.1.le, hs.2.le⟩, hbad⟩, hs.1⟩
    simp [hne] at hsF

/-- Every `LocStepSignal` is locally constant on a small open interval `(a, t)` to the left of `t`
whenever `t₀ < t`. -/
lemma locStep_exists_no_bad_left (d : LocStepSignal) {t₀ t : ℝ} (ht : t₀ < t) :
    ∃ a : ℝ, a ∈ Ico t₀ t ∧ ∀ s ∈ Ioo a t, ∀ᶠ r in 𝓝 s, d.toLp r = d.toLp s := by
  classical
  let F : Finset ℝ := (d.bad_finite t₀ t).toFinset.filter (fun s ↦ t₀ < s ∧ s < t)
  by_cases hne : F.Nonempty
  · let m : ℝ := F.max' hne
    have hm_mem : m ∈ F := F.max'_mem hne
    have hm_bounds := (Finset.mem_filter.mp hm_mem).2
    refine ⟨m, ⟨hm_bounds.1.le, hm_bounds.2⟩, fun s hs ↦ ?_⟩
    by_contra hbad
    have hsF : s ∈ F := Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr
        ⟨⟨(hm_bounds.1.trans hs.1).le, hs.2.le⟩, hbad⟩, hm_bounds.1.trans hs.1, hs.2⟩
    exact absurd (F.le_max' s hsF) (not_le_of_gt hs.1)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨t₀, ⟨le_rfl, ht⟩, fun s hs ↦ ?_⟩
    by_contra hbad
    have hsF : s ∈ F := Finset.mem_filter.mpr
      ⟨(Set.Finite.mem_toFinset _).mpr ⟨⟨hs.1.le, hs.2.le⟩, hbad⟩, hs.1, hs.2⟩
    simp [hne] at hsF

/-- Bounded piecewise-`C¹` signals `ℝ → ℝ` (with `ContDiffAt ℝ 1` outside a finite set on each
compact interval) equipped with the supremum norm induced from `lp (fun _ : ℝ ↦ ℝ) ∞`. -/
@[ext]
structure PiecewiseC1Signal where
  /-- Underlying `L^\infty(ℝ)` bounded sequence in `lp (fun _ : ℝ ↦ ℝ) ∞`. -/
  toLp : lp (fun _ : ℝ ↦ ℝ) ∞
  bad_finite : ∀ a b : ℝ, ({t ∈ Icc a b | ¬ ContDiffAt ℝ 1 (toLp : ℝ → ℝ) t}).Finite

private lemma bad_pc1_add (f g : lp (fun _ : ℝ ↦ ℝ) ∞) (a b : ℝ)
    (hf : ({t ∈ Icc a b | ¬ ContDiffAt ℝ 1 (f : ℝ → ℝ) t}).Finite)
    (hg : ({t ∈ Icc a b | ¬ ContDiffAt ℝ 1 (g : ℝ → ℝ) t}).Finite) :
    ({t ∈ Icc a b | ¬ ContDiffAt ℝ 1 ((f + g : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) t}).Finite := by
  refine (hf.union hg).subset fun t ht ↦ ?_
  by_contra hnot
  have ht1 : ContDiffAt ℝ 1 (f : ℝ → ℝ) t := by by_contra hb; exact hnot (Or.inl ⟨ht.1, hb⟩)
  have ht2 : ContDiffAt ℝ 1 (g : ℝ → ℝ) t := by by_contra hb; exact hnot (Or.inr ⟨ht.1, hb⟩)
  have hcoe : ((f + g : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) = fun s ↦ f s + g s := by
    ext s; simp
  exact ht.2 (hcoe ▸ ht1.add ht2)

private lemma bad_pc1_neg (f : lp (fun _ : ℝ ↦ ℝ) ∞) (a b : ℝ)
    (hf : ({t ∈ Icc a b | ¬ ContDiffAt ℝ 1 (f : ℝ → ℝ) t}).Finite) :
    ({t ∈ Icc a b | ¬ ContDiffAt ℝ 1 ((-f : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) t}).Finite :=
  hf.subset fun _ ht ↦ ⟨ht.1, fun hc ↦ ht.2 (by
    have hcoe : ((-f : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) = fun s ↦ -f s := by ext s; simp
    exact hcoe ▸ hc.neg)⟩

private lemma bad_pc1_nsmul (n : ℕ) (f : lp (fun _ : ℝ ↦ ℝ) ∞) (a b : ℝ)
    (hf : ({t ∈ Icc a b | ¬ ContDiffAt ℝ 1 (f : ℝ → ℝ) t}).Finite) :
    ({t ∈ Icc a b | ¬ ContDiffAt ℝ 1 ((n • f : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) t}).Finite :=
  hf.subset fun _ ht ↦ ⟨ht.1, fun hc ↦ ht.2 (by
    have hsm : ((n • f : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) = fun s ↦ (n : ℝ) * f s := by
      ext s; simp [nsmul_eq_mul]
    rw [hsm]; exact contDiffAt_const.mul hc)⟩

private lemma bad_pc1_zsmul (n : ℤ) (f : lp (fun _ : ℝ ↦ ℝ) ∞) (a b : ℝ)
    (hf : ({t ∈ Icc a b | ¬ ContDiffAt ℝ 1 (f : ℝ → ℝ) t}).Finite) :
    ({t ∈ Icc a b | ¬ ContDiffAt ℝ 1 ((n • f : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) t}).Finite :=
  hf.subset fun _ ht ↦ ⟨ht.1, fun hc ↦ ht.2 (by
    have hsm : ((n • f : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) = fun s ↦ (n : ℝ) * f s := by
      ext s; simp [zsmul_eq_mul]
    rw [hsm]; exact contDiffAt_const.mul hc)⟩

/-- Additive commutative group structure on `PiecewiseC1Signal`. -/
scoped instance instAddCommGroupPiecewiseC1Signal : AddCommGroup PiecewiseC1Signal where
  add f g := ⟨f.toLp + g.toLp, by
    exact fun a b ↦ bad_pc1_add f.toLp g.toLp a b (f.bad_finite a b) (g.bad_finite a b)⟩
  zero := ⟨0, by
    exact fun a b ↦ by
      have : {t ∈ Icc a b | ¬ ContDiffAt ℝ 1 ((0 : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) t} = ∅ := by
        ext t
        have hcoe : ((0 : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) = fun _ ↦ 0 := by ext s; simp
        rw [hcoe]; simp [contDiffAt_const]
      rw [this]; exact finite_empty⟩
  neg f := ⟨-f.toLp, by exact fun a b ↦ bad_pc1_neg f.toLp a b (f.bad_finite a b)⟩
  sub f g := ⟨f.toLp - g.toLp, by
    exact fun a b ↦ by
      simpa only [sub_eq_add_neg] using bad_pc1_add f.toLp (-g.toLp) a b
        (f.bad_finite a b) (bad_pc1_neg g.toLp a b (g.bad_finite a b))⟩
  nsmul n f := ⟨n • f.toLp, by exact fun a b ↦ bad_pc1_nsmul n f.toLp a b (f.bad_finite a b)⟩
  zsmul n f := ⟨n • f.toLp, by exact fun a b ↦ bad_pc1_zsmul n f.toLp a b (f.bad_finite a b)⟩
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext1; exact zero_nsmul _
  nsmul_succ _ _ := by ext1; exact succ_nsmul _ _
  zsmul_zero' _ := by ext1; exact zero_zsmul _
  zsmul_succ' _ _ := by ext1; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext1; exact SubNegMonoid.zsmul_neg' _ _

/-- Supremum-normed additive commutative group structure on `PiecewiseC1Signal`. -/
scoped instance instNormedAddCommGroupPiecewiseC1Signal : NormedAddCommGroup PiecewiseC1Signal :=
  NormedAddCommGroup.induced PiecewiseC1Signal (lp (fun _ : ℝ ↦ ℝ) ∞)
    ({ toFun := PiecewiseC1Signal.toLp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      PiecewiseC1Signal →+ lp (fun _ : ℝ ↦ ℝ) ∞)
    (fun _ _ h ↦ PiecewiseC1Signal.ext h)

lemma pc1Signal_norm_eq (d : PiecewiseC1Signal) : ‖d‖ = ‖d.toLp‖ := rfl

/-- Pointwise evaluation of a `PiecewiseC1Signal`. -/
@[expose] def pc1Eval₁ (d : PiecewiseC1Signal) (t : ℝ) : ℝ := d.toLp t

/-- Time shift of a `PiecewiseC1Signal`. -/
@[expose] def pc1Shift (τ : ℝ) (d : PiecewiseC1Signal) : PiecewiseC1Signal where
  toLp := ⟨fun t ↦ d.toLp (t + τ), by exact memLpInfty_shift d.toLp⟩
  bad_finite a b := by
    refine ((d.bad_finite (a + τ) (b + τ)).preimage
      (f := fun s : ℝ ↦ s + τ) (fun _ _ _ _ h ↦ by linarith)).subset fun t ht ↦ ?_
    refine ⟨⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩, fun hc ↦ ht.2 ?_⟩
    have hcomp : ContDiffAt ℝ 1 ((d.toLp : ℝ → ℝ) ∘ fun s : ℝ ↦ s + τ) t :=
      hc.comp t ((contDiffAt_id (x := t)).add (contDiffAt_const (c := τ)))
    exact hcomp

/-- Constant signal in `PiecewiseC1Signal`. -/
@[expose] def pc1Const (ξ : ℝ) : PiecewiseC1Signal where
  toLp := ⟨fun _ ↦ ξ, by exact memLpInfty_const ξ⟩
  bad_finite a b := by
    have : {t ∈ Icc a b | ¬ ContDiffAt ℝ 1 (fun _ : ℝ ↦ ξ) t} = ∅ := by
      ext t; simp [contDiffAt_const]
    exact this ▸ finite_empty

lemma piecewiseC1Signal_isContinuousInputSpace :
    IsContinuousInputSpace pc1Eval₁ pc1Shift pc1Const := by
  refine ⟨fun _ _ _ ↦ rfl, fun d τ ↦ ?_, fun d t ↦ ?_, fun _ _ ↦ rfl, fun ξ ↦ ?_⟩
  · rw [pc1Signal_norm_eq, pc1Signal_norm_eq]
    exact lp.norm_le_of_forall_le (norm_nonneg d.toLp) fun t ↦
      lp.norm_apply_le_norm (p := ∞) (by simp) d.toLp (t + τ)
  · rw [pc1Signal_norm_eq]
    exact lp.norm_apply_le_norm (p := ∞) (by simp) d.toLp t
  · rw [pc1Signal_norm_eq]
    refine le_antisymm (lp.norm_le_of_forall_le (abs_nonneg ξ) fun _ ↦ le_rfl) ?_
    have h0 := lp.norm_apply_le_norm (p := ∞) (by simp) (pc1Const ξ).toLp 0
    simpa [pc1Const, Real.norm_eq_abs] using h0

lemma piecewiseC1Signal_isConcatClosedInputSpace :
    IsConcatClosedInputSpace pc1Eval₁ := by
  intro d₁ d₂ t₀ t _
  let uf : lp (fun _ : ℝ ↦ ℝ) ∞ :=
    ⟨fun s ↦ if s ≤ t then d₁.toLp s else d₂.toLp s, memLpInfty_concat d₁.toLp d₂.toLp t⟩
  have hfin : ∀ a b : ℝ, ({x ∈ Icc a b | ¬ ContDiffAt ℝ 1 (uf : ℝ → ℝ) x}).Finite := fun a b ↦ by
    refine (((d₁.bad_finite a b).union (d₂.bad_finite a b)).insert t).subset fun x hx ↦ ?_
    rcases lt_trichotomy x t with hlt | rfl | hgt
    · refine Or.inr (Or.inl ⟨hx.1, fun hc ↦ hx.2 (hc.congr_of_eventuallyEq ?_)⟩)
      filter_upwards [Iio_mem_nhds hlt] with s hs; simp [uf, hs.le]
    · exact Or.inl rfl
    · refine Or.inr (Or.inr ⟨hx.1, fun hc ↦ hx.2 (hc.congr_of_eventuallyEq ?_)⟩)
      filter_upwards [Ioi_mem_nhds hgt] with s hs; simp [uf, not_le.mpr hs]
  refine ⟨⟨uf, hfin⟩, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · simp [pc1Eval₁, uf, hs.2]
  · simp [pc1Eval₁, uf, not_le.mpr hs]

/-- Bounded discrete signal evaluation on `ℕ →ᵇ ℝ`. -/
@[expose] def bcfNatEval₂ (d : ℕ →ᵇ ℝ) (k : ℕ) : ℝ := d k

lemma bcfNat_isDiscreteInputSpace : IsDiscreteInputSpace bcfNatEval₂ :=
  fun d k ↦ d.norm_coe_le_norm k

end BoundedSignalSpaces

/-! ### 2. Planar Euclidean Helpers and Diagonal Exponential Flow -/

section PlanarFlows

lemma euclid2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

lemma euclid2_norm_fst0 {c : ℝ} (hc : 0 ≤ c) :
    ‖(!₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ = c := by
  have hsq : ‖(!₂[c, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = c ^ 2 := by
    rw [euclid2_norm_sq]; simp
  nlinarith [norm_nonneg (!₂[c, 0] : EuclideanSpace ℝ (Fin 2))]

lemma euclid2_smul (c a b : ℝ) :
    c • (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) = !₂[c * a, c * b] := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> (simp only [PiLp.smul_apply, smul_eq_mul]; simp)

lemma euclid2_smul_add (c a b d e : ℝ) :
    c • (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) + !₂[d, e] = !₂[c * a + d, c * b + e] := by
  ext i; fin_cases i <;> simp

lemma euclid2_quad_continuous (a b : ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ a * (x 0) ^ 2 + b * (x 1) ^ 2) :=
  (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2)).add
    (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2))

lemma hasDerivAt_exp_mul_const (c a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s) * a) (c * Real.exp (c * t) * a) t := by
  have harg : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul c
  have hd := ((Real.hasDerivAt_exp (c * t)).comp t harg).mul_const a
  simpa only [Function.comp_def, mul_comm, mul_assoc] using hd

lemma exp_neg_seven_le : Real.exp (-7) ≤ 1 / 72 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : (72 : ℝ) ≤ Real.exp 7 := by
    have h1 : (2 : ℝ) ^ 7 ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) h2 7
    have he : (Real.exp 1) ^ 7 = Real.exp 7 := by rw [← Real.exp_nat_mul]; simp
    linarith [show (72 : ℝ) ≤ (2 : ℝ) ^ 7 by norm_num]
  rw [Real.exp_neg]
  exact inv_le_of_inv_le₀ (by positivity) (by linarith)

lemma integral_const_mul_inv {c a b : ℝ} (hc : c ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    ∫ s in a..b, (c * s)⁻¹ = c⁻¹ * Real.log (b / a) := by
  have heq : (fun s : ℝ ↦ (c * s)⁻¹) = fun s ↦ c⁻¹ * s⁻¹ := by ext s; field_simp
  rw [heq, intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]

/-- Planar diagonal exponential flow `(x₀, x₁) ↦ (e^{a(t - t₀)} x₀, e^{b(t - t₀)} x₁)`. -/
def diagExpFlow (a b t t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.exp (a * (t - t₀)) * x 0, Real.exp (b * (t - t₀)) * x 1]

@[simp] lemma diagExpFlow_apply_zero (a b t t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (diagExpFlow a b t t₀ x) 0 = Real.exp (a * (t - t₀)) * x 0 := by
  simp [diagExpFlow]

@[simp] lemma diagExpFlow_apply_one (a b t t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (diagExpFlow a b t t₀ x) 1 = Real.exp (b * (t - t₀)) * x 1 := by
  simp [diagExpFlow]

@[simp] lemma diagExpFlow_self (a b t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagExpFlow a b t t x = x := by
  ext i; fin_cases i <;> simp

lemma diagExpFlow_continuous (a b t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ContinuousOn (fun t ↦ diagExpFlow a b t t₀ x)
      {t : ℝ | t₀ ≤ t ∧ (t : WithTop ℝ) < (t₀ : WithTop ℝ) + ⊤} := by
  refine ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)).continuousOn
  fin_cases i <;> exact (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const))).mul continuous_const

lemma diagExpFlow_continuous_sub (a b t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun t ↦ diagExpFlow a b t t₀ x) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> exact (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const))).mul continuous_const

lemma diagExpFlow_continuous_all (a b t₀ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun dt ↦ diagExpFlow a b (t₀ + dt) t₀ x) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> exact (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_const.add continuous_id).sub continuous_const))).mul
      continuous_const

lemma diagExpFlow_add (a b t₀ s t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    diagExpFlow a b t t₀ x = diagExpFlow a b t s (diagExpFlow a b s t₀ x) := by
  ext i; fin_cases i
  · change Real.exp (a * (t - t₀)) * x 0 =
        Real.exp (a * (t - s)) * (Real.exp (a * (s - t₀)) * x 0)
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  · change Real.exp (b * (t - t₀)) * x 1 =
        Real.exp (b * (t - s)) * (Real.exp (b * (s - t₀)) * x 1)
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

lemma diagExpFlow_isCtsDynSys {𝒰₁ U₁ : Type*} (eval₁ : 𝒰₁ → ℝ → U₁) (shift : ℝ → 𝒰₁ → 𝒰₁)
    (a b : ℝ) :
    IsContinuousDynSysWithInputs eval₁ shift
      (fun t t₀ x _ ↦ diagExpFlow a b t t₀ x) (fun _ _ _ ↦ ⊤) :=
  ⟨fun _ _ _ ↦ WithTop.coe_lt_top 0, fun t₀ x _ ↦ diagExpFlow_continuous a b t₀ x,
    fun _ _ _ ↦ by ext i; fin_cases i <;> simp [diagExpFlow], fun _ _ _ _ _ _ _ _ ↦ rfl,
    fun t₀ s t x _ _ _ _ _ ↦ diagExpFlow_add a b t₀ s t x, fun _ _ _ _ ↦ rfl,
    fun _ _ _ _ _ _ _ ↦ by ext i; fin_cases i <;> simp [diagExpFlow]⟩

end PlanarFlows

end Papers.arxiv_2106_11224

end
