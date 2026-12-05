/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Vasquez-Beltran, B. Jayawardhana, R.
   Peletier, "Modeling and analysis of Duhem hysteresis operators with butterfly loops",
   arXiv:2107.10101v1, https://arxiv.org/abs/2107.10101. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10101.BabuskaCriteria
public import Papers.arxiv_2107_10101.ButterflySystem

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# The Duhem Butterfly Model

This module formalizes the general Section IV theory (`The Duhem Butterfly Model`,
`main.tex`, lines 802–1135) of M. A. Vasquez-Beltran,
B. Jayawardhana, and R. Peletier, *Modeling and analysis of Duhem hysteresis operators with
butterfly loops* (`arXiv:2107.10101v1`) under standard Lean axioms:

* **Zero-level curves & sign partition** (``, ``,
  ``): `sublevelSet₁`, `sublevelSet₂`, `superlevelSet₁`, `superlevelSet₂`,
  closure identities, and sign partition lemmas (`f₁_neg_of_gt_levelCurve`,
  `f₁_pos_of_lt_levelCurve`, `f₂_pos_of_gt_levelCurve`, `f₂_neg_of_lt_levelCurve`).
* **Vertical reflection conjugacy (`negConjField`)**: reflection symmetry `γ ↦ -γ` for
  `duhemOp`, `duhemUpBranch`, `duhemDownBranch`, `upParam`, `downParam`, `globalUpBranch`,
  `globalDownBranch`, `poincareMap`, `poincareGamma`, and `poincareZeta`.
* **Lemma IV.1 (``)**: `sol_positive_invariance_up`,
  `sol_positive_invariance_down` without backward Lipschitz assumptions, set-invariance
  versions, derivative versions, and opposite-orientation remarks
  (`sol_positive_invariance_up_opposite`, `sol_positive_invariance_down_opposite`,
  `sol_positive_invariance_up_opposite_of_deriv`,
  `sol_positive_invariance_down_opposite_of_deriv`).
* **Repaired Lemma IV.2 (``)**:
  `sol_extension_outbounded_up`, `sol_extension_outbounded_down` with repaired Eq. (30) sign,
  repaired Part 2 condition `c₂ v_a < c₁ v_a`, uniform-gap derivative criteria
  (`sol_extension_outbounded_up_of_deriv`, `sol_extension_outbounded_down_of_deriv`), and
  opposite-orientation remarks (`sol_extension_outbounded_up_opposite`,
  `sol_extension_outbounded_down_opposite`).
* **Repaired Proposition IV.3 (``)**: `duhem_butterfly_orbit`,
  `duhem_butterfly_orbit_of_strictMono_fst`, `AttractsToButterflyOrbit`,
  `duhem_butterfly_periodic_attractor`, and `duhem_butterfly_periodic_attractor_of_strictMono_fst`
  for butterfly orbits.
* **Definitional API lemmas**: `sublevelSet₁_def`, `sublevelSet₂_def`, `superlevelSet₁_def`,
  `superlevelSet₂_def`, `negConjField_def`, and `attractsToButterflyOrbit_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2107_10101

open DuhemHysteresis Filter Function MeasureTheory Set
open scoped Topology

section ZeroLevelCurvesAndSignPartition

/-- Sublevel set `mathcal{C}_{1+} = {(v, γ) ∈ ℝ² | γ ≤ c₁ v}` (``). -/
def sublevelSet₁ (c₁ : ℝ → ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ c₁ p.1}

theorem sublevelSet₁_def (c₁ : ℝ → ℝ) : sublevelSet₁ c₁ = {p : ℝ × ℝ | p.2 ≤ c₁ p.1} := rfl

@[simp, grind =] theorem mem_sublevelSet₁_iff (c₁ : ℝ → ℝ) (v γ : ℝ) :
    (v, γ) ∈ sublevelSet₁ c₁ ↔ γ ≤ c₁ v := Iff.rfl

/-- Sublevel set `mathcal{C}_{2-} = {(v, γ) ∈ ℝ² | γ ≤ c₂ v}` (``). -/
def sublevelSet₂ (c₂ : ℝ → ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ c₂ p.1}

theorem sublevelSet₂_def (c₂ : ℝ → ℝ) : sublevelSet₂ c₂ = {p : ℝ × ℝ | p.2 ≤ c₂ p.1} := rfl

@[simp, grind =] theorem mem_sublevelSet₂_iff (c₂ : ℝ → ℝ) (v γ : ℝ) :
    (v, γ) ∈ sublevelSet₂ c₂ ↔ γ ≤ c₂ v := Iff.rfl

/-- Upper region `{(v, γ) ∈ ℝ² | c₁ v ≤ γ}`, the closure of `(sublevelSet₁ c₁)ᶜ`. -/
def superlevelSet₁ (c₁ : ℝ → ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | c₁ p.1 ≤ p.2}

theorem superlevelSet₁_def (c₁ : ℝ → ℝ) : superlevelSet₁ c₁ = {p : ℝ × ℝ | c₁ p.1 ≤ p.2} := rfl

@[simp, grind =] theorem mem_superlevelSet₁_iff (c₁ : ℝ → ℝ) (v γ : ℝ) :
    (v, γ) ∈ superlevelSet₁ c₁ ↔ c₁ v ≤ γ := Iff.rfl

/-- Upper region `{(v, γ) ∈ ℝ² | c₂ v ≤ γ}`, the closure of `(sublevelSet₂ c₂)ᶜ`. -/
def superlevelSet₂ (c₂ : ℝ → ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | c₂ p.1 ≤ p.2}

theorem superlevelSet₂_def (c₂ : ℝ → ℝ) : superlevelSet₂ c₂ = {p : ℝ × ℝ | c₂ p.1 ≤ p.2} := rfl

@[simp, grind =] theorem mem_superlevelSet₂_iff (c₂ : ℝ → ℝ) (v γ : ℝ) :
    (v, γ) ∈ superlevelSet₂ c₂ ↔ c₂ v ≤ γ := Iff.rfl

/-- For continuous `c₁`, `superlevelSet₁ c₁` is the closure of `(sublevelSet₁ c₁)ᶜ`. -/
theorem closure_compl_sublevelSet₁ {c₁ : ℝ → ℝ} (hc₁ : Continuous c₁) :
    closure (sublevelSet₁ c₁)ᶜ = superlevelSet₁ c₁ := by
  have hsub : (sublevelSet₁ c₁)ᶜ ⊆ superlevelSet₁ c₁ := fun p hp ↦ by
    rw [mem_compl_iff, sublevelSet₁_def, mem_ofPred_eq, not_le] at hp; exact hp.le
  refine Subset.antisymm
    ((isClosed_le (hc₁.comp continuous_fst) continuous_snd).closure_subset_iff.mpr hsub)
    fun p hp ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨(p.1, p.2 + ε / 2), ?_, ?_⟩
  · rw [mem_compl_iff, sublevelSet₁_def, mem_ofPred_eq, not_le]
    rw [superlevelSet₁_def, mem_ofPred_eq] at hp; linarith
  · rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_add_cancel_left, abs_neg,
      abs_of_pos (half_pos hε), max_eq_right (half_pos hε).le]
    exact half_lt_self hε

/-- For continuous `c₂`, `superlevelSet₂ c₂` is the closure of `(sublevelSet₂ c₂)ᶜ`. -/
theorem closure_compl_sublevelSet₂ {c₂ : ℝ → ℝ} (hc₂ : Continuous c₂) :
    closure (sublevelSet₂ c₂)ᶜ = superlevelSet₂ c₂ := closure_compl_sublevelSet₁ hc₂

/-- Sign partition for `f₁` above `c₁`: `f₁ v γ < 0` whenever `c₁ v < γ`. -/
theorem f₁_neg_of_gt_levelCurve {f₁ : ℝ → ℝ → ℝ} {c₁ : ℝ → ℝ}
    (hf₁_anti : ∀ v : ℝ, StrictAnti (f₁ v)) (hc₁ : ∀ v : ℝ, f₁ v (c₁ v) = 0)
    {v γ : ℝ} (hgt : c₁ v < γ) : f₁ v γ < 0 := hc₁ v ▸ hf₁_anti v hgt

/-- Sign partition for `f₁` below `c₁`: `0 < f₁ v γ` whenever `γ < c₁ v`. -/
theorem f₁_pos_of_lt_levelCurve {f₁ : ℝ → ℝ → ℝ} {c₁ : ℝ → ℝ}
    (hf₁_anti : ∀ v : ℝ, StrictAnti (f₁ v)) (hc₁ : ∀ v : ℝ, f₁ v (c₁ v) = 0)
    {v γ : ℝ} (hlt : γ < c₁ v) : 0 < f₁ v γ := hc₁ v ▸ hf₁_anti v hlt

/-- Sign partition for `f₂` above `c₂`: `0 < f₂ v γ` whenever `c₂ v < γ`. -/
theorem f₂_pos_of_gt_levelCurve {f₂ : ℝ → ℝ → ℝ} {c₂ : ℝ → ℝ}
    (hf₂_mono : ∀ v : ℝ, StrictMono (f₂ v)) (hc₂ : ∀ v : ℝ, f₂ v (c₂ v) = 0)
    {v γ : ℝ} (hgt : c₂ v < γ) : 0 < f₂ v γ := hc₂ v ▸ hf₂_mono v hgt

/-- Sign partition for `f₂` below `c₂`: `f₂ v γ < 0` whenever `γ < c₂ v`. -/
theorem f₂_neg_of_lt_levelCurve {f₂ : ℝ → ℝ → ℝ} {c₂ : ℝ → ℝ}
    (hf₂_mono : ∀ v : ℝ, StrictMono (f₂ v)) (hc₂ : ∀ v : ℝ, f₂ v (c₂ v) = 0)
    {v γ : ℝ} (hlt : γ < c₂ v) : f₂ v γ < 0 := hc₂ v ▸ hf₂_mono v hlt

theorem f₁_lt_zero_iff_gt_levelCurve {f₁ : ℝ → ℝ → ℝ} {c₁ : ℝ → ℝ}
    (hf₁_anti : ∀ v : ℝ, StrictAnti (f₁ v)) (hc₁ : ∀ v : ℝ, f₁ v (c₁ v) = 0) (v γ : ℝ) :
    f₁ v γ < 0 ↔ c₁ v < γ := hc₁ v ▸ (hf₁_anti v).lt_iff_gt

theorem f₁_gt_zero_iff_lt_levelCurve {f₁ : ℝ → ℝ → ℝ} {c₁ : ℝ → ℝ}
    (hf₁_anti : ∀ v : ℝ, StrictAnti (f₁ v)) (hc₁ : ∀ v : ℝ, f₁ v (c₁ v) = 0) (v γ : ℝ) :
    0 < f₁ v γ ↔ γ < c₁ v := hc₁ v ▸ (hf₁_anti v).lt_iff_gt

theorem f₂_gt_zero_iff_gt_levelCurve {f₂ : ℝ → ℝ → ℝ} {c₂ : ℝ → ℝ}
    (hf₂_mono : ∀ v : ℝ, StrictMono (f₂ v)) (hc₂ : ∀ v : ℝ, f₂ v (c₂ v) = 0) (v γ : ℝ) :
    0 < f₂ v γ ↔ c₂ v < γ := hc₂ v ▸ (hf₂_mono v).lt_iff_lt

theorem f₂_lt_zero_iff_lt_levelCurve {f₂ : ℝ → ℝ → ℝ} {c₂ : ℝ → ℝ}
    (hf₂_mono : ∀ v : ℝ, StrictMono (f₂ v)) (hc₂ : ∀ v : ℝ, f₂ v (c₂ v) = 0) (v γ : ℝ) :
    f₂ v γ < 0 ↔ γ < c₂ v := hc₂ v ▸ (hf₂_mono v).lt_iff_lt

theorem f₁_nonpos_of_ge_levelCurve {f₁ : ℝ → ℝ → ℝ} {c₁ : ℝ → ℝ}
    (hf₁_anti : ∀ v γ₁ γ₂ : ℝ, γ₁ ≤ γ₂ → f₁ v γ₂ ≤ f₁ v γ₁)
    (hc₁ : ∀ v : ℝ, f₁ v (c₁ v) = 0) {v γ : ℝ} (hge : c₁ v ≤ γ) : f₁ v γ ≤ 0 :=
  hc₁ v ▸ hf₁_anti v (c₁ v) γ hge

theorem f₁_nonneg_of_le_levelCurve {f₁ : ℝ → ℝ → ℝ} {c₁ : ℝ → ℝ}
    (hf₁_anti : ∀ v γ₁ γ₂ : ℝ, γ₁ ≤ γ₂ → f₁ v γ₂ ≤ f₁ v γ₁)
    (hc₁ : ∀ v : ℝ, f₁ v (c₁ v) = 0) {v γ : ℝ} (hle : γ ≤ c₁ v) : 0 ≤ f₁ v γ :=
  hc₁ v ▸ hf₁_anti v γ (c₁ v) hle

theorem f₂_nonneg_of_ge_levelCurve {f₂ : ℝ → ℝ → ℝ} {c₂ : ℝ → ℝ}
    (hf₂_mono : ∀ v γ₁ γ₂ : ℝ, γ₁ ≤ γ₂ → f₂ v γ₁ ≤ f₂ v γ₂)
    (hc₂ : ∀ v : ℝ, f₂ v (c₂ v) = 0) {v γ : ℝ} (hge : c₂ v ≤ γ) : 0 ≤ f₂ v γ :=
  hc₂ v ▸ hf₂_mono v (c₂ v) γ hge

theorem f₂_nonpos_of_le_levelCurve {f₂ : ℝ → ℝ → ℝ} {c₂ : ℝ → ℝ}
    (hf₂_mono : ∀ v γ₁ γ₂ : ℝ, γ₁ ≤ γ₂ → f₂ v γ₁ ≤ f₂ v γ₂)
    (hc₂ : ∀ v : ℝ, f₂ v (c₂ v) = 0) {v γ : ℝ} (hle : γ ≤ c₂ v) : f₂ v γ ≤ 0 :=
  hc₂ v ▸ hf₂_mono v γ (c₂ v) hle

end ZeroLevelCurvesAndSignPartition

section VerticalConjugacyAndPositiveInvariance

/-- Vertical-reflection conjugacy `f ↦ (fun v γ ↦ -f v (-γ))` mapping sublevel invariance to
superlevel invariance and reversing butterfly loop orientation. -/
def negConjField (f : ℝ → ℝ → ℝ) (v γ : ℝ) : ℝ := -f v (-γ)

theorem negConjField_def (f : ℝ → ℝ → ℝ) : negConjField f = fun v γ ↦ -f v (-γ) := rfl

@[simp, grind =] theorem negConjField_apply (f : ℝ → ℝ → ℝ) (v γ : ℝ) :
    negConjField f v γ = -f v (-γ) := rfl

theorem negConjField_negConjField (f : ℝ → ℝ → ℝ) : negConjField (negConjField f) = f := by
  ext v γ; simp only [negConjField_apply, neg_neg]

theorem continuous_negConjField {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (negConjField f)) :=
  (hf.comp (continuous_fst.prodMk continuous_snd.neg)).neg

theorem isBabuskaMonotone_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} (hBab : IsBabuskaMonotone f₁ f₂) :
    IsBabuskaMonotone (negConjField f₁) (negConjField f₂) :=
  ⟨fun v _ _ hγ ↦ neg_le_neg (hBab.1 v _ _ (neg_le_neg hγ)),
   fun v _ _ hγ ↦ neg_le_neg (hBab.2 v _ _ (neg_le_neg hγ))⟩

theorem isBabuskaStrictMonotone_negConjField {f₁ f₂ : ℝ → ℝ → ℝ}
    (hStrict : IsBabuskaStrictMonotone f₁ f₂) :
    IsBabuskaStrictMonotone (negConjField f₁) (negConjField f₂) :=
  ⟨fun v _ _ hγ ↦ neg_lt_neg (hStrict.1 v (neg_lt_neg hγ)),
   fun v _ _ hγ ↦ neg_lt_neg (hStrict.2 v (neg_lt_neg hγ))⟩

theorem isDuhemOneSidedLipschitz_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) :
    IsDuhemOneSidedLipschitz (negConjField f₁) (negConjField f₂) μ₁ μ₂ :=
  ⟨fun v γ₁ γ₂ ↦ by simp only [negConjField_apply]; linarith [hLip.1 v (-γ₁) (-γ₂)],
   fun v γ₁ γ₂ ↦ by simp only [negConjField_apply]; linarith [hLip.2 v (-γ₁) (-γ₂)]⟩

theorem isDuhemBackwardLipschitz_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} {ν₁ ν₂ : ℝ → ℝ}
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) :
    IsDuhemBackwardLipschitz (negConjField f₁) (negConjField f₂) ν₁ ν₂ :=
  ⟨fun v γ₁ γ₂ ↦ by simp only [negConjField_apply]; linarith [hBack.1 v (-γ₁) (-γ₂)],
   fun v γ₁ γ₂ ↦ by simp only [negConjField_apply]; linarith [hBack.2 v (-γ₁) (-γ₂)]⟩

theorem duhemOp_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u : ℝ → ℝ} (hu : LocallyACOnNonneg u) (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    duhemOp (negConjField f₁) (negConjField f₂) u (-y₀) t = -duhemOp f₁ f₂ u y₀ t := by
  have hsol := isDuhemSolution_duhemOp hf₁ hf₂ hLip hμ₁ hμ₂ hu y₀
  have hsol_neg : IsDuhemSolution (negConjField f₁) (negConjField f₂) u (-y₀)
      (-duhemOp f₁ f₂ u y₀) := by
    refine ⟨congrArg Neg.neg hsol.initial, hsol.locallyACOnNonneg.neg, ?_⟩
    filter_upwards [hsol.ae_hasDerivAt] with s hs
    have hfield : -duhemField f₁ f₂ u s (duhemOp f₁ f₂ u y₀ s) =
        duhemField (negConjField f₁) (negConjField f₂) u s ((-duhemOp f₁ f₂ u y₀) s) := by
      simp only [duhemField_apply, negConjField_apply, Pi.neg_apply, neg_neg]; split_ifs <;> ring
    exact hfield ▸ hs.neg
  simpa only [Pi.neg_apply] using duhemOp_eq_of_isDuhemSolution
    (isDuhemOneSidedLipschitz_negConjField hLip) hμ₁ hμ₂ hu hsol_neg ht

theorem duhemUpBranch_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v₀ v : ℝ} (hv : v₀ ≤ v) (γ₀ : ℝ) :
    duhemUpBranch (negConjField f₁) (negConjField f₂) v₀ (-γ₀) v = -duhemUpBranch f₁ f₂ v₀ γ₀ v :=
  duhemOp_negConjField hf₁ hf₂ hLip hμ₁ hμ₂
    (locallyACOn_const_add v₀).locallyACOnNonneg γ₀ (sub_nonneg.mpr hv)

theorem duhemDownBranch_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v v₀ : ℝ} (hv : v ≤ v₀) (ζ₀ : ℝ) :
    duhemDownBranch (negConjField f₁) (negConjField f₂) v₀ (-ζ₀) v =
      -duhemDownBranch f₁ f₂ v₀ ζ₀ v :=
  duhemOp_negConjField hf₁ hf₂ hLip hμ₁ hμ₂
    (locallyACOn_const_sub v₀).locallyACOnNonneg ζ₀ (sub_nonneg.mpr hv)

theorem upParam_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (uPlus : ℝ → ℝ) {v : ℝ} (hv : uPlus 0 ≤ v) (γ₀ : ℝ) :
    upParam (negConjField f₁) (negConjField f₂) uPlus v (-γ₀) = -upParam f₁ f₂ uPlus v γ₀ :=
  duhemUpBranch_negConjField hf₁ hf₂ hLip hμ₁ hμ₂ hv γ₀

theorem downParam_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (uMinus : ℝ → ℝ) {v : ℝ} (hv : v ≤ uMinus 0) (ζ₀ : ℝ) :
    downParam (negConjField f₁) (negConjField f₂) uMinus v (-ζ₀) = -downParam f₁ f₂ uMinus v ζ₀ :=
  duhemDownBranch_negConjField hf₁ hf₂ hLip hμ₁ hμ₂ hv ζ₀

private lemma reflectField_negConjField (f : ℝ → ℝ → ℝ) :
    reflectField (negConjField f) = negConjField (reflectField f) := rfl

private lemma continuous_reflectField {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (reflectField f)) :=
  (hf.comp (continuous_fst.neg.prodMk continuous_snd)).neg

private lemma isDuhemOneSidedLipschitz_reflect_back {f₁ f₂ : ℝ → ℝ → ℝ} {ν₁ ν₂ : ℝ → ℝ}
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) :
    IsDuhemOneSidedLipschitz (reflectField f₁) (reflectField f₂)
      (fun x ↦ ν₁ (-x)) (fun x ↦ ν₂ (-x)) :=
  ⟨fun x a b ↦ by simp only [reflectField_apply]; linarith [hBack.1 (-x) a b],
   fun x a b ↦ by simp only [reflectField_apply]; linarith [hBack.2 (-x) a b]⟩

theorem globalUpBranch_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ γ₀ v : ℝ) :
    globalUpBranch (negConjField f₁) (negConjField f₂) v₀ (-γ₀) v =
      -globalUpBranch f₁ f₂ v₀ γ₀ v := by
  rcases le_total v₀ v with hv | hv
  · rw [globalUpBranch_of_le _ _ _ hv, globalUpBranch_of_le _ _ _ hv]
    exact duhemUpBranch_negConjField hf₁ hf₂ hLip hμ₁ hμ₂ hv γ₀
  · rw [globalUpBranch_of_ge _ _ _ hv, globalUpBranch_of_ge _ _ _ hv,
      reflectField_negConjField, reflectField_negConjField]
    exact duhemUpBranch_negConjField (continuous_reflectField hf₁) (continuous_reflectField hf₂)
      (isDuhemOneSidedLipschitz_reflect_back hBack) (hν₁.comp continuous_neg)
      (hν₂.comp continuous_neg) (neg_le_neg hv) γ₀

theorem globalDownBranch_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ ν₁ ν₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hBack : IsDuhemBackwardLipschitz f₁ f₂ ν₁ ν₂) (hν₁ : Continuous ν₁) (hν₂ : Continuous ν₂)
    (v₀ ζ₀ v : ℝ) :
    globalDownBranch (negConjField f₁) (negConjField f₂) v₀ (-ζ₀) v =
      -globalDownBranch f₁ f₂ v₀ ζ₀ v := by
  rcases le_total v v₀ with hv | hv
  · rw [globalDownBranch_of_ge _ _ _ hv, globalDownBranch_of_ge _ _ _ hv]
    exact duhemDownBranch_negConjField hf₁ hf₂ hLip hμ₁ hμ₂ hv ζ₀
  · rw [globalDownBranch_of_le _ _ _ hv, globalDownBranch_of_le _ _ _ hv,
      reflectField_negConjField, reflectField_negConjField]
    exact duhemDownBranch_negConjField (continuous_reflectField hf₁) (continuous_reflectField hf₂)
      (isDuhemOneSidedLipschitz_reflect_back hBack) (hν₁.comp continuous_neg)
      (hν₂.comp continuous_neg) (neg_le_neg hv) ζ₀

theorem poincareMap_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v_min v_max : ℝ} (hv : v_min ≤ v_max) (γ : ℝ) :
    poincareMap (negConjField f₁) (negConjField f₂) v_min v_max (-γ) =
      -poincareMap f₁ f₂ v_min v_max γ := by
  rw [poincareMap_def, poincareMap_def, duhemUpBranch_negConjField hf₁ hf₂ hLip hμ₁ hμ₂ hv γ,
    duhemDownBranch_negConjField hf₁ hf₂ hLip hμ₁ hμ₂ hv]

theorem poincareGamma_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v_min v_max : ℝ} (hv : v_min ≤ v_max) (γ₀ : ℝ) (n : ℕ) :
    poincareGamma (negConjField f₁) (negConjField f₂) v_min v_max (-γ₀) n =
      -poincareGamma f₁ f₂ v_min v_max γ₀ n := by
  induction n with
  | zero => simp only [poincareGamma_zero]
  | succ n ih => rw [poincareGamma_succ_eq_poincareMap, poincareGamma_succ_eq_poincareMap, ih,
      poincareMap_negConjField hf₁ hf₂ hLip hμ₁ hμ₂ hv]

theorem poincareZeta_negConjField {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {v_min v_max : ℝ} (hv : v_min ≤ v_max) (γ₀ : ℝ) (n : ℕ) :
    poincareZeta (negConjField f₁) (negConjField f₂) v_min v_max (-γ₀) n =
      -poincareZeta f₁ f₂ v_min v_max γ₀ n := by
  rw [poincareZeta_eq, poincareZeta_eq, poincareGamma_negConjField hf₁ hf₂ hLip hμ₁ hμ₂ hv γ₀ n,
    duhemUpBranch_negConjField hf₁ hf₂ hLip hμ₁ hμ₂ hv]

/-- Core forward barrier invariance on `[v₀, ∞)` for `duhemUpBranch` without backward
one-sided Lipschitz regularity (``). -/
theorem duhemUpBranch_le_levelCurve_of_monotoneOn {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) {v₀ : ℝ}
    (hc₁_cont : ContinuousOn c₁ (Ici v₀)) (hc₁_mono : MonotoneOn c₁ (Ici v₀))
    (hzero₁ : ∀ v : ℝ, v₀ ≤ v → f₁ v (c₁ v) = 0)
    {γ₀ : ℝ} (hinit : γ₀ ≤ c₁ v₀) :
    ∀ v : ℝ, v₀ ≤ v → duhemUpBranch f₁ f₂ v₀ γ₀ v ≤ c₁ v := by
  intro v hv
  rcases hv.eq_or_lt with rfl | hv₀v
  · simpa only [duhemUpBranch_self] using hinit
  have hLip := hBab.isDuhemOneSidedLipschitz
  by_contra! hgt
  set y := duhemUpBranch f₁ f₂ v₀ γ₀
  have hy_cont :=
    continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const v₀ γ₀
  let S : Set ℝ := Icc v₀ v ∩ (Ici v₀ ∩ (fun w ↦ c₁ w - y w) ⁻¹' Ici 0)
  have hv₀S : v₀ ∈ S := ⟨⟨le_rfl, hv₀v.le⟩, le_rfl,
    by simpa only [mem_preimage, mem_Ici, sub_nonneg, y, duhemUpBranch_self] using hinit⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter
    ((hc₁_cont.sub hy_cont).preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici)
  obtain ⟨hw₀_mem, _, hyw₀_le⟩ := hS_closed.csSup_mem ⟨v₀, hv₀S⟩ ⟨v, fun _ hw ↦ hw.1.2⟩
  simp only [mem_preimage, mem_Ici, sub_nonneg] at hyw₀_le
  set w₀ := sSup S
  have hw₀_lt : w₀ < v := hw₀_mem.2.lt_of_ne fun heq ↦ hgt.not_ge (heq ▸ hyw₀_le)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope y (fun w ↦ f₁ w (y w)) hw₀_lt
    (hy_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hw₀_mem.1)))
    fun w hw ↦ hasDerivAt_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const
      v₀ γ₀ (hw₀_mem.1.trans_lt hw.1)
  have hc₁_lt : c₁ ξ < y ξ := by
    by_contra! hle_ξ
    exact hξ.1.not_ge (le_csSup ⟨v, fun _ hw ↦ hw.1.2⟩
      ⟨⟨hw₀_mem.1.trans hξ.1.le, hξ.2.le⟩, hw₀_mem.1.trans hξ.1.le, sub_nonneg.mpr hle_ξ⟩)
  have hf₁_nonpos := hzero₁ ξ (hw₀_mem.1.trans hξ.1.le) ▸ hBab.1 ξ (c₁ ξ) (y ξ) hc₁_lt.le
  rw [eq_div_iff (sub_pos.mpr hw₀_lt).ne'] at hslope
  linarith [mul_nonpos_of_nonpos_of_nonneg hf₁_nonpos (sub_pos.mpr hw₀_lt).le,
    hc₁_mono hw₀_mem.1 hv hw₀_lt.le]

/-- Core backward barrier invariance on `(-∞, v₀]` for `duhemDownBranch` without backward
one-sided Lipschitz regularity (``). -/
theorem duhemDownBranch_le_levelCurve_of_antitoneOn {f₁ f₂ : ℝ → ℝ → ℝ} {c₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) {v₀ : ℝ}
    (hc₂_cont : ContinuousOn c₂ (Iic v₀)) (hc₂_anti : AntitoneOn c₂ (Iic v₀))
    (hzero₂ : ∀ v : ℝ, v ≤ v₀ → f₂ v (c₂ v) = 0)
    {ζ₀ : ℝ} (hinit : ζ₀ ≤ c₂ v₀) :
    ∀ v : ℝ, v ≤ v₀ → duhemDownBranch f₁ f₂ v₀ ζ₀ v ≤ c₂ v := by
  intro v hv
  rcases hv.eq_or_lt with rfl | hvv₀
  · simpa only [duhemDownBranch_self] using hinit
  have hLip := hBab.isDuhemOneSidedLipschitz
  by_contra! hgt
  set z := duhemDownBranch f₁ f₂ v₀ ζ₀
  have hz_cont :=
    continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const v₀ ζ₀
  let S : Set ℝ := Icc v v₀ ∩ (Iic v₀ ∩ (fun w ↦ c₂ w - z w) ⁻¹' Ici 0)
  have hv₀S : v₀ ∈ S := ⟨⟨hvv₀.le, le_rfl⟩, le_rfl,
    by simpa only [mem_preimage, mem_Ici, sub_nonneg, z, duhemDownBranch_self] using hinit⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter
    ((hc₂_cont.sub hz_cont).preimage_isClosed_of_isClosed isClosed_Iic isClosed_Ici)
  obtain ⟨hw₀_mem, _, hzw₀_le⟩ := hS_closed.csInf_mem ⟨v₀, hv₀S⟩ ⟨v, fun _ hw ↦ hw.1.1⟩
  simp only [mem_preimage, mem_Ici, sub_nonneg] at hzw₀_le
  set w₀ := sInf S
  have hw₀_gt : v < w₀ := hw₀_mem.1.lt_of_ne' fun heq ↦ hgt.not_ge (heq ▸ hzw₀_le)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope z (fun w ↦ f₂ w (z w)) hw₀_gt
    (hz_cont.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr hw₀_mem.2)))
    fun w hw ↦ hasDerivAt_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const
      v₀ ζ₀ (hw.2.trans_le hw₀_mem.2)
  have hc₂_lt : c₂ ξ < z ξ := by
    by_contra! hle_ξ
    exact hξ.2.not_ge (csInf_le ⟨v, fun _ hw ↦ hw.1.1⟩
      ⟨⟨hξ.1.le, hξ.2.le.trans hw₀_mem.2⟩, hξ.2.le.trans hw₀_mem.2, sub_nonneg.mpr hle_ξ⟩)
  have hf₂_nonneg := hzero₂ ξ (hξ.2.le.trans hw₀_mem.2) ▸ hBab.2 ξ (c₂ ξ) (z ξ) hc₂_lt.le
  rw [eq_div_iff (sub_pos.mpr hw₀_gt).ne'] at hslope
  linarith [mul_nonneg hf₂_nonneg (sub_pos.mpr hw₀_gt).le, hc₂_anti hv hw₀_mem.2 hw₀_gt.le]

/-- **Lemma IV.1 (``, ascending branch, monotone `c₁`)**:
for Babuška-monotone `(f₁, f₂)` and continuous nondecreasing zero-level curve `c₁`,
`γ₀ ≤ c₁ (uPlus 0)` implies `upParam f₁ f₂ uPlus v γ₀ ≤ c₁ v` for all `v ≥ uPlus 0`. -/
theorem sol_positive_invariance_up {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (hc₁_cont : Continuous c₁) (hc₁_mono : Monotone c₁)
    (hzero₁ : ∀ v : ℝ, f₁ v (c₁ v) = 0)
    (uPlus : ℝ → ℝ) {γ₀ : ℝ} (hinit : γ₀ ≤ c₁ (uPlus 0)) :
    ∀ v : ℝ, uPlus 0 ≤ v → upParam f₁ f₂ uPlus v γ₀ ≤ c₁ v :=
  duhemUpBranch_le_levelCurve_of_monotoneOn hf₁ hf₂ hBab hc₁_cont.continuousOn
    (hc₁_mono.monotoneOn _) (fun w _ ↦ hzero₁ w) hinit

/-- **Lemma IV.1 (``, descending branch, antitone `c₂`)**:
for Babuška-monotone `(f₁, f₂)` and continuous nonincreasing zero-level curve `c₂`,
`γ₀ ≤ c₂ (uMinus 0)` implies `downParam f₁ f₂ uMinus v γ₀ ≤ c₂ v` for all `v ≤ uMinus 0`. -/
theorem sol_positive_invariance_down {f₁ f₂ : ℝ → ℝ → ℝ} {c₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (hc₂_cont : Continuous c₂) (hc₂_anti : Antitone c₂)
    (hzero₂ : ∀ v : ℝ, f₂ v (c₂ v) = 0)
    (uMinus : ℝ → ℝ) {γ₀ : ℝ} (hinit : γ₀ ≤ c₂ (uMinus 0)) :
    ∀ v : ℝ, v ≤ uMinus 0 → downParam f₁ f₂ uMinus v γ₀ ≤ c₂ v :=
  duhemDownBranch_le_levelCurve_of_antitoneOn hf₁ hf₂ hBab hc₂_cont.continuousOn
    (hc₂_anti.antitoneOn _) (fun w _ ↦ hzero₂ w) hinit

/-- Set-invariance formulation of Lemma IV.1 for `sublevelSet₁ c₁` (``). -/
theorem sublevelSet₁_positive_invariance_up {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (hc₁_cont : Continuous c₁) (hc₁_mono : Monotone c₁)
    (hzero₁ : ∀ v : ℝ, f₁ v (c₁ v) = 0)
    (uPlus : ℝ → ℝ) {γ₀ : ℝ} (hinit : (uPlus 0, γ₀) ∈ sublevelSet₁ c₁) :
    ∀ v : ℝ, uPlus 0 ≤ v → (v, upParam f₁ f₂ uPlus v γ₀) ∈ sublevelSet₁ c₁ :=
  sol_positive_invariance_up hf₁ hf₂ hBab hc₁_cont hc₁_mono hzero₁ uPlus hinit

/-- Set-invariance formulation of Lemma IV.1 for `sublevelSet₂ c₂` (``). -/
theorem sublevelSet₂_positive_invariance_down {f₁ f₂ : ℝ → ℝ → ℝ} {c₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (hc₂_cont : Continuous c₂) (hc₂_anti : Antitone c₂)
    (hzero₂ : ∀ v : ℝ, f₂ v (c₂ v) = 0)
    (uMinus : ℝ → ℝ) {γ₀ : ℝ} (hinit : (uMinus 0, γ₀) ∈ sublevelSet₂ c₂) :
    ∀ v : ℝ, v ≤ uMinus 0 → (v, downParam f₁ f₂ uMinus v γ₀) ∈ sublevelSet₂ c₂ :=
  sol_positive_invariance_down hf₁ hf₂ hBab hc₂_cont hc₂_anti hzero₂ uMinus hinit

private lemma sub_le_mul_of_hasDerivAt_le {f df : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (df x) x) (hbd : ∀ x ∈ Icc a b, df x ≤ L) :
    f b - f a ≤ L * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp only [sub_self, mul_zero, le_rfl]
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f df hlt
      (fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt) fun x hx ↦ hf x ⟨hx.1.le, hx.2.le⟩
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope; nlinarith [hbd ξ ⟨hξ.1.le, hξ.2.le⟩]

private lemma monotoneOn_Ici_of_deriv_nonneg {c dc : ℝ → ℝ} {v₀ : ℝ}
    (hc_deriv : ∀ v : ℝ, v₀ ≤ v → HasDerivAt c (dc v) v)
    (hdc : ∀ v : ℝ, v₀ ≤ v → 0 ≤ dc v) : MonotoneOn c (Ici v₀) := fun _ ha _ _ hab ↦ by
  have h := sub_le_mul_of_hasDerivAt_le hab (fun x hx ↦ (hc_deriv x (ha.trans hx.1)).neg)
    fun x hx ↦ neg_nonpos.mpr (hdc x (ha.trans hx.1))
  simp only [Pi.neg_apply, zero_mul] at h; linarith

private lemma antitoneOn_Iic_of_deriv_nonpos {c dc : ℝ → ℝ} {v₀ : ℝ}
    (hc_deriv : ∀ v : ℝ, v ≤ v₀ → HasDerivAt c (dc v) v)
    (hdc : ∀ v : ℝ, v ≤ v₀ → dc v ≤ 0) : AntitoneOn c (Iic v₀) := fun _ _ _ hb hab ↦ by
  have h := sub_le_mul_of_hasDerivAt_le hab (fun x hx ↦ hc_deriv x (hx.2.trans hb))
    fun x hx ↦ hdc x (hx.2.trans hb)
  linarith

/-- **Lemma IV.1 (``, differentiable `c₁`)**:
if `0 ≤ dc₁ v ≤ L₁` for `v ≥ uPlus 0`, then `upParam f₁ f₂ uPlus v γ₀ ≤ c₁ v` for all
`γ₀ ≤ c₁ (uPlus 0)` and `v ≥ uPlus 0`, without backward one-sided Lipschitz hypotheses. -/
theorem sol_positive_invariance_up_of_deriv {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ dc₁ : ℝ → ℝ} {L₁ : ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (uPlus : ℝ → ℝ)
    (hc₁_deriv : ∀ v : ℝ, uPlus 0 ≤ v → HasDerivAt c₁ (dc₁ v) v)
    (hdc₁ : ∀ v : ℝ, uPlus 0 ≤ v → 0 ≤ dc₁ v ∧ dc₁ v ≤ L₁)
    (hzero₁ : ∀ v : ℝ, uPlus 0 ≤ v → f₁ v (c₁ v) = 0)
    {γ₀ : ℝ} (hinit : γ₀ ≤ c₁ (uPlus 0)) :
    ∀ v : ℝ, uPlus 0 ≤ v → upParam f₁ f₂ uPlus v γ₀ ≤ c₁ v :=
  duhemUpBranch_le_levelCurve_of_monotoneOn hf₁ hf₂ hBab
    (fun w hw ↦ (hc₁_deriv w hw).continuousAt.continuousWithinAt)
    (monotoneOn_Ici_of_deriv_nonneg hc₁_deriv fun w hw ↦ (hdc₁ w hw).1) hzero₁ hinit

/-- **Lemma IV.1 (``, differentiable `c₂`)**:
if `-L₂ ≤ dc₂ v ≤ 0` for `v ≤ uMinus 0`, then `downParam f₁ f₂ uMinus v γ₀ ≤ c₂ v` for all
`γ₀ ≤ c₂ (uMinus 0)` and `v ≤ uMinus 0`, without backward one-sided Lipschitz hypotheses. -/
theorem sol_positive_invariance_down_of_deriv {f₁ f₂ : ℝ → ℝ → ℝ} {c₂ dc₂ : ℝ → ℝ} {L₂ : ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (uMinus : ℝ → ℝ)
    (hc₂_deriv : ∀ v : ℝ, v ≤ uMinus 0 → HasDerivAt c₂ (dc₂ v) v)
    (hdc₂ : ∀ v : ℝ, v ≤ uMinus 0 → -L₂ ≤ dc₂ v ∧ dc₂ v ≤ 0)
    (hzero₂ : ∀ v : ℝ, v ≤ uMinus 0 → f₂ v (c₂ v) = 0)
    {γ₀ : ℝ} (hinit : γ₀ ≤ c₂ (uMinus 0)) :
    ∀ v : ℝ, v ≤ uMinus 0 → downParam f₁ f₂ uMinus v γ₀ ≤ c₂ v :=
  duhemDownBranch_le_levelCurve_of_antitoneOn hf₁ hf₂ hBab
    (fun w hw ↦ (hc₂_deriv w hw).continuousAt.continuousWithinAt)
    (antitoneOn_Iic_of_deriv_nonpos hc₂_deriv fun w hw ↦ (hdc₂ w hw).2) hzero₂ hinit

private lemma sol_positive_invariance_up_opposite_on {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (uPlus : ℝ → ℝ)
    (hc₁_cont : ContinuousOn c₁ (Ici (uPlus 0))) (hc₁_anti : AntitoneOn c₁ (Ici (uPlus 0)))
    (hzero₁ : ∀ v : ℝ, uPlus 0 ≤ v → f₁ v (c₁ v) = 0)
    {γ₀ : ℝ} (hinit : c₁ (uPlus 0) ≤ γ₀) :
    ∀ v : ℝ, uPlus 0 ≤ v → c₁ v ≤ upParam f₁ f₂ uPlus v γ₀ := fun v hv ↦ by
  have hinv : upParam (negConjField f₁) (negConjField f₂) uPlus v (-γ₀) ≤ -c₁ v :=
    duhemUpBranch_le_levelCurve_of_monotoneOn (continuous_negConjField hf₁)
      (continuous_negConjField hf₂) (isBabuskaMonotone_negConjField hBab) hc₁_cont.neg
      (fun _ ha _ hb hab ↦ neg_le_neg (hc₁_anti ha hb hab))
      (fun w hw ↦ by simp only [negConjField_apply, Pi.neg_apply, neg_neg, hzero₁ w hw, neg_zero])
      (neg_le_neg hinit) v hv
  rwa [upParam_negConjField hf₁ hf₂ hBab.isDuhemOneSidedLipschitz continuous_const
    continuous_const uPlus hv γ₀, neg_le_neg_iff] at hinv

private lemma sol_positive_invariance_down_opposite_on {f₁ f₂ : ℝ → ℝ → ℝ} {c₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (uMinus : ℝ → ℝ)
    (hc₂_cont : ContinuousOn c₂ (Iic (uMinus 0))) (hc₂_mono : MonotoneOn c₂ (Iic (uMinus 0)))
    (hzero₂ : ∀ v : ℝ, v ≤ uMinus 0 → f₂ v (c₂ v) = 0)
    {ζ₀ : ℝ} (hinit : c₂ (uMinus 0) ≤ ζ₀) :
    ∀ v : ℝ, v ≤ uMinus 0 → c₂ v ≤ downParam f₁ f₂ uMinus v ζ₀ := fun v hv ↦ by
  have hinv : downParam (negConjField f₁) (negConjField f₂) uMinus v (-ζ₀) ≤ -c₂ v :=
    duhemDownBranch_le_levelCurve_of_antitoneOn (continuous_negConjField hf₁)
      (continuous_negConjField hf₂) (isBabuskaMonotone_negConjField hBab) hc₂_cont.neg
      (fun _ ha _ hb hab ↦ neg_le_neg (hc₂_mono ha hb hab))
      (fun w hw ↦ by simp only [negConjField_apply, Pi.neg_apply, neg_neg, hzero₂ w hw, neg_zero])
      (neg_le_neg hinit) v hv
  rwa [downParam_negConjField hf₁ hf₂ hBab.isDuhemOneSidedLipschitz continuous_const
    continuous_const uMinus hv ζ₀, neg_le_neg_iff] at hinv

/-- Opposite-orientation Lemma IV.1 remark (`main.tex` line 906, ascending branch):
when `c₁` is nonincreasing, `superlevelSet₁ c₁` is positively invariant for `upParam`. -/
theorem sol_positive_invariance_up_opposite {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (hc₁_cont : Continuous c₁) (hc₁_anti : Antitone c₁)
    (hzero₁ : ∀ v : ℝ, f₁ v (c₁ v) = 0)
    (uPlus : ℝ → ℝ) {γ₀ : ℝ} (hinit : c₁ (uPlus 0) ≤ γ₀) :
    ∀ v : ℝ, uPlus 0 ≤ v → c₁ v ≤ upParam f₁ f₂ uPlus v γ₀ :=
  sol_positive_invariance_up_opposite_on hf₁ hf₂ hBab uPlus hc₁_cont.continuousOn
    (hc₁_anti.antitoneOn _) (fun w _ ↦ hzero₁ w) hinit

/-- Opposite-orientation Lemma IV.1 remark (`main.tex` line 906, descending branch):
when `c₂` is nondecreasing, `superlevelSet₂ c₂` is positively invariant for `downParam`. -/
theorem sol_positive_invariance_down_opposite {f₁ f₂ : ℝ → ℝ → ℝ} {c₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (hc₂_cont : Continuous c₂) (hc₂_mono : Monotone c₂)
    (hzero₂ : ∀ v : ℝ, f₂ v (c₂ v) = 0)
    (uMinus : ℝ → ℝ) {ζ₀ : ℝ} (hinit : c₂ (uMinus 0) ≤ ζ₀) :
    ∀ v : ℝ, v ≤ uMinus 0 → c₂ v ≤ downParam f₁ f₂ uMinus v ζ₀ :=
  sol_positive_invariance_down_opposite_on hf₁ hf₂ hBab uMinus hc₂_cont.continuousOn
    (hc₂_mono.monotoneOn _) (fun w _ ↦ hzero₂ w) hinit

/-- Differentiable opposite-orientation Lemma IV.1 remark (`main.tex` line 906, ascending). -/
theorem sol_positive_invariance_up_opposite_of_deriv {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ dc₁ : ℝ → ℝ} {L₁ : ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (uPlus : ℝ → ℝ)
    (hc₁_deriv : ∀ v : ℝ, uPlus 0 ≤ v → HasDerivAt c₁ (dc₁ v) v)
    (hdc₁ : ∀ v : ℝ, uPlus 0 ≤ v → -L₁ ≤ dc₁ v ∧ dc₁ v ≤ 0)
    (hzero₁ : ∀ v : ℝ, uPlus 0 ≤ v → f₁ v (c₁ v) = 0)
    {γ₀ : ℝ} (hinit : c₁ (uPlus 0) ≤ γ₀) :
    ∀ v : ℝ, uPlus 0 ≤ v → c₁ v ≤ upParam f₁ f₂ uPlus v γ₀ :=
  sol_positive_invariance_up_opposite_on hf₁ hf₂ hBab uPlus
    (fun w hw ↦ (hc₁_deriv w hw).continuousAt.continuousWithinAt)
    (fun _ ha _ _ hab ↦ neg_le_neg_iff.mp <| monotoneOn_Ici_of_deriv_nonneg
      (fun w hw ↦ (hc₁_deriv w hw).neg) (fun w hw ↦ neg_nonneg.mpr (hdc₁ w hw).2)
      ha (ha.trans hab) hab)
    hzero₁ hinit

/-- Differentiable opposite-orientation Lemma IV.1 remark (`main.tex` line 906, descending). -/
theorem sol_positive_invariance_down_opposite_of_deriv {f₁ f₂ : ℝ → ℝ → ℝ} {c₂ dc₂ : ℝ → ℝ}
    {L₂ : ℝ} (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (uMinus : ℝ → ℝ)
    (hc₂_deriv : ∀ v : ℝ, v ≤ uMinus 0 → HasDerivAt c₂ (dc₂ v) v)
    (hdc₂ : ∀ v : ℝ, v ≤ uMinus 0 → 0 ≤ dc₂ v ∧ dc₂ v ≤ L₂)
    (hzero₂ : ∀ v : ℝ, v ≤ uMinus 0 → f₂ v (c₂ v) = 0)
    {ζ₀ : ℝ} (hinit : c₂ (uMinus 0) ≤ ζ₀) :
    ∀ v : ℝ, v ≤ uMinus 0 → c₂ v ≤ downParam f₁ f₂ uMinus v ζ₀ :=
  sol_positive_invariance_down_opposite_on hf₁ hf₂ hBab uMinus
    (fun w hw ↦ (hc₂_deriv w hw).continuousAt.continuousWithinAt)
    (fun _ _ _ hb hab ↦ neg_le_neg_iff.mp <| antitoneOn_Iic_of_deriv_nonpos
      (fun w hw ↦ (hc₂_deriv w hw).neg) (fun w hw ↦ neg_nonpos.mpr (hdc₂ w hw).1)
      (hab.trans hb) hb hab)
    hzero₂ hinit

end VerticalConjugacyAndPositiveInvariance

section ReverseLevelSetCrossing

/-- Repaired first-argument strict monotonicity equivalence
(``, ``):
`v ↦ f v γ` is strictly increasing iff `(f v₁ γ - f v₂ γ) * (v₁ - v₂) > 0` for `v₁ ≠ v₂`. -/
theorem strictMono_fst_iff_mul_pos (f : ℝ → ℝ → ℝ) (γ : ℝ) :
    StrictMono (fun v ↦ f v γ) ↔
      ∀ v₁ v₂ : ℝ, v₁ ≠ v₂ → 0 < (f v₁ γ - f v₂ γ) * (v₁ - v₂) := by
  refine ⟨fun hf v₁ v₂ hne ↦ ?_, fun h v₁ v₂ hlt ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hf hlt)) (sub_neg.mpr hlt)
    · exact mul_pos (sub_pos.mpr (hf hgt)) (sub_pos.mpr hgt)
  · have hpos := h v₁ v₂ hlt.ne; nlinarith [sub_neg.mpr hlt]

/-- **Repaired Lemma IV.2 (``, Part 1, ascending branch)**:
if `(f₁, f₂, c₁, c₂)` is an `IsDuhemButterflySystem`, `c₁ v_a < c₂ v_a`, and leftward asymptotic
slope dominance holds, then there exists `v_b < v_a` such that
`globalUpBranch f₁ f₂ v_a (c₁ v_a) v_b = c₂ v_b`. -/
theorem sol_extension_outbounded_up {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    {v_a : ℝ} (h_below : c₁ v_a < c₂ v_a)
    (hdom : Tendsto (fun v : ℝ ↦ (c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s (c₁ v_a))
      atBot atTop) :
    ∃ v_b : ℝ, v_b < v_a ∧ globalUpBranch f₁ f₂ v_a (c₁ v_a) v_b = c₂ v_b :=
  exists_lt_globalUpBranch_eq_levelCurve hSys h_below hdom

/-- **Repaired Lemma IV.2 (``, Part 2, descending branch)**:
with repaired condition `c₂ v_a < c₁ v_a` and rightward asymptotic slope dominance, there exists
`v_b > v_a` such that `globalDownBranch f₁ f₂ v_a (c₂ v_a) v_b = c₁ v_b`. -/
theorem sol_extension_outbounded_down {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    {v_a : ℝ} (h_below : c₂ v_a < c₁ v_a)
    (hdom : Tendsto (fun v : ℝ ↦ (c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s (c₂ v_a))
      atTop atTop) :
    ∃ v_b : ℝ, v_a < v_b ∧ globalDownBranch f₁ f₂ v_a (c₂ v_a) v_b = c₁ v_b :=
  exists_gt_globalDownBranch_eq_levelCurve hSys h_below hdom

/-- Uniform-gap derivative criterion (`main.tex` lines 963–990) for leftward slope dominance. -/
theorem tendsto_left_slope_dominance_of_uniform_gap {f₁ : ℝ → ℝ → ℝ} {c₂ dc₂ : ℝ → ℝ}
    {L₂ v_a γ_a : ℝ} (hc₂_deriv : ∀ v : ℝ, HasDerivAt c₂ (dc₂ v) v)
    (hdc₂ : ∀ v : ℝ, -L₂ ≤ dc₂ v) (hf₁_cont : Continuous (fun s : ℝ ↦ f₁ s γ_a))
    (hgap : ∃ v_L2 ≤ v_a, ∃ δ > 0, ∀ s ≤ v_L2, f₁ s γ_a ≤ -L₂ - δ) :
    Tendsto (fun v : ℝ ↦ (c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s γ_a) atBot atTop := by
  obtain ⟨v_L2, _, δ, hδ, hle_gap⟩ := hgap
  set C₀ := (c₂ v_a - c₂ v_L2) - ∫ s in v_L2..v_a, f₁ s γ_a
  have hlower : ∀ v ≤ v_L2, C₀ + δ * (v_L2 - v) ≤ (c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s γ_a := by
    intro v hv
    have hc₂_diff := sub_le_mul_of_hasDerivAt_le hv (fun x _ ↦ (hc₂_deriv x).neg)
      fun x _ ↦ neg_le.mpr (hdc₂ x)
    simp only [Pi.neg_apply] at hc₂_diff
    have hint_le : ∫ s in v..v_L2, f₁ s γ_a ≤ (-L₂ - δ) * (v_L2 - v) := by
      have hm := intervalIntegral.integral_mono_on hv (hf₁_cont.intervalIntegrable v v_L2)
        (intervalIntegrable_const (μ := volume)) fun s hs ↦ hle_gap s hs.2
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (v_L2 - v)] using hm
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf₁_cont.intervalIntegrable v v_L2) (hf₁_cont.intervalIntegrable v_L2 v_a)).symm
    dsimp only [C₀]; linarith
  rw [tendsto_atBot_atTop]
  refine fun M ↦ ⟨min v_L2 (v_L2 - (M - C₀) / δ), fun v hv ↦ ?_⟩
  have hm := mul_le_mul_of_nonneg_left
    (by linarith [hv.trans (min_le_right v_L2 (v_L2 - (M - C₀) / δ))] :
      (M - C₀) / δ ≤ v_L2 - v) hδ.le
  rw [mul_div_cancel₀ _ hδ.ne'] at hm; linarith [hlower v (hv.trans (min_le_left _ _))]

/-- Uniform-gap derivative criterion (`main.tex` lines 1004–1029) for rightward dominance. -/
theorem tendsto_right_slope_dominance_of_uniform_gap {f₂ : ℝ → ℝ → ℝ} {c₁ dc₁ : ℝ → ℝ}
    {L₁ v_a ζ_a : ℝ} (hc₁_deriv : ∀ v : ℝ, HasDerivAt c₁ (dc₁ v) v)
    (hdc₁ : ∀ v : ℝ, dc₁ v ≤ L₁) (hf₂_cont : Continuous (fun s : ℝ ↦ f₂ s ζ_a))
    (hgap : ∃ v_L1 ≥ v_a, ∃ δ > 0, ∀ s ≥ v_L1, L₁ + δ ≤ f₂ s ζ_a) :
    Tendsto (fun v : ℝ ↦ (c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s ζ_a) atTop atTop := by
  obtain ⟨v_L1, _, δ, hδ, hge_gap⟩ := hgap
  set C₀ := (c₁ v_a - c₁ v_L1) + ∫ s in v_a..v_L1, f₂ s ζ_a
  have hlower : ∀ v ≥ v_L1, C₀ + δ * (v - v_L1) ≤ (c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s ζ_a := by
    intro v hv
    have hc₁_diff := sub_le_mul_of_hasDerivAt_le hv (fun x _ ↦ hc₁_deriv x) fun x _ ↦ hdc₁ x
    have hint_ge : (L₁ + δ) * (v - v_L1) ≤ ∫ s in v_L1..v, f₂ s ζ_a := by
      have hm := intervalIntegral.integral_mono_on hv (intervalIntegrable_const (μ := volume))
        (hf₂_cont.intervalIntegrable v_L1 v) fun s hs ↦ hge_gap s hs.1
      simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (v - v_L1)] using hm
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf₂_cont.intervalIntegrable v_a v_L1) (hf₂_cont.intervalIntegrable v_L1 v)).symm
    dsimp only [C₀]; linarith
  rw [tendsto_atTop_atTop]
  refine fun M ↦ ⟨max v_L1 (v_L1 + (M - C₀) / δ), fun v hv ↦ ?_⟩
  have hm := mul_le_mul_of_nonneg_left
    (by linarith [(le_max_right v_L1 (v_L1 + (M - C₀) / δ)).trans hv] :
      (M - C₀) / δ ≤ v - v_L1) hδ.le
  rw [mul_div_cancel₀ _ hδ.ne'] at hm; linarith [hlower v ((le_max_left _ _).trans hv)]

/-- **Repaired Lemma IV.2 (``, Part 1, deriv criterion)**:
matching `main.tex` lines 963–990 with repaired `StrictMono (fun v ↦ f₁ v γ)`. -/
theorem sol_extension_outbounded_up_of_deriv {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ dc₂ : ℝ → ℝ} {L₂ : ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    (hf₁_v : ∀ γ : ℝ, StrictMono (fun v ↦ f₁ v γ))
    (hc₂_deriv : ∀ v : ℝ, HasDerivAt c₂ (dc₂ v) v)
    (hdc₂ : ∀ v : ℝ, -L₂ ≤ dc₂ v)
    {v_a : ℝ} (h_below : c₁ v_a < c₂ v_a)
    (hvL2 : ∃ v_L2 ≤ v_a, f₁ v_L2 (c₁ v_a) ≤ -L₂) :
    ∃ v_b : ℝ, v_b < v_a ∧ globalUpBranch f₁ f₂ v_a (c₁ v_a) v_b = c₂ v_b := by
  obtain ⟨v_L2, _, hf_le⟩ := hvL2
  have hlt := (hf₁_v (c₁ v_a) (by linarith : v_L2 - 1 < v_L2)).trans_le hf_le
  exact sol_extension_outbounded_up hSys h_below
    (tendsto_left_slope_dominance_of_uniform_gap hc₂_deriv hdc₂
      (hSys.hf₁.comp (continuous_id.prodMk continuous_const))
      ⟨v_L2 - 1, by linarith, -L₂ - f₁ (v_L2 - 1) (c₁ v_a), sub_pos.mpr hlt,
        fun s hs ↦ by linarith [(hf₁_v (c₁ v_a)).monotone hs]⟩)

/-- **Repaired Lemma IV.2 (``, Part 2, deriv criterion)**:
matching `main.tex` lines 1004–1029 with repaired Part 2 condition `c₂ v_a < c₁ v_a`. -/
theorem sol_extension_outbounded_down_of_deriv {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ dc₁ : ℝ → ℝ} {L₁ : ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    (hf₂_v : ∀ γ : ℝ, StrictMono (fun v ↦ f₂ v γ))
    (hc₁_deriv : ∀ v : ℝ, HasDerivAt c₁ (dc₁ v) v)
    (hdc₁ : ∀ v : ℝ, dc₁ v ≤ L₁)
    {v_a : ℝ} (h_below : c₂ v_a < c₁ v_a)
    (hvL1 : ∃ v_L1 ≥ v_a, L₁ ≤ f₂ v_L1 (c₂ v_a)) :
    ∃ v_b : ℝ, v_a < v_b ∧ globalDownBranch f₁ f₂ v_a (c₂ v_a) v_b = c₁ v_b := by
  obtain ⟨v_L1, _, hf_ge⟩ := hvL1
  have hlt := hf_ge.trans_lt (hf₂_v (c₂ v_a) (by linarith : v_L1 < v_L1 + 1))
  exact sol_extension_outbounded_down hSys h_below
    (tendsto_right_slope_dominance_of_uniform_gap hc₁_deriv hdc₁
      (hSys.hf₂.comp (continuous_id.prodMk continuous_const))
      ⟨v_L1 + 1, by linarith, f₂ (v_L1 + 1) (c₂ v_a) - L₁, sub_pos.mpr hlt,
        fun s hs ↦ by linarith [(hf₂_v (c₂ v_a)).monotone hs]⟩)

/-- Opposite-orientation Lemma IV.2 remark (`main.tex` line 1032, ascending branch). -/
theorem sol_extension_outbounded_up_opposite {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem (negConjField f₁) (negConjField f₂) (fun v ↦ -c₁ v)
      (fun v ↦ -c₂ v))
    {v_a : ℝ} (h_above : c₂ v_a < c₁ v_a)
    (hdom : Tendsto (fun v : ℝ ↦ (-c₂ v_a - -c₂ v) -
      ∫ s in v..v_a, negConjField f₁ s (-c₁ v_a)) atBot atTop) :
    ∃ v_b : ℝ, v_b < v_a ∧ globalUpBranch f₁ f₂ v_a (c₁ v_a) v_b = c₂ v_b := by
  obtain ⟨v_b, hlt, heq⟩ := sol_extension_outbounded_up hSys (neg_lt_neg h_above) hdom
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have h1 := globalUpBranch_negConjField hSys.hf₁ hSys.hf₂ hSys.isDuhemOneSidedLipschitz
    continuous_const continuous_const hBack hν₁ hν₂ v_a (-c₁ v_a) v_b
  rw [negConjField_negConjField, negConjField_negConjField, neg_neg] at h1
  exact ⟨v_b, hlt, by linarith⟩

/-- Opposite-orientation Lemma IV.2 remark (`main.tex` line 1032, descending branch). -/
theorem sol_extension_outbounded_down_opposite {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem (negConjField f₁) (negConjField f₂) (fun v ↦ -c₁ v)
      (fun v ↦ -c₂ v))
    {v_a : ℝ} (h_above : c₁ v_a < c₂ v_a)
    (hdom : Tendsto (fun v : ℝ ↦ (-c₁ v_a - -c₁ v) +
      ∫ s in v_a..v, negConjField f₂ s (-c₂ v_a)) atTop atTop) :
    ∃ v_b : ℝ, v_a < v_b ∧ globalDownBranch f₁ f₂ v_a (c₂ v_a) v_b = c₁ v_b := by
  obtain ⟨v_b, hgt, heq⟩ := sol_extension_outbounded_down hSys (neg_lt_neg h_above) hdom
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have h1 := globalDownBranch_negConjField hSys.hf₁ hSys.hf₂ hSys.isDuhemOneSidedLipschitz
    continuous_const continuous_const hBack hν₁ hν₂ v_a (-c₂ v_a) v_b
  rw [negConjField_negConjField, negConjField_negConjField, neg_neg] at h1
  exact ⟨v_b, hgt, by linarith⟩

end ReverseLevelSetCrossing

section ButterflyPeriodicOrbit

/-- **Repaired Proposition IV.3 (``, Part 1: butterfly orbit)**:
for `v_a_plus < v_f`, there exist `v_a_minus > v_f` and `v_min < v_a_plus < v_x < v_a_minus`
with `v_a_minus < v_max` where `γ₁` and `γ₂` intersect 3 times and close `poincareMap`. -/
theorem duhem_butterfly_orbit {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    (hc₁_strict : StrictMono c₁) (hc₂_strict : StrictAnti c₂)
    {v_f : ℝ} (hcross : c₁ v_f = c₂ v_f)
    (hunbdd_c₂ : ∀ M : ℝ, ∃ v : ℝ, c₂ v < M)
    (hdom_left : ∀ v_a γ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s γ_a) atBot atTop)
    (hdom_right : ∀ v_a ζ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s ζ_a) atTop atTop)
    {v_a_plus : ℝ} (ha_plus : v_a_plus < v_f) :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      v_f < v_a_minus ∧
      v_min < v_a_plus ∧ v_a_plus < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let γ₁ := globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus)
      γ₁ v_min = γ₂ v_min ∧ γ₁ v_x = γ₂ v_x ∧ γ₁ v_max = γ₂ v_max ∧
      poincareMap f₁ f₂ v_min v_max (γ₁ v_min) = γ₁ v_min :=
  exists_butterfly_periodicOrbit hSys hc₁_strict hc₂_strict hcross hunbdd_c₂
    hdom_left hdom_right ha_plus

/-- **Repaired Proposition IV.3 (``, Part 1 under repaired Eq. (30))**:
when `f₁(·, γ)` and `f₂(·, γ)` are strictly increasing in the input variable, strict monotonicity
of `c₁`, strict antitonicity of `c₂`, and the forward crossing follow automatically without
requiring `c₂` to be unbounded below. -/
theorem duhem_butterfly_orbit_of_strictMono_fst {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    (hf₁_v : ∀ γ : ℝ, StrictMono (fun v ↦ f₁ v γ))
    (hf₂_v : ∀ γ : ℝ, StrictMono (fun v ↦ f₂ v γ))
    {v_f : ℝ} (hcross : c₁ v_f = c₂ v_f)
    (hdom_left : ∀ v_a γ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s γ_a) atBot atTop)
    (hdom_right : ∀ v_a ζ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s ζ_a) atTop atTop)
    {v_a_plus : ℝ} (ha_plus : v_a_plus < v_f) :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      v_f < v_a_minus ∧
      v_min < v_a_plus ∧ v_a_plus < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let γ₁ := globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus)
      γ₁ v_min = γ₂ v_min ∧ γ₁ v_x = γ₂ v_x ∧ γ₁ v_max = γ₂ v_max ∧
      poincareMap f₁ f₂ v_min v_max (γ₁ v_min) = γ₁ v_min :=
  exists_butterfly_periodicOrbit_of_strictMono_fst hSys hf₁_v hf₂_v hcross
    hdom_left hdom_right ha_plus

/-- Uniform global convergence of every initial state `γ₀ ∈ ℝ`, under every simple `T`-periodic
input oscillating between `v_min` and `v_max`, to the closed butterfly loop `(γ₁, γ₂)`. -/
def AttractsToButterflyOrbit (f₁ f₂ : ℝ → ℝ → ℝ) (v_min v_max : ℝ) (γ₁ γ₂ : ℝ → ℝ) : Prop :=
  ∀ {u : ℝ → ℝ} {T t₁ : ℝ},
    IsSimplePeriodicInput u T t₁ → u 0 = v_min → u t₁ = v_max →
    ∀ γ₀ : ℝ,
      Tendsto (poincareGamma f₁ f₂ v_min v_max γ₀) atTop (𝓝 (γ₁ v_min)) ∧
      Tendsto (poincareZeta f₁ f₂ v_min v_max γ₀) atTop (𝓝 (γ₁ v_max)) ∧
      (∀ t : ℝ, 0 ≤ t → outputMap f₁ f₂ u (t + T) (γ₁ v_min) = outputMap f₁ f₂ u t (γ₁ v_min)) ∧
      (∀ t ∈ Icc 0 t₁, outputMap f₁ f₂ u t (γ₁ v_min) = γ₁ (u t)) ∧
      (∀ t ∈ Icc t₁ T, outputMap f₁ f₂ u t (γ₁ v_min) = γ₂ (u t)) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
        |outputMap f₁ f₂ u (t + (n : ℝ) * T) γ₀ - outputMap f₁ f₂ u t (γ₁ v_min)| ≤ ε

@[simp, grind =] theorem attractsToButterflyOrbit_iff (f₁ f₂ : ℝ → ℝ → ℝ) (v_min v_max : ℝ)
    (γ₁ γ₂ : ℝ → ℝ) :
    AttractsToButterflyOrbit f₁ f₂ v_min v_max γ₁ γ₂ ↔
      ∀ {u : ℝ → ℝ} {T t₁ : ℝ},
        IsSimplePeriodicInput u T t₁ → u 0 = v_min → u t₁ = v_max →
        ∀ γ₀ : ℝ,
          Tendsto (poincareGamma f₁ f₂ v_min v_max γ₀) atTop (𝓝 (γ₁ v_min)) ∧
          Tendsto (poincareZeta f₁ f₂ v_min v_max γ₀) atTop (𝓝 (γ₁ v_max)) ∧
          (∀ t : ℝ, 0 ≤ t →
            outputMap f₁ f₂ u (t + T) (γ₁ v_min) = outputMap f₁ f₂ u t (γ₁ v_min)) ∧
          (∀ t ∈ Icc 0 t₁, outputMap f₁ f₂ u t (γ₁ v_min) = γ₁ (u t)) ∧
          (∀ t ∈ Icc t₁ T, outputMap f₁ f₂ u t (γ₁ v_min) = γ₂ (u t)) ∧
          ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
            |outputMap f₁ f₂ u (t + (n : ℝ) * T) γ₀ - outputMap f₁ f₂ u t (γ₁ v_min)| ≤ ε :=
  Iff.rfl

private lemma attractsToButterflyOrbit_of_orbit {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ α : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂) (hα : IsAnhysteresisFunction f₁ f₂ α)
    {v_a_plus v_a_minus v_min v_max : ℝ} (hv_min_max : v_min < v_max)
    (h_eq_max : globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus) v_max =
      globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus) v_max)
    (hfix_star : poincareMap f₁ f₂ v_min v_max
      (globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus) v_min) =
      globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus) v_min) :
    AttractsToButterflyOrbit f₁ f₂ v_min v_max
      (globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus))
      (globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus)) := by
  intro u T t₁ hu hu0 hut1 γ₀
  set γ₁ := globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)
  set γ₂ := globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus)
  obtain ⟨ν₁, ν₂, hν₁, hν₂, hBack⟩ := hSys.hBack
  have hLip := hSys.isDuhemOneSidedLipschitz
  obtain ⟨γ_lim, htend_γ, htend_ζ, hfix_lim, hper, hunif⟩ :=
    duhem_accommodation hSys.hf₁ hSys.hf₂ hSys.isBabuskaMonotone hα hu γ₀
  rw [hu0, hut1] at htend_γ htend_ζ hfix_lim
  have hγ_eq : γ_lim = γ₁ v_min :=
    duhem_periodicOrbit_unique hSys.hf₁ hSys.hf₂ hSys.hStrict hv_min_max hfix_lim hfix_star
  rw [hγ_eq] at htend_γ htend_ζ hper hunif
  have hup_tr := globalUpBranch_trans hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
    hBack hν₁ hν₂ v_a_plus (c₁ v_a_plus) v_min
  have hup_star : duhemUpBranch f₁ f₂ v_min (γ₁ v_min) v_max = γ₁ v_max := by
    rw [← globalUpBranch_of_le f₁ f₂ (γ₁ v_min) hv_min_max.le]; exact (hup_tr v_max).symm
  rw [hup_star] at htend_ζ
  have hone := duhemOp_onePeriod_of_simplePeriodic hSys.hf₁ hSys.hf₂ hLip
    continuous_const continuous_const hu (γ₁ v_min)
  refine ⟨htend_γ, htend_ζ, hper, fun t ht ↦ ?_, fun t ht ↦ ?_, hunif⟩
  · rw [outputMap_apply, hone.1 t ht, hu0, ← globalUpBranch_of_le f₁ f₂ (γ₁ v_min)
      (hu0 ▸ hu.2.2.2.2.1 (left_mem_Icc.mpr hu.2.1.le) ht ht.1)]
    exact (hup_tr (u t)).symm
  · rw [outputMap_apply, hone.2 t ht, hu0, hut1, hup_star, h_eq_max,
      ← globalDownBranch_of_ge f₁ f₂ (γ₂ v_max)
      (hut1 ▸ hu.2.2.2.2.2.1 (left_mem_Icc.mpr hu.2.2.1.le) ht ht.1)]
    exact (globalDownBranch_trans hSys.hf₁ hSys.hf₂ hLip continuous_const continuous_const
      hBack hν₁ hν₂ v_a_minus (c₂ v_a_minus) v_max (u t)).symm

/-- **Repaired Proposition IV.3 (``, Part 2, `main.tex` lines
1104–1105)**: when an anhysteresis curve `α` exists, every simple periodic input cycling between
`v_min` and `v_max` attracts all `γ₀ ∈ ℝ` to the unique 3-point butterfly periodic orbit. -/
theorem duhem_butterfly_periodic_attractor {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ α : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    (hc₁_strict : StrictMono c₁) (hc₂_strict : StrictAnti c₂)
    {v_f : ℝ} (hcross : c₁ v_f = c₂ v_f)
    (hunbdd_c₂ : ∀ M : ℝ, ∃ v : ℝ, c₂ v < M)
    (hdom_left : ∀ v_a γ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s γ_a) atBot atTop)
    (hdom_right : ∀ v_a ζ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s ζ_a) atTop atTop)
    (hα : IsAnhysteresisFunction f₁ f₂ α)
    {v_a_plus : ℝ} (ha_plus : v_a_plus < v_f) :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      v_f < v_a_minus ∧
      v_min < v_a_plus ∧ v_a_plus < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let γ₁ := globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus)
      γ₁ v_min = γ₂ v_min ∧ γ₁ v_x = γ₂ v_x ∧ γ₁ v_max = γ₂ v_max ∧
      AttractsToButterflyOrbit f₁ f₂ v_min v_max γ₁ γ₂ := by
  obtain ⟨v_a_minus, v_min, v_x, v_max, hfa, hmin_ap, hap_x, hx_am, ham_max,
    h_eq_min, h_eq_x, h_eq_max, hfix_star⟩ :=
    duhem_butterfly_orbit hSys hc₁_strict hc₂_strict hcross hunbdd_c₂ hdom_left hdom_right ha_plus
  exact ⟨v_a_minus, v_min, v_x, v_max, hfa, hmin_ap, hap_x, hx_am, ham_max,
    h_eq_min, h_eq_x, h_eq_max,
    attractsToButterflyOrbit_of_orbit hSys hα
      (hmin_ap.trans (hap_x.trans (hx_am.trans ham_max))) h_eq_max hfix_star⟩

/-- **Repaired Proposition IV.3 (``, Part 2 under repaired Eq. (30))**:
under strict input-monotonicity of `f₁` and `f₂` (without requiring `c₂` to be unbounded below),
every simple periodic input cycling between `v_min` and `v_max` attracts all `γ₀ ∈ ℝ` to the
unique 3-point butterfly periodic orbit. -/
theorem duhem_butterfly_periodic_attractor_of_strictMono_fst {f₁ f₂ : ℝ → ℝ → ℝ} {c₁ c₂ α : ℝ → ℝ}
    (hSys : IsDuhemButterflySystem f₁ f₂ c₁ c₂)
    (hf₁_v : ∀ γ : ℝ, StrictMono (fun v ↦ f₁ v γ))
    (hf₂_v : ∀ γ : ℝ, StrictMono (fun v ↦ f₂ v γ))
    {v_f : ℝ} (hcross : c₁ v_f = c₂ v_f)
    (hdom_left : ∀ v_a γ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₂ v_a - c₂ v) - ∫ s in v..v_a, f₁ s γ_a) atBot atTop)
    (hdom_right : ∀ v_a ζ_a : ℝ,
      Tendsto (fun v : ℝ ↦ (c₁ v_a - c₁ v) + ∫ s in v_a..v, f₂ s ζ_a) atTop atTop)
    (hα : IsAnhysteresisFunction f₁ f₂ α)
    {v_a_plus : ℝ} (ha_plus : v_a_plus < v_f) :
    ∃ v_a_minus v_min v_x v_max : ℝ,
      v_f < v_a_minus ∧
      v_min < v_a_plus ∧ v_a_plus < v_x ∧ v_x < v_a_minus ∧ v_a_minus < v_max ∧
      let γ₁ := globalUpBranch f₁ f₂ v_a_plus (c₁ v_a_plus)
      let γ₂ := globalDownBranch f₁ f₂ v_a_minus (c₂ v_a_minus)
      γ₁ v_min = γ₂ v_min ∧ γ₁ v_x = γ₂ v_x ∧ γ₁ v_max = γ₂ v_max ∧
      AttractsToButterflyOrbit f₁ f₂ v_min v_max γ₁ γ₂ := by
  obtain ⟨v_a_minus, v_min, v_x, v_max, hfa, hmin_ap, hap_x, hx_am, ham_max,
    h_eq_min, h_eq_x, h_eq_max, hfix_star⟩ :=
    duhem_butterfly_orbit_of_strictMono_fst hSys hf₁_v hf₂_v hcross hdom_left hdom_right ha_plus
  exact ⟨v_a_minus, v_min, v_x, v_max, hfa, hmin_ap, hap_x, hx_am, ham_max,
    h_eq_min, h_eq_x, h_eq_max,
    attractsToButterflyOrbit_of_orbit hSys hα
      (hmin_ap.trans (hap_x.trans (hx_am.trans ham_max))) h_eq_max hfix_star⟩

end ButterflyPeriodicOrbit

end Papers.arxiv_2107_10101
