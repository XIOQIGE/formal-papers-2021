module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.ENatENNReal
public import Papers.arxiv_2102_12016.CertifiedComplexity
public import Papers.arxiv_2102_12016.ChernoffConcentration

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Papers.arxiv_2102_12016.SmallEpsAsymptotics

/-!
# High-Probability Iteration Complexity of RSDFO

Formalization of Section 2.3.1 (`` and
``, `dfbgn.tex` lines 784–853) of Cartis and Roberts, *Scalable
Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization* (`arXiv:2102.12016`),
both for certified trajectories (`IsCertifiedRSDFOTrajectory`) and for repaired Algorithm 1
(`IsRSDFOTrajectory`).

## Main declarations

- **Complexity functionals**: `rsdfoSketchGap`, `rsdfoSketchGap_pos`, `minGradNorm`,
  `minGradNorm_nonneg`, `minGradNorm_le_init`, `minGradNorm_le_iff`, `lt_minGradNorm_iff`,
  `measurable_minGradNorm`, `hittingIter`, `hittingIter_le_coe_iff`, `coe_lt_hittingIter_iff`,
  `measurable_hittingIter`.
- **High-probability bounds (``)**:
  `rsdfoSketchGap_chernoff_margin`, `sketch_to_drift_certified`, `rsdfo_sketch_to_drift`,
  `thm_high_prob_complexity_certified`, `thm_high_prob_complexity`.
- **Asymptotic high-probability rates (``)**:
  `gradient_eq_zero_of_eq_flow`, `cor_high_prob_complexity_certified`, `cor_high_prob_complexity`.

## Source correspondence

`dfbgn.tex` (Section 2.3.1, lines 784–853):
`` (``, ``,
``) and `` (``,
``).

## Formalization Notes

1. Propagating the repaired sequential Chernoff threshold `(1 - α) / (1 + α)` from
   `ChernoffConcentration` (``) tightens the sketching condition from
   `δ_S < 1 / (1 + C₄)` to `δ_S < 1 / (1 + 2 C₄)` (`rsdfoSketchGap P δ_S > 0`) and replaces the
   factor `2` in `` by `4`.
2. In the proof of `` (`dfbgn.tex` lines 797–815), applying
   `cert_card_alignedSet_le` directly at deterministic `ε > 0` on `{∀ j ≤ k, ε ≤ ‖∇ f(x_j)‖}`
   avoids evaluating `ψ` at random `ε_k = 0`.
3. In ``, `exists_psiConst_theta` requires `flow < f x₀` while
   `IsSmoothObjective` assumes only `flow ≤ f x`; when `f x₀ = flow`, `gradient f x₀ = 0` so
   `hittingIter = 0` deterministically, avoiding any extra `flow < f x₀` binder.
-/

namespace Papers.arxiv_2102_12016
open MeasureTheory

/-! ### Canonical Complexity Definitions -/

section ComplexityDefs
@[expose] public section

/-- Sketching probability margin `1 - δ_S - 2 C₄ / (1 + 2 C₄)` for repaired RSDFO
high-probability complexity (``). -/
noncomputable def rsdfoSketchGap (P : RSDFOParams) (δ_S : ℝ) : ℝ :=
  1 - δ_S - 2 * C4Const P / (1 + 2 * C4Const P)

theorem rsdfoSketchGap_def (P : RSDFOParams) (δ_S : ℝ) :
    rsdfoSketchGap P δ_S = 1 - δ_S - 2 * C4Const P / (1 + 2 * C4Const P) := rfl

/-- Positivity of `rsdfoSketchGap P δ_S` when `P.IsAdmissible` and `δ_S < 1 / (1 + 2 C₄)`. -/
theorem rsdfoSketchGap_pos {P : RSDFOParams} (hP : P.IsAdmissible) {δ_S : ℝ}
    (hδS : δ_S < 1 / (1 + 2 * C4Const P)) : 0 < rsdfoSketchGap P δ_S := by
  rw [rsdfoSketchGap_def]
  have hden : 0 < 1 + 2 * C4Const P := by linarith [C4Const_pos hP]
  linarith [show 1 / (1 + 2 * C4Const P) + 2 * C4Const P / (1 + 2 * C4Const P) = 1 by
    rw [← add_div, div_self hden.ne']]

/-- Running minimum gradient norm `min_{j ≤ k} ‖∇ f(x_j(ω))‖` up to iteration `k`. -/
noncomputable def minGradNorm {n p : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : Ω → ℕ → RSDFOState n p) (k : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one (fun j ↦ ‖gradient f (traj ω j).x‖)

theorem minGradNorm_def {n p : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : Ω → ℕ → RSDFOState n p) (k : ℕ) (ω : Ω) :
    minGradNorm f traj k ω = (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one
      (fun j ↦ ‖gradient f (traj ω j).x‖) := rfl

theorem minGradNorm_nonneg {n p : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : Ω → ℕ → RSDFOState n p) (k : ℕ) (ω : Ω) :
    0 ≤ minGradNorm f traj k ω := by
  rw [minGradNorm_def]; exact Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _

theorem minGradNorm_le_of_le {n p : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : Ω → ℕ → RSDFOState n p) {j k : ℕ} (hjk : j ≤ k) (ω : Ω) :
    minGradNorm f traj k ω ≤ ‖gradient f (traj ω j).x‖ := by
  rw [minGradNorm_def]
  exact Finset.inf'_le (fun i ↦ ‖gradient f (traj ω i).x‖) (Finset.mem_range.mpr (by omega))

theorem minGradNorm_le_init {n p : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : Ω → ℕ → RSDFOState n p) (k : ℕ) (ω : Ω) :
    minGradNorm f traj k ω ≤ ‖gradient f (traj ω 0).x‖ :=
  minGradNorm_le_of_le f traj (Nat.zero_le k) ω

@[simp, grind =] theorem minGradNorm_le_iff {n p : ℕ} {Ω : Type*}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (traj : Ω → ℕ → RSDFOState n p) (k : ℕ) (ω : Ω) (c : ℝ) :
    minGradNorm f traj k ω ≤ c ↔ ∃ j ≤ k, ‖gradient f (traj ω j).x‖ ≤ c := by
  refine ⟨fun h ↦ ?_, fun ⟨j, hjk, hj⟩ ↦ (minGradNorm_le_of_le f traj hjk ω).trans hj⟩
  rw [minGradNorm_def] at h
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_range_add_one
    (fun i ↦ ‖gradient f (traj ω i).x‖)
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hjeq ▸ h⟩

@[simp, grind =] theorem lt_minGradNorm_iff {n p : ℕ} {Ω : Type*}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (traj : Ω → ℕ → RSDFOState n p) (k : ℕ) (ω : Ω) (c : ℝ) :
    c < minGradNorm f traj k ω ↔ ∀ j ≤ k, c < ‖gradient f (traj ω j).x‖ := by
  rw [← not_le, minGradNorm_le_iff]; push Not; rfl

/-- Measurability of `minGradNorm f traj k` for continuous `∇ f` and measurable iterates. -/
theorem measurable_minGradNorm {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous (gradient f))
    {traj : Ω → ℕ → RSDFOState n p} {k : ℕ} (hx : ∀ j ≤ k, Measurable fun ω ↦ (traj ω j).x) :
    Measurable (minGradNorm f traj k) := by
  induction k with
  | zero =>
    rw [show minGradNorm f traj 0 = fun ω ↦ ‖gradient f (traj ω 0).x‖ by
      ext ω; rw [minGradNorm_def]; simp]
    exact (hf.measurable.comp (hx 0 le_rfl)).norm
  | succ k ih =>
    rw [show minGradNorm f traj (k + 1) =
        fun ω ↦ min (minGradNorm f traj k ω) ‖gradient f (traj ω (k + 1)).x‖ by
      ext ω; refine le_antisymm (le_min (Finset.le_inf' _ _ fun j hj ↦ minGradNorm_le_of_le f traj
          (Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) ω)
          (minGradNorm_le_of_le f traj le_rfl ω)) ?_
      rw [minGradNorm_def]; refine Finset.le_inf' _ _ fun j hj ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
      · exact (min_le_left _ _).trans (minGradNorm_le_of_le f traj (Nat.lt_succ_iff.mp hlt) ω)
      · exact min_le_right _ _]
    exact (ih fun j hj ↦ hx j (Nat.le_succ_of_le hj)).min
      ((hf.measurable.comp (hx (k + 1) le_rfl)).norm)

/-- First-order `ε`-criticality hitting iteration `K_ε(ω) := inf {m : ℕ | ‖∇ f(x_m(ω))‖ ≤ ε}`
valued in `ℕ∞` (``). -/
noncomputable def hittingIter {n p : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : Ω → ℕ → RSDFOState n p) (ε : ℝ) (ω : Ω) : ℕ∞ :=
  sInf {t : ℕ∞ | ∃ m : ℕ, t = m ∧ ‖gradient f (traj ω m).x‖ ≤ ε}

theorem hittingIter_def {n p : ℕ} {Ω : Type*} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (traj : Ω → ℕ → RSDFOState n p) (ε : ℝ) (ω : Ω) :
    hittingIter f traj ε ω = sInf {t : ℕ∞ | ∃ m : ℕ, t = m ∧ ‖gradient f (traj ω m).x‖ ≤ ε} :=
  rfl

@[simp, grind =] theorem hittingIter_le_coe_iff {n p : ℕ} {Ω : Type*}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (traj : Ω → ℕ → RSDFOState n p) (ε : ℝ) (ω : Ω) (k : ℕ) :
    hittingIter f traj ε ω ≤ (k : ℕ∞) ↔ minGradNorm f traj k ω ≤ ε := by
  rw [hittingIter_def, minGradNorm_le_iff]
  refine ⟨fun h ↦ ?_, fun ⟨m, hmk, hm⟩ ↦ ?_⟩
  · by_contra hne; push Not at hne
    have hlb : ((k + 1 : ℕ) : ℕ∞) ≤
        sInf {t : ℕ∞ | ∃ m : ℕ, t = m ∧ ‖gradient f (traj ω m).x‖ ≤ ε} := by
      refine le_sInf ?_; rintro _ ⟨m, rfl, hm⟩
      exact Nat.cast_le.mpr (by by_contra hlt; exact not_lt_of_ge hm (hne m (by omega)))
    exact absurd (Nat.cast_le.mp (hlb.trans h)) (by omega)
  · have hm_mem : (m : ℕ∞) ∈ {t : ℕ∞ | ∃ r : ℕ, t = r ∧ ‖gradient f (traj ω r).x‖ ≤ ε} :=
      ⟨m, rfl, hm⟩
    exact (sInf_le hm_mem).trans (Nat.cast_le.mpr hmk)

@[simp, grind =] theorem coe_lt_hittingIter_iff {n p : ℕ} {Ω : Type*}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (traj : Ω → ℕ → RSDFOState n p) (ε : ℝ) (ω : Ω) (k : ℕ) :
    (k : ℕ∞) < hittingIter f traj ε ω ↔ ε < minGradNorm f traj k ω := by
  rw [← not_le, hittingIter_le_coe_iff, not_le]

/-- Measurability of `hittingIter f traj ε` for continuous `∇ f` and measurable iterates. -/
theorem measurable_hittingIter {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous (gradient f))
    {traj : Ω → ℕ → RSDFOState n p} (hx : ∀ m, Measurable fun ω ↦ (traj ω m).x) (ε : ℝ) :
    Measurable (hittingIter f traj ε) := by
  refine measurable_to_countable' fun y ↦ ?_
  cases y with
  | top =>
    rw [show hittingIter f traj ε ⁻¹' {⊤} = ⋂ k : ℕ, {ω | ε < minGradNorm f traj k ω} by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, ← coe_lt_hittingIter_iff]
      exact ⟨fun h k ↦ h ▸ ENat.natCast_lt_top k, fun h ↦ eq_top_iff.mpr <|
        le_of_forall_lt fun z hz ↦ by
          cases z with | top => exact absurd hz (lt_irrefl _) | coe k => exact h k⟩]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_lt measurable_const (measurable_minGradNorm hf fun j _ ↦ hx j)
  | coe k =>
    cases k with
    | zero =>
      rw [show hittingIter f traj ε ⁻¹' {((0 : ℕ) : ℕ∞)} = {ω | minGradNorm f traj 0 ω ≤ ε} by
        ext ω; rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
          ← hittingIter_le_coe_iff f traj ε ω 0, Nat.cast_zero, nonpos_iff_eq_zero]]
      exact measurableSet_le (measurable_minGradNorm hf fun j _ ↦ hx j) measurable_const
    | succ m =>
      rw [show hittingIter f traj ε ⁻¹' {((m + 1 : ℕ) : ℕ∞)} =
          {ω | minGradNorm f traj (m + 1) ω ≤ ε} ∩ {ω | ε < minGradNorm f traj m ω} by
        ext ω; rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq,
          Set.mem_ofPred_eq, ← hittingIter_le_coe_iff, ← coe_lt_hittingIter_iff]
        refine ⟨fun h ↦ by rw [h]; exact ⟨le_rfl, Nat.cast_lt.mpr (Nat.lt_succ_self m)⟩,
          fun ⟨hle, hgt⟩ ↦ ?_⟩
        cases hX : hittingIter f traj ε ω with
        | top => rw [hX, top_le_iff] at hle; exact absurd hle (ENat.natCast_ne_top _)
        | coe r =>
          rw [hX, Nat.cast_le] at hle; rw [hX, Nat.cast_lt] at hgt
          exact congrArg Nat.cast (by omega : r = m + 1)]
      exact (measurableSet_le (measurable_minGradNorm hf fun j _ ↦ hx j) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_minGradNorm hf fun j _ ↦ hx j))

end
end ComplexityDefs

/-! ### Repaired High-Probability Complexity (``) -/

section HighProbComplexity
public section

/-- Algebraic Chernoff-gap calibration for repaired ``: choosing
`δ := rsdfoSketchGap P δ_S / (2 * (1 - δ_S))` yields `δ ∈ (0, 1)` and strict margin
`rsdfoSketchGap P δ_S / 4 < (1 - α) / (1 + α) - C₄ / (1 + C₄)` for `α = δ + δ_S - δ * δ_S`. -/
theorem rsdfoSketchGap_chernoff_margin {P : RSDFOParams} (hP : P.IsAdmissible) {δ_S : ℝ}
    (hδS₀ : 0 ≤ δ_S) (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) :
    let gap := rsdfoSketchGap P δ_S
    let δ := gap / (2 * (1 - δ_S))
    let α := δ + δ_S - δ * δ_S
    0 < δ ∧ δ < 1 ∧ gap / 4 < (1 - α) / (1 + α) - C4Const P / (1 + C4Const P) := by
  intro gap δ α
  have hC4 := C4Const_pos hP; have hgap := rsdfoSketchGap_pos hP hδS₁
  have hden2 : 0 < 1 + 2 * C4Const P := by linarith
  have hgap_lt : gap < 1 - δ_S := by
    rw [show gap = 1 - δ_S - 2 * C4Const P / (1 + 2 * C4Const P) from rsdfoSketchGap_def P δ_S]
    linarith [div_pos (mul_pos two_pos hC4) hden2]
  have hq : 0 < 1 - δ_S := lt_trans hgap hgap_lt
  have hδ₀ : 0 < δ := div_pos hgap (mul_pos two_pos hq)
  have hδ₁ : δ < 1 := (div_lt_one (mul_pos two_pos hq)).mpr (by linarith)
  have h1mα : 1 - α = 1 - δ_S - gap / 2 := by
    have hmul : δ * (1 - δ_S) = gap / 2 := by dsimp only [δ]; field_simp [hq.ne']
    calc 1 - α = (1 - δ_S) - δ * (1 - δ_S) := by dsimp only [α]; ring
      _ = 1 - δ_S - gap / 2 := by rw [hmul]
  have h1pα_pos : 0 < 1 + α := by linarith
  have h1pα_lt_two : 1 + α < 2 := by linarith
  have h1C4 : 0 < 1 + C4Const P := by linarith
  have hnum : (1 - α) * (1 + C4Const P) - (1 + α) * C4Const P =
      (1 + 2 * C4Const P) * (gap / 2) := by
    have hdiff : 1 - α - 2 * C4Const P / (1 + 2 * C4Const P) = gap / 2 := by
      rw [h1mα, show gap = 1 - δ_S - 2 * C4Const P / (1 + 2 * C4Const P) from
        rsdfoSketchGap_def P δ_S]; ring
    calc (1 - α) * (1 + C4Const P) - (1 + α) * C4Const P
        = (1 - α) * (1 + 2 * C4Const P) - 2 * C4Const P := by ring
      _ = (1 + 2 * C4Const P) * (1 - α - 2 * C4Const P / (1 + 2 * C4Const P)) := by
            field_simp [hden2.ne']
      _ = (1 + 2 * C4Const P) * (gap / 2) := by rw [hdiff]
  refine ⟨hδ₀, hδ₁, ?_⟩
  rw [div_sub_div _ _ h1pα_pos.ne' h1C4.ne', hnum, lt_div_iff₀ (mul_pos h1pα_pos h1C4)]
  nlinarith [mul_lt_mul'' h1pα_lt_two (by linarith : 1 + C4Const P < 1 + 2 * C4Const P)
    h1pα_pos.le h1C4.le]

/-- Bridge from preimage conditional sketching (`ass_sketching`) on an abstract state `SState`
projecting to `RSDFOState n p` to the prefix-atom drift condition of `lem_chernoff_certified`. -/
theorem sketch_to_drift_certified {n p : ℕ} {Ω SState : Type*} [MeasurableSpace Ω]
    {Pμ : Measure Ω} {P : RSDFOParams} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (proj : SState → RSDFOState n p) (certFn : SState → Prop)
    {trajRaw : Ω → ℕ → SState}
    (htraj : ∀ ω, IsCertifiedRSDFOTrajectory P f (fun k ↦ certFn (trajRaw ω k)) x₀
      (fun k ↦ proj (trajRaw ω k))) {δ_S : ℝ}
    (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → SState)),
      let H := (fun ω (i : Fin k) ↦ trajRaw ω i) ⁻¹' S
      H ⊆ {ω | (proj (trajRaw ω k)).checkModel = false} →
        (1 - δ_S) * Pμ.real H ≤
          Pμ.real (H ∩ {ω | IsWellAligned P.αQ f (proj (trajRaw ω k)).Q
            (proj (trajRaw ω k)).x})) :
    ∀ k : ℕ, ∀ c : Fin k → Bool × Bool,
      let atom := resamplePrefixAtom (fun i ω ↦ (proj (trajRaw ω i)).checkModel)
        (fun i ω ↦ IsWellAligned P.αQ f (proj (trajRaw ω i)).Q (proj (trajRaw ω i)).x) k c
      (1 - δ_S) * Pμ.real atom ≤
        Pμ.real (atom ∩ {ω | IsWellAligned P.αQ f (proj (trajRaw ω k)).Q
          (proj (trajRaw ω k)).x}) := by
  intro k c
  let cm := fun i ω ↦ (proj (trajRaw ω i)).checkModel
  let al := fun i ω ↦ IsWellAligned P.αQ f (proj (trajRaw ω i)).Q (proj (trajRaw ω i)).x
  cases k with
  | zero =>
    have hEq : resamplePrefixAtom cm al 0 c = (fun ω (i : Fin 0) ↦ trajRaw ω i) ⁻¹' Set.univ := by
      ext ω; simp [mem_resamplePrefixAtom_iff, cm, (htraj ω).checkModel_zero]
    dsimp only; rw [hEq]; exact hsketch 0 Set.univ fun ω _ ↦ (htraj ω).checkModel_zero
  | succ m =>
    let stepFalse : SState → Prop := fun st ↦ certFn st ∨
      (¬ IsCriticalityCondition P (proj st).mHat (proj st).Δ (certFn st) ∧
        P.βF * (proj st).Δ ≤ ‖(proj st).sHat‖ ∧
        P.η₂ ≤ rsdfoRatio f (proj st).Q (proj st).x (proj st).mHat (proj st).sHat)
    let S : Set (Fin (m + 1) → SState) := {v | (∀ i : Fin (m + 1),
        (!(proj (v i)).checkModel,
          @decide (IsWellAligned P.αQ f (proj (v i)).Q (proj (v i)).x)
            (Classical.propDecidable _)) = c i) ∧ stepFalse (v ⟨m, Nat.lt_succ_self m⟩)}
    have hEq : resamplePrefixAtom cm al (m + 1) c =
        (fun ω (i : Fin (m + 1)) ↦ trajRaw ω i) ⁻¹' S := by
      ext ω; simp only [mem_resamplePrefixAtom_iff, Set.mem_preimage, Set.mem_ofPred_eq, S, cm,
        al, stepFalse]
      exact and_congr Iff.rfl ((htraj ω).checkModel_succ_eq_false_iff m)
    dsimp only; rw [hEq]
    exact hsketch (m + 1) S fun ω hω ↦
      ((mem_resamplePrefixAtom_iff cm al (m + 1) c ω).mp (hEq.symm ▸ hω)).2

/-- Prefix-atom drift specialization for `IsRSDFOTrajectory`. -/
theorem rsdfo_sketch_to_drift {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pμ : Measure Ω}
    {P : RSDFOParams} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {traj : Ω → ℕ → RSDFOState n p} (htraj : ∀ ω, IsRSDFOTrajectory P f x₀ (traj ω)) {δ_S : ℝ}
    (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOState n p)),
      let H := (fun ω (i : Fin k) ↦ traj ω i) ⁻¹' S
      H ⊆ {ω | (traj ω k).checkModel = false} →
        (1 - δ_S) * Pμ.real H ≤
          Pμ.real (H ∩ {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x})) :
    ∀ k : ℕ, ∀ c : Fin k → Bool × Bool,
      let atom := resamplePrefixAtom (fun i ω ↦ (traj ω i).checkModel)
        (fun i ω ↦ IsWellAligned P.αQ f (traj ω i).Q (traj ω i).x) k c
      (1 - δ_S) * Pμ.real atom ≤
        Pμ.real (atom ∩ {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x}) :=
  sketch_to_drift_certified id (fun st ↦ IsQFullyLinear f st.Q st.x st.Δ P.κef P.κeg st.mHat)
    (fun ω ↦ ⟨(htraj ω).1, (htraj ω).2.1, (htraj ω).2.2.1,
      fun k ↦ (isRSDFOStep_iff_isCertifiedRSDFOStep P f _ _).mp ((htraj ω).2.2.2 k)⟩) hsketch

/-- If `f` is differentiable and bounded below by `flow` with `f x₀ = flow`, then `∇ f(x₀) = 0`. -/
theorem gradient_eq_zero_of_eq_flow {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {flow : ℝ} (hlow : ∀ x, flow ≤ f x)
    (hdiff : Differentiable ℝ f) (heq : f x₀ = flow) :
    gradient f x₀ = 0 := by
  have hmin : IsLocalMin f x₀ :=
    (show IsMinOn f Set.univ x₀ from fun x _ ↦ heq ▸ hlow x).isLocalMin Filter.univ_mem
  have hfd : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x₀ :=
    hmin.fderiv_eq_zero ▸ (hdiff x₀).hasFDerivAt
  exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa using hfd)).gradient

section CertifiedResults
variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pμ : Measure Ω} [IsProbabilityMeasure Pμ]
  {P : RSDFOParams} (hP : P.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {flow Lgrad : ℝ} (hf : IsSmoothObjective f x₀ P.Δmax flow Lgrad)
  (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {δ_S : ℝ} (hδS₀ : 0 ≤ δ_S)
  (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) {cert : Ω → ℕ → Prop} {traj : Ω → ℕ → RSDFOState n p}
  (htraj : ∀ ω, IsCertifiedRSDFOTrajectory P f (cert ω) x₀ (traj ω))
  (hsound : ∀ ω k, cert ω k →
    IsQFullyLinear f (traj ω k).Q (traj ω k).x (traj ω k).Δ P.κef P.κeg (traj ω k).mHat)
  (hx_meas : ∀ j, Measurable fun ω ↦ (traj ω j).x)
  (hQ_meas : ∀ j, Measurable fun ω ↦ (traj ω j).Q)
  (hcm_meas : ∀ j, MeasurableSet {ω | (traj ω j).checkModel = false})
  (hdrift : ∀ k : ℕ, ∀ c : Fin k → Bool × Bool,
    let atom := resamplePrefixAtom (fun i ω ↦ (traj ω i).checkModel)
      (fun i ω ↦ IsWellAligned P.αQ f (traj ω i).Q (traj ω i).x) k c
    (1 - δ_S) * Pμ.real atom ≤
      Pμ.real (atom ∩ {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x}))
include hP hf hβ hγ hδS₀ hδS₁ htraj hsound hx_meas hQ_meas hcm_meas hdrift

/-- **Repaired high-probability iteration complexity for certified RSDFO trajectories
(``)**: establishes both the fixed-horizon bound
(``) and the hitting-time bound (``). -/
theorem thm_high_prob_complexity_certified :
    let gap := rsdfoSketchGap P δ_S
    (∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ),
      4 * (psiConst P (f x₀) flow ε + 1) / gap ≤ (k : ℝ) →
      Pμ.real {ω | ∀ j ≤ k, ε ≤ ‖gradient f (traj ω j).x‖} ≤
        Real.exp (-(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) ∧
      1 - Real.exp (-(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) ≤
        Pμ.real {ω | minGradNorm f traj k ω ≤ ε}) ∧
    (∀ (ε : ℝ), 0 < ε →
      let k_ε := ⌈4 * (psiConst P (f x₀) flow ε + 1) / gap⌉₊
      1 - Real.exp (-(psiConst P (f x₀) flow ε + 1) * gap / (4 * (1 - δ_S))) ≤
        Pμ.real {ω | hittingIter f traj ε ω ≤ (k_ε : ℕ∞)}) := by
  intro gap
  have hgap := rsdfoSketchGap_pos hP hδS₁
  have hδS_lt_one : δ_S < 1 := by
    have := C4Const_pos hP; exact hδS₁.trans ((div_lt_one (by linarith)).mpr (by linarith))
  have hq : 0 < 1 - δ_S := sub_pos.mpr hδS_lt_one
  let δ := gap / (2 * (1 - δ_S)); let α := δ + δ_S - δ * δ_S
  obtain ⟨hδ₀, hδ₁, hmargin⟩ := rsdfoSketchGap_chernoff_margin hP hδS₀ hδS₁
  have hal_meas : ∀ j, MeasurableSet {ω | IsWellAligned P.αQ f (traj ω j).Q (traj ω j).x} :=
    fun j ↦ measurableSet_isWellAligned_of_isSmoothObjective hf (hQ_meas j) (hx_meas j)
  have hpart1 : ∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ),
      4 * (psiConst P (f x₀) flow ε + 1) / gap ≤ (k : ℝ) →
      Pμ.real {ω | ∀ j ≤ k, ε ≤ ‖gradient f (traj ω j).x‖} ≤
        Real.exp (-(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) ∧
      1 - Real.exp (-(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) ≤
        Pμ.real {ω | minGradNorm f traj k ω ≤ ε} := by
    intro ε hε k hk
    have hpsi_le : psiConst P (f x₀) flow ε + 1 ≤ (gap / 4) * (k : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hk hgap.le
      rw [div_mul_cancel₀ _ hgap.ne'] at hmul; linarith
    have hsub : {ω | ∀ j ≤ k, ε ≤ ‖gradient f (traj ω j).x‖} ⊆
        {ω | ((alignedSet P f (traj ω) k).card : ℝ) ≤
          ((1 - α) / (1 + α)) * ((k + 1 : ℕ) : ℝ)} := fun ω hω ↦ by
      have hcard := cert_card_alignedSet_le hP hf (htraj ω) hβ hγ hε
        (fun j _ hc ↦ hsound ω j hc) hω
      have hk1 : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      change ((alignedSet P f (traj ω) k).card : ℝ) ≤ _; nlinarith
    have hchern := lem_chernoff_certified (P := P) (Pμ := Pμ) (K := k)
      hδ₀ hδ₁ hδS₀ hδS_lt_one htraj (fun j _ ↦ hcm_meas j) (fun j _ ↦ hal_meas j)
      (fun j _ c ↦ hdrift j c)
    have hexp_le : Real.exp (-δ ^ 2 * (1 - δ_S) * ((k + 1 : ℕ) : ℝ) / 4) ≤
        Real.exp (-(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) := by
      refine Real.exp_le_exp.mpr ?_
      have hcoef : δ ^ 2 * (1 - δ_S) / 4 = gap ^ 2 / (16 * (1 - δ_S)) := by
        dsimp only [δ]; field_simp [hq.ne']; ring
      have hk1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hc_pos : 0 ≤ gap ^ 2 / (16 * (1 - δ_S)) := by positivity
      calc -δ ^ 2 * (1 - δ_S) * ((k + 1 : ℕ) : ℝ) / 4
          = -(gap ^ 2 / (16 * (1 - δ_S))) * ((k + 1 : ℕ) : ℝ) := by rw [← hcoef]; ring
        _ ≤ -(gap ^ 2 / (16 * (1 - δ_S))) * (k : ℝ) := by nlinarith
        _ = -(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S)) := by ring
    have htail := (measureReal_mono hsub).trans (hchern.trans hexp_le)
    refine ⟨htail, ?_⟩
    let S := {ω | minGradNorm f traj k ω ≤ ε}
    have hS_meas : MeasurableSet S := measurableSet_le
      (measurable_minGradNorm hf.continuous_gradient fun j _ ↦ hx_meas j) measurable_const
    have hSc_sub : Sᶜ ⊆ {ω | ∀ j ≤ k, ε ≤ ‖gradient f (traj ω j).x‖} := fun ω hω j hj ↦
      ((lt_minGradNorm_iff f traj k ω ε).mp (not_le.mp hω) j hj).le
    have hSc_le := (measureReal_mono hSc_sub).trans htail
    linarith [probReal_compl_eq_one_sub (μ := Pμ) hS_meas]
  refine ⟨hpart1, fun ε hε ↦ ?_⟩
  intro k_ε; have hk_ε : 4 * (psiConst P (f x₀) flow ε + 1) / gap ≤ (k_ε : ℝ) := Nat.le_ceil _
  rw [show {ω | hittingIter f traj ε ω ≤ (k_ε : ℕ∞)} = {ω | minGradNorm f traj k_ε ω ≤ ε} by
    ext ω; exact hittingIter_le_coe_iff f traj ε ω k_ε]
  refine le_trans ?_ (hpart1 ε hε k_ε hk_ε).2
  have hexp : Real.exp (-(k_ε : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) ≤
      Real.exp (-(psiConst P (f x₀) flow ε + 1) * gap / (4 * (1 - δ_S))) := by
    refine Real.exp_le_exp.mpr ?_
    have hgap' : 0 < gap := hgap
    have hmul := mul_le_mul_of_nonneg_right hk_ε (by positivity : 0 ≤ gap ^ 2 / (16 * (1 - δ_S)))
    rw [show -(k_ε : ℝ) * gap ^ 2 / (16 * (1 - δ_S)) =
          -((k_ε : ℝ) * (gap ^ 2 / (16 * (1 - δ_S)))) by ring,
      show -(psiConst P (f x₀) flow ε + 1) * gap / (4 * (1 - δ_S)) =
          -((4 * (psiConst P (f x₀) flow ε + 1) / gap) * (gap ^ 2 / (16 * (1 - δ_S)))) by
        field_simp [hgap'.ne', hq.ne']; ring]
    exact neg_le_neg hmul
  linarith

/-- **Repaired `` for certified RSDFO trajectories**: establishes
both the `O(k⁻¹/²)` minimum-gradient rate (``) and the `O(ε⁻²)` hitting-time
bound (``) without assuming `flow < f x₀`. -/
theorem cor_high_prob_complexity_certified :
    (∃ (k₀ : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ k ≥ k₀,
        1 - Real.exp (-c * (k : ℝ)) ≤ Pμ.real {ω | minGradNorm f traj k ω ≤ C / √(k : ℝ)}) ∧
    (∃ (ε₀ Ctilde ctilde : ℝ), 0 < ε₀ ∧ 0 < Ctilde ∧ 0 < ctilde ∧
      ∀ ε, 0 < ε → ε < ε₀ →
        1 - Real.exp (-ctilde / ε ^ 2) ≤
          Pμ.real {ω | (hittingIter f traj ε ω).toENNReal ≤ ENNReal.ofReal (Ctilde / ε ^ 2)} ∧
        1 - Real.exp (-ctilde / ε ^ 2) ≤
          Pμ.real {ω | hittingIter f traj ε ω ≤ (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞)}) := by
  have hmain := thm_high_prob_complexity_certified hP hf hβ hγ hδS₀ hδS₁ htraj hsound hx_meas
    hQ_meas hcm_meas hdrift
  let gap := rsdfoSketchGap P δ_S; have hgap : 0 < gap := rsdfoSketchGap_pos hP hδS₁
  have hδS_lt_one : δ_S < 1 := by
    have := C4Const_pos hP; exact hδS₁.trans ((div_lt_one (by linarith)).mpr (by linarith))
  have hq : 0 < 1 - δ_S := sub_pos.mpr hδS_lt_one
  have hC3 : C3Const P < 1 / 2 := C3Const_lt_half hP hγ
  refine ⟨?_, ?_⟩
  · obtain ⟨ε₁, hε₁, α₁, hα₁, α₂, hα₂, hquad⟩ := psiConst_le_quadratic hP hC3 (hf.flow_le x₀)
    let β₁ := α₁ + 1; let β₂ := α₂ + 1
    have hβ₁ : 0 < β₁ := by linarith
    have hβ₂ : 0 < β₂ := by linarith
    let C := √(8 * β₁ / gap); have hC : 0 < C := Real.sqrt_pos.mpr (div_pos (by positivity) hgap)
    have hC_sq : C ^ 2 = 8 * β₁ / gap := Real.sq_sqrt (div_nonneg (by positivity) hgap.le)
    let c := gap ^ 2 / (16 * (1 - δ_S))
    let k₀ : ℕ := max 1 (max ⌈8 * β₂ / gap⌉₊ ⌈(C / ε₁) ^ 2⌉₊)
    refine ⟨k₀, C, c, hC, by positivity, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hk
    have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have hε_pos : 0 < C / √(k : ℝ) := div_pos hC hsqrt_pos
    have hε_le : C / √(k : ℝ) ≤ ε₁ := by
      have hk_eps : (C / ε₁) ^ 2 ≤ (k : ℝ) := (Nat.le_ceil _).trans
        (Nat.cast_le.mpr ((le_trans (le_max_right _ _) (le_max_right _ _)).trans hk))
      exact (div_le_iff₀ hsqrt_pos).mpr (((div_le_iff₀ hε₁).mp
        (Real.sqrt_sq (div_pos hC hε₁).le ▸ Real.sqrt_le_sqrt hk_eps)).trans_eq (mul_comm _ _))
    have hk_thresh : 4 * (psiConst P (f x₀) flow (C / √(k : ℝ)) + 1) / gap ≤ (k : ℝ) := by
      have hpsi := hquad (C / √(k : ℝ)) hε_pos hε_le
      have hterm1 : 4 * (β₁ / (C / √(k : ℝ)) ^ 2) / gap = (k : ℝ) / 2 := by
        rw [div_pow, Real.sq_sqrt hk_pos.le, hC_sq]
        field_simp [hgap.ne', hβ₁.ne', hk_pos.ne']; ring
      have hk_b2 : 4 * β₂ / gap ≤ (k : ℝ) / 2 := by
        have h8 : 8 * β₂ / gap ≤ (k : ℝ) := (Nat.le_ceil _).trans
          (Nat.cast_le.mpr ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hk))
        rw [show 4 * β₂ / gap = (8 * β₂ / gap) / 2 by ring]; linarith
      have hle_b : psiConst P (f x₀) flow (C / √(k : ℝ)) + 1 ≤
          β₁ / (C / √(k : ℝ)) ^ 2 + β₂ := by
        dsimp only [β₁, β₂]; have : 0 ≤ 1 / (C / √(k : ℝ)) ^ 2 := by positivity
        linarith [show (α₁ + 1) / (C / √(k : ℝ)) ^ 2 =
          α₁ / (C / √(k : ℝ)) ^ 2 + 1 / (C / √(k : ℝ)) ^ 2 by ring]
      have hmul := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hle_b (by norm_num : (0 : ℝ) ≤ 4)) hgap.le
      rw [show 4 * (β₁ / (C / √(k : ℝ)) ^ 2 + β₂) / gap =
        4 * (β₁ / (C / √(k : ℝ)) ^ 2) / gap + 4 * β₂ / gap by ring, hterm1] at hmul; linarith
    have hres := (hmain.1 (C / √(k : ℝ)) hε_pos k hk_thresh).2
    rwa [show -(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S)) = -c * (k : ℝ) by dsimp only [c]; ring] at hres
  · rcases eq_or_lt_of_le (hf.flow_le x₀) with heq | hlt
    · refine ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one, fun ε hε _ ↦ ?_⟩
      have hg0 := gradient_eq_zero_of_eq_flow hf.flow_le hf.differentiable heq.symm
      have hhit0 : ∀ ω, hittingIter f traj ε ω = 0 := fun ω ↦ by
        rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, hittingIter_le_coe_iff]
        exact (minGradNorm_le_init f traj 0 ω).trans
          (by rw [(htraj ω).1, hg0, norm_zero]; exact hε.le)
      have hbnd : 1 - Real.exp (-1 / ε ^ 2) ≤ 1 := by linarith [Real.exp_pos (-1 / ε ^ 2)]
      refine ⟨?_, ?_⟩
      · rw [show {ω | (hittingIter f traj ε ω).toENNReal ≤ ENNReal.ofReal (1 / ε ^ 2)} =
            Set.univ by ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, hhit0 ω,
              ENat.toENNReal_zero, zero_le], probReal_univ]; exact hbnd
      · rw [show {ω | hittingIter f traj ε ω ≤ (⌊1 / ε ^ 2⌋₊ : ℕ∞)} = Set.univ by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, hhit0 ω, zero_le], probReal_univ]
        exact hbnd
    · obtain ⟨ε₁, hε₁, α₁, hα₁, α₂, hα₂, htheta⟩ := exists_psiConst_theta hP hC3 hlt
      let ε₀ := min ε₁ 1; let Ctilde := 4 * (α₂ + 1) / gap + 1
      let ctilde := α₁ * gap / (4 * (1 - δ_S))
      refine ⟨ε₀, Ctilde, ctilde, lt_min hε₁ zero_lt_one, by positivity, by positivity,
        fun ε hε hε_lt ↦ ?_⟩
      have hε_le₁ : ε ≤ ε₁ := hε_lt.le.trans (min_le_left _ _)
      have hε_lt_one : ε < 1 := hε_lt.trans_le (min_le_right _ _)
      obtain ⟨hlb, hub⟩ := htheta ε hε hε_le₁
      have h1_lt_inv : 1 < 1 / ε ^ 2 := (one_lt_div (sq_pos_of_pos hε)).mpr (by nlinarith)
      let k_ε := ⌈4 * (psiConst P (f x₀) flow ε + 1) / gap⌉₊
      have hk_ε_real : (k_ε : ℝ) ≤ Ctilde / ε ^ 2 := by
        have hceil : (k_ε : ℝ) ≤ 4 * (psiConst P (f x₀) flow ε + 1) / gap + 1 :=
          (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by norm_num)
            (by linarith [psiConst_pos hP hC3 hlt.le hε])) hgap.le)).le
        have hpsi1 : psiConst P (f x₀) flow ε + 1 ≤ (α₂ + 1) / ε ^ 2 :=
          calc psiConst P (f x₀) flow ε + 1 ≤ α₂ / ε ^ 2 + 1 / ε ^ 2 := by linarith
            _ = (α₂ + 1) / ε ^ 2 := by ring
        have hdiv : 4 * (psiConst P (f x₀) flow ε + 1) / gap ≤ (4 * (α₂ + 1) / gap) / ε ^ 2 :=
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpsi1 (by norm_num : (0 : ℝ) ≤ 4)) hgap.le).trans_eq
            (by ring)
        calc (k_ε : ℝ) ≤ (4 * (α₂ + 1) / gap) / ε ^ 2 + 1 / ε ^ 2 := by linarith
          _ = Ctilde / ε ^ 2 := by dsimp only [Ctilde]; ring
      have hk_ε_floor : k_ε ≤ ⌊Ctilde / ε ^ 2⌋₊ := Nat.le_floor hk_ε_real
      have hprob_kε : 1 - Real.exp (-ctilde / ε ^ 2) ≤
          Pμ.real {ω | hittingIter f traj ε ω ≤ (k_ε : ℕ∞)} := by
        refine le_trans ?_ (hmain.2 ε hε)
        have hexp : Real.exp (-(psiConst P (f x₀) flow ε + 1) * gap / (4 * (1 - δ_S))) ≤
            Real.exp (-ctilde / ε ^ 2) := by
          refine Real.exp_le_exp.mpr ?_
          have hpsi_lb : α₁ / ε ^ 2 ≤ psiConst P (f x₀) flow ε + 1 := by linarith
          have hmul := mul_le_mul_of_nonneg_right hpsi_lb
            (by positivity : 0 ≤ gap / (4 * (1 - δ_S)))
          rw [show -(psiConst P (f x₀) flow ε + 1) * gap / (4 * (1 - δ_S)) =
                -((psiConst P (f x₀) flow ε + 1) * (gap / (4 * (1 - δ_S)))) by ring,
            show -ctilde / ε ^ 2 = -((α₁ / ε ^ 2) * (gap / (4 * (1 - δ_S)))) by
              dsimp only [ctilde]; ring]
          exact neg_le_neg hmul
        linarith
      have hfloor_prob : 1 - Real.exp (-ctilde / ε ^ 2) ≤
          Pμ.real {ω | hittingIter f traj ε ω ≤ (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞)} :=
        hprob_kε.trans (measureReal_mono fun ω (hω : hittingIter f traj ε ω ≤ (k_ε : ℕ∞)) ↦
          show hittingIter f traj ε ω ≤ (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞) from
            hω.trans (Nat.cast_le.mpr hk_ε_floor))
      refine ⟨hfloor_prob.trans (measureReal_mono fun ω
        (hω : hittingIter f traj ε ω ≤ (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞)) ↦ ?_), hfloor_prob⟩
      change (hittingIter f traj ε ω).toENNReal ≤ ENNReal.ofReal (Ctilde / ε ^ 2)
      refine (ENat.toENNReal_le.mpr hω).trans ?_
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
end CertifiedResults

section RSDFOResults
variable {n p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pμ : Measure Ω} [IsProbabilityMeasure Pμ]
  {P : RSDFOParams} (hP : P.IsAdmissible) {f : EuclideanSpace ℝ (Fin n) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)} {flow Lgrad : ℝ} (hf : IsSmoothObjective f x₀ P.Δmax flow Lgrad)
  (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {δ_S : ℝ} (hδS₀ : 0 ≤ δ_S)
  (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) {traj : Ω → ℕ → RSDFOState n p}
  (htraj : ∀ ω, IsRSDFOTrajectory P f x₀ (traj ω))
  (hx_meas : ∀ j, Measurable fun ω ↦ (traj ω j).x)
  (hQ_meas : ∀ j, Measurable fun ω ↦ (traj ω j).Q)
  (hcm_meas : ∀ j, MeasurableSet {ω | (traj ω j).checkModel = false})
  (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOState n p)),
    let H := (fun ω (i : Fin k) ↦ traj ω i) ⁻¹' S
    H ⊆ {ω | (traj ω k).checkModel = false} →
      (1 - δ_S) * Pμ.real H ≤
        Pμ.real (H ∩ {ω | IsWellAligned P.αQ f (traj ω k).Q (traj ω k).x}))
include hP hf hβ hγ hδS₀ hδS₁ htraj hx_meas hQ_meas hcm_meas hsketch

/-- **Repaired `` (`dfbgn.tex` lines 784–833) for RSDFO**. -/
theorem thm_high_prob_complexity :
    let gap := rsdfoSketchGap P δ_S
    (∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ), 4 * (psiConst P (f x₀) flow ε + 1) / gap ≤ (k : ℝ) →
      Pμ.real {ω | ∀ j ≤ k, ε ≤ ‖gradient f (traj ω j).x‖} ≤
        Real.exp (-(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) ∧
      1 - Real.exp (-(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) ≤
        Pμ.real {ω | minGradNorm f traj k ω ≤ ε}) ∧
    (∀ (ε : ℝ), 0 < ε → let k_ε := ⌈4 * (psiConst P (f x₀) flow ε + 1) / gap⌉₊
      1 - Real.exp (-(psiConst P (f x₀) flow ε + 1) * gap / (4 * (1 - δ_S))) ≤
        Pμ.real {ω | hittingIter f traj ε ω ≤ (k_ε : ℕ∞)}) :=
  thm_high_prob_complexity_certified hP hf hβ hγ hδS₀ hδS₁
    (fun ω ↦ ⟨(htraj ω).1, (htraj ω).2.1, (htraj ω).2.2.1,
      fun k ↦ (isRSDFOStep_iff_isCertifiedRSDFOStep P f _ _).mp ((htraj ω).2.2.2 k)⟩)
    (fun _ _ h ↦ h) hx_meas hQ_meas hcm_meas (rsdfo_sketch_to_drift htraj hsketch)

/-- **Repaired `` (`dfbgn.tex` lines 835–853) for RSDFO**. -/
theorem cor_high_prob_complexity :
    (∃ (k₀ : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧ ∀ k ≥ k₀,
        1 - Real.exp (-c * (k : ℝ)) ≤ Pμ.real {ω | minGradNorm f traj k ω ≤ C / √(k : ℝ)}) ∧
    (∃ (ε₀ Ctilde ctilde : ℝ), 0 < ε₀ ∧ 0 < Ctilde ∧ 0 < ctilde ∧
      ∀ ε, 0 < ε → ε < ε₀ →
        1 - Real.exp (-ctilde / ε ^ 2) ≤
          Pμ.real {ω | (hittingIter f traj ε ω).toENNReal ≤ ENNReal.ofReal (Ctilde / ε ^ 2)} ∧
        1 - Real.exp (-ctilde / ε ^ 2) ≤
          Pμ.real {ω | hittingIter f traj ε ω ≤ (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞)}) :=
  cor_high_prob_complexity_certified hP hf hβ hγ hδS₀ hδS₁
    (fun ω ↦ ⟨(htraj ω).1, (htraj ω).2.1, (htraj ω).2.2.1,
      fun k ↦ (isRSDFOStep_iff_isCertifiedRSDFOStep P f _ _).mp ((htraj ω).2.2.2 k)⟩)
    (fun _ _ h ↦ h) hx_meas hQ_meas hcm_meas (rsdfo_sketch_to_drift htraj hsketch)
end RSDFOResults
end
end HighProbComplexity
end Papers.arxiv_2102_12016
