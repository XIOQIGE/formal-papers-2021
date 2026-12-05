module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Nicolas Courty, François
   Septier, Lucas Drumetz, "Subspace Detours Meet Gromov-Wasserstein", arXiv:2110.10932 (v1),
   https://arxiv.org/abs/2110.10932. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_10932.Background
public import Papers.arxiv_2110_10932.HadamardWasserstein
public import Papers.arxiv_2110_10932.KnotheMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Attainment
import TauCeti.Probability.Quantile

/-!
# Counterexample to Degenerated Hadamard–Wasserstein Convergence

This module formalizes the alternate Knothe–Rosenblatt map (`neurips_2021.tex:425-432`) and
the unconditional Case-2 refutation of Theorem 3 (`\label{ThGWKR}`, `neurips_2021.tex:436-438`,
`appendix.tex:319-547`) under standard Lean axioms.

On the compactly supported Lebesgue-absolutely-continuous probability measures `ceMu`
(`Unif([1, 2] × [1, 2])`) and `ceNu` (`Unif(([1, 7/4] × [1, 2]) ∪ ((7/4, 2] × [-2, -1]))`)
in `ℝ^2`, every `T_K` satisfying `IsAlternateKRMap 2 ceMu ceNu T_K` agrees `ceMu`-a.e. with
`ceAltKRMap` (`x ↦ if x 0 ≤ 7/4 then (x 0, x 1) else (x 0, -x 1)`), whose coordinate-1 inner-GW
distortion is `49 / 6`, whereas the competitor `ceCompMap` (`x ↦ if x 0 ≤ 7/4 then
(x 0, x 1) else (x 0, x 1 - 3)`) has zero coordinate-0 distortion and coordinate-1 distortion
`255 / 32 < 49 / 6`. Consequently, any sequence of `HW_t`-optimal couplings `γ t` has
coordinate-1 distortion bounded by `255 / 32` for all `t > 0`, refuting both weak convergence to
`γ_K` and `L^2(ceMu)` convergence of inducing maps `T_t` to `T_K`.

## Main declarations

* `Papers.arxiv_2110_10932.IsAlternateKRMap`
* `Papers.arxiv_2110_10932.boxSetA`, `boxSetB`, `ceMu`, `ceNu`
* `Papers.arxiv_2110_10932.ceAltKRMap`, `isAlternateKRMap_ceAltKRMap`, `ceCompMap`
* `Papers.arxiv_2110_10932.thGWKR_standing_nonvacuous`
* `Papers.arxiv_2110_10932.ceMu_ceNu_refute_thGWKR`, `thGWKR_refuted`

## Source correspondence

* `neurips_2021.tex:425-432`: `padPrefix`, `altKRPrefix`, `altKRCoord`, `IsAlternateKRMap`.
* `neurips_2021.tex:436-438`, `appendix.tex:319-547`:
  `thGWKR_standing_nonvacuous`, `ceMu_ceNu_refute_thGWKR`, `thGWKR_refuted`.

## Formalization Notes

* Theorem 3 (`\label{ThGWKR}`, `neurips_2021.tex:436-438`, `appendix.tex:319-547`) is false as
  stated, as witnessed by `thGWKR_refuted` and `thGWKR_standing_nonvacuous`.
-/

noncomputable section

public section

namespace Papers.arxiv_2110_10932

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped BoundedContinuousFunction ENNReal Topology

private abbrev R1 := EuclideanSpace ℝ (Fin 1)
private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Alternate Knothe–Rosenblatt Map (`neurips_2021.tex:425-432`) -/

/-- Canonical embedding of `(xPref, t) : ℝ^k × ℝ` into `ℝ^d` padded by `0` above coordinate
`k`. -/
def padPrefix {d : ℕ} (k : Fin d) (xPref : EuclideanSpace ℝ (Fin k.1)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j : Fin d ↦
    if h : j.1 < k.1 then xPref ⟨j.1, h⟩ else if j.1 = k.1 then t else 0

lemma padPrefix_def {d : ℕ} (k : Fin d) (xPref : EuclideanSpace ℝ (Fin k.1)) (t : ℝ) :
    padPrefix k xPref t = WithLp.toLp 2 fun j : Fin d ↦
      if h : j.1 < k.1 then xPref ⟨j.1, h⟩ else if j.1 = k.1 then t else 0 := by rfl

@[simp]
lemma padPrefix_apply_lt {d : ℕ} (k : Fin d) (xPref : EuclideanSpace ℝ (Fin k.1)) (t : ℝ)
    {j : Fin d} (hj : j.1 < k.1) : padPrefix k xPref t j = xPref ⟨j.1, hj⟩ := by
  rw [padPrefix_def]; dsimp; rw [dite_eq_left hj]

@[simp]
lemma padPrefix_apply_self {d : ℕ} (k : Fin d) (xPref : EuclideanSpace ℝ (Fin k.1)) (t : ℝ) :
    padPrefix k xPref t k = t := by
  rw [padPrefix_def]; dsimp; rw [dite_eq_right (lt_irrefl _), ite_eq_left rfl]

lemma continuous_padPrefix {d : ℕ} (k : Fin d) :
    Continuous fun p : EuclideanSpace ℝ (Fin k.1) × ℝ ↦ padPrefix k p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
  by_cases hlt : j.1 < k.1
  · have hf : (fun p : EuclideanSpace ℝ (Fin k.1) × ℝ ↦
        if h : j.1 < k.1 then p.1 ⟨j.1, h⟩ else if j.1 = k.1 then p.2 else 0) =
        fun p ↦ p.1 ⟨j.1, hlt⟩ := funext fun p ↦ by dsimp; rw [dite_eq_left hlt]
    rw [hf]; exact (PiLp.continuous_apply 2 (fun _ : Fin k.1 ↦ ℝ) ⟨j.1, hlt⟩).comp continuous_fst
  · by_cases heq : j.1 = k.1
    · have hf : (fun p : EuclideanSpace ℝ (Fin k.1) × ℝ ↦
          if h : j.1 < k.1 then p.1 ⟨j.1, h⟩ else if j.1 = k.1 then p.2 else 0) =
          fun p ↦ p.2 := funext fun p ↦ by dsimp; rw [dite_eq_right hlt, ite_eq_left heq]
      rw [hf]; exact continuous_snd
    · have hf : (fun p : EuclideanSpace ℝ (Fin k.1) × ℝ ↦
          if h : j.1 < k.1 then p.1 ⟨j.1, h⟩ else if j.1 = k.1 then p.2 else 0) =
          fun _ ↦ 0 := funext fun p ↦ by dsimp; rw [dite_eq_right hlt, ite_eq_right heq]
      rw [hf]; exact continuous_const

@[simp]
lemma prefixProj_padPrefix_lt {d : ℕ} (k : Fin d) (xPref : EuclideanSpace ℝ (Fin k.1)) (t : ℝ) :
    prefixProj k.1 k.isLt.le (padPrefix k xPref t) = xPref := by
  ext i; rw [prefixProj_apply]; exact padPrefix_apply_lt k xPref t i.isLt

lemma prefixProj_padPrefix_self {d : ℕ} (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    prefixProj (k.1 + 1) k.isLt (padPrefix k (prefixProj k.1 k.isLt.le x) (x k)) =
      prefixProj (k.1 + 1) k.isLt x := by
  ext i; simp only [prefixProj_apply]
  rcases Nat.lt_succ_iff_lt_or_eq.mp i.isLt with hlt | heq
  · rw [padPrefix_apply_lt k _ _ hlt, prefixProj_apply]; exact congrArg x (Fin.ext rfl)
  · rw [show Fin.castLE k.isLt i = k from Fin.ext heq, padPrefix_apply_self]

/-- Induced `k`-prefix map of a triangular map `T` on `EuclideanSpace ℝ (Fin d)`. -/
def altKRPrefix {d : ℕ} (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (xPref : EuclideanSpace ℝ (Fin k.1)) : EuclideanSpace ℝ (Fin k.1) :=
  prefixProj k.1 k.isLt.le (T (padPrefix k xPref 0))

lemma altKRPrefix_def {d : ℕ} (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (xPref : EuclideanSpace ℝ (Fin k.1)) :
    altKRPrefix T k xPref = prefixProj k.1 k.isLt.le (T (padPrefix k xPref 0)) := by rfl

/-- Induced `k`-th coordinate fiber map `t ↦ T(xPref, t)_k` of a triangular map `T`. -/
def altKRCoord {d : ℕ} (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (xPref : EuclideanSpace ℝ (Fin k.1)) (t : ℝ) : ℝ :=
  T (padPrefix k xPref t) k

lemma altKRCoord_def {d : ℕ} (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (k : Fin d) (xPref : EuclideanSpace ℝ (Fin k.1)) (t : ℝ) :
    altKRCoord T k xPref t = T (padPrefix k xPref t) k := by rfl

lemma measurable_altKRPrefix {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : Measurable T) (k : Fin d) :
    Measurable (altKRPrefix T k) :=
  (prefixProj k.1 k.isLt.le).continuous.measurable.comp
    (hT.comp ((continuous_padPrefix k).measurable.comp (measurable_id.prodMk measurable_const)))

lemma measurable_altKRCoord {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hT : Measurable T) (k : Fin d)
    (xPref : EuclideanSpace ℝ (Fin k.1)) : Measurable (altKRCoord T k xPref) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).measurable.comp hT).comp
    ((continuous_padPrefix k).measurable.comp (measurable_const.prodMk measurable_id))

lemma prefixProj_comp_of_triangular {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (htri : ∀ (k : Fin d) (x x' : EuclideanSpace ℝ (Fin d)),
      prefixProj (k.1 + 1) k.isLt x = prefixProj (k.1 + 1) k.isLt x' → T x k = T x' k)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    prefixProj k.1 k.isLt.le (T x) = altKRPrefix T k (prefixProj k.1 k.isLt.le x) := by
  ext i; simp only [prefixProj_apply, altKRPrefix_def]
  let j : Fin d := Fin.castLE k.isLt.le i
  refine htri j x _ (by
    ext l
    have hlk : (Fin.castLE j.isLt l).1 < k.1 :=
      lt_of_le_of_lt (Nat.lt_succ_iff.mp l.isLt) i.isLt
    simp only [prefixProj_apply]
    rw [padPrefix_apply_lt k _ _ hlk, prefixProj_apply]
    exact congrArg x (Fin.ext rfl))

lemma coord_eq_altKRCoord_of_triangular {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (htri : ∀ (k : Fin d) (x x' : EuclideanSpace ℝ (Fin d)),
      prefixProj (k.1 + 1) k.isLt x = prefixProj (k.1 + 1) k.isLt x' → T x k = T x' k)
    (k : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    T x k = altKRCoord T k (prefixProj k.1 k.isLt.le x) (x k) :=
  htri k x _ (prefixProj_padPrefix_self k x).symm

/-- Predicate specifying an **alternate Knothe–Rosenblatt map** (`neurips_2021.tex:425-432`)
from `μ` to `ν` on `EuclideanSpace ℝ (Fin d)`: a measurable triangular transport map whose
conditional coordinate maps `altKRCoord T k xPref` coincide `ρ`-a.e. with either the increasing or
the decreasing 1D rearrangement and minimize the conditional 1D inner-product GW distortion. -/
def IsAlternateKRMap (d : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  Measurable T ∧ μ.map T = ν ∧
    (∀ (k : Fin d) (x x' : EuclideanSpace ℝ (Fin d)),
      prefixProj (k.1 + 1) k.isLt x = prefixProj (k.1 + 1) k.isLt x' → T x k = T x' k) ∧
    ∃ (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν),
      let _ := hμ
      let _ := hν
      ∀ k : Fin d,
        let μk1 := μ.map (prefixProj (k.1 + 1) k.isLt)
        let νk1 := ν.map (prefixProj (k.1 + 1) k.isLt)
        let μCond := condDistrib lastProj initProj μk1
        let νCond := condDistrib lastProj initProj νk1
        ∀ᵐ xPref ∂(μ.map (prefixProj k.1 k.isLt.le)),
          let ρ := μCond xPref
          let σ := νCond (altKRPrefix T k xPref)
          (altKRCoord T k xPref =ᵐ[ρ] increasingRearrangement ρ σ ∨
            altKRCoord T k xPref =ᵐ[ρ] decreasingRearrangement ρ σ) ∧
          innerGW1DDistortion (ρ.map fun t ↦ (t, altKRCoord T k xPref t)) = innerGW1DInf ρ σ

lemma isAlternateKRMap_def (d : ℕ) (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsAlternateKRMap d μ ν T =
      (Measurable T ∧ μ.map T = ν ∧
        (∀ (k : Fin d) (x x' : EuclideanSpace ℝ (Fin d)),
          prefixProj (k.1 + 1) k.isLt x = prefixProj (k.1 + 1) k.isLt x' → T x k = T x' k) ∧
        ∃ (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν),
          let _ := hμ
          let _ := hν
          ∀ k : Fin d,
            let μk1 := μ.map (prefixProj (k.1 + 1) k.isLt)
            let νk1 := ν.map (prefixProj (k.1 + 1) k.isLt)
            let μCond := condDistrib lastProj initProj μk1
            let νCond := condDistrib lastProj initProj νk1
            ∀ᵐ xPref ∂(μ.map (prefixProj k.1 k.isLt.le)),
              let ρ := μCond xPref
              let σ := νCond (altKRPrefix T k xPref)
              (altKRCoord T k xPref =ᵐ[ρ] increasingRearrangement ρ σ ∨
                altKRCoord T k xPref =ᵐ[ρ] decreasingRearrangement ρ σ) ∧
              innerGW1DDistortion (ρ.map fun t ↦ (t, altKRCoord T k xPref t)) =
                innerGW1DInf ρ σ) := by rfl

/-! ### 2. Counterexample Measures and Maps in `EuclideanSpace ℝ (Fin 2)` -/

private def coord1DEquiv : R1 ≃L[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 fun _ ↦ t
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)

private def coordPairEquiv2D : R2 ≃L[ℝ] ℝ × ℝ where
  toFun x := (x 0, x 1)
  invFun p := WithLp.toLp 2 ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd])

private lemma volume_preserving_coordPairEquiv2D :
    MeasurePreserving coordPairEquiv2D (volume : Measure R2)
      ((volume : Measure ℝ).prod volume) := by
  have h := (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  rwa [Measure.volume_eq_prod] at h

/-- Source square `[1, 2] × [1, 2]` in `EuclideanSpace ℝ (Fin 2)`. -/
def boxSetA : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Icc 1 2 ∧ x 1 ∈ Icc 1 2}

lemma boxSetA_def :
    boxSetA = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 1 2 ∧ x 1 ∈ Icc 1 2} := by rfl

/-- Target split-rectangle set `([1, 7/4] × [1, 2]) ∪ ((7/4, 2] × [-2, -1])`. -/
def boxSetB : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | (y 0 ∈ Icc 1 (7 / 4) ∧ y 1 ∈ Icc 1 2) ∨ (y 0 ∈ Ioc (7 / 4) 2 ∧ y 1 ∈ Icc (-2) (-1))}

lemma boxSetB_def :
    boxSetB = {y : EuclideanSpace ℝ (Fin 2) |
      (y 0 ∈ Icc 1 (7 / 4) ∧ y 1 ∈ Icc 1 2) ∨
      (y 0 ∈ Ioc (7 / 4) 2 ∧ y 1 ∈ Icc (-2) (-1))} := by rfl

/-- Counterexample source measure `Unif([1, 2] × [1, 2])`. -/
def ceMu : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict boxSetA

lemma ceMu_def : ceMu = volume.restrict boxSetA := by rfl

/-- Counterexample target measure `Unif(([1, 7/4] × [1, 2]) ∪ ((7/4, 2] × [-2, -1]))`. -/
def ceNu : Measure (EuclideanSpace ℝ (Fin 2)) := volume.restrict boxSetB

lemma ceNu_def : ceNu = volume.restrict boxSetB := by rfl

/-- Alternate Knothe–Rosenblatt map between `ceMu` and `ceNu`. -/
def ceAltKRMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, if x 0 ≤ 7 / 4 then x 1 else -x 1]

lemma ceAltKRMap_def :
    ceAltKRMap = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![x 0, if x 0 ≤ 7 / 4 then x 1 else -x 1] := by rfl

@[simp]
lemma ceAltKRMap_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : ceAltKRMap x 0 = x 0 := by rfl

@[simp]
lemma ceAltKRMap_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    ceAltKRMap x 1 = if x 0 ≤ 7 / 4 then x 1 else -x 1 := by rfl

/-- Strictly better competitor transport map from `ceMu` to `ceNu`. -/
def ceCompMap (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, if x 0 ≤ 7 / 4 then x 1 else x 1 - 3]

lemma ceCompMap_def :
    ceCompMap = fun x : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![x 0, if x 0 ≤ 7 / 4 then x 1 else x 1 - 3] := by rfl

@[simp]
lemma ceCompMap_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : ceCompMap x 0 = x 0 := by rfl

@[simp]
lemma ceCompMap_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    ceCompMap x 1 = if x 0 ≤ 7 / 4 then x 1 else x 1 - 3 := by rfl

private lemma measurable_ceSplit {g : ℝ → ℝ} (hg : Measurable g) :
    Measurable fun x : R2 ↦ WithLp.toLp 2 ![x 0, if x 0 ≤ 7 / 4 then x 1 else g (x 1)] := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ ?_)
  fin_cases i
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
  · exact Measurable.ite
      (measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurable_const)
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
      (hg.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable)

lemma measurable_ceAltKRMap : Measurable ceAltKRMap := measurable_ceSplit measurable_neg

lemma measurable_ceCompMap : Measurable ceCompMap :=
  measurable_ceSplit (measurable_id.sub measurable_const)

private abbrev ceIntervalQ : Measure ℝ := volume.restrict (Icc 1 2)
private abbrev ceIntervalP1 : Measure ℝ := volume.restrict (Icc 1 (7 / 4))
private abbrev ceIntervalP2 : Measure ℝ := volume.restrict (Ioc (7 / 4) 2)
private abbrev ceIntervalR : Measure ℝ := volume.restrict (Icc (-2) (-1))

private instance isProbabilityMeasure_ceIntervalQ : IsProbabilityMeasure ceIntervalQ :=
  ⟨by dsimp only [ceIntervalQ]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private instance isProbabilityMeasure_ceIntervalR : IsProbabilityMeasure ceIntervalR :=
  ⟨by dsimp only [ceIntervalR]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩

private lemma ceIntervalP1_real_univ : ceIntervalP1.real univ = 3 / 4 := by
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc, ENNReal.toReal_ofReal] <;>
    norm_num

private lemma ceIntervalP2_real_univ : ceIntervalP2.real univ = 1 / 4 := by
  rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal] <;>
    norm_num

private lemma ceIntervalQ_eq_add : ceIntervalQ = ceIntervalP1 + ceIntervalP2 := by
  have hun : Icc (1 : ℝ) (7 / 4) ∪ Ioc (7 / 4) 2 = Icc 1 2 :=
    Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)
  have hdis : Disjoint (Icc (1 : ℝ) (7 / 4)) (Ioc (7 / 4) 2) :=
    disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  dsimp only [ceIntervalQ, ceIntervalP1, ceIntervalP2]
  rw [← hun, Measure.restrict_union hdis measurableSet_Ioc]

private instance isFiniteMeasure_ceIntervalP1 : IsFiniteMeasure ceIntervalP1 :=
  ⟨(by rw [ceIntervalQ_eq_add, add_apply]; exact le_self_add :
    ceIntervalP1 univ ≤ ceIntervalQ univ).trans_lt (measure_lt_top ceIntervalQ univ)⟩

private instance isFiniteMeasure_ceIntervalP2 : IsFiniteMeasure ceIntervalP2 :=
  ⟨(by rw [ceIntervalQ_eq_add, add_apply]; exact le_add_self :
    ceIntervalP2 univ ≤ ceIntervalQ univ).trans_lt (measure_lt_top ceIntervalQ univ)⟩

private lemma boxSetA_eq_preimage :
    boxSetA = coordPairEquiv2D ⁻¹' (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2) := rfl

private lemma boxSetB_eq_preimage :
    boxSetB = coordPairEquiv2D ⁻¹'
      ((Icc (1 : ℝ) (7 / 4) ×ˢ Icc (1 : ℝ) 2) ∪ (Ioc (7 / 4 : ℝ) 2 ×ˢ Icc (-2 : ℝ) (-1))) := rfl

private lemma map_coordPairEquiv2D_ceMu :
    ceMu.map coordPairEquiv2D = ceIntervalQ.prod ceIntervalQ := by
  have hmp := (volume_preserving_coordPairEquiv2D.restrict_preimage_emb
    coordPairEquiv2D.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2)).map_eq
  rw [ceMu_def, boxSetA_eq_preimage, hmp, Measure.prod_restrict]

private lemma map_coordPairEquiv2D_ceNu :
    ceNu.map coordPairEquiv2D =
      ceIntervalP1.prod ceIntervalQ + ceIntervalP2.prod ceIntervalR := by
  have hdis : Disjoint (Icc (1 : ℝ) (7 / 4) ×ˢ Icc (1 : ℝ) 2)
      (Ioc (7 / 4 : ℝ) 2 ×ˢ Icc (-2 : ℝ) (-1)) :=
    disjoint_left.2 fun _ h1 h2 ↦ not_lt_of_ge h1.1.2 h2.1.1
  have hmp := (volume_preserving_coordPairEquiv2D.restrict_preimage_emb
    coordPairEquiv2D.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    ((Icc (1 : ℝ) (7 / 4) ×ˢ Icc (1 : ℝ) 2) ∪
      (Ioc (7 / 4 : ℝ) 2 ×ˢ Icc (-2 : ℝ) (-1)))).map_eq
  rw [ceNu_def, boxSetB_eq_preimage, hmp, Measure.restrict_union hdis
    (measurableSet_Ioc.prod measurableSet_Icc), Measure.prod_restrict, Measure.prod_restrict]

instance isProbabilityMeasure_ceMu : IsProbabilityMeasure ceMu := ⟨by
  have h := congrArg (fun m : Measure (ℝ × ℝ) ↦ m univ) map_coordPairEquiv2D_ceMu
  rwa [Measure.map_apply coordPairEquiv2D.continuous.measurable MeasurableSet.univ, preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, isProbabilityMeasure_ceIntervalQ.measure_univ,
    mul_one] at h⟩

instance isProbabilityMeasure_ceNu : IsProbabilityMeasure ceNu := ⟨by
  have h := congrArg (fun m : Measure (ℝ × ℝ) ↦ m univ) map_coordPairEquiv2D_ceNu
  rwa [Measure.map_apply coordPairEquiv2D.continuous.measurable MeasurableSet.univ, preimage_univ,
    add_apply, ← Set.univ_prod_univ, Measure.prod_prod, Measure.prod_prod,
    isProbabilityMeasure_ceIntervalQ.measure_univ, isProbabilityMeasure_ceIntervalR.measure_univ,
    mul_one, mul_one, ← add_apply, ← ceIntervalQ_eq_add,
    isProbabilityMeasure_ceIntervalQ.measure_univ] at h⟩

lemma ceMu_absolutelyContinuous : ceMu ≪ volume :=
  Measure.absolutelyContinuous_of_le Measure.restrict_le_self

lemma ceNu_absolutelyContinuous : ceNu ≪ volume :=
  Measure.absolutelyContinuous_of_le Measure.restrict_le_self

private lemma measurableSet_boxSetA : MeasurableSet boxSetA := by
  rw [boxSetA_eq_preimage]
  exact (measurableSet_Icc.prod measurableSet_Icc).preimage coordPairEquiv2D.continuous.measurable

private lemma measurableSet_boxSetB : MeasurableSet boxSetB := by
  rw [boxSetB_eq_preimage]
  exact ((measurableSet_Icc.prod measurableSet_Icc).union
    (measurableSet_Ioc.prod measurableSet_Icc)).preimage coordPairEquiv2D.continuous.measurable

lemma ae_mem_boxSetA_ceMu : ∀ᵐ x ∂ceMu, x ∈ boxSetA := by
  rw [ceMu_def, ae_restrict_iff' measurableSet_boxSetA]; exact ae_of_all _ fun _ hx ↦ hx

lemma ae_mem_boxSetB_ceNu : ∀ᵐ y ∂ceNu, y ∈ boxSetB := by
  rw [ceNu_def, ae_restrict_iff' measurableSet_boxSetB]; exact ae_of_all _ fun _ hy ↦ hy

lemma exists_compact_support_ceMu :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ ceMu Kᶜ = 0 := by
  let K : Set R2 := coordPairEquiv2D.symm '' (Icc (1 : ℝ) 2 ×ˢ Icc (1 : ℝ) 2)
  refine ⟨K, (isCompact_Icc.prod isCompact_Icc).image coordPairEquiv2D.symm.continuous, ?_⟩
  have hsub : boxSetA ⊆ K := fun x hx ↦ ⟨(x 0, x 1), hx, coordPairEquiv2D.symm_apply_apply x⟩
  refine measure_mono_null (compl_subset_compl.mpr hsub) ?_
  rw [ceMu_def, Measure.restrict_apply measurableSet_boxSetA.compl, compl_inter_self, measure_empty]

lemma exists_compact_support_ceNu :
    ∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ ceNu Kᶜ = 0 := by
  let K : Set R2 := coordPairEquiv2D.symm '' (Icc (1 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2)
  refine ⟨K, (isCompact_Icc.prod isCompact_Icc).image coordPairEquiv2D.symm.continuous, ?_⟩
  have hsub : boxSetB ⊆ K := fun y hy ↦ by
    refine ⟨(y 0, y 1), ?_, coordPairEquiv2D.symm_apply_apply y⟩
    rcases hy with ⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine measure_mono_null (compl_subset_compl.mpr hsub) ?_
  rw [ceNu_def, Measure.restrict_apply measurableSet_boxSetB.compl, compl_inter_self, measure_empty]

private lemma abs_coord_le_two_of_mem_boxSetA {x : R2} (hx : x ∈ boxSetA) (i : Fin 2) :
    |x i| ≤ 2 := by
  fin_cases i <;> dsimp <;>
    exact abs_le.2 ⟨by linarith [hx.1.1, hx.2.1], by linarith [hx.1.2, hx.2.2]⟩

private lemma abs_coord_le_two_of_mem_boxSetB {y : R2} (hy : y ∈ boxSetB) (i : Fin 2) :
    |y i| ≤ 2 := by
  rcases hy with ⟨⟨_, _⟩, _, _⟩ | ⟨⟨_, _⟩, _, _⟩ <;> fin_cases i <;> dsimp <;>
    exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma norm_sq_le_eight_of_coord_le {v : R2} (hv : ∀ i : Fin 2, |v i| ≤ 2) :
    ‖v‖ ^ 2 ≤ 8 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
  nlinarith [hv 0, hv 1, abs_nonneg (v 0), abs_nonneg (v 1)]

private lemma integrable_norm_pow_four_of_mem {μ : Measure R2} [IsFiniteMeasure μ]
    (h : ∀ᵐ x ∂μ, ∀ i : Fin 2, |x i| ≤ 2) :
    Integrable (fun x : R2 ↦ ‖x‖ ^ 4) μ := by
  refine Integrable.of_bound (continuous_norm.pow 4).aestronglyMeasurable 64 ?_
  filter_upwards [h] with x hx
  have h8 := norm_sq_le_eight_of_coord_le hx
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  nlinarith [sq_nonneg ‖x‖, show ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 by ring]

lemma integrable_norm_pow_four_ceMu :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 4) ceMu :=
  integrable_norm_pow_four_of_mem <| ae_mem_boxSetA_ceMu.mono fun _ hx ↦
    abs_coord_le_two_of_mem_boxSetA hx

lemma integrable_norm_pow_four_ceNu :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 4) ceNu :=
  integrable_norm_pow_four_of_mem <| ae_mem_boxSetB_ceNu.mono fun _ hy ↦
    abs_coord_le_two_of_mem_boxSetB hy

/-! ### 3. Pushforwards, Marginals, Conditionals, and Uniqueness on `(ceMu, ceNu)` -/

private lemma ceIntervalQ_map_neg : ceIntervalQ.map (- ·) = ceIntervalR := by
  have hpre : (- · : ℝ → ℝ) ⁻¹' Icc (-2) (-1) = Icc 1 2 := by
    ext; simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  simpa [ceIntervalQ, ceIntervalR, hpre] using (volume.measurePreserving_neg.restrict_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (Icc (-2 : ℝ) (-1))).map_eq

private lemma ceIntervalQ_map_sub_three : ceIntervalQ.map (· - 3) = ceIntervalR := by
  have hmp0 : MeasurePreserving (fun x : ℝ ↦ x + (-3)) volume volume :=
    ⟨measurable_add_const (-3), map_add_right_eq_self volume (-3)⟩
  have hpre : (fun x : ℝ ↦ x + (-3)) ⁻¹' Icc (-2) (-1) = Icc 1 2 := by
    ext; simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith
  simpa [ceIntervalQ, ceIntervalR, hpre, sub_eq_add_neg] using (hmp0.restrict_preimage_emb
    (MeasurableEquiv.addRight (-3 : ℝ)).measurableEmbedding (Icc (-2 : ℝ) (-1))).map_eq

private lemma ae_mem_of_map_restrict {α β : Type*} [MeasurableSpace α] [MeasureSpace β]
    {γ : Measure α} {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s)
    (hm : γ.map f = volume.restrict s) : ∀ᵐ a ∂γ, f a ∈ s :=
  ae_of_ae_map hf.aemeasurable (by rw [hm, ae_restrict_iff' hs]; exact ae_of_all _ fun _ h ↦ h)

private lemma map_cePair_split_eq_ceNu {g : ℝ → ℝ} (hg : Measurable g)
    (hg_map : ceIntervalQ.map g = ceIntervalR) {T : R2 → R2} (hT : Measurable T)
    (hT_eq : ∀ x, T x = WithLp.toLp 2 ![x 0, if x 0 ≤ 7 / 4 then x 1 else g (x 1)]) :
    ceMu.map T = ceNu := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, if p.1 ≤ 7 / 4 then p.2 else g p.2)
  have hF : Measurable F := measurable_fst.prodMk (Measurable.ite
    (measurableSet_le measurable_fst measurable_const) measurable_snd (hg.comp measurable_snd))
  have hcomm : (coordPairEquiv2D : R2 → ℝ × ℝ) ∘ T = F ∘ coordPairEquiv2D := by
    funext x; dsimp [coordPairEquiv2D, F]; rw [hT_eq]; rfl
  have hmap : (ceMu.map T).map coordPairEquiv2D = ceNu.map coordPairEquiv2D := by
    rw [Measure.map_map coordPairEquiv2D.continuous.measurable hT, hcomm,
      ← Measure.map_map hF coordPairEquiv2D.continuous.measurable, map_coordPairEquiv2D_ceMu]
    nth_rw 1 [ceIntervalQ_eq_add]
    rw [Measure.add_prod, Measure.map_add _ _ hF, map_coordPairEquiv2D_ceNu]
    have hp1 : (ceIntervalP1.prod ceIntervalQ).map F = ceIntervalP1.prod ceIntervalQ := by
      have hae : F =ᵐ[ceIntervalP1.prod ceIntervalQ] id :=
        (ae_mem_of_map_restrict measurable_fst measurableSet_Icc (by
          rw [Measure.map_fst_prod, measure_univ, one_smul])).mono fun _ h ↦
          Prod.ext rfl (ite_eq_left h.2)
      rw [Measure.map_congr hae, Measure.map_id]
    have hp2 : (ceIntervalP2.prod ceIntervalQ).map F = ceIntervalP2.prod ceIntervalR := by
      have hae : F =ᵐ[ceIntervalP2.prod ceIntervalQ] Prod.map id g :=
        (ae_mem_of_map_restrict measurable_fst measurableSet_Ioc (by
          rw [Measure.map_fst_prod, measure_univ, one_smul])).mono fun _ h ↦
          Prod.ext rfl (ite_eq_right (not_le_of_gt h.1))
      rw [Measure.map_congr hae, ← Measure.map_prod_map _ _ measurable_id hg,
        Measure.map_id, hg_map]
    rw [hp1, hp2]
  have hinv := congrArg (Measure.map coordPairEquiv2D.symm) hmap
  have hid : (coordPairEquiv2D.symm : ℝ × ℝ → R2) ∘ coordPairEquiv2D = id :=
    funext coordPairEquiv2D.symm_apply_apply
  rwa [Measure.map_map coordPairEquiv2D.symm.continuous.measurable
      coordPairEquiv2D.continuous.measurable,
    Measure.map_map coordPairEquiv2D.symm.continuous.measurable
      coordPairEquiv2D.continuous.measurable, hid, Measure.map_id, Measure.map_id] at hinv

private lemma map_ceAltKRMap_eq_ceNu : ceMu.map ceAltKRMap = ceNu :=
  map_cePair_split_eq_ceNu measurable_neg ceIntervalQ_map_neg measurable_ceAltKRMap (fun _ ↦ rfl)

private lemma map_ceCompMap_eq_ceNu : ceMu.map ceCompMap = ceNu :=
  map_cePair_split_eq_ceNu (measurable_id.sub measurable_const) ceIntervalQ_map_sub_three
    measurable_ceCompMap (fun _ ↦ rfl)

private lemma ceMu_map_coord0 : ceMu.map (fun x : R2 ↦ x 0) = ceIntervalQ := by
  rw [show (fun x : R2 ↦ x 0) = Prod.fst ∘ coordPairEquiv2D from rfl,
    ← Measure.map_map measurable_fst coordPairEquiv2D.continuous.measurable,
    map_coordPairEquiv2D_ceMu, Measure.map_fst_prod, measure_univ, one_smul]

private lemma ceNu_map_coord0 : ceNu.map (fun y : R2 ↦ y 0) = ceIntervalQ := by
  rw [show (fun y : R2 ↦ y 0) = Prod.fst ∘ coordPairEquiv2D from rfl,
    ← Measure.map_map measurable_fst coordPairEquiv2D.continuous.measurable,
    map_coordPairEquiv2D_ceNu, Measure.map_add _ _ measurable_fst, Measure.map_fst_prod,
    Measure.map_fst_prod, measure_univ, measure_univ, one_smul, one_smul, ← ceIntervalQ_eq_add]

private lemma ceMu_map_coord1 : ceMu.map (fun x : R2 ↦ x 1) = ceIntervalQ := by
  rw [show (fun x : R2 ↦ x 1) = Prod.snd ∘ coordPairEquiv2D from rfl,
    ← Measure.map_map measurable_snd coordPairEquiv2D.continuous.measurable,
    map_coordPairEquiv2D_ceMu, Measure.map_snd_prod, measure_univ, one_smul]

private lemma ceNu_map_coord1_sq_integral :
    ∫ y : R2, y 1 ^ 2 ∂ceNu = ∫ x, x ^ 2 ∂ceIntervalQ := by
  rw [← map_ceAltKRMap_eq_ceNu, integral_map (f := fun y : R2 ↦ y 1 ^ 2)
    measurable_ceAltKRMap.aemeasurable
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2).aestronglyMeasurable]
  simp_rw [ceAltKRMap_apply_one, apply_ite (· ^ 2), neg_sq, ite_self]
  rw [← integral_map (f := fun t : ℝ ↦ t ^ 2)
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.aemeasurable
    (continuous_id.pow 2).aestronglyMeasurable, ceMu_map_coord1]

private lemma map_prefixProj_zero_eq_dirac (μ : Measure R2) [IsProbabilityMeasure μ] :
    μ.map (prefixProj 0 (Nat.zero_le 2)) = Measure.dirac 0 := by
  ext s _
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨u, hu⟩
  · simp
  · have hs : s = univ := Set.eq_univ_iff_forall.mpr fun v ↦ by
      simpa [Subsingleton.elim v u] using hu
    rw [hs, Measure.map_apply (prefixProj 0 (Nat.zero_le 2)).continuous.measurable
      MeasurableSet.univ, preimage_univ, measure_univ, measure_univ]

private lemma condDistrib_prefix1_at_zero (μ : Measure R2) [IsProbabilityMeasure μ] :
    condDistrib lastProj initProj (μ.map (prefixProj 1 (by decide))) 0 = μ.map (fun x ↦ x 0) := by
  let p1 : R2 →L[ℝ] R1 := prefixProj 1 (by decide)
  let κ : Kernel (EuclideanSpace ℝ (Fin 0)) ℝ := Kernel.const _ (μ.map (fun x ↦ x 0))
  have hm1 : (μ.map p1).map initProj = μ.map (prefixProj 0 (Nat.zero_le 2)) := by
    rw [Measure.map_map initProj.continuous.measurable p1.continuous.measurable]
    congr 1; ext x i; exact Fin.elim0 i
  have heq : (μ.map p1).map (fun z ↦ (initProj z, lastProj z)) =
      ((μ.map p1).map initProj) ⊗ₘ κ := by
    have hcomp1 : (fun z : R1 ↦ (initProj z, lastProj z)) ∘ p1 =
        Prod.mk (0 : EuclideanSpace ℝ (Fin 0)) ∘ (fun x : R2 ↦ x 0) :=
      funext fun x ↦ Prod.ext (Subsingleton.elim _ _)
        (by simp only [Function.comp_apply, lastProj_apply, p1, prefixProj_apply]; rfl)
    have hprod_mk : Measurable (Prod.mk (0 : EuclideanSpace ℝ (Fin 0)) : ℝ → _) :=
      measurable_const.prodMk measurable_id
    rw [Measure.map_map (initProj.continuous.prodMk lastProj.continuous).measurable
        p1.continuous.measurable, hcomp1, hm1, map_prefixProj_zero_eq_dirac, Measure.compProd_const,
      Measure.dirac_prod,
      ← Measure.map_map hprod_mk (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable]
  have hcond := (condDistrib_ae_eq_iff_measure_eq_compProd (μ := μ.map p1)
    initProj.continuous.measurable.aemeasurable
    lastProj.continuous.measurable.aemeasurable κ).mpr heq
  rwa [hm1, map_prefixProj_zero_eq_dirac, Filter.EventuallyEq, ae_dirac_eq] at hcond

private lemma prefixProj_one_eq_initProj (h : 1 ≤ 2) :
    (prefixProj 1 h : R2 → R1) = initProj := by
  funext x; ext i; fin_cases i; simp [prefixProj_apply, initProj_apply]

private lemma prefixProj_two_eq_id (h : 2 ≤ 2) : (prefixProj 2 h : R2 → R2) = id := by
  funext x; ext i; simp [prefixProj_apply]

private lemma initProj_eq_coord1D :
    (initProj : R2 → R1) = coord1DEquiv.symm ∘ Prod.fst ∘ coordPairEquiv2D :=
  funext fun _ ↦ by ext i; fin_cases i; simp only [Function.comp_apply, initProj_apply]; rfl

private lemma initProj_lastProj_eq_coordPair :
    (fun x : R2 ↦ (initProj x, lastProj x)) =
      Prod.map coord1DEquiv.symm id ∘ coordPairEquiv2D :=
  funext fun _ ↦ Prod.ext (by
      ext i; fin_cases i; simp only [Function.comp_apply, initProj_apply]; rfl)
    (by simp only [Function.comp_apply, lastProj_apply]; rfl)

private lemma ceMu_map_initProj_eq_coord1D :
    ceMu.map initProj = ceIntervalQ.map coord1DEquiv.symm := by
  rw [initProj_eq_coord1D, ← Measure.map_map coord1DEquiv.symm.continuous.measurable
    (measurable_fst.comp coordPairEquiv2D.continuous.measurable),
    ← Measure.map_map measurable_fst coordPairEquiv2D.continuous.measurable,
    map_coordPairEquiv2D_ceMu, Measure.map_fst_prod, measure_univ, one_smul]

private lemma ceNu_map_initProj_eq : ceNu.map initProj = ceMu.map initProj := by
  have h2 : (initProj : R2 → R1) = coord1DEquiv.symm ∘ (fun y : R2 ↦ y 0) :=
    funext fun _ ↦ by ext i; fin_cases i; simp only [Function.comp_apply, initProj_apply]; rfl
  rw [h2, ← Measure.map_map coord1DEquiv.symm.continuous.measurable
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable,
    ← Measure.map_map coord1DEquiv.symm.continuous.measurable
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable, ceNu_map_coord0, ceMu_map_coord0]

private lemma condDistrib_ceMu_one :
    let _ : IsProbabilityMeasure (ceMu : Measure (EuclideanSpace ℝ (Fin (1 + 1)))) :=
      isProbabilityMeasure_ceMu
    condDistrib lastProj initProj ceMu =ᵐ[ceMu.map initProj]
      Kernel.const R1 ceIntervalQ := by
  let _ : IsProbabilityMeasure (ceMu : Measure (EuclideanSpace ℝ (Fin (1 + 1)))) :=
    isProbabilityMeasure_ceMu
  refine (condDistrib_ae_eq_iff_measure_eq_compProd (μ := ceMu)
    initProj.continuous.measurable.aemeasurable
    lastProj.continuous.measurable.aemeasurable _).mpr ?_
  rw [Measure.compProd_const, ceMu_map_initProj_eq_coord1D, initProj_lastProj_eq_coordPair,
    ← Measure.map_map (coord1DEquiv.symm.continuous.measurable.prodMap measurable_id)
      coordPairEquiv2D.continuous.measurable, map_coordPairEquiv2D_ceMu,
    ← Measure.map_prod_map _ _ coord1DEquiv.symm.continuous.measurable measurable_id,
    Measure.map_id]

private lemma condDistrib_ceNu_one_ae :
    let _ : IsProbabilityMeasure (ceNu : Measure (EuclideanSpace ℝ (Fin (1 + 1)))) :=
      isProbabilityMeasure_ceNu
    ∀ᵐ xPref ∂(ceMu.map initProj),
      condDistrib lastProj initProj ceNu xPref =
        if xPref 0 ≤ 7 / 4 then ceIntervalQ else ceIntervalR := by
  let _ : IsProbabilityMeasure (ceNu : Measure (EuclideanSpace ℝ (Fin (1 + 1)))) :=
    isProbabilityMeasure_ceNu
  let s : Set R1 := {u | u 0 ≤ 7 / 4}
  let hs : MeasurableSet s :=
    measurableSet_le (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurable_const
  let κ := Kernel.piecewise hs (Kernel.const R1 ceIntervalQ) (Kernel.const R1 ceIntervalR)
  have hm1 := coord1DEquiv.symm.continuous.measurable
  have hinit : ceNu.map initProj =
      ceIntervalP1.map coord1DEquiv.symm + ceIntervalP2.map coord1DEquiv.symm := by
    rw [initProj_eq_coord1D, ← Measure.map_map hm1
      (measurable_fst.comp coordPairEquiv2D.continuous.measurable),
      ← Measure.map_map measurable_fst coordPairEquiv2D.continuous.measurable,
      map_coordPairEquiv2D_ceNu, Measure.map_add _ _ measurable_fst,
      Measure.map_fst_prod, Measure.map_fst_prod, measure_univ, measure_univ, one_smul, one_smul,
      Measure.map_add _ _ hm1]
  have hp1_null : (ceIntervalP1.map coord1DEquiv.symm) sᶜ = 0 := by
    rw [Measure.map_apply hm1 hs.compl, Measure.restrict_apply (hs.compl.preimage hm1),
      show coord1DEquiv.symm ⁻¹' sᶜ ∩ Icc 1 (7 / 4) = ∅ from
        eq_empty_iff_forall_notMem.2 fun _ h ↦ h.1 h.2.2, measure_empty]
  have hp2_null : (ceIntervalP2.map coord1DEquiv.symm) s = 0 := by
    rw [Measure.map_apply hm1 hs, Measure.restrict_apply (hs.preimage hm1),
      show coord1DEquiv.symm ⁻¹' s ∩ Ioc (7 / 4) 2 = ∅ from
        eq_empty_iff_forall_notMem.2 fun _ h ↦ not_lt_of_ge h.1 h.2.1, measure_empty]
  have hres1 : (ceNu.map initProj).restrict s = ceIntervalP1.map coord1DEquiv.symm := by
    rw [hinit, Measure.restrict_add, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hp1_null),
      Measure.restrict_eq_zero.mpr hp2_null, add_zero]
  have hres2 : (ceNu.map initProj).restrict sᶜ = ceIntervalP2.map coord1DEquiv.symm := by
    rw [hinit, Measure.restrict_add, Measure.restrict_eq_zero.mpr hp1_null,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (by simpa [compl_compl] using hp2_null)),
      zero_add]
  have hcd := (condDistrib_ae_eq_iff_measure_eq_compProd (μ := ceNu)
    initProj.continuous.measurable.aemeasurable lastProj.continuous.measurable.aemeasurable κ).mpr
    (by
      rw [initProj_lastProj_eq_coordPair,
        ← Measure.map_map (hm1.prodMap measurable_id) coordPairEquiv2D.continuous.measurable,
        map_coordPairEquiv2D_ceNu, Measure.map_add _ _ (hm1.prodMap measurable_id),
        ← Measure.map_prod_map _ _ hm1 measurable_id,
        ← Measure.map_prod_map _ _ hm1 measurable_id]
      simp_rw [Measure.map_id]
      ext S hS
      rw [add_apply, Measure.compProd_apply hS,
        ← lintegral_add_compl (fun a ↦ κ a (Prod.mk a ⁻¹' S)) hs]
      have hL (s' : Set R1) (m1 m2 : Measure ℝ) [IsFiniteMeasure m1] [IsProbabilityMeasure m2]
          (hres : (ceNu.map initProj).restrict s' = m1.map coord1DEquiv.symm)
          (hae : (fun a ↦ κ a (Prod.mk a ⁻¹' S)) =ᵐ[(ceNu.map initProj).restrict s']
            fun a ↦ m2 (Prod.mk a ⁻¹' S)) :
          ∫⁻ a in s', κ a (Prod.mk a ⁻¹' S) ∂(ceNu.map initProj) =
            ((m1.map coord1DEquiv.symm).prod m2) S := by
        rw [lintegral_congr_ae hae, hres, ← Measure.compProd_const, Measure.compProd_apply hS]; rfl
      rw [hL s _ ceIntervalQ hres1 ((ae_restrict_mem hs).mono fun a ha ↦ by
            simp only [κ, Kernel.piecewise_apply, ite_eq_left ha, Kernel.const_apply]),
        hL sᶜ _ ceIntervalR hres2 ((ae_restrict_mem hs.compl).mono fun a ha ↦ by
            simp only [κ, Kernel.piecewise_apply, ite_eq_right (show a ∉ s from ha),
              Kernel.const_apply])])
  rw [ceNu_map_initProj_eq] at hcd
  exact hcd.mono fun x hx ↦ by rw [hx, Kernel.piecewise_apply]; rfl

private lemma integral_sq_ceIntervalQ : ∫ x : ℝ, x ^ 2 ∂ceIntervalQ = 7 / 3 := by
  dsimp only [ceIntervalQ]; rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num), integral_pow]; norm_num

private lemma integral_id_ceIntervalQ : ∫ x : ℝ, x ∂ceIntervalQ = 3 / 2 := by
  dsimp only [ceIntervalQ]; rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num), integral_id]; norm_num

private lemma integral_sq_ceIntervalR : ∫ y : ℝ, y ^ 2 ∂ceIntervalR = 7 / 3 := by
  dsimp only [ceIntervalR]; rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num), integral_pow]; norm_num

private lemma memLp_id_ceIntervalQ : MemLp id 2 ceIntervalQ :=
  MemLp.of_bound aestronglyMeasurable_id 2 <| (ae_restrict_iff' measurableSet_Icc).2 <|
    ae_of_all _ fun _ hx ↦ by
      rw [id_eq, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]; exact hx.2

private lemma memLp_id_ceIntervalR : MemLp id 2 ceIntervalR :=
  MemLp.of_bound aestronglyMeasurable_id 2 <| (ae_restrict_iff' measurableSet_Icc).2 <|
    ae_of_all _ fun _ hy ↦ by
      rw [id_eq, Real.norm_eq_abs, abs_of_nonpos (by linarith [hy.2])]; linarith [hy.1]

private lemma innerGW1D_unique_of_sign {s : ℝ} (hs : s = 1 ∨ s = -1) {ν : Measure ℝ}
    (hν2 : MemLp id 2 ν) (hν_sq : ∫ y, y ^ 2 ∂ν = 7 / 3)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hc : IsCoupling (ceIntervalQ.map fun t ↦ (t, f t)) ceIntervalQ ν)
    (h0 : innerGW1DDistortion (ceIntervalQ.map fun t ↦ (t, f t)) = 0)
    (hsign : ∀ᵐ z : ℝ × ℝ ∂(ceIntervalQ.map fun t ↦ (t, f t)), 0 ≤ s * (z.1 * z.2)) :
    f =ᵐ[ceIntervalQ] fun t ↦ s * t := by
  let γ := ceIntervalQ.map fun t ↦ (t, f t)
  have : IsProbabilityMeasure γ := hc.isProbabilityMeasure
  have hof := innerGW1DDistortion_eq_ofReal_of_memLp hc memLp_id_ceIntervalQ hν2
  rw [h0, eq_comm, ENNReal.ofReal_eq_zero, integral_sq_ceIntervalQ, hν_sq] at hof
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnn : 0 ≤ s * ∫ z : ℝ × ℝ, z.1 * z.2 ∂γ := by
    rw [← integral_const_mul]; exact integral_nonneg_of_ae hsign
  have hge : 7 / 3 ≤ s * ∫ z : ℝ × ℝ, z.1 * z.2 ∂γ := by
    have hsq : (s * ∫ z, z.1 * z.2 ∂γ) ^ 2 = (∫ z, z.1 * z.2 ∂γ) ^ 2 := by
      rw [mul_pow, hs2, one_mul]
    nlinarith
  have hx2 := (memLp_id_ceIntervalQ.comp_measurePreserving hc.measurePreserving_fst).integrable_sq
  have hy2 := (hν2.comp_measurePreserving hc.measurePreserving_snd).integrable_sq
  have hxy := (memLp_id_ceIntervalQ.comp_measurePreserving hc.measurePreserving_fst).integrable_mul
    (hν2.comp_measurePreserving hc.measurePreserving_snd)
  have hdec : ∀ z : ℝ × ℝ, (z.2 - s * z.1) ^ 2 =
      (z.2 ^ 2 - (2 * s) * (z.1 * z.2)) + s ^ 2 * z.1 ^ 2 := fun z ↦ by ring
  have hint : Integrable (fun z : ℝ × ℝ ↦ (z.2 - s * z.1) ^ 2) γ := by
    simp_rw [hdec]; exact (hy2.sub (hxy.const_mul (2 * s))).add (hx2.const_mul (s ^ 2))
  have hfst2 : ∫ z : ℝ × ℝ, z.1 ^ 2 ∂γ = 7 / 3 := by
    change ∫ z : ℝ × ℝ, (fun t : ℝ ↦ t ^ 2) z.1 ∂(ceIntervalQ.map fun t ↦ (t, f t)) = _
    rw [hc.integral_comp_fst (continuous_pow 2).measurable.aestronglyMeasurable,
      integral_sq_ceIntervalQ]
  have hsnd2 : ∫ z : ℝ × ℝ, z.2 ^ 2 ∂γ = 7 / 3 := by
    change ∫ z : ℝ × ℝ, (fun t : ℝ ↦ t ^ 2) z.2 ∂(ceIntervalQ.map fun t ↦ (t, f t)) = _
    rw [hc.integral_comp_snd (continuous_pow 2).measurable.aestronglyMeasurable, hν_sq]
  have hzero : ∫ z : ℝ × ℝ, (z.2 - s * z.1) ^ 2 ∂γ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    simp_rw [hdec]
    rw [integral_add (f := fun z : ℝ × ℝ ↦ z.2 ^ 2 - (2 * s) * (z.1 * z.2))
        (g := fun z : ℝ × ℝ ↦ s ^ 2 * z.1 ^ 2) (hy2.sub (hxy.const_mul (2 * s)))
        (hx2.const_mul (s ^ 2)),
      integral_sub (f := fun z : ℝ × ℝ ↦ z.2 ^ 2) (g := fun z : ℝ × ℝ ↦ (2 * s) * (z.1 * z.2))
        hy2 (hxy.const_mul (2 * s)),
      integral_const_mul, integral_const_mul, hfst2, hsnd2, hs2, one_mul]
    linarith
  exact ae_of_ae_map (measurable_id.prodMk hf).aemeasurable <|
    ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint).mp hzero).mono
      fun _ hz ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

private lemma innerGW1D_unique_pos {f : ℝ → ℝ} (hf : Measurable f)
    (hc : IsCoupling (ceIntervalQ.map fun t ↦ (t, f t)) ceIntervalQ ceIntervalQ)
    (h0 : innerGW1DDistortion (ceIntervalQ.map fun t ↦ (t, f t)) = 0) :
    f =ᵐ[ceIntervalQ] id := by
  have h1 := ae_mem_of_map_restrict measurable_fst measurableSet_Icc hc.measurePreserving_fst.map_eq
  have h2 := ae_mem_of_map_restrict measurable_snd measurableSet_Icc hc.measurePreserving_snd.map_eq
  exact (innerGW1D_unique_of_sign (Or.inl rfl) memLp_id_ceIntervalQ integral_sq_ceIntervalQ
    hf hc h0 (by filter_upwards [h1, h2] with z a b; simp only [one_mul]; nlinarith [a.1, b.1])
    ).mono fun _ h ↦ by simpa [one_mul] using h

private lemma innerGW1D_unique_neg {f : ℝ → ℝ} (hf : Measurable f)
    (hc : IsCoupling (ceIntervalQ.map fun t ↦ (t, f t)) ceIntervalQ ceIntervalR)
    (h0 : innerGW1DDistortion (ceIntervalQ.map fun t ↦ (t, f t)) = 0) :
    f =ᵐ[ceIntervalQ] (- ·) := by
  have h1 := ae_mem_of_map_restrict measurable_fst measurableSet_Icc hc.measurePreserving_fst.map_eq
  have h2 := ae_mem_of_map_restrict measurable_snd measurableSet_Icc hc.measurePreserving_snd.map_eq
  exact (innerGW1D_unique_of_sign (Or.inr rfl) memLp_id_ceIntervalR integral_sq_ceIntervalR
    hf hc h0 (by filter_upwards [h1, h2] with z a b; nlinarith [a.1, b.2])
    ).mono fun _ h ↦ by simpa [neg_one_mul] using h

private lemma innerGW1D_diag_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    innerGW1DDistortion (μ.map fun t ↦ (t, t)) = 0 := by
  rw [innerGW1DDistortion_eq_lintegral, Measure.map_prod_map μ μ (by fun_prop) (by fun_prop),
    lintegral_map (by fun_prop) (by fun_prop)]; simp

private lemma innerGW1D_antidiag_eq_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    innerGW1DDistortion (μ.map fun t ↦ (t, -t)) = 0 := by
  rw [innerGW1DDistortion_eq_lintegral, Measure.map_prod_map μ μ (by fun_prop) (by fun_prop),
    lintegral_map (by fun_prop) (by fun_prop)]; simp [neg_mul, mul_neg]

private lemma innerGW1DInf_diag_eq_zero : innerGW1DInf ceIntervalQ ceIntervalQ = 0 := by
  rw [innerGW1DInf_def]
  exact le_antisymm ((iInf₂_le (ceIntervalQ.map fun t : ℝ ↦ (t, t))
    (isCoupling_map_prodMk_of_aemeasurable (μ := ceIntervalQ) (f := id) (g := id)
      measurable_id.aemeasurable measurable_id.aemeasurable Measure.map_id Measure.map_id)).trans_eq
    (innerGW1D_diag_eq_zero ceIntervalQ)) bot_le

private lemma innerGW1DInf_antidiag_eq_zero : innerGW1DInf ceIntervalQ ceIntervalR = 0 := by
  rw [innerGW1DInf_def]
  exact le_antisymm ((iInf₂_le (ceIntervalQ.map fun t : ℝ ↦ (t, -t))
    (isCoupling_map_prodMk_of_aemeasurable (μ := ceIntervalQ) (f := id) (g := (- ·))
      measurable_id.aemeasurable measurable_neg.aemeasurable Measure.map_id
      ceIntervalQ_map_neg)).trans_eq (innerGW1D_antidiag_eq_zero ceIntervalQ)) bot_le

private lemma decreasingRearrangement_ceIntervalQ_R :
    (- · : ℝ → ℝ) =ᵐ[ceIntervalQ] decreasingRearrangement ceIntervalQ ceIntervalR := by
  have hcdf : ∀ z : ℝ, cdf (ceIntervalQ.map (- ·)) z = antiCdf ceIntervalQ z := fun z ↦ by
    have : IsProbabilityMeasure (ceIntervalQ.map (- ·)) :=
      ⟨by rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hdiff : Ici (-z) \ {-z} = Ioi (-z) := by
      ext x; exact ⟨fun ⟨a, b⟩ ↦ lt_of_le_of_ne a (Ne.symm b), fun h ↦ ⟨h.le, fun e ↦ h.ne e.symm⟩⟩
    have hsing : ceIntervalQ {-z} = 0 :=
      Measure.absolutelyContinuous_of_le Measure.restrict_le_self (measure_singleton _)
    rw [cdf_eq_real, Measure.real, Measure.map_apply measurable_neg measurableSet_Iic,
      show (- · : ℝ → ℝ) ⁻¹' Iic z = Ici (-z) from by ext x; simp,
      ← measure_sdiff_null hsing, hdiff, antiCdf_apply, Measure.real]
  have hq : ∀ᵐ x ∂ceIntervalQ,
      (ceIntervalQ.map (- ·)).quantile (cdf (ceIntervalQ.map (- ·)) (-x)) = -x :=
    ae_of_ae_map measurable_neg.aemeasurable (Measure.quantile_cdf_ae _)
  exact hq.mono fun x hx ↦ by
    rw [decreasingRearrangement_apply, ← hcdf (-x), ← ceIntervalQ_map_neg, hx]

private lemma ceIntervalQ_map_eq_of_rearrangement {σ : Measure ℝ} [IsProbabilityMeasure σ]
    {f : ℝ → ℝ}
    (hf : f =ᵐ[ceIntervalQ] increasingRearrangement ceIntervalQ σ ∨
      f =ᵐ[ceIntervalQ] decreasingRearrangement ceIntervalQ σ) :
    ceIntervalQ.map f = σ := by
  have hnoatom : NullSingletonClass ceIntervalQ :=
    ⟨fun x ↦ Measure.absolutelyContinuous_of_le Measure.restrict_le_self (measure_singleton x)⟩
  rcases hf with hinc | hdec
  · have hm : Measurable (increasingRearrangement ceIntervalQ σ) := by
      rw [show increasingRearrangement ceIntervalQ σ = fun x ↦ σ.quantile (cdf ceIntervalQ x) from
        funext (increasingRearrangement_apply ceIntervalQ σ)]
      exact (Measure.measurable_quantile σ).comp (monotone_cdf ceIntervalQ).measurable
    have hpair : Measurable fun x ↦ (x, increasingRearrangement ceIntervalQ σ x) :=
      measurable_id.prodMk hm
    rw [Measure.map_congr hinc, show ceIntervalQ.map (increasingRearrangement ceIntervalQ σ) =
        (increasingPlan ceIntervalQ σ).map Prod.snd from by
      rw [increasingPlan_def, Measure.map_map measurable_snd hpair]; rfl,
      (isCoupling_increasingPlan ceIntervalQ σ).measurePreserving_snd.map_eq]
  · have hanti : Measurable (antiCdf ceIntervalQ) := by
      have hm : Monotone fun x : ℝ ↦ ceIntervalQ (Ioi (-x)) :=
        fun _ _ hxy ↦ measure_mono fun _ hz ↦ (neg_le_neg hxy).trans_lt hz
      rw [show antiCdf ceIntervalQ = fun x ↦ (ceIntervalQ (Ioi (-x))).toReal from
        funext fun x ↦ by rw [antiCdf_apply, Measure.real]]
      exact ENNReal.measurable_toReal.comp hm.measurable
    have hm : Measurable (decreasingRearrangement ceIntervalQ σ) := by
      rw [show decreasingRearrangement ceIntervalQ σ =
          fun x ↦ σ.quantile (antiCdf ceIntervalQ (-x)) from
        funext (decreasingRearrangement_apply ceIntervalQ σ)]
      exact (Measure.measurable_quantile σ).comp (hanti.comp measurable_neg)
    have hpair : Measurable fun x ↦ (x, decreasingRearrangement ceIntervalQ σ x) :=
      measurable_id.prodMk hm
    rw [Measure.map_congr hdec, show ceIntervalQ.map (decreasingRearrangement ceIntervalQ σ) =
        (decreasingPlan ceIntervalQ σ).map Prod.snd from by
      rw [decreasingPlan_def, Measure.map_map measurable_snd hpair]; rfl,
      (isCoupling_decreasingPlan ceIntervalQ σ).measurePreserving_snd.map_eq]

/-- `ceAltKRMap` is an alternate Knothe–Rosenblatt map from `ceMu` to `ceNu`. -/
theorem isAlternateKRMap_ceAltKRMap : IsAlternateKRMap 2 ceMu ceNu ceAltKRMap := by
  refine ⟨measurable_ceAltKRMap, map_ceAltKRMap_eq_ceNu, fun k x x' h ↦ ?_,
    isProbabilityMeasure_ceMu, isProbabilityMeasure_ceNu, fun k ↦ ?_⟩
  · have hx (j : Fin 2) (hj : j.1 ≤ k.1) : x j = x' j := by
      simpa [prefixProj_apply] using congrArg (fun u ↦ u ⟨j.1, Nat.lt_succ_of_le hj⟩) h
    fin_cases k
    · dsimp; exact hx 0 le_rfl
    · dsimp; rw [ceAltKRMap_apply_one, ceAltKRMap_apply_one, hx 0 (by decide), hx 1 le_rfl]
  · fin_cases k <;> dsimp
    · have : Subsingleton (EuclideanSpace ℝ (Fin (0 : Fin 2).1)) :=
        ⟨fun _ _ ↦ by ext i; exact Fin.elim0 i⟩
      refine ae_of_all _ fun xPref ↦ ?_
      rw [Subsingleton.elim xPref 0, Subsingleton.elim (altKRPrefix ceAltKRMap 0 0) 0,
        condDistrib_prefix1_at_zero ceMu, condDistrib_prefix1_at_zero ceNu,
        ceMu_map_coord0, ceNu_map_coord0,
        show altKRCoord ceAltKRMap 0 0 = id from funext fun _ ↦ rfl]
      exact ⟨Or.inl ((Measure.quantile_cdf_ae ceIntervalQ).mono fun _ h ↦ by
          rw [increasingRearrangement_apply]; exact h.symm),
        (innerGW1D_diag_eq_zero ceIntervalQ).trans innerGW1DInf_diag_eq_zero.symm⟩
    · simp only [prefixProj_two_eq_id, prefixProj_one_eq_initProj, Measure.map_id]
      filter_upwards [condDistrib_ceMu_one, condDistrib_ceNu_one_ae] with xPref hμx hνx
      have hat : altKRPrefix ceAltKRMap 1 xPref = xPref := by
        ext i; fin_cases i; simp [altKRPrefix_def, ceAltKRMap_apply_zero]
      rw [hat, hμx, hνx]; dsimp only [Kernel.const_apply]
      by_cases hle : xPref 0 ≤ 7 / 4
      · simp only [ite_eq_left hle, show altKRCoord ceAltKRMap 1 xPref = id from
          funext fun t ↦ by simp [altKRCoord_def, ceAltKRMap_apply_one, hle]]
        exact ⟨Or.inl ((Measure.quantile_cdf_ae ceIntervalQ).mono fun _ h ↦ by
            rw [increasingRearrangement_apply]; exact h.symm),
          (innerGW1D_diag_eq_zero ceIntervalQ).trans innerGW1DInf_diag_eq_zero.symm⟩
      · simp only [ite_eq_right hle, show altKRCoord ceAltKRMap 1 xPref = (- ·) from
          funext fun t ↦ by simp [altKRCoord_def, ceAltKRMap_apply_one, hle]]
        exact ⟨Or.inr decreasingRearrangement_ceIntervalQ_R,
          (innerGW1D_antidiag_eq_zero ceIntervalQ).trans innerGW1DInf_antidiag_eq_zero.symm⟩

/-- Any alternate Knothe–Rosenblatt map from `ceMu` to `ceNu` agrees `ceMu`-a.e. with
`ceAltKRMap`. -/
theorem ae_eq_ceAltKRMap_of_isAlternateKRMap
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsAlternateKRMap 2 ceMu ceNu T) :
    T =ᵐ[ceMu] ceAltKRMap := by
  rcases hT with ⟨hTm, _, htri, hμp, hνp, hcond⟩
  have hae0_coord : altKRCoord T 0 0 =ᵐ[ceIntervalQ] id := by
    have hk0 := hcond 0
    simp only [Fin.val_zero, map_prefixProj_zero_eq_dirac, Filter.Eventually, ae_dirac_eq] at hk0
    have hat0 : altKRPrefix T 0 (0 : EuclideanSpace ℝ (Fin 0)) = 0 :=
      Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ 0
    change (altKRCoord T 0 (0 : EuclideanSpace ℝ (Fin 0)) =ᵐ[_] _ ∨ _) ∧ _ at hk0
    rw [hat0, condDistrib_prefix1_at_zero ceMu, condDistrib_prefix1_at_zero ceNu,
      ceMu_map_coord0, ceNu_map_coord0] at hk0
    have hm := measurable_altKRCoord hTm 0 0
    exact innerGW1D_unique_pos hm (isCoupling_map_prodMk_of_aemeasurable measurable_id.aemeasurable
      hm.aemeasurable Measure.map_id (ceIntervalQ_map_eq_of_rearrangement hk0.1))
      (hk0.2.trans innerGW1DInf_diag_eq_zero)
  have hae0_x : ∀ᵐ x ∂ceMu, T x 0 = x 0 :=
    (ae_of_ae_map (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.aemeasurable
      (by rw [ceMu_map_coord0]; exact hae0_coord)).mono fun x hx0 ↦ by
        rw [coord_eq_altKRCoord_of_triangular htri 0 x,
          Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0))
            (prefixProj (0 : Fin 2).1 (0 : Fin 2).isLt.le x) 0]; exact hx0
  have hat1 : ∀ᵐ xPref : R1 ∂(ceMu.map initProj), altKRPrefix T 1 xPref = xPref := by
    have hmap0 : (ceMu.map initProj).map (fun u : R1 ↦ u 0) = ceIntervalQ := by
      rw [ceMu_map_initProj_eq_coord1D,
        Measure.map_map (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
          coord1DEquiv.symm.continuous.measurable,
        show (fun u : R1 ↦ u 0) ∘ coord1DEquiv.symm = id from rfl, Measure.map_id]
    refine (ae_of_ae_map (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.aemeasurable
      (by rw [hmap0]; exact hae0_coord)).mono fun xPref hx0 ↦ ?_
    ext i; fin_cases i; simp only [altKRPrefix_def, prefixProj_apply]
    have h0 := coord_eq_altKRCoord_of_triangular htri 0 (padPrefix (1 : Fin 2) xPref 0)
    have hpad : (padPrefix (1 : Fin 2) xPref 0) 0 = xPref 0 :=
      padPrefix_apply_lt (1 : Fin 2) xPref 0 (by decide)
    change T (padPrefix (1 : Fin 2) xPref 0) 0 = xPref 0
    rw [h0, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0))
      (prefixProj (0 : Fin 2).1 (0 : Fin 2).isLt.le _) 0, hpad, hx0]; rfl
  have hae1_fib : ∀ᵐ xPref : R1 ∂(ceMu.map initProj),
      altKRCoord T 1 xPref =ᵐ[ceIntervalQ] fun t ↦ if xPref 0 ≤ 7 / 4 then t else -t := by
    have h2id : (prefixProj (1 + 1) (by decide) : R2 → R2) = id := prefixProj_two_eq_id (by decide)
    have hk1 := hcond 1
    simp only [Fin.val_one, prefixProj_one_eq_initProj, h2id, Measure.map_id] at hk1
    filter_upwards [hk1, condDistrib_ceMu_one, condDistrib_ceNu_one_ae, hat1] with
      xPref hk1x hμx hνx hatx
    rw [hatx, hμx, hνx] at hk1x; dsimp only [Kernel.const_apply] at hk1x
    have hm := measurable_altKRCoord hTm 1 xPref
    have hcp : ∀ {σ : Measure ℝ} [IsProbabilityMeasure σ],
        (altKRCoord T 1 xPref =ᵐ[ceIntervalQ] increasingRearrangement ceIntervalQ σ ∨
          altKRCoord T 1 xPref =ᵐ[ceIntervalQ] decreasingRearrangement ceIntervalQ σ) →
        IsCoupling (ceIntervalQ.map fun t ↦ (t, altKRCoord T 1 xPref t)) ceIntervalQ σ :=
      fun hre ↦ isCoupling_map_prodMk_of_aemeasurable measurable_id.aemeasurable
        hm.aemeasurable Measure.map_id (ceIntervalQ_map_eq_of_rearrangement hre)
    by_cases hle : xPref 0 ≤ 7 / 4
    · simp only [ite_eq_left hle] at hk1x ⊢
      exact innerGW1D_unique_pos hm (hcp hk1x.1) (hk1x.2.trans innerGW1DInf_diag_eq_zero)
    · simp only [ite_eq_right hle] at hk1x ⊢
      exact innerGW1D_unique_neg hm (hcp hk1x.1) (hk1x.2.trans innerGW1DInf_antidiag_eq_zero)
  have hae1_x : ∀ᵐ x ∂ceMu, T x 1 = ceAltKRMap x 1 := by
    let P : ℝ × ℝ → Prop := fun p ↦
      T (coordPairEquiv2D.symm p) 1 = ceAltKRMap (coordPairEquiv2D.symm p) 1
    have hc1 := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
    have hP : MeasurableSet {p | P p} := measurableSet_eq_fun
      (hc1.comp (hTm.comp coordPairEquiv2D.symm.continuous.measurable))
      (hc1.comp (measurable_ceAltKRMap.comp coordPairEquiv2D.symm.continuous.measurable))
    have hae_a := ae_of_ae_map coord1DEquiv.symm.continuous.measurable.aemeasurable
      (by rw [← ceMu_map_initProj_eq_coord1D]; exact hae1_fib)
    have hae_prod : ∀ᵐ p ∂(ceIntervalQ.prod ceIntervalQ), P p :=
      (Measure.ae_prod_iff_ae_ae hP).2 <| hae_a.mono fun a ha ↦ ha.mono fun b hb ↦ by
        have hc := coord_eq_altKRCoord_of_triangular htri 1 (coordPairEquiv2D.symm (a, b))
        have hp : prefixProj (1 : Fin 2).1 (1 : Fin 2).isLt.le (coordPairEquiv2D.symm (a, b)) =
            coord1DEquiv.symm a := by ext i; fin_cases i; rw [prefixProj_apply]; rfl
        rw [hp] at hc
        change T (coordPairEquiv2D.symm (a, b)) 1 = ceAltKRMap (coordPairEquiv2D.symm (a, b)) 1
        rw [hc, ceAltKRMap_apply_one]; exact hb
    exact (ae_of_ae_map coordPairEquiv2D.continuous.measurable.aemeasurable
      (by rw [map_coordPairEquiv2D_ceMu]; exact hae_prod)).mono fun x hx ↦ by
        simpa [P, coordPairEquiv2D.symm_apply_apply] using hx
  filter_upwards [hae0_x, hae1_x] with x hx0 hx1
  ext i; fin_cases i <;> [exact hx0; exact hx1]

/-! ### 4. Exact Distortions and Refutation of Theorem 3 -/

private def ceCoordDist (i : Fin 2) (γ : Measure (R2 × R2)) : ℝ :=
  ∫ q, (q.1.1 i * q.2.1 i - q.1.2 i * q.2.2 i) ^ 2 ∂(γ.prod γ)

private lemma ae_mem_boxes_of_isCoupling {γ : Measure (R2 × R2)} (hγ : IsCoupling γ ceMu ceNu) :
    ∀ᵐ q ∂(γ.prod γ),
      q.1.1 ∈ boxSetA ∧ q.1.2 ∈ boxSetB ∧ q.2.1 ∈ boxSetA ∧ q.2.2 ∈ boxSetB := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hp : ∀ᵐ p : R2 × R2 ∂γ, p.1 ∈ boxSetA ∧ p.2 ∈ boxSetB :=
    (ae_of_ae_map measurable_fst.aemeasurable
      (by rw [hγ.measurePreserving_fst.map_eq]; exact ae_mem_boxSetA_ceMu)).and
      (ae_of_ae_map measurable_snd.aemeasurable
        (by rw [hγ.measurePreserving_snd.map_eq]; exact ae_mem_boxSetB_ceNu))
  have h1 : ∀ᵐ q ∂(γ.prod γ), q.1.1 ∈ boxSetA ∧ q.1.2 ∈ boxSetB :=
    ae_of_ae_map measurable_fst.aemeasurable
      (by rwa [Measure.map_fst_prod (μ := γ) (ν := γ), measure_univ, one_smul])
  have h2 : ∀ᵐ q ∂(γ.prod γ), q.2.1 ∈ boxSetA ∧ q.2.2 ∈ boxSetB :=
    ae_of_ae_map measurable_snd.aemeasurable
      (by rwa [Measure.map_snd_prod (μ := γ) (ν := γ), measure_univ, one_smul])
  exact (h1.and h2).mono fun _ ⟨a, b⟩ ↦ ⟨a.1, a.2, b.1, b.2⟩

private lemma abs_mul_sub_mul_sq_le {a b c d : ℝ}
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2) (hd : |d| ≤ 2) :
    (a * b - c * d) ^ 2 ≤ 64 := by
  have hsub : |a * b - c * d| ≤ 8 := (abs_sub _ _).trans (by
    rw [abs_mul, abs_mul]; nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d])
  nlinarith [sq_abs (a * b - c * d), abs_nonneg (a * b - c * d)]

private lemma integrable_ceCoordDist_integrand {γ : Measure (R2 × R2)}
    (hγ : IsCoupling γ ceMu ceNu) (i : Fin 2) :
    Integrable (fun q : (R2 × R2) × (R2 × R2) ↦ (q.1.1 i * q.2.1 i - q.1.2 i * q.2.2 i) ^ 2)
      (γ.prod γ) := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  refine Integrable.of_bound (by fun_prop) 64 <|
    (ae_mem_boxes_of_isCoupling hγ).mono fun q ⟨h11, h12, h21, h22⟩ ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact abs_mul_sub_mul_sq_le (abs_coord_le_two_of_mem_boxSetA h11 i)
    (abs_coord_le_two_of_mem_boxSetA h21 i) (abs_coord_le_two_of_mem_boxSetB h12 i)
    (abs_coord_le_two_of_mem_boxSetB h22 i)

private lemma continuous_edist_degeneratedHadamardMul (lam : ℝ) :
    Continuous fun q : (R2 × R2) × (R2 × R2) ↦
      edist (degeneratedHadamardMul ![1, lam] q.1.1 q.2.1)
        (degeneratedHadamardMul ![1, lam] q.1.2 q.2.2) :=
  continuous_edist.comp (((continuous_degeneratedHadamardMul _).comp
    (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
    ((continuous_degeneratedHadamardMul _).comp (continuous_fst.snd.prodMk continuous_snd.snd)))

private lemma degenerated_distortion_eq_ceCoordDist {γ : Measure (R2 × R2)}
    (hγ : IsCoupling γ ceMu ceNu) {lam : ℝ} (hlam : 0 ≤ lam) :
    gromovWassersteinDistortion 2 (fun p ↦ degeneratedHadamardMul ![1, lam] p.1 p.2)
        (fun p ↦ degeneratedHadamardMul ![1, lam] p.1 p.2) γ ^ (2 : ℝ) =
      ENNReal.ofReal (ceCoordDist 0 γ + lam * ceCoordDist 1 γ) := by
  have hw : ∀ i : Fin 2, 0 ≤ ![1, lam] i := fun i ↦ by fin_cases i <;> simp [hlam]
  rw [gromovWassersteinDistortion_def, show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
    eLpNorm_rpow_eq_lintegral (by norm_num) (by norm_num)
      (continuous_edist_degeneratedHadamardMul lam).measurable.aemeasurable]
  have hcongr : ∫⁻ q, edist (degeneratedHadamardMul ![1, lam] q.1.1 q.2.1)
        (degeneratedHadamardMul ![1, lam] q.1.2 q.2.2) ^ (2 : ℝ≥0∞).toReal ∂(γ.prod γ) =
      ∫⁻ q, ENNReal.ofReal ((q.1.1 0 * q.2.1 0 - q.1.2 0 * q.2.2 0) ^ 2 +
        lam * (q.1.1 1 * q.2.1 1 - q.1.2 1 * q.2.2 1) ^ 2) ∂(γ.prod γ) :=
    lintegral_congr fun q ↦ by
      rw [ENNReal.toReal_ofNat, edist_dist, dist_eq_norm, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_degeneratedHadamardMul_sub hw,
        degeneratedHadamardCost_def, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  have hi0 := integrable_ceCoordDist_integrand hγ 0
  have hi1 := (integrable_ceCoordDist_integrand hγ 1).const_mul lam
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (f := fun q : (R2 × R2) × (R2 × R2) ↦
        (q.1.1 0 * q.2.1 0 - q.1.2 0 * q.2.2 0) ^ 2 +
          lam * (q.1.1 1 * q.2.1 1 - q.1.2 1 * q.2.2 1) ^ 2) (hi0.add hi1)
      (.of_forall fun _ ↦ add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))),
    integral_add hi0 hi1, integral_const_mul]; rfl

private lemma ceCoordDist_one_map {T : R2 → R2} (hTm : Measurable T) (hmap : ceMu.map T = ceNu) :
    ceCoordDist 1 (ceMu.map fun x ↦ (x, T x)) =
      (7 / 3) ^ 2 + (7 / 3) ^ 2 - 2 * (∫ x, x 1 * T x 1 ∂ceMu) ^ 2 := by
  let γ := ceMu.map fun x ↦ (x, T x)
  have hγ : IsCoupling γ ceMu ceNu := isCoupling_map_prodMk_of_aemeasurable
    measurable_id.aemeasurable hTm.aemeasurable Measure.map_id hmap
  let f : R2 × R2 → ℝ × ℝ := fun p ↦ (p.1 1, p.2 1)
  have h1m : Measurable fun x : R2 ↦ x 1 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
  have hf : Measurable f := (h1m.comp measurable_fst).prodMk (h1m.comp measurable_snd)
  let γ1 := γ.map f
  let ν1 : Measure ℝ := ceNu.map (fun y : R2 ↦ y 1)
  have hγ1 : IsCoupling γ1 ceIntervalQ ν1 := ⟨by
      rw [Measure.fst, Measure.map_map measurable_fst hf,
        show Prod.fst ∘ f = (fun x : R2 ↦ x 1) ∘ Prod.fst from rfl,
        ← Measure.map_map h1m measurable_fst, hγ.measurePreserving_fst.map_eq, ceMu_map_coord1],
    by
      rw [Measure.snd, Measure.map_map measurable_snd hf,
        show Prod.snd ∘ f = (fun y : R2 ↦ y 1) ∘ Prod.snd from rfl,
        ← Measure.map_map h1m measurable_snd, hγ.measurePreserving_snd.map_eq]⟩
  have hν1_lp : MemLp id 2 ν1 :=
    (memLp_map_measure_iff aestronglyMeasurable_id h1m.aemeasurable).mpr <|
      MemLp.of_bound h1m.aestronglyMeasurable 2 (ae_mem_boxSetB_ceNu.mono fun y hy ↦ by
        simpa [Real.norm_eq_abs] using abs_coord_le_two_of_mem_boxSetB hy 1)
  have hfprod : ceCoordDist 1 γ =
      ∫ q : (ℝ × ℝ) × (ℝ × ℝ), (q.1.1 * q.2.1 - q.1.2 * q.2.2) ^ 2 ∂(γ1.prod γ1) := by
    dsimp only [ceCoordDist, γ1]
    rw [Measure.map_prod_map γ γ hf hf,
      integral_map (hf.prodMap hf).aemeasurable (by fun_prop)]; rfl
  have hν1_sq : ∫ y, y ^ 2 ∂ν1 = 7 / 3 := by
    dsimp only [ν1]
    rw [integral_map (f := fun y : ℝ ↦ y ^ 2) h1m.aemeasurable
      (continuous_id.pow 2).aestronglyMeasurable]
    exact ceNu_map_coord1_sq_integral.trans integral_sq_ceIntervalQ
  have hgr_m : Measurable fun x : R2 ↦ (x, T x) := measurable_id.prodMk hTm
  have hm1 : Measurable fun x : R2 ↦ (x 1, T x 1) := h1m.prodMk (h1m.comp hTm)
  have hγ1_eq : γ1 = ceMu.map (fun x : R2 ↦ (x 1, T x 1)) := by
    dsimp only [γ1, γ]; rw [Measure.map_map hf hgr_m]; rfl
  have hcross : ∫ z : ℝ × ℝ, z.1 * z.2 ∂γ1 = ∫ x, x 1 * T x 1 ∂ceMu := by
    rw [hγ1_eq, integral_map (f := fun z : ℝ × ℝ ↦ z.1 * z.2) hm1.aemeasurable (by fun_prop)]
  rw [hfprod, innerGW1D_integral_formula hγ1 memLp_id_ceIntervalQ hν1_lp,
    integral_sq_ceIntervalQ, hν1_sq, hcross]

private lemma integral_cross_cePair {g : ℝ → ℝ} (hg : Measurable g)
    (hg_int : Integrable (fun b : ℝ ↦ b * g b) ceIntervalQ) {T : R2 → R2}
    (hT_eq : ∀ x, T x = WithLp.toLp 2 ![x 0, if x 0 ≤ 7 / 4 then x 1 else g (x 1)]) :
    ∫ x, x 1 * T x 1 ∂ceMu = 3 / 4 * (7 / 3) + 1 / 4 * (∫ b : ℝ, b * g b ∂ceIntervalQ) := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ p.2 * (if p.1 ≤ 7 / 4 then p.2 else g p.2)
  have hΦm : Measurable Φ := measurable_snd.mul (Measurable.ite
    (measurableSet_le measurable_fst measurable_const) measurable_snd (hg.comp measurable_snd))
  have hp1_ae : Φ =ᵐ[ceIntervalP1.prod ceIntervalQ] fun p : ℝ × ℝ ↦ (1 : ℝ) * (p.2 ^ 2) :=
    (ae_mem_of_map_restrict measurable_fst measurableSet_Icc (by
      rw [Measure.map_fst_prod, measure_univ, one_smul])).mono fun _ h ↦ by
        simp only [Φ, ite_eq_left h.2, one_mul, sq]
  have hp2_ae : Φ =ᵐ[ceIntervalP2.prod ceIntervalQ] fun p : ℝ × ℝ ↦ (1 : ℝ) * (p.2 * g p.2) :=
    (ae_mem_of_map_restrict measurable_fst measurableSet_Ioc (by
      rw [Measure.map_fst_prod, measure_univ, one_smul])).mono fun _ h ↦ by
        simp only [Φ, ite_eq_right (not_le_of_gt h.1), one_mul]
  have hi1 : Integrable Φ (ceIntervalP1.prod ceIntervalQ) :=
    ((integrable_const (1 : ℝ)).mul_prod memLp_id_ceIntervalQ.integrable_sq).congr hp1_ae.symm
  have hi2 : Integrable Φ (ceIntervalP2.prod ceIntervalQ) :=
    ((integrable_const (1 : ℝ)).mul_prod hg_int).congr hp2_ae.symm
  have hrew : (fun x : R2 ↦ x 1 * T x 1) = fun x ↦ Φ (coordPairEquiv2D x) := funext fun x ↦ by
    dsimp [Φ, coordPairEquiv2D]; rw [hT_eq]; rfl
  rw [hrew, ← integral_map coordPairEquiv2D.continuous.measurable.aemeasurable
      hΦm.aestronglyMeasurable, map_coordPairEquiv2D_ceMu]
  nth_rw 1 [ceIntervalQ_eq_add]
  rw [Measure.add_prod, integral_add_measure hi1 hi2, integral_congr_ae hp1_ae,
    integral_congr_ae hp2_ae,
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun b : ℝ ↦ b ^ 2),
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun b : ℝ ↦ b * g b)]
  simp only [integral_const, smul_eq_mul, mul_one, ceIntervalP1_real_univ, ceIntervalP2_real_univ,
    integral_sq_ceIntervalQ]

private lemma integral_cross_ceAltKR : ∫ x, x 1 * ceAltKRMap x 1 ∂ceMu = 7 / 6 := by
  have hint : Integrable (fun b : ℝ ↦ b * (-b)) ceIntervalQ := by
    simp_rw [show ∀ b : ℝ, b * (-b) = -(b ^ 2) from fun b ↦ by ring]
    exact memLp_id_ceIntervalQ.integrable_sq.neg
  have hcross := integral_cross_cePair measurable_neg hint (T := ceAltKRMap) (fun _ ↦ rfl)
  have hneg : ∫ b : ℝ, b * (-b) ∂ceIntervalQ = -(7 / 3) := by
    simp_rw [show ∀ b : ℝ, b * (-b) = -(b ^ 2) from fun b ↦ by ring]
    rw [integral_neg, integral_sq_ceIntervalQ]
  rw [hneg] at hcross; linarith

private lemma ceCoordDist_one_altKR :
    ceCoordDist 1 (ceMu.map fun x ↦ (x, ceAltKRMap x)) = 49 / 6 := by
  rw [ceCoordDist_one_map measurable_ceAltKRMap map_ceAltKRMap_eq_ceNu, integral_cross_ceAltKR]
  norm_num

private lemma ceCoordDist_zero_comp : ceCoordDist 0 (ceMu.map fun x ↦ (x, ceCompMap x)) = 0 := by
  let γ := ceMu.map fun x ↦ (x, ceCompMap x)
  have hγ : IsCoupling γ ceMu ceNu := isCoupling_map_prodMk_of_aemeasurable
    measurable_id.aemeasurable measurable_ceCompMap.aemeasurable
    Measure.map_id map_ceCompMap_eq_ceNu
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hm : Measurable fun x : R2 ↦ (x, ceCompMap x) := measurable_id.prodMk measurable_ceCompMap
  have hS : MeasurableSet {p : R2 × R2 | p.2 0 = p.1 0} := measurableSet_eq_fun
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_snd)
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.comp measurable_fst)
  have hdiag : ∀ᵐ p : R2 × R2 ∂γ, p.2 0 = p.1 0 := by
    rw [ae_iff]; dsimp only [γ]
    change (ceMu.map fun x ↦ (x, ceCompMap x)) {p : R2 × R2 | p.2 0 = p.1 0}ᶜ = 0
    rw [Measure.map_apply hm hS.compl, show (fun x : R2 ↦ (x, ceCompMap x)) ⁻¹'
      {p : R2 × R2 | p.2 0 = p.1 0}ᶜ = ∅ from by ext x; simp, measure_empty]
  have h1 : ∀ᵐ q ∂(γ.prod γ), q.1.2 0 = q.1.1 0 := ae_of_ae_map measurable_fst.aemeasurable
    (by rwa [Measure.map_fst_prod (μ := γ) (ν := γ), measure_univ, one_smul])
  have h2 : ∀ᵐ q ∂(γ.prod γ), q.2.2 0 = q.2.1 0 := ae_of_ae_map measurable_snd.aemeasurable
    (by rwa [Measure.map_snd_prod (μ := γ) (ν := γ), measure_univ, one_smul])
  rw [ceCoordDist, integral_congr_ae (h1.and h2 |>.mono fun _ ⟨a, b⟩ ↦ by
    rw [a, b, sub_self, sq_eq_zero_iff]), integral_zero]

private lemma ceCoordDist_one_comp :
    ceCoordDist 1 (ceMu.map fun x ↦ (x, ceCompMap x)) = 255 / 32 := by
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) ceIntervalQ := memLp_id_ceIntervalQ.integrable_sq
  have h3x : Integrable (fun x : ℝ ↦ 3 * x) ceIntervalQ :=
    (memLp_id_ceIntervalQ.integrable (by norm_num)).const_mul 3
  have hint : Integrable (fun b : ℝ ↦ b * (b - 3)) ceIntervalQ :=
    (hx2.sub h3x).congr (.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hcross := integral_cross_cePair (measurable_id.sub measurable_const) hint
    (T := ceCompMap) (fun _ ↦ rfl)
  simp only [Pi.sub_apply, id_eq] at hcross
  have hsub : ∫ x : ℝ, x * (x - 3) ∂ceIntervalQ = -13 / 6 := by
    simp_rw [show ∀ x : ℝ, x * (x - 3) = x ^ 2 - 3 * x from fun x ↦ by ring]
    rw [integral_sub hx2 h3x, integral_sq_ceIntervalQ, integral_const_mul,
      integral_id_ceIntervalQ]; norm_num
  rw [hsub] at hcross
  rw [ceCoordDist_one_map measurable_ceCompMap map_ceCompMap_eq_ceNu, hcross]; norm_num

private lemma ceCoordDist_one_le_of_optimal {lam : ℝ} (hlam : 0 < lam) {γ : Measure (R2 × R2)}
    (hγ : IsCoupling γ ceMu ceNu)
    (hopt : gromovWassersteinDistortion 2 (fun p ↦ degeneratedHadamardMul ![1, lam] p.1 p.2)
        (fun p ↦ degeneratedHadamardMul ![1, lam] p.1 p.2) γ =
      gromovWassersteinEDist 2 ceMu (fun p ↦ degeneratedHadamardMul ![1, lam] p.1 p.2)
        ceNu (fun p ↦ degeneratedHadamardMul ![1, lam] p.1 p.2)) :
    ceCoordDist 1 γ ≤ 255 / 32 := by
  let γComp := ceMu.map fun x ↦ (x, ceCompMap x)
  have hγComp : IsCoupling γComp ceMu ceNu := isCoupling_map_prodMk_of_aemeasurable
    measurable_id.aemeasurable measurable_ceCompMap.aemeasurable
    Measure.map_id map_ceCompMap_eq_ceNu
  have hpow : gromovWassersteinDistortion 2 (fun p ↦ degeneratedHadamardMul ![1, lam] p.1 p.2)
        (fun p ↦ degeneratedHadamardMul ![1, lam] p.1 p.2) γ ^ (2 : ℝ) ≤
      gromovWassersteinDistortion 2 (fun p ↦ degeneratedHadamardMul ![1, lam] p.1 p.2)
        (fun p ↦ degeneratedHadamardMul ![1, lam] p.1 p.2) γComp ^ (2 : ℝ) := by
    have hw : ∀ i : Fin 2, 0 ≤ ![1, lam] i := fun i ↦ by fin_cases i <;> simp [hlam.le]
    rw [hopt, ← degeneratedHadamardWassersteinSq_def, degeneratedHadamardWassersteinSq_eq_iInf hw,
      gromovWassersteinDistortion_def, show (2 : ℝ) = (2 : ℝ≥0∞).toReal by norm_num,
      eLpNorm_rpow_eq_lintegral (by norm_num) (by norm_num)
        (continuous_edist_degeneratedHadamardMul lam).measurable.aemeasurable]
    refine (iInf₂_le γComp hγComp).trans_eq (lintegral_congr fun q ↦ Eq.symm ?_)
    rw [ENNReal.toReal_ofNat, edist_dist, dist_eq_norm, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (norm_nonneg _), norm_sq_degeneratedHadamardMul_sub hw]
  rw [degenerated_distortion_eq_ceCoordDist hγ hlam.le,
    degenerated_distortion_eq_ceCoordDist hγComp hlam.le,
    ceCoordDist_zero_comp, ceCoordDist_one_comp, zero_add,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hlam.le (by norm_num))] at hpow
  exact le_of_mul_le_mul_left
    ((le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)).trans hpow) hlam

private lemma map_snd_graph_eq {T : R2 → R2} (hTm : Measurable T) {γ : Measure (R2 × R2)}
    (hγ : IsCoupling γ ceMu ceNu) (hgr : γ = ceMu.map fun x ↦ (x, T x)) :
    ceMu.map T = ceNu := by
  have hgr_m : Measurable fun x : R2 ↦ (x, T x) := measurable_id.prodMk hTm
  have h := hγ.measurePreserving_snd.map_eq
  rw [hgr, Measure.map_map measurable_snd hgr_m] at h; exact h

private def clamp2 (u : ℝ) : ℝ := max (-2) (min 2 u)

private lemma abs_clamp2_le (u : ℝ) : |clamp2 u| ≤ 2 :=
  abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma clamp2_eq_self {u : ℝ} (hu : |u| ≤ 2) : clamp2 u = u := by
  rcases abs_le.1 hu with ⟨h1, h2⟩; simp only [clamp2, min_eq_right h2, max_eq_right h1]

private def ceCoordDistBCF : BoundedContinuousFunction ((R2 × R2) × (R2 × R2)) ℝ :=
  let ψ : (R2 × R2) × (R2 × R2) → ℝ := fun q ↦
    (clamp2 (q.1.1 1) * clamp2 (q.2.1 1) - clamp2 (q.1.2 1) * clamp2 (q.2.2 1)) ^ 2
  have hc : Continuous clamp2 := continuous_const.max (continuous_const.min continuous_id)
  have h1 : Continuous fun x : R2 ↦ x 1 := PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  have hψc : Continuous ψ := (((hc.comp (h1.comp continuous_fst.fst)).mul
    (hc.comp (h1.comp continuous_snd.fst))).sub ((hc.comp (h1.comp continuous_fst.snd)).mul
      (hc.comp (h1.comp continuous_snd.snd)))).pow 2
  BoundedContinuousFunction.mkOfBound ⟨ψ, hψc⟩ 64 fun q₁ q₂ ↦ by
    have hb : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 64 := fun q ↦ ⟨sq_nonneg _, abs_mul_sub_mul_sq_le
      (abs_clamp2_le _) (abs_clamp2_le _) (abs_clamp2_le _) (abs_clamp2_le _)⟩
    rw [Real.dist_eq]; dsimp only [ContinuousMap.coe_mk]; rw [abs_sub_le_iff]
    exact ⟨by linarith [(hb q₁).2, (hb q₂).1], by linarith [(hb q₂).2, (hb q₁).1]⟩

private lemma integral_ceCoordDistBCF {π : Measure (R2 × R2)} (hπ : IsCoupling π ceMu ceNu) :
    ∫ q, ceCoordDistBCF q ∂(π.prod π) = ceCoordDist 1 π :=
  integral_congr_ae <| (ae_mem_boxes_of_isCoupling hπ).mono fun q ⟨h11, h12, h21, h22⟩ ↦ by
    change (clamp2 (q.1.1 1) * clamp2 (q.2.1 1) - clamp2 (q.1.2 1) * clamp2 (q.2.2 1)) ^ 2 =
      (q.1.1 1 * q.2.1 1 - q.1.2 1 * q.2.2 1) ^ 2
    rw [clamp2_eq_self (abs_coord_le_two_of_mem_boxSetA h11 1),
      clamp2_eq_self (abs_coord_le_two_of_mem_boxSetA h21 1),
      clamp2_eq_self (abs_coord_le_two_of_mem_boxSetB h12 1),
      clamp2_eq_self (abs_coord_le_two_of_mem_boxSetB h22 1)]

private lemma integrable_coord1_mul_ceMu {f : R2 → R2} (hf : Measurable f)
    (hf_box : ∀ᵐ x ∂ceMu, f x ∈ boxSetB) :
    Integrable (fun x : R2 ↦ x 1 * f x 1) ceMu := by
  refine Integrable.of_bound ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.mul
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable.comp hf)).aestronglyMeasurable 4
    ((ae_mem_boxSetA_ceMu.and hf_box).mono fun x ⟨hx, hy⟩ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := abs_coord_le_two_of_mem_boxSetA hx 1
  have h2 := abs_coord_le_two_of_mem_boxSetB hy 1
  nlinarith [abs_nonneg (x 1), abs_nonneg (f x 1)]

/-- Joint non-vacuity witness for the standing and local hypotheses of Theorem 3:
exhibits `ceMu, ceNu` in `EuclideanSpace ℝ (Fin 2)` satisfying absolute continuity, compact
support, finite fourth moments, weight `lam = id` with `lam t > 0` for `t > 0` and `lam → 0`,
the alternate Knothe–Rosenblatt map `ceAltKRMap`, and optimal couplings `γ t` for `t > 0`. -/
theorem thGWKR_standing_nonvacuous :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν),
      let _ := hμ
      let _ := hν
      μ ≪ volume ∧ ν ≪ volume ∧
      (∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ μ Kᶜ = 0) ∧
      (∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ ν Kᶜ = 0) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 4) μ ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 4) ν ∧
      ∃ (lam : ℝ → ℝ) (T_K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (γ : ℝ → Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
        (∀ t > 0, 0 < lam t) ∧
        Tendsto lam (𝓝[>] 0) (𝓝 0) ∧
        IsAlternateKRMap 2 μ ν T_K ∧
        ∀ t > 0, IsCoupling (γ t) μ ν ∧
          gromovWassersteinDistortion 2 (fun p ↦ degeneratedHadamardMul ![1, lam t] p.1 p.2)
              (fun p ↦ degeneratedHadamardMul ![1, lam t] p.1 p.2) (γ t) =
            gromovWassersteinEDist 2 μ (fun p ↦ degeneratedHadamardMul ![1, lam t] p.1 p.2)
              ν (fun p ↦ degeneratedHadamardMul ![1, lam t] p.1 p.2) :=
  ⟨ceMu, ceNu, isProbabilityMeasure_ceMu, isProbabilityMeasure_ceNu,
    ceMu_absolutelyContinuous, ceNu_absolutelyContinuous,
    exists_compact_support_ceMu, exists_compact_support_ceNu,
    integrable_norm_pow_four_ceMu, integrable_norm_pow_four_ceNu,
    id, ceAltKRMap, fun t ↦ Classical.choose (exists_isCoupling_gromovWassersteinDistortion_eq
      ceMu ceNu (continuous_degeneratedHadamardMul ![1, t]).aestronglyMeasurable
      (continuous_degeneratedHadamardMul ![1, t]).aestronglyMeasurable 2),
    fun _ ht ↦ ht, tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, isAlternateKRMap_ceAltKRMap,
    fun t _ ↦ Classical.choose_spec (exists_isCoupling_gromovWassersteinDistortion_eq ceMu ceNu
      (continuous_degeneratedHadamardMul ![1, t]).aestronglyMeasurable
      (continuous_degeneratedHadamardMul ![1, t]).aestronglyMeasurable 2)⟩

/-- Explicit counterexample theorem on `(ceMu, ceNu)`: for every weight sequence `lam t > 0`
tending to `0`, every alternate Knothe–Rosenblatt map `T_K`, and every sequence `γ t` of
`HW_t`-optimal couplings, both weak convergence `γ t → γ_K` and `L^2(ceMu)` map convergence
`T_t → T_K` fail. -/
theorem ceMu_ceNu_refute_thGWKR
    {lam : ℝ → ℝ} (hlam_pos : ∀ t > 0, 0 < lam t) (_ : Tendsto lam (𝓝[>] 0) (𝓝 0))
    {T_K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hTK : IsAlternateKRMap 2 ceMu ceNu T_K)
    {γ : ℝ → Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hopt : ∀ t > 0, IsCoupling (γ t) ceMu ceNu ∧
      gromovWassersteinDistortion 2 (fun p ↦ degeneratedHadamardMul ![1, lam t] p.1 p.2)
          (fun p ↦ degeneratedHadamardMul ![1, lam t] p.1 p.2) (γ t) =
        gromovWassersteinEDist 2 ceMu (fun p ↦ degeneratedHadamardMul ![1, lam t] p.1 p.2)
          ceNu (fun p ↦ degeneratedHadamardMul ![1, lam t] p.1 p.2)) :
    (¬ ∀ φ : BoundedContinuousFunction
          (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ℝ,
        Tendsto (fun t ↦ ∫ z, φ z ∂(γ t)) (𝓝[>] 0)
          (𝓝 (∫ z, φ z ∂(ceMu.map fun x ↦ (x, T_K x))))) ∧
    (∀ T_t : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ t > 0, Measurable (T_t t) ∧ γ t = ceMu.map fun x ↦ (x, T_t t x)) →
      ¬ Tendsto (fun t ↦ ∫ x, ‖T_t t x - T_K x‖ ^ 2 ∂ceMu) (𝓝[>] 0) (𝓝 0)) := by
  have hTK_ae : T_K =ᵐ[ceMu] ceAltKRMap := ae_eq_ceAltKRMap_of_isAlternateKRMap hTK
  have hγK_eq : (ceMu.map fun x ↦ (x, T_K x)) = ceMu.map fun x ↦ (x, ceAltKRMap x) :=
    Measure.map_congr (hTK_ae.mono fun _ hx ↦ Prod.ext rfl hx)
  have hγK_c : IsCoupling (ceMu.map fun x ↦ (x, ceAltKRMap x)) ceMu ceNu :=
    isCoupling_map_prodMk_of_aemeasurable measurable_id.aemeasurable
      measurable_ceAltKRMap.aemeasurable Measure.map_id map_ceAltKRMap_eq_ceNu
  have hprobK := hγK_c.isProbabilityMeasure
  have hbound : ∀ t > 0, ceCoordDist 1 (γ t) ≤ 255 / 32 := fun t ht ↦
    ceCoordDist_one_le_of_optimal (hlam_pos t ht) (hopt t ht).1 (hopt t ht).2
  constructor
  · intro hweak; rw [hγK_eq] at hweak
    let PK : ProbabilityMeasure (R2 × R2) := ⟨ceMu.map fun x ↦ (x, ceAltKRMap x), hprobK⟩
    let P : ℝ → ProbabilityMeasure (R2 × R2) := fun t ↦
      ⟨if 0 < t then γ t else ceMu.map fun x ↦ (x, ceAltKRMap x), by
        split_ifs with ht <;> [exact (hopt t ht).1.isProbabilityMeasure; exact hprobK]⟩
    have hPt : ∀ t, 0 < t → (P t : Measure (R2 × R2)) = γ t := fun t ht ↦ by
      dsimp only [P]; exact ite_eq_left ht
    have hP_tend : Tendsto P (𝓝[>] 0) (𝓝 PK) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun φ ↦
        (hweak φ).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
          dsimp only; rw [hPt t ht])
    have hprod_tend : Tendsto (fun t ↦ (P t).prod (P t)) (𝓝[>] 0) (𝓝 (PK.prod PK)) :=
      (ProbabilityMeasure.continuous_prod (α := R2 × R2) (β := R2 × R2)
        ).continuousAt.tendsto.comp (hP_tend.prodMk_nhds hP_tend)
    have hlim :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hprod_tend) ceCoordDistBCF
    have hPK : (PK : Measure (R2 × R2)) = ceMu.map fun x ↦ (x, ceAltKRMap x) := rfl
    rw [ProbabilityMeasure.toMeasure_prod, hPK, integral_ceCoordDistBCF hγK_c,
      ceCoordDist_one_altKR] at hlim
    have hle : (49 / 6 : ℝ) ≤ 255 / 32 := le_of_tendsto hlim <|
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        rw [ProbabilityMeasure.toMeasure_prod, hPt t ht, integral_ceCoordDistBCF (hopt t ht).1]
        exact hbound t ht
    norm_num at hle
  · intro T_t hTt hL2
    let I : ℝ → ℝ := fun t ↦ ∫ x, x 1 * T_t t x 1 ∂ceMu
    have hI_tend : Tendsto I (𝓝[>] 0) (𝓝 (7 / 6)) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let c : ℝ := ε / 2; have hc : 0 < c := by positivity
      filter_upwards [self_mem_nhdsWithin, (Metric.tendsto_nhds.1 hL2) (c ^ 2) (by positivity)]
        with t ht hDt
      have hDt' : ∫ x, ‖T_t t x - T_K x‖ ^ 2 ∂ceMu < c ^ 2 := by
        simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun x ↦ sq_nonneg (‖T_t t x - T_K x‖))]
          using hDt
      have hT_box : ∀ᵐ x ∂ceMu, T_t t x ∈ boxSetB := ae_of_ae_map (hTt t ht).1.aemeasurable
        (by rw [map_snd_graph_eq (hTt t ht).1 (hopt t ht).1 (hTt t ht).2]
            exact ae_mem_boxSetB_ceNu)
      have hTK_box : ∀ᵐ x ∂ceMu, T_K x ∈ boxSetB :=
        ae_of_ae_map hTK.1.aemeasurable (by rw [hTK.2.1]; exact ae_mem_boxSetB_ceNu)
      have hi1 := integrable_coord1_mul_ceMu (hTt t ht).1 hT_box
      have hi2 := integrable_coord1_mul_ceMu measurable_ceAltKRMap
        (ae_of_ae_map measurable_ceAltKRMap.aemeasurable
          (by rw [map_ceAltKRMap_eq_ceNu]; exact ae_mem_boxSetB_ceNu))
      have hi_sq : Integrable (fun x : R2 ↦ ‖T_t t x - T_K x‖ ^ 2) ceMu :=
        Integrable.of_bound ((((hTt t ht).1.sub hTK.1).norm).pow_const 2).aestronglyMeasurable
          32 <| (hT_box.and hTK_box).mono fun x ⟨hx1, hx2⟩ ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have := norm_sq_le_eight_of_coord_le (abs_coord_le_two_of_mem_boxSetB hx1)
            have := norm_sq_le_eight_of_coord_le (abs_coord_le_two_of_mem_boxSetB hx2)
            have := norm_sub_le (T_t t x) (T_K x)
            nlinarith [norm_nonneg (T_t t x), norm_nonneg (T_K x),
              norm_nonneg (T_t t x - T_K x), sq_nonneg (‖T_t t x‖ - ‖T_K x‖)]
      have hpw : ∀ᵐ x ∂ceMu, |x 1 * T_t t x 1 - x 1 * ceAltKRMap x 1| ≤
          c + c⁻¹ * ‖T_t t x - T_K x‖ ^ 2 :=
        (ae_mem_boxSetA_ceMu.and hTK_ae).mono fun x ⟨hx, htx⟩ ↦ by
          rw [← htx, ← mul_sub, abs_mul]
          have hcoord : |T_t t x 1 - T_K x 1| ≤ ‖T_t t x - T_K x‖ := by
            simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (T_t t x - T_K x) 1
          have hyoung : 2 * ‖T_t t x - T_K x‖ ≤ c + c⁻¹ * ‖T_t t x - T_K x‖ ^ 2 := by
            have := sq_nonneg (c - ‖T_t t x - T_K x‖)
            calc 2 * ‖T_t t x - T_K x‖ = c⁻¹ * (2 * c * ‖T_t t x - T_K x‖) := by field_simp [hc.ne']
              _ ≤ c⁻¹ * (c ^ 2 + ‖T_t t x - T_K x‖ ^ 2) := by gcongr; linarith
              _ = c + c⁻¹ * ‖T_t t x - T_K x‖ ^ 2 := by field_simp [hc.ne']
          exact (mul_le_mul (abs_coord_le_two_of_mem_boxSetA hx 1) hcoord (abs_nonneg _)
            (by norm_num)).trans hyoung
      have hdist_le : |I t - 7 / 6| ≤ c + c⁻¹ * ∫ x, ‖T_t t x - T_K x‖ ^ 2 ∂ceMu := by
        dsimp only [I]; rw [← integral_cross_ceAltKR]
        calc |∫ x, x 1 * T_t t x 1 ∂ceMu - ∫ x, x 1 * ceAltKRMap x 1 ∂ceMu|
            = |∫ x, (x 1 * T_t t x 1 - x 1 * ceAltKRMap x 1) ∂ceMu| := by rw [integral_sub hi1 hi2]
          _ ≤ ∫ x, |x 1 * T_t t x 1 - x 1 * ceAltKRMap x 1| ∂ceMu := abs_integral_le_integral_abs
          _ ≤ ∫ x, (c + c⁻¹ * ‖T_t t x - T_K x‖ ^ 2) ∂ceMu := integral_mono_ae
                (hi1.sub hi2).abs ((integrable_const c).add (hi_sq.const_mul c⁻¹)) hpw
          _ = c + c⁻¹ * ∫ x, ‖T_t t x - T_K x‖ ^ 2 ∂ceMu := by
                rw [integral_add (integrable_const c) (hi_sq.const_mul c⁻¹), integral_const,
                  integral_const_mul, Measure.real, isProbabilityMeasure_ceMu.measure_univ,
                  ENNReal.toReal_one, smul_eq_mul, one_mul]
      have hmul : c⁻¹ * ∫ x, ‖T_t t x - T_K x‖ ^ 2 ∂ceMu < c :=
        (mul_lt_mul_of_pos_left hDt' (inv_pos.mpr hc)).trans_eq (by field_simp [hc.ne'])
      have h2c : c + c = ε := add_halves ε
      rw [Real.dist_eq]; linarith
    have hdist_tend : Tendsto (fun t ↦ (7 / 3 : ℝ) ^ 2 + (7 / 3) ^ 2 - 2 * (I t) ^ 2)
        (𝓝[>] 0) (𝓝 (49 / 6)) := by
      rw [show (49 / 6 : ℝ) = (7 / 3) ^ 2 + (7 / 3) ^ 2 - 2 * (7 / 6) ^ 2 by norm_num]
      exact (tendsto_const_nhds.add tendsto_const_nhds).sub
        (tendsto_const_nhds.mul (hI_tend.pow 2))
    have hle : (49 / 6 : ℝ) ≤ 255 / 32 := le_of_tendsto hdist_tend <|
      Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
        rw [← ceCoordDist_one_map (hTt t ht).1 (map_snd_graph_eq (hTt t ht).1 (hopt t ht).1
          (hTt t ht).2), ← (hTt t ht).2]; exact hbound t ht
    norm_num at hle

/-- **Case-2 refutation of Theorem 3 (`\label{ThGWKR}`, `neurips_2021.tex:436-438`,
`appendix.tex:319-547`)**: exhibits compactly supported Lebesgue-absolutely-continuous probability
measures `(ceMu, ceNu)` in `EuclideanSpace ℝ (Fin 2)` with finite fourth moments and a unique
alternate Knothe–Rosenblatt map (up to `ceMu`-a.e. equality), such that for every `lam t > 0`
tending to `0`, every alternate KR map `T_K`, and every sequence `γ t` of `HW_t`-optimal plans,
both weak convergence `γ t → γ_K` and `L^2(ceMu)` map convergence `T_t → T_K` fail. -/
theorem thGWKR_refuted :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (hμ : IsProbabilityMeasure μ) (hν : IsProbabilityMeasure ν),
      let _ := hμ
      let _ := hν
      μ ≪ volume ∧ ν ≪ volume ∧
      (∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ μ Kᶜ = 0) ∧
      (∃ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K ∧ ν Kᶜ = 0) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 4) μ ∧
      Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 4) ν ∧
      (∃ T_K, IsAlternateKRMap 2 μ ν T_K) ∧
      ∀ (lam : ℝ → ℝ), (∀ t > 0, 0 < lam t) → Tendsto lam (𝓝[>] 0) (𝓝 0) →
      ∀ (T_K : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        IsAlternateKRMap 2 μ ν T_K →
      ∀ (γ : ℝ → Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))),
        (∀ t > 0, IsCoupling (γ t) μ ν ∧
          gromovWassersteinDistortion 2 (fun p ↦ degeneratedHadamardMul ![1, lam t] p.1 p.2)
              (fun p ↦ degeneratedHadamardMul ![1, lam t] p.1 p.2) (γ t) =
            gromovWassersteinEDist 2 μ (fun p ↦ degeneratedHadamardMul ![1, lam t] p.1 p.2)
              ν (fun p ↦ degeneratedHadamardMul ![1, lam t] p.1 p.2)) →
        (¬ ∀ φ : BoundedContinuousFunction
              (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ℝ,
            Tendsto (fun t ↦ ∫ z, φ z ∂(γ t)) (𝓝[>] 0)
              (𝓝 (∫ z, φ z ∂(μ.map fun x ↦ (x, T_K x))))) ∧
        (∀ T_t : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
          (∀ t > 0, Measurable (T_t t) ∧ γ t = μ.map fun x ↦ (x, T_t t x)) →
          ¬ Tendsto (fun t ↦ ∫ x, ‖T_t t x - T_K x‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0)) :=
  ⟨ceMu, ceNu, isProbabilityMeasure_ceMu, isProbabilityMeasure_ceNu,
    ceMu_absolutelyContinuous, ceNu_absolutelyContinuous,
    exists_compact_support_ceMu, exists_compact_support_ceNu,
    integrable_norm_pow_four_ceMu, integrable_norm_pow_four_ceNu,
    ⟨ceAltKRMap, isAlternateKRMap_ceAltKRMap⟩,
    fun _ hpos hlim _ hTK _ hopt ↦ ceMu_ceNu_refute_thGWKR hpos hlim hTK hopt⟩

end Papers.arxiv_2110_10932
