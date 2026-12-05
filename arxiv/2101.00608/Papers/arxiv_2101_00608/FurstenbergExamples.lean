module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Berghout, Evgeny Verbitskiy, "On
   regularity of functions of Markov chains", arXiv:2101.00608,
   https://arxiv.org/abs/2101.00608, DOI: https://doi.org/10.1016/j.spa.2020.12.006. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00608.GMeasure
public import Papers.arxiv_2101_00608.Lumpability
public import Papers.arxiv_2101_00608.BadConfigurations
public import Papers.arxiv_2101_00608.FibreMixing
public import Papers.arxiv_2101_00608.Disintegration
public import Mathlib.Analysis.SpecificLimits.Basic

import TauCeti.Probability.Kernel.Matrix.Invariance

/-!
# Blackwell–Furstenberg Example and Section 5 Fibre-Mixing Counterexamples

This module formalizes §2.3 (`main.tex`, lines 282–340) and §5.1 (`main.tex`, lines 943–1008) of
S. Berghout and E. Verbitskiy, *On regularity of functions of Markov chains*
(`main.tex`).

## Main declarations

1. **Two-point fibres & non-fibre-mixing (`§2.3`, `§5`)**: `Dynamics.pairShiftRel`,
   `Dynamics.furstenbergProj`, `Dynamics.furstenbergLiftPlus`, `Dynamics.furstenbergLiftMinus`,
   `Dynamics.oneSidedFactorFiber_furstenbergProj`, `Dynamics.not_isFibreMixing_furstenbergProj`.
2. **Blackwell–Furstenberg (`§2.3`, `p ≠ 1/2`)**: `Dynamics.furstenbergMarkovMatrix`,
   `Dynamics.furstenbergFactorMeasure`, `Dynamics.finiteHorizonCondProb_furstenbergFactorMeasure`,
   `Dynamics.forall_isBadConfiguration_furstenbergFactorMeasure`,
   `Dynamics.not_isSomeGMeasure_furstenbergFactorMeasure`.
3. **Exceptional `p = 1/2` (`§5`, lines 955–980)**: `Dynamics.furstenbergDisintegration`,
   `Dynamics.furstenbergFactorMeasure_half_eq`, `Dynamics.isGMeasure_furstenbergFactorMeasure_half`,
   `Dynamics.isContinuousDisintegration_furstenberg_half`.
4. **Symmetric 2-state Markov chain (`§5`, lines 981–1008)**: `Dynamics.symTwoStateMatrix`,
   `Dynamics.furstenbergSymMatrix`, `Dynamics.furstenbergSymFactorMeasure`,
   `Dynamics.furstenbergSymFactorMeasure_real_oneSidedCylinder`,
   `Dynamics.isGMeasure_furstenbergSymFactorMeasure`,
   `Dynamics.isContinuousDisintegration_furstenbergSym`.

## Formalization notes: None.
-/

public section
open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2101_00608
open _root_.Dynamics _root_.Matrix _root_.Matrix.rowStochastic
open scoped Papers.arxiv_2101_00608.Dynamics

namespace Dynamics

/-! ### 1. Higher-Block Two-Point Fibres, Flip Involution, and Non-Fibre-Mixing -/

/-- Higher-block shift transition relation on `Fin 2 × Fin 2`: `(a, b) → (b, c)`. -/
@[expose] def pairShiftRel (u v : Fin 2 × Fin 2) : Prop := u.2 = v.1
lemma pairShiftRel_def (u v : Fin 2 × Fin 2) : pairShiftRel u v = (u.2 = v.1) := rfl
@[simp, grind =] lemma pairShiftRel_iff {u v : Fin 2 × Fin 2} :
    pairShiftRel u v ↔ u.2 = v.1 := Iff.rfl

/-- `1`-block factor projection `(a, b) ↦ a + b` on `Fin 2 × Fin 2` (`0` = `+1`, `1` = `-1`). -/
@[expose] def furstenbergProj (u : Fin 2 × Fin 2) : Fin 2 := u.1 + u.2
lemma furstenbergProj_def (u : Fin 2 × Fin 2) : furstenbergProj u = u.1 + u.2 := rfl
@[simp, grind =] lemma furstenbergProj_apply (u : Fin 2 × Fin 2) :
    furstenbergProj u = u.1 + u.2 := rfl

lemma furstenbergProj_admissible {T : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Prop}
    (u v : Fin 2 × Fin 2) (_ : T u v) :
    FullRel (Fin 2) (furstenbergProj u) (furstenbergProj v) := trivial

/-- Coordinatewise sign-flip involution `(a, b) ↦ (a + 1, b + 1)` on `Fin 2 × Fin 2`. -/
@[expose] def furstenbergFlipCoord (u : Fin 2 × Fin 2) : Fin 2 × Fin 2 := (u.1 + 1, u.2 + 1)
lemma furstenbergFlipCoord_def (u : Fin 2 × Fin 2) :
    furstenbergFlipCoord u = (u.1 + 1, u.2 + 1) := rfl
@[simp, grind =] lemma furstenbergFlipCoord_apply (u : Fin 2 × Fin 2) :
    furstenbergFlipCoord u = (u.1 + 1, u.2 + 1) := rfl

lemma furstenbergFlipCoord_involutive (u : Fin 2 × Fin 2) :
    furstenbergFlipCoord (furstenbergFlipCoord u) = u := by
  rcases u with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

lemma furstenbergProj_furstenbergFlipCoord (u : Fin 2 × Fin 2) :
    furstenbergProj (furstenbergFlipCoord u) = furstenbergProj u := by
  rcases u with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

lemma pairShiftRel_furstenbergFlipCoord_iff {u v : Fin 2 × Fin 2} :
    pairShiftRel (furstenbergFlipCoord u) (furstenbergFlipCoord v) ↔ pairShiftRel u v := by
  simp only [pairShiftRel_iff, furstenbergFlipCoord_apply]
  exact ⟨fun h ↦ by simpa [add_assoc] using congrArg (· + (1 : Fin 2)) h,
    fun h ↦ congrArg (· + (1 : Fin 2)) h⟩

/-- Cumulative partial sum in `Fin 2` encoding `1, y₀, y₀ y₁, …` (`0` = `+1`, `1` = `-1`). -/
@[expose] def furstenbergPartialSum (y : OneSidedMarkovSpace (FullRel (Fin 2))) : ℕ → Fin 2
  | 0 => 0
  | n + 1 => furstenbergPartialSum y n + y.1 n
lemma furstenbergPartialSum_def (y : OneSidedMarkovSpace (FullRel (Fin 2))) (n : ℕ) :
    furstenbergPartialSum y n = Nat.rec 0 (fun k s ↦ s + y.1 k) n := by
  induction n with | zero => rfl | succ k ih => simp [furstenbergPartialSum, ih]
@[simp, grind =] lemma furstenbergPartialSum_zero (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    furstenbergPartialSum y 0 = 0 := rfl
@[simp, grind =] lemma furstenbergPartialSum_succ (y : OneSidedMarkovSpace (FullRel (Fin 2)))
    (n : ℕ) : furstenbergPartialSum y (n + 1) = furstenbergPartialSum y n + y.1 n := rfl

private lemma furstenbergPartialSum_congr {y₁ y₂ : OneSidedMarkovSpace (FullRel (Fin 2))}
    {n : ℕ} (h : OneSidedAgreesUpTo n y₁ y₂) :
    furstenbergPartialSum y₁ n = furstenbergPartialSum y₂ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [furstenbergPartialSum_succ, furstenbergPartialSum_succ,
      ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

private lemma continuous_furstenbergPartialSum (n : ℕ) :
    Continuous (fun y : OneSidedMarkovSpace (FullRel (Fin 2)) ↦ furstenbergPartialSum y n) := by
  induction n with
  | zero => exact continuous_const
  | succ k ih => exact ih.add ((continuous_apply k).comp continuous_subtype_val)

private lemma furstenbergPartialSum_shift (y : OneSidedMarkovSpace (FullRel (Fin 2))) (i : ℕ) :
    furstenbergPartialSum y (i + 1) =
      y.1 0 + furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) y) i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [furstenbergPartialSum_succ, ih, furstenbergPartialSum_succ,
      oneSidedMarkovShift_val_apply, add_assoc]

section Sections
variable {T : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Prop}

/-- Positive fibre section `x_y^+` with `(x_y^+)_n = (s_n, s_{n+1})` and `s_0 = 0`. -/
@[expose] def furstenbergLiftPlus (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) : OneSidedMarkovSpace T :=
  ⟨fun n ↦ (furstenbergPartialSum y n, furstenbergPartialSum y (n + 1)), fun _ ↦ hT _ _ rfl⟩
lemma furstenbergLiftPlus_def (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    furstenbergLiftPlus hT y =
      ⟨fun n ↦ (furstenbergPartialSum y n, furstenbergPartialSum y (n + 1)),
        fun _ ↦ hT _ _ rfl⟩ := rfl
@[simp, grind =] lemma furstenbergLiftPlus_val_apply (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) (n : ℕ) :
    (furstenbergLiftPlus hT y).1 n =
      (furstenbergPartialSum y n, furstenbergPartialSum y (n + 1)) := rfl

theorem continuous_furstenbergLiftPlus (hT : ∀ u v, pairShiftRel u v → T u v) :
    Continuous (furstenbergLiftPlus hT) :=
  continuous_induced_rng.mpr (continuous_pi fun n ↦
    (continuous_furstenbergPartialSum n).prodMk (continuous_furstenbergPartialSum (n + 1)))

/-- Global sign-flip involution `x ↦ \bar{x}` on `OneSidedMarkovSpace T`. -/
@[expose] def furstenbergFlip (hT : ∀ u v, T u v ↔ pairShiftRel u v) (x : OneSidedMarkovSpace T) :
    OneSidedMarkovSpace T :=
  ⟨fun n ↦ furstenbergFlipCoord (x.1 n),
    fun n ↦ (hT _ _).mpr (pairShiftRel_furstenbergFlipCoord_iff.mpr ((hT _ _).mp (x.2 n)))⟩
lemma furstenbergFlip_def (hT : ∀ u v, T u v ↔ pairShiftRel u v) (x : OneSidedMarkovSpace T) :
    furstenbergFlip hT x = ⟨fun n ↦ furstenbergFlipCoord (x.1 n),
      fun n ↦ (hT _ _).mpr (pairShiftRel_furstenbergFlipCoord_iff.mpr ((hT _ _).mp (x.2 n)))⟩ :=
  rfl
@[simp, grind =] lemma furstenbergFlip_val_apply (hT : ∀ u v, T u v ↔ pairShiftRel u v)
    (x : OneSidedMarkovSpace T) (n : ℕ) :
    (furstenbergFlip hT x).1 n = furstenbergFlipCoord (x.1 n) := rfl

@[simp] lemma furstenbergFlip_involutive (hT : ∀ u v, T u v ↔ pairShiftRel u v)
    (x : OneSidedMarkovSpace T) : furstenbergFlip hT (furstenbergFlip hT x) = x :=
  Subtype.ext (funext fun n ↦ furstenbergFlipCoord_involutive (x.1 n))

theorem continuous_furstenbergFlip (hT : ∀ u v, T u v ↔ pairShiftRel u v) :
    Continuous (furstenbergFlip hT) :=
  continuous_induced_rng.mpr (continuous_pi fun n ↦
    (continuous_of_discreteTopology (f := furstenbergFlipCoord)).comp
      ((continuous_apply n).comp continuous_subtype_val))

theorem measurable_furstenbergFlip (hT : ∀ u v, T u v ↔ pairShiftRel u v) :
    Measurable (furstenbergFlip hT) := (continuous_furstenbergFlip hT).measurable

/-- Negative fibre section `x_y^- = \overline{x_y^+}`. -/
@[expose] def furstenbergLiftMinus (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) : OneSidedMarkovSpace T :=
  ⟨fun n ↦ furstenbergFlipCoord ((furstenbergLiftPlus hT y).1 n),
    fun _ ↦ hT _ _ (pairShiftRel_furstenbergFlipCoord_iff.mpr rfl)⟩
lemma furstenbergLiftMinus_def (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    furstenbergLiftMinus hT y =
      ⟨fun n ↦ furstenbergFlipCoord ((furstenbergLiftPlus hT y).1 n),
        fun _ ↦ hT _ _ (pairShiftRel_furstenbergFlipCoord_iff.mpr rfl)⟩ := rfl
@[simp, grind =] lemma furstenbergLiftMinus_val_apply (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) (n : ℕ) :
    (furstenbergLiftMinus hT y).1 n =
      (furstenbergPartialSum y n + 1, furstenbergPartialSum y (n + 1) + 1) := rfl

lemma furstenbergFlip_furstenbergLiftPlus (hT : ∀ u v, T u v ↔ pairShiftRel u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    furstenbergFlip hT (furstenbergLiftPlus (fun _ _ h ↦ (hT _ _).mpr h) y) =
      furstenbergLiftMinus (fun _ _ h ↦ (hT _ _).mpr h) y := rfl

lemma furstenbergFlip_furstenbergLiftMinus (hT : ∀ u v, T u v ↔ pairShiftRel u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    furstenbergFlip hT (furstenbergLiftMinus (fun _ _ h ↦ (hT _ _).mpr h) y) =
      furstenbergLiftPlus (fun _ _ h ↦ (hT _ _).mpr h) y :=
  Subtype.ext (funext fun _ ↦ furstenbergFlipCoord_involutive _)

theorem continuous_furstenbergLiftMinus (hT : ∀ u v, pairShiftRel u v → T u v) :
    Continuous (furstenbergLiftMinus hT) :=
  continuous_induced_rng.mpr (continuous_pi fun n ↦
    ((continuous_furstenbergPartialSum n).add continuous_const).prodMk
      ((continuous_furstenbergPartialSum (n + 1)).add continuous_const))

private lemma fin2_add_self_add (a b : Fin 2) : a + (a + b) = b := by
  fin_cases a <;> fin_cases b <;> rfl

lemma furstenbergLiftPlus_mem_fiber (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) : furstenbergLiftPlus hT y ∈
      oneSidedFactorFiber furstenbergProj (furstenbergProj_admissible (T := T)) y :=
  mem_oneSidedFactorFiber_iff.mpr fun n ↦ by
    simp only [furstenbergProj_apply, furstenbergLiftPlus_val_apply, furstenbergPartialSum_succ]
    exact fin2_add_self_add _ _

lemma furstenbergLiftMinus_mem_fiber (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) : furstenbergLiftMinus hT y ∈
      oneSidedFactorFiber furstenbergProj (furstenbergProj_admissible (T := T)) y :=
  mem_oneSidedFactorFiber_iff.mpr fun n ↦ by
    simpa only [furstenbergLiftMinus_val_apply, furstenbergProj_apply, furstenbergPartialSum_succ]
      using (show ∀ a b : Fin 2, a + 1 + (a + b + 1) = b from fun a b ↦ by
        fin_cases a <;> fin_cases b <;> rfl) (furstenbergPartialSum y n) (y.1 n)

theorem furstenbergLiftPlus_val_ne_furstenbergLiftMinus_val
    (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) (n : ℕ) :
    (furstenbergLiftPlus hT y).1 n ≠ (furstenbergLiftMinus hT y).1 n := by
  intro heq; have h1 := congrArg Prod.fst heq
  simp only [furstenbergLiftPlus_val_apply, furstenbergLiftMinus_val_apply] at h1
  generalize furstenbergPartialSum y n = s at h1; fin_cases s <;> cases h1

theorem furstenbergLiftPlus_ne_furstenbergLiftMinus (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    furstenbergLiftPlus hT y ≠ furstenbergLiftMinus hT y := fun h ↦
  furstenbergLiftPlus_val_ne_furstenbergLiftMinus_val hT y 0 (congrArg (fun x ↦ x.1 0) h)

theorem surjective_oneSidedFactorMap_furstenbergProj (hT : ∀ u v, pairShiftRel u v → T u v) :
    Function.Surjective (oneSidedFactorMap (T := T) furstenbergProj furstenbergProj_admissible) :=
  fun y ↦ ⟨furstenbergLiftPlus hT y, by
    have hmem := furstenbergLiftPlus_mem_fiber hT y
    rwa [oneSidedFactorFiber_def, Set.mem_preimage, Set.mem_singleton_iff] at hmem⟩

/-- **Two-point fibre structure (`main.tex`, lines 296–299 & 947–953)**: every fibre over `y`
consists of exactly `{furstenbergLiftPlus hT y, furstenbergLiftMinus hT y}`. -/
theorem oneSidedFactorFiber_furstenbergProj (hT : ∀ u v, T u v ↔ pairShiftRel u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    oneSidedFactorFiber (T := T) furstenbergProj furstenbergProj_admissible y =
      {furstenbergLiftPlus (fun _ _ h ↦ (hT _ _).mpr h) y,
       furstenbergLiftMinus (fun _ _ h ↦ (hT _ _).mpr h) y} := by
  let hT' : ∀ u v, pairShiftRel u v → T u v := fun _ _ h ↦ (hT _ _).mpr h
  ext x; refine ⟨fun hx ↦ ?_, ?_⟩
  · have hstep : ∀ n : ℕ, (x.1 n).1 = (x.1 0).1 + furstenbergPartialSum y n := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        have hadm : (x.1 k).2 = (x.1 (k + 1)).1 := (hT _ _).mp (x.2 k)
        have hproj : (x.1 k).1 + (x.1 k).2 = y.1 k := mem_oneSidedFactorFiber_iff.mp hx k
        rw [← hadm, show (x.1 k).2 = (x.1 k).1 + y.1 k from by
          rw [← hproj, fin2_add_self_add], ih, furstenbergPartialSum_succ, add_assoc]
    have hpair : ∀ n : ℕ, x.1 n =
        ((x.1 0).1 + furstenbergPartialSum y n,
         (x.1 0).1 + furstenbergPartialSum y (n + 1)) := fun n ↦
      Prod.ext (hstep n) (((hT _ _).mp (x.2 n)).trans (hstep (n + 1)))
    have h0 : (x.1 0).1 = 0 ∨ (x.1 0).1 = 1 := by generalize (x.1 0).1 = c; fin_cases c <;> simp
    rcases h0 with hc | hc
    · left; exact Subtype.ext (funext fun n ↦ by rw [hpair n, hc, zero_add, zero_add]; rfl)
    · right; exact Subtype.ext (funext fun n ↦ by
        rw [hpair n, hc, furstenbergLiftMinus_val_apply, add_comm 1, add_comm 1])
  · rintro (rfl | rfl) <;>
      [exact furstenbergLiftPlus_mem_fiber hT' y; exact furstenbergLiftMinus_mem_fiber hT' y]

/-- **Failure of fibre mixing (`main.tex`, lines 946 & 1008)**: `furstenbergProj` is never
fibre mixing because the two configurations in any fibre disagree at every coordinate. -/
theorem not_isFibreMixing_furstenbergProj (hT : ∀ u v, T u v ↔ pairShiftRel u v) :
    ¬ IsFibreMixing (T := T) furstenbergProj furstenbergProj_admissible := by
  let hT' : ∀ u v, pairShiftRel u v → T u v := fun _ _ h ↦ (hT _ _).mpr h
  let y : OneSidedMarkovSpace (FullRel (Fin 2)) := constOneSidedFull 0
  intro hmix
  obtain ⟨m, xHat, hxHat, hpre, htail⟩ := hmix y (furstenbergLiftPlus hT' y)
    (furstenbergLiftMinus hT' y) (furstenbergLiftPlus_mem_fiber hT' y)
    (furstenbergLiftMinus_mem_fiber hT' y) 0
  rw [oneSidedFactorFiber_furstenbergProj hT y] at hxHat
  rcases hxHat with rfl | rfl
  · exact furstenbergLiftPlus_val_ne_furstenbergLiftMinus_val hT' y m (by simpa using htail 0)
  · exact furstenbergLiftPlus_val_ne_furstenbergLiftMinus_val hT' y 0
      (by simpa using (hpre 0 le_rfl).symm)
end Sections

/-! ### 2. Bernoulli Weights and Helper Cylinder-Product Identities -/

/-- `ℝ≥0`-valued Bernoulli(`p`) weight on `Fin 2`: `0 ↦ p`, `1 ↦ 1 - p`. -/
@[expose] def bernoulliWeightNN (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Fin 2) : ℝ≥0 :=
  if a = 0 then ⟨p, hp0⟩ else ⟨1 - p, sub_nonneg.mpr hp1⟩
lemma bernoulliWeightNN_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Fin 2) :
    bernoulliWeightNN p hp0 hp1 a = if a = 0 then ⟨p, hp0⟩ else ⟨1 - p, sub_nonneg.mpr hp1⟩ := rfl
@[simp, grind =] lemma coe_bernoulliWeightNN (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Fin 2) :
    ((bernoulliWeightNN p hp0 hp1 a : ℝ≥0) : ℝ) = if a = 0 then p else 1 - p := by
  rw [bernoulliWeightNN_def]; by_cases h : a = 0 <;> simp [h] <;> rfl

lemma bernoulliWeightNN_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : Fin 2) :
    0 < bernoulliWeightNN p hp0.le hp1.le a := by
  rw [← NNReal.coe_pos, coe_bernoulliWeightNN]; split_ifs <;> linarith

lemma sum_bernoulliWeightNN (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ a : Fin 2, bernoulliWeightNN p hp0 hp1 a = 1 := by
  apply NNReal.coe_injective
  rw [Fin.sum_univ_two, NNReal.coe_add, coe_bernoulliWeightNN, coe_bernoulliWeightNN]; simp

/-- Number of `+1` (`0 : Fin 2`) entries in `w : Fin m → Fin 2` (`M_+(w)` in `main.tex`). -/
@[expose] def wordPlusCount {m : ℕ} (w : Fin m → Fin 2) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ w j = 0).card
lemma wordPlusCount_def {m : ℕ} (w : Fin m → Fin 2) :
    wordPlusCount w = (Finset.univ.filter fun j : Fin m ↦ w j = 0).card := rfl

/-- Number of `-1` (`1 : Fin 2`) entries in `w : Fin m → Fin 2` (`M_-(w)` in `main.tex`). -/
@[expose] def wordMinusCount {m : ℕ} (w : Fin m → Fin 2) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ w j = 1).card
lemma wordMinusCount_def {m : ℕ} (w : Fin m → Fin 2) :
    wordMinusCount w = (Finset.univ.filter fun j : Fin m ↦ w j = 1).card := rfl

/-- Algebraic product-to-power identity `∏ j, p_{w_j} = p^{M_+(w)} (1 - p)^{M_-(w)}`. -/
theorem prod_bernoulliWeightNN_eq_pow_counts (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {m : ℕ} (w : Fin m → Fin 2) :
    ∏ j : Fin m, (bernoulliWeightNN p hp0 hp1 (w j) : ℝ) =
      p ^ wordPlusCount w * (1 - p) ^ wordMinusCount w := by
  simp_rw [coe_bernoulliWeightNN, Finset.prod_ite, Finset.prod_const, wordPlusCount_def,
    wordMinusCount_def]
  rw [Finset.filter_congr (fun j _ ↦ show ¬ w j = 0 ↔ w j = 1 from by
    generalize w j = c; fin_cases c <;> simp)]

/-- `1`-block word partial sum `s₀ = 0`, `s_{i+1} = s_i + w_i` for `w : Fin m → Fin 2`. -/
@[expose] def wordPartialSum {m : ℕ} (w : Fin m → Fin 2) (i : Fin (m + 1)) : Fin 2 :=
  ∑ j : Fin i.1, w ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp i.isLt)⟩
lemma wordPartialSum_def {m : ℕ} (w : Fin m → Fin 2) (i : Fin (m + 1)) :
    wordPartialSum w i =
      ∑ j : Fin i.1, w ⟨j.1, Nat.lt_of_lt_of_le j.isLt (Nat.lt_succ_iff.mp i.isLt)⟩ := rfl
@[simp, grind =] lemma wordPartialSum_zero {m : ℕ} (w : Fin m → Fin 2) :
    wordPartialSum w 0 = 0 := by
  change (∑ j : Fin 0, w ⟨j.1, by omega⟩) = 0; simp
@[simp, grind =] lemma wordPartialSum_succ {m : ℕ} (w : Fin m → Fin 2) (j : Fin m) :
    wordPartialSum w j.succ = wordPartialSum w j.castSucc + w j := by
  simp only [wordPartialSum_def, Fin.val_succ, Fin.sum_univ_castSucc, Fin.val_castSucc,
    Fin.val_last, Fin.eta]

private lemma wordPartialSum_headPrefixWord (y : OneSidedMarkovSpace (FullRel (Fin 2)))
    (n : ℕ) (i : Fin (n + 2)) :
    wordPartialSum (headPrefixWord y n) i = furstenbergPartialSum y i.1 := by
  rcases i with ⟨i, hi⟩; induction i with
  | zero => exact wordPartialSum_zero _
  | succ k ih =>
    have hsucc := wordPartialSum_succ (headPrefixWord y n) ⟨k, by omega⟩
    rw [show (⟨k + 1, hi⟩ : Fin (n + 2)) = (⟨k, by omega⟩ : Fin (n + 1)).succ from rfl, hsucc,
      show (⟨k, by omega⟩ : Fin (n + 1)).castSucc = ⟨k, by omega⟩ from rfl, ih (by omega),
      headPrefixWord_apply]
    exact (furstenbergPartialSum_succ y k).symm

private lemma wordPartialSum_tailPrefixWord (y : OneSidedMarkovSpace (FullRel (Fin 2)))
    (n : ℕ) (i : Fin (n + 1)) :
    wordPartialSum (tailPrefixWord y n) i =
      furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) y) i.1 := by
  rcases i with ⟨i, hi⟩; induction i with
  | zero => exact wordPartialSum_zero _
  | succ k ih =>
    have hsucc := wordPartialSum_succ (tailPrefixWord y n) ⟨k, by omega⟩
    rw [show (⟨k + 1, hi⟩ : Fin (n + 1)) = (⟨k, by omega⟩ : Fin n).succ from rfl, hsucc,
      show (⟨k, by omega⟩ : Fin n).castSucc = ⟨k, by omega⟩ from rfl, ih (by omega),
      tailPrefixWord_apply]
    change furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) y) k + y.1 (k + 1) =
      furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) y) (k + 1)
    rw [furstenbergPartialSum_succ, oneSidedMarkovShift_val_apply]

/-- Positive word lift `j ↦ (s_j, s_{j+1})` of `w : Fin m → Fin 2`. -/
@[expose] def liftWordPlus {m : ℕ} (w : Fin m → Fin 2) : Fin m → Fin 2 × Fin 2 :=
  fun j ↦ (wordPartialSum w j.castSucc, wordPartialSum w j.succ)
lemma liftWordPlus_def {m : ℕ} (w : Fin m → Fin 2) :
    liftWordPlus w = fun j ↦ (wordPartialSum w j.castSucc, wordPartialSum w j.succ) := rfl

/-- Negative word lift `j ↦ (s_j + 1, s_{j+1} + 1)` of `w : Fin m → Fin 2`. -/
@[expose] def liftWordMinus {m : ℕ} (w : Fin m → Fin 2) : Fin m → Fin 2 × Fin 2 :=
  fun j ↦ furstenbergFlipCoord (liftWordPlus w j)
lemma liftWordMinus_def {m : ℕ} (w : Fin m → Fin 2) :
    liftWordMinus w = fun j ↦ furstenbergFlipCoord (liftWordPlus w j) := rfl

private lemma preimage_oneSidedCylinder_furstenbergProj
    {T : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Prop} (hT : ∀ u v, T u v ↔ pairShiftRel u v)
    {m : ℕ} (w : Fin m → Fin 2) :
    oneSidedFactorMap (T := T) furstenbergProj furstenbergProj_admissible ⁻¹'
        oneSidedCylinder (FullRel (Fin 2)) w =
      oneSidedCylinder T (liftWordPlus w) ∪ oneSidedCylinder T (liftWordMinus w) := by
  ext x; simp only [Set.mem_preimage, mem_oneSidedCylinder_iff, oneSidedFactorMap_val_apply,
    Set.mem_union]
  refine ⟨fun hx ↦ ?_, fun hx j ↦ ?_⟩
  · cases m with
    | zero => left; intro j; exact j.elim0
    | succ k =>
      have hrec : ∀ i : Fin (k + 1),
          (x.1 i.1).1 = (x.1 0).1 + wordPartialSum w i.castSucc ∧
          (x.1 i.1).2 = (x.1 0).1 + wordPartialSum w i.succ := by
        intro i; induction i using Fin.induction with
        | zero =>
          have h0 := hx 0; simp only [furstenbergProj_apply, Fin.val_zero] at h0
          refine ⟨by simp, ?_⟩
          rw [Fin.val_zero, show (x.1 0).2 = (x.1 0).1 + w 0 from by rw [← h0, fin2_add_self_add],
            wordPartialSum_succ, Fin.castSucc_zero, wordPartialSum_zero, zero_add]
        | succ i ih =>
          have h1 : (x.1 i.succ.1).1 = (x.1 0).1 + wordPartialSum w i.succ.castSucc :=
            ((hT _ _).mp (x.2 i.1)).symm.trans ih.2
          have hi := hx i.succ; simp only [furstenbergProj_apply] at hi
          refine ⟨h1, ?_⟩
          rw [show (x.1 i.succ.1).2 = (x.1 i.succ.1).1 + w i.succ from by
            rw [← hi, fin2_add_self_add], h1, wordPartialSum_succ, add_assoc]
      have h0 : (x.1 0).1 = 0 ∨ (x.1 0).1 = 1 := by generalize (x.1 0).1 = c; fin_cases c <;> simp
      rcases h0 with hc | hc
      · left; intro j; obtain ⟨h1, h2⟩ := hrec j; rw [hc, zero_add] at h1 h2; exact Prod.ext h1 h2
      · right; intro j; obtain ⟨h1, h2⟩ := hrec j
        rw [hc, add_comm 1] at h1 h2; exact Prod.ext h1 h2
  · rcases hx with h | h
    · rw [h j]; simp only [liftWordPlus, furstenbergProj_apply, wordPartialSum_succ,
        fin2_add_self_add]
    · rw [h j, liftWordMinus, furstenbergProj_furstenbergFlipCoord]
      simp only [liftWordPlus, furstenbergProj_apply, wordPartialSum_succ, fin2_add_self_add]

private lemma disjoint_liftWordPlus_liftWordMinus
    (T : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Prop) {k : ℕ} (w : Fin (k + 1) → Fin 2) :
    Disjoint (oneSidedCylinder T (liftWordPlus w)) (oneSidedCylinder T (liftWordMinus w)) := by
  refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
  have e1 := congrArg Prod.fst (h1 0); have e2 := congrArg Prod.fst (h2 0)
  simp only [liftWordPlus, liftWordMinus, furstenbergFlipCoord_apply, Fin.castSucc_zero,
    wordPartialSum_zero, zero_add] at e1 e2
  rw [e1] at e2; exact Fin.zero_ne_one e2

private lemma map_furstenbergFlip_sftMarkovMeasure
    (P : Matrix.rowStochastic ℝ≥0 (Fin 2 × Fin 2)) (q : PMF (Fin 2 × Fin 2))
    (hT : ∀ u v, P.val.supportRel u v ↔ pairShiftRel u v)
    (hq : ∀ u, q (furstenbergFlipCoord u) = q u)
    (hP : ∀ u v, P.val (furstenbergFlipCoord u) (furstenbergFlipCoord v) = P.val u v) :
    (sftMarkovMeasure P q.toMeasure).map (furstenbergFlip hT) = sftMarkovMeasure P q.toMeasure := by
  let μ := sftMarkovMeasure P q.toMeasure; have _ : IsProbabilityMeasure μ := inferInstance
  refine ext_of_generate_finite (oneSidedCylinders P.val.supportRel)
    generateFrom_oneSidedCylinders (isPiSystem_oneSidedCylinders _) (fun s hs ↦ ?_) (by simp)
  rcases hs with ⟨m, w, rfl⟩
  rw [Measure.map_apply (measurable_furstenbergFlip hT) (measurableSet_oneSidedCylinder _ w)]
  have hpre : furstenbergFlip hT ⁻¹' oneSidedCylinder P.val.supportRel w =
      oneSidedCylinder P.val.supportRel (fun j ↦ furstenbergFlipCoord (w j)) := by
    ext x; simp only [Set.mem_preimage, mem_oneSidedCylinder_iff, furstenbergFlip_val_apply]
    refine ⟨fun h j ↦ ?_, fun h j ↦ by rw [h j, furstenbergFlipCoord_involutive]⟩
    have h' := congrArg furstenbergFlipCoord (h j)
    rwa [furstenbergFlipCoord_involutive] at h'
  rw [hpre]; cases m with
  | zero =>
    rw [show oneSidedCylinder P.val.supportRel (fun j : Fin 0 ↦ furstenbergFlipCoord (w j)) =
        Set.univ by ext x; simp, show oneSidedCylinder P.val.supportRel w = Set.univ by ext x; simp]
  | succ k =>
    rw [← Fin.cons_self_tail w]
    have hcons : (fun j : Fin (k + 1) ↦ furstenbergFlipCoord ((Fin.cons (w 0) (Fin.tail w)) j)) =
        Fin.cons (furstenbergFlipCoord (w 0)) (fun j ↦ furstenbergFlipCoord (Fin.tail w j)) :=
      funext (Fin.cases rfl fun _ ↦ rfl)
    rw [hcons, sftMarkovMeasure_oneSidedCylinder_cons, sftMarkovMeasure_oneSidedCylinder_cons,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hq (w 0)]
    congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : ∀ l : Fin (k + 1),
      Fin.cons (α := fun _ ↦ Fin 2 × Fin 2) (furstenbergFlipCoord (w 0))
        (fun i ↦ furstenbergFlipCoord (Fin.tail w i)) l =
      furstenbergFlipCoord (Fin.cons (w 0) (Fin.tail w) l) := Fin.cases rfl fun _ ↦ rfl
    rw [h1 j.castSucc, h1 j.succ, hP]

/-! ### 3. Abstract Symmetric Fibre Disintegration Lemma -/

/-- Symmetric two-point fibre disintegration `μ_y = (1/2) (δ_{x_y^+} + δ_{x_y^-})`. -/
@[expose] noncomputable def furstenbergDisintegration
    {T : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Prop} (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) : Measure (OneSidedMarkovSpace T) :=
  (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (furstenbergLiftPlus hT y) +
    Measure.dirac (furstenbergLiftMinus hT y))
lemma furstenbergDisintegration_def
    {T : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Prop} (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    furstenbergDisintegration hT y =
      (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (furstenbergLiftPlus hT y) +
        Measure.dirac (furstenbergLiftMinus hT y)) := rfl
@[simp, grind =] lemma furstenbergDisintegration_apply
    {T : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Prop} (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) (s : Set (OneSidedMarkovSpace T)) :
    furstenbergDisintegration hT y s =
      (2 : ℝ≥0∞)⁻¹ * (Measure.dirac (furstenbergLiftPlus hT y) s +
        Measure.dirac (furstenbergLiftMinus hT y) s) := rfl

private lemma integral_furstenbergDisintegration
    {T : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Prop} (hT : ∀ u v, pairShiftRel u v → T u v)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) (f : OneSidedMarkovSpace T → ℝ) :
    ∫ x, f x ∂(furstenbergDisintegration hT y) =
      (2 : ℝ)⁻¹ * (f (furstenbergLiftPlus hT y) + f (furstenbergLiftMinus hT y)) := by
  rw [furstenbergDisintegration_def, integral_smul_measure,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]

/-- Any `furstenbergFlip`-invariant probability measure admits `furstenbergDisintegration` as a
continuous measure disintegration (`main.tex`, lines 956–980 & 1003–1007). -/
theorem isContinuousDisintegration_furstenbergDisintegration_of_map_flip
    {T : (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → Prop} (hT : ∀ u v, T u v ↔ pairShiftRel u v)
    {μ : Measure (OneSidedMarkovSpace T)}
    (hflip : μ.map (furstenbergFlip hT) = μ) :
    IsContinuousDisintegration (T := T) (T' := FullRel (Fin 2))
      furstenbergProj furstenbergProj_admissible μ
      (furstenbergDisintegration fun _ _ h ↦ (hT _ _).mpr h) := by
  let hT' : ∀ u v, pairShiftRel u v → T u v := fun _ _ h ↦ (hT _ _).mpr h
  let μy := furstenbergDisintegration hT'
  let π := oneSidedFactorMap (T := T) furstenbergProj furstenbergProj_admissible
  have hπ_m : Measurable π := measurable_oneSidedFactorMap _ _
  have hplus_m : Measurable (furstenbergLiftPlus hT') :=
    (continuous_furstenbergLiftPlus hT').measurable
  have hminus_m : Measurable (furstenbergLiftMinus hT') :=
    (continuous_furstenbergLiftMinus hT').measurable
  refine isContinuousDisintegration_iff.mpr ⟨isFiberDisintegration_iff.mpr
    ⟨fun y ↦ ⟨by simp [mul_add, ENNReal.inv_two_add_inv_two]⟩, fun y ↦ ?_, fun s hs ↦ ?_,
      fun f hf ↦ ?_⟩, fun f ↦ ?_⟩
  · have hfc := (measurableSet_oneSidedFactorFiber (T := T) furstenbergProj
      furstenbergProj_admissible y).compl
    rw [furstenbergDisintegration_apply, Measure.dirac_apply' _ hfc, Measure.dirac_apply' _ hfc,
      Set.indicator_of_notMem (not_not.mpr (furstenbergLiftPlus_mem_fiber hT' y)),
      Set.indicator_of_notMem (not_not.mpr (furstenbergLiftMinus_mem_fiber hT' y)),
      add_zero, mul_zero]
  · simp only [furstenbergDisintegration_apply, Measure.dirac_apply' _ hs]
    exact ((measurable_const.indicator hs).comp hplus_m |>.add
      ((measurable_const.indicator hs).comp hminus_m)).const_mul _
  · let f₀ := hf.aestronglyMeasurable.mk f
    have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
    have hf_ae : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
    let S₀ := toMeasurable μ {x | f x ≠ f₀ x}
    have hS₀_m : MeasurableSet S₀ := measurableSet_toMeasurable μ _
    have hS₀_zero : μ S₀ = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hf_ae
    have hS₁_zero : μ (S₀ ∪ furstenbergFlip hT ⁻¹' S₀) = 0 := le_antisymm
      ((measure_union_le _ _).trans_eq (by
        rw [← Measure.map_apply (measurable_furstenbergFlip hT) hS₀_m, hflip, hS₀_zero, add_zero]))
      bot_le
    have hpair_x : ∀ x : OneSidedMarkovSpace T,
        (furstenbergLiftPlus hT' (π x) = x ∧
          furstenbergLiftMinus hT' (π x) = furstenbergFlip hT x) ∨
        (furstenbergLiftPlus hT' (π x) = furstenbergFlip hT x ∧
          furstenbergLiftMinus hT' (π x) = x) := by
      intro x
      have hx : x ∈ oneSidedFactorFiber (T := T) furstenbergProj furstenbergProj_admissible (π x) :=
        mem_oneSidedFactorFiber_iff.mpr fun _ ↦ rfl
      rw [oneSidedFactorFiber_furstenbergProj hT (π x)] at hx
      rcases hx with hx_eq | hx_eq
      · left; exact ⟨hx_eq.symm, ((congrArg (furstenbergFlip hT) hx_eq).trans
          (furstenbergFlip_furstenbergLiftPlus hT _)).symm⟩
      · rw [Set.mem_singleton_iff] at hx_eq
        right; exact ⟨((congrArg (furstenbergFlip hT) hx_eq).trans
          (furstenbergFlip_furstenbergLiftMinus hT _)).symm, hx_eq.symm⟩
    have hae_comp : ∀ (g : OneSidedMarkovSpace (FullRel (Fin 2)) → OneSidedMarkovSpace T),
        Measurable g → (∀ x, g (π x) = x ∨ g (π x) = furstenbergFlip hT x) →
        (fun y ↦ f (g y)) =ᵐ[μ.map π] fun y ↦ f₀ (g y) := fun g hg_m hg_eq ↦ by
      refine ae_iff.mpr (measure_mono_null (t := g ⁻¹' S₀)
        (fun y hy ↦ subset_toMeasurable μ {x | f x ≠ f₀ x} hy) ?_)
      rw [Measure.map_apply hπ_m (hg_m hS₀_m)]; refine measure_mono_null (fun x hx ↦ ?_) hS₁_zero
      rcases hg_eq x with h1 | h1 <;> [left; right] <;> simpa [h1] using hx
    have hplus_ae := hae_comp (furstenbergLiftPlus hT') hplus_m
      fun x ↦ (hpair_x x).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
    have hminus_ae := hae_comp (furstenbergLiftMinus hT') hminus_m
      fun x ↦ (hpair_x x).elim (fun h ↦ Or.inr h.2) (fun h ↦ Or.inl h.2)
    have hcomp_ae : (fun y ↦ ∫ x, f x ∂(μy y)) =ᵐ[μ.map π]
        fun y ↦ (2 : ℝ)⁻¹ * (f₀ (furstenbergLiftPlus hT' y) + f₀ (furstenbergLiftMinus hT' y)) := by
      filter_upwards [hplus_ae, hminus_ae] with y hy1 hy2
      rw [integral_furstenbergDisintegration hT' y f, hy1, hy2]
    have hg₀_sm : StronglyMeasurable fun y ↦
        (2 : ℝ)⁻¹ * (f₀ (furstenbergLiftPlus hT' y) + f₀ (furstenbergLiftMinus hT' y)) :=
      ((hf₀_sm.comp_measurable hplus_m).add (hf₀_sm.comp_measurable hminus_m)).const_mul _
    rw [integral_congr_ae hcomp_ae, integral_map hπ_m.aemeasurable hg₀_sm.aestronglyMeasurable]
    have hpt : ∀ x, (2 : ℝ)⁻¹ * (f₀ (furstenbergLiftPlus hT' (π x)) +
          f₀ (furstenbergLiftMinus hT' (π x))) =
        (2 : ℝ)⁻¹ * (f₀ x + f₀ (furstenbergFlip hT x)) := fun x ↦ by
      rcases hpair_x x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [rw [h1, h2]; rw [h1, h2, add_comm]]
    simp_rw [hpt]
    have hf₀_int : Integrable f₀ μ := hf.congr hf_ae
    have hflip_int : Integrable (fun x ↦ f₀ (furstenbergFlip hT x)) μ :=
      (integrable_map_measure hf₀_sm.aestronglyMeasurable
        (measurable_furstenbergFlip hT).aemeasurable).mp (by rwa [hflip])
    rw [integral_const_mul, integral_add hf₀_int hflip_int,
      ← integral_map (measurable_furstenbergFlip hT).aemeasurable hf₀_sm.aestronglyMeasurable,
      hflip, ← two_mul, ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul,
      integral_congr_ae hf_ae.symm]
  · simp_rw [integral_furstenbergDisintegration hT' _ (f : OneSidedMarkovSpace T → ℝ)]
    exact continuous_const.mul ((f.continuous.comp (continuous_furstenbergLiftPlus hT')).add
      (f.continuous.comp (continuous_furstenbergLiftMinus hT')))

/-! ### 4. Blackwell–Furstenberg Example (`§2.3`, `main.tex` lines 282–340) -/

private lemma isProbabilityMeasure_map_factor {A B : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] {T : A → A → Prop} {T' : B → B → Prop}
    (μ : Measure (OneSidedMarkovSpace T)) [IsProbabilityMeasure μ] (π : A → B)
    (hπ : ∀ a a', T a a' → T' (π a) (π a')) :
    IsProbabilityMeasure (μ.map (oneSidedFactorMap π hπ)) :=
  ⟨by rw [Measure.map_apply (measurable_oneSidedFactorMap _ _) .univ, Set.preimage_univ,
    measure_univ]⟩

private lemma measurePreserving_map_factor {A B : Type*} [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace B] {T : A → A → Prop} {T' : B → B → Prop}
    {μ : Measure (OneSidedMarkovSpace T)} (hmp : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (π : A → B) (hπ : ∀ a a', T a a' → T' (π a) (π a')) :
    MeasurePreserving (oneSidedMarkovShift T') (μ.map (oneSidedFactorMap π hπ))
      (μ.map (oneSidedFactorMap π hπ)) :=
  ⟨measurable_oneSidedMarkovShift T', by
    rw [Measure.map_map (measurable_oneSidedMarkovShift T') (measurable_oneSidedFactorMap π hπ),
      show oneSidedMarkovShift T' ∘ oneSidedFactorMap π hπ =
        oneSidedFactorMap π hπ ∘ oneSidedMarkovShift T from
        funext (oneSidedMarkovShift_oneSidedFactorMap π hπ),
      ← Measure.map_map (measurable_oneSidedFactorMap π hπ) (measurable_oneSidedMarkovShift T),
      hmp.map_eq]⟩

private lemma pairShift_isIrreducible (P : Matrix.rowStochastic ℝ≥0 (Fin 2 × Fin 2))
    (hpos : ∀ u v, pairShiftRel u v → 0 < P.val u v) :
    Matrix.rowStochastic.IsIrreducible P := by
  let M := P.val.map (↑· : ℝ≥0 → ℝ)
  have hM_nn : ∀ u v, 0 ≤ M u v := fun _ _ ↦ NNReal.coe_nonneg _
  rw [Matrix.rowStochastic.isIrreducible_iff, Matrix.isIrreducible_iff_exists_pow_pos hM_nn]
  refine fun u v ↦ ⟨2, by norm_num, ?_⟩; rw [sq, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos (NNReal.coe_pos.mpr (hpos u (u.2, v.1) rfl))
    (NNReal.coe_pos.mpr (hpos (u.2, v.1) v rfl))) (Finset.single_le_sum
    (fun k _ ↦ mul_nonneg (hM_nn u k) (hM_nn k v)) (Finset.mem_univ (u.2, v.1)))

/-- Markov transition matrix on `Fin 2 × Fin 2` for the 2-block chain `(X_n, X_{n+1})` of an
i.i.d. Bernoulli(`p`) process. -/
@[expose] noncomputable def furstenbergMarkovMatrix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Matrix.rowStochastic ℝ≥0 (Fin 2 × Fin 2) :=
  ⟨Matrix.of fun u v ↦ if u.2 = v.1 then bernoulliWeightNN p hp0 hp1 v.2 else 0,
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun u ↦ by
      rw [Fintype.sum_prod_type]; simp only [Matrix.of_apply]
      rw [Finset.sum_eq_single u.2 (fun a _ ha ↦ by simp [ha.symm]) (by simp)]
      simp only [↓reduceIte]; exact sum_bernoulliWeightNN p hp0 hp1⟩⟩
lemma furstenbergMarkovMatrix_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (furstenbergMarkovMatrix p hp0 hp1).val =
      Matrix.of fun u v ↦ if u.2 = v.1 then bernoulliWeightNN p hp0 hp1 v.2 else 0 := rfl
@[simp, grind =] lemma furstenbergMarkovMatrix_val_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u v : Fin 2 × Fin 2) :
    (furstenbergMarkovMatrix p hp0 hp1).val u v =
      if u.2 = v.1 then bernoulliWeightNN p hp0 hp1 v.2 else 0 := rfl

theorem furstenbergMarkovMatrix_supportRel_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (u v : Fin 2 × Fin 2) :
    (furstenbergMarkovMatrix p hp0.le hp1.le).val.supportRel u v ↔ pairShiftRel u v := by
  rw [Matrix.supportRel_iff, furstenbergMarkovMatrix_val_apply, pairShiftRel_iff]
  by_cases huv : u.2 = v.1
  · simp [huv, (bernoulliWeightNN_pos hp0 hp1 v.2).ne']
  · simp [huv]

theorem furstenbergMarkovMatrix_isIrreducible {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Matrix.rowStochastic.IsIrreducible (furstenbergMarkovMatrix p hp0.le hp1.le) :=
  pairShift_isIrreducible _ fun u v huv ↦ by
    rw [furstenbergMarkovMatrix_val_apply, ite_eq_left (pairShiftRel_iff.mp huv)]
    exact bernoulliWeightNN_pos hp0 hp1 v.2

/-- Product stationary PMF `(a, b) ↦ p_a p_b` for `furstenbergMarkovMatrix`. -/
@[expose] noncomputable def furstenbergStationaryPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun u : Fin 2 × Fin 2 ↦
    ((bernoulliWeightNN p hp0 hp1 u.1 * bernoulliWeightNN p hp0 hp1 u.2 : ℝ≥0) : ℝ≥0∞)) (by
      norm_cast; rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_bernoulliWeightNN, mul_one, sum_bernoulliWeightNN])
@[simp, grind =] lemma furstenbergStationaryPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : Fin 2 × Fin 2) :
    furstenbergStationaryPMF p hp0 hp1 u =
      ((bernoulliWeightNN p hp0 hp1 u.1 * bernoulliWeightNN p hp0 hp1 u.2 : ℝ≥0) : ℝ≥0∞) := rfl

theorem invariant_furstenbergStationaryPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (toKernel (furstenbergMarkovMatrix p hp0 hp1)).Invariant
      (furstenbergStationaryPMF p hp0 hp1).toMeasure := by
  rw [invariant_toKernel_toMeasure_iff_vecMul]; ext v
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, furstenbergStationaryPMF_apply,
    ENNReal.toNNReal_coe, furstenbergMarkovMatrix_val_apply]
  have hrow : ∀ a : Fin 2, ∑ b : Fin 2,
      bernoulliWeightNN p hp0 hp1 a * bernoulliWeightNN p hp0 hp1 b *
        (if b = v.1 then bernoulliWeightNN p hp0 hp1 v.2 else 0) =
      bernoulliWeightNN p hp0 hp1 a *
        (bernoulliWeightNN p hp0 hp1 v.1 * bernoulliWeightNN p hp0 hp1 v.2) := fun a ↦ by
    rw [Finset.sum_eq_single v.1 (fun b _ hb ↦ by simp [hb]) (by simp)]; simp [mul_assoc]
  simp_rw [hrow, ← Finset.sum_mul, sum_bernoulliWeightNN, one_mul]

/-- The stationary SFT Markov measure `μ` of the 2-block Bernoulli(`p`) process. -/
@[expose] noncomputable def furstenbergMarkovMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (OneSidedMarkovSpace (furstenbergMarkovMatrix p hp0 hp1).val.supportRel) :=
  sftMarkovMeasure (furstenbergMarkovMatrix p hp0 hp1)
    (furstenbergStationaryPMF p hp0 hp1).toMeasure
lemma furstenbergMarkovMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    furstenbergMarkovMeasure p hp0 hp1 = sftMarkovMeasure (furstenbergMarkovMatrix p hp0 hp1)
      (furstenbergStationaryPMF p hp0 hp1).toMeasure := rfl
lemma isProbabilityMeasure_furstenbergMarkovMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (furstenbergMarkovMeasure p hp0 hp1) := by
  rw [furstenbergMarkovMeasure_def]; infer_instance

/-- The factor measure `ν = μ ∘ π⁻¹` of `furstenbergMarkovMeasure` under `furstenbergProj`. -/
@[expose] noncomputable def furstenbergFactorMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (OneSidedMarkovSpace (FullRel (Fin 2))) :=
  (furstenbergMarkovMeasure p hp0 hp1).map
    (oneSidedFactorMap furstenbergProj furstenbergProj_admissible)
lemma furstenbergFactorMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    furstenbergFactorMeasure p hp0 hp1 = (furstenbergMarkovMeasure p hp0 hp1).map
      (oneSidedFactorMap furstenbergProj furstenbergProj_admissible) := rfl
lemma isProbabilityMeasure_furstenbergFactorMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (furstenbergFactorMeasure p hp0 hp1) :=
  have _ := isProbabilityMeasure_furstenbergMarkovMeasure p hp0 hp1
  isProbabilityMeasure_map_factor _ _ _
lemma measurePreserving_furstenbergFactorMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MeasurePreserving (oneSidedMarkovShift (FullRel (Fin 2)))
      (furstenbergFactorMeasure p hp0 hp1) (furstenbergFactorMeasure p hp0 hp1) :=
  measurePreserving_map_factor (measurePreserving_oneSidedMarkovShift_sftMarkovMeasure
    (invariant_furstenbergStationaryPMF p hp0 hp1)) _ _

private lemma furstenbergMarkovMeasure_real_liftWord_aux {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (t : Fin (k + 2) → Fin 2) :
    (furstenbergMarkovMeasure p hp0 hp1).real
        (oneSidedCylinder (furstenbergMarkovMatrix p hp0 hp1).val.supportRel
          (fun j : Fin (k + 1) ↦ (t j.castSucc, t j.succ))) =
      ∏ i : Fin (k + 2), (bernoulliWeightNN p hp0 hp1 (t i) : ℝ) := by
  let u : Fin (k + 1) → Fin 2 × Fin 2 := fun j ↦ (t j.castSucc, t j.succ)
  change (furstenbergMarkovMeasure p hp0 hp1).real
      (oneSidedCylinder (furstenbergMarkovMatrix p hp0 hp1).val.supportRel u) = _
  rw [furstenbergMarkovMeasure_def, ← Fin.cons_self_tail u,
    sftMarkovMeasure_real_oneSidedCylinder_cons, Fin.cons_self_tail, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    furstenbergStationaryPMF_apply, ENNReal.coe_toReal, NNReal.coe_mul]
  have hprod : ∏ j : Fin k,
      ((furstenbergMarkovMatrix p hp0 hp1).val (u j.castSucc) (u j.succ) : ℝ) =
      ∏ j : Fin k, (bernoulliWeightNN p hp0 hp1 (t j.succ.succ) : ℝ) :=
    Finset.prod_congr rfl fun j _ ↦ by
      simp only [u, furstenbergMarkovMatrix_val_apply, Fin.castSucc_succ, ite_true]
  rw [show u 0 = (t 0, t 1) from rfl, hprod, Fin.prod_univ_succ, Fin.prod_univ_succ, mul_assoc]; rfl

/-- Exact cylinder measure formula (`main.tex`, lines 309–316) for `furstenbergFactorMeasure`. -/
theorem furstenbergFactorMeasure_real_oneSidedCylinder {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ} (w : Fin (k + 1) → Fin 2) :
    (furstenbergFactorMeasure p hp0.le hp1.le).real (oneSidedCylinder (FullRel (Fin 2)) w) =
      (∏ i : Fin (k + 2), (bernoulliWeightNN p hp0.le hp1.le (wordPartialSum w i) : ℝ)) +
        (∏ i : Fin (k + 2), (bernoulliWeightNN p hp0.le hp1.le (wordPartialSum w i + 1) : ℝ)) := by
  let μ := furstenbergMarkovMeasure p hp0.le hp1.le
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_furstenbergMarkovMeasure p hp0.le hp1.le
  rw [furstenbergFactorMeasure_def, Measure.real,
    Measure.map_apply (measurable_oneSidedFactorMap _ _) (measurableSet_oneSidedCylinder _ w),
    preimage_oneSidedCylinder_furstenbergProj (furstenbergMarkovMatrix_supportRel_iff hp0 hp1),
    measure_union (disjoint_liftWordPlus_liftWordMinus _ w) (measurableSet_oneSidedCylinder _ _),
    ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
  have h1 : μ.real (oneSidedCylinder _ (liftWordPlus w)) =
      ∏ i : Fin (k + 2), (bernoulliWeightNN p hp0.le hp1.le (wordPartialSum w i) : ℝ) := by
    dsimp only [μ]; rw [liftWordPlus_def]
    exact furstenbergMarkovMeasure_real_liftWord_aux hp0.le hp1.le (wordPartialSum w)
  have h2 : μ.real (oneSidedCylinder _ (liftWordMinus w)) =
      ∏ i : Fin (k + 2), (bernoulliWeightNN p hp0.le hp1.le (wordPartialSum w i + 1) : ℝ) := by
    dsimp only [μ]; rw [liftWordMinus_def, liftWordPlus_def]; simp_rw [furstenbergFlipCoord_apply]
    exact furstenbergMarkovMeasure_real_liftWord_aux hp0.le hp1.le
      (fun i ↦ wordPartialSum w i + 1)
  change μ.real (oneSidedCylinder _ (liftWordPlus w)) +
      μ.real (oneSidedCylinder _ (liftWordMinus w)) = _
  rw [h1, h2]

private lemma furstenbergFactorMeasure_tail_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 1 ≤ n) (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    0 < (furstenbergFactorMeasure p hp0.le hp1.le).real
      (oneSidedMarkovShift (FullRel (Fin 2)) ⁻¹'
        oneSidedCylinder (FullRel (Fin 2)) (tailPrefixWord y n)) := by
  have hmp := measurePreserving_furstenbergFactorMeasure p hp0.le hp1.le
  rw [Measure.real, hmp.measure_preimage (measurableSet_oneSidedCylinder _ _).nullMeasurableSet]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change 0 < (furstenbergFactorMeasure p hp0.le hp1.le).real
    (oneSidedCylinder (FullRel (Fin 2)) (tailPrefixWord y (m + 1)))
  rw [furstenbergFactorMeasure_real_oneSidedCylinder hp0 hp1]
  have hp := fun t : Fin (m + 2) → Fin 2 ↦ Finset.prod_pos fun i (_ : i ∈ Finset.univ) ↦
    NNReal.coe_pos.mpr (bernoulliWeightNN_pos hp0 hp1 (t i))
  linarith [hp (fun i ↦ wordPartialSum (tailPrefixWord y (m + 1)) i),
    hp (fun i ↦ wordPartialSum (tailPrefixWord y (m + 1)) i + 1)]

/-- **Explicit finite-horizon conditional probability (`main.tex`, lines 320–324)** for
`furstenbergFactorMeasure` at `n ≥ 1`. -/
theorem finiteHorizonCondProb_furstenbergFactorMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 1 ≤ n) (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    let t := furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) y)
    let A := ∏ i : Fin (n + 1), (bernoulliWeightNN p hp0.le hp1.le (t i.1) : ℝ)
    let B := ∏ i : Fin (n + 1), (bernoulliWeightNN p hp0.le hp1.le (t i.1 + 1) : ℝ)
    finiteHorizonCondProb (furstenbergFactorMeasure p hp0.le hp1.le) n y =
      if y.1 0 = 0 then (p * A + (1 - p) * B) / (A + B)
      else (p * B + (1 - p) * A) / (A + B) := by
  intro t A B
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [finiteHorizonCondProb_eq_div_tail
      (measurePreserving_furstenbergFactorMeasure p hp0.le hp1.le),
    furstenbergFactorMeasure_real_oneSidedCylinder hp0 hp1 (headPrefixWord y (m + 1)),
    furstenbergFactorMeasure_real_oneSidedCylinder hp0 hp1 (tailPrefixWord y (m + 1))]
  have hnum1 : (∏ i : Fin (m + 3), (bernoulliWeightNN p hp0.le hp1.le
      (wordPartialSum (headPrefixWord y (m + 1)) i) : ℝ)) =
      p * ∏ i : Fin (m + 2), (bernoulliWeightNN p hp0.le hp1.le (y.1 0 + t i.1) : ℝ) := by
    simp_rw [wordPartialSum_headPrefixWord y (m + 1)]
    rw [Fin.prod_univ_succ, Fin.val_zero, furstenbergPartialSum_zero]
    simp only [coe_bernoulliWeightNN, ↓reduceIte]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Fin.val_succ, furstenbergPartialSum_shift y i.1]
  have hnum2 : (∏ i : Fin (m + 3), (bernoulliWeightNN p hp0.le hp1.le
      (wordPartialSum (headPrefixWord y (m + 1)) i + 1) : ℝ)) =
      (1 - p) * ∏ i : Fin (m + 2),
        (bernoulliWeightNN p hp0.le hp1.le (y.1 0 + t i.1 + 1) : ℝ) := by
    simp_rw [wordPartialSum_headPrefixWord y (m + 1)]
    rw [Fin.prod_univ_succ, Fin.val_zero, furstenbergPartialSum_zero]
    simp only [coe_bernoulliWeightNN, zero_add, one_ne_zero, ↓reduceIte]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Fin.val_succ, furstenbergPartialSum_shift y i.1]
  simp_rw [wordPartialSum_tailPrefixWord y (m + 1), hnum1, hnum2]
  by_cases hy0 : y.1 0 = 0
  · simp only [hy0, zero_add, ↓reduceIte, A, B, t]
  · have hy1 : y.1 0 = 1 := by generalize y.1 0 = c at hy0 ⊢; fin_cases c <;> simp_all
    have hadd1 : ∀ c : Fin 2, 1 + c = c + 1 := fun c ↦ add_comm 1 c
    have hadd2 : ∀ c : Fin 2, c + 1 + 1 = c := fun c ↦ by fin_cases c <;> rfl
    simp only [hy1, hadd1, hadd2, A, B, t, one_ne_zero, ↓reduceIte]

private lemma tendsto_cond_ratio_zero {α β c q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (K : ℕ) (f : ℕ → ℝ) (hf : ∀ n ≥ K, f n = (α + β * (c * q ^ (n + 1 - K))) /
      (1 + c * q ^ (n + 1 - K))) :
    Tendsto f atTop (𝓝 α) := by
  have hpow_idx : Tendsto (fun n : ℕ ↦ n + 1 - K) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun m ↦ ⟨m + K, fun n hn ↦ by omega⟩
  have hq_lim : Tendsto (fun n : ℕ ↦ c * q ^ (n + 1 - K)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hpow_idx).const_mul c
  have hlim : Tendsto (fun n : ℕ ↦ (α + β * (c * q ^ (n + 1 - K))) /
      (1 + c * q ^ (n + 1 - K))) atTop (𝓝 α) := by
    have hnum := (tendsto_const_nhds (x := α)).add (hq_lim.const_mul β)
    have hdiv := hnum.div ((tendsto_const_nhds (x := (1 : ℝ))).add hq_lim) (by norm_num)
    rw [add_zero, mul_zero, add_zero, div_one] at hdiv; exact hdiv
  exact hlim.congr' (Filter.eventually_atTop.mpr ⟨K, fun n hn ↦ (hf n hn).symm⟩)

private def furstenbergConstTail (z : OneSidedMarkovSpace (FullRel (Fin 2))) (K : ℕ) (b : Fin 2) :
    OneSidedMarkovSpace (FullRel (Fin 2)) :=
  ⟨fun k ↦ if k < K then z.1 k else if k = K then
    furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) z) (K - 1) + b else 0,
    fun _ ↦ trivial⟩

private lemma furstenbergConstTail_agrees {z : OneSidedMarkovSpace (FullRel (Fin 2))}
    {N K : ℕ} (hNK : N ≤ K) (b : Fin 2) :
    OneSidedAgreesUpTo N (furstenbergConstTail z K b) z := fun k hk ↦ by
  change (if k < K then z.1 k else _) = z.1 k; rw [ite_eq_left (lt_of_lt_of_le hk hNK)]

private lemma furstenbergConstTail_partialSum (z : OneSidedMarkovSpace (FullRel (Fin 2)))
    {K : ℕ} (hK1 : 1 ≤ K) (b : Fin 2) {i : ℕ} (hi : K ≤ i) :
    furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) (furstenbergConstTail z K b)) i =
      b := by
  have htail : furstenbergPartialSum
      (oneSidedMarkovShift (FullRel (Fin 2)) (furstenbergConstTail z K b)) (K - 1) =
      furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) z) (K - 1) :=
    furstenbergPartialSum_congr fun j hj ↦ by
      change (if j + 1 < K then z.1 (j + 1) else _) = z.1 (j + 1); rw [ite_eq_left (by omega)]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hi
  induction d with
  | zero =>
    have hKeq : (K - 1) + 1 = K := Nat.sub_add_cancel hK1
    rw [Nat.zero_add, show furstenbergPartialSum
        (oneSidedMarkovShift (FullRel (Fin 2)) (furstenbergConstTail z K b)) K =
      furstenbergPartialSum
        (oneSidedMarkovShift (FullRel (Fin 2)) (furstenbergConstTail z K b)) ((K - 1) + 1) by
      rw [hKeq], furstenbergPartialSum_succ, htail]
    change _ + (if (K - 1) + 1 < K then _ else if (K - 1) + 1 = K then _ else 0) = b
    rw [hKeq, ite_eq_right (lt_irrefl K), ite_eq_left rfl, ← add_assoc]
    exact (show ∀ c : Fin 2, c + c + b = b from fun c ↦ by fin_cases c <;> simp) _
  | succ r ih =>
    rw [show (r + 1) + K = (r + K) + 1 by omega, furstenbergPartialSum_succ, ih (by omega)]
    change b + (if r + K + 1 < K then _ else if r + K + 1 = K then _ else 0) = b
    rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

private lemma furstenberg_cond_tendsto_constTail {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {K : ℕ} (hK1 : 1 ≤ K) (y : OneSidedMarkovSpace (FullRel (Fin 2))) (b : Fin 2)
    (hc : ∀ i ≥ K, furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) y) i = b)
    (L : ℝ)
    (hdir : ((bernoulliWeightNN p hp0.le hp1.le (b + 1) : ℝ) <
      (bernoulliWeightNN p hp0.le hp1.le b : ℝ) ∧
        L = if y.1 0 = 0 then p else 1 - p) ∨
      ((bernoulliWeightNN p hp0.le hp1.le b : ℝ) <
        (bernoulliWeightNN p hp0.le hp1.le (b + 1) : ℝ) ∧
        L = if y.1 0 = 0 then 1 - p else p)) :
    Tendsto (finiteHorizonCondProb (furstenbergFactorMeasure p hp0.le hp1.le) · y)
      atTop (𝓝 L) := by
  let g : ℕ → ℝ := fun i ↦
    (bernoulliWeightNN p hp0.le hp1.le
      (furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) y) i + 1) : ℝ) /
    (bernoulliWeightNN p hp0.le hp1.le
      (furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) y) i) : ℝ)
  let A : ℕ → ℝ := fun n ↦ ∏ i : Fin (n + 1), (bernoulliWeightNN p hp0.le hp1.le
    (furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) y) i.1) : ℝ)
  let B : ℕ → ℝ := fun n ↦ ∏ i : Fin (n + 1), (bernoulliWeightNN p hp0.le hp1.le
    (furstenbergPartialSum (oneSidedMarkovShift (FullRel (Fin 2)) y) i.1 + 1) : ℝ)
  have hpos_b : ∀ x, 0 < (bernoulliWeightNN p hp0.le hp1.le x : ℝ) :=
    fun x ↦ NNReal.coe_pos.mpr (bernoulliWeightNN_pos hp0 hp1 x)
  have hBA : ∀ n ≥ K, B n / A n = (∏ i : Fin K, g i.1) *
      ((bernoulliWeightNN p hp0.le hp1.le (b + 1) : ℝ) /
        (bernoulliWeightNN p hp0.le hp1.le b : ℝ)) ^ (n + 1 - K) := fun n hn ↦ by
    rw [show B n / A n = ∏ i : Fin (n + 1), g i.1 from by
        dsimp [A, B, g]; rw [← Finset.prod_div_distrib],
      Fin.prod_univ_eq_prod_range g (n + 1),
      ← Finset.prod_range_mul_prod_Ico g (by omega : K ≤ n + 1), ← Fin.prod_univ_eq_prod_range g K]
    have hcongr : ∏ i ∈ Finset.Ico K (n + 1), g i = ∏ _ ∈ Finset.Ico K (n + 1),
        ((bernoulliWeightNN p hp0.le hp1.le (b + 1) : ℝ) /
          (bernoulliWeightNN p hp0.le hp1.le b : ℝ)) :=
      Finset.prod_congr rfl fun i hi ↦ by simp [g, hc i (Finset.mem_Ico.mp hi).1]
    rw [hcongr, Finset.prod_const, Nat.card_Ico]
  rcases hdir with ⟨hlt, rfl⟩ | ⟨hgt, rfl⟩
  · refine tendsto_cond_ratio_zero (β := if y.1 0 = 0 then 1 - p else p) (c := ∏ i : Fin K, g i.1)
      (div_nonneg (hpos_b _).le (hpos_b _).le) ((div_lt_one (hpos_b b)).mpr hlt) K _ fun n hn ↦ ?_
    rw [finiteHorizonCondProb_furstenbergFactorMeasure hp0 hp1 (le_trans hK1 hn) y]
    have hA : A n ≠ 0 := (Finset.prod_pos fun _ _ ↦ hpos_b _).ne'
    change (if y.1 0 = 0 then (p * A n + (1 - p) * B n) / (A n + B n) else
      (p * B n + (1 - p) * A n) / (A n + B n)) = _
    rw [← hBA n hn]; split_ifs <;> field_simp [hA]; ring
  · refine tendsto_cond_ratio_zero (β := if y.1 0 = 0 then p else 1 - p)
      (c := (∏ i : Fin K, g i.1)⁻¹) (div_nonneg (hpos_b _).le (hpos_b _).le)
      ((div_lt_one (hpos_b (b + 1))).mpr hgt) K _ fun n hn ↦ ?_
    rw [finiteHorizonCondProb_furstenbergFactorMeasure hp0 hp1 (le_trans hK1 hn) y]
    have hB : B n ≠ 0 := (Finset.prod_pos fun _ _ ↦ hpos_b _).ne'
    have hr : A n / B n = (∏ i : Fin K, g i.1)⁻¹ * ((bernoulliWeightNN p hp0.le hp1.le b : ℝ) /
        (bernoulliWeightNN p hp0.le hp1.le (b + 1) : ℝ)) ^ (n + 1 - K) := by
      rw [← inv_div (B n) (A n), hBA n hn, mul_inv, ← inv_pow, inv_div]
    change (if y.1 0 = 0 then (p * A n + (1 - p) * B n) / (A n + B n) else
      (p * B n + (1 - p) * A n) / (A n + B n)) = _
    rw [← hr]; split_ifs <;> field_simp [hB] <;> ring

private lemma furstenberg_cond_tendsto {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hp_half : p ≠ 1 / 2)
    (z : OneSidedMarkovSpace (FullRel (Fin 2))) (N : ℕ) :
    ∃ yHi yLo : OneSidedMarkovSpace (FullRel (Fin 2)),
      OneSidedAgreesUpTo N yHi z ∧ OneSidedAgreesUpTo N yLo z ∧
      Tendsto (finiteHorizonCondProb (furstenbergFactorMeasure p hp0.le hp1.le) · yHi)
        atTop (𝓝 (max p (1 - p))) ∧
      Tendsto (finiteHorizonCondProb (furstenbergFactorMeasure p hp0.le hp1.le) · yLo)
        atTop (𝓝 (min p (1 - p))) := by
  let K : ℕ := max N 1; have hK1 : 1 ≤ K := le_max_right N 1
  let yZero := furstenbergConstTail z K 0; let yOne := furstenbergConstTail z K 1
  have ha0 : OneSidedAgreesUpTo N yZero z := furstenbergConstTail_agrees (le_max_left N 1) 0
  have ha1 : OneSidedAgreesUpTo N yOne z := furstenbergConstTail_agrees (le_max_left N 1) 1
  have hy0 : yZero.1 0 = z.1 0 := furstenbergConstTail_agrees hK1 0 0 Nat.zero_lt_one
  have hy1 : yOne.1 0 = z.1 0 := furstenbergConstTail_agrees hK1 1 0 Nat.zero_lt_one
  have hboth : Tendsto (finiteHorizonCondProb (furstenbergFactorMeasure p hp0.le hp1.le) · yZero)
        atTop (𝓝 (if z.1 0 = 0 then max p (1 - p) else min p (1 - p))) ∧
      Tendsto (finiteHorizonCondProb (furstenbergFactorMeasure p hp0.le hp1.le) · yOne)
        atTop (𝓝 (if z.1 0 = 0 then min p (1 - p) else max p (1 - p))) := by
    rcases lt_or_gt_of_ne hp_half with hp_lt | hp_gt
    · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      refine ⟨?_, ?_⟩
      · simpa [hy0] using furstenberg_cond_tendsto_constTail hp0 hp1 hK1 yZero 0
          (fun _ ↦ furstenbergConstTail_partialSum z hK1 0) _ (Or.inr ⟨by simp; linarith, rfl⟩)
      · simpa [hy1] using furstenberg_cond_tendsto_constTail hp0 hp1 hK1 yOne 1
          (fun _ ↦ furstenbergConstTail_partialSum z hK1 1) _ (Or.inl ⟨by simp; linarith, rfl⟩)
    · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      refine ⟨?_, ?_⟩
      · simpa [hy0] using furstenberg_cond_tendsto_constTail hp0 hp1 hK1 yZero 0
          (fun _ ↦ furstenbergConstTail_partialSum z hK1 0) _ (Or.inl ⟨by simp; linarith, rfl⟩)
      · simpa [hy1] using furstenberg_cond_tendsto_constTail hp0 hp1 hK1 yOne 1
          (fun _ ↦ furstenbergConstTail_partialSum z hK1 1) _ (Or.inr ⟨by simp; linarith, rfl⟩)
  by_cases hz0 : z.1 0 = 0
  · simp only [hz0, ↓reduceIte] at hboth; exact ⟨yZero, yOne, ha0, ha1, hboth.1, hboth.2⟩
  · simp only [hz0, ↓reduceIte] at hboth; exact ⟨yOne, yZero, ha1, ha0, hboth.2, hboth.1⟩

/-- **Blackwell–Furstenberg theorem (`§2.3`, `main.tex`, lines 282–338)**: for `p ∈ (0, 1) \ {1/2}`,
every configuration `y` is an `IsBadConfiguration` for `furstenbergFactorMeasure p`. -/
theorem forall_isBadConfiguration_furstenbergFactorMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_half : p ≠ 1 / 2) (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    IsBadConfiguration (furstenbergFactorMeasure p hp0.le hp1.le) y := by
  let c : ℝ := |2 * p - 1| / 2
  have hc_pos : 0 < c := div_pos (abs_pos.mpr fun h ↦ hp_half (by linarith)) two_pos
  refine ⟨c, hc_pos, fun n₀ ↦ ?_⟩
  obtain ⟨yHi, yLo, hHi, hLo, htHi, htLo⟩ := furstenberg_cond_tendsto hp0 hp1 hp_half y (n₀ + 1)
  have hgap_val : max p (1 - p) - min p (1 - p) = 2 * c := by
    rcases lt_or_gt_of_ne hp_half with hlt | hgt
    · rw [max_eq_right (by linarith), min_eq_left (by linarith), show c = (1 - 2 * p) / 2 by
        simp [c, abs_of_neg (by linarith : 2 * p - 1 < 0)]]; ring
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), show c = (2 * p - 1) / 2 by
        simp [c, abs_of_pos (by linarith : 0 < 2 * p - 1)]]; ring
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((htHi.sub htLo).eventually (le_mem_nhds (by linarith : c < max p (1 - p) - min p (1 - p))))
  let n : ℕ := max M (n₀ + 1)
  have hn_eq : n₀ + (n - n₀) = n := Nat.add_sub_of_le ((Nat.le_succ n₀).trans (le_max_right M _))
  have hn1 : 1 ≤ n := (Nat.succ_pos n₀).trans_le (le_max_right M _)
  refine ⟨yHi, yLo, hHi, hLo, n - n₀, ?_⟩
  rw [hn_eq]
  exact ⟨furstenbergFactorMeasure_tail_pos hp0 hp1 hn1 yHi,
    furstenbergFactorMeasure_tail_pos hp0 hp1 hn1 yLo, hM n (le_max_left M _)⟩

/-- **Blackwell–Furstenberg non-$g$-measure conclusion (`§2.3`, `main.tex`, lines 284 & 338)**:
for `p ∈ (0, 1) \ {1/2}`, `furstenbergFactorMeasure p` is not a $g$-measure. -/
theorem not_isSomeGMeasure_furstenbergFactorMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp_half : p ≠ 1 / 2) :
    ¬ IsSomeGMeasure (FullRel (Fin 2)) (furstenbergFactorMeasure p hp0.le hp1.le) :=
  not_isSomeGMeasure_of_exists_isBadConfiguration
    ⟨constOneSidedFull 0, forall_isBadConfiguration_furstenbergFactorMeasure hp0 hp1 hp_half _⟩

/-! ### 5. Bernoulli Reference Chain and Exceptional `p = 1/2` (`§5`, lines 955–980) -/

/-- Row-stochastic i.i.d. Bernoulli(`p`) transition matrix on `Fin 2`. -/
@[expose] noncomputable def bernoulliMarkovMatrix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Matrix.rowStochastic ℝ≥0 (Fin 2) :=
  ⟨Matrix.of fun _ b ↦ bernoulliWeightNN p hp0 hp1 b,
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun _ ↦ by
      simp only [Matrix.of_apply]; exact sum_bernoulliWeightNN p hp0 hp1⟩⟩
lemma bernoulliMarkovMatrix_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliMarkovMatrix p hp0 hp1).val = Matrix.of fun _ b ↦ bernoulliWeightNN p hp0 hp1 b := rfl
@[simp, grind =] lemma bernoulliMarkovMatrix_val_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a b : Fin 2) :
    (bernoulliMarkovMatrix p hp0 hp1).val a b = bernoulliWeightNN p hp0 hp1 b := rfl

/-- Bernoulli(`p`) stationary PMF on `Fin 2`. -/
@[expose] noncomputable def bernoulliStationaryPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin 2) :=
  PMF.ofFintype (fun a ↦ (bernoulliWeightNN p hp0 hp1 a : ℝ≥0∞))
    (by norm_cast; exact sum_bernoulliWeightNN p hp0 hp1)
@[simp, grind =] lemma bernoulliStationaryPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a : Fin 2) :
    bernoulliStationaryPMF p hp0 hp1 a = (bernoulliWeightNN p hp0 hp1 a : ℝ≥0∞) := rfl

theorem invariant_bernoulliStationaryPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (toKernel (bernoulliMarkovMatrix p hp0 hp1)).Invariant
      (bernoulliStationaryPMF p hp0 hp1).toMeasure := by
  rw [invariant_toKernel_toMeasure_iff_vecMul]; ext b
  simp only [Matrix.vecMul, dotProduct, bernoulliStationaryPMF_apply, ENNReal.toNNReal_coe,
    bernoulliMarkovMatrix_val_apply, ← Finset.sum_mul, sum_bernoulliWeightNN, one_mul]

/-- Constant-`1`-coordinate Bernoulli(`p`) $g$-function `y ↦ p` (`y₀ = 0`) or `1 - p` (`y₀ = 1`). -/
@[expose] def bernoulliGFunction (p : ℝ) (y : OneSidedMarkovSpace (FullRel (Fin 2))) : ℝ :=
  if y.1 0 = 0 then p else 1 - p
lemma bernoulliGFunction_def (p : ℝ) (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    bernoulliGFunction p y = if y.1 0 = 0 then p else 1 - p := rfl
@[simp, grind =] lemma bernoulliGFunction_apply (p : ℝ)
    (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    bernoulliGFunction p y = if y.1 0 = 0 then p else 1 - p := rfl

theorem isGFunction_bernoulliGFunction {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsGFunction (FullRel (Fin 2)) (bernoulliGFunction p) := by
  refine ⟨(continuous_of_discreteTopology (f := fun c : Fin 2 ↦ if c = 0 then p else 1 - p)).comp
    ((continuous_apply 0).comp continuous_subtype_val), fun y ↦ ?_, fun z ↦ ?_⟩
  · rw [bernoulliGFunction_apply]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  · rw [sftBranchTransferOp_def, Fin.sum_univ_two, mul_one, mul_one,
      branchWeight_of_mem (show z ∈ oneSidedBranchDomain (FullRel (Fin 2)) 0 from trivial),
      branchWeight_of_mem (show z ∈ oneSidedBranchDomain (FullRel (Fin 2)) 1 from trivial),
      oneSidedInverseBranch_of_mem (show z ∈ oneSidedBranchDomain (FullRel (Fin 2)) 0 from trivial),
      oneSidedInverseBranch_of_mem (show z ∈ oneSidedBranchDomain (FullRel (Fin 2)) 1 from trivial),
      bernoulliGFunction_apply, bernoulliGFunction_apply, oneSidedMarkovCons_val_zero,
      oneSidedMarkovCons_val_zero]
    simp

/-- Any shift-invariant probability measure on `OneSidedMarkovSpace (FullRel (Fin 2))` with the
Bernoulli(`p`) cylinder product formula is a $g$-measure for `bernoulliGFunction p`. -/
theorem isGMeasure_bernoulliGFunction_of_cylinder {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ν : Measure (OneSidedMarkovSpace (FullRel (Fin 2)))} [IsProbabilityMeasure ν]
    (hmp : MeasurePreserving (oneSidedMarkovShift (FullRel (Fin 2))) ν ν)
    (hcyl : ∀ {m : ℕ} (w : Fin m → Fin 2),
      ν.real (oneSidedCylinder (FullRel (Fin 2)) w) =
        ∏ j : Fin m, (bernoulliWeightNN p hp0.le hp1.le (w j) : ℝ)) :
    IsGMeasure (FullRel (Fin 2)) (bernoulliGFunction p) ν := by
  refine (isGMeasure_iff_cylinder_integral (isGFunction_bernoulliGFunction hp0 hp1) hmp).mpr
    fun n b w ↦ ?_
  have hbw : ∀ z : OneSidedMarkovSpace (FullRel (Fin 2)),
      branchWeight (FullRel (Fin 2)) (bernoulliGFunction p) b z =
        (bernoulliWeightNN p hp0.le hp1.le b : ℝ) := fun z ↦ by
    rw [branchWeight_of_mem (show z ∈ oneSidedBranchDomain (FullRel (Fin 2)) b from trivial),
      oneSidedInverseBranch_of_mem (show z ∈ oneSidedBranchDomain (FullRel (Fin 2)) b from trivial),
      bernoulliGFunction_apply, oneSidedMarkovCons_val_zero, coe_bernoulliWeightNN]
  simp_rw [hbw, setIntegral_const, smul_eq_mul, hcyl w, hcyl (Fin.cons b w), Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, mul_comm]

/-- One-sided i.i.d. Bernoulli(`p`) measure built from `bernoulliMarkovMatrix p`. -/
@[expose] noncomputable def bernoulliOneSidedMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (OneSidedMarkovSpace (FullRel (Fin 2))) :=
  (sftMarkovMeasure (bernoulliMarkovMatrix p hp0 hp1)
    (bernoulliStationaryPMF p hp0 hp1).toMeasure).map
    (oneSidedFactorMap id (fun _ _ _ ↦ trivial))
lemma bernoulliOneSidedMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernoulliOneSidedMeasure p hp0 hp1 = (sftMarkovMeasure (bernoulliMarkovMatrix p hp0 hp1)
      (bernoulliStationaryPMF p hp0 hp1).toMeasure).map
      (oneSidedFactorMap id (fun _ _ _ ↦ trivial)) := rfl

theorem bernoulliOneSidedMeasure_real_oneSidedCylinder {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} (w : Fin m → Fin 2) :
    (bernoulliOneSidedMeasure p hp0.le hp1.le).real (oneSidedCylinder (FullRel (Fin 2)) w) =
      ∏ j : Fin m, (bernoulliWeightNN p hp0.le hp1.le (w j) : ℝ) := by
  have hm := measurable_oneSidedFactorMap
    (T := (bernoulliMarkovMatrix p hp0.le hp1.le).val.supportRel) (T' := FullRel (Fin 2))
    id (fun _ _ _ ↦ trivial)
  have hpre : oneSidedFactorMap (T := (bernoulliMarkovMatrix p hp0.le hp1.le).val.supportRel)
      (T' := FullRel (Fin 2)) id (fun _ _ _ ↦ trivial) ⁻¹'
        oneSidedCylinder (FullRel (Fin 2)) w =
      oneSidedCylinder _ w := by
    ext x; simp only [Set.mem_preimage, mem_oneSidedCylinder_iff]; rfl
  rw [bernoulliOneSidedMeasure_def, Measure.real,
    Measure.map_apply hm (measurableSet_oneSidedCylinder _ w), hpre]
  cases m with
  | zero =>
    rw [show oneSidedCylinder (bernoulliMarkovMatrix p hp0.le hp1.le).val.supportRel w = Set.univ
        by ext x; simp [mem_oneSidedCylinder_iff],
      measure_univ, ENNReal.toReal_one, Fin.prod_univ_zero]
  | succ k =>
    rw [← Fin.cons_self_tail w, ← Measure.real, sftMarkovMeasure_real_oneSidedCylinder_cons,
      Fin.cons_self_tail, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      bernoulliStationaryPMF_apply, ENNReal.coe_toReal, Fin.prod_univ_succ]
    simp [bernoulliMarkovMatrix_val_apply]

theorem isGMeasure_bernoulliOneSidedMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsGMeasure (FullRel (Fin 2)) (bernoulliGFunction p)
      (bernoulliOneSidedMeasure p hp0.le hp1.le) :=
  have _ : IsProbabilityMeasure (bernoulliOneSidedMeasure p hp0.le hp1.le) :=
    isProbabilityMeasure_map_factor _ _ _
  isGMeasure_bernoulliGFunction_of_cylinder hp0 hp1 (measurePreserving_map_factor
    (measurePreserving_oneSidedMarkovShift_sftMarkovMeasure
      (invariant_bernoulliStationaryPMF p hp0.le hp1.le)) _ _)
    (bernoulliOneSidedMeasure_real_oneSidedCylinder hp0 hp1)

/-- **Exceptional `p = 1/2` factor equality (`§5`, `main.tex`, line 955)**: for `p = 1/2`, the
Blackwell–Furstenberg factor measure equals `bernoulliOneSidedFinTwo`. -/
theorem furstenbergFactorMeasure_half_eq :
    furstenbergFactorMeasure (1 / 2) (by norm_num) (by norm_num) = bernoulliOneSidedFinTwo := by
  have _ := isProbabilityMeasure_furstenbergFactorMeasure (1 / 2) (by norm_num) (by norm_num)
  refine ext_of_generate_finite (oneSidedCylinders (FullRel (Fin 2)))
    generateFrom_oneSidedCylinders (isPiSystem_oneSidedCylinders _) (fun s hs ↦ ?_)
    (by rw [measure_univ, measure_univ])
  rcases hs with ⟨m, w, rfl⟩
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  simp_rw [← Measure.real_def, bernoulliOneSidedFinTwo_real_oneSidedCylinder]
  cases m with
  | zero => rw [show oneSidedCylinder (FullRel (Fin 2)) w = Set.univ by ext x; simp,
      probReal_univ, pow_zero]
  | succ k =>
    rw [furstenbergFactorMeasure_real_oneSidedCylinder (by norm_num) (by norm_num) w]
    have hw : ∀ t : Fin (k + 2) → Fin 2, ∏ i : Fin (k + 2),
        (bernoulliWeightNN (1 / 2) (by norm_num) (by norm_num) (t i) : ℝ) =
        (1 / 2 : ℝ) ^ (k + 2) := fun t ↦ by
      simp_rw [coe_bernoulliWeightNN, show ∀ c : Fin 2, (if c = 0 then (1 / 2 : ℝ) else
        1 - 1 / 2) = 1 / 2 by intro c; split_ifs <;> norm_num, Finset.prod_const, Finset.card_fin]
    rw [hw, hw]; ring

/-- For `p = 1/2`, `furstenbergFactorMeasure (1/2)` is a $g$-measure. -/
theorem isGMeasure_furstenbergFactorMeasure_half :
    IsGMeasure (FullRel (Fin 2)) (fun _ ↦ (1 / 2 : ℝ))
      (furstenbergFactorMeasure (1 / 2) (by norm_num) (by norm_num)) := by
  rw [furstenbergFactorMeasure_half_eq]; exact isGMeasure_bernoulliOneSidedFinTwo

private lemma unique_cmd_and_not_fibreMixing_of_flip
    {P : Matrix.rowStochastic ℝ≥0 (Fin 2 × Fin 2)} (hirr : Matrix.rowStochastic.IsIrreducible P)
    (hT : ∀ u v, P.val.supportRel u v ↔ pairShiftRel u v)
    {q : PMF (Fin 2 × Fin 2)} (hq_inv : (toKernel P).Invariant q.toMeasure)
    (hq_flip : ∀ u, q (furstenbergFlipCoord u) = q u)
    (hP_flip : ∀ u v, P.val (furstenbergFlipCoord u) (furstenbergFlipCoord v) = P.val u v) :
    let μ := sftMarkovMeasure P q.toMeasure
    let μy := furstenbergDisintegration fun _ _ h ↦ (hT _ _).mpr h
    IsContinuousDisintegration (T := P.val.supportRel) (T' := FullRel (Fin 2))
      furstenbergProj furstenbergProj_admissible μ μy ∧
      (∀ μy', IsContinuousDisintegration (T := P.val.supportRel) (T' := FullRel (Fin 2))
        furstenbergProj furstenbergProj_admissible μ μy' → μy' = μy) ∧
      ¬ IsFibreMixing (T := P.val.supportRel) furstenbergProj furstenbergProj_admissible := by
  intro μ μy
  have hflip := map_furstenbergFlip_sftMarkovMeasure P q hT hq_flip hP_flip
  have hcmd := isContinuousDisintegration_furstenbergDisintegration_of_map_flip hT hflip
  have hstat : q = Matrix.rowStochastic.stationaryPMF P hirr :=
    Matrix.rowStochastic.stationaryPMF_unique hirr hq_inv
  refine ⟨hcmd, fun μy' hcmd' ↦ ?_, not_isFibreMixing_furstenbergProj hT⟩
  dsimp only [μ] at hcmd'; rw [hstat] at hcmd hcmd'
  exact hcmd'.eq_of_sftMarkovMeasure hirr furstenbergProj_admissible
    (surjective_oneSidedFactorMap_furstenbergProj fun _ _ h ↦ (hT _ _).mpr h) hcmd

/-- **Exceptional `p = 1/2` CMD (`§5`, `main.tex`, lines 956–980)**: at `p = 1/2`,
`furstenbergDisintegration` is the unique continuous measure disintegration of
`furstenbergMarkovMeasure (1/2)` while `furstenbergProj` is not fibre mixing. -/
theorem isContinuousDisintegration_furstenberg_half :
    let hp0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hp1 : (1 / 2 : ℝ) < 1 := by norm_num
    let μ := furstenbergMarkovMeasure (1 / 2) hp0.le hp1.le
    let hT := furstenbergMarkovMatrix_supportRel_iff hp0 hp1
    let μy := furstenbergDisintegration fun _ _ h ↦ (hT _ _).mpr h
    IsContinuousDisintegration
      (T := (furstenbergMarkovMatrix (1 / 2) hp0.le hp1.le).val.supportRel)
      (T' := FullRel (Fin 2)) furstenbergProj furstenbergProj_admissible μ μy ∧
      (∀ μy', IsContinuousDisintegration
        (T := (furstenbergMarkovMatrix (1 / 2) hp0.le hp1.le).val.supportRel)
        (T' := FullRel (Fin 2)) furstenbergProj furstenbergProj_admissible μ μy' → μy' = μy) ∧
      ¬ IsFibreMixing (T := (furstenbergMarkovMatrix (1 / 2) hp0.le hp1.le).val.supportRel)
        furstenbergProj furstenbergProj_admissible := by
  intro hp0 hp1 μ hT μy
  have heq : ∀ a : Fin 2, bernoulliWeightNN (1 / 2) hp0.le hp1.le a = (2 : ℝ≥0)⁻¹ := fun a ↦ by
    apply NNReal.coe_injective; rw [coe_bernoulliWeightNN]; split_ifs <;> norm_num
  exact unique_cmd_and_not_fibreMixing_of_flip (furstenbergMarkovMatrix_isIrreducible hp0 hp1) hT
    (invariant_furstenbergStationaryPMF (1 / 2) hp0.le hp1.le)
    (fun u ↦ by simp only [furstenbergStationaryPMF_apply, furstenbergFlipCoord_apply, heq])
    (fun u v ↦ by
      rw [furstenbergMarkovMatrix_val_apply, furstenbergMarkovMatrix_val_apply,
        furstenbergFlipCoord_apply, furstenbergFlipCoord_apply]
      have hiff : (u.2 + 1 = v.1 + 1) ↔ (u.2 = v.1) :=
        pairShiftRel_furstenbergFlipCoord_iff (u := u) (v := v)
      by_cases huv : u.2 = v.1
      · simp only [huv, ↓reduceIte]; rw [heq, heq]
      · simp only [huv, hiff, ↓reduceIte])

/-! ### 6. Symmetric Two-State Markov Chain (`§5`, lines 981–1008) -/

/-- Symmetric 2-state Markov transition matrix `[[p, 1-p], [1-p, p]]` on `Fin 2`. -/
@[expose] noncomputable def symTwoStateMatrix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Matrix.rowStochastic ℝ≥0 (Fin 2) :=
  ⟨Matrix.of fun a b ↦ bernoulliWeightNN p hp0 hp1 (a + b),
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun a ↦ by
      rw [Fin.sum_univ_two]; simp only [Matrix.of_apply]
      apply NNReal.coe_injective; fin_cases a <;> simp [coe_bernoulliWeightNN]⟩⟩
lemma symTwoStateMatrix_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (symTwoStateMatrix p hp0 hp1).val = Matrix.of fun a b ↦ bernoulliWeightNN p hp0 hp1 (a + b) :=
  rfl
@[simp, grind =] lemma symTwoStateMatrix_val_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a b : Fin 2) :
    (symTwoStateMatrix p hp0 hp1).val a b = bernoulliWeightNN p hp0 hp1 (a + b) := rfl

/-- Higher-block 2-step lift of `symTwoStateMatrix p` onto `Fin 2 × Fin 2`. -/
@[expose] noncomputable def furstenbergSymMatrix (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Matrix.rowStochastic ℝ≥0 (Fin 2 × Fin 2) :=
  ⟨Matrix.of fun u v ↦ if u.2 = v.1 then bernoulliWeightNN p hp0 hp1 (v.1 + v.2) else 0,
    mem_rowStochastic_iff_sum.mpr ⟨fun _ _ ↦ zero_le, fun u ↦ by
      rw [Fintype.sum_prod_type]; simp only [Matrix.of_apply]
      rw [Finset.sum_eq_single u.2 (fun a _ ha ↦ by simp [ha.symm]) (by simp)]
      apply NNReal.coe_injective; rw [Fin.sum_univ_two]
      simp only [↓reduceIte, NNReal.coe_add, NNReal.coe_one, coe_bernoulliWeightNN]
      generalize u.2 = b; fin_cases b <;> simp⟩⟩
lemma furstenbergSymMatrix_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (furstenbergSymMatrix p hp0 hp1).val =
      Matrix.of fun u v ↦ if u.2 = v.1 then bernoulliWeightNN p hp0 hp1 (v.1 + v.2) else 0 := rfl
@[simp, grind =] lemma furstenbergSymMatrix_val_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u v : Fin 2 × Fin 2) :
    (furstenbergSymMatrix p hp0 hp1).val u v =
      if u.2 = v.1 then bernoulliWeightNN p hp0 hp1 (v.1 + v.2) else 0 := rfl

theorem furstenbergSymMatrix_supportRel_iff {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (u v : Fin 2 × Fin 2) :
    (furstenbergSymMatrix p hp0.le hp1.le).val.supportRel u v ↔ pairShiftRel u v := by
  rw [Matrix.supportRel_iff, furstenbergSymMatrix_val_apply, pairShiftRel_iff]
  by_cases huv : u.2 = v.1
  · simp [huv, (bernoulliWeightNN_pos hp0 hp1 _).ne']
  · simp [huv]

theorem furstenbergSymMatrix_isIrreducible {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Matrix.rowStochastic.IsIrreducible (furstenbergSymMatrix p hp0.le hp1.le) :=
  pairShift_isIrreducible _ fun u v huv ↦ by
    rw [furstenbergSymMatrix_val_apply, ite_eq_left (pairShiftRel_iff.mp huv)]
    exact bernoulliWeightNN_pos hp0 hp1 _

private lemma sum_bernoulliWeightNN_add (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Fin 2) :
    ∑ a : Fin 2, bernoulliWeightNN p hp0 hp1 (a + b) = 1 := by
  apply NNReal.coe_injective; fin_cases b <;> simp [Fin.sum_univ_two, coe_bernoulliWeightNN]

/-- Stationary PMF `(a, b) ↦ (1/2) * P_{a, b}` of `furstenbergSymMatrix`. -/
@[expose] noncomputable def furstenbergSymStationaryPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun u : Fin 2 × Fin 2 ↦
    (((1 / 2 : ℝ≥0) * bernoulliWeightNN p hp0 hp1 (u.1 + u.2) : ℝ≥0) : ℝ≥0∞)) (by
      norm_cast; rw [Fintype.sum_prod_type]
      have h1 : ∀ a : Fin 2,
          ∑ b : Fin 2, (1 / 2 : ℝ≥0) * bernoulliWeightNN p hp0 hp1 (a + b) = 1 / 2 := fun a ↦ by
        rw [← Finset.mul_sum, show ∑ b : Fin 2, bernoulliWeightNN p hp0 hp1 (a + b) = 1 from by
          simpa [add_comm] using sum_bernoulliWeightNN_add p hp0 hp1 a, mul_one]
      simp_rw [h1, Fin.sum_univ_two]; norm_num)
@[simp, grind =] lemma furstenbergSymStationaryPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : Fin 2 × Fin 2) :
    furstenbergSymStationaryPMF p hp0 hp1 u =
      (((1 / 2 : ℝ≥0) * bernoulliWeightNN p hp0 hp1 (u.1 + u.2) : ℝ≥0) : ℝ≥0∞) := rfl

theorem invariant_furstenbergSymStationaryPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (toKernel (furstenbergSymMatrix p hp0 hp1)).Invariant
      (furstenbergSymStationaryPMF p hp0 hp1).toMeasure := by
  rw [invariant_toKernel_toMeasure_iff_vecMul]; refine funext fun v ↦ ?_
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, furstenbergSymStationaryPMF_apply,
    ENNReal.toNNReal_coe, furstenbergSymMatrix_val_apply]
  have hrow : ∀ a : Fin 2, ∑ b : Fin 2,
      (1 / 2 : ℝ≥0) * bernoulliWeightNN p hp0 hp1 (a + b) *
        (if b = v.1 then bernoulliWeightNN p hp0 hp1 (v.1 + v.2) else 0) =
      (1 / 2 : ℝ≥0) * bernoulliWeightNN p hp0 hp1 (v.1 + v.2) *
        bernoulliWeightNN p hp0 hp1 (a + v.1) := fun a ↦ by
    rw [Finset.sum_eq_single v.1 (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp only [↓reduceIte]; ring
  simp_rw [hrow, ← Finset.mul_sum, sum_bernoulliWeightNN_add, mul_one]

/-- The stationary SFT Markov measure of the lifted symmetric 2-state Markov chain. -/
@[expose] noncomputable def furstenbergSymMarkovMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (OneSidedMarkovSpace (furstenbergSymMatrix p hp0 hp1).val.supportRel) :=
  sftMarkovMeasure (furstenbergSymMatrix p hp0 hp1)
    (furstenbergSymStationaryPMF p hp0 hp1).toMeasure
lemma furstenbergSymMarkovMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    furstenbergSymMarkovMeasure p hp0 hp1 = sftMarkovMeasure (furstenbergSymMatrix p hp0 hp1)
      (furstenbergSymStationaryPMF p hp0 hp1).toMeasure := rfl
lemma isProbabilityMeasure_furstenbergSymMarkovMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (furstenbergSymMarkovMeasure p hp0 hp1) := by
  rw [furstenbergSymMarkovMeasure_def]; infer_instance

/-- The factor measure `ν = μ ∘ π⁻¹` of `furstenbergSymMarkovMeasure` under `furstenbergProj`. -/
@[expose] noncomputable def furstenbergSymFactorMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (OneSidedMarkovSpace (FullRel (Fin 2))) :=
  (furstenbergSymMarkovMeasure p hp0 hp1).map
    (oneSidedFactorMap furstenbergProj furstenbergProj_admissible)
lemma furstenbergSymFactorMeasure_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    furstenbergSymFactorMeasure p hp0 hp1 = (furstenbergSymMarkovMeasure p hp0 hp1).map
      (oneSidedFactorMap furstenbergProj furstenbergProj_admissible) := rfl
lemma isProbabilityMeasure_furstenbergSymFactorMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (furstenbergSymFactorMeasure p hp0 hp1) :=
  have _ := isProbabilityMeasure_furstenbergSymMarkovMeasure p hp0 hp1
  isProbabilityMeasure_map_factor _ _ _
lemma measurePreserving_furstenbergSymFactorMeasure (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MeasurePreserving (oneSidedMarkovShift (FullRel (Fin 2)))
      (furstenbergSymFactorMeasure p hp0 hp1) (furstenbergSymFactorMeasure p hp0 hp1) :=
  measurePreserving_map_factor (measurePreserving_oneSidedMarkovShift_sftMarkovMeasure
    (invariant_furstenbergSymStationaryPMF p hp0 hp1)) _ _

private lemma furstenbergSymMarkovMeasure_real_liftWord_aux {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {k : ℕ} (w : Fin (k + 1) → Fin 2) (δ : Fin 2) :
    (furstenbergSymMarkovMeasure p hp0 hp1).real
        (oneSidedCylinder (furstenbergSymMatrix p hp0 hp1).val.supportRel
          (fun j : Fin (k + 1) ↦ (wordPartialSum w j.castSucc + δ, wordPartialSum w j.succ + δ))) =
      (1 / 2 : ℝ) * ∏ j : Fin (k + 1), (bernoulliWeightNN p hp0 hp1 (w j) : ℝ) := by
  let u : Fin (k + 1) → Fin 2 × Fin 2 :=
    fun j ↦ (wordPartialSum w j.castSucc + δ, wordPartialSum w j.succ + δ)
  change (furstenbergSymMarkovMeasure p hp0 hp1).real
      (oneSidedCylinder (furstenbergSymMatrix p hp0 hp1).val.supportRel u) = _
  rw [furstenbergSymMarkovMeasure_def, ← Fin.cons_self_tail u,
    sftMarkovMeasure_real_oneSidedCylinder_cons, Fin.cons_self_tail, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    furstenbergSymStationaryPMF_apply, ENNReal.coe_toReal, NNReal.coe_mul]
  have hsum : ∀ j : Fin (k + 1), (u j).1 + (u j).2 = w j := fun j ↦ by
    dsimp [u]; rw [wordPartialSum_succ, add_comm (wordPartialSum w j.castSucc) (w j)]
    exact (show ∀ a b c : Fin 2, (a + b) + (c + a + b) = c from fun a b c ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl) _ δ _
  have hprod : ∏ j : Fin k, ((furstenbergSymMatrix p hp0 hp1).val (u j.castSucc) (u j.succ) : ℝ) =
      ∏ j : Fin k, (bernoulliWeightNN p hp0 hp1 (w j.succ) : ℝ) :=
    Finset.prod_congr rfl fun j _ ↦ by
      have hadm : (u j.castSucc).2 = (u j.succ).1 := rfl
      rw [furstenbergSymMatrix_val_apply, ite_eq_left hadm, hsum j.succ]
  rw [hsum 0, hprod, show ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) by norm_num, mul_assoc,
    ← Fin.prod_univ_succ (f := fun j : Fin (k + 1) ↦ (bernoulliWeightNN p hp0 hp1 (w j) : ℝ))]

/-- **Exact i.i.d. Bernoulli(`p`) cylinder identity (`§5`, `main.tex`, lines 989–998)** for
`furstenbergSymFactorMeasure` for all `p ∈ (0, 1)`. -/
theorem furstenbergSymFactorMeasure_real_oneSidedCylinder {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {m : ℕ} (w : Fin m → Fin 2) :
    (furstenbergSymFactorMeasure p hp0.le hp1.le).real (oneSidedCylinder (FullRel (Fin 2)) w) =
      p ^ wordPlusCount w * (1 - p) ^ wordMinusCount w := by
  let μ := furstenbergSymMarkovMeasure p hp0.le hp1.le
  have _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_furstenbergSymMarkovMeasure p hp0.le hp1.le
  rw [← prod_bernoulliWeightNN_eq_pow_counts p hp0.le hp1.le w]
  cases m with
  | zero =>
    have _ := isProbabilityMeasure_furstenbergSymFactorMeasure p hp0.le hp1.le
    rw [show oneSidedCylinder (FullRel (Fin 2)) w = Set.univ by ext x; simp, probReal_univ,
      Fin.prod_univ_zero]
  | succ k =>
    rw [furstenbergSymFactorMeasure_def, Measure.real,
      Measure.map_apply (measurable_oneSidedFactorMap _ _) (measurableSet_oneSidedCylinder _ w),
      preimage_oneSidedCylinder_furstenbergProj (furstenbergSymMatrix_supportRel_iff hp0 hp1),
      measure_union (disjoint_liftWordPlus_liftWordMinus _ w) (measurableSet_oneSidedCylinder _ _),
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    have h1 : μ.real (oneSidedCylinder _ (liftWordPlus w)) =
        (1 / 2 : ℝ) * ∏ j : Fin (k + 1), (bernoulliWeightNN p hp0.le hp1.le (w j) : ℝ) := by
      dsimp only [μ]; rw [liftWordPlus_def]
      simpa only [add_zero] using furstenbergSymMarkovMeasure_real_liftWord_aux hp0.le hp1.le w 0
    have h2 : μ.real (oneSidedCylinder _ (liftWordMinus w)) =
        (1 / 2 : ℝ) * ∏ j : Fin (k + 1), (bernoulliWeightNN p hp0.le hp1.le (w j) : ℝ) := by
      dsimp only [μ]; rw [liftWordMinus_def, liftWordPlus_def]; simp_rw [furstenbergFlipCoord_apply]
      exact furstenbergSymMarkovMeasure_real_liftWord_aux hp0.le hp1.le w 1
    change μ.real (oneSidedCylinder _ (liftWordPlus w)) +
        μ.real (oneSidedCylinder _ (liftWordMinus w)) = _
    rw [h1, h2]; ring

/-- The symmetric 2-state Markov factor law equals `bernoulliOneSidedMeasure p` for all
`p ∈ (0, 1)`. -/
theorem furstenbergSymFactorMeasure_eq_bernoulliOneSidedMeasure {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) :
    furstenbergSymFactorMeasure p hp0.le hp1.le = bernoulliOneSidedMeasure p hp0.le hp1.le := by
  have _ := isProbabilityMeasure_furstenbergSymFactorMeasure p hp0.le hp1.le
  have _ : IsProbabilityMeasure (bernoulliOneSidedMeasure p hp0.le hp1.le) :=
    isProbabilityMeasure_map_factor _ _ _
  refine ext_of_generate_finite (oneSidedCylinders (FullRel (Fin 2)))
    generateFrom_oneSidedCylinders (isPiSystem_oneSidedCylinders _) (fun s hs ↦ ?_)
    (by rw [measure_univ, measure_univ])
  rcases hs with ⟨m, w, rfl⟩
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp (by
    simp_rw [← Measure.real_def]; rw [furstenbergSymFactorMeasure_real_oneSidedCylinder hp0 hp1 w,
      bernoulliOneSidedMeasure_real_oneSidedCylinder hp0 hp1 w,
      prod_bernoulliWeightNN_eq_pow_counts])

/-- Exact conditional-probability identity `ν(Y_0 = y_0 | Y_1^n = y_1^n) = p_{y_0}` (`main.tex`,
lines 992–996). -/
theorem finiteHorizonCondProb_furstenbergSymFactorMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (n : ℕ) (y : OneSidedMarkovSpace (FullRel (Fin 2))) :
    finiteHorizonCondProb (furstenbergSymFactorMeasure p hp0.le hp1.le) n y =
      if y.1 0 = 0 then p else 1 - p := by
  rw [finiteHorizonCondProb_eq_div_tail
      (measurePreserving_furstenbergSymFactorMeasure p hp0.le hp1.le),
    furstenbergSymFactorMeasure_real_oneSidedCylinder hp0 hp1 (headPrefixWord y n),
    furstenbergSymFactorMeasure_real_oneSidedCylinder hp0 hp1 (tailPrefixWord y n),
    ← prod_bernoulliWeightNN_eq_pow_counts p hp0.le hp1.le (headPrefixWord y n),
    ← prod_bernoulliWeightNN_eq_pow_counts p hp0.le hp1.le (tailPrefixWord y n),
    headPrefixWord_eq_cons, Fin.prod_univ_succ, Fin.cons_zero]
  simp_rw [Fin.cons_succ]
  have hden : ∏ j : Fin n, (bernoulliWeightNN p hp0.le hp1.le (tailPrefixWord y n j) : ℝ) ≠ 0 :=
    (Finset.prod_pos fun _ _ ↦ NNReal.coe_pos.mpr (bernoulliWeightNN_pos hp0 hp1 _)).ne'
  rw [mul_div_cancel_right₀ _ hden, coe_bernoulliWeightNN]

/-- **Section 5.1 regularity for all `p ∈ (0, 1)` (`main.tex`, lines 981–1008)**:
`furstenbergSymFactorMeasure p` is a $g$-measure for `bernoulliGFunction p`. -/
theorem isGMeasure_furstenbergSymFactorMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    IsGMeasure (FullRel (Fin 2)) (bernoulliGFunction p)
      (furstenbergSymFactorMeasure p hp0.le hp1.le) := by
  let _ := isProbabilityMeasure_furstenbergSymFactorMeasure p hp0.le hp1.le
  refine isGMeasure_bernoulliGFunction_of_cylinder hp0 hp1
    (measurePreserving_furstenbergSymFactorMeasure p hp0.le hp1.le) fun {m} w ↦ ?_
  rw [furstenbergSymFactorMeasure_real_oneSidedCylinder hp0 hp1 w,
    prod_bernoulliWeightNN_eq_pow_counts]

/-- **Section 5.1 CMD without fibre mixing (`main.tex`, lines 999–1008)**:
`furstenbergDisintegration` is the unique continuous measure disintegration of
`furstenbergSymMarkovMeasure p` for all `p ∈ (0, 1)`, while `furstenbergProj` is not fibre
mixing. -/
theorem isContinuousDisintegration_furstenbergSym {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let μ := furstenbergSymMarkovMeasure p hp0.le hp1.le
    let hT := furstenbergSymMatrix_supportRel_iff hp0 hp1
    let μy := furstenbergDisintegration fun _ _ h ↦ (hT _ _).mpr h
    IsContinuousDisintegration (T := (furstenbergSymMatrix p hp0.le hp1.le).val.supportRel)
      (T' := FullRel (Fin 2)) furstenbergProj furstenbergProj_admissible μ μy ∧
      (∀ μy', IsContinuousDisintegration
        (T := (furstenbergSymMatrix p hp0.le hp1.le).val.supportRel)
        (T' := FullRel (Fin 2)) furstenbergProj furstenbergProj_admissible μ μy' → μy' = μy) ∧
      ¬ IsFibreMixing (T := (furstenbergSymMatrix p hp0.le hp1.le).val.supportRel)
        furstenbergProj furstenbergProj_admissible := by
  intro μ hT μy
  have heq_add : ∀ a b : Fin 2, (a + 1) + (b + 1) = a + b := fun a b ↦ by
    fin_cases a <;> fin_cases b <;> rfl
  exact unique_cmd_and_not_fibreMixing_of_flip (furstenbergSymMatrix_isIrreducible hp0 hp1) hT
    (invariant_furstenbergSymStationaryPMF p hp0.le hp1.le)
    (fun u ↦ by
      rw [furstenbergSymStationaryPMF_apply, furstenbergSymStationaryPMF_apply,
        furstenbergFlipCoord_apply, heq_add])
    (fun u v ↦ by
      rw [furstenbergSymMatrix_val_apply, furstenbergSymMatrix_val_apply,
        furstenbergFlipCoord_apply, furstenbergFlipCoord_apply, heq_add]
      have hiff : (u.2 + 1 = v.1 + 1) ↔ (u.2 = v.1) :=
        pairShiftRel_furstenbergFlipCoord_iff (u := u) (v := v)
      by_cases huv : u.2 = v.1 <;> simp [huv, hiff])

end Dynamics
end Papers.arxiv_2101_00608
