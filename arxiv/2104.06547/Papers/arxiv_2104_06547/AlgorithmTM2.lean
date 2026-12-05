module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.AlgorithmStepTM2
public import Papers.arxiv_2104_06547.AlgorithmWhileTM2
public import Papers.arxiv_2104_06547.AlgorithmGuardTM2

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniform Multi-Stack Turing Machines and Complexity Bounds for Theorems 1–3 and Corollary 2

This module assembles the uniform multi-stack Turing machines (`Turing.TM2ComputableAux`)
`list3SolverAux` (for Theorem 1 and Theorem 3) and `minDegGe6SolverAux` (for Corollary 2)
from `guardedBoolAux`, `preCompAux`, `whileBitsAux`, and the `AlgorithmStepTM2` components,
proving exact semantic correctness and exponential runtime bounds under standard Lean axioms,
strictly inside `Papers.arxiv_2104_06547`.

## Main declarations

- **Maximum degree and polynomial absorption**: `maxDeg`, `natCard_neighborSet_le_maxDeg`,
  `exists_natCard_neighborSet_eq_maxDeg`, `maxDeg_eq_zero_of_isEmpty`,
  `maxDeg_eq_of_forall_le`, `maxDeg_comap_equiv`, `solverStepBits_of_done`,
  `poly_mul_branchingRoot_pow_le`.
- **Uniform `Fin 3` list-coloring machine (`Theorem 1` & `Theorem 3`)**:
  `list3SolverAux`, `list3SolverPoly`, `list3SolverConst`, `list3SolverAux_spec`,
  `list3SolverAux_spec_two_le`, `list3SolverAux_false_spec`.
- **Uniform minimum-degree-`6` `3`-coloring machine (`Corollary 2`)**:
  `minDegGe6SolverAux`, `minDegGe6SolverConst`, `minDegGe6SolverAux_spec`,
  `minDegGe6SolverAux_false_spec`.

## Source correspondence

Formalizes the uniform Turing machine realizations and asymptotic complexity bounds for Theorem 1
(`main.tex:178-180`), Corollary 2 (`main.tex:184-186`), and Theorem 3 (`main.tex:190-192`) in
`main.tex` (`arXiv:2104.06547v1`).
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph Computability Turing

/-! ### 1. Maximum Degree Bridge, Done Fixed Point, and Polynomial Absorption -/

section HelpersAndAbsorption

/-- Maximum vertex degree $\Delta(G)$ of a finite simple graph `G`, wrapping
`SimpleGraph.maxDegree` without exposing `[DecidableRel G.Adj]` on public theorem signatures. -/
noncomputable def maxDeg {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical exact G.maxDegree

lemma maxDeg_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    maxDeg G = (by classical exact G.maxDegree) := by rfl

/-- Every vertex degree `Nat.card (G.neighborSet v)` is at most `maxDeg G`. -/
theorem natCard_neighborSet_le_maxDeg {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    Nat.card (G.neighborSet v) ≤ maxDeg G := by
  classical
  rw [maxDeg_def, natCard_neighborSet_eq_degree]
  exact G.degree_le_maxDegree v

/-- Every nonempty finite simple graph has a vertex attaining `maxDeg G`. -/
theorem exists_natCard_neighborSet_eq_maxDeg {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : ∃ v : V, maxDeg G = Nat.card (G.neighborSet v) := by
  classical
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact ⟨v, by rw [maxDeg_def, hv, natCard_neighborSet_eq_degree]⟩

/-- On an empty vertex type, `maxDeg G = 0`. -/
theorem maxDeg_eq_zero_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    maxDeg G = 0 := by
  classical
  rw [maxDeg_def, SimpleGraph.maxDegree_eq_zero_iff]
  ext u
  exact IsEmpty.elim ‹_› u

/-- If `v₀` maximizes `Nat.card (G.neighborSet ·)` over `V`, then `maxDeg G` equals the degree
of `v₀`. -/
theorem maxDeg_eq_of_forall_le {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {v₀ : V}
    (hmax : ∀ w : V, Nat.card (G.neighborSet w) ≤ Nat.card (G.neighborSet v₀)) :
    maxDeg G = Nat.card (G.neighborSet v₀) := by
  obtain ⟨v, hv⟩ := exists_natCard_neighborSet_eq_maxDeg G
  exact le_antisymm (hv ▸ hmax v) (natCard_neighborSet_le_maxDeg G v₀)

/-- Relabeling vertices by an equivalence preserves `maxDeg`. -/
theorem maxDeg_comap_equiv {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V)
    (e : V ≃ W) : maxDeg (G.comap e.symm) = maxDeg G := by
  have hdeg : ∀ w : W,
      Nat.card ((G.comap e.symm).neighborSet w) = Nat.card (G.neighborSet (e.symm w)) := by
    intro w
    refine Nat.card_congr
      { toFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, hy⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨e x, by simpa⟩
        left_inv := fun ⟨y, _⟩ ↦ by simp
        right_inv := fun ⟨x, _⟩ ↦ by simp }
  by_cases hne : Nonempty V
  · have hneW : Nonempty W := ⟨e (Classical.arbitrary V)⟩
    obtain ⟨v, hv⟩ := exists_natCard_neighborSet_eq_maxDeg G
    obtain ⟨w, hw⟩ := exists_natCard_neighborSet_eq_maxDeg (G.comap e.symm)
    refine le_antisymm ?_ ?_
    · rw [hw, hdeg]; exact natCard_neighborSet_le_maxDeg G (e.symm w)
    · have hv' : Nat.card (G.neighborSet v) =
          Nat.card ((G.comap e.symm).neighborSet (e v)) := by
        rw [hdeg, e.symm_apply_apply]
      rw [hv, hv']; exact natCard_neighborSet_le_maxDeg (G.comap e.symm) (e v)
  · rw [not_nonempty_iff] at hne
    have hneW : IsEmpty W := e.symm.isEmpty
    rw [maxDeg_eq_zero_of_isEmpty, maxDeg_eq_zero_of_isEmpty]

/-- Any state with `stateDone st = true` is a fixed point of `solverStepBits`. -/
theorem solverStepBits_of_done (st : List Bool) (h : stateDone st = true) :
    solverStepBits st = st := by
  rw [solverStepBits_def]; simp [h]

private lemma pow_mul_ratio_le (k : ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ m : ℕ, (m : ℝ) ^ k * (branchingRoot / Real.sqrt 1.3196) ^ m ≤ C := by
  let r : ℝ := branchingRoot / Real.sqrt 1.3196
  have hsq_pos : (0 : ℝ) < Real.sqrt 1.3196 := Real.sqrt_pos.mpr (by norm_num)
  have hr0 : 0 ≤ r := div_nonneg branchingRoot_nonneg hsq_pos.le
  have hr_lt : branchingRoot < Real.sqrt 1.3196 := by
    rw [branchingRoot_def]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hr1 : r < 1 := (div_lt_one hsq_pos).mpr hr_lt
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one k hr0 hr1
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht 1 zero_lt_one
  let S : ℝ := (∑ i ∈ Finset.range N, (i : ℝ) ^ k * r ^ i) + 1
  let C : ℕ := max 1 (Nat.ceil S)
  refine ⟨C, lt_of_lt_of_le (by decide) (le_max_left 1 _), fun m ↦ ?_⟩
  have hSC : S ≤ C := (Nat.le_ceil S).trans (by exact_mod_cast le_max_right 1 (Nat.ceil S))
  have hterm_nonneg : ∀ i : ℕ, 0 ≤ (i : ℝ) ^ k * r ^ i := fun i ↦
    mul_nonneg (pow_nonneg (Nat.cast_nonneg i) k) (pow_nonneg hr0 i)
  have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range N, (i : ℝ) ^ k * r ^ i :=
    Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
  change (m : ℝ) ^ k * r ^ m ≤ C
  by_cases hm : N ≤ m
  · have hd := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hterm_nonneg m)] at hd
    linarith
  · have hlt : m < N := Nat.lt_of_not_le hm
    have hle : (m : ℝ) ^ k * r ^ m ≤ ∑ i ∈ Finset.range N, (i : ℝ) ^ k * r ^ i :=
      Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_range.mpr hlt)
    linarith

private lemma poly_mul_ratio_le (P : Polynomial ℕ) :
    ∃ C : ℕ, 0 < C ∧
      ∀ m : ℕ, ((P.eval m : ℕ) : ℝ) * (branchingRoot / Real.sqrt 1.3196) ^ m ≤ C := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C₁, hC₁, h₁⟩ := hp
    obtain ⟨C₂, hC₂, h₂⟩ := hq
    refine ⟨C₁ + C₂, by omega, fun m ↦ ?_⟩
    rw [Polynomial.eval_add, Nat.cast_add, add_mul, Nat.cast_add]
    exact add_le_add (h₁ m) (h₂ m)
  | monomial k c =>
    obtain ⟨C₀, _, h₀⟩ := pow_mul_ratio_le k
    refine ⟨c * C₀ + 1, by omega, fun m ↦ ?_⟩
    simp only [Polynomial.eval_monomial, Nat.cast_mul, Nat.cast_pow, mul_assoc]
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have hmul := mul_le_mul_of_nonneg_left (h₀ m) hc0
    push_cast
    linarith

/-- **Polynomial Absorption Lemma**: because `branchingRoot < Real.sqrt 1.3196`, any polynomial
prefactor `P.eval m` multiplying `branchingRoot ^ m` is absorbed into a constant multiple of
`1.3196 ^ (m / 2)`. -/
theorem poly_mul_branchingRoot_pow_le (P : Polynomial ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ,
      ((P.eval m : ℕ) : ℝ) * branchingRoot ^ m ≤ (C : ℝ) * (1.3196 : ℝ) ^ ((m : ℝ) / 2) := by
  obtain ⟨C, hC, hratio⟩ := poly_mul_ratio_le P
  refine ⟨C, hC, fun m ↦ ?_⟩
  have hsq_pos : (0 : ℝ) < Real.sqrt 1.3196 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_eq : (Real.sqrt 1.3196) ^ m = (1.3196 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), one_div,
      mul_comm, div_eq_mul_inv]
  have hbr_eq : branchingRoot ^ m =
      (branchingRoot / Real.sqrt 1.3196) ^ m * (1.3196 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [← hsqrt_eq, ← mul_pow, div_mul_cancel₀ _ hsq_pos.ne']
  rw [hbr_eq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hratio m) (by positivity)

private noncomputable def reencodeInput {α₁ α₂ β αΓ βΓ : Type}
    {ea₁ : α₁ → List αΓ} {ea₂ : α₂ → List αΓ} {eb : β → List βΓ}
    {f₁ : α₁ → β} {f₂ : α₂ → β} (M : TM2ComputableInPolyTime ea₁ eb f₁)
    (g : α₂ → α₁) (hea : ∀ a, ea₂ a = ea₁ (g a)) (hf : ∀ a, f₂ a = f₁ (g a)) :
    TM2ComputableInPolyTime ea₂ eb f₂ where
  tm := M.tm
  inputAlphabet := M.inputAlphabet
  outputAlphabet := M.outputAlphabet
  time := M.time
  outputsFun a := by
    have h := M.outputsFun (g a)
    rw [← hea a, ← hf a] at h
    exact h

private lemma encodeFinListGraph_three_eq_prod (I : FinListGraph 3) :
    encodeFinListGraph I =
      encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
        (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2) := by
  rw [encodeFinListGraph_def, encodeProdList_apply, encodeProdList_apply]
  rfl

private lemma stateTotalLen_ge_36 (n : ℕ) : 36 ≤ stateTotalLen n := by
  rw [stateTotalLen_def]
  have : 6 ≤ 4 * n + 6 := by omega
  calc 36 = 6 ^ 2 := by decide
    _ ≤ (4 * n + 6) ^ 2 := Nat.pow_le_pow_left this 2

private lemma stateTotalLen_eq_poly (n : ℕ) :
    stateTotalLen n = ((Polynomial.C 4 * Polynomial.X + Polynomial.C 6) ^ 2).eval n := by
  rw [stateTotalLen_def]
  simp

private lemma length_encodeFinListGraph_three_eq_poly (I : FinListGraph 3) :
    (encodeFinListGraph I).length =
      (Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X).eval I.1 := by
  rw [length_encodeFinListGraph]
  simp [sq, mul_comm]

end HelpersAndAbsorption

/-! ### 2. Uniform `Fin 3` List-Coloring Machine `list3SolverAux` (Theorems 1 and 3) -/

section List3SolverMachine

private noncomputable def listCheckPolyTM :
    TM2ComputableInPolyTime (encodeFinListGraph (k := 3)) encodeBool
      (fun I ↦ checkLowDegList2Bits (encodeFinGraph ⟨I.1, I.2.1⟩) (encodeFinListBits I.2.2)) :=
  reencodeInput
    (Classical.choice (computableInPolyTime_iff.mp computableInPolyTime_checkLowDegList2Bits))
    (fun I ↦ (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2))
    encodeFinListGraph_three_eq_prod (fun _ ↦ rfl)

private noncomputable def solverInitPolyTM :
    TM2ComputableInPolyTime (encodeFinListGraph (k := 3)) (id : List Bool → List Bool)
      (fun I ↦ solverInitBits (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2)) :=
  reencodeInput
    (Classical.choice (computableInPolyTime_iff.mp computableInPolyTime_solverInitBits))
    (fun I ↦ (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2))
    encodeFinListGraph_three_eq_prod (fun _ ↦ rfl)

private noncomputable def constFalseListTM :
    TM2ComputableInPolyTime (encodeFinListGraph (k := 3)) encodeBool (fun _ ↦ false) :=
  constComputableInPolyTime (encodeFinListGraph (k := 3)) encodeBool false

private noncomputable def solverStepPolyTM :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id solverStepBits :=
  Classical.choice (computableInPolyTime_iff.mp computableInPolyTime_solverStepBits)

/-- Uniform multi-stack Turing machine deciding `Fin 3` list colorability on inputs satisfying
`HasLowDegreeListTwoCondition` (`Theorem 1` and `Theorem 3`). -/
noncomputable def list3SolverAux : TM2ComputableAux (Bool ⊕ Bool) Bool :=
  guardedBoolAux listCheckPolyTM constFalseListTM
    (whileBitsAux solverInitPolyTM solverStepPolyTM)

private noncomputable def lenListPoly : Polynomial ℕ :=
  Polynomial.X ^ 2 + Polynomial.C 3 * Polynomial.X

private noncomputable def stateLenPoly : Polynomial ℕ :=
  (Polynomial.C 4 * Polynomial.X + Polynomial.C 6) ^ 2

private noncomputable def list3FailPoly : Polynomial ℕ :=
  Polynomial.C 3 * lenListPoly + listCheckPolyTM.time.comp lenListPoly +
    constFalseListTM.time.comp lenListPoly + Polynomial.C 6

private noncomputable def list3BasePoly : Polynomial ℕ :=
  Polynomial.C 3 * lenListPoly + listCheckPolyTM.time.comp lenListPoly +
    solverInitPolyTM.time.comp lenListPoly + Polynomial.C 3 * stateLenPoly + Polynomial.C 11

private noncomputable def list3StepPoly : Polynomial ℕ :=
  solverStepPolyTM.time.comp stateLenPoly + Polynomial.C 4 * stateLenPoly + Polynomial.C 5

/-- Explicit polynomial prefactor for `list3SolverAux` in terms of vertex count `n`. -/
noncomputable def list3SolverPoly : Polynomial ℕ :=
  list3BasePoly + Polynomial.C 252 * list3StepPoly + list3FailPoly + Polynomial.C 1

private noncomputable def list3SolverAux_outputsInTime_true (I : FinListGraph 3)
    (hCond : HasLowDegreeListTwoCondition I.2.1 I.2.2) :
    let m := scaledListMeasure I.2.2
    let T := Nat.floor (250 * branchingRoot ^ m) + 2
    let stT := (solverStepBits)^[T]
      (solverInitBits (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2))
    TM2OutputsInTime list3SolverAux.tm
      ((encodeFinListGraph I).map list3SolverAux.inputAlphabet.invFun)
      (some ((encodeBool (stateAns stT)).map list3SolverAux.outputAlphabet.invFun))
      (3 * (encodeFinListGraph I).length +
        listCheckPolyTM.time.eval (encodeFinListGraph I).length + 6 +
        (solverInitPolyTM.time.eval (encodeFinListGraph I).length + (2 * stateTotalLen I.1 + 2) +
          T * (solverStepPolyTM.time.eval (stateTotalLen I.1) + 4 * stateTotalLen I.1 + 5) +
          (stateTotalLen I.1 + 3))) := by
  intro m T stT
  have hcond_eq : checkLowDegList2Bits (encodeFinGraph ⟨I.1, I.2.1⟩) (encodeFinListBits I.2.2) =
      true := (checkLowDegList2Bits_iff I.2.1 I.2.2).mpr hCond
  have hInv : HasRelaxedLowDegreeCondition I.2.1 I.2.2 := hCond.toRelaxed
  have hT_le : Nat.floor (250 * branchingRoot ^ subScaledMeasure Finset.univ I.2.2) + 2 ≤ T := by
    rw [subScaledMeasure_univ]
  obtain ⟨hdone, _⟩ := solverRunBits_rel hInv hT_le
  have hst0_len :
      (solverInitBits (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2)).length =
        stateTotalLen I.1 := by
    rw [length_solverInitBits, length_encodeFinGraph, Nat.sqrt_eq]
  have hB : ∀ t ≤ T,
      ((solverStepBits)^[t]
        (solverInitBits (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2))).length ≤
        stateTotalLen I.1 := fun t _ ↦ by
    refine (length_iterate_solverStepBits_le _ t).trans ?_
    rw [hst0_len, max_eq_left (stateTotalLen_ge_36 I.1)]
  have hWhile := whileBitsAux_outputsInTime solverInitPolyTM solverStepPolyTM
    solverStepBits_of_done I hdone hB
  exact guardedBoolAux_outputsInTime_true listCheckPolyTM constFalseListTM
    (whileBitsAux solverInitPolyTM solverStepPolyTM) I hcond_eq hWhile

/-- Full uniform correctness and `P(n) * 1.3196 ^ (listExponent L)` runtime theorem for
`list3SolverAux` under `HasLowDegreeListTwoCondition`. -/
theorem list3SolverAux_spec (I : FinListGraph 3)
    (hCond : HasLowDegreeListTwoCondition I.2.1 I.2.2) :
    ∃ (b : Bool) (t : ℕ),
      (b = true ↔ I.2.1.HasListColoring I.2.2) ∧
      Nonempty (TM2OutputsInTime list3SolverAux.tm
        ((encodeFinListGraph I).map list3SolverAux.inputAlphabet.invFun)
        (some ((encodeBool b).map list3SolverAux.outputAlphabet.invFun)) t) ∧
      (t : ℝ) ≤ ((list3SolverPoly.eval I.1 : ℕ) : ℝ) *
        branchingRoot ^ (scaledListMeasure I.2.2) ∧
      (t : ℝ) ≤ ((list3SolverPoly.eval I.1 : ℕ) : ℝ) * (1.3196 : ℝ) ^ listExponent I.2.2 := by
  let m := scaledListMeasure I.2.2
  let T := Nat.floor (250 * branchingRoot ^ m) + 2
  let stT := (solverStepBits)^[T]
    (solverInitBits (encodeFinGraph ⟨I.1, I.2.1⟩, encodeFinListBits I.2.2))
  let t : ℕ := 3 * (encodeFinListGraph I).length +
    listCheckPolyTM.time.eval (encodeFinListGraph I).length + 6 +
    (solverInitPolyTM.time.eval (encodeFinListGraph I).length + (2 * stateTotalLen I.1 + 2) +
      T * (solverStepPolyTM.time.eval (stateTotalLen I.1) + 4 * stateTotalLen I.1 + 5) +
      (stateTotalLen I.1 + 3))
  have hT_le : Nat.floor (250 * branchingRoot ^ subScaledMeasure Finset.univ I.2.2) + 2 ≤ T := by
    rw [subScaledMeasure_univ]
  obtain ⟨_, hcol⟩ := solverRunBits_rel hCond.toRelaxed hT_le
  have hbr : (t : ℝ) ≤ ((list3SolverPoly.eval I.1 : ℕ) : ℝ) * branchingRoot ^ m := by
    have hlen_eq : (encodeFinListGraph I).length = lenListPoly.eval I.1 :=
      length_encodeFinListGraph_three_eq_poly I
    have hB_eq : stateTotalLen I.1 = stateLenPoly.eval I.1 := stateTotalLen_eq_poly I.1
    have hbase_eq : 3 * (encodeFinListGraph I).length +
        listCheckPolyTM.time.eval (encodeFinListGraph I).length + 6 +
        (solverInitPolyTM.time.eval (encodeFinListGraph I).length +
          (2 * stateTotalLen I.1 + 2) + (stateTotalLen I.1 + 3)) = list3BasePoly.eval I.1 := by
      simp only [list3BasePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, hlen_eq, hB_eq]
      omega
    have hstep_eq : solverStepPolyTM.time.eval (stateTotalLen I.1) + 4 * stateTotalLen I.1 + 5 =
        list3StepPoly.eval I.1 := by
      simp only [list3StepPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, hB_eq]
    have ht_split : t =
        list3BasePoly.eval I.1 + T * list3StepPoly.eval I.1 := by
      dsimp only [t]; rw [← hbase_eq, ← hstep_eq]; omega
    have hfl : (Nat.floor (250 * branchingRoot ^ m) : ℝ) ≤ 250 * branchingRoot ^ m :=
      Nat.floor_le (mul_nonneg (by norm_num) (pow_nonneg branchingRoot_nonneg m))
    have hpow1 : (1 : ℝ) ≤ branchingRoot ^ m := one_le_branchingRoot_pow m
    have hT_real : (T : ℝ) ≤ 252 * branchingRoot ^ m := by
      push_cast [T]; linarith
    have ht_real : (t : ℝ) ≤
        ((list3BasePoly.eval I.1 + 252 * list3StepPoly.eval I.1 : ℕ) : ℝ) *
          branchingRoot ^ m := by
      rw [ht_split]
      push_cast
      have hmul := mul_le_mul_of_nonneg_right hT_real (Nat.cast_nonneg (list3StepPoly.eval I.1))
      nlinarith [show (0 : ℝ) ≤ list3BasePoly.eval I.1 by positivity]
    have hpoly_le : list3BasePoly.eval I.1 + 252 * list3StepPoly.eval I.1 ≤
        list3SolverPoly.eval I.1 := by
      simp only [list3SolverPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      omega
    exact ht_real.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hpoly_le)
      (pow_nonneg branchingRoot_nonneg m))
  exact ⟨stateAns stT, t, hcol, ⟨list3SolverAux_outputsInTime_true I hCond⟩, hbr,
    hbr.trans (mul_le_mul_of_nonneg_left
      (pow_scaledListMeasure_le_rpow I.2.2) (Nat.cast_nonneg _))⟩

/-- Absolute constant prefactor absorbed from `list3SolverPoly` when every list has size at
least `2`. -/
noncomputable def list3SolverConst : ℕ :=
  Classical.choose (poly_mul_branchingRoot_pow_le list3SolverPoly)

theorem list3SolverConst_pos : 0 < list3SolverConst :=
  (Classical.choose_spec (poly_mul_branchingRoot_pow_le list3SolverPoly)).1

/-- Pure exponential runtime theorem for `list3SolverAux` when all color lists have size at
least `2` (so `I.1 ≤ scaledListMeasure I.2.2` and `list3SolverPoly` is absorbed into
`list3SolverConst`). -/
theorem list3SolverAux_spec_two_le (I : FinListGraph 3)
    (hCond : HasLowDegreeListTwoCondition I.2.1 I.2.2) (hL2 : ∀ v : Fin I.1, 2 ≤ (I.2.2 v).card) :
    ∃ (b : Bool) (t : ℕ),
      (b = true ↔ I.2.1.HasListColoring I.2.2) ∧
      Nonempty (TM2OutputsInTime list3SolverAux.tm
        ((encodeFinListGraph I).map list3SolverAux.inputAlphabet.invFun)
        (some ((encodeBool b).map list3SolverAux.outputAlphabet.invFun)) t) ∧
      (t : ℝ) ≤ (list3SolverConst : ℝ) * (1.3196 : ℝ) ^ listExponent I.2.2 := by
  obtain ⟨b, t, hcol, htm, hbr, _⟩ := list3SolverAux_spec I hCond
  have hcard : I.1 ≤ scaledListMeasure I.2.2 := by
    simpa only [Fintype.card_fin] using card_le_scaledListMeasure_of_two_le_card hL2
  have hpoly : list3SolverPoly.eval I.1 ≤ list3SolverPoly.eval (scaledListMeasure I.2.2) :=
    list3SolverPoly.monotone_eval_nat hcard
  have habs := (Classical.choose_spec (poly_mul_branchingRoot_pow_le list3SolverPoly)).2
    (scaledListMeasure I.2.2)
  rw [listExponent_eq_half_scaledListMeasure]
  refine ⟨b, t, hcol, htm, hbr.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hpoly)
    (pow_nonneg branchingRoot_nonneg _)).trans habs

/-- Fast polynomial-time rejection by `list3SolverAux` when `HasLowDegreeListTwoCondition` fails.
-/
theorem list3SolverAux_false_spec (I : FinListGraph 3)
    (hNot : ¬ HasLowDegreeListTwoCondition I.2.1 I.2.2) :
    ∃ t : ℕ,
      Nonempty (TM2OutputsInTime list3SolverAux.tm
        ((encodeFinListGraph I).map list3SolverAux.inputAlphabet.invFun)
        (some ((encodeBool false).map list3SolverAux.outputAlphabet.invFun)) t) ∧
      t ≤ list3SolverPoly.eval I.1 := by
  have hcond_f : checkLowDegList2Bits (encodeFinGraph ⟨I.1, I.2.1⟩) (encodeFinListBits I.2.2) =
      false := Bool.eq_false_iff.mpr (mt (checkLowDegList2Bits_iff I.2.1 I.2.2).mp hNot)
  refine ⟨_, ⟨guardedBoolAux_outputsInTime_false listCheckPolyTM constFalseListTM
    (whileBitsAux solverInitPolyTM solverStepPolyTM) I hcond_f⟩, ?_⟩
  have hlen_eq : (encodeFinListGraph I).length = lenListPoly.eval I.1 :=
    length_encodeFinListGraph_three_eq_poly I
  have hfail : 3 * (encodeFinListGraph I).length +
      listCheckPolyTM.time.eval (encodeFinListGraph I).length +
      constFalseListTM.time.eval (encodeFinListGraph I).length + 6 =
      list3FailPoly.eval I.1 := by
    simp only [list3FailPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hlen_eq]
  rw [hfail]
  simp only [list3SolverPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

end List3SolverMachine

/-! ### 3. Uniform Minimum-Degree-`6` `3`-Coloring Machine `minDegGe6SolverAux` (Corollary 2) -/

section MinDegGe6Machine

private noncomputable def minDegCheckPolyTM :
    TM2ComputableInPolyTime encodeFinGraph encodeBool
      (fun I ↦ checkMinDegGe6Bits (encodeFinGraph I)) :=
  reencodeInput
    (Classical.choice (computableInPolyTime_iff.mp computableInPolyTime_checkMinDegGe6Bits))
    encodeFinGraph (fun _ ↦ rfl) (fun _ ↦ rfl)

private noncomputable def constFalseGraphTM :
    TM2ComputableInPolyTime encodeFinGraph encodeBool (fun _ ↦ false) :=
  constComputableInPolyTime encodeFinGraph encodeBool false

private noncomputable def fixMaxDegPolyTM :
    TM2ComputableInPolyTime encodeFinGraph
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (fun I ↦ fixVertexMaxDegBits (encodeFinGraph I)) :=
  reencodeInput
    (Classical.choice (computableInPolyTime_iff.mp computableInPolyTime_fixVertexMaxDegBits))
    encodeFinGraph (fun _ ↦ rfl) (fun _ ↦ rfl)

private noncomputable def solverInitPairPolyTM :
    TM2ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) solverInitBits :=
  Classical.choice (computableInPolyTime_iff.mp computableInPolyTime_solverInitBits)

/-- Uniform multi-stack Turing machine deciding `3`-colorability on finite graphs of minimum
degree at least `6` (`Corollary 2`). -/
noncomputable def minDegGe6SolverAux : TM2ComputableAux Bool Bool :=
  guardedBoolAux minDegCheckPolyTM constFalseGraphTM
    (preCompAux fixMaxDegPolyTM (whileBitsAux solverInitPairPolyTM solverStepPolyTM))

private noncomputable def lenGraphPoly : Polynomial ℕ :=
  Polynomial.X ^ 2

/-- Polynomial runtime bound for fast rejection by `minDegGe6SolverAux` when minimum degree is
strictly below `6`. -/
noncomputable def minDegFailPoly : Polynomial ℕ :=
  Polynomial.C 3 * lenGraphPoly + minDegCheckPolyTM.time.comp lenGraphPoly +
    constFalseGraphTM.time.comp lenGraphPoly + Polynomial.C 6

private lemma minDegFailPoly_def :
    minDegFailPoly = Polynomial.C 3 * lenGraphPoly + minDegCheckPolyTM.time.comp lenGraphPoly +
      constFalseGraphTM.time.comp lenGraphPoly + Polynomial.C 6 := by rfl

private noncomputable def minDegBasePoly : Polynomial ℕ :=
  Polynomial.C 3 * lenGraphPoly + minDegCheckPolyTM.time.comp lenGraphPoly +
    fixMaxDegPolyTM.time.comp lenGraphPoly +
    Polynomial.C 2 * fixMaxDegPolyTM.outputBoundPoly.comp lenGraphPoly +
    solverInitPairPolyTM.time.comp lenListPoly +
    Polynomial.C 3 * stateLenPoly + Polynomial.C 13

private noncomputable def minDegPoly : Polynomial ℕ :=
  minDegBasePoly + Polynomial.C 252 * list3StepPoly

private noncomputable def minDegShiftedPoly : Polynomial ℕ :=
  minDegPoly.comp (Polynomial.X + Polynomial.C 1)

/-- Absolute constant prefactor absorbed from `minDegShiftedPoly` for `Corollary 2`. -/
noncomputable def minDegGe6SolverConst : ℕ :=
  Classical.choose (poly_mul_branchingRoot_pow_le minDegShiftedPoly)

theorem minDegGe6SolverConst_pos : 0 < minDegGe6SolverConst :=
  (Classical.choose_spec (poly_mul_branchingRoot_pow_le minDegShiftedPoly)).1

private theorem exists_fixList_of_minDegGe6 (I : FinGraph)
    (hdeg : ∀ v : Fin I.1, 6 ≤ Nat.card (I.2.neighborSet v)) :
    ∃ L : Fin I.1 → Finset (Fin 3),
      fixVertexMaxDegBits (encodeFinGraph I) = (encodeFinGraph I, encodeFinListBits L) ∧
      HasRelaxedLowDegreeCondition I.2 L ∧
      (I.2.HasListColoring L ↔ I.2.Colorable 3) ∧
      ((I.1 = 0 ∧ scaledListMeasure L = 0 ∧ maxDeg I.2 = 0) ∨
        (0 < I.1 ∧ I.1 - 1 ≤ scaledListMeasure L ∧
          (scaledListMeasure L : ℝ) / 2 ≤ (I.1 : ℝ) - 0.5 * (maxDeg I.2 : ℝ))) := by
  rcases Nat.eq_zero_or_pos I.1 with hn0 | hn
  · rcases I with ⟨n, G⟩
    subst hn0
    let L : Fin 0 → Finset (Fin 3) := Fin.elim0
    have hencG : encodeFinGraph ⟨0, G⟩ = [] :=
      List.eq_nil_of_length_eq_zero (by simp [length_encodeFinGraph])
    have hencL : encodeFinListBits L = [] :=
      List.eq_nil_of_length_eq_zero (by simp [length_encodeFinListBits])
    have hfix : fixVertexMaxDegBits (encodeFinGraph ⟨0, G⟩) =
        (encodeFinGraph ⟨0, G⟩, encodeFinListBits L) := by
      rw [hencG, hencL, fixVertexMaxDegBits_def]
      simp [fixVertexListBits_def]
    have hInv : HasRelaxedLowDegreeCondition G L :=
      hasRelaxedLowDegreeCondition_iff.mpr fun v _ _ ↦ Fin.elim0 v
    have hcol : G.HasListColoring L ↔ G.Colorable 3 := by
      refine ⟨fun ⟨C, _⟩ ↦ ⟨C⟩, fun _ ↦ ?_⟩
      exact ⟨Coloring.mk Fin.elim0 (fun {u} ↦ u.elim0), fun v ↦ v.elim0⟩
    have hm0 : scaledListMeasure L = 0 := by
      have hc3 : listSizeCount L 3 = 0 := by
        rw [listSizeCount_def, Finset.card_eq_zero]; ext v; exact v.elim0
      have hc2 : listSizeCount L 2 = 0 := by
        rw [listSizeCount_def, Finset.card_eq_zero]; ext v; exact v.elim0
      rw [scaledListMeasure_def, hc3, hc2]
    exact ⟨L, hfix, hInv, hcol, Or.inl ⟨rfl, hm0, maxDeg_eq_zero_of_isEmpty G⟩⟩
  · have hne : Nonempty (Fin I.1) := ⟨⟨0, hn⟩⟩
    obtain ⟨v₀, hv₀_max, hv₀_fix⟩ := fixVertexMaxDegBits_spec hn I.2
    let L := fixVertexList I.2 v₀
    have hInv : HasRelaxedLowDegreeCondition I.2 L :=
      (hasLowDegreeListTwoCondition_of_minDegree_ge_six L hdeg).toRelaxed
    have hcol : I.2.HasListColoring L ↔ I.2.Colorable 3 :=
      (colorable_three_iff_hasListColoring_fixVertexList v₀).symm
    have hΔ : maxDeg I.2 = Nat.card (I.2.neighborSet v₀) := maxDeg_eq_of_forall_le hv₀_max
    have h1Δ : 1 + Nat.card (I.2.neighborSet v₀) ≤ I.1 :=
      by simpa only [Fintype.card_fin] using one_add_natCard_neighborSet_le_card I.2 v₀
    have hc3 : listSizeCount L 3 = I.1 - 1 - Nat.card (I.2.neighborSet v₀) := by
      simpa only [Fintype.card_fin] using listSizeCount_fixVertexList_three I.2 v₀
    have hc2 : listSizeCount L 2 = Nat.card (I.2.neighborSet v₀) :=
      listSizeCount_fixVertexList_two I.2 v₀
    have hm : scaledListMeasure L = 2 * (I.1 - 1 - maxDeg I.2) + maxDeg I.2 := by
      rw [scaledListMeasure_def, hc3, hc2, hΔ]
    have hn1_le : I.1 - 1 ≤ scaledListMeasure L := by rw [hm]; omega
    have hm_real : (scaledListMeasure L : ℝ) / 2 ≤ (I.1 : ℝ) - 0.5 * (maxDeg I.2 : ℝ) := by
      rw [hm]
      have h1Δ' : 1 + maxDeg I.2 ≤ I.1 := hΔ ▸ h1Δ
      have hsub : ((I.1 - 1 - maxDeg I.2 : ℕ) : ℝ) = (I.1 : ℝ) - 1 - (maxDeg I.2 : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      push_cast
      rw [hsub]
      linarith
    exact ⟨L, hv₀_fix, hInv, hcol, Or.inr ⟨hn, hn1_le, hm_real⟩⟩

/-- Uniform correctness and pure `minDegGe6SolverConst * 1.3196 ^ (n - 0.5 * Δ)` runtime
theorem for `minDegGe6SolverAux` (`Corollary 2`). -/
theorem minDegGe6SolverAux_spec (I : FinGraph)
    (hdeg : ∀ v : Fin I.1, 6 ≤ Nat.card (I.2.neighborSet v)) :
    ∃ (b : Bool) (t : ℕ),
      (b = true ↔ I.2.Colorable 3) ∧
      Nonempty (TM2OutputsInTime minDegGe6SolverAux.tm
        ((encodeFinGraph I).map minDegGe6SolverAux.inputAlphabet.invFun)
        (some ((encodeBool b).map minDegGe6SolverAux.outputAlphabet.invFun)) t) ∧
      (t : ℝ) ≤ (minDegGe6SolverConst : ℝ) *
        (1.3196 : ℝ) ^ ((I.1 : ℝ) - 0.5 * (maxDeg I.2 : ℝ)) := by
  obtain ⟨L, hfix, hInv, hcol, hbounds⟩ := exists_fixList_of_minDegGe6 I hdeg
  let m := scaledListMeasure L
  let T := Nat.floor (250 * branchingRoot ^ m) + 2
  let stT := (solverStepBits)^[T]
    (solverInitBits (encodeFinGraph I, encodeFinListBits L))
  have hT_le : Nat.floor (250 * branchingRoot ^ subScaledMeasure Finset.univ L) + 2 ≤ T := by
    rw [subScaledMeasure_univ]
  obtain ⟨hdone, hsol⟩ := solverRunBits_rel hInv hT_le
  have hst0_len :
      (solverInitBits (encodeFinGraph I, encodeFinListBits L)).length = stateTotalLen I.1 := by
    rw [length_solverInitBits, length_encodeFinGraph, Nat.sqrt_eq]
  have hB : ∀ t ≤ T,
      ((solverStepBits)^[t] (solverInitBits (encodeFinGraph I, encodeFinListBits L))).length ≤
        stateTotalLen I.1 := fun t _ ↦ by
    refine (length_iterate_solverStepBits_le _ t).trans ?_
    rw [hst0_len, max_eq_left (stateTotalLen_ge_36 I.1)]
  have hWhile := whileBitsAux_outputsInTime solverInitPairPolyTM solverStepPolyTM
    solverStepBits_of_done (encodeFinGraph I, encodeFinListBits L) hdone hB
  have hWork := preCompAux_outputsInTime fixMaxDegPolyTM
    (whileBitsAux solverInitPairPolyTM solverStepPolyTM) I
    (by
      rw [hfix]
      exact hWhile)
  have hcond_t : checkMinDegGe6Bits (encodeFinGraph I) = true :=
    (checkMinDegGe6Bits_iff I.2).mpr hdeg
  have hFull := guardedBoolAux_outputsInTime_true minDegCheckPolyTM constFalseGraphTM
    (preCompAux fixMaxDegPolyTM (whileBitsAux solverInitPairPolyTM solverStepPolyTM))
    I hcond_t hWork
  let t : ℕ := 3 * (encodeFinGraph I).length +
    minDegCheckPolyTM.time.eval (encodeFinGraph I).length + 6 +
    (fixMaxDegPolyTM.time.eval (encodeFinGraph I).length +
      2 * fixMaxDegPolyTM.outputBoundPoly.eval (encodeFinGraph I).length + 2 +
      (solverInitPairPolyTM.time.eval
        (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
          (encodeFinGraph I, encodeFinListBits L)).length +
        (2 * stateTotalLen I.1 + 2) +
        T * (solverStepPolyTM.time.eval (stateTotalLen I.1) + 4 * stateTotalLen I.1 + 5) +
        (stateTotalLen I.1 + 3)))
  refine ⟨stateAns stT, t, hsol.trans hcol, ⟨hFull⟩, ?_⟩
  have hlenG : (encodeFinGraph I).length = lenGraphPoly.eval I.1 := by
    rw [length_encodeFinGraph]; simp [lenGraphPoly, sq]
  have hlenP :
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
        (encodeFinGraph I, encodeFinListBits L)).length = lenListPoly.eval I.1 := by
    rw [length_encodeProdList]
    simp only [id_eq]
    rw [length_encodeFinGraph, length_encodeFinListBits]
    simp [lenListPoly, sq, mul_comm]
  have hB_eq : stateTotalLen I.1 = stateLenPoly.eval I.1 := stateTotalLen_eq_poly I.1
  have hbase_eq : 3 * (encodeFinGraph I).length +
      minDegCheckPolyTM.time.eval (encodeFinGraph I).length + 6 +
      (fixMaxDegPolyTM.time.eval (encodeFinGraph I).length +
        2 * fixMaxDegPolyTM.outputBoundPoly.eval (encodeFinGraph I).length + 2 +
        (solverInitPairPolyTM.time.eval
          (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
            (encodeFinGraph I, encodeFinListBits L)).length +
          (2 * stateTotalLen I.1 + 2) + (stateTotalLen I.1 + 3))) =
        minDegBasePoly.eval I.1 := by
    simp only [minDegBasePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hlenG, hlenP, hB_eq]
    omega
  have hstep_eq : solverStepPolyTM.time.eval (stateTotalLen I.1) + 4 * stateTotalLen I.1 + 5 =
      list3StepPoly.eval I.1 := by
    simp only [list3StepPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, hB_eq]
  have ht_split : t = minDegBasePoly.eval I.1 + T * list3StepPoly.eval I.1 := by
    dsimp only [t]; rw [← hbase_eq, ← hstep_eq]; omega
  have hfl : (Nat.floor (250 * branchingRoot ^ m) : ℝ) ≤ 250 * branchingRoot ^ m :=
    Nat.floor_le (mul_nonneg (by norm_num) (pow_nonneg branchingRoot_nonneg m))
  have hpow1 : (1 : ℝ) ≤ branchingRoot ^ m := one_le_branchingRoot_pow m
  have hT_real : (T : ℝ) ≤ 252 * branchingRoot ^ m := by push_cast [T]; linarith
  have ht_br : (t : ℝ) ≤ ((minDegPoly.eval I.1 : ℕ) : ℝ) * branchingRoot ^ m := by
    rw [ht_split]
    have hpoly : minDegBasePoly.eval I.1 + 252 * list3StepPoly.eval I.1 =
        minDegPoly.eval I.1 := by
      simp [minDegPoly]
    rw [← hpoly]
    push_cast
    have hmul := mul_le_mul_of_nonneg_right hT_real (Nat.cast_nonneg (list3StepPoly.eval I.1))
    nlinarith [show (0 : ℝ) ≤ minDegBasePoly.eval I.1 by positivity]
  have hn_le_m1 : I.1 ≤ m + 1 := by
    rcases hbounds with ⟨hn0, hm0, _⟩ | ⟨_, hn1_le, _⟩ <;> omega
  have hpoly_shift : minDegPoly.eval I.1 ≤ minDegShiftedPoly.eval m := by
    have h1 := minDegPoly.monotone_eval_nat hn_le_m1
    simpa [minDegShiftedPoly, Polynomial.eval_comp] using h1
  have habs := (Classical.choose_spec (poly_mul_branchingRoot_pow_le minDegShiftedPoly)).2 m
  have hexp_le : (m : ℝ) / 2 ≤ (I.1 : ℝ) - 0.5 * (maxDeg I.2 : ℝ) := by
    rcases hbounds with ⟨hn0, hm0, hΔ0⟩ | ⟨_, _, hm_real⟩
    · simp only [hn0, show m = scaledListMeasure L from rfl, hm0, hΔ0]
      norm_num
    · exact hm_real
  have hpow_rpow : (1.3196 : ℝ) ^ ((m : ℝ) / 2) ≤
      (1.3196 : ℝ) ^ ((I.1 : ℝ) - 0.5 * (maxDeg I.2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  calc (t : ℝ)
      ≤ ((minDegPoly.eval I.1 : ℕ) : ℝ) * branchingRoot ^ m := ht_br
    _ ≤ ((minDegShiftedPoly.eval m : ℕ) : ℝ) * branchingRoot ^ m :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hpoly_shift)
          (pow_nonneg branchingRoot_nonneg m)
    _ ≤ (minDegGe6SolverConst : ℝ) * (1.3196 : ℝ) ^ ((m : ℝ) / 2) := habs
    _ ≤ (minDegGe6SolverConst : ℝ) * (1.3196 : ℝ) ^ ((I.1 : ℝ) - 0.5 * (maxDeg I.2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_rpow (Nat.cast_nonneg _)

/-- Fast polynomial-time rejection by `minDegGe6SolverAux` when minimum degree is `< 6`. -/
theorem minDegGe6SolverAux_false_spec (I : FinGraph)
    (hNot : ¬ ∀ v : Fin I.1, 6 ≤ Nat.card (I.2.neighborSet v)) :
    ∃ t : ℕ,
      Nonempty (TM2OutputsInTime minDegGe6SolverAux.tm
        ((encodeFinGraph I).map minDegGe6SolverAux.inputAlphabet.invFun)
        (some ((encodeBool false).map minDegGe6SolverAux.outputAlphabet.invFun)) t) ∧
      t ≤ minDegFailPoly.eval I.1 := by
  have hcond_f : checkMinDegGe6Bits (encodeFinGraph I) = false :=
    Bool.eq_false_iff.mpr (mt (checkMinDegGe6Bits_iff I.2).mp hNot)
  refine ⟨_, ⟨guardedBoolAux_outputsInTime_false minDegCheckPolyTM constFalseGraphTM
    (preCompAux fixMaxDegPolyTM (whileBitsAux solverInitPairPolyTM solverStepPolyTM))
    I hcond_f⟩, ?_⟩
  have hlenG : (encodeFinGraph I).length = lenGraphPoly.eval I.1 := by
    rw [length_encodeFinGraph]; simp [lenGraphPoly, sq]
  rw [minDegFailPoly_def]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    hlenG]
  omega

end MinDegGe6Machine

end Papers.arxiv_2104_06547
