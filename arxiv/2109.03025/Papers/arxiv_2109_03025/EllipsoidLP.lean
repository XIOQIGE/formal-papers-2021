module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03025.EllipsoidGeom
public import Papers.arxiv_2109_03025.EllipsoidPolytope
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace Papers.arxiv_2109_03025

open Matrix MeasureTheory Cslib.Complexity

/-! ### 4. Executable integer separation oracle and dyadic ellipsoid update -/

/-- Exact integer dot product of length `n`. -/
@[expose] def intDot (n : ℕ) (a b : List ℤ) : ℤ :=
  ((List.range n).map fun j => a.getD j 0 * b.getD j 0).sum

/-- Signed integer unit vector `s • e_j` of length `n`. -/
@[expose] def signedUnitVec (n j : ℕ) (s : ℤ) : List ℤ :=
  (List.range n).map fun k => if k = j then s else 0

/-- Exact integer separation oracle for `lpPolytope C n Keps R` queried at `c = (1 / Q) • z`.
Returns `none` iff `c ∈ lpPolytope C n Keps R`; otherwise returns a nonzero integer separating
normal `a` with `a ⬝ᵥ x < a ⬝ᵥ c` for every `x ∈ lpPolytope C n Keps R`. -/
@[expose] def lpSeparate (C : List LinearInequality) (n Keps R Q : ℕ) (z : List ℤ) :
    Option (List ℤ) :=
  let QR : ℤ := (Q : ℤ) * (R : ℤ)
  match (List.range n).find? fun j => decide (z.getD j 0 > QR) || decide (z.getD j 0 < -QR) with
  | some j => some (signedUnitVec n j (if z.getD j 0 > QR then 1 else -1))
  | none =>
    match C.find? fun c =>
        decide ((Keps : ℤ) * intDot n c.coeffs z > (Q : ℤ) * ((Keps : ℤ) * c.bound + 1)) with
    | some c => some ((List.range n).map fun j => c.coeffs.getD j 0)
    | none => none

/-- One fixed-point dyadic central-cut ellipsoid iteration on `(found, M, z)`. -/
@[expose] def lpEllipsoidStep (C : List LinearInequality) (n Keps R Q : ℕ)
    (st : Bool × List (List ℤ) × List ℤ) : Bool × List (List ℤ) × List ℤ :=
  if st.1 then st
  else
    let M := st.2.1
    let z := st.2.2
    match lpSeparate C n Keps R Q z with
    | none => (true, M, z)
    | some a =>
      let v : List ℤ := (List.range n).map fun i =>
        ((List.range n).map fun j => Cslib.rowEntry M i j * a.getD j 0).sum
      let qInt : ℕ := (intDot n a v).toNat
      if qInt = 0 then st
      else
        let sInt : ℕ := Nat.sqrt (Q * qInt)
        if sInt = 0 then st
        else
          let numAlpha : ℕ := (4 * n * (n + 1) + 1) * n ^ 2
          let denAlpha : ℕ := 4 * n * (n + 1) * (n ^ 2 - 1)
          let denMat : ℕ := denAlpha * (n + 1) * qInt
          let M' : List (List ℤ) := Cslib.tabulateTable n n fun i j =>
            let numer : ℤ := (numAlpha : ℤ) *
              ((((n + 1 : ℕ) * qInt : ℕ) : ℤ) * Cslib.rowEntry M i j -
                2 * v.getD i 0 * v.getD j 0)
            intDivPos numer denMat
          let denCenter : ℕ := (n + 1) * sInt
          let z' : List ℤ := (List.range n).map fun i =>
            z.getD i 0 - intDivPos ((Q : ℤ) * v.getD i 0) denCenter
          (false, M', z')

/-- Initial dyadic ellipsoid state `(false, Q * (n * R²) • I_n, 0)`. -/
@[expose] def lpInitState (n R Q : ℕ) : Bool × List (List ℤ) × List ℤ :=
  let diag : ℤ := (Q : ℤ) * ((n : ℤ) * (R : ℤ) ^ 2)
  (false, Cslib.tabulateTable n n (fun i j => if i = j then diag else 0), List.replicate n 0)

/-- Full finite-precision dyadic ellipsoid decider for `Cslib.Complexity.LPFeasibility`. -/
@[expose] def lpDecide (C : List LinearInequality) : Bool :=
  if !lpZeroRowCheck C then false
  else
    let n := lpMaxCols C
    if n = 0 then true
    else if n = 1 then lpSolveDim1 C
    else
      let S := lpSizeParam C
      let Keps := lpKeps C.length S
      let R := lpRadiusR n S
      let N := lpNumSteps n S
      let Q := lpScaleQ n S
      ((List.range N).foldl (fun st _ => lpEllipsoidStep C n Keps R Q st) (lpInitState n R Q)).1

theorem intDot_eq (n : ℕ) (a b : List ℤ) :
    intDot n a b = ((List.range n).map fun j => a.getD j 0 * b.getD j 0).sum := rfl

theorem signedUnitVec_eq (n j : ℕ) (s : ℤ) :
    signedUnitVec n j s = (List.range n).map fun k => if k = j then s else 0 := rfl

theorem lpSeparate_eq (C : List LinearInequality) (n Keps R Q : ℕ) (z : List ℤ) :
    lpSeparate C n Keps R Q z =
      let QR : ℤ := (Q : ℤ) * (R : ℤ)
      match (List.range n).find? fun j =>
          decide (z.getD j 0 > QR) || decide (z.getD j 0 < -QR) with
      | some j => some (signedUnitVec n j (if z.getD j 0 > QR then 1 else -1))
      | none =>
        match C.find? fun c =>
            decide ((Keps : ℤ) * intDot n c.coeffs z >
              (Q : ℤ) * ((Keps : ℤ) * c.bound + 1)) with
        | some c => some ((List.range n).map fun j => c.coeffs.getD j 0)
        | none => none := rfl

theorem lpEllipsoidStep_eq (C : List LinearInequality) (n Keps R Q : ℕ)
    (st : Bool × List (List ℤ) × List ℤ) :
    lpEllipsoidStep C n Keps R Q st =
      if st.1 then st
      else
        let M := st.2.1; let z := st.2.2
        match lpSeparate C n Keps R Q z with
        | none => (true, M, z)
        | some a =>
          let v : List ℤ := (List.range n).map fun i =>
            ((List.range n).map fun j => Cslib.rowEntry M i j * a.getD j 0).sum
          let qInt : ℕ := (intDot n a v).toNat
          if qInt = 0 then st
          else
            let sInt : ℕ := Nat.sqrt (Q * qInt)
            if sInt = 0 then st
            else
              let numAlpha : ℕ := (4 * n * (n + 1) + 1) * n ^ 2
              let denAlpha : ℕ := 4 * n * (n + 1) * (n ^ 2 - 1)
              let denMat : ℕ := denAlpha * (n + 1) * qInt
              let M' : List (List ℤ) := Cslib.tabulateTable n n fun i j =>
                let numer : ℤ := (numAlpha : ℤ) *
                  ((((n + 1 : ℕ) * qInt : ℕ) : ℤ) * Cslib.rowEntry M i j -
                    2 * v.getD i 0 * v.getD j 0)
                intDivPos numer denMat
              let denCenter : ℕ := (n + 1) * sInt
              let z' : List ℤ := (List.range n).map fun i =>
                z.getD i 0 - intDivPos ((Q : ℤ) * v.getD i 0) denCenter
              (false, M', z') := rfl

theorem lpDecide_eq (C : List LinearInequality) :
    lpDecide C =
      if !lpZeroRowCheck C then false
      else
        let n := lpMaxCols C
        if n = 0 then true
        else if n = 1 then lpSolveDim1 C
        else
          let S := lpSizeParam C; let Keps := lpKeps C.length S
          let R := lpRadiusR n S; let N := lpNumSteps n S; let Q := lpScaleQ n S
          ((List.range N).foldl (fun st _ => lpEllipsoidStep C n Keps R Q st)
            (lpInitState n R Q)).1 := rfl

/-! ### 5. Correctness of `lpSeparate`, `lpEllipsoidStep`, and `lpDecide` -/

/-- Interpret an integer `n × n` table `M` scaled by `1 / Q` as a real matrix. -/
@[expose] noncomputable def scaledMatrix (n Q : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (Cslib.rowEntry M i.val j.val : ℝ) / (Q : ℝ)

/-- Interpret an integer list `z` scaled by `1 / Q` as a real vector in `ℝ^n`. -/
@[expose] noncomputable def scaledVec (n Q : ℕ) (z : List ℤ) : Fin n → ℝ :=
  fun i => (z.getD i.val 0 : ℝ) / (Q : ℝ)

private theorem list_sum_map_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j.val := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

private theorem intDot_eq_sum (n : ℕ) (a b : List ℤ) :
    intDot n a b = ∑ j : Fin n, a.getD j.val 0 * b.getD j.val 0 :=
  list_sum_map_range n (fun j => a.getD j 0 * b.getD j 0)

private theorem lpSeparate_spec {C : List LinearInequality}
    (hzero : lpZeroRowCheck C = true) {Keps R Q : ℕ} (hKeps : 0 < Keps) (hQ : 0 < Q)
    (z : List ℤ) :
    let n := lpMaxCols C
    let c := scaledVec n Q z
    (lpSeparate C n Keps R Q z = none → c ∈ lpPolytope C n Keps R) ∧
    (∀ a, lpSeparate C n Keps R Q z = some a →
      a.length = n ∧
      (fun j : Fin n => (a.getD j.val 0 : ℝ)) ≠ 0 ∧
      (∀ x ∈ lpPolytope C n Keps R,
        (fun j : Fin n => (a.getD j.val 0 : ℝ)) ⬝ᵥ x ≤
          (fun j : Fin n => (a.getD j.val 0 : ℝ)) ⬝ᵥ c)) := by
  intro n c
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hKepsR : (0 : ℝ) < (Keps : ℝ) := by exact_mod_cast hKeps
  unfold lpSeparate
  dsimp only
  cases hbox : (List.range n).find? fun j =>
      decide (z.getD j 0 > (Q : ℤ) * (R : ℤ)) || decide (z.getD j 0 < -((Q : ℤ) * (R : ℤ))) with
  | some j =>
    have hj_mem := List.mem_of_find?_eq_some hbox
    have hj_lt : j < n := List.mem_range.mp hj_mem
    have hj_pred := List.find?_some hbox
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hj_pred
    constructor
    · intro h; cases h
    · intro a ha
      obtain rfl := Option.some.inj ha
      refine ⟨by simp [signedUnitVec], ?_, fun x hx => ?_⟩
      · intro h0
        have hval := congrFun h0 ⟨j, hj_lt⟩
        simp only [signedUnitVec, List.getD_eq_getElem, List.length_map, List.length_range, hj_lt,
          List.getElem_map, List.getElem_range, ↓reduceIte, Pi.zero_apply] at hval
        split_ifs at hval <;> norm_num at hval
      · have hdot : ∀ u : Fin n → ℝ,
            (fun k : Fin n => ((signedUnitVec n j
              (if z.getD j 0 > (Q : ℤ) * (R : ℤ) then 1 else -1)).getD k.val 0 : ℝ)) ⬝ᵥ u =
              (if z.getD j 0 > (Q : ℤ) * (R : ℤ) then (1 : ℝ) else -1) * u ⟨j, hj_lt⟩ := by
          intro u
          simp only [dotProduct]
          rw [Finset.sum_eq_single ⟨j, hj_lt⟩]
          · simp only [signedUnitVec, List.getD_eq_getElem, List.length_map, List.length_range,
              hj_lt, List.getElem_map, List.getElem_range, ↓reduceIte]
            split_ifs <;> simp
          · intro k _ hkj
            have hne : k.val ≠ j := fun h => hkj (Fin.ext h)
            simp [signedUnitVec, k.isLt, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdot x, hdot c]
        have hxj := abs_le.mp (hx.2 ⟨j, hj_lt⟩)
        split_ifs with hgt
        · simp only [one_mul, c, scaledVec]
          have hgtR : (Q : ℝ) * (R : ℝ) < (z.getD j 0 : ℝ) := by exact_mod_cast hgt
          have : (R : ℝ) < (z.getD j 0 : ℝ) / (Q : ℝ) := by
            rw [lt_div_iff₀ hQR]; linarith
          linarith [hxj.2]
        · have hlt : z.getD j 0 < -((Q : ℤ) * (R : ℤ)) := hj_pred.resolve_left hgt
          simp only [neg_one_mul, c, scaledVec]
          have hltR : (z.getD j 0 : ℝ) < -((Q : ℝ) * (R : ℝ)) := by exact_mod_cast hlt
          have : (z.getD j 0 : ℝ) / (Q : ℝ) < -(R : ℝ) := by
            rw [div_lt_iff₀ hQR]; linarith
          linarith [hxj.1]
  | none =>
    have hbox_ok : ∀ j : Fin n, |c j| ≤ (R : ℝ) := by
      intro j
      have hnot := List.find?_eq_none.mp hbox j.val (List.mem_range.mpr j.isLt)
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hnot
      simp only [c, scaledVec, abs_div, abs_of_pos hQR, div_le_iff₀ hQR, abs_le]
      have h1 : -((Q : ℝ) * (R : ℝ)) ≤ (z.getD j.val 0 : ℝ) := by exact_mod_cast hnot.2
      have h2 : (z.getD j.val 0 : ℝ) ≤ (Q : ℝ) * (R : ℝ) := by exact_mod_cast hnot.1
      constructor <;> linarith
    cases hcon : C.find? fun r =>
        decide ((Keps : ℤ) * intDot n r.coeffs z > (Q : ℤ) * ((Keps : ℤ) * r.bound + 1)) with
    | none =>
      refine ⟨fun _ => ⟨fun i => ?_, hbox_ok⟩, fun _ h => by cases h⟩
      have hnot := List.find?_eq_none.mp hcon C[i.val] (List.getElem_mem i.isLt)
      simp only [decide_eq_true_eq, not_lt] at hnot
      rw [intDot_eq_sum] at hnot
      have hR : (Keps : ℝ) *
          (∑ j : Fin n, (C[i.val].coeffs.getD j.val 0 : ℝ) * (z.getD j.val 0 : ℝ)) ≤
          (Q : ℝ) * ((Keps : ℝ) * (C[i.val].bound : ℝ) + 1) := by exact_mod_cast hnot
      have hmul : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ c) i =
          (∑ j : Fin n, (C[i.val].coeffs.getD j.val 0 : ℝ) * (z.getD j.val 0 : ℝ)) / (Q : ℝ) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix,
          Matrix.of_apply, c, scaledVec, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hmul, LPFeasibility.rhs]
      have hdiv :
          (∑ j : Fin n, (C[i.val].coeffs.getD j.val 0 : ℝ) * (z.getD j.val 0 : ℝ)) / (Q : ℝ) ≤
          ((Keps : ℝ) * (C[i.val].bound : ℝ) + 1) / (Keps : ℝ) := by
        rw [div_le_div_iff₀ hQR hKepsR]; linarith
      have hsplit : ((Keps : ℝ) * (C[i.val].bound : ℝ) + 1) / (Keps : ℝ) =
          (C[i.val].bound : ℝ) + 1 / (Keps : ℝ) := by
        field_simp [hKepsR.ne']
      linarith
    | some row =>
      have hrow_mem := List.mem_of_find?_eq_some hcon
      have hrow_pred := List.find?_some hcon
      simp only [decide_eq_true_eq] at hrow_pred
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow_mem
      constructor
      · intro h; cases h
      · intro a ha
        obtain rfl := Option.some.inj ha
        have ha_vec : (fun j : Fin n =>
            (((List.range n).map fun k => C[i].coeffs.getD k 0).getD j.val 0 : ℝ)) =
            fun j : Fin n => (C[i].coeffs.getD j.val 0 : ℝ) := by
          ext j; simp [j.isLt]
        refine ⟨by simp, ?_, fun x hx => ?_⟩
        · rw [ha_vec]
          intro h0
          -- If all entries of `C[i].coeffs` vanish, `lpZeroRowCheck` gives `0 ≤ C[i].bound`,
          -- contradicting `0 > Q * (Keps * bound + 1)`!
          have hall0 : ∀ w ∈ C[i].coeffs, w = 0 := by
            intro w hw
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
            have hjn : j < n := hj.trans_le (lpMaxCols_ge (List.getElem_mem hi))
            have hv := congrFun h0 ⟨j, hjn⟩
            simp only [Pi.zero_apply] at hv
            rw [List.getD_eq_getElem _ _ hj] at hv
            exact_mod_cast hv
          have hz := List.all_eq_true.mp hzero C[i] (List.getElem_mem hi)
          simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_false, decide_eq_true_eq] at hz
          have hb0 : 0 ≤ C[i].bound := by
            rcases hz with ⟨w, hw, hne⟩ | hb
            · exact absurd (hall0 w hw) hne
            · exact hb
          have hdot0 : intDot n C[i].coeffs z = 0 := by
            rw [intDot_eq_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hv := congrFun h0 j
            simp only [Pi.zero_apply] at hv
            have hj0 : C[i].coeffs.getD j.val 0 = 0 := by exact_mod_cast hv
            rw [hj0, zero_mul]
          rw [hdot0, mul_zero] at hrow_pred
          have : (0 : ℤ) < (Q : ℤ) * ((Keps : ℤ) * C[i].bound + 1) := by positivity
          omega
        · rw [ha_vec]
          have hxi := hx.1 ⟨i, hi⟩
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, LPFeasibility.matrix,
            Matrix.of_apply, LPFeasibility.rhs] at hxi
          rw [intDot_eq_sum] at hrow_pred
          have hR : (Q : ℝ) * ((Keps : ℝ) * (C[i].bound : ℝ) + 1) <
              (Keps : ℝ) *
                (∑ j : Fin n, (C[i].coeffs.getD j.val 0 : ℝ) * (z.getD j.val 0 : ℝ)) := by
            exact_mod_cast hrow_pred
          have hdot_c : (fun j : Fin n => (C[i].coeffs.getD j.val 0 : ℝ)) ⬝ᵥ c =
              (∑ j : Fin n, (C[i].coeffs.getD j.val 0 : ℝ) * (z.getD j.val 0 : ℝ)) / (Q : ℝ) := by
            simp only [dotProduct, c, scaledVec, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hdot_c]
          have hgt : (C[i].bound : ℝ) + 1 / (Keps : ℝ) <
              (∑ j : Fin n, (C[i].coeffs.getD j.val 0 : ℝ) * (z.getD j.val 0 : ℝ)) / (Q : ℝ) := by
            have hsplit : (C[i].bound : ℝ) + 1 / (Keps : ℝ) =
                ((Keps : ℝ) * (C[i].bound : ℝ) + 1) / (Keps : ℝ) := by field_simp [hKepsR.ne']
            rw [hsplit, div_lt_div_iff₀ hKepsR hQR]; linarith
          exact hxi.trans hgt.le

/-- Inductive invariant of the dyadic ellipsoid loop at step `k ≤ N`. -/
@[expose] def EllipsoidLoopInv (C : List LinearInequality) (k : ℕ)
    (st : Bool × List (List ℤ) × List ℤ) : Prop :=
  let n := lpMaxCols C
  let S := lpSizeParam C
  let Keps := lpKeps C.length S
  let R := lpRadiusR n S
  let Q := lpScaleQ n S
  let A := scaledMatrix n Q st.2.1
  let c := scaledVec n Q st.2.2
  let lmin : ℝ := (1 / 4 : ℝ) ^ k * ((n : ℝ) * (R : ℝ) ^ 2)
  let lmax : ℝ := (2 : ℝ) ^ k * ((n : ℝ) * (R : ℝ) ^ 2)
  Cslib.IsTableShape n n st.2.1 ∧
  st.2.2.length = n ∧
  A.PosDef ∧
  (∀ u : Fin n → ℝ, lmin * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u)) ∧
  (∀ u : Fin n → ℝ, u ⬝ᵥ (A *ᵥ u) ≤ lmax * (u ⬝ᵥ u)) ∧
  (∀ i < n, ∀ j < n, (Cslib.rowEntry st.2.1 i j).natAbs ≤ Q * 2 ^ k * n * R ^ 2) ∧
  (∀ i < n, (st.2.2.getD i 0).natAbs ≤ Q * k * (2 ^ k * n * R + 1)) ∧
  (st.1 = true → c ∈ lpPolytope C n Keps R) ∧
  (st.1 = false →
    lpPolytope C n Keps R ⊆ ellipsoid A c ∧
    volume (ellipsoid A c) ≤
      ENNReal.ofReal (Real.exp (-(k : ℝ) / (4 * ((n : ℝ) + 1)))) *
        volume (ellipsoid (((n : ℝ) * (R : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0))

/-- Helper: Cauchy–Schwarz entry bound `|A i j| ≤ lmax` for `A.PosDef` with `A ⪯ lmax • I`. -/
private theorem abs_entry_le_of_quadForm_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {lmax : ℝ} (hlmax : 0 ≤ lmax)
    (hhi : ∀ u : Fin n → ℝ, u ⬝ᵥ (A *ᵥ u) ≤ lmax * (u ⬝ᵥ u)) (i j : Fin n) :
    |A i j| ≤ lmax := by
  have hcs := posDef_cauchySchwarz hA (Pi.single i 1) (Pi.single j 1)
  have hij : (Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single j 1) = A i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hii : (Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single i 1) ≤ lmax := by
    have h := hhi (Pi.single i 1)
    simpa [dotProduct, Pi.single_apply] using h
  have hjj : (Pi.single j (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single j 1) ≤ lmax := by
    have h := hhi (Pi.single j 1)
    simpa [dotProduct, Pi.single_apply] using h
  rw [hij] at hcs
  have hsq : (A i j) ^ 2 ≤ lmax ^ 2 := by
    rw [sq lmax]
    exact hcs.trans (mul_le_mul hii hjj (posDef_quadForm_nonneg hA _) hlmax)
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg hlmax] at habs

/-- Helper: `|(A *ᵥ a) i| ≤ √(lmax * (aᵀ A a))` for `A.PosDef` with `A ⪯ lmax • I`. -/
private theorem abs_mulVec_le_sqrt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) {lmax : ℝ} (_hlmax : 0 ≤ lmax)
    (hhi : ∀ u : Fin n → ℝ, u ⬝ᵥ (A *ᵥ u) ≤ lmax * (u ⬝ᵥ u)) (a : Fin n → ℝ) (i : Fin n) :
    |(A *ᵥ a) i| ≤ Real.sqrt (lmax * (a ⬝ᵥ (A *ᵥ a))) := by
  have hcs := posDef_cauchySchwarz hA (Pi.single i 1) a
  have h1 : (Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ a) = (A *ᵥ a) i := by
    simp [dotProduct, Pi.single_apply]
  have hii : (Pi.single i (1 : ℝ)) ⬝ᵥ (A *ᵥ Pi.single i 1) ≤ lmax := by
    have h := hhi (Pi.single i 1); simpa [dotProduct, Pi.single_apply] using h
  rw [h1] at hcs
  have hsq : ((A *ᵥ a) i) ^ 2 ≤ lmax * (a ⬝ᵥ (A *ᵥ a)) :=
    hcs.trans (mul_le_mul_of_nonneg_right hii (posDef_quadForm_nonneg hA a))
  calc |(A *ᵥ a) i| = Real.sqrt (((A *ᵥ a) i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (lmax * (a ⬝ᵥ (A *ᵥ a))) := Real.sqrt_le_sqrt hsq

attribute [local irreducible] lpExpE lpBoundM lpNumSteps lpPrecP lpScaleQ lpKeps lpRadiusR

private theorem lpEllipsoidStep_preserves {C : List LinearInequality}
    (hzero : lpZeroRowCheck C = true) (hn : 2 ≤ lpMaxCols C)
    {k : ℕ} (hk : k < lpNumSteps (lpMaxCols C) (lpSizeParam C))
    {st : Bool × List (List ℤ) × List ℤ} (hinv : EllipsoidLoopInv C k st) :
    EllipsoidLoopInv C (k + 1)
      (lpEllipsoidStep C (lpMaxCols C) (lpKeps C.length (lpSizeParam C))
        (lpRadiusR (lpMaxCols C) (lpSizeParam C))
        (lpScaleQ (lpMaxCols C) (lpSizeParam C)) st) := by
  rcases st with ⟨flag, M, z⟩
  let n := lpMaxCols C
  let S := lpSizeParam C
  let Keps := lpKeps C.length S
  let R := lpRadiusR n S
  let N := lpNumSteps n S
  let p := lpPrecP n S
  let Q := lpScaleQ n S
  have hQ_pos : 0 < Q := by dsimp only [Q]; rw [lpScaleQ_eq]; positivity
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hKeps_pos : 0 < Keps := by dsimp only [Keps]; rw [lpKeps_eq, lpBoundM_eq]; positivity
  have hR_pos : 0 < R := by dsimp only [R]; rw [lpRadiusR_eq, lpBoundM_eq]; positivity
  have hn_pos : 0 < n := by omega
  have hM_ge1 : 1 ≤ lpBoundM S := by rw [lpBoundM_eq]; exact Nat.one_le_two_pow
  rcases hinv with ⟨hsh, hzlen, hApd, hAlo, hAhi, hM_ent, hz_ent, htrue, hfalse⟩
  unfold lpEllipsoidStep
  dsimp only
  cases flag with
  | true =>
    simp only [↓reduceIte]
    refine ⟨hsh, hzlen, hApd, fun u => ?_, fun u => ?_, fun i hi j hj => ?_, fun i hi => ?_,
      fun _ => htrue rfl, fun h => by cases h⟩
    · have h1 := hAlo u
      have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hpow : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4 : ℝ) ^ k := by
        rw [pow_succ]; nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]
      have hcoeff : (1 / 4 : ℝ) ^ (k + 1) * ((n : ℝ) * (R : ℝ) ^ 2) ≤
          (1 / 4 : ℝ) ^ k * ((n : ℝ) * (R : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      exact (mul_le_mul_of_nonneg_right hcoeff huu).trans h1
    · have h1 := hAhi u
      have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
        rw [pow_succ]; nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      have hcoeff : (2 : ℝ) ^ k * ((n : ℝ) * (R : ℝ) ^ 2) ≤
          (2 : ℝ) ^ (k + 1) * ((n : ℝ) * (R : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right hcoeff huu)
    · exact (hM_ent i hi j hj).trans (by
        have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
        gcongr)
    · exact (hz_ent i hi).trans (by
        have h1 : k ≤ k + 1 := Nat.le_succ k
        have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
        gcongr)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hsep := lpSeparate_spec (R := R) hzero hKeps_pos hQ_pos z
    dsimp only at hsep
    cases hsep_res : lpSeparate C n Keps R Q z with
    | none =>
      refine ⟨hsh, hzlen, hApd, fun u => ?_, fun u => ?_, fun i hi j hj => ?_, fun i hi => ?_,
        fun _ => hsep.1 hsep_res, fun h => by cases h⟩
      · have h1 := hAlo u
        have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have hpow : (1 / 4 : ℝ) ^ (k + 1) ≤ (1 / 4 : ℝ) ^ k := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (by positivity)) huu).trans h1
      · have h1 := hAhi u
        have huu : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (by positivity)) huu)
      · exact (hM_ent i hi j hj).trans (by
          have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
          gcongr)
      · exact (hz_ent i hi).trans (by
          have h1 : k ≤ k + 1 := Nat.le_succ k
          have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
          gcongr)
    | some a =>
      obtain ⟨halen, ha_ne, ha_sep⟩ := hsep.2 a hsep_res
      let A := scaledMatrix n Q M
      let c := scaledVec n Q z
      let aR : Fin n → ℝ := fun j => (a.getD j.val 0 : ℝ)
      let lmin : ℝ := (1 / 4 : ℝ) ^ k * ((n : ℝ) * (R : ℝ) ^ 2)
      let lmax : ℝ := (2 : ℝ) ^ k * ((n : ℝ) * (R : ℝ) ^ 2)
      have hlmin_pos : 0 < lmin := by positivity
      have hlmax_pos : 0 < lmax := by positivity
      -- Since `a` is a nonzero integer vector, `aR ⬝ᵥ aR ≥ 1`
      have haa_ge1 : (1 : ℝ) ≤ aR ⬝ᵥ aR := by
        have hex : ∃ j : Fin n, a.getD j.val 0 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply ha_ne
          ext j; simp only [Pi.zero_apply, hall j, Int.cast_zero]
        obtain ⟨j₀, hj₀⟩ := hex
        have hsq1 : (1 : ℝ) ≤ aR j₀ * aR j₀ := by
          have : (1 : ℤ) ≤ a.getD j₀.val 0 * a.getD j₀.val 0 := by
            have h1 : 1 ≤ (a.getD j₀.val 0).natAbs := Int.natAbs_pos.mpr hj₀
            have h2 : a.getD j₀.val 0 * a.getD j₀.val 0 =
                ((a.getD j₀.val 0).natAbs * (a.getD j₀.val 0).natAbs : ℕ) := by
              rw [Nat.cast_mul, ← Int.natAbs_mul_self]; simp
            rw [h2]; exact_mod_cast Nat.mul_pos h1 h1
          change (1 : ℝ) ≤ (a.getD j₀.val 0 : ℝ) * (a.getD j₀.val 0 : ℝ)
          exact_mod_cast this
        exact hsq1.trans
          (Finset.single_le_sum (fun j _ => mul_self_nonneg (aR j)) (Finset.mem_univ j₀))
      -- Relate `v` and `qInt` to `A *ᵥ aR` and `aR ⬝ᵥ (A *ᵥ aR)`
      set v : List ℤ := (List.range n).map fun i =>
        ((List.range n).map fun j => Cslib.rowEntry M i j * a.getD j 0).sum
      have hv_eq : ∀ i : Fin n, (v.getD i.val 0 : ℝ) = (Q : ℝ) * (A *ᵥ aR) i := by
        intro i
        simp only [v, List.getD_eq_getElem, List.length_map, List.length_range, i.isLt,
          List.getElem_map, List.getElem_range, list_sum_map_range,
          Matrix.mulVec, dotProduct, A, scaledMatrix, Matrix.of_apply, aR, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun j _ => by field_simp [hQR.ne']
      have hq_real : (intDot n a v : ℝ) = (Q : ℝ) * (aR ⬝ᵥ (A *ᵥ aR)) := by
        rw [intDot_eq_sum]
        simp only [dotProduct, Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun i _ => by rw [hv_eq i]; ring
      have hq_lo : lmin ≤ aR ⬝ᵥ (A *ᵥ aR) := by
        have h1 := hAlo aR
        exact (le_mul_of_one_le_right hlmin_pos.le haa_ge1).trans h1
      -- Useful power comparisons with `p = 6*N + 8*E + 20*S + 40`
      have hkN : k < N := hk
      have h2k_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) hkN.le
      have h4k_le : (4 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * N) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      have hlmin_ge_pow : (1 : ℝ) / (2 : ℝ) ^ (2 * N) ≤ lmin := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) * (R : ℝ) ^ 2 := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR_pos
          exact one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ hR1)
        have h2 : (1 / 4 : ℝ) ^ k = 1 / (4 : ℝ) ^ k := by rw [_root_.one_div_pow]
        simp only [lmin, h2]
        have h3 : (1 : ℝ) / (2 : ℝ) ^ (2 * N) ≤ 1 / (4 : ℝ) ^ k :=
          one_div_le_one_div_of_le (by positivity) h4k_le
        exact h3.trans (le_mul_of_one_le_right (by positivity) h1)
      have hQ_ge_2N : (2 : ℝ) ^ (2 * N + 2) ≤ (Q : ℝ) := by
        have hle : 2 * N + 2 ≤ p := by dsimp only [p]; rw [lpPrecP_eq]; omega
        have : 2 ^ (2 * N + 2) ≤ Q := by
          dsimp only [Q]; rw [lpScaleQ_eq]; exact Nat.pow_le_pow_right (by norm_num) hle
        exact_mod_cast this
      have hq_ge1 : (1 : ℝ) ≤ (Q : ℝ) * (aR ⬝ᵥ (A *ᵥ aR)) := by
        have h1 : (4 : ℝ) ≤ (Q : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (2 * N)) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          have : (4 : ℝ) * (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ (2 * N + 2) := by
            rw [pow_add]; norm_num; ring
          linarith only [this, hQ_ge_2N]
        have h2 : (Q : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (2 * N)) ≤ (Q : ℝ) * (aR ⬝ᵥ (A *ᵥ aR)) :=
          mul_le_mul_of_nonneg_left (hlmin_ge_pow.trans hq_lo) hQR.le
        linarith only [h1, h2]
      have hqInt_pos : 0 < (intDot n a v).toNat := by
        have h1 : (1 : ℝ) ≤ (intDot n a v : ℝ) := by rw [hq_real]; exact hq_ge1
        have h2 : (1 : ℤ) ≤ intDot n a v := by exact_mod_cast h1
        omega
      set qInt : ℕ := (intDot n a v).toNat
      have hqInt_cast : (qInt : ℝ) = (Q : ℝ) * (aR ⬝ᵥ (A *ᵥ aR)) := by
        have hnn : 0 ≤ intDot n a v := by omega
        have hZ : (qInt : ℤ) = intDot n a v := Int.toNat_of_nonneg hnn
        rw [← hq_real]; exact_mod_cast hZ
      have hqInt_ne : qInt ≠ 0 := hqInt_pos.ne'
      set sInt : ℕ := Nat.sqrt (Q * qInt)
      have hsInt_pos : 0 < sInt := by
        apply Nat.sqrt_pos.mpr
        exact Nat.mul_pos hQ_pos hqInt_pos
      have hsInt_ne : sInt ≠ 0 := hsInt_pos.ne'
      -- Now establish `A'` and `c'` error bounds and apply `perturbed_centralCut_step`!
      set numAlpha : ℕ := (4 * n * (n + 1) + 1) * n ^ 2
      set denAlpha : ℕ := 4 * n * (n + 1) * (n ^ 2 - 1)
      set denMat : ℕ := denAlpha * (n + 1) * qInt
      set M' : List (List ℤ) := Cslib.tabulateTable n n fun i j =>
        let numer : ℤ := (numAlpha : ℤ) *
          ((((n + 1 : ℕ) * qInt : ℕ) : ℤ) * Cslib.rowEntry M i j -
            2 * v.getD i 0 * v.getD j 0)
        intDivPos numer denMat
      set denCenter : ℕ := (n + 1) * sInt
      set z' : List ℤ := (List.range n).map fun i =>
        z.getD i 0 - intDivPos ((Q : ℤ) * v.getD i 0) denCenter
      change EllipsoidLoopInv C (k + 1)
        (if qInt = 0 then (false, M, z)
         else if sInt = 0 then (false, M, z)
         else (false, M', z'))
      simp only [hqInt_ne, hsInt_ne, ↓reduceIte]
      let A' := scaledMatrix n Q M'
      let c' := scaledVec n Q z'
      have hdenAlpha_pos : 0 < denAlpha := by
        have hnsq : 1 < n ^ 2 := by nlinarith only [hn]
        have hsub : 0 < n ^ 2 - 1 := by omega
        positivity
      have hdenMat_pos : 0 < denMat :=
        Nat.mul_pos (Nat.mul_pos hdenAlpha_pos (Nat.succ_pos n)) hqInt_pos
      have hdenCenter_pos : 0 < denCenter := Nat.mul_pos (Nat.succ_pos n) hsInt_pos
      -- Symmetry of `A'`
      have hA_symm : Aᵀ = A := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
          using hApd.isHermitian
      have hM_symm : ∀ i j : Fin n, Cslib.rowEntry M i.val j.val =
          Cslib.rowEntry M j.val i.val := fun i j => by
        have h := congrFun (congrFun hA_symm i) j
        simp only [Matrix.transpose_apply, A, scaledMatrix, Matrix.of_apply] at h
        have h1 : (Cslib.rowEntry M j.val i.val : ℝ) =
            (Cslib.rowEntry M i.val j.val : ℝ) := (div_left_inj₀ hQR.ne').mp h
        exact_mod_cast h1.symm
      have hA'_symm : A'ᵀ = A' := by
        ext i j
        simp only [Matrix.transpose_apply, A', scaledMatrix, Matrix.of_apply, M',
          Cslib.rowEntry_tabulateTable_of_lt _ i.isLt j.isLt,
          Cslib.rowEntry_tabulateTable_of_lt _ j.isLt i.isLt]
        rw [hM_symm j i, mul_right_comm (2 : ℤ)]
      -- Exact matrix target identity & entrywise error `≤ 1 / Q`
      have hA'_err : ∀ i j : Fin n,
          |A' i j - (1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) * centralCutShape A aR i j| ≤
            1 / (Q : ℝ) := by
        intro i j
        have htarget : (1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) * centralCutShape A aR i j =
            ((numAlpha : ℝ) * (((n : ℝ) + 1) * (qInt : ℝ) * (Cslib.rowEntry M i.val j.val : ℝ) -
              2 * (v.getD i.val 0 : ℝ) * (v.getD j.val 0 : ℝ))) /
              ((denMat : ℝ) * (Q : ℝ)) := by
          rw [centralCutShape_eq_no_sqrt hn hApd ha_ne]
          simp only [Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply, smul_eq_mul]
          have hq_ne : aR ⬝ᵥ (A *ᵥ aR) ≠ 0 := (posDef_quadForm_pos hApd ha_ne).ne'
          have hn2_sub : ((n ^ 2 - 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 - 1 := by
            have : 1 ≤ n ^ 2 := by nlinarith only [hn]
            rw [Nat.cast_sub this]; push_cast; rfl
          have hnumA : (numAlpha : ℝ) = (4 * (n : ℝ) * ((n : ℝ) + 1) + 1) * (n : ℝ) ^ 2 := by
            unfold numAlpha; push_cast; rfl
          have hdenA : (denAlpha : ℝ) = 4 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 1) := by
            unfold denAlpha; rw [Nat.cast_mul, hn2_sub]; push_cast; ring
          have hdenM : (denMat : ℝ) = (denAlpha : ℝ) * ((n : ℝ) + 1) * (qInt : ℝ) := by
            unfold denMat; push_cast; rfl
          have hAij : (Cslib.rowEntry M i.val j.val : ℝ) = (Q : ℝ) * A i j := by
            simp only [A, scaledMatrix, Matrix.of_apply]
            exact (mul_div_cancel₀ _ hQR.ne').symm
          rw [hdenM, hnumA, hdenA, hAij, hv_eq i, hv_eq j, hqInt_cast]
          change (1 + 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) *
              ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) *
                (A i j - 2 / ((n : ℝ) + 1) *
                  (1 / (aR ⬝ᵥ (A *ᵥ aR)) * ((A *ᵥ aR) i * (A *ᵥ aR) j)))) = _
          have hden1 : (n : ℝ) ^ 2 - 1 ≠ 0 := by
            have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            nlinarith only [this]
          have hden2 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hn_ne : (n : ℝ) ≠ 0 := by positivity
          field_simp [hden1, hden2, hn_ne, hq_ne, hQR.ne']
        rw [htarget]
        simp only [A', scaledMatrix, Matrix.of_apply, M',
          Cslib.rowEntry_tabulateTable_of_lt _ i.isLt j.isLt]
        let numer : ℤ := (numAlpha : ℤ) *
          ((((n + 1 : ℕ) * qInt : ℕ) : ℤ) * Cslib.rowEntry M i.val j.val -
            2 * v.getD i.val 0 * v.getD j.val 0)
        have hnumerR : (numer : ℝ) = (numAlpha : ℝ) *
            (((n : ℝ) + 1) * (qInt : ℝ) * (Cslib.rowEntry M i.val j.val : ℝ) -
              2 * (v.getD i.val 0 : ℝ) * (v.getD j.val 0 : ℝ)) := by
          simp only [numer]; push_cast; ring
        rw [← hnumerR, div_mul_eq_div_div, ← sub_div, abs_div, abs_of_pos hQR]
        exact div_le_div_of_nonneg_right (abs_intDivPos_sub_div_le_one numer hdenMat_pos) hQR.le
      -- Center error `≤ 4 * √(lmax / lmin) / Q`
      have hsInt_lo : (1 / 2 : ℝ) * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) ≤ (sInt : ℝ) := by
        have hlt : (Q : ℝ) * (qInt : ℝ) < ((sInt : ℝ) + 1) ^ 2 := by
          have h1 : Q * qInt < (sInt + 1) * (sInt + 1) := Nat.lt_succ_sqrt (Q * qInt)
          have h2 : ((Q * qInt : ℕ) : ℝ) < (((sInt + 1) * (sInt + 1) : ℕ) : ℝ) := by
            exact_mod_cast h1
          push_cast at h2; nlinarith
        have hrt_lt : Real.sqrt ((Q : ℝ) * (qInt : ℝ)) < (sInt : ℝ) + 1 := by
          rw [Real.sqrt_lt' (by positivity)]; exact hlt
        have hs1 : (1 : ℝ) ≤ (sInt : ℝ) := by exact_mod_cast hsInt_pos
        linarith
      have hsInt_le : (sInt : ℝ) ≤ Real.sqrt ((Q : ℝ) * (qInt : ℝ)) := by
        have h1 : sInt * sInt ≤ Q * qInt := Nat.sqrt_le (Q * qInt)
        have h2 : ((sInt : ℝ)) ^ 2 ≤ (Q : ℝ) * (qInt : ℝ) := by
          have : ((sInt * sInt : ℕ) : ℝ) ≤ ((Q * qInt : ℕ) : ℝ) := by exact_mod_cast h1
          push_cast at this; nlinarith
        exact Real.le_sqrt_of_sq_le h2
      set ηc : ℝ := 4 * Real.sqrt (lmax / lmin) / (Q : ℝ)
      have hc'_err : ∀ i : Fin n, |c' i - centralCutCenter A c aR i| ≤ ηc := by
        intro i
        have hcex : centralCutCenter A c aR i =
            c i - ((Q : ℝ) * (v.getD i.val 0 : ℝ)) /
              (((n : ℝ) + 1) * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) * (Q : ℝ)) := by
          simp only [centralCutCenter, centralCutDir, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Fintype.card_fin]
          rw [hv_eq i, hqInt_cast]
          have hqpos := posDef_quadForm_pos hApd ha_ne
          have hrt : Real.sqrt ((Q : ℝ) * ((Q : ℝ) * (aR ⬝ᵥ (A *ᵥ aR)))) =
              (Q : ℝ) * Real.sqrt (aR ⬝ᵥ (A *ᵥ aR)) := by
            rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg (Q : ℝ)), Real.sqrt_mul_self hQR.le]
          rw [hrt]
          field_simp [hQR.ne', (Real.sqrt_pos.mpr hqpos).ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
        have hc'i :
            c' i = c i - (intDivPos ((Q : ℤ) * v.getD i.val 0) denCenter : ℝ) / (Q : ℝ) := by
          simp only [c', c, scaledVec, z', List.getD_eq_getElem, List.length_map, List.length_range,
            i.isLt, List.getElem_map, List.getElem_range]
          rw [Int.cast_sub, sub_div]
        rw [hc'i, hcex]
        have hsub : c i - (intDivPos ((Q : ℤ) * v.getD i.val 0) denCenter : ℝ) / (Q : ℝ) -
            (c i - (Q : ℝ) * (v.getD i.val 0 : ℝ) /
              (((n : ℝ) + 1) * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) * (Q : ℝ))) =
            (((Q : ℝ) * (v.getD i.val 0 : ℝ)) / ((denCenter : ℝ) * (Q : ℝ)) -
              (intDivPos ((Q : ℤ) * v.getD i.val 0) denCenter : ℝ) / (Q : ℝ)) +
            ((Q : ℝ) * (v.getD i.val 0 : ℝ) /
              (((n : ℝ) + 1) * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) * (Q : ℝ)) -
              ((Q : ℝ) * (v.getD i.val 0 : ℝ)) / ((denCenter : ℝ) * (Q : ℝ))) := by ring
        rw [hsub]
        have hterm1 : |((Q : ℝ) * (v.getD i.val 0 : ℝ)) / ((denCenter : ℝ) * (Q : ℝ)) -
            (intDivPos ((Q : ℤ) * v.getD i.val 0) denCenter : ℝ) / (Q : ℝ)| ≤ 1 / (Q : ℝ) := by
          rw [div_mul_eq_div_div, ← sub_div, abs_div, abs_of_pos hQR, abs_sub_comm]
          have h1 := abs_intDivPos_sub_div_le_one ((Q : ℤ) * v.getD i.val 0) hdenCenter_pos
          push_cast at h1
          exact div_le_div_of_nonneg_right h1 hQR.le
        have hterm2 : |(Q : ℝ) * (v.getD i.val 0 : ℝ) /
            (((n : ℝ) + 1) * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) * (Q : ℝ)) -
            ((Q : ℝ) * (v.getD i.val 0 : ℝ)) / ((denCenter : ℝ) * (Q : ℝ))| ≤
            2 * Real.sqrt (lmax / lmin) / (Q : ℝ) := by
          have hdenC : (denCenter : ℝ) = ((n : ℝ) + 1) * (sInt : ℝ) := by
            unfold denCenter; push_cast; rfl
          have hrt_pos : 0 < Real.sqrt ((Q : ℝ) * (qInt : ℝ)) :=
            Real.sqrt_pos.mpr (by positivity)
          have hsR_pos : (0 : ℝ) < (sInt : ℝ) := by exact_mod_cast hsInt_pos
          have hdiff_eq : (Q : ℝ) * (v.getD i.val 0 : ℝ) /
              (((n : ℝ) + 1) * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) * (Q : ℝ)) -
              ((Q : ℝ) * (v.getD i.val 0 : ℝ)) / ((denCenter : ℝ) * (Q : ℝ)) =
              ((v.getD i.val 0 : ℝ) * ((sInt : ℝ) - Real.sqrt ((Q : ℝ) * (qInt : ℝ)))) /
                (((n : ℝ) + 1) * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) * (sInt : ℝ)) := by
            rw [hdenC]
            field_simp [hQR.ne', hrt_pos.ne', hsR_pos.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
          rw [hdiff_eq, abs_div, abs_mul,
            abs_of_pos (mul_pos (mul_pos (by positivity) hrt_pos) hsR_pos)]
          have hs_diff : |(sInt : ℝ) - Real.sqrt ((Q : ℝ) * (qInt : ℝ))| ≤ 1 := by
            have hlt : Real.sqrt ((Q : ℝ) * (qInt : ℝ)) < (sInt : ℝ) + 1 := by
              rw [Real.sqrt_lt' (by positivity)]
              have h1 : Q * qInt < (sInt + 1) * (sInt + 1) := Nat.lt_succ_sqrt (Q * qInt)
              have hsq : ((sInt : ℝ) + 1) ^ 2 = (((sInt + 1) * (sInt + 1) : ℕ) : ℝ) := by
                push_cast; ring
              rw [hsq]; exact_mod_cast h1
            rw [abs_le]; constructor <;> linarith only [hlt, hsInt_le]
          have hv_bnd : |(v.getD i.val 0 : ℝ)| ≤
              Real.sqrt (lmax * ((Q : ℝ) * (qInt : ℝ))) := by
            rw [hv_eq i, abs_mul, abs_of_pos hQR]
            have h1 := abs_mulVec_le_sqrt hApd hlmax_pos.le hAhi aR i
            calc (Q : ℝ) * |(A *ᵥ aR) i|
                ≤ (Q : ℝ) * Real.sqrt (lmax * (aR ⬝ᵥ (A *ᵥ aR))) :=
                  mul_le_mul_of_nonneg_left h1 hQR.le
              _ = Real.sqrt ((Q : ℝ) ^ 2 * (lmax * (aR ⬝ᵥ (A *ᵥ aR)))) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hQR.le]
              _ = Real.sqrt (lmax * ((Q : ℝ) * (qInt : ℝ))) := by
                  rw [hqInt_cast]; congr 1; ring
          have hnum_le : |(v.getD i.val 0 : ℝ)| * |(sInt : ℝ) - Real.sqrt ((Q : ℝ) * (qInt : ℝ))| ≤
              Real.sqrt lmax * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) := by
            rw [← Real.sqrt_mul hlmax_pos.le]
            exact (mul_le_of_le_one_right (abs_nonneg _) hs_diff).trans hv_bnd
          have hden_ge :
              (1 / 2 : ℝ) * ((Q : ℝ) * Real.sqrt lmin) * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) ≤
              ((n : ℝ) + 1) * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) * (sInt : ℝ) := by
            have hq_lb : (Q : ℝ) * Real.sqrt lmin ≤ Real.sqrt ((Q : ℝ) * (qInt : ℝ)) := by
              rw [hqInt_cast, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _),
                Real.sqrt_mul_self hQR.le]
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq_lo) hQR.le
            have hs_lb : (1 / 2 : ℝ) * ((Q : ℝ) * Real.sqrt lmin) ≤ (sInt : ℝ) :=
              (mul_le_mul_of_nonneg_left hq_lb (by norm_num)).trans hsInt_lo
            have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) n]
            calc (1 / 2 : ℝ) * ((Q : ℝ) * Real.sqrt lmin) * Real.sqrt ((Q : ℝ) * (qInt : ℝ))
                ≤ (sInt : ℝ) * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) :=
                  mul_le_mul_of_nonneg_right hs_lb hrt_pos.le
              _ = 1 * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) * (sInt : ℝ) := by ring
              _ ≤ ((n : ℝ) + 1) * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) * (sInt : ℝ) := by
                  gcongr
          calc |(v.getD i.val 0 : ℝ)| * |(sInt : ℝ) - Real.sqrt ((Q : ℝ) * (qInt : ℝ))| /
                (((n : ℝ) + 1) * Real.sqrt ((Q : ℝ) * (qInt : ℝ)) * (sInt : ℝ))
              ≤ (Real.sqrt lmax * Real.sqrt ((Q : ℝ) * (qInt : ℝ))) /
                  ((1 / 2 : ℝ) * ((Q : ℝ) * Real.sqrt lmin) * Real.sqrt ((Q : ℝ) * (qInt : ℝ))) :=
                div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
            _ = 2 * Real.sqrt (lmax / lmin) / (Q : ℝ) := by
                rw [Real.sqrt_div hlmax_pos.le]
                field_simp [hQR.ne', hrt_pos.ne', (Real.sqrt_pos.mpr hlmin_pos).ne']
        have hratio_ge1 : (1 : ℝ) ≤ Real.sqrt (lmax / lmin) := by
          have : (1 : ℝ) ≤ lmax / lmin := by
            rw [one_le_div hlmin_pos]
            have h1 : (1 / 4 : ℝ) ^ k ≤ (2 : ℝ) ^ k :=
              pow_le_pow_left₀ (by norm_num) (by norm_num) k
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
          simpa using Real.sqrt_le_sqrt this
        calc _ ≤ 1 / (Q : ℝ) + 2 * Real.sqrt (lmax / lmin) / (Q : ℝ) :=
              (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
          _ ≤ ηc := by
              unfold ηc
              rw [← add_div]
              exact div_le_div_of_nonneg_right (by linarith only [hratio_ge1]) hQR.le
      -- Verify smallness hypotheses `hηA_small` and `hηc_small` (`p = 6*N + 8*E + 20*S + 40`)
      have hnS : n ≤ S := by dsimp only [S]; rw [lpSizeParam_eq]; omega
      have hηA_small : (n : ℝ) * (1 / (Q : ℝ)) ≤
          (1 / (16 * (n : ℝ) * ((n : ℝ) + 1))) * ((4 / 9 : ℝ) * lmin) := by
        have hneed : 36 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) * (2 : ℝ) ^ (2 * N) ≤ (Q : ℝ) := by
          have h1 : 36 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (3 * S + 10) := by
            have hle : 36 * n ^ 2 * (n + 1) ≤ 2 ^ (3 * S + 10) := by
              have h36 : 36 ≤ 2 ^ 6 := by norm_num
              have hnp : n ≤ 2 ^ (S + 1) := (by omega : n ≤ S + 1).trans Nat.lt_two_pow_self.le
              have hn1p : n + 1 ≤ 2 ^ (S + 1) :=
                (by omega : n + 1 ≤ S + 1).trans Nat.lt_two_pow_self.le
              calc 36 * n ^ 2 * (n + 1)
                  ≤ 2 ^ 6 * (2 ^ (S + 1)) ^ 2 * 2 ^ (S + 1) := by gcongr
                _ = 2 ^ (3 * S + 9) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
                _ ≤ 2 ^ (3 * S + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast hle
          have h2 : (2 : ℝ) ^ (3 * S + 10) * (2 : ℝ) ^ (2 * N) ≤ (Q : ℝ) := by
            rw [← pow_add]
            have hle : 3 * S + 10 + 2 * N ≤ p := by dsimp only [p]; rw [lpPrecP_eq]; omega
            have hleQ : 2 ^ (3 * S + 10 + 2 * N) ≤ Q := by
              dsimp only [Q]; rw [lpScaleQ_eq]; exact Nat.pow_le_pow_right (by norm_num) hle
            exact_mod_cast hleQ
          exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
        have hstep1 : (n : ℝ) * (1 / (Q : ℝ)) ≤
            (1 / (16 * (n : ℝ) * ((n : ℝ) + 1))) *
              ((4 / 9 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (2 * N))) := by
          have hsimp : (1 / (16 * (n : ℝ) * ((n : ℝ) + 1))) *
              ((4 / 9 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (2 * N))) =
              1 / (36 * (n : ℝ) * ((n : ℝ) + 1) * (2 : ℝ) ^ (2 * N)) := by
            field_simp [(by positivity : (n : ℝ) ≠ 0), (by positivity : (n : ℝ) + 1 ≠ 0),
              (by positivity : (2 : ℝ) ^ (2 * N) ≠ 0)]
            ring
          rw [hsimp, mul_one_div, div_le_div_iff₀ hQR (by positivity)]
          linarith only [hneed]
        exact hstep1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlmin_ge_pow (by norm_num)) (by positivity))
      have hηc_small : (n : ℝ) * ηc ^ 2 ≤
          ((4 / 9 : ℝ) * lmin) * (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) ^ 2 / 12 := by
        have hratio_le : lmax / lmin ≤ (2 : ℝ) ^ (3 * N) := by
          have h1 : lmax / lmin = (8 : ℝ) ^ k := by
            simp only [lmax, lmin]
            have hne : (n : ℝ) * (R : ℝ) ^ 2 ≠ 0 := by positivity
            rw [mul_div_mul_right _ _ hne, div_eq_mul_inv, ← inv_pow, one_div, inv_inv, ← mul_pow]
            norm_num
          rw [h1, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        have hlhs_le : (n : ℝ) * ηc ^ 2 ≤ 16 * (n : ℝ) * (2 : ℝ) ^ (3 * N) / (Q : ℝ) ^ 2 := by
          unfold ηc
          rw [div_pow, mul_pow, Real.sq_sqrt (div_nonneg hlmax_pos.le hlmin_pos.le)]
          have hlhs_eq : (n : ℝ) * (4 ^ 2 * (lmax / lmin) / (Q : ℝ) ^ 2) =
              ((n : ℝ) * (4 ^ 2 * (lmax / lmin))) / (Q : ℝ) ^ 2 := by ring
          rw [hlhs_eq]
          have hnum : (n : ℝ) * (4 ^ 2 * (lmax / lmin)) ≤ 16 * (n : ℝ) * (2 : ℝ) ^ (3 * N) := by
            have := mul_le_mul_of_nonneg_left hratio_le
              (by positivity : (0 : ℝ) ≤ 16 * (n : ℝ))
            linarith only [this]
          exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
        have hneed : 16 * (n : ℝ) * (2 : ℝ) ^ (3 * N) *
            (432 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * N)) ≤ (Q : ℝ) ^ 2 := by
          have h1 : 16 * 432 * n ^ 3 * (n + 1) ^ 2 ≤ 2 ^ (5 * S + 20) := by
            have hconst : 16 * 432 ≤ 2 ^ 13 := by norm_num
            have hnp : n ≤ 2 ^ (S + 1) := (by omega : n ≤ S + 1).trans Nat.lt_two_pow_self.le
            have hn1p : n + 1 ≤ 2 ^ (S + 1) :=
              (by omega : n + 1 ≤ S + 1).trans Nat.lt_two_pow_self.le
            calc 16 * 432 * n ^ 3 * (n + 1) ^ 2
                ≤ 2 ^ 13 * (2 ^ (S + 1)) ^ 3 * (2 ^ (S + 1)) ^ 2 := by gcongr
              _ = 2 ^ (5 * S + 18) := by
                  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
              _ ≤ 2 ^ (5 * S + 20) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h1R : 16 * 432 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (5 * S + 20) := by
            exact_mod_cast h1
          have h2 : (2 : ℝ) ^ (5 * S + 20) * (2 : ℝ) ^ (5 * N) ≤ (Q : ℝ) ^ 2 := by
            rw [← pow_add]
            have hle : 5 * S + 20 + 5 * N ≤ 2 * p := by dsimp only [p]; rw [lpPrecP_eq]; omega
            have : 2 ^ (5 * S + 20 + 5 * N) ≤ Q ^ 2 := by
              dsimp only [Q]; rw [lpScaleQ_eq]; rw [← pow_mul, mul_comm p 2]
              exact Nat.pow_le_pow_right (by norm_num) hle
            exact_mod_cast this
          have h5N : (2 : ℝ) ^ (3 * N) * (2 : ℝ) ^ (2 * N) = (2 : ℝ) ^ (5 * N) := by
            rw [← pow_add]; congr 1; omega
          calc 16 * (n : ℝ) * (2 : ℝ) ^ (3 * N) *
                (432 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * N))
              = (16 * 432 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2) *
                  ((2 : ℝ) ^ (3 * N) * (2 : ℝ) ^ (2 * N)) := by ring
            _ = (16 * 432 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2) * (2 : ℝ) ^ (5 * N) := by rw [h5N]
            _ ≤ (2 : ℝ) ^ (5 * S + 20) * (2 : ℝ) ^ (5 * N) :=
                mul_le_mul_of_nonneg_right h1R (by positivity)
            _ ≤ (Q : ℝ) ^ 2 := h2
        have hstep2 : 16 * (n : ℝ) * (2 : ℝ) ^ (3 * N) / (Q : ℝ) ^ 2 ≤
            ((4 / 9 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (2 * N))) *
              (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) ^ 2 / 12 := by
          have hsimp : ((4 / 9 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (2 * N))) *
              (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) ^ 2 / 12 =
              1 / (432 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ (2 * N)) := by
            field_simp [(by positivity : (n : ℝ) ≠ 0), (by positivity : (n : ℝ) + 1 ≠ 0),
              (by positivity : (2 : ℝ) ^ (2 * N) ≠ 0)]
            ring
          rw [hsimp, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hneed]
        refine hlhs_le.trans (hstep2.trans ?_)
        gcongr
      -- Apply `perturbed_centralCut_step`!
      obtain ⟨hA'_pd, hA'_lo, hA'_hi, hcontain, hvol⟩ := perturbed_centralCut_step hn hApd ha_ne
        hA'_symm hlmin_pos hlmax_pos (by positivity) (by positivity) hAlo hAhi hA'_err hc'_err
        hηA_small hηc_small
      -- Entry bounds on `M'` and `z'`
      have hA'_hi' : ∀ u : Fin n → ℝ, u ⬝ᵥ (A' *ᵥ u) ≤
          (2 : ℝ) ^ (k + 1) * ((n : ℝ) * (R : ℝ) ^ 2) * (u ⬝ᵥ u) := fun u => by
        have h := hA'_hi u
        simpa only [lmax, pow_succ', mul_assoc] using h
      have hA'_lo' : ∀ u : Fin n → ℝ,
          (1 / 4 : ℝ) ^ (k + 1) * ((n : ℝ) * (R : ℝ) ^ 2) * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A' *ᵥ u) := fun u => by
        have h := hA'_lo u
        simpa only [lmin, pow_succ', mul_assoc] using h
      have hM'_ent : ∀ i < n, ∀ j < n,
          (Cslib.rowEntry M' i j).natAbs ≤ Q * 2 ^ (k + 1) * n * R ^ 2 := by
        intro i hi j hj
        have habs := abs_entry_le_of_quadForm_le hA'_pd (by positivity) hA'_hi' ⟨i, hi⟩ ⟨j, hj⟩
        simp only [A', scaledMatrix, Matrix.of_apply, abs_div, abs_of_pos hQR,
          div_le_iff₀ hQR] at habs
        have hR : ((Cslib.rowEntry M' i j).natAbs : ℝ) ≤
            ((Q * 2 ^ (k + 1) * n * R ^ 2 : ℕ) : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at habs
          push_cast; linarith only [habs]
        exact_mod_cast hR
      have hz'_ent : ∀ i < n,
          (z'.getD i 0).natAbs ≤ Q * (k + 1) * (2 ^ (k + 1) * n * R + 1) := by
        intro i hi
        have hstep_c : |c' ⟨i, hi⟩ - c ⟨i, hi⟩| ≤ (2 : ℝ) ^ (k + 1) * (n : ℝ) * (R : ℝ) + 1 := by
          have h1 := hc'_err ⟨i, hi⟩
          have h2 : |centralCutCenter A c aR ⟨i, hi⟩ - c ⟨i, hi⟩| ≤ Real.sqrt lmax := by
            simp only [centralCutCenter, centralCutDir, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Fintype.card_fin]
            have hsub_eq : c ⟨i, hi⟩ - ((n : ℝ) + 1)⁻¹ * ((Real.sqrt (aR ⬝ᵥ (A *ᵥ aR)))⁻¹ *
                (A *ᵥ aR) ⟨i, hi⟩) - c ⟨i, hi⟩ =
                -(1 / ((n : ℝ) + 1) *
                  ((1 / Real.sqrt (aR ⬝ᵥ (A *ᵥ aR))) * (A *ᵥ aR) ⟨i, hi⟩)) := by
              simp only [one_div]; ring
            have hqpos : 0 < aR ⬝ᵥ (A *ᵥ aR) := posDef_quadForm_pos hApd ha_ne
            rw [hsub_eq, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity),
              abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hqpos))]
            have hmv := abs_mulVec_le_sqrt hApd hlmax_pos.le hAhi aR ⟨i, hi⟩
            have hrt_mul :
                1 / Real.sqrt (aR ⬝ᵥ (A *ᵥ aR)) * |(A *ᵥ aR) ⟨i, hi⟩| ≤ Real.sqrt lmax := by
              calc 1 / Real.sqrt (aR ⬝ᵥ (A *ᵥ aR)) * |(A *ᵥ aR) ⟨i, hi⟩|
                  ≤ 1 / Real.sqrt (aR ⬝ᵥ (A *ᵥ aR)) * Real.sqrt (lmax * (aR ⬝ᵥ (A *ᵥ aR))) :=
                    mul_le_mul_of_nonneg_left hmv (by positivity)
                _ = Real.sqrt lmax := by
                    rw [Real.sqrt_mul hlmax_pos.le]
                    field_simp [(Real.sqrt_pos.mpr hqpos).ne']
            have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
              div_le_one_of_le₀ (by linarith only [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
            exact (mul_le_mul_of_nonneg_right hn1 (by positivity)).trans (by simpa using hrt_mul)
          have hηc_le1 : ηc ≤ 1 := by
            unfold ηc
            have hratio : lmax / lmin ≤ (2 : ℝ) ^ (3 * N) := by
              have heq : lmax / lmin = (8 : ℝ) ^ k := by
                simp only [lmax, lmin]
                have hne : (n : ℝ) * (R : ℝ) ^ 2 ≠ 0 := by positivity
                rw [mul_div_mul_right _ _ hne, div_eq_mul_inv, ← inv_pow, one_div, inv_inv,
                  ← mul_pow]; norm_num
              rw [heq, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            have hrt : Real.sqrt (lmax / lmin) ≤ (2 : ℝ) ^ (2 * N) := by
              apply Real.sqrt_le_iff.mpr
              refine ⟨by positivity, ?_⟩
              rw [← pow_mul]
              exact hratio.trans (pow_le_pow_right₀ (by norm_num) (by omega))
            have h4le : 4 * Real.sqrt (lmax / lmin) ≤ (Q : ℝ) := by
              calc 4 * Real.sqrt (lmax / lmin) ≤ 4 * (2 : ℝ) ^ (2 * N) := by linarith only [hrt]
                _ = (2 : ℝ) ^ (2 * N + 2) := by rw [pow_add]; norm_num; ring
                _ ≤ (Q : ℝ) := hQ_ge_2N
            exact (div_le_one hQR).mpr h4le
          have hrt_lmax : Real.sqrt lmax ≤ (2 : ℝ) ^ (k + 1) * (n : ℝ) * (R : ℝ) := by
            apply Real.sqrt_le_iff.mpr
            refine ⟨by positivity, ?_⟩
            simp only [lmax]
            have h1 : (2 : ℝ) ^ k ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 := by
              rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
            have h2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
              have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
              nlinarith only [h1n]
            have h3 : ((2 : ℝ) ^ (k + 1) * (n : ℝ) * (R : ℝ)) ^ 2 =
                ((2 : ℝ) ^ (k + 1)) ^ 2 * (n : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
            rw [h3]
            have hR2 : 0 ≤ (R : ℝ) ^ 2 := sq_nonneg _
            have h12 : (2 : ℝ) ^ k * (n : ℝ) ≤ ((2 : ℝ) ^ (k + 1)) ^ 2 * (n : ℝ) ^ 2 :=
              mul_le_mul h1 h2 (Nat.cast_nonneg n) (by positivity)
            calc (2 : ℝ) ^ k * ((n : ℝ) * (R : ℝ) ^ 2)
                = ((2 : ℝ) ^ k * (n : ℝ)) * (R : ℝ) ^ 2 := by ring
              _ ≤ (((2 : ℝ) ^ (k + 1)) ^ 2 * (n : ℝ) ^ 2) * (R : ℝ) ^ 2 :=
                  mul_le_mul_of_nonneg_right h12 hR2
          have htri := abs_sub_le (c' ⟨i, hi⟩) (centralCutCenter A c aR ⟨i, hi⟩) (c ⟨i, hi⟩)
          linarith only [htri, h1, h2, hηc_le1, hrt_lmax]
        have hprev_c : |c ⟨i, hi⟩| ≤ (k : ℝ) * ((2 : ℝ) ^ k * (n : ℝ) * (R : ℝ) + 1) := by
          have hz := hz_ent i hi
          have hzR : ((z.getD i 0).natAbs : ℝ) ≤
              (Q : ℝ) * (k : ℝ) * ((2 : ℝ) ^ k * (n : ℝ) * (R : ℝ) + 1) := by
            exact_mod_cast hz
          simp only [c, scaledVec, abs_div, abs_of_pos hQR, div_le_iff₀ hQR]
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          linarith only [hzR]
        have hc'_abs :
            |c' ⟨i, hi⟩| ≤ ((k : ℝ) + 1) * ((2 : ℝ) ^ (k + 1) * (n : ℝ) * (R : ℝ) + 1) := by
          have h1 : |c' ⟨i, hi⟩| ≤ |c' ⟨i, hi⟩ - c ⟨i, hi⟩| + |c ⟨i, hi⟩| := by
            have := abs_add_le (c' ⟨i, hi⟩ - c ⟨i, hi⟩) (c ⟨i, hi⟩)
            simpa using this
          have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
            pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
          have h3 : (k : ℝ) * ((2 : ℝ) ^ k * (n : ℝ) * (R : ℝ) + 1) ≤
              (k : ℝ) * ((2 : ℝ) ^ (k + 1) * (n : ℝ) * (R : ℝ) + 1) := by gcongr
          linarith only [h1, hstep_c, hprev_c, h3]
        simp only [c', scaledVec, abs_div, abs_of_pos hQR, div_le_iff₀ hQR] at hc'_abs
        have hR : ((z'.getD i 0).natAbs : ℝ) ≤
            ((Q * (k + 1) * (2 ^ (k + 1) * n * R + 1) : ℕ) : ℝ) := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hc'_abs
          push_cast; linarith only [hc'_abs]
        exact_mod_cast hR
      obtain ⟨hsub_prev, hvol_prev⟩ := hfalse rfl
      refine ⟨Cslib.isTableShape_tabulateTable n n _, by simp [z', n], hA'_pd, hA'_lo', hA'_hi',
        hM'_ent, hz'_ent, fun h => Bool.noConfusion h, fun _ => ⟨?_, ?_⟩⟩
      · intro x hx
        exact hcontain ⟨hsub_prev hx, ha_sep x hx⟩
      · have hcomb : volume (ellipsoid A' c') ≤
            ENNReal.ofReal (Real.exp (-1 / (4 * ((n : ℝ) + 1)))) *
              (ENNReal.ofReal (Real.exp (-(k : ℝ) / (4 * ((n : ℝ) + 1)))) *
                volume (ellipsoid (((n : ℝ) * (R : ℝ) ^ 2) •
                  (1 : Matrix (Fin n) (Fin n) ℝ)) 0)) :=
          hvol.trans (by gcongr)
        refine hcomb.trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 3
        push_cast; ring

/-- **Reachable-prefix invariant for `lpDecide`**: at every step `0 ≤ k ≤ N`, `EllipsoidLoopInv C k`
holds! Used both for correctness of `lpDecide` and for the polynomial-time size bound in
`EllipsoidLPPoly.lean`. -/
theorem lpEllipsoid_inv_fold {C : List LinearInequality}
    (hzero : lpZeroRowCheck C = true) (hn : 2 ≤ lpMaxCols C) :
    let n := lpMaxCols C
    let S := lpSizeParam C
    let Keps := lpKeps C.length S
    let R := lpRadiusR n S
    let N := lpNumSteps n S
    let Q := lpScaleQ n S
    ∀ k ≤ N, EllipsoidLoopInv C k
      ((List.range k).foldl (fun st _ => lpEllipsoidStep C n Keps R Q st) (lpInitState n R Q)) := by
  intro n S Keps R N Q k hk
  induction k with
  | zero =>
    rw [List.range_zero, List.foldl_nil]
    have hQ_pos : 0 < Q := by dsimp only [Q]; rw [lpScaleQ_eq]; positivity
    have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
    have hn_pos : 0 < n := by omega
    have hR_pos : 0 < R := by dsimp only [R]; rw [lpRadiusR_eq, lpBoundM_eq]; positivity
    have hA0 : scaledMatrix n Q (lpInitState n R Q).2.1 =
        ((n : ℝ) * (R : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      simp only [scaledMatrix, Matrix.of_apply, lpInitState,
        Cslib.rowEntry_tabulateTable_of_lt _ i.isLt j.isLt, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Fin.ext_iff]
      split_ifs
      · push_cast; field_simp [hQR.ne']
      · simp
    have hc0 : scaledVec n Q (lpInitState n R Q).2.2 = 0 := by
      ext i
      simp [scaledVec, lpInitState, i.isLt]
    refine ⟨Cslib.isTableShape_tabulateTable n n _, by simp [lpInitState]; rfl, ?_, ?_, ?_, ?_,
      ?_, fun h => by simp [lpInitState] at h, fun _ => ⟨?_, ?_⟩⟩
    · rw [hA0]
      exact Matrix.PosDef.one.smul (by positivity)
    · intro u; rw [hA0, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      simp only [pow_zero, one_mul]; exact le_refl _
    · intro u; rw [hA0, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      simp only [pow_zero, one_mul]; exact le_refl _
    · intro i hi j hj
      dsimp only [lpInitState]
      rw [Cslib.rowEntry_tabulateTable_of_lt _ hi hj]
      split_ifs
      · have : ((Q : ℤ) * ((n : ℤ) * (R : ℤ) ^ 2)).natAbs = Q * n * R ^ 2 := by
          rw [show (Q : ℤ) * ((n : ℤ) * (R : ℤ) ^ 2) = ((Q * n * R ^ 2 : ℕ) : ℤ) by push_cast; ring,
            Int.natAbs_natCast]
        rw [this]; simp only [pow_zero, mul_one]; exact le_refl _
      · simp
    · intro i _
      simp [lpInitState]
    · rw [hA0, hc0]
      by_cases hC : C ∈ LPFeasibility
      · exact (lpPolytope_ball_sandwich hC).2.2
      · intro x hx
        exact absurd (mem_lpFeasibility_of_lpPolytope_nonempty hx) hC
    · rw [hA0, hc0]
      simp only [CharP.cast_eq_zero, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one, one_mul]
      exact le_refl _
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact lpEllipsoidStep_preserves hzero hn hk (ih (Nat.le_of_succ_le hk))

/-- **Exact soundness and completeness of `lpDecide`**. -/
theorem lpDecide_eq_true_iff (C : List LinearInequality) :
    lpDecide C = true ↔ C ∈ LPFeasibility := by
  unfold lpDecide
  by_cases hzero : lpZeroRowCheck C = true
  · simp only [hzero, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set n := lpMaxCols C
    by_cases hn0 : n = 0
    · simp only [hn0, ↓reduceIte, true_iff]
      refine ⟨0, fun c hc => ?_⟩
      have hlen : c.coeffs.length = 0 := by have := lpMaxCols_ge hc; omega
      have hnil : c.coeffs = [] := List.eq_nil_of_length_eq_zero hlen
      have hz := List.all_eq_true.mp hzero c hc
      simp only [hnil, List.all_nil, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hz
      simp only [hnil, List.length_nil, Finset.range_zero, Finset.sum_empty]
      exact_mod_cast hz
    · simp only [hn0, ↓reduceIte]
      by_cases hn1 : n = 1
      · simp only [hn1, ↓reduceIte]
        exact lpSolveDim1_eq_true_iff (by omega)
      · simp only [hn1, ↓reduceIte]
        have hn2 : 2 ≤ n := by omega
        let S := lpSizeParam C
        let Keps := lpKeps C.length S
        let R := lpRadiusR n S
        let N := lpNumSteps n S
        let Q := lpScaleQ n S
        let finalSt := (List.range N).foldl (fun st _ => lpEllipsoidStep C n Keps R Q st)
          (lpInitState n R Q)
        have hfin := lpEllipsoid_inv_fold hzero hn2 N (le_refl N)
        constructor
        · intro hok
          exact mem_lpFeasibility_of_lpPolytope_nonempty (hfin.2.2.2.2.2.2.2.1 hok)
        · intro hC
          by_contra hfalse
          have hf : finalSt.1 = false := Bool.eq_false_iff.mpr hfalse
          obtain ⟨hsub, hvol⟩ := hfin.2.2.2.2.2.2.2.2 hf
          obtain ⟨hr_pos, ⟨xstar, hball⟩, _⟩ := lpPolytope_ball_sandwich hC
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hR_pos : (0 : ℝ) < (R : ℝ) := by
            dsimp only [R]; rw [lpRadiusR_eq, lpBoundM_eq]; positivity
          have hrad0_pos : (0 : ℝ) < Real.sqrt (n : ℝ) * (R : ℝ) := by positivity
          have hrad0_sq : (Real.sqrt (n : ℝ) * (R : ℝ)) ^ 2 = (n : ℝ) * (R : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hn_pos.le]
          have hvol_le : volume (ellipsoid
              ((1 / (2 * ((n : ℝ) + 1) * (2 ^ S : ℝ) * (Keps : ℝ))) ^ 2 •
                (1 : Matrix (Fin n) (Fin n) ℝ)) xstar) ≤
              ENNReal.ofReal (Real.exp (-(N : ℝ) / (4 * ((n : ℝ) + 1)))) *
                volume (ellipsoid ((Real.sqrt (n : ℝ) * (R : ℝ)) ^ 2 •
                  (1 : Matrix (Fin n) (Fin n) ℝ)) 0) := by
            rw [hrad0_sq]
            exact (measure_mono (hball.trans hsub)).trans hvol
          rw [volume_ellipsoid_sq_smul_one hr_pos, volume_ellipsoid_sq_smul_one hrad0_pos,
            ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hvol_le
          have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <|
            (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
              volume_ellipsoid_one_zero_lt_top.ne).mp hvol_le
          simp only [Fintype.card_fin] at hreal
          have hlog := Real.log_le_log (by positivity) hreal
          rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
            Real.log_pow, Real.log_pow] at hlog
          -- Upper bound `log (√n * R / r) < N / (4 * n * (n + 1))`
          let r : ℝ := 1 / (2 * ((n : ℝ) + 1) * (2 ^ S : ℝ) * (Keps : ℝ))
          have hratio_le :
              Real.sqrt (n : ℝ) * (R : ℝ) / r ≤ (2 : ℝ) ^ (2 * lpExpE S + 5 * S + 10) := by
            have h1 : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
              apply Real.sqrt_le_iff.mpr
              refine ⟨hn_pos.le, ?_⟩
              have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
              nlinarith
            have h2 : Real.sqrt (n : ℝ) * (R : ℝ) / r ≤
                (n : ℝ) * (R : ℝ) * (2 * ((n : ℝ) + 1) * (2 ^ S : ℝ) * (Keps : ℝ)) := by
              unfold r; rw [div_div_eq_mul_div, div_one]; gcongr
            have hnat :
                n * R * (2 * (n + 1) * 2 ^ S * Keps) ≤ 2 ^ (2 * lpExpE S + 5 * S + 10) := by
              have hnS : n ≤ S := by dsimp only [S]; rw [lpSizeParam_eq]; omega
              have hmS : C.length ≤ S := by dsimp only [S]; rw [lpSizeParam_eq]; omega
              have hnp : n ≤ 2 ^ (S + 1) := (by omega : n ≤ S + 1).trans Nat.lt_two_pow_self.le
              have hn1p : n + 1 ≤ 2 ^ (S + 1) :=
                (by omega : n + 1 ≤ S + 1).trans Nat.lt_two_pow_self.le
              have hm1p : C.length + 1 ≤ 2 ^ (S + 1) :=
                (by omega : C.length + 1 ≤ S + 1).trans Nat.lt_two_pow_self.le
              dsimp only [R, Keps]; rw [lpRadiusR_eq, lpKeps_eq, lpBoundM_eq]
              calc n * ((n + 1) * 2 ^ lpExpE S) *
                    (2 * (n + 1) * 2 ^ S * (2 * (C.length + 1) * 2 ^ lpExpE S))
                  ≤ 2 ^ (S + 1) * (2 ^ (S + 1) * 2 ^ lpExpE S) *
                      (2 * 2 ^ (S + 1) * 2 ^ S * (2 * 2 ^ (S + 1) * 2 ^ lpExpE S)) := by gcongr
                _ = 2 ^ (2 * lpExpE S + 5 * S + 6) := by
                    calc 2 ^ (S + 1) * (2 ^ (S + 1) * 2 ^ lpExpE S) *
                          (2 * 2 ^ (S + 1) * 2 ^ S * (2 * 2 ^ (S + 1) * 2 ^ lpExpE S))
                        = (2 ^ lpExpE S * 2 ^ lpExpE S) *
                          (2 ^ (S + 1) * 2 ^ (S + 1) * 2 ^ (S + 1) * 2 ^ (S + 1) * 2 ^ S) *
                          (2 ^ 1 * 2 ^ 1) := by ring
                      _ = 2 ^ (2 * lpExpE S + 5 * S + 6) := by
                          simp only [← pow_add]; congr 1; omega
                _ ≤ 2 ^ (2 * lpExpE S + 5 * S + 10) :=
                    Nat.pow_le_pow_right (by norm_num) (by omega)
            exact h2.trans (by exact_mod_cast hnat)
          have hlog_ratio : Real.log (Real.sqrt (n : ℝ) * (R : ℝ)) - Real.log r ≤
              (2 * lpExpE S + 5 * S + 10 : ℝ) := by
            rw [← Real.log_div hrad0_pos.ne' hr_pos.ne']
            have hlog2 : Real.log 2 ≤ 1 := by
              have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
              linarith
            calc Real.log (Real.sqrt (n : ℝ) * (R : ℝ) / r)
                ≤ Real.log ((2 : ℝ) ^ (2 * lpExpE S + 5 * S + 10)) :=
                  Real.log_le_log (div_pos hrad0_pos hr_pos) hratio_le
              _ = ((2 * lpExpE S + 5 * S + 10 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 _
              _ ≤ ((2 * lpExpE S + 5 * S + 10 : ℕ) : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)
              _ = (2 * lpExpE S + 5 * S + 10 : ℝ) := by push_cast; ring
          have hN_eq : (N : ℝ) / (4 * ((n : ℝ) + 1)) =
              5 * (n : ℝ) * ((lpExpE S : ℝ) + 3 * (S : ℝ) + 10) := by
            dsimp only [N]; rw [lpNumSteps_eq]
            push_cast
            field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]
            ring
          have hcontra : (N : ℝ) / (4 * ((n : ℝ) + 1)) ≤
              (n : ℝ) * (Real.log (Real.sqrt (n : ℝ) * (R : ℝ)) - Real.log r) := by
            linarith [show -(N : ℝ) / (4 * ((n : ℝ) + 1)) =
              -((N : ℝ) / (4 * ((n : ℝ) + 1))) by ring]
          have hupper : (n : ℝ) * (Real.log (Real.sqrt (n : ℝ) * (R : ℝ)) - Real.log r) ≤
              (n : ℝ) * (2 * (lpExpE S : ℝ) + 5 * (S : ℝ) + 10) :=
            mul_le_mul_of_nonneg_left hlog_ratio hn_pos.le
          rw [hN_eq] at hcontra
          nlinarith
  · have hf : lpZeroRowCheck C = false := Bool.eq_false_iff.mpr hzero
    simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hC
    exact hzero (lpZeroRowCheck_of_mem hC)

end Papers.arxiv_2109_03025

end
