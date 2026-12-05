module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Marta Piecyk, Paweł
   Rzążewski, "Faster 3-coloring of small-diameter graphs", arXiv:2104.13860,
   https://arxiv.org/abs/2104.13860. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.FineGrained
public import Papers.arxiv_2104_13860.Defs
import CslibFrontier.Algorithms.Recursion.StackScheme
import CslibFrontier.Computability.GenericRAM.Native.StackRecursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2104_13860.Diam3Primitives
import Papers.arxiv_2104_13860.Diam3Rules
import Papers.arxiv_2104_13860.Edwards
import Papers.arxiv_2104_13860.LayerStructure
import Papers.arxiv_2104_13860.PolyTimeSolvers

/-!
# Subexponential algorithm for diameter-2 and diameter-3 graphs (Section 3)

This module proves correctness and runtime bounds for the Section 3 branching-and-domination
algorithm of Dębski, Piecyk, and Rzążewski (`arXiv:2104.13860`), yielding subexponential
algorithms for `List H-Coloring` on graphs of diameter `d ∈ {2, 3}` for every target graph `H`
with `(P1)` and `HasDistinctNeighborhoods` (`K₃ = C₃`, `C₅`, `C₆`, `C₇`, `P*_3`, `P*_4`).

## Main results

* `Papers.arxiv_2104_13860.thm_diam3_general_le`,
  `Papers.arxiv_2104_13860.thm_diam3_general_eq`:
  `2 ^ (O(n ^ ((d - 1)/d) * (log n) ^ ((d - 1)/d)))`-time algorithm for `List H-Coloring`.
* `Papers.arxiv_2104_13860.thm_sec3`: Section 3 theorem (`main.tex:478-484`).
* `Papers.arxiv_2104_13860.thm_MSdiam2`: Theorem `thm:MSdiam2` (`main.tex:307-309`).
* `Papers.arxiv_2104_13860.thm_diam3`: Theorem `thm:diam3` (`main.tex:353-355`).
-/

public section

namespace Papers.arxiv_2104_13860

open Cslib.Algorithms.StackRecursion Cslib.Complexity Cslib.GenericRAM Turing.MultiTapeTM
open FinListGraph

section Diam3Alg

/-- Invariant for `diam3Scheme H d` anchored at a root instance `(r₀, D₀)`. -/
private def diam3Inv (q d : ℕ) (r₀ : RawInstance) (D₀ : ℕ) :
    Invariant (RawInstance × ℕ) (Bool × ℕ) Bool where
  node x := x.2 = D₀ ∧ x.1.1 = r₀.1 ∧ x.1.2.1 = r₀.2.1 ∧ x.1.2.2.length = r₀.1 * q
  frame x a :=
    (x.2 = D₀ ∧ x.1.1 = r₀.1 ∧ x.1.2.1 = r₀.2.1 ∧ x.1.2.2.length = r₀.1 * q) ∧
      a.2 ≤ max 2 (q ^ (1 + D₀ ^ (d - 1)))
  value _ := True

private theorem diam3Scheme_eval {q : ℕ} (hq : 1 ≤ q) (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] (hP1 : H.HasPropertyP1) (hDN : H.HasDistinctNeighborhoods)
    {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3)
    (r₀ : RawInstance) (hr₀ : RawValid q r₀) (D₀ : ℕ) (hD₀ : 2 ≤ D₀)
    (hdiam₀ : (rawToFinListGraph r₀ hr₀).toSimpleGraph.ediam ≤ d) :
    ∀ (m : ℕ) (r : RawInstance) (hr : RawValid q r),
      r.1 = r₀.1 → r.2.1 = r₀.2.1 →
      IsR1Closed (rawToFinListGraph r hr).toSimpleGraph H (rawToFinListGraph r hr).listFinset →
      rawMeasure q r ≤ m →
      ∃ (y : Bool) (N h : ℕ),
        (diam3Scheme H d).Eval (diam3Inv q d r₀ D₀) (r, D₀) y N h ∧
        (y = true ↔ HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
          (rawToFinListGraph r hr).listFinset) ∧
        N ≤ (2 * branchPhi (max 1 (D₀ / 2)) m - 1) * (1 + q ^ (1 + D₀ ^ (d - 1))) ∧
        h ≤ m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r hr hr1 hr2 hR1 hm
    let Inv := diam3Inv q d r₀ D₀
    let R := diam3Scheme H d
    let Bmax := 1 + q ^ (1 + D₀ ^ (d - 1))
    let s₀ := max 1 (D₀ / 2)
    have hBmax_pos : 1 ≤ Bmax := Nat.le_add_right 1 _
    have hnode : Inv.node (r, D₀) := ⟨rfl, hr1, hr2, hr1 ▸ hr.list_len⟩
    have hdiam_r : (rawToFinListGraph r hr).toSimpleGraph.ediam ≤ d := by
      let iso : (rawToFinListGraph r hr).toSimpleGraph ≃g
          (rawToFinListGraph r₀ hr₀).toSimpleGraph :=
        { toEquiv :=
            { toFun := Fin.cast hr1
              invFun := Fin.cast hr1.symm
              left_inv := fun _ => Fin.ext rfl
              right_inv := fun _ => Fin.ext rfl }
          map_rel_iff' := fun {a b} => by
            change r₀.2.1.getD (a.val * r₀.1 + b.val) false = true ↔
              r.2.1.getD (a.val * r.1 + b.val) false = true
            rw [hr1, hr2] }
      have heq : (rawToFinListGraph r hr).toSimpleGraph.ediam =
          (rawToFinListGraph r₀ hr₀).toSimpleGraph.ediam := by
        simp only [SimpleGraph.ediam]
        refine le_antisymm ?_ ?_
        · refine iSup_le fun i => iSup_le fun j => ?_
          rw [← iso.edist_eq i j]; exact le_iSup₂_of_le (iso i) (iso j) le_rfl
        · refine iSup_le fun x => iSup_le fun y => ?_
          rw [← iso.symm.edist_eq x y]; exact le_iSup₂_of_le (iso.symm x) (iso.symm y) le_rfl
      rw [heq]; exact hdiam₀
    by_cases hleaf : R.isLeaf (r, D₀) = true
    · refine ⟨R.leaf (r, D₀), 1, 0, Scheme.Eval.leaf hnode hleaf trivial, ?_, ?_, by omega⟩
      · simp only [R, diam3Scheme_isLeaf, diam3Scheme_leaf, Bool.or_eq_true,
          Bool.not_eq_true'] at hleaf ⊢
        by_cases hemp : rawHasEmptyList q r = true
        · simp only [hemp, Bool.not_true, Bool.false_and, Bool.false_eq_true, false_iff]
          intro hhom
          obtain ⟨u, hu0⟩ := (rawHasEmptyList_eq_true_iff r hr).mp hemp
          obtain ⟨φ, hφ⟩ := hasListHomomorphism_iff.mp hhom
          have := (isListHomomorphism_iff.mp hφ).2 u
          rw [Finset.card_eq_zero.mp hu0] at this
          exact Finset.notMem_empty _ this
        · have hemp' : rawHasEmptyList q r = false := Bool.eq_false_iff.mpr hemp
          have hno3 : rawHasVge3 q r = false := hleaf.resolve_left hemp
          simp only [hemp', Bool.not_false, Bool.true_and]
          have hle2 : ∀ u : Fin r.1, ((rawToFinListGraph r hr).listFinset u).card ≤ 2 := by
            intro u
            rw [← rawListSize_eq_card r hr u]
            have hu := List.any_eq_false.mp hno3 u.val (List.mem_range.mpr u.isLt)
            have : ¬ (3 ≤ rawListSize q r u.val) := by simpa using hu
            omega
          exact rawEdwardsSolveH_eq_true_iff H r hr hle2
      · have hbp := branchPhi_pos s₀ m
        exact Nat.mul_le_mul (by omega : 1 ≤ 2 * branchPhi s₀ m - 1) hBmax_pos
    · have hleaf_f : R.isLeaf (r, D₀) = false := Bool.eq_false_iff.mpr hleaf
      have hno_emp : rawHasEmptyList q r = false := Bool.eq_false_iff.mpr fun h =>
        hleaf (by simp [R, diam3Scheme_isLeaf, h])
      have hv3_ex : rawHasVge3 q r = true := Bool.eq_true_of_not_eq_false fun h =>
        hleaf (by simp [R, diam3Scheme_isLeaf, h])
      cases hhd : rawHighDegVertex q r D₀ with
      | some v =>
        have hvl : v < r.1 := List.mem_range.mp (List.mem_of_find?_eq_some hhd)
        have hvp := List.find?_some hhd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hvp
        have hA := caseA_measure_drops H hP1 hDN r hr (v := ⟨v, hvl⟩) hD₀ hvp.1 hvp.2
        dsimp only at hA
        obtain ⟨hdrop0, hdrop1, hs_le_meas, hr0_ex, hr1_ex, hhom_iff⟩ := hA
        set a := rawPickBranchColor H r v D₀
        set r0 := rawReduceR1 H (rawFixColor q r v a)
        set r1 := rawReduceR1 H (rawDelColor q r v a)
        have hR1_0 := (rawReduceR1_spec H (rawFixColor q r v a)
          (rawFixColor_valid r hr v a)).choose_spec.2.2.2
        have hR1_1 := (rawReduceR1_spec H (rawDelColor q r v a)
          (rawDelColor_valid r hr v a)).choose_spec.2.2.2
        have hs_pos : 1 ≤ s₀ := le_max_left 1 _
        have hs_le_m : s₀ ≤ m := hs_le_meas.trans hm
        obtain ⟨y0, N0, h0, heval0, hy0, hN0, hh0⟩ :=
          ih (m - s₀) (by omega) r0 hr0_ex hr1 hr2
            (by convert hR1_0) (by omega)
        obtain ⟨y1, N1, h1, heval1, hy1, hN1, hh1⟩ :=
          ih (m - 1) (by omega) r1 hr1_ex hr1 hr2
            (by convert hR1_1) (by omega)
        have hnext0 : R.next (r, D₀) (false, 0) = some (r0, D₀) := by
          simp [R, diam3Scheme_next, diam3Next_of_highDeg_some H d hhd, a, r0]
        have hnext1 : R.next (r, D₀) (y0, 1) = some (r1, D₀) := by
          simp [R, diam3Scheme_next, diam3Next_of_highDeg_some H d hhd, a, r1]
        have hnext2 : R.next (r, D₀) (y0 || y1, 2) = none := by
          simp [R, diam3Scheme_next, diam3Next_of_highDeg_some H d hhd]
        have hfr0 : Inv.frame (r, D₀) (false, 0) := ⟨hnode, by omega⟩
        have hfr1 : Inv.frame (r, D₀) (y0, 1) := ⟨hnode, by omega⟩
        have hloop2 : R.Loop Inv (r, D₀) (y0 || y1, 2) (y0 || y1, 2) 0 0 :=
          Scheme.Loop.done hnext2
        have hloop1 : R.Loop Inv (r, D₀) (y0, 1) (y0 || y1, 2) (N1 + 0) (max h1 0) :=
          Scheme.Loop.child hfr1 hnext1 heval1 hloop2
        have hloop0 : R.Loop Inv (r, D₀) (false, 0) (y0 || y1, 2)
            (N0 + (N1 + 0)) (max h0 (max h1 0)) :=
          Scheme.Loop.child hfr0 hnext0 heval0
            (by simpa [R, diam3Scheme_absorb] using hloop1)
        refine ⟨y0 || y1, N0 + (N1 + 0) + 1, max h0 (max h1 0) + 1,
          Scheme.Eval.call hnode hleaf_f hloop0 trivial, ?_, ?_, ?_⟩
        · rw [Bool.or_eq_true, hy0, hy1, hhom_iff]
        · have hrec := branchPhi_rec hs_pos hs_le_m
          have hp0 := branchPhi_pos s₀ (m - s₀)
          have hp1 := branchPhi_pos s₀ (m - 1)
          have hN0' : N0 ≤ (2 * branchPhi s₀ (m - s₀) - 1) * Bmax := hN0
          have hN1' : N1 ≤ (2 * branchPhi s₀ (m - 1) - 1) * Bmax := hN1
          calc N0 + (N1 + 0) + 1
              ≤ (2 * branchPhi s₀ (m - s₀) - 1) * Bmax +
                  (2 * branchPhi s₀ (m - 1) - 1) * Bmax + Bmax := by omega
            _ = (2 * (branchPhi s₀ (m - s₀) + branchPhi s₀ (m - 1)) - 1) * Bmax := by
                have hsub : (2 * branchPhi s₀ (m - s₀) - 1) +
                    (2 * branchPhi s₀ (m - 1) - 1) + 1 =
                    2 * (branchPhi s₀ (m - s₀) + branchPhi s₀ (m - 1)) - 1 := by omega
                rw [← Nat.add_mul, ← Nat.add_one_mul, hsub]
            _ ≤ (2 * branchPhi s₀ m - 1) * Bmax :=
                Nat.mul_le_mul_right Bmax (by omega)
        · omega
      | none =>
        have hred : IsReducedH (rawToFinListGraph r hr).toSimpleGraph H
            (rawToFinListGraph r hr).listFinset :=
          isReducedH_iff.mpr ⟨hR1, fun u => Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by
            have hemp := (rawHasEmptyList_eq_true_iff r hr).mpr ⟨u, h0⟩
            rw [hno_emp] at hemp; exact absurd hemp (by decide)), by
            obtain ⟨u, hum, hu3⟩ := List.any_eq_true.mp hv3_ex
            refine ⟨⟨u, List.mem_range.mp hum⟩, ?_⟩
            have hsz := rawListSize_eq_card r hr ⟨u, List.mem_range.mp hum⟩
            exact le_of_le_of_eq (of_decide_eq_true hu3) hsz⟩
        have hB := caseB_spec hq H hP1 hd2 hd3 r hr D₀ hred hdiam_r hhd hv3_ex
        dsimp only at hB
        obtain ⟨hxs_len, hchild_leaf, hhom_iff⟩ := hB
        set v0 := ((List.range r.1).find? fun u => decide (3 ≤ rawListSize q r u)).getD 0
        set xs := rawBallVge2 q d r v0
        set M := q ^ xs.length
        have hM_le : M ≤ q ^ (1 + D₀ ^ (d - 1)) := Nat.pow_le_pow_right hq hxs_len
        -- Build loop over `idx = M - k, ..., M - 1` by induction on `k ≤ M`.
        have hloop_k : ∀ k ≤ M, ∀ acc : Bool,
            ∃ acc' : Bool,
              R.Loop Inv (r, D₀) (acc, M - k) (acc', M) k 0 ∧
              (acc' = true ↔ acc = true ∨
                ∃ idx, M - k ≤ idx ∧ idx < M ∧
                  R.leaf (rawReduceR1 H (rawFixBall q r xs idx), D₀) = true) := by
          intro k
          induction k with
          | zero =>
            intro _ acc
            refine ⟨acc, Scheme.Loop.done
              (by simp [R, diam3Scheme_next, diam3Next_of_highDeg_none H d hhd, v0, xs, M]),
              ?_⟩
            constructor
            · exact Or.inl
            · rintro (h | ⟨idx, h1, h2, _⟩)
              · exact h
              · omega
          | succ k ihk =>
            intro hk acc
            set idx := M - (k + 1)
            have hidx_lt : idx < M := by omega
            have hnext_i : R.next (r, D₀) (acc, idx) =
                some (rawReduceR1 H (rawFixBall q r xs idx), D₀) := by
              simp [R, diam3Scheme_next, diam3Next_of_highDeg_none H d hhd, v0, xs, M, hidx_lt]
            have hfr_i : Inv.frame (r, D₀) (acc, idx) := ⟨hnode, by omega⟩
            have hc_valid := (rawReduceR1_spec H (rawFixBall q r xs idx)
              (rawFixBall_valid r hr xs idx)).choose
            have hc_node : Inv.node (rawReduceR1 H (rawFixBall q r xs idx), D₀) :=
              ⟨rfl, hr1, hr2, hr1 ▸ hc_valid.list_len⟩
            have heval_i : R.Eval Inv (rawReduceR1 H (rawFixBall q r xs idx), D₀)
                (R.leaf (rawReduceR1 H (rawFixBall q r xs idx), D₀)) 1 0 :=
              Scheme.Eval.leaf hc_node (hchild_leaf idx) trivial
            obtain ⟨acc', hloop_rest, hacc'_iff⟩ := ihk (by omega)
              (acc || R.leaf (rawReduceR1 H (rawFixBall q r xs idx), D₀))
            have hidx_succ : idx + 1 = M - k := by omega
            have hloop_i : R.Loop Inv (r, D₀) (acc, idx) (acc', M) (1 + k) (max 0 0) :=
              Scheme.Loop.child hfr_i hnext_i heval_i
                (by simpa [R, diam3Scheme_absorb, hidx_succ] using hloop_rest)
            refine ⟨acc', by simpa [Nat.add_comm 1 k] using hloop_i, ?_⟩
            rw [hacc'_iff, Bool.or_eq_true]
            constructor
            · rintro ((h | h) | ⟨j, hj1, hj2, hlj⟩)
              · exact Or.inl h
              · exact Or.inr ⟨idx, le_rfl, hidx_lt, h⟩
              · exact Or.inr ⟨j, by omega, hj2, hlj⟩
            · rintro (h | ⟨j, hj1, hj2, hlj⟩)
              · exact Or.inl (Or.inl h)
              · by_cases hjeq : j = idx
                · subst hjeq; exact Or.inl (Or.inr hlj)
                · exact Or.inr ⟨j, by omega, hj2, hlj⟩
        obtain ⟨y, hloopM, hy_iff⟩ := hloop_k M le_rfl false
        rw [Nat.sub_self] at hloopM hy_iff
        refine ⟨y, M + 1, 1, Scheme.Eval.call hnode hleaf_f hloopM trivial, ?_, ?_, ?_⟩
        · rw [hy_iff, hhom_iff]
          simp only [Bool.false_eq_true, false_or, Nat.zero_le, true_and]
          rfl
        · have hbp := branchPhi_pos s₀ m
          have h1 : 1 ≤ 2 * branchPhi s₀ m - 1 := by omega
          have h2 : M + 1 ≤ Bmax := by omega
          exact h2.trans (Nat.le_mul_of_pos_left Bmax h1)
        · omega

/-! ### Part 4: Native certificate, runtime bound, and headline theorems -/

private theorem diam3_decidableInTimeO {q : ℕ} (hq : 1 ≤ q) (H : LoopGraph (Fin q))
    (hP1 : H.HasPropertyP1) (hDN : H.HasDistinctNeighborhoods)
    {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) (exactDiam : Bool) :
    ∃ C : ℝ, 0 < C ∧
      DecidableInTimeO
        (if exactDiam then ListHColoringDiamEq H d else ListHColoringDiamLe H d)
        (FinListGraph.enc q)
        (fun I => 2 ^ (C * (I.n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
          (Real.log (I.n : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ)))) := by
  classical
  let diamChk : RawInstance → Bool :=
    fun r => if exactDiam then rawCheckDiamEq d r else rawCheckDiamLe d r
  have hdiamChk : ComputableInPolyTime diamChk encRaw encBool := by
    cases exactDiam
    · exact computableInPolyTime_rawCheckDiamLe d
    · exact computableInPolyTime_rawCheckDiamEq d
  let R := diam3Scheme H d
  let encX := encPair encRaw encUnary
  let encA := encPair encBool encNat
  have hR_poly := diam3Scheme_polyTime H d
  have hleaf_poly : ComputableInPolyTime R.leaf encX encBool :=
    diam3Scheme_leaf_polyTime H d
  let cleaf := NativeCertificate.ofPolyTime hleaf_poly
  let fuelFn : RawInstance → ℕ :=
    fun r => if diamChk r then 2 ^ diam3FuelExp q d r.1 else 1
  have hfuel_poly : ComputableInPolyTime fuelFn encRaw encNat := by
    unfold fuelFn
    have hE : ComputableInPolyTime (fun r : RawInstance => diam3FuelExp q d r.1)
        encRaw encUnary :=
      (computableInPolyTime_diam3FuelExp q d).comp
        (ComputableInPolyTime.fst encUnary (encPair encBits encBits))
    exact ComputableInPolyTime.ite' hdiamChk
      (ComputableInPolyTime.binary_two_pow.comp hE) (ComputableInPolyTime.const 1)
  let rootFn : RawInstance → RawInstance × ℕ :=
    fun r => if diamChk r then (rawReduceR1 H r, max 2 (diam3Deg d r.1)) else ((0, [], []), 2)
  have hroot_poly : ComputableInPolyTime rootFn encRaw encX := by
    unfold rootFn
    have hD : ComputableInPolyTime (fun r : RawInstance => max 2 (diam3Deg d r.1))
        encRaw encUnary := by
      have hD0 : ComputableInPolyTime (fun r : RawInstance => diam3Deg d r.1) encRaw encUnary :=
        (computableInPolyTime_diam3Deg d).comp
          (ComputableInPolyTime.fst encUnary (encPair encBits encBits))
      convert ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2) hD0)
        hD0 (ComputableInPolyTime.const 2) using 1
      funext r
      simp only [Nat.max_def, decide_eq_true_eq]
    exact ComputableInPolyTime.ite' hdiamChk
      ((computableInPolyTime_rawReduceR1 H).prod hD) (ComputableInPolyTime.const ((0, [], []), 2))
  let cfuel := NativeCertificate.ofPolyTime hfuel_poly
  let croot := NativeCertificate.ofPolyTime hroot_poly
  let crun := R.certificate hR_poly cleaf cfuel croot
  let cdiam := NativeCertificate.ofPolyTime hdiamChk
  have hpost_poly : ComputableInPolyTime
      (fun p : Bool × Option Bool => p.1 && p.2.getD false)
      (encPair encBool (encOption encBool)) encBool :=
    ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.fst encBool (encOption encBool)).prod
        (ComputableInPolyTime.optionGetDWithInput
          (ComputableInPolyTime.snd encBool (encOption encBool))
          (ComputableInPolyTime.const false)))
  let cpost := NativeCertificate.ofPolyTime hpost_poly
  let cfinal : NativeCertificate
      (fun r : RawInstance => diamChk r && (R.run fuelFn rootFn r).getD false)
      encRaw encBool :=
    cpost.comp (cdiam.prod crun)
  obtain ⟨K, hK⟩ := R.certificate_le hR_poly cleaf
  obtain ⟨cL, eL, hPL⟩ := (NativeCertificate.ofPolyTime_isPolynomial hleaf_poly).1.exists_le
  obtain ⟨cLs, eLs, hPLs⟩ := (NativeCertificate.ofPolyTime_isPolynomial hleaf_poly).2.exists_le
  obtain ⟨cF, eF, hPF⟩ := (NativeCertificate.ofPolyTime_isPolynomial hfuel_poly).1.exists_le
  obtain ⟨cR, eR, hPR⟩ := (NativeCertificate.ofPolyTime_isPolynomial hroot_poly).1.exists_le
  obtain ⟨cD, eD, hPD⟩ := (NativeCertificate.ofPolyTime_isPolynomial hdiamChk).1.exists_le
  obtain ⟨cP, eP, hPP⟩ := (NativeCertificate.ofPolyTime_isPolynomial hpost_poly).1.exists_le
  obtain ⟨C0, hC0_pos, hC0⟩ := diam3FuelExp_le_real (q := q) hd2 hd3
  -- Semantic correctness on `I.toRaw` and uniform runtime bound.
  have hrun_spec : ∀ I : FinListGraph q,
      ((diamChk I.toRaw && (R.run fuelFn rootFn I.toRaw).getD false) = true ↔
        I ∈ (if exactDiam then ListHColoringDiamEq H d else ListHColoringDiamLe H d)) ∧
      ∃ (y : Bool) (N h : ℕ),
        (diamChk I.toRaw = true →
          R.Eval (diam3Inv q d I.toRaw (max 2 (diam3Deg d I.n))) (rootFn I.toRaw) y N h ∧
          2 * N - 1 ≤ fuelFn I.toRaw ∧
          h ≤ q * I.n + 1) ∧
        (diamChk I.toRaw = false →
          R.Eval (diam3Inv q d (0, [], []) 2) (rootFn I.toRaw) y N h ∧
          2 * N - 1 ≤ fuelFn I.toRaw ∧ h = 0) := by
    intro I
    have hr_val := rawValid_toRaw I
    by_cases hchk : diamChk I.toRaw = true
    · have hdiamI : I.toSimpleGraph.ediam ≤ d := by
        cases exactDiam
        · exact (rawCheckDiamLe_eq_true_iff I hd3).mp hchk
        · exact ((rawCheckDiamEq_eq_true_iff I (by omega) hd3).mp hchk).le
      have hmem_of_hom : HasListHomomorphism (rawToFinListGraph I.toRaw hr_val).toSimpleGraph H
            (rawToFinListGraph I.toRaw hr_val).listFinset ↔
          I ∈ (if exactDiam then ListHColoringDiamEq H d else ListHColoringDiamLe H d) := by
        rw [rawToFinListGraph_toRaw]
        cases exactDiam
        · simp only [Bool.false_eq_true, ite_false, mem_listHColoringDiamLe]
          exact ⟨fun hh => ⟨hdiamI, hh⟩, fun hh => hh.2⟩
        · simp only [ite_true, mem_listHColoringDiamEq]
          exact ⟨fun hh => ⟨(rawCheckDiamEq_eq_true_iff I (by omega) hd3).mp hchk, hh⟩,
            fun hh => hh.2⟩
      have hdiam_raw : (rawToFinListGraph I.toRaw hr_val).toSimpleGraph.ediam ≤ d := by
        rwa [rawToFinListGraph_toRaw]
      set D₀ := max 2 (diam3Deg d I.n)
      obtain ⟨hr1, hG1, _, hhom1, hR1⟩ := rawReduceR1_spec H I.toRaw hr_val
      have hr1_1 : (rawReduceR1 H I.toRaw).1 = I.n := toRaw_fst I
      have hroot_eq : rootFn I.toRaw = (rawReduceR1 H I.toRaw, D₀) := by
        simp only [rootFn, hchk, ite_true, D₀, toRaw_fst]
      by_cases hn0 : I.n = 0
      · have hr1_len : (rawReduceR1 H I.toRaw).1 = 0 := hr1_1.trans hn0
        have hleaf0 : R.isLeaf (rawReduceR1 H I.toRaw, D₀) = true := by
          simp [R, diam3Scheme_isLeaf, rawHasVge3_of_fst_zero q hr1_len]
        have hnode0 : (diam3Inv q d I.toRaw D₀).node (rawReduceR1 H I.toRaw, D₀) :=
          ⟨rfl, rfl, rfl, hr1.list_len⟩
        have heval0 : R.Eval (diam3Inv q d I.toRaw D₀) (rootFn I.toRaw)
            (R.leaf (rawReduceR1 H I.toRaw, D₀)) 1 0 := by
          rw [hroot_eq]; exact Scheme.Eval.leaf hnode0 hleaf0 trivial
        have hfuel_ge : 2 * 1 - 1 ≤ fuelFn I.toRaw := by
          simp only [fuelFn, hchk, ite_true]; exact Nat.one_le_two_pow
        have hrun_eq : R.run fuelFn rootFn I.toRaw =
            some (R.leaf (rawReduceR1 H I.toRaw, D₀)) := R.run_eq_some heval0 hfuel_ge
        have hy_iff : R.leaf (rawReduceR1 H I.toRaw, D₀) = true ↔
            HasListHomomorphism (rawToFinListGraph (rawReduceR1 H I.toRaw) hr1).toSimpleGraph H
              (rawToFinListGraph (rawReduceR1 H I.toRaw) hr1).listFinset := by
          have hemp0 : rawHasEmptyList q (rawReduceR1 H I.toRaw) = false :=
            rawHasEmptyList_of_fst_zero q hr1_len
          simp only [R, diam3Scheme_leaf, hemp0, Bool.not_false, Bool.true_and]
          exact rawEdwardsSolveH_eq_true_iff H (rawReduceR1 H I.toRaw) hr1
            fun u => absurd u.isLt (by omega)
        refine ⟨?_, R.leaf (rawReduceR1 H I.toRaw, D₀), 1, 0,
          fun _ => ⟨heval0, hfuel_ge, Nat.zero_le _⟩, fun h => absurd hchk (by simp [h])⟩
        simp only [hchk, Bool.true_and, hrun_eq, Option.getD_some, hy_iff, hhom1]
        exact hmem_of_hom
      · have hn1 : 1 ≤ I.n := Nat.pos_of_ne_zero hn0
        have hmeas_le : rawMeasure q (rawReduceR1 H I.toRaw) ≤ q * I.n := by
          have h := rawMeasure_le q (rawReduceR1 H I.toRaw)
          rwa [hr1_1] at h
        have heval_all :=
          diam3Scheme_eval hq H hP1 hDN hd2 hd3 I.toRaw hr_val D₀ (le_max_left 2 _)
            hdiam_raw (q * I.n) (rawReduceR1 H I.toRaw) hr1 rfl rfl hR1 hmeas_le
        obtain ⟨y, N, h, heval, hy_iff, hN_le, hh_le⟩ := heval_all
        have hfuel_ge : 2 * N - 1 ≤ fuelFn I.toRaw := by
          simp only [fuelFn, hchk, ite_true, toRaw_fst]
          have hD_eq : D₀ = diam3Deg d I.n := max_eq_right (diam3Deg_bounds hd2 hn1).1
          rw [hD_eq] at hN_le
          set D := diam3Deg d I.n
          set s := max 1 (D / 2)
          have hs_eq : (if 1 ≤ D / 2 then D / 2 else 1) = s := by
            simp only [s]; split_ifs <;> omega
          have hdpow_eq : (if d == 2 then D else D * D) = D ^ (d - 1) := by
            have : d = 2 ∨ d = 3 := by omega
            rcases this with rfl | rfl <;> simp [pow_two]
          have hphi := branchPhi_le_two_pow s (q * I.n)
          have hqpow : 1 + q ^ (1 + D ^ (d - 1)) ≤ 2 ^ (q.size * (1 + D ^ (d - 1)) + 1) := by
            have h1 : q ^ (1 + D ^ (d - 1)) ≤ 2 ^ (q.size * (1 + D ^ (d - 1))) := by
              rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_size_self q).le _
            have h2 : 1 ≤ 2 ^ (q.size * (1 + D ^ (d - 1))) := Nat.one_le_two_pow
            rw [pow_succ]; omega
          calc 2 * N - 1
              ≤ 2 * ((2 * branchPhi s (q * I.n) - 1) * (1 + q ^ (1 + D ^ (d - 1)))) := by omega
            _ ≤ 4 * branchPhi s (q * I.n) * (1 + q ^ (1 + D ^ (d - 1))) := by
                have := branchPhi_pos s (q * I.n)
                rw [← Nat.mul_assoc]
                exact Nat.mul_le_mul_right _ (by omega)
            _ ≤ 4 * 2 ^ ((q * I.n / s + 1) * (q * I.n + 2).size) *
                  2 ^ (q.size * (1 + D ^ (d - 1)) + 1) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 4 hphi) hqpow
            _ = 2 ^ ((q * I.n / s + 1) * (q * I.n + 2).size +
                  q.size * (1 + D ^ (d - 1)) + 3) := by
                rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
            _ ≤ 2 ^ diam3FuelExp q d I.n := by
                apply Nat.pow_le_pow_right (by norm_num)
                rw [diam3FuelExp_eq, hs_eq, hdpow_eq]
                have : q.size * (1 + D ^ (d - 1)) ≤ (q.size + 1) * (1 + D ^ (d - 1)) :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
        have heval_root : R.Eval (diam3Inv q d I.toRaw D₀) (rootFn I.toRaw) y N h := by
          rw [hroot_eq]; exact heval
        have hrun_eq : R.run fuelFn rootFn I.toRaw = some y :=
          R.run_eq_some heval_root hfuel_ge
        refine ⟨?_, y, N, h, fun _ => ⟨heval_root, hfuel_ge, hh_le⟩,
          fun h => absurd hchk (by simp [h])⟩
        simp only [hchk, Bool.true_and, hrun_eq, Option.getD_some, hy_iff, hhom1]
        exact hmem_of_hom
    · have hchk_f : diamChk I.toRaw = false := Bool.eq_false_iff.mpr hchk
      have hroot_eq : rootFn I.toRaw = ((0, [], []), 2) := by simp [rootFn, hchk_f]
      have hleaf0 : R.isLeaf ((0, [], []), 2) = true := by
        simp [R, diam3Scheme_isLeaf, rawHasVge3_of_fst_zero q (r := (0, [], [])) rfl]
      have hnode0 : (diam3Inv q d (0, [], []) 2).node ((0, [], []), 2) := by
        simp [diam3Inv]
      have heval0 : R.Eval (diam3Inv q d (0, [], []) 2) (rootFn I.toRaw)
          (R.leaf ((0, [], []), 2)) 1 0 := by
        rw [hroot_eq]; exact Scheme.Eval.leaf hnode0 hleaf0 trivial
      refine ⟨?_, R.leaf ((0, [], []), 2), 1, 0, fun h => absurd h hchk,
        fun _ => ⟨heval0, by simp [fuelFn, hchk_f], rfl⟩⟩
      simp only [hchk_f, Bool.false_and, Bool.false_eq_true, false_iff]
      cases exactDiam
      · simp only [Bool.false_eq_true, ite_false, mem_listHColoringDiamLe]
        intro hmem; exact hchk ((rawCheckDiamLe_eq_true_iff I hd3).mpr hmem.1)
      · simp only [ite_true, mem_listHColoringDiamEq]
        intro hmem; exact hchk ((rawCheckDiamEq_eq_true_iff I (by omega) hd3).mpr hmem.1)
  -- Uniform polynomial envelope for per-step cost and input/output encodings.
  let Fbound (n : ℕ) : ℕ :=
    40 * (q + q.size + 4) * (n + 2) ^ 2 + 80
  have hinv_F : ∀ (r₀ : RawInstance) (hr₀ : RawValid q r₀) (D₀ n : ℕ),
      r₀.1 ≤ n → D₀ ≤ n + 2 →
      (∀ x, (diam3Inv q d r₀ D₀).node x → (encX x).length ≤ Fbound n) ∧
      (∀ x a,
        (diam3Inv q d r₀ D₀).frame x a → (encPair encX encA (x, a)).length ≤ Fbound n) ∧
      (∀ y, (diam3Inv q d r₀ D₀).value y → (encBool y).length ≤ Fbound n) := by
    intro r₀ hr₀ D₀ n hrn hDn
    have hge1_n : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
    have hlin_sq : n + 2 ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.le_mul_self (n + 2)
    have hnode_le : ∀ x : RawInstance × ℕ, (diam3Inv q d r₀ D₀).node x →
        (encX x).length ≤ 14 * (q + 2) * (n + 2) ^ 2 + 24 := by
      intro x hx
      obtain ⟨hxD, hx1, hx2, hx3⟩ := hx
      have hxv : RawValid q x.1 :=
        ⟨by rw [hx2, hx1]; exact hr₀.adj_len, by rw [hx1]; exact hx3,
          fun u v => by
            have hs := hr₀.adj_symm ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
            change r₀.2.1.getD (u.val * r₀.1 + v.val) false =
              r₀.2.1.getD (v.val * r₀.1 + u.val) false at hs
            change x.1.2.1.getD (u.val * x.1.1 + v.val) false =
              x.1.2.1.getD (v.val * x.1.1 + u.val) false
            have h1 : u.val * x.1.1 + v.val = u.val * r₀.1 + v.val :=
              congrArg (fun k => u.val * k + v.val) hx1
            have h2 : v.val * x.1.1 + u.val = v.val * r₀.1 + u.val :=
              congrArg (fun k => v.val * k + u.val) hx1
            rw [hx2, h1, h2]; exact hs,
          fun u => by
            have hi := hr₀.adj_irrefl ⟨u.val, by omega⟩
            change r₀.2.1.getD (u.val * r₀.1 + u.val) false = false at hi
            change x.1.2.1.getD (u.val * x.1.1 + u.val) false = false
            have h1 : u.val * x.1.1 + u.val = u.val * r₀.1 + u.val :=
              congrArg (fun k => u.val * k + u.val) hx1
            rw [hx2, h1]; exact hi⟩
      have hrlen' : (encRaw x.1).length ≤ 6 * (x.1.1 * x.1.1) + 6 * (q * x.1.1) + 10 := by
        simpa only [Nat.mul_assoc] using length_encRaw_le x.1 hxv
      have hp := length_encPair (enc₁ := encRaw) (enc₂ := encUnary) x
      have hu : (encUnary x.2).length = D₀ := by simp [encUnary_apply, hxD]
      have hx1_le : x.1.1 ≤ n := by omega
      have hsq1 : x.1.1 * x.1.1 ≤ (n + 2) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hsq2 : q * x.1.1 ≤ q * (n + 2) ^ 2 := Nat.mul_le_mul_left q (by omega)
      have hexp : 14 * (q + 2) * (n + 2) ^ 2 = 14 * (q * (n + 2) ^ 2) + 28 * (n + 2) ^ 2 := by
        ring
      rw [hp, hu]; omega
    refine ⟨fun x hx => (hnode_le x hx).trans (Nat.add_le_add
        (Nat.mul_le_mul_right _ (by omega : 14 * (q + 2) ≤ 40 * (q + q.size + 4))) (by omega)),
      fun x a hfr => ?_, fun y _ => by simp [encBool_apply, Fbound]⟩
    have hn_x := hnode_le x hfr.1
    have hidx_sz : (encNat a.2).length ≤ q.size * (1 + D₀ ^ (d - 1)) + 3 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      have hmax : a.2 < 2 ^ (q.size * (1 + D₀ ^ (d - 1)) + 3) := by
        have hqpow : q ^ (1 + D₀ ^ (d - 1)) ≤ 2 ^ (q.size * (1 + D₀ ^ (d - 1))) := by
          rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_size_self q).le _
        have h2le : 2 < 2 ^ (q.size * (1 + D₀ ^ (d - 1)) + 3) := by
          have : 2 ^ 3 ≤ 2 ^ (q.size * (1 + D₀ ^ (d - 1)) + 3) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have h2pow : 2 ^ (q.size * (1 + D₀ ^ (d - 1))) <
            2 ^ (q.size * (1 + D₀ ^ (d - 1)) + 3) :=
          Nat.pow_lt_pow_right (by norm_num) (by omega)
        have := hfr.2
        omega
      exact Nat.size_le.mpr hmax
    have hDpow : D₀ ^ (d - 1) ≤ (n + 2) ^ 2 := by
      have : d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl
      · simp only [Nat.reduceSub, pow_one]; omega
      · exact Nat.pow_le_pow_left hDn 2
    have hqD : q.size * (1 + D₀ ^ (d - 1)) ≤ 2 * (q.size * (n + 2) ^ 2) := by
      calc q.size * (1 + D₀ ^ (d - 1))
          ≤ q.size * (2 * (n + 2) ^ 2) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (q.size * (n + 2) ^ 2) := by ring
    have hpXA := length_encPair (enc₁ := encX) (enc₂ := encA) (x, a)
    have hpA := length_encPair (enc₁ := encBool) (enc₂ := encNat) a
    have hb : (encBool a.1).length = 1 := by simp [encBool_apply]
    have hexp1 : 14 * (q + 2) * (n + 2) ^ 2 = 14 * (q * (n + 2) ^ 2) + 28 * (n + 2) ^ 2 := by ring
    have hexp2 : 40 * (q + q.size + 4) * (n + 2) ^ 2 =
        40 * (q * (n + 2) ^ 2) + 40 * (q.size * (n + 2) ^ 2) + 160 * (n + 2) ^ 2 := by ring
    rw [hpXA, hpA, hb]
    dsimp only [Fbound]
    change 2 * (encX x).length + 1 + (2 * 1 + 1 + (encNat a.2).length) ≤ _
    omega
  -- Combine all polynomial terms into one `Mpoly * (I.n + 2) ^ Epoly`.
  let Epoly : ℕ := max (2 * eF) (max (2 * eR) (max (2 * eD) (max (2 * eL) (3 * K + 6))))
  have hbound_nat : ∃ Mpoly : ℕ, 1 ≤ Mpoly ∧ ∀ I : FinListGraph q,
      cfinal.time I.toRaw ≤
        Mpoly * (I.n + 2) ^ Epoly * (fuelFn I.toRaw + 1) := by
    have hlen_I : ∀ I : FinListGraph q,
        (encRaw I.toRaw).length ≤ (6 * q + 16) * (I.n + 2) ^ 2 := fun I => by
      have h : (encRaw I.toRaw).length ≤ 6 * (I.n * I.n) + 6 * (q * I.n) + 10 := by
        simpa only [toRaw_fst, Nat.mul_assoc] using length_encRaw_le I.toRaw (rawValid_toRaw I)
      have h1 : I.n * I.n ≤ (I.n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have hlin : I.n ≤ (I.n + 2) ^ 2 :=
        (by omega : I.n ≤ I.n + 2).trans (by rw [sq]; exact Nat.le_mul_self (I.n + 2))
      have h2 : q * I.n ≤ q * (I.n + 2) ^ 2 := Nat.mul_le_mul_left q hlin
      have h3 : 1 ≤ (I.n + 2) ^ 2 := Nat.pow_pos (by omega)
      have hexp : (6 * q + 16) * (I.n + 2) ^ 2 = 6 * (q * (I.n + 2) ^ 2) + 16 * (I.n + 2) ^ 2 := by
        ring
      omega
    have hfuel_len : ∀ I : FinListGraph q,
        (encNat (fuelFn I.toRaw)).length ≤ (q + q.size + 4) * (q + 6) * (I.n + 2) ^ 2 + 20 := by
      intro I
      rw [encNat_apply, Nat.size_eq_bits_len]
      by_cases hchk : diamChk I.toRaw = true
      · simp only [fuelFn, hchk, ite_true, toRaw_fst]
        have hlt : 2 ^ diam3FuelExp q d I.n < 2 ^ (diam3FuelExp q d I.n + 1) :=
          Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
        have hsz : (2 ^ diam3FuelExp q d I.n).size ≤ diam3FuelExp q d I.n + 1 :=
          Nat.size_le.mpr hlt
        refine hsz.trans ?_
        rw [diam3FuelExp_eq]
        have hD_le : diam3Deg d I.n ≤ I.n + 1 := by
          cases hn : I.n with
          | zero => rw [diam3Deg_zero]; omega
          | succ m => exact (diam3Deg_bounds hd2 (by omega)).2.1
        have hdiv : q * I.n / (if 1 ≤ diam3Deg d I.n / 2 then diam3Deg d I.n / 2 else 1) ≤
            q * I.n := Nat.div_le_self _ _
        have hsz2 : (q * I.n + 2).size ≤ q * I.n + 2 := nat_size_le_self _
        have hdp : (if d == 2 then diam3Deg d I.n else diam3Deg d I.n * diam3Deg d I.n) ≤
            (I.n + 2) ^ 2 := by
          split_ifs
          · exact (by omega : diam3Deg d I.n ≤ I.n + 2).trans
              (by rw [sq]; exact Nat.le_mul_self (I.n + 2))
          · rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
        have h1 : (q * I.n / (if 1 ≤ diam3Deg d I.n / 2 then diam3Deg d I.n / 2 else 1) + 1) *
            (q * I.n + 2).size ≤ (q + 2) ^ 2 * (I.n + 2) ^ 2 := by
          have hq1 : q * I.n + 1 ≤ (q + 2) * (I.n + 2) := by
            have : (q + 2) * (I.n + 2) = q * I.n + 2 * q + 2 * I.n + 4 := by ring
            omega
          have hq2 : q * I.n + 2 ≤ (q + 2) * (I.n + 2) := by
            have : (q + 2) * (I.n + 2) = q * I.n + 2 * q + 2 * I.n + 4 := by ring
            omega
          calc _ ≤ (q * I.n + 1) * (q * I.n + 2) := Nat.mul_le_mul (by omega) hsz2
            _ ≤ ((q + 2) * (I.n + 2)) * ((q + 2) * (I.n + 2)) := Nat.mul_le_mul hq1 hq2
            _ = (q + 2) ^ 2 * (I.n + 2) ^ 2 := by ring
        have hge1 : 1 ≤ (I.n + 2) ^ 2 := Nat.pow_pos (by omega)
        have h2 : (q.size + 1) *
            (1 + if (d == 2) = true then diam3Deg d I.n else diam3Deg d I.n * diam3Deg d I.n) ≤
            (2 * (q.size + 1)) * (I.n + 2) ^ 2 := by
          calc _ ≤ (q.size + 1) * (2 * (I.n + 2) ^ 2) := Nat.mul_le_mul_left _ (by omega)
            _ = (2 * (q.size + 1)) * (I.n + 2) ^ 2 := by ring
        have hcoeff : (q + 2) ^ 2 + 2 * (q.size + 1) ≤ (q + q.size + 4) * (q + 6) := by
          have hsq : (q + 2) ^ 2 = q * q + 4 * q + 4 := by ring
          have hmul : (q + q.size + 4) * (q + 6) =
              q * q + 10 * q + q * q.size + 6 * q.size + 24 := by ring
          omega
        have hcomb : (q + 2) ^ 2 * (I.n + 2) ^ 2 + 2 * (q.size + 1) * (I.n + 2) ^ 2 ≤
            (q + q.size + 4) * (q + 6) * (I.n + 2) ^ 2 := by
          rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ hcoeff
        omega
      · dsimp only [fuelFn]
        rw [ite_eq_right_iff.mpr fun h => absurd h hchk]
        have : (1 : ℕ).size = 1 := by decide
        omega
    -- Absorb each constant coefficient cleanly into one big `Mpoly`.
    let A := 6 * q + 16
    let B := 40 * (q + q.size + 4) + 80
    let D0 := (q + q.size + 4) * (q + 6) + 21
    let Mpoly :=
      cP * 11 ^ eP + 1 +
      cD * (A + 1) ^ eD + cF * (A + 1) ^ eF + cR * (A + 1) ^ eR + 2 * A +
      K * ((q + 2) * (B + 1)) ^ K + cL * (B + 1) ^ eL + D0 ^ 2 + 10
    refine ⟨Mpoly, by dsimp [Mpoly]; omega, fun I => ?_⟩
    have hge1_I : 1 ≤ (I.n + 2) ^ 2 := Nat.pow_pos (by omega)
    have hpow_le : ∀ e ≤ Epoly, (I.n + 2) ^ e ≤ (I.n + 2) ^ Epoly := fun e he =>
      Nat.pow_le_pow_right (by omega) he
    have hlen_le : (encRaw I.toRaw).length + 1 ≤ (A + 1) * (I.n + 2) ^ 2 := by
      have h := hlen_I I; dsimp [A]; rw [Nat.add_mul, one_mul]; omega
    have hF_le : Fbound I.n + 1 ≤ (B + 1) * (I.n + 2) ^ 2 := by
      dsimp [Fbound, B]
      have : (40 * (q + q.size + 4) + 80 + 1) * (I.n + 2) ^ 2 =
          40 * (q + q.size + 4) * (I.n + 2) ^ 2 + 81 * (I.n + 2) ^ 2 := by ring
      omega
    have hpoly_enc : ∀ (c e : ℕ), 2 * e ≤ Epoly →
        c * ((encRaw I.toRaw).length + 1) ^ e ≤ c * (A + 1) ^ e * (I.n + 2) ^ Epoly := by
      intro c e he
      calc c * ((encRaw I.toRaw).length + 1) ^ e
          ≤ c * ((A + 1) * (I.n + 2) ^ 2) ^ e :=
            Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen_le e)
        _ = c * (A + 1) ^ e * (I.n + 2) ^ (2 * e) := by rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]
        _ ≤ c * (A + 1) ^ e * (I.n + 2) ^ Epoly := Nat.mul_le_mul_left _ (hpow_le (2 * e) he)
    have hD_t : cdiam.time I.toRaw ≤ cD * (A + 1) ^ eD * (I.n + 2) ^ Epoly :=
      (hPD I.toRaw).trans (hpoly_enc cD eD (by omega))
    have hF_t : cfuel.time I.toRaw ≤ cF * (A + 1) ^ eF * (I.n + 2) ^ Epoly :=
      (hPF I.toRaw).trans (hpoly_enc cF eF (by omega))
    have hR_t : croot.time I.toRaw ≤ cR * (A + 1) ^ eR * (I.n + 2) ^ Epoly :=
      (hPR I.toRaw).trans (hpoly_enc cR eR (by omega))
    have hL_t : cL * (Fbound I.n + 1) ^ eL ≤ cL * (B + 1) ^ eL * (I.n + 2) ^ Epoly := by
      calc cL * (Fbound I.n + 1) ^ eL
          ≤ cL * ((B + 1) * (I.n + 2) ^ 2) ^ eL :=
            Nat.mul_le_mul_left cL (Nat.pow_le_pow_left hF_le eL)
        _ = cL * (B + 1) ^ eL * (I.n + 2) ^ (2 * eL) := by
            rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]
        _ ≤ cL * (B + 1) ^ eL * (I.n + 2) ^ Epoly :=
            Nat.mul_le_mul_left _ (hpow_le (2 * eL) (by omega))
    have hpost_len : ∀ p : Bool × Option Bool,
        (encPair encBool (encOption encBool) p).length ≤ 10 := by
      rintro ⟨b, _ | y⟩ <;> simp [encBool_apply, encOption_none, encOption_some]
    have hP_t : cpost.time (diamChk I.toRaw, R.run fuelFn rootFn I.toRaw) ≤ cP * 11 ^ eP := by
      refine (hPP _).trans (Nat.mul_le_mul_left cP (Nat.pow_le_pow_left ?_ eP))
      have := hpost_len (diamChk I.toRaw, R.run fuelFn rootFn I.toRaw); omega
    have hfl_sq : ((encNat (fuelFn I.toRaw)).length + 1) ^ 2 ≤ D0 ^ 2 * (I.n + 2) ^ Epoly := by
      have h1 : (encNat (fuelFn I.toRaw)).length + 1 ≤ D0 * (I.n + 2) ^ 2 := by
        have h := hfuel_len I
        have hexp : D0 * (I.n + 2) ^ 2 =
            (q + q.size + 4) * (q + 6) * (I.n + 2) ^ 2 + 21 * (I.n + 2) ^ 2 := by dsimp [D0]; ring
        omega
      calc ((encNat (fuelFn I.toRaw)).length + 1) ^ 2
          ≤ (D0 * (I.n + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = D0 ^ 2 * (I.n + 2) ^ 4 := by ring
        _ ≤ D0 ^ 2 * (I.n + 2) ^ Epoly := Nat.mul_le_mul_left _ (hpow_le 4 (by omega))
    -- Apply `hK` uniformly across both `diamChk = true` and `diamChk = false` branches.
    obtain ⟨_, y, N, h, hT, hF_br⟩ := hrun_spec I
    have hK_step : ∀ (r₀ : RawInstance) (hr₀ : RawValid q r₀) (D₀ : ℕ),
        r₀.1 ≤ I.n → D₀ ≤ I.n + 2 → h ≤ q * I.n + 1 →
        R.Eval (diam3Inv q d r₀ D₀) (rootFn I.toRaw) y N h →
        crun.time I.toRaw ≤
          cfuel.time I.toRaw + croot.time I.toRaw + 2 * (encRaw I.toRaw).length +
            (fuelFn I.toRaw + 1) *
              (K * ((q * I.n + 1 + 1) * (Fbound I.n + 1)) ^ K +
                cL * (Fbound I.n + 1) ^ eL + ((encNat (fuelFn I.toRaw)).length + 1) ^ 2) := by
      intro r₀ hr₀ D₀ hrn hDn hh_le heval
      obtain ⟨hnF, hfF, hvF⟩ := hinv_F r₀ hr₀ D₀ I.n hrn hDn
      have hK_app := (hK cfuel croot (diam3Inv q d r₀ D₀)
        (Fbound I.n) (cL * (Fbound I.n + 1) ^ eL) (cLs * (Fbound I.n + 1) ^ eLs)
        (fun x hx => ⟨hnF x hx, fun _ =>
          ⟨(hPL x).trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_left (by have := hnF x hx; omega) _)),
           (hPLs x).trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_left (by have := hnF x hx; omega) _))⟩⟩)
        hfF hvF I.toRaw y N h heval).1
      have hh_pow : ((h + 1) * (Fbound I.n + 1)) ^ K ≤
          ((q * I.n + 1 + 1) * (Fbound I.n + 1)) ^ K :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) K
      have hmul := Nat.mul_le_mul_left (fuelFn I.toRaw + 1)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left K hh_pow)
          (cL * (Fbound I.n + 1) ^ eL)) (((encNat (fuelFn I.toRaw)).length + 1) ^ 2))
      exact hK_app.trans (Nat.add_le_add_left hmul _)
    have hcrun_le : crun.time I.toRaw ≤
        cfuel.time I.toRaw + croot.time I.toRaw + 2 * (encRaw I.toRaw).length +
          (fuelFn I.toRaw + 1) *
            (K * ((q * I.n + 1 + 1) * (Fbound I.n + 1)) ^ K +
              cL * (Fbound I.n + 1) ^ eL + ((encNat (fuelFn I.toRaw)).length + 1) ^ 2) := by
      by_cases hchk : diamChk I.toRaw = true
      · obtain ⟨heval, _, hh_le⟩ := hT hchk
        have hD_le_n : max 2 (diam3Deg d I.n) ≤ I.n + 2 := by
          cases hn : I.n with
          | zero => rw [diam3Deg_zero]; omega
          | succ m => have := (diam3Deg_bounds hd2 (by omega : 1 ≤ m + 1)).2.1; omega
        exact hK_step I.toRaw (rawValid_toRaw I) (max 2 (diam3Deg d I.n))
          (by simp [toRaw_fst]) hD_le_n hh_le heval
      · have hchk_f : diamChk I.toRaw = false := Bool.eq_false_iff.mpr hchk
        obtain ⟨heval, _, hh0⟩ := hF_br hchk_f
        have hval0 : RawValid q (0, [], []) :=
          ⟨by simp, by simp,
            fun u => absurd u.isLt (by omega), fun u => absurd u.isLt (by omega)⟩
        exact hK_step (0, [], []) hval0 2 (Nat.zero_le _) (by omega) (by omega) heval
    have hK_term : K * ((q * I.n + 1 + 1) * (Fbound I.n + 1)) ^ K ≤
        K * ((q + 2) * (B + 1)) ^ K * (I.n + 2) ^ Epoly := by
      have h1 : (q * I.n + 1 + 1) * (Fbound I.n + 1) ≤
          (q + 2) * (B + 1) * (I.n + 2) ^ 3 := by
        have hq1 : q * I.n + 1 + 1 ≤ (q + 2) * (I.n + 2) := by
          have : (q + 2) * (I.n + 2) = q * I.n + 2 * q + 2 * I.n + 4 := by ring
          omega
        calc (q * I.n + 1 + 1) * (Fbound I.n + 1)
            ≤ ((q + 2) * (I.n + 2)) * ((B + 1) * (I.n + 2) ^ 2) := Nat.mul_le_mul hq1 hF_le
          _ = (q + 2) * (B + 1) * (I.n + 2) ^ 3 := by ring
      calc K * ((q * I.n + 1 + 1) * (Fbound I.n + 1)) ^ K
          ≤ K * ((q + 2) * (B + 1) * (I.n + 2) ^ 3) ^ K :=
            Nat.mul_le_mul_left K (Nat.pow_le_pow_left h1 K)
        _ = K * ((q + 2) * (B + 1)) ^ K * (I.n + 2) ^ (3 * K) := by
            rw [Nat.mul_pow, ← pow_mul, Nat.mul_assoc]
        _ ≤ K * ((q + 2) * (B + 1)) ^ K * (I.n + 2) ^ Epoly :=
            Nat.mul_le_mul_left _ (hpow_le (3 * K) (by omega))
    have h2len : 2 * (encRaw I.toRaw).length ≤ 2 * A * (I.n + 2) ^ Epoly :=
      (Nat.mul_le_mul_left 2 (hlen_I I)).trans
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hpow_le 2 (by omega)))
    have hP_t' : cP * 11 ^ eP ≤ cP * 11 ^ eP * (I.n + 2) ^ Epoly :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have hcfinal_eq : cfinal.time I.toRaw =
        cdiam.time I.toRaw + crun.time I.toRaw +
          cpost.time (diamChk I.toRaw, R.run fuelFn rootFn I.toRaw) := by
      simp [cfinal, NativeCertificate.comp_time, NativeCertificate.prod_time]
    rw [hcfinal_eq]
    have hsum1 : cdiam.time I.toRaw + cfuel.time I.toRaw + croot.time I.toRaw +
        2 * (encRaw I.toRaw).length + cpost.time (diamChk I.toRaw, R.run fuelFn rootFn I.toRaw) ≤
        (cP * 11 ^ eP + cD * (A + 1) ^ eD + cF * (A + 1) ^ eF + cR * (A + 1) ^ eR + 2 * A) *
          (I.n + 2) ^ Epoly := by
      have := hP_t.trans hP_t'
      calc _ ≤ cD * (A + 1) ^ eD * (I.n + 2) ^ Epoly + cF * (A + 1) ^ eF * (I.n + 2) ^ Epoly +
              cR * (A + 1) ^ eR * (I.n + 2) ^ Epoly + 2 * A * (I.n + 2) ^ Epoly +
              cP * 11 ^ eP * (I.n + 2) ^ Epoly := by omega
        _ = _ := by ring
    have hsum2 : K * ((q * I.n + 1 + 1) * (Fbound I.n + 1)) ^ K +
        cL * (Fbound I.n + 1) ^ eL + ((encNat (fuelFn I.toRaw)).length + 1) ^ 2 ≤
        (K * ((q + 2) * (B + 1)) ^ K + cL * (B + 1) ^ eL + D0 ^ 2) * (I.n + 2) ^ Epoly := by
      calc _ ≤ K * ((q + 2) * (B + 1)) ^ K * (I.n + 2) ^ Epoly +
              cL * (B + 1) ^ eL * (I.n + 2) ^ Epoly + D0 ^ 2 * (I.n + 2) ^ Epoly := by omega
        _ = _ := by ring
    have hm1 := hsum1.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < fuelFn I.toRaw + 1))
    have hm2 : (fuelFn I.toRaw + 1) *
        (K * ((q * I.n + 1 + 1) * (Fbound I.n + 1)) ^ K +
          cL * (Fbound I.n + 1) ^ eL + ((encNat (fuelFn I.toRaw)).length + 1) ^ 2) ≤
        (K * ((q + 2) * (B + 1)) ^ K + cL * (B + 1) ^ eL + D0 ^ 2) *
          (I.n + 2) ^ Epoly * (fuelFn I.toRaw + 1) := by
      rw [Nat.mul_comm (fuelFn I.toRaw + 1)]
      exact Nat.mul_le_mul_right _ hsum2
    calc cdiam.time I.toRaw + crun.time I.toRaw +
          cpost.time (diamChk I.toRaw, R.run fuelFn rootFn I.toRaw)
        ≤ (cP * 11 ^ eP + cD * (A + 1) ^ eD + cF * (A + 1) ^ eF + cR * (A + 1) ^ eR + 2 * A) *
            (I.n + 2) ^ Epoly * (fuelFn I.toRaw + 1) +
          (K * ((q + 2) * (B + 1)) ^ K + cL * (B + 1) ^ eL + D0 ^ 2) * (I.n + 2) ^ Epoly *
            (fuelFn I.toRaw + 1) := by omega
      _ ≤ Mpoly * (I.n + 2) ^ Epoly * (fuelFn I.toRaw + 1) := by
          rw [← Nat.add_mul, ← Nat.add_mul]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [Mpoly]; omega))
  -- Now absorb `Mpoly * (I.n + 2) ^ Epoly * (fuelFn + 1)` into `C_const * 2 ^ (C * X) + C_const`.
  obtain ⟨Mpoly, _, hMpoly⟩ := hbound_nat
  let C : ℝ := C0 + 6 * (Epoly : ℝ)
  have hC_pos : 0 < C := by positivity
  let cSmall : ℕ := Mpoly * 3 ^ Epoly * (2 ^ diam3FuelExp q d 1 + 2 ^ diam3FuelExp q d 0 + 2) +
    2 * Mpoly + 1
  refine ⟨C, hC_pos, ?_⟩
  have hdec0 : DecidableInTimeO
      (if exactDiam then ListHColoringDiamEq H d else ListHColoringDiamLe H d)
      (FinListGraph.enc q) (fun I => (cfinal.time I.toRaw : ℝ)) :=
    decidableInTimeO_of_raw
      (f := fun r => diamChk r && (R.run fuelFn rootFn r).getD false)
      (t := cfinal.time) (s := cfinal.space)
      cfinal.computes (fun I => (hrun_spec I).1.symm) (fun _ => le_rfl)
  refine hdec0.mono cSmall (fun I => ?_) (fun _ => by positivity)
  set X : ℝ := (I.n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
    (Real.log (I.n : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ))
  have hbase : (cfinal.time I.toRaw : ℝ) ≤
      (Mpoly : ℝ) * ((I.n + 2 : ℕ) : ℝ) ^ Epoly * ((fuelFn I.toRaw + 1 : ℕ) : ℝ) := by
    exact_mod_cast hMpoly I
  by_cases hn2 : 2 ≤ I.n
  · have hE_le := hC0 I.n hn2
    have hX_ge1 : (1 : ℝ) ≤ X := one_le_nlog_rpow hd2 hn2
    have hfuel_r : ((fuelFn I.toRaw + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (C0 * X) := by
      have h1 : fuelFn I.toRaw ≤ 2 ^ diam3FuelExp q d I.n := by
        simp only [fuelFn, toRaw_fst]
        split_ifs
        · exact le_rfl
        · exact Nat.one_le_two_pow
      have h1r : (fuelFn I.toRaw : ℝ) ≤ (2 : ℝ) ^ (diam3FuelExp q d I.n : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast h1
      have h2r : (2 : ℝ) ^ (diam3FuelExp q d I.n : ℝ) ≤ (2 : ℝ) ^ (C0 * X) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hE_le
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (C0 * X) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      push_cast
      linarith
    have hpow_r : ((I.n + 2 : ℕ) : ℝ) ^ Epoly ≤ (2 : ℝ) ^ (6 * (Epoly : ℝ) * X) := by
      have hsz : ((I.n + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((I.n + 2).size : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast (Nat.lt_size_self (I.n + 2)).le
      have hsz_le : ((I.n + 2).size : ℝ) ≤ 6 * X :=
        (size_add_two_le_six_log hn2).trans
          (mul_le_mul_of_nonneg_left (log_le_nlog_rpow hd2 hn2) (by norm_num))
      calc ((I.n + 2 : ℕ) : ℝ) ^ Epoly
          ≤ ((2 : ℝ) ^ ((I.n + 2).size : ℝ)) ^ Epoly :=
            pow_le_pow_left₀ (by positivity) hsz Epoly
        _ = (2 : ℝ) ^ (((I.n + 2).size : ℝ) * (Epoly : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        _ ≤ (2 : ℝ) ^ (6 * (Epoly : ℝ) * X) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hprod : (cfinal.time I.toRaw : ℝ) ≤
        (2 * (Mpoly : ℝ)) * (2 : ℝ) ^ (C * X) := by
      have hadd :
          (2 : ℝ) ^ (6 * (Epoly : ℝ) * X) * (2 : ℝ) ^ (C0 * X) = (2 : ℝ) ^ (C * X) := by
        rw [← Real.rpow_add (by norm_num)]
        congr 1; dsimp [C]; ring
      calc (cfinal.time I.toRaw : ℝ)
          ≤ (Mpoly : ℝ) * ((I.n + 2 : ℕ) : ℝ) ^ Epoly *
              ((fuelFn I.toRaw + 1 : ℕ) : ℝ) := hbase
        _ ≤ (Mpoly : ℝ) * (2 : ℝ) ^ (6 * (Epoly : ℝ) * X) * (2 * (2 : ℝ) ^ (C0 * X)) := by
            gcongr
        _ = (2 * (Mpoly : ℝ)) *
              ((2 : ℝ) ^ (6 * (Epoly : ℝ) * X) * (2 : ℝ) ^ (C0 * X)) := by ring
        _ = (2 * (Mpoly : ℝ)) * (2 : ℝ) ^ (C * X) := by rw [hadd]
    have hmul_c : (2 * (Mpoly : ℝ)) * (2 : ℝ) ^ (C * X) ≤ (cSmall : ℝ) * (2 : ℝ) ^ (C * X) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by dsimp [cSmall]; omega : 2 * Mpoly ≤ cSmall))
        (by positivity)
    have hmul_eq : C * (I.n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
        (Real.log (I.n : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ)) = C * X := by dsimp [X]; ring
    rw [hmul_eq]; linarith [hprod, hmul_c, show (0 : ℝ) ≤ (cSmall : ℝ) by positivity]
  · have hn_small : I.n = 0 ∨ I.n = 1 := by omega
    have hle_cSmall : cfinal.time I.toRaw ≤ cSmall := by
      refine (hMpoly I).trans ?_
      have h1 : (I.n + 2) ^ Epoly ≤ 3 ^ Epoly := Nat.pow_le_pow_left (by omega) Epoly
      have h2 : fuelFn I.toRaw + 1 ≤
          2 ^ diam3FuelExp q d 1 + 2 ^ diam3FuelExp q d 0 + 2 := by
        have hpos1 : 1 ≤ 2 ^ diam3FuelExp q d 1 := Nat.one_le_two_pow
        have hpos0 : 1 ≤ 2 ^ diam3FuelExp q d 0 := Nat.one_le_two_pow
        simp only [fuelFn, toRaw_fst]
        rcases hn_small with h0 | h0 <;> rw [h0] <;> split_ifs <;> omega
      calc Mpoly * (I.n + 2) ^ Epoly * (fuelFn I.toRaw + 1)
          ≤ Mpoly * 3 ^ Epoly * (2 ^ diam3FuelExp q d 1 + 2 ^ diam3FuelExp q d 0 + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left Mpoly h1) h2
        _ ≤ cSmall := by dsimp [cSmall]; omega
    have hcast : (cfinal.time I.toRaw : ℝ) ≤ (cSmall : ℝ) := by exact_mod_cast hle_cSmall
    have hnn : (0 : ℝ) ≤ (cSmall : ℝ) *
        (2 : ℝ) ^ (C * (I.n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
          (Real.log (I.n : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ))) := by positivity
    linarith

/-- General Section 3 subexponential algorithm for `List H-Coloring` on graphs of diameter at
most `d` (`d ∈ {2, 3}`), for any fixed `H` with `(P1)` and `HasDistinctNeighborhoods`. -/
theorem thm_diam3_general_le {q : ℕ} (hq : 1 ≤ q) (H : LoopGraph (Fin q))
    (hP1 : H.HasPropertyP1) (hDN : H.HasDistinctNeighborhoods)
    {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    ∃ C : ℝ, 0 < C ∧
      DecidableInTimeO (ListHColoringDiamLe H d) (FinListGraph.enc q)
        (fun I => 2 ^ (C * (I.n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
          (Real.log (I.n : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ)))) := by
  classical
  simpa using diam3_decidableInTimeO hq H hP1 hDN hd2 hd3 false

/-- General Section 3 subexponential algorithm for `List H-Coloring` on graphs of exact diameter
`d` (`d ∈ {2, 3}`), for any fixed `H` with `(P1)` and `HasDistinctNeighborhoods`. -/
theorem thm_diam3_general_eq {q : ℕ} (hq : 1 ≤ q) (H : LoopGraph (Fin q))
    (hP1 : H.HasPropertyP1) (hDN : H.HasDistinctNeighborhoods)
    {d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    ∃ C : ℝ, 0 < C ∧
      DecidableInTimeO (ListHColoringDiamEq H d) (FinListGraph.enc q)
        (fun I => 2 ^ (C * (I.n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
          (Real.log (I.n : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ)))) := by
  classical
  simpa using diam3_decidableInTimeO hq H hP1 hDN hd2 hd3 true

private theorem K3_hasDistinctNeighborhoods : LoopGraph.K3.HasDistinctNeighborhoods :=
  LoopGraph.hasDistinctNeighborhoods_iff.mpr fun u v huv =>
    ⟨u, by simp [LoopGraph.K3_adj, huv.symm]⟩

/-- Section 3 main theorem (`main.tex:478-484`): `List 3-Coloring` on `n`-vertex graphs can be
solved in time `2 ^ O(n ^ (1/2) * log ^ (1/2) n)` if `diam(G) = 2` and in time
`2 ^ O(n ^ (2/3) * log ^ (2/3) n)` if `diam(G) = 3`. -/
theorem thm_sec3 :
    (∃ C : ℝ, 0 < C ∧
      DecidableInTimeO (ListThreeColoringDiamEq 2) (FinListGraph.enc 3)
        (fun I =>
          2 ^ (C * (I.n : ℝ) ^ ((1 : ℝ) / 2) * (Real.log (I.n : ℝ)) ^ ((1 : ℝ) / 2)))) ∧
    (∃ C : ℝ, 0 < C ∧
      DecidableInTimeO (ListThreeColoringDiamEq 3) (FinListGraph.enc 3)
        (fun I =>
          2 ^ (C * (I.n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ ((2 : ℝ) / 3)))) := by
  constructor
  · obtain ⟨C, hC, hdec⟩ := thm_diam3_general_eq (by omega) LoopGraph.K3
      LoopGraph.K3_hasPropertyP1 K3_hasDistinctNeighborhoods (d := 2) le_rfl (by omega)
    refine ⟨C, hC, ?_⟩
    rw [listThreeColoringDiamEq_eq]
    convert hdec using 1
    funext I; congr 1; norm_num
  · obtain ⟨C, hC, hdec⟩ := thm_diam3_general_eq (by omega) LoopGraph.K3
      LoopGraph.K3_hasPropertyP1 K3_hasDistinctNeighborhoods (d := 3) (by omega) le_rfl
    refine ⟨C, hC, ?_⟩
    rw [listThreeColoringDiamEq_eq]
    convert hdec using 1
    funext I; congr 1; norm_num

/-- Theorem `thm:MSdiam2` (`main.tex:307-309`, Mertzios–Spirakis): `List 3-Coloring` on
`n`-vertex graphs of diameter `2` can be solved in time `2 ^ O(sqrt(n * log n))`. -/
theorem thm_MSdiam2 :
    ∃ C : ℝ, 0 < C ∧
      DecidableInTimeO (ListThreeColoringDiamEq 2) (FinListGraph.enc 3)
        (fun I => 2 ^ (C * Real.sqrt ((I.n : ℝ) * Real.log (I.n : ℝ)))) := by
  obtain ⟨C, hC, hdec⟩ := thm_sec3.1
  refine ⟨C, hC, ?_⟩
  convert hdec using 1
  funext I
  congr 1
  rcases Nat.eq_zero_or_pos I.n with h0 | hpos
  · simp [h0]
  · have h1 : (1 : ℝ) ≤ I.n := by exact_mod_cast hpos
    have hlog : 0 ≤ Real.log (I.n : ℝ) := Real.log_nonneg h1
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity) hlog, mul_assoc]

/-- Theorem `thm:diam3` (`main.tex:353-355`): `List 3-Coloring` on `n`-vertex graphs of
diameter `3` can be solved in time `2 ^ O(n ^ (2/3) * log ^ (2/3) n)`. -/
theorem thm_diam3 :
    ∃ C : ℝ, 0 < C ∧
      DecidableInTimeO (ListThreeColoringDiamEq 3) (FinListGraph.enc 3)
        (fun I =>
          2 ^ (C * (I.n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (I.n : ℝ)) ^ ((2 : ℝ) / 3))) :=
  thm_sec3.2

end Diam3Alg

end Papers.arxiv_2104_13860
