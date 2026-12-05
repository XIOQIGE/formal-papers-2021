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

public import CslibFrontier.Algorithms.Recursion.StackScheme
public import CslibFrontier.Computability.GenericRAM.Native.StackRecursion
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2104_13860.Defs
public import Papers.arxiv_2104_13860.Edwards
public import Papers.arxiv_2104_13860.PolyTimeSolvers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Combinatorial, analytic, and polynomial-time primitives for Section 3

This module provides the branching-tree recurrence `branchPhi`, the degree threshold `diam3Deg`,
the binary fuel exponent `diam3FuelExp` and its real-analytic upper bound, the executable
`RawInstance` list-restriction and ball-extraction primitives with polynomial-time certificates,
and the explicit-stack scheme `diam3Scheme` with its `Scheme.PolyTime` certificate.
-/

public section

namespace Papers.arxiv_2104_13860

open Cslib.Algorithms.StackRecursion Cslib.Complexity Cslib.GenericRAM Turing.MultiTapeTM
open FinListGraph

section Diam3Primitives
/-! ### Part 1: Combinatorial recurrence, degree threshold, and analytic bounds -/

/-- Pure `Nat` upper bound `∑_{j=0}^{⌊m/s⌋} C(m, j)` for the branching tree of Case A. -/
@[expose] def branchPhi (s m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (m / s + 1), m.choose j

theorem branchPhi_pos (s m : ℕ) : 1 ≤ branchPhi s m := by
  unfold branchPhi
  calc 1 = m.choose 0 := by simp
    _ ≤ ∑ j ∈ Finset.range (m / s + 1), m.choose j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos _))

theorem branchPhi_mono (s : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    branchPhi s m₁ ≤ branchPhi s m₂ := by
  unfold branchPhi
  refine (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ
    (Nat.div_le_div_right h)))).trans ?_
  exact Finset.sum_le_sum fun j _ => Nat.choose_le_choose j h

theorem branchPhi_rec {s m : ℕ} (hs : 1 ≤ s) (hm : s ≤ m) :
    branchPhi s (m - s) + branchPhi s (m - 1) ≤ branchPhi s m := by
  set k := m / s
  have hk1 : 1 ≤ k := Nat.div_pos hm hs
  have hdiv_sub : (m - s) / s + 1 = k := by
    have hm' : m = (m - s) + s := by omega
    conv_rhs => rw [show k = m / s from rfl, hm', Nat.add_div_right _ hs]
  have hdiv_pred : (m - 1) / s ≤ k := Nat.div_le_div_right (Nat.sub_le m 1)
  have hm1 : m = (m - 1) + 1 := by omega
  have hsplit : branchPhi s m =
      1 + ∑ j ∈ Finset.range k, ((m - 1).choose j + (m - 1).choose (j + 1)) := by
    unfold branchPhi
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, add_comm 1]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [hm1]
    exact Nat.choose_succ_succ (m - 1) j
  have hphi_m : branchPhi s m =
      (∑ j ∈ Finset.range k, (m - 1).choose j) +
        ∑ j ∈ Finset.range (k + 1), (m - 1).choose j := by
    rw [hsplit, Finset.sum_add_distrib]
    have h2 : ∑ j ∈ Finset.range (k + 1), (m - 1).choose j =
        1 + ∑ j ∈ Finset.range k, (m - 1).choose (j + 1) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    omega
  rw [hphi_m]
  refine Nat.add_le_add ?_ ?_
  · unfold branchPhi
    rw [hdiv_sub]
    exact Finset.sum_le_sum fun j _ => Nat.choose_le_choose j (by omega)
  · unfold branchPhi
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hdiv_pred))

theorem choose_le_pow_succ (m j : ℕ) : m.choose j ≤ (m + 1) ^ j := by
  induction m generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp
  | succ m ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ]
      have h1 := ih j
      have h2 := ih (j + 1)
      calc m.choose j + m.choose (j + 1)
          ≤ (m + 1) ^ j + (m + 1) ^ (j + 1) := Nat.add_le_add h1 h2
        _ = (m + 2) * (m + 1) ^ j := by rw [pow_succ]; ring
        _ ≤ (m + 2) * (m + 2) ^ j :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) j)
        _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

theorem branchPhi_le_two_pow (s m : ℕ) :
    branchPhi s m ≤ 2 ^ ((m / s + 1) * (m + 2).size) := by
  have h1 : branchPhi s m ≤ (m / s + 1) * (m + 1) ^ (m / s) := by
    unfold branchPhi
    calc ∑ j ∈ Finset.range (m / s + 1), m.choose j
        ≤ ∑ _j ∈ Finset.range (m / s + 1), (m + 1) ^ (m / s) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjm : j ≤ m / s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact (choose_le_pow_succ m j).trans (Nat.pow_le_pow_right (by omega) hjm)
      _ = (m / s + 1) * (m + 1) ^ (m / s) := by simp
  have hlt : m + 1 < 2 ^ (m + 2).size := (Nat.lt_succ_self (m + 1)).trans (Nat.lt_size_self (m + 2))
  have hdiv : m / s + 1 ≤ m + 1 := by
    have : m / s ≤ m := Nat.div_le_self m s
    omega
  calc branchPhi s m ≤ (m / s + 1) * (m + 1) ^ (m / s) := h1
    _ ≤ (2 ^ (m + 2).size) * (2 ^ (m + 2).size) ^ (m / s) :=
      Nat.mul_le_mul (hdiv.trans hlt.le) (Nat.pow_le_pow_left hlt.le _)
    _ = (2 ^ (m + 2).size) ^ (m / s + 1) := by rw [pow_succ, mul_comm]
    _ = 2 ^ ((m / s + 1) * (m + 2).size) := by rw [← pow_mul, mul_comm]

theorem exists_base_repr {q : ℕ} (hq : 1 ≤ q) :
    ∀ (m : ℕ) (f : Fin m → Fin q),
      ∃ idx < q ^ m, ∀ t : Fin m, (idx / q ^ t.val) % q = (f t).val
  | 0, _ => ⟨0, by simp, fun t => Fin.elim0 t⟩
  | m + 1, f => by
    obtain ⟨r, hr, hrf⟩ := exists_base_repr hq m (fun t => f t.succ)
    refine ⟨(f 0).val + q * r, ?_, ?_⟩
    · have hf0 : (f 0).val < q := (f 0).isLt
      have hmul : q * (r + 1) ≤ q * q ^ m := Nat.mul_le_mul_left q hr
      rw [Nat.mul_add, Nat.mul_one] at hmul
      rw [pow_succ']
      omega
    · intro t
      cases t using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (f 0).isLt]
      | succ t =>
        simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]
        have hd : ((f 0).val + q * r) / q = r := by
          rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (f 0).isLt, zero_add]
        rw [hd]
        exact hrf t

/-- Degree threshold `D` for Section 3: smallest `k ≤ n + 1` with `n * (n + 2).size ≤ k ^ d`. -/
@[expose] def diam3Deg (d n : ℕ) : ℕ :=
  ((List.range (n + 2)).find? fun k => decide (n * (n + 2).size ≤ k ^ d)).getD (n + 1)

theorem nat_size_le_self : ∀ m : ℕ, m.size ≤ m
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have hpow : m + 2 < 2 ^ (m + 2) := by
      have := Nat.lt_two_pow_self (n := m + 2)
      omega
    exact Nat.size_le.mpr hpow

theorem diam3Deg_bounds {d n : ℕ} (hd2 : 2 ≤ d) (hn : 1 ≤ n) :
    2 ≤ diam3Deg d n ∧ diam3Deg d n ≤ n + 1 ∧
      n * (n + 2).size ≤ (diam3Deg d n) ^ d ∧
      (diam3Deg d n - 1) ^ d < n * (n + 2).size := by
  have hsize_le : (n + 2).size ≤ n + 2 := nat_size_le_self (n + 2)
  have htop : n * (n + 2).size ≤ (n + 1) ^ d := by
    have h1 : n * (n + 2) ≤ (n + 1) ^ 2 := by nlinarith
    have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ d := Nat.pow_le_pow_right (by omega) hd2
    exact (Nat.mul_le_mul_left n hsize_le).trans (h1.trans h2)
  have hex : ∃ k ∈ List.range (n + 2), decide (n * (n + 2).size ≤ k ^ d) = true :=
    ⟨n + 1, List.mem_range.mpr (by omega), decide_eq_true htop⟩
  cases hfind : (List.range (n + 2)).find? (fun k => decide (n * (n + 2).size ≤ k ^ d)) with
  | none =>
    exfalso
    obtain ⟨k, hkm, hkp⟩ := hex
    exact absurd (List.find?_eq_none.mp hfind k hkm) (by simp [hkp])
  | some D =>
    have hD_eq : diam3Deg d n = D := by simp [diam3Deg, hfind]
    rw [hD_eq]
    have hmem := List.mem_of_find?_eq_some hfind
    have hD_le : D ≤ n + 1 := by have := List.mem_range.mp hmem; omega
    have hD_sat : n * (n + 2).size ≤ D ^ d := by
      have hsat := List.find?_some hfind
      simpa only [decide_eq_true_eq] using hsat
    have hsize_ge : 2 ≤ (n + 2).size := by
      have : 2 ^ 1 ≤ n + 2 := by omega
      have hlt : ¬ (n + 2 < 2 ^ 1) := by omega
      by_contra h1
      have hle : (n + 2).size ≤ 1 := by omega
      exact hlt (Nat.size_le.mp hle)
    have hD_ge2 : 2 ≤ D := by
      by_contra hlt
      have hD1 : D ≤ 1 := by omega
      have hpow1 : D ^ d ≤ 1 := by
        calc D ^ d ≤ 1 ^ d := Nat.pow_le_pow_left hD1 d
          _ = 1 := one_pow d
      have : 2 ≤ n * (n + 2).size := by nlinarith
      omega
    have hprev : (D - 1) ^ d < n * (n + 2).size := by
      by_contra hge
      push Not at hge
      have hlt_find := List.find?_eq_some_iff_append.mp hfind
      obtain ⟨_, bs, cs, hrange, hnot⟩ := hlt_find
      have hmem_prev : D - 1 ∈ bs := by
        have hlen_bs : bs.length = D := by
          have hblt : bs.length < n + 2 := by
            have := congrArg List.length hrange
            simp at this; omega
          have heq := congrArg (fun l => l[bs.length]?) hrange
          rw [List.getElem?_range hblt, List.getElem?_append_right le_rfl, Nat.sub_self,
            List.getElem?_cons_zero] at heq
          exact Option.some.inj heq
        have hlt_b : D - 1 < bs.length := by omega
        have hget : (List.range (n + 2))[D - 1]? = bs[D - 1]? := by
          rw [hrange, List.getElem?_append_left hlt_b]
        rw [List.getElem?_range (by omega), List.getElem?_eq_getElem hlt_b] at hget
        have heq : bs[D - 1] = D - 1 := (Option.some.inj hget).symm
        exact heq ▸ List.getElem_mem hlt_b
      have hfalse := hnot (D - 1) hmem_prev
      simp [hge] at hfalse
    exact ⟨hD_ge2, hD_le, hD_sat, hprev⟩

/-- `diam3Deg d 0 = 0` since `0 * 2 ≤ 0 ^ d`. -/
theorem diam3Deg_zero (d : ℕ) : diam3Deg d 0 = 0 := by
  simp [diam3Deg, List.range_succ]

/-- Polynomial-in-`n` binary exponent for the stack-machine fuel `2 ^ diam3FuelExp q d n`. -/
@[expose] def diam3FuelExp (q d n : ℕ) : ℕ :=
  let D := diam3Deg d n
  let s := if 1 ≤ D / 2 then D / 2 else 1
  let dpow := if d == 2 then D else D * D
  (q * n / s + 1) * (q * n + 2).size + (q.size + 1) * (1 + dpow) + 4

/-- Explicit formula for `diam3FuelExp q d n`. -/
theorem diam3FuelExp_eq (q d n : ℕ) :
    diam3FuelExp q d n =
      (q * n / (if 1 ≤ diam3Deg d n / 2 then diam3Deg d n / 2 else 1) + 1) *
        (q * n + 2).size +
        (q.size + 1) * (1 + if d == 2 then diam3Deg d n else diam3Deg d n * diam3Deg d n) + 4 :=
  rfl

theorem computableInPolyTime_diam3Deg (d : ℕ) :
    ComputableInPolyTime (diam3Deg d) encUnary encUnary := by
  unfold diam3Deg
  have hfind : ComputableInPolyTime
      (fun n : ℕ => (List.range (n + 2)).find? fun k => decide (n * (n + 2).size ≤ k ^ d))
      encUnary (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
          (ComputableInPolyTime.const 2))) ?_
    have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary)
    have hn2s : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 + 2).size)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.binary_size.comp
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encUnary)
              (ComputableInPolyTime.const 2))))
    have hlhs : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * (p.1 + 2).size)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.binary_mul' hn hn2s
    have hrhs : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 ^ d)
        (encPair encUnary encUnary) encNat :=
      ComputableInPolyTime.binary_pow'
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary))
        (ComputableInPolyTime.const d)
    exact ComputableInPolyTime.binary_le' hlhs hrhs
  exact ComputableInPolyTime.optionGetDWithInput hfind
    (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))

theorem computableInPolyTime_diam3FuelExp (q d : ℕ) :
    ComputableInPolyTime (diam3FuelExp q d) encUnary encUnary := by
  unfold diam3FuelExp
  have hD := computableInPolyTime_diam3Deg d
  have hhalf : ComputableInPolyTime (fun n => diam3Deg d n / 2) encUnary encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp hD
  have hs : ComputableInPolyTime (fun n => if 1 ≤ diam3Deg d n / 2 then diam3Deg d n / 2 else 1)
      encUnary encUnary := by
    convert ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hhalf)
      hhalf (ComputableInPolyTime.const 1) using 1
    funext n
    simp
  have hqn : ComputableInPolyTime (fun n => q * n) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const q) ComputableInPolyTime.id'
  have hqnsz : ComputableInPolyTime (fun n => (q * n + 2).size) encUnary encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' hqn (ComputableInPolyTime.const 2)))
  have hdiv : ComputableInPolyTime
      (fun n => q * n / (if 1 ≤ diam3Deg d n / 2 then diam3Deg d n / 2 else 1) + 1)
      encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_div' hqn hs) (ComputableInPolyTime.const 1)
  have hdpow : ComputableInPolyTime
      (fun n => if d == 2 then diam3Deg d n else diam3Deg d n * diam3Deg d n)
      encUnary encUnary := by
    by_cases h2 : (d == 2) = true
    · simp only [h2, ite_true]; exact hD
    · simp only [h2]; exact ComputableInPolyTime.unary_mul' hD hD
  have hterm1 : ComputableInPolyTime
      (fun n => (q * n / (if 1 ≤ diam3Deg d n / 2 then diam3Deg d n / 2 else 1) + 1) *
        (q * n + 2).size) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' hdiv hqnsz
  have hterm2 : ComputableInPolyTime
      (fun n => (q.size + 1) * (1 + if d == 2 then diam3Deg d n else diam3Deg d n * diam3Deg d n))
      encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (q.size + 1))
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.const 1) hdpow)
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hterm1 hterm2) (ComputableInPolyTime.const 4)

/-! #### Real-analytic bounds connecting `diam3FuelExp` to `n ^ ((d-1)/d) * (log n) ^ ((d-1)/d)` -/

theorem two_pow_pred_size_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ (k.size - 1) ≤ k := by
  by_contra hlt
  push Not at hlt
  have hle : k.size ≤ k.size - 1 := Nat.size_le.mpr hlt
  have hpos : 1 ≤ k.size := Nat.size_pos.mpr hk
  omega

theorem size_add_two_le_six_log {n : ℕ} (hn : 2 ≤ n) :
    (((n + 2).size : ℕ) : ℝ) ≤ 6 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogn_ge : (0.69 : ℝ) < Real.log (n : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hn_ge2)
  have hpow : ((2 : ℝ) ^ ((n + 2).size - 1)) ≤ (n + 2 : ℕ) := by
    exact_mod_cast two_pow_pred_size_le (k := n + 2) (by omega)
  have hlog_pow :
      (((n + 2).size - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hn2_le : ((n + 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : n + 2 ≤ n * n := by nlinarith
    have hcast : ((n + 2 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast this
    simpa [sq] using hcast
  have hlog_n2 : Real.log ((n + 2 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    calc Real.log ((n + 2 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hn2_le
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
  have hsz_pos : 1 ≤ (n + 2).size := Nat.size_pos.mpr (by omega)
  have hcast_sub : (((n + 2).size - 1 : ℕ) : ℝ) = ((n + 2).size : ℝ) - 1 := by
    rw [Nat.cast_sub hsz_pos, Nat.cast_one]
  rw [hcast_sub] at hlog_pow
  nlinarith

theorem one_le_nlog_rpow {d n : ℕ} (hd2 : 2 ≤ d) (hn : 2 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
      (Real.log (n : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : (0.69 : ℝ) < Real.log (n : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hn_ge2)
  have hprod : (1 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
  have hexp : (0 : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
    have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hd_sub : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
    positivity
  rw [← Real.mul_rpow (by linarith) (by linarith)]
  exact Real.one_le_rpow hprod hexp

theorem log_le_nlog_rpow {d n : ℕ} (hd2 : 2 ≤ d) (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
      (Real.log (n : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by
    have : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact lt_of_lt_of_le (by linarith) (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n)
    linarith
  have h1 : (Real.log (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) ≤
      (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
    calc (Real.log (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ))
        ≤ (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow hlog_pos.le hlog_le_n (by positivity)
      _ ≤ (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hn_ge1
            (div_le_div_of_nonneg_right (by linarith) hd_pos.le)
  have hsum : (1 : ℝ) / (d : ℝ) + ((d : ℝ) - 1) / (d : ℝ) = 1 := by
    field_simp; ring
  calc Real.log (n : ℝ)
      = (Real.log (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ) + ((d : ℝ) - 1) / (d : ℝ)) := by
        rw [hsum, Real.rpow_one]
    _ = (Real.log (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
          (Real.log (n : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ)) :=
        Real.rpow_add hlog_pos _ _
    _ ≤ (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
          (Real.log (n : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)

theorem diam3FuelExp_le_real {q d : ℕ} (hd2 : 2 ≤ d) (hd3 : d ≤ 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (diam3FuelExp q d n : ℝ) ≤
        C * ((n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
          (Real.log (n : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ))) := by
  let C : ℝ := 24 * (((q : ℝ) + 1) * (((q + 2).size : ℝ) + 1)) +
    25 * ((q.size : ℝ) + 1) + 10
  refine ⟨C, by positivity, fun n hn => ?_⟩
  obtain ⟨hD2, _, hD_lb, hD_ub⟩ := diam3Deg_bounds hd2 (by omega : 1 ≤ n)
  set D := diam3Deg d n
  set X : ℝ := (n : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
    (Real.log (n : ℝ)) ^ (((d : ℝ) - 1) / (d : ℝ))
  have hX_ge1 : (1 : ℝ) ≤ X := one_le_nlog_rpow hd2 hn
  have hsz_le : ((n + 2).size : ℝ) ≤ 6 * Real.log (n : ℝ) := size_add_two_le_six_log hn
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_sub : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    linarith
  have hexp_nn : (0 : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by positivity
  have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by
    have : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact lt_of_lt_of_le (by linarith) (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsz_pos : (0 : ℝ) < (n + 2).size := by
    have : 1 ≤ (n + 2).size := Nat.size_pos.mpr (by omega)
    positivity
  have hM_le : ((n * (n + 2).size : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤ 6 * X := by
    have hprod : ((n * (n + 2).size : ℕ) : ℝ) ≤ 6 * ((n : ℝ) * Real.log (n : ℝ)) := by
      push_cast; nlinarith
    have h6 : (6 : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤ 6 := by
      calc (6 : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤ (6 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num)
              ((div_le_one hd_pos).mpr (by linarith))
        _ = 6 := Real.rpow_one 6
    calc ((n * (n + 2).size : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))
        ≤ (6 * ((n : ℝ) * Real.log (n : ℝ))) ^ (((d : ℝ) - 1) / (d : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hprod hexp_nn
      _ = (6 : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) * X := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.mul_rpow hn_pos.le hlog_pos.le]
      _ ≤ 6 * X := mul_le_mul_of_nonneg_right h6 (by positivity)
  have hD_rpow_lb : ((n * (n + 2).size : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (D : ℝ) := by
    have hcast : ((n * (n + 2).size : ℕ) : ℝ) ≤ (D : ℝ) ^ (d : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hD_lb
    calc ((n * (n + 2).size : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        ≤ ((D : ℝ) ^ (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hcast (by positivity)
      _ = (D : ℝ) := by
          rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  have hD_rpow_ub :
      (D : ℝ) ≤ 2 * ((n * (n + 2).size : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hcast : ((D - 1 : ℕ) : ℝ) ^ (d : ℝ) ≤ ((n * (n + 2).size : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast hD_ub.le
    have hsub :
        ((D - 1 : ℕ) : ℝ) ≤ ((n * (n + 2).size : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      calc ((D - 1 : ℕ) : ℝ)
          = (((D - 1 : ℕ) : ℝ) ^ (d : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hd_pos.ne', Real.rpow_one]
        _ ≤ ((n * (n + 2).size : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hcast (by positivity)
    have hD2' : (D : ℝ) ≤ 2 * ((D - 1 : ℕ) : ℝ) := by
      have : D ≤ 2 * (D - 1) := by omega
      exact_mod_cast this
    linarith
  have hdpow_eq : (if d == 2 then D else D * D) = D ^ (d - 1) := by
    have : d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl <;> simp [pow_two]
  have hdpow_le : ((D ^ (d - 1) : ℕ) : ℝ) ≤ 24 * X := by
    have hpow_cast : ((D ^ (d - 1) : ℕ) : ℝ) = (D : ℝ) ^ ((d : ℝ) - 1) := by
      rw [show ((d : ℝ) - 1) = ((d - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub (by omega), Nat.cast_one],
        Real.rpow_natCast, Nat.cast_pow]
    rw [hpow_cast]
    have h2pow : (2 : ℝ) ^ ((d : ℝ) - 1) ≤ 4 := by
      have : d = 2 ∨ d = 3 := by omega
      rcases this with rfl | rfl <;> norm_num
    calc (D : ℝ) ^ ((d : ℝ) - 1)
        ≤ (2 * ((n * (n + 2).size : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ ((d : ℝ) - 1) :=
          Real.rpow_le_rpow (by positivity) hD_rpow_ub hd_sub
      _ = (2 : ℝ) ^ ((d : ℝ) - 1) *
            (((n * (n + 2).size : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ ((d : ℝ) - 1) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (2 : ℝ) ^ ((d : ℝ) - 1) *
            ((n * (n + 2).size : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_eq_div]
      _ ≤ 4 * (6 * X) := mul_le_mul h2pow hM_le (by positivity) (by norm_num)
      _ = 24 * X := by ring
  -- Bound the first term `(q * n / s + 1) * (q * n + 2).size`.
  have hqn_sz : ((q * n + 2).size : ℝ) ≤ (((q + 2).size : ℝ) + 1) * ((n + 2).size : ℝ) := by
    have hle1 : (q * n + 2).size ≤ (q + 2).size + (n + 2).size := by
      refine Nat.size_le.mpr ?_
      rw [pow_add]
      have h1 : q + 2 < 2 ^ (q + 2).size := Nat.lt_size_self _
      have h2 : n + 2 < 2 ^ (n + 2).size := Nat.lt_size_self _
      have h3 : q * n + 2 < (q + 2) * (n + 2) := by nlinarith
      exact h3.trans (Nat.mul_lt_mul'' h1 h2)
    have hle2 : (q + 2).size + (n + 2).size ≤ ((q + 2).size + 1) * (n + 2).size := by
      have : 1 ≤ (n + 2).size := Nat.size_pos.mpr (by omega)
      nlinarith
    exact_mod_cast hle1.trans hle2
  have hs_ge : (D : ℝ) ≤ 3 * ((if 1 ≤ D / 2 then D / 2 else 1 : ℕ) : ℝ) := by
    have : D ≤ 3 * (if 1 ≤ D / 2 then D / 2 else 1) := by split_ifs <;> omega
    exact_mod_cast this
  have hdiv_le : ((q * n / (if 1 ≤ D / 2 then D / 2 else 1) : ℕ) : ℝ) ≤
      3 * (q : ℝ) * (n : ℝ) / (D : ℝ) := by
    have hs_pos : (0 : ℝ) < (if 1 ≤ D / 2 then D / 2 else 1 : ℕ) := by
      have : 1 ≤ (if 1 ≤ D / 2 then D / 2 else 1) := by split_ifs <;> omega
      positivity
    have hD_pos : (0 : ℝ) < D := by positivity
    have h1 : ((q * n / (if 1 ≤ D / 2 then D / 2 else 1) : ℕ) : ℝ) ≤
        ((q * n : ℕ) : ℝ) / ((if 1 ≤ D / 2 then D / 2 else 1 : ℕ) : ℝ) :=
      Nat.cast_div_le
    rw [Nat.cast_mul] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ hs_pos hD_pos]
    have hqn_nn : (0 : ℝ) ≤ (q : ℝ) * (n : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hs_ge hqn_nn]
  have hM_div : ((n * (n + 2).size : ℕ) : ℝ) / (D : ℝ) ≤
      ((n * (n + 2).size : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
    have hM_pos : (0 : ℝ) < ((n * (n + 2).size : ℕ) : ℝ) := by push_cast; positivity
    have hD_pos : (0 : ℝ) < D := by positivity
    calc ((n * (n + 2).size : ℕ) : ℝ) / (D : ℝ)
        ≤ ((n * (n + 2).size : ℕ) : ℝ) /
            ((n * (n + 2).size : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
          div_le_div_of_nonneg_left hM_pos.le (by positivity) hD_rpow_lb
      _ = ((n * (n + 2).size : ℕ) : ℝ) ^ ((1 : ℝ) - (1 : ℝ) / (d : ℝ)) := by
          rw [Real.rpow_sub hM_pos, Real.rpow_one]
      _ = ((n * (n + 2).size : ℕ) : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
          congr 1; field_simp
  have hterm1 :
      (((q * n / (if 1 ≤ D / 2 then D / 2 else 1) + 1) * (q * n + 2).size : ℕ) : ℝ) ≤
        24 * (((q : ℝ) + 1) * (((q + 2).size : ℝ) + 1)) * X := by
    push_cast
    have hA : ((q * n / (if 1 ≤ D / 2 then D / 2 else 1) : ℕ) : ℝ) * ((n + 2).size : ℝ) ≤
        18 * (q : ℝ) * X := by
      calc ((q * n / (if 1 ≤ D / 2 then D / 2 else 1) : ℕ) : ℝ) * ((n + 2).size : ℝ)
          ≤ (3 * (q : ℝ) * (n : ℝ) / (D : ℝ)) * ((n + 2).size : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv_le hsz_pos.le
        _ = 3 * (q : ℝ) * (((n * (n + 2).size : ℕ) : ℝ) / (D : ℝ)) := by
            push_cast; ring
        _ ≤ 3 * (q : ℝ) * (6 * X) :=
            mul_le_mul_of_nonneg_left (hM_div.trans hM_le) (by positivity)
        _ = 18 * (q : ℝ) * X := by ring
    have hB : ((n + 2).size : ℝ) ≤ 6 * X := hsz_le.trans
      (mul_le_mul_of_nonneg_left (log_le_nlog_rpow hd2 hn) (by norm_num))
    have hC1 :
        ((q * n / (if 1 ≤ D / 2 then D / 2 else 1) : ℕ) : ℝ) * ((q * n + 2).size : ℝ) ≤
          18 * (q : ℝ) * (((q + 2).size : ℝ) + 1) * X := by
      calc ((q * n / (if 1 ≤ D / 2 then D / 2 else 1) : ℕ) : ℝ) * ((q * n + 2).size : ℝ)
          ≤ ((q * n / (if 1 ≤ D / 2 then D / 2 else 1) : ℕ) : ℝ) *
              ((((q + 2).size : ℝ) + 1) * ((n + 2).size : ℝ)) :=
            mul_le_mul_of_nonneg_left hqn_sz (by positivity)
        _ = (((q + 2).size : ℝ) + 1) *
              (((q * n / (if 1 ≤ D / 2 then D / 2 else 1) : ℕ) : ℝ) *
                ((n + 2).size : ℝ)) := by
            ring
        _ ≤ (((q + 2).size : ℝ) + 1) * (18 * (q : ℝ) * X) :=
            mul_le_mul_of_nonneg_left hA (by positivity)
        _ = 18 * (q : ℝ) * (((q + 2).size : ℝ) + 1) * X := by ring
    have hC2 : ((q * n + 2).size : ℝ) ≤ 6 * (((q + 2).size : ℝ) + 1) * X := by
      calc ((q * n + 2).size : ℝ) ≤ (((q + 2).size : ℝ) + 1) * ((n + 2).size : ℝ) := hqn_sz
        _ ≤ (((q + 2).size : ℝ) + 1) * (6 * X) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
        _ = 6 * (((q + 2).size : ℝ) + 1) * X := by ring
    have hpos' : (0 : ℝ) ≤ (((q + 2).size : ℝ) + 1) * X := by positivity
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := by positivity
    nlinarith [mul_nonneg hq_nn hpos']
  have hfuel : (diam3FuelExp q d n : ℝ) =
      (((q * n / (if 1 ≤ D / 2 then D / 2 else 1) + 1) * (q * n + 2).size : ℕ) : ℝ) +
      (((q.size + 1) : ℕ) : ℝ) * (1 + ((D ^ (d - 1) : ℕ) : ℝ)) + 4 := by
    unfold diam3FuelExp
    dsimp only
    rw [hdpow_eq]
    push_cast
    ring
  rw [hfuel]
  have hqs_nn : (0 : ℝ) ≤ (q.size : ℝ) + 1 := by positivity
  have hterm2 : (((q.size + 1 : ℕ) : ℝ)) * (1 + ((D ^ (d - 1) : ℕ) : ℝ)) ≤
      25 * ((q.size : ℝ) + 1) * X := by
    push_cast at hdpow_le ⊢
    nlinarith
  nlinarith

/-! ### Part 2: Executable `RawInstance` primitives and polynomial-time certificates -/

/-- Test whether any vertex in `r` has a color list of size at least `3`. -/
@[expose] def rawHasVge3 (q : ℕ) (r : RawInstance) : Bool :=
  (List.range r.1).any fun u => decide (3 ≤ rawListSize q r u)

/-- Boolean scan characterization of `rawHasVge3`. -/
theorem rawHasVge3_eq_any (q : ℕ) (r : RawInstance) :
    rawHasVge3 q r = (List.range r.1).any (fun u => decide (3 ≤ rawListSize q r u)) := rfl

/-- `rawHasVge3` is `false` on empty-vertex raw instances. -/
theorem rawHasVge3_of_fst_zero (q : ℕ) {r : RawInstance} (h : r.1 = 0) :
    rawHasVge3 q r = false := by
  simp [rawHasVge3, h]

/-- Number of neighbors of `v` in `r` whose color list has size at least `2`. -/
@[expose] def rawVge2Deg (q : ℕ) (r : RawInstance) (v : ℕ) : ℕ :=
  (List.range r.1).countP fun w => rawAdj r v w && decide (2 ≤ rawListSize q r w)

/-- Counting characterization of `rawVge2Deg`. -/
theorem rawVge2Deg_eq_countP (q : ℕ) (r : RawInstance) (v : ℕ) :
    rawVge2Deg q r v =
      (List.range r.1).countP (fun w => rawAdj r v w && decide (2 ≤ rawListSize q r w)) := rfl

/-- First vertex `v < r.1` with `|L(v)| ≥ 2` and at least `D` neighbors of list size `≥ 2`. -/
@[expose] def rawHighDegVertex (q : ℕ) (r : RawInstance) (D : ℕ) : Option ℕ :=
  (List.range r.1).find? fun v =>
    decide (2 ≤ rawListSize q r v) && decide (D ≤ rawVge2Deg q r v)

/-- Number of list-size-`≥ 2` neighbors of `v` whose list contains a color non-adjacent to `a`. -/
@[expose] def rawBranchGain {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (v a : ℕ) : ℕ :=
  (List.range r.1).countP fun w =>
    rawAdj r v w && decide (2 ≤ rawListSize q r w) &&
      (List.range q).any fun c => rawHasColor q r w c && !(rawHAdj H a c)

/-- Counting characterization of `rawBranchGain`. -/
theorem rawBranchGain_eq_countP {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (v a : ℕ) :
    rawBranchGain H r v a =
      (List.range r.1).countP (fun w =>
        rawAdj r v w && decide (2 ≤ rawListSize q r w) &&
          (List.range q).any fun c => rawHasColor q r w c && !(rawHAdj H a c)) := rfl

/-- Pick a color `a ∈ L(v)` achieving `2 * rawBranchGain H r v a ≥ D` (default `0`). -/
@[expose] def rawPickBranchColor {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (v D : ℕ) : ℕ :=
  ((List.range q).find? fun a =>
    rawHasColor q r v a && decide (D ≤ 2 * rawBranchGain H r v a)).getD 0

/-- Restrict vertex `v`'s list in `r` to the singleton `{a}` (intersected with `L(v)`). -/
@[expose] def rawFixColor (q : ℕ) (r : RawInstance) (v a : ℕ) : RawInstance :=
  (r.1, r.2.1,
    (List.range r.1).flatMap fun u =>
      (List.range q).map fun c =>
        if u == v then rawHasColor q r u c && (c == a) else rawHasColor q r u c)

/-- Delete color `a` from vertex `v`'s list in `r`. -/
@[expose] def rawDelColor (q : ℕ) (r : RawInstance) (v a : ℕ) : RawInstance :=
  (r.1, r.2.1,
    (List.range r.1).flatMap fun u =>
      (List.range q).map fun c =>
        if u == v then rawHasColor q r u c && (c != a) else rawHasColor q r u c)

/-- Vertices of list size `≥ 2` in the closed `(d - 1)`-ball around `v0` within `V_{≥ 2}`. -/
@[expose] def rawBallVge2 (q d : ℕ) (r : RawInstance) (v0 : ℕ) : List ℕ :=
  (List.range r.1).filter fun u =>
    decide (2 ≤ rawListSize q r u) &&
      if d == 2 then (u == v0) || rawAdj r v0 u
      else
        (u == v0) || rawAdj r v0 u ||
          (List.range r.1).any fun w =>
            decide (2 ≤ rawListSize q r w) && rawAdj r v0 w && rawAdj r w u

/-- Membership characterization of `rawBallVge2`. -/
theorem mem_rawBallVge2_iff (q d : ℕ) (r : RawInstance) (v0 u : ℕ) :
    u ∈ rawBallVge2 q d r v0 ↔
      u < r.1 ∧ 2 ≤ rawListSize q r u ∧
        (if d == 2 then (u == v0) || rawAdj r v0 u
         else (u == v0) || rawAdj r v0 u ||
           (List.range r.1).any fun w =>
             decide (2 ≤ rawListSize q r w) && rawAdj r v0 w && rawAdj r w u) = true := by
  simp [rawBallVge2]

/-- Every vertex in `rawBallVge2 q d r v0` is strictly below `r.1`. -/
theorem lt_of_mem_rawBallVge2 {q d : ℕ} {r : RawInstance} {v0 u : ℕ}
    (hu : u ∈ rawBallVge2 q d r v0) : u < r.1 :=
  ((mem_rawBallVge2_iff q d r v0 u).mp hu).1

/-- Fix each vertex in `xs` to the corresponding base-`q` digit of `idx` (intersected with `L`). -/
@[expose] def rawFixBall (q : ℕ) (r : RawInstance) (xs : List ℕ) (idx : ℕ) : RawInstance :=
  (r.1, r.2.1,
    (List.range r.1).flatMap fun u =>
      (List.range q).map fun c =>
        let pos := xs.idxOf u
        if pos < xs.length then
          rawHasColor q r u c && (c == min q ((idx / q ^ pos) % q))
        else rawHasColor q r u c)

theorem computableInPolyTime_rawHasVge3 (q : ℕ) :
    ComputableInPolyTime (rawHasVge3 q) encRaw encBool := by
  unfold rawHasVge3
  refine ComputableInPolyTime.anyWithInput (encA := encUnary) (by fun_prop) ?_
  exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
    (computableInPolyTime_rawListSize' q (ComputableInPolyTime.fst encRaw encUnary)
      (ComputableInPolyTime.snd encRaw encUnary))

theorem computableInPolyTime_rawVge2Deg (q : ℕ) :
    ComputableInPolyTime (fun p : RawInstance × ℕ => rawVge2Deg q p.1 p.2)
      (encPair encRaw encUnary) encUnary := by
  unfold rawVge2Deg
  refine ComputableInPolyTime.countPWithInput (encA := encUnary) (by fun_prop) ?_
  let e3 := encPair (encPair encRaw encUnary) encUnary
  have hr : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.1.1) e3 encRaw :=
    (ComputableInPolyTime.fst encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  have hv : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.1.2) e3 encUnary :=
    (ComputableInPolyTime.snd encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  have hw : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.2) e3 encUnary :=
    ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary
  exact ComputableInPolyTime.bool_and.comp
    ((computableInPolyTime_rawAdj' hr hv hw).prod
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2)
        (computableInPolyTime_rawListSize' q hr hw)))

theorem computableInPolyTime_rawHighDegVertex (q : ℕ) :
    ComputableInPolyTime (fun p : RawInstance × ℕ => rawHighDegVertex q p.1 p.2)
      (encPair encRaw encUnary) (encOption encUnary) := by
  unfold rawHighDegVertex
  refine ComputableInPolyTime.findWithInput (encA := encUnary) (by fun_prop) ?_
  let e3 := encPair (encPair encRaw encUnary) encUnary
  have hr : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.1.1) e3 encRaw :=
    (ComputableInPolyTime.fst encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  have hD : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.1.2) e3 encUnary :=
    (ComputableInPolyTime.snd encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  have hv : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.2) e3 encUnary :=
    ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2)
      (computableInPolyTime_rawListSize' q hr hv)).prod
      (ComputableInPolyTime.unary_le' hD
        ((computableInPolyTime_rawVge2Deg q).comp (hr.prod hv))))

theorem computableInPolyTime_rawBranchGain {q : ℕ} (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => rawBranchGain H p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) encUnary := by
  unfold rawBranchGain
  let e3 := encPair (encPair encRaw encUnary) encUnary
  let e4 := encPair e3 encUnary
  have hr3 : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.1.1) e3 encRaw :=
    (ComputableInPolyTime.fst encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  refine ComputableInPolyTime.countPWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hr3)) ?_
  have hr4 :
      ComputableInPolyTime (fun x : ((RawInstance × ℕ) × ℕ) × ℕ => x.1.1.1) e4 encRaw :=
    hr3.comp (ComputableInPolyTime.fst e3 encUnary)
  have hv4 :
      ComputableInPolyTime (fun x : ((RawInstance × ℕ) × ℕ) × ℕ => x.1.1.2) e4 encUnary :=
    ((ComputableInPolyTime.snd encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)).comp
      (ComputableInPolyTime.fst e3 encUnary)
  have ha4 :
      ComputableInPolyTime (fun x : ((RawInstance × ℕ) × ℕ) × ℕ => x.1.2) e4 encUnary :=
    (ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary).comp
      (ComputableInPolyTime.fst e3 encUnary)
  have hw4 :
      ComputableInPolyTime (fun x : ((RawInstance × ℕ) × ℕ) × ℕ => x.2) e4 encUnary :=
    ComputableInPolyTime.snd e3 encUnary
  have hany : ComputableInPolyTime
      (fun x : ((RawInstance × ℕ) × ℕ) × ℕ =>
        (List.range q).any fun c => rawHasColor q x.1.1.1 x.2 c && !(rawHAdj H x.1.2 c))
      e4 encBool :=
    ComputableInPolyTime.anyConst (List.range q) fun c _ =>
      ComputableInPolyTime.bool_and.comp
        ((computableInPolyTime_rawHasColor' q hr4 hw4 (ComputableInPolyTime.const c)).prod
          (ComputableInPolyTime.bool_not.comp
            (computableInPolyTime_rawHAdj' H ha4 (ComputableInPolyTime.const c))))
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((computableInPolyTime_rawAdj' hr4 hv4 hw4).prod
        (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2)
          (computableInPolyTime_rawListSize' q hr4 hw4)))).prod hany)

theorem computableInPolyTime_rawPickBranchColor {q : ℕ} (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] :
    ComputableInPolyTime
      (fun p : (RawInstance × ℕ) × ℕ => rawPickBranchColor H p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) encUnary := by
  unfold rawPickBranchColor
  let e3 := encPair (encPair encRaw encUnary) encUnary
  let e4 := encPair e3 encUnary
  have hfind : ComputableInPolyTime
      (fun p : (RawInstance × ℕ) × ℕ =>
        (List.range q).find? fun a =>
          rawHasColor q p.1.1 p.1.2 a && decide (p.2 ≤ 2 * rawBranchGain H p.1.1 p.1.2 a))
      e3 (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput (encA := encUnary)
      (ComputableInPolyTime.const (List.range q)) ?_
    have hr4 :
        ComputableInPolyTime (fun x : ((RawInstance × ℕ) × ℕ) × ℕ => x.1.1.1) e4 encRaw :=
      ((ComputableInPolyTime.fst encRaw encUnary).comp
        (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)).comp
        (ComputableInPolyTime.fst e3 encUnary)
    have hv4 :
        ComputableInPolyTime (fun x : ((RawInstance × ℕ) × ℕ) × ℕ => x.1.1.2)
          e4 encUnary :=
      ((ComputableInPolyTime.snd encRaw encUnary).comp
        (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)).comp
        (ComputableInPolyTime.fst e3 encUnary)
    have hD4 :
        ComputableInPolyTime (fun x : ((RawInstance × ℕ) × ℕ) × ℕ => x.1.2) e4 encUnary :=
      (ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary).comp
        (ComputableInPolyTime.fst e3 encUnary)
    have ha4 :
        ComputableInPolyTime (fun x : ((RawInstance × ℕ) × ℕ) × ℕ => x.2) e4 encUnary :=
      ComputableInPolyTime.snd e3 encUnary
    exact ComputableInPolyTime.bool_and.comp
      ((computableInPolyTime_rawHasColor' q hr4 hv4 ha4).prod
        (ComputableInPolyTime.unary_le' hD4
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
            ((computableInPolyTime_rawBranchGain H).comp ((hr4.prod hv4).prod ha4)))))
  exact ComputableInPolyTime.optionGetDWithInput hfind (ComputableInPolyTime.const 0)

private lemma computableInPolyTime_rawListMap {α : Type} {enc : α ↪ List Bool} (q : ℕ)
    {r : α → RawInstance} (hr : ComputableInPolyTime r enc encRaw)
    {f : α → ℕ → ℕ → Bool}
    (hf : ComputableInPolyTime (fun x : (α × ℕ) × ℕ => f x.1.1 x.1.2 x.2)
      (encPair (encPair enc encUnary) encUnary) encBool) :
    ComputableInPolyTime
      (fun p : α =>
        ((r p).1, (r p).2.1,
          (List.range (r p).1).flatMap fun u => (List.range q).map fun c => f p u c))
      enc encRaw := by
  have hbits : ComputableInPolyTime
      (fun p : α =>
        (List.range (r p).1).flatMap fun u => (List.range q).map fun c => f p u c)
      enc encBits := by
    refine ComputableInPolyTime.flatMapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hr)) ?_
    exact ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.const (List.range q)) hf
  exact ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hr).prod
    (((ComputableInPolyTime.fst encBits encBits).comp
      ((ComputableInPolyTime.snd encUnary (encPair encBits encBits)).comp hr)).prod hbits)

theorem computableInPolyTime_rawFixColor (q : ℕ) :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => rawFixColor q p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) encRaw := by
  unfold rawFixColor
  let e3 := encPair (encPair encRaw encUnary) encUnary
  let e4 := encPair e3 encUnary
  let e5 := encPair e4 encUnary
  have hr3 : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.1.1) e3 encRaw :=
    (ComputableInPolyTime.fst encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  refine computableInPolyTime_rawListMap q hr3 ?_
  have hr5 : ComputableInPolyTime
      (fun x : (((RawInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1) e5 encRaw :=
    hr3.comp ((ComputableInPolyTime.fst e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary))
  have hv5 : ComputableInPolyTime
      (fun x : (((RawInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2) e5 encUnary :=
    ((ComputableInPolyTime.snd encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)).comp
      ((ComputableInPolyTime.fst e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary))
  have ha5 : ComputableInPolyTime
      (fun x : (((RawInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2) e5 encUnary :=
    (ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary).comp
      ((ComputableInPolyTime.fst e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary))
  have hu5 : ComputableInPolyTime
      (fun x : (((RawInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.2) e5 encUnary :=
    (ComputableInPolyTime.snd e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary)
  have hc5 : ComputableInPolyTime
      (fun x : (((RawInstance × ℕ) × ℕ) × ℕ) × ℕ => x.2) e5 encUnary :=
    ComputableInPolyTime.snd e4 encUnary
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_beq hu5 hv5)
    (ComputableInPolyTime.bool_and.comp
      ((computableInPolyTime_rawHasColor' q hr5 hu5 hc5).prod
        (ComputableInPolyTime.unary_beq hc5 ha5)))
    (computableInPolyTime_rawHasColor' q hr5 hu5 hc5)

theorem computableInPolyTime_rawDelColor (q : ℕ) :
    ComputableInPolyTime (fun p : (RawInstance × ℕ) × ℕ => rawDelColor q p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encUnary) encRaw := by
  unfold rawDelColor
  let e3 := encPair (encPair encRaw encUnary) encUnary
  let e4 := encPair e3 encUnary
  let e5 := encPair e4 encUnary
  have hr3 : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.1.1) e3 encRaw :=
    (ComputableInPolyTime.fst encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  refine computableInPolyTime_rawListMap q hr3 ?_
  have hr5 : ComputableInPolyTime
      (fun x : (((RawInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1) e5 encRaw :=
    hr3.comp ((ComputableInPolyTime.fst e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary))
  have hv5 : ComputableInPolyTime
      (fun x : (((RawInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2) e5 encUnary :=
    ((ComputableInPolyTime.snd encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)).comp
      ((ComputableInPolyTime.fst e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary))
  have ha5 : ComputableInPolyTime
      (fun x : (((RawInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2) e5 encUnary :=
    (ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary).comp
      ((ComputableInPolyTime.fst e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary))
  have hu5 : ComputableInPolyTime
      (fun x : (((RawInstance × ℕ) × ℕ) × ℕ) × ℕ => x.1.2) e5 encUnary :=
    (ComputableInPolyTime.snd e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary)
  have hc5 : ComputableInPolyTime
      (fun x : (((RawInstance × ℕ) × ℕ) × ℕ) × ℕ => x.2) e5 encUnary :=
    ComputableInPolyTime.snd e4 encUnary
  exact ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_beq hu5 hv5)
    (ComputableInPolyTime.bool_and.comp
      ((computableInPolyTime_rawHasColor' q hr5 hu5 hc5).prod
        (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.unary_beq hc5 ha5))))
    (computableInPolyTime_rawHasColor' q hr5 hu5 hc5)

theorem computableInPolyTime_rawBallVge2 (q d : ℕ) :
    ComputableInPolyTime (fun p : RawInstance × ℕ => rawBallVge2 q d p.1 p.2)
      (encPair encRaw encUnary) (encList encUnary) := by
  unfold rawBallVge2
  refine ComputableInPolyTime.filterWithInput (encA := encUnary) (by fun_prop) ?_
  let e3 := encPair (encPair encRaw encUnary) encUnary
  let e4 := encPair e3 encUnary
  have hr3 : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.1.1) e3 encRaw :=
    (ComputableInPolyTime.fst encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  have hv3 : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.1.2) e3 encUnary :=
    (ComputableInPolyTime.snd encRaw encUnary).comp
      (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)
  have hu3 : ComputableInPolyTime (fun x : (RawInstance × ℕ) × ℕ => x.2) e3 encUnary :=
    ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary
  have hge2 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2)
    (computableInPolyTime_rawListSize' q hr3 hu3)
  have hd1 := ComputableInPolyTime.bool_or.comp
    ((ComputableInPolyTime.unary_beq hu3 hv3).prod (computableInPolyTime_rawAdj' hr3 hv3 hu3))
  by_cases h2 : (d == 2) = true
  · simp only [h2, ite_true]
    exact ComputableInPolyTime.bool_and.comp (hge2.prod hd1)
  · simp only [h2]
    have hd2 : ComputableInPolyTime
        (fun x : (RawInstance × ℕ) × ℕ =>
          (List.range x.1.1.1).any fun w =>
            decide (2 ≤ rawListSize q x.1.1 w) && rawAdj x.1.1 x.1.2 w && rawAdj x.1.1 w x.2)
        e3 encBool := by
      refine ComputableInPolyTime.anyWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.fst encUnary (encPair encBits encBits)).comp hr3)) ?_
      have hr4 := hr3.comp (ComputableInPolyTime.fst e3 encUnary)
      have hv4 := hv3.comp (ComputableInPolyTime.fst e3 encUnary)
      have hu4 := hu3.comp (ComputableInPolyTime.fst e3 encUnary)
      have hw4 := ComputableInPolyTime.snd e3 encUnary
      exact ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2)
            (computableInPolyTime_rawListSize' q hr4 hw4)).prod
            (computableInPolyTime_rawAdj' hr4 hv4 hw4))).prod
          (computableInPolyTime_rawAdj' hr4 hw4 hu4))
    exact ComputableInPolyTime.bool_and.comp
      (hge2.prod (ComputableInPolyTime.bool_or.comp (hd1.prod hd2)))

theorem computableInPolyTime_rawFixBall (q : ℕ) :
    ComputableInPolyTime
      (fun p : (RawInstance × List ℕ) × ℕ => rawFixBall q p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw (encList encUnary)) encNat) encRaw := by
  unfold rawFixBall
  let e3 := encPair (encPair encRaw (encList encUnary)) encNat
  let e4 := encPair e3 encUnary
  let e5 := encPair e4 encUnary
  have hr3 : ComputableInPolyTime (fun x : (RawInstance × List ℕ) × ℕ => x.1.1) e3 encRaw :=
    (ComputableInPolyTime.fst encRaw (encList encUnary)).comp
      (ComputableInPolyTime.fst (encPair encRaw (encList encUnary)) encNat)
  refine computableInPolyTime_rawListMap q hr3 ?_
  have hr5 : ComputableInPolyTime
      (fun x : (((RawInstance × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.1) e5 encRaw :=
    hr3.comp ((ComputableInPolyTime.fst e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary))
  have hxs5 : ComputableInPolyTime
      (fun x : (((RawInstance × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2)
      e5 (encList encUnary) :=
    ((ComputableInPolyTime.snd encRaw (encList encUnary)).comp
      (ComputableInPolyTime.fst (encPair encRaw (encList encUnary)) encNat)).comp
      ((ComputableInPolyTime.fst e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary))
  have hidx5 : ComputableInPolyTime
      (fun x : (((RawInstance × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.2) e5 encNat :=
    (ComputableInPolyTime.snd (encPair encRaw (encList encUnary)) encNat).comp
      ((ComputableInPolyTime.fst e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary))
  have hu5 : ComputableInPolyTime
      (fun x : (((RawInstance × List ℕ) × ℕ) × ℕ) × ℕ => x.1.2) e5 encUnary :=
    (ComputableInPolyTime.snd e3 encUnary).comp (ComputableInPolyTime.fst e4 encUnary)
  have hc5 : ComputableInPolyTime
      (fun x : (((RawInstance × List ℕ) × ℕ) × ℕ) × ℕ => x.2) e5 encUnary :=
    ComputableInPolyTime.snd e4 encUnary
  have hpos : ComputableInPolyTime
      (fun x : (((RawInstance × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2.idxOf x.1.2)
      e5 encUnary :=
    ComputableInPolyTime.idxOfWithInput hxs5 hu5
  have hlen : ComputableInPolyTime
      (fun x : (((RawInstance × List ℕ) × ℕ) × ℕ) × ℕ => x.1.1.1.2.length)
      e5 encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hxs5
  have hdig : ComputableInPolyTime
      (fun x : (((RawInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
        min q ((x.1.1.2 / q ^ (x.1.1.1.2.idxOf x.1.2)) % q)) e5 encUnary :=
    ComputableInPolyTime.binary_min_unary' (ComputableInPolyTime.const q)
      (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.binary_div' hidx5
          (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const q) hpos))
        (ComputableInPolyTime.const q))
  convert ComputableInPolyTime.ite'
    (ComputableInPolyTime.unary_lt' hpos hlen)
    (ComputableInPolyTime.bool_and.comp
      ((computableInPolyTime_rawHasColor' q hr5 hu5 hc5).prod
        (ComputableInPolyTime.unary_beq hc5 hdig)))
    (computableInPolyTime_rawHasColor' q hr5 hu5 hc5) using 1
  funext x
  simp

/-! ### Part 3: Explicit-stack recursion scheme and correctness / size induction -/

/-- Next-child transition for the Section 3 branching/exhaustive-ball recursion scheme. -/
@[expose] def diam3Next {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] (d : ℕ)
    (x : RawInstance × ℕ) (a : Bool × ℕ) : Option (RawInstance × ℕ) :=
  (rawHighDegVertex q x.1 x.2).elim
    (let v0 := ((List.range x.1.1).find? fun u => decide (3 ≤ rawListSize q x.1 u)).getD 0
     let xs := rawBallVge2 q d x.1 v0
     if a.2 < q ^ xs.length then some (rawReduceR1 H (rawFixBall q x.1 xs a.2), x.2) else none)
    (fun v =>
      let c := rawPickBranchColor H x.1 v x.2
      if a.2 == 0 then some (rawReduceR1 H (rawFixColor q x.1 v c), x.2)
      else if a.2 == 1 then some (rawReduceR1 H (rawDelColor q x.1 v c), x.2)
      else none)

/-- Transition formula for `diam3Next` when a high-degree vertex `v` is present (Case A). -/
theorem diam3Next_of_highDeg_some {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] (d : ℕ)
    {r : RawInstance} {D v : ℕ} (hhd : rawHighDegVertex q r D = some v) (a : Bool × ℕ) :
    diam3Next H d (r, D) a =
      let c := rawPickBranchColor H r v D
      if a.2 == 0 then some (rawReduceR1 H (rawFixColor q r v c), D)
      else if a.2 == 1 then some (rawReduceR1 H (rawDelColor q r v c), D)
      else none := by
  simp [diam3Next, hhd]

/-- Transition formula for `diam3Next` when no high-degree vertex exists (Case B). -/
theorem diam3Next_of_highDeg_none {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] (d : ℕ)
    {r : RawInstance} {D : ℕ} (hhd : rawHighDegVertex q r D = none) (a : Bool × ℕ) :
    diam3Next H d (r, D) a =
      let v0 := ((List.range r.1).find? fun u => decide (3 ≤ rawListSize q r u)).getD 0
      let xs := rawBallVge2 q d r v0
      if a.2 < q ^ xs.length then some (rawReduceR1 H (rawFixBall q r xs a.2), D)
      else none := by
  simp [diam3Next, hhd]

/-- Explicit-stack recursion scheme implementing the Section 3 algorithm for diameter `≤ d`. -/
@[expose] def diam3Scheme {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] (d : ℕ) :
    Scheme (RawInstance × ℕ) (Bool × ℕ) Bool where
  isLeaf x := rawHasEmptyList q x.1 || !(rawHasVge3 q x.1)
  leaf x := !(rawHasEmptyList q x.1) && rawEdwardsSolveH H x.1
  start _ := (false, 0)
  next := diam3Next H d
  absorb _ a y := (a.1 || y, a.2 + 1)
  finish _ a := a.1

/-- `isLeaf` field projection of `diam3Scheme`. -/
theorem diam3Scheme_isLeaf {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] (d : ℕ)
    (x : RawInstance × ℕ) :
    (diam3Scheme H d).isLeaf x = (rawHasEmptyList q x.1 || !(rawHasVge3 q x.1)) := rfl

/-- `leaf` field projection of `diam3Scheme`. -/
theorem diam3Scheme_leaf {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] (d : ℕ)
    (x : RawInstance × ℕ) :
    (diam3Scheme H d).leaf x = (!(rawHasEmptyList q x.1) && rawEdwardsSolveH H x.1) := rfl

/-- `start` field projection of `diam3Scheme`. -/
theorem diam3Scheme_start {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] (d : ℕ)
    (x : RawInstance × ℕ) :
    (diam3Scheme H d).start x = (false, 0) := rfl

/-- `next` field projection of `diam3Scheme`. -/
theorem diam3Scheme_next {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] (d : ℕ)
    (x : RawInstance × ℕ) (a : Bool × ℕ) :
    (diam3Scheme H d).next x a = diam3Next H d x a := rfl

/-- `absorb` field projection of `diam3Scheme`. -/
theorem diam3Scheme_absorb {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] (d : ℕ)
    (x : RawInstance × ℕ) (a : Bool × ℕ) (y : Bool) :
    (diam3Scheme H d).absorb x a y = (a.1 || y, a.2 + 1) := rfl

/-- `finish` field projection of `diam3Scheme`. -/
theorem diam3Scheme_finish {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] (d : ℕ)
    (x : RawInstance × ℕ) (a : Bool × ℕ) :
    (diam3Scheme H d).finish x a = a.1 := rfl

/-- Polynomial-time computability of the leaf evaluator `(diam3Scheme H d).leaf`. -/
theorem diam3Scheme_leaf_polyTime {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj] (d : ℕ) :
    ComputableInPolyTime (diam3Scheme H d).leaf (encPair encRaw encUnary) encBool := by
  unfold diam3Scheme
  have hr := ComputableInPolyTime.fst encRaw encUnary
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_not.comp ((computableInPolyTime_rawHasEmptyList q).comp hr)).prod
      ((computableInPolyTime_rawEdwardsSolveH H).comp hr))

theorem diam3Scheme_polyTime {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (d : ℕ) :
    (diam3Scheme H d).PolyTime (encPair encRaw encUnary) (encPair encBool encNat) encBool := by
  let encX := encPair encRaw encUnary
  let encA := encPair encBool encNat
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- isLeaf
    have hr := ComputableInPolyTime.fst encRaw encUnary
    exact ComputableInPolyTime.bool_or.comp
      (((computableInPolyTime_rawHasEmptyList q).comp hr).prod
        (ComputableInPolyTime.bool_not.comp ((computableInPolyTime_rawHasVge3 q).comp hr)))
  · -- start
    exact ComputableInPolyTime.const (false, 0)
  · -- next
    unfold diam3Scheme diam3Next
    let eXA := encPair encX encA
    have hx :
        ComputableInPolyTime (fun p : (RawInstance × ℕ) × (Bool × ℕ) => p.1) eXA encX :=
      ComputableInPolyTime.fst encX encA
    have hr :
        ComputableInPolyTime (fun p : (RawInstance × ℕ) × (Bool × ℕ) => p.1.1) eXA encRaw :=
      (ComputableInPolyTime.fst encRaw encUnary).comp hx
    have hD : ComputableInPolyTime (fun p : (RawInstance × ℕ) × (Bool × ℕ) => p.1.2)
        eXA encUnary := (ComputableInPolyTime.snd encRaw encUnary).comp hx
    have hidx : ComputableInPolyTime (fun p : (RawInstance × ℕ) × (Bool × ℕ) => p.2.2)
        eXA encNat :=
      (ComputableInPolyTime.snd encBool encNat).comp (ComputableInPolyTime.snd encX encA)
    have hhd : ComputableInPolyTime
        (fun p : (RawInstance × ℕ) × (Bool × ℕ) => rawHighDegVertex q p.1.1 p.1.2)
        eXA (encOption encUnary) :=
      (computableInPolyTime_rawHighDegVertex q).comp hx
    have hfall : ComputableInPolyTime
        (fun p : (RawInstance × ℕ) × (Bool × ℕ) =>
          let v0 :=
            ((List.range p.1.1.1).find? fun u => decide (3 ≤ rawListSize q p.1.1 u)).getD 0
          let xs := rawBallVge2 q d p.1.1 v0
          if p.2.2 < q ^ xs.length then
            some (rawReduceR1 H (rawFixBall q p.1.1 xs p.2.2), p.1.2)
          else none) eXA (encOption encX) := by
      have hv0_r : ComputableInPolyTime
          (fun r : RawInstance =>
            ((List.range r.1).find? fun u => decide (3 ≤ rawListSize q r u)).getD 0)
          encRaw encUnary := by
        refine ComputableInPolyTime.optionGetDWithInput
          (ComputableInPolyTime.findWithInput (encA := encUnary)
            (ComputableInPolyTime.range.comp
              (ComputableInPolyTime.fst encUnary (encPair encBits encBits))) ?_)
          (ComputableInPolyTime.const 0)
        exact ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 3)
          (computableInPolyTime_rawListSize' q (ComputableInPolyTime.fst encRaw encUnary)
            (ComputableInPolyTime.snd encRaw encUnary))
      have hv0 := hv0_r.comp hr
      have hxs : ComputableInPolyTime
          (fun p : (RawInstance × ℕ) × (Bool × ℕ) =>
            rawBallVge2 q d p.1.1
              (((List.range p.1.1.1).find? fun u => decide (3 ≤ rawListSize q p.1.1 u)).getD 0))
          eXA (encList encUnary) :=
        (computableInPolyTime_rawBallVge2 q d).comp (hr.prod hv0)
      have hcond := ComputableInPolyTime.binary_lt' hidx
        (ComputableInPolyTime.binary_pow' (ComputableInPolyTime.const q)
          ((ComputableInPolyTime.length_list encUnary).comp hxs))
      have hchild : ComputableInPolyTime
          (fun p : (RawInstance × ℕ) × (Bool × ℕ) =>
            some (rawReduceR1 H (rawFixBall q p.1.1
              (rawBallVge2 q d p.1.1
                (((List.range p.1.1.1).find? fun u =>
                  decide (3 ≤ rawListSize q p.1.1 u)).getD 0)) p.2.2), p.1.2))
          eXA (encOption encX) :=
        (ComputableInPolyTime.optionSome encX).comp
          (((computableInPolyTime_rawReduceR1 H).comp
            ((computableInPolyTime_rawFixBall q).comp ((hr.prod hxs).prod hidx))).prod hD)
      convert ComputableInPolyTime.ite' hcond hchild (ComputableInPolyTime.const none) using 1
      funext p
      simp
    have hbody : ComputableInPolyTime
        (fun p : ((RawInstance × ℕ) × (Bool × ℕ)) × ℕ =>
          let c := rawPickBranchColor H p.1.1.1 p.2 p.1.1.2
          if p.1.2.2 == 0 then some (rawReduceR1 H (rawFixColor q p.1.1.1 p.2 c), p.1.1.2)
          else if p.1.2.2 == 1 then some (rawReduceR1 H (rawDelColor q p.1.1.1 p.2 c), p.1.1.2)
          else none) (encPair eXA encUnary) (encOption encX) := by
      have hp1 := ComputableInPolyTime.fst eXA encUnary
      have hr' := hr.comp hp1
      have hD' := hD.comp hp1
      have hidx' := hidx.comp hp1
      have hv' := ComputableInPolyTime.snd eXA encUnary
      have hc := (computableInPolyTime_rawPickBranchColor H).comp ((hr'.prod hv').prod hD')
      have hch0 := (ComputableInPolyTime.optionSome encX).comp
        (((computableInPolyTime_rawReduceR1 H).comp
          ((computableInPolyTime_rawFixColor q).comp ((hr'.prod hv').prod hc))).prod hD')
      have hch1 := (ComputableInPolyTime.optionSome encX).comp
        (((computableInPolyTime_rawReduceR1 H).comp
          ((computableInPolyTime_rawDelColor q).comp ((hr'.prod hv').prod hc))).prod hD')
      have hbeq0 : ComputableInPolyTime
          (fun p : ((RawInstance × ℕ) × (Bool × ℕ)) × ℕ => p.1.2.2 == 0)
          (encPair eXA encUnary) encBool := by
        convert ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.binary_pos.comp hidx') using 1
        funext p
        rcases h : p.1.2.2 with _ | n <;> simp [h]
      have hbeq1 : ComputableInPolyTime
          (fun p : ((RawInstance × ℕ) × (Bool × ℕ)) × ℕ => p.1.2.2 == 1)
          (encPair eXA encUnary) encBool := by
        convert ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) hidx').prod
            (ComputableInPolyTime.binary_le' hidx' (ComputableInPolyTime.const 1))) using 1
        funext p
        rcases h : p.1.2.2 with _ | _ | n <;> simp [h]
      exact ComputableInPolyTime.ite' hbeq0 hch0
        (ComputableInPolyTime.ite' hbeq1 hch1 (ComputableInPolyTime.const none))
    exact ComputableInPolyTime.optionElimWithInput hhd hfall hbody
  · -- absorb
    have hp1 := ComputableInPolyTime.fst (encPair encX encA) encBool
    have ha := (ComputableInPolyTime.snd encX encA).comp hp1
    have hy := ComputableInPolyTime.snd (encPair encX encA) encBool
    exact (ComputableInPolyTime.bool_or.comp
      (((ComputableInPolyTime.fst encBool encNat).comp ha).prod hy)).prod
      (ComputableInPolyTime.binary_add'
        ((ComputableInPolyTime.snd encBool encNat).comp ha) (ComputableInPolyTime.const 1))
  · -- finish
    exact (ComputableInPolyTime.fst encBool encNat).comp (ComputableInPolyTime.snd encX encA)

/-! #### Measure `μ`, Case A drop, Case B domination, and inductive `Eval` -/

/-- Measure `μ(r) = ∑_{u ∈ V_{≥2}} |L(u)|` on a `RawInstance`. -/
@[expose] def rawMeasure (q : ℕ) (r : RawInstance) : ℕ :=
  ∑ u : Fin r.1, if 2 ≤ rawListSize q r u.val then rawListSize q r u.val else 0

theorem rawMeasure_le (q : ℕ) (r : RawInstance) : rawMeasure q r ≤ q * r.1 := by
  unfold rawMeasure
  calc ∑ u : Fin r.1, (if 2 ≤ rawListSize q r u.val then rawListSize q r u.val else 0)
      ≤ ∑ _u : Fin r.1, q := by
        refine Finset.sum_le_sum fun u _ => ?_
        split_ifs
        · exact (List.countP_le_length).trans (by simp)
        · exact Nat.zero_le q
    _ = q * r.1 := by simp [mul_comm]

theorem rawFixColor_valid {q : ℕ} (r : RawInstance) (hr : RawValid q r) (v a : ℕ) :
    RawValid q (rawFixColor q r v a) :=
  ⟨hr.adj_len, flatMap_range_map_range_length _ _ _, hr.adj_symm, hr.adj_irrefl⟩

theorem rawDelColor_valid {q : ℕ} (r : RawInstance) (hr : RawValid q r) (v a : ℕ) :
    RawValid q (rawDelColor q r v a) :=
  ⟨hr.adj_len, flatMap_range_map_range_length _ _ _, hr.adj_symm, hr.adj_irrefl⟩

theorem rawFixBall_valid {q : ℕ} (r : RawInstance) (hr : RawValid q r)
    (xs : List ℕ) (idx : ℕ) : RawValid q (rawFixBall q r xs idx) :=
  ⟨hr.adj_len, flatMap_range_map_range_length _ _ _, hr.adj_symm, hr.adj_irrefl⟩

theorem rawFixColor_getD {q : ℕ} (r : RawInstance) (v a : ℕ) {u c : ℕ}
    (hu : u < r.1) (hc : c < q) :
    rawHasColor q (rawFixColor q r v a) u c =
      (if u == v then rawHasColor q r u c && (c == a) else rawHasColor q r u c) :=
  flatMap_range_map_range_getD r.1 q _ hu hc

theorem rawDelColor_getD {q : ℕ} (r : RawInstance) (v a : ℕ) {u c : ℕ}
    (hu : u < r.1) (hc : c < q) :
    rawHasColor q (rawDelColor q r v a) u c =
      (if u == v then rawHasColor q r u c && (c != a) else rawHasColor q r u c) :=
  flatMap_range_map_range_getD r.1 q _ hu hc

theorem rawFixBall_getD {q : ℕ} (r : RawInstance) (xs : List ℕ) (idx : ℕ)
    {u c : ℕ} (hu : u < r.1) (hc : c < q) :
    rawHasColor q (rawFixBall q r xs idx) u c =
      (if xs.idxOf u < xs.length then
        rawHasColor q r u c && (c == min q ((idx / q ^ (xs.idxOf u)) % q))
      else rawHasColor q r u c) :=
  flatMap_range_map_range_getD r.1 q _ hu hc

/-- Encoding length upper bound for any valid `RawInstance`. -/
theorem length_encRaw_le {q : ℕ} (r : RawInstance) (hr : RawValid q r) :
    (encRaw r).length ≤ 6 * r.1 * r.1 + 6 * q * r.1 + 10 := by
  have h1 : (encUnary r.1).length = r.1 := by simp [encUnary_apply]
  have h2 : (encBits r.2.1).length = r.1 * r.1 := by simp [encBits_apply, hr.adj_len]
  have h3 : (encBits r.2.2).length = r.1 * q := by simp [encBits_apply, hr.list_len]
  have hp1 := length_encPair (enc₁ := encUnary) (enc₂ := encPair encBits encBits) (r.1, r.2)
  have hp2 := length_encPair (enc₁ := encBits) (enc₂ := encBits) r.2
  change (encPair encUnary (encPair encBits encBits) r).length ≤ _
  have hr_eq : r = (r.1, r.2) := rfl
  rw [hr_eq, hp1, hp2, h1, h2, h3]
  nlinarith

/-- Key `(P1)` + `HasDistinctNeighborhoods` lemma: in Case A, `rawPickBranchColor` picks a color
`a ∈ L(v)` whose gain is at least `D / 2`. -/
theorem rawPickBranchColor_spec {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (hP1 : H.HasPropertyP1) (hDN : H.HasDistinctNeighborhoods)
    (r : RawInstance) (hr : RawValid q r) {v : Fin r.1} {D : ℕ}
    (hv2 : 2 ≤ rawListSize q r v.val) (hdeg : D ≤ rawVge2Deg q r v.val) :
    rawPickBranchColor H r v.val D < q ∧
      rawHasColor q r v.val (rawPickBranchColor H r v.val D) = true ∧
      D ≤ 2 * rawBranchGain H r v.val (rawPickBranchColor H r v.val D) := by
  classical
  have hcardv : 2 ≤ ((rawToFinListGraph r hr).listFinset v).card := by
    rw [← rawListSize_eq_card r hr v]; exact hv2
  obtain ⟨a1, ha1, a2, ha2, hne⟩ :=
    Finset.one_lt_card.mp (show 1 < ((rawToFinListGraph r hr).listFinset v).card by omega)
  let N (a : Fin q) : Finset (Fin q) := Finset.univ.filter (fun c => H.Adj a c)
  have hN_card : ∀ a : Fin q, (N a).card ≤ 2 := fun a => by
    have h1 := LoopGraph.hasPropertyP1_iff.mp hP1 a
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_subtype] at h1
    exact_mod_cast h1
  -- Any `w` with `|L(w)| ≥ 2` must have a color non-adjacent to `a1` or non-adjacent to `a2`.
  have hcover : ∀ w : Fin r.1, 2 ≤ rawListSize q r w.val →
      ((List.range q).any fun c => rawHasColor q r w.val c && !(rawHAdj H a1.val c)) = true ∨
      ((List.range q).any fun c => rawHasColor q r w.val c && !(rawHAdj H a2.val c)) = true := by
    intro w hw2
    by_contra hboth
    push Not at hboth
    have hsub1 : (rawToFinListGraph r hr).listFinset w ⊆ N a1 := by
      intro c hc
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcm : rawHasColor q r w.val c.val = true := (FinListGraph.mem_listFinset _ _ _).mp hc
      have hfa : ∀ x ∈ List.range q,
          ¬ (rawHasColor q r w.val x && !(rawHAdj H a1.val x)) = true := by
        have : ((List.range q).any fun x =>
            rawHasColor q r w.val x && !(rawHAdj H a1.val x)) = false := by
          cases h : (List.range q).any _ <;> simp_all
        exact List.any_eq_false.mp this
      have hc0 := Bool.eq_false_iff.mpr (hfa c.val (List.mem_range.mpr c.isLt))
      rw [hcm, Bool.true_and, Bool.not_eq_false'] at hc0
      exact (rawHAdj_eq_true_iff H a1 c).mp hc0
    have hsub2 : (rawToFinListGraph r hr).listFinset w ⊆ N a2 := by
      intro c hc
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcm : rawHasColor q r w.val c.val = true := (FinListGraph.mem_listFinset _ _ _).mp hc
      have hfa : ∀ x ∈ List.range q,
          ¬ (rawHasColor q r w.val x && !(rawHAdj H a2.val x)) = true := by
        have : ((List.range q).any fun x =>
            rawHasColor q r w.val x && !(rawHAdj H a2.val x)) = false := by
          cases h : (List.range q).any _ <;> simp_all
        exact List.any_eq_false.mp this
      have hc0 := Bool.eq_false_iff.mpr (hfa c.val (List.mem_range.mpr c.isLt))
      rw [hcm, Bool.true_and, Bool.not_eq_false'] at hc0
      exact (rawHAdj_eq_true_iff H a2 c).mp hc0
    have hsubI : (rawToFinListGraph r hr).listFinset w ⊆ N a1 ∩ N a2 :=
      Finset.subset_inter hsub1 hsub2
    have hcard_inter : 2 ≤ (N a1 ∩ N a2).card := by
      have : 2 ≤ ((rawToFinListGraph r hr).listFinset w).card := by
        rw [← rawListSize_eq_card r hr w]; exact hw2
      exact this.trans (Finset.card_le_card hsubI)
    have heq1 : N a1 ∩ N a2 = N a1 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left ((hN_card a1).trans hcard_inter)
    have heq2 : N a1 ∩ N a2 = N a2 :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right ((hN_card a2).trans hcard_inter)
    have hNeq : N a1 = N a2 := heq1.symm.trans heq2
    obtain ⟨c, hc⟩ := LoopGraph.hasDistinctNeighborhoods_iff.mp hDN a1 a2 hne
    have hmem : c ∈ N a1 ↔ c ∈ N a2 := by rw [hNeq]
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    tauto
  have hsum_gain : rawVge2Deg q r v.val ≤
      rawBranchGain H r v.val a1.val + rawBranchGain H r v.val a2.val := by
    unfold rawVge2Deg rawBranchGain
    have hcnt : ∀ (l : List ℕ) (p p1 p2 : ℕ → Bool),
        (∀ x ∈ l, p x = true → p1 x = true ∨ p2 x = true) →
        l.countP p ≤ l.countP p1 + l.countP p2 := by
      intro l p p1 p2 himp
      induction l with
      | nil => simp
      | cons x xs ih =>
        have ih' := ih (fun y hy => himp y (List.mem_cons_of_mem _ hy))
        simp only [List.countP_cons]
        cases hp : p x
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          omega
        · rcases himp x List.mem_cons_self hp with h1 | h2
          · simp [h1]; omega
          · simp [h2]; omega
    refine hcnt (List.range r.1) _ _ _ fun w hw hpw => ?_
    have hwl : w < r.1 := List.mem_range.mp hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpw
    rcases hcover ⟨w, hwl⟩ hpw.2 with h1 | h2
    · left; simp [hpw.1, hpw.2, h1]
    · right; simp [hpw.1, hpw.2, h2]
  have hex : ∃ a ∈ List.range q,
      (rawHasColor q r v.val a && decide (D ≤ 2 * rawBranchGain H r v.val a)) = true := by
    have ha1' : rawHasColor q r v.val a1.val = true := (FinListGraph.mem_listFinset _ _ _).mp ha1
    have ha2' : rawHasColor q r v.val a2.val = true := (FinListGraph.mem_listFinset _ _ _).mp ha2
    by_cases h1 : D ≤ 2 * rawBranchGain H r v.val a1.val
    · exact ⟨a1.val, List.mem_range.mpr a1.isLt, by simp [ha1', h1]⟩
    · refine ⟨a2.val, List.mem_range.mpr a2.isLt, ?_⟩
      have h2 : D ≤ 2 * rawBranchGain H r v.val a2.val := by omega
      simp [ha2', h2]
  cases hf : (List.range q).find? (fun a =>
      rawHasColor q r v.val a && decide (D ≤ 2 * rawBranchGain H r v.val a)) with
  | none =>
    exfalso
    obtain ⟨a, ham, hap⟩ := hex
    exact absurd (List.find?_eq_none.mp hf a ham) (by simp [hap])
  | some a =>
    have hEq : rawPickBranchColor H r v.val D = a := by simp [rawPickBranchColor, hf]
    rw [hEq]
    have hm := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨hm, hp.1, hp.2⟩

/-- Measure drop helper: if `L' ⊆ L` everywhere, `μ(r') + ∑ drop(u) ≤ μ(r)`. -/
theorem rawMeasure_drop_le {q : ℕ} (r r' : RawInstance) (h1 : r'.1 = r.1)
    (hsub : ∀ u < r.1, ∀ c < q, rawHasColor q r' u c = true → rawHasColor q r u c = true)
    (S : Finset (Fin r.1))
    (hdrop :
      ∀ u ∈ S, 2 ≤ rawListSize q r u.val ∧ rawListSize q r' u.val < rawListSize q r u.val) :
    rawMeasure q r' + S.card ≤ rawMeasure q r := by
  have hle_u : ∀ u : Fin r.1,
      rawListSize q r' u.val ≤ rawListSize q r u.val := fun u => by
    rw [rawListSize_eq_countP, rawListSize_eq_countP]
    rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    have hsub' : ((List.range q).filter (fun c => rawHasColor q r' u.val c)).toFinset ⊆
        ((List.range q).filter (fun c => rawHasColor q r u.val c)).toFinset := by
      intro c hc
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hc ⊢
      exact ⟨hc.1, hsub u.val u.isLt c hc.1 hc.2⟩
    have hnd1 : ((List.range q).filter (fun c => rawHasColor q r' u.val c)).Nodup :=
      List.nodup_range.filter _
    have hnd2 : ((List.range q).filter (fun c => rawHasColor q r u.val c)).Nodup :=
      List.nodup_range.filter _
    rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
    exact Finset.card_le_card hsub'
  have hterm : ∀ u : Fin r.1,
      (if 2 ≤ rawListSize q r' u.val then rawListSize q r' u.val else 0) +
        (if u ∈ S then 1 else 0) ≤
      (if 2 ≤ rawListSize q r u.val then rawListSize q r u.val else 0) := by
    intro u
    have hlu := hle_u u
    by_cases huS : u ∈ S
    · obtain ⟨h2, hlt⟩ := hdrop u huS
      simp only [huS, ite_true, h2]
      split_ifs <;> omega
    · simp only [huS, ite_false, add_zero]
      split_ifs <;> omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun u _ => hterm u
  rw [Finset.sum_add_distrib] at hsum
  have hScard : (∑ u : Fin r.1, if u ∈ S then 1 else 0) = S.card := by
    simp
  rw [hScard] at hsum
  have hmeas_eq : rawMeasure q r' =
      ∑ u : Fin r.1, if 2 ≤ rawListSize q r' u.val then rawListSize q r' u.val else 0 := by
    unfold rawMeasure
    exact Finset.sum_equiv (Fin.castOrderIso h1).toEquiv (fun _ => by simp) (fun _ _ => rfl)
  rw [hmeas_eq]
  exact hsum

/-- `rawHasEmptyList` returns `true` iff some vertex has an empty color list. -/
theorem rawHasEmptyList_eq_true_iff {q : ℕ} (r : RawInstance) (hr : RawValid q r) :
    rawHasEmptyList q r = true ↔
      ∃ u : Fin (rawToFinListGraph r hr).n, ((rawToFinListGraph r hr).listFinset u).card = 0 := by
  rw [rawHasEmptyList_eq_any, List.any_eq_true]
  constructor
  · rintro ⟨u, hum, h0⟩
    have hul : u < r.1 := List.mem_range.mp hum
    refine ⟨⟨u, hul⟩, ?_⟩
    have hcard := rawListSize_eq_card r hr ⟨u, hul⟩
    exact hcard.symm.trans (beq_iff_eq.mp h0)
  · rintro ⟨u, hu0⟩
    refine ⟨u.val, List.mem_range.mpr u.isLt, beq_iff_eq.mpr ?_⟩
    rw [rawListSize_eq_card r hr u]
    exact hu0

end Diam3Primitives

end Papers.arxiv_2104_13860
