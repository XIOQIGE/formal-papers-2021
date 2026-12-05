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

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2104_13860.Diam3Primitives
public import Papers.arxiv_2104_13860.TechnicalLemma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Closed-form branching recurrence and fuel bounds for Section 4

This module provides the ceiling cube root `cbrtCeil`, binary-size monotonicity `nat_size_mono`,
the B4 set-size budget `b4Cap`, the Section 4 stack-machine fuel exponent `diam2FuelExp` and its
`O(n^{1/3} * (log n)^2)` real-analytic bound, and the closed-form branching-tree recurrence
`diam2H` (`2 ^ (C * μ^{1/3} * L^2)`) with its inductive inequalities for cases B0–B4.
-/

public section

namespace Papers.arxiv_2104_13860

open Cslib.Complexity Turing.MultiTapeTM

section Diam2Recurrence

/-- Smallest `k ≤ m` with `m ≤ k ^ 3` (ceiling cube root). -/
@[expose] def cbrtCeil (m : ℕ) : ℕ :=
  ((List.range (m + 1)).find? fun k => decide (m ≤ k ^ 3)).getD m

theorem cbrtCeil_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ cbrtCeil m ∧ cbrtCeil m ≤ m ∧
      m ≤ (cbrtCeil m) ^ 3 ∧ (cbrtCeil m - 1) ^ 3 < m := by
  have htop : m ≤ m ^ 3 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 3 := Nat.pow_le_pow_right hm (by decide)
  have hex : ∃ k ∈ List.range (m + 1), decide (m ≤ k ^ 3) = true :=
    ⟨m, List.mem_range.mpr (Nat.lt_succ_self m), decide_eq_true htop⟩
  cases hfind : (List.range (m + 1)).find? (fun k => decide (m ≤ k ^ 3)) with
  | none =>
    exfalso
    obtain ⟨k, hkm, hkp⟩ := hex
    exact absurd (List.find?_eq_none.mp hfind k hkm) (by simp [hkp])
  | some c =>
    have hc_eq : cbrtCeil m = c := by simp [cbrtCeil, hfind]
    rw [hc_eq]
    have hmem := List.mem_of_find?_eq_some hfind
    have hc_le : c ≤ m := by have := List.mem_range.mp hmem; omega
    have hc_sat : m ≤ c ^ 3 := by
      have hsat := List.find?_some hfind
      simpa only [decide_eq_true_eq] using hsat
    have hc_ge1 : 1 ≤ c := by
      by_contra h0
      have : c = 0 := by omega
      subst this; simp at hc_sat; omega
    have hprev : (c - 1) ^ 3 < m := by
      by_contra hge
      push Not at hge
      obtain ⟨_, bs, cs, hrange, hnot⟩ := List.find?_eq_some_iff_append.mp hfind
      have hlen_bs : bs.length = c := by
        have hblt : bs.length < m + 1 := by
          have := congrArg List.length hrange
          simp at this; omega
        have heq := congrArg (fun l => l[bs.length]?) hrange
        rw [List.getElem?_range hblt, List.getElem?_append_right le_rfl, Nat.sub_self,
          List.getElem?_cons_zero] at heq
        exact Option.some.inj heq
      have hlt_b : c - 1 < bs.length := by omega
      have hget : (List.range (m + 1))[c - 1]? = bs[c - 1]? := by
        rw [hrange, List.getElem?_append_left hlt_b]
      rw [List.getElem?_range (by omega), List.getElem?_eq_getElem hlt_b] at hget
      have heq : bs[c - 1] = c - 1 := (Option.some.inj hget).symm
      have hmem_prev : c - 1 ∈ bs := heq ▸ List.getElem_mem hlt_b
      have hfalse := hnot (c - 1) hmem_prev
      simp [hge] at hfalse
    exact ⟨hc_ge1, hc_le, hc_sat, hprev⟩

theorem cbrtCeil_le_self (m : ℕ) : cbrtCeil m ≤ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · simp [cbrtCeil]
  · exact (cbrtCeil_bounds hpos).2.1

theorem cbrtCeil_rpow_bounds {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ ((1 : ℝ) / 3) ≤ (cbrtCeil m : ℝ) ∧
      (cbrtCeil m : ℝ) ≤ 2 * (m : ℝ) ^ ((1 : ℝ) / 3) := by
  obtain ⟨hc1, _, hlb, hub⟩ := cbrtCeil_bounds hm
  set c := cbrtCeil m
  constructor
  · have hcast : (m : ℝ) ≤ (c : ℝ) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hlb
    calc (m : ℝ) ^ ((1 : ℝ) / 3)
        ≤ ((c : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hcast (by norm_num)
      _ = (c : ℝ) := by
          rw [← Real.rpow_mul (by positivity)]
          norm_num
  · rcases eq_or_lt_of_le hc1 with h1 | h2
    · rw [← h1, Nat.cast_one]
      have hge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (by exact_mod_cast hm) (by norm_num)
      linarith
    · have hcast : ((c - 1 : ℕ) : ℝ) ^ (3 : ℝ) ≤ (m : ℝ) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast hub.le
      have hsub : ((c - 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 3) := by
        calc ((c - 1 : ℕ) : ℝ)
            = (((c - 1 : ℕ) : ℝ) ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) := by
              rw [← Real.rpow_mul (by positivity)]
              norm_num
          _ ≤ (m : ℝ) ^ ((1 : ℝ) / 3) :=
              Real.rpow_le_rpow (by positivity) hcast (by norm_num)
      have hc2 : (c : ℝ) ≤ 2 * ((c - 1 : ℕ) : ℝ) := by
        have : c ≤ 2 * (c - 1) := by omega
        exact_mod_cast this
      linarith

/-- B4 set-size budget `k(q, μ) = technicalConst q * cbrtCeil μ * μ.size`. -/
@[expose] def b4Cap (q mu : ℕ) : ℕ :=
  technicalConst q * cbrtCeil mu * mu.size

/-- Explicit product formula for `b4Cap`. -/
theorem b4Cap_eq (q mu : ℕ) :
    b4Cap q mu = technicalConst q * cbrtCeil mu * mu.size := rfl

/-- Monotonicity of `b4Cap q` in `mu`. -/
theorem b4Cap_mono {q a b : ℕ} (hab : a ≤ b) : b4Cap q a ≤ b4Cap q b := by
  unfold b4Cap
  have hc : cbrtCeil a ≤ cbrtCeil b := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [cbrtCeil]
    · have hb : 1 ≤ b := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le ha hab)
      obtain ⟨_, _, _, hub⟩ := cbrtCeil_bounds ha
      obtain ⟨_, _, hlb, _⟩ := cbrtCeil_bounds hb
      by_contra hlt
      push Not at hlt
      have h1 : cbrtCeil b ≤ cbrtCeil a - 1 := by omega
      have h2 : (cbrtCeil b) ^ 3 ≤ (cbrtCeil a - 1) ^ 3 := Nat.pow_le_pow_left h1 3
      omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hc)
    (Nat.size_le.mpr (lt_of_le_of_lt hab (Nat.lt_size_self b)))

/-- Branching-exponent constant for B4. -/
@[expose] def diam2C4 (q : ℕ) : ℕ :=
  (q.size + 2) * (4 * technicalConst q + 1)

/-- Closed-form recursion constant `C(q)` for `h(μ) = 2 ^ (C * μ^{1/3} * L^2)`. -/
@[expose] def diam2C (q : ℕ) : ℕ :=
  6 * q * (diam2C4 q + 3) + 120 * q ^ 2 * (q.size + 4)

/-- Polynomial-in-`n` binary exponent for the Section 4 stack-machine fuel `2 ^ diam2FuelExp`. -/
@[expose] def diam2FuelExp (q n : ℕ) : ℕ :=
  let L := if 2 ≤ (n + 4).size then (n + 4).size else 2
  diam2C q * cbrtCeil n * (L * L) + 2

/-- Explicit formula for `diam2FuelExp`. -/
theorem diam2FuelExp_eq (q n : ℕ) :
    diam2FuelExp q n =
      diam2C q * cbrtCeil n *
        ((if 2 ≤ (n + 4).size then (n + 4).size else 2) *
          (if 2 ≤ (n + 4).size then (n + 4).size else 2)) + 2 := rfl

/-- Closed-form real upper bound `h(q, L, μ) = 2 ^ (diam2C q * μ^{1/3} * L^2)`. -/
noncomputable def diam2H (q L mu : ℕ) : ℝ :=
  (2 : ℝ) ^ ((diam2C q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) * ((L : ℝ) ^ 2))

theorem computableInPolyTime_cbrtCeil :
    ComputableInPolyTime cbrtCeil encUnary encUnary := by
  unfold cbrtCeil
  have hfind : ComputableInPolyTime
      (fun m : ℕ => (List.range (m + 1)).find? fun k => decide (m ≤ k ^ 3))
      encUnary (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
          (ComputableInPolyTime.const 1))) ?_
    exact ComputableInPolyTime.binary_le'
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary))
      (ComputableInPolyTime.binary_pow'
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary))
        (ComputableInPolyTime.const 3))
  exact ComputableInPolyTime.optionGetDWithInput hfind ComputableInPolyTime.id'

theorem computableInPolyTime_b4Cap (q : ℕ) :
    ComputableInPolyTime (b4Cap q) encUnary encUnary := by
  unfold b4Cap
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (technicalConst q))
      computableInPolyTime_cbrtCeil)
    (ComputableInPolyTime.binary_size.comp ComputableInPolyTime.unary_to_binary)

theorem computableInPolyTime_diam2FuelExp (q : ℕ) :
    ComputableInPolyTime (diam2FuelExp q) encUnary encUnary := by
  unfold diam2FuelExp
  have hsz : ComputableInPolyTime (fun n : ℕ => (n + 4).size) encUnary encUnary :=
    ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add' ComputableInPolyTime.id'
          (ComputableInPolyTime.const 4)))
  have hL : ComputableInPolyTime
      (fun n : ℕ => if 2 ≤ (n + 4).size then (n + 4).size else 2) encUnary encUnary := by
    convert ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2) hsz)
      hsz (ComputableInPolyTime.const 2) using 1
    funext n; simp
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const (diam2C q))
        computableInPolyTime_cbrtCeil)
      (ComputableInPolyTime.unary_mul' hL hL))
    (ComputableInPolyTime.const 2)

/-! #### Elementary analytic lemmas for the closed-form recurrence -/

theorem nat_log_le_size {m : ℕ} (hm : 1 ≤ m) : Real.log (m : ℝ) ≤ (m.size : ℝ) := by
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ m.size := by exact_mod_cast Nat.lt_size_self m
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  calc Real.log (m : ℝ) ≤ Real.log ((2 : ℝ) ^ m.size) :=
        Real.log_le_log (by exact_mod_cast hm) hm_lt.le
    _ = (m.size : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ (m.size : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
    _ = (m.size : ℝ) := mul_one _

theorem nat_size_mono {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size :=
  Nat.size_le.mpr (lt_of_le_of_lt h (Nat.lt_size_self b))

theorem size_add_four_le_eight_log {n : ℕ} (hn : 2 ≤ n) :
    (((n + 4).size : ℕ) : ℝ) ≤ 8 * Real.log (n : ℝ) := by
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : (0.69 : ℝ) < Real.log (n : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hn_ge2)
  have hpow : ((2 : ℝ) ^ ((n + 4).size - 1)) ≤ (n + 4 : ℕ) := by
    exact_mod_cast two_pow_pred_size_le (k := n + 4) (by omega)
  have hlog_pow :
      (((n + 4).size - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((n + 4 : ℕ) : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hn3 : ((n + 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := by
    have : n + 4 ≤ n * n * n := by nlinarith
    have hcast : ((n + 4 : ℕ) : ℝ) ≤ ((n * n * n : ℕ) : ℝ) := by exact_mod_cast this
    simpa [pow_three, mul_assoc] using hcast
  have hlog_n3 : Real.log ((n + 4 : ℕ) : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    calc Real.log ((n + 4 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) hn3
      _ = 3 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
  have hsz_pos : 1 ≤ (n + 4).size := Nat.size_pos.mpr (by omega)
  have hcast_sub : (((n + 4).size - 1 : ℕ) : ℝ) = ((n + 4).size : ℝ) - 1 := by
    rw [Nat.cast_sub hsz_pos, Nat.cast_one]
  rw [hcast_sub] at hlog_pow
  nlinarith

theorem diam2FuelExp_le_real (q : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (diam2FuelExp q n : ℝ) ≤
        C * ((n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ 2) := by
  let C : ℝ := 128 * (diam2C q : ℝ) + 8
  refine ⟨C, by positivity, fun n hn => ?_⟩
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogn : (0.69 : ℝ) < Real.log (n : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hc_ub : (cbrtCeil n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 3) :=
    (cbrtCeil_rpow_bounds (by omega)).2
  have hL_le : ((if 2 ≤ (n + 4).size then (n + 4).size else 2 : ℕ) : ℝ) ≤
      8 * Real.log (n : ℝ) := by
    split_ifs
    · exact size_add_four_le_eight_log hn
    · push_cast; linarith
  have hLsq : ((if 2 ≤ (n + 4).size then (n + 4).size else 2 : ℕ) : ℝ) ^ 2 ≤
      64 * (Real.log (n : ℝ)) ^ 2 := by
    nlinarith [hL_le]
  have hr3_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have h2_le : (2 : ℝ) ≤ 8 * ((n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ 2) := by
    have hsq : (0.4 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by nlinarith
    have hprod : (0.4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ 2 := by nlinarith
    linarith
  have hcast : (diam2FuelExp q n : ℝ) =
      (diam2C q : ℝ) * (cbrtCeil n : ℝ) *
        ((if 2 ≤ (n + 4).size then (n + 4).size else 2 : ℕ) : ℝ) ^ 2 + 2 := by
    unfold diam2FuelExp; dsimp only; push_cast; ring
  rw [hcast]
  have hprod : (diam2C q : ℝ) * (cbrtCeil n : ℝ) *
      ((if 2 ≤ (n + 4).size then (n + 4).size else 2 : ℕ) : ℝ) ^ 2 ≤
      128 * (diam2C q : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ 2) := by
    calc (diam2C q : ℝ) * (cbrtCeil n : ℝ) *
            ((if 2 ≤ (n + 4).size then (n + 4).size else 2 : ℕ) : ℝ) ^ 2
        ≤ (diam2C q : ℝ) * (2 * (n : ℝ) ^ ((1 : ℝ) / 3)) *
            (64 * (Real.log (n : ℝ)) ^ 2) := by gcongr
      _ = 128 * (diam2C q : ℝ) *
            ((n : ℝ) ^ ((1 : ℝ) / 3) * (Real.log (n : ℝ)) ^ 2) := by ring
  dsimp [C]; linarith

theorem cbrt_sub_ge {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    (b - a) / (3 * b ^ ((2 : ℝ) / 3)) ≤ b ^ ((1 : ℝ) / 3) - a ^ ((1 : ℝ) / 3) := by
  set x := b ^ ((1 : ℝ) / 3)
  set y := a ^ ((1 : ℝ) / 3)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hb _
  have hy_nn : 0 ≤ y := Real.rpow_nonneg ha _
  have hyx : y ≤ x := Real.rpow_le_rpow ha hab (by norm_num)
  have hx3 : x ^ 3 = b := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  have hy3 : y ^ 3 = a := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hx2 : x ^ 2 = b ^ ((2 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]; norm_num
  rw [div_le_iff₀ (by positivity)]
  rw [← hx2]
  have hfact : b - a = (x - y) * (x ^ 2 + x * y + y ^ 2) := by rw [← hx3, ← hy3]; ring
  rw [hfact]
  have hq : x ^ 2 + x * y + y ^ 2 ≤ 3 * x ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left hq (by linarith)

theorem one_sub_two_rpow_neg_ge {d : ℝ} (hd : 0 ≤ d) :
    min (1 / 2 : ℝ) (d / 4) ≤ 1 - (2 : ℝ) ^ (-d) := by
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  by_cases hd1 : 1 ≤ d
  · have hle : (2 : ℝ) ^ (-d) ≤ 1 / 2 := by
      calc (2 : ℝ) ^ (-d) ≤ (2 : ℝ) ^ ((-1 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    have : min (1 / 2 : ℝ) (d / 4) ≤ 1 / 2 := min_le_left _ _
    linarith
  · push Not at hd1
    have hexp : 1 + d * Real.log 2 ≤ (2 : ℝ) ^ d := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2) d]
      linarith [Real.add_one_le_exp (d * Real.log 2)]
    have hpos1 : (0 : ℝ) < 1 + d * Real.log 2 := by nlinarith
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hinv : (2 : ℝ) ^ (-d) ≤ (1 + d * Real.log 2)⁻¹ := by
      rw [Real.rpow_neg (by norm_num)]
      exact inv_anti₀ hpos1 hexp
    have hfrac : d / 4 ≤ 1 - (1 + d * Real.log 2)⁻¹ := by
      rw [show (1 : ℝ) - (1 + d * Real.log 2)⁻¹ = (d * Real.log 2) / (1 + d * Real.log 2) by
        field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) hpos1]
      have hdl : d * Real.log 2 ≤ 1 := by nlinarith
      nlinarith
    have : min (1 / 2 : ℝ) (d / 4) ≤ d / 4 := min_le_right _ _
    linarith

theorem diam2H_ge_one (q L mu : ℕ) : (1 : ℝ) ≤ diam2H q L mu :=
  Real.one_le_rpow (by norm_num) (by positivity)

theorem diam2H_mono (q L : ℕ) {a b : ℕ} (h : a ≤ b) : diam2H q L a ≤ diam2H q L b := by
  unfold diam2H
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  have hr : (a : ℝ) ^ ((1 : ℝ) / 3) ≤ (b : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
  gcongr

theorem diam2H_B0 {q L : ℕ} (hq : 3 ≤ q) (hL : 2 ≤ L) :
    (1 + q : ℝ) ≤ diam2H q L 1 := by
  have hC : (q.size + 4 : ℝ) ≤ (diam2C q : ℝ) := by
    have : q.size + 4 ≤ diam2C q := by
      unfold diam2C
      have h1 : 1 ≤ q ^ 2 := by nlinarith
      nlinarith
    exact_mod_cast this
  have hL2 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hexp :
      ((q.size + 2 : ℕ) : ℝ) ≤ (diam2C q : ℝ) * (1 : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2 := by
    rw [Real.one_rpow, mul_one]
    push_cast
    nlinarith
  have hq_lt : (1 + q : ℝ) ≤ (2 : ℝ) ^ ((q.size + 2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have h1 : q < 2 ^ q.size := Nat.lt_size_self q
    have h2 : 1 + q ≤ 2 ^ (q.size + 2) := by
      have : 2 ^ (q.size + 2) = 4 * 2 ^ q.size := by rw [pow_add]; ring
      omega
    exact_mod_cast h2
  refine hq_lt.trans ?_
  unfold diam2H
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp

theorem diam2H_B1 {q L mu mu' : ℕ} (hq : 3 ≤ q) (hL : 2 ≤ L) (hmu : 2 ≤ mu)
    (hdrop : (mu : ℝ) ^ ((2 : ℝ) / 3) ≤ (mu : ℝ) - (mu' : ℝ)) :
    1 + (q : ℝ) * diam2H q L mu' ≤ diam2H q L mu := by
  have hmu_pos : (0 : ℝ) < mu := by positivity
  have hmu'_le : (mu' : ℝ) ≤ (mu : ℝ) := by
    have : (0 : ℝ) ≤ (mu : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    linarith
  have hcbrt : (1 : ℝ) / 3 ≤ (mu : ℝ) ^ ((1 : ℝ) / 3) - (mu' : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := cbrt_sub_ge (by positivity : (0 : ℝ) ≤ mu') hmu'_le hmu_pos
    have h2 : (1 : ℝ) / 3 ≤ ((mu : ℝ) - (mu' : ℝ)) / (3 * (mu : ℝ) ^ ((2 : ℝ) / 3)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    exact h2.trans h1
  set Δ : ℝ :=
    (diam2C q : ℝ) * ((mu : ℝ) ^ ((1 : ℝ) / 3) - (mu' : ℝ) ^ ((1 : ℝ) / 3)) * (L : ℝ) ^ 2
  have hC_ge : (12 * (q.size + 4) : ℝ) ≤ (diam2C q : ℝ) := by
    have hq2 : 1 ≤ q ^ 2 := by nlinarith
    have : 12 * (q.size + 4) ≤ diam2C q := by unfold diam2C; nlinarith
    exact_mod_cast this
  have hL2 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have hL2' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hΔ_ge : ((q.size + 4 : ℕ) : ℝ) ≤ Δ := by
    have h1 : (12 * (q.size + 4) : ℝ) * ((1 : ℝ) / 3) * 4 ≤ Δ := by
      dsimp [Δ]; gcongr
    push_cast; linarith
  have hratio : diam2H q L mu' = diam2H q L mu * (2 : ℝ) ^ (-Δ) := by
    unfold diam2H
    rw [← Real.rpow_add (by norm_num)]
    congr 1; dsimp [Δ]; ring
  have h2neg : (2 : ℝ) ^ (-Δ) ≤ (2 : ℝ) ^ (-((q.size + 4 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hq_le : (q : ℝ) * (2 : ℝ) ^ (-((q.size + 4 : ℕ) : ℝ)) ≤ 1 / 2 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have hqlt : q < 2 ^ q.size := Nat.lt_size_self q
    have : q * 2 ≤ 1 * 2 ^ (q.size + 4) := by
      have : 2 ^ (q.size + 4) = 16 * 2 ^ q.size := by rw [pow_add]; ring
      omega
    exact_mod_cast this
  have hH_ge2 : (2 : ℝ) ≤ diam2H q L mu := by
    unfold diam2H
    have hge1 : (1 : ℝ) ≤ (mu : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ mu)) (by norm_num)
    have hC1 : (1 : ℝ) ≤ (diam2C q : ℝ) := by
      have : (0 : ℝ) ≤ (q.size : ℝ) := by positivity
      linarith
    have hprod1 : (1 : ℝ) ≤ (diam2C q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) := by nlinarith
    have hexp : (1 : ℝ) ≤ (diam2C q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2 := by
      nlinarith
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((diam2C q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  rw [hratio]
  have hH_pos : (0 : ℝ) < diam2H q L mu := by unfold diam2H; positivity
  have hterm :
      (q : ℝ) * (diam2H q L mu * (2 : ℝ) ^ (-Δ)) ≤ (1 / 2 : ℝ) * diam2H q L mu := by
    calc (q : ℝ) * (diam2H q L mu * (2 : ℝ) ^ (-Δ))
        = diam2H q L mu * ((q : ℝ) * (2 : ℝ) ^ (-Δ)) := by ring
      _ ≤ diam2H q L mu * ((q : ℝ) * (2 : ℝ) ^ (-((q.size + 4 : ℕ) : ℝ))) := by gcongr
      _ ≤ diam2H q L mu * (1 / 2 : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * diam2H q L mu := by ring
  linarith

/-- Unified closed-form inequality covering both Case B2 (`m = q - 1`, `δ ≥ μ^{2/3} / (8 q²)`)
and Case B3 (`m = q²`, `δ ≥ μ^{2/3}`). -/
theorem diam2H_B2_B3 {q L mu mu' m : ℕ} (hq : 3 ≤ q) (hL : 2 ≤ L) (hmu : 2 ≤ mu)
    (hmu_lt : mu < 2 ^ L) (hm : m ≤ q ^ 2)
    (hdrop : (mu : ℝ) ^ ((2 : ℝ) / 3) / (8 * (q : ℝ) ^ 2) ≤ (mu : ℝ) - (mu' : ℝ)) :
    1 + diam2H q L (mu - 1) + (m : ℝ) * diam2H q L mu' ≤ diam2H q L mu := by
  have hmu_pos : (0 : ℝ) < mu := by positivity
  have hL_ge2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL2 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hmu'_le : (mu' : ℝ) ≤ (mu : ℝ) := by
    have : (0 : ℝ) ≤ (mu : ℝ) ^ ((2 : ℝ) / 3) / (8 * (q : ℝ) ^ 2) := by positivity
    linarith
  have hC_ge : (120 * (q : ℝ) ^ 2 * ((q.size : ℝ) + 4)) ≤ (diam2C q : ℝ) := by
    have : 120 * q ^ 2 * (q.size + 4) ≤ diam2C q := by unfold diam2C; omega
    exact_mod_cast this
  set Δ1 : ℝ :=
    (diam2C q : ℝ) * ((mu : ℝ) ^ ((1 : ℝ) / 3) - ((mu - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) *
      (L : ℝ) ^ 2
  have hsub1 : (mu : ℝ) - ((mu - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ mu), Nat.cast_one]; ring
  have hcbrt1 : (1 : ℝ) / (3 * (mu : ℝ) ^ ((2 : ℝ) / 3)) ≤
      (mu : ℝ) ^ ((1 : ℝ) / 3) - ((mu - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) := by
    have h := cbrt_sub_ge (by positivity : (0 : ℝ) ≤ ((mu - 1 : ℕ) : ℝ))
      (by exact_mod_cast Nat.sub_le mu 1) hmu_pos
    rwa [hsub1] at h
  have hmu_23_le : (mu : ℝ) ^ ((2 : ℝ) / 3) ≤ (mu : ℝ) := by
    calc (mu : ℝ) ^ ((2 : ℝ) / 3) ≤ (mu : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ mu)) (by norm_num)
      _ = (mu : ℝ) := Real.rpow_one _
  have hΔ1_ge : (4 : ℝ) / (mu : ℝ) ≤ Δ1 := by
    have hC12 : (12 : ℝ) ≤ (diam2C q : ℝ) * (L : ℝ) ^ 2 := by
      have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    calc (4 : ℝ) / (mu : ℝ) = 12 * (1 / (3 * (mu : ℝ))) := by ring
      _ ≤ 12 * (1 / (3 * (mu : ℝ) ^ ((2 : ℝ) / 3))) := by gcongr
      _ ≤ ((diam2C q : ℝ) * (L : ℝ) ^ 2) *
            ((mu : ℝ) ^ ((1 : ℝ) / 3) - ((mu - 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul hC12 hcbrt1 (by positivity) (by positivity)
      _ = Δ1 := by dsimp [Δ1]; ring
  have h1_sub : (2 : ℝ) ^ (-(L : ℝ)) ≤ 1 - (2 : ℝ) ^ (-Δ1) := by
    have hge := one_sub_two_rpow_neg_ge (d := Δ1) (by
      have : (0 : ℝ) ≤ 4 / (mu : ℝ) := by positivity
      linarith)
    have hinv_mu : (2 : ℝ) ^ (-(L : ℝ)) ≤ 1 / (mu : ℝ) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
      exact inv_anti₀ hmu_pos (by exact_mod_cast hmu_lt.le)
    have hmin : (1 : ℝ) / (mu : ℝ) ≤ min (1 / 2 : ℝ) (Δ1 / 4) := by
      refine le_min ?_ ?_
      · rw [div_le_div_iff₀ hmu_pos (by norm_num)]
        have : (2 : ℝ) ≤ mu := by exact_mod_cast hmu
        linarith
      · have h4 : (4 : ℝ) / (mu : ℝ) = 4 * ((1 : ℝ) / (mu : ℝ)) := by ring
        linarith
    exact hinv_mu.trans (hmin.trans hge)
  set Δ2 : ℝ :=
    (diam2C q : ℝ) * ((mu : ℝ) ^ ((1 : ℝ) / 3) - (mu' : ℝ) ^ ((1 : ℝ) / 3)) * (L : ℝ) ^ 2
  have hcbrt2 : (1 : ℝ) / (24 * (q : ℝ) ^ 2) ≤
      (mu : ℝ) ^ ((1 : ℝ) / 3) - (mu' : ℝ) ^ ((1 : ℝ) / 3) := by
    have h := cbrt_sub_ge (by positivity : (0 : ℝ) ≤ mu') hmu'_le hmu_pos
    have h1 : (1 : ℝ) / (24 * (q : ℝ) ^ 2) ≤
        ((mu : ℝ) - (mu' : ℝ)) / (3 * (mu : ℝ) ^ ((2 : ℝ) / 3)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (q : ℝ) ^ 2)).mp hdrop
      nlinarith
    exact h1.trans h
  have hΔ2_ge : ((2 * q.size + L + 2 : ℕ) : ℝ) ≤ Δ2 := by
    have h1 : (5 * ((q.size : ℝ) + 4) * (L : ℝ) ^ 2) ≤ Δ2 := by
      calc (5 * ((q.size : ℝ) + 4) * (L : ℝ) ^ 2)
          = (120 * (q : ℝ) ^ 2 * ((q.size : ℝ) + 4)) * (1 / (24 * (q : ℝ) ^ 2)) *
              (L : ℝ) ^ 2 := by
            have hq0 : (q : ℝ) ≠ 0 := by positivity
            field_simp; ring
        _ ≤ (diam2C q : ℝ) * ((mu : ℝ) ^ ((1 : ℝ) / 3) - (mu' : ℝ) ^ ((1 : ℝ) / 3)) *
              (L : ℝ) ^ 2 := by gcongr
        _ = Δ2 := rfl
    push_cast
    nlinarith
  have hm_term : (m : ℝ) * (2 : ℝ) ^ (-Δ2) ≤ (2 : ℝ) ^ (-(L : ℝ) - 2) := by
    have h2le : (2 : ℝ) ^ (-Δ2) ≤ (2 : ℝ) ^ (-((2 * q.size + L + 2 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hqsq : (m : ℝ) ≤ (2 : ℝ) ^ ((2 * q.size : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      have h1 : q < 2 ^ q.size := Nat.lt_size_self q
      have h2 : m ≤ (2 ^ q.size) ^ 2 := hm.trans (Nat.pow_le_pow_left h1.le 2)
      rw [← pow_mul, mul_comm] at h2
      exact_mod_cast h2
    calc (m : ℝ) * (2 : ℝ) ^ (-Δ2)
        ≤ (2 : ℝ) ^ ((2 * q.size : ℕ) : ℝ) *
            (2 : ℝ) ^ (-((2 * q.size + L + 2 : ℕ) : ℝ)) :=
          mul_le_mul hqsq h2le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (-(L : ℝ) - 2) := by
          rw [← Real.rpow_add (by norm_num)]
          congr 1; push_cast; ring
  have h1_term : (diam2H q L mu)⁻¹ ≤ (2 : ℝ) ^ (-(L : ℝ) - 2) := by
    unfold diam2H
    rw [← Real.rpow_neg (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hr1 : (1 : ℝ) ≤ (mu : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ mu)) (by norm_num)
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have hC4 : (4 : ℝ) ≤ (diam2C q : ℝ) := by
      have : (0 : ℝ) ≤ (q.size : ℝ) := by positivity
      nlinarith
    have hCL : (L : ℝ) + 2 ≤ (diam2C q : ℝ) * (L : ℝ) ^ 2 := by nlinarith
    have hmul : (diam2C q : ℝ) * (L : ℝ) ^ 2 ≤
        (diam2C q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hr1 (by positivity : (0 : ℝ) ≤ (diam2C q : ℝ))
      nlinarith
    linarith
  have hH_pos : (0 : ℝ) < diam2H q L mu := by unfold diam2H; positivity
  have hr1_eq : diam2H q L (mu - 1) = diam2H q L mu * (2 : ℝ) ^ (-Δ1) := by
    unfold diam2H; rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [Δ1]; ring
  have hr2_eq : diam2H q L mu' = diam2H q L mu * (2 : ℝ) ^ (-Δ2) := by
    unfold diam2H; rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [Δ2]; ring
  have hsum_frac :
      (diam2H q L mu)⁻¹ + (m : ℝ) * (2 : ℝ) ^ (-Δ2) ≤ 1 - (2 : ℝ) ^ (-Δ1) := by
    have htwo :
        (2 : ℝ) ^ (-(L : ℝ) - 2) + (2 : ℝ) ^ (-(L : ℝ) - 2) ≤ (2 : ℝ) ^ (-(L : ℝ)) := by
      have hEq : (2 : ℝ) ^ (-(L : ℝ) - 2) = (1 / 4 : ℝ) * (2 : ℝ) ^ (-(L : ℝ)) := by
        rw [show (-(L : ℝ) - 2) = (-2 : ℝ) + (-(L : ℝ)) by ring,
          Real.rpow_add (by norm_num)]
        norm_num
      have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(L : ℝ)) := by positivity
      linarith
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_frac hH_pos.le
  rw [mul_add, mul_inv_cancel₀ hH_pos.ne', mul_sub, mul_one] at hmul
  rw [hr1_eq, hr2_eq]
  linarith

theorem diam2H_B4 {q L mu : ℕ} (hq : 3 ≤ q) (hL : 2 ≤ L) (hmu : 2 ≤ mu)
    (hmu_le_L : mu + 2 < 2 ^ L) (hmu_sz : mu.size ≤ L) :
    let B := q * mu + 2
    let k := b4Cap q mu
    ∀ (f : Fin (B ^ (2 * k + 1)) → ℕ),
      (∀ i, f i = 0 ∨ 2 * q * f i ≤ (2 * q - 1) * mu) →
      1 + ∑ i : Fin (B ^ (2 * k + 1)), diam2H q L (f i) ≤ diam2H q L mu := by
  intro B k f hf
  have hmu_pos : (0 : ℝ) < mu := by positivity
  have hL_ge2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL2 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hr3_ge1 : (1 : ℝ) ≤ (mu : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ mu)) (by norm_num)
  have hB_le : (B : ℝ) ≤ (2 : ℝ) ^ (((q.size + 2) * L : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    have hqlt : q < 2 ^ q.size := Nat.lt_size_self q
    have hB1 : B ≤ q * (mu + 2) := by
      dsimp [B]; nlinarith
    have hB2 : B < 2 ^ (q.size + L) := by
      rw [pow_add]
      exact lt_of_le_of_lt hB1 (Nat.mul_lt_mul'' hqlt hmu_le_L)
    have hexp : q.size + L ≤ (q.size + 2) * L := by nlinarith
    exact_mod_cast (hB2.le).trans (Nat.pow_le_pow_right (by norm_num) hexp)
  have hk_le : ((2 * k + 1 : ℕ) : ℝ) ≤
      (4 * (technicalConst q : ℝ) + 1) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) := by
    have hc := (cbrtCeil_rpow_bounds (by omega : 1 ≤ mu)).2
    have hsz : (mu.size : ℝ) ≤ (L : ℝ) := by exact_mod_cast hmu_sz
    have hk_r :
        (k : ℝ) ≤ 2 * (technicalConst q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) := by
      dsimp [k, b4Cap]; push_cast
      calc (technicalConst q : ℝ) * (cbrtCeil mu : ℝ) * (mu.size : ℝ)
          ≤ (technicalConst q : ℝ) * (2 * (mu : ℝ) ^ ((1 : ℝ) / 3)) * (L : ℝ) := by gcongr
        _ = 2 * (technicalConst q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) := by ring
    push_cast
    nlinarith
  have hM_le : ((B ^ (2 * k + 1) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((diam2C4 q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2) := by
    calc ((B ^ (2 * k + 1) : ℕ) : ℝ) = (B : ℝ) ^ (2 * k + 1) := by push_cast; rfl
      _ ≤ ((2 : ℝ) ^ (((q.size + 2) * L : ℕ) : ℝ)) ^ (2 * k + 1) :=
          pow_le_pow_left₀ (by positivity) hB_le _
      _ = (2 : ℝ) ^ ((((q.size + 2) * L : ℕ) : ℝ) * ((2 * k + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ ((diam2C4 q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hC4 : (diam2C4 q : ℝ) =
              ((q.size : ℝ) + 2) * (4 * (technicalConst q : ℝ) + 1) := by
            unfold diam2C4; push_cast; ring
          rw [hC4]
          have hmul := mul_le_mul_of_nonneg_left hk_le
            (by positivity : (0 : ℝ) ≤ (((q.size + 2) * L : ℕ) : ℝ))
          push_cast at hmul ⊢
          linarith
  set Ecut : ℝ := ((diam2C4 q : ℝ) + 3) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2
  have hC_ge : 6 * (q : ℝ) * ((diam2C4 q : ℝ) + 3) ≤ (diam2C q : ℝ) := by
    have : 6 * q * (diam2C4 q + 3) ≤ diam2C q := by unfold diam2C; omega
    exact_mod_cast this
  have hterm_le : ∀ i : Fin (B ^ (2 * k + 1)),
      diam2H q L (f i) ≤ diam2H q L mu * (2 : ℝ) ^ (-Ecut) := by
    intro i
    rcases hf i with hf0 | hdrop_nat
    · rw [hf0]; unfold diam2H
      rw [Nat.cast_zero, Real.zero_rpow (by norm_num), mul_zero, zero_mul, Real.rpow_zero,
        ← Real.rpow_add (by norm_num)]
      refine Real.one_le_rpow (by norm_num) ?_
      have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
      have hC_sub : ((diam2C4 q : ℝ) + 3) ≤ (diam2C q : ℝ) := by nlinarith
      dsimp [Ecut]
      have hfac : (diam2C q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2 +
          -(((diam2C4 q : ℝ) + 3) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2) =
          ((diam2C q : ℝ) - ((diam2C4 q : ℝ) + 3)) *
            ((mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2) := by ring
      rw [hfac]
      exact mul_nonneg (by linarith) (by positivity)
    · have hdrop_r : (mu : ℝ) / (2 * (q : ℝ)) ≤ (mu : ℝ) - (f i : ℝ) := by
        have hcast : 2 * (q : ℝ) * (f i : ℝ) ≤ (2 * (q : ℝ) - 1) * (mu : ℝ) := by
          have : 2 * q * f i + mu ≤ 2 * q * mu := by
            have h1 : (2 * q - 1) * mu + mu = 2 * q * mu := by
              have : 1 ≤ 2 * q := by omega
              zify [this]; ring
            omega
          have hcast' : ((2 * q * f i + mu : ℕ) : ℝ) ≤ ((2 * q * mu : ℕ) : ℝ) := by
            exact_mod_cast this
          push_cast at hcast'
          linarith
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hfi_le : (f i : ℝ) ≤ (mu : ℝ) := by
        have : (0 : ℝ) ≤ (mu : ℝ) / (2 * (q : ℝ)) := by positivity
        linarith
      have hcbrt := cbrt_sub_ge (by positivity : (0 : ℝ) ≤ (f i : ℝ)) hfi_le hmu_pos
      have hcbrt_lb : (mu : ℝ) ^ ((1 : ℝ) / 3) / (6 * (q : ℝ)) ≤
          (mu : ℝ) ^ ((1 : ℝ) / 3) - (f i : ℝ) ^ ((1 : ℝ) / 3) := by
        have h1 : (mu : ℝ) ^ ((1 : ℝ) / 3) / (6 * (q : ℝ)) ≤
            ((mu : ℝ) - (f i : ℝ)) / (3 * (mu : ℝ) ^ ((2 : ℝ) / 3)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul_mu :
              (mu : ℝ) ^ ((1 : ℝ) / 3) * (mu : ℝ) ^ ((2 : ℝ) / 3) = (mu : ℝ) := by
            rw [← Real.rpow_add hmu_pos]; norm_num
          have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (q : ℝ))).mp hdrop_r
          calc (mu : ℝ) ^ ((1 : ℝ) / 3) * (3 * (mu : ℝ) ^ ((2 : ℝ) / 3))
              = 3 * ((mu : ℝ) ^ ((1 : ℝ) / 3) * (mu : ℝ) ^ ((2 : ℝ) / 3)) := by ring
            _ = 3 * (mu : ℝ) := by rw [hmul_mu]
            _ ≤ 3 * (((mu : ℝ) - (f i : ℝ)) * (2 * (q : ℝ))) := by linarith
            _ = ((mu : ℝ) - (f i : ℝ)) * (6 * (q : ℝ)) := by ring
        exact h1.trans hcbrt
      unfold diam2H
      rw [← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hdiff : Ecut ≤
          (diam2C q : ℝ) * ((mu : ℝ) ^ ((1 : ℝ) / 3) - (f i : ℝ) ^ ((1 : ℝ) / 3)) *
            (L : ℝ) ^ 2 := by
        calc Ecut = (6 * (q : ℝ) * ((diam2C4 q : ℝ) + 3)) *
                ((mu : ℝ) ^ ((1 : ℝ) / 3) / (6 * (q : ℝ))) * (L : ℝ) ^ 2 := by
              have hq0 : (q : ℝ) ≠ 0 := by positivity
              dsimp [Ecut]; field_simp
          _ ≤ (diam2C q : ℝ) * ((mu : ℝ) ^ ((1 : ℝ) / 3) - (f i : ℝ) ^ ((1 : ℝ) / 3)) *
                (L : ℝ) ^ 2 := by gcongr
      linarith
  have hH_pos : (0 : ℝ) < diam2H q L mu := by unfold diam2H; positivity
  have hsum_le : ∑ i : Fin (B ^ (2 * k + 1)), diam2H q L (f i) ≤
      (1 / 2 : ℝ) * diam2H q L mu := by
    calc ∑ i : Fin (B ^ (2 * k + 1)), diam2H q L (f i)
        ≤ ∑ _i : Fin (B ^ (2 * k + 1)), (diam2H q L mu * (2 : ℝ) ^ (-Ecut)) :=
          Finset.sum_le_sum fun i _ => hterm_le i
      _ = ((B ^ (2 * k + 1) : ℕ) : ℝ) * (diam2H q L mu * (2 : ℝ) ^ (-Ecut)) := by simp
      _ ≤ (2 : ℝ) ^ ((diam2C4 q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2) *
            (diam2H q L mu * (2 : ℝ) ^ (-Ecut)) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = diam2H q L mu * (2 : ℝ) ^ (-3 * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2) := by
          rw [mul_left_comm, ← Real.rpow_add (by norm_num)]
          congr 2; dsimp [Ecut]; ring
      _ ≤ diam2H q L mu * (2 : ℝ) ^ ((-1 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)) hH_pos.le
      _ = (1 / 2 : ℝ) * diam2H q L mu := by norm_num; ring
  have hH_ge2 : (2 : ℝ) ≤ diam2H q L mu := by
    unfold diam2H
    have hexp : (1 : ℝ) ≤ (diam2C q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) * (L : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ (diam2C q : ℝ) := by
        have : 1 ≤ diam2C q := by unfold diam2C; nlinarith
        exact_mod_cast this
      have hprod1 : (1 : ℝ) ≤ (diam2C q : ℝ) * (mu : ℝ) ^ ((1 : ℝ) / 3) := by nlinarith
      nlinarith
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  linarith

/-- Concrete fuel upper bound `2 * diam2H q L n ≤ 2 ^ diam2FuelExp q n` for
`L = max 2 (n + 4).size`. -/
theorem two_mul_diam2H_le_pow_fuelExp (q n : ℕ) :
    2 * diam2H q (max 2 (n + 4).size) n ≤ (2 : ℝ) ^ (diam2FuelExp q n) := by
  set L := max 2 (n + 4).size
  have hL_eq : (if 2 ≤ (n + 4).size then (n + 4).size else 2) = L := by
    simp only [L, Nat.max_def]
  have hH_le :
      diam2H q L n ≤ (2 : ℝ) ^ ((diam2C q * cbrtCeil n * (L * L) : ℕ) : ℝ) := by
    unfold diam2H
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hc : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (cbrtCeil n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · simp [h0]
      · exact (cbrtCeil_rpow_bounds hpos).1
    push_cast
    have hLsq : (L : ℝ) * (L : ℝ) = (L : ℝ) ^ 2 := (sq (L : ℝ)).symm
    rw [hLsq]
    gcongr
  calc 2 * diam2H q L n
      ≤ 2 * (2 : ℝ) ^ ((diam2C q * cbrtCeil n * (L * L) : ℕ) : ℝ) := by gcongr
    _ = (2 : ℝ) ^ (diam2C q * cbrtCeil n * (L * L) + 1) := by
        rw [Real.rpow_natCast, pow_succ']
    _ ≤ (2 : ℝ) ^ (diam2FuelExp q n) := by
        refine pow_le_pow_right₀ (by norm_num) ?_
        unfold diam2FuelExp; dsimp only; rw [hL_eq]; omega

end Diam2Recurrence

end Papers.arxiv_2104_13860
