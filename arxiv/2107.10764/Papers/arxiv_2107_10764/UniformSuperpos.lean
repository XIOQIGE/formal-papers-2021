module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naixu Guo, Kosuke Mitarai, Keisuke Fujii,
   "Nonlinear transformation of complex amplitudes via quantum singular value transformation",
   arXiv:2107.10764, https://arxiv.org/abs/2107.10764. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10764.GatePrimitives
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Zero-Ancilla Uniform Superposition Preparation

This module constructs an explicit elementary 1- and 2-qubit quantum circuit with zero ancillas
and at most `2 * n` gates preparing the uniform superposition `N⁻¹/² ∑_{k < N} |k⟩` for any
`1 ≤ N ≤ 2 ^ n` (used in Theorem 4 `main.tex:246-251` to initialize the address register `ad`).

## Main definitions

* `Papers.«arxiv-2107.10764».uniformSuperposCircuit`: explicit `OracleCircuit k n` preparing
  `N⁻¹/² ∑_{k < N} |natToBits n k⟩` from `|0^n⟩`.

## Main results

* `Papers.«arxiv-2107.10764».elemCount_uniformSuperposCircuit`: uses at most `2 * n` elementary
  1- and 2-qubit gates.
* `Papers.«arxiv-2107.10764».eval_uniformSuperposCircuit`: exact state-preparation identity.
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset

/-! ### Binary Bit Decomposition Helpers -/

/-- Set bit positions of `N` below `m` in strictly descending order. -/
private def setBitsDesc (N : ℕ) : (m : ℕ) → List ℕ
  | 0 => []
  | m + 1 => if N.testBit m then m :: setBitsDesc N m else setBitsDesc N m

private theorem mem_setBitsDesc {N m i : ℕ} :
    i ∈ setBitsDesc N m ↔ i < m ∧ N.testBit i = true := by
  induction m with
  | zero => simp [setBitsDesc]
  | succ m ih =>
    simp only [setBitsDesc]
    split_ifs with h
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨hlt, ht⟩)
        · exact ⟨Nat.lt_succ_self i, h⟩
        · exact ⟨Nat.lt_succ_of_lt hlt, ht⟩
      · rintro ⟨hlt, ht⟩
        rcases Nat.lt_succ_iff.mp hlt |>.eq_or_lt with rfl | hlt'
        · exact Or.inl rfl
        · exact Or.inr ⟨hlt', ht⟩
    · simp only [ih]
      constructor
      · rintro ⟨hlt, ht⟩; exact ⟨Nat.lt_succ_of_lt hlt, ht⟩
      · rintro ⟨hlt, ht⟩
        rcases Nat.lt_succ_iff.mp hlt |>.eq_or_lt with rfl | hlt'
        · exact absurd ht h
        · exact ⟨hlt', ht⟩

private theorem setBitsDesc_pairwise_gt (N m : ℕ) : (setBitsDesc N m).Pairwise (· > ·) := by
  induction m with
  | zero => simp [setBitsDesc]
  | succ m ih =>
    simp only [setBitsDesc]
    split_ifs with h
    · refine List.pairwise_cons.mpr ⟨fun a ha ↦ (mem_setBitsDesc.mp ha).1, ih⟩
    · exact ih

private theorem setBitsDesc_length_le (N m : ℕ) : (setBitsDesc N m).length ≤ m := by
  induction m with
  | zero => simp [setBitsDesc]
  | succ m ih =>
    simp only [setBitsDesc]
    split_ifs
    · simp only [List.length_cons]; omega
    · omega

private theorem setBitsDesc_sum_pow (N m : ℕ) (hN : N < 2 ^ m) :
    ((setBitsDesc N m).map (2 ^ ·)).sum = N := by
  have h1 : ((setBitsDesc N m).map (2 ^ ·)).sum =
      ∑ i : Fin m, if N.testBit i.1 then 2 ^ i.1 else 0 := by
    clear hN
    induction m with
    | zero => simp [setBitsDesc]
    | succ m ih =>
      simp only [setBitsDesc, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      split_ifs with h
      · simp only [List.map_cons, List.sum_cons, ih, add_comm]
      · simp only [ih, add_zero]
  rw [h1]
  calc ∑ i : Fin m, (if N.testBit i.1 = true then 2 ^ i.1 else 0)
      = bitsToNat (natToBits m N) := by
          rw [bitsToNat_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [natToBits_apply]
    _ = N := bitsToNat_natToBits hN

private theorem setBitsDesc_ne_nil {N m : ℕ} (hN0 : 0 < N) (hN : N < 2 ^ m) :
    setBitsDesc N m ≠ [] := by
  intro h
  have hsum := setBitsDesc_sum_pow N m hN
  rw [h] at hsum
  simp at hsum
  omega

/-- Sum of `2 ^ a` over a list `l : List ℕ`. -/
private def powSum (l : List ℕ) : ℕ :=
  (l.map (2 ^ ·)).sum

private theorem powSum_pos_of_ne_nil {l : List ℕ} (hl : l ≠ []) : 0 < powSum l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a t =>
    simp only [powSum, List.map_cons, List.sum_cons]
    have : 0 < 2 ^ a := Nat.two_pow_pos a
    omega

/-- Prefix bitstring whose bits are `true` at positions in `pref` and `false` elsewhere. -/
private def prefixBits (n : ℕ) (pref : List ℕ) : Fin n → Bool :=
  fun i ↦ decide (i.1 ∈ pref)

private theorem prefixBits_eq_false {n : ℕ} {pref : List ℕ} {i : Fin n} (hi : i.1 ∉ pref) :
    prefixBits n pref i = false := by
  simp [prefixBits, hi]

private theorem prefixBits_eq_true {n : ℕ} {pref : List ℕ} {i : Fin n} (hi : i.1 ∈ pref) :
    prefixBits n pref i = true := by
  simp [prefixBits, hi]

private theorem update_prefixBits_true {n : ℕ} (pref : List ℕ) (w : Fin n) :
    Function.update (prefixBits n pref) w true = prefixBits n (w.1 :: pref) := by
  ext j
  by_cases h : j = w
  · subst h; simp [prefixBits]
  · have hv : j.1 ≠ w.1 := fun heq ↦ h (Fin.ext heq)
    simp [Function.update, h, prefixBits, hv]

private theorem update_prefixBits_false {n : ℕ} {pref : List ℕ} {w : Fin n} (hw : w.1 ∉ pref) :
    Function.update (prefixBits n pref) w false = prefixBits n pref := by
  ext j
  by_cases h : j = w
  · subst h; simp [prefixBits, hw]
  · simp [Function.update, h]

/-! ### Pass 1: Rotation Cascade on Set Bits -/

/-- Helper proving `a ^ 2 + b ^ 2 = 1` for the square-root rotation angles `√(u / (u + v))` and
`√(v / (u + v))` with `u, v : ℕ` and `0 < u + v`. -/
private theorem sqrt_ratio_sq_add_sq (u v : ℕ) (hpos : 0 < u + v) :
    (Real.sqrt ((u : ℝ) / ((u + v : ℕ) : ℝ))) ^ 2 +
      (Real.sqrt ((v : ℝ) / ((u + v : ℕ) : ℝ))) ^ 2 = 1 := by
  have hden : (0 : ℝ) < ((u + v : ℕ) : ℝ) := by exact_mod_cast hpos
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast at hden ⊢
  have hne : (u : ℝ) + (v : ℝ) ≠ 0 := by linarith
  field_simp [hne]

/-- Pass 1 rotation cascade: given a strictly descending list `bits` of set-bit positions `< n`,
an optional previous control wire `prev` (which is `> every element of bits`), builds the
elementary circuit of length `bits.length - 1` splitting amplitude across the prefix branches. -/
private noncomputable def uniformRotPass {k n : ℕ} (prev : Option (Fin n)) :
    (bits : List ℕ) → (hbd : ∀ a ∈ bits, a < n) → OracleCircuit k n
  | [], _ => []
  | [_], _ => []
  | a :: b :: rest, hbd =>
      let u := 2 ^ a
      let v := powSum (b :: rest)
      let hpos : 0 < u + v := by
        have : 0 < 2 ^ a := Nat.two_pow_pos a
        omega
      let ry := gateRy (Real.sqrt ((u : ℝ) / ((u + v : ℕ) : ℝ)))
        (Real.sqrt ((v : ℝ) / ((u + v : ℕ) : ℝ))) (sqrt_ratio_sq_add_sq u v hpos)
      let wa : Fin n := ⟨a, hbd a List.mem_cons_self⟩
      let g : OracleOp k n := match prev with
        | none => elemGate1 ry wa
        | some p =>
            if hne : p ≠ wa then elemGate2 (ctrl1Gate ry) p wa hne
            else elemGate1 ry wa
      g :: uniformRotPass (some wa) (b :: rest) (fun x hx ↦ hbd x (List.mem_cons_of_mem _ hx))

private theorem cost_uniformRotPass {k n : ℕ} (cost : OracleCircuit k n → ℕ) (step : ℕ)
    (h0 : cost [] = 0)
    (h1 : ∀ (V : Gate 1) (w : Fin n) (C : OracleCircuit k n),
      cost (elemGate1 V w :: C) = step + cost C)
    (h2 : ∀ (V : Gate 2) (w₁ w₂ : Fin n) (hne : w₁ ≠ w₂) (C : OracleCircuit k n),
      cost (elemGate2 V w₁ w₂ hne :: C) = step + cost C)
    (prev : Option (Fin n)) (bits : List ℕ) (hbd : ∀ a ∈ bits, a < n) :
    cost (uniformRotPass (k := k) prev bits hbd) = step * (bits.length - 1) := by
  induction bits generalizing prev with
  | nil => simp [uniformRotPass, h0]
  | cons a tail ih =>
    cases tail with
    | nil => simp [uniformRotPass, h0]
    | cons b rest =>
      simp only [uniformRotPass]
      have htail := ih (some ⟨a, hbd a List.mem_cons_self⟩)
        (fun x hx ↦ hbd x (List.mem_cons_of_mem _ hx))
      cases prev with
      | none =>
        dsimp only
        rw [h1, htail]
        simp only [List.length_cons, Nat.add_sub_cancel]
        ring
      | some p =>
        dsimp only
        split_ifs
        · rw [h2, htail]; simp only [List.length_cons, Nat.add_sub_cancel]; ring
        · rw [h1, htail]; simp only [List.length_cons, Nat.add_sub_cancel]; ring

private theorem elemCount_uniformRotPass {k n : ℕ} (prev : Option (Fin n))
    (bits : List ℕ) (hbd : ∀ a ∈ bits, a < n) :
    OracleCircuit.elemCount (uniformRotPass (k := k) prev bits hbd) = bits.length - 1 := by
  simpa using cost_uniformRotPass OracleCircuit.elemCount 1 OracleCircuit.elemCount_nil
    (fun V w C ↦ by simp [elemCount_cons_elemGate1, add_comm])
    (fun V w₁ w₂ hne C ↦ by simp [elemCount_cons_elemGate2, add_comm]) prev bits hbd

private theorem oracleCount_uniformRotPass {k n : ℕ} (prev : Option (Fin n))
    (bits : List ℕ) (hbd : ∀ a ∈ bits, a < n) :
    OracleCircuit.oracleCount (uniformRotPass (k := k) prev bits hbd) = 0 := by
  simpa using cost_uniformRotPass OracleCircuit.oracleCount 0 OracleCircuit.oracleCount_nil
    (fun V w C ↦ by simp) (fun V w₁ w₂ hne C ↦ by simp) prev bits hbd

private theorem ctrlOracleCount_uniformRotPass {k n : ℕ} (prev : Option (Fin n))
    (bits : List ℕ) (hbd : ∀ a ∈ bits, a < n) :
    OracleCircuit.ctrlOracleCount (uniformRotPass (k := k) prev bits hbd) = 0 := by
  simpa using cost_uniformRotPass OracleCircuit.ctrlOracleCount 0 OracleCircuit.ctrlOracleCount_nil
    (fun V w C ↦ by simp) (fun V w₁ w₂ hne C ↦ by simp) prev bits hbd

/-- State produced by `uniformRotPass` starting from `ket (prefixBits n pref)`. -/
private noncomputable def branchSum (n : ℕ) (pref : List ℕ) : List ℕ → Qubits n
  | [] => 0
  | a :: rest =>
      ((Real.sqrt (2 ^ a : ℝ) : ℂ) • ket (prefixBits n pref)) +
        branchSum n (a :: pref) rest

/-- Every gate in `uniformRotPass (some p) bits hbd` fixes `ket x` whenever `x p = false` and
`x a = false` for all `a ∈ bits` (since the first gate is controlled on `p = true` and subsequent
gates are controlled on earlier elements of `bits`). -/
private theorem eval_uniformRotPass_some_inactive {k n : ℕ} (U : Gate k) (p : Fin n)
    (bits : List ℕ) (hbd : ∀ a ∈ bits, a < n) (hpair : bits.Pairwise (· > ·))
    (hp : ∀ a ∈ bits, a < p.1) (x : Fin n → Bool) (hxp : x p = false)
    (hx : ∀ a (ha : a ∈ bits), x ⟨a, hbd a ha⟩ = false) :
    (OracleCircuit.toCircuit U (uniformRotPass (some p) bits hbd)).eval (ket x) = ket x := by
  induction bits generalizing p with
  | nil => simp [uniformRotPass]
  | cons a tail ih =>
    cases tail with
    | nil => simp [uniformRotPass]
    | cons b rest =>
      have hne : p ≠ ⟨a, hbd a List.mem_cons_self⟩ := by
        intro h; have := hp a List.mem_cons_self; rw [h] at this; simp at this
      simp only [uniformRotPass, OracleCircuit.toCircuit_cons, Circuit.eval_cons]
      split_ifs
      · rw [toPlacedGate_elemGate2]
        simp only [PlacedGate.eval, PlacedGate.matrix]
        rw [eval_place_controlledGate1_ket, hxp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hpair' := (List.pairwise_cons.mp hpair).2
        have hgt : ∀ c ∈ b :: rest, c < a := (List.pairwise_cons.mp hpair).1
        exact ih ⟨a, hbd a List.mem_cons_self⟩
          (fun c hc ↦ hbd c (List.mem_cons_of_mem _ hc)) hpair' hgt
          (hx a List.mem_cons_self) (fun c hc ↦ hx c (List.mem_cons_of_mem _ hc))
      · contradiction

/-- Exact action of `uniformRotPass` on `ket (prefixBits n pref)`: prepares
`(powSum bits)⁻¹/² • branchSum n pref bits`. -/
private theorem eval_uniformRotPass_ket {k n : ℕ} (U : Gate k) (prev : Option (Fin n))
    (pref : List ℕ) (bits : List ℕ) (hbd : ∀ a ∈ bits, a < n) (hne : bits ≠ [])
    (hpair : bits.Pairwise (· > ·)) (hdisj : ∀ a ∈ bits, a ∉ pref)
    (hprev : ∀ p, prev = some p → p.1 ∈ pref ∧ ∀ a ∈ bits, a < p.1) :
    (OracleCircuit.toCircuit U (uniformRotPass prev bits hbd)).eval (ket (prefixBits n pref)) =
      (((Real.sqrt (powSum bits : ℝ))⁻¹ : ℝ) : ℂ) • branchSum n pref bits := by
  induction bits generalizing prev pref with
  | nil => exact absurd rfl hne
  | cons a tail ih =>
    cases tail with
    | nil =>
      simp only [uniformRotPass, OracleCircuit.toCircuit_nil, Circuit.eval_nil, branchSum,
        add_zero, powSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        smul_smul]
      have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ a) := Real.sqrt_pos.mpr (by positivity)
      have hmul : (((Real.sqrt ((2 ^ a : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt ((2 : ℝ) ^ a) : ℂ) =
          1 := by
        push_cast
        exact_mod_cast inv_mul_cancel₀ hpos.ne'
      rw [hmul, one_smul]
    | cons b rest =>
      set wa : Fin n := ⟨a, hbd a List.mem_cons_self⟩
      set u : ℕ := 2 ^ a
      set v : ℕ := powSum (b :: rest)
      have hpos_uv : 0 < u + v := by
        have : 0 < 2 ^ a := Nat.two_pow_pos a
        omega
      have huv_eq : powSum (a :: b :: rest) = u + v := by
        simp [powSum, u, v]
      have ha_not : a ∉ pref := hdisj a List.mem_cons_self
      have hwa_false : prefixBits n pref wa = false := prefixBits_eq_false ha_not
      have hfirst : (OracleCircuit.toCircuit U
          [match prev with
            | none => elemGate1 (gateRy (Real.sqrt ((u : ℝ) / ((u + v : ℕ) : ℝ)))
                (Real.sqrt ((v : ℝ) / ((u + v : ℕ) : ℝ))) (sqrt_ratio_sq_add_sq u v hpos_uv)) wa
            | some p =>
                if hne_pw : p ≠ wa then
                  elemGate2 (ctrl1Gate (gateRy (Real.sqrt ((u : ℝ) / ((u + v : ℕ) : ℝ)))
                    (Real.sqrt ((v : ℝ) / ((u + v : ℕ) : ℝ)))
                    (sqrt_ratio_sq_add_sq u v hpos_uv))) p wa hne_pw
                else elemGate1 (gateRy (Real.sqrt ((u : ℝ) / ((u + v : ℕ) : ℝ)))
                  (Real.sqrt ((v : ℝ) / ((u + v : ℕ) : ℝ)))
                  (sqrt_ratio_sq_add_sq u v hpos_uv)) wa]).eval (ket (prefixBits n pref)) =
          ((Real.sqrt ((u : ℝ) / ((u + v : ℕ) : ℝ)) : ℂ) • ket (prefixBits n pref)) +
          ((Real.sqrt ((v : ℝ) / ((u + v : ℕ) : ℝ)) : ℂ) • ket (prefixBits n (a :: pref))) := by
        have hry := eval_place_gateRy_ket_false wa (Real.sqrt ((u : ℝ) / ((u + v : ℕ) : ℝ)))
          (Real.sqrt ((v : ℝ) / ((u + v : ℕ) : ℝ))) (sqrt_ratio_sq_add_sq u v hpos_uv)
          (prefixBits n pref) hwa_false
        rw [update_prefixBits_false ha_not, update_prefixBits_true] at hry
        cases prev with
        | none =>
          simp only [OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil,
            toPlacedGate_elemGate1, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
            PlacedGate.matrix]
          exact hry
        | some p =>
          obtain ⟨hp_mem, hp_gt⟩ := hprev p rfl
          have hne_pw : p ≠ wa := by
            intro h; have := hp_gt a List.mem_cons_self; rw [h] at this; simp [wa] at this
          dsimp only
          split_ifs
          simp only [OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil,
            toPlacedGate_elemGate2, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
            PlacedGate.matrix]
          rw [eval_place_controlledGate1_ket, prefixBits_eq_true hp_mem]
          simp only [↓reduceIte]
          exact hry
      have hstep_split : uniformRotPass (k := k) prev (a :: b :: rest) hbd =
          [match prev with
            | none => elemGate1 (gateRy (Real.sqrt ((u : ℝ) / ((u + v : ℕ) : ℝ)))
                (Real.sqrt ((v : ℝ) / ((u + v : ℕ) : ℝ))) (sqrt_ratio_sq_add_sq u v hpos_uv)) wa
            | some p =>
                if hne_pw : p ≠ wa then
                  elemGate2 (ctrl1Gate (gateRy (Real.sqrt ((u : ℝ) / ((u + v : ℕ) : ℝ)))
                    (Real.sqrt ((v : ℝ) / ((u + v : ℕ) : ℝ)))
                    (sqrt_ratio_sq_add_sq u v hpos_uv))) p wa hne_pw
                else elemGate1 (gateRy (Real.sqrt ((u : ℝ) / ((u + v : ℕ) : ℝ)))
                  (Real.sqrt ((v : ℝ) / ((u + v : ℕ) : ℝ)))
                  (sqrt_ratio_sq_add_sq u v hpos_uv)) wa] ++
          uniformRotPass (some wa) (b :: rest) (fun x hx ↦ hbd x (List.mem_cons_of_mem _ hx)) := rfl
      rw [hstep_split, OracleCircuit.toCircuit_append, Circuit.eval_append, hfirst,
        map_add, map_smul, map_smul]
      have hpair' := (List.pairwise_cons.mp hpair).2
      have hgt : ∀ c ∈ b :: rest, c < a := (List.pairwise_cons.mp hpair).1
      have hinact := eval_uniformRotPass_some_inactive U wa (b :: rest)
        (fun x hx ↦ hbd x (List.mem_cons_of_mem _ hx)) hpair' hgt (prefixBits n pref)
        hwa_false (fun c hc ↦ prefixBits_eq_false (hdisj c (List.mem_cons_of_mem _ hc)))
      have hrec := ih (some wa) (a :: pref) (fun x hx ↦ hbd x (List.mem_cons_of_mem _ hx))
        (List.cons_ne_nil _ _) hpair'
        (fun c hc hmem ↦ by
          rcases List.mem_cons.mp hmem with rfl | hmem'
          · exact absurd (hgt c hc) (Nat.lt_irrefl _)
          · exact hdisj c (List.mem_cons_of_mem _ hc) hmem')
        (fun p hp ↦ by
          cases hp
          exact ⟨List.mem_cons_self, hgt⟩)
      rw [hinact, hrec, smul_smul, huv_eq]
      have hv_pos : (0 : ℝ) < (v : ℝ) := by
        exact_mod_cast powSum_pos_of_ne_nil (List.cons_ne_nil b rest)
      have hc1 : (Real.sqrt ((u : ℝ) / ((u + v : ℕ) : ℝ)) : ℂ) =
          (((Real.sqrt ((u + v : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * (Real.sqrt ((2 : ℝ) ^ a) : ℂ) := by
        norm_cast
        rw [Real.sqrt_div (by positivity), div_eq_inv_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hc2 : (Real.sqrt ((v : ℝ) / ((u + v : ℕ) : ℝ)) : ℂ) *
          (((Real.sqrt (v : ℝ))⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt ((u + v : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by
        norm_cast
        rw [Real.sqrt_div (by positivity), div_mul_eq_mul_div,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hv_pos).ne', one_div]
      rw [hc1, hc2]
      simp only [branchSum, smul_add, smul_smul]

/-! ### Pass 2: Controlled Hadamards on Lower Bits -/

/-- Find the smallest element of a descending list `bits` that is strictly greater than `m`,
returning `none` when `m` is strictly below every element of `bits` (so `H` should be
uncontrolled). -/
private def ctrlBitFor (m : ℕ) : List ℕ → Option ℕ
  | [] => none
  | [_] => none
  | a :: b :: rest => if b ≤ m then some a else ctrlBitFor m (b :: rest)

private theorem ctrlBitFor_spec {m : ℕ} {bits : List ℕ} (hpair : bits.Pairwise (· > ·))
    (hhead : ∀ a, bits.head? = some a → m < a) :
    match ctrlBitFor m bits with
    | none => ∀ a ∈ bits, m < a
    | some c => c ∈ bits ∧ m < c ∧ ∀ a ∈ bits, m < a ↔ c ≤ a := by
  induction bits with
  | nil => simp [ctrlBitFor]
  | cons a tail ih =>
    cases tail with
    | nil =>
      simp only [ctrlBitFor, List.mem_singleton]
      intro x hx
      subst hx
      exact hhead x rfl
    | cons b rest =>
      simp only [ctrlBitFor]
      have hma : m < a := hhead a rfl
      have hgt : ∀ x ∈ b :: rest, x < a := (List.pairwise_cons.mp hpair).1
      have hpair' := (List.pairwise_cons.mp hpair).2
      by_cases hbm : b ≤ m
      · simp only [hbm, ↓reduceIte]
        refine ⟨List.mem_cons_self, hma, fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨fun _ ↦ le_rfl, fun _ ↦ hma⟩
        · have hxa : x < a := hgt x hx'
          have hxb : x ≤ b := by
            rcases List.mem_cons.mp hx' with rfl | hx''
            · exact le_rfl
            · exact Nat.le_of_lt ((List.pairwise_cons.mp hpair').1 x hx'')
          constructor
          · intro hmx; omega
          · intro hax; omega
      · simp only [hbm, ↓reduceIte]
        have hmb : m < b := Nat.lt_of_not_le hbm
        have hrec := ih hpair' (fun x hx ↦ by cases hx; exact hmb)
        cases hcb : ctrlBitFor m (b :: rest) with
        | none =>
          rw [hcb] at hrec
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hma
          · exact hrec x hx'
        | some c =>
          rw [hcb] at hrec
          obtain ⟨hc_mem, hmc, hc_iff⟩ := hrec
          have hca : c < a := hgt c hc_mem
          refine ⟨List.mem_cons_of_mem _ hc_mem, hmc, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact ⟨fun _ ↦ Nat.le_of_lt hca, fun _ ↦ hma⟩
          · exact hc_iff x hx'

/-- Single step of Pass 2 on wire `m < a₀`: uncontrolled `H(m)` if `ctrlBitFor m bits = none`, or
`0`-controlled `H` controlled on `c` targeting `m` if `ctrlBitFor m bits = some c`. -/
private noncomputable def uniformHadStep {k n : ℕ} (bits : List ℕ) (m : Fin n) : OracleOp k n :=
  match ctrlBitFor m.1 bits with
  | none => elemGate1 Gate.hadamard m
  | some c =>
      if h : c < n ∧ c ≠ m.1 then
        elemGate2 (ctrl0Gate Gate.hadamard) ⟨c, h.1⟩ m (fun heq ↦ h.2 (congrArg Fin.val heq))
      else elemGate1 Gate.hadamard m

/-- Pass 2 circuit: applies `uniformHadStep` for `m = 0, 1, ..., limit - 1` in ascending order. -/
private noncomputable def uniformHadPass {k n : ℕ} (bits : List ℕ) :
    (limit : ℕ) → (hlim : limit ≤ n) → OracleCircuit k n
  | 0, _ => []
  | m + 1, hlim =>
      uniformHadPass bits m (by omega) ++ [uniformHadStep bits ⟨m, by omega⟩]

private theorem elemCount_uniformHadPass {k n : ℕ} (bits : List ℕ)
    (limit : ℕ) (hlim : limit ≤ n) :
    OracleCircuit.elemCount (uniformHadPass (k := k) bits limit hlim) = limit := by
  induction limit with
  | zero => simp [uniformHadPass]
  | succ m ih =>
    simp only [uniformHadPass, OracleCircuit.elemCount_append, ih (by omega), uniformHadStep]
    cases ctrlBitFor m bits with
    | none => dsimp only; simp
    | some c => dsimp only; split_ifs <;> simp

private theorem oracleCount_uniformHadPass {k n : ℕ} (bits : List ℕ)
    (limit : ℕ) (hlim : limit ≤ n) :
    OracleCircuit.oracleCount (uniformHadPass (k := k) bits limit hlim) = 0 := by
  induction limit with
  | zero => simp [uniformHadPass]
  | succ m ih =>
    simp only [uniformHadPass, OracleCircuit.oracleCount_append, ih (by omega), uniformHadStep]
    cases ctrlBitFor m bits with
    | none => dsimp only; simp
    | some c => dsimp only; split_ifs <;> simp

private theorem ctrlOracleCount_uniformHadPass {k n : ℕ} (bits : List ℕ)
    (limit : ℕ) (hlim : limit ≤ n) :
    OracleCircuit.ctrlOracleCount (uniformHadPass (k := k) bits limit hlim) = 0 := by
  induction limit with
  | zero => simp [uniformHadPass]
  | succ m ih =>
    simp only [uniformHadPass, OracleCircuit.ctrlOracleCount_append, ih (by omega), uniformHadStep]
    cases ctrlBitFor m bits with
    | none => dsimp only; simp
    | some c => dsimp only; split_ifs <;> simp

/-- Equal-amplitude superposition over all bitstrings agreeing with `base` on all positions `≥ d`
(assuming `base j = false` for `j < d`). -/
private noncomputable def lowerUnifState (n : ℕ) (base : Fin n → Bool) (d : ℕ) : Qubits n :=
  (((Real.sqrt (2 ^ d : ℝ))⁻¹ : ℝ) : ℂ) •
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ j : Fin n, d ≤ j.1 → x j = base j), ket x

private theorem lowerUnifState_zero (n : ℕ) (base : Fin n → Bool) :
    lowerUnifState n base 0 = ket base := by
  simp only [lowerUnifState, pow_zero, Real.sqrt_one, inv_one, Complex.ofReal_one, one_smul]
  have hfilt : Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ j : Fin n, 0 ≤ j.1 → x j = base j) =
      {base} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Nat.zero_le,
      forall_const]
    exact ⟨fun h ↦ funext h, fun h j ↦ h ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton]

/-- Applying `H` on wire `m` (when `base m = false`) increments `lowerUnifState n base m` to
`lowerUnifState n base (m + 1)`. -/
private theorem eval_hadamard_lowerUnifState {n : ℕ} (base : Fin n → Bool) (m : Fin n)
    (hbm : base m = false) :
    unitaryEquiv (place (wire1 m) Gate.hadamard) (lowerUnifState n base m.1) =
      lowerUnifState n base (m.1 + 1) := by
  simp only [lowerUnifState, map_smul, map_sum]
  have hstep :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ j : Fin n, m.1 ≤ j.1 → x j = base j),
        unitaryEquiv (place (wire1 m) Gate.hadamard) (ket x) =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        ∑ y ∈ Finset.univ.filter
          (fun y : Fin n → Bool ↦ ∀ j : Fin n, m.1 + 1 ≤ j.1 → y j = base j), ket y := by
    have hact : ∀ x ∈ Finset.univ.filter
        (fun x : Fin n → Bool ↦ ∀ j : Fin n, m.1 ≤ j.1 → x j = base j),
        unitaryEquiv (place (wire1 m) Gate.hadamard) (ket x) =
          ((Real.sqrt 2 : ℂ)⁻¹) •
            (ket (Function.update x m false) + ket (Function.update x m true)) := by
      intro x hx
      have hxm : x m = false := by
        rw [(Finset.mem_filter.mp hx).2 m le_rfl, hbm]
      rw [eval_place_hadamard_ket, hxm]
      simp [smul_add]
    rw [Finset.sum_congr rfl hact, ← Finset.smul_sum, Finset.sum_add_distrib]
    congr 1
    set S₀ := Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ j : Fin n, m.1 ≤ j.1 → x j = base j)
    set S₁ := Finset.univ.filter (fun y : Fin n → Bool ↦ ∀ j : Fin n, m.1 + 1 ≤ j.1 → y j = base j)
    have hpart : S₁ = S₁.filter (fun y ↦ y m = false) ∪ S₁.filter (fun y ↦ y m = true) := by
      ext y; simp only [Finset.mem_union, Finset.mem_filter]; cases y m <;> simp
    have hdisj : Disjoint (S₁.filter (fun y ↦ y m = false)) (S₁.filter (fun y ↦ y m = true)) := by
      rw [Finset.disjoint_left]; intro y h1 h2
      simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; cases h2.2
    rw [hpart, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_bij (fun x _ ↦ Function.update x m false) ?_ ?_ ?_ ?_
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self, and_true]
        intro j hj
        have hne : j ≠ m := fun h ↦ by subst h; omega
        simp [Function.update, hne, hx' j (by omega)]
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Finset.mem_filter.mp hx₁).2 m le_rfl
        have h2 := (Finset.mem_filter.mp hx₂).2 m le_rfl
        ext j
        by_cases hjm : j = m
        · subst hjm; rw [h1, h2]
        · have := congrFun heq j; simpa [Function.update, hjm] using this
      · intro y hy
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨y, ?_, ?_⟩
        · simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj
          rcases Nat.eq_or_lt_of_le hj with hjm | hlt
          · have : j = m := Fin.ext hjm.symm
            subst this; rw [hy.2, hbm]
          · exact hy.1 j hlt
        · ext j; by_cases hjm : j = m
          · subst hjm; simp [hy.2]
          · simp [Function.update, hjm]
      · intro x _; rfl
    · refine Finset.sum_bij (fun x _ ↦ Function.update x m true) ?_ ?_ ?_ ?_
      · intro x hx
        have hx' := (Finset.mem_filter.mp hx).2
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self, and_true]
        intro j hj
        have hne : j ≠ m := fun h ↦ by subst h; omega
        simp [Function.update, hne, hx' j (by omega)]
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 := (Finset.mem_filter.mp hx₁).2 m le_rfl
        have h2 := (Finset.mem_filter.mp hx₂).2 m le_rfl
        ext j
        by_cases hjm : j = m
        · subst hjm; rw [h1, h2]
        · have := congrFun heq j; simpa [Function.update, hjm] using this
      · intro y hy
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨Function.update y m false, ?_, ?_⟩
        · simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
          intro j hj
          rcases Nat.eq_or_lt_of_le hj with hjm | hlt
          · have : j = m := Fin.ext hjm.symm
            subst this; simp [hbm]
          · have hne : j ≠ m := fun h ↦ by subst h; omega
            simp [Function.update, hne, hy.1 j hlt]
        · ext j; by_cases hjm : j = m
          · subst hjm; simp [hy.2]
          · simp [Function.update, hjm]
      · intro x _; rfl
  rw [hstep, smul_smul]
  congr 1
  have hsq : Real.sqrt (2 ^ (m.1 + 1) : ℝ) = Real.sqrt (2 ^ m.1 : ℝ) * Real.sqrt 2 := by
    rw [pow_succ, Real.sqrt_mul (by positivity)]
  rw [hsq, mul_inv]
  push_cast
  rfl

/-- Applying `uniformHadPass bits hbd limit hlim` to a single prefix basis state
`ket (prefixBits n pref)` where `pref` consists of all elements of `bits` strictly greater than `a`
produces `lowerUnifState n (prefixBits n pref) (min a limit)`. -/
private theorem eval_uniformHadPass_prefix {k n : ℕ} (U : Gate k)
    (bits : List ℕ) (hbd : ∀ x ∈ bits, x < n) (hpair : bits.Pairwise (· > ·))
    (a : ℕ) (ha : a ∈ bits) (pref : List ℕ)
    (hpref : ∀ x, x ∈ pref ↔ x ∈ bits ∧ a < x)
    (limit : ℕ) (hlim : limit ≤ n) (hlim_head : ∀ h0, bits.head? = some h0 → limit ≤ h0) :
    (OracleCircuit.toCircuit U (uniformHadPass bits limit hlim)).eval
      (ket (prefixBits n pref)) = lowerUnifState n (prefixBits n pref) (min a limit) := by
  induction limit with
  | zero =>
    simp [uniformHadPass, lowerUnifState_zero]
  | succ m ih =>
    have hlim' : m ≤ n := by omega
    have hlim_head' : ∀ h0, bits.head? = some h0 → m ≤ h0 := fun h0 hh ↦ by
      have := hlim_head h0 hh; omega
    simp only [uniformHadPass, OracleCircuit.toCircuit_append, Circuit.eval_append,
      ih hlim' hlim_head']
    set wm : Fin n := ⟨m, by omega⟩
    have hm_head : ∀ h0, bits.head? = some h0 → m < h0 := fun h0 hh ↦ by
      have := hlim_head h0 hh; omega
    have hspec := ctrlBitFor_spec (m := m) hpair hm_head
    simp only [uniformHadStep]
    cases hcb : ctrlBitFor m bits with
    | none =>
      rw [hcb] at hspec
      have hma : m < a := hspec a ha
      have hmin1 : min a m = m := Nat.min_eq_right (Nat.le_of_lt hma)
      have hmin2 : min a (m + 1) = m + 1 := Nat.min_eq_right hma
      rw [hmin1, hmin2]
      have hbm : prefixBits n pref wm = false := by
        apply prefixBits_eq_false
        intro hmem
        have := (hpref m).mp hmem
        omega
      dsimp only
      simp only [OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil, toPlacedGate_elemGate1,
        Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, PlacedGate.matrix]
      exact eval_hadamard_lowerUnifState (prefixBits n pref) wm hbm
    | some c =>
      rw [hcb] at hspec
      obtain ⟨hc_mem, hmc, hc_iff⟩ := hspec
      have hcn : c < n := hbd c hc_mem
      have hne_cm : c ≠ m := by omega
      have hcond : c < n ∧ c ≠ wm.1 := ⟨hcn, hne_cm⟩
      dsimp only
      split_ifs
      simp only [OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil,
        toPlacedGate_elemGate2, Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval,
        PlacedGate.matrix]
      set wc : Fin n := ⟨c, hcn⟩
      by_cases hma : m < a
      · have hmin1 : min a m = m := Nat.min_eq_right (Nat.le_of_lt hma)
        have hmin2 : min a (m + 1) = m + 1 := Nat.min_eq_right hma
        rw [hmin1, hmin2]
        have hca : c ≤ a := (hc_iff a ha).mp hma
        have hc_not_pref : c ∉ pref := fun hmem ↦ by
          have := (hpref c).mp hmem; omega
        have hbm : prefixBits n pref wm = false := by
          apply prefixBits_eq_false
          intro hmem
          have := (hpref m).mp hmem; omega
        have hctrl_on : ∀ x ∈ Finset.univ.filter
            (fun x : Fin n → Bool ↦ ∀ j : Fin n, m ≤ j.1 → x j = prefixBits n pref j),
            unitaryEquiv (place (wire2 wc wm (fun heq ↦ hne_cm (congrArg Fin.val heq)))
              (ctrl0Gate Gate.hadamard)) (ket x) =
              unitaryEquiv (place (wire1 wm) Gate.hadamard) (ket x) := by
          intro x hx
          have hxc : x wc = false := by
            rw [(Finset.mem_filter.mp hx).2 wc (Nat.le_of_lt hmc)]
            exact prefixBits_eq_false hc_not_pref
          rw [eval_place_controlledGate1_ket, hxc]
          simp
        have hact : unitaryEquiv (place (wire2 wc wm (fun heq ↦ hne_cm (congrArg Fin.val heq)))
            (ctrl0Gate Gate.hadamard)) (lowerUnifState n (prefixBits n pref) m) =
            unitaryEquiv (place (wire1 wm) Gate.hadamard)
              (lowerUnifState n (prefixBits n pref) m) := by
          simp only [lowerUnifState, map_smul, map_sum]
          congr 1
          exact Finset.sum_congr rfl hctrl_on
        rw [hact]
        exact eval_hadamard_lowerUnifState (prefixBits n pref) wm hbm
      · have ham : a ≤ m := Nat.le_of_not_lt hma
        have hmin1 : min a m = a := Nat.min_eq_left ham
        have hmin2 : min a (m + 1) = a := Nat.min_eq_left (by omega)
        rw [hmin1, hmin2]
        have hac : a < c := by omega
        have hc_pref : c ∈ pref := (hpref c).mpr ⟨hc_mem, hac⟩
        simp only [lowerUnifState, map_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxc : x wc = true := by
          rw [(Finset.mem_filter.mp hx).2 wc (by dsimp [wc]; omega)]
          exact prefixBits_eq_true hc_pref
        rw [eval_place_controlledGate1_ket, hxc]
        simp

/-! ### Combining Pass 1 and Pass 2 and Lexicographic Binary Partition -/

/-- Lexicographic characterization of `<` on `bitsToNat` for `n`-bit strings. -/
private theorem bitsToNat_lt_iff {n : ℕ} (x y : Fin n → Bool) :
    bitsToNat x < bitsToNat y ↔
      ∃ a : Fin n, x a = false ∧ y a = true ∧ ∀ j : Fin n, a.1 < j.1 → x j = y j := by
  induction n with
  | zero =>
    simp only [bitsToNat_eq, Finset.univ_eq_empty, Finset.sum_empty, lt_self_iff_false, false_iff,
      not_exists]
    intro a; exact Fin.elim0 a
  | succ m ih =>
    set x' : Fin m → Bool := fun i ↦ x i.castSucc
    set y' : Fin m → Bool := fun i ↦ y i.castSucc
    have hx_split : bitsToNat x = bitsToNat x' + (if x (Fin.last m) then 2 ^ m else 0) := by
      simp [bitsToNat_eq, x', Fin.sum_univ_castSucc]
    have hy_split : bitsToNat y = bitsToNat y' + (if y (Fin.last m) then 2 ^ m else 0) := by
      simp [bitsToNat_eq, y', Fin.sum_univ_castSucc]
    have hx'_lt : bitsToNat x' < 2 ^ m := bitsToNat_lt x'
    have hy'_lt : bitsToNat y' < 2 ^ m := bitsToNat_lt y'
    cases hxm : x (Fin.last m) <;> cases hym : y (Fin.last m)
    · rw [hx_split, hy_split, hxm, hym]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih x' y']
      constructor
      · rintro ⟨a, hxa, hya, hhi⟩
        refine ⟨a.castSucc, hxa, hya, fun j hj ↦ ?_⟩
        refine Fin.lastCases ?_ (fun i hi ↦ hhi i hi) j hj
        · intro _; rw [hxm, hym]
      · rintro ⟨a, hxa, hya, hhi⟩
        refine Fin.lastCases ?_ (fun i hxi hyi hhi' ↦ ⟨i, hxi, hyi, fun j hj ↦ hhi' j.castSucc hj⟩)
          a hxa hya hhi
        · intro _ h; rw [hym] at h; cases h
    · rw [hx_split, hy_split, hxm, hym]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor
      · intro _
        refine ⟨Fin.last m, hxm, hym, fun j hj ↦ ?_⟩
        exact absurd hj (Nat.not_lt.mpr (Nat.le_of_lt_succ j.2))
      · intro _; omega
    · rw [hx_split, hy_split, hxm, hym]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      constructor
      · intro h; omega
      · rintro ⟨a, hxa, hya, hhi⟩
        refine Fin.lastCases ?_ (fun i _ _ hhi' ↦ ?_) a hxa hya hhi
        · intro h _; rw [hxm] at h; cases h
        · have heq := hhi' (Fin.last m) i.2
          rw [hxm, hym] at heq; cases heq
    · rw [hx_split, hy_split, hxm, hym]
      simp only [↓reduceIte, add_lt_add_iff_right, ih x' y']
      constructor
      · rintro ⟨a, hxa, hya, hhi⟩
        refine ⟨a.castSucc, hxa, hya, fun j hj ↦ ?_⟩
        refine Fin.lastCases ?_ (fun i hi ↦ hhi i hi) j hj
        · intro _; rw [hxm, hym]
      · rintro ⟨a, hxa, hya, hhi⟩
        refine Fin.lastCases ?_ (fun i hxi hyi hhi' ↦ ⟨i, hxi, hyi, fun j hj ↦ hhi' j.castSucc hj⟩)
          a hxa hya hhi
        · intro h _; rw [hxm] at h; cases h

/-- Sum of `√(2^a) • lowerUnifState n (prefixBits n pref) a` over the remaining suffix `rem` of
`bits` equals the sum of `ket x` over all bitstrings matching one of the branches in `rem`. -/
private theorem eval_uniformHadPass_branchSum {k n : ℕ} (U : Gate k)
    (bits : List ℕ) (hbd : ∀ x ∈ bits, x < n) (hpair : bits.Pairwise (· > ·))
    (limit : ℕ) (hlim : limit ≤ n) (hlim_head : ∀ h0, bits.head? = some h0 → limit ≤ h0)
    (rem pref : List ℕ)
    (hrem_sub : ∀ a ∈ rem, a ∈ bits)
    (hrem_le : ∀ a ∈ rem, a ≤ limit)
    (hrem_pair : rem.Pairwise (· > ·))
    (hpref_inv : ∀ a ∈ rem, ∀ x, x ∈ pref ↔ x ∈ bits ∧ a < x ∧ x ∉ rem) :
    (OracleCircuit.toCircuit U (uniformHadPass bits limit hlim)).eval
      (branchSum n pref rem) =
      ∑ a ∈ rem.toFinset,
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
          ∀ j : Fin n, a ≤ j.1 → x j = decide (j.1 ∈ bits ∧ a < j.1)), ket x := by
  induction rem generalizing pref with
  | nil =>
    simp [branchSum]
  | cons a tail ih =>
    simp only [branchSum, map_add, map_smul]
    have ha_mem : a ∈ bits := hrem_sub a List.mem_cons_self
    have ha_le : a ≤ limit := hrem_le a List.mem_cons_self
    have hgt : ∀ b ∈ tail, b < a := (List.pairwise_cons.mp hrem_pair).1
    have hpair_tail : tail.Pairwise (· > ·) := (List.pairwise_cons.mp hrem_pair).2
    have hpref_a : ∀ x, x ∈ pref ↔ x ∈ bits ∧ a < x := by
      intro x
      rw [hpref_inv a List.mem_cons_self x]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, h2, fun hmem ↦ ?_⟩
        rcases List.mem_cons.mp hmem with rfl | htail
        · exact Nat.lt_irrefl _ h2
        · have := hgt x htail; omega
    have hfirst := eval_uniformHadPass_prefix U bits hbd hpair a ha_mem pref hpref_a limit hlim
      hlim_head
    rw [hfirst, Nat.min_eq_left ha_le]
    have hcancel : (Real.sqrt ((2 : ℝ) ^ a) : ℂ) • lowerUnifState n (prefixBits n pref) a =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦
          ∀ j : Fin n, a ≤ j.1 → x j = decide (j.1 ∈ bits ∧ a < j.1)), ket x := by
      simp only [lowerUnifState, smul_smul]
      have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ a) := Real.sqrt_pos.mpr (by positivity)
      have hmul : (Real.sqrt ((2 : ℝ) ^ a) : ℂ) *
          (((Real.sqrt ((2 : ℝ) ^ a))⁻¹ : ℝ) : ℂ) = 1 := by
        exact_mod_cast mul_inv_cancel₀ hpos.ne'
      rw [hmul, one_smul]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine forall₂_congr fun j _ ↦ ?_
      simp [prefixBits, hpref_a]
    rw [hcancel]
    have hrec := ih (a :: pref)
      (fun b hb ↦ hrem_sub b (List.mem_cons_of_mem _ hb))
      (fun b hb ↦ hrem_le b (List.mem_cons_of_mem _ hb))
      hpair_tail
      (fun b hb x ↦ by
        simp only [List.mem_cons]
        have hba : b < a := hgt b hb
        rw [hpref_inv b (List.mem_cons_of_mem _ hb) x]
        constructor
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · refine ⟨ha_mem, hba, fun hmem ↦ ?_⟩
            have := hgt x hmem; omega
          · exact ⟨h1, h2, fun hmem ↦ h3 (List.mem_cons_of_mem _ hmem)⟩
        · rintro ⟨h1, h2, h3⟩
          by_cases hxa : x = a
          · exact Or.inl hxa
          · exact Or.inr ⟨h1, h2, fun hmem ↦ by
              rcases List.mem_cons.mp hmem with rfl | ht
              · exact hxa rfl
              · exact h3 ht⟩)
    rw [hrec]
    have ha_notin : a ∉ tail.toFinset := by
      simp only [List.mem_toFinset]
      intro h; exact Nat.lt_irrefl a (hgt a h)
    rw [List.toFinset_cons, Finset.sum_insert ha_notin]

/-- Uncontrolled Hadamard layer on wires `0, 1, ..., limit - 1` (used for the power-of-two case
`N = 2 ^ n`). -/
private noncomputable def hadamardLayer {k n : ℕ} : (limit : ℕ) → (limit ≤ n) → OracleCircuit k n
  | 0, _ => []
  | m + 1, hlim => hadamardLayer m (by omega) ++ [elemGate1 Gate.hadamard ⟨m, by omega⟩]

private theorem elemCount_hadamardLayer {k n : ℕ} (limit : ℕ) (hlim : limit ≤ n) :
    OracleCircuit.elemCount (hadamardLayer (k := k) limit hlim) = limit := by
  induction limit with
  | zero => simp [hadamardLayer]
  | succ m ih => simp [hadamardLayer, ih (by omega)]

private theorem oracleCount_hadamardLayer {k n : ℕ} (limit : ℕ) (hlim : limit ≤ n) :
    OracleCircuit.oracleCount (hadamardLayer (k := k) limit hlim) = 0 := by
  induction limit with
  | zero => simp [hadamardLayer]
  | succ m ih => simp [hadamardLayer, ih (by omega)]

private theorem ctrlOracleCount_hadamardLayer {k n : ℕ} (limit : ℕ) (hlim : limit ≤ n) :
    OracleCircuit.ctrlOracleCount (hadamardLayer (k := k) limit hlim) = 0 := by
  induction limit with
  | zero => simp [hadamardLayer]
  | succ m ih => simp [hadamardLayer, ih (by omega)]

private theorem eval_hadamardLayer_zero {k n : ℕ} (U : Gate k) (limit : ℕ) (hlim : limit ≤ n) :
    (OracleCircuit.toCircuit U (hadamardLayer limit hlim)).eval (ket (zeroBits n)) =
      lowerUnifState n (zeroBits n) limit := by
  induction limit with
  | zero => simp [hadamardLayer, lowerUnifState_zero]
  | succ m ih =>
    simp only [hadamardLayer, OracleCircuit.toCircuit_append, Circuit.eval_append, ih (by omega),
      OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil, toPlacedGate_elemGate1,
      Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, PlacedGate.matrix]
    exact eval_hadamard_lowerUnifState (zeroBits n) ⟨m, by omega⟩ rfl

/-! ### Public Uniform Superposition Circuit and Guarantees -/

/-- Helper building the Pass 1 + Pass 2 circuit from a descending list of bit positions `< n`. -/
private noncomputable def uniformSuperposFromBits {k n : ℕ} :
    (bits : List ℕ) → (∀ a ∈ bits, a < n) → OracleCircuit k n
  | [], _ => []
  | a0 :: rest, hbd =>
      uniformRotPass none (a0 :: rest) hbd ++
        uniformHadPass (a0 :: rest) a0 (Nat.le_of_lt (hbd a0 List.mem_cons_self))

/-- Exact zero-ancilla elementary circuit preparing the uniform superposition
`N⁻¹/² ∑_{k < N} |natToBits n k⟩` from `|0^n⟩` for any `1 ≤ N ≤ 2 ^ n`, using at most `2 * n`
elementary 1- and 2-qubit gates and zero oracle calls. -/
noncomputable def uniformSuperposCircuit {k : ℕ} (N n : ℕ) (_hN : N ≤ 2 ^ n) : OracleCircuit k n :=
  if N < 2 ^ n then
    uniformSuperposFromBits (setBitsDesc N n) (fun _ ha ↦ (mem_setBitsDesc.mp ha).1)
  else
    hadamardLayer n le_rfl

/-- Elementary gate count of `uniformSuperposCircuit` is at most `2 * n`. -/
theorem elemCount_uniformSuperposCircuit {k : ℕ} (N n : ℕ) (hN : N ≤ 2 ^ n) :
    OracleCircuit.elemCount (uniformSuperposCircuit (k := k) N n hN) ≤ 2 * n := by
  unfold uniformSuperposCircuit
  split_ifs with hlt
  · have hlen := setBitsDesc_length_le N n
    have hsub : ∀ (l : List ℕ) (hbd : ∀ a ∈ l, a < n), l.length ≤ n →
        OracleCircuit.elemCount (uniformSuperposFromBits (k := k) l hbd) ≤ 2 * n := by
      intro l hbd hl
      cases l with
      | nil => simp [uniformSuperposFromBits]
      | cons a0 rest =>
        simp only [uniformSuperposFromBits, OracleCircuit.elemCount_append,
          elemCount_uniformRotPass, elemCount_uniformHadPass]
        have ha0 : a0 < n := hbd a0 List.mem_cons_self
        omega
    exact hsub _ _ hlen
  · rw [elemCount_hadamardLayer]; omega

/-- Direct oracle count of `uniformSuperposCircuit` is `0`. -/
theorem oracleCount_uniformSuperposCircuit {k : ℕ} (N n : ℕ) (hN : N ≤ 2 ^ n) :
    OracleCircuit.oracleCount (uniformSuperposCircuit (k := k) N n hN) = 0 := by
  unfold uniformSuperposCircuit
  split_ifs with hlt
  · have hsub : ∀ (l : List ℕ) (hbd : ∀ a ∈ l, a < n),
        OracleCircuit.oracleCount (uniformSuperposFromBits (k := k) l hbd) = 0 := by
      intro l hbd
      cases l with
      | nil => simp [uniformSuperposFromBits]
      | cons a0 rest =>
        simp [uniformSuperposFromBits, oracleCount_uniformRotPass, oracleCount_uniformHadPass]
    exact hsub _ _
  · exact oracleCount_hadamardLayer n le_rfl

/-- Controlled oracle count of `uniformSuperposCircuit` is `0`. -/
theorem ctrlOracleCount_uniformSuperposCircuit {k : ℕ} (N n : ℕ) (hN : N ≤ 2 ^ n) :
    OracleCircuit.ctrlOracleCount (uniformSuperposCircuit (k := k) N n hN) = 0 := by
  unfold uniformSuperposCircuit
  split_ifs with hlt
  · have hsub : ∀ (l : List ℕ) (hbd : ∀ a ∈ l, a < n),
        OracleCircuit.ctrlOracleCount (uniformSuperposFromBits (k := k) l hbd) = 0 := by
      intro l hbd
      cases l with
      | nil => simp [uniformSuperposFromBits]
      | cons a0 rest =>
        simp [uniformSuperposFromBits, ctrlOracleCount_uniformRotPass,
          ctrlOracleCount_uniformHadPass]
    exact hsub _ _
  · exact ctrlOracleCount_hadamardLayer n le_rfl

/-- Exact state-preparation theorem for `uniformSuperposCircuit`: maps `|0^n⟩` to
`N⁻¹/² ∑_{k : Fin N} |natToBits n k⟩` with zero ancillas. -/
theorem eval_uniformSuperposCircuit {k : ℕ} (U : Gate k) (N n : ℕ) (hN0 : 0 < N) (hN : N ≤ 2 ^ n) :
    (OracleCircuit.toCircuit U (uniformSuperposCircuit N n hN)).eval (ket (zeroBits n)) =
      (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) • ∑ j : Fin N, ket (natToBitsEmb hN j) := by
  unfold uniformSuperposCircuit
  split_ifs with hlt
  · have hmain : ∀ (bits : List ℕ) (hbd : ∀ a ∈ bits, a < n),
        bits = setBitsDesc N n →
        (OracleCircuit.toCircuit U (uniformSuperposFromBits bits hbd)).eval (ket (zeroBits n)) =
          (((Real.sqrt (N : ℝ))⁻¹ : ℝ) : ℂ) • ∑ j : Fin N, ket (natToBitsEmb hN j) := by
      intro bits hbd hcases
      have hpair : bits.Pairwise (· > ·) := hcases ▸ setBitsDesc_pairwise_gt N n
      have hne : bits ≠ [] := hcases ▸ setBitsDesc_ne_nil hN0 hlt
      have hpow : powSum bits = N := hcases ▸ setBitsDesc_sum_pow N n hlt
      cases bits with
      | nil => exact absurd rfl hne
      | cons a0 rest =>
        have hzero_eq : zeroBits n = prefixBits n [] := by ext i; simp [prefixBits]
        simp only [uniformSuperposFromBits, OracleCircuit.toCircuit_append, Circuit.eval_append]
        rw [hzero_eq, eval_uniformRotPass_ket U none [] (a0 :: rest) hbd (List.cons_ne_nil _ _)
          hpair (fun _ _ h ↦ List.not_mem_nil h) (fun _ hp ↦ by cases hp), hpow, map_smul]
        have ha0_le : a0 ≤ n := Nat.le_of_lt (hbd a0 List.mem_cons_self)
        have hrem_le : ∀ a ∈ a0 :: rest, a ≤ a0 := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | hrest
          · exact le_rfl
          · exact Nat.le_of_lt ((List.pairwise_cons.mp hpair).1 a hrest)
        rw [eval_uniformHadPass_branchSum U (a0 :: rest) hbd hpair a0 ha0_le
          (fun h0 hh ↦ by cases hh; exact le_rfl) (a0 :: rest) []
          (fun _ ha ↦ ha) hrem_le hpair
          (fun a _ x ↦ by
            simp only [List.not_mem_nil, false_iff, not_and, not_not]
            intro hx _; exact hx)]
        congr 1
        set P : ℕ → Finset (Fin n → Bool) := fun a ↦
          Finset.univ.filter (fun x : Fin n → Bool ↦
            ∀ j : Fin n, a ≤ j.1 → x j = decide (j.1 ∈ a0 :: rest ∧ a < j.1))
        have hdisj : Set.PairwiseDisjoint (↑(a0 :: rest).toFinset : Set ℕ) P := by
          intro a₁ ha₁ a₂ ha₂ hne12
          change Disjoint (P a₁) (P a₂)
          rw [Finset.disjoint_left]
          intro x hx₁ hx₂
          have h1 := (Finset.mem_filter.mp hx₁).2
          have h2 := (Finset.mem_filter.mp hx₂).2
          have ha₁_mem : a₁ ∈ a0 :: rest := List.mem_toFinset.mp ha₁
          have ha₂_mem : a₂ ∈ a0 :: rest := List.mem_toFinset.mp ha₂
          rcases lt_or_gt_of_ne hne12 with hlt12 | hgt12
          · have hx_a2_1 := h1 ⟨a₂, hbd a₂ ha₂_mem⟩ (Nat.le_of_lt hlt12)
            have hx_a2_2 := h2 ⟨a₂, hbd a₂ ha₂_mem⟩ le_rfl
            rw [hx_a2_1] at hx_a2_2
            simp [ha₂_mem, hlt12] at hx_a2_2
          · have hx_a1_1 := h1 ⟨a₁, hbd a₁ ha₁_mem⟩ le_rfl
            have hx_a1_2 := h2 ⟨a₁, hbd a₁ ha₁_mem⟩ (Nat.le_of_lt hgt12)
            rw [hx_a1_1] at hx_a1_2
            simp [ha₁_mem, hgt12] at hx_a1_2
        rw [← Finset.sum_biUnion hdisj]
        have hunion : (a0 :: rest).toFinset.biUnion P =
            Finset.univ.filter (fun x : Fin n → Bool ↦ bitsToNat x < N) := by
          ext x
          simp only [Finset.mem_biUnion, List.mem_toFinset, P, Finset.mem_filter, Finset.mem_univ,
            true_and]
          have hN_eq : bitsToNat (natToBits n N) = N := bitsToNat_natToBits hlt
          rw [← hN_eq, bitsToNat_lt_iff]
          constructor
          · rintro ⟨a, ha_mem, hx_agr⟩
            have han : a < n := hbd a ha_mem
            have ha_bit : N.testBit a = true := by
              rw [hcases] at ha_mem; exact (mem_setBitsDesc.mp ha_mem).2
            refine ⟨⟨a, han⟩, ?_, ha_bit, fun j hj ↦ ?_⟩
            · simpa using hx_agr ⟨a, han⟩ le_rfl
            · rw [hx_agr j (Nat.le_of_lt hj)]
              have hj_iff : j.1 ∈ a0 :: rest ↔ N.testBit j.1 = true := by
                rw [hcases, mem_setBitsDesc]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨j.2, h⟩⟩
              simp [natToBits_apply, hj, hj_iff]
          · rintro ⟨a, hxa, hNa, hhi⟩
            have ha_mem : a.1 ∈ a0 :: rest := by
              rw [hcases, mem_setBitsDesc]; exact ⟨a.2, hNa⟩
            refine ⟨a.1, ha_mem, fun j hj ↦ ?_⟩
            rcases Nat.eq_or_lt_of_le hj with hja | hlt_ja
            · have : j = a := Fin.ext hja.symm
              subst this; simp [hxa]
            · rw [hhi j hlt_ja]
              have hj_iff : j.1 ∈ a0 :: rest ↔ N.testBit j.1 = true := by
                rw [hcases, mem_setBitsDesc]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨j.2, h⟩⟩
              simp [natToBits_apply, hlt_ja, hj_iff]
        rw [hunion]
        symm
        refine Finset.sum_bij (fun j _ ↦ natToBitsEmb hN j) ?_ ?_ ?_ ?_
        · intro j _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, natToBitsEmb_apply]
          rw [bitsToNat_natToBits (lt_of_lt_of_le j.2 hN)]
          exact j.2
        · intro j₁ _ j₂ _ heq
          exact (natToBitsEmb hN).injective heq
        · intro x hx
          have hxlt : bitsToNat x < N := (Finset.mem_filter.mp hx).2
          refine ⟨⟨bitsToNat x, hxlt⟩, Finset.mem_univ _, ?_⟩
          simp [natToBitsEmb_apply, natToBits_bitsToNat]
        · intro j _; rfl
    exact hmain _ _ rfl
  · have hNeq : N = 2 ^ n := by omega
    subst hNeq
    rw [eval_hadamardLayer_zero]
    simp only [lowerUnifState]
    have hall :
        Finset.univ.filter (fun x : Fin n → Bool ↦ ∀ j : Fin n, n ≤ j.1 → x j = zeroBits n j) =
        Finset.univ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      intro j hj; exact absurd hj (Nat.not_le.mpr j.2)
    rw [hall]
    have hpowC : (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) := by norm_cast
    rw [hpowC]
    congr 1
    symm
    refine Finset.sum_bij (fun j _ ↦ natToBitsEmb le_rfl j) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ heq; exact (natToBitsEmb le_rfl).injective heq
    · intro x _
      refine ⟨⟨bitsToNat x, bitsToNat_lt x⟩, Finset.mem_univ _, ?_⟩
      simp [natToBitsEmb_apply, natToBits_bitsToNat]
    · intro _ _; rfl

end Papers.arxiv_2107_10764
