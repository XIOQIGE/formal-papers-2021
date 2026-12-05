module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenjian Lu and Igor C. Oliveira, "An
   Efficient Coding Theorem via Probabilistic Representations and Its Applications",
   lipics-icalp-2021-94, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.94. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2021_94.TechnicalTools
public import Papers.lipics_icalp_2021_94.ExplicitECC
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# String Isolation Circuit Construction (Lemma 15 — Circuit Generator)

This module constructs the deterministic polynomial-time De Morgan circuit generator `M(1^n, u)`
for Lemma 15 of *An Efficient Coding Theorem via Probabilistic Representations and Its
Applications* (`lipics-icalp-2021-94`, doi:10.4230/LIPIcs.ICALP.2021.94).

Given `1^n` and a seed `u`, `isoWalkVertices n u` decodes a walk on the strongly explicit
`64`-regular expander `stronglyExplicitExpander (eccConst * n)` from `TechnicalTools.lean`
(Theorem 12), and `isolationCircuitCode n u` emits a closed-form De Morgan parity circuit
computing `z ↦ (eccBit n z v_0, …, eccBit n z v_{t-1})` using the $\mathbb{F}_2$-linearity of
`explicitECC` from `ExplicitECC.lean` (Theorem 11).

## Main definitions

* `Papers.lipics_icalp_2021_94.isoStartBits`, `isoWalkConst`, `isoWalkLen`, `isoSeedLen`:
  walk-length and seed-length parameters.
* `Papers.lipics_icalp_2021_94.labelOfNat6`, `nat6OfLabel`, `labelEquivFin64`: degree-`64`
  edge-label coding.
* `Papers.lipics_icalp_2021_94.isoWalkVertices`: expander walk vertices extracted from `(1^n, u)`.
* `Papers.lipics_icalp_2021_94.isolationCircuitCode`: deterministic algorithm `M(1^n, u)`
  outputting a De Morgan `CircuitCode`.

## Main results

* `Papers.lipics_icalp_2021_94.isSome_ofCode_isolationCircuitCode`: `isolationCircuitCode n u`
  always decodes via `Circuit.ofCode` to a valid typed De Morgan circuit.
* `Papers.lipics_icalp_2021_94.evalCircuitOutputs_isolationCircuitCode`: exact agreement between
  evaluating `isolationCircuitCode n u` and `(isoWalkVertices n u).map (eccBit n x)`.
* `Papers.lipics_icalp_2021_94.computableInPolyTime_isolationCircuitCode`: `M(1^n, u)` runs in
  deterministic polynomial time in `n + |u|`.
-/

public section

namespace Papers.lipics_icalp_2021_94

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.BitString
open Turing.MultiTapeTM

/-! ### Seed Parameters and Degree-64 Edge Label Bijection -/

/-- Number of bits used to sample the starting vertex of `G_{eccConst * n}`. -/
def isoStartBits (n : ℕ) : ℕ := (eccConst * n).bits.length

theorem isoStartBits_eq_size (n : ℕ) : isoStartBits n = (eccConst * n).size := by
  simp [isoStartBits, Nat.size_eq_bits_len]

/-- Walk-length constant matching `(1 - λ) · (1 / 20)^2 / 4 = 1 / 16384000000`. -/
@[expose] def isoWalkConst : ℕ := 16384000000

/-- Expander walk length `t(ℓ) = O(log ℓ)` (at least `1`). -/
@[expose] def isoWalkLen (ℓ : ℕ) : ℕ := isoWalkConst * (2 * Nat.clog 2 ℓ + 8)

/-- Seed length `|u| = isoStartBits n + 6 * (isoWalkLen ℓ - 1) = O(log (n · ℓ))`. -/
@[expose] def isoSeedLen (n ℓ : ℕ) : ℕ := isoStartBits n + 6 * (isoWalkLen ℓ - 1)

theorem isoWalkLen_pos (ℓ : ℕ) : 1 ≤ isoWalkLen ℓ := by
  unfold isoWalkLen isoWalkConst; omega

/-- Closed-form value of `isoWalkConst`. -/
theorem isoWalkConst_eq_val : isoWalkConst = 16384000000 := rfl

/-- Characterization of `isoWalkLen ℓ` via `isoWalkConst` and `Nat.clog 2 ℓ`. -/
theorem isoWalkLen_eq_mul_clog (ℓ : ℕ) :
    isoWalkLen ℓ = isoWalkConst * (2 * Nat.clog 2 ℓ + 8) := rfl

/-- Closed-form `isoWalkLen` on `32 * 2^ℓ`. -/
theorem isoWalkLen_two_pow_mul (ℓ : ℕ) :
    isoWalkLen (32 * 2 ^ ℓ) = isoWalkConst * (2 * (ℓ + 5) + 8) := by
  unfold isoWalkLen
  have hpow : 32 * 2 ^ ℓ = 2 ^ (ℓ + 5) := by rw [pow_add]; ring
  rw [hpow, Nat.clog_pow 2 (ℓ + 5) (by omega)]

/-- Characterization of `isoSeedLen n ℓ` in terms of `isoStartBits n` and `isoWalkLen ℓ`. -/
theorem isoSeedLen_eq_add (n ℓ : ℕ) :
    isoSeedLen n ℓ = isoStartBits n + 6 * (isoWalkLen ℓ - 1) := rfl

/-- Monotonicity of `isoSeedLen n ℓ` in the target set-size bound `ℓ`. -/
theorem isoSeedLen_mono (n : ℕ) {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) :
    isoSeedLen n ℓ₁ ≤ isoSeedLen n ℓ₂ := by
  unfold isoSeedLen isoWalkLen
  have hcl := Nat.clog_mono_right 2 h
  have hmul : isoWalkConst * (2 * Nat.clog 2 ℓ₁ + 8) ≤
      isoWalkConst * (2 * Nat.clog 2 ℓ₂ + 8) := Nat.mul_le_mul_left _ (by omega)
  omega

theorem isoStartBits_le_clog_add_one (n : ℕ) :
    isoStartBits n ≤ Nat.clog 2 (eccConst * n + 1) + 1 := by
  unfold isoStartBits
  rw [Nat.size_eq_bits_len]
  have h1 : (eccConst * n).size ≤ (eccConst * n + 1).size := Nat.size_le_size (by omega)
  have h2 : (eccConst * n + 1).size ≤ Nat.clog 2 (eccConst * n + 1) + 1 := by
    rw [Nat.size_le]
    have hlt : eccConst * n + 1 ≤ 2 ^ Nat.clog 2 (eccConst * n + 1) :=
      Nat.le_pow_clog (by omega) _
    have hpos : 0 < 2 ^ Nat.clog 2 (eccConst * n + 1) := by positivity
    rw [pow_succ]
    omega
  omega

theorem isoStartBits_le_clog_const (n : ℕ) :
    isoStartBits n ≤ Nat.clog 2 (n + 1) + Nat.clog 2 eccConst + 1 := by
  have h1 := isoStartBits_le_clog_add_one n
  have h2 : Nat.clog 2 (eccConst * n + 1) ≤ Nat.clog 2 (n + 1) + Nat.clog 2 eccConst := by
    refine Nat.clog_le_of_le_pow ?_
    have hCpos := eccConst_pos
    calc eccConst * n + 1 ≤ eccConst * n + eccConst := by omega
      _ = eccConst * (n + 1) := by ring
      _ ≤ 2 ^ Nat.clog 2 eccConst * 2 ^ Nat.clog 2 (n + 1) :=
        Nat.mul_le_mul (Nat.le_pow_clog (by omega) _) (Nat.le_pow_clog (by omega) _)
      _ = 2 ^ (Nat.clog 2 (n + 1) + Nat.clog 2 eccConst) := by rw [← pow_add, add_comm]
  omega

theorem isoStartBits_spec {n : ℕ} (hn : 1 ≤ n) :
    eccConst * n < 2 ^ isoStartBits n ∧ 2 ^ isoStartBits n ≤ 2 * (eccConst * n) := by
  have hm : 1 ≤ eccConst * n := Nat.mul_pos eccConst_pos hn
  unfold isoStartBits
  rw [Nat.size_eq_bits_len]
  have hlt : eccConst * n < 2 ^ (eccConst * n).size := Nat.lt_size_self _
  have hsz_pos : 1 ≤ (eccConst * n).size := by
    have : 0 < (eccConst * n).size := Nat.size_pos.mpr (by omega)
    omega
  have hge : 2 ^ ((eccConst * n).size - 1) ≤ eccConst * n := by
    by_contra hnot
    push Not at hnot
    have hle : (eccConst * n).size ≤ (eccConst * n).size - 1 := Nat.size_le.mpr hnot
    omega
  have hpow : 2 ^ (eccConst * n).size = 2 * 2 ^ ((eccConst * n).size - 1) := by
    conv_lhs => rw [show (eccConst * n).size = ((eccConst * n).size - 1) + 1 by omega, pow_succ]
    ring
  exact ⟨hlt, by omega⟩

/-- Decode a 6-bit integer `k` (modulo `64`) into a degree-`64` edge label. -/
def labelOfNat6 (k : ℕ) : ExplicitExpanderLabel :=
  let r := k % 64
  if r < 32 then
    Sum.inl (⟨(r / 8) % 4, Nat.mod_lt _ (by omega)⟩, ⟨r % 8, Nat.mod_lt _ (by omega)⟩)
  else
    Sum.inr (⟨((r - 32) / 8) % 4, Nat.mod_lt _ (by omega)⟩,
      ⟨(r - 32) % 8, Nat.mod_lt _ (by omega)⟩)

/-- Encode a degree-`64` edge label into `Fin 64`. -/
def nat6OfLabel : ExplicitExpanderLabel → Fin 64
  | Sum.inl (a, b) => ⟨a.val * 8 + b.val, by omega⟩
  | Sum.inr (a, b) => ⟨32 + a.val * 8 + b.val, by omega⟩

/-- Equivalence between `ExplicitExpanderLabel` and `Fin 64`. -/
def labelEquivFin64 : ExplicitExpanderLabel ≃ Fin 64 where
  toFun := nat6OfLabel
  invFun r := labelOfNat6 r.val
  left_inv l := by
    rcases l with ⟨a, b⟩ | ⟨a, b⟩
    · simp only [nat6OfLabel, labelOfNat6]
      have hlt : a.val * 8 + b.val < 32 := by omega
      have hmod : (a.val * 8 + b.val) % 64 = a.val * 8 + b.val := Nat.mod_eq_of_lt (by omega)
      simp only [hmod, hlt, ite_true, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff]
      omega
    · simp only [nat6OfLabel, labelOfNat6]
      have hge : ¬ (32 + a.val * 8 + b.val < 32) := by omega
      have hmod : (32 + a.val * 8 + b.val) % 64 = 32 + a.val * 8 + b.val :=
        Nat.mod_eq_of_lt (by omega)
      simp only [hmod, hge, ite_false, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
      omega
  right_inv r := by
    ext
    simp only [labelOfNat6]
    have hmod : r.val % 64 = r.val := Nat.mod_eq_of_lt r.isLt
    simp only [hmod]
    split_ifs with h <;> simp only [nat6OfLabel] <;> omega

theorem labelEquivFin64_symm_apply (r : Fin 64) : labelEquivFin64.symm r = labelOfNat6 r.val := by
  rfl

/-! ### Executable Expander Walk and Closed-Form De Morgan Parity Circuit -/

/-- One step of decoding the expander walk on `G_{eccConst * n}` from seed `u`. -/
private def isoWalkStep (m b0 : ℕ) (u : List Bool) (st : ℕ × List ℕ) (j : ℕ) : ℕ × List ℕ :=
  if m = 0 then (0, 0 :: st.2)
  else
    let lbl := labelOfNat6 (binaryValue ((u.drop (b0 + 6 * j)).take 6))
    let nxt := stronglyExplicitNeighbor (m, st.1, lbl)
    (nxt, nxt :: st.2)

/-- List of walk vertices `(v_0, v_1, …, v_{steps})` in `G_{eccConst * n}` decoded from `u`. -/
def isoWalkVertices (n : ℕ) (u : List Bool) : List ℕ :=
  let m := eccConst * n
  let b0 := isoStartBits n
  let steps := (u.length - b0) / 6
  let v0 := if m = 0 then 0 else binaryValue (u.take b0) % m
  (((List.range steps).foldl (isoWalkStep m b0 u) (v0, [v0])).2).reverse

private theorem isoWalkStep_spec {m : ℕ} (hm : 0 < m) (b0 : ℕ) (u : List Bool)
    (v0 : Fin m) (steps : ℕ) :
    let dirs : Fin steps → ExplicitExpanderLabel := fun j =>
      labelOfNat6 (binaryValue ((u.drop (b0 + 6 * j.val)).take 6))
    let res := (List.range steps).foldl (isoWalkStep m b0 u) (v0.val, [v0.val])
    res.1 = ((stronglyExplicitExpander m).walkAt (v0, dirs) steps).val ∧
      res.2.reverse = List.ofFn fun i : Fin (steps + 1) =>
        ((stronglyExplicitExpander m).walkAt (v0, dirs) i.val).val := by
  have hm0 : m ≠ 0 := by omega
  induction steps with
  | zero =>
    simp [RotationMap.walkAt_zero]
  | succ s ih =>
    dsimp only at ih ⊢
    let dirs_s : Fin s → ExplicitExpanderLabel := fun j =>
      labelOfNat6 (binaryValue ((u.drop (b0 + 6 * j.val)).take 6))
    let dirs : Fin (s + 1) → ExplicitExpanderLabel := fun j =>
      labelOfNat6 (binaryValue ((u.drop (b0 + 6 * j.val)).take 6))
    have hwalk_eq : ∀ k ≤ s,
        (stronglyExplicitExpander m).walkAt (v0, dirs) k =
          (stronglyExplicitExpander m).walkAt (v0, dirs_s) k := by
      intro k hk
      induction k with
      | zero => simp [RotationMap.walkAt_zero]
      | succ k ihk =>
        rw [(stronglyExplicitExpander m).walkAt_succ_of_lt (v0, dirs) (by omega),
          (stronglyExplicitExpander m).walkAt_succ_of_lt (v0, dirs_s) (by omega),
          ihk (by omega)]
    obtain ⟨hlast, hrev⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [isoWalkStep, hm0, ite_false]
    rw [hlast]
    have hstep_eq :
        stronglyExplicitNeighbor (m, ((stronglyExplicitExpander m).walkAt (v0, dirs_s) s).val,
          labelOfNat6 (binaryValue ((u.drop (b0 + 6 * s)).take 6))) =
        ((stronglyExplicitExpander m).walkAt (v0, dirs) (s + 1)).val := by
      rw [stronglyExplicitNeighbor_eq,
        (stronglyExplicitExpander m).walkAt_succ_of_lt (v0, dirs) (by omega),
        hwalk_eq s le_rfl]
    refine ⟨hstep_eq, ?_⟩
    rw [List.reverse_cons, hrev, hstep_eq]
    conv_rhs => rw [List.ofFn_succ', List.concat_eq_append]
    congr 1
    refine List.ofFn_inj.mpr (funext fun i => ?_)
    exact congrArg Fin.val (hwalk_eq i.val (by omega)).symm

/-- Length of `isoWalkVertices n u` is always `(u.length - isoStartBits n) / 6 + 1`. -/
theorem length_isoWalkVertices (n : ℕ) (u : List Bool) :
    (isoWalkVertices n u).length = (u.length - isoStartBits n) / 6 + 1 := by
  unfold isoWalkVertices
  have hgen : ∀ (m b0 : ℕ) (l : List ℕ) (acc : ℕ × List ℕ),
      (l.foldl (isoWalkStep m b0 u) acc).2.length = acc.2.length + l.length := by
    intro m b0 l
    induction l with
    | nil => intro acc; simp
    | cons a rest ih =>
      intro acc
      rw [List.foldl_cons, ih]
      unfold isoWalkStep; split_ifs <;> simp <;> omega
  rw [List.length_reverse, hgen (eccConst * n) (isoStartBits n) (List.range _)]
  simp; omega

/-- A seed of length `isoSeedLen n ℓ` produces exactly `isoWalkLen ℓ` walk vertices. -/
theorem length_isoWalkVertices_of_seedLen (n ℓ : ℕ) {u : List Bool}
    (hu : u.length = isoSeedLen n ℓ) : (isoWalkVertices n u).length = isoWalkLen ℓ := by
  rw [length_isoWalkVertices, hu, isoSeedLen_eq_add, Nat.add_sub_cancel_left,
    Nat.mul_div_right _ (by omega : 0 < 6)]
  have := isoWalkLen_pos ℓ
  omega

/-- Agreement of `isoWalkVertices` with `RotationMap.walkAt` on `stronglyExplicitExpander`. -/
theorem isoWalkVertices_eq_walkAt {n : ℕ} (hn : 1 ≤ n) (u : List Bool) :
    let m := eccConst * n
    let b0 := isoStartBits n
    let steps := (u.length - b0) / 6
    let hm : 0 < m := Nat.mul_pos eccConst_pos hn
    let v0 : Fin m := ⟨binaryValue (u.take b0) % m, Nat.mod_lt _ hm⟩
    let dirs : Fin steps → ExplicitExpanderLabel := fun j =>
      labelOfNat6 (binaryValue ((u.drop (b0 + 6 * j.val)).take 6))
    isoWalkVertices n u = List.ofFn fun i : Fin (steps + 1) =>
      ((stronglyExplicitExpander m).walkAt (v0, dirs) i.val).val := by
  dsimp only
  have hm : 0 < eccConst * n := Nat.mul_pos eccConst_pos hn
  have hm0 : eccConst * n ≠ 0 := by omega
  unfold isoWalkVertices
  simp only [hm0, ite_false]
  exact (isoWalkStep_spec hm (isoStartBits n) u
    ⟨binaryValue (u.take (isoStartBits n)) % (eccConst * n), Nat.mod_lt _ hm⟩
    ((u.length - isoStartBits n) / 6)).2

/-- Five De Morgan gates implementing one step `acc ↦ acc ^^ (x_i ∧ eccBit n (basisVec n i) v)`
at position `(j, i)` of the closed-form parity circuit. Wire `n` holds constant `false`. -/
def xorStepGates (n v j i : ℕ) : List (Boolean.Op × List ℕ) :=
  let w0 := n + 1 + 5 * (j * n + i)
  let prev := if i = 0 then n else n + 5 * (j * n + i)
  let rhs := if eccBit n (basisVec n i) v then i else n
  [ (.not, [prev]),
    (.not, [rhs]),
    (.and, [prev, w0 + 1]),
    (.and, [w0, rhs]),
    (.or, [w0 + 2, w0 + 3]) ]

@[simp] theorem length_xorStepGates (n v j i : ℕ) : (xorStepGates n v j i).length = 5 := by
  unfold xorStepGates; rfl

/-- Deterministic circuit generator `M(1^n, u)` (Lemma 15): outputs a De Morgan `CircuitCode`
computing `z ↦ (eccBit n z v_0, …, eccBit n z v_{t-1})` along `isoWalkVertices n u`. -/
def isolationCircuitCode (n : ℕ) (u : List Bool) : CircuitCode :=
  let vs := isoWalkVertices n u
  let gates := (.const false, []) ::
    ((List.range vs.length).flatMap fun j =>
      (List.range n).flatMap fun i =>
        xorStepGates n (vs.getD j 0) j i)
  let outs := (List.range vs.length).map fun j =>
    if n = 0 then 0 else n + 5 * ((j + 1) * n)
  (gates, outs)

/-- Length of the gate list emitted by `isolationCircuitCode n u`. -/
theorem length_isolationCircuitCode_fst (n : ℕ) (u : List Bool) :
    (isolationCircuitCode n u).1.length = 1 + 5 * ((isoWalkVertices n u).length * n) := by
  unfold isolationCircuitCode
  rw [List.length_cons, List.length_flatMap]
  have hinner (j : ℕ) :
      ((List.range n).flatMap fun i =>
        xorStepGates n ((isoWalkVertices n u).getD j 0) j i).length = 5 * n := by
    rw [List.length_flatMap]
    simp [length_xorStepGates, List.sum_replicate, mul_comm]
  simp only [hinner, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
  ring

/-- Length of the output-wire list emitted by `isolationCircuitCode n u`. -/
@[simp] theorem length_isolationCircuitCode_snd (n : ℕ) (u : List Bool) :
    (isolationCircuitCode n u).2.length = (isoWalkVertices n u).length := by
  simp [isolationCircuitCode]

private theorem isCodeFrom_xorStepGates {n v j i : ℕ} (hi : i < n) :
    Program.IsCodeFrom Boolean.signature n (1 + 5 * (j * n + i)) (xorStepGates n v j i) := by
  unfold xorStepGates
  dsimp only
  have hprev : (if i = 0 then n else n + 5 * (j * n + i)) < n + (1 + 5 * (j * n + i)) := by
    split_ifs <;> omega
  have hrhs : (if eccBit n (basisVec n i) v then i else n) < n + (1 + 5 * (j * n + i)) := by
    split_ifs <;> omega
  refine ⟨⟨rfl, fun x hx => ?_⟩, ⟨rfl, fun x hx => ?_⟩, ⟨rfl, fun x hx => ?_⟩,
    ⟨rfl, fun x hx => ?_⟩, ⟨rfl, fun x hx => ?_⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; exact hprev
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; subst hx; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> omega

private theorem isCodeFrom_vertexBlock (n v j : ℕ) :
    Program.IsCodeFrom Boolean.signature n (1 + 5 * (j * n))
      ((List.range n).flatMap fun i => xorStepGates n v j i) := by
  have hgen : ∀ k ≤ n,
      Program.IsCodeFrom Boolean.signature n (1 + 5 * (j * n))
        ((List.range k).flatMap fun i => xorStepGates n v j i) := by
    intro k hk
    induction k with
    | zero => exact Program.isCodeFrom_nil _
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, Program.isCodeFrom_append]
      refine ⟨ih (by omega), ?_⟩
      have hlen : ((List.range k).flatMap fun i => xorStepGates n v j i).length = 5 * k := by
        rw [List.length_flatMap]; simp [length_xorStepGates, List.sum_replicate, mul_comm]
      rw [hlen, show 1 + 5 * (j * n) + 5 * k = 1 + 5 * (j * n + k) by ring]
      exact isCodeFrom_xorStepGates (by omega)
  exact hgen n le_rfl

/-- `isolationCircuitCode n u` always decodes via `Circuit.ofCode` to a valid De Morgan circuit. -/
theorem isSome_ofCode_isolationCircuitCode (n : ℕ) (u : List Bool) :
    (Circuit.ofCode n (isoWalkVertices n u).length (isolationCircuitCode n u) :
      Option (Circuit Boolean.signature n (isoWalkVertices n u).length)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  refine ⟨?_, length_isolationCircuitCode_snd n u, ?_⟩
  · unfold isolationCircuitCode
    dsimp only
    rw [Program.isCodeFrom_cons]
    refine ⟨⟨rfl, fun _ h => nomatch h⟩, ?_⟩
    have hgen : ∀ t : ℕ,
        Program.IsCodeFrom Boolean.signature n 1
          ((List.range t).flatMap fun j =>
            (List.range n).flatMap fun i => xorStepGates n ((isoWalkVertices n u).getD j 0) j i) :=
      by
        intro t
        induction t with
        | zero => exact Program.isCodeFrom_nil _
        | succ t ih =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, Program.isCodeFrom_append]
          refine ⟨ih, ?_⟩
          have hlen :
              ((List.range t).flatMap fun j =>
                (List.range n).flatMap fun i =>
                  xorStepGates n ((isoWalkVertices n u).getD j 0) j i).length = 5 * (t * n) := by
            rw [List.length_flatMap]
            have hin (j : ℕ) :
                ((List.range n).flatMap fun i =>
                  xorStepGates n ((isoWalkVertices n u).getD j 0) j i).length = 5 * n := by
              rw [List.length_flatMap]; simp [length_xorStepGates, List.sum_replicate, mul_comm]
            simp only [hin, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
            ring
          rw [hlen]
          exact isCodeFrom_vertexBlock n ((isoWalkVertices n u).getD t 0) t
    exact hgen (isoWalkVertices n u).length
  · intro o ho
    rw [length_isolationCircuitCode_fst]
    unfold isolationCircuitCode at ho
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ho
    have hj_lt : j < (isoWalkVertices n u).length := List.mem_range.mp hj
    split_ifs with hn0
    · omega
    · have h1 : (j + 1) * n ≤ (isoWalkVertices n u).length * n :=
        Nat.mul_le_mul_right n (by omega)
      omega

/-- Evaluating `xorStepGates n v j i` appends `5` wires ending in `prev ^^ (x_i ∧ eccBit)`. -/
private theorem evalCode_xorStepGates {n v j i : ℕ} (hi : i < n)
    (trace : List Bool) (htrace : trace.length = n + 1 + 5 * (j * n + i)) :
    let prev := if i = 0 then n else n + 5 * (j * n + i)
    let rhs := if eccBit n (basisVec n i) v then i else n
    let out := evalCode Boolean.interpretation false trace (xorStepGates n v j i)
    out.length = n + 1 + 5 * (j * n + i) + 5 ∧
      out.getD (n + 5 * (j * n + (i + 1))) false =
        (trace.getD prev false ^^ trace.getD rhs false) := by
  dsimp only
  set w0 := n + 1 + 5 * (j * n + i)
  set prev := if i = 0 then n else n + 5 * (j * n + i)
  set rhs := if eccBit n (basisVec n i) v then i else n
  have hprev_lt : prev < w0 := by dsimp only [prev, w0]; split_ifs <;> omega
  have hrhs_lt : rhs < w0 := by dsimp only [rhs, w0]; split_ifs <;> omega
  have hlen : (evalCode Boolean.interpretation false trace (xorStepGates n v j i)).length =
      w0 + 5 := by
    rw [length_evalCode, htrace, length_xorStepGates]
  refine ⟨hlen, ?_⟩
  unfold xorStepGates
  dsimp only
  simp only [evalCode, evalCodeStep, List.foldl_cons, List.foldl_nil]
  have hget_append_left (l1 l2 : List Bool) (k : ℕ) (hk : k < l1.length) :
      (l1 ++ l2).getD k false = l1.getD k false := List.getD_append _ _ _ _ hk
  have hget_append_at (l : List Bool) (a : Bool) : (l ++ [a]).getD l.length false = a := by
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]; rfl
  set a := trace.getD prev false
  set b := trace.getD rhs false
  set t1 := trace ++
    [Boolean.interpretation .not fun x => ([prev])[x.val]?.elim false (trace.getD · false)]
  have ht1_eq : t1 = trace ++ [!a] := by dsimp only [t1, a]; congr 1
  have ht1_len : t1.length = w0 + 1 := by rw [ht1_eq, List.length_append, htrace]; rfl
  have h1_w0 : t1.getD w0 false = !a := by rw [ht1_eq, ← htrace]; exact hget_append_at _ _
  have h1_prev : t1.getD prev false = a := by rw [ht1_eq, hget_append_left _ _ _ (by omega)]
  have h1_rhs : t1.getD rhs false = b := by rw [ht1_eq, hget_append_left _ _ _ (by omega)]
  set t2 := t1 ++
    [Boolean.interpretation .not fun x => ([rhs])[x.val]?.elim false (t1.getD · false)]
  have ht2_eq : t2 = t1 ++ [!b] := by
    dsimp only [t2]; congr 1
    simp only [Boolean.interpretation, Fin.val_zero, List.getElem?_cons_zero, Option.elim, h1_rhs]
  have ht2_len : t2.length = w0 + 2 := by rw [ht2_eq, List.length_append, ht1_len]; rfl
  have h2_w0 : t2.getD w0 false = !a := by rw [ht2_eq, hget_append_left _ _ _ (by omega), h1_w0]
  have h2_w1 : t2.getD (w0 + 1) false = !b := by rw [ht2_eq, ← ht1_len]; exact hget_append_at _ _
  have h2_prev : t2.getD prev false = a := by
    rw [ht2_eq, hget_append_left _ _ _ (by omega), h1_prev]
  have h2_rhs : t2.getD rhs false = b := by rw [ht2_eq, hget_append_left _ _ _ (by omega), h1_rhs]
  set t3 := t2 ++
    [Boolean.interpretation .and fun x => ([prev, w0 + 1])[x.val]?.elim false (t2.getD · false)]
  have ht3_eq : t3 = t2 ++ [a && !b] := by
    dsimp only [t3]; congr 1
    simp only [Boolean.interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.elim, h2_prev, h2_w1]
  have ht3_len : t3.length = w0 + 3 := by rw [ht3_eq, List.length_append, ht2_len]; rfl
  have h3_w0 : t3.getD w0 false = !a := by rw [ht3_eq, hget_append_left _ _ _ (by omega), h2_w0]
  have h3_w2 : t3.getD (w0 + 2) false = (a && !b) := by
    rw [ht3_eq, ← ht2_len]; exact hget_append_at _ _
  have h3_rhs : t3.getD rhs false = b := by rw [ht3_eq, hget_append_left _ _ _ (by omega), h2_rhs]
  set t4 := t3 ++
    [Boolean.interpretation .and fun x => ([w0, rhs])[x.val]?.elim false (t3.getD · false)]
  have ht4_eq : t4 = t3 ++ [!a && b] := by
    dsimp only [t4]; congr 1
    simp only [Boolean.interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.elim, h3_w0, h3_rhs]
  have ht4_len : t4.length = w0 + 4 := by rw [ht4_eq, List.length_append, ht3_len]; rfl
  have h4_w2 : t4.getD (w0 + 2) false = (a && !b) := by
    rw [ht4_eq, hget_append_left _ _ _ (by omega), h3_w2]
  have h4_w3 : t4.getD (w0 + 3) false = (!a && b) := by
    rw [ht4_eq, ← ht3_len]; exact hget_append_at _ _
  have h5 : (t4 ++ [Boolean.interpretation .or fun x =>
      ([w0 + 2, w0 + 3])[x.val]?.elim false (t4.getD · false)]).getD (w0 + 4) false =
      ((a && !b) || (!a && b)) := by
    have hval : (Boolean.interpretation .or fun x =>
        ([w0 + 2, w0 + 3])[x.val]?.elim false (t4.getD · false)) = ((a && !b) || (!a && b)) := by
      simp only [Boolean.interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.elim, h4_w2, h4_w3]
    rw [hval, ← ht4_len]
    exact hget_append_at _ _
  have hidx : n + 5 * (j * n + (i + 1)) = w0 + 4 := by dsimp only [w0]; omega
  rw [hidx]
  change (t4 ++ [Boolean.interpretation .or fun x =>
    ([w0 + 2, w0 + 3])[x.val]?.elim false (t4.getD · false)]).getD (w0 + 4) false = (a ^^ b)
  rw [h5]
  cases a <;> cases b <;> rfl

/-- Evaluating `isolationCircuitCode n u` on any `n`-bit string `x` computes the walk bits of
`explicitECC x`. -/
theorem evalCircuitOutputs_isolationCircuitCode (n : ℕ) (u x : List Bool) (hx : x.length = n) :
    evalCircuitOutputs (isolationCircuitCode n u) x =
      (isoWalkVertices n u).map (eccBit n x) := by
  set vs := isoWalkVertices n u
  set gates0 : List (Boolean.Op × List ℕ) :=
    (List.range vs.length).flatMap fun j =>
      (List.range n).flatMap fun i => xorStepGates n (vs.getD j 0) j i
  have htrace0 : evalCode Boolean.interpretation false x [(.const false, [])] = x ++ [false] := by
    simp [evalCode, evalCodeStep, Boolean.interpretation]
  have hblock : ∀ (j : ℕ) (trace : List Bool),
      trace.length = n + 1 + 5 * (j * n) →
      (∀ i < n, trace.getD i false = x.getD i false) →
      trace.getD n false = false →
      let out := evalCode Boolean.interpretation false trace
        ((List.range n).flatMap fun i => xorStepGates n (vs.getD j 0) j i)
      out.length = n + 1 + 5 * ((j + 1) * n) ∧
        out.getD (if n = 0 then 0 else n + 5 * ((j + 1) * n)) false =
          eccBit n x (vs.getD j 0) := by
    intro j trace hlen hxs hfn
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [List.range_zero, List.flatMap_nil, ite_true, mul_zero, add_zero]
      have hx_nil : x = [] := List.eq_nil_of_length_eq_zero hx
      rw [evalCode_nil, hx_nil, hfn]
      exact ⟨hlen, (eccBit_replicate_false 0 (vs.getD j 0)).symm⟩
    · have hgen : ∀ k ≤ n,
          let out := evalCode Boolean.interpretation false trace
            ((List.range k).flatMap fun i => xorStepGates n (vs.getD j 0) j i)
          out.length = n + 1 + 5 * (j * n + k) ∧
            out.getD (if k = 0 then n else n + 5 * (j * n + k)) false =
              (List.range k).foldl
                (fun acc i => acc ^^ (x.getD i false && eccBit n (basisVec n i) (vs.getD j 0)))
                false := by
        intro k hk
        induction k with
        | zero =>
          simp only [List.range_zero, List.flatMap_nil, ite_true, List.foldl_nil, add_zero]
          exact ⟨hlen, hfn⟩
        | succ k ih =>
          obtain ⟨hlenk, hvalk⟩ := ih (by omega)
          dsimp only at hlenk hvalk ⊢
          rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, evalCode_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set mid := evalCode Boolean.interpretation false trace
            ((List.range k).flatMap fun i => xorStepGates n (vs.getD j 0) j i)
          obtain ⟨hstep_len, hstep_val⟩ := evalCode_xorStepGates (v := vs.getD j 0) (j := j)
            (by omega : k < n) mid hlenk
          have hmid_x : mid.getD k false = x.getD k false := by
            have hlt : k < trace.length := by omega
            rw [getD_evalCode_of_lt _ _ _ _ hlt, hxs k (by omega)]
          have hmid_n : mid.getD n false = false := by
            have hlt : n < trace.length := by omega
            rw [getD_evalCode_of_lt _ _ _ _ hlt, hfn]
          have hrhs_val :
              mid.getD (if eccBit n (basisVec n k) (vs.getD j 0) then k else n) false =
                (x.getD k false && eccBit n (basisVec n k) (vs.getD j 0)) := by
            cases hb : eccBit n (basisVec n k) (vs.getD j 0)
            · simp only [Bool.false_eq_true, ite_false, Bool.and_false]; exact hmid_n
            · simp only [ite_true, Bool.and_true]; exact hmid_x
          refine ⟨by omega, ?_⟩
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
          rw [hstep_val, hvalk, hrhs_val]
      obtain ⟨hfull_len, hfull_val⟩ := hgen n le_rfl
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ite_false] at hfull_val ⊢
      have hmul : j * n + n = (j + 1) * n := by ring
      rw [hmul] at hfull_len hfull_val
      exact ⟨hfull_len, hfull_val.trans (eccBit_eq_xor_basis x hx (vs.getD j 0)).symm⟩
  unfold evalCircuitOutputs evalOutputs isolationCircuitCode
  dsimp only
  refine List.ext_getElem (by simp [vs]) fun j hj _ => ?_
  have hj_lt : j < vs.length := by simpa using hj
  simp only [List.getElem_map, List.getElem_range]
  have hcons : ((Boolean.Op.const false, []) :: gates0) = [(.const false, [])] ++ gates0 := rfl
  have hrange_split : List.range vs.length =
      List.range j ++ [j] ++ (List.range (vs.length - (j + 1))).map (· + (j + 1)) := by
    refine List.ext_getElem (by simp; omega) fun k hk _ => ?_
    have hk_lt : k < vs.length := by simpa using hk
    rw [List.getElem_range]
    by_cases hkj : k < j
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_range]
    · by_cases hkeq : k = j
      · subst hkeq
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_range, List.length_singleton,
          List.getElem_map, List.getElem_range]
        omega
  set before := (List.range j).flatMap fun r =>
    (List.range n).flatMap fun i => xorStepGates n (vs.getD r 0) r i
  set block := (List.range n).flatMap fun i => xorStepGates n (vs.getD j 0) j i
  set after := ((List.range (vs.length - (j + 1))).map (· + (j + 1))).flatMap fun r =>
    (List.range n).flatMap fun i => xorStepGates n (vs.getD r 0) r i
  have hgates_split : gates0 = before ++ block ++ after := by
    dsimp only [gates0]
    rw [hrange_split, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
  have hlen_before : before.length = 5 * (j * n) := by
    dsimp only [before]
    rw [List.length_flatMap]
    have hin (r : ℕ) :
        ((List.range n).flatMap fun i => xorStepGates n (vs.getD r 0) r i).length = 5 * n := by
      rw [List.length_flatMap]; simp [length_xorStepGates, List.sum_replicate, mul_comm]
    simp only [hin, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    ring
  rw [hcons, hgates_split, evalCode_append, htrace0, evalCode_append, evalCode_append]
  set tr_before := evalCode Boolean.interpretation false (x ++ [false]) before
  have htr_before_len : tr_before.length = n + 1 + 5 * (j * n) := by
    rw [length_evalCode, List.length_append, hx, hlen_before]; rfl
  have htr_before_x : ∀ i < n, tr_before.getD i false = x.getD i false := fun i hi => by
    rw [getD_evalCode_of_lt _ _ _ _ (by simp [hx]; omega), List.getD_append _ _ _ _ (by omega)]
  have htr_before_n : tr_before.getD n false = false := by
    rw [getD_evalCode_of_lt _ _ _ _ (by simp [hx]), List.getD_append_right _ _ _ _ (by omega),
      hx, Nat.sub_self]; rfl
  obtain ⟨hblock_len, hblock_val⟩ := hblock j tr_before htr_before_len htr_before_x htr_before_n
  have hout_lt : (if n = 0 then 0 else n + 5 * ((j + 1) * n)) <
      (evalCode Boolean.interpretation false tr_before block).length := by
    rw [hblock_len]; split_ifs <;> omega
  rw [getD_evalCode_of_lt _ _ _ _ hout_lt, hblock_val, List.getD_eq_getElem _ _ hj_lt]

/-! ### Polynomial-Time Computability of `M(1^n, u)` -/

/-- One step of `isoWalkVertices` is computable in deterministic polynomial time. -/
private theorem computableInPolyTime_isoWalkStep :
    ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ =>
        isoWalkStep (eccConst * q.1.1.1) (isoStartBits q.1.1.1) q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encUnary encBits) (encPair encNat (encList encNat))) encUnary)
      (encPair encNat (encList encNat)) := by
  let encIn := encPair encUnary encBits
  let encSt := encPair encNat (encList encNat)
  let encStepIn := encPair (encPair encIn encSt) encUnary
  have hq1 := ComputableInPolyTime.fst (encPair encIn encSt) encUnary
  have hqj := ComputableInPolyTime.snd (encPair encIn encSt) encUnary
  have hqp := (ComputableInPolyTime.fst encIn encSt).comp hq1
  have hqst := (ComputableInPolyTime.snd encIn encSt).comp hq1
  have hqn_u : ComputableInPolyTime (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ => q.1.1.1)
      encStepIn encUnary := (ComputableInPolyTime.fst encUnary encBits).comp hqp
  have hqu : ComputableInPolyTime (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ => q.1.1.2)
      encStepIn encBits := (ComputableInPolyTime.snd encUnary encBits).comp hqp
  have hqm : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ => eccConst * q.1.1.1) encStepIn encNat :=
    ComputableInPolyTime.binary_mul.comp
      ((ComputableInPolyTime.const eccConst).prod (computableInPolyTime_unaryToBinary.comp hqn_u))
  have hqm0 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ => decide (eccConst * q.1.1.1 = 0))
      encStepIn encBool :=
    (ComputableInPolyTime.binary_le' hqm (ComputableInPolyTime.const 0)).of_enc_eq fun q => by simp
  have hqb0 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ => isoStartBits q.1.1.1)
      encStepIn encUnary :=
    ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.natBits.comp hqm)).of_enc_eq
      fun _ => congrArg encUnary rfl
  have hpos : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ => isoStartBits q.1.1.1 + 6 * q.2)
      encStepIn encUnary :=
    ComputableInPolyTime.unary_add.comp
      (hqb0.prod (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 6).prod hqj)))
  have hslice := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsDropWithInput hqu hpos) (ComputableInPolyTime.const 6)
  have hval6 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ =>
        binaryValue ((q.1.1.2.drop (isoStartBits q.1.1.1 + 6 * q.2)).take 6))
      encStepIn encNat :=
    ComputableInPolyTime.bitsBinaryValue.comp hslice
  let encFin64 : Fin 64 ↪ List Bool :=
    ⟨fun r => encNat r.val, fun _ _ h => Fin.ext (encNat.injective h)⟩
  have hmod64 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ =>
        (⟨binaryValue ((q.1.1.2.drop (isoStartBits q.1.1.1 + 6 * q.2)).take 6) % 64,
          Nat.mod_lt _ (by omega)⟩ : Fin 64)) encStepIn encFin64 :=
    (ComputableInPolyTime.binary_mod' hval6 (ComputableInPolyTime.const 64)).of_enc_eq fun _ => rfl
  have hlbl : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ =>
        labelOfNat6 (binaryValue ((q.1.1.2.drop (isoStartBits q.1.1.1 + 6 * q.2)).take 6)))
      encStepIn (encFinite ExplicitExpanderLabel) :=
    ((ComputableInPolyTime.of_finite (fun r : Fin 64 => labelOfNat6 r.val)
        (encIn := encFin64) (encOut := encFinite ExplicitExpanderLabel)).comp hmod64).of_enc_eq
      fun q => congrArg (encFinite ExplicitExpanderLabel) (by
        simp only [Function.comp_apply, labelOfNat6, Nat.mod_mod])
  have hnxt : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ =>
        stronglyExplicitNeighbor (eccConst * q.1.1.1, q.1.2.1,
          labelOfNat6 (binaryValue ((q.1.1.2.drop (isoStartBits q.1.1.1 + 6 * q.2)).take 6))))
      encStepIn encNat :=
    computableInPolyTime_stronglyExplicitNeighbor.comp (hqm.prod (hqst.fst'.prod hlbl))
  have hbranch0 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ => (0, 0 :: q.1.2.2)) encStepIn encSt :=
    (ComputableInPolyTime.const 0).prod
      ((ComputableInPolyTime.cons encNat).comp ((ComputableInPolyTime.const 0).prod hqst.snd'))
  have hbranch1 : ComputableInPolyTime
      (fun q : ((ℕ × List Bool) × (ℕ × List ℕ)) × ℕ =>
        let bits := (q.1.1.2.drop (isoStartBits q.1.1.1 + 6 * q.2)).take 6
        let lbl := labelOfNat6 (binaryValue bits)
        let nxt := stronglyExplicitNeighbor (eccConst * q.1.1.1, q.1.2.1, lbl)
        (nxt, nxt :: q.1.2.2)) encStepIn encSt :=
    hnxt.prod ((ComputableInPolyTime.cons encNat).comp (hnxt.prod hqst.snd'))
  exact (hqm0.ite' hbranch0 hbranch1).of_enc_eq fun q =>
    congrArg encSt (by simp only [isoWalkStep, decide_eq_true_eq])

/-- Invariant bounding vertex values and trace length during the `isoWalkStep` fold. -/
private theorem isoWalkStep_foldl_bound (m b0 : ℕ) (u : List Bool) (l : List ℕ) (st : ℕ × List ℕ)
    (h1 : m = 0 → st.1 = 0) (h2 : 0 < m → st.1 < m)
    (h3 : ∀ x ∈ st.2, (m = 0 → x = 0) ∧ (0 < m → x < m)) :
    let res := l.foldl (isoWalkStep m b0 u) st
    ((m = 0 → res.1 = 0) ∧ (0 < m → res.1 < m)) ∧
    (∀ x ∈ res.2, (m = 0 → x = 0) ∧ (0 < m → x < m)) ∧
    res.2.length = st.2.length + l.length := by
  induction l generalizing st with
  | nil => exact ⟨⟨h1, h2⟩, h3, by simp⟩
  | cons a rest ih =>
    dsimp only
    rw [List.foldl_cons]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · have hstep : isoWalkStep 0 b0 u st a = (0, 0 :: st.2) := by simp [isoWalkStep]
      rw [hstep]
      have h3' : ∀ x ∈ (0 : ℕ) :: st.2, ((0 : ℕ) = 0 → x = 0) ∧ (0 < (0 : ℕ) → x < 0) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨fun _ => rfl, fun h => nomatch h⟩
        · exact h3 x hx
      obtain ⟨ha, hb, hc⟩ := ih (0, 0 :: st.2) (fun _ => rfl) (fun h => nomatch h) h3'
      refine ⟨ha, hb, ?_⟩
      simp only [List.length_cons] at hc ⊢
      omega
    · have hm0 : m ≠ 0 := by omega
      let lbl := labelOfNat6 (binaryValue ((u.drop (b0 + 6 * a)).take 6))
      let nxt := stronglyExplicitNeighbor (m, st.1, lbl)
      have hstep : isoWalkStep m b0 u st a = (nxt, nxt :: st.2) := by
        simp [isoWalkStep, hm0, lbl, nxt]
      rw [hstep]
      have hnxt_lt : nxt < m := by
        have hst_lt : st.1 < m := h2 hmpos
        dsimp only [nxt]
        rw [stronglyExplicitNeighbor_eq m ⟨st.1, hst_lt⟩ lbl]
        exact ((stronglyExplicitExpander m).neighbor ⟨st.1, hst_lt⟩ lbl).isLt
      have h3' : ∀ x ∈ nxt :: st.2, (m = 0 → x = 0) ∧ (0 < m → x < m) := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨fun h => absurd h hm0, fun _ => hnxt_lt⟩
        · exact h3 x hx
      obtain ⟨ha, hb, hc⟩ := ih (nxt, nxt :: st.2) (fun h => absurd h hm0) (fun _ => hnxt_lt) h3'
      refine ⟨ha, hb, ?_⟩
      simp only [List.length_cons] at hc ⊢
      omega

/-- Initial accumulator `(v0, [v0])` for the `isoWalkVertices` fold. -/
private def isoWalkInit (p : ℕ × List Bool) : ℕ × List ℕ :=
  let v0 := if eccConst * p.1 = 0 then 0
    else binaryValue (p.2.take (isoStartBits p.1)) % (eccConst * p.1)
  (v0, [v0])

/-- Prefix-length encoding bound for intermediate states of the `isoWalkVertices` fold. -/
private theorem isoWalkVertices_foldl_enc_le (p : ℕ × List Bool) (i : ℕ) :
    let encIn := encPair encUnary encBits
    let encSt := encPair encNat (encList encNat)
    let C0 : ℕ := Nat.clog 2 eccConst + 10
    (encSt (((List.range ((p.2.length - isoStartBits p.1) / 6)).take i).foldl
      (isoWalkStep (eccConst * p.1) (isoStartBits p.1) p.2) (isoWalkInit p))).length ≤
      10 * ((encIn p).length + C0) ^ 2 := by
  dsimp only
  let encIn := encPair encUnary encBits
  let encSt := encPair encNat (encList encNat)
  let C0 : ℕ := Nat.clog 2 eccConst + 10
  let m := eccConst * p.1
  let b0 := isoStartBits p.1
  let v0 := if m = 0 then 0 else binaryValue (p.2.take b0) % m
  have hv0_0 : m = 0 → v0 = 0 := fun hm0 => by simp [v0, hm0]
  have hv0_lt : 0 < m → v0 < m := fun hmpos => by
    dsimp only [v0]; rw [ite_eq_right (by omega)]; exact Nat.mod_lt _ hmpos
  obtain ⟨⟨h1, h2⟩, hmem, hlen_res⟩ := isoWalkStep_foldl_bound m b0 p.2
    ((List.range ((p.2.length - b0) / 6)).take i) (v0, [v0]) hv0_0 hv0_lt
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact ⟨hv0_0, hv0_lt⟩)
  have hbit_bound : ∀ x : ℕ, (m = 0 → x = 0) → (0 < m → x < m) → (encNat x).length ≤ b0 := by
    intro x hx0 hxlt
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hx0 hm0]; simp
    · rw [encNat_apply, Nat.size_eq_bits_len]
      have hle := Nat.size_le_size (hxlt hmpos).le
      simpa only [b0, isoStartBits, Nat.size_eq_bits_len] using hle
  have hb0_le : b0 ≤ (encIn p).length + Nat.clog 2 eccConst + 1 := by
    have hlen_p1 : p.1 ≤ (encIn p).length := by
      simp only [encIn, length_encPair, encUnary_apply, List.length_replicate]; omega
    have hclog : Nat.clog 2 (p.1 + 1) ≤ p.1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    have := isoStartBits_le_clog_const p.1
    omega
  have hlist_enc_le : ∀ l : List ℕ, (∀ x ∈ l, (encNat x).length ≤ b0) →
      (encList encNat l).length ≤ l.length * (2 * b0 + 2) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hxs
      have hx := hxs x (List.mem_cons_self ..)
      have htl := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      simp only [encList_cons, List.length_append, length_frame, List.length_cons]
      have hadd : (xs.length + 1) * (2 * b0 + 2) =
          xs.length * (2 * b0 + 2) + (2 * b0 + 2) := by ring
      omega
  have hlen_p2 : p.2.length ≤ (encIn p).length := by
    simp only [encIn, length_encPair, encBits_apply]; omega
  let res := ((List.range ((p.2.length - b0) / 6)).take i).foldl (isoWalkStep m b0 p.2) (v0, [v0])
  have hres1 : (encNat res.1).length ≤ b0 := hbit_bound res.1 h1 h2
  have hres2 : (encList encNat res.2).length ≤ res.2.length * (2 * b0 + 2) :=
    hlist_enc_le res.2 fun x hx => hbit_bound x (hmem x hx).1 (hmem x hx).2
  have hres2_len : res.2.length ≤ (encIn p).length + 1 := by
    have htake_le : ((List.range ((p.2.length - b0) / 6)).take i).length ≤ p.2.length := by
      simp only [List.length_take, List.length_range]
      exact (Nat.min_le_right _ _).trans (Nat.div_le_self _ _ |>.trans (Nat.sub_le _ _))
    have hlen' : res.2.length = 1 + ((List.range ((p.2.length - b0) / 6)).take i).length := by
      simpa only [res, List.length_singleton] using hlen_res
    omega
  change (encSt res).length ≤ 10 * ((encIn p).length + C0) ^ 2
  simp only [encSt, length_encPair]
  let K := (encIn p).length + C0
  have hA : 2 * (encNat res.1).length + 1 ≤ 2 * K := by dsimp only [K, C0]; omega
  have hB : res.2.length * (2 * b0 + 2) ≤ K * (2 * K) :=
    Nat.mul_le_mul (by dsimp only [K, C0]; omega) (by dsimp only [K, C0]; omega)
  change 2 * (encNat res.1).length + 1 + (encList encNat res.2).length ≤ 10 * K ^ 2
  calc 2 * (encNat res.1).length + 1 + (encList encNat res.2).length
      ≤ 2 * K + K * (2 * K) := Nat.add_le_add hA (hres2.trans hB)
    _ ≤ 2 * (K * K) + 2 * (K * K) := by
        have hK1 : K ≤ K * K := Nat.le_mul_self K
        have : K * (2 * K) = 2 * (K * K) := by ring
        omega
    _ ≤ 10 * K ^ 2 := by rw [sq]; omega

/-- `isoWalkVertices` is computable in deterministic time `poly(n, |u|)`. -/
theorem computableInPolyTime_isoWalkVertices :
    ComputableInPolyTime (fun p : ℕ × List Bool => isoWalkVertices p.1 p.2)
      (encPair encUnary encBits) (encList encNat) := by
  let encIn := encPair encUnary encBits
  have hn_u : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encIn encBits :=
    ComputableInPolyTime.snd _ _
  have hn_b : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encIn encNat :=
    computableInPolyTime_unaryToBinary.comp hn_u
  have hm : ComputableInPolyTime (fun p : ℕ × List Bool => eccConst * p.1) encIn encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const eccConst).prod hn_b)
  have hb0_u : ComputableInPolyTime (fun p : ℕ × List Bool => isoStartBits p.1) encIn encUnary :=
    ((ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.natBits.comp hm)).of_enc_eq
      fun _ => congrArg encUnary rfl
  have hulen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length) encIn encUnary :=
    (ComputableInPolyTime.length encBool).comp hu
  have hdiff_u : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length - isoStartBits p.1)
      encIn encUnary :=
    ComputableInPolyTime.unary_sub.comp (hulen.prod hb0_u)
  have hsteps_u : ComputableInPolyTime
      (fun p : ℕ × List Bool => (p.2.length - isoStartBits p.1) / 6) encIn encUnary := by
    have hdiff_b := computableInPolyTime_unaryToBinary.comp hdiff_u
    have hq_b := ComputableInPolyTime.binary_div' hdiff_b (ComputableInPolyTime.const 6)
    refine (ComputableInPolyTime.binary_min_unary' hdiff_u hq_b).of_enc_eq fun p =>
      congrArg encUnary ?_
    exact (Nat.min_eq_right (Nat.div_le_self _ _)).symm
  have hm0 : ComputableInPolyTime (fun p : ℕ × List Bool => decide (eccConst * p.1 = 0))
      encIn encBool :=
    (ComputableInPolyTime.binary_le' hm (ComputableInPolyTime.const 0)).of_enc_eq fun p => by simp
  have hv0 : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        if eccConst * p.1 = 0 then 0
        else binaryValue (p.2.take (isoStartBits p.1)) % (eccConst * p.1))
      encIn encNat :=
    (hm0.ite' (ComputableInPolyTime.const 0)
      (ComputableInPolyTime.binary_mod'
        (ComputableInPolyTime.bitsBinaryValue.comp
          (ComputableInPolyTime.bitsTakeWithInput hu hb0_u))
        hm)).of_enc_eq fun p => by simp only [decide_eq_true_eq, Function.comp_apply]
  have hinit : ComputableInPolyTime isoWalkInit encIn (encPair encNat (encList encNat)) :=
    (hv0.prod ((ComputableInPolyTime.cons encNat).comp
      (hv0.prod (ComputableInPolyTime.const [])))).of_enc_eq fun _ =>
        congrArg (encPair encNat (encList encNat)) rfl
  let encSt := encPair encNat (encList encNat)
  let C0 : ℕ := Nat.clog 2 eccConst + 10
  have hfold := ComputableInPolyTime.foldlWith
    (encIn := encIn) (encP := encIn) (encA := encUnary) (encL := encList encUnary) (encB := encSt)
    (par := id)
    (list := fun p => List.range ((p.2.length - isoStartBits p.1) / 6))
    (init := isoWalkInit)
    (step := fun p st j => isoWalkStep (eccConst * p.1) (isoStartBits p.1) p.2 st j)
    ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hsteps_u)
    hinit computableInPolyTime_isoWalkStep
    (B := fun p => 10 * ((encIn p).length + C0) ^ 2)
    (PolyBounded.of_forall_le (10 * C0 ^ 2) 2 fun p => by
      have hC0 : 1 ≤ C0 := by dsimp only [C0]; omega
      have h1 : (encIn p).length + C0 ≤ C0 * ((encIn p).length + 1) := by
        have : (encIn p).length ≤ C0 * (encIn p).length := Nat.le_mul_of_pos_left _ hC0
        linarith
      have h2 := Nat.pow_le_pow_left h1 2
      simpa only [mul_pow, ← mul_assoc] using Nat.mul_le_mul_left 10 h2)
    fun p i _ => isoWalkVertices_foldl_enc_le p i
  exact ((ComputableInPolyTime.listReverse encNat).comp hfold.snd').of_enc_eq fun p =>
    congrArg (encList encNat)
      (by simp only [isoWalkVertices, isoWalkInit, Function.comp_apply, id_eq])

/-- `isolationCircuitCode` is computable in deterministic polynomial time in `n + |u|`. -/
theorem computableInPolyTime_isolationCircuitCode :
    ComputableInPolyTime (fun p : ℕ × List Bool => isolationCircuitCode p.1 p.2)
      (encPair encUnary encBits) Boolean.encCode := by
  let encIn := encPair encUnary encBits
  have hn_u : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encIn encUnary :=
    ComputableInPolyTime.fst _ _
  have hn_b : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encIn encNat :=
    computableInPolyTime_unaryToBinary.comp hn_u
  have hvs := computableInPolyTime_isoWalkVertices
  have hvs_len : ComputableInPolyTime (fun p : ℕ × List Bool => (isoWalkVertices p.1 p.2).length)
      encIn encUnary :=
    (ComputableInPolyTime.length encNat).comp hvs
  have hj_range := ComputableInPolyTime.range.comp hvs_len
  have houts : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range (isoWalkVertices p.1 p.2).length).map fun j =>
          if p.1 = 0 then 0 else p.1 + 5 * ((j + 1) * p.1))
      encIn (encList encNat) := by
    let encPJ := encPair encIn encUnary
    have hp := ComputableInPolyTime.fst encIn encUnary
    have hj_u := ComputableInPolyTime.snd encIn encUnary
    have hpn_u := hn_u.comp hp
    have hpn_b := hn_b.comp hp
    have hj_b := computableInPolyTime_unaryToBinary.comp hj_u
    have hn0 : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => decide (q.1.1 = 0))
        encPJ encBool :=
      (ComputableInPolyTime.unary_le.comp (hpn_u.prod (ComputableInPolyTime.const 0))).of_enc_eq
        fun q => by simp
    have hwire := ComputableInPolyTime.binary_add' hpn_b
      (ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.const 5).prod
          (ComputableInPolyTime.binary_mul.comp
            ((ComputableInPolyTime.binary_add' hj_b (ComputableInPolyTime.const 1)).prod hpn_b))))
    exact ComputableInPolyTime.mapWithInput hj_range
      ((hn0.ite' (ComputableInPolyTime.const 0) hwire).of_enc_eq fun q => by
        simp only [decide_eq_true_eq, Function.comp_apply, id_eq])
  have hgates_inner : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        (List.range (isoWalkVertices p.1 p.2).length).flatMap fun j =>
          (List.range p.1).flatMap fun i =>
            xorStepGates p.1 ((isoWalkVertices p.1 p.2).getD j 0) j i)
      encIn (encList Boolean.encGate) := by
    let encPJ := encPair encIn encUnary
    let encPJI := encPair encPJ encUnary
    have hstep_body : ComputableInPolyTime
        (fun r : ((ℕ × List Bool) × ℕ) × ℕ =>
          xorStepGates r.1.1.1 ((isoWalkVertices r.1.1.1 r.1.1.2).getD r.1.2 0) r.1.2 r.2)
        encPJI (encList Boolean.encGate) := by
      have hr1 := ComputableInPolyTime.fst encPJ encUnary
      have hri_u := ComputableInPolyTime.snd encPJ encUnary
      have hrp := (ComputableInPolyTime.fst encIn encUnary).comp hr1
      have hrj_u := (ComputableInPolyTime.snd encIn encUnary).comp hr1
      have hrn_u := hn_u.comp hrp
      have hrn_b := hn_b.comp hrp
      have hrj_b := computableInPolyTime_unaryToBinary.comp hrj_u
      have hri_b := computableInPolyTime_unaryToBinary.comp hri_u
      have hrv : ComputableInPolyTime
          (fun r : ((ℕ × List Bool) × ℕ) × ℕ =>
            (isoWalkVertices r.1.1.1 r.1.1.2).getD r.1.2 0) encPJI encNat :=
        ComputableInPolyTime.listGetDWithInput (hvs.comp hrp) hrj_u 0
      have hbasis : ComputableInPolyTime
          (fun r : ((ℕ × List Bool) × ℕ) × ℕ => basisVec r.1.1.1 r.2) encPJI encBits := by
        have hrg : ComputableInPolyTime
            (fun r : ((ℕ × List Bool) × ℕ) × ℕ => List.range r.1.1.1) encPJI (encList encUnary) :=
          ComputableInPolyTime.range.comp hrn_u
        have hbit : ComputableInPolyTime
            (fun q : (((ℕ × List Bool) × ℕ) × ℕ) × ℕ => decide (q.2 = q.1.2))
            (encPair encPJI encUnary) encBool :=
          ComputableInPolyTime.decide_eq'
            (ComputableInPolyTime.snd encPJI encUnary)
            (hri_u.comp (ComputableInPolyTime.fst encPJI encUnary))
        refine (ComputableInPolyTime.mapToBitsWithInput
          (f := fun (r : ((ℕ × List Bool) × ℕ) × ℕ) (j : ℕ) => decide (j = r.2)) hrg hbit).of_enc_eq
          fun r => congrArg encBits ?_
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        have hj' : j < r.1.1.1 := by simpa using hj
        rw [← List.getD_eq_getElem _ false (by simpa using hj), getD_basisVec]
        simp [hj']
      have hecc : ComputableInPolyTime
          (fun r : ((ℕ × List Bool) × ℕ) × ℕ =>
            eccBit r.1.1.1 (basisVec r.1.1.1 r.2) ((isoWalkVertices r.1.1.1 r.1.1.2).getD r.1.2 0))
          encPJI encBool :=
        (computableInPolyTime_eccBit.comp (hbasis.prod hrv)).of_enc_eq fun r => by
          simp only [Function.comp_apply, length_basisVec]
      have hidx := ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul.comp (hrj_b.prod hrn_b)) hri_b
      have h5idx := ComputableInPolyTime.binary_mul.comp
        ((ComputableInPolyTime.const 5).prod hidx)
      have hn5 := ComputableInPolyTime.binary_add' hrn_b h5idx
      have hw0 := ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add' hrn_b (ComputableInPolyTime.const 1)) h5idx
      have hw1 := ComputableInPolyTime.binary_add' hw0 (ComputableInPolyTime.const 1)
      have hw2 := ComputableInPolyTime.binary_add' hw0 (ComputableInPolyTime.const 2)
      have hw3 := ComputableInPolyTime.binary_add' hw0 (ComputableInPolyTime.const 3)
      have hi0 : ComputableInPolyTime (fun r : ((ℕ × List Bool) × ℕ) × ℕ => decide (r.2 = 0))
          encPJI encBool :=
        (ComputableInPolyTime.unary_le.comp (hri_u.prod (ComputableInPolyTime.const 0))).of_enc_eq
          fun r => by simp
      have hprev : ComputableInPolyTime
          (fun r : ((ℕ × List Bool) × ℕ) × ℕ =>
            if r.2 = 0 then r.1.1.1 else r.1.1.1 + 5 * (r.1.2 * r.1.1.1 + r.2))
          encPJI encNat :=
        (hi0.ite' hrn_b hn5).of_enc_eq fun r => by
          simp only [decide_eq_true_eq, Function.comp_apply, id_eq]
      have hrhs := hecc.ite' hri_b hrn_b
      let mk1 (op : Boolean.Op) (w : (((ℕ × List Bool) × ℕ) × ℕ) → ℕ)
          (hw : ComputableInPolyTime w encPJI encNat) :
          ComputableInPolyTime (fun r => (op, [w r])) encPJI Boolean.encGate :=
        (ComputableInPolyTime.const op).prod
          ((ComputableInPolyTime.cons encNat).comp (hw.prod (ComputableInPolyTime.const [])))
      let mk2 (op : Boolean.Op) (w1 w2 : (((ℕ × List Bool) × ℕ) × ℕ) → ℕ)
          (hw1 : ComputableInPolyTime w1 encPJI encNat)
          (hw2 : ComputableInPolyTime w2 encPJI encNat) :
          ComputableInPolyTime (fun r => (op, [w1 r, w2 r])) encPJI Boolean.encGate :=
        (ComputableInPolyTime.const op).prod
          ((ComputableInPolyTime.cons encNat).comp
            (hw1.prod ((ComputableInPolyTime.cons encNat).comp
              (hw2.prod (ComputableInPolyTime.const [])))))
      have hg0 := mk1 .not _ hprev
      have hg1 := mk1 .not _ hrhs
      have hg2 := mk2 .and _ _ hprev hw1
      have hg3 := mk2 .and _ _ hw0 hrhs
      have hg4 := mk2 .or _ _ hw2 hw3
      exact ((ComputableInPolyTime.cons Boolean.encGate).comp (hg0.prod
        ((ComputableInPolyTime.cons Boolean.encGate).comp (hg1.prod
          ((ComputableInPolyTime.cons Boolean.encGate).comp (hg2.prod
            ((ComputableInPolyTime.cons Boolean.encGate).comp (hg3.prod
              ((ComputableInPolyTime.cons Boolean.encGate).comp
                (hg4.prod (ComputableInPolyTime.const []))))))))))).of_enc_eq fun _ =>
        congrArg (encList Boolean.encGate) rfl
    have hvertex_body : ComputableInPolyTime
        (fun q : (ℕ × List Bool) × ℕ =>
          (List.range q.1.1).flatMap fun i =>
            xorStepGates q.1.1 ((isoWalkVertices q.1.1 q.1.2).getD q.2 0) q.2 i)
        encPJ (encList Boolean.encGate) :=
      ComputableInPolyTime.flatMapWithInput
        (ComputableInPolyTime.range.comp (hn_u.comp (ComputableInPolyTime.fst encIn encUnary)))
        hstep_body
    exact ComputableInPolyTime.flatMapWithInput hj_range hvertex_body
  have hgates := (ComputableInPolyTime.cons Boolean.encGate).comp
    ((ComputableInPolyTime.const ((Boolean.Op.const false, []) : Boolean.Op × List ℕ)).prod
      hgates_inner)
  exact (hgates.prod houts).of_enc_eq fun _ => congrArg Boolean.encCode rfl

end Papers.lipics_icalp_2021_94
