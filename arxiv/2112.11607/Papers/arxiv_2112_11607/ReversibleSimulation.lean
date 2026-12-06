module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "The Complexity of Iterated
   Reversible Computation", arXiv:2112.11607, https://arxiv.org/abs/2112.11607, DOI:
   https://doi.org/10.46298/theoretics.23.10. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11607.ReversibleCircuits

import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Section 2 (continued): Reversible Simulation of Polynomial-Time Invertible Bijections

This module formalizes **Lemma 2 (`lem_invertible_to_reversible`, Jacopini–Mentrasti–Sontacchi)**
of David Eppstein, *The Complexity of Iterated Reversible Computation* (`arXiv:2112.11607`):

Every polynomial-time invertible bijection `f` can be simulated on zero-padded inputs by a
polynomial-time reversible function `f̂` using polynomial padding `p(n)`:
`f̂ (pad (p.eval n) x) = pad (p.eval n) (f x)` for every bitstring `x` of length `n`.

The proof compiles uniform polynomial-time De Morgan circuits for `f` and `f⁻¹` (obtained via
`Cslib.Complexity.CircuitValue.exists_uniformCircuits`) into universal fixed-arity reversible
circuits (`UnivRevGate`), using Bennett's three-stage uncomputation:
1. Compute `y ← f(x)` into zeroed padding wires (reusing scratch ancilla wires bit-by-bit);
2. Uncompute `x ← x ⊕ f⁻¹(y) = 0` using the uniform circuit for `f⁻¹`;
3. Swap `y` into the `x` wires via 3-CNOT swaps, leaving all padding wires zero.
-/

namespace Papers.arxiv_2112_11607

open Turing.MultiTapeTM Cslib.Circuits
open Cslib.Circuits.Boolean (Op signature interpretation encOp encGate encCode)

/-! ### Disjoint-wire commutativity for reversible circuits -/

/-- Whether a universal reversible gate touches wire `t`. -/
private def UnivRevGate.touches (g : UnivRevGate) (t : ℕ) : Prop :=
  match g with
  | .not a => a = t
  | .cnot c a => c = t ∨ a = t
  | .toffoli c₁ c₂ a => c₁ = t ∨ c₂ = t ∨ a = t
  | .fredkin c a b => c = t ∨ a = t ∨ b = t

private theorem UnivRevGate.eval_toggleBit_comm {g : UnivRevGate} {x : List Bool} {t : ℕ}
    (hnt : ¬ g.touches t) :
    g.eval (toggleBit x t) = toggleBit (g.eval x) t := by
  have hget : ∀ (s : List Bool) (k : ℕ) (hk : k < s.length), s[k] = s.getD k false :=
    fun s k hk => by simp [List.getD_eq_getElem?_getD, hk]
  have htoggle_comm : ∀ (l : List Bool) (a b : ℕ), a ≠ b →
      toggleBit (toggleBit l a) b = toggleBit (toggleBit l b) a := fun l a b hab => by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    rw [hget _ j hj₁, hget _ j hj₂]; simp only [length_toggleBit] at hj₁ hj₂
    by_cases hja : a = j
    · subst hja
      rw [getD_toggleBit_ne _ hab.symm, getD_toggleBit_eq _ hj₁,
        getD_toggleBit_eq _ (by simpa using hj₁), getD_toggleBit_ne _ hab.symm]
    · by_cases hjb : b = j
      · subst hjb
        rw [getD_toggleBit_eq _ (by simpa using hj₁), getD_toggleBit_ne _ hja,
          getD_toggleBit_ne _ hja, getD_toggleBit_eq _ hj₁]
      · rw [getD_toggleBit_ne _ hjb, getD_toggleBit_ne _ hja,
          getD_toggleBit_ne _ hja, getD_toggleBit_ne _ hjb]
  have hswap_toggle : ∀ (l : List Bool) (a b c : ℕ), a ≠ c → b ≠ c →
      swapBits (toggleBit l c) a b = toggleBit (swapBits l a b) c := fun l a b c hac hbc => by
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    rw [hget _ j hj₁, hget _ j hj₂]; simp only [length_swapBits, length_toggleBit] at hj₁ hj₂
    by_cases hjc : c = j
    · subst hjc
      rw [getD_toggleBit_eq _ (by simpa using hj₁), swapBits_def, getD_set_ne _ _ _ _ _ hbc,
        getD_set_ne _ _ _ _ _ hac, getD_toggleBit_eq _ hj₁, swapBits_def, getD_set_ne _ _ _ _ _ hbc,
        getD_set_ne _ _ _ _ _ hac]
    · rw [getD_toggleBit_ne _ hjc]
      by_cases hjb : b = j
      · subst hjb
        rw [swapBits_def, getD_set_eq _ _ _ _ (by simpa using hj₁), getD_toggleBit_ne _ hac.symm,
          swapBits_def, getD_set_eq _ _ _ _ (by simpa using hj₁)]
      · by_cases hja : a = j
        · subst hja
          rw [swapBits_def, getD_set_ne _ _ _ _ _ hjb, getD_set_eq _ _ _ _ (by simpa using hj₁),
            getD_toggleBit_ne _ hbc.symm, swapBits_def, getD_set_ne _ _ _ _ _ hjb,
            getD_set_eq _ _ _ _ (by simpa using hj₁)]
        · rw [swapBits_def, getD_set_ne _ _ _ _ _ hjb, getD_set_ne _ _ _ _ _ hja,
            getD_toggleBit_ne _ hjc, swapBits_def, getD_set_ne _ _ _ _ _ hjb,
            getD_set_ne _ _ _ _ _ hja]
  cases g with
  | not a => exact htoggle_comm x t a (Ne.symm hnt)
  | cnot c a =>
    simp only [UnivRevGate.touches, not_or] at hnt
    simp only [UnivRevGate.eval_def, getD_toggleBit_ne _ (Ne.symm hnt.1)]
    split_ifs
    · exact htoggle_comm x t a (Ne.symm hnt.2)
    · rfl
  | toffoli c₁ c₂ a =>
    simp only [UnivRevGate.touches, not_or] at hnt
    simp only [UnivRevGate.eval_def, getD_toggleBit_ne _ (Ne.symm hnt.1),
      getD_toggleBit_ne _ (Ne.symm hnt.2.1)]
    split_ifs
    · exact htoggle_comm x t a (Ne.symm hnt.2.2)
    · rfl
  | fredkin c a b =>
    simp only [UnivRevGate.touches, not_or] at hnt
    simp only [UnivRevGate.eval_def, getD_toggleBit_ne _ (Ne.symm hnt.1)]
    split_ifs
    · exact hswap_toggle x a b t hnt.2.1 hnt.2.2
    · rfl

private theorem evalRevCircuit_toggleBit_comm {gs : List UnivRevGate} {x : List Bool} {t : ℕ}
    (hnt : ∀ g ∈ gs, ¬ g.touches t) :
    evalRevCircuit gs (toggleBit x t) = toggleBit (evalRevCircuit gs x) t := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalRevCircuit_def, List.foldl_cons]
    rw [g.eval_toggleBit_comm (hnt g List.mem_cons_self)]
    exact ih (fun g' hg' => hnt g' (List.mem_cons_of_mem _ hg'))

/-- Conjugating a `cnot outW t` gate by `fwd` (whose gates do not touch `t`) XORs wire `t` with
the value of `outW` in `evalRevCircuit fwd x`, restoring all other wires to `x`. -/
private theorem evalRevCircuit_conjugate_cnot {fwd : List UnivRevGate} {x : List Bool}
    {outW t : ℕ} (hwf : UnivRevCircuitWF x.length fwd = true)
    (hnt : ∀ g ∈ fwd, ¬ g.touches t) :
    evalRevCircuit (fwd ++ [.cnot outW t] ++ fwd.reverse) x =
      if (evalRevCircuit fwd x).getD outW false then toggleBit x t else x := by
  rw [evalRevCircuit_append, evalRevCircuit_append]
  have hmid : evalRevCircuit [.cnot outW t] (evalRevCircuit fwd x) =
      if (evalRevCircuit fwd x).getD outW false then
        toggleBit (evalRevCircuit fwd x) t
      else evalRevCircuit fwd x := rfl
  rw [hmid]
  split_ifs with h
  · have hnt_rev : ∀ g ∈ fwd.reverse, ¬ g.touches t := fun g hg =>
      hnt g (List.mem_reverse.mp hg)
    rw [evalRevCircuit_toggleBit_comm hnt_rev, evalRevCircuit_reverse hwf]
  · exact evalRevCircuit_reverse hwf

/-! ### Compiling De Morgan Boolean circuits into universal reversible circuits -/

private def dmPhysWire (inBase n w : ℕ) : ℕ :=
  if w < n then inBase + w else w

private def compileDMGate (inBase n k : ℕ) (g : Op × List ℕ) : List UnivRevGate :=
  let pt := 2 * n + k
  match g.1 with
  | .const false => []
  | .const true => [.not pt]
  | .not =>
      let pa := dmPhysWire inBase n (g.2.getD 0 0)
      [.not pt, .cnot pa pt]
  | .and =>
      let pa := dmPhysWire inBase n (g.2.getD 0 0)
      let pb := dmPhysWire inBase n (g.2.getD 1 0)
      if pa = pb then [.cnot pa pt] else [.toffoli pa pb pt]
  | .or =>
      let pa := dmPhysWire inBase n (g.2.getD 0 0)
      let pb := dmPhysWire inBase n (g.2.getD 1 0)
      if pa = pb then [.cnot pa pt]
      else [.not pa, .not pb, .toffoli pa pb pt, .not pa, .not pb, .not pt]

private def compileDMProg (inBase n : ℕ) (gates : List (Op × List ℕ)) :
    List UnivRevGate :=
  (gates.zipIdx).flatMap fun p => compileDMGate inBase n p.2 p.1

private def setMaskGates (n i : ℕ) : List UnivRevGate :=
  (List.range i).map fun j => .not (n + j)

private def compileDMBit (inBase outWireTarget n : ℕ)
    (code : List (Op × List ℕ) × List ℕ) (i : ℕ) : List UnivRevGate :=
  let fwd := setMaskGates n i ++ compileDMProg inBase n code.1
  let outW := dmPhysWire inBase n (code.2.getD 0 0)
  fwd ++ [.cnot outW outWireTarget] ++ fwd.reverse

private def swapRangeGates (p n : ℕ) : List UnivRevGate :=
  (List.range n).flatMap fun i =>
    [.cnot i (p + i), .cnot (p + i) i, .cnot i (p + i)]

private def bennettCircuit (p n : ℕ)
    (codeF codeInv : List (Op × List ℕ) × List ℕ) : List UnivRevGate :=
  let stage1 := (List.range n).flatMap fun i => compileDMBit p i n codeF i
  let stage2 := (List.range n).flatMap fun i => compileDMBit 0 (p + i) n codeInv i
  stage1 ++ stage2 ++ swapRangeGates p n

/-! ### Correctness of `compileDMProg` and `compileDMBit` -/

private theorem dmPhysWire_lt {inBase p n w G : ℕ}
    (hBase : inBase = 0 ∨ inBase = p) (hp : 2 * n + G ≤ p) (hw : w < 2 * n + G) :
    dmPhysWire inBase n w < p + n := by
  unfold dmPhysWire
  split_ifs with h
  · rcases hBase with rfl | rfl <;> omega
  · omega

private theorem dmPhysWire_ne_target {inBase p n k w G : ℕ}
    (hBase : inBase = 0 ∨ inBase = p) (hp : 2 * n + G ≤ p) (hk : k < G) (hw : w < 2 * n + k) :
    dmPhysWire inBase n w ≠ 2 * n + k := by
  unfold dmPhysWire
  split_ifs with h
  · rcases hBase with rfl | rfl <;> omega
  · omega

private theorem dmPhysWire_ne_outTarget {inBase p n w G outT : ℕ}
    (hCfg : (inBase = p ∧ outT < n) ∨ (inBase = 0 ∧ p ≤ outT ∧ outT < p + n))
    (hp : 2 * n + G ≤ p) (hw : w < 2 * n + G) :
    dmPhysWire inBase n w ≠ outT := by
  unfold dmPhysWire
  split_ifs with h
  · rcases hCfg with ⟨rfl, hout⟩ | ⟨rfl, hout1, _⟩ <;> omega
  · rcases hCfg with ⟨rfl, hout⟩ | ⟨rfl, hout1, _⟩ <;> omega

private theorem compileDMGate_wf {inBase p n k G : ℕ} {g : Op × List ℕ}
    (hBase : inBase = 0 ∨ inBase = p) (hp : 2 * n + G ≤ p) (hk : k < G)
    (hg : g.2.length = signature.Arity g.1 ∧ ∀ i ∈ g.2, i < 2 * n + k) :
    UnivRevCircuitWF (p + n) (compileDMGate inBase n k g) = true := by
  rcases g with ⟨op, args⟩
  have hpt_lt : 2 * n + k < p + n := by omega
  have harg : ∀ j, j < args.length → args.getD j 0 < 2 * n + k := fun j hj => by
    simpa [List.getD_eq_getElem?_getD, hj] using hg.2 _ (List.getElem_mem hj)
  cases op with
  | const b => cases b <;> simp [compileDMGate, UnivRevCircuitWF_def, UnivRevGate.wf_def, hpt_lt]
  | not =>
    have h0 : args.getD 0 0 < 2 * n + k := harg 0 (by simp [hg.1])
    set a0 := args.getD 0 0
    have hpa_lt := dmPhysWire_lt hBase hp (by omega : a0 < 2 * n + G)
    have hpa_ne := dmPhysWire_ne_target hBase hp hk h0
    simp only [compileDMGate, UnivRevCircuitWF_def, UnivRevGate.wf_def, List.all_cons, List.all_nil,
      Bool.and_eq_true, decide_eq_true_eq, and_true]
    exact ⟨hpt_lt, ⟨hpa_lt, hpt_lt⟩, hpa_ne⟩
  | and =>
    have h0 : args.getD 0 0 < 2 * n + k := harg 0 (by simp [hg.1])
    have h1 : args.getD 1 0 < 2 * n + k := harg 1 (by simp [hg.1])
    set a0 := args.getD 0 0; set a1 := args.getD 1 0
    have hpa_lt := dmPhysWire_lt hBase hp (by omega : a0 < 2 * n + G)
    have hpb_lt := dmPhysWire_lt hBase hp (by omega : a1 < 2 * n + G)
    have hpa_ne := dmPhysWire_ne_target hBase hp hk h0
    have hpb_ne := dmPhysWire_ne_target hBase hp hk h1
    dsimp only [compileDMGate]; split_ifs with hab <;>
      simp only [UnivRevCircuitWF_def, UnivRevGate.wf_def, List.all_cons, List.all_nil,
        Bool.and_eq_true,
        decide_eq_true_eq, and_true]
    · exact ⟨⟨hpa_lt, hpt_lt⟩, hpa_ne⟩
    · exact ⟨⟨⟨⟨⟨hpa_lt, hpb_lt⟩, hpt_lt⟩, hab⟩, hpa_ne⟩, hpb_ne⟩
  | or =>
    have h0 : args.getD 0 0 < 2 * n + k := harg 0 (by simp [hg.1])
    have h1 : args.getD 1 0 < 2 * n + k := harg 1 (by simp [hg.1])
    set a0 := args.getD 0 0; set a1 := args.getD 1 0
    have hpa_lt := dmPhysWire_lt hBase hp (by omega : a0 < 2 * n + G)
    have hpb_lt := dmPhysWire_lt hBase hp (by omega : a1 < 2 * n + G)
    have hpa_ne := dmPhysWire_ne_target hBase hp hk h0
    have hpb_ne := dmPhysWire_ne_target hBase hp hk h1
    dsimp only [compileDMGate]; split_ifs with hab <;>
      simp only [UnivRevCircuitWF_def, UnivRevGate.wf_def, List.all_cons, List.all_nil,
        Bool.and_eq_true,
        decide_eq_true_eq, and_true]
    · exact ⟨⟨hpa_lt, hpt_lt⟩, hpa_ne⟩
    · exact ⟨hpa_lt, hpb_lt, ⟨⟨⟨⟨⟨hpa_lt, hpb_lt⟩, hpt_lt⟩, hab⟩, hpa_ne⟩, hpb_ne⟩,
        hpa_lt, hpb_lt, hpt_lt⟩

private theorem compileDMGate_not_touches {inBase p n k G outT : ℕ} {g : Op × List ℕ}
    (hCfg : (inBase = p ∧ outT < n) ∨ (inBase = 0 ∧ p ≤ outT ∧ outT < p + n))
    (hp : 2 * n + G ≤ p) (hk : k < G)
    (hg : g.2.length = signature.Arity g.1 ∧ ∀ i ∈ g.2, i < 2 * n + k) :
    ∀ u ∈ compileDMGate inBase n k g, ¬ u.touches outT := by
  rcases g with ⟨op, args⟩
  have hpt_ne : 2 * n + k ≠ outT := by rcases hCfg with ⟨_, hout⟩ | ⟨_, hout1, _⟩ <;> omega
  have harg : ∀ j, j < args.length → args.getD j 0 < 2 * n + k := fun j hj => by
    simpa [List.getD_eq_getElem?_getD, hj] using hg.2 _ (List.getElem_mem hj)
  cases op with
  | const b => cases b <;> simp [compileDMGate, UnivRevGate.touches, hpt_ne]
  | not =>
    have h0 : args.getD 0 0 < 2 * n + k := harg 0 (by simp [hg.1])
    set a0 := args.getD 0 0
    have hpa_ne := dmPhysWire_ne_outTarget hCfg hp (by omega : a0 < 2 * n + G)
    intro u hu; simp only [compileDMGate, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl <;> simp only [UnivRevGate.touches, not_or]
    · exact hpt_ne
    · exact ⟨hpa_ne, hpt_ne⟩
  | and =>
    have h0 : args.getD 0 0 < 2 * n + k := harg 0 (by simp [hg.1])
    have h1 : args.getD 1 0 < 2 * n + k := harg 1 (by simp [hg.1])
    set a0 := args.getD 0 0; set a1 := args.getD 1 0
    have hpa_ne := dmPhysWire_ne_outTarget hCfg hp (by omega : a0 < 2 * n + G)
    have hpb_ne := dmPhysWire_ne_outTarget hCfg hp (by omega : a1 < 2 * n + G)
    intro u hu; dsimp only [compileDMGate] at hu
    split_ifs at hu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu
      simp only [UnivRevGate.touches, not_or]; exact ⟨hpa_ne, hpt_ne⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu
      simp only [UnivRevGate.touches, not_or]; exact ⟨hpa_ne, hpb_ne, hpt_ne⟩
  | or =>
    have h0 : args.getD 0 0 < 2 * n + k := harg 0 (by simp [hg.1])
    have h1 : args.getD 1 0 < 2 * n + k := harg 1 (by simp [hg.1])
    set a0 := args.getD 0 0; set a1 := args.getD 1 0
    have hpa_ne := dmPhysWire_ne_outTarget hCfg hp (by omega : a0 < 2 * n + G)
    have hpb_ne := dmPhysWire_ne_outTarget hCfg hp (by omega : a1 < 2 * n + G)
    intro u hu; dsimp only [compileDMGate] at hu
    split_ifs at hu
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; subst hu
      simp only [UnivRevGate.touches, not_or]; exact ⟨hpa_ne, hpt_ne⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [UnivRevGate.touches, not_or]
      · exact hpa_ne
      · exact hpb_ne
      · exact ⟨hpa_ne, hpb_ne, hpt_ne⟩
      · exact hpa_ne
      · exact hpb_ne
      · exact hpt_ne

/-- Evaluating `compileDMGate` on a wire state `s` sets wire `2 * n + k` (initially `false`) to
the gate's Boolean output and leaves all other wires unchanged. -/
private theorem eval_compileDMGate {inBase p n k G : ℕ}
    (line : Line signature (2 * n) k) (s : List Bool)
    (hBase : inBase = 0 ∨ inBase = p) (hp : 2 * n + G ≤ p) (hk : k < G)
    (hlen : s.length = p + n) (hzero : s.getD (2 * n + k) false = false) :
    let val : Bool := interpretation line.op
      (fun a => s.getD (dmPhysWire inBase n (line.wires a).toNat) false)
    evalRevCircuit (compileDMGate inBase n k line.code) s = s.set (2 * n + k) val := by
  rcases line with ⟨op, wires⟩
  have hne : ∀ (a : Fin (signature.Arity op)),
      dmPhysWire inBase n (wires a).toNat ≠ 2 * n + k := fun a =>
    dmPhysWire_ne_target hBase hp hk (Wire.toNat_lt (wires a))
  have hlt : ∀ (a : Fin (signature.Arity op)),
      dmPhysWire inBase n (wires a).toNat < s.length := fun a => by
    have := dmPhysWire_lt hBase hp (by have := Wire.toNat_lt (wires a); omega :
      (wires a).toNat < 2 * n + G)
    omega
  have hset_eq_self : ∀ (l : List Bool) (j : ℕ) (b : Bool),
      l.getD j false = b → l.set j b = l := fun l j b hb => by
    refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
    by_cases hij : j = idx
    · subst hij
      simp only [List.length_set] at h1
      rw [List.getElem_set_self]
      simpa [List.getD_eq_getElem?_getD, h2] using hb.symm
    · rw [List.getElem_set_ne hij]
  cases op with
  | const b =>
    cases b
    · simp only [compileDMGate, Line.code, evalRevCircuit_def, List.foldl_nil, interpretation]
      exact (hset_eq_self s (2 * n + k) false hzero).symm
    · simp only [compileDMGate, Line.code, evalRevCircuit_def, List.foldl_cons, List.foldl_nil,
        UnivRevGate.eval_def, toggleBit_def, hzero, Bool.not_false, interpretation]
  | not =>
    have ha : (Line.mk (σ := signature) Op.not wires).code.2.getD 0 0 = (wires 0).toNat := by
      simp [Line.code, List.getD_eq_getElem?_getD]
    have hane := hne (0 : Fin 1)
    change evalRevCircuit [.not (2 * n + k),
      .cnot (dmPhysWire inBase n ((Line.mk (σ := signature) Op.not wires).code.2.getD 0 0))
        (2 * n + k)] s = _
    rw [ha]
    simp only [evalRevCircuit_def, List.foldl_cons, List.foldl_nil, UnivRevGate.eval_def,
      interpretation]
    rw [getD_toggleBit_ne _ hane.symm]
    cases hval : s.getD (dmPhysWire inBase n (wires 0).toNat) false
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, toggleBit_def, hzero]
    · simp only [↓reduceIte, Bool.not_true, toggleBit_toggleBit]
      exact (hset_eq_self s (2 * n + k) false hzero).symm
  | and =>
    have h0 : (Line.mk (σ := signature) Op.and wires).code.2.getD 0 0 = (wires 0).toNat := by
      simp [Line.code, List.getD_eq_getElem?_getD]
    have h1 : (Line.mk (σ := signature) Op.and wires).code.2.getD 1 0 = (wires 1).toNat := by
      simp [Line.code, List.getD_eq_getElem?_getD]
    change evalRevCircuit (if dmPhysWire inBase n
          ((Line.mk (σ := signature) Op.and wires).code.2.getD 0 0) =
        dmPhysWire inBase n ((Line.mk (σ := signature) Op.and wires).code.2.getD 1 0)
      then [.cnot (dmPhysWire inBase n
        ((Line.mk (σ := signature) Op.and wires).code.2.getD 0 0)) (2 * n + k)]
      else [.toffoli (dmPhysWire inBase n
          ((Line.mk (σ := signature) Op.and wires).code.2.getD 0 0))
        (dmPhysWire inBase n ((Line.mk (σ := signature) Op.and wires).code.2.getD 1 0))
        (2 * n + k)]) s = _
    rw [h0, h1]
    dsimp only [interpretation]
    set pa := dmPhysWire inBase n (wires 0).toNat
    set pb := dmPhysWire inBase n (wires 1).toNat
    split_ifs with hab
    · simp only [evalRevCircuit_def, List.foldl_cons, List.foldl_nil, UnivRevGate.eval_def, hab]
      cases hvb : s.getD pb false
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        exact (hset_eq_self s (2 * n + k) false hzero).symm
      · simp only [↓reduceIte, Bool.true_and, toggleBit_def, hzero, Bool.not_false]
    · simp only [evalRevCircuit_def, List.foldl_cons, List.foldl_nil, UnivRevGate.eval_def]
      cases hva : s.getD pa false <;> cases hvb : s.getD pb false
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact (hset_eq_self s (2 * n + k) false hzero).symm
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact (hset_eq_self s (2 * n + k) false hzero).symm
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact (hset_eq_self s (2 * n + k) false hzero).symm
      · simp only [Bool.true_and, ↓reduceIte, toggleBit_def, hzero, Bool.not_false]
  | or =>
    have h0 : (Line.mk (σ := signature) Op.or wires).code.2.getD 0 0 = (wires 0).toNat := by
      simp [Line.code, List.getD_eq_getElem?_getD]
    have h1 : (Line.mk (σ := signature) Op.or wires).code.2.getD 1 0 = (wires 1).toNat := by
      simp [Line.code, List.getD_eq_getElem?_getD]
    have hane := hne (0 : Fin 2)
    have hbne := hne (1 : Fin 2)
    have halt := hlt (0 : Fin 2)
    have hblt := hlt (1 : Fin 2)
    change evalRevCircuit (if dmPhysWire inBase n
          ((Line.mk (σ := signature) Op.or wires).code.2.getD 0 0) =
        dmPhysWire inBase n ((Line.mk (σ := signature) Op.or wires).code.2.getD 1 0)
      then [.cnot (dmPhysWire inBase n
        ((Line.mk (σ := signature) Op.or wires).code.2.getD 0 0)) (2 * n + k)]
      else [.not (dmPhysWire inBase n ((Line.mk (σ := signature) Op.or wires).code.2.getD 0 0)),
        .not (dmPhysWire inBase n ((Line.mk (σ := signature) Op.or wires).code.2.getD 1 0)),
        .toffoli (dmPhysWire inBase n ((Line.mk (σ := signature) Op.or wires).code.2.getD 0 0))
          (dmPhysWire inBase n ((Line.mk (σ := signature) Op.or wires).code.2.getD 1 0))
          (2 * n + k),
        .not (dmPhysWire inBase n ((Line.mk (σ := signature) Op.or wires).code.2.getD 0 0)),
        .not (dmPhysWire inBase n ((Line.mk (σ := signature) Op.or wires).code.2.getD 1 0)),
        .not (2 * n + k)]) s = _
    rw [h0, h1]
    dsimp only [interpretation]
    set pa := dmPhysWire inBase n (wires 0).toNat
    set pb := dmPhysWire inBase n (wires 1).toNat
    split_ifs with hab
    · simp only [evalRevCircuit_def, List.foldl_cons, List.foldl_nil, UnivRevGate.eval_def, hab]
      cases hvb : s.getD pb false
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        exact (hset_eq_self s (2 * n + k) false hzero).symm
      · simp only [↓reduceIte, Bool.true_or, toggleBit_def, hzero, Bool.not_false]
    · simp only [evalRevCircuit_def, List.foldl_cons, List.foldl_nil, UnivRevGate.eval_def]
      have hga : (toggleBit (toggleBit s pa) pb).getD pa false = !(s.getD pa false) := by
        rw [getD_toggleBit_ne _ (Ne.symm hab), getD_toggleBit_eq _ halt]
      have hgb : (toggleBit (toggleBit s pa) pb).getD pb false = !(s.getD pb false) := by
        rw [getD_toggleBit_eq _ (by simpa using hblt), getD_toggleBit_ne _ hab]
      rw [hga, hgb]
      have hcomm_a : ∀ l : List Bool,
          toggleBit (toggleBit l (2 * n + k)) pa = toggleBit (toggleBit l pa) (2 * n + k) :=
        fun l => UnivRevGate.eval_toggleBit_comm (g := .not pa) (t := 2 * n + k)
          (by simp [UnivRevGate.touches, hane])
      have hcomm_b : ∀ l : List Bool,
          toggleBit (toggleBit l (2 * n + k)) pb = toggleBit (toggleBit l pb) (2 * n + k) :=
        fun l => UnivRevGate.eval_toggleBit_comm (g := .not pb) (t := 2 * n + k)
          (by simp [UnivRevGate.touches, hbne])
      have hcomm_ab : ∀ l : List Bool,
          toggleBit (toggleBit l pb) pa = toggleBit (toggleBit l pa) pb :=
        fun l => UnivRevGate.eval_toggleBit_comm (g := .not pa) (t := pb)
          (by simp [UnivRevGate.touches, hab])
      cases hva : s.getD pa false <;> cases hvb : s.getD pb false
      · simp only [Bool.not_false, Bool.true_and, ↓reduceIte, Bool.false_or]
        rw [hcomm_a, hcomm_ab, toggleBit_toggleBit, hcomm_b, toggleBit_toggleBit,
          toggleBit_toggleBit]
        exact (hset_eq_self s (2 * n + k) false hzero).symm
      · simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          Bool.false_or, hcomm_ab, toggleBit_toggleBit]; rw [toggleBit_def, hzero]; rfl
      · simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          Bool.true_or, hcomm_ab, toggleBit_toggleBit]; rw [toggleBit_def, hzero]; rfl
      · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Bool.true_or,
          hcomm_ab, toggleBit_toggleBit]; rw [toggleBit_def, hzero]; rfl

/-- Evaluating `compileDMProg` on a `Program signature (2 * n) G` writes `prog.trace` into
wires `2 * n .. 2 * n + G - 1`, preserving all other wires. -/
private theorem eval_compileDMProg {inBase p n G : ℕ}
    (prog : Program signature (2 * n) G) (s : List Bool)
    (hBase : inBase = 0 ∨ inBase = p) (hp : 2 * n + G ≤ p)
    (hlen : s.length = p + n)
    (hanc : ∀ j < G, s.getD (2 * n + j) false = false) :
    let inp : Fin (2 * n) → Bool := fun j => s.getD (dmPhysWire inBase n j.val) false
    let s' := evalRevCircuit (compileDMProg inBase n prog.code) s
    (∀ w : Wire (2 * n) G, s'.getD (dmPhysWire inBase n w.toNat) false =
      prog.trace interpretation inp w) ∧
    (∀ j, (j < 2 * n ∨ 2 * n + G ≤ j) → s'.getD j false = s.getD j false) := by
  induction prog with
  | empty =>
    refine ⟨fun w => ?_, fun _ _ => rfl⟩
    cases w with
    | input i => simp [compileDMProg, evalRevCircuit_def, Program.trace]
    | gate j => exact Fin.elim0 j
  | @gate k q line ih =>
    have hq := ih (by omega) (fun j hj => hanc j (by omega))
    have hzip : ((q.gate line).code).zipIdx = q.code.zipIdx ++ [(line.code, k)] := by
      rw [Program.code_gate, List.zipIdx_append, Program.length_code, zero_add]
      rfl
    have hprog : compileDMProg inBase n (q.gate line).code =
        compileDMProg inBase n q.code ++ compileDMGate inBase n k line.code := by
      unfold compileDMProg
      rw [hzip, List.flatMap_append]
      simp
    set s₁ := evalRevCircuit (compileDMProg inBase n q.code) s
    have hs₁_len : s₁.length = p + n := by simp [s₁, hlen]
    have hs₁_zero : s₁.getD (2 * n + k) false = false := by
      rw [hq.2 (2 * n + k) (Or.inr le_rfl)]
      exact hanc k (Nat.lt_succ_self k)
    have hstep := eval_compileDMGate (inBase := inBase) (p := p) (G := k + 1) line s₁
      hBase hp (Nat.lt_succ_self k) hs₁_len hs₁_zero
    have hs'_eq : evalRevCircuit (compileDMProg inBase n (q.gate line).code) s =
        s₁.set (2 * n + k) (interpretation line.op
          (fun a => s₁.getD (dmPhysWire inBase n (line.wires a).toNat) false)) := by
      rw [hprog, evalRevCircuit_append]
      exact hstep
    have hline_eq : interpretation line.op
        (fun a => s₁.getD (dmPhysWire inBase n (line.wires a).toNat) false) =
        line.eval interpretation
          (fun j : Fin (2 * n) => s.getD (dmPhysWire inBase n j.val) false)
          (q.eval interpretation
            (fun j : Fin (2 * n) => s.getD (dmPhysWire inBase n j.val) false)) := by
      unfold Line.eval
      congr 1; funext a
      exact hq.1 (line.wires a)
    rw [hs'_eq, hline_eq]
    refine ⟨fun w => ?_, fun j hj => ?_⟩
    · cases w with
      | input i =>
        have hne : dmPhysWire inBase n i.val ≠ 2 * n + k :=
          dmPhysWire_ne_target hBase hp (Nat.lt_succ_self k) (by omega)
        have hi_nat : (Wire.input i : Wire (2 * n) (k + 1)).toNat = i.val := rfl
        rw [hi_nat, getD_set_ne _ _ _ _ _ hne.symm]
        simpa [Program.trace] using hq.1 (.input i)
      | gate j =>
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · have hpt_lt : 2 * n + k < s₁.length := by omega
          have hpw : dmPhysWire inBase n (Wire.gate (Fin.last k) : Wire (2 * n) (k + 1)).toNat =
              2 * n + k := by
            have hnot : ¬ (2 * n + k < n) := by omega
            simp [dmPhysWire, Wire.toNat_gate, hnot]
          rw [hpw, getD_set_eq _ _ _ _ hpt_lt]
          simp [Program.trace]
        · have hpw : dmPhysWire inBase n (Wire.gate j'.castSucc : Wire (2 * n) (k + 1)).toNat =
              2 * n + j'.val := by
            have hnot : ¬ (2 * n + j'.val < n) := by omega
            simp [dmPhysWire, Wire.toNat_gate, hnot]
          have hne : 2 * n + k ≠ 2 * n + j'.val := by omega
          rw [hpw, getD_set_ne _ _ _ _ _ hne]
          have hq' := hq.1 (.gate j')
          have hpw' : dmPhysWire inBase n (Wire.gate j' : Wire (2 * n) k).toNat =
            2 * n + j'.val := by
            have hnot : ¬ (2 * n + j'.val < n) := by omega
            simp [dmPhysWire, Wire.toNat_gate, hnot]
          rw [hpw'] at hq'
          simpa [Program.trace] using hq'
    · have hne : 2 * n + k ≠ j := by omega
      rw [getD_set_ne _ _ _ _ _ hne]
      exact hq.2 j (by omega)

/-- Evaluating `setMaskGates n i` flips exactly the mask wires `n .. n + i - 1`. -/
private theorem eval_setMaskGates (n i : ℕ) (s : List Bool) (hi : n + i ≤ s.length) :
    ∀ j, (evalRevCircuit (setMaskGates n i) s).getD j false =
      if n ≤ j ∧ j < n + i then !(s.getD j false) else s.getD j false := by
  induction i with
  | zero => intro j; simp [setMaskGates, evalRevCircuit_def]
  | succ k ih =>
    intro j
    have hrg : setMaskGates n (k + 1) = setMaskGates n k ++ [.not (n + k)] := by
      simp [setMaskGates, List.range_succ]
    rw [hrg, evalRevCircuit_append]
    change (toggleBit (evalRevCircuit (setMaskGates n k) s) (n + k)).getD j false = _
    by_cases hjk : n + k = j
    · subst hjk
      have hlt : n + k < (evalRevCircuit (setMaskGates n k) s).length := by
        rw [length_evalRevCircuit]; omega
      rw [getD_toggleBit_eq _ hlt, ih (by omega) (n + k)]
      simp
    · rw [getD_toggleBit_ne _ hjk, ih (by omega) j]
      by_cases h1 : n ≤ j ∧ j < n + k
      · have h2 : n ≤ j ∧ j < n + (k + 1) := by omega
        simp [h1, h2]
      · have h2 : ¬ (n ≤ j ∧ j < n + (k + 1)) := by omega
        simp [h1, h2]

/-- Evaluating `compileDMBit` XORs wire `outT` with `c.eval interpretation (x ++ u_i) 0`, leaving
every other wire of `s` unchanged. -/
private theorem eval_compileDMBit {inBase outT p n : ℕ}
    (c : Circuit signature (2 * n) 1) (i : ℕ) (s : List Bool)
    (hCfg : (inBase = p ∧ outT < n) ∨ (inBase = 0 ∧ p ≤ outT ∧ outT < p + n))
    (hp : 2 * n + c.size ≤ p) (hi : i < n) (hlen : s.length = p + n)
    (hzero : ∀ j, n ≤ j → j < p → s.getD j false = false) :
    let inp : Fin (2 * n) → Bool := fun j =>
      if j.val < n then s.getD (inBase + j.val) false
      else decide (j.val < n + i)
    evalRevCircuit (compileDMBit inBase outT n c.code i) s =
      if c.eval interpretation inp 0 then toggleBit s outT else s := by
  have hBase : inBase = 0 ∨ inBase = p := by
    rcases hCfg with ⟨rfl, _⟩ | ⟨rfl, _, _⟩
    · exact Or.inr rfl
    · exact Or.inl rfl
  let fwd := setMaskGates n i ++ compileDMProg inBase n c.code.1
  have hcode_wf : Program.IsCodeFrom signature (2 * n) 0 c.code.1 := by
    rw [← Program.isSome_ofCode_iff]
    simp [Circuit.code]
  have hfwd_wf : UnivRevCircuitWF s.length fwd = true := by
    rw [hlen]
    simp only [fwd, UnivRevCircuitWF_def, List.all_append, Bool.and_eq_true]
    constructor
    · simp only [setMaskGates, List.all_map, List.all_eq_true, Function.comp_apply,
        List.mem_range]
      intro j hj
      simp only [UnivRevGate.wf_def, decide_eq_true_eq]
      omega
    · simp only [compileDMProg, List.all_eq_true, List.mem_flatMap]
      rintro g ⟨⟨gate, k⟩, hgk, hg⟩
      rw [List.mem_zipIdx_iff_getElem?] at hgk
      have hk : k < c.code.1.length := by
        by_contra h
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hgk; cases hgk
      rw [List.getElem?_eq_getElem hk] at hgk
      injection hgk with hgeq
      subst hgeq
      have hkf : k < c.size := Circuit.length_code_fst c ▸ hk
      have hgate_wf := hcode_wf.getElem k hk
      have hwf_gate := compileDMGate_wf hBase hp hkf hgate_wf
      simp only [UnivRevCircuitWF_def, List.all_eq_true] at hwf_gate
      exact hwf_gate g hg
  have hfwd_nt : ∀ g ∈ fwd, ¬ g.touches outT := by
    intro g hg
    simp only [fwd, List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [setMaskGates, List.mem_map, List.mem_range] at hg
      obtain ⟨j, hj, rfl⟩ := hg
      simp only [UnivRevGate.touches]
      rcases hCfg with ⟨_, hout⟩ | ⟨_, hout1, _⟩ <;> omega
    · simp only [compileDMProg, List.mem_flatMap] at hg
      obtain ⟨⟨gate, k⟩, hgk, hg⟩ := hg
      rw [List.mem_zipIdx_iff_getElem?] at hgk
      have hk : k < c.code.1.length := by
        by_contra h
        rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hgk; cases hgk
      rw [List.getElem?_eq_getElem hk] at hgk
      injection hgk with hgeq
      subst hgeq
      have hkf : k < c.size := Circuit.length_code_fst c ▸ hk
      have hgate_wf := hcode_wf.getElem k hk
      exact compileDMGate_not_touches hCfg hp hkf hgate_wf g hg
  have hconj := evalRevCircuit_conjugate_cnot (fwd := fwd) (x := s)
    (outW := dmPhysWire inBase n (c.code.2.getD 0 0)) (t := outT) hfwd_wf hfwd_nt
  change evalRevCircuit (fwd ++ [.cnot (dmPhysWire inBase n (c.code.2.getD 0 0)) outT] ++
    fwd.reverse) s = _
  rw [hconj]
  set sMask := evalRevCircuit (setMaskGates n i) s
  have hsMask_len : sMask.length = p + n := by simp [sMask, hlen]
  have hsMask_anc : ∀ j < c.size, sMask.getD (2 * n + j) false = false := fun j hj => by
    rw [eval_setMaskGates n i s (by omega)]
    have hnot : ¬ (n ≤ 2 * n + j ∧ 2 * n + j < n + i) := by omega
    simp only [hnot, ↓reduceIte]
    exact hzero (2 * n + j) (by omega) (by omega)
  have hprog := eval_compileDMProg (inBase := inBase) (p := p) c.program sMask hBase hp
    hsMask_len hsMask_anc
  have hfwd_eval : evalRevCircuit fwd s =
    evalRevCircuit (compileDMProg inBase n c.code.1) sMask := by
    simp [fwd, sMask, evalRevCircuit_append]
  rw [hfwd_eval]
  have hout_eq : c.code.2.getD 0 0 = (c.outputs 0).toNat := by
    simp [Circuit.code, List.getD_eq_getElem?_getD]
  rw [hout_eq]
  have htrace := hprog.1 (c.outputs 0)
  have hinp_eq : (fun j : Fin (2 * n) => sMask.getD (dmPhysWire inBase n j.val) false) =
      (fun j : Fin (2 * n) =>
        if j.val < n then s.getD (inBase + j.val) false else decide (j.val < n + i)) := by
    funext j
    rw [eval_setMaskGates n i s (by omega)]
    unfold dmPhysWire
    by_cases hlt : j.val < n
    · have hnot : ¬ (n ≤ inBase + j.val ∧ inBase + j.val < n + i) := by
        rcases hBase with rfl | rfl <;> omega
      simp only [hlt, hnot, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      by_cases hmask : j.val < n + i
      · have hm1 : n ≤ j.val := by omega
        simp only [hm1, hmask, and_self, ↓reduceIte, decide_true]
        rw [hzero j.val (by omega) (by omega), Bool.not_false]
      · simp only [hmask, and_false, ↓reduceIte, decide_false]
        exact hzero j.val (by omega) (by omega)
  rw [hinp_eq] at htrace
  change (if (evalRevCircuit (compileDMProg inBase n c.program.code) sMask).getD
      (dmPhysWire inBase n (c.outputs 0).toNat) false then toggleBit s outT else s) = _
  rw [htrace]
  rfl

/-! ### Stage-by-stage verification of `bennettCircuit` -/

private theorem eval_swapRangeGates (p n : ℕ) (hp : n ≤ p) (s : List Bool) (hlen : s.length =
    p + n) :
    ∀ j, (evalRevCircuit (swapRangeGates p n) s).getD j false =
      if j < n then s.getD (p + j) false
      else if p ≤ j ∧ j < p + n then s.getD (j - p) false
      else s.getD j false := by
  have hswap1 : ∀ (a b : ℕ) (l : List Bool), a < l.length → b < l.length → a ≠ b →
      evalRevCircuit [.cnot a b, .cnot b a, .cnot a b] l = swapBits l a b := by
    intro a b l ha hb hab
    refine List.ext_getElem (by simp) fun j hj₁ hj₂ => ?_
    have hget : ∀ (u : List Bool) (k : ℕ) (hk : k < u.length), u[k] = u.getD k false :=
      fun u k hk => by simp [List.getD_eq_getElem?_getD, hk]
    rw [hget _ j hj₁, hget _ j hj₂]; simp only [length_evalRevCircuit, length_swapBits] at hj₁ hj₂
    simp only [evalRevCircuit_def, List.foldl_cons, List.foldl_nil, UnivRevGate.eval_def]
    cases hva : l.getD a false <;> cases hvb : l.getD b false
    · simp only [Bool.false_eq_true, ↓reduceIte, hvb, hva]
      by_cases hjb : b = j
      · subst j; rw [swapBits_def, getD_set_eq _ _ _ _ (by simpa using hb), hva, hvb]
      · by_cases hja : a = j
        · subst j; rw [swapBits_def, getD_set_ne _ _ _ _ _ hjb, getD_set_eq _ _ _ _ ha, hva, hvb]
        · rw [swapBits_def, getD_set_ne _ _ _ _ _ hjb, getD_set_ne _ _ _ _ _ hja]
    · simp only [Bool.false_eq_true, ↓reduceIte, hvb]
      rw [getD_toggleBit_eq _ ha, hva, Bool.not_false]; simp only [↓reduceIte]
      by_cases hjb : b = j
      · subst j
        rw [getD_toggleBit_eq _ (by simpa using hb), getD_toggleBit_ne _ hab, hvb, Bool.not_true,
          swapBits_def, getD_set_eq _ _ _ _ (by simpa using hb), hva]
      · by_cases hja : a = j
        · subst j
          rw [getD_toggleBit_ne _ hjb, getD_toggleBit_eq _ ha, hva, Bool.not_false,
            swapBits_def, getD_set_ne _ _ _ _ _ hjb, getD_set_eq _ _ _ _ ha, hvb]
        · rw [getD_toggleBit_ne _ hjb, getD_toggleBit_ne _ hja,
            swapBits_def, getD_set_ne _ _ _ _ _ hjb, getD_set_ne _ _ _ _ _ hja]
    · simp only [↓reduceIte]; rw [getD_toggleBit_eq _ hb, hvb, Bool.not_false]
      simp only [↓reduceIte]
      rw [getD_toggleBit_eq _ (by simpa using ha), getD_toggleBit_ne _ hab.symm, hva, Bool.not_true]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hjb : b = j
      · subst j
        rw [getD_toggleBit_ne _ hab, getD_toggleBit_eq _ hb, hvb, Bool.not_false,
          swapBits_def, getD_set_eq _ _ _ _ (by simpa using hb), hva]
      · by_cases hja : a = j
        · subst j
          rw [getD_toggleBit_eq _ (by simpa using ha), getD_toggleBit_ne _ hab.symm, hva,
            Bool.not_true, swapBits_def, getD_set_ne _ _ _ _ _ hjb, getD_set_eq _ _ _ _ ha, hvb]
        · rw [getD_toggleBit_ne _ hja, getD_toggleBit_ne _ hjb,
            swapBits_def, getD_set_ne _ _ _ _ _ hjb, getD_set_ne _ _ _ _ _ hja]
    · simp only [↓reduceIte]; rw [getD_toggleBit_eq _ hb, hvb, Bool.not_true]
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [getD_toggleBit_ne _ hab.symm, hva]
      simp only [↓reduceIte, toggleBit_toggleBit]
      by_cases hjb : b = j
      · subst j; rw [swapBits_def, getD_set_eq _ _ _ _ (by simpa using hb), hva, hvb]
      · by_cases hja : a = j
        · subst j; rw [swapBits_def, getD_set_ne _ _ _ _ _ hjb, getD_set_eq _ _ _ _ ha, hva, hvb]
        · rw [swapBits_def, getD_set_ne _ _ _ _ _ hjb, getD_set_ne _ _ _ _ _ hja]
  have haux : ∀ m ≤ n, ∀ j,
      (evalRevCircuit ((List.range m).flatMap fun i =>
        [.cnot i (p + i), .cnot (p + i) i, .cnot i (p + i)]) s).getD j false =
        if j < m then s.getD (p + j) false
        else if p ≤ j ∧ j < p + m then s.getD (j - p) false
        else s.getD j false := fun m hm => by
    induction m with
    | zero => intro j; simp [evalRevCircuit_def]
    | succ k ih =>
      intro j
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalRevCircuit_append]
      set sPrev := evalRevCircuit ((List.range k).flatMap fun i =>
        [.cnot i (p + i), .cnot (p + i) i, .cnot i (p + i)]) s
      have hsPrev_len : sPrev.length = p + n := by simp [sPrev, hlen]
      rw [hswap1 k (p + k) sPrev (by omega) (by omega) (by omega)]
      have hih := ih (by omega)
      by_cases hjk : j = k
      · subst j; simp only [Nat.lt_succ_self, ↓reduceIte]
        rw [swapBits_def, getD_set_ne _ _ _ _ _ (by omega), getD_set_eq _ _ _ _ (by omega)]
        have hnot1 : ¬ (p + k < k) := by omega
        have hnot2 : ¬ (p + k < p + k) := by omega
        simpa [sPrev, hnot1, hnot2] using hih (p + k)
      · by_cases hjpk : j = p + k
        · subst j
          have hnot1 : ¬ (p + k < k + 1) := by omega
          have h2 : p ≤ p + k ∧ p + k < p + (k + 1) := by omega
          simp only [hnot1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
          rw [swapBits_def, getD_set_eq _ _ _ _ (by rw [List.length_set]; omega)]
          have hn1 : ¬ (k < k) := by omega
          have hn2 : ¬ (p ≤ k) := by omega
          simpa [sPrev, hn1, hn2] using hih k
        · rw [swapBits_def, getD_set_ne _ _ _ _ _ (Ne.symm hjpk),
          getD_set_ne _ _ _ _ _ (Ne.symm hjk)]
          change sPrev.getD j false = _; rw [hih j]
          by_cases h1 : j < k
          · have h1' : j < k + 1 := by omega
            simp [h1, h1']
          · have h1' : ¬ (j < k + 1) := by omega
            by_cases h2 : p ≤ j ∧ j < p + k
            · have h2' : p ≤ j ∧ j < p + (k + 1) := by omega
              simp [h1, h1', h2, h2']
            · have h2' : ¬ (p ≤ j ∧ j < p + (k + 1)) := by omega
              simp [h1, h1', h2, h2']
  exact haux n le_rfl

/-- Well-formedness of `bennettCircuit` on `p + n` wires. -/
private theorem bennettCircuit_wf {p n : ℕ}
    (cF cInv : Circuit signature (2 * n) 1)
    (hpF : 2 * n + cF.size ≤ p) (hpInv : 2 * n + cInv.size ≤ p) :
    UnivRevCircuitWF (p + n) (bennettCircuit p n cF.code cInv.code) = true := by
  have hbit_wf : ∀ (inBase outT : ℕ) (c : Circuit signature (2 * n) 1) (i : ℕ),
      ((inBase = p ∧ outT < n) ∨ (inBase = 0 ∧ p ≤ outT ∧ outT < p + n)) →
      2 * n + c.size ≤ p → i < n →
      UnivRevCircuitWF (p + n) (compileDMBit inBase outT n c.code i) = true := by
    intro inBase outT c i hCfg hpc hi
    have hBase : inBase = 0 ∨ inBase = p := by
      rcases hCfg with ⟨rfl, _⟩ | ⟨rfl, _, _⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hcode_wf : Program.IsCodeFrom signature (2 * n) 0 c.code.1 := by
      rw [← Program.isSome_ofCode_iff]; simp [Circuit.code]
    have hfwd : UnivRevCircuitWF (p + n) (setMaskGates n i ++ compileDMProg inBase n c.code.1) =
        true := by
      simp only [UnivRevCircuitWF_def, List.all_append, Bool.and_eq_true]
      constructor
      · simp only [setMaskGates, List.all_map, List.all_eq_true, Function.comp_apply,
          List.mem_range]
        intro j hj; simp [UnivRevGate.wf_def]; omega
      · simp only [compileDMProg, List.all_eq_true, List.mem_flatMap]
        rintro g ⟨⟨gate, k⟩, hgk, hg⟩
        rw [List.mem_zipIdx_iff_getElem?] at hgk
        have hk : k < c.code.1.length := by
          by_contra h
          rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hgk; cases hgk
        rw [List.getElem?_eq_getElem hk] at hgk
        injection hgk with hgeq
        subst hgeq
        have hkf : k < c.size := Circuit.length_code_fst c ▸ hk
        have hgate_wf := hcode_wf.getElem k hk
        have hw := compileDMGate_wf hBase hpc hkf hgate_wf
        simp only [UnivRevCircuitWF_def, List.all_eq_true] at hw
        exact hw g hg
    have hout_lt : c.code.2.getD 0 0 < 2 * n + c.size := by
      simp [Circuit.code, List.getD_eq_getElem?_getD, Wire.toNat_lt]
    have houtW_lt := dmPhysWire_lt hBase hpc hout_lt
    have houtW_ne := dmPhysWire_ne_outTarget hCfg hpc hout_lt
    have houtT_lt : outT < p + n := by rcases hCfg with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
    have hfwd_rev :
        UnivRevCircuitWF (p + n) (setMaskGates n i ++ compileDMProg inBase n c.code.1).reverse =
        true := by
      simp only [UnivRevCircuitWF_def, List.all_eq_true, List.mem_reverse] at hfwd ⊢
      exact hfwd
    simp only [compileDMBit, UnivRevCircuitWF_def, List.all_append, Bool.and_eq_true, List.all_cons,
      List.all_nil, and_true]
    refine ⟨⟨by simpa [UnivRevCircuitWF_def] using hfwd, ?_⟩,
      by simpa [UnivRevCircuitWF_def] using hfwd_rev⟩
    simp only [UnivRevGate.wf_def, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨houtW_lt, houtT_lt⟩, houtW_ne⟩
  simp only [bennettCircuit, UnivRevCircuitWF_def, List.all_append, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [List.all_eq_true, List.mem_flatMap, List.mem_range]
    rintro g ⟨i, hi, hg⟩
    have hw := hbit_wf p i cF i (Or.inl ⟨rfl, hi⟩) hpF hi
    simp only [UnivRevCircuitWF_def, List.all_eq_true] at hw
    exact hw g hg
  · simp only [List.all_eq_true, List.mem_flatMap, List.mem_range]
    rintro g ⟨i, hi, hg⟩
    have hw := hbit_wf 0 (p + i) cInv i (Or.inr ⟨rfl, by omega, by omega⟩) hpInv hi
    simp only [UnivRevCircuitWF_def, List.all_eq_true] at hw
    exact hw g hg
  · simp only [swapRangeGates, List.all_eq_true, List.mem_flatMap, List.mem_range]
    rintro g ⟨i, hi, hg⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp [UnivRevGate.wf_def] <;> omega

/-! ### Polynomial-time circuit construction for `bennettCircuit` -/

private theorem computableInPolyTime_dmPhysWire {α : Type} {encIn : α ↪ List Bool}
    {inBase n w : α → ℕ}
    (hB : ComputableInPolyTime inBase encIn encNat)
    (hn : ComputableInPolyTime n encIn encNat)
    (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun a => dmPhysWire (inBase a) (n a) (w a)) encIn encNat :=
  ((ComputableInPolyTime.binary_lt' hw hn).ite
    (ComputableInPolyTime.binary_add' hB hw) hw).of_enc_eq fun a => by
    simp [dmPhysWire]

private theorem computableInPolyTime_univRevGate_mk
    {α : Type} {encIn : α ↪ List Bool} :
    (∀ {t : α → ℕ}, ComputableInPolyTime t encIn encNat →
      ComputableInPolyTime (fun a => UnivRevGate.not (t a)) encIn encUnivRevGate) ∧
    (∀ {c t : α → ℕ}, ComputableInPolyTime c encIn encNat → ComputableInPolyTime t encIn encNat →
      ComputableInPolyTime (fun a => UnivRevGate.cnot (c a) (t a)) encIn encUnivRevGate) ∧
    (∀ {c₁ c₂ t : α → ℕ}, ComputableInPolyTime c₁ encIn encNat →
      ComputableInPolyTime c₂ encIn encNat → ComputableInPolyTime t encIn encNat →
      ComputableInPolyTime (fun a => UnivRevGate.toffoli (c₁ a) (c₂ a) (t a)) encIn
        encUnivRevGate) := by
  refine ⟨fun ht => ?_, fun hc ht => ?_, fun h1 h2 h3 => ?_⟩
  · exact ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 4)) (0 : Fin 4)).prod
      (ht.prod ((ComputableInPolyTime.const (encOut := encNat) 0).prod
        (ComputableInPolyTime.const (encOut := encNat) 0)))).of_enc_eq fun _ => rfl
  · exact ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 4)) (1 : Fin 4)).prod
      (hc.prod (ht.prod (ComputableInPolyTime.const (encOut := encNat) 0)))).of_enc_eq fun _ => rfl
  · exact ((ComputableInPolyTime.const (encOut := encFinEnum (Fin 4)) (2 : Fin 4)).prod
      (h1.prod (h2.prod h3))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_listSingleton {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f encIn encB) :
    ComputableInPolyTime (fun a => [f a]) encIn (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (hf.prod (ComputableInPolyTime.const []))

private theorem computableInPolyTime_listAppend {α β : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → List β}
    (hf : ComputableInPolyTime f encIn (encList encB))
    (hg : ComputableInPolyTime g encIn (encList encB)) :
    ComputableInPolyTime (fun a => f a ++ g a) encIn (encList encB) :=
  (ComputableInPolyTime.listAppend encB).comp (hf.prod hg)

private theorem computableInPolyTime_compileDMGate :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ =>
        compileDMGate p.1.1 p.1.2 p.2.2 p.2.1)
      (encPair (encPair encNat encNat) (encPair encGate encUnary))
      (encList encUnivRevGate) := by
  let E := encPair (encPair encNat encNat) (encPair encGate encUnary)
  have hBase : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => p.1.1) E encNat :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hn : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => p.1.2) E encNat :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hg : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => p.2.1) E
      encGate := (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hk : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => p.2.2) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.snd _ _).comp (.snd _ _))
  have hop : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => p.2.1.1) E
      encOp := (ComputableInPolyTime.fst _ _).comp hg
  have hargs : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => p.2.1.2) E
      (encList encNat) := (ComputableInPolyTime.snd _ _).comp hg
  have hpt : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => 2 * p.1.2 + p.2.2)
      E encNat :=
    (ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hn hn) hk).of_enc_eq
      fun _ => by congr 1; omega
  have ha0 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => p.2.1.2.getD 0 0)
      E encNat :=
    ComputableInPolyTime.listGetDWithInput hargs (ComputableInPolyTime.const 0) 0
  have ha1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => p.2.1.2.getD 1 0)
      E encNat :=
    ComputableInPolyTime.listGetDWithInput hargs (ComputableInPolyTime.const 1) 0
  have hpa := computableInPolyTime_dmPhysWire hBase hn ha0
  have hpb := computableInPolyTime_dmPhysWire hBase hn ha1
  have hmk := computableInPolyTime_univRevGate_mk (encIn := E)
  have hnot_pt := computableInPolyTime_listSingleton (hmk.1 hpt)
  have hnot_pa := computableInPolyTime_listSingleton (hmk.1 hpa)
  have hnot_pb := computableInPolyTime_listSingleton (hmk.1 hpb)
  have hcnot_a := computableInPolyTime_listSingleton (hmk.2.1 hpa hpt)
  have htof := computableInPolyTime_listSingleton (hmk.2.2 hpa hpb hpt)
  have hEqAB := ComputableInPolyTime.decide_eq' hpa hpb
  have hcase_not := computableInPolyTime_listAppend hnot_pt hcnot_a
  have hcase_and := hEqAB.ite hcnot_a htof
  have hcase_or := hEqAB.ite hcnot_a
    (computableInPolyTime_listAppend hnot_pa
      (computableInPolyTime_listAppend hnot_pb
        (computableInPolyTime_listAppend htof
          (computableInPolyTime_listAppend hnot_pa
            (computableInPolyTime_listAppend hnot_pb hnot_pt)))))
  have hopNat : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => p.2.1.1.toNat) E encUnary :=
    hop.of_enc_eq fun _ => rfl
  have h0 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => decide (p.2.1.1.toNat = 0)) E encBool :=
    ComputableInPolyTime.decide_eq' hopNat (ComputableInPolyTime.const 0)
  have h1 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => decide (p.2.1.1.toNat = 1)) E encBool :=
    ComputableInPolyTime.decide_eq' hopNat (ComputableInPolyTime.const 1)
  have h2 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => decide (p.2.1.1.toNat = 2)) E encBool :=
    ComputableInPolyTime.decide_eq' hopNat (ComputableInPolyTime.const 2)
  have h3 : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (Op × List ℕ) × ℕ => decide (p.2.1.1.toNat = 3)) E encBool :=
    ComputableInPolyTime.decide_eq' hopNat (ComputableInPolyTime.const 3)
  exact (h0.ite (ComputableInPolyTime.const [])
    (h1.ite hnot_pt (h2.ite hcase_not (h3.ite hcase_and hcase_or)))).of_enc_eq fun p => by
      rcases p with ⟨⟨inBase, n⟩, ⟨op, args⟩, k⟩
      cases op with
      | const b => cases b <;> simp [compileDMGate, Op.toNat]
      | not => simp [compileDMGate, Op.toNat]
      | and => simp [compileDMGate, Op.toNat]
      | or => simp [compileDMGate, Op.toNat]

private theorem computableInPolyTime_compileDMProg :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (Op × List ℕ) => compileDMProg p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) (encList encGate))
      (encList encUnivRevGate) := by
  let E := encPair (encPair encNat encNat) (encList encGate)
  have hzip : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (Op × List ℕ) => p.2.zipIdx)
      E (encList (encPair encGate encUnary)) :=
    (ComputableInPolyTime.zipIdx encGate).comp (.snd _ _)
  exact (ComputableInPolyTime.flatMapWithInput hzip
    (computableInPolyTime_compileDMGate.comp
      (((ComputableInPolyTime.fst _ _).comp (.fst _ _)).prod (.snd _ _)))).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_setMaskGates :
    ComputableInPolyTime (fun p : ℕ × ℕ => setMaskGates p.1 p.2)
      (encPair encNat encUnary) (encList encUnivRevGate) := by
  let E := encPair encNat encUnary
  have hrg : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.2) E (encList encUnary) :=
    ComputableInPolyTime.range.comp (.snd _ _)
  have hbody : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => UnivRevGate.not (p.1.1 + p.2))
      (encPair E encUnary) encUnivRevGate := by
    have hmk := computableInPolyTime_univRevGate_mk (encIn := encPair E encUnary)
    exact hmk.1 (ComputableInPolyTime.binary_add'
      ((ComputableInPolyTime.fst _ _).comp (.fst _ _))
      (ComputableInPolyTime.unary_to_binary.comp (.snd _ _)))
  exact (ComputableInPolyTime.mapWithInput hrg hbody).of_enc_eq fun _ => rfl

/-- Polynomial-time computability of `compileDMBit` when `i` is given in unary. -/
private theorem computableInPolyTime_compileDMBit' :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) × ℕ =>
        compileDMBit p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      (encPair (encPair encNat (encPair encNat encNat)) (encPair encCode encUnary))
      (encList encUnivRevGate) := by
  let E := encPair (encPair encNat (encPair encNat encNat)) (encPair encCode encUnary)
  have hBase : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) × ℕ => p.1.1) E encNat :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have houtT : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) × ℕ => p.1.2.1) E encNat :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hn : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) × ℕ => p.1.2.2) E encNat :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
  have hcode : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) × ℕ => p.2.1) E encCode :=
    (ComputableInPolyTime.fst _ _).comp (.snd _ _)
  have hi : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) × ℕ => p.2.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  have hgates : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) × ℕ => p.2.1.1) E (encList encGate) :=
    (ComputableInPolyTime.fst _ _).comp hcode
  have houts : ComputableInPolyTime
      (fun p : (ℕ × ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) × ℕ => p.2.1.2) E (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp hcode
  have hmask := computableInPolyTime_setMaskGates.comp (hn.prod hi)
  have hprog := computableInPolyTime_compileDMProg.comp ((hBase.prod hn).prod hgates)
  have hfwd := computableInPolyTime_listAppend hmask hprog
  have hrev := (ComputableInPolyTime.listReverse encUnivRevGate).comp hfwd
  have hout0 := ComputableInPolyTime.listGetDWithInput houts (ComputableInPolyTime.const 0) 0
  have houtW := computableInPolyTime_dmPhysWire hBase hn hout0
  have hmk := computableInPolyTime_univRevGate_mk (encIn := E)
  have hcnot := computableInPolyTime_listSingleton (hmk.2.1 houtW houtT)
  have h1 := computableInPolyTime_listAppend hfwd hcnot
  exact (computableInPolyTime_listAppend h1 hrev).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_swapRangeGates :
    ComputableInPolyTime (fun p : ℕ × ℕ => swapRangeGates p.1 p.2)
      (encPair encNat encUnary) (encList encUnivRevGate) := by
  let E := encPair encNat encUnary
  have hrg : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.2) E (encList encUnary) :=
    ComputableInPolyTime.range.comp (.snd _ _)
  have hbody : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => [.cnot p.2 (p.1.1 + p.2), .cnot (p.1.1 + p.2) p.2, .cnot p.2 (p.1.1 +
        p.2)])
      (encPair E encUnary) (encList encUnivRevGate) := by
    let E2 := encPair E encUnary
    have hp : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) E2 encNat :=
      (ComputableInPolyTime.fst _ _).comp (.fst _ _)
    have hi : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) E2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp (.snd _ _)
    have hpi : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1 + p.2) E2 encNat :=
      ComputableInPolyTime.binary_add' hp hi
    have hmk := computableInPolyTime_univRevGate_mk (encIn := E2)
    have g1 := computableInPolyTime_listSingleton (hmk.2.1 hi hpi)
    have g2 := computableInPolyTime_listSingleton (hmk.2.1 hpi hi)
    exact (computableInPolyTime_listAppend g1 (computableInPolyTime_listAppend g2 g1)).of_enc_eq
      fun _ => rfl
  exact (ComputableInPolyTime.flatMapWithInput hrg hbody).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bennettCircuit :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) × (List (Op × List ℕ) × List ℕ) =>
        bennettCircuit q.1.1 q.1.2 q.2.1 q.2.2)
      (encPair (encPair encNat encUnary) (encPair encCode encCode))
      (encList encUnivRevGate) := by
  let E := encPair (encPair encNat encUnary) (encPair encCode encCode)
  have hp : ComputableInPolyTime (fun q : (ℕ × ℕ) × _ × _ => q.1.1) E encNat :=
    (ComputableInPolyTime.fst _ _).comp (.fst _ _)
  have hnU : ComputableInPolyTime (fun q : (ℕ × ℕ) × _ × _ => q.1.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.fst _ _)
  have hrg : ComputableInPolyTime (fun q : (ℕ × ℕ) × _ × _ => List.range q.1.2) E
      (encList encUnary) := ComputableInPolyTime.range.comp hnU
  have hstage1 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) ×
          (List (Op × List ℕ) × List ℕ) =>
        (List.range q.1.2).flatMap fun i => compileDMBit q.1.1 i q.1.2 q.2.1 i)
      E (encList encUnivRevGate) := by
    let E2 := encPair E encUnary
    have hp2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × _ × _) × ℕ => r.1.1.1) E2 encNat :=
      hp.comp (.fst _ _)
    have hn2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × _ × _) × ℕ => r.1.1.2) E2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hnU.comp (.fst _ _))
    have hcF2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) ×
        (List (Op × List ℕ) × List ℕ)) × ℕ => r.1.2.1) E2 encCode :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
    have hiU : ComputableInPolyTime (fun r : ((ℕ × ℕ) × _ × _) × ℕ => r.2) E2 encUnary := .snd _ _
    have hiN : ComputableInPolyTime (fun r : ((ℕ × ℕ) × _ × _) × ℕ => r.2) E2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp hiU
    have hbody := computableInPolyTime_compileDMBit'.comp
      ((hp2.prod (hiN.prod hn2)).prod (hcF2.prod hiU))
    exact (ComputableInPolyTime.flatMapWithInput hrg hbody).of_enc_eq fun _ => rfl
  have hstage2 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) ×
          (List (Op × List ℕ) × List ℕ) =>
        (List.range q.1.2).flatMap fun i => compileDMBit 0 (q.1.1 + i) q.1.2 q.2.2 i)
      E (encList encUnivRevGate) := by
    let E2 := encPair E encUnary
    have hp2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × _ × _) × ℕ => r.1.1.1) E2 encNat :=
      hp.comp (.fst _ _)
    have hn2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × _ × _) × ℕ => r.1.1.2) E2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hnU.comp (.fst _ _))
    have hcI2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × (List (Op × List ℕ) × List ℕ) ×
        (List (Op × List ℕ) × List ℕ)) × ℕ => r.1.2.2) E2 encCode :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp (.fst _ _))
    have hiU : ComputableInPolyTime (fun r : ((ℕ × ℕ) × _ × _) × ℕ => r.2) E2 encUnary := .snd _ _
    have hiN : ComputableInPolyTime (fun r : ((ℕ × ℕ) × _ × _) × ℕ => r.2) E2 encNat :=
      ComputableInPolyTime.unary_to_binary.comp hiU
    have hpi : ComputableInPolyTime (fun r : ((ℕ × ℕ) × _ × _) × ℕ => r.1.1.1 + r.2) E2 encNat :=
      ComputableInPolyTime.binary_add' hp2 hiN
    have hbody := computableInPolyTime_compileDMBit'.comp
      (((ComputableInPolyTime.const 0).prod (hpi.prod hn2)).prod (hcI2.prod hiU))
    exact (ComputableInPolyTime.flatMapWithInput hrg hbody).of_enc_eq fun _ => rfl
  have hstage3 := computableInPolyTime_swapRangeGates.comp (hp.prod hnU)
  exact (computableInPolyTime_listAppend
    (computableInPolyTime_listAppend hstage1 hstage2) hstage3).of_enc_eq fun _ => rfl

/-! ### Lemma 2 (`lem:invertible-to-reversible`) -/

/-- Query function for `f` on length-`2 * n` inputs `x ++ u_i`:
returns `(f x).getD (u_i.count true) false`. -/
private def bitQueryFn (f : List Bool → List Bool) (w : List Bool) : Bool :=
  let m := w.length / 2
  (f (w.take m)).getD ((w.drop m).count true) false

private theorem computableInPolyTime_bitQueryFn {f : List Bool → List Bool}
    (hf : ComputableInPolyTime f encBits encBits) :
    ComputableInPolyTime (bitQueryFn f) encBits encBool := by
  have hmU : ComputableInPolyTime (fun w : List Bool => w.length / 2) encBits encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp ComputableInPolyTime.length_bits
  have htake : ComputableInPolyTime (fun w : List Bool => w.take (w.length / 2)) encBits encBits :=
    ComputableInPolyTime.bitsTakeWithInput .id' hmU
  have hdrop : ComputableInPolyTime (fun w : List Bool => w.drop (w.length / 2)) encBits encBits :=
    ComputableInPolyTime.bitsDropWithInput .id' hmU
  have hcnt : ComputableInPolyTime (fun w : List Bool => (w.drop (w.length / 2)).count true)
      encBits encUnary := by
    have hfil : ComputableInPolyTime
        (fun w : List Bool => (w.drop (w.length / 2)).filter id) encBits encBits :=
      ComputableInPolyTime.bitsFilterWithInput hdrop (.snd encBits encBool)
    exact (ComputableInPolyTime.length_bits.comp hfil).of_enc_eq fun w => by
      congr 1; simp [List.count_eq_length_filter]; rfl
  exact ComputableInPolyTime.bitsGetDWithInput (hf.comp htake) hcnt false

private theorem bitQueryFn_spec (f : List Bool → List Bool) (x : List Bool) (i : ℕ)
    (hi : i < x.length) :
    bitQueryFn f (x ++ List.replicate i true ++ List.replicate (x.length - i) false) =
      (f x).getD i false := by
  have hlen : (x ++ List.replicate i true ++ List.replicate (x.length - i) false).length =
      2 * x.length := by
    simp; omega
  have hdiv : (2 * x.length) / 2 = x.length := by omega
  have htake : (x ++ List.replicate i true ++ List.replicate (x.length - i) false).take x.length =
      x := by
    rw [List.append_assoc, List.take_left]
  have hdrop : (x ++ List.replicate i true ++ List.replicate (x.length - i) false).drop x.length =
      List.replicate i true ++ List.replicate (x.length - i) false := by
    rw [List.append_assoc, List.drop_left]
  dsimp only [bitQueryFn]
  rw [hlen, hdiv, htake, hdrop]
  simp [List.count_append, List.count_replicate]

/-- **Lemma 2 (`lem:invertible-to-reversible`, Jacopini–Mentrasti–Sontacchi)**:
Let `f` be a polynomial-time invertible bijection. Then there exist a polynomial `p` and a
polynomial-time reversible function `f̂` such that for every binary string `x` of length `n`,
`f̂ (pad (p.eval n) x) = pad (p.eval n) (f x)`. -/
public theorem lem_invertible_to_reversible {f : List Bool → List Bool}
    (hf : IsPolyTimeInvertibleBijection f) :
    ∃ (p : Polynomial ℕ) (f_hat : List Bool → List Bool),
      IsPolyTimeReversible f_hat ∧
      ∀ x : List Bool, f_hat (pad (p.eval x.length) x) = pad (p.eval x.length) (f x) := by
  rcases hf with ⟨⟨⟨hflen, _⟩, hf_pt⟩, finv, hleft, hright, hfinv_pt⟩
  obtain ⟨circF, hcircF_pt, hcircF_eval⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuits (computableInPolyTime_bitQueryFn hf_pt)
  obtain ⟨circI, hcircI_pt, hcircI_eval⟩ :=
    Cslib.Complexity.CircuitValue.exists_uniformCircuits (computableInPolyTime_bitQueryFn hfinv_pt)
  have h2n : ComputableInPolyTime (fun n : ℕ => 2 * n) encUnary encUnary :=
    (ComputableInPolyTime.unary_add' .id' .id').of_enc_eq fun n => by congr 1; omega
  have hcodeF_pt : ComputableInPolyTime (fun n : ℕ => (circF (2 * n)).code) encUnary
      encCode := hcircF_pt.comp h2n
  have hcodeI_pt : ComputableInPolyTime (fun n : ℕ => (circI (2 * n)).code) encUnary
      encCode := hcircI_pt.comp h2n
  obtain ⟨cF, dF, hbdF⟩ := hcodeF_pt.polyBounded_length.exists_le
  obtain ⟨cI, dI, hbdI⟩ := hcodeI_pt.polyBounded_length.exists_le
  let p : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X +
    Polynomial.C cF * (Polynomial.X + 1) ^ dF +
    Polynomial.C cI * (Polynomial.X + 1) ^ dI
  have hszF : ∀ n, (circF (2 * n)).size ≤ cF * (n + 1) ^ dF := fun n => by
    have h1 : (circF (2 * n)).code.1.length ≤
        (encList encGate (circF (2 * n)).code.1).length :=
      SizedListEncoding.length_le (encA := encGate) (encL := encList encGate) _
    have h2 : (encList encGate (circF (2 * n)).code.1).length ≤
        (encCode (circF (2 * n)).code).length := by
      have hpair : (encCode (circF (2 * n)).code).length =
          (frame (encList encGate (circF (2 * n)).code.1)).length +
          (encList encNat (circF (2 * n)).code.2).length := by
        simp [encCode, Circuit.encCode, encPair_apply]
      have hfr := length_frame (encList encGate (circF (2 * n)).code.1)
      omega
    have h3 := hbdF n
    simp only [encUnary_apply, List.length_replicate] at h3
    rw [Circuit.length_code_fst] at h1; omega
  have hszI : ∀ n, (circI (2 * n)).size ≤ cI * (n + 1) ^ dI := fun n => by
    have h1 := SizedListEncoding.length_le (encA := encGate)
      (encL := encList encGate) (circI (2 * n)).code.1
    have h2 : (encList encGate (circI (2 * n)).code.1).length ≤
        (encCode (circI (2 * n)).code).length := by
      have hpair : (encCode (circI (2 * n)).code).length =
          (frame (encList encGate (circI (2 * n)).code.1)).length +
          (encList encNat (circI (2 * n)).code.2).length := by
        simp [encCode, Circuit.encCode, encPair_apply]
      have hfr := length_frame (encList encGate (circI (2 * n)).code.1)
      omega
    have h3 := hbdI n
    simp only [encUnary_apply, List.length_replicate] at h3
    rw [Circuit.length_code_fst] at h1; omega
  have hp_geF : ∀ n, 2 * n + (circF (2 * n)).size ≤ p.eval n := fun n => by
    have := hszF n; simp [p]; omega
  have hp_geI : ∀ n, 2 * n + (circI (2 * n)).size ≤ p.eval n := fun n => by
    have := hszI n; simp [p]; omega
  have hp_mono : ∀ {a b : ℕ}, a ≤ b → p.eval a ≤ p.eval b := fun hab => by
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    gcongr
  let findN : ℕ → Option ℕ := fun L => (List.range (L + 1)).find? fun n => decide (p.eval n + n = L)
  have hfindN_some : ∀ L n, findN L = some n → p.eval n + n = L := fun L n h => by
    simpa using List.find?_some h
  have hfindN_self : ∀ n, findN (p.eval n + n) = some n := fun n => by
    unfold findN
    have hmem : n ∈ List.range (p.eval n + n + 1) := List.mem_range.mpr (by omega)
    cases hf :
        (List.range (p.eval n + n + 1)).find? (fun m => decide (p.eval m + m = p.eval n + n)) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf n hmem
      simp at this
    | some m =>
      have hm : p.eval m + m = p.eval n + n := by simpa using List.find?_some hf
      congr 1; by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> have := hp_mono (Nat.le_of_lt ‹_›) <;> omega
  let C : ℕ → List UnivRevGate := fun L =>
    match findN L with
    | some n => bennettCircuit (p.eval n) n (circF (2 * n)).code (circI (2 * n)).code
    | none => []
  have hC_wf : ∀ L, UnivRevCircuitWF L (C L) = true := fun L => by
    dsimp only [C]
    cases h : findN L with
    | none => rfl
    | some n =>
      have hL := hfindN_some L n h
      rw [← hL]
      exact bennettCircuit_wf (circF (2 * n)) (circI (2 * n)) (hp_geF n) (hp_geI n)
  have hC_pt : ComputableInPolyTime C encUnary (encList encUnivRevGate) := by
    let isGood (L n : ℕ) : Bool := decide (p.eval n + n = L)
    have hrg : ComputableInPolyTime (fun L : ℕ => List.range (L + 1)) encUnary (encList encUnary) :=
      ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' .id' (.const 1))
    have hisGood : ComputableInPolyTime (fun q : ℕ × ℕ => isGood q.1 q.2)
        (encPair encUnary encUnary) encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_add'
          ((ComputableInPolyTime.unary_eval p).comp (.snd _ _)) (.snd _ _))
        (.fst _ _)
    have hfil : ComputableInPolyTime
        (fun L : ℕ => (List.range (L + 1)).filter fun n => isGood L n)
        encUnary (encList encUnary) :=
      ComputableInPolyTime.filterWithInput hrg hisGood
    have hfound : ComputableInPolyTime
        (fun L : ℕ => !((List.range (L + 1)).filter fun n => isGood L n).isEmpty)
        encUnary encBool :=
      ComputableInPolyTime.bool_not.comp
        ((ComputableInPolyTime.listIsEmpty' encUnary).comp hfil)
    have hvalN : ComputableInPolyTime
        (fun L : ℕ => ((List.range (L + 1)).filter fun n => isGood L n).headD 0)
        encUnary encUnary :=
      ComputableInPolyTime.listHeadDWithInput hfil (.const 0)
    have hvalP : ComputableInPolyTime (fun L : ℕ => p.eval (((List.range (L + 1)).filter
        fun n => isGood L n).headD 0)) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.unary_eval p).comp hvalN)
    have hben := computableInPolyTime_bennettCircuit.comp
      ((hvalP.prod hvalN).prod ((hcodeF_pt.comp hvalN).prod (hcodeI_pt.comp hvalN)))
    have hfind_eq_head : ∀ (l : List ℕ) (q : ℕ → Bool), l.find? q = (l.filter q).head? := by
      intro l q; induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.find?_cons, List.filter_cons]
        cases q a
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
        · simp only [↓reduceIte, List.head?_cons]
    exact (hfound.ite hben (ComputableInPolyTime.const [])).of_enc_eq fun L => by
      have hff : findN L = ((List.range (L + 1)).filter fun n => isGood L n).head? :=
        hfind_eq_head _ _
      dsimp only [C]; rw [hff]
      cases hls : (List.range (L + 1)).filter (fun n => isGood L n) with
      | nil => simp only [List.head?_nil, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
      | cons hd tl =>
        simp only [List.head?_cons, List.isEmpty_cons, Bool.not_false, ↓reduceIte,
          Function.comp_apply]
        rw [hls]; rfl
  let f_hat : List Bool → List Bool := fun w => evalRevCircuit (C w.length) w
  have hf_hat_bij : BitBijection f_hat := by
    refine ⟨fun w => length_evalRevCircuit _ _, Function.bijective_iff_has_inverse.mpr
      ⟨fun w => evalRevCircuit (C w.length).reverse w, fun w => ?_, fun w => ?_⟩⟩
    · dsimp only [f_hat]; rw [length_evalRevCircuit]; exact evalRevCircuit_reverse (hC_wf w.length)
    · dsimp only [f_hat]; rw [length_evalRevCircuit]
      exact evalRevCircuit_reverse_left (hC_wf w.length)
  refine ⟨p, f_hat, ⟨hf_hat_bij, C, hC_pt, hC_wf, fun _ => rfl⟩, fun x => ?_⟩
  set n := x.length; set P := p.eval n
  have hpad_len : (pad P x).length = P + n := length_pad P x
  have hC_pad :
      C (pad P x).length = bennettCircuit P n (circF (2 * n)).code (circI (2 * n)).code := by
    dsimp only [C]; rw [hpad_len, hfindN_self n]
  dsimp only [f_hat]; rw [hC_pad]; unfold bennettCircuit
  rw [evalRevCircuit_append, evalRevCircuit_append]
  have hstage1 : ∀ m ≤ n,
      let s1 := evalRevCircuit
        ((List.range m).flatMap fun i => compileDMBit P i n (circF (2 * n)).code i) (pad P x)
      s1.length = P + n ∧ ∀ j, s1.getD j false =
        if j < m then (f x).getD j false else if j < P then false else x.getD (j - P) false := by
    intro m hm; induction m with
    | zero =>
      refine ⟨hpad_len, fun j => ?_⟩
      simp only [List.range_zero, List.flatMap_nil, evalRevCircuit_def, List.foldl_nil,
        Nat.not_lt_zero, ↓reduceIte, pad_def]
      by_cases hj : j < P
      · simp [hj, List.getD_eq_getElem?_getD, List.getElem?_append_left]
      · have hle : (List.replicate P false).length ≤ j := by simp; omega
        simp [hj, List.getD_eq_getElem?_getD, List.getElem?_append_right hle]
    | succ k ih =>
      obtain ⟨hprev_len, hprev_get⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalRevCircuit_append]
      set sPrev := evalRevCircuit
        ((List.range k).flatMap fun i => compileDMBit P i n (circF (2 * n)).code i) (pad P x)
      have hzero : ∀ j, n ≤ j → j < P → sPrev.getD j false = false := fun j hj1 hj2 => by
        rw [hprev_get j]; have h1 : ¬ (j < k) := by omega
        simp [h1, hj2]
      have hbit := eval_compileDMBit (inBase := P) (outT := k) (p := P) (n := n)
        (circF (2 * n)) k sPrev (Or.inl ⟨rfl, by omega⟩) (hp_geF n) (by omega) hprev_len hzero
      let w := x ++ List.replicate k true ++ List.replicate (n - k) false
      have hw_len : w.length = 2 * n := by simp [w, n]; omega
      have hcirc_val : (circF (2 * n)).eval interpretation
          (fun j : Fin (2 * n) =>
            if j.val < n then sPrev.getD (P + j.val) false else decide (j.val < n + k)) 0 =
          (f x).getD k false := by
        have heq_inp : (fun j : Fin (2 * n) =>
            if j.val < n then sPrev.getD (P + j.val) false else decide (j.val < n + k)) =
            (fun j : Fin (2 * n) => w[j.val]'(by omega)) := by
          funext j; split_ifs with hj
          · rw [hprev_get (P + j.val)]
            have h1 : ¬ (P + j.val < k) := by have := hp_geF n; omega
            have h2 : ¬ (P + j.val < P) := by omega
            simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
            simp only [w, List.append_assoc, List.getElem_append_left hj,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          · simp only [w, List.append_assoc, List.getElem_append_right (Nat.le_of_not_lt hj)]
            by_cases hjk : j.val < n + k
            · have hlt' : j.val - n < (List.replicate k true).length := by simp; omega
              rw [List.getElem_append_left hlt']; simp [hjk]
            · have hge' : (List.replicate k true).length ≤ j.val - n := by simp; omega
              rw [List.getElem_append_right hge']; simp [hjk]
        rw [heq_inp]
        have hcast : ∀ (m : ℕ) (hm : w.length = m), (circF m).eval interpretation
            (fun j : Fin m => w[j.val]'(by omega)) 0 = bitQueryFn f w := fun m hm => by
          subst hm; exact hcircF_eval w
        rw [hcast (2 * n) hw_len]; exact bitQueryFn_spec f x k (by omega)
      rw [hbit, hcirc_val]
      refine ⟨by split_ifs <;> simp [hprev_len], fun j => ?_⟩
      by_cases hjk : j = k
      · subst j; simp only [Nat.lt_succ_self, ↓reduceIte]
        have hprev_k : sPrev.getD k false = false := by
          rw [hprev_get k]; have h2 : k < P := by have := hp_geF n; omega
          simp [h2]
        cases hfk : (f x).getD k false
        · simpa using hprev_k
        · simp only [↓reduceIte]; rw [getD_toggleBit_eq _ (by omega), hprev_k]; rfl
      · have hrest : sPrev.getD j false = if j < k + 1 then (f x).getD j false else
            if j < P then false else x.getD (j - P) false := by
          rw [hprev_get j]; by_cases h1 : j < k
          · have h1' : j < k + 1 := by omega
            simp [h1, h1']
          · have h1' : ¬ (j < k + 1) := by omega
            simp [h1, h1']
        cases hfk : (f x).getD k false
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hrest
        · simp only [↓reduceIte]; rw [getD_toggleBit_ne _ (Ne.symm hjk)]; exact hrest
  obtain ⟨hs1_len, hs1_get⟩ := hstage1 n le_rfl
  set s1 := evalRevCircuit
    ((List.range n).flatMap fun i => compileDMBit P i n (circF (2 * n)).code i) (pad P x)
  have hstage2 : ∀ m ≤ n,
      let s2 := evalRevCircuit
        ((List.range m).flatMap fun i => compileDMBit 0 (P + i) n (circI (2 * n)).code i) s1
      s2.length = P + n ∧ ∀ j, s2.getD j false =
        if j < n then (f x).getD j false
        else if j < P + m then false else x.getD (j - P) false := by
    intro m hm; induction m with
    | zero => refine ⟨hs1_len, fun j => by simpa [evalRevCircuit_def] using hs1_get j⟩
    | succ k ih =>
      obtain ⟨hprev_len, hprev_get⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalRevCircuit_append]
      set sPrev := evalRevCircuit
        ((List.range k).flatMap fun i => compileDMBit 0 (P + i) n (circI (2 * n)).code i) s1
      have hzero : ∀ j, n ≤ j → j < P → sPrev.getD j false = false := fun j hj1 hj2 => by
        rw [hprev_get j]; have h1 : ¬ (j < n) := by omega
        have h2 : j < P + k := by omega
        simp [h1, h2]
      have hbit := eval_compileDMBit (inBase := 0) (outT := P + k) (p := P) (n := n)
        (circI (2 * n)) k sPrev (Or.inr ⟨rfl, by omega, by omega⟩) (hp_geI n) (by omega)
        hprev_len hzero
      let y := f x; have hy_len : y.length = n := hflen x
      let w := y ++ List.replicate k true ++ List.replicate (n - k) false
      have hw_len : w.length = 2 * n := by simp [w, hy_len]; omega
      have hcirc_val : (circI (2 * n)).eval interpretation
          (fun j : Fin (2 * n) =>
            if j.val < n then sPrev.getD (0 + j.val) false else decide (j.val < n + k)) 0 =
          x.getD k false := by
        have heq_inp : (fun j : Fin (2 * n) =>
            if j.val < n then sPrev.getD (0 + j.val) false else decide (j.val < n + k)) =
            (fun j : Fin (2 * n) => w[j.val]'(by omega)) := by
          funext j; split_ifs with hj
          · simp only [zero_add, hprev_get j.val, hj, ↓reduceIte]
            have hjy : j.val < y.length := by omega
            simp only [w, y, List.append_assoc, List.getElem_append_left hjy,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjy, Option.getD_some]
          · have hge_y : y.length ≤ j.val := by omega
            simp only [w, List.append_assoc, List.getElem_append_right hge_y, hy_len]
            by_cases hjk : j.val < n + k
            · have hlt' : j.val - n < (List.replicate k true).length := by simp; omega
              rw [List.getElem_append_left hlt']; simp [hjk]
            · have hge' : (List.replicate k true).length ≤ j.val - n := by simp; omega
              rw [List.getElem_append_right hge']; simp [hjk]
        rw [heq_inp]
        have hcast : ∀ (m : ℕ) (hm : w.length = m), (circI m).eval interpretation
            (fun j : Fin m => w[j.val]'(by omega)) 0 = bitQueryFn finv w := fun m hm => by
          subst hm; exact hcircI_eval w
        rw [hcast (2 * n) hw_len]
        simpa only [hy_len, y, hleft x] using bitQueryFn_spec finv y k (by omega)
      rw [hbit, hcirc_val]
      refine ⟨by split_ifs <;> simp [hprev_len], fun j => ?_⟩
      by_cases hjpk : j = P + k
      · subst j; have h1 : ¬ (P + k < n) := by have := hp_geI n; omega
        have h2 : P + k < P + (k + 1) := by omega
        simp only [h1, h2, ↓reduceIte]
        have hprev_pk : sPrev.getD (P + k) false = x.getD k false := by
          rw [hprev_get (P + k)]; have ha : ¬ (P + k < n) := by have := hp_geI n; omega
          simp [ha]
        cases hxk : x.getD k false
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hprev_pk, hxk]
        · simp only [↓reduceIte]; rw [getD_toggleBit_eq _ (by omega), hprev_pk, hxk]; rfl
      · have hrest : sPrev.getD j false = if j < n then (f x).getD j false else
            if j < P + (k + 1) then false else x.getD (j - P) false := by
          rw [hprev_get j]; by_cases h1 : j < n
          · simp [h1]
          · by_cases h2 : j < P + k
            · have h2' : j < P + (k + 1) := by omega
              simp [h1, h2, h2']
            · have h2' : ¬ (j < P + (k + 1)) := by omega
              simp [h1, h2, h2']
        cases hxk : x.getD k false
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact hrest
        · simp only [↓reduceIte]; rw [getD_toggleBit_ne _ (Ne.symm hjpk)]; exact hrest
  obtain ⟨hs2_len, hs2_get⟩ := hstage2 n le_rfl
  set s2 := evalRevCircuit
    ((List.range n).flatMap fun i => compileDMBit 0 (P + i) n (circI (2 * n)).code i) s1
  have hfin_len : (evalRevCircuit (swapRangeGates P n) s2).length = (pad P (f x)).length := by
    rw [length_evalRevCircuit, hs2_len, length_pad, hflen]
  refine List.ext_getElem hfin_len fun j hj₁ hj₂ => ?_
  have hget : ∀ (u : List Bool) (k : ℕ) (hk : k < u.length), u[k] = u.getD k false :=
    fun u k hk => by simp [List.getD_eq_getElem?_getD, hk]
  rw [hget _ j hj₁, hget _ j hj₂, eval_swapRangeGates P n (by have := hp_geF n; omega) s2 hs2_len j]
  simp only [length_pad, hflen] at hj₂
  have hpad_get : ∀ k < P + n, (pad P (f x)).getD k false =
      if k < P then false else (f x).getD (k - P) false := fun k _ => by
    rw [pad_def, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]; by_cases hkp : k < P
    · have hkp' : k < (List.replicate P false).length := by simpa using hkp
      simp [hkp, List.getElem?_append_left hkp']
    · have hkp' : (List.replicate P false).length ≤ k := by simp; omega
      simp [hkp, List.getElem?_append_right hkp']
  rw [hpad_get j hj₂]
  by_cases h1 : j < n
  · simp only [h1, ↓reduceIte, hs2_get (P + j)]
    have ha : ¬ (P + j < n) := by have := hp_geF n; omega
    have hb : P + j < P + n := by omega
    have hc : j < P := by have := hp_geF n; omega
    simp [ha, hb, hc]
  · by_cases h2 : P ≤ j ∧ j < P + n
    · simp only [h1, h2, ↓reduceIte, hs2_get (j - P)]
      have ha : j - P < n := by omega
      have hc : ¬ (j < P) := by omega
      simp [ha, hc]
    · simp only [h1, h2, ↓reduceIte, hs2_get j]
      have ha : j < P := by omega
      have hb : j < P + n := by omega
      simp [ha, hb]

end Papers.arxiv_2112_11607
