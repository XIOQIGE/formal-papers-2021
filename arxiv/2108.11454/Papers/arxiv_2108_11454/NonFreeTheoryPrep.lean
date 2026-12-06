module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán M. Gilligan-Lee, "Computation in a
   general physical setting", arXiv:2108.11454, https://arxiv.org/abs/2108.11454, DOI:
   https://doi.org/10.1088/1751-8121/ac2007. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Reversible
public import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
public import Papers.arxiv_2108_11454.NonFreeTheoryRouting
import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# State Preparation, Marginalization, and Combined Verifier for `affineCircuitTheory`

This module provides the combined `#P` verifier, state-preparation and wire-discard propagation
lemmas, and exact weighted acceptance-sum identities used in `NonFreeTheorySim.lean` to prove
`AWPP ⊆ BGP affineCircuitTheory` (Theorem 8 of `arXiv:2108.11454`).

## Main definitions

* `Papers.arxiv_2108_11454.combinedVerifier`: combined polynomial-time Boolean verifier merging
  two `#P` verifiers with fork-flag, coin-bit, and sign-bit checks.
* `Papers.arxiv_2108_11454.prepState`: exact affine state vector produced by the 5-part
  preparation block on `W` wires.

## Main results

* `Papers.arxiv_2108_11454.computableInPolyTime_combinedVerifier`: `combinedVerifier` runs in
  polynomial time.
* `Papers.arxiv_2108_11454.sum_prepState_eq_one`: `prepState` sums to `1`.
* `Papers.arxiv_2108_11454.sum_prepState_filter_verifier`: exact evaluation of the `prepState`
  sum restricted to bitstrings accepted by `combinedVerifier`, yielding
  `(1 / 2)^P * (acceptCount V₁ - acceptCount V₂)`.
-/

public section

namespace Papers.arxiv_2108_11454

open Turing.MultiTapeTM Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Quantum Cslib.Quantum.GateCode
open scoped BigOperators

/-! ### Part 1: Combined verifier and `#P` counting identity -/

/-- Index-congruence helper for `List.getElem`. -/
theorem getElem_congr_sim {α : Type*} (l : List α) {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

/-- Transport `RepresentsState` across an equality of layer indices `k₁ = k₂`. -/
theorem RepresentsState.castIdxSim {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome} {k₁ k₂ : ℕ}
    {hk₁ : k₁ ≤ ds.length} {hk₂ : k₂ ≤ ds.length} (hEq : k₁ = k₂)
    {W : ℕ} {f : (Fin W → Bool) → ℝ}
    (h : RepresentsState hds z k₁ hk₁ W f) :
    RepresentsState hds z k₂ hk₂ W f := by
  subst hEq; exact h

/-- Combined Boolean verifier on `(x, rest)` checking:
- `rest.length = 2 * Q + P + 2`,
- all `Q` fork-flag bits `rest[2*i + 1]` are `false`,
- all `P` coin bits `rest[2*Q + j]` are `false`,
- sign bits `(s₀, s₁)` select either padded `V₁` (`00`) or padded `V₂` (`01`). -/
def combinedVerifier (q₁ q₂ p : Polynomial ℕ)
    (V₁ V₂ : List Bool × List Bool → Bool) (arg : List Bool × List Bool) : Bool :=
  let x := arg.1
  let rest := arg.2
  let Q₁ := q₁.eval x.length
  let Q₂ := q₂.eval x.length
  let Q := Q₁ + Q₂
  let P := p.eval x.length
  let y : List Bool := (List.range Q).map fun i => rest.getD (2 * i) false
  let flagsOk : Bool := (List.range Q).all fun i => !(rest.getD (2 * i + 1) true)
  let coinsOk : Bool := (List.range P).all fun j => !(rest.getD (2 * Q + j) true)
  let s₀ : Bool := rest.getD (2 * Q + P) true
  let s₁ : Bool := rest.getD (2 * Q + P + 1) true
  let ok₁ : Bool := V₁ (x, y.take Q₁) && (y.drop Q₁).all fun b => !b
  let ok₂ : Bool := V₂ (x, y.take Q₂) && (y.drop Q₂).all fun b => !b
  decide (rest.length = 2 * Q + P + 2) && flagsOk && coinsOk &&
    ((!s₀ && !s₁ && ok₁) || (!s₀ && s₁ && ok₂))

/-- `combinedVerifier` is computable in polynomial time on `encPair encBits encBits`. -/
theorem computableInPolyTime_combinedVerifier (q₁ q₂ p : Polynomial ℕ)
    {V₁ V₂ : List Bool × List Bool → Bool}
    (hV₁ : ComputableInPolyTime V₁ (encPair encBits encBits) encBool)
    (hV₂ : ComputableInPolyTime V₂ (encPair encBits encBits) encBool) :
    ComputableInPolyTime (combinedVerifier q₁ q₂ p V₁ V₂)
      (encPair encBits encBits) encBool := by
  let encIn := encPair encBits encBits
  have hx : ComputableInPolyTime (fun arg : List Bool × List Bool => arg.1) encIn encBits := by
    fun_prop
  have hrest : ComputableInPolyTime (fun arg : List Bool × List Bool => arg.2) encIn encBits := by
    fun_prop
  have hQ₁ : ComputableInPolyTime (fun arg : List Bool × List Bool => q₁.eval arg.1.length)
      encIn encUnary := by fun_prop
  have hQ₂ : ComputableInPolyTime (fun arg : List Bool × List Bool => q₂.eval arg.1.length)
      encIn encUnary := by fun_prop
  have hQ : ComputableInPolyTime
      (fun arg : List Bool × List Bool => q₁.eval arg.1.length + q₂.eval arg.1.length)
      encIn encUnary := by fun_prop
  have hP : ComputableInPolyTime (fun arg : List Bool × List Bool => p.eval arg.1.length)
      encIn encUnary := by fun_prop
  have hy_list : ComputableInPolyTime
      (fun arg : List Bool × List Bool =>
        (List.range (q₁.eval arg.1.length + q₂.eval arg.1.length)).map
          fun i => arg.2.getD (2 * i) false)
      encIn (encList encBool) :=
    computableInPolyTime_map_range (encB := encBool) hQ
      (f := fun z : (List Bool × List Bool) × ℕ => z.1.2.getD (2 * z.2) false)
      (by fun_prop)
  have hy : ComputableInPolyTime
      (fun arg : List Bool × List Bool =>
        (List.range (q₁.eval arg.1.length + q₂.eval arg.1.length)).map
          fun i => arg.2.getD (2 * i) false)
      encIn encBits :=
    ComputableInPolyTime.listToBits.comp hy_list
  have hflags : ComputableInPolyTime
      (fun arg : List Bool × List Bool =>
        (List.range (q₁.eval arg.1.length + q₂.eval arg.1.length)).all
          fun i => !(arg.2.getD (2 * i + 1) true))
      encIn encBool :=
    computableInPolyTime_all_range hQ
      (test := fun z : (List Bool × List Bool) × ℕ => !(z.1.2.getD (2 * z.2 + 1) true))
      (by fun_prop)
  have hcoins : ComputableInPolyTime
      (fun arg : List Bool × List Bool =>
        (List.range (p.eval arg.1.length)).all
          fun j => !(arg.2.getD (2 * (q₁.eval arg.1.length + q₂.eval arg.1.length) + j) true))
      encIn encBool :=
    computableInPolyTime_all_range hP
      (test := fun z : (List Bool × List Bool) × ℕ =>
        !(z.1.2.getD (2 * (q₁.eval z.1.1.length + q₂.eval z.1.1.length) + z.2) true))
      (by fun_prop)
  have hs₀ : ComputableInPolyTime
      (fun arg : List Bool × List Bool =>
        arg.2.getD (2 * (q₁.eval arg.1.length + q₂.eval arg.1.length) + p.eval arg.1.length) true)
      encIn encBool := by fun_prop
  have hs₁ : ComputableInPolyTime
      (fun arg : List Bool × List Bool =>
        arg.2.getD
          (2 * (q₁.eval arg.1.length + q₂.eval arg.1.length) + p.eval arg.1.length + 1) true)
      encIn encBool := by fun_prop
  have hok₁ : ComputableInPolyTime
      (fun arg : List Bool × List Bool =>
        let y := (List.range (q₁.eval arg.1.length + q₂.eval arg.1.length)).map
          fun i => arg.2.getD (2 * i) false
        V₁ (arg.1, y.take (q₁.eval arg.1.length)) &&
          (y.drop (q₁.eval arg.1.length)).all fun b => !b)
      encIn encBool := by
    have hV1' : ComputableInPolyTime
        (fun arg : List Bool × List Bool =>
          V₁ (arg.1,
            ((List.range (q₁.eval arg.1.length + q₂.eval arg.1.length)).map
              fun i => arg.2.getD (2 * i) false).take (q₁.eval arg.1.length)))
        encIn encBool :=
      hV₁.comp (ComputableInPolyTime.pair hx (by fun_prop))
    have hdrop1 : ComputableInPolyTime
        (fun arg : List Bool × List Bool =>
          (((List.range (q₁.eval arg.1.length + q₂.eval arg.1.length)).map
            fun i => arg.2.getD (2 * i) false).drop (q₁.eval arg.1.length)).all fun b => !b)
        encIn encBool :=
      ComputableInPolyTime.bitsAllWithInput (by fun_prop) (by fun_prop)
    dsimp only
    fun_prop
  have hok₂ : ComputableInPolyTime
      (fun arg : List Bool × List Bool =>
        let y := (List.range (q₁.eval arg.1.length + q₂.eval arg.1.length)).map
          fun i => arg.2.getD (2 * i) false
        V₂ (arg.1, y.take (q₂.eval arg.1.length)) &&
          (y.drop (q₂.eval arg.1.length)).all fun b => !b)
      encIn encBool := by
    have hV2' : ComputableInPolyTime
        (fun arg : List Bool × List Bool =>
          V₂ (arg.1,
            ((List.range (q₁.eval arg.1.length + q₂.eval arg.1.length)).map
              fun i => arg.2.getD (2 * i) false).take (q₂.eval arg.1.length)))
        encIn encBool :=
      hV₂.comp (ComputableInPolyTime.pair hx (by fun_prop))
    have hdrop2 : ComputableInPolyTime
        (fun arg : List Bool × List Bool =>
          (((List.range (q₁.eval arg.1.length + q₂.eval arg.1.length)).map
            fun i => arg.2.getD (2 * i) false).drop (q₂.eval arg.1.length)).all fun b => !b)
        encIn encBool :=
      ComputableInPolyTime.bitsAllWithInput (by fun_prop) (by fun_prop)
    dsimp only
    fun_prop
  unfold combinedVerifier
  dsimp only
  fun_prop

/-- Padding a verifier's witnesses from `m` bits to `Q ≥ m` bits by requiring trailing zeros
preserves the exact `#P` acceptance count. -/
private theorem paddedAcceptCount_eq (V : List Bool × List Bool → Bool) (x : List Bool)
    {m Q : ℕ} (hmQ : m ≤ Q) :
    (Finset.univ.filter fun y : Fin Q → Bool =>
      V (x, (List.ofFn y).take m) = true ∧ ((List.ofFn y).drop m).all (fun b => !b) = true).card =
    acceptCount V x m := by
  unfold acceptCount
  symm
  refine Finset.card_bij
    (fun (w : Fin m → Bool) _ => fun i : Fin Q => if h : i.val < m then w ⟨i.val, h⟩ else false)
    ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · have htake : (List.ofFn fun i : Fin Q =>
          if h : i.val < m then w ⟨i.val, h⟩ else false).take m = List.ofFn w := by
        apply List.ext_getElem
        · simp [hmQ]
        · intro i h1 h2
          simp only [List.length_ofFn] at h2
          simp [h2]
      rw [htake]; exact hw.2
    · rw [List.all_eq_true]
      intro b hb
      rcases List.mem_iff_getElem.mp hb with ⟨j, hj, rfl⟩
      simp only [List.getElem_drop, List.getElem_ofFn]
      have hnot : ¬ (m + j < m) := by omega
      simp [hnot]
  · intro w₁ _ w₂ _ h
    funext i
    have hi := congrFun h ⟨i.val, by omega⟩
    simpa [i.isLt] using hi
  · intro y hy
    rw [Finset.mem_filter] at hy
    refine ⟨fun i => y ⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have htake : List.ofFn (fun i : Fin m => y ⟨i.val, by omega⟩) = (List.ofFn y).take m := by
        apply List.ext_getElem
        · simp [hmQ]
        · intro i h1 h2
          simp
      rw [htake]; exact hy.2.1
    · funext i
      by_cases hi : i.val < m
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        have hall := List.all_eq_true.mp hy.2.2
        have hmem : y i ∈ (List.ofFn y).drop m := by
          rw [List.mem_iff_getElem]
          refine ⟨i.val - m, by simp; omega, ?_⟩
          simp only [List.getElem_drop, List.getElem_ofFn]
          exact congrArg y (Fin.ext (by dsimp only; omega))
        have hnot := hall (y i) hmem
        cases hyi : y i <;> simp_all

/-- Any polynomial-time list-valued function has polynomially bounded output list length. -/
theorem exists_poly_length_of_polyTime {α : Type} {encA : α ↪ List Bool}
    {f : List Bool → List α} (hf : ComputableInPolyTime f encBits (encList encA)) :
    ∃ q : Polynomial ℕ, ∀ x : List Bool, (f x).length ≤ q.eval x.length := by
  have hlen : ComputableInPolyTime (fun x : List Bool => (f x).length) encBits encUnary := by
    fun_prop
  obtain ⟨c, d, hcd⟩ := hlen.polyBounded.exists_le
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d, fun x => ?_⟩
  simpa using hcd x

/-! ### Part 2: Preparation and discard propagation lemmas -/

/-- Propagate `RepresentsState` across deterministic bit-preparation layers for `bs.take m`. -/
theorem representsState_prepBits {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {bs : List Bool} {m : ℕ} (hm : m ≤ bs.length) (hk : m ≤ ds.length)
    (hsub : ∀ j (hj : j < m), ds[j]'(by omega) = mkLayer j (if bs[j]'(by omega) then 1 else 0) 0) :
    RepresentsState hds z m hk m
      (fun u => if ∀ i : Fin m, u i = bs[i.val]'(by omega) then 1 else 0) := by
  induction m with
  | zero =>
    refine (representsState_zero hds z).congr fun u => by simp
  | succ m ih =>
    have hih := ih (by omega) (by omega) (fun j hj => hsub j (by omega))
    have hbm := hsub m (Nat.lt_succ_self m)
    have hgd : (if bs[m]'(by omega) then 1 else 0) = 0 ∨
        (if bs[m]'(by omega) then 1 else 0) = 1 ∨
        (if bs[m]'(by omega) then 1 else 0) = 2 := by
      cases bs[m]'(by omega) <;> simp
    have hstep := hih.step_prep1 (k := m) (by omega) hgd hbm
    refine hstep.congr fun u => ?_
    have hlast : prep1Weight (if bs[m]'(by omega) then 1 else 0) (u ⟨m, Nat.lt_succ_self m⟩) =
        if u ⟨m, Nat.lt_succ_self m⟩ = bs[m]'(by omega) then 1 else 0 := by
      cases bs[m]'(by omega) <;> cases u ⟨m, Nat.lt_succ_self m⟩ <;> simp
    rw [hlast]
    by_cases h1 : u ⟨m, Nat.lt_succ_self m⟩ = bs[m]'(by omega)
    · by_cases h2 : ∀ i : Fin m, u ⟨i.val, by omega⟩ = bs[i.val]'(by omega)
      · have hall : ∀ i : Fin (m + 1), u i = bs[i.val]'(by omega) := fun i => by
          by_cases him : i.val < m
          · exact h2 ⟨i.val, him⟩
          · have hi : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp only; omega)
            rw [hi]; exact h1
        simp [h1, h2, hall]
      · have hnot : ¬ ∀ i : Fin (m + 1), u i = bs[i.val]'(by omega) := fun h =>
          h2 (fun i => h ⟨i.val, by omega⟩)
        simp [h1, h2, hnot]
    · have hnot : ¬ ∀ i : Fin (m + 1), u i = bs[i.val]'(by omega) := fun h =>
        h1 (h ⟨m, Nat.lt_succ_self m⟩)
      simp [h1, hnot]

/-- Propagate `RepresentsState` across `m` `prepFork` (`g = 3`) pairs starting at wire `L`. -/
theorem representsState_prepForks {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {L k m : ℕ} (hk : k + m ≤ ds.length)
    (hsub : ∀ j (hj : j < m), ds[k + j]'(by omega) = mkLayer (L + 2 * j) 3 0)
    {f : (Fin L → Bool) → ℝ}
    (hprev : RepresentsState hds z k (by omega) L f) :
    RepresentsState hds z (k + m) hk (L + 2 * m)
      (fun u =>
        (∏ j : Fin m, prep2Weight 3 (u ⟨L + 2 * j.val, by omega⟩)
            (u ⟨L + 2 * j.val + 1, by omega⟩)) *
          f (fun i => u ⟨i.val, by omega⟩)) := by
  induction m with
  | zero =>
    refine hprev.congr fun u => by simp
  | succ m ih =>
    have hih := ih (by omega) (fun j hj => hsub j (by omega)) hprev
    have hstep := hih.step_prep2 (k := k + m) (by omega) (g := 3) (Or.inl rfl)
      (hsub m (Nat.lt_succ_self m))
    have hstep' := hstep.castWidth (W₂ := L + 2 * (m + 1)) (by omega)
    refine hstep'.congr fun u => ?_
    rw [Fin.prod_univ_castSucc]
    have hmul : prep2Weight 3 (u ⟨L + 2 * m, by omega⟩) (u ⟨L + 2 * m + 1, by omega⟩) *
        ((∏ j : Fin m, prep2Weight 3 (u ⟨L + 2 * j.val, by omega⟩)
            (u ⟨L + 2 * j.val + 1, by omega⟩)) *
          f (fun i => u ⟨i.val, by omega⟩)) =
        ((∏ j : Fin m, prep2Weight 3 (u ⟨L + 2 * j.val, by omega⟩)
            (u ⟨L + 2 * j.val + 1, by omega⟩)) *
          prep2Weight 3 (u ⟨L + 2 * m, by omega⟩) (u ⟨L + 2 * m + 1, by omega⟩)) *
          f (fun i => u ⟨i.val, by omega⟩) := by ring
    exact hmul

/-- Propagate `RepresentsState` across `m` `prepCoin` (`g = 2`) layers starting at wire `L`. -/
theorem representsState_prepCoins {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {L k m : ℕ} (hk : k + m ≤ ds.length)
    (hsub : ∀ j (hj : j < m), ds[k + j]'(by omega) = mkLayer (L + j) 2 0)
    {f : (Fin L → Bool) → ℝ}
    (hprev : RepresentsState hds z k (by omega) L f) :
    RepresentsState hds z (k + m) hk (L + m)
      (fun u => (1 / 2 : ℝ) ^ m * f (fun i => u ⟨i.val, by omega⟩)) := by
  induction m with
  | zero =>
    refine hprev.congr fun u => by simp
  | succ m ih =>
    have hih := ih (by omega) (fun j hj => hsub j (by omega)) hprev
    have hstep := hih.step_prep1 (k := k + m) (by omega) (g := 2) (Or.inr (Or.inr rfl))
      (hsub m (Nat.lt_succ_self m))
    refine hstep.congr fun u => ?_
    simp only [prep1Weight_two, pow_succ]
    ring

/-- Propagate `RepresentsState` across `m` `prep0` (`g = 0`) ancilla layers starting at wire `L`. -/
theorem representsState_prepAnc {ds : List LayerDesc} {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {L k m : ℕ} (hk : k + m ≤ ds.length)
    (hsub : ∀ j (hj : j < m), ds[k + j]'(by omega) = mkLayer (L + j) 0 0)
    {f : (Fin L → Bool) → ℝ}
    (hprev : RepresentsState hds z k (by omega) L f) :
    RepresentsState hds z (k + m) hk (L + m)
      (fun u =>
        (if ∀ j : Fin m, u ⟨L + j.val, by omega⟩ = false then 1 else 0) *
          f (fun i => u ⟨i.val, by omega⟩)) := by
  induction m with
  | zero =>
    refine hprev.congr fun u => by simp
  | succ m ih =>
    have hih := ih (by omega) (fun j hj => hsub j (by omega)) hprev
    have hstep := hih.step_prep1 (k := k + m) (by omega) (g := 0) (Or.inl rfl)
      (hsub m (Nat.lt_succ_self m))
    refine hstep.congr fun u => ?_
    have h0 : prep1Weight 0 (u ⟨L + m, by omega⟩) =
        if u ⟨L + m, by omega⟩ = false then 1 else 0 := by
      cases u ⟨L + m, by omega⟩ <;> simp
    rw [h0]
    by_cases h1 : u ⟨L + m, by omega⟩ = false
    · by_cases h2 : ∀ j : Fin m, u ⟨L + j.val, by omega⟩ = false
      · have hall : ∀ j : Fin (m + 1), u ⟨L + j.val, by omega⟩ = false := fun j => by
          by_cases hjm : j.val < m
          · exact h2 ⟨j.val, hjm⟩
          · have hfin : (⟨L + j.val, by omega⟩ : Fin (L + (m + 1))) = ⟨L + m, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hfin]; exact h1
        simp [h1, h2, hall]
      · have hnot : ¬ ∀ j : Fin (m + 1), u ⟨L + j.val, by omega⟩ = false := fun h =>
          h2 (fun j => h ⟨j.val, by omega⟩)
        simp [h1, h2, hnot]
    · have hnot : ¬ ∀ j : Fin (m + 1), u ⟨L + j.val, by omega⟩ = false := fun h =>
        h1 (h ⟨m, Nat.lt_succ_self m⟩)
      simp [h1, hnot]

/-- Propagate `RepresentsState` across `m` wire-`0` discards (`mkLayer 0 9 (W - 1 - j)`),
marginalizing out wires `0 .. m - 1`. -/
theorem representsState_discardLeft {ds : List LayerDesc}
    {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {W k m : ℕ} (hm : m < W) (hk : k + m ≤ ds.length)
    (hsub : ∀ j (hj : j < m), ds[k + j]'(by omega) = mkLayer 0 9 (W - 1 - j))
    {F : (Fin W → Bool) → ℝ}
    (hprev : RepresentsState hds z k (by omega) W F) :
    RepresentsState hds z (k + m) hk (W - m)
      (fun u => ∑ v : Fin W → Bool,
        if ∀ j : Fin (W - m), v ⟨m + j.val, by omega⟩ = u j then F v else 0) := by
  induction m with
  | zero =>
    refine hprev.congr fun u => ?_
    rw [Fintype.sum_eq_single u]
    · simp
    · intro v hv
      have hnot : ¬ ∀ j : Fin W, v j = u j := fun h => hv (funext h)
      simp only [Nat.sub_zero, Nat.zero_add, Fin.eta]
      simp [hnot]
  | succ m ih =>
    have hih := ih (by omega) (by omega) (fun j hj => hsub j (by omega)) hprev
    have hih' := hih.castWidth (W₂ := (W - (m + 1)) + 1) (by omega)
    have hdk : ds[k + m]'(by omega) = mkLayer 0 9 (W - (m + 1)) := by
      have := hsub m (Nat.lt_succ_self m)
      simpa [show W - 1 - m = W - (m + 1) by omega] using this
    have hstep := hih'.step_discard0 (k := k + m) (by omega) hdk
    refine hstep.congr fun u => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases htail : ∀ j : Fin (W - (m + 1)), v ⟨m + 1 + j.val, by omega⟩ = u j
    · rw [Fintype.sum_eq_single (v ⟨m, by omega⟩)]
      · have hall : ∀ j : Fin (W - m),
            v ⟨m + j.val, by omega⟩ =
              Fin.cases (v ⟨m, by omega⟩) u (j.cast (by omega)) := fun j => by
          by_cases hj0 : j.val = 0
          · have hcast : j.cast (by omega : W - m = W - (m + 1) + 1) = 0 := Fin.ext hj0
            rw [hcast, Fin.cases_zero]
            exact congrArg v (Fin.ext (by dsimp only; omega))
          · have hcast : j.cast (by omega : W - m = W - (m + 1) + 1) =
                Fin.succ ⟨j.val - 1, by omega⟩ :=
              Fin.ext (by simp only [Fin.val_cast, Fin.val_succ]; omega)
            rw [hcast, Fin.cases_succ]
            have hEq := htail ⟨j.val - 1, by omega⟩
            exact (congrArg v (Fin.ext (by dsimp only; omega))).trans hEq
        simp only [hall, htail, implies_true, ↓reduceIte]
      · intro b hb
        have hnot : ¬ ∀ j : Fin (W - m),
            v ⟨m + j.val, by omega⟩ = Fin.cases b u (j.cast (by omega)) := fun h => by
          have h0 := h ⟨0, by omega⟩
          have hcast : (⟨0, by omega⟩ : Fin (W - m)).cast (by omega : W - m = W - (m + 1) + 1) =
              0 := Fin.ext rfl
          rw [hcast, Fin.cases_zero] at h0
          exact hb h0.symm
        simp only [hnot, ↓reduceIte]
    · simp only [htail, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hnot : ¬ ∀ j : Fin (W - m),
          v ⟨m + j.val, by omega⟩ = Fin.cases b u (j.cast (by omega)) := fun h =>
        htail fun j => by
          have h1 := h ⟨j.val + 1, by omega⟩
          have hcast :
              (⟨j.val + 1, by omega⟩ : Fin (W - m)).cast (by omega : W - m = W - (m + 1) + 1) =
                j.succ := Fin.ext rfl
          rw [hcast, Fin.cases_succ] at h1
          exact (congrArg v (Fin.ext (by dsimp only; omega))).trans h1
      simp only [hnot, ↓reduceIte]

/-- Propagate `RepresentsState` across `m` wire-`1` discards (`mkLayer 1 9 (M - 1 - j)` on
`M + 1` wires), preserving wire `0` and marginalizing out wires `1 .. m`. -/
theorem representsState_discardRight {ds : List LayerDesc}
    {hds : affineGateSet.ValidDesc ds}
    {z : (affineGateSet.buildCircuit ds hds).Outcome}
    {M k m : ℕ} (hm : m ≤ M) (hk : k + m ≤ ds.length)
    (hsub : ∀ j (hj : j < m), ds[k + j]'(by omega) = mkLayer 1 9 (M - 1 - j))
    {G : (Fin (M + 1) → Bool) → ℝ}
    (hprev : RepresentsState hds z k (by omega) (M + 1) G) :
    RepresentsState hds z (k + m) hk (M - m + 1)
      (fun u => ∑ w : Fin (M + 1) → Bool,
        if w 0 = u 0 ∧ ∀ j : Fin (M - m), w ⟨m + 1 + j.val, by omega⟩ = u ⟨1 + j.val, by omega⟩
        then G w else 0) := by
  induction m with
  | zero =>
    refine hprev.congr fun u => ?_
    rw [Fintype.sum_eq_single u]
    · simp
    · intro w hw
      have hnot : ¬ (w 0 = u 0 ∧
          ∀ j : Fin M, w ⟨1 + j.val, by omega⟩ = u ⟨1 + j.val, by omega⟩) := fun h =>
        hw (funext fun i => by
          by_cases hi0 : i.val = 0
          · have hi : i = 0 := Fin.ext hi0; rw [hi]; exact h.1
          · have h1 := h.2 ⟨i.val - 1, by omega⟩
            exact (congrArg w (Fin.ext (by dsimp only; omega))).trans
              (h1.trans (congrArg u (Fin.ext (by dsimp only; omega)))))
      simp only [Nat.sub_zero, Nat.zero_add]
      simp [hnot]
  | succ m ih =>
    have hih := ih (by omega) (by omega) (fun j hj => hsub j (by omega)) hprev
    have hih' := hih.castWidth (W₂ := (M - (m + 1)) + 2) (by omega)
    have hdk : ds[k + m]'(by omega) = mkLayer 1 9 (M - (m + 1)) := by
      have := hsub m (Nat.lt_succ_self m)
      simpa [show M - 1 - m = M - (m + 1) by omega] using this
    have hstep := hih'.step_discard1 (k := k + m) (by omega) hdk
    refine hstep.congr fun u => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hcond : w 0 = u 0 ∧
        ∀ j : Fin (M - (m + 1)), w ⟨m + 1 + 1 + j.val, by omega⟩ = u ⟨1 + j.val, by omega⟩
    · rw [Fintype.sum_eq_single (w ⟨m + 1, by omega⟩)]
      · have hall : w 0 = insertAt1 (w ⟨m + 1, by omega⟩) u
              ((0 : Fin (M - m + 1)).cast (by omega)) ∧
            ∀ j : Fin (M - m),
              w ⟨m + 1 + j.val, by omega⟩ =
                insertAt1 (w ⟨m + 1, by omega⟩) u
                  ((⟨1 + j.val, by omega⟩ : Fin (M - m + 1)).cast (by omega)) := by
          refine ⟨?_, fun j => ?_⟩
          · simp only [insertAt1_apply, Fin.val_cast, Fin.val_zero]
            exact hcond.1
          · by_cases hj0 : j.val = 0
            · simp only [insertAt1_apply, Fin.val_cast, hj0, add_zero, one_ne_zero, ↓reduceIte]
            · have hne0 : 1 + j.val ≠ 0 := by omega
              have hne1 : 1 + j.val ≠ 1 := by omega
              simp only [insertAt1_apply, Fin.val_cast, hne0, hne1, ↓reduceIte]
              have hEq := hcond.2 ⟨j.val - 1, by omega⟩
              exact (congrArg w (Fin.ext (by dsimp only; omega))).trans
                (hEq.trans (congrArg u (Fin.ext (by dsimp only; omega))))
        dsimp only
        trans G w
        · simp only [hall, implies_true, and_self, ↓reduceIte]
        · symm; simp only [hcond, implies_true, and_self, ↓reduceIte]
      · intro b hb
        have hnot : ¬ (w 0 = insertAt1 b u ((0 : Fin (M - m + 1)).cast (by omega)) ∧
            ∀ j : Fin (M - m),
              w ⟨m + 1 + j.val, by omega⟩ =
                insertAt1 b u ((⟨1 + j.val, by omega⟩ : Fin (M - m + 1)).cast (by omega))) :=
          fun h => by
            have h0 := h.2 ⟨0, by omega⟩
            simp only [insertAt1_apply, Fin.val_cast, add_zero, one_ne_zero, ↓reduceIte] at h0
            exact hb h0.symm
        dsimp only
        simp only [hnot, ↓reduceIte]
    · simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hnot : ¬ (w 0 = insertAt1 b u ((0 : Fin (M - m + 1)).cast (by omega)) ∧
          ∀ j : Fin (M - m),
            w ⟨m + 1 + j.val, by omega⟩ =
              insertAt1 b u ((⟨1 + j.val, by omega⟩ : Fin (M - m + 1)).cast (by omega))) :=
        fun h =>
          hcond ⟨by simpa [insertAt1_apply] using h.1, fun j => by
            have h1 := h.2 ⟨j.val + 1, by omega⟩
            have hne0 : 1 + (j.val + 1) ≠ 0 := by omega
            have hne1 : 1 + (j.val + 1) ≠ 1 := by omega
            simp only [insertAt1_apply, Fin.val_cast, hne0, hne1, ↓reduceIte] at h1
            exact (congrArg w (Fin.ext (by dsimp only; omega))).trans
              (h1.trans (congrArg u (Fin.ext (by dsimp only; omega))))⟩
      simp only [hnot, ↓reduceIte]

/-- Normalization helper: extending a normalized function by one `prep1` layer (`g ∈ {0, 1, 2}`)
preserves unit sum. -/
private theorem sum_prep1_eq_one {L g : ℕ} (hg : g = 0 ∨ g = 1 ∨ g = 2)
    {f : (Fin L → Bool) → ℝ} (hf : ∑ u : Fin L → Bool, f u = 1) :
    ∑ u : Fin (L + 1) → Bool,
      prep1Weight g (u ⟨L, Nat.lt_succ_self L⟩) * f (fun i => u ⟨i.val, by omega⟩) = 1 := by
  let e : (Fin (L + 1) → Bool) ≃ Bool × (Fin L → Bool) :=
    { toFun := fun u => (u ⟨L, Nat.lt_succ_self L⟩, fun i => u ⟨i.val, by omega⟩)
      invFun := fun p i => if h : i.val < L then p.2 ⟨i.val, h⟩ else p.1
      left_inv := fun u => funext fun i => by
        by_cases h : i.val < L
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact congrArg u (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨b, u⟩ => Prod.ext (by simp) (funext fun i => by simp [i.isLt]) }
  have hsum :
      ∑ u : Fin (L + 1) → Bool,
        prep1Weight g (u ⟨L, Nat.lt_succ_self L⟩) * f (fun i => u ⟨i.val, by omega⟩) =
      ∑ p : Bool × (Fin L → Bool), prep1Weight g p.1 * f p.2 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hsum, Fintype.sum_prod_type]
  have h1 : ∑ b : Bool, prep1Weight g b = 1 := by
    rcases hg with rfl | rfl | rfl <;> simp
  calc ∑ b : Bool, ∑ u : Fin L → Bool, prep1Weight g b * f u
      = ∑ b : Bool, prep1Weight g b * ∑ u : Fin L → Bool, f u := by
        refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
    _ = (∑ b : Bool, prep1Weight g b) * 1 := by simp [hf]
    _ = 1 := by rw [h1, mul_one]

/-- Normalization helper: extending a normalized function by one `prep2` layer (`g ∈ {3, 4}`)
preserves unit sum. -/
private theorem sum_prep2_eq_one {L g : ℕ} (hg : g = 3 ∨ g = 4)
    {f : (Fin L → Bool) → ℝ} (hf : ∑ u : Fin L → Bool, f u = 1) :
    ∑ u : Fin (L + 2) → Bool,
      prep2Weight g (u ⟨L, by omega⟩) (u ⟨L + 1, by omega⟩) * f (fun i => u ⟨i.val, by omega⟩) =
    1 := by
  let e : (Fin (L + 2) → Bool) ≃ (Bool × Bool) × (Fin L → Bool) :=
    { toFun := fun u =>
        ((u ⟨L, by omega⟩, u ⟨L + 1, by omega⟩), fun i => u ⟨i.val, by omega⟩)
      invFun := fun p i =>
        if h : i.val < L then p.2 ⟨i.val, h⟩
        else if i.val = L then p.1.1 else p.1.2
      left_inv := fun u => funext fun i => by
        by_cases h : i.val < L
        · simp [h]
        · by_cases hL : i.val = L
          · have hi : i = ⟨L, by omega⟩ := Fin.ext hL
            rw [hi]; simp
          · simp only [h, hL, ↓reduceDIte, ↓reduceIte]
            exact congrArg u (Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨⟨b₀, b₁⟩, u⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) (funext fun i => by simp [i.isLt])
        · simp
        · have h1 : ¬ (L + 1 < L) := by omega
          simp [h1] }
  have hsum :
      ∑ u : Fin (L + 2) → Bool,
        prep2Weight g (u ⟨L, by omega⟩) (u ⟨L + 1, by omega⟩) * f (fun i => u ⟨i.val, by omega⟩) =
      ∑ p : (Bool × Bool) × (Fin L → Bool), prep2Weight g p.1.1 p.1.2 * f p.2 :=
    Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hsum, Fintype.sum_prod_type]
  have h1 : ∑ q : Bool × Bool, prep2Weight g q.1 q.2 = 1 := by
    rw [Fintype.sum_prod_type]
    rcases hg with rfl | rfl <;> simp [prep2Weight_three, prep2Weight_four]
  calc ∑ q : Bool × Bool, ∑ u : Fin L → Bool, prep2Weight g q.1 q.2 * f u
      = ∑ q : Bool × Bool, prep2Weight g q.1 q.2 * ∑ u : Fin L → Bool, f u := by
        refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum ..).symm
    _ = (∑ q : Bool × Bool, prep2Weight g q.1 q.2) * 1 := by simp [hf]
    _ = 1 := by rw [h1, mul_one]

/-- Initial state-vector function after the 5-part preparation block on `W ≥ L_in` wires. -/
noncomputable def prepState (x : List Bool) (Q P W : ℕ)
    (hW : (frame x).length + 2 * Q + P + 2 ≤ W) (v : Fin W → Bool) : ℝ :=
  (if ∀ j : Fin (W - ((frame x).length + 2 * Q + P + 2)),
      v ⟨(frame x).length + 2 * Q + P + 2 + j.val, by omega⟩ = false then 1 else 0) *
    (prep2Weight 4 (v ⟨(frame x).length + 2 * Q + P, by omega⟩)
        (v ⟨(frame x).length + 2 * Q + P + 1, by omega⟩) *
      ((1 / 2 : ℝ) ^ P *
        ((∏ j : Fin Q, prep2Weight 3 (v ⟨(frame x).length + 2 * j.val, by omega⟩)
            (v ⟨(frame x).length + 2 * j.val + 1, by omega⟩)) *
          (if ∀ i : Fin (frame x).length, v ⟨i.val, by omega⟩ = (frame x)[i.val] then 1 else 0))))

/-- Pointwise evaluation equation for `prepState`. -/
theorem prepState_apply (x : List Bool) (Q P W : ℕ)
    (hW : (frame x).length + 2 * Q + P + 2 ≤ W) (v : Fin W → Bool) :
    prepState x Q P W hW v =
      (if ∀ j : Fin (W - ((frame x).length + 2 * Q + P + 2)),
          v ⟨(frame x).length + 2 * Q + P + 2 + j.val, by omega⟩ = false then 1 else 0) *
        (prep2Weight 4 (v ⟨(frame x).length + 2 * Q + P, by omega⟩)
            (v ⟨(frame x).length + 2 * Q + P + 1, by omega⟩) *
          ((1 / 2 : ℝ) ^ P *
            ((∏ j : Fin Q, prep2Weight 3 (v ⟨(frame x).length + 2 * j.val, by omega⟩)
                (v ⟨(frame x).length + 2 * j.val + 1, by omega⟩)) *
              (if ∀ i : Fin (frame x).length, v ⟨i.val, by omega⟩ = (frame x)[i.val]
                then 1 else 0)))) := by
  unfold prepState; rfl

/-- Any bitstring in the support of `prepState` has all ancilla wires equal to `false`. -/
theorem prepState_anc_eq_false {x : List Bool} {Q P W : ℕ}
    {hW : (frame x).length + 2 * Q + P + 2 ≤ W} {v : Fin W → Bool}
    (hnz : prepState x Q P W hW v ≠ 0) :
    ∀ j : Fin (W - ((frame x).length + 2 * Q + P + 2)),
      v ⟨(frame x).length + 2 * Q + P + 2 + j.val, by omega⟩ = false := by
  by_contra h
  apply hnz
  unfold prepState
  simp only [h, ↓reduceIte, zero_mul]

/-- Any bitstring in the support of `prepState` matches `frame x` on the prefix wires. -/
theorem prepState_frame_eq {x : List Bool} {Q P W : ℕ}
    {hW : (frame x).length + 2 * Q + P + 2 ≤ W} {v : Fin W → Bool}
    (hnz : prepState x Q P W hW v ≠ 0) :
    ∀ i : Fin (frame x).length, v ⟨i.val, by omega⟩ = (frame x)[i.val] := by
  by_contra h
  apply hnz
  unfold prepState
  simp only [h, ↓reduceIte, mul_zero]

/-- Total weight of `prepState` over all `2^W` bitstrings equals `1`. -/
theorem sum_prepState_eq_one (x : List Bool) (Q P W : ℕ)
    (hW : (frame x).length + 2 * Q + P + 2 ≤ W) :
    ∑ v : Fin W → Bool, prepState x Q P W hW v = 1 := by
  have hA : ∑ u : Fin (frame x).length → Bool,
      (if ∀ i : Fin (frame x).length, u i = (frame x)[i.val] then (1 : ℝ) else 0) = 1 := by
    rw [Fintype.sum_eq_single (fun i => (frame x)[i.val])]
    · simp
    · intro u hu
      have hnot : ¬ ∀ i : Fin (frame x).length, u i = (frame x)[i.val] := fun h =>
        hu (funext h)
      simp [hnot]
  have hB : ∀ m : ℕ,
      ∑ u : Fin ((frame x).length + 2 * m) → Bool,
        (∏ j : Fin m, prep2Weight 3 (u ⟨(frame x).length + 2 * j.val, by omega⟩)
            (u ⟨(frame x).length + 2 * j.val + 1, by omega⟩)) *
          (if ∀ i : Fin (frame x).length, u ⟨i.val, by omega⟩ = (frame x)[i.val] then 1 else 0) =
      1 := by
    intro m
    induction m with
    | zero => simpa using hA
    | succ m ih =>
      have h2 := sum_prep2_eq_one (L := (frame x).length + 2 * m) (g := 3) (Or.inl rfl) ih
      let eW : (Fin ((frame x).length + 2 * (m + 1)) → Bool) ≃
          (Fin ((frame x).length + 2 * m + 2) → Bool) :=
        Equiv.piCongrLeft' (fun _ => Bool) (finCongr (by omega))
      have heW : ∀ (u : Fin ((frame x).length + 2 * (m + 1)) → Bool)
          (i : Fin ((frame x).length + 2 * m + 2)),
          eW u i = u ⟨i.val, by omega⟩ := fun u i => by
        dsimp only [eW, Equiv.piCongrLeft'_apply, finCongr_symm, finCongr_apply]
        exact congrArg u (Fin.ext rfl)
      conv_rhs => rw [← h2]
      refine Fintype.sum_equiv eW _ _ fun u => ?_
      rw [Fin.prod_univ_castSucc]
      dsimp only
      simp only [Fin.val_castSucc, Fin.val_last, heW]
      ring
  have hC : ∀ m : ℕ,
      ∑ u : Fin ((frame x).length + 2 * Q + m) → Bool,
        (1 / 2 : ℝ) ^ m *
          ((∏ j : Fin Q, prep2Weight 3 (u ⟨(frame x).length + 2 * j.val, by omega⟩)
              (u ⟨(frame x).length + 2 * j.val + 1, by omega⟩)) *
            (if ∀ i : Fin (frame x).length, u ⟨i.val, by omega⟩ = (frame x)[i.val]
              then 1 else 0)) = 1 := by
    intro m
    induction m with
    | zero => simpa using hB Q
    | succ m ih =>
      have h1 := sum_prep1_eq_one (L := (frame x).length + 2 * Q + m) (g := 2)
        (Or.inr (Or.inr rfl)) ih
      conv_rhs => rw [← h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [prep1Weight_two, pow_succ]
      ring
  have hD :
      ∑ u : Fin ((frame x).length + 2 * Q + P + 2) → Bool,
        prep2Weight 4 (u ⟨(frame x).length + 2 * Q + P, by omega⟩)
          (u ⟨(frame x).length + 2 * Q + P + 1, by omega⟩) *
          ((1 / 2 : ℝ) ^ P *
            ((∏ j : Fin Q, prep2Weight 3 (u ⟨(frame x).length + 2 * j.val, by omega⟩)
                (u ⟨(frame x).length + 2 * j.val + 1, by omega⟩)) *
              (if ∀ i : Fin (frame x).length, u ⟨i.val, by omega⟩ = (frame x)[i.val]
                then 1 else 0))) = 1 :=
    sum_prep2_eq_one (L := (frame x).length + 2 * Q + P) (g := 4) (Or.inr rfl) (hC P)
  have hE : ∀ m : ℕ,
      ∑ u : Fin ((frame x).length + 2 * Q + P + 2 + m) → Bool,
        (if ∀ j : Fin m, u ⟨(frame x).length + 2 * Q + P + 2 + j.val, by omega⟩ = false
          then 1 else 0) *
          (prep2Weight 4 (u ⟨(frame x).length + 2 * Q + P, by omega⟩)
            (u ⟨(frame x).length + 2 * Q + P + 1, by omega⟩) *
            ((1 / 2 : ℝ) ^ P *
              ((∏ j : Fin Q, prep2Weight 3 (u ⟨(frame x).length + 2 * j.val, by omega⟩)
                  (u ⟨(frame x).length + 2 * j.val + 1, by omega⟩)) *
                (if ∀ i : Fin (frame x).length, u ⟨i.val, by omega⟩ = (frame x)[i.val]
                  then 1 else 0)))) = 1 := by
    intro m
    induction m with
    | zero => simpa using hD
    | succ m ih =>
      have h1 := sum_prep1_eq_one (L := (frame x).length + 2 * Q + P + 2 + m) (g := 0)
        (Or.inl rfl) ih
      conv_rhs => rw [← h1]
      refine Finset.sum_congr rfl fun u _ => ?_
      have hw : prep1Weight 0 (u ⟨(frame x).length + 2 * Q + P + 2 + m, by omega⟩) =
          if u ⟨(frame x).length + 2 * Q + P + 2 + m, by omega⟩ = false then 1 else 0 := by
        cases u ⟨(frame x).length + 2 * Q + P + 2 + m, by omega⟩ <;> simp
      rw [hw]
      by_cases h1b : u ⟨(frame x).length + 2 * Q + P + 2 + m, by omega⟩ = false
      · by_cases h2b : ∀ j : Fin m,
            u ⟨(frame x).length + 2 * Q + P + 2 + j.val, by omega⟩ = false
        · have hall : ∀ j : Fin (m + 1),
              u ⟨(frame x).length + 2 * Q + P + 2 + j.val, by omega⟩ = false := fun j => by
            by_cases hjm : j.val < m
            · exact h2b ⟨j.val, hjm⟩
            · have hfin :
                  (⟨(frame x).length + 2 * Q + P + 2 + j.val, by omega⟩ :
                    Fin ((frame x).length + 2 * Q + P + 2 + (m + 1))) =
                  ⟨(frame x).length + 2 * Q + P + 2 + m, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hfin]; exact h1b
          simp only [h1b, h2b, hall, implies_true, ↓reduceIte, one_mul]
        · have hnot : ¬ ∀ j : Fin (m + 1),
              u ⟨(frame x).length + 2 * Q + P + 2 + j.val, by omega⟩ = false := fun h =>
            h2b (fun j => h ⟨j.val, by omega⟩)
          simp only [h1b, h2b, hnot, ↓reduceIte, one_mul, zero_mul]
      · have hnot : ¬ ∀ j : Fin (m + 1),
            u ⟨(frame x).length + 2 * Q + P + 2 + j.val, by omega⟩ = false := fun h =>
          h1b (h ⟨m, Nat.lt_succ_self m⟩)
        simp only [h1b, hnot, Bool.true_eq_false, ↓reduceIte, zero_mul]
  let eFin : (Fin W → Bool) ≃
      (Fin ((frame x).length + 2 * Q + P + 2 + (W - ((frame x).length + 2 * Q + P + 2))) → Bool) :=
    Equiv.piCongrLeft' (fun _ => Bool) (finCongr (by omega))
  have heFin : ∀ (v : Fin W → Bool)
      (i : Fin ((frame x).length + 2 * Q + P + 2 + (W - ((frame x).length + 2 * Q + P + 2)))),
      eFin v i = v ⟨i.val, by omega⟩ := fun v i => by
    dsimp only [eFin, Equiv.piCongrLeft'_apply, finCongr_symm, finCongr_apply]
    exact congrArg v (Fin.ext rfl)
  conv_rhs => rw [← hE (W - ((frame x).length + 2 * Q + P + 2))]
  refine Fintype.sum_equiv eFin _ _ fun v => ?_
  unfold prepState
  simp only [heFin]

/-- Exact evaluation of the weighted sum of `prepState` over bitstrings accepted by
`combinedVerifier`: yields `(1 / 2)^P * (acceptCount V₁ - acceptCount V₂)`. -/
theorem sum_prepState_filter_verifier (q₁ q₂ p : Polynomial ℕ)
    (V₁ V₂ : List Bool × List Bool → Bool) (x : List Bool) (W : ℕ)
    (hW : (frame x).length + 2 * (q₁.eval x.length + q₂.eval x.length) + p.eval x.length + 2 ≤ W) :
    (∑ v : Fin W → Bool,
      if combinedVerifier q₁ q₂ p V₁ V₂
          (x, List.ofFn fun j : Fin (2 * (q₁.eval x.length + q₂.eval x.length) +
              p.eval x.length + 2) =>
            v ⟨(frame x).length + j.val, by omega⟩) = true
      then prepState x (q₁.eval x.length + q₂.eval x.length) (p.eval x.length) W hW v
      else 0) =
    (1 / 2 : ℝ) ^ (p.eval x.length) *
      ((acceptCount V₁ x (q₁.eval x.length) : ℝ) - (acceptCount V₂ x (q₂.eval x.length) : ℝ)) := by
  set Q₁ := q₁.eval x.length
  set Q₂ := q₂.eval x.length
  set Q := Q₁ + Q₂
  set P := p.eval x.length
  set L_in := (frame x).length + 2 * Q + P + 2
  let restOf (v : Fin W → Bool) : List Bool :=
    List.ofFn fun j : Fin (2 * Q + P + 2) => v ⟨(frame x).length + j.val, by omega⟩
  have hrest_getD : ∀ (v : Fin W → Bool) (k : ℕ) (hk : k < 2 * Q + P + 2) (d : Bool),
      (restOf v).getD k d = v ⟨(frame x).length + k, by omega⟩ := fun v k hk d => by
    have hlen : k < (restOf v).length := by simp only [restOf, List.length_ofFn]; exact hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    simp only [restOf, List.getElem_ofFn]
  let embed (b : Bool) (y : Fin Q → Bool) : Fin W → Bool := fun i =>
    if h1 : i.val < (frame x).length then (frame x)[i.val]
    else if h2 : i.val < (frame x).length + 2 * Q then
      if (i.val - (frame x).length) % 2 = 0 then y ⟨(i.val - (frame x).length) / 2, by omega⟩
      else false
    else if i.val = (frame x).length + 2 * Q + P + 1 then b
    else false
  have hsupport : ∀ v : Fin W → Bool,
      (combinedVerifier q₁ q₂ p V₁ V₂ (x, restOf v) = true ∧ prepState x Q P W hW v ≠ 0) →
      ∃ b : Bool, ∃ y : Fin Q → Bool, v = embed b y := by
    intro v ⟨hver, hnz⟩
    have hanc : ∀ j : Fin (W - L_in), v ⟨L_in + j.val, by omega⟩ = false :=
      prepState_anc_eq_false hnz
    have hfr : ∀ i : Fin (frame x).length, v ⟨i.val, by omega⟩ = (frame x)[i.val] :=
      prepState_frame_eq hnz
    unfold combinedVerifier at hver
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hver
    rcases hver with ⟨⟨⟨_, hflags⟩, hcoins⟩, hsign⟩
    have hflag_eq : ∀ j : Fin Q, v ⟨(frame x).length + 2 * j.val + 1, by omega⟩ = false := by
      intro j
      have hmem : j.val ∈ List.range Q := List.mem_range.mpr j.isLt
      have hf := List.all_eq_true.mp hflags j.val hmem
      simp only [Bool.not_eq_true'] at hf
      rw [hrest_getD v (2 * j.val + 1) (by omega)] at hf
      exact (congrArg v (Fin.ext (by dsimp only; omega))).trans hf
    have hcoin_eq : ∀ j : Fin P, v ⟨(frame x).length + 2 * Q + j.val, by omega⟩ = false := by
      intro j
      have hmem : j.val ∈ List.range P := List.mem_range.mpr j.isLt
      have hc := List.all_eq_true.mp hcoins j.val hmem
      simp only [Bool.not_eq_true'] at hc
      rw [hrest_getD v (2 * Q + j.val) (by omega)] at hc
      exact (congrArg v (Fin.ext (by dsimp only; omega))).trans hc
    have hs0 : v ⟨(frame x).length + 2 * Q + P, by omega⟩ = false := by
      have hs0' : (restOf v).getD (2 * Q + P) true = false := by
        rcases hsign with ⟨⟨h, _⟩, _⟩ | ⟨⟨h, _⟩, _⟩ <;> exact h
      rw [hrest_getD v (2 * Q + P) (by omega)] at hs0'
      exact (congrArg v (Fin.ext (by dsimp only; omega))).trans hs0'
    refine ⟨v ⟨(frame x).length + 2 * Q + P + 1, by omega⟩,
      fun j => v ⟨(frame x).length + 2 * j.val, by omega⟩, funext fun i => ?_⟩
    dsimp only [embed]
    by_cases h1 : i.val < (frame x).length
    · simp only [h1, ↓reduceDIte]
      exact hfr ⟨i.val, h1⟩
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : i.val < (frame x).length + 2 * Q
      · simp only [h2, ↓reduceDIte]
        by_cases hev : (i.val - (frame x).length) % 2 = 0
        · simp only [hev, ↓reduceIte]
          exact congrArg v (Fin.ext (by dsimp only; omega))
        · simp only [hev, ↓reduceIte]
          have hf := hflag_eq ⟨(i.val - (frame x).length) / 2, by omega⟩
          exact (congrArg v (Fin.ext (by dsimp only; omega))).trans hf
      · simp only [h2, ↓reduceDIte]
        by_cases hs1 : i.val = (frame x).length + 2 * Q + P + 1
        · simp only [hs1, ↓reduceIte]
          exact congrArg v (Fin.ext (by dsimp only; omega))
        · simp only [hs1, ↓reduceIte]
          by_cases hcp : i.val < (frame x).length + 2 * Q + P
          · have hc := hcoin_eq ⟨i.val - ((frame x).length + 2 * Q), by omega⟩
            exact (congrArg v (Fin.ext (by dsimp only; omega))).trans hc
          · by_cases hs0i : i.val = (frame x).length + 2 * Q + P
            · exact (congrArg v (Fin.ext (by dsimp only; omega))).trans hs0
            · have ha := hanc ⟨i.val - L_in, by omega⟩
              exact (congrArg v (Fin.ext (by dsimp only; omega))).trans ha
  have hembed_inj : Function.Injective (fun q : Bool × (Fin Q → Bool) => embed q.1 q.2) := by
    intro ⟨b₁, y₁⟩ ⟨b₂, y₂⟩ h
    refine Prod.ext ?_ (funext fun j => ?_)
    · have hb := congrFun h ⟨(frame x).length + 2 * Q + P + 1, by omega⟩
      have h1 : ¬ ((frame x).length + 2 * Q + P + 1 < (frame x).length) := by omega
      have h2 : ¬ ((frame x).length + 2 * Q + P + 1 < (frame x).length + 2 * Q) := by omega
      dsimp only [embed] at hb
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte] at hb
      exact hb
    · have hy := congrFun h ⟨(frame x).length + 2 * j.val, by omega⟩
      have h1 : ¬ ((frame x).length + 2 * j.val < (frame x).length) := by omega
      have h2 : (frame x).length + 2 * j.val < (frame x).length + 2 * Q := by omega
      have hev : ((frame x).length + 2 * j.val - (frame x).length) % 2 = 0 := by omega
      dsimp only [embed] at hy
      simp only [h1, h2, hev, ↓reduceDIte, ↓reduceIte] at hy
      exact (congrArg y₁ (Fin.ext (by dsimp only; omega))).symm.trans
        (hy.trans (congrArg y₂ (Fin.ext (by dsimp only; omega))))
  have hsum_img :
      (∑ v : Fin W → Bool,
        if combinedVerifier q₁ q₂ p V₁ V₂ (x, restOf v) = true
        then prepState x Q P W hW v else 0) =
      ∑ q : Bool × (Fin Q → Bool),
        if combinedVerifier q₁ q₂ p V₁ V₂ (x, restOf (embed q.1 q.2)) = true
        then prepState x Q P W hW (embed q.1 q.2) else 0 := by
    rw [← Finset.sum_subset
      (Finset.subset_univ (Finset.univ.image fun q : Bool × (Fin Q → Bool) => embed q.1 q.2))]
    · exact Finset.sum_image fun q₁ _ q₂ _ h => hembed_inj h
    · intro v _ hnot
      split_ifs with hver
      · by_contra hnz
        rcases hsupport v ⟨hver, hnz⟩ with ⟨b, y, rfl⟩
        exact hnot (Finset.mem_image.mpr ⟨(b, y), Finset.mem_univ _, rfl⟩)
      · rfl
  have hprep_embed : ∀ b y,
      prepState x Q P W hW (embed b y) = (if b then -1 else 1) * (1 / 2 : ℝ) ^ P := by
    intro b y
    unfold prepState
    have hanc : ∀ j : Fin (W - L_in), embed b y ⟨L_in + j.val, by omega⟩ = false := fun j => by
      have h1 : ¬ (L_in + j.val < (frame x).length) := by omega
      have h2 : ¬ (L_in + j.val < (frame x).length + 2 * Q) := by omega
      have h3 : L_in + j.val ≠ (frame x).length + 2 * Q + P + 1 := by omega
      simp only [embed, h1, h2, h3, ↓reduceDIte, ↓reduceIte]
    have hfr : ∀ i : Fin (frame x).length, embed b y ⟨i.val, by omega⟩ = (frame x)[i.val] :=
      fun i => by simp only [embed, i.isLt, ↓reduceDIte]
    have hfork : ∀ j : Fin Q,
        prep2Weight 3 (embed b y ⟨(frame x).length + 2 * j.val, by omega⟩)
          (embed b y ⟨(frame x).length + 2 * j.val + 1, by omega⟩) = 1 := fun j => by
      have h1 : ¬ ((frame x).length + 2 * j.val < (frame x).length) := by omega
      have h2 : (frame x).length + 2 * j.val < (frame x).length + 2 * Q := by omega
      have h3 : ¬ ((frame x).length + 2 * j.val + 1 < (frame x).length) := by omega
      have h4 : (frame x).length + 2 * j.val + 1 < (frame x).length + 2 * Q := by omega
      have hev : ((frame x).length + 2 * j.val - (frame x).length) % 2 = 0 := by omega
      have hodd : ((frame x).length + 2 * j.val + 1 - (frame x).length) % 2 ≠ 0 := by omega
      simp only [embed, h1, h2, h3, h4, hev, hodd, ↓reduceDIte, ↓reduceIte]
      cases y ⟨((frame x).length + 2 * j.val - (frame x).length) / 2, by omega⟩ <;> rfl
    have hs0 : embed b y ⟨(frame x).length + 2 * Q + P, by omega⟩ = false := by
      have h1 : ¬ ((frame x).length + 2 * Q + P < (frame x).length) := by omega
      have h2 : ¬ ((frame x).length + 2 * Q + P < (frame x).length + 2 * Q) := by omega
      have h3 : (frame x).length + 2 * Q + P ≠ (frame x).length + 2 * Q + P + 1 := by omega
      simp only [embed, h1, h2, h3, ↓reduceDIte, ↓reduceIte]
    have hs1 : embed b y ⟨(frame x).length + 2 * Q + P + 1, by omega⟩ = b := by
      have h1 : ¬ ((frame x).length + 2 * Q + P + 1 < (frame x).length) := by omega
      have h2 : ¬ ((frame x).length + 2 * Q + P + 1 < (frame x).length + 2 * Q) := by omega
      simp only [embed, h1, h2, ↓reduceDIte, ↓reduceIte]
    have hprod : (∏ j : Fin Q, prep2Weight 3 (embed b y ⟨(frame x).length + 2 * j.val, by omega⟩)
        (embed b y ⟨(frame x).length + 2 * j.val + 1, by omega⟩)) = 1 :=
      Finset.prod_eq_one fun j _ => hfork j
    have hsign : prep2Weight 4 false b = if b then -1 else 1 := by
      cases b <;> rfl
    simp only [L_in] at hanc
    simp only [hanc, hfr, hprod, hs0, hs1, hsign, implies_true, ↓reduceIte]
    ring
  have hver_embed : ∀ b y,
      combinedVerifier q₁ q₂ p V₁ V₂ (x, restOf (embed b y)) =
        if b = false then
          V₁ (x, (List.ofFn y).take Q₁) && ((List.ofFn y).drop Q₁).all fun c => !c
        else
          V₂ (x, (List.ofFn y).take Q₂) && ((List.ofFn y).drop Q₂).all fun c => !c := by
    intro b y
    unfold combinedVerifier
    have hlen : (restOf (embed b y)).length = 2 * Q + P + 2 := by simp [restOf]
    have hy_eq : (List.range Q).map (fun i => (restOf (embed b y)).getD (2 * i) false) =
        List.ofFn y := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_map, List.length_range] at hi1
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        rw [hrest_getD (embed b y) (2 * i) (by omega)]
        have h1 : ¬ ((frame x).length + 2 * i < (frame x).length) := by omega
        have h2 : (frame x).length + 2 * i < (frame x).length + 2 * Q := by omega
        have hev : ((frame x).length + 2 * i - (frame x).length) % 2 = 0 := by omega
        simp only [embed, h1, h2, hev, ↓reduceDIte, ↓reduceIte]
        exact congrArg y (Fin.ext (by dsimp only; omega))
    have hfl : ((List.range Q).all fun i => !((restOf (embed b y)).getD (2 * i + 1) true)) =
        true := by
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      rw [hrest_getD (embed b y) (2 * i + 1) (by omega)]
      have h1 : ¬ ((frame x).length + (2 * i + 1) < (frame x).length) := by omega
      have h2 : (frame x).length + (2 * i + 1) < (frame x).length + 2 * Q := by omega
      have hodd : ((frame x).length + (2 * i + 1) - (frame x).length) % 2 ≠ 0 := by omega
      simp only [embed, h1, h2, hodd, ↓reduceDIte, ↓reduceIte, Bool.not_false]
    have hcn : ((List.range P).all fun j => !((restOf (embed b y)).getD (2 * Q + j) true)) =
        true := by
      rw [List.all_eq_true]
      intro j hj
      rw [List.mem_range] at hj
      rw [hrest_getD (embed b y) (2 * Q + j) (by omega)]
      have h1 : ¬ ((frame x).length + (2 * Q + j) < (frame x).length) := by omega
      have h2 : ¬ ((frame x).length + (2 * Q + j) < (frame x).length + 2 * Q) := by omega
      have h3 : (frame x).length + (2 * Q + j) ≠ (frame x).length + 2 * Q + P + 1 := by omega
      simp only [embed, h1, h2, h3, ↓reduceDIte, ↓reduceIte, Bool.not_false]
    have hs0 : (restOf (embed b y)).getD (2 * Q + P) true = false := by
      rw [hrest_getD (embed b y) (2 * Q + P) (by omega)]
      have h1 : ¬ ((frame x).length + (2 * Q + P) < (frame x).length) := by omega
      have h2 : ¬ ((frame x).length + (2 * Q + P) < (frame x).length + 2 * Q) := by omega
      have h3 : (frame x).length + (2 * Q + P) ≠ (frame x).length + 2 * Q + P + 1 := by omega
      simp only [embed, h1, h2, h3, ↓reduceDIte, ↓reduceIte]
    have hs1 : (restOf (embed b y)).getD (2 * Q + P + 1) true = b := by
      rw [hrest_getD (embed b y) (2 * Q + P + 1) (by omega)]
      have hidx : (⟨(frame x).length + (2 * Q + P + 1), by omega⟩ : Fin W) =
          ⟨(frame x).length + 2 * Q + P + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]
      have h1 : ¬ ((frame x).length + 2 * Q + P + 1 < (frame x).length) := by omega
      have h2 : ¬ ((frame x).length + 2 * Q + P + 1 < (frame x).length + 2 * Q) := by omega
      simp only [embed, h1, h2, ↓reduceDIte, ↓reduceIte]
    simp only [Q₁, Q₂, Q, P] at hlen hy_eq hfl hcn hs0 hs1 ⊢
    rw [hlen, hy_eq, hfl, hcn, hs0, hs1]
    cases b <;> simp
  rw [hsum_img, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hprep_embed, hver_embed]
  have hsum_false :
      (∑ y : Fin Q → Bool,
        if (V₁ (x, (List.ofFn y).take Q₁) && ((List.ofFn y).drop Q₁).all fun c => !c) = true
        then (1 : ℝ) * (1 / 2 : ℝ) ^ P else 0) =
      (1 / 2 : ℝ) ^ P * (acceptCount V₁ x Q₁ : ℝ) := by
    simp only [one_mul, Bool.and_eq_true, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm ((1 / 2 : ℝ) ^ P)]
    congr 1
    exact_mod_cast paddedAcceptCount_eq V₁ x (show Q₁ ≤ Q by omega)
  have hsum_true :
      (∑ y : Fin Q → Bool,
        if (V₂ (x, (List.ofFn y).take Q₂) && ((List.ofFn y).drop Q₂).all fun c => !c) = true
        then (-1 : ℝ) * (1 / 2 : ℝ) ^ P else 0) =
      -((1 / 2 : ℝ) ^ P * (acceptCount V₂ x Q₂ : ℝ)) := by
    simp only [neg_one_mul, Bool.and_eq_true, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_neg]
    rw [mul_comm _ ((1 / 2 : ℝ) ^ P)]
    congr 2
    exact_mod_cast paddedAcceptCount_eq V₂ x (show Q₂ ≤ Q by omega)
  simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
  rw [hsum_false, hsum_true]
  ring

/-- Exact `outQubit` agreement with `evalOutput`: capping at `z = n + gates.length` preserves
`getD · false` on `evalCode`. -/
theorem evalCode_getD_outQubit (xs : List Bool) (gates : List (Op × List ℕ)) (o : ℕ) :
    (evalCode interpretation false xs gates).getD (Reversible.outQubit (xs.length + gates.length) o)
      false = evalOutput xs gates o := by
  unfold Reversible.outQubit evalOutput
  by_cases ho : o ≤ xs.length + gates.length
  · rw [min_eq_right ho]
  · rw [min_eq_left (by omega)]
    have hlen : (evalCode interpretation false xs gates).length = xs.length + gates.length := by
      clear ho
      induction gates using List.reverseRecOn with
      | nil => simp
      | append_singleton gs g ih =>
        rw [evalCode_append_singleton]
        simp only [List.length_append, List.length_singleton, ih]
        omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end Papers.arxiv_2108_11454
