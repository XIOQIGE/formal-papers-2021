module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farid Shahandeh, "Quantum computational
   advantage implies contextuality", arXiv:2112.00024, https://arxiv.org/abs/2112.00024.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00024.WeakSimulation
public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.BPP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial

/-!
# Polynomial-Time `BPP` Simulation for Locally Factorized Models (`arXiv:2112.00024`)

Building on `WeakSimulation`, this module proves the sound uniform complexity-theoretic theorem
corresponding to `main.tex:344-345, 405-420`:

1. **`DyadicFactorizedModel F N`**: a constant-size locally factorized deterministic dyadic
   ontological model on `Λ_QCS = (Fin w → Fin k₁) × (∏_{i < j} Fin k₂)` reproducing the
   acceptance probability `F.acceptProb x` of a `Cslib.Quantum.UniformCircuitFamily` `F` for all
   inputs `x` of length `> N`.
2. **`mem_BPP_of_dyadicFactorizedModel`**: if `F` decides a decision problem `A` with `BQP`
   bounded error (`≥ 2/3` / `≤ 1/3`) and admits a `DyadicFactorizedModel F N`, then
   `A ∈ Cslib.Complexity.BPP enc` (patching the finite `n ≤ N` prefix via finite-table lookup).
3. **`no_dyadicFactorizedModel_of_not_mem_BPP`**: sound contrapositive (`main.tex:419-420`)
   showing that any problem `A ∈ BQP enc \ BPP enc` precludes a `DyadicFactorizedModel F N` for
   every deciding family `F` and cutoff `N`.
4. **`dyadicFactorizedModel_nonvacuity`**: concrete joint non-vacuity witness on a 2-qubit CNOT
   uniform circuit family deciding `x₀ ⊕ x₁`, with genuinely stochastic initial sampling (`b = 1`)
   and genuine population of the pairwise nonlocal coordinate (`pairState (0, 1) = 1 ≠ 0`).

## Main definitions

* `Papers.arxiv_2112_00024.factorizedStepCode`
* `Papers.arxiv_2112_00024.DyadicFactorizedModel`
* `Papers.arxiv_2112_00024.xorCnotFamily`
* `Papers.arxiv_2112_00024.xorCnotModel`

## Main results

* `Papers.arxiv_2112_00024.mem_BPP_of_dyadicFactorizedModel`
* `Papers.arxiv_2112_00024.no_dyadicFactorizedModel_of_not_mem_BPP`
* `Papers.arxiv_2112_00024.dyadicFactorizedModel_nonvacuity`
-/

public section

namespace Papers.arxiv_2112_00024

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM Finset

private lemma list_getD_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- Deterministic coordinate update on `FactorizedOnticState w (Fin k₁) (Fin k₂)` for a single
`Cslib.Quantum.GateCode` gate, modifying only the local and pairwise coordinates on its wires. -/
def factorizedStepCode {k₁ k₂ w : ℕ}
    (updateH : Fin k₁ → Fin k₁)
    (updateNot : Fin k₁ → Fin k₁)
    (updateCnot : Fin k₁ × Fin k₁ × Fin k₂ → Fin k₁ × Fin k₁ × Fin k₂)
    (updateToffoli :
      (Fin k₁ × Fin k₁ × Fin k₁) × (Fin k₂ × Fin k₂ × Fin k₂) →
        (Fin k₁ × Fin k₁ × Fin k₁) × (Fin k₂ × Fin k₂ × Fin k₂))
    (s : FactorizedOnticState w (Fin k₁) (Fin k₂)) (g : GateCode) :
    FactorizedOnticState w (Fin k₁) (Fin k₂) :=
  match g with
  | (true, t, []) =>
    if ht : t < w then
      ⟨Function.update s.localState ⟨t, ht⟩ (updateH (s.localState ⟨t, ht⟩)), s.pairState⟩
    else s
  | (false, t, []) =>
    if ht : t < w then
      ⟨Function.update s.localState ⟨t, ht⟩ (updateNot (s.localState ⟨t, ht⟩)), s.pairState⟩
    else s
  | (false, t, [c]) =>
    if h : c < w ∧ t < w ∧ c ≠ t then
      let ic : Fin w := ⟨c, h.1⟩
      let it : Fin w := ⟨t, h.2.1⟩
      let p := orderedPair ic it (by simp [ic, it, Fin.ext_iff, h.2.2])
      let out := updateCnot (s.localState ic, s.localState it, s.pairState p)
      ⟨Function.update (Function.update s.localState ic out.1) it out.2.1,
        Function.update s.pairState p out.2.2⟩
    else s
  | (false, t, [c₁, c₂]) =>
    if h : c₁ < w ∧ c₂ < w ∧ t < w ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t then
      let i1 : Fin w := ⟨c₁, h.1⟩
      let i2 : Fin w := ⟨c₂, h.2.1⟩
      let it : Fin w := ⟨t, h.2.2.1⟩
      let p12 := orderedPair i1 i2 (by simp [i1, i2, Fin.ext_iff, h.2.2.2.1])
      let p1t := orderedPair i1 it (by simp [i1, it, Fin.ext_iff, h.2.2.2.2.1])
      let p2t := orderedPair i2 it (by simp [i2, it, Fin.ext_iff, h.2.2.2.2.2])
      let out := updateToffoli
        ((s.localState i1, s.localState i2, s.localState it),
          (s.pairState p12, s.pairState p1t, s.pairState p2t))
      ⟨Function.update (Function.update (Function.update s.localState i1 out.1.1)
          i2 out.1.2.1) it out.1.2.2,
        Function.update (Function.update (Function.update s.pairState p12 out.2.1)
          p1t out.2.2.1) p2t out.2.2.2⟩
    else s
  | _ => s

/-- A **constant-size locally factorized deterministic dyadic ontological model** for a
`Cslib.Quantum.UniformCircuitFamily` `F` on `Λ_QCS = (Fin w → Fin k₁) × (∏_{i < j} Fin k₂)`
valid for all inputs of length `> N` (`main.tex:344-345, 362-420`). -/
structure DyadicFactorizedModel (F : UniformCircuitFamily) (N : ℕ) where
  /-- Constant cardinality of each single-qubit local ontic space `Λ^{(i)} = Fin k₁`. -/
  k₁ : ℕ
  /-- Constant cardinality of each pairwise nonlocal ontic space `Λ_nl^{(ij)} = Fin k₂`. -/
  k₂ : ℕ
  hk₁ : 0 < k₁
  hk₂ : 0 < k₂
  /-- Constant number of uniform random bits per qubit for Step 1.a (`main.tex:386`). -/
  initBits : ℕ
  /-- Constant number of uniform random bits for Step 4 qubit-`0` readout (`main.tex:400`). -/
  readoutBits : ℕ
  /-- Dyadic sampler `μ₀^{(i)}` mapping `(inputBit, coinBits)` to `Fin k₁`. -/
  initSample : Bool → (Fin initBits → Bool) → Fin k₁
  /-- Deterministic update for Hadamard on a single wire. -/
  updateH : Fin k₁ → Fin k₁
  /-- Deterministic update for NOT on a single wire. -/
  updateNot : Fin k₁ → Fin k₁
  /-- Deterministic update for CNOT on `(control, target, pair_{control,target})`. -/
  updateCnot : Fin k₁ × Fin k₁ × Fin k₂ → Fin k₁ × Fin k₁ × Fin k₂
  /-- Deterministic update for Toffoli on `((c₁, c₂, t), (pair_{c₁,c₂}, pair_{c₁,t}, pair_{c₂,t}))`,
  staying strictly within the `O(w^2)` pairwise space `Λ_QCS`. -/
  updateToffoli :
    (Fin k₁ × Fin k₁ × Fin k₁) × (Fin k₂ × Fin k₂ × Fin k₂) →
      (Fin k₁ × Fin k₁ × Fin k₁) × (Fin k₂ × Fin k₂ × Fin k₂)
  /-- Dyadic readout sampler `ξ^{(0)}` on final qubit `0`'s local ontic state. -/
  readoutSample : Fin k₁ → (Fin readoutBits → Bool) → Bool
  /-- Exact reproduction of `F.acceptProb x` for all inputs `x` with `x.length > N`
  (`main.tex:345, 402`). -/
  reproduces : ∀ x : List Bool, N < x.length →
    let w := F.width x.length
    let step := factorizedStepCode (w := w) updateH updateNot updateCnot updateToffoli
    let run : (Fin w → Fin initBits → Bool) × (Fin readoutBits → Bool) → Bool := fun uv =>
      let s0 : FactorizedOnticState w (Fin k₁) (Fin k₂) :=
        ⟨fun i => initSample (inputState w x i) (uv.1 i), fun _ => ⟨0, hk₂⟩⟩
      let sD := (F.gates x.length).foldl step s0
      readoutSample (sD.localState ⟨0, F.width_pos x.length⟩) uv.2
    ((Finset.univ.filter fun uv => run uv = true).card : ℝ) /
      (2 : ℝ) ^ (w * initBits + readoutBits) = F.acceptProb x

namespace DyadicFactorizedModel

variable {F : UniformCircuitFamily} {N : ℕ} (M : DyadicFactorizedModel F N)

/-- Functional gate step of `M`. -/
abbrev stepCode (w : ℕ) : FactorizedOnticState w (Fin M.k₁) (Fin M.k₂) → GateCode →
    FactorizedOnticState w (Fin M.k₁) (Fin M.k₂) :=
  factorizedStepCode M.updateH M.updateNot M.updateCnot M.updateToffoli

private def initSampleNat (bit : Bool) (code : ℕ) : ℕ :=
  if code < 2 ^ M.initBits then (M.initSample bit (natToFinBits M.initBits code)).1 else 0

private lemma initSampleNat_lt (bit : Bool) (code : ℕ) : M.initSampleNat bit code < M.k₁ := by
  unfold initSampleNat
  split_ifs
  · exact (M.initSample bit _).2
  · exact M.hk₁

private def readoutSampleNat (v code : ℕ) : Bool :=
  if hv : v < M.k₁ then
    if code < 2 ^ M.readoutBits then
      M.readoutSample ⟨v, hv⟩ (natToFinBits M.readoutBits code)
    else false
  else false

private def updateHNat (v : ℕ) : ℕ :=
  if hv : v < M.k₁ then (M.updateH ⟨v, hv⟩).1 else 0

private def updateNotNat (v : ℕ) : ℕ :=
  if hv : v < M.k₁ then (M.updateNot ⟨v, hv⟩).1 else 0

private def updateCnotNat (vc vt vp : ℕ) : ℕ × ℕ × ℕ :=
  if h : vc < M.k₁ ∧ vt < M.k₁ ∧ vp < M.k₂ then
    let out := M.updateCnot (⟨vc, h.1⟩, ⟨vt, h.2.1⟩, ⟨vp, h.2.2⟩)
    (out.1.1, out.2.1.1, out.2.2.1)
  else (0, 0, 0)

private def updateToffoliNat (v1 v2 vt p12 p1t p2t : ℕ) :
    (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  if h : v1 < M.k₁ ∧ v2 < M.k₁ ∧ vt < M.k₁ ∧ p12 < M.k₂ ∧ p1t < M.k₂ ∧ p2t < M.k₂ then
    let out := M.updateToffoli
      ((⟨v1, h.1⟩, ⟨v2, h.2.1⟩, ⟨vt, h.2.2.1⟩),
        (⟨p12, h.2.2.2.1⟩, ⟨p1t, h.2.2.2.2.1⟩, ⟨p2t, h.2.2.2.2.2⟩))
    ((out.1.1.1, out.1.2.1.1, out.1.2.2.1), (out.2.1.1, out.2.2.1.1, out.2.2.2.1))
  else ((0, 0, 0), (0, 0, 0))

private lemma updateHNat_lt (v : ℕ) : M.updateHNat v < M.k₁ := by
  unfold updateHNat
  split_ifs
  · exact (M.updateH _).2
  · exact M.hk₁

private lemma updateNotNat_lt (v : ℕ) : M.updateNotNat v < M.k₁ := by
  unfold updateNotNat
  split_ifs
  · exact (M.updateNot _).2
  · exact M.hk₁

private lemma updateCnotNat_lt (vc vt vp : ℕ) :
    (M.updateCnotNat vc vt vp).1 < M.k₁ ∧
    (M.updateCnotNat vc vt vp).2.1 < M.k₁ ∧
    (M.updateCnotNat vc vt vp).2.2 < M.k₂ := by
  unfold updateCnotNat
  split_ifs
  · exact ⟨(M.updateCnot _).1.2, (M.updateCnot _).2.1.2, (M.updateCnot _).2.2.2⟩
  · exact ⟨M.hk₁, M.hk₁, M.hk₂⟩

private lemma updateToffoliNat_lt (v1 v2 vt p12 p1t p2t : ℕ) :
    (M.updateToffoliNat v1 v2 vt p12 p1t p2t).1.1 < M.k₁ ∧
    (M.updateToffoliNat v1 v2 vt p12 p1t p2t).1.2.1 < M.k₁ ∧
    (M.updateToffoliNat v1 v2 vt p12 p1t p2t).1.2.2 < M.k₁ ∧
    (M.updateToffoliNat v1 v2 vt p12 p1t p2t).2.1 < M.k₂ ∧
    (M.updateToffoliNat v1 v2 vt p12 p1t p2t).2.2.1 < M.k₂ ∧
    (M.updateToffoliNat v1 v2 vt p12 p1t p2t).2.2.2 < M.k₂ := by
  unfold updateToffoliNat
  split_ifs
  · exact ⟨(M.updateToffoli _).1.1.2, (M.updateToffoli _).1.2.1.2, (M.updateToffoli _).1.2.2.2,
      (M.updateToffoli _).2.1.2, (M.updateToffoli _).2.2.1.2, (M.updateToffoli _).2.2.2.2⟩
  · exact ⟨M.hk₁, M.hk₁, M.hk₁, M.hk₂, M.hk₂, M.hk₂⟩

private def toffoliCode (k₁ k₂ v1 v2 vt p12 p1t p2t : ℕ) : ℕ :=
  ((((v1 * k₁ + v2) * k₁ + vt) * k₂ + p12) * k₂ + p1t) * k₂ + p2t

private lemma mixedRadix_lt {a b B R : ℕ} (ha : a < B) (hb : b < R) : a * R + b < B * R := by
  have h1 : (a + 1) * R ≤ B * R := Nat.mul_le_mul_right R ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private lemma mixedRadix_div {a b R : ℕ} (hb : b < R) : (a * R + b) / R = a := by
  have hR : 0 < R := Nat.pos_of_ne_zero (by omega)
  rw [Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt hb, Nat.add_zero]

private lemma mixedRadix_mod {a b R : ℕ} (hb : b < R) : (a * R + b) % R = b := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private def updateToffoliByCode (code : ℕ) : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  if code < M.k₁ * M.k₁ * M.k₁ * M.k₂ * M.k₂ * M.k₂ then
    let p2t := code % M.k₂
    let q1 := code / M.k₂
    let p1t := q1 % M.k₂
    let q2 := q1 / M.k₂
    let p12 := q2 % M.k₂
    let q3 := q2 / M.k₂
    let vt := q3 % M.k₁
    let q4 := q3 / M.k₁
    let v2 := q4 % M.k₁
    let v1 := q4 / M.k₁
    M.updateToffoliNat v1 v2 vt p12 p1t p2t
  else ((0, 0, 0), (0, 0, 0))

private lemma updateToffoliByCode_lt (code : ℕ) :
    (M.updateToffoliByCode code).1.1 < M.k₁ ∧
    (M.updateToffoliByCode code).1.2.1 < M.k₁ ∧
    (M.updateToffoliByCode code).1.2.2 < M.k₁ ∧
    (M.updateToffoliByCode code).2.1 < M.k₂ ∧
    (M.updateToffoliByCode code).2.2.1 < M.k₂ ∧
    (M.updateToffoliByCode code).2.2.2 < M.k₂ := by
  unfold updateToffoliByCode
  split_ifs
  · exact M.updateToffoliNat_lt _ _ _ _ _ _
  · exact ⟨M.hk₁, M.hk₁, M.hk₁, M.hk₂, M.hk₂, M.hk₂⟩

private lemma updateToffoliByCode_toffoliCode {v1 v2 vt p12 p1t p2t : ℕ}
    (hv1 : v1 < M.k₁) (hv2 : v2 < M.k₁) (hvt : vt < M.k₁)
    (hp12 : p12 < M.k₂) (hp1t : p1t < M.k₂) (hp2t : p2t < M.k₂) :
    M.updateToffoliByCode (toffoliCode M.k₁ M.k₂ v1 v2 vt p12 p1t p2t) =
      M.updateToffoliNat v1 v2 vt p12 p1t p2t := by
  have hlt : toffoliCode M.k₁ M.k₂ v1 v2 vt p12 p1t p2t <
      M.k₁ * M.k₁ * M.k₁ * M.k₂ * M.k₂ * M.k₂ :=
    mixedRadix_lt (mixedRadix_lt (mixedRadix_lt (mixedRadix_lt (mixedRadix_lt hv1 hv2) hvt)
      hp12) hp1t) hp2t
  unfold updateToffoliByCode
  rw [ite_eq_left hlt]
  unfold toffoliCode
  dsimp only
  rw [mixedRadix_mod hp2t, mixedRadix_div hp2t, mixedRadix_mod hp1t, mixedRadix_div hp1t,
    mixedRadix_mod hp12, mixedRadix_div hp12, mixedRadix_mod hvt, mixedRadix_div hvt,
    mixedRadix_mod hv2, mixedRadix_div hv2]

/-! ### Modular List-Backed Gate Step and Representation Invariant -/

private def stepListH (w : ℕ) (st : List ℕ × List ℕ) (t : ℕ) (cs : List ℕ) : List ℕ × List ℕ :=
  if cs.length == 0 && decide (t < w) then
    (listSetNat st.1 t (M.updateHNat (st.1.getD t 0)), st.2)
  else st

private def stepListNot (w : ℕ) (st : List ℕ × List ℕ) (t : ℕ) : List ℕ × List ℕ :=
  if decide (t < w) then
    (listSetNat st.1 t (M.updateNotNat (st.1.getD t 0)), st.2)
  else st

private def stepListCnot (w : ℕ) (st : List ℕ × List ℕ) (t : ℕ) (cs : List ℕ) :
    List ℕ × List ℕ :=
  let c := cs.getD 0 0
  if decide (c < w) && decide (t < w) && !(c == t) then
    let pidx := pairFlatIdx w c t
    let out := M.updateCnotNat (st.1.getD c 0) (st.1.getD t 0) (st.2.getD pidx 0)
    (listSetNat (listSetNat st.1 c out.1) t out.2.1, listSetNat st.2 pidx out.2.2)
  else st

private def toffoliCond (w t : ℕ) (cs : List ℕ) : Bool :=
  let c₁ := cs.getD 0 0
  let c₂ := cs.getD 1 0
  decide (c₁ < w) && decide (c₂ < w) && decide (t < w) &&
    !(c₁ == c₂) && !(c₁ == t) && !(c₂ == t)

private def toffoliOut (w : ℕ) (st : List ℕ × List ℕ) (t : ℕ) (cs : List ℕ) :
    (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) :=
  let c₁ := cs.getD 0 0
  let c₂ := cs.getD 1 0
  M.updateToffoliByCode (toffoliCode M.k₁ M.k₂ (st.1.getD c₁ 0) (st.1.getD c₂ 0) (st.1.getD t 0)
    (st.2.getD (pairFlatIdx w c₁ c₂) 0) (st.2.getD (pairFlatIdx w c₁ t) 0)
    (st.2.getD (pairFlatIdx w c₂ t) 0))

private def toffoliUpdateLoc (w : ℕ) (st : List ℕ × List ℕ) (t : ℕ) (cs : List ℕ) : List ℕ :=
  let c₁ := cs.getD 0 0
  let c₂ := cs.getD 1 0
  let o := (M.toffoliOut w st t cs).1
  listSetNat (listSetNat (listSetNat st.1 c₁ o.1) c₂ o.2.1) t o.2.2

private def toffoliUpdatePair (w : ℕ) (st : List ℕ × List ℕ) (t : ℕ) (cs : List ℕ) : List ℕ :=
  let c₁ := cs.getD 0 0
  let c₂ := cs.getD 1 0
  let o := (M.toffoliOut w st t cs).2
  listSetNat (listSetNat (listSetNat st.2 (pairFlatIdx w c₁ c₂) o.1)
    (pairFlatIdx w c₁ t) o.2.1) (pairFlatIdx w c₂ t) o.2.2

private def stepListToffoli (w : ℕ) (st : List ℕ × List ℕ) (t : ℕ) (cs : List ℕ) :
    List ℕ × List ℕ :=
  if toffoliCond w t cs then (M.toffoliUpdateLoc w st t cs, M.toffoliUpdatePair w st t cs)
  else st

private def stepList (w : ℕ) (st : List ℕ × List ℕ) (g : GateCode) : List ℕ × List ℕ :=
  if g.1 then M.stepListH w st g.2.1 g.2.2
  else if g.2.2.length == 0 then M.stepListNot w st g.2.1
  else if g.2.2.length == 1 then M.stepListCnot w st g.2.1 g.2.2
  else if g.2.2.length == 2 then M.stepListToffoli w st g.2.1 g.2.2
  else st

/-- Concrete list-backed verifier for `M` on `(word, randomBits)`. -/
def simWord (x bits : List Bool) : Bool :=
  let w := F.width x.length
  let loc0 : List ℕ :=
    (List.range w).map fun i =>
      M.initSampleNat (x.getD i false) (readBitsNat bits (i * M.initBits) M.initBits)
  let pair0 : List ℕ := List.replicate (w * w) 0
  let finalSt := (F.gates x.length).foldl (M.stepList w) (loc0, pair0)
  M.readoutSampleNat (finalSt.1.getD 0 0) (readBitsNat bits (w * M.initBits) M.readoutBits)

private def StateMatches (w : ℕ) (st : List ℕ × List ℕ)
    (s : FactorizedOnticState w (Fin M.k₁) (Fin M.k₂)) : Prop :=
  st.1.length = w ∧
  (∀ v ∈ st.1, v < M.k₁) ∧
  st.2.length = w * w ∧
  (∀ v ∈ st.2, v < M.k₂) ∧
  (∀ i : Fin w, st.1.getD i.1 0 = (s.localState i).1) ∧
  (∀ p : {p : Fin w × Fin w // p.1 < p.2},
    st.2.getD (pairFlatIdx w p.1.1.1 p.1.2.1) 0 = (s.pairState p).1)

private lemma stepList_preserves_bounds (w : ℕ) (st : List ℕ × List ℕ) (g : GateCode)
    (h1 : st.1.length = w) (h2 : ∀ v ∈ st.1, v < M.k₁)
    (h3 : st.2.length = w * w) (h4 : ∀ v ∈ st.2, v < M.k₂) :
    (M.stepList w st g).1.length = w ∧
    (∀ v ∈ (M.stepList w st g).1, v < M.k₁) ∧
    (M.stepList w st g).2.length = w * w ∧
    (∀ v ∈ (M.stepList w st g).2, v < M.k₂) := by
  unfold stepList
  split_ifs
  · unfold stepListH; split_ifs
    · exact ⟨by rw [listSetNat_length, h1], listSetNat_mem_lt h2 (M.updateHNat_lt _), h3, h4⟩
    · exact ⟨h1, h2, h3, h4⟩
  · unfold stepListNot; split_ifs
    · exact ⟨by rw [listSetNat_length, h1], listSetNat_mem_lt h2 (M.updateNotNat_lt _), h3, h4⟩
    · exact ⟨h1, h2, h3, h4⟩
  · unfold stepListCnot; dsimp only; split_ifs
    · have ho := M.updateCnotNat_lt (st.1.getD (g.2.2.getD 0 0) 0) (st.1.getD g.2.1 0)
        (st.2.getD (pairFlatIdx w (g.2.2.getD 0 0) g.2.1) 0)
      exact ⟨by rw [listSetNat_length, listSetNat_length, h1],
        listSetNat_mem_lt (listSetNat_mem_lt h2 ho.1) ho.2.1,
        by rw [listSetNat_length, h3], listSetNat_mem_lt h4 ho.2.2⟩
    · exact ⟨h1, h2, h3, h4⟩
  · unfold stepListToffoli; split_ifs
    · unfold toffoliUpdateLoc toffoliUpdatePair toffoliOut
      have ho := M.updateToffoliByCode_lt (toffoliCode M.k₁ M.k₂
        (st.1.getD (g.2.2.getD 0 0) 0) (st.1.getD (g.2.2.getD 1 0) 0) (st.1.getD g.2.1 0)
        (st.2.getD (pairFlatIdx w (g.2.2.getD 0 0) (g.2.2.getD 1 0)) 0)
        (st.2.getD (pairFlatIdx w (g.2.2.getD 0 0) g.2.1) 0)
        (st.2.getD (pairFlatIdx w (g.2.2.getD 1 0) g.2.1) 0))
      exact ⟨by rw [listSetNat_length, listSetNat_length, listSetNat_length, h1],
        listSetNat_mem_lt (listSetNat_mem_lt (listSetNat_mem_lt h2 ho.1) ho.2.1) ho.2.2.1,
        by rw [listSetNat_length, listSetNat_length, listSetNat_length, h3],
        listSetNat_mem_lt (listSetNat_mem_lt (listSetNat_mem_lt h4 ho.2.2.2.1) ho.2.2.2.2.1)
          ho.2.2.2.2.2⟩
    · exact ⟨h1, h2, h3, h4⟩
  · exact ⟨h1, h2, h3, h4⟩

private lemma pairFlatIdx_sub_iff {w : ℕ} (q p : {p : Fin w × Fin w // p.1 < p.2}) :
    pairFlatIdx w q.1.1.1 q.1.2.1 = pairFlatIdx w p.1.1.1 p.1.2.1 ↔ q = p := by
  rw [pairFlatIdx_eq_iff q.1.1.2 q.1.2.2 p.1.1.2 p.1.2.2,
    min_eq_left (Nat.le_of_lt q.2), max_eq_right (Nat.le_of_lt q.2),
    min_eq_left (Nat.le_of_lt p.2), max_eq_right (Nat.le_of_lt p.2)]
  exact ⟨fun ⟨a, b⟩ => Subtype.ext (Prod.ext (Fin.ext a) (Fin.ext b)),
    fun hEq => hEq ▸ ⟨rfl, rfl⟩⟩

private lemma stepList_matches (w : ℕ) (st : List ℕ × List ℕ)
    (s : FactorizedOnticState w (Fin M.k₁) (Fin M.k₂)) (g : GateCode)
    (hm : M.StateMatches w st s) :
    M.StateMatches w (M.stepList w st g) (M.stepCode w s g) := by
  rcases hm with ⟨h1, h2, h3, h4, hloc, hpair⟩
  have hb := M.stepList_preserves_bounds w st g h1 h2 h3 h4
  refine ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, ?_⟩
  rcases g with ⟨isH, t, cs⟩
  cases isH
  · match cs with
    | [] =>
      by_cases ht : t < w
      · simp only [stepList, stepListNot, stepCode, factorizedStepCode, Bool.false_eq_true,
          ↓reduceIte, List.length_nil, beq_self_eq_true, decide_eq_true_eq, ht, ↓reduceDIte]
        refine ⟨fun i => ?_, hpair⟩
        rw [listSetNat_getD _ _ _ _ _ (by omega)]
        by_cases hit : i.1 = t
        · have hi : i = ⟨t, ht⟩ := Fin.ext hit; subst hi
          simp only [↓reduceIte, Function.update_self, updateNotNat, hloc ⟨t, ht⟩,
            (s.localState ⟨t, ht⟩).2, ↓reduceDIte]
        · have hi : i ≠ ⟨t, ht⟩ := fun h => hit (congrArg Fin.val h)
          simp only [hit, ↓reduceIte, Function.update_of_ne hi, hloc i]
      · simp only [stepList, stepListNot, stepCode, factorizedStepCode, Bool.false_eq_true,
          ↓reduceIte, List.length_nil, beq_self_eq_true, decide_eq_true_eq, ht, ↓reduceDIte]
        exact ⟨hloc, hpair⟩
    | [c] =>
      by_cases h : c < w ∧ t < w ∧ c ≠ t
      · rcases h with ⟨hc, ht, hne⟩
        simp only [stepList, stepListCnot, stepCode, factorizedStepCode, Bool.false_eq_true,
          ↓reduceIte, List.length_singleton, Nat.reduceBEq, beq_self_eq_true, List.getD_cons_zero,
          Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
          hc, ht, hne, not_false_eq_true, and_self, ↓reduceDIte]
        let ic : Fin w := ⟨c, hc⟩
        let it : Fin w := ⟨t, ht⟩
        let hct : ic ≠ it := by simp [ic, it, Fin.ext_iff, hne]
        let p := orderedPair ic it hct
        have hpidx : pairFlatIdx w c t = pairFlatIdx w p.1.1.1 p.1.2.1 :=
          (orderedPair_flatIdx ic it hct).symm
        have hout : M.updateCnotNat (st.1.getD c 0) (st.1.getD t 0)
            (st.2.getD (pairFlatIdx w c t) 0) =
            let o := M.updateCnot (s.localState ic, s.localState it, s.pairState p)
            (o.1.1, o.2.1.1, o.2.2.1) := by
          rw [hloc ic, hloc it, hpidx, hpair p]
          simp only [updateCnotNat, (s.localState ic).2, (s.localState it).2, (s.pairState p).2,
            and_self, ↓reduceDIte]
        rw [hout]
        refine ⟨fun i => ?_, fun q => ?_⟩
        · rw [listSetNat_getD _ _ _ _ _ (by rw [listSetNat_length, h1]; exact ht)]
          by_cases hit : i.1 = t
          · have hi : i = it := Fin.ext hit; subst hi
            rw [ite_eq_left rfl, Function.update_self]
          · have hi : i ≠ it := fun hEq => hit (congrArg Fin.val hEq)
            rw [ite_eq_right hit, Function.update_of_ne hi, listSetNat_getD _ _ _ _ _ (by omega)]
            by_cases hic : i.1 = c
            · have hi' : i = ic := Fin.ext hic; subst hi'
              rw [ite_eq_left rfl, Function.update_self]
            · have hi' : i ≠ ic := fun hEq => hic (congrArg Fin.val hEq)
              rw [ite_eq_right hic, Function.update_of_ne hi', hloc i]
        · rw [listSetNat_getD _ _ _ _ _ (by rw [h3]; exact pairFlatIdx_lt hc ht)]
          by_cases hqp : q = p
          · subst hqp
            rw [ite_eq_left hpidx.symm, Function.update_self]
          · have hne' : pairFlatIdx w q.1.1.1 q.1.2.1 ≠ pairFlatIdx w c t := by
              rw [hpidx]; exact mt (pairFlatIdx_sub_iff q p).mp hqp
            rw [ite_eq_right hne', Function.update_of_ne hqp, hpair q]
      · have hcond : (decide (c < w) && decide (t < w) && !(c == t)) = false := by
          by_contra htr
          have htr' := Bool.eq_true_of_not_eq_false htr
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            beq_eq_false_iff_ne] at htr'
          exact h ⟨htr'.1.1, htr'.1.2, htr'.2⟩
        simp only [stepList, stepListCnot, stepCode, factorizedStepCode, Bool.false_eq_true,
          ↓reduceIte, List.length_singleton, Nat.reduceBEq, beq_self_eq_true, List.getD_cons_zero,
          hcond, h, ↓reduceDIte]
        exact ⟨hloc, hpair⟩
    | [c₁, c₂] =>
      have hlen2 : ([c₁, c₂] : List ℕ).length = 2 := rfl
      by_cases h : c₁ < w ∧ c₂ < w ∧ t < w ∧ c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
      · rcases h with ⟨h1w, h2w, htw, h12, h1t, h2t⟩
        simp only [stepList, stepListToffoli, toffoliCond, toffoliUpdateLoc, toffoliUpdatePair,
          toffoliOut, stepCode, factorizedStepCode, Bool.false_eq_true, ↓reduceIte, hlen2,
          Nat.reduceBEq, beq_self_eq_true, List.getD_cons_zero, List.getD_cons_succ,
          Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
          h1w, h2w, htw, h12, h1t, h2t, not_false_eq_true, and_self, ↓reduceDIte]
        let i1 : Fin w := ⟨c₁, h1w⟩
        let i2 : Fin w := ⟨c₂, h2w⟩
        let it : Fin w := ⟨t, htw⟩
        let p12 := orderedPair i1 i2 (by simp [i1, i2, Fin.ext_iff, h12])
        let p1t := orderedPair i1 it (by simp [i1, it, Fin.ext_iff, h1t])
        let p2t := orderedPair i2 it (by simp [i2, it, Fin.ext_iff, h2t])
        have hp12 : pairFlatIdx w c₁ c₂ = pairFlatIdx w p12.1.1.1 p12.1.2.1 :=
          (orderedPair_flatIdx i1 i2 _).symm
        have hp1t : pairFlatIdx w c₁ t = pairFlatIdx w p1t.1.1.1 p1t.1.2.1 :=
          (orderedPair_flatIdx i1 it _).symm
        have hp2t : pairFlatIdx w c₂ t = pairFlatIdx w p2t.1.1.1 p2t.1.2.1 :=
          (orderedPair_flatIdx i2 it _).symm
        have hout : M.updateToffoliByCode (toffoliCode M.k₁ M.k₂ (st.1.getD c₁ 0)
            (st.1.getD c₂ 0) (st.1.getD t 0)
            (st.2.getD (pairFlatIdx w c₁ c₂) 0) (st.2.getD (pairFlatIdx w c₁ t) 0)
            (st.2.getD (pairFlatIdx w c₂ t) 0)) =
            let o := M.updateToffoli ((s.localState i1, s.localState i2, s.localState it),
              (s.pairState p12, s.pairState p1t, s.pairState p2t))
            ((o.1.1.1, o.1.2.1.1, o.1.2.2.1), (o.2.1.1, o.2.2.1.1, o.2.2.2.1)) := by
          rw [hloc i1, hloc i2, hloc it, hp12, hp1t, hp2t, hpair p12, hpair p1t, hpair p2t,
            M.updateToffoliByCode_toffoliCode (s.localState i1).2 (s.localState i2).2
              (s.localState it).2 (s.pairState p12).2 (s.pairState p1t).2 (s.pairState p2t).2]
          simp only [updateToffoliNat, (s.localState i1).2, (s.localState i2).2,
            (s.localState it).2, (s.pairState p12).2, (s.pairState p1t).2, (s.pairState p2t).2,
            and_self, ↓reduceDIte]
        rw [hout]
        refine ⟨fun i => ?_, fun q => ?_⟩
        · rw [listSetNat_getD _ _ _ _ _
            (by rw [listSetNat_length, listSetNat_length, h1]; exact htw)]
          by_cases hit : i.1 = t
          · have hi : i = it := Fin.ext hit; subst hi
            rw [ite_eq_left rfl, Function.update_self]
          · have hi : i ≠ it := fun hEq => hit (congrArg Fin.val hEq)
            rw [ite_eq_right hit, Function.update_of_ne hi,
              listSetNat_getD _ _ _ _ _ (by rw [listSetNat_length, h1]; exact h2w)]
            by_cases hi2 : i.1 = c₂
            · have hi' : i = i2 := Fin.ext hi2; subst hi'
              rw [ite_eq_left rfl, Function.update_self]
            · have hi' : i ≠ i2 := fun hEq => hi2 (congrArg Fin.val hEq)
              rw [ite_eq_right hi2, Function.update_of_ne hi', listSetNat_getD _ _ _ _ _ (by omega)]
              by_cases hi1 : i.1 = c₁
              · have hi'' : i = i1 := Fin.ext hi1; subst hi''
                rw [ite_eq_left rfl, Function.update_self]
              · have hi'' : i ≠ i1 := fun hEq => hi1 (congrArg Fin.val hEq)
                rw [ite_eq_right hi1, Function.update_of_ne hi'', hloc i]
        · rw [listSetNat_getD _ _ _ _ _
            (by rw [listSetNat_length, listSetNat_length, h3]; exact pairFlatIdx_lt h2w htw)]
          by_cases hq2t : q = p2t
          · subst hq2t
            rw [ite_eq_left hp2t.symm, Function.update_self]
          · have hne2t : pairFlatIdx w q.1.1.1 q.1.2.1 ≠ pairFlatIdx w c₂ t := by
              rw [hp2t]; exact mt (pairFlatIdx_sub_iff q p2t).mp hq2t
            rw [ite_eq_right hne2t, Function.update_of_ne hq2t,
              listSetNat_getD _ _ _ _ _
                (by rw [listSetNat_length, h3]; exact pairFlatIdx_lt h1w htw)]
            by_cases hq1t : q = p1t
            · subst hq1t
              rw [ite_eq_left hp1t.symm, Function.update_self]
            · have hne1t : pairFlatIdx w q.1.1.1 q.1.2.1 ≠ pairFlatIdx w c₁ t := by
                rw [hp1t]; exact mt (pairFlatIdx_sub_iff q p1t).mp hq1t
              rw [ite_eq_right hne1t, Function.update_of_ne hq1t,
                listSetNat_getD _ _ _ _ _ (by rw [h3]; exact pairFlatIdx_lt h1w h2w)]
              by_cases hq12 : q = p12
              · subst hq12
                rw [ite_eq_left hp12.symm, Function.update_self]
              · have hne12 : pairFlatIdx w q.1.1.1 q.1.2.1 ≠ pairFlatIdx w c₁ c₂ := by
                  rw [hp12]; exact mt (pairFlatIdx_sub_iff q p12).mp hq12
                rw [ite_eq_right hne12, Function.update_of_ne hq12, hpair q]
      · have hcond : toffoliCond w t [c₁, c₂] = false := by
          unfold toffoliCond
          by_contra htr
          have htr' := Bool.eq_true_of_not_eq_false htr
          simp only [List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true,
            decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at htr'
          exact h ⟨htr'.1.1.1.1.1, htr'.1.1.1.1.2, htr'.1.1.1.2, htr'.1.1.2, htr'.1.2, htr'.2⟩
        simp only [stepList, stepListToffoli, stepCode, factorizedStepCode, Bool.false_eq_true,
          ↓reduceIte, hlen2, Nat.reduceBEq, beq_self_eq_true, hcond, h, ↓reduceDIte]
        exact ⟨hloc, hpair⟩
    | _ :: _ :: _ :: rest =>
      have hne0 : ((rest.length + 1 + 1 + 1) == 0) = false := by simp
      have hne1 : ((rest.length + 1 + 1 + 1) == 1) = false := by simp
      have hne2 : ((rest.length + 1 + 1 + 1) == 2) = false := by simp
      simp only [stepList, stepCode, factorizedStepCode, Bool.false_eq_true, ↓reduceIte,
        List.length_cons, hne0, hne1, hne2]
      exact ⟨hloc, hpair⟩
  · match cs with
    | [] =>
      by_cases ht : t < w
      · simp only [stepList, stepListH, stepCode, factorizedStepCode, ↓reduceIte, List.length_nil,
          beq_self_eq_true, Bool.true_and, decide_eq_true_eq, ht, ↓reduceDIte]
        refine ⟨fun i => ?_, hpair⟩
        rw [listSetNat_getD _ _ _ _ _ (by omega)]
        by_cases hit : i.1 = t
        · have hi : i = ⟨t, ht⟩ := Fin.ext hit; subst hi
          simp only [↓reduceIte, Function.update_self, updateHNat, hloc ⟨t, ht⟩,
            (s.localState ⟨t, ht⟩).2, ↓reduceDIte]
        · have hi : i ≠ ⟨t, ht⟩ := fun h => hit (congrArg Fin.val h)
          simp only [hit, ↓reduceIte, Function.update_of_ne hi, hloc i]
      · simp only [stepList, stepListH, stepCode, factorizedStepCode, ↓reduceIte, List.length_nil,
          beq_self_eq_true, Bool.true_and, decide_eq_true_eq, ht, ↓reduceDIte]
        exact ⟨hloc, hpair⟩
    | _ :: rest =>
      have hne0 : ((rest.length + 1) == 0) = false := by simp
      simp only [stepList, stepListH, stepCode, factorizedStepCode, ↓reduceIte, List.length_cons,
        hne0, Bool.false_and, Bool.false_eq_true]
      exact ⟨hloc, hpair⟩

private lemma simWord_eq_run (x bits : List Bool) :
    M.simWord x bits =
      let w := F.width x.length
      let u : Fin w → Fin M.initBits → Bool := fun i j =>
        bits.getD (i.1 * M.initBits + j.1) false
      let v : Fin M.readoutBits → Bool := fun j =>
        bits.getD (w * M.initBits + j.1) false
      let s0 : FactorizedOnticState w (Fin M.k₁) (Fin M.k₂) :=
        ⟨fun i => M.initSample (inputState w x i) (u i), fun _ => ⟨0, M.hk₂⟩⟩
      let sD := (F.gates x.length).foldl (M.stepCode w) s0
      M.readoutSample (sD.localState ⟨0, F.width_pos x.length⟩) v := by
  dsimp only [simWord]
  set w := F.width x.length
  let u : Fin w → Fin M.initBits → Bool := fun i j => bits.getD (i.1 * M.initBits + j.1) false
  let v : Fin M.readoutBits → Bool := fun j => bits.getD (w * M.initBits + j.1) false
  let s0 : FactorizedOnticState w (Fin M.k₁) (Fin M.k₂) :=
    ⟨fun i => M.initSample (inputState w x i) (u i), fun _ => ⟨0, M.hk₂⟩⟩
  let loc0 : List ℕ := (List.range w).map fun i =>
    M.initSampleNat (x.getD i false) (readBitsNat bits (i * M.initBits) M.initBits)
  let pair0 : List ℕ := List.replicate (w * w) 0
  have hinit : M.StateMatches w (loc0, pair0) s0 := by
    refine ⟨by simp [loc0], ?_, by simp [pair0], ?_, ?_, ?_⟩
    · intro val hval
      simp only [loc0, List.mem_map, List.mem_range] at hval
      rcases hval with ⟨i, _, rfl⟩
      exact M.initSampleNat_lt _ _
    · intro val hval
      simp only [pair0, List.mem_replicate] at hval
      rw [hval.2]
      exact M.hk₂
    · intro i
      have hlen : i.1 < loc0.length := by simp [loc0]
      rw [list_getD_of_lt _ _ _ hlen]
      simp only [loc0, List.getElem_map, List.getElem_range, initSampleNat]
      rw [ite_eq_left (readBitsNat_lt bits (i.1 * M.initBits) M.initBits),
        readBitsNat_eq_finBitsToNat, natToFinBits_finBitsToNat]
      rfl
    · intro p
      have hlen : pairFlatIdx w p.1.1.1 p.1.2.1 < pair0.length := by
        simp only [pair0, List.length_replicate]
        exact pairFlatIdx_lt p.1.1.2 p.1.2.2
      rw [list_getD_of_lt _ _ _ hlen]
      simp [pair0, s0]
  have hfold : ∀ (gs : List GateCode) (st : List ℕ × List ℕ)
      (s : FactorizedOnticState w (Fin M.k₁) (Fin M.k₂)),
      M.StateMatches w st s →
        M.StateMatches w (gs.foldl (M.stepList w) st) (gs.foldl (M.stepCode w) s) := by
    intro gs
    induction gs with
    | nil => intro st s h; exact h
    | cons g gs ih => intro st s h; exact ih _ _ (M.stepList_matches w st s g h)
  have hfinal := hfold (F.gates x.length) (loc0, pair0) s0 hinit
  have h0 : ((F.gates x.length).foldl (M.stepList w) (loc0, pair0)).1.getD 0 0 =
      (((F.gates x.length).foldl (M.stepCode w) s0).localState ⟨0, F.width_pos x.length⟩).1 :=
    hfinal.2.2.2.2.1 ⟨0, F.width_pos x.length⟩
  change M.readoutSampleNat (((F.gates x.length).foldl (M.stepList w) (loc0, pair0)).1.getD 0 0)
      (readBitsNat bits (w * M.initBits) M.readoutBits) = _
  rw [readoutSampleNat, h0]
  have hlt1 : (((F.gates x.length).foldl (M.stepCode w) s0).localState
      ⟨0, F.width_pos x.length⟩).1 < M.k₁ :=
    (((F.gates x.length).foldl (M.stepCode w) s0).localState ⟨0, F.width_pos x.length⟩).2
  rw [dite_eq_left hlt1, ite_eq_left (readBitsNat_lt bits (w * M.initBits) M.readoutBits),
    readBitsNat_eq_finBitsToNat, natToFinBits_finBitsToNat]

private lemma simWord_depends_on_prefix (x bits₁ bits₂ : List Bool)
    (h : ∀ j < F.width x.length * M.initBits + M.readoutBits,
      bits₁.getD j false = bits₂.getD j false) :
    M.simWord x bits₁ = M.simWord x bits₂ := by
  rw [M.simWord_eq_run, M.simWord_eq_run]
  dsimp only
  have hu : ∀ i : Fin (F.width x.length),
      (fun j : Fin M.initBits => bits₁.getD (i.1 * M.initBits + j.1) false) =
      fun j => bits₂.getD (i.1 * M.initBits + j.1) false := fun i => by
    funext j
    have hlt : i.1 * M.initBits + j.1 < F.width x.length * M.initBits + M.readoutBits := by
      have hmul : (i.1 + 1) * M.initBits ≤ F.width x.length * M.initBits :=
        Nat.mul_le_mul_right M.initBits i.2
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hj : j.1 < M.initBits := j.2
      omega
    exact h _ hlt
  have hv : (fun j : Fin M.readoutBits =>
      bits₁.getD (F.width x.length * M.initBits + j.1) false) =
      fun j => bits₂.getD (F.width x.length * M.initBits + j.1) false := by
    funext j
    exact h _ (Nat.add_lt_add_left j.2 _)
  simp_rw [hu]
  rw [hv]

/-! ### Polynomial-Time Certificates for `simWord` -/

private lemma computableInPolyTime_initSampleNat :
    ComputableInPolyTime (fun p : Bool × ℕ => M.initSampleNat p.1 p.2)
      (encPair encBool encUnary) encUnary :=
  computableInPolyTime_of_bounded_nat_param encBool encUnary (2 ^ M.initBits) M.initSampleNat
    (fun _ => 0) (ComputableInPolyTime.const 0)
    (fun i _ => ComputableInPolyTime.of_finite (fun b : Bool => M.initSampleNat b i))
    (fun b n hn => by simp [initSampleNat, Nat.not_lt.mpr hn])

private lemma computableInPolyTime_readoutSampleNat :
    ComputableInPolyTime (fun p : ℕ × ℕ => M.readoutSampleNat p.1 p.2)
      (encPair encUnary encUnary) encBool :=
  computableInPolyTime_of_bounded_nat_param encUnary encBool (2 ^ M.readoutBits)
    M.readoutSampleNat (fun _ => false) (ComputableInPolyTime.const false)
    (fun c _ => computableInPolyTime_of_bounded_nat encBool M.k₁ (fun v => M.readoutSampleNat v c)
      false (fun v hv => by simp [readoutSampleNat, Nat.not_lt.mpr hv]))
    (fun v c hc => by simp [readoutSampleNat, Nat.not_lt.mpr hc])

private lemma computableInPolyTime_updateHNat :
    ComputableInPolyTime M.updateHNat encUnary encUnary :=
  computableInPolyTime_of_bounded_nat encUnary M.k₁ M.updateHNat 0
    (fun v hv => by simp [updateHNat, Nat.not_lt.mpr hv])

private lemma computableInPolyTime_updateNotNat :
    ComputableInPolyTime M.updateNotNat encUnary encUnary :=
  computableInPolyTime_of_bounded_nat encUnary M.k₁ M.updateNotNat 0
    (fun v hv => by simp [updateNotNat, Nat.not_lt.mpr hv])

private lemma computableInPolyTime_updateCnotNat :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => M.updateCnotNat p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encUnary)
      (encPair encUnary (encPair encUnary encUnary)) := by
  let encOut := encPair encUnary (encPair encUnary encUnary)
  refine computableInPolyTime_of_bounded_nat_param (encPair encUnary encUnary) encOut M.k₂
    (fun q vp => M.updateCnotNat q.1 q.2 vp) (fun _ => (0, 0, 0))
    (ComputableInPolyTime.const (0, 0, 0)) (fun vp _ => ?_)
    (fun _ vp hvp => by simp [updateCnotNat, Nat.not_lt.mpr hvp])
  refine computableInPolyTime_of_bounded_nat_param encUnary encOut M.k₁
    (fun vc vt => M.updateCnotNat vc vt vp) (fun _ => (0, 0, 0))
    (ComputableInPolyTime.const (0, 0, 0)) (fun vt _ => ?_)
    (fun _ vt hvt => by simp [updateCnotNat, Nat.not_lt.mpr hvt])
  exact computableInPolyTime_of_bounded_nat encOut M.k₁ (fun vc => M.updateCnotNat vc vt vp)
    (0, 0, 0) (fun vc hvc => by simp [updateCnotNat, Nat.not_lt.mpr hvc])

private abbrev encTriple : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

private lemma computableInPolyTime_updateToffoliByCode :
    ComputableInPolyTime M.updateToffoliByCode encUnary (encPair encTriple encTriple) :=
  computableInPolyTime_of_bounded_nat (encPair encTriple encTriple)
    (M.k₁ * M.k₁ * M.k₁ * M.k₂ * M.k₂ * M.k₂) M.updateToffoliByCode ((0, 0, 0), (0, 0, 0))
    (fun code hcode => by simp [updateToffoliByCode, Nat.not_lt.mpr hcode])

private abbrev StepIn := (ℕ × (List ℕ × List ℕ)) × GateCode

private abbrev encSt : (List ℕ × List ℕ) ↪ List Bool :=
  encPair (encList encUnary) (encList encUnary)

private abbrev encStepIn : StepIn ↪ List Bool :=
  encPair (encPair encUnary encSt) encGateCode

private lemma polyStepW : ComputableInPolyTime (fun p : StepIn => p.1.1) encStepIn encUnary :=
  (ComputableInPolyTime.fst encUnary encSt).comp (ComputableInPolyTime.fst _ encGateCode)

private lemma polyStepSt : ComputableInPolyTime (fun p : StepIn => p.1.2) encStepIn encSt :=
  (ComputableInPolyTime.snd encUnary encSt).comp (ComputableInPolyTime.fst _ encGateCode)

private lemma polyStepLoc :
    ComputableInPolyTime (fun p : StepIn => p.1.2.1) encStepIn (encList encUnary) :=
  (ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp polyStepSt

private lemma polyStepPair :
    ComputableInPolyTime (fun p : StepIn => p.1.2.2) encStepIn (encList encUnary) :=
  (ComputableInPolyTime.snd (encList encUnary) (encList encUnary)).comp polyStepSt

private lemma polyStepT : ComputableInPolyTime (fun p : StepIn => p.2.2.1) encStepIn encUnary :=
  (ComputableInPolyTime.fst encUnary _).comp
    ((ComputableInPolyTime.snd encBool _).comp (ComputableInPolyTime.snd _ encGateCode))

private lemma polyStepCs :
    ComputableInPolyTime (fun p : StepIn => p.2.2.2) encStepIn (encList encUnary) :=
  (ComputableInPolyTime.snd encUnary _).comp
    ((ComputableInPolyTime.snd encBool _).comp (ComputableInPolyTime.snd _ encGateCode))

private lemma polyStepC0 :
    ComputableInPolyTime (fun p : StepIn => p.2.2.2.getD 0 0) encStepIn encUnary :=
  ComputableInPolyTime.listGetDWithInput polyStepCs (ComputableInPolyTime.const 0) 0

private lemma polyStepC1 :
    ComputableInPolyTime (fun p : StepIn => p.2.2.2.getD 1 0) encStepIn encUnary :=
  ComputableInPolyTime.listGetDWithInput polyStepCs (ComputableInPolyTime.const 1) 0

private lemma computableInPolyTime_stepListH :
    ComputableInPolyTime (fun p : StepIn => M.stepListH p.1.1 p.1.2 p.2.2.1 p.2.2.2)
      encStepIn encSt := by
  unfold stepListH
  have h1 := ComputableInPolyTime.unary_beq
    ((ComputableInPolyTime.length_list encUnary).comp polyStepCs) (ComputableInPolyTime.const 0)
  have h2 := ComputableInPolyTime.unary_lt.comp (polyStepT.prod polyStepW)
  have hnewLoc := computableInPolyTime_listSetNat polyStepLoc polyStepT
    (M.computableInPolyTime_updateHNat.comp
      (ComputableInPolyTime.listGetDWithInput polyStepLoc polyStepT 0))
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.bool_and.comp (h1.prod h2))
    (hnewLoc.prod polyStepPair) polyStepSt

private lemma computableInPolyTime_stepListNot :
    ComputableInPolyTime (fun p : StepIn => M.stepListNot p.1.1 p.1.2 p.2.2.1)
      encStepIn encSt := by
  unfold stepListNot
  have hcond := ComputableInPolyTime.unary_lt.comp (polyStepT.prod polyStepW)
  have hnewLoc := computableInPolyTime_listSetNat polyStepLoc polyStepT
    (M.computableInPolyTime_updateNotNat.comp
      (ComputableInPolyTime.listGetDWithInput polyStepLoc polyStepT 0))
  exact ComputableInPolyTime.ite' hcond (hnewLoc.prod polyStepPair) polyStepSt

private lemma computableInPolyTime_stepListCnot :
    ComputableInPolyTime (fun p : StepIn => M.stepListCnot p.1.1 p.1.2 p.2.2.1 p.2.2.2)
      encStepIn encSt := by
  unfold stepListCnot
  have hpidx := computableInPolyTime_pairFlatIdx polyStepW polyStepC0 polyStepT
  have hout := M.computableInPolyTime_updateCnotNat.comp
    (((ComputableInPolyTime.listGetDWithInput polyStepLoc polyStepC0 0).prod
      (ComputableInPolyTime.listGetDWithInput polyStepLoc polyStepT 0)).prod
      (ComputableInPolyTime.listGetDWithInput polyStepPair hpidx 0))
  have hnewLoc := computableInPolyTime_listSetNat
    (computableInPolyTime_listSetNat polyStepLoc polyStepC0
      ((ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hout))
    polyStepT ((ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hout))
  have hnewPair := computableInPolyTime_listSetNat polyStepPair hpidx
    ((ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hout))
  have h1 := ComputableInPolyTime.unary_lt.comp (polyStepC0.prod polyStepW)
  have h2 := ComputableInPolyTime.unary_lt.comp (polyStepT.prod polyStepW)
  have h3 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.unary_beq polyStepC0 polyStepT)
  have hcond := ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)
  exact ComputableInPolyTime.ite' hcond (hnewLoc.prod hnewPair) polyStepSt

private lemma computableInPolyTime_toffoliCond :
    ComputableInPolyTime (fun p : StepIn => toffoliCond p.1.1 p.2.2.1 p.2.2.2)
      encStepIn encBool := by
  unfold toffoliCond
  have b1 := ComputableInPolyTime.unary_lt.comp (polyStepC0.prod polyStepW)
  have b2 := ComputableInPolyTime.unary_lt.comp (polyStepC1.prod polyStepW)
  have b3 := ComputableInPolyTime.unary_lt.comp (polyStepT.prod polyStepW)
  have b4 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.unary_beq polyStepC0 polyStepC1)
  have b5 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.unary_beq polyStepC0 polyStepT)
  have b6 := ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.unary_beq polyStepC1 polyStepT)
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp
      ((ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (b1.prod b2)).prod b3)).prod b4)).prod b5)).prod b6)

private lemma computableInPolyTime_toffoliOut :
    ComputableInPolyTime (fun p : StepIn => M.toffoliOut p.1.1 p.1.2 p.2.2.1 p.2.2.2)
      encStepIn (encPair encTriple encTriple) := by
  unfold toffoliOut toffoliCode
  have hv1 := ComputableInPolyTime.listGetDWithInput polyStepLoc polyStepC0 0
  have hv2 := ComputableInPolyTime.listGetDWithInput polyStepLoc polyStepC1 0
  have hvt := ComputableInPolyTime.listGetDWithInput polyStepLoc polyStepT 0
  have hp12 := ComputableInPolyTime.listGetDWithInput polyStepPair
    (computableInPolyTime_pairFlatIdx polyStepW polyStepC0 polyStepC1) 0
  have hp1t := ComputableInPolyTime.listGetDWithInput polyStepPair
    (computableInPolyTime_pairFlatIdx polyStepW polyStepC0 polyStepT) 0
  have hp2t := ComputableInPolyTime.listGetDWithInput polyStepPair
    (computableInPolyTime_pairFlatIdx polyStepW polyStepC1 polyStepT) 0
  have hk1 : ComputableInPolyTime (fun _ : StepIn => M.k₁) encStepIn encUnary :=
    ComputableInPolyTime.const M.k₁
  have hk2 : ComputableInPolyTime (fun _ : StepIn => M.k₂) encStepIn encUnary :=
    ComputableInPolyTime.const M.k₂
  have c1 := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hv1 hk1) hv2
  have c2 := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' c1 hk1) hvt
  have c3 := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' c2 hk2) hp12
  have c4 := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' c3 hk2) hp1t
  have c5 := ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' c4 hk2) hp2t
  exact M.computableInPolyTime_updateToffoliByCode.comp c5

private lemma computableInPolyTime_toffoliUpdateLoc :
    ComputableInPolyTime (fun p : StepIn => M.toffoliUpdateLoc p.1.1 p.1.2 p.2.2.1 p.2.2.2)
      encStepIn (encList encUnary) := by
  unfold toffoliUpdateLoc
  have ho1 := (ComputableInPolyTime.fst encTriple encTriple).comp M.computableInPolyTime_toffoliOut
  exact computableInPolyTime_listSetNat
    (computableInPolyTime_listSetNat
      (computableInPolyTime_listSetNat polyStepLoc polyStepC0
        ((ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp ho1))
      polyStepC1 ((ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp ho1)))
    polyStepT ((ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp ho1))

private lemma computableInPolyTime_toffoliUpdatePair :
    ComputableInPolyTime (fun p : StepIn => M.toffoliUpdatePair p.1.1 p.1.2 p.2.2.1 p.2.2.2)
      encStepIn (encList encUnary) := by
  unfold toffoliUpdatePair
  have hp12 := computableInPolyTime_pairFlatIdx polyStepW polyStepC0 polyStepC1
  have hp1t := computableInPolyTime_pairFlatIdx polyStepW polyStepC0 polyStepT
  have hp2t := computableInPolyTime_pairFlatIdx polyStepW polyStepC1 polyStepT
  have ho2 := (ComputableInPolyTime.snd encTriple encTriple).comp M.computableInPolyTime_toffoliOut
  exact computableInPolyTime_listSetNat
    (computableInPolyTime_listSetNat
      (computableInPolyTime_listSetNat polyStepPair hp12
        ((ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp ho2))
      hp1t ((ComputableInPolyTime.fst encUnary encUnary).comp
        ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp ho2)))
    hp2t ((ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp ho2))

private lemma computableInPolyTime_stepListToffoli :
    ComputableInPolyTime (fun p : StepIn => M.stepListToffoli p.1.1 p.1.2 p.2.2.1 p.2.2.2)
      encStepIn encSt :=
  ComputableInPolyTime.ite' computableInPolyTime_toffoliCond
    (M.computableInPolyTime_toffoliUpdateLoc.prod M.computableInPolyTime_toffoliUpdatePair)
    polyStepSt

private lemma computableInPolyTime_stepList :
    ComputableInPolyTime (fun p : StepIn => M.stepList p.1.1 p.1.2 p.2) encStepIn encSt := by
  unfold stepList
  have hisH : ComputableInPolyTime (fun p : StepIn => p.2.1) encStepIn encBool :=
    (ComputableInPolyTime.fst encBool _).comp (ComputableInPolyTime.snd _ encGateCode)
  have hlen : ComputableInPolyTime (fun p : StepIn => p.2.2.2.length) encStepIn encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp polyStepCs
  have hc0 := ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 0)
  have hc1 := ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 1)
  have hc2 := ComputableInPolyTime.unary_beq hlen (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.ite' hisH M.computableInPolyTime_stepListH
    (ComputableInPolyTime.ite' hc0 M.computableInPolyTime_stepListNot
      (ComputableInPolyTime.ite' hc1 M.computableInPolyTime_stepListCnot
        (ComputableInPolyTime.ite' hc2 M.computableInPolyTime_stepListToffoli polyStepSt)))

private lemma computableInPolyTime_simWord :
    ComputableInPolyTime (fun p : List Bool × List Bool => M.simWord p.1 p.2)
      (encPair encBits encBits) encBool := by
  let encIn := encPair encBits encBits
  have hx := ComputableInPolyTime.fst encBits encBits
  have hbits := ComputableInPolyTime.snd encBits encBits
  have hn := ComputableInPolyTime.length_bits.comp hx
  have hw := F.computableInPolyTime_width.comp hn
  have hgates := F.computableInPolyTime_gates.comp hn
  have hloc0 : ComputableInPolyTime (fun p : List Bool × List Bool =>
      (List.range (F.width p.1.length)).map fun i =>
        M.initSampleNat (p.1.getD i false) (readBitsNat p.2 (i * M.initBits) M.initBits))
      encIn (encList encUnary) := by
    have hrange := ComputableInPolyTime.range.comp hw
    have hq1 := hx.comp (ComputableInPolyTime.fst encIn encUnary)
    have hq2 := hbits.comp (ComputableInPolyTime.fst encIn encUnary)
    have hi := ComputableInPolyTime.snd encIn encUnary
    have hbit := ComputableInPolyTime.bitsGetDWithInput hq1 hi false
    have hstart := ComputableInPolyTime.unary_mul' hi (ComputableInPolyTime.const M.initBits)
    have hcode := (computableInPolyTime_readBitsNat M.initBits).comp (hq2.prod hstart)
    exact ComputableInPolyTime.mapWith
      (M.computableInPolyTime_initSampleNat.comp (hbit.prod hcode)) ComputableInPolyTime.id' hrange
  have hpair0 : ComputableInPolyTime (fun p : List Bool × List Bool =>
      List.replicate (F.width p.1.length * F.width p.1.length) 0) encIn (encList encUnary) :=
    ComputableInPolyTime.replicate (ComputableInPolyTime.unary_mul' hw hw)
      (ComputableInPolyTime.const (encOut := encUnary) 0)
  have hwPoly := hw.polyBounded
  let B : List Bool × List Bool → ℕ := fun p =>
    2 * (F.width p.1.length * (2 * M.k₁ + 1)) + 1 +
      (F.width p.1.length * F.width p.1.length) * (2 * M.k₂ + 1)
  have hB : PolyBounded (fun p : List Bool × List Bool => (encIn p).length) B :=
    ((PolyBounded.const 2).mul (hwPoly.mul (PolyBounded.const (2 * M.k₁ + 1)))).add
      (PolyBounded.const 1) |>.add
      ((hwPoly.mul hwPoly).mul (PolyBounded.const (2 * M.k₂ + 1)))
  have hfold := (ComputableInPolyTime.foldlWith_spec (encA := encGateCode) (encB := encSt)
    (encL := encList encGateCode) (encP := encUnary)
    (par := fun p : List Bool × List Bool => F.width p.1.length)
    (list := fun p => F.gates p.1.length)
    (init := fun p => ((List.range (F.width p.1.length)).map fun i =>
        M.initSampleNat (p.1.getD i false) (readBitsNat p.2 (i * M.initBits) M.initBits),
      List.replicate (F.width p.1.length * F.width p.1.length) 0))
    (step := M.stepList)
    hw hgates (hloc0.prod hpair0) M.computableInPolyTime_stepList
    (fun p _ st =>
      st.1.length = F.width p.1.length ∧ (∀ v ∈ st.1, v < M.k₁) ∧
      st.2.length = F.width p.1.length * F.width p.1.length ∧ (∀ v ∈ st.2, v < M.k₂))
    (fun p => by
      refine ⟨by simp, ?_, by simp, ?_⟩
      · intro v hv
        simp only [List.mem_map, List.mem_range] at hv
        rcases hv with ⟨i, _, rfl⟩
        exact M.initSampleNat_lt _ _
      · intro v hv
        simp only [List.mem_replicate] at hv
        rw [hv.2]
        exact M.hk₂)
    (fun p _ st g _ ⟨h1, h2, h3, h4⟩ => M.stepList_preserves_bounds _ st g h1 h2 h3 h4)
    (size := B) hB
    (fun p _ st _ ⟨h1, h2, h3, h4⟩ => by
      rw [length_encPair]
      have hL1 : (encList encUnary st.1).length ≤ F.width p.1.length * (2 * M.k₁ + 1) := by
        have hle := length_encList_le encUnary st.1 (b := M.k₁) (fun v hv => by
          simp only [encUnary_apply, List.length_replicate]
          exact Nat.le_of_lt (h2 v hv))
        rw [h1] at hle
        exact hle
      have hL2 : (encList encUnary st.2).length ≤
          (F.width p.1.length * F.width p.1.length) * (2 * M.k₂ + 1) := by
        have hle := length_encList_le encUnary st.2 (b := M.k₂) (fun v hv => by
          simp only [encUnary_apply, List.length_replicate]
          exact Nat.le_of_lt (h4 v hv))
        rw [h3] at hle
        exact hle
      dsimp only [B]
      omega)).1
  have hq0 := ComputableInPolyTime.listGetDWithInput
    ((ComputableInPolyTime.fst (encList encUnary) (encList encUnary)).comp hfold)
    (ComputableInPolyTime.const 0) 0
  have hrc := (computableInPolyTime_readBitsNat M.readoutBits).comp
    (hbits.prod (ComputableInPolyTime.unary_mul' hw (ComputableInPolyTime.const M.initBits)))
  exact M.computableInPolyTime_readoutSampleNat.comp (hq0.prod hrc)

/-! ### Random-Bit Bijection and Acceptance-Count Equivalence -/

private def splitRandomEquiv (w b r : ℕ) :
    (Fin (w * b + r) → Bool) ≃ (Fin w → Fin b → Bool) × (Fin r → Bool) where
  toFun f :=
    (fun i j => f ⟨i.1 * b + j.1, by
      have hmul : (i.1 + 1) * b ≤ w * b := Nat.mul_le_mul_right b i.2
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hj : j.1 < b := j.2
      omega⟩,
     fun j => f ⟨w * b + j.1, Nat.add_lt_add_left j.2 _⟩)
  invFun uv k :=
    if h : k.1 < w * b then
      have hb : 0 < b := by
        by_contra hb0
        have hb' : b = 0 := by omega
        subst hb'
        simp at h
      uv.1 ⟨k.1 / b, (Nat.div_lt_iff_lt_mul hb).mpr h⟩ ⟨k.1 % b, Nat.mod_lt k.1 hb⟩
    else
      uv.2 ⟨k.1 - w * b, by omega⟩
  left_inv f := by
    funext k
    dsimp only
    split_ifs with h
    · congr 1; apply Fin.ext; dsimp only
      have hdm := Nat.div_add_mod k.1 b
      rw [Nat.mul_comm] at hdm; omega
    · congr 1; apply Fin.ext; dsimp only; omega
  right_inv uv := by
    apply Prod.ext
    · funext i j
      have hb : 0 < b := Nat.pos_of_ne_zero (by intro hb0; exact absurd j.2 (by omega))
      have hlt : i.1 * b + j.1 < w * b := by
        have hmul : (i.1 + 1) * b ≤ w * b := Nat.mul_le_mul_right b i.2
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hj : j.1 < b := j.2
        omega
      simp only [hlt, ↓reduceDIte]
      have hq : (i.1 * b + j.1) / b = i.1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt j.2, Nat.add_zero]
      have hr : (i.1 * b + j.1) % b = j.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      have h1 : (⟨(i.1 * b + j.1) / b, (Nat.div_lt_iff_lt_mul hb).mpr hlt⟩ : Fin w) = i :=
        Fin.ext hq
      have h2 : (⟨(i.1 * b + j.1) % b, Nat.mod_lt _ hb⟩ : Fin b) = j := Fin.ext hr
      rw [h1, h2]
    · funext j
      have hge : ¬ w * b + j.1 < w * b := by omega
      simp only [hge, ↓reduceDIte]
      have hsub : (⟨w * b + j.1 - w * b, by omega⟩ : Fin r) = j := Fin.ext (by dsimp only; omega)
      rw [hsub]

private lemma acceptCount_simWord_eq {α : Type} (enc : α ↪ List Bool) (a : α)
    (ha : N < (enc a).length) :
    ((acceptCount (fun p : α × List Bool => M.simWord (enc p.1) p.2) a
      (F.width (enc a).length * M.initBits + M.readoutBits) : ℕ) : ℝ) /
      (2 : ℝ) ^ (F.width (enc a).length * M.initBits + M.readoutBits) =
      F.acceptProb (enc a) := by
  set x := enc a
  set w := F.width x.length
  set m := w * M.initBits + M.readoutBits
  have hrep := M.reproduces x ha
  rw [← hrep]
  congr 1
  norm_cast
  unfold acceptCount
  refine Finset.card_bij (fun (r : Fin m → Bool) _ => splitRandomEquiv w M.initBits M.readoutBits r)
    (fun r hr => ?_) (fun r₁ _ r₂ _ h => (splitRandomEquiv w M.initBits M.readoutBits).injective h)
    (fun uv huv => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [M.simWord_eq_run] at hr
    have hu : ∀ i : Fin w, (fun j : Fin M.initBits =>
        (List.ofFn r).getD (i.1 * M.initBits + j.1) false) =
        (splitRandomEquiv w M.initBits M.readoutBits r).1 i := fun i => by
      funext j
      have hlt : i.1 * M.initBits + j.1 < m := by
        have hmul : (i.1 + 1) * M.initBits ≤ w * M.initBits :=
          Nat.mul_le_mul_right M.initBits i.2
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hj : j.1 < M.initBits := j.2
        omega
      rw [list_getD_of_lt _ _ _ (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
      rfl
    have hv : (fun j : Fin M.readoutBits =>
        (List.ofFn r).getD (w * M.initBits + j.1) false) =
        (splitRandomEquiv w M.initBits M.readoutBits r).2 := by
      funext j
      have hlt : w * M.initBits + j.1 < m := Nat.add_lt_add_left j.2 _
      rw [list_getD_of_lt _ _ _ (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
      rfl
    dsimp only at hr
    simp_rw [hu] at hr
    rw [hv] at hr
    exact hr
  · refine ⟨(splitRandomEquiv w M.initBits M.readoutBits).symm uv, ?_,
      (splitRandomEquiv w M.initBits M.readoutBits).apply_symm_apply uv⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv ⊢
    rw [M.simWord_eq_run]
    dsimp only
    set r := (splitRandomEquiv w M.initBits M.readoutBits).symm uv
    have hback : splitRandomEquiv w M.initBits M.readoutBits r = uv :=
      (splitRandomEquiv w M.initBits M.readoutBits).apply_symm_apply uv
    have hu : ∀ i : Fin w, (fun j : Fin M.initBits =>
        (List.ofFn r).getD (i.1 * M.initBits + j.1) false) = uv.1 i := fun i => by
      rw [← hback]
      funext j
      have hlt : i.1 * M.initBits + j.1 < m := by
        have hmul : (i.1 + 1) * M.initBits ≤ w * M.initBits :=
          Nat.mul_le_mul_right M.initBits i.2
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hj : j.1 < M.initBits := j.2
        omega
      rw [list_getD_of_lt _ _ _ (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
      rfl
    have hv : (fun j : Fin M.readoutBits =>
        (List.ofFn r).getD (w * M.initBits + j.1) false) = uv.2 := by
      rw [← hback]
      funext j
      have hlt : w * M.initBits + j.1 < m := Nat.add_lt_add_left j.2 _
      rw [list_getD_of_lt _ _ _ (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
      rfl
    simp_rw [hu]
    rw [hv]
    exact huv

private lemma acceptCount_pad_trailing {α : Type} (V : α × List Bool → Bool) (a : α)
    {m L : ℕ} (hLe : m ≤ L)
    (hpref : ∀ u v : List Bool, u.length = m → V (a, u ++ v) = V (a, u)) :
    acceptCount V a L = acceptCount V a m * 2 ^ (L - m) := by
  have hsplit : L = m + (L - m) := (Nat.add_sub_of_le hLe).symm
  conv_lhs => rw [hsplit]
  rw [acceptCount_add]
  have hterm : ∀ u : Fin m → Bool,
      acceptCount (fun x => V (x.1, List.ofFn u ++ x.2)) a (L - m) =
        if V (a, List.ofFn u) = true then 2 ^ (L - m) else 0 := fun u => by
    have hconst : ∀ w : List Bool,
        V (a, List.ofFn u ++ w) = (fun _ : α × List Bool => V (a, List.ofFn u)) (a, w) :=
      fun w => hpref (List.ofFn u) w List.length_ofFn
    rw [acceptCount_congr (V := fun x => V (x.1, List.ofFn u ++ x.2))
      (W := fun _ => V (a, List.ofFn u)) hconst]
    cases hval : V (a, List.ofFn u)
    · rw [acceptCount_false]; rfl
    · rw [acceptCount_true]; rfl
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rfl

private def patchedSim {α : Type} (enc : α ↪ List Bool) (yesList : List (List Bool))
    (x : α × List Bool) : Bool :=
  if decide ((enc x.1).length ≤ N) then yesList.any fun w => w == enc x.1
  else M.simWord (enc x.1) x.2

private lemma computableInPolyTime_patchedSim {α : Type} (enc : α ↪ List Bool)
    (yesList : List (List Bool)) :
    ComputableInPolyTime (M.patchedSim enc yesList) (encPair enc encBits) encBool := by
  unfold patchedSim
  let encIn := encPair enc encBits
  have hword : ComputableInPolyTime (fun x : α × List Bool => enc x.1) encIn encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst enc encBits)
  have hlen := ComputableInPolyTime.length_bits.comp hword
  have hcond := ComputableInPolyTime.unary_le.comp (hlen.prod (ComputableInPolyTime.const N))
  have hshort : ComputableInPolyTime (fun x : α × List Bool =>
      yesList.any fun w => w == enc x.1) encIn encBool :=
    ComputableInPolyTime.anyConst yesList fun w _ =>
      ComputableInPolyTime.beq (ComputableInPolyTime.const w) hword
  have hlong := M.computableInPolyTime_simWord.comp
    (hword.prod (ComputableInPolyTime.snd enc encBits))
  exact ComputableInPolyTime.ite' hcond hshort hlong

end DyadicFactorizedModel

/-- Enumerate all bitstrings of length `k`. -/
private def allBitLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allBitLists k).map (false :: ·) ++ (allBitLists k).map (true :: ·)

private lemma mem_allBitLists : ∀ {k : ℕ} {w : List Bool}, w ∈ allBitLists k ↔ w.length = k
  | 0, w => by cases w <;> simp [allBitLists]
  | k + 1, w => by
    cases w with
    | nil => simp [allBitLists]
    | cons b ws =>
      cases b <;> simp [allBitLists, mem_allBitLists]

/-- Finite list of all encoded yes-instances of length `≤ N` (patching the finite `n ≤ N` prefix
from `main.tex:345` into a total `BPP` verifier). -/
private noncomputable def shortYesWords {α : Type} (enc : α ↪ List Bool) (A : Set α) (N : ℕ) :
    List (List Bool) := by
  classical
  exact ((List.range (N + 1)).flatMap allBitLists).filter fun w =>
    decide (∃ a ∈ A, enc a = w)

private lemma mem_shortYesWords_iff {α : Type} (enc : α ↪ List Bool) (A : Set α) (N : ℕ)
    (a : α) (ha : (enc a).length ≤ N) :
    enc a ∈ shortYesWords enc A N ↔ a ∈ A := by
  classical
  unfold shortYesWords
  simp only [List.mem_filter, List.mem_flatMap, List.mem_range, mem_allBitLists, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨a', ha', hEq⟩⟩
    exact enc.injective hEq ▸ ha'
  · intro hA
    exact ⟨⟨(enc a).length, Nat.lt_succ_of_le ha, rfl⟩, ⟨a, hA, rfl⟩⟩

/-- **Sound Positive `BPP` Simulation Theorem (`main.tex:344-345, 405-420`)**:
if a `Cslib.Quantum.UniformCircuitFamily` `F` decides a decision problem `A` with `BQP` bounded
error (`≥ 2/3` on `a ∈ A`, `≤ 1/3` on `a ∉ A`) and admits a constant-size locally factorized
deterministic dyadic ontological model `M : DyadicFactorizedModel F N` for all inputs of length
`> N`, then **`A ∈ Cslib.Complexity.BPP enc`**. -/
theorem mem_BPP_of_dyadicFactorizedModel {α : Type} (enc : α ↪ List Bool) (A : Set α)
    (F : UniformCircuitFamily) (N : ℕ)
    (hdec : ∀ a : α, (a ∈ A → 2 / 3 ≤ F.acceptProb (enc a)) ∧
      (a ∉ A → F.acceptProb (enc a) ≤ 1 / 3))
    (M : DyadicFactorizedModel F N) :
    A ∈ BPP enc := by
  obtain ⟨c, d, hwidth⟩ := Cslib.polynomiallyBounded_iff_le.mp
    F.computableInPolyTime_width.polynomiallyBounded
  let p : Polynomial ℕ :=
    Polynomial.C c * (Polynomial.X + 1) ^ d * Polynomial.C M.initBits +
      Polynomial.C M.readoutBits
  have hp_ge : ∀ n : ℕ, F.width n * M.initBits + M.readoutBits ≤ p.eval n := fun n => by
    simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right M.initBits (hwidth n)) M.readoutBits
  let yesList : List (List Bool) := shortYesWords enc A N
  let V : α × List Bool → Bool := M.patchedSim enc yesList
  refine (mem_BPP (enc := enc)).mpr
    ⟨p, V, M.computableInPolyTime_patchedSim enc yesList, fun a => ?_⟩
  by_cases hle : (enc a).length ≤ N
  · classical
    have hVa : ∀ bits : List Bool, V (a, bits) = decide (a ∈ A) := fun bits => by
      have hmem : (yesList.any fun w => w == enc a) = decide (a ∈ A) := by
        by_cases ha : a ∈ A
        · simp only [decide_eq_true ha, List.any_eq_true, beq_iff_eq]
          exact ⟨enc a, (mem_shortYesWords_iff enc A N a hle).mpr ha, rfl⟩
        · simp only [decide_eq_false ha, Bool.eq_false_iff, ne_eq, List.any_eq_true, beq_iff_eq,
            not_exists, not_and]
          intro w hw hEq
          exact ha ((mem_shortYesWords_iff enc A N a hle).mp (hEq ▸ hw))
      simp only [V, DyadicFactorizedModel.patchedSim, decide_eq_true hle, ↓reduceIte, hmem]
    constructor
    · intro ha
      change a ∈ A at ha
      rw [boundedErrorAt_true_iff]
      have hacc : acceptCount V a (p.eval (enc a).length) = 2 ^ p.eval (enc a).length := by
        have hc : ∀ w, V (a, w) = true := fun w => by rw [hVa w, decide_eq_true ha]
        rw [acceptCount_congr (W := fun _ => true) hc, acceptCount_true]
      rw [hacc]
      omega
    · intro ha
      change a ∉ A at ha
      rw [boundedErrorAt_false_iff]
      have hacc : acceptCount V a (p.eval (enc a).length) = 0 := by
        have hc : ∀ w, V (a, w) = false := fun w => by rw [hVa w, decide_eq_false ha]
        rw [acceptCount_congr (W := fun _ => false) hc, acceptCount_false]
      rw [hacc]
      exact Nat.zero_le _
  · have hgt : N < (enc a).length := Nat.lt_of_not_ge hle
    set m := F.width (enc a).length * M.initBits + M.readoutBits
    set L := p.eval (enc a).length
    have hmL : m ≤ L := hp_ge (enc a).length
    have hVlong : ∀ w : List Bool, V (a, w) = M.simWord (enc a) w := fun w => by
      simp [V, DyadicFactorizedModel.patchedSim, hle]
    have hpref : ∀ u v : List Bool, u.length = m → V (a, u ++ v) = V (a, u) := fun u v hu => by
      rw [hVlong, hVlong]
      refine M.simWord_depends_on_prefix (enc a) (u ++ v) u fun j hj => ?_
      have hju : j < u.length := hu.symm ▸ hj
      rw [list_getD_of_lt _ _ _ (by simp; omega), list_getD_of_lt _ _ _ hju,
        List.getElem_append_left hju]
    have hpad : acceptCount V a L = acceptCount V a m * 2 ^ (L - m) :=
      DyadicFactorizedModel.acceptCount_pad_trailing V a hmL hpref
    have hsim : acceptCount V a m =
        acceptCount (fun q : α × List Bool => M.simWord (enc q.1) q.2) a m :=
      acceptCount_congr hVlong m
    have hprob := M.acceptCount_simWord_eq enc a hgt
    rw [← hsim] at hprob
    have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hpowL : 2 ^ L = 2 ^ m * 2 ^ (L - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmL]
    constructor
    · intro ha
      rw [boundedErrorAt_true_iff, hpad, hpowL]
      have h23 : (2 / 3 : ℝ) ≤ (acceptCount V a m : ℝ) / (2 : ℝ) ^ m := by
        rw [hprob]; exact (hdec a).1 ha
      have hnat : 2 * 2 ^ m ≤ 3 * acceptCount V a m := by
        have hreal : (2 : ℝ) * (2 : ℝ) ^ m ≤ 3 * (acceptCount V a m : ℝ) := by
          have := (le_div_iff₀ hpos).mp h23
          linarith
        exact_mod_cast hreal
      have hmul := Nat.mul_le_mul_right (2 ^ (L - m)) hnat
      linarith
    · intro ha
      rw [boundedErrorAt_false_iff, hpad, hpowL]
      have h13 : (acceptCount V a m : ℝ) / (2 : ℝ) ^ m ≤ 1 / 3 := by
        rw [hprob]; exact (hdec a).2 ha
      have hnat : 3 * acceptCount V a m ≤ 2 ^ m := by
        have hreal : (3 : ℝ) * (acceptCount V a m : ℝ) ≤ (2 : ℝ) ^ m := by
          have := (div_le_iff₀ hpos).mp h13
          linarith
        exact_mod_cast hreal
      have hmul := Nat.mul_le_mul_right (2 ^ (L - m)) hnat
      linarith

/-- **Sound Contrapositive (`main.tex:419-420`)**:
if `A ∈ BQP enc` with `A ∉ BPP enc`, and `F : UniformCircuitFamily` decides `A` with `BQP`
bounded error, then `F` admits **no** `DyadicFactorizedModel F N` for any cutoff `N : ℕ`. -/
theorem no_dyadicFactorizedModel_of_not_mem_BPP {α : Type} (enc : α ↪ List Bool) (A : Set α)
    (hnotBPP : A ∉ BPP enc) (F : UniformCircuitFamily)
    (hdec : ∀ a : α, (a ∈ A → 2 / 3 ≤ F.acceptProb (enc a)) ∧
      (a ∉ A → F.acceptProb (enc a) ≤ 1 / 3))
    (N : ℕ) :
    IsEmpty (DyadicFactorizedModel F N) :=
  ⟨fun M => hnotBPP (mem_BPP_of_dyadicFactorizedModel enc A F N hdec M)⟩

/-! ### Joint Non-Vacuity Witness (Genuinely Stochastic & Pairwise-Populating) -/

/-- A concrete uniform 2-qubit CNOT circuit family computing `x₀ ⊕ x₁` on qubit `0`. -/
def xorCnotFamily : UniformCircuitFamily where
  width n := max n 2
  gates _ := [(false, 0, [1])]
  computableInPolyTime_width :=
    ComputableInPolyTime.unary_max.comp
      (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 2))
  computableInPolyTime_gates := ComputableInPolyTime.const [(false, 0, [1])]
  le_width n := le_max_left n 2
  width_pos n := lt_of_lt_of_le (by decide : 0 < 2) (le_max_right n 2)
  wellFormed n g hg := by
    rw [List.mem_singleton.mp hg]
    have h2 : 2 ≤ max n 2 := le_max_right n 2
    simp only [GateCode.WellFormed, List.length_singleton, Nat.reduceLeDiff, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, Nat.zero_ne_one, not_false_eq_true,
      List.nodup_nil, and_self, forall_eq_or_imp, true_and]
    exact ⟨by omega, by omega⟩

private lemma xorCnotFamily_acceptProb (x : List Bool) :
    xorCnotFamily.acceptProb x =
      if (x.getD 0 false ^^ x.getD 1 false) = true then 1 else 0 := by
  set m := max x.length 2
  have hm2 : 2 ≤ m := le_max_right x.length 2
  change Quantum.acceptProb m [(false, 0, [1])] x = _
  rw [Quantum.acceptProb]
  have hcode : GateCode.toPlacedGate? m (false, 0, [1]) =
      some ⟨2, Gate.cnot, ⟨![⟨1, by omega⟩, ⟨0, by omega⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij)⟩⟩ := by
    simp [GateCode.toPlacedGate?, show (1 : ℕ) < m by omega, show (0 : ℕ) < m by omega]
  have hcirc : Circuit.ofCodes m [(false, 0, [1])] =
      [⟨2, Gate.cnot, ⟨![⟨1, by omega⟩, ⟨0, by omega⟩], by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | (simp [Fin.ext_iff] at hij)⟩⟩] := by
    simp [Circuit.ofCodes, hcode]
  rw [Circuit.run, hcirc, Circuit.eval_cons, Circuit.eval_nil]
  have hev := GateCode.eval_toPlacedGate_ket hcode (show 0 < m by omega) (inputState m x)
  rw [hev]
  have hbit1 : (List.ofFn (inputState m x)).getD 1 false = x.getD 1 false := by
    rw [list_getD_of_lt _ _ _ (by simp; omega), List.getElem_ofFn]
    rfl
  have hbit0 : inputState m x ⟨0, by omega⟩ = x.getD 0 false := rfl
  set y0 : Fin m → Bool := Function.update (inputState m x) ⟨0, by omega⟩
    (x.getD 0 false ^^ x.getD 1 false)
  have hy0_eq : Function.update (inputState m x) ⟨0, by omega⟩
      (inputState m x ⟨0, by omega⟩ ^^
        ([1] : List ℕ).all fun c => (List.ofFn (inputState m x)).getD c false) = y0 := by
    simp only [y0, List.all_cons, List.all_nil, Bool.and_true, hbit1, hbit0]
  rw [hy0_eq, measureProb_ket]
  have hmem : y0 ∈ accepting m ↔ (x.getD 0 false ^^ x.getD 1 false) = true := by
    rw [mem_accepting (show 0 < m by omega)]
    simp only [y0, Function.update_self]
  by_cases hxor : (x.getD 0 false ^^ x.getD 1 false) = true
  · simp only [hmem.mpr hxor, hxor, ↓reduceIte]
  · simp only [mt hmem.mp hxor, hxor, Bool.false_eq_true, ↓reduceIte]

/-- Concrete locally factorized dyadic ontological model for `xorCnotFamily` with `k₁ = 4`,
`k₂ = 2`, `initBits = 1` (genuinely stochastic initial sampler), and pairwise nonlocal coordinate
update under `CNOT`. -/
@[expose] def xorCnotModel : DyadicFactorizedModel xorCnotFamily 0 where
  k₁ := 4
  k₂ := 2
  hk₁ := by decide
  hk₂ := by decide
  initBits := 1
  readoutBits := 0
  initSample bit u := ⟨2 * bit.toNat + (u 0).toNat, by cases bit <;> cases u 0 <;> decide⟩
  updateH := id
  updateNot v := ⟨(v.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩
  updateCnot := fun (vc, vt, vp) =>
    (vc,
     ⟨2 * ((vt.1 / 2 + vc.1 / 2) % 2) + vt.1 % 2, by have := vt.2; omega⟩,
     ⟨(vp.1 + vc.1 / 2) % 2, Nat.mod_lt _ (by decide)⟩)
  updateToffoli := fun ((v1, v2, vt), ps) => ((v1, v2, vt), ps)
  readoutSample v _ := decide (v.1 / 2 = 1)
  reproduces x _ := by
    dsimp only
    set m := xorCnotFamily.width x.length
    have hm2 : 2 ≤ m := le_max_right x.length 2
    have hgates : xorCnotFamily.gates x.length = [(false, 0, [1])] := rfl
    have hcond : (1 : ℕ) < m ∧ (0 : ℕ) < m ∧ (1 : ℕ) ≠ 0 := by omega
    have hfilt : (Finset.univ.filter fun uv : (Fin m → Fin 1 → Bool) × (Fin 0 → Bool) =>
        decide ((((xorCnotFamily.gates x.length).foldl
          (factorizedStepCode (w := m) id
            (fun v : Fin 4 => ⟨(v.1 + 2) % 4, Nat.mod_lt _ (by decide)⟩)
            (fun (vc, vt, vp) =>
              (vc, ⟨2 * ((vt.1 / 2 + vc.1 / 2) % 2) + vt.1 % 2, by have := vt.2; omega⟩,
                ⟨(vp.1 + vc.1 / 2) % 2, Nat.mod_lt _ (by decide)⟩))
            (fun ((v1, v2, vt), ps) => ((v1, v2, vt), ps)))
          ⟨fun i => ⟨2 * (inputState m x i).toNat + (uv.1 i 0).toNat,
              by cases inputState m x i <;> cases uv.1 i 0 <;> decide⟩,
            fun _ => ⟨0, by decide⟩⟩).localState ⟨0, xorCnotFamily.width_pos x.length⟩).1 / 2 =
          1) = true) =
        if (x.getD 0 false ^^ x.getD 1 false) = true then Finset.univ else ∅ := by
      ext uv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hgates]
      simp only [List.foldl_cons, List.foldl_nil, factorizedStepCode]
      rw [dite_eq_left hcond]
      simp only [Function.update_self]
      have h0 : inputState m x ⟨0, by omega⟩ = x.getD 0 false := rfl
      have h1 : inputState m x ⟨1, by omega⟩ = x.getD 1 false := rfl
      rw [h0, h1]
      cases hxb0 : x.getD 0 false <;> cases hxb1 : x.getD 1 false <;>
        cases uv.1 ⟨0, by omega⟩ 0 <;> cases uv.1 ⟨1, by omega⟩ 0 <;> simp
    rw [hfilt, xorCnotFamily_acceptProb]
    have hcard : Fintype.card ((Fin m → Fin 1 → Bool) × (Fin 0 → Bool)) = 2 ^ (m * 1 + 0) := by
      simp
    by_cases hxor : (x.getD 0 false ^^ x.getD 1 false) = true
    · simp only [hxor, ↓reduceIte, Finset.card_univ]
      rw [hcard]
      have hne : ((2 : ℝ) ^ (m * 1 + 0)) ≠ 0 := by positivity
      rw [Nat.cast_pow, Nat.cast_ofNat, div_self hne]
    · simp only [hxor, Bool.false_eq_true, ↓reduceIte, Finset.card_empty, Nat.cast_zero, zero_div]

/-- **Joint Non-Vacuity Witness** for `DyadicFactorizedModel` and
`mem_BPP_of_dyadicFactorizedModel`:
`xorCnotFamily` decides `A_xor = {x | (x.getD 0 false ^^ x.getD 1 false) = true}` in `BQP`,
`xorCnotModel` has genuinely stochastic single-qubit initial sampling (`initBits = 1`) and
genuinely populates the pairwise nonlocal coordinate under `CNOT` (`= 1 ≠ 0`), and
`mem_BPP_of_dyadicFactorizedModel` certifies `A_xor ∈ BPP (Function.Embedding.refl (List Bool))`. -/
theorem dyadicFactorizedModel_nonvacuity :
    let enc : List Bool ↪ List Bool := Function.Embedding.refl (List Bool)
    let A_xor : Set (List Bool) := {x | (x.getD 0 false ^^ x.getD 1 false) = true}
    xorCnotModel.k₁ = 4 ∧ xorCnotModel.k₂ = 2 ∧ xorCnotModel.initBits = 1 ∧
      xorCnotModel.initSample false (fun _ => false) ≠
        xorCnotModel.initSample false (fun _ => true) ∧
      (xorCnotModel.updateCnot (⟨2, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)).2.2 ≠
        ⟨0, by decide⟩ ∧
      A_xor ∈ BQP enc ∧
      A_xor ∈ BPP enc := by
  intro enc A_xor
  have hdec : ∀ a : List Bool, (a ∈ A_xor → 2 / 3 ≤ xorCnotFamily.acceptProb (enc a)) ∧
      (a ∉ A_xor → xorCnotFamily.acceptProb (enc a) ≤ 1 / 3) := fun a => by
    have hprob := xorCnotFamily_acceptProb a
    change (a ∈ A_xor → 2 / 3 ≤ xorCnotFamily.acceptProb a) ∧
      (a ∉ A_xor → xorCnotFamily.acceptProb a ≤ 1 / 3)
    rw [hprob]
    constructor
    · intro ha
      have htr : (a.getD 0 false ^^ a.getD 1 false) = true := ha
      simp only [htr, ↓reduceIte]
      norm_num
    · intro ha
      have hfl : ¬ (a.getD 0 false ^^ a.getD 1 false) = true := ha
      rw [ite_eq_right hfl]
      norm_num
  refine ⟨rfl, rfl, rfl, by decide, by decide, ⟨xorCnotFamily, hdec⟩,
    mem_BPP_of_dyadicFactorizedModel enc A_xor xorCnotFamily 0 hdec xorCnotModel⟩

end Papers.arxiv_2112_00024
