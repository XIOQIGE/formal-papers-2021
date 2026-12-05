module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apostolos I. Rikos, Themistoklis
   Charalambous, Karl H. Johansson, Christoforos N. Hadjicostis, "Distributed Event-Triggered
   Algorithms for Finite-Time Privacy-Preserving Quantized Average Consensus", arXiv:2102.06778
   (v1), https://arxiv.org/abs/2102.06778. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06778.Defs

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Counterexamples to Convergence Bounds and Proposition 1 (`arXiv:2102.06778v1`)

Explicit `0`-`sorry` counterexamples under standard Lean axioms (see
`README.md#formalization-notes`):
- **Case-1 convergence bounds**: on `Fin 8` (`29` arcs), `baselineRun` and `alg2Run` (zero
  offsets) fail within `n * m^2 = 6728` steps; on `Fin 7` (`16` arcs, `L_max = 14`), `alg1Run`
  fails within `m^2 * (L_max + 1 + n) = 5632` steps.
- **Case-2 Proposition 1**: on `Fin 3`, weak and strict counterexamples refute parts (a) and (b).

## Source correspondence

- Theorem 1 (`\label{Conver_Quant_Av}`): `conver_quant_av_bound_false`,
  `conver_quant_av_bound_counterexample`.
- Theorem 2 (`\label{Privacy_Conver_Quant_Av}`): `privacy_conver_quant_av_bound_false`,
  `privacy_conver_quant_av_bound_counterexample`.
- Theorem 3 (`\label{Privacy_Conver_Quant_Av_Alg2}`):
  `privacy_conver_quant_av_alg2_bound_false`, `privacy_conver_quant_av_alg2_bound_counterexample`.
- Proposition 1 (`\label{prop:1}`): `prop1_part_a_false`, `prop1_part_a_strict_false`,
  `prop1_part_a_counterexample`, `prop1_part_a_strict_counterexample`, `prop1_part_b_false`,
  `prop1_part_b_strict_false`, `prop1_part_b_counterexample`,
  `prop1_part_b_strict_counterexample`.
-/

public section

namespace Papers.arxiv_2102_06778

/-! ### Computable Protocol Simulator and Checkpoint Compression -/

section ComputableSimulator

private structure SimNode (N : ℕ) where
  (bufY : ℤ) (bufZ : ℕ) (stateY : ℤ) (stateZ txCount offsetIdx : ℕ)
  (flight : Option (Fin N × ℤ × ℕ)) deriving DecidableEq
private def simGet {N : ℕ} (s : List (SimNode N)) (i : ℕ) : SimNode N :=
  s.getD i ⟨0, 0, 0, 0, 0, 0, none⟩
private lemma simGet_map_finRange {N : ℕ} (f : Fin N → SimNode N) (j : Fin N) :
    simGet ((List.finRange N).map f) j.1 = f j := by
  rw [simGet, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]; simp
private def decodeSim {N : ℕ} (s : List (SimNode N)) : ConsensusIter (Fin N) :=
  ⟨fun j ↦ (simGet s j.1).bufY, fun j ↦ (simGet s j.1).bufZ, fun j ↦ (simGet s j.1).stateY,
   fun j ↦ (simGet s j.1).stateZ, fun j ↦ (simGet s j.1).txCount,
   fun j ↦ (simGet s j.1).offsetIdx, fun j ↦ (simGet s j.1).flight⟩
private def simRxAux {N : ℕ} (s : List (SimNode N)) (j : Fin N) : List (Fin N) → Bool × ℤ × ℕ
  | [] => (false, 0, 0)
  | i :: is =>
    let r := simRxAux s j is
    match (simGet s i.1).flight with
    | none => r | some (d, fy, fz) => if d == j then (true, r.2.1 + fy, r.2.2 + fz) else r
private lemma simRxAux_fst {N : ℕ} (s : List (SimNode N)) (j : Fin N) :
    ∀ l : List (Fin N), (simRxAux s j l).1 = true ↔
      ∃ i ∈ l, ∃ y z, (simGet s i.1).flight = some (j, y, z)
  | [] => by simp [simRxAux]
  | i :: is => by
    simp only [simRxAux, List.mem_cons]; cases hfi : (simGet s i.1).flight with
    | none => simpa [hfi] using simRxAux_fst s j is
    | some p =>
      rcases p with ⟨d, fy, fz⟩; dsimp only; by_cases hdj : d = j
      · subst hdj; exact iff_of_true (by simp) ⟨i, .inl rfl, fy, fz, hfi⟩
      · simp only [beq_false_of_ne hdj, Bool.false_eq_true, ↓reduceIte, simRxAux_fst s j is]
        exact ⟨fun ⟨a, ha, y, z, h⟩ ↦ ⟨a, .inr ha, y, z, h⟩, fun ⟨a, ha, y, z, h⟩ ↦ ha.elim
          (fun e ↦ absurd (Prod.mk.inj (Option.some.inj ((e ▸ h).symm.trans hfi))).1.symm hdj)
          (fun ha ↦ ⟨a, ha, y, z, h⟩)⟩
private lemma simRxAux_snd {N : ℕ} (s : List (SimNode N)) (j : Fin N) :
    ∀ l : List (Fin N),
      (simRxAux s j l).2.1 = (l.map fun k ↦ match (simGet s k.1).flight with
        | some (d, y, _) => if d = j then y else 0 | none => 0).sum ∧
      (simRxAux s j l).2.2 = (l.map fun k ↦ match (simGet s k.1).flight with
        | some (d, _, z) => if d = j then z else 0 | none => 0).sum
  | [] => by simp [simRxAux]
  | i :: is => by
    have ih := simRxAux_snd s j is; simp only [simRxAux, List.map_cons, List.sum_cons]
    cases hfi : (simGet s i.1).flight with | none => simp [ih] | some p =>
    rcases p with ⟨d, _, _⟩; dsimp only; by_cases hdj : d = j <;>
      simp [beq_false_of_ne, hdj, ih, add_comm]
private lemma simRx_spec {N : ℕ} (s : List (SimNode N)) (j : Fin N) :
    ((simRxAux s j (List.finRange N)).1 = true ↔ hasRx (decodeSim s) j) ∧
      (simRxAux s j (List.finRange N)).2.1 = rxY (decodeSim s) j ∧
      (simRxAux s j (List.finRange N)).2.2 = rxZ (decodeSim s) j := by
  have hsnd := simRxAux_snd s j (List.finRange N)
  have hsum : ∀ {α : Type} [AddCommMonoid α] (f : Fin N → α),
      ((List.finRange N).map f).sum = ∑ i : Fin N, f i := fun f ↦ by
    rw [← List.sum_toFinset _ (List.nodup_finRange N)]; simp [List.toFinset_finRange]
  refine ⟨?_, ?_, ?_⟩
  · rw [simRxAux_fst, hasRx_iff]
    exact ⟨fun ⟨i, _, y, z, h⟩ ↦ ⟨i, y, z, h⟩,
      fun ⟨i, y, z, h⟩ ↦ ⟨i, List.mem_finRange i, y, z, h⟩⟩
  · rw [hsnd.1, hsum, rxY_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [decodeSim]; cases (simGet s i.1).flight <;> simp
  · rw [hsnd.2, hsum, rxZ_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [decodeSim]; cases (simGet s i.1).flight <;> simp
private def simTrigBool (stY : ℤ) (stZ : ℕ) (newY : ℤ) (newZ : ℕ) : Bool :=
  (stZ < newZ) || ((newZ == stZ) && (stY ≤ newY))
private lemma simTrigBool_eq_true {N : ℕ} (s : List (SimNode N)) (j : Fin N) (y : ℤ) (z : ℕ) :
    simTrigBool (simGet s j.1).stateY (simGet s j.1).stateZ y z = true ↔
      triggersCond (decodeSim s) j y z := by
  simp [simTrigBool, triggersCond_iff, decodeSim, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
private def simNodeStep {N : ℕ} (outDeg : Fin N → ℕ) (port : Fin N → ℕ → Fin N)
    (stepOffset : Fin N → ℕ → ℤ) (s : List (SimNode N)) (j : Fin N) : SimNode N :=
  let nj := simGet s j.1; let rx := simRxAux s j (List.finRange N)
  if rx.1 then
    let candY := nj.bufY + rx.2.1; let candZ := nj.bufZ + rx.2.2
    if simTrigBool nj.stateY nj.stateZ candY candZ then
      let off := stepOffset j nj.offsetIdx
      ⟨0, 0, candY + off, candZ, nj.txCount + 1, nj.offsetIdx + 1,
        some (port j (nj.txCount % outDeg j), candY + off, candZ)⟩
    else { nj with bufY := candY, bufZ := candZ, flight := none }
  else { nj with flight := none }
private def stepSim {N : ℕ} (outDeg : Fin N → ℕ) (port : Fin N → ℕ → Fin N)
    (stepOffset : Fin N → ℕ → ℤ) (s : List (SimNode N)) : List (SimNode N) :=
  (List.finRange N).map (simNodeStep outDeg port stepOffset s)
private def initSim {N : ℕ} (port0 : Fin N → Fin N) (yInit : Fin N → ℤ) : List (SimNode N) :=
  (List.finRange N).map fun v ↦ ⟨0, 0, yInit v, 1, 1, 0, some (port0 v, yInit v, 1)⟩
private lemma decodeSim_iter {N : ℕ} (D : Digraph (Fin N)) (P : D.OutNeighborOrdering)
    (hpos : ∀ v, 0 < D.outDegree v) (stepOffset : Fin N → ℕ → ℤ) (yInit : Fin N → ℤ)
    (outDeg : Fin N → ℕ) (port : Fin N → ℕ → Fin N) (hdeg : ∀ v, D.outDegree v = outDeg v)
    (hport : ∀ v k (hk : k < D.outDegree v), (P v ⟨k, hk⟩).1 = port v k) (k : ℕ) :
    decodeSim ((stepSim outDeg port stepOffset)^[k] (initSim (fun v ↦ port v 0) yInit)) =
      runIter D P hpos stepOffset yInit k := by
  have hstep : ∀ s, decodeSim (stepSim outDeg port stepOffset s) =
      stepIter D P hpos stepOffset (decodeSim s) := fun s ↦ by
    have hf : ∀ j : Fin N,
        let l := simNodeStep outDeg port stepOffset s j
        let r := stepIter D P hpos stepOffset (decodeSim s)
        l.bufY = r.bufY j ∧ l.bufZ = r.bufZ j ∧ l.stateY = r.stateY j ∧ l.stateZ = r.stateZ j ∧
          l.txCount = r.txCount j ∧ l.offsetIdx = r.offsetIdx j ∧ l.flight = r.flight j :=
      fun j ↦ by
      rcases simRx_spec s j with ⟨hrx, hry, hrz⟩
      cases h1 : (simRxAux s j (List.finRange N)).1
      · have hn : ¬ hasRx (decodeSim s) j := by simp [← hrx, h1]
        dsimp only; simp only [simNodeStep, h1, Bool.false_eq_true, ↓reduceIte,
          stepIter_bufY_of_not_rx _ _ _ _ hn, stepIter_bufZ_of_not_rx _ _ _ _ hn,
          stepIter_stateY_of_not_rx _ _ _ _ hn, stepIter_stateZ_of_not_rx _ _ _ _ hn,
          stepIter_txCount_of_not_rx _ _ _ _ hn, stepIter_offsetIdx_of_not_rx _ _ _ _ hn,
          stepIter_flight_of_not_rx _ _ _ _ hn]; simp [decodeSim]
      · have hrx1 : hasRx (decodeSim s) j := hrx.mp h1
        cases h2 : simTrigBool (simGet s j.1).stateY (simGet s j.1).stateZ
            ((simGet s j.1).bufY + (simRxAux s j (List.finRange N)).2.1)
            ((simGet s j.1).bufZ + (simRxAux s j (List.finRange N)).2.2)
        · have hntr : ¬ triggersCond (decodeSim s) j ((decodeSim s).bufY j + rxY (decodeSim s) j)
              ((decodeSim s).bufZ j + rxZ (decodeSim s) j) := by
            rw [← simTrigBool_eq_true, ← hry, ← hrz]; dsimp only [decodeSim]; simp [h2]
          dsimp only; simp only [simNodeStep, h1, h2, Bool.false_eq_true, ↓reduceIte]
          simp only [stepIter_bufY_of_rx_not_trigger _ _ _ _ hrx1 hntr,
            stepIter_bufZ_of_rx_not_trigger _ _ _ _ hrx1 hntr,
            stepIter_stateY_of_rx_not_trigger _ _ _ _ hntr,
            stepIter_stateZ_of_rx_not_trigger _ _ _ _ hntr,
            stepIter_txCount_of_rx_not_trigger _ _ _ _ hntr,
            stepIter_offsetIdx_of_rx_not_trigger _ _ _ _ hntr,
            stepIter_flight_of_rx_not_trigger _ _ _ _ hntr, hry, hrz]; simp [decodeSim]
        · have htr : triggersCond (decodeSim s) j ((decodeSim s).bufY j + rxY (decodeSim s) j)
              ((decodeSim s).bufZ j + rxZ (decodeSim s) j) := by
            rw [← simTrigBool_eq_true, ← hry, ← hrz]; dsimp only [decodeSim]; rw [h2]
          dsimp only; simp only [simNodeStep, h1, h2, ↓reduceIte]
          simp only [stepIter_bufY_of_rx_trigger _ _ _ _ hrx1 htr,
            stepIter_bufZ_of_rx_trigger _ _ _ _ hrx1 htr,
            stepIter_stateY_of_rx_trigger _ _ _ _ hrx1 htr,
            stepIter_stateZ_of_rx_trigger _ _ _ _ hrx1 htr,
            stepIter_txCount_of_rx_trigger _ _ _ _ hrx1 htr,
            stepIter_offsetIdx_of_rx_trigger _ _ _ _ hrx1 htr,
            stepIter_flight_of_rx_trigger _ _ _ _ hrx1 htr, hry, hrz]
          rw [hport j _ (Nat.mod_lt _ (hpos j)), hdeg j]; simp [decodeSim]
    apply ConsensusIter.ext <;> funext j <;> simp only [decodeSim, stepSim, simGet_map_finRange]
    exacts [(hf j).1, (hf j).2.1, (hf j).2.2.1, (hf j).2.2.2.1, (hf j).2.2.2.2.1,
      (hf j).2.2.2.2.2.1, (hf j).2.2.2.2.2.2]
  rw [runIter_def]; induction k with
  | zero =>
    ext v <;> simp [decodeSim, initSim, simGet_map_finRange, initIter_bufY, initIter_bufZ,
      initIter_stateY, initIter_stateZ, initIter_txCount, initIter_offsetIdx, initIter_flight,
      hport v 0 (hpos v)]
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hstep, ih]
private lemma cast_fin_val {a b : ℕ} (h : a = b) (k : ℕ) (hk : k < a) :
    (Equiv.cast (congrArg Fin h) ⟨k, hk⟩).1 = k := by subst h; rfl
private lemma singleFlight_step {N : ℕ} (D : Digraph (Fin N)) (P : D.OutNeighborOrdering)
    (hpos : ∀ v, 0 < D.outDegree v) (stepOff : Fin N → ℕ → ℤ) {s : ConsensusIter (Fin N)}
    {src d : Fin N} {py : ℤ} {pz : ℕ} (hfl : s.flight src = some (d, py, pz))
    (hfl0 : ∀ i ≠ src, s.flight i = none) (hbuf : s.bufY d = 0 ∧ s.bufZ d = 0)
    (htrig : triggersCond s d py pz) :
    let s' := stepIter D P hpos stepOff s
    (∀ j, s'.bufY j = if j = d then 0 else s.bufY j) ∧
    (∀ j, s'.bufZ j = if j = d then 0 else s.bufZ j) ∧
    (∀ j, s'.stateY j = if j = d then py + stepOff d (s.offsetIdx d) else s.stateY j) ∧
    (∀ j, s'.stateZ j = if j = d then pz else s.stateZ j) ∧
    (∀ j, s'.txCount j = if j = d then s.txCount j + 1 else s.txCount j) ∧
    (∀ j, s'.offsetIdx j = if j = d then s.offsetIdx j + 1 else s.offsetIdx j) ∧
    s'.flight d = some ((P d ⟨s.txCount d % D.outDegree d, Nat.mod_lt _ (hpos d)⟩).1,
      py + stepOff d (s.offsetIdx d), pz) ∧ (∀ i ≠ d, s'.flight i = none) := by
  have hrx : ∀ j : Fin N, hasRx s j ↔ j = d := fun j ↦ by
    rw [hasRx_iff]; refine ⟨?_, fun h ↦ h ▸ ⟨src, py, pz, hfl⟩⟩
    rintro ⟨i, y, z, hi⟩; by_cases his : i = src
    · subst his; rw [hfl] at hi; exact (Prod.mk.inj (Option.some.inj hi)).1.symm
    · rw [hfl0 i his] at hi; cases hi
  have hrxY : rxY s d = py := by
    rw [rxY_def, Finset.sum_eq_single src (fun i _ hi ↦ by rw [hfl0 i hi]) (by simp), hfl]; simp
  have hrxZ : rxZ s d = pz := by
    rw [rxZ_def, Finset.sum_eq_single src (fun i _ hi ↦ by rw [hfl0 i hi]) (by simp), hfl]; simp
  have htr : triggersCond s d (s.bufY d + rxY s d) (s.bufZ d + rxZ s d) := by
    simpa [hbuf.1, hbuf.2, hrxY, hrxZ] using htrig
  have hd : hasRx s d := (hrx d).mpr rfl
  have hnrx : ∀ j ≠ d, ¬ hasRx s j := fun j hj ↦ mt (hrx j).mp hj
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [stepIter_flight_of_rx_trigger _ _ _ _ hd htr,
    hbuf.1, hbuf.2, hrxY, hrxZ, zero_add, zero_add],
    fun i hi ↦ stepIter_flight_of_not_rx _ _ _ _ (hnrx i hi)⟩ <;> intro j <;> split_ifs with hj
  · exact hj ▸ stepIter_bufY_of_rx_trigger _ _ _ _ hd htr
  · exact stepIter_bufY_of_not_rx _ _ _ _ (hnrx j hj)
  · exact hj ▸ stepIter_bufZ_of_rx_trigger _ _ _ _ hd htr
  · exact stepIter_bufZ_of_not_rx _ _ _ _ (hnrx j hj)
  · subst hj; simp [stepIter_stateY_of_rx_trigger _ _ _ _ hd htr, hbuf.1, hrxY]
  · exact stepIter_stateY_of_not_rx _ _ _ _ (hnrx j hj)
  · subst hj; simp [stepIter_stateZ_of_rx_trigger _ _ _ _ hd htr, hbuf.2, hrxZ]
  · exact stepIter_stateZ_of_not_rx _ _ _ _ (hnrx j hj)
  · exact hj ▸ stepIter_txCount_of_rx_trigger _ _ _ _ hd htr
  · exact stepIter_txCount_of_not_rx _ _ _ _ (hnrx j hj)
  · exact hj ▸ stepIter_offsetIdx_of_rx_trigger _ _ _ _ hd htr
  · exact stepIter_offsetIdx_of_not_rx _ _ _ _ (hnrx j hj)

private structure T8 where (dst t0 t1 t2 t3 t4 t5 t6 : ℕ) deriving DecidableEq
private def nextMod (m d k : ℕ) : ℕ := let r := k % m; cond (Nat.blt r (m - 1)) r d
private def iterPow2 {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => f x | k + 1, x => iterPow2 f k (iterPow2 f k x)
private lemma iterPow2_spec {α : Type*} (f : α → α) (k : ℕ) (x : α) :
    iterPow2 f k x = f^[2 ^ k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [iterPow2, ih, ih, ← Function.iterate_add_apply, Nat.pow_succ, Nat.mul_two]
private def checkPow {α : Type*} [BEq α] (f : α → α) (k : ℕ) :
    ℕ → α → List α → Option (α × List α)
  | 0, a, [] => some (a, [])
  | 0, a, c :: xs => if iterPow2 f k a == c then some (c, xs) else none
  | d + 1, a, xs => match checkPow f k d a xs with
    | none => none
    | some (m, []) => some (m, [])
    | some (m, ys) => checkPow f k d m ys
private lemma checkPow_spec {α : Type*} [BEq α] [LawfulBEq α] (f : α → α) (k : ℕ) :
    ∀ (d : ℕ) (a : α) (xs : List α) (b : α) (ys : List α),
      checkPow f k d a xs = some (b, ys) →
      f^[2 ^ k * (xs.length - ys.length)] a = b ∧ ys.length ≤ xs.length
  | 0, a, [], b, ys, h => by
    simp only [checkPow, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp
  | 0, a, c :: xs, b, ys, h => by
    simp only [checkPow] at h; split_ifs at h with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    simp [← iterPow2_spec, beq_iff_eq.mp hc]
  | d + 1, a, xs, b, ys, h => by
    simp only [checkPow] at h; cases h1 : checkPow f k d a xs with
    | none => simp [h1] at h
    | some p =>
      rcases p with ⟨m, r⟩; simp only [h1] at h; have ih1 := checkPow_spec f k d a xs m r h1
      cases r with
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ih1
      | cons y yr =>
        have ih2 := checkPow_spec f k d m (y :: yr) b ys h
        have hlen : xs.length - ys.length =
            ((y :: yr).length - ys.length) + (xs.length - (y :: yr).length) := by omega
        exact ⟨by rw [hlen, Nat.mul_add, Function.iterate_add_apply, ih1.1, ih2.1],
          le_trans ih2.2 ih1.2⟩
private lemma checkPow_full {α : Type*} [BEq α] [LawfulBEq α] (f : α → α) (k d : ℕ)
    (a : α) (xs : List α) (b : α)
    (h : (match checkPow f k d a xs with | some (b', []) => b' == b | _ => false) = true) :
    f^[2 ^ k * xs.length] a = b := by
  cases hc : checkPow f k d a xs with | none => simp [hc] at h | some p =>
  rcases p with ⟨b', r⟩; cases r with | cons _ _ => simp [hc] at h | nil =>
  simp only [hc, beq_iff_eq] at h; subst h; simpa using (checkPow_spec f k d a xs b' [] hc).1
private lemma simRel_iter {V : Type*} {stepS : ConsensusIter V → ConsensusIter V}
    {stepT : T8 → T8} {R : ConsensusIter V → T8 → Prop}
    (hstep : ∀ {s t}, R s t → (stepT t).dst < 7 → R (stepS s) (stepT t))
    (hfix : ∀ s : T8, ¬ s.dst < 7 → stepT s = s) :
    ∀ n s t, R s t → (stepT^[n] t).dst < 7 → R (stepS^[n] s) (stepT^[n] t)
  | 0, _, _, h, _ => h
  | n + 1, s, t, h, hdst => by
    have hfix_m : ∀ {u}, ¬ u.dst < 7 → ∀ m, stepT^[m] u = u := fun hu m ↦ by induction m with
      | zero => rfl | succ _ ih => rw [Function.iterate_succ_apply', ih, hfix _ hu]
    have hlt : (stepT t).dst < 7 := by
      by_contra hge; rw [Function.iterate_succ_apply, hfix_m hge n] at hdst; exact hge hdst
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]; exact simRel_iter hstep hfix n
      _ _ (hstep h hlt) (by simpa [Function.iterate_succ_apply] using hdst)

end ComputableSimulator

/-! ### Theorem 1 and Theorem 3 Bound Counterexamples on `Fin 8` -/

section CliqueSinkCounterexample

/-- Eight-vertex `Clique-sink0` digraph on `Fin 8`. -/
def cliqueSinkDigraph : Digraph (Fin 8) where
  Adj u v :=
    if u = 0 then v = 1 else if u = 7 then v = 0 else v.val < u.val ∨ v.val = u.val + 1
theorem cliqueSinkDigraph_def : cliqueSinkDigraph = ⟨fun u v : Fin 8 ↦
    if u = 0 then v = 1 else if u = 7 then v = 0 else v.val < u.val ∨ v.val = u.val + 1⟩ := by rfl
@[simp] theorem cliqueSinkDigraph_adj (u v : Fin 8) : cliqueSinkDigraph.Adj u v ↔
    if u = 0 then v = 1 else if u = 7 then v = 0 else v.val < u.val ∨ v.val = u.val + 1 := by rfl
private instance instDecidableRelCliqueSinkAdj : DecidableRel cliqueSinkDigraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
  (if u = 0 then v = 1 else if u = 7 then v = 0 else v.val < u.val ∨ v.val = u.val + 1))
theorem cliqueSinkDigraph_isLoopless : cliqueSinkDigraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro v; fin_cases v <;> decide
theorem cliqueSinkDigraph_isStronglyConnected : cliqueSinkDigraph.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]; intro u v
  have toZ : ∀ a : Fin 8, Relation.ReflTransGen cliqueSinkDigraph.Adj a 0 := fun a ↦ by
    fin_cases a <;> (first | exact .refl | exact .single (by decide))
  have fromZ : ∀ n (hn : n < 8), Relation.ReflTransGen cliqueSinkDigraph.Adj 0 ⟨n, hn⟩ := by
    intro n; induction n with | zero => exact fun _ ↦ .refl | succ n ih =>
      intro hn; cases n with | zero => exact .single (by simp) | succ n =>
        exact (ih (by omega)).trans (.single (by simp [Fin.ext_iff]; omega))
  exact (toZ u).trans (fromZ v.1 v.2)

private def cliqueSinkOutDeg (v : Fin 8) : ℕ :=
  if v = 0 then 1 else if v = 7 then 1 else v.val + 1
private def cliqueSinkPort (v : Fin 8) (k : ℕ) : Fin 8 :=
  if _hv0 : v = 0 then 1 else if hv7 : v = 7 then 0 else if _hk : k < v.val then ⟨k, by omega⟩
  else ⟨v.val + 1, by have : v.val ≠ 7 := fun h ↦ hv7 (Fin.ext h); have := v.isLt; omega⟩
private lemma cliqueSinkPort_val {v : Fin 8} (hv0 : v ≠ 0) (hv7 : v ≠ 7) (k : ℕ) :
    (cliqueSinkPort v k).1 = if k < v.1 then k else v.1 + 1 := by
  simp [cliqueSinkPort, hv0, hv7]; split_ifs <;> rfl
private lemma cliqueSink_outDegree_eq (v : Fin 8) :
    cliqueSinkDigraph.outDegree v = cliqueSinkOutDeg v := by
  rw [Digraph.outDegree_eq_card_filter]; fin_cases v <;> decide
theorem cliqueSink_outDegree_pos (v : Fin 8) : 0 < cliqueSinkDigraph.outDegree v := by
  rw [cliqueSink_outDegree_eq]; fin_cases v <;> decide
theorem cliqueSink_arcCount : cliqueSinkDigraph.arcCount = 29 := by
  rw [Digraph.arcCount_eq_card_filter]; decide
private def cliqueSinkPortEquiv (v : Fin 8) :
    Fin (cliqueSinkOutDeg v) ≃ cliqueSinkDigraph.outNeighborSet v where
  toFun k := ⟨cliqueSinkPort v k.1, by
    rw [Digraph.mem_outNeighborSet_iff, cliqueSinkDigraph_adj]
    fin_cases v <;> fin_cases k <;> decide⟩
  invFun w := ⟨if v = 0 ∨ v = 7 then 0 else if w.1.val < v.val then w.1.val else v.val, by
    have hw := (Digraph.mem_outNeighborSet_iff).mp w.2; rw [cliqueSinkDigraph_adj] at hw
    rcases w with ⟨w, _⟩; fin_cases v <;> fin_cases w <;> simp_all [cliqueSinkOutDeg]⟩
  left_inv k := by ext; fin_cases v <;> fin_cases k <;> decide
  right_inv w := Subtype.ext <| by
    have hw := (Digraph.mem_outNeighborSet_iff).mp w.2; rw [cliqueSinkDigraph_adj] at hw
    rcases w with ⟨w, _⟩; fin_cases v <;> fin_cases w <;> simp_all [cliqueSinkPort]
/-- Explicit round-robin port ordering for `cliqueSinkDigraph`. -/
def cliqueSinkPortOrder : cliqueSinkDigraph.OutNeighborOrdering :=
  fun v ↦ (Equiv.cast (congrArg Fin (cliqueSink_outDegree_eq v))).trans (cliqueSinkPortEquiv v)
private lemma cliqueSinkPortOrder_eq (v : Fin 8) (k : ℕ)
    (hk : k < cliqueSinkDigraph.outDegree v) :
    (cliqueSinkPortOrder v ⟨k, hk⟩).1 = cliqueSinkPort v k := by
  change cliqueSinkPort v (Equiv.cast (congrArg Fin (cliqueSink_outDegree_eq v)) ⟨k, hk⟩).1 = _
  rw [cast_fin_val (cliqueSink_outDegree_eq v)]

/-- Initial states `![10, 0, 0, 0, 0, 0, 0, 0]` on `Fin 8`. -/
def cliqueSinkInitY : Fin 8 → ℤ := ![10, 0, 0, 0, 0, 0, 0, 0]
theorem cliqueSinkInitY_def : cliqueSinkInitY = ![10, 0, 0, 0, 0, 0, 0, 0] := by rfl
@[simp] theorem cliqueSinkInitY_apply (i : Fin 8) :
    cliqueSinkInitY i = ![10, 0, 0, 0, 0, 0, 0, 0] i := by rfl
private lemma cliqueSinkInitY_sum : ∑ l : Fin 8, cliqueSinkInitY l = 10 := by decide

private def cp8_5 : List (SimNode 8) :=
  [⟨0,0,0,7,3,2,none⟩, ⟨0,0,10,8,4,3,none⟩, ⟨0,0,10,8,3,2,some (3, 10, 8)⟩, ⟨0,0,0,1,1,0,none⟩,
   ⟨0,0,0,1,1,0,none⟩, ⟨0,0,0,1,1,0,none⟩, ⟨0,0,0,1,1,0,none⟩, ⟨0,0,0,1,1,0,none⟩]
private def cp8_10 : List (SimNode 8) :=
  [⟨0,0,10,8,4,3,none⟩,⟨0,0,10,8,6,5,none⟩,⟨0,0,10,8,4,3,some (0,10,8)⟩,⟨0,0,10,8,2,1,none⟩,
   ⟨0,0,0,1,1,0,none⟩,⟨0,0,0,1,1,0,none⟩,⟨0,0,0,1,1,0,none⟩,⟨0,0,0,1,1,0,none⟩]
private lemma cliqueSink_step10 : runIter cliqueSinkDigraph cliqueSinkPortOrder
    cliqueSink_outDegree_pos (fun _ _ ↦ 0) cliqueSinkInitY 10 = decodeSim cp8_10 := by
  rw [← decodeSim_iter cliqueSinkDigraph cliqueSinkPortOrder cliqueSink_outDegree_pos
    (fun _ _ ↦ 0) cliqueSinkInitY cliqueSinkOutDeg cliqueSinkPort cliqueSink_outDegree_eq
    cliqueSinkPortOrder_eq 10, show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply,
    (by decide : (stepSim cliqueSinkOutDeg cliqueSinkPort (fun _ _ ↦ 0))^[5]
      (initSim (fun v ↦ cliqueSinkPort v 0) cliqueSinkInitY) = cp8_5),
    (by decide : (stepSim cliqueSinkOutDeg cliqueSinkPort (fun _ _ ↦ 0))^[5] cp8_5 = cp8_10)]
private def stepT8 : T8 → T8
  | ⟨0, t0, t1, t2, t3, t4, t5, t6⟩ => ⟨1, t0 + 1, t1, t2, t3, t4, t5, t6⟩
  | ⟨1, t0, t1, t2, t3, t4, t5, t6⟩ =>
      ⟨cond (Nat.beq (t1 % 2) 0) 0 2, t0, t1 + 1, t2, t3, t4, t5, t6⟩
  | ⟨2, t0, t1, t2, t3, t4, t5, t6⟩ => ⟨nextMod 3 3 t2, t0, t1, t2 + 1, t3, t4, t5, t6⟩
  | ⟨3, t0, t1, t2, t3, t4, t5, t6⟩ => ⟨nextMod 4 4 t3, t0, t1, t2, t3 + 1, t4, t5, t6⟩
  | ⟨4, t0, t1, t2, t3, t4, t5, t6⟩ => ⟨nextMod 5 5 t4, t0, t1, t2, t3, t4 + 1, t5, t6⟩
  | ⟨5, t0, t1, t2, t3, t4, t5, t6⟩ => ⟨nextMod 6 6 t5, t0, t1, t2, t3, t4, t5 + 1, t6⟩
  | ⟨6, t0, t1, t2, t3, t4, t5, t6⟩ => ⟨nextMod 7 7 t6, t0, t1, t2, t3, t4, t5, t6 + 1⟩
  | s => s
private def cps8 : List T8 :=
  [⟨3,23,32,18,6,2,1,1⟩, ⟨4,41,56,33,12,3,1,1⟩, ⟨1,60,80,46,17,5,2,1⟩, ⟨3,79,106,60,21,6,2,1⟩,
   ⟨2,98,132,73,26,7,2,1⟩, ⟨1,116,156,89,31,8,2,1⟩, ⟨2,134,180,102,37,10,3,1⟩,
   ⟨1,154,205,116,41,11,3,1⟩, ⟨0,172,231,130,46,12,3,1⟩, ⟨1,191,255,145,51,13,3,1⟩,
   ⟨1,209,279,158,57,15,4,1⟩, ⟨1,228,304,172,62,16,4,1⟩, ⟨2,246,330,186,67,17,4,1⟩,
   ⟨3,264,354,201,72,19,4,1⟩, ⟨0,283,378,214,77,21,5,1⟩, ⟨3,302,404,228,81,22,5,1⟩,
   ⟨1,321,429,242,86,23,5,1⟩, ⟨1,338,452,256,92,25,6,2⟩, ⟨3,357,478,270,96,26,6,2⟩,
   ⟨1,377,503,283,101,27,6,2⟩, ⟨1,395,528,298,106,28,6,2⟩, ⟨0,412,552,312,112,30,7,2⟩,
   ⟨1,433,577,325,116,31,7,2⟩, ⟨0,451,603,339,121,32,7,2⟩, ⟨3,470,628,354,125,33,7,2⟩,
   ⟨0,488,653,368,131,34,7,2⟩, ⟨1,507,677,381,136,36,8,2⟩, ⟨1,526,703,395,140,37,8,2⟩,
   ⟨2,545,728,409,145,38,8,2⟩, ⟨1,563,752,424,151,39,8,2⟩, ⟨1,581,776,438,156,41,9,2⟩,
   ⟨1,600,802,452,160,42,9,2⟩, ⟨0,619,827,466,165,43,9,2⟩, ⟨2,637,852,480,171,44,9,2⟩,
   ⟨2,656,876,493,176,46,10,2⟩, ⟨1,675,901,507,181,47,10,2⟩, ⟨1,693,926,522,186,48,10,2⟩,
   ⟨1,712,951,536,191,49,10,2⟩, ⟨1,730,975,549,196,52,11,2⟩, ⟨0,748,1000,564,201,53,11,2⟩,
   ⟨1,768,1025,577,206,54,11,2⟩, ⟨0,785,1049,592,211,55,12,3⟩, ⟨4,804,1074,606,216,56,12,3⟩,
   ⟨1,823,1099,620,220,58,12,3⟩, ⟨0,841,1124,634,226,59,12,3⟩, ⟨1,861,1149,647,230,60,13,3⟩,
   ⟨2,880,1174,661,235,61,13,3⟩, ⟨1,898,1198,676,240,63,13,3⟩, ⟨2,917,1224,689,245,64,13,3⟩,
   ⟨0,935,1249,703,250,65,14,3⟩, ⟨2,954,1274,717,255,66,14,3⟩, ⟨2,973,1300,731,259,67,14,3⟩,
   ⟨1,992,1323,745,265,69,14,3⟩, ⟨0,1009,1348,760,270,70,15,3⟩, ⟨2,1029,1374,773,274,71,15,3⟩,
   ⟨0,1047,1399,788,279,72,15,3⟩, ⟨1,1066,1422,802,285,74,15,3⟩, ⟨2,1084,1448,815,290,75,16,3⟩,
   ⟨1,1103,1472,830,295,76,16,3⟩, ⟨0,1121,1497,844,300,78,16,3⟩, ⟨3,1140,1522,858,305,79,16,3⟩,
   ⟨1,1159,1546,871,310,81,17,3⟩, ⟨2,1177,1572,885,315,82,17,3⟩, ⟨3,1195,1596,900,320,84,17,3⟩,
   ⟨0,1213,1620,913,326,85,18,4⟩, ⟨2,1233,1646,926,330,86,18,4⟩, ⟨0,1251,1671,941,335,87,18,4⟩,
   ⟨1,1270,1694,955,341,89,18,4⟩, ⟨2,1289,1720,968,345,90,19,4⟩, ⟨0,1308,1745,982,350,91,19,4⟩,
   ⟨0,1326,1770,997,355,92,19,4⟩, ⟨0,1344,1794,1011,361,94,19,4⟩, ⟨1,1364,1819,1024,365,95,20,4⟩,
   ⟨0,1382,1845,1038,370,96,20,4⟩, ⟨0,1401,1871,1052,374,97,20,4⟩, ⟨1,1420,1895,1067,379,98,20,4⟩,
   ⟨1,1438,1918,1081,385,100,21,4⟩, ⟨3,1457,1944,1095,389,101,21,4⟩,
   ⟨2,1476,1970,1108,394,102,21,4⟩, ⟨1,1494,1994,1124,399,103,21,4⟩,
   ⟨3,1512,2018,1137,405,105,22,4⟩, ⟨1,1532,2043,1150,410,106,22,4⟩,
   ⟨1,1550,2068,1165,415,107,22,4⟩, ⟨1,1568,2092,1179,421,109,22,4⟩,
   ⟨0,1587,2117,1192,425,111,23,4⟩, ⟨0,1605,2143,1206,430,112,23,4⟩,
   ⟨3,1624,2168,1221,434,113,23,4⟩, ⟨1,1642,2190,1234,440,116,24,5⟩,
   ⟨0,1660,2216,1248,445,117,24,5⟩, ⟨1,1680,2241,1262,449,118,24,5⟩,
   ⟨2,1698,2266,1276,455,119,24,5⟩, ⟨0,1716,2290,1290,460,121,25,5⟩,
   ⟨2,1736,2316,1303,464,122,25,5⟩, ⟨1,1755,2340,1318,469,123,25,5⟩,
   ⟨3,1773,2366,1332,474,124,25,5⟩, ⟨0,1791,2391,1346,479,125,26,5⟩,
   ⟨2,1810,2416,1359,484,127,26,5⟩, ⟨1,1829,2440,1374,489,128,26,5⟩,
   ⟨2,1848,2466,1387,494,129,26,5⟩, ⟨2,1866,2490,1402,499,130,27,5⟩,
   ⟨0,1884,2515,1416,504,132,27,5⟩, ⟨3,1903,2540,1431,508,133,27,5⟩,
   ⟨0,1922,2565,1444,514,134,27,5⟩, ⟨1,1940,2588,1458,520,136,28,5⟩]
private lemma stepT8_6718 :
    stepT8^[6718] ⟨0, 4, 6, 4, 2, 1, 1, 1⟩ = ⟨1, 1959, 2613, 1471, 524, 137, 28, 5⟩ := by
  rw [show (6718 : ℕ) = 62 + 2 ^ 6 * cps8.length from rfl, Function.iterate_add_apply,
    checkPow_full stepT8 6 7 ⟨0,4,6,4,2,1,1,1⟩ cps8 ⟨1,1940,2588,1458,520,136,28,5⟩ (by decide)]
  decide
private def SimRel8 (s : ConsensusIter (Fin 8)) (t : T8) : Prop :=
  t.dst < 7 ∧ (∀ j : Fin 8, s.bufY j = 0 ∧ s.bufZ j = 0) ∧
  (∀ j : Fin 8, (s.stateZ j = 8 ∧ s.stateY j = 10) ∨ (s.stateZ j = 1 ∧ s.stateY j = 0)) ∧
  s.stateZ 7 = 1 ∧ s.stateY 7 = 0 ∧
  (s.txCount 0 = t.t0 ∧ s.txCount 1 = t.t1 ∧ s.txCount 2 = t.t2 ∧ s.txCount 3 = t.t3 ∧
    s.txCount 4 = t.t4 ∧ s.txCount 5 = t.t5 ∧ s.txCount 6 = t.t6) ∧
  (∃ src d : Fin 8, d.1 = t.dst ∧ s.flight src = some (d, 10, 8) ∧ ∀ i ≠ src, s.flight i = none)
private lemma simRel8_init10 : SimRel8 (decodeSim cp8_10) ⟨0, 4, 6, 4, 2, 1, 1, 1⟩ := by
  refine ⟨by decide, fun j ↦ ?_, fun j ↦ ?_, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨2, 0, rfl, rfl, fun i hi ↦ ?_⟩⟩ <;>
    first | (fin_cases j <;> simp [decodeSim, simGet, cp8_10]) |
      (fin_cases i <;> simp_all [decodeSim, simGet, cp8_10])
private lemma simRel8_step {s : ConsensusIter (Fin 8)} {t : T8}
    (h : SimRel8 s t) (hdst' : (stepT8 t).dst < 7) :
    SimRel8 (stepIter cliqueSinkDigraph cliqueSinkPortOrder cliqueSink_outDegree_pos
      (fun _ _ ↦ 0) s) (stepT8 t) := by
  rcases h with ⟨hdst, hbuf, hst, hs7Z, hs7Y, ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6⟩,
    src, d, hdval, hfl, hfl0⟩
  have htrig : triggersCond s d 10 8 := by
    rw [triggersCond_iff]; rcases hst d with ⟨hz, hy⟩ | ⟨hz, hy⟩ <;> simp [hz, hy]
  rcases singleFlight_step cliqueSinkDigraph cliqueSinkPortOrder cliqueSink_outDegree_pos
    (fun _ _ ↦ 0) hfl hfl0 (hbuf d) htrig with
    ⟨hsbY, hsbZ, hssY, hssZ, htx_eq, _, hfl_d, hfl_eq⟩
  have hdlt : d.1 < 7 := hdval ▸ hdst
  have hd7 : (7 : Fin 8) ≠ d := fun heq ↦ by simp [← heq] at hdlt
  rw [cliqueSinkPortOrder_eq d _ (Nat.mod_lt _ (cliqueSink_outDegree_pos d)),
    cliqueSink_outDegree_eq] at hfl_d
  rcases t with ⟨td, t0, t1, t2, t3, t4, t5, t6⟩; dsimp only at hdval
  refine ⟨hdst', fun j ↦ by by_cases hj : j = d <;> simp [hsbY, hsbZ, hj, (hbuf j).1, (hbuf j).2],
    fun j ↦ by by_cases hj : j = d <;> simp [hssY, hssZ, hj, hst j],
    by simp [hssZ, hd7, hs7Z], by simp [hssY, hd7, hs7Y], ?_⟩
  fin_cases d <;> dsimp only at hdlt hdval <;> try omega
  all_goals subst hdval; refine ⟨⟨by simp [htx_eq, stepT8, ht0], by simp [htx_eq, stepT8, ht1],
    by simp [htx_eq, stepT8, ht2], by simp [htx_eq, stepT8, ht3], by simp [htx_eq, stepT8, ht4],
    by simp [htx_eq, stepT8, ht5], by simp [htx_eq, stepT8, ht6]⟩, _, _, ?_,
    by simpa using hfl_d, hfl_eq⟩
  all_goals first
    | rfl | (simp [stepT8, ht1, cliqueSinkOutDeg, cliqueSinkPort]; split_ifs <;> omega)
    | simp [stepT8, nextMod, ht2, ht3, ht4, ht5, ht6, cliqueSinkOutDeg, cliqueSinkPort_val]

/-- Refutation of the `n * m^2` convergence-time bound for the baseline protocol on `Fin 8`. -/
theorem conver_quant_av_bound_false :
    ¬ AchievesQuantizedConsensusWithin cliqueSinkInitY
      (baselineRun cliqueSinkDigraph cliqueSinkPortOrder cliqueSink_outDegree_pos cliqueSinkInitY)
      (Fintype.card (Fin 8) * cliqueSinkDigraph.arcCount ^ 2) := by
  intro h; rw [achievesQuantizedConsensusWithin_iff] at h; obtain ⟨k₀, hk₀, hcons⟩ := h
  have h6728 := hcons 6728 (by rw [Fintype.card_fin, cliqueSink_arcCount] at hk₀; omega)
  rw [consensusAtStep_iff, baselineRun_def, runIter_def, show (6728 : ℕ) = 6718 + 10 from rfl,
    Function.iterate_add_apply, ← runIter_def, cliqueSink_step10] at h6728
  have hfix : ∀ s : T8, ¬ s.dst < 7 → stepT8 s = s := fun ⟨d, _, _, _, _, _, _, _⟩ hd ↦
    match d with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => absurd (by dsimp; decide) hd | _ + 7 => rfl
  obtain ⟨_, _, _, _, hs7Y, _⟩ :=
    simRel_iter simRel8_step hfix 6718 _ _ simRel8_init10 (by rw [stepT8_6718]; decide)
  obtain ⟨α, _, hY, _⟩ := h6728 7; rw [hs7Y, cliqueSinkInitY_sum] at hY; omega
/-- Existential counterexample refuting the `n * m^2` baseline convergence bound on `Fin 8`. -/
theorem conver_quant_av_bound_counterexample :
    ∃ (D : Digraph (Fin 8)) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
      (y₀ : Fin 8 → ℤ), D.IsLoopless ∧ D.IsStronglyConnected ∧
        ¬ AchievesQuantizedConsensusWithin y₀ (baselineRun D P hpos y₀)
            (Fintype.card (Fin 8) * D.arcCount ^ 2) :=
  ⟨cliqueSinkDigraph, cliqueSinkPortOrder, cliqueSink_outDegree_pos, cliqueSinkInitY,
    cliqueSinkDigraph_isLoopless, cliqueSinkDigraph_isStronglyConnected,
    conver_quant_av_bound_false⟩

private lemma alg2YInit_zero {V : Type*} [Fintype V] (D : Digraph V) (y₀ : V → ℤ) :
    alg2YInit D (fun _ _ ↦ 0) y₀ = y₀ := by
  classical funext j; rw [alg2YInit_def, alg2UInit_def]; simp
/-- Validity of the zero edge-offset assignment on `Set.univ` for Algorithm 2. -/
theorem cliqueSink_alg2_valid :
    IsValidAlg2Offsets (Set.univ : Set (Fin 8)) ∅ (fun _ _ ↦ 0) := by
  rw [isValidAlg2Offsets_iff]; intro i _ _; rfl
/-- Refutation of the `n * m^2` convergence-time bound for Algorithm 2 on `Fin 8`. -/
theorem privacy_conver_quant_av_alg2_bound_false :
    ¬ AchievesQuantizedConsensusWithin cliqueSinkInitY
      (alg2Run cliqueSinkDigraph cliqueSinkPortOrder cliqueSink_outDegree_pos
        (fun _ _ ↦ 0) cliqueSinkInitY)
      (Fintype.card (Fin 8) * cliqueSinkDigraph.arcCount ^ 2) :=
  (congrArg (¬ AchievesQuantizedConsensusWithin cliqueSinkInitY · _) (funext fun k ↦ by
    rw [alg2Run_def, baselineRun_def, alg2YInit_zero])).mpr conver_quant_av_bound_false
/-- Existential counterexample refuting the `n * m^2` Algorithm 2 convergence bound on `Fin 8`. -/
theorem privacy_conver_quant_av_alg2_bound_counterexample :
    ∃ (D : Digraph (Fin 8)) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
      (Vp Vc : Set (Fin 8)) (uEdge : Fin 8 → Fin 8 → ℤ) (y₀ : Fin 8 → ℤ),
      D.IsLoopless ∧ D.IsStronglyConnected ∧ IsValidAlg2Offsets Vp Vc uEdge ∧
        ¬ AchievesQuantizedConsensusWithin y₀ (alg2Run D P hpos uEdge y₀)
            (Fintype.card (Fin 8) * D.arcCount ^ 2) :=
  ⟨cliqueSinkDigraph, cliqueSinkPortOrder, cliqueSink_outDegree_pos, Set.univ, ∅, fun _ _ ↦ 0,
    cliqueSinkInitY, cliqueSinkDigraph_isLoopless, cliqueSinkDigraph_isStronglyConnected,
    cliqueSink_alg2_valid, privacy_conver_quant_av_alg2_bound_false⟩

end CliqueSinkCounterexample

/-! ### Theorem 2 Bound Counterexample on `Fin 7` -/

section Thm2Counterexample

/-- Seven-vertex, `16`-arc strongly connected loopless digraph on `Fin 7`. -/
def thm2Digraph : Digraph (Fin 7) where
  Adj u v := if u = 0 then v = 1 else if u = 1 then v = 0 ∨ v = 2
    else if u = 6 then v = 0 else v = 0 ∨ v = 1 ∨ v.val = u.val + 1
theorem thm2Digraph_def : thm2Digraph = ⟨fun u v : Fin 7 ↦
    if u = 0 then v = 1 else if u = 1 then v = 0 ∨ v = 2
    else if u = 6 then v = 0 else v = 0 ∨ v = 1 ∨ v.val = u.val + 1⟩ := by rfl
@[simp] theorem thm2Digraph_adj (u v : Fin 7) : thm2Digraph.Adj u v ↔
    if u = 0 then v = 1 else if u = 1 then v = 0 ∨ v = 2
    else if u = 6 then v = 0 else v = 0 ∨ v = 1 ∨ v.val = u.val + 1 := by rfl
private instance instDecidableRelThm2Adj : DecidableRel thm2Digraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable
  (if u = 0 then v = 1 else if u = 1 then v = 0 ∨ v = 2
    else if u = 6 then v = 0 else v = 0 ∨ v = 1 ∨ v.val = u.val + 1))
theorem thm2Digraph_isLoopless : thm2Digraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro v; fin_cases v <;> decide
theorem thm2Digraph_isStronglyConnected : thm2Digraph.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]; intro u v
  have toZ : ∀ a : Fin 7, Relation.ReflTransGen thm2Digraph.Adj a 0 := fun a ↦ by
    fin_cases a <;> (first | exact .refl | exact .single (by decide))
  have fromZ : ∀ n (hn : n < 7), Relation.ReflTransGen thm2Digraph.Adj 0 ⟨n, hn⟩ := by
    intro n; induction n with | zero => exact fun _ ↦ .refl | succ n ih =>
      rintro hn; rcases n with _ | _ | n <;> [exact .single (by simp);
        exact (ih (by omega)).trans (.single (by simp));
        exact (ih (by omega)).trans (.single (by simp [Fin.ext_iff]; omega))]
  exact (toZ u).trans (fromZ v.1 v.2)

private def thm2OutDeg (v : Fin 7) : ℕ :=
  if v = 0 then 1 else if v = 1 then 2 else if v = 6 then 1 else 3
private def thm2Port (v : Fin 7) (k : ℕ) : Fin 7 :=
  if _hv0 : v = 0 then 1 else if _hv1 : v = 1 then (if k = 0 then 0 else 2)
  else if hv6 : v = 6 then 0 else if _hk0 : k = 0 then 0 else if _hk1 : k = 1 then 1
  else ⟨v.val + 1, by have : v.val ≠ 6 := fun h ↦ hv6 (Fin.ext h); have := v.isLt; omega⟩
private lemma thm2Port_val {v : Fin 7} (hv0 : v ≠ 0) (hv1 : v ≠ 1) (hv6 : v ≠ 6) (k : ℕ) :
    (thm2Port v k).1 = if k = 0 then 0 else if k = 1 then 1 else v.1 + 1 := by
  simp [thm2Port, hv0, hv1, hv6]; split_ifs <;> rfl
private lemma thm2_outDegree_eq (v : Fin 7) : thm2Digraph.outDegree v = thm2OutDeg v := by
  rw [Digraph.outDegree_eq_card_filter]; fin_cases v <;> decide
theorem thm2_outDegree_pos (v : Fin 7) : 0 < thm2Digraph.outDegree v := by
  rw [thm2_outDegree_eq]; fin_cases v <;> decide
theorem thm2_arcCount : thm2Digraph.arcCount = 16 := by
  rw [Digraph.arcCount_eq_card_filter]; decide
private def thm2PortEquiv (v : Fin 7) : Fin (thm2OutDeg v) ≃ thm2Digraph.outNeighborSet v where
  toFun k := ⟨thm2Port v k.1, by
    rw [Digraph.mem_outNeighborSet_iff, thm2Digraph_adj]; fin_cases v <;> fin_cases k <;> decide⟩
  invFun w := ⟨if v = 0 ∨ v = 6 then 0 else if v = 1 then (if w.1 = 0 then 0 else 1)
      else if w.1 = 0 then 0 else if w.1 = 1 then 1 else 2, by
    have hw := (Digraph.mem_outNeighborSet_iff).mp w.2; rw [thm2Digraph_adj] at hw
    rcases w with ⟨w, _⟩; fin_cases v <;> fin_cases w <;> simp_all [thm2OutDeg]⟩
  left_inv k := by ext; fin_cases v <;> fin_cases k <;> decide
  right_inv w := Subtype.ext <| by
    have hw := (Digraph.mem_outNeighborSet_iff).mp w.2; rw [thm2Digraph_adj] at hw
    rcases w with ⟨w, _⟩; fin_cases v <;> fin_cases w <;> simp_all [thm2Port]
/-- Explicit round-robin port ordering for `thm2Digraph`. -/
def thm2PortOrder : thm2Digraph.OutNeighborOrdering :=
  fun v ↦ (Equiv.cast (congrArg Fin (thm2_outDegree_eq v))).trans (thm2PortEquiv v)
private lemma thm2PortOrder_eq (v : Fin 7) (k : ℕ) (hk : k < thm2Digraph.outDegree v) :
    (thm2PortOrder v ⟨k, hk⟩).1 = thm2Port v k := by
  change thm2Port v (Equiv.cast (congrArg Fin (thm2_outDegree_eq v)) ⟨k, hk⟩).1 = thm2Port v k
  rw [cast_fin_val (thm2_outDegree_eq v)]

/-- Privacy-preserving node subset `{6}` for the `Fin 7` counterexample. -/
def thm2Vp : Set (Fin 7) := {6}
/-- Curious node subset `{0}` for the `Fin 7` counterexample. -/
def thm2Vc : Set (Fin 7) := {0}
/-- Ordinary node subset `{1, 2, 3, 4, 5}` for the `Fin 7` counterexample. -/
def thm2Vn : Set (Fin 7) := {1, 2, 3, 4, 5}
theorem thm2Vp_def : thm2Vp = ({6} : Set (Fin 7)) := by rfl
theorem thm2Vc_def : thm2Vc = ({0} : Set (Fin 7)) := by rfl
theorem thm2Vn_def : thm2Vn = ({1, 2, 3, 4, 5} : Set (Fin 7)) := by rfl
theorem thm2_isNodePartition : IsNodePartition thm2Vp thm2Vc thm2Vn := by
  rw [isNodePartition_iff]; refine ⟨by simp [thm2Vp, thm2Vc], by simp [thm2Vp, thm2Vn],
    by simp [thm2Vc, thm2Vn], by ext x; fin_cases x <;> simp [thm2Vp, thm2Vc, thm2Vn]⟩
/-- Offset schedule length `L 6 = 14` (and `0` elsewhere) on `Fin 7`. -/
def thm2L (v : Fin 7) : ℕ := if v = 6 then 14 else 0
@[simp] theorem thm2L_apply (v : Fin 7) : thm2L v = if v = 6 then 14 else 0 := by rfl
/-- Strict Algorithm 1 offset schedule `uSeq 6 l = 1` for `l ≤ 14` (and `0` elsewhere). -/
def thm2USeq (v : Fin 7) (l : ℕ) : ℤ := if v = 6 ∧ l ≤ 14 then 1 else 0
@[simp] theorem thm2USeq_apply (v : Fin 7) (l : ℕ) :
    thm2USeq v l = if v = 6 ∧ l ≤ 14 then 1 else 0 := by rfl
theorem thm2_strict_offsets : IsStrictAlg1Offsets thm2Digraph thm2Vp thm2L thm2USeq := by
  rw [isStrictAlg1Offsets_iff]; intro j hj; rw [thm2Vp, Set.mem_singleton_iff] at hj; subst hj
  refine ⟨by rw [thm2_outDegree_eq]; decide, fun l hl ↦ ?_, fun l hl ↦ ?_⟩ <;>
    simp only [thm2L_apply, ↓reduceIte] at hl <;> simp [thm2USeq_apply, hl, Nat.not_le_of_lt]
theorem thm2_valid_offsets : IsValidAlg1Offsets thm2Digraph thm2Vp thm2L thm2USeq :=
  thm2_strict_offsets.isValid
/-- Initial states `![10, 0, 0, 0, 0, 0, 0]` on `Fin 7`. -/
def thm2InitY : Fin 7 → ℤ := ![10, 0, 0, 0, 0, 0, 0]
theorem thm2InitY_def : thm2InitY = ![10, 0, 0, 0, 0, 0, 0] := by rfl
@[simp] theorem thm2InitY_apply (i : Fin 7) : thm2InitY i = ![10, 0, 0, 0, 0, 0, 0] i := by rfl
private lemma thm2InitY_sum : ∑ l : Fin 7, thm2InitY l = 10 := by decide

private def thm2Alg1YInit (v : Fin 7) : ℤ := if v = 6 then -15 else thm2InitY v
private lemma alg1YInit_eq_thm2Alg1YInit :
    alg1YInit thm2Vp thm2L thm2USeq thm2InitY = thm2Alg1YInit := by
  funext v; by_cases hv : v = 6
  · subst hv; rw [alg1YInit_mem _ _ _ _ (by simp [thm2Vp]), alg1UInit_def]; decide
  · rw [alg1YInit_notMem _ _ _ _ (by simpa [thm2Vp] using hv)]; simp [thm2Alg1YInit, hv]
private def thm2Offset (v : Fin 7) (idx : ℕ) : ℤ :=
  if v = 6 then (if idx ≤ 14 then 1 else 0) else 0
private lemma alg1StepOffset_eq_thm2Offset : alg1StepOffset thm2Vp thm2USeq = thm2Offset := by
  funext v idx; by_cases hv : v = 6 <;>
    simp [alg1StepOffset_mem, alg1StepOffset_notMem, thm2Vp, hv, thm2Offset]
private def cp7_5 : List (SimNode 7) :=
  [⟨0,0,-15,6,3,2,none⟩, ⟨0,0,-5,7,4,3,none⟩, ⟨0,0,-5,7,3,2,some (3, -5, 7)⟩,
   ⟨0,0,0,1,1,0,none⟩, ⟨0,0,0,1,1,0,none⟩, ⟨0,0,0,1,1,0,none⟩, ⟨0,0,-15,1,1,0,none⟩]
private def cp7_10 : List (SimNode 7) :=
  [⟨0,0,-5,7,4,3,none⟩, ⟨0,0,-5,7,6,5,none⟩, ⟨0,0,-5,7,4,3,some (0, -5, 7)⟩,
   ⟨0,0,-5,7,2,1,none⟩, ⟨0,0,0,1,1,0,none⟩, ⟨0,0,0,1,1,0,none⟩, ⟨0,0,-15,1,1,0,none⟩]
private lemma thm2_step10 : runIter thm2Digraph thm2PortOrder thm2_outDegree_pos
    thm2Offset thm2Alg1YInit 10 = decodeSim cp7_10 := by
  rw [← decodeSim_iter thm2Digraph thm2PortOrder thm2_outDegree_pos thm2Offset thm2Alg1YInit
    thm2OutDeg thm2Port thm2_outDegree_eq thm2PortOrder_eq 10, show (10 : ℕ) = 5 + 5 from rfl,
    Function.iterate_add_apply, (by decide : (stepSim thm2OutDeg thm2Port thm2Offset)^[5]
      (initSim (fun v ↦ thm2Port v 0) thm2Alg1YInit) = cp7_5),
    (by decide : (stepSim thm2OutDeg thm2Port thm2Offset)^[5] cp7_5 = cp7_10)]
private def stepT7 : T8 → T8
  | ⟨0, t0, t1, t2, t3, t4, t5, t6⟩ => ⟨1, t0 + 1, t1, t2, t3, t4, t5, t6⟩
  | ⟨1, t0, t1, t2, t3, t4, t5, t6⟩ =>
      ⟨cond (Nat.beq (t1 % 2) 0) 0 2, t0, t1 + 1, t2, t3, t4, t5, t6⟩
  | ⟨2, t0, t1, t2, t3, t4, t5, t6⟩ => ⟨nextMod 3 3 t2, t0, t1, t2 + 1, t3, t4, t5, t6⟩
  | ⟨3, t0, t1, t2, t3, t4, t5, t6⟩ => ⟨nextMod 3 4 t3, t0, t1, t2, t3 + 1, t4, t5, t6⟩
  | ⟨4, t0, t1, t2, t3, t4, t5, t6⟩ => ⟨nextMod 3 5 t4, t0, t1, t2, t3, t4 + 1, t5, t6⟩
  | ⟨5, t0, t1, t2, t3, t4, t5, t6⟩ => ⟨nextMod 3 6 t5, t0, t1, t2, t3, t4, t5 + 1, t6⟩
  | ⟨6, t0, t1, t2, t3, t4, t5, t6⟩ =>
      cond (Nat.blt t6 15) ⟨0, t0, t1, t2, t3, t4, t5, t6 + 1⟩ ⟨7, t0, t1, t2, t3, t4, t5, t6⟩
  | s => s
private def cps7 : List T8 :=
  [⟨2,23,32,16,6,3,2,1⟩, ⟨2,43,58,29,10,4,2,1⟩, ⟨1,61,82,42,15,6,3,2⟩, ⟨0,81,108,55,19,7,3,2⟩,
   ⟨0,100,135,68,23,8,3,2⟩, ⟨2,120,160,80,27,10,4,2⟩, ⟨2,139,186,93,32,11,4,2⟩,
   ⟨0,158,211,106,36,13,5,2⟩, ⟨1,178,237,119,40,14,5,2⟩, ⟨4,196,262,132,45,15,6,3⟩,
   ⟨2,216,288,144,49,17,6,3⟩, ⟨1,236,313,157,53,18,7,3⟩, ⟨1,255,339,170,57,20,7,3⟩,
   ⟨0,273,365,183,62,21,8,3⟩, ⟨1,293,390,196,66,23,8,3⟩, ⟨1,313,415,208,70,24,9,4⟩,
   ⟨2,332,442,221,74,25,9,4⟩, ⟨1,351,466,234,79,27,10,4⟩, ⟨1,371,492,247,83,28,10,4⟩,
   ⟨1,389,518,260,87,30,11,4⟩, ⟨3,409,544,273,91,31,11,4⟩, ⟨0,427,569,285,96,33,12,5⟩,
   ⟨1,448,594,298,100,34,12,5⟩, ⟨1,467,621,311,104,35,12,5⟩, ⟨3,486,646,324,108,37,13,5⟩,
   ⟨0,505,672,337,113,38,13,5⟩, ⟨1,525,697,349,117,40,14,5⟩, ⟨2,544,724,362,121,41,14,5⟩,
   ⟨0,562,748,375,126,43,15,6⟩, ⟨0,582,774,388,130,44,15,6⟩, ⟨2,602,800,400,134,45,16,6⟩,
   ⟨2,621,826,413,138,47,16,6⟩, ⟨1,640,851,426,143,48,17,6⟩, ⟨0,659,877,439,147,50,17,6⟩,
   ⟨2,679,902,451,151,51,18,7⟩, ⟨3,698,928,465,155,52,18,7⟩, ⟨0,717,953,477,160,54,19,7⟩,
   ⟨0,737,979,490,164,55,19,7⟩, ⟨0,755,1005,503,168,57,20,7⟩, ⟨1,775,1030,516,173,58,20,7⟩,
   ⟨1,794,1055,528,177,60,21,8⟩, ⟨0,814,1081,541,181,61,21,8⟩, ⟨2,833,1108,554,185,62,21,8⟩,
   ⟨0,852,1132,567,190,64,22,8⟩, ⟨1,872,1158,580,194,65,22,8⟩, ⟨2,891,1184,592,198,67,23,8⟩,
   ⟨3,910,1210,606,202,68,23,8⟩, ⟨1,929,1234,618,207,70,24,9⟩, ⟨1,949,1260,631,211,71,24,9⟩,
   ⟨1,968,1286,644,215,72,25,9⟩, ⟨3,987,1312,657,219,74,25,9⟩, ⟨2,1006,1338,669,224,75,26,9⟩,
   ⟨1,1026,1363,682,228,77,26,9⟩, ⟨1,1045,1388,695,232,78,27,10⟩, ⟨4,1064,1414,708,237,79,27,10⟩,
   ⟨1,1084,1439,720,241,81,28,10⟩, ⟨1,1104,1465,733,245,82,28,10⟩, ⟨1,1122,1491,746,249,84,29,10⟩,
   ⟨0,1141,1517,759,254,85,29,10⟩, ⟨2,1160,1542,771,258,87,30,11⟩, ⟨1,1181,1567,784,262,88,30,11⟩,
   ⟨3,1199,1594,798,266,89,30,11⟩, ⟨1,1219,1618,810,271,91,31,11⟩, ⟨0,1238,1645,823,275,92,31,11⟩,
   ⟨1,1257,1670,836,279,94,32,11⟩, ⟨1,1276,1696,849,284,95,32,11⟩, ⟨0,1295,1721,861,288,97,33,12⟩,
   ⟨0,1315,1747,874,292,98,33,12⟩, ⟨0,1334,1773,887,296,99,34,12⟩,
   ⟨0,1353,1798,900,301,101,34,12⟩, ⟨0,1372,1824,913,305,102,35,12⟩,
   ⟨2,1392,1850,925,309,104,35,12⟩, ⟨0,1411,1875,938,313,105,36,13⟩,
   ⟨1,1430,1900,951,318,107,36,13⟩, ⟨2,1450,1926,963,322,108,37,13⟩,
   ⟨2,1470,1952,976,326,109,37,13⟩, ⟨2,1488,1978,989,330,111,38,13⟩,
   ⟨1,1508,2003,1002,335,112,38,13⟩, ⟨0,1526,2028,1015,339,114,39,14⟩,
   ⟨2,1547,2054,1027,343,115,39,14⟩, ⟨4,1565,2080,1041,348,116,39,14⟩,
   ⟨0,1585,2105,1053,352,118,40,14⟩, ⟨1,1605,2131,1066,356,119,40,14⟩,
   ⟨0,1623,2157,1079,360,121,41,14⟩, ⟨0,1642,2183,1092,365,122,41,14⟩,
   ⟨1,1662,2207,1104,369,124,42,15⟩, ⟨1,1682,2233,1117,373,125,42,15⟩]
private lemma stepT7_5622 :
    stepT7^[5622] ⟨0, 4, 6, 4, 2, 1, 1, 1⟩ = ⟨0, 1697, 2255, 1128, 377, 126, 43, 15⟩ := by
  rw [show (5622 : ℕ) = 54 + 2 ^ 6 * cps7.length from rfl, Function.iterate_add_apply,
    checkPow_full stepT7 6 7 ⟨0,4,6,4,2,1,1,1⟩ cps7 ⟨1,1682,2233,1117,373,125,42,15⟩ (by decide)]
  decide
private def SimRel7 (s : ConsensusIter (Fin 7)) (t : T8) : Prop :=
  t.dst < 7 ∧ 1 ≤ t.t6 ∧ t.t6 ≤ 15 ∧ s.offsetIdx 6 = t.t6 - 1 ∧
  (∀ j : Fin 7, s.bufY j = 0 ∧ s.bufZ j = 0) ∧ s.stateZ 0 = 7 ∧
  (∀ j : Fin 7, s.stateZ j = 1 ∨ (s.stateZ j = 7 ∧ s.stateY j ≤ -5 + ((t.t6 - 1 : ℕ) : ℤ))) ∧
  (s.txCount 0 = t.t0 ∧ s.txCount 1 = t.t1 ∧ s.txCount 2 = t.t2 ∧ s.txCount 3 = t.t3 ∧
    s.txCount 4 = t.t4 ∧ s.txCount 5 = t.t5 ∧ s.txCount 6 = t.t6) ∧
  (∃ src d : Fin 7, d.1 = t.dst ∧ s.flight src = some (d, -5 + ((t.t6 - 1 : ℕ) : ℤ), 7) ∧
    ∀ i ≠ src, s.flight i = none)
private lemma simRel7_init10 : SimRel7 (decodeSim cp7_10) ⟨0, 4, 6, 4, 2, 1, 1, 1⟩ := by
  refine ⟨by decide, by decide, by decide, rfl, fun j ↦ ?_, rfl, fun j ↦ ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨2, 0, rfl, rfl, fun i hi ↦ ?_⟩⟩ <;>
    first | (fin_cases j <;> simp [decodeSim, simGet, cp7_10]) |
      (fin_cases i <;> simp_all [decodeSim, simGet, cp7_10])
private lemma simRel7_step {s : ConsensusIter (Fin 7)} {t : T8}
    (h : SimRel7 s t) (hdst' : (stepT7 t).dst < 7) :
    SimRel7 (stepIter thm2Digraph thm2PortOrder thm2_outDegree_pos thm2Offset s) (stepT7 t) := by
  rcases h with ⟨hdst, ht6ge, ht6le, hoff6, hbuf, hs0Z, hst,
    ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6⟩, src, d, hdval, hfl, hfl0⟩
  set py : ℤ := -5 + ((t.t6 - 1 : ℕ) : ℤ)
  have htrig : triggersCond s d py 7 := by
    rw [triggersCond_iff]; rcases hst d with hz | ⟨hz, hy⟩ <;> simp [*]
  rcases singleFlight_step thm2Digraph thm2PortOrder thm2_outDegree_pos thm2Offset
    hfl hfl0 (hbuf d) htrig with ⟨hsbY, hsbZ, hssY, hssZ, htx_eq, hsoff, hfl_d, hfl_eq⟩
  have hdlt : d.1 < 7 := hdval ▸ hdst
  rcases t with ⟨td, t0, t1, t2, t3, t4, t5, t6⟩; dsimp only at ht6ge ht6le hoff6 hdst' hdval
  have h6lt : d = 6 → td = 6 ∧ t6 < 15 := by
    rintro rfl; have : td = 6 := hdval.symm; subst this
    cases htb : Nat.blt t6 15 <;> [simp [stepT7, htb] at hdst'; exact ⟨rfl, Nat.blt_eq.mp htb⟩]
  have ht6' : (stepT7 ⟨td, t0, t1, t2, t3, t4, t5, t6⟩).t6 = if d = 6 then t6 + 1 else t6 := by
    by_cases h6 : d = 6
    · rcases h6lt h6 with ⟨rfl, h15⟩; simp [stepT7, h6, Nat.blt_eq.mpr h15]
    · match td with | 0 | 1 | 2 | 3 | 4 | 5 => simp [stepT7, h6] | _ + 6 => omega
  have hpy_le : py ≤ -5 + (((stepT7 ⟨td, t0, t1, t2, t3, t4, t5, t6⟩).t6 - 1 : ℕ) : ℤ) := by
    rw [ht6']; split_ifs <;> dsimp only [py] <;> omega
  have hs'_off6 : (stepIter thm2Digraph thm2PortOrder thm2_outDegree_pos thm2Offset
      s).offsetIdx 6 = (stepT7 ⟨td, t0, t1, t2, t3, t4, t5, t6⟩).t6 - 1 := by
    by_cases h6 : d = 6 <;> [(simp [hsoff, h6, hoff6, ht6']; omega);
      simp [hsoff, h6, Ne.symm h6, hoff6, ht6']]
  have hpy_d : py + thm2Offset d (s.offsetIdx d) =
      -5 + (((stepT7 ⟨td, t0, t1, t2, t3, t4, t5, t6⟩).t6 - 1 : ℕ) : ℤ) := by
    by_cases h6 : d = 6
    · subst h6; have := (h6lt rfl).2
      simp [thm2Offset, show s.offsetIdx 6 ≤ 14 by omega, ht6', py]; omega
    · simp [thm2Offset, h6, ht6', py]
  rw [thm2PortOrder_eq d _ (Nat.mod_lt _ (thm2_outDegree_pos d)),
    thm2_outDegree_eq, hpy_d] at hfl_d
  refine ⟨hdst', by rw [ht6']; split_ifs <;> omega,
    by rw [ht6']; split_ifs with h6 <;> first | exact (h6lt h6).2 | exact ht6le, hs'_off6,
    fun j ↦ by by_cases hj : j = d <;> simp [hsbY, hsbZ, hj, (hbuf j).1, (hbuf j).2],
    by by_cases h0 : (0 : Fin 7) = d <;> simp [hssZ, h0, hs0Z], fun j ↦ ?_, ?_⟩
  · by_cases hj : j = d
    · subst hj; exact .inr (by simp [hssY, hssZ, hpy_d])
    · rcases hst j with hz | ⟨hz, hy⟩ <;> [exact .inl (by simp [hssZ, hj, hz]);
        exact .inr ⟨by simp [hssZ, hj, hz], by simp only [hssY, hj, ↓reduceIte]; omega⟩]
  · fin_cases d <;> dsimp only at hdval <;> subst hdval
    all_goals try
      (rcases h6lt rfl with ⟨_, h15⟩
       simp only [stepT7, Nat.blt_eq.mpr h15, Bool.cond_true] at hfl_d ⊢)
    all_goals refine ⟨⟨by simp [htx_eq, stepT7, ht0], by simp [htx_eq, stepT7, ht1],
      by simp [htx_eq, stepT7, ht2], by simp [htx_eq, stepT7, ht3],
      by simp [htx_eq, stepT7, ht4], by simp [htx_eq, stepT7, ht5],
      by simp [htx_eq, stepT7, ht6]⟩, _, _, ?_, by simpa using hfl_d, hfl_eq⟩
    all_goals first
      | rfl | (simp [thm2Port]; done)
      | (simp [stepT7, ht1, thm2OutDeg, thm2Port]; split_ifs <;> omega)
      | (simp [stepT7, nextMod, ht2, ht3, ht4, ht5, thm2OutDeg, thm2Port_val]
         split_ifs <;> omega)

/-- Refutation of the `m^2 * (L_max + 1 + n)` convergence bound for Algorithm 1 on `Fin 7`. -/
theorem privacy_conver_quant_av_bound_false :
    ¬ AchievesQuantizedConsensusWithin thm2InitY
      (alg1Run thm2Digraph thm2PortOrder thm2_outDegree_pos thm2Vp thm2L thm2USeq thm2InitY)
      (thm2Digraph.arcCount ^ 2 * (14 + 1 + Fintype.card (Fin 7))) := by
  intro h; obtain ⟨k₀, hk₀, hcons⟩ := (achievesQuantizedConsensusWithin_iff ..).mp h
  have h5632 := hcons 5632 (by rw [Fintype.card_fin, thm2_arcCount] at hk₀; omega)
  rw [consensusAtStep_iff, alg1Run_def, alg1StepOffset_eq_thm2Offset, alg1YInit_eq_thm2Alg1YInit,
    runIter_def, show (5632 : ℕ) = 5622 + 10 from rfl, Function.iterate_add_apply, ← runIter_def,
    thm2_step10] at h5632
  have hfix : ∀ s : T8, ¬ s.dst < 7 → stepT7 s = s := fun ⟨d, _, _, _, _, _, _, _⟩ hd ↦
    match d with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => absurd (by dsimp; decide) hd | _ + 7 => rfl
  obtain ⟨_, _, _, _, _, hs0Z, hst, _⟩ :=
    simRel_iter simRel7_step hfix 5622 _ _ simRel7_init10 (by rw [stepT7_5622]; decide)
  rw [stepT7_5622] at hst; dsimp only at hst; obtain ⟨α, _, hY, hZ⟩ := h5632 0
  rw [hs0Z, Fintype.card_fin] at hZ; have hα1 : α = 1 := by omega
  subst hα1; rcases hst 0 with h1 | ⟨_, hy0⟩ <;> [rw [hs0Z] at h1; rw [thm2InitY_sum] at hY] <;>
    omega
/-- Existential counterexample for the `m^2 * (L_max + 1 + n)` Algorithm 1 bound on `Fin 7`. -/
theorem privacy_conver_quant_av_bound_counterexample :
    ∃ (D : Digraph (Fin 7)) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
      (Vp Vc Vn : Set (Fin 7)) (L : Fin 7 → ℕ) (uSeq : Fin 7 → ℕ → ℤ) (y₀ : Fin 7 → ℤ),
      D.IsLoopless ∧ D.IsStronglyConnected ∧ IsNodePartition Vp Vc Vn ∧
        IsStrictAlg1Offsets D Vp L uSeq ∧ (∀ j, L j ≤ 14) ∧
        ¬ AchievesQuantizedConsensusWithin y₀ (alg1Run D P hpos Vp L uSeq y₀)
            (D.arcCount ^ 2 * (14 + 1 + Fintype.card (Fin 7))) :=
  ⟨thm2Digraph, thm2PortOrder, thm2_outDegree_pos, thm2Vp, thm2Vc, thm2Vn, thm2L, thm2USeq,
    thm2InitY, thm2Digraph_isLoopless, thm2Digraph_isStronglyConnected, thm2_isNodePartition,
    thm2_strict_offsets, fun j ↦ by simp only [thm2L_apply]; split_ifs <;> omega,
    privacy_conver_quant_av_bound_false⟩

end Thm2Counterexample

/-! ### Proposition 1(a) and 1(b) Counterexamples on `Fin 3` -/

section Prop1Counterexamples

/-- Three-vertex strongly connected loopless digraph on `Fin 3`. -/
def prop1Digraph : Digraph (Fin 3) := Digraph.ofArcSet {(0, 1), (0, 2), (1, 2), (2, 0)}
theorem prop1Digraph_def :
    prop1Digraph = Digraph.ofArcSet {(0, 1), (0, 2), (1, 2), (2, 0)} := by rfl
@[simp] theorem prop1Digraph_adj (u v : Fin 3) : prop1Digraph.Adj u v ↔
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  rw [prop1Digraph_def, Digraph.ofArcSet_adj]; simp [Prod.ext_iff]
private instance instDecidableRelProp1Adj : DecidableRel prop1Digraph.Adj :=
  fun u v ↦ decidable_of_iff _ (prop1Digraph_adj u v).symm
theorem prop1Digraph_isLoopless : prop1Digraph.IsLoopless := by
  rw [Digraph.isLoopless_iff]; intro v; fin_cases v <;> decide
theorem prop1Digraph_isStronglyConnected : prop1Digraph.IsStronglyConnected := by
  rw [Digraph.isStronglyConnected_iff_forall_reflTransGen]; intro u v
  have hu : Relation.ReflTransGen prop1Digraph.Adj u 0 := by
    fin_cases u <;> [exact .refl;
      exact .trans (b := 2) (.single (by simp)) (.single (by simp)); exact .single (by simp)]
  exact hu.trans (by fin_cases v <;> (first | exact .refl | exact .single (by simp)))

private def prop1OutDeg (v : Fin 3) : ℕ := if v = 0 then 2 else 1
private def prop1Port (first second v : Fin 3) (k : ℕ) : Fin 3 :=
  if v = 0 then (if k = 0 then first else second) else if v = 1 then 2 else 0
private lemma prop1_outDegree_eq (v : Fin 3) : prop1Digraph.outDegree v = prop1OutDeg v := by
  rw [Digraph.outDegree_eq_card_filter]; fin_cases v <;> decide
theorem prop1_outDegree_pos (v : Fin 3) : 0 < prop1Digraph.outDegree v := by
  rw [prop1_outDegree_eq]; fin_cases v <;> decide
private def prop1PortEquiv (first second : Fin 3) (h1 : prop1Digraph.Adj 0 first)
    (h2 : prop1Digraph.Adj 0 second) (hne : first ≠ second) (v : Fin 3) :
    Fin (prop1OutDeg v) ≃ prop1Digraph.outNeighborSet v where
  toFun k := ⟨prop1Port first second v k.1, by
    rw [Digraph.mem_outNeighborSet_iff]; rw [prop1Digraph_adj] at h1 h2 ⊢
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> fin_cases v <;>
      (dsimp [prop1OutDeg] at k; fin_cases k <;> simp_all [prop1Port])⟩
  invFun w := ⟨if v = 0 then (if w.1 = first then 0 else 1) else 0,
    by fin_cases v <;> dsimp [prop1OutDeg] <;> (try split_ifs) <;> decide⟩
  left_inv k := by
    ext; fin_cases v <;> (dsimp [prop1OutDeg] at k; fin_cases k <;> simp [prop1Port, hne.symm])
  right_inv w := Subtype.ext <| by
    have hw := (Digraph.mem_outNeighborSet_iff).mp w.2
    rw [prop1Digraph_adj] at h1 h2 hw; rcases w with ⟨w, _⟩
    rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h0', _⟩ | ⟨h0', _⟩ <;>
      (try exact absurd rfl hne) <;> (try cases h0) <;> (try cases h0') <;>
      fin_cases v <;> fin_cases w <;> simp_all [prop1Port]
private def prop1PortOrder (first second : Fin 3) (h1 : prop1Digraph.Adj 0 first)
    (h2 : prop1Digraph.Adj 0 second) (hne : first ≠ second) : prop1Digraph.OutNeighborOrdering :=
  fun v ↦ (Equiv.cast (congrArg Fin (prop1_outDegree_eq v))).trans
    (prop1PortEquiv first second h1 h2 hne v)
private lemma prop1PortOrder_eq (first second : Fin 3) (h1 : prop1Digraph.Adj 0 first)
    (h2 : prop1Digraph.Adj 0 second) (hne : first ≠ second) (v : Fin 3) (k : ℕ)
    (hk : k < prop1Digraph.outDegree v) :
    (prop1PortOrder first second h1 h2 hne v ⟨k, hk⟩).1 = prop1Port first second v k := by
  simp only [prop1PortOrder, Equiv.trans_apply, prop1PortEquiv, Equiv.coe_fn_mk]
  rw [cast_fin_val (prop1_outDegree_eq v)]
private lemma prop1_strict_uInit_le {j : Fin 3} {Vp : Set (Fin 3)} {L' : Fin 3 → ℕ}
    {uSeq' : Fin 3 → ℕ → ℤ} (hs' : IsStrictAlg1Offsets prop1Digraph Vp L' uSeq')
    (hj : j ∈ Vp) : alg1UInit L' uSeq' j ≤ -((prop1OutDeg j : ℤ) + 1) := by
  have h1 := hs'.alg1UInit_le_neg_add_one hj
  have h2 := ((isStrictAlg1Offsets_iff prop1Digraph Vp L' uSeq').mp hs' j hj).1
  rw [prop1_outDegree_eq] at h2; omega

/-- Port ordering for Proposition 1(a): `P 0 = [2, 1]`, `P 1 = [2]`, `P 2 = [0]`. -/
def prop1aPortOrder : prop1Digraph.OutNeighborOrdering :=
  prop1PortOrder 2 1 (by simp) (by simp) (by decide)
/-- Privacy-preserving set `{0, 1}` for Proposition 1(a). -/
def prop1aVp : Set (Fin 3) := {0, 1}
/-- Curious node set `{2}` for Proposition 1. -/
def prop1Vc : Set (Fin 3) := {2}
theorem prop1aVp_def : prop1aVp = ({0, 1} : Set (Fin 3)) := by rfl
theorem prop1Vc_def : prop1Vc = ({2} : Set (Fin 3)) := by rfl
theorem prop1a_isNodePartition : IsNodePartition prop1aVp prop1Vc ∅ := by
  rw [isNodePartition_iff]; refine ⟨by simp [prop1aVp, prop1Vc], Set.disjoint_empty _,
    Set.disjoint_empty _, by ext x; fin_cases x <;> simp [prop1aVp, prop1Vc]⟩
/-- Schedule lengths `L = ![2, 1, 0]` for Proposition 1(a). -/
def prop1aL : Fin 3 → ℕ := ![2, 1, 0]
@[simp] theorem prop1aL_apply (v : Fin 3) : prop1aL v = ![2, 1, 0] v := by rfl
/-- Weak offset schedule for Proposition 1(a): `uSeq 0 = [1, 0, 0]`, `uSeq 1 = [1, 0]`. -/
def prop1aWeakUSeq (v : Fin 3) (l : ℕ) : ℤ := if (v = 0 ∨ v = 1) ∧ l = 0 then 1 else 0
@[simp] theorem prop1aWeakUSeq_apply (v : Fin 3) (l : ℕ) :
    prop1aWeakUSeq v l = if (v = 0 ∨ v = 1) ∧ l = 0 then 1 else 0 := by rfl
/-- Strict offset schedule for Proposition 1(a): `uSeq 0 = [1, 1, 1]`, `uSeq 1 = [1, 1]`. -/
def prop1aStrictUSeq (v : Fin 3) (l : ℕ) : ℤ :=
  if (v = 0 ∧ l ≤ 2) ∨ (v = 1 ∧ l ≤ 1) then 1 else 0
@[simp] theorem prop1aStrictUSeq_apply (v : Fin 3) (l : ℕ) :
    prop1aStrictUSeq v l = if (v = 0 ∧ l ≤ 2) ∨ (v = 1 ∧ l ≤ 1) then 1 else 0 := by rfl
theorem prop1a_weak_valid : IsValidAlg1Offsets prop1Digraph prop1aVp prop1aL prop1aWeakUSeq := by
  rw [isValidAlg1Offsets_iff]; intro j hj; simp only [prop1aVp, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hj; rcases hj with rfl | rfl <;>
    exact ⟨by rw [prop1_outDegree_eq]; decide, fun l _ ↦ by simp; split_ifs <;> omega,
      fun l hl ↦ by simp at hl; simp [prop1aWeakUSeq_apply]; omega, by decide⟩
theorem prop1a_strict_valid :
    IsStrictAlg1Offsets prop1Digraph prop1aVp prop1aL prop1aStrictUSeq := by
  rw [isStrictAlg1Offsets_iff]; intro j hj; simp only [prop1aVp, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hj; rcases hj with rfl | rfl <;> exact ⟨by
      rw [prop1_outDegree_eq]; decide, fun l hl ↦ by simp at hl; simp [hl],
    fun l hl ↦ by simp at hl; simp [Nat.not_le_of_lt hl]⟩
/-- Initial states `![10, 10, 0]` for Proposition 1(a). -/
def prop1aInitY : Fin 3 → ℤ := ![10, 10, 0]
@[simp] theorem prop1aInitY_apply (v : Fin 3) : prop1aInitY v = ![10, 10, 0] v := by rfl

private lemma prop1a_no_privacy {L L' : Fin 3 → ℕ} {uSeq uSeq' : Fin 3 → ℕ → ℤ} {y₀' : Fin 3 → ℤ}
    (hobs : SameCuriousObsAlg1 prop1Digraph prop1aPortOrder prop1_outDegree_pos
      prop1aVp prop1Vc L uSeq prop1aInitY L' uSeq' y₀')
    (hu0 : alg1UInit L' uSeq' 0 ≤ alg1UInit L uSeq 0)
    (hu1 : alg1UInit L' uSeq' 1 ≤ alg1UInit L uSeq 1) : y₀' 0 = prop1aInitY 0 := by
  rw [sameCuriousObsAlg1_iff] at hobs; rcases hobs with ⟨hc, hsum, hfl⟩
  have hp : ∀ v : Fin 3, v = 0 ∨ v = 1 → (prop1aPortOrder v ⟨0, prop1_outDegree_pos v⟩).1 = 2 :=
    by rintro v (rfl | rfl) <;> (rw [prop1aPortOrder, prop1PortOrder_eq]; rfl)
  have hfl0 := hfl 0 0; have hfl1 := hfl 0 1
  simp only [alg1Run_def, runIter_zero, initIter_flight, hp 0 (.inl rfl),
    hp 1 (.inr rfl)] at hfl0 hfl1
  rw [curiousFlight_some_of_mem prop1Vc _ _ (.inr (by simp [prop1Vc])),
    curiousFlight_some_of_mem prop1Vc _ _ (.inr (by simp [prop1Vc])),
    alg1YInit_mem prop1aVp _ _ _ (by simp [prop1aVp]),
    alg1YInit_mem prop1aVp _ _ _ (by simp [prop1aVp])] at hfl0 hfl1
  have hc2 := hc 2 (by simp [prop1Vc]); simp only [Option.some.injEq, Prod.mk.injEq, true_and,
    and_true, Fin.sum_univ_three, prop1aInitY_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at hsum hc2 hfl0 hfl1 ⊢; omega

/-- Refutation of privacy under weak Algorithm 1 offsets for adjacent nodes `0, 1 ∈ Vp`. -/
theorem prop1_part_a_false :
    ¬ PreservesPrivacyAlg1 prop1Digraph prop1aPortOrder prop1_outDegree_pos
      prop1aVp prop1Vc prop1aL prop1aWeakUSeq prop1aInitY 0 := by
  intro h; obtain ⟨L', uSeq', y₀', hv', hobs, hne⟩ := (preservesPrivacyAlg1_iff ..).mp h
  exact hne (prop1a_no_privacy hobs
    ((alg1UInit_le_neg_one hv' (by simp [prop1aVp])).trans (by rw [alg1UInit_def]; decide))
    ((alg1UInit_le_neg_one hv' (by simp [prop1aVp])).trans (by rw [alg1UInit_def]; decide)))
/-- Refutation of privacy under strict Algorithm 1 offsets for adjacent nodes `0, 1 ∈ Vp`. -/
theorem prop1_part_a_strict_false :
    ¬ PreservesPrivacyAlg1Strict prop1Digraph prop1aPortOrder prop1_outDegree_pos
      prop1aVp prop1Vc prop1aL prop1aStrictUSeq prop1aInitY 0 := by
  intro h; obtain ⟨L', uSeq', y₀', hs', hobs, hne⟩ := (preservesPrivacyAlg1Strict_iff ..).mp h
  exact hne (prop1a_no_privacy hobs
    ((prop1_strict_uInit_le hs' (by simp [prop1aVp])).trans (by rw [alg1UInit_def]; decide))
    ((prop1_strict_uInit_le hs' (by simp [prop1aVp])).trans (by rw [alg1UInit_def]; decide)))
/-- Existential weak Algorithm 1 privacy counterexample for adjacent nodes in `Vp`. -/
theorem prop1_part_a_counterexample :
    ∃ (D : Digraph (Fin 3)) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
      (Vp Vc Vn : Set (Fin 3)) (L : Fin 3 → ℕ) (uSeq : Fin 3 → ℕ → ℤ) (y₀ : Fin 3 → ℤ)
      (j l : Fin 3), D.IsLoopless ∧ D.IsStronglyConnected ∧ IsNodePartition Vp Vc Vn ∧
        j ∈ Vp ∧ l ∈ Vp ∧ l ≠ j ∧ (D.Adj j l ∨ D.Adj l j) ∧
        IsValidAlg1Offsets D Vp L uSeq ∧ ¬ PreservesPrivacyAlg1 D P hpos Vp Vc L uSeq y₀ j :=
  ⟨prop1Digraph, prop1aPortOrder, prop1_outDegree_pos, prop1aVp, prop1Vc, ∅, prop1aL,
    prop1aWeakUSeq, prop1aInitY, 0, 1, prop1Digraph_isLoopless, prop1Digraph_isStronglyConnected,
    prop1a_isNodePartition, by simp [prop1aVp], by simp [prop1aVp], by decide, .inl (by simp),
    prop1a_weak_valid, prop1_part_a_false⟩
/-- Existential strict Algorithm 1 privacy counterexample for adjacent nodes in `Vp`. -/
theorem prop1_part_a_strict_counterexample :
    ∃ (D : Digraph (Fin 3)) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
      (Vp Vc Vn : Set (Fin 3)) (L : Fin 3 → ℕ) (uSeq : Fin 3 → ℕ → ℤ) (y₀ : Fin 3 → ℤ)
      (j l : Fin 3), D.IsLoopless ∧ D.IsStronglyConnected ∧ IsNodePartition Vp Vc Vn ∧
        j ∈ Vp ∧ l ∈ Vp ∧ l ≠ j ∧ (D.Adj j l ∨ D.Adj l j) ∧ IsStrictAlg1Offsets D Vp L uSeq ∧
        ¬ PreservesPrivacyAlg1Strict D P hpos Vp Vc L uSeq y₀ j :=
  ⟨prop1Digraph, prop1aPortOrder, prop1_outDegree_pos, prop1aVp, prop1Vc, ∅, prop1aL,
    prop1aStrictUSeq, prop1aInitY, 0, 1, prop1Digraph_isLoopless,
    prop1Digraph_isStronglyConnected, prop1a_isNodePartition, by simp [prop1aVp],
    by simp [prop1aVp], by decide, .inl (by simp), prop1a_strict_valid, prop1_part_a_strict_false⟩

/-- Port ordering for Proposition 1(b): `P 0 = [1, 2]`, `P 1 = [2]`, `P 2 = [0]`. -/
def prop1bPortOrder : prop1Digraph.OutNeighborOrdering :=
  prop1PortOrder 1 2 (by simp) (by simp) (by decide)
/-- Privacy-preserving node set `{1}` for Proposition 1(b). -/
def prop1bVp : Set (Fin 3) := {1}
/-- Ordinary node set `{0}` for Proposition 1(b). -/
def prop1bVn : Set (Fin 3) := {0}
theorem prop1bVp_def : prop1bVp = ({1} : Set (Fin 3)) := by rfl
theorem prop1bVn_def : prop1bVn = ({0} : Set (Fin 3)) := by rfl
theorem prop1b_isNodePartition : IsNodePartition prop1bVp prop1Vc prop1bVn := by
  rw [isNodePartition_iff]; refine ⟨by simp [prop1bVp, prop1Vc], by simp [prop1bVp, prop1bVn],
    by simp [prop1Vc, prop1bVn], by ext x; fin_cases x <;> simp [prop1bVp, prop1Vc, prop1bVn]⟩
/-- Schedule lengths `L 1 = 1`, `0` elsewhere for Proposition 1(b). -/
def prop1bL (v : Fin 3) : ℕ := if v = 1 then 1 else 0
@[simp] theorem prop1bL_apply (v : Fin 3) : prop1bL v = if v = 1 then 1 else 0 := by rfl
/-- Weak offset schedule for Proposition 1(b): `uSeq 1 = [0, 1]`, `0` elsewhere. -/
def prop1bWeakUSeq (v : Fin 3) (l : ℕ) : ℤ := if v = 1 ∧ l = 1 then 1 else 0
@[simp] theorem prop1bWeakUSeq_apply (v : Fin 3) (l : ℕ) :
    prop1bWeakUSeq v l = if v = 1 ∧ l = 1 then 1 else 0 := by rfl
/-- Strict offset schedule for Proposition 1(b): `uSeq 1 = [1, 1]`, `0` elsewhere. -/
def prop1bStrictUSeq (v : Fin 3) (l : ℕ) : ℤ := if v = 1 ∧ l ≤ 1 then 1 else 0
@[simp] theorem prop1bStrictUSeq_apply (v : Fin 3) (l : ℕ) :
    prop1bStrictUSeq v l = if v = 1 ∧ l ≤ 1 then 1 else 0 := by rfl
theorem prop1b_weak_valid : IsValidAlg1Offsets prop1Digraph prop1bVp prop1bL prop1bWeakUSeq := by
  rw [isValidAlg1Offsets_iff]; intro j hj; rw [prop1bVp, Set.mem_singleton_iff] at hj; subst hj
  exact ⟨by rw [prop1_outDegree_eq]; decide, fun l _ ↦ by simp; split_ifs <;> omega,
    fun l hl ↦ by simp at hl; simp [prop1bWeakUSeq_apply]; omega, by decide⟩
theorem prop1b_strict_valid :
    IsStrictAlg1Offsets prop1Digraph prop1bVp prop1bL prop1bStrictUSeq := by
  rw [isStrictAlg1Offsets_iff]; intro j hj; rw [prop1bVp, Set.mem_singleton_iff] at hj; subst hj
  exact ⟨by rw [prop1_outDegree_eq]; decide, fun l hl ↦ by simp at hl; simp [hl],
    fun l hl ↦ by simp at hl; simp [Nat.not_le_of_lt hl]⟩
/-- Initial states `![10, 10, 9]` for Proposition 1(b). -/
def prop1bInitY : Fin 3 → ℤ := ![10, 10, 9]
@[simp] theorem prop1bInitY_apply (v : Fin 3) : prop1bInitY v = ![10, 10, 9] v := by rfl

private lemma prop1b_flight0_step1 {L : Fin 3 → ℕ} {uSeq : Fin 3 → ℕ → ℤ} {y₀ : Fin 3 → ℤ}
    (hy2 : y₀ 2 = 9) : curiousFlight prop1Vc 0 ((alg1Run prop1Digraph prop1bPortOrder
      prop1_outDegree_pos prop1bVp L uSeq y₀ 1).flight 0) =
      if y₀ 0 ≤ 9 then some (2, 9, 1) else none := by
  rw [alg1Run_def, runIter_succ, runIter_zero]
  set s0 :=
    initIter prop1Digraph prop1bPortOrder prop1_outDegree_pos (alg1YInit prop1bVp L uSeq y₀)
  have hfls : ∀ v, s0.flight v = some (prop1Port 1 2 v 0, alg1YInit prop1bVp L uSeq y₀ v, 1) :=
    fun v ↦ by simp [s0, initIter_flight, prop1bPortOrder, prop1PortOrder_eq]
  have hy2' : alg1YInit prop1bVp L uSeq y₀ 2 = 9 :=
    (alg1YInit_notMem prop1bVp _ _ _ (by simp [prop1bVp])).trans hy2
  have hrx0 : hasRx s0 0 := (hasRx_iff _ _).mpr ⟨2, 9, 1, by simp [hfls, prop1Port, hy2']⟩
  have hrxY0 : rxY s0 0 = 9 := by rw [rxY_def, Fin.sum_univ_three]; simp [hfls, prop1Port, hy2']
  have hrxZ0 : rxZ s0 0 = 1 := by rw [rxZ_def, Fin.sum_univ_three]; simp [hfls, prop1Port]
  have htrig : triggersCond s0 0 (s0.bufY 0 + rxY s0 0) (s0.bufZ 0 + rxZ s0 0) ↔ y₀ 0 ≤ 9 := by
    simp [triggersCond_iff, s0, hrxY0, hrxZ0,
      alg1YInit_notMem prop1bVp L uSeq y₀ (j := 0) (by simp [prop1bVp])]
  by_cases hy0 : y₀ 0 ≤ 9
  · rw [stepIter_flight_of_rx_trigger _ _ _ _ hrx0 (htrig.mpr hy0),
      show (⟨s0.txCount 0 % prop1Digraph.outDegree 0, Nat.mod_lt _ (prop1_outDegree_pos 0)⟩ :
        Fin (prop1Digraph.outDegree 0)) = ⟨1, by rw [prop1_outDegree_eq]; decide⟩ from
        Fin.ext (by simp [s0, prop1_outDegree_eq, prop1OutDeg]), prop1bPortOrder,
      prop1PortOrder_eq, alg1StepOffset_notMem prop1bVp uSeq (by simp [prop1bVp]) _, hrxY0, hrxZ0]
    dsimp only [s0]; rw [initIter_bufY, initIter_bufZ, zero_add, add_zero]
    simp only [hy0, ↓reduceIte, prop1Port, Fin.isValue, Nat.one_ne_zero]
    exact curiousFlight_some_of_mem prop1Vc (i := 0) (d := 2) 9 1 (.inr (by simp [prop1Vc]))
  · simp [stepIter_flight_of_rx_not_trigger _ _ _ _ (fun h ↦ hy0 (htrig.mp h)),
      curiousFlight_none, hy0]
private lemma prop1b_no_privacy {L L' : Fin 3 → ℕ} {uSeq uSeq' : Fin 3 → ℕ → ℤ} {y₀' : Fin 3 → ℤ}
    (hobs : SameCuriousObsAlg1 prop1Digraph prop1bPortOrder prop1_outDegree_pos
      prop1bVp prop1Vc L uSeq prop1bInitY L' uSeq' y₀')
    (hu1 : alg1UInit L' uSeq' 1 ≤ alg1UInit L uSeq 1) : y₀' 1 = prop1bInitY 1 := by
  obtain ⟨hc, hsum, hfl⟩ := (sameCuriousObsAlg1_iff ..).mp hobs
  have hc2 : y₀' 2 = 9 := by simpa [prop1bInitY] using hc 2 (by simp [prop1Vc])
  have hs : y₀' 0 + y₀' 1 + y₀' 2 = 29 := by
    simpa [Fin.sum_univ_three, add_assoc, prop1bInitY] using hsum
  have hp1b : (prop1bPortOrder 1 ⟨0, prop1_outDegree_pos 1⟩).1 = 2 := by
    rw [prop1bPortOrder, prop1PortOrder_eq]; rfl
  have hfl01 := hfl 0 1; simp only [alg1Run_def, runIter_zero, initIter_flight, hp1b] at hfl01
  rw [curiousFlight_some_of_mem prop1Vc _ _ (.inr (by simp [prop1Vc])),
    curiousFlight_some_of_mem prop1Vc _ _ (.inr (by simp [prop1Vc])),
    alg1YInit_mem prop1bVp _ _ _ (by simp [prop1bVp]),
    alg1YInit_mem prop1bVp _ _ _ (by simp [prop1bVp])] at hfl01
  have hfl10 := hfl 1 0
  rw [prop1b_flight0_step1 hc2, prop1b_flight0_step1 (by simp [prop1bInitY])] at hfl10
  have hy0le : ¬ y₀' 0 ≤ 9 := fun hle ↦ by simp [hle, prop1bInitY] at hfl10
  simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true, prop1bInitY_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero] at hfl01 ⊢; omega

/-- Refutation of privacy under weak Algorithm 1 offsets when ordinary node `0` transmits to
`1 ∈ Vp` at initialization. -/
theorem prop1_part_b_false :
    ¬ PreservesPrivacyAlg1 prop1Digraph prop1bPortOrder prop1_outDegree_pos
      prop1bVp prop1Vc prop1bL prop1bWeakUSeq prop1bInitY 1 := by
  intro h; obtain ⟨L', uSeq', y₀', hv', hobs, hne⟩ := (preservesPrivacyAlg1_iff ..).mp h
  exact hne (prop1b_no_privacy hobs
    ((alg1UInit_le_neg_one hv' (by simp [prop1bVp])).trans (by rw [alg1UInit_def]; decide)))
/-- Refutation of privacy under strict Algorithm 1 offsets when ordinary node `0` transmits to
`1 ∈ Vp` at initialization. -/
theorem prop1_part_b_strict_false :
    ¬ PreservesPrivacyAlg1Strict prop1Digraph prop1bPortOrder prop1_outDegree_pos
      prop1bVp prop1Vc prop1bL prop1bStrictUSeq prop1bInitY 1 := by
  intro h; obtain ⟨L', uSeq', y₀', hs', hobs, hne⟩ := (preservesPrivacyAlg1Strict_iff ..).mp h
  exact hne (prop1b_no_privacy hobs
    ((prop1_strict_uInit_le hs' (by simp [prop1bVp])).trans (by rw [alg1UInit_def]; decide)))
/-- Existential weak Algorithm 1 privacy counterexample for `0 ∉ Vp` sending to `1 ∈ Vp`. -/
theorem prop1_part_b_counterexample :
    ∃ (D : Digraph (Fin 3)) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
      (Vp Vc Vn : Set (Fin 3)) (L : Fin 3 → ℕ) (uSeq : Fin 3 → ℕ → ℤ) (y₀ : Fin 3 → ℤ)
      (i j : Fin 3), D.IsLoopless ∧ D.IsStronglyConnected ∧ IsNodePartition Vp Vc Vn ∧
        j ∈ Vp ∧ i ∉ Vp ∧ i ∉ Vc ∧ D.Adj i j ∧ (P i ⟨0, hpos i⟩).1 = j ∧
        IsValidAlg1Offsets D Vp L uSeq ∧ ¬ PreservesPrivacyAlg1 D P hpos Vp Vc L uSeq y₀ j :=
  ⟨prop1Digraph, prop1bPortOrder, prop1_outDegree_pos, prop1bVp, prop1Vc, prop1bVn, prop1bL,
    prop1bWeakUSeq, prop1bInitY, 0, 1, prop1Digraph_isLoopless, prop1Digraph_isStronglyConnected,
    prop1b_isNodePartition, by simp [prop1bVp], by simp [prop1bVp], by simp [prop1Vc], by simp,
    by rw [prop1bPortOrder, prop1PortOrder_eq]; rfl, prop1b_weak_valid, prop1_part_b_false⟩
/-- Existential strict Algorithm 1 privacy counterexample for `0 ∉ Vp` sending to `1 ∈ Vp`. -/
theorem prop1_part_b_strict_counterexample :
    ∃ (D : Digraph (Fin 3)) (P : D.OutNeighborOrdering) (hpos : ∀ v, 0 < D.outDegree v)
      (Vp Vc Vn : Set (Fin 3)) (L : Fin 3 → ℕ) (uSeq : Fin 3 → ℕ → ℤ) (y₀ : Fin 3 → ℤ)
      (i j : Fin 3), D.IsLoopless ∧ D.IsStronglyConnected ∧ IsNodePartition Vp Vc Vn ∧
        j ∈ Vp ∧ i ∉ Vp ∧ i ∉ Vc ∧ D.Adj i j ∧ (P i ⟨0, hpos i⟩).1 = j ∧
        IsStrictAlg1Offsets D Vp L uSeq ∧
        ¬ PreservesPrivacyAlg1Strict D P hpos Vp Vc L uSeq y₀ j :=
  ⟨prop1Digraph, prop1bPortOrder, prop1_outDegree_pos, prop1bVp, prop1Vc, prop1bVn, prop1bL,
    prop1bStrictUSeq, prop1bInitY, 0, 1, prop1Digraph_isLoopless,
    prop1Digraph_isStronglyConnected, prop1b_isNodePartition, by simp [prop1bVp],
    by simp [prop1bVp], by simp [prop1Vc], by simp,
    by rw [prop1bPortOrder, prop1PortOrder_eq]; rfl, prop1b_strict_valid,
    prop1_part_b_strict_false⟩

end Prop1Counterexamples

end Papers.arxiv_2102_06778
