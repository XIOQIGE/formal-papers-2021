module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.RunMark

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize

/-!
# Certified Batched Pair Generation and Two-Key Lookup

## Main definitions

* `genPairsProg`: fixed-length `2 * cap`-step batch pair generator emitting up to `cap` pairs
  `(ord[i], ord[j])` with `i < j < runEnd[i]` from cursor `(idxI, idxJ)`.
* `lookup2Prog`: exact two-key batched dictionary lookup (`initIota` + 2-pass `radixSortMulti` +
  `sweepMatch`) resolving `q` queries against `n` input points in `O(n + q)` time.

## Main results

* `genPairsProg_spec`, `genPairsProg_realizesBounded`, `allPairsFrom_length_le`
* `lookup2Prog_spec`, `lookup2Prog_realizesBounded`
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### Fixed-Length Batched Pair Generator (`genPairsProg`) -/

/-- Arguments for `genPairsProg`. -/
structure GenPairsArgs where
  /-- Sorted index array base address (length `m`). -/
  ord : ℕ
  /-- Run-end array base address (length `m`). -/
  runEnd : ℕ
  /-- Output first-element array base address (length `cap`). -/
  qA : ℕ
  /-- Output second-element array base address (length `cap`). -/
  qB : ℕ
  /-- Active length `m` of `ord` and `runEnd`. -/
  m : ℕ
  /-- Maximum batch size `cap` (`m ≤ cap`). -/
  cap : ℕ
  /-- Current outer cursor `idxI ≤ m`. -/
  idxI : ℕ
  /-- Current inner cursor `idxJ ≥ idxI + 1`. -/
  idxJ : ℕ

/-- Word-encoding equivalence for `GenPairsArgs`. -/
@[expose] def GenPairsArgs.equiv :
    GenPairsArgs ≃ ((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := (((((((a.ord, a.runEnd), a.qA), a.qB), a.m), a.cap), a.idxI), a.idxJ)
  invFun := fun (((((((o, r), a), b), m), c), i), j) ↦ ⟨o, r, a, b, m, c, i, j⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding GenPairsArgs := .ofEquiv GenPairsArgs.equiv

private def genPairStep (env : GenPairsArgs × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let _ ← Memory.read 0
  let i := env.2.1
  let j := env.2.2.1
  let q := env.2.2.2
  if i < env.1.m then
    if q < env.1.cap then
      let e ← Memory.read (env.1.runEnd + i)
      if j < e then
        let a ← Memory.read (env.1.ord + i)
        let b ← Memory.read (env.1.ord + j)
        Memory.write (env.1.qA + q) a
        Memory.write (env.1.qB + q) b
        pure (i, (j + 1, q + 1))
      else
        pure (i + 1, (i + 2, q))
    else
      pure (i, (j, q))
  else
    pure (i, (j, q))

/-- Emit up to `args.cap` pairs `(ord[i], ord[j])` with `i < j < runEnd[i]` starting from
`(args.idxI, args.idxJ)`, returning `(nextI, (nextJ, q))`. -/
def genPairsProg (args : GenPairsArgs) : Memory.Prog (ℕ × (ℕ × ℕ)) :=
  iterate genPairStep args (2 * args.cap) (args.idxI, (args.idxJ, 0))

/-- Entry preconditions for `genPairsProg`. -/
@[expose] def GenPairsValid (args : GenPairsArgs) (s : Memory.State) : Prop :=
  0 < s.frontier ∧
  args.m ≤ args.cap ∧
  args.idxI ≤ args.m ∧
  args.idxI + 1 ≤ args.idxJ ∧
  args.ord + args.m ≤ s.frontier ∧
  args.runEnd + args.m ≤ s.frontier ∧
  args.qA + args.cap ≤ s.frontier ∧
  args.qB + args.cap ≤ s.frontier ∧
  (args.ord + args.m ≤ args.qA ∨ args.qA + args.cap ≤ args.ord) ∧
  (args.ord + args.m ≤ args.qB ∨ args.qB + args.cap ≤ args.ord) ∧
  (args.runEnd + args.m ≤ args.qA ∨ args.qA + args.cap ≤ args.runEnd) ∧
  (args.runEnd + args.m ≤ args.qB ∨ args.qB + args.cap ≤ args.runEnd) ∧
  (args.qA + args.cap ≤ args.qB ∨ args.qB + args.cap ≤ args.qA) ∧
  (∀ i < args.m, i + 1 ≤ s.mem (args.runEnd + i) ∧ s.mem (args.runEnd + i) ≤ args.m)

/-- Pure mathematical list of remaining pairs in row `i` starting at `j`. -/
@[expose] def pairsFromRow (ord runEnd : ℕ → ℕ) (i j : ℕ) : List (ℕ × ℕ) :=
  (List.range (runEnd i - j)).map (fun t ↦ (ord i, ord (j + t)))

theorem pairsFromRow_eq_map (ord runEnd : ℕ → ℕ) (i j : ℕ) :
    pairsFromRow ord runEnd i j = (List.range (runEnd i - j)).map (fun t ↦ (ord i, ord (j + t))) :=
  rfl

/-- Pure mathematical list of all remaining pairs across rows `i..m-1` starting at `(i, j)`. -/
@[expose] def allPairsFrom (ord runEnd : ℕ → ℕ) (m i j : ℕ) : List (ℕ × ℕ) :=
  if i < m then
    pairsFromRow ord runEnd i j ++
      (List.range (m - (i + 1))).flatMap (fun d ↦
        pairsFromRow ord runEnd (i + 1 + d) (i + 2 + d))
  else []

theorem allPairsFrom_eq_ite (ord runEnd : ℕ → ℕ) (m i j : ℕ) :
    allPairsFrom ord runEnd m i j =
      if i < m then
        pairsFromRow ord runEnd i j ++
          (List.range (m - (i + 1))).flatMap (fun d ↦
            pairsFromRow ord runEnd (i + 1 + d) (i + 2 + d))
      else [] := rfl

theorem allPairsFrom_eq_nil_of_ge {ord runEnd : ℕ → ℕ} {m i j : ℕ} (hi : m ≤ i) :
    allPairsFrom ord runEnd m i j = [] := by
  simp [allPairsFrom, show ¬ i < m by omega]

theorem pairsFromRow_eq_cons {ord runEnd : ℕ → ℕ} {i j : ℕ} (hj : j < runEnd i) :
    pairsFromRow ord runEnd i j = (ord i, ord j) :: pairsFromRow ord runEnd i (j + 1) := by
  unfold pairsFromRow
  have hsub : runEnd i - j = (runEnd i - (j + 1)) + 1 := by omega
  rw [hsub, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.add_zero, Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro t _
  have harg : j + (t + 1) = j + 1 + t := by omega
  rw [harg]

theorem pairsFromRow_eq_nil {ord runEnd : ℕ → ℕ} {i j : ℕ} (hj : runEnd i ≤ j) :
    pairsFromRow ord runEnd i j = [] := by
  simp [pairsFromRow, Nat.sub_eq_zero_of_le hj]

theorem allPairsFrom_step_cons {ord runEnd : ℕ → ℕ} {m i j : ℕ}
    (hi : i < m) (hj : j < runEnd i) :
    allPairsFrom ord runEnd m i j = (ord i, ord j) :: allPairsFrom ord runEnd m i (j + 1) := by
  simp only [allPairsFrom, hi, ↓reduceIte, pairsFromRow_eq_cons hj, List.cons_append]

theorem allPairsFrom_step_row {ord runEnd : ℕ → ℕ} {m i j : ℕ}
    (hi : i < m) (hj : runEnd i ≤ j) :
    allPairsFrom ord runEnd m i j = allPairsFrom ord runEnd m (i + 1) (i + 2) := by
  simp only [allPairsFrom, hi, ↓reduceIte, pairsFromRow_eq_nil hj, List.nil_append]
  by_cases hi1 : i + 1 < m
  · simp only [hi1, ↓reduceIte]
    have hsub : m - (i + 1) = (m - (i + 2)) + 1 := by omega
    rw [hsub, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.add_zero]
    congr 1
    apply List.flatMap_congr
    intro d _
    have h1 : i + 1 + (d + 1) = i + 1 + 1 + d := by omega
    have h2 : i + 2 + (d + 1) = i + 1 + 2 + d := by omega
    change pairsFromRow ord runEnd (i + 1 + (d + 1)) (i + 2 + (d + 1)) = _
    rw [h1, h2]
  · simp only [hi1, ↓reduceIte, show m - (i + 1) = 0 by omega, List.range_zero, List.flatMap_nil]

theorem allPairsFrom_length_le {ord runEnd : ℕ → ℕ} {m R : ℕ}
    (hbound : ∀ i < m, runEnd i - (i + 1) ≤ R) :
    (allPairsFrom ord runEnd m 0 1).length ≤ m * R := by
  have hsum : ∀ k i₀, i₀ + k = m →
      ((List.range k).flatMap (fun d ↦ pairsFromRow ord runEnd (i₀ + d) (i₀ + 1 + d))).length ≤
        k * R := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro i₀ hik
      rw [List.range_succ_eq_map, List.flatMap_cons, List.length_append, List.flatMap_map]
      have hhead : (pairsFromRow ord runEnd (i₀ + 0) (i₀ + 1 + 0)).length ≤ R := by
        simpa [pairsFromRow] using hbound i₀ (by omega)
      have htail : ((List.range k).flatMap
          (fun d ↦ pairsFromRow ord runEnd (i₀ + (d + 1)) (i₀ + 1 + (d + 1)))).length ≤ k * R := by
        have hcongr : (List.range k).flatMap
            (fun d ↦ pairsFromRow ord runEnd (i₀ + (d + 1)) (i₀ + 1 + (d + 1))) =
            (List.range k).flatMap
              (fun d ↦ pairsFromRow ord runEnd ((i₀ + 1) + d) ((i₀ + 1) + 1 + d)) := by
          apply List.flatMap_congr; intro d _
          rw [show i₀ + (d + 1) = i₀ + 1 + d by omega,
            show i₀ + 1 + (d + 1) = i₀ + 1 + 1 + d by omega]
        rw [hcongr]; exact ih (i₀ + 1) (by omega)
      have : (k + 1) * R = R + k * R := by ring
      change (pairsFromRow ord runEnd (i₀ + 0) (i₀ + 1 + 0)).length +
        ((List.range k).flatMap
          (fun d ↦ pairsFromRow ord runEnd (i₀ + (d + 1)) (i₀ + 1 + (d + 1)))).length ≤ (k + 1) * R
      omega
  by_cases hm : 0 < m
  · simp only [allPairsFrom, hm, ↓reduceIte, List.length_append]
    have h0 : (pairsFromRow ord runEnd 0 1).length ≤ R := by
      simpa [pairsFromRow] using hbound 0 hm
    have hrest := hsum (m - 1) 1 (by omega)
    have hcongr : (List.range (m - 1)).flatMap
        (fun d ↦ pairsFromRow ord runEnd (0 + 1 + d) (0 + 2 + d)) =
        (List.range (m - 1)).flatMap (fun d ↦ pairsFromRow ord runEnd (1 + d) (1 + 1 + d)) := by
      apply List.flatMap_congr; intro d _
      rw [show 0 + 1 + d = 1 + d by omega, show 0 + 2 + d = 1 + 1 + d by omega]
    rw [hcongr]
    have : m * R = R + (m - 1) * R := by
      cases m with | zero => omega | succ m' => simp [Nat.succ_mul, Nat.add_comm]
    omega
  · simp [allPairsFrom, hm]

/-- Exact specification, framing, pair-slice conservation, and `O(cap)` cost of `genPairsProg`. -/
theorem genPairsProg_spec {w : ℕ} (args : GenPairsArgs) {s : Memory.State}
    (hv : GenPairsValid args s) (hwf : Memory.WellFormed w s) :
    let ordFn : ℕ → ℕ := fun i ↦ s.mem (args.ord + i)
    let reFn : ℕ → ℕ := fun i ↦ s.mem (args.runEnd + i)
    let res := (Memory.spec 0).clientResult s (genPairsProg args)
    let s' := (Memory.spec 0).clientState s (genPairsProg args)
    let emitted :=
      List.ofFn (fun t : Fin res.2.2 ↦ (s'.mem (args.qA + t.1), s'.mem (args.qB + t.1)))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (genPairsProg args)) ∧
    ModifiesTwoRanges args.qA args.cap args.qB args.cap s s' ∧
    res.1 ≤ args.m ∧
    res.1 + 1 ≤ res.2.1 ∧
    res.2.2 ≤ args.cap ∧
    (res.1 = args.m ∨ res.2.2 = args.cap) ∧
    allPairsFrom ordFn reFn args.m args.idxI args.idxJ =
      emitted ++ allPairsFrom ordFn reFn args.m res.1 res.2.1 ∧
    memoryCost (genPairsProg args) s ≤ 12 * args.cap := by
  intro ordFn reFn
  obtain ⟨hfr0, hm_cap, hi_m, hij, hord_fr, hre_fr, hqa_fr, hqb_fr,
    hoa, hob, hra, hrb, hab, hre_b⟩ := hv
  have hloop : ∀ k i j q t,
      i ≤ args.m → i + 1 ≤ j → q ≤ args.cap →
      ModifiesTwoRanges args.qA args.cap args.qB args.cap s t →
      let res := (Memory.spec 0).clientResult t (iterate genPairStep args k (i, (j, q)))
      let t' := (Memory.spec 0).clientState t (iterate genPairStep args k (i, (j, q)))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate genPairStep args k (i, (j, q)))) ∧
      ModifiesTwoRanges args.qA args.cap args.qB args.cap s t' ∧
      res.1 ≤ args.m ∧
      res.1 + 1 ≤ res.2.1 ∧
      q ≤ res.2.2 ∧
      res.2.2 ≤ args.cap ∧
      (∀ u < q, t'.mem (args.qA + u) = t.mem (args.qA + u) ∧
        t'.mem (args.qB + u) = t.mem (args.qB + u)) ∧
      (res.1 = args.m ∨ res.2.2 = args.cap ∨ res.1 + res.2.2 = i + q + k) ∧
      allPairsFrom ordFn reFn args.m i j =
        (List.ofFn (fun u : Fin (res.2.2 - q) ↦
          (t'.mem (args.qA + (q + u.1)), t'.mem (args.qB + (q + u.1))))) ++
          allPairsFrom ordFn reFn args.m res.1 res.2.1 ∧
      memoryCost (iterate genPairStep args k (i, (j, q))) t ≤ 6 * k := by
    intro k
    induction k with
    | zero =>
      intro i j q t him hij' hqc hmod
      refine ⟨validHistory_pure w t _, hmod, him, hij', le_rfl, hqc,
        fun _ _ ↦ ⟨rfl, rfl⟩,
        Or.inr (Or.inr (by simp [iterate, StateTransitionSpec.clientResult_pure])),
        by simp [iterate, StateTransitionSpec.clientResult_pure],
        by simp [iterate]⟩
    | succ k ih =>
      intro i j q t him hij' hqc hmod
      by_cases hcond : i < args.m ∧ q < args.cap
      · obtain ⟨him_lt, hqc_lt⟩ := hcond
        have he_eq : t.mem (args.runEnd + i) = reFn i := hmod.2 _ (by omega) (by omega)
        have he_b := hre_b i him_lt
        by_cases hj_lt : j < reFn i
        · have hj_lt_m : j < args.m := lt_of_lt_of_le hj_lt he_b.2
          have ha_eq : t.mem (args.ord + i) = ordFn i := hmod.2 _ (by omega) (by omega)
          have hb_eq : t.mem (args.ord + j) = ordFn j := hmod.2 _ (by omega) (by omega)
          have ha_fit : Fits w (ordFn i) := hwf.2 (args.ord + i)
          have hb_fit : Fits w (ordFn j) := hwf.2 (args.ord + j)
          let t₁a : Memory.State := ⟨Function.update t.mem (args.qA + q) (ordFn i), t.frontier⟩
          let t₁ : Memory.State := ⟨Function.update t₁a.mem (args.qB + q) (ordFn j), t.frontier⟩
          have hstep_val : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (genPairStep (args, (i, (j, q))))) := by
            unfold genPairStep; dsimp only
            refine validHistory_read_bind (by rw [hmod.1]; exact hfr0) ?_
            simp only [him_lt, hqc_lt, ↓reduceIte]
            refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
            rw [he_eq]; simp only [hj_lt, ↓reduceIte]
            refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
            rw [ha_eq]
            refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
            rw [hb_eq]
            refine validHistory_write_bind (by rw [hmod.1]; omega) ha_fit ?_
            exact validHistory_write_bind (by rw [hmod.1]; omega) hb_fit (validHistory_pure w _ _)
          have hstep_st : (Memory.spec 0).clientState t (genPairStep (args, (i, (j, q)))) = t₁ := by
            unfold genPairStep; dsimp only
            rw [clientState_bind_read]; simp only [him_lt, hqc_lt, ↓reduceIte]
            rw [clientState_bind_read, he_eq]; simp only [hj_lt, ↓reduceIte]
            rw [clientState_bind_read, ha_eq, clientState_bind_read, hb_eq,
              clientState_bind_write, clientState_bind_write, StateTransitionSpec.clientState_pure]
          have hstep_res : (Memory.spec 0).clientResult t (genPairStep (args, (i, (j, q)))) =
              (i, (j + 1, q + 1)) := by
            unfold genPairStep; dsimp only
            rw [clientResult_bind_read]; simp only [him_lt, hqc_lt, ↓reduceIte]
            rw [clientResult_bind_read, he_eq]; simp only [hj_lt, ↓reduceIte]
            rw [clientResult_bind_read, ha_eq, clientResult_bind_read, hb_eq,
              clientResult_bind_write, clientResult_bind_write,
              StateTransitionSpec.clientResult_pure]
          have hmod1 : ModifiesTwoRanges args.qA args.cap args.qB args.cap s t₁ :=
            (hmod.trans (ModifiesRange.write (by omega) (by omega)).toTwoLeft).trans
              (ModifiesRange.write (by omega) (by omega)).toTwoRight
          obtain ⟨hv2, hm2, hi2, hj2, hq2_ge, hq2_le, hpre2, hprog2, hpairs2, hc2⟩ :=
            ih i (j + 1) (q + 1) t₁ him (by omega) (by omega) hmod1
          refine ⟨(validHistory_bind w _ _ t).mpr
              ⟨hstep_val, by
                rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
            by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
            by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hi2,
            by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hj2,
            by rw [clientResult_iterate_succ, hstep_res, hstep_st]; omega,
            by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hq2_le, ?_, ?_, ?_, ?_⟩
          · intro u hu
            rw [clientState_iterate_succ, hstep_res, hstep_st]
            have h1 := hpre2 u (by omega)
            rw [h1.1, h1.2]
            have hne1 : args.qA + u ≠ args.qB + q := by omega
            have hne2 : args.qA + u ≠ args.qA + q := by omega
            have hne3 : args.qB + u ≠ args.qB + q := by omega
            have hne4 : args.qB + u ≠ args.qA + q := by omega
            simp [t₁, t₁a, Function.update_of_ne hne1, Function.update_of_ne hne2,
              Function.update_of_ne hne3, Function.update_of_ne hne4]
          · rw [clientResult_iterate_succ, hstep_res, hstep_st]
            rcases hprog2 with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (by omega))
          · rw [clientResult_iterate_succ, clientState_iterate_succ, hstep_res, hstep_st]
            rw [allPairsFrom_step_cons him_lt hj_lt, hpairs2]
            let r2 :=
              (Memory.spec 0).clientResult t₁ (iterate genPairStep args k (i, (j + 1, q + 1)))
            let t2 :=
              (Memory.spec 0).clientState t₁ (iterate genPairStep args k (i, (j + 1, q + 1)))
            have hq2_ge' : q + 1 ≤ r2.2.2 := hq2_ge
            have hhead_eq : (t2.mem (args.qA + q), t2.mem (args.qB + q)) = (ordFn i, ordFn j) := by
              have h1 := hpre2 q (by omega)
              rw [h1.1, h1.2]
              have hne : args.qA + q ≠ args.qB + q := by omega
              simp [t₁, t₁a, Function.update_of_ne hne]
            have hlist : List.ofFn (fun u : Fin (r2.2.2 - q) ↦
                (t2.mem (args.qA + (q + u.1)), t2.mem (args.qB + (q + u.1)))) =
                (ordFn i, ordFn j) :: List.ofFn (fun u : Fin (r2.2.2 - (q + 1)) ↦
                  (t2.mem (args.qA + (q + 1 + u.1)), t2.mem (args.qB + (q + 1 + u.1)))) := by
              apply List.ext_getElem (by simp; omega)
              intro idx hidx1 _
              cases idx with
              | zero => simp [hhead_eq]
              | succ idx =>
                simp only [List.getElem_ofFn, List.getElem_cons_succ]
                have harg : q + (idx + 1) = q + 1 + idx := by omega
                rw [harg]
            rw [hlist, List.cons_append]
          · rw [show iterate genPairStep args (k + 1) (i, (j, q)) =
                (genPairStep (args, (i, (j, q)))).bind (iterate genPairStep args k) from rfl,
              memoryCost_bind, hstep_res, hstep_st]
            have hcw : memoryCost (genPairStep (args, (i, (j, q)))) t = 6 := by
              unfold genPairStep; dsimp only
              rw [memoryCost_bind', memoryCost_read, clientState_read]
              simp only [him_lt, hqc_lt, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, he_eq]
              simp only [hj_lt, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, ha_eq,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hb_eq,
                memoryCost_bind', memoryCost_write, memoryCost_bind', memoryCost_write,
                memoryCost_pure]
            omega
        · -- Advance row: `i + 1, i + 2`.
          have hstep_val : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (genPairStep (args, (i, (j, q))))) := by
            unfold genPairStep; dsimp only
            refine validHistory_read_bind (by rw [hmod.1]; exact hfr0) ?_
            simp only [him_lt, hqc_lt, ↓reduceIte]
            refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
            rw [he_eq]; simp only [hj_lt, ↓reduceIte]; exact validHistory_pure w t _
          have hstep_st : (Memory.spec 0).clientState t (genPairStep (args, (i, (j, q)))) = t := by
            unfold genPairStep; dsimp only
            rw [clientState_bind_read]; simp only [him_lt, hqc_lt, ↓reduceIte]
            rw [clientState_bind_read, he_eq]; simp only [hj_lt, ↓reduceIte]; rfl
          have hstep_res : (Memory.spec 0).clientResult t (genPairStep (args, (i, (j, q)))) =
              (i + 1, (i + 2, q)) := by
            unfold genPairStep; dsimp only
            rw [clientResult_bind_read]; simp only [him_lt, hqc_lt, ↓reduceIte]
            rw [clientResult_bind_read, he_eq]; simp only [hj_lt, ↓reduceIte]; rfl
          obtain ⟨hv2, hm2, hi2, hj2, hq2_ge, hq2_le, hpre2, hprog2, hpairs2, hc2⟩ :=
            ih (i + 1) (i + 2) q t (by omega) (by omega) hqc hmod
          refine ⟨(validHistory_bind w _ _ t).mpr
              ⟨hstep_val, by
                rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
            by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
            by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hi2,
            by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hj2,
            by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hq2_ge,
            by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hq2_le,
            by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hpre2, ?_, ?_, ?_⟩
          · rw [clientResult_iterate_succ, hstep_res, hstep_st]
            rcases hprog2 with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (by omega))
          · rw [clientResult_iterate_succ, clientState_iterate_succ, hstep_res, hstep_st]
            rw [allPairsFrom_step_row him_lt (not_lt.mp hj_lt)]
            exact hpairs2
          · rw [show iterate genPairStep args (k + 1) (i, (j, q)) =
                (genPairStep (args, (i, (j, q)))).bind (iterate genPairStep args k) from rfl,
              memoryCost_bind, hstep_res, hstep_st]
            have hcw : memoryCost (genPairStep (args, (i, (j, q)))) t = 2 := by
              unfold genPairStep; dsimp only
              rw [memoryCost_bind', memoryCost_read, clientState_read]
              simp only [him_lt, hqc_lt, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, he_eq]
              simp only [hj_lt, ↓reduceIte, memoryCost_pure]
            omega
      · -- No-op step (`i = m` or `q = cap`).
        have hstep_val : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (genPairStep (args, (i, (j, q))))) := by
          unfold genPairStep; dsimp only
          refine validHistory_read_bind (by rw [hmod.1]; exact hfr0) ?_
          by_cases h1 : i < args.m
          · have h2 : ¬ q < args.cap := fun hq ↦ hcond ⟨h1, hq⟩
            simp only [h1, h2, ↓reduceIte]; exact validHistory_pure w t _
          · simp only [h1, ↓reduceIte]; exact validHistory_pure w t _
        have hstep_st : (Memory.spec 0).clientState t (genPairStep (args, (i, (j, q)))) = t := by
          unfold genPairStep; dsimp only
          rw [clientState_bind_read]
          by_cases h1 : i < args.m
          · have h2 : ¬ q < args.cap := fun hq ↦ hcond ⟨h1, hq⟩
            simp only [h1, h2, ↓reduceIte]; rfl
          · simp only [h1, ↓reduceIte]; rfl
        have hstep_res : (Memory.spec 0).clientResult t (genPairStep (args, (i, (j, q)))) =
            (i, (j, q)) := by
          unfold genPairStep; dsimp only
          rw [clientResult_bind_read]
          by_cases h1 : i < args.m
          · have h2 : ¬ q < args.cap := fun hq ↦ hcond ⟨h1, hq⟩
            simp only [h1, h2, ↓reduceIte]; rfl
          · simp only [h1, ↓reduceIte]; rfl
        obtain ⟨hv2, hm2, hi2, hj2, hq2_ge, hq2_le, hpre2, _, hpairs2, hc2⟩ :=
          ih i j q t him hij' hqc hmod
        have hdone_stay : (Memory.spec 0).clientResult t (iterate genPairStep args k (i, (j, q))) =
            (i, (j, q)) := by
          have hfix : ∀ k',
              (Memory.spec 0).clientResult t (iterate genPairStep args k' (i, (j, q))) =
                (i, (j, q)) ∧
              (Memory.spec 0).clientState t (iterate genPairStep args k' (i, (j, q))) = t := by
            intro k'; induction k' with
            | zero => exact ⟨rfl, rfl⟩
            | succ k' ihk =>
              rw [clientResult_iterate_succ, clientState_iterate_succ, hstep_res, hstep_st]
              exact ihk
          exact (hfix k).1
        refine ⟨(validHistory_bind w _ _ t).mpr
            ⟨hstep_val, by
              rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
          by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
          by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hi2,
          by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hj2,
          by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hq2_ge,
          by rw [clientResult_iterate_succ, hstep_res, hstep_st]; exact hq2_le,
          by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hpre2, ?_,
          by rw [clientResult_iterate_succ, clientState_iterate_succ, hstep_res, hstep_st]
             exact hpairs2, ?_⟩
        · rw [clientResult_iterate_succ, hstep_res, hstep_st, hdone_stay]
          dsimp only
          by_cases h1 : i < args.m
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inl (by omega)
        · rw [show iterate genPairStep args (k + 1) (i, (j, q)) =
              (genPairStep (args, (i, (j, q)))).bind (iterate genPairStep args k) from rfl,
            memoryCost_bind, hstep_res, hstep_st]
          have hcw : memoryCost (genPairStep (args, (i, (j, q)))) t = 1 := by
            unfold genPairStep; dsimp only
            rw [memoryCost_bind', memoryCost_read, clientState_read]
            by_cases h1 : i < args.m
            · have h2 : ¬ q < args.cap := fun hq ↦ hcond ⟨h1, hq⟩
              simp only [h1, h2, ↓reduceIte, memoryCost_pure]
            · simp only [h1, ↓reduceIte, memoryCost_pure]
          omega
  obtain ⟨hv_all, hmod_all, hi_all, hj_all, _, hq_all, _, hprog_all, hpairs_all, hc_all⟩ :=
    hloop (2 * args.cap) args.idxI args.idxJ 0 s hi_m hij (Nat.zero_le _)
      (ModifiesRange.refl _ _ _).toTwoLeft
  have hdone_or : ((Memory.spec 0).clientResult s (genPairsProg args)).1 = args.m ∨
      ((Memory.spec 0).clientResult s (genPairsProg args)).2.2 = args.cap := by
    by_cases h1 : ((Memory.spec 0).clientResult s (genPairsProg args)).1 = args.m
    · exact Or.inl h1
    · rcases hprog_all with ha | hb | hc
      · exact Or.inl ha
      · exact Or.inr hb
      · exact Or.inr (by unfold genPairsProg at h1 ⊢; omega)
  refine ⟨hv_all, hmod_all, hi_all, hj_all, hq_all, hdone_or, ?_, by unfold genPairsProg; omega⟩
  simpa [genPairsProg] using hpairs_all

/-- Frontier-bounded Word-RAM realization certificate for `genPairsProg`. -/
theorem genPairsProg_realizesBounded :
    RealizesBounded .exact genPairsProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 2 ∧
        Fits w (args.ord + args.m) ∧
        Fits w (args.runEnd + args.m) ∧
        Fits w (args.qA + args.cap) ∧
        Fits w (args.qB + args.cap) ∧
        Fits w (2 * args.cap + 2) ∧
        GenPairsValid args s)
      (fun _ _ ↦ 0) := by
  unfold genPairsProg
  realize
  · exact h.2.2.2.2.2.1.of_le (by omega)
  · exact h.1
  · obtain ⟨h2, hordF, hreF, hqaF, hqbF, h2cF, hgv⟩ := h
    obtain ⟨_, hm_cap, hi_m, hij, _, _, _, _, _, _, hra, hrb, _, hre_b⟩ := hgv
    refine iterationSafe_of_stepInv _ _ w _
      (fun _ st t ↦ st.1 ≤ d.m ∧ st.1 + 1 ≤ st.2.1 ∧ st.2.2 ≤ d.cap ∧
        ModifiesTwoRanges d.qA d.cap d.qB d.cap s t)
      (fun _ st t ⟨him, hij', hqc, hmod⟩ ↦ ?_)
      ⟨hi_m, hij, Nat.zero_le _, (ModifiesRange.refl _ _ _).toTwoLeft⟩
    dsimp only [genPairStep]
    refine ⟨?_, ?_⟩
    · split_ifs with h1 h2' h3
      · have he_eq : t.mem (d.runEnd + st.1) = s.mem (d.runEnd + st.1) :=
          hmod.2 _ (by omega) (by omega)
        have he_le : t.mem (d.runEnd + st.1) ≤ d.m := by rw [he_eq]; exact (hre_b st.1 h1).2
        exact ⟨hreF.of_le (by omega), hordF.of_le (by omega), hordF.of_le (by omega),
          hqaF.of_le (by omega), hqbF.of_le (by omega), h2cF.of_le (by omega),
          h2cF.of_le (by omega)⟩
      · exact ⟨hreF.of_le (by omega), h2cF.of_le (by omega), h2cF.of_le (by omega)⟩
    · rw [clientResult_bind_read, clientState_bind_read]
      split_ifs with h1 h2'
      · rw [clientResult_bind_read, clientState_bind_read]
        have he_eq : t.mem (d.runEnd + st.1) = s.mem (d.runEnd + st.1) :=
          hmod.2 _ (by omega) (by omega)
        have he_le : t.mem (d.runEnd + st.1) ≤ d.m := by rw [he_eq]; exact (hre_b st.1 h1).2
        split_ifs with h3
        · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_write,
            clientResult_bind_write, StateTransitionSpec.clientResult_pure,
            clientState_bind_read, clientState_bind_read, clientState_bind_write,
            clientState_bind_write, StateTransitionSpec.clientState_pure]
          dsimp only
          exact ⟨by omega, by omega, by omega,
            (hmod.trans (ModifiesRange.write (by omega) (by omega)).toTwoLeft).trans
              (ModifiesRange.write (by omega) (by omega)).toTwoRight⟩
        · rw [StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
          dsimp only; exact ⟨by omega, by omega, hqc, hmod⟩
      · rw [StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
        exact ⟨him, hij', hqc, hmod⟩
      · rw [StateTransitionSpec.clientResult_pure, StateTransitionSpec.clientState_pure]
        exact ⟨him, hij', hqc, hmod⟩

/-! ### Two-Key Batched Lookup (`lookup2Prog`) -/

/-- Arguments for `lookup2Prog`: resolves `q` two-key queries at slots `[n, n + q)` against
`n` input items at slots `[0, n)` with keys in `{0, …, n - 1}`. -/
structure Lookup2Args where
  /-- First key table base address (length `n + q`). -/
  key0 : ℕ
  /-- Second key table base address (length `n + q`). -/
  key1 : ℕ
  /-- Scratch sorted index array base address (length `n + q`). -/
  arr : ℕ
  /-- Scratch buffer base address (length `n + q`). -/
  tmp : ℕ
  /-- Scratch counting-sort bucket array base address (length `n`). -/
  cnt : ℕ
  /-- 2-word key-pointer table base address. -/
  keyPtrs : ℕ
  /-- Output match array base address (length `q`). -/
  matchOut : ℕ
  /-- Number of input points `n`. -/
  n : ℕ
  /-- Number of queries `q`. -/
  q : ℕ

/-- Word-encoding equivalence for `Lookup2Args`. -/
@[expose] def Lookup2Args.equiv :
    Lookup2Args ≃ (((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := ((((((((a.key0, a.key1), a.arr), a.tmp), a.cnt), a.keyPtrs), a.matchOut), a.n), a.q)
  invFun := fun ((((((((k0, k1), a), t), c), kp), mo), n), q) ↦ ⟨k0, k1, a, t, c, kp, mo, n, q⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding Lookup2Args := .ofEquiv Lookup2Args.equiv

/-- Resolve `args.q` two-key queries against `args.n` input entries using 2-pass radix sort and
sweep-line matching (`O(n + q)` time, zero allocation). -/
def lookup2Prog (args : Lookup2Args) : Memory.Prog Unit := do
  Memory.write args.keyPtrs args.key0
  Memory.write (args.keyPtrs + 1) args.key1
  initIotaProg ⟨args.arr, args.n + args.q⟩
  radixSortMultiProg ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, 2, args.n + args.q, args.n⟩
  sweepMatchProg ⟨args.arr, args.keyPtrs, args.matchOut, 2, args.n, args.q⟩

/-- Entry preconditions for `lookup2Prog`. -/
@[expose] def Lookup2Valid (args : Lookup2Args) (s : Memory.State) : Prop :=
  let m := args.n + args.q
  args.key0 + m ≤ s.frontier ∧
  args.key1 + m ≤ s.frontier ∧
  args.arr + m ≤ s.frontier ∧
  args.tmp + m ≤ s.frontier ∧
  args.cnt + args.n ≤ s.frontier ∧
  args.keyPtrs + 2 ≤ s.frontier ∧
  args.matchOut + args.q ≤ s.frontier ∧
  (args.key0 + m ≤ args.arr ∨ args.arr + m ≤ args.key0) ∧
  (args.key0 + m ≤ args.tmp ∨ args.tmp + m ≤ args.key0) ∧
  (args.key0 + m ≤ args.cnt ∨ args.cnt + args.n ≤ args.key0) ∧
  (args.key0 + m ≤ args.keyPtrs ∨ args.keyPtrs + 2 ≤ args.key0) ∧
  (args.key0 + m ≤ args.matchOut ∨ args.matchOut + args.q ≤ args.key0) ∧
  (args.key1 + m ≤ args.arr ∨ args.arr + m ≤ args.key1) ∧
  (args.key1 + m ≤ args.tmp ∨ args.tmp + m ≤ args.key1) ∧
  (args.key1 + m ≤ args.cnt ∨ args.cnt + args.n ≤ args.key1) ∧
  (args.key1 + m ≤ args.keyPtrs ∨ args.keyPtrs + 2 ≤ args.key1) ∧
  (args.key1 + m ≤ args.matchOut ∨ args.matchOut + args.q ≤ args.key1) ∧
  (args.arr + m ≤ args.tmp ∨ args.tmp + m ≤ args.arr) ∧
  (args.arr + m ≤ args.cnt ∨ args.cnt + args.n ≤ args.arr) ∧
  (args.arr + m ≤ args.keyPtrs ∨ args.keyPtrs + 2 ≤ args.arr) ∧
  (args.arr + m ≤ args.matchOut ∨ args.matchOut + args.q ≤ args.arr) ∧
  (args.tmp + m ≤ args.cnt ∨ args.cnt + args.n ≤ args.tmp) ∧
  (args.tmp + m ≤ args.keyPtrs ∨ args.keyPtrs + 2 ≤ args.tmp) ∧
  (args.tmp + m ≤ args.matchOut ∨ args.matchOut + args.q ≤ args.tmp) ∧
  (args.cnt + args.n ≤ args.keyPtrs ∨ args.keyPtrs + 2 ≤ args.cnt) ∧
  (args.cnt + args.n ≤ args.matchOut ∨ args.matchOut + args.q ≤ args.cnt) ∧
  (args.keyPtrs + 2 ≤ args.matchOut ∨ args.matchOut + args.q ≤ args.keyPtrs) ∧
  (∀ x < m, s.mem (args.key0 + x) < args.n ∧ s.mem (args.key1 + x) < args.n)

private theorem range_disj_mem {a n b m x : ℕ} (h : a + n ≤ b ∨ b + m ≤ a) (hx : x < n) :
    a + x < b ∨ b + m ≤ a + x := by omega

private theorem lookup2_phases {w : ℕ} (args : Lookup2Args) {s : Memory.State}
    (hv : Lookup2Valid args s) (hwf : Memory.WellFormed w s)
    (hm_fit : Fits w (args.n + args.q)) (hk0_fit : Fits w args.key0) (hk1_fit : Fits w args.key1) :
    let m := args.n + args.q
    let s₁ : Memory.State :=
      ⟨Function.update (Function.update s.mem args.keyPtrs args.key0) (args.keyPtrs + 1) args.key1,
        s.frontier⟩
    let s₂ := (Memory.spec 0).clientState s₁ (initIotaProg ⟨args.arr, m⟩)
    let s₃ := (Memory.spec 0).clientState s₂
      (radixSortMultiProg ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, 2, m, args.n⟩)
    (Memory.spec w).ValidHistory s₁
      ((Memory.spec w).clientHistory s₁ (initIotaProg ⟨args.arr, m⟩)) ∧
    RadixSortValid ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, 2, m, args.n⟩ s₂ ∧
    (Memory.spec w).ValidHistory s₂
      ((Memory.spec w).clientHistory s₂
        (radixSortMultiProg ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, 2, m, args.n⟩)) ∧
    SweepMatchValid ⟨args.arr, args.keyPtrs, args.matchOut, 2, args.n, args.q⟩ s₃ ∧
    s₃.frontier = s.frontier ∧
    (∀ a,
      (a < args.arr ∨ args.arr + m ≤ a) →
      (a < args.tmp ∨ args.tmp + m ≤ a) →
      (a < args.cnt ∨ args.cnt + args.n ≤ a) →
      (a < args.keyPtrs ∨ args.keyPtrs + 2 ≤ a) →
      s₃.mem a = s.mem a) ∧
    (∀ c < 2, ∀ x < m, s₃.mem (s₃.mem (args.keyPtrs + c) + x) =
      if c = 0 then s.mem (args.key0 + x) else s.mem (args.key1 + x)) ∧
    memoryCost (initIotaProg ⟨args.arr, m⟩) s₁ ≤ m ∧
    memoryCost (radixSortMultiProg ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, 2, m, args.n⟩) s₂ ≤
      2 * (3 * args.n + 11 * m + 1) := by
  let m := args.n + args.q
  obtain ⟨hk0_fr, hk1_fr, ha_fr, ht_fr, hc_fr, hkp_fr, hmo_fr,
    hk0a, hk0t, hk0c, hk0kp, hk0mo, hk1a, hk1t, hk1c, hk1kp, hk1mo,
    hat, hac, hakp, hamo, htc, htkp, _, hckp, _, hkpmo, hkeys_lt⟩ := hv
  let s₁ : Memory.State :=
    ⟨Function.update (Function.update s.mem args.keyPtrs args.key0) (args.keyPtrs + 1) args.key1,
      s.frontier⟩
  have hmod_s1 : ModifiesRange args.keyPtrs 2 s s₁ := by
    refine ⟨rfl, fun a ha ↦ ?_⟩
    simp only [s₁, Function.update_of_ne (by omega : a ≠ args.keyPtrs + 1),
      Function.update_of_ne (by omega : a ≠ args.keyPtrs)]
  have hwf1 : Memory.WellFormed w s₁ := by
    refine ⟨hwf.1, fun a ↦ ?_⟩
    by_cases h1 : a = args.keyPtrs + 1
    · subst h1; simpa [s₁] using hk1_fit
    · by_cases h0 : a = args.keyPtrs
      · subst h0; simp only [s₁, Function.update_of_ne h1, Function.update_self]; exact hk0_fit
      · simp only [s₁, Function.update_of_ne h1, Function.update_of_ne h0]; exact hwf.2 a
  have hkp0 : s₁.mem args.keyPtrs = args.key0 := by simp [s₁]
  have hkp1 : s₁.mem (args.keyPtrs + 1) = args.key1 := by simp [s₁]
  obtain ⟨hv_io, hmod_io, hio_val, hc_io⟩ :=
    initIotaProg_spec (w := w) ⟨args.arr, m⟩ (by rw [hmod_s1.1]; exact ha_fr) hm_fit
  dsimp only at hmod_io hio_val hc_io
  let s₂ := (Memory.spec 0).clientState s₁ (initIotaProg ⟨args.arr, m⟩)
  have hwf2 : Memory.WellFormed w s₂ := wellFormed_clientState _ hwf1 hv_io
  have hkp_s2 : ∀ c < 2, s₂.mem (args.keyPtrs + c) = if c = 0 then args.key0 else args.key1 := by
    intro c hc
    rw [hmod_io.2 _ (range_disj_mem (Or.symm hakp) hc)]
    interval_cases c
    · simpa using hkp0
    · simpa using hkp1
  have hkey_s2 : ∀ c < 2, ∀ x < m, s₂.mem (s₂.mem (args.keyPtrs + c) + x) =
      if c = 0 then s.mem (args.key0 + x) else s.mem (args.key1 + x) := by
    intro c hc x hx
    rw [hkp_s2 c hc]
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]
      rw [hmod_io.2 _ (range_disj_mem hk0a hx), hmod_s1.2 _ (range_disj_mem hk0kp hx)]
    · simp only [hc0, ↓reduceIte]
      rw [hmod_io.2 _ (range_disj_mem hk1a hx), hmod_s1.2 _ (range_disj_mem hk1kp hx)]
  have hrsv : RadixSortValid ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, 2, m, args.n⟩ s₂ := by
    refine ⟨by rw [hmod_io.1, hmod_s1.1]; exact ha_fr,
      by rw [hmod_io.1, hmod_s1.1]; exact ht_fr,
      by rw [hmod_io.1, hmod_s1.1]; exact hc_fr,
      by rw [hmod_io.1, hmod_s1.1]; exact hkp_fr,
      hat, hac, htc, Or.symm hakp, Or.symm htkp, Or.symm hckp, ?_, ?_, ?_, ?_, ?_⟩
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp_s2 c hc, hio_val i hi, hmod_io.1, hmod_s1.1]
      split_ifs
      · exact lt_of_lt_of_le (Nat.add_lt_add_left hi _) hk0_fr
      · exact lt_of_lt_of_le (Nat.add_lt_add_left hi _) hk1_fr
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp_s2 c hc, hio_val i hi]
      split_ifs
      · exact range_disj_mem hk0a hi
      · exact range_disj_mem hk1a hi
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp_s2 c hc, hio_val i hi]
      split_ifs
      · exact range_disj_mem hk0t hi
      · exact range_disj_mem hk1t hi
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hkp_s2 c hc, hio_val i hi]
      split_ifs
      · exact range_disj_mem hk0c hi
      · exact range_disj_mem hk1c hi
    · intro c hc i hi; dsimp only at hc hi ⊢; rw [hio_val i hi, hkey_s2 c hc i hi]
      split_ifs
      · exact (hkeys_lt i hi).1
      · exact (hkeys_lt i hi).2
  obtain ⟨hv_rs, hmod_rs, ⟨σ, hσ_eq, hσ_sort⟩, hc_rs⟩ :=
    radixSortMultiProg_spec (w := w) ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, 2, m, args.n⟩
      hrsv hwf2 hm_fit
  dsimp only at hmod_rs hσ_eq hσ_sort hc_rs
  let s₃ := (Memory.spec 0).clientState s₂
    (radixSortMultiProg ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, 2, m, args.n⟩)
  have hkp_s3 : ∀ c < 2, s₃.mem (args.keyPtrs + c) = if c = 0 then args.key0 else args.key1 := by
    intro c hc
    rw [hmod_rs.2 _ (range_disj_mem (Or.symm hakp) hc) (range_disj_mem (Or.symm hckp) hc)
      (range_disj_mem (Or.symm htkp) hc), hkp_s2 c hc]
  have hkey_s3 : ∀ c < 2, ∀ x < m, s₃.mem (s₃.mem (args.keyPtrs + c) + x) =
      if c = 0 then s.mem (args.key0 + x) else s.mem (args.key1 + x) := by
    intro c hc x hx
    rw [hkp_s3 c hc]
    by_cases hc0 : c = 0
    · simp only [hc0, ↓reduceIte]
      rw [hmod_rs.2 _ (range_disj_mem hk0a hx) (range_disj_mem hk0c hx) (range_disj_mem hk0t hx),
        hmod_io.2 _ (range_disj_mem hk0a hx), hmod_s1.2 _ (range_disj_mem hk0kp hx)]
    · simp only [hc0, ↓reduceIte]
      rw [hmod_rs.2 _ (range_disj_mem hk1a hx) (range_disj_mem hk1c hx) (range_disj_mem hk1t hx),
        hmod_io.2 _ (range_disj_mem hk1a hx), hmod_s1.2 _ (range_disj_mem hk1kp hx)]
  have hsmv : SweepMatchValid ⟨args.arr, args.keyPtrs, args.matchOut, 2, args.n, args.q⟩ s₃ := by
    refine ⟨by rw [hmod_rs.1, hmod_io.1, hmod_s1.1]; exact ha_fr,
      by rw [hmod_rs.1, hmod_io.1, hmod_s1.1]; exact hkp_fr,
      by rw [hmod_rs.1, hmod_io.1, hmod_s1.1]; exact hmo_fr,
      hamo, hkpmo, ?_, ?_, σ, ?_, ?_⟩
    · intro c hc x hx; dsimp only at hc hx ⊢; rw [hkp_s3 c hc, hmod_rs.1, hmod_io.1, hmod_s1.1]
      split_ifs
      · exact lt_of_lt_of_le (Nat.add_lt_add_left hx _) hk0_fr
      · exact lt_of_lt_of_le (Nat.add_lt_add_left hx _) hk1_fr
    · intro c hc x hx; dsimp only at hc hx ⊢; rw [hkp_s3 c hc]
      split_ifs
      · exact range_disj_mem hk0mo hx
      · exact range_disj_mem hk1mo hx
    · intro i; rw [hσ_eq i, hio_val (σ i).1 (σ i).2]
    · intro i j hij
      have hs := hσ_sort i j hij
      rw [hσ_eq i, hσ_eq j, hio_val (σ i).1 (σ i).2, hio_val (σ j).1 (σ j).2] at hs
      have hkeq : ∀ c < 2, ∀ x < m,
          s₃.mem (s₃.mem (args.keyPtrs + c) + x) = s₂.mem (s₂.mem (args.keyPtrs + c) + x) := by
        intro c hc x hx; rw [hkey_s3 c hc x hx, hkey_s2 c hc x hx]
      rcases hs with ⟨c, hc1, hc2, hpre, hlt⟩ | ⟨heq, hle⟩
      · refine Or.inl ⟨c, hc1, hc2, fun k hk1 hk2 ↦ ?_, ?_⟩
        · dsimp only at hk1 hk2 ⊢
          rw [hkeq k (by omega) (σ i).1 (σ i).2, hkeq k (by omega) (σ j).1 (σ j).2]
          exact hpre k hk1 hk2
        · dsimp only
          rw [hkeq c hc2 (σ i).1 (σ i).2, hkeq c hc2 (σ j).1 (σ j).2]; exact hlt
      · refine Or.inr ⟨fun k hk1 hk2 ↦ ?_, hle⟩
        dsimp only at hk1 hk2 ⊢
        rw [hkeq k hk2 (σ i).1 (σ i).2, hkeq k hk2 (σ j).1 (σ j).2]
        exact heq k hk1 hk2
  refine ⟨hv_io, hrsv, hv_rs, hsmv, by rw [hmod_rs.1, hmod_io.1, hmod_s1.1], ?_, hkey_s3,
    hc_io, hc_rs⟩
  intro a h1 h2 h3 h4
  rw [hmod_rs.2 a h1 h3 h2, hmod_io.2 a h1, hmod_s1.2 a h4]

/-- Exact correctness, framing, and `O(n + q)` cost of `lookup2Prog`. -/
theorem lookup2Prog_spec {w : ℕ} (args : Lookup2Args) {s : Memory.State}
    (hv : Lookup2Valid args s) (hwf : Memory.WellFormed w s)
    (hm_fit : Fits w (args.n + args.q)) (hk0_fit : Fits w args.key0) (hk1_fit : Fits w args.key1) :
    let s' := (Memory.spec 0).clientState s (lookup2Prog args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (lookup2Prog args)) ∧
    s'.frontier = s.frontier ∧
    (∀ a,
      (a < args.arr ∨ args.arr + (args.n + args.q) ≤ a) →
      (a < args.tmp ∨ args.tmp + (args.n + args.q) ≤ a) →
      (a < args.cnt ∨ args.cnt + args.n ≤ a) →
      (a < args.keyPtrs ∨ args.keyPtrs + 2 ≤ a) →
      (a < args.matchOut ∨ args.matchOut + args.q ≤ a) →
      s'.mem a = s.mem a) ∧
    (∀ k < args.q,
      (s'.mem (args.matchOut + k) = 0 →
        ∀ p < args.n,
          ¬ (s.mem (args.key0 + (args.n + k)) = s.mem (args.key0 + p) ∧
            s.mem (args.key1 + (args.n + k)) = s.mem (args.key1 + p))) ∧
      (∀ p, s'.mem (args.matchOut + k) = p + 1 →
        p < args.n ∧
        s.mem (args.key0 + (args.n + k)) = s.mem (args.key0 + p) ∧
        s.mem (args.key1 + (args.n + k)) = s.mem (args.key1 + p))) ∧
    memoryCost (lookup2Prog args) s ≤ 37 * args.n + 31 * args.q + 4 := by
  have hkp_fr : args.keyPtrs + 2 ≤ s.frontier := hv.2.2.2.2.2.1
  obtain ⟨hv_io, _, hv_rs, hsmv, hfr3, hmem3, hkey_s3, hc_io, hc_rs⟩ :=
    lookup2_phases args hv hwf hm_fit hk0_fit hk1_fit
  let s₁ : Memory.State :=
    ⟨Function.update (Function.update s.mem args.keyPtrs args.key0) (args.keyPtrs + 1) args.key1,
      s.frontier⟩
  let s₂ := (Memory.spec 0).clientState s₁ (initIotaProg ⟨args.arr, args.n + args.q⟩)
  let s₃ := (Memory.spec 0).clientState s₂
    (radixSortMultiProg ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, 2, args.n + args.q, args.n⟩)
  obtain ⟨hv_sm, hmod_sm, hres_sm, hc_sm⟩ :=
    sweepMatchProg_spec (w := w) ⟨args.arr, args.keyPtrs, args.matchOut, 2, args.n, args.q⟩
      hsmv (hm_fit.of_le (Nat.le_add_right args.n args.q))
  dsimp only at hmod_sm hres_sm hc_sm
  have hv_all : (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (lookup2Prog args)) := by
    unfold lookup2Prog
    refine validHistory_write_bind (by omega) hk0_fit ?_
    refine validHistory_write_bind (by dsimp only; omega) hk1_fit ?_
    refine validHistory_bind_step hv_io ?_
    rw [clientState_width]
    refine validHistory_bind_step hv_rs ?_
    rw [clientState_width]
    exact hv_sm
  have hst_all : (Memory.spec 0).clientState s (lookup2Prog args) =
      (Memory.spec 0).clientState s₃
        (sweepMatchProg ⟨args.arr, args.keyPtrs, args.matchOut, 2, args.n, args.q⟩) := by
    unfold lookup2Prog
    rw [clientState_bind_write, clientState_bind_write, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind]
  have hcost_all : memoryCost (lookup2Prog args) s ≤ 37 * args.n + 31 * args.q + 4 := by
    unfold lookup2Prog
    rw [memoryCost_bind', memoryCost_write, clientState_write, memoryCost_bind', memoryCost_write,
      clientState_write, memoryCost_bind', memoryCost_bind']
    change 1 + (1 + (memoryCost (initIotaProg ⟨args.arr, args.n + args.q⟩) s₁ +
      (memoryCost
        (radixSortMultiProg
          ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, 2, args.n + args.q, args.n⟩) s₂ +
        memoryCost (sweepMatchProg ⟨args.arr, args.keyPtrs, args.matchOut, 2, args.n, args.q⟩) s₃)))
      ≤ 37 * args.n + 31 * args.q + 4
    have h1 : memoryCost (initIotaProg ⟨args.arr, args.n + args.q⟩) s₁ ≤ args.n + args.q := hc_io
    have h2 : memoryCost
        (radixSortMultiProg
          ⟨args.arr, args.tmp, args.cnt, args.keyPtrs, 2, args.n + args.q, args.n⟩) s₂ ≤
        2 * (3 * args.n + 11 * (args.n + args.q) + 1) := hc_rs
    have h3 : memoryCost
        (sweepMatchProg ⟨args.arr, args.keyPtrs, args.matchOut, 2, args.n, args.q⟩) s₃ ≤
        (args.n + args.q) * (3 * 2 + 2) := hc_sm
    omega
  refine ⟨hv_all, by rw [hst_all, hmod_sm.1, hfr3], ?_, ?_, hcost_all⟩
  · intro a h1 h2 h3 h4 h5
    rw [hst_all, hmod_sm.2 a h5, hmem3 a h1 h2 h3 h4]
  · intro k hk
    rw [hst_all]
    have hkeq_iff : ∀ p < args.n,
        KeyEqFrom (fun c v ↦ s₃.mem (s₃.mem (args.keyPtrs + c) + v)) 2 0 (args.n + k) p ↔
        (s.mem (args.key0 + (args.n + k)) = s.mem (args.key0 + p) ∧
          s.mem (args.key1 + (args.n + k)) = s.mem (args.key1 + p)) := by
      intro p hp
      constructor
      · intro h
        have h0 : s₃.mem (s₃.mem (args.keyPtrs + 0) + (args.n + k)) =
            s₃.mem (s₃.mem (args.keyPtrs + 0) + p) := h 0 (Nat.zero_le _) (by omega)
        have h1 : s₃.mem (s₃.mem (args.keyPtrs + 1) + (args.n + k)) =
            s₃.mem (s₃.mem (args.keyPtrs + 1) + p) := h 1 (Nat.zero_le _) (by omega)
        rw [hkey_s3 0 (by omega) (args.n + k) (by omega), hkey_s3 0 (by omega) p (by omega)] at h0
        rw [hkey_s3 1 (by omega) (args.n + k) (by omega), hkey_s3 1 (by omega) p (by omega)] at h1
        exact ⟨by simpa using h0, by simpa using h1⟩
      · rintro ⟨h0, h1⟩ c _ hc
        change s₃.mem (s₃.mem (args.keyPtrs + c) + (args.n + k)) =
          s₃.mem (s₃.mem (args.keyPtrs + c) + p)
        rw [hkey_s3 c hc (args.n + k) (by omega), hkey_s3 c hc p (by omega)]
        interval_cases c <;> simp [h0, h1]
    obtain ⟨h0, h1⟩ := hres_sm k hk
    exact ⟨fun hz p hp hpair ↦ h0 hz p hp ((hkeq_iff p hp).mpr hpair),
      fun p hp ↦ let ⟨hp_lt, hke⟩ := h1 p hp; ⟨hp_lt, (hkeq_iff p hp_lt).mp hke⟩⟩

/-- Frontier-bounded Word-RAM realization certificate for `lookup2Prog`. -/
theorem lookup2Prog_realizesBounded :
    RealizesBounded .exact lookup2Prog WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 2 ∧
        Fits w (args.arr + (args.n + args.q)) ∧
        Fits w (args.tmp + (args.n + args.q)) ∧
        Fits w (args.cnt + args.n) ∧
        Fits w (args.keyPtrs + 2) ∧
        Fits w (args.matchOut + args.q) ∧
        Fits w args.key0 ∧
        Fits w args.key1 ∧
        Lookup2Valid args s)
      (fun _ _ ↦ 0) := by
  have hio := initIotaProg_realizesBounded
  have hrs := radixSortMultiProg_realizesBounded
  have hsm := sweepMatchProg_realizesBounded
  unfold lookup2Prog
  realize
  · exact h.2.2.2.2.1.of_le (by omega)
  · exact h.2.1.of_le (by omega)
  · exact h.2.1
  · exact h.1.of_le (by omega)
  · exact h.1
  · exact h.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.2.2.1
  · exact (lookup2_phases d h.2.2.2.2.2.2.2.2 hmem (h.2.1.of_le (by omega))
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1).2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.1.of_le (by omega)
  · exact (lookup2_phases d h.2.2.2.2.2.2.2.2 hmem (h.2.1.of_le (by omega))
      h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1).2.2.2.1

end Papers.arxiv_2112_14980
