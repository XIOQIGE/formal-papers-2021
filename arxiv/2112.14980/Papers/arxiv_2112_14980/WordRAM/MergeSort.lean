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

public import Papers.arxiv_2112_14980.WordRAM.SignedArith

import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Tactic.Realize
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log

/-!
# Certified Bottom-Up Iterative Merge Sort over Signed-Encoded Words

## Main definitions

* `mergeRunProg`: zero-allocation merge of two adjacent sorted slices in `signedLe` order.
* `mergeSortProg`: zero-allocation bottom-up iterative merge sort in `O(n · (log₂(n + 1) + 1))`
  Word-RAM operations.

## Main results

* `mergeRunProg_spec`, `mergeRunProg_realizesBounded`: exact merge correctness and framing.
* `mergeSortProg_spec`, `mergeSortProg_realizesBounded`: permutation, sortedness under `signedLe`,
  framing, and `O(n · (log₂(n + 1) + 1))` memory cost.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- Arguments `(keys, arr, tmp, lo, mid, hi)` for merging `arr[lo..mid)` and `arr[mid..hi)`
into `tmp[lo..hi)` in `signedLe` order on `keys[·]`. -/
structure MergeRunArgs where
  /-- Key array base address (`keys[v]` is a signed-encoded word). -/
  keys : ℕ
  /-- Source index array base address. -/
  arr : ℕ
  /-- Destination scratch index array base address. -/
  tmp : ℕ
  /-- Start index `lo`. -/
  lo : ℕ
  /-- Split index `mid`. -/
  mid : ℕ
  /-- End index `hi`. -/
  hi : ℕ

/-- Word-encoding equivalence for `MergeRunArgs`. -/
@[expose] def MergeRunArgs.equiv : MergeRunArgs ≃ ((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ where
  toFun a := (((((a.keys, a.arr), a.tmp), a.lo), a.mid), a.hi)
  invFun := fun (((((k, a), t), l), m), h) ↦ ⟨k, a, t, l, m, h⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding MergeRunArgs := .ofEquiv MergeRunArgs.equiv

private def mergeRunStep (env : MergeRunArgs × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let i := env.2.1
  let j := env.2.2.1
  let dst := env.2.2.2
  if i = env.1.mid then
    let v ← Memory.read (env.1.arr + j)
    Memory.write (env.1.tmp + dst) v
    pure (i, (j + 1, dst + 1))
  else if j = env.1.hi then
    let v ← Memory.read (env.1.arr + i)
    Memory.write (env.1.tmp + dst) v
    pure (i + 1, (j, dst + 1))
  else
    let vi ← Memory.read (env.1.arr + i)
    let ki ← Memory.read (env.1.keys + vi)
    let vj ← Memory.read (env.1.arr + j)
    let kj ← Memory.read (env.1.keys + vj)
    if (ki % 2 = 1 ∧ (kj % 2 = 0 ∨ kj ≤ ki)) ∨ (ki % 2 = 0 ∧ kj % 2 = 0 ∧ ki ≤ kj) then
      Memory.write (env.1.tmp + dst) vi
      pure (i + 1, (j, dst + 1))
    else
      Memory.write (env.1.tmp + dst) vj
      pure (i, (j + 1, dst + 1))

/-- Merge sorted slices `arr[lo..mid)` and `arr[mid..hi)` into `tmp[lo..hi)` in `≤ 5 * (hi - lo)`
memory operations and zero allocations. -/
def mergeRunProg (args : MergeRunArgs) : Memory.Prog Unit := do
  let _ ← iterate mergeRunStep args (args.hi - args.lo) (args.lo, (args.mid, args.lo))
  pure ()

/-- Entry preconditions for `mergeRunProg`. -/
@[expose] def MergeRunValid (args : MergeRunArgs) (s : Memory.State) : Prop :=
  args.lo ≤ args.mid ∧ args.mid ≤ args.hi ∧
  args.arr + args.hi ≤ s.frontier ∧
  args.tmp + args.hi ≤ s.frontier ∧
  (args.arr + args.hi ≤ args.tmp + args.lo ∨ args.tmp + args.hi ≤ args.arr + args.lo) ∧
  (∀ x, args.lo ≤ x → x < args.hi → args.keys + s.mem (args.arr + x) < s.frontier) ∧
  (∀ x, args.lo ≤ x → x < args.hi →
    args.keys + s.mem (args.arr + x) < args.tmp + args.lo ∨
    args.tmp + args.hi ≤ args.keys + s.mem (args.arr + x))

/-- Exact correctness, permutation, framing, and `5 * (hi - lo)` cost of `mergeRunProg`. -/
theorem mergeRunProg_spec {w : ℕ} (args : MergeRunArgs) {s : Memory.State}
    (hv : MergeRunValid args s) (hwf : Memory.WellFormed w s)
    (hsortL : ∀ p q, args.lo ≤ p → p < q → q < args.mid →
      signedLe (s.mem (args.keys + s.mem (args.arr + p)))
        (s.mem (args.keys + s.mem (args.arr + q))))
    (hsortR : ∀ p q, args.mid ≤ p → p < q → q < args.hi →
      signedLe (s.mem (args.keys + s.mem (args.arr + p)))
        (s.mem (args.keys + s.mem (args.arr + q)))) :
    let s' := (Memory.spec 0).clientState s (mergeRunProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mergeRunProg args)) ∧
    ModifiesRange (args.tmp + args.lo) (args.hi - args.lo) s s' ∧
    List.Perm (memSlice s'.mem args.tmp args.lo args.hi)
      (memSlice s.mem args.arr args.lo args.hi) ∧
    (∀ p q, args.lo ≤ p → p < q → q < args.hi →
      signedLe (s.mem (args.keys + s'.mem (args.tmp + p)))
        (s.mem (args.keys + s'.mem (args.tmp + q)))) ∧
    memoryCost (mergeRunProg args) s ≤ 5 * (args.hi - args.lo) := by
  obtain ⟨hlo_mid, hmid_hi, harr_fr, htmp_fr, hat, hk_fr, hk_dt⟩ := hv
  let keyOf : ℕ → ℕ := fun v ↦ s.mem (args.keys + v)
  have hloop : ∀ k i j dst t,
      args.lo ≤ i → i ≤ args.mid → args.mid ≤ j → j ≤ args.hi →
      dst = i + j - args.mid → dst + k = args.hi →
      ModifiesRange (args.tmp + args.lo) (args.hi - args.lo) s t →
      List.Perm (memSlice t.mem args.tmp args.lo dst ++
        memSlice s.mem args.arr i args.mid ++ memSlice s.mem args.arr j args.hi)
        (memSlice s.mem args.arr args.lo args.hi) →
      (∀ p q, args.lo ≤ p → p < q → q < dst →
        signedLe (keyOf (t.mem (args.tmp + p))) (keyOf (t.mem (args.tmp + q)))) →
      (∀ p, args.lo ≤ p → p < dst → ∀ q, i ≤ q → q < args.mid →
        signedLe (keyOf (t.mem (args.tmp + p))) (keyOf (s.mem (args.arr + q)))) →
      (∀ p, args.lo ≤ p → p < dst → ∀ q, j ≤ q → q < args.hi →
        signedLe (keyOf (t.mem (args.tmp + p))) (keyOf (s.mem (args.arr + q)))) →
      let t' := (Memory.spec 0).clientState t (iterate mergeRunStep args k (i, (j, dst)))
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate mergeRunStep args k (i, (j, dst)))) ∧
      ModifiesRange (args.tmp + args.lo) (args.hi - args.lo) s t' ∧
      List.Perm (memSlice t'.mem args.tmp args.lo args.hi)
        (memSlice s.mem args.arr args.lo args.hi) ∧
      (∀ p q, args.lo ≤ p → p < q → q < args.hi →
        signedLe (keyOf (t'.mem (args.tmp + p))) (keyOf (t'.mem (args.tmp + q)))) ∧
      memoryCost (iterate mergeRunStep args k (i, (j, dst))) t ≤ 5 * k := by
    intro k
    induction k with
    | zero =>
      intro i j dst t hli him hmj hjh hdst hdk hmod hperm hst _ _
      have hi_eq : i = args.mid := by omega
      have hj_eq : j = args.hi := by omega
      have hd_eq : dst = args.hi := by omega
      subst hi_eq hj_eq hd_eq
      simp only [memSlice_empty, List.append_nil] at hperm
      exact ⟨validHistory_pure w t _, hmod, hperm, hst, by simp [iterate]⟩
    | succ k ih =>
      intro i j dst t hli him hmj hjh hdst hdk hmod hperm hst hleL hleR
      have hdst_lt : dst < args.hi := by omega
      have hdst_ge : args.lo ≤ dst := by omega
      -- Helper to advance by writing `val` at `tmp[dst]` from either left (`i`) or right (`j`).
      by_cases hi_end : i = args.mid
      · have hj_lt : j < args.hi := by omega
        have hvj_eq : t.mem (args.arr + j) = s.mem (args.arr + j) := hmod.2 _ (by omega)
        let t₁ : Memory.State :=
          ⟨Function.update t.mem (args.tmp + dst) (s.mem (args.arr + j)), t.frontier⟩
        have hstep_val : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (mergeRunStep (args, (i, (j, dst))))) := by
          unfold mergeRunStep; dsimp only; simp only [hi_end, ↓reduceIte]
          refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
          rw [hvj_eq]
          exact validHistory_write_bind (by rw [hmod.1]; omega) (hwf.2 _)
            (validHistory_pure w _ _)
        have hstep_st : (Memory.spec 0).clientState t
            (mergeRunStep (args, (i, (j, dst)))) = t₁ := by
          unfold mergeRunStep; dsimp only; simp only [hi_end, ↓reduceIte]
          rw [clientState_bind_read, clientState_bind_write, StateTransitionSpec.clientState_pure,
            hvj_eq]
        have hstep_res : (Memory.spec 0).clientResult t
            (mergeRunStep (args, (i, (j, dst)))) = (i, (j + 1, dst + 1)) := by
          unfold mergeRunStep; dsimp only; simp only [hi_end, ↓reduceIte]
          rw [clientResult_bind_read, clientResult_bind_write,
            StateTransitionSpec.clientResult_pure]
        have hmod1 : ModifiesRange (args.tmp + args.lo) (args.hi - args.lo) s t₁ :=
          hmod.trans (ModifiesRange.write (by omega) (by omega))
        have hslice1 : memSlice t₁.mem args.tmp args.lo (dst + 1) =
            memSlice t.mem args.tmp args.lo dst ++ [s.mem (args.arr + j)] := by
          rw [memSlice_concat t₁.mem args.tmp args.lo dst hdst_ge]
          have hpref : memSlice t₁.mem args.tmp args.lo dst = memSlice t.mem args.tmp args.lo dst :=
            memSlice_eq_of_agree (fun x h1 h2 ↦ Function.update_of_ne (by omega) _ _)
          rw [hpref]; simp [t₁]
        have hperm1 : List.Perm (memSlice t₁.mem args.tmp args.lo (dst + 1) ++
            memSlice s.mem args.arr i args.mid ++ memSlice s.mem args.arr (j + 1) args.hi)
            (memSlice s.mem args.arr args.lo args.hi) := by
          rw [hslice1, hi_end, memSlice_empty, List.append_nil]
          rw [hi_end, memSlice_empty, List.append_nil, memSlice_cons s.mem args.arr j args.hi hj_lt]
            at hperm
          simpa only [List.append_assoc, List.singleton_append] using hperm
        have hst1 : ∀ p q, args.lo ≤ p → p < q → q < dst + 1 →
            signedLe (keyOf (t₁.mem (args.tmp + p))) (keyOf (t₁.mem (args.tmp + q))) := by
          intro p q hp hpq hq
          have hp_lt : p < dst := by omega
          simp only [t₁, Function.update_of_ne (by omega : args.tmp + p ≠ args.tmp + dst)]
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq_lt | rfl
          · simp only [Function.update_of_ne (by omega : args.tmp + q ≠ args.tmp + dst)]
            exact hst p q hp hpq hq_lt
          · simp only [Function.update_self]
            exact hleR p hp hp_lt j le_rfl hj_lt
        have hleR1 : ∀ p, args.lo ≤ p → p < dst + 1 → ∀ q, j + 1 ≤ q → q < args.hi →
            signedLe (keyOf (t₁.mem (args.tmp + p))) (keyOf (s.mem (args.arr + q))) := by
          intro p hp hp_lt q hq1 hq2
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp_lt with hp_lt' | rfl
          · simp only [t₁, Function.update_of_ne (by omega : args.tmp + p ≠ args.tmp + dst)]
            exact hleR p hp hp_lt' q (by omega) hq2
          · simp only [t₁, Function.update_self]
            exact hsortR j q hmj (by omega) hq2
        obtain ⟨hv2, hm2, hp2, hs2, hc2⟩ :=
          ih i (j + 1) (dst + 1) t₁ hli him (by omega) (by omega) (by omega) (by omega) hmod1
            hperm1 hst1 (fun _ _ _ q h1 h2 ↦ by omega) hleR1
        refine ⟨(validHistory_bind w _ _ t).mpr
            ⟨hstep_val, by
              rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
          by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
          by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hp2,
          by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hs2, ?_⟩
        rw [show iterate mergeRunStep args (k + 1) (i, (j, dst)) =
            (mergeRunStep (args, (i, (j, dst)))).bind (iterate mergeRunStep args k) from rfl,
          memoryCost_bind, hstep_res, hstep_st]
        have hcw : memoryCost (mergeRunStep (args, (i, (j, dst)))) t = 2 := by
          unfold mergeRunStep; dsimp only; simp only [hi_end, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
            memoryCost_write, memoryCost_pure]
        omega
      · by_cases hj_end : j = args.hi
        · have hi_lt : i < args.mid := by omega
          have hvi_eq : t.mem (args.arr + i) = s.mem (args.arr + i) := hmod.2 _ (by omega)
          let t₁ : Memory.State :=
            ⟨Function.update t.mem (args.tmp + dst) (s.mem (args.arr + i)), t.frontier⟩
          have hstep_val : (Memory.spec w).ValidHistory t
              ((Memory.spec w).clientHistory t (mergeRunStep (args, (i, (j, dst))))) := by
            unfold mergeRunStep; dsimp only; simp only [hi_end, hj_end, ↓reduceIte]
            refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
            rw [hvi_eq]
            exact validHistory_write_bind (by rw [hmod.1]; omega) (hwf.2 _)
              (validHistory_pure w _ _)
          have hstep_st : (Memory.spec 0).clientState t
              (mergeRunStep (args, (i, (j, dst)))) = t₁ := by
            unfold mergeRunStep; dsimp only; simp only [hi_end, hj_end, ↓reduceIte]
            rw [clientState_bind_read, clientState_bind_write,
              StateTransitionSpec.clientState_pure, hvi_eq]
          have hstep_res : (Memory.spec 0).clientResult t
              (mergeRunStep (args, (i, (j, dst)))) = (i + 1, (j, dst + 1)) := by
            unfold mergeRunStep; dsimp only; simp only [hi_end, hj_end, ↓reduceIte]
            rw [clientResult_bind_read, clientResult_bind_write,
              StateTransitionSpec.clientResult_pure]
          have hmod1 : ModifiesRange (args.tmp + args.lo) (args.hi - args.lo) s t₁ :=
            hmod.trans (ModifiesRange.write (by omega) (by omega))
          have hslice1 : memSlice t₁.mem args.tmp args.lo (dst + 1) =
              memSlice t.mem args.tmp args.lo dst ++ [s.mem (args.arr + i)] := by
            rw [memSlice_concat t₁.mem args.tmp args.lo dst hdst_ge]
            have hpref :
                memSlice t₁.mem args.tmp args.lo dst = memSlice t.mem args.tmp args.lo dst :=
              memSlice_eq_of_agree (fun x h1 h2 ↦ Function.update_of_ne (by omega) _ _)
            rw [hpref]; simp [t₁]
          have hperm1 : List.Perm (memSlice t₁.mem args.tmp args.lo (dst + 1) ++
              memSlice s.mem args.arr (i + 1) args.mid ++ memSlice s.mem args.arr j args.hi)
              (memSlice s.mem args.arr args.lo args.hi) := by
            rw [hslice1, hj_end, memSlice_empty, List.append_nil]
            rw [hj_end, memSlice_empty, List.append_nil,
              memSlice_cons s.mem args.arr i args.mid hi_lt] at hperm
            simpa only [List.append_assoc, List.singleton_append] using hperm
          have hst1 : ∀ p q, args.lo ≤ p → p < q → q < dst + 1 →
              signedLe (keyOf (t₁.mem (args.tmp + p))) (keyOf (t₁.mem (args.tmp + q))) := by
            intro p q hp hpq hq
            have hp_lt : p < dst := by omega
            simp only [t₁, Function.update_of_ne (by omega : args.tmp + p ≠ args.tmp + dst)]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq_lt | rfl
            · simp only [Function.update_of_ne (by omega : args.tmp + q ≠ args.tmp + dst)]
              exact hst p q hp hpq hq_lt
            · simp only [Function.update_self]
              exact hleL p hp hp_lt i le_rfl hi_lt
          have hleL1 : ∀ p, args.lo ≤ p → p < dst + 1 → ∀ q, i + 1 ≤ q → q < args.mid →
              signedLe (keyOf (t₁.mem (args.tmp + p))) (keyOf (s.mem (args.arr + q))) := by
            intro p hp hp_lt q hq1 hq2
            rcases Nat.lt_succ_iff_lt_or_eq.mp hp_lt with hp_lt' | rfl
            · simp only [t₁, Function.update_of_ne (by omega : args.tmp + p ≠ args.tmp + dst)]
              exact hleL p hp hp_lt' q (by omega) hq2
            · simp only [t₁, Function.update_self]
              exact hsortL i q hli (by omega) hq2
          obtain ⟨hv2, hm2, hp2, hs2, hc2⟩ :=
            ih (i + 1) j (dst + 1) t₁ (by omega) (by omega) hmj hjh (by omega) (by omega) hmod1
              hperm1 hst1 hleL1 (fun _ _ _ q h1 h2 ↦ by omega)
          refine ⟨(validHistory_bind w _ _ t).mpr
              ⟨hstep_val, by
                rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
            by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
            by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hp2,
            by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hs2, ?_⟩
          rw [show iterate mergeRunStep args (k + 1) (i, (j, dst)) =
              (mergeRunStep (args, (i, (j, dst)))).bind (iterate mergeRunStep args k) from rfl,
            memoryCost_bind, hstep_res, hstep_st]
          have hcw : memoryCost (mergeRunStep (args, (i, (j, dst)))) t = 2 := by
            unfold mergeRunStep; dsimp only; simp only [hi_end, hj_end, ↓reduceIte]
            rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
              memoryCost_write, memoryCost_pure]
          omega
        · -- Both halves non-empty: compare `keyOf (arr[i])` vs `keyOf (arr[j])`.
          have hi_lt : i < args.mid := by omega
          have hj_lt : j < args.hi := by omega
          have hvi_eq : t.mem (args.arr + i) = s.mem (args.arr + i) := hmod.2 _ (by omega)
          have hvj_eq : t.mem (args.arr + j) = s.mem (args.arr + j) := hmod.2 _ (by omega)
          have hki_eq : t.mem (args.keys + s.mem (args.arr + i)) = keyOf (s.mem (args.arr + i)) :=
            hmod.2 _ (by have := hk_dt i hli (by omega); omega)
          have hkj_eq : t.mem (args.keys + s.mem (args.arr + j)) = keyOf (s.mem (args.arr + j)) :=
            hmod.2 _ (by have := hk_dt j (by omega) hj_lt; omega)
          by_cases hcmp : signedLe (keyOf (s.mem (args.arr + i))) (keyOf (s.mem (args.arr + j)))
          · let t₁ : Memory.State :=
              ⟨Function.update t.mem (args.tmp + dst) (s.mem (args.arr + i)), t.frontier⟩
            have hcmp_cond :
                (keyOf (s.mem (args.arr + i)) % 2 = 1 ∧
                  (keyOf (s.mem (args.arr + j)) % 2 = 0 ∨
                    keyOf (s.mem (args.arr + j)) ≤ keyOf (s.mem (args.arr + i)))) ∨
                (keyOf (s.mem (args.arr + i)) % 2 = 0 ∧ keyOf (s.mem (args.arr + j)) % 2 = 0 ∧
                  keyOf (s.mem (args.arr + i)) ≤ keyOf (s.mem (args.arr + j))) := hcmp
            have hstep_val : (Memory.spec w).ValidHistory t
                ((Memory.spec w).clientHistory t (mergeRunStep (args, (i, (j, dst))))) := by
              unfold mergeRunStep; dsimp only; simp only [hi_end, hj_end, ↓reduceIte]
              refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
              rw [hvi_eq]
              refine validHistory_read_bind (by rw [hmod.1]; exact hk_fr i hli (by omega)) ?_
              rw [hki_eq]
              refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
              rw [hvj_eq]
              refine validHistory_read_bind (by rw [hmod.1]; exact hk_fr j (by omega) hj_lt) ?_
              rw [hkj_eq]; simp only [hcmp_cond, ↓reduceIte]
              exact validHistory_write_bind (by rw [hmod.1]; omega) (hwf.2 _)
                (validHistory_pure w _ _)
            have hstep_st : (Memory.spec 0).clientState t
                (mergeRunStep (args, (i, (j, dst)))) = t₁ := by
              unfold mergeRunStep; dsimp only; simp only [hi_end, hj_end, ↓reduceIte]
              rw [clientState_bind_read, hvi_eq, clientState_bind_read, hki_eq,
                clientState_bind_read, hvj_eq, clientState_bind_read, hkj_eq]
              simp only [hcmp_cond, ↓reduceIte]
              rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
            have hstep_res : (Memory.spec 0).clientResult t
                (mergeRunStep (args, (i, (j, dst)))) = (i + 1, (j, dst + 1)) := by
              unfold mergeRunStep; dsimp only; simp only [hi_end, hj_end, ↓reduceIte]
              rw [clientResult_bind_read, hvi_eq, clientResult_bind_read, hki_eq,
                clientResult_bind_read, hvj_eq, clientResult_bind_read, hkj_eq]
              simp only [hcmp_cond, ↓reduceIte]
              rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
            have hmod1 : ModifiesRange (args.tmp + args.lo) (args.hi - args.lo) s t₁ :=
              hmod.trans (ModifiesRange.write (by omega) (by omega))
            have hslice1 : memSlice t₁.mem args.tmp args.lo (dst + 1) =
                memSlice t.mem args.tmp args.lo dst ++ [s.mem (args.arr + i)] := by
              rw [memSlice_concat t₁.mem args.tmp args.lo dst hdst_ge]
              have hpref : memSlice t₁.mem args.tmp args.lo dst =
                  memSlice t.mem args.tmp args.lo dst :=
                memSlice_eq_of_agree (fun x h1 h2 ↦ Function.update_of_ne (by omega) _ _)
              rw [hpref]; simp [t₁]
            have hperm1 : List.Perm (memSlice t₁.mem args.tmp args.lo (dst + 1) ++
                memSlice s.mem args.arr (i + 1) args.mid ++ memSlice s.mem args.arr j args.hi)
                (memSlice s.mem args.arr args.lo args.hi) := by
              rw [hslice1]
              rw [memSlice_cons s.mem args.arr i args.mid hi_lt] at hperm
              simpa only [List.append_assoc, List.singleton_append] using hperm
            have hst1 : ∀ p q, args.lo ≤ p → p < q → q < dst + 1 →
                signedLe (keyOf (t₁.mem (args.tmp + p))) (keyOf (t₁.mem (args.tmp + q))) := by
              intro p q hp hpq hq
              have hp_lt : p < dst := by omega
              simp only [t₁, Function.update_of_ne (by omega : args.tmp + p ≠ args.tmp + dst)]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq_lt | rfl
              · simp only [Function.update_of_ne (by omega : args.tmp + q ≠ args.tmp + dst)]
                exact hst p q hp hpq hq_lt
              · simp only [Function.update_self]
                exact hleL p hp hp_lt i le_rfl hi_lt
            have hleL1 : ∀ p, args.lo ≤ p → p < dst + 1 → ∀ q, i + 1 ≤ q → q < args.mid →
                signedLe (keyOf (t₁.mem (args.tmp + p))) (keyOf (s.mem (args.arr + q))) := by
              intro p hp hp_lt q hq1 hq2
              rcases Nat.lt_succ_iff_lt_or_eq.mp hp_lt with hp_lt' | rfl
              · simp only [t₁, Function.update_of_ne (by omega : args.tmp + p ≠ args.tmp + dst)]
                exact hleL p hp hp_lt' q (by omega) hq2
              · simp only [t₁, Function.update_self]
                exact hsortL i q hli (by omega) hq2
            have hleR1 : ∀ p, args.lo ≤ p → p < dst + 1 → ∀ q, j ≤ q → q < args.hi →
                signedLe (keyOf (t₁.mem (args.tmp + p))) (keyOf (s.mem (args.arr + q))) := by
              intro p hp hp_lt q hq1 hq2
              rcases Nat.lt_succ_iff_lt_or_eq.mp hp_lt with hp_lt' | rfl
              · simp only [t₁, Function.update_of_ne (by omega : args.tmp + p ≠ args.tmp + dst)]
                exact hleR p hp hp_lt' q hq1 hq2
              · simp only [t₁, Function.update_self]
                rcases eq_or_lt_of_le hq1 with rfl | hgt
                · exact hcmp
                · exact signedLe_trans hcmp (hsortR j q hmj hgt hq2)
            obtain ⟨hv2, hm2, hp2, hs2, hc2⟩ :=
              ih (i + 1) j (dst + 1) t₁ (by omega) (by omega) hmj hjh (by omega) (by omega) hmod1
                hperm1 hst1 hleL1 hleR1
            refine ⟨(validHistory_bind w _ _ t).mpr
                ⟨hstep_val, by
                  rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
              by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
              by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hp2,
              by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hs2, ?_⟩
            rw [show iterate mergeRunStep args (k + 1) (i, (j, dst)) =
                (mergeRunStep (args, (i, (j, dst)))).bind (iterate mergeRunStep args k) from rfl,
              memoryCost_bind, hstep_res, hstep_st]
            have hcw : memoryCost (mergeRunStep (args, (i, (j, dst)))) t = 5 := by
              unfold mergeRunStep; dsimp only; simp only [hi_end, hj_end, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hvi_eq,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hki_eq,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hvj_eq,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hkj_eq]
              simp only [hcmp_cond, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
            omega
          · -- Take `arr[j]` since `¬ signedLe (keyOf arr[i]) (keyOf arr[j])`.
            have hcmp_rev : signedLe (keyOf (s.mem (args.arr + j)))
                (keyOf (s.mem (args.arr + i))) := signedLe_of_not_signedLe hcmp
            have hcmp_not : ¬ ((keyOf (s.mem (args.arr + i)) % 2 = 1 ∧
                  (keyOf (s.mem (args.arr + j)) % 2 = 0 ∨
                    keyOf (s.mem (args.arr + j)) ≤ keyOf (s.mem (args.arr + i)))) ∨
                (keyOf (s.mem (args.arr + i)) % 2 = 0 ∧ keyOf (s.mem (args.arr + j)) % 2 = 0 ∧
                  keyOf (s.mem (args.arr + i)) ≤ keyOf (s.mem (args.arr + j)))) := hcmp
            let t₁ : Memory.State :=
              ⟨Function.update t.mem (args.tmp + dst) (s.mem (args.arr + j)), t.frontier⟩
            have hstep_val : (Memory.spec w).ValidHistory t
                ((Memory.spec w).clientHistory t (mergeRunStep (args, (i, (j, dst))))) := by
              unfold mergeRunStep; dsimp only; simp only [hi_end, hj_end, ↓reduceIte]
              refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
              rw [hvi_eq]
              refine validHistory_read_bind (by rw [hmod.1]; exact hk_fr i hli (by omega)) ?_
              rw [hki_eq]
              refine validHistory_read_bind (by rw [hmod.1]; omega) ?_
              rw [hvj_eq]
              refine validHistory_read_bind (by rw [hmod.1]; exact hk_fr j (by omega) hj_lt) ?_
              rw [hkj_eq]; simp only [hcmp_not, ↓reduceIte]
              exact validHistory_write_bind (by rw [hmod.1]; omega) (hwf.2 _)
                (validHistory_pure w _ _)
            have hstep_st : (Memory.spec 0).clientState t
                (mergeRunStep (args, (i, (j, dst)))) = t₁ := by
              unfold mergeRunStep; dsimp only; simp only [hi_end, hj_end, ↓reduceIte]
              rw [clientState_bind_read, hvi_eq, clientState_bind_read, hki_eq,
                clientState_bind_read, hvj_eq, clientState_bind_read, hkj_eq]
              simp only [hcmp_not, ↓reduceIte]
              rw [clientState_bind_write, StateTransitionSpec.clientState_pure]
            have hstep_res : (Memory.spec 0).clientResult t
                (mergeRunStep (args, (i, (j, dst)))) = (i, (j + 1, dst + 1)) := by
              unfold mergeRunStep; dsimp only; simp only [hi_end, hj_end, ↓reduceIte]
              rw [clientResult_bind_read, hvi_eq, clientResult_bind_read, hki_eq,
                clientResult_bind_read, hvj_eq, clientResult_bind_read, hkj_eq]
              simp only [hcmp_not, ↓reduceIte]
              rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure]
            have hmod1 : ModifiesRange (args.tmp + args.lo) (args.hi - args.lo) s t₁ :=
              hmod.trans (ModifiesRange.write (by omega) (by omega))
            have hslice1 : memSlice t₁.mem args.tmp args.lo (dst + 1) =
                memSlice t.mem args.tmp args.lo dst ++ [s.mem (args.arr + j)] := by
              rw [memSlice_concat t₁.mem args.tmp args.lo dst hdst_ge]
              have hpref : memSlice t₁.mem args.tmp args.lo dst =
                  memSlice t.mem args.tmp args.lo dst :=
                memSlice_eq_of_agree (fun x h1 h2 ↦ Function.update_of_ne (by omega) _ _)
              rw [hpref]; simp [t₁]
            have hperm1 : List.Perm (memSlice t₁.mem args.tmp args.lo (dst + 1) ++
                memSlice s.mem args.arr i args.mid ++ memSlice s.mem args.arr (j + 1) args.hi)
                (memSlice s.mem args.arr args.lo args.hi) := by
              rw [hslice1]
              rw [memSlice_cons s.mem args.arr j args.hi hj_lt] at hperm
              have hswap : List.Perm
                  ((memSlice t.mem args.tmp args.lo dst ++ [s.mem (args.arr + j)]) ++
                    memSlice s.mem args.arr i args.mid ++
                    memSlice s.mem args.arr (j + 1) args.hi)
                  (memSlice t.mem args.tmp args.lo dst ++ memSlice s.mem args.arr i args.mid ++
                    (s.mem (args.arr + j) :: memSlice s.mem args.arr (j + 1) args.hi)) := by
                simp only [List.append_assoc, List.singleton_append]
                refine List.Perm.append_left _ ?_
                have hmid := List.perm_middle (a := s.mem (args.arr + j))
                  (l₁ := memSlice s.mem args.arr i args.mid)
                  (l₂ := memSlice s.mem args.arr (j + 1) args.hi)
                exact hmid.symm
              exact hswap.trans hperm
            have hst1 : ∀ p q, args.lo ≤ p → p < q → q < dst + 1 →
                signedLe (keyOf (t₁.mem (args.tmp + p))) (keyOf (t₁.mem (args.tmp + q))) := by
              intro p q hp hpq hq
              have hp_lt : p < dst := by omega
              simp only [t₁, Function.update_of_ne (by omega : args.tmp + p ≠ args.tmp + dst)]
              rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq_lt | rfl
              · simp only [Function.update_of_ne (by omega : args.tmp + q ≠ args.tmp + dst)]
                exact hst p q hp hpq hq_lt
              · simp only [Function.update_self]
                exact hleR p hp hp_lt j le_rfl hj_lt
            have hleL1 : ∀ p, args.lo ≤ p → p < dst + 1 → ∀ q, i ≤ q → q < args.mid →
                signedLe (keyOf (t₁.mem (args.tmp + p))) (keyOf (s.mem (args.arr + q))) := by
              intro p hp hp_lt q hq1 hq2
              rcases Nat.lt_succ_iff_lt_or_eq.mp hp_lt with hp_lt' | rfl
              · simp only [t₁, Function.update_of_ne (by omega : args.tmp + p ≠ args.tmp + dst)]
                exact hleL p hp hp_lt' q hq1 hq2
              · simp only [t₁, Function.update_self]
                rcases eq_or_lt_of_le hq1 with rfl | hgt
                · exact hcmp_rev
                · exact signedLe_trans hcmp_rev (hsortL i q hli hgt hq2)
            have hleR1 : ∀ p, args.lo ≤ p → p < dst + 1 → ∀ q, j + 1 ≤ q → q < args.hi →
                signedLe (keyOf (t₁.mem (args.tmp + p))) (keyOf (s.mem (args.arr + q))) := by
              intro p hp hp_lt q hq1 hq2
              rcases Nat.lt_succ_iff_lt_or_eq.mp hp_lt with hp_lt' | rfl
              · simp only [t₁, Function.update_of_ne (by omega : args.tmp + p ≠ args.tmp + dst)]
                exact hleR p hp hp_lt' q (by omega) hq2
              · simp only [t₁, Function.update_self]
                exact hsortR j q hmj (by omega) hq2
            obtain ⟨hv2, hm2, hp2, hs2, hc2⟩ :=
              ih i (j + 1) (dst + 1) t₁ hli him (by omega) (by omega) (by omega) (by omega) hmod1
                hperm1 hst1 hleL1 hleR1
            refine ⟨(validHistory_bind w _ _ t).mpr
                ⟨hstep_val, by
                  rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv2⟩,
              by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hm2,
              by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hp2,
              by rw [clientState_iterate_succ, hstep_res, hstep_st]; exact hs2, ?_⟩
            rw [show iterate mergeRunStep args (k + 1) (i, (j, dst)) =
                (mergeRunStep (args, (i, (j, dst)))).bind (iterate mergeRunStep args k) from rfl,
              memoryCost_bind, hstep_res, hstep_st]
            have hcw : memoryCost (mergeRunStep (args, (i, (j, dst)))) t = 5 := by
              unfold mergeRunStep; dsimp only; simp only [hi_end, hj_end, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hvi_eq,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hki_eq,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hvj_eq,
                memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hkj_eq]
              simp only [hcmp_not, ↓reduceIte]
              rw [memoryCost_bind', memoryCost_write, memoryCost_pure]
            omega
  have hinit_perm : List.Perm (memSlice s.mem args.tmp args.lo args.lo ++
      memSlice s.mem args.arr args.lo args.mid ++ memSlice s.mem args.arr args.mid args.hi)
      (memSlice s.mem args.arr args.lo args.hi) := by
    rw [memSlice_empty, List.nil_append, ← memSlice_append s.mem args.arr args.lo args.mid args.hi
      hlo_mid hmid_hi]
  obtain ⟨hv_all, hmod_all, hperm_all, hst_all, hcost_all⟩ :=
    hloop (args.hi - args.lo) args.lo args.mid args.lo s le_rfl hlo_mid le_rfl hmid_hi
      (by omega) (by omega) (ModifiesRange.refl _ _ _) hinit_perm
      (fun _ _ h1 h2 h3 ↦ by omega) (fun _ h1 h2 _ _ _ ↦ by omega) (fun _ h1 h2 _ _ _ ↦ by omega)
  unfold mergeRunProg
  refine ⟨validHistory_bind_step hv_all (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind]; exact hmod_all,
    by rw [StateTransitionSpec.clientState_bind]; exact hperm_all,
    by rw [StateTransitionSpec.clientState_bind]; exact hst_all,
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact hcost_all⟩

private theorem mergeRunProg_cost_ge (args : MergeRunArgs) (s : Memory.State) :
    args.hi - args.lo ≤ memoryCost (mergeRunProg args) s := by
  have hstep : ∀ st t, 1 ≤ memoryCost (mergeRunStep (args, st)) t := by
    intro st t
    unfold mergeRunStep; dsimp only
    split_ifs
    · rw [memoryCost_bind', memoryCost_read]; omega
    · rw [memoryCost_bind', memoryCost_read]; omega
    · rw [memoryCost_bind', memoryCost_read]; omega
  have hiter : ∀ k st t, k ≤ memoryCost (iterate mergeRunStep args k st) t := by
    intro k
    induction k with
    | zero => intro _ _; exact Nat.zero_le _
    | succ k ih =>
      intro st t
      rw [show iterate mergeRunStep args (k + 1) st =
        (mergeRunStep (args, st)).bind (iterate mergeRunStep args k) from rfl, memoryCost_bind]
      have h1 := hstep st t
      have h2 := ih ((Memory.spec 0).clientResult t (mergeRunStep (args, st)))
        ((Memory.spec 0).clientState t (mergeRunStep (args, st)))
      omega
  unfold mergeRunProg
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  exact hiter (args.hi - args.lo) (args.lo, args.mid, args.lo) s

theorem mergeRunProg_realizesBounded :
    RealizesBounded .exact mergeRunProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 2 ∧
        Fits w (args.arr + args.hi) ∧
        Fits w (args.tmp + args.hi) ∧
        MergeRunValid args s)
      (fun _ _ ↦ 0) := by
  have hraw : RealizesBounded .exact mergeRunProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 2 ∧
        Fits w (args.arr + args.hi) ∧
        Fits w (args.tmp + args.hi) ∧
        MergeRunValid args s)
      (fun args _ ↦ args.hi - args.lo) := by
    unfold mergeRunProg
    realize
    · exact h.2.2.2.1.trans h.2.2.2.2.1
    · obtain ⟨h2, harrF, htmpF, hmv⟩ := h
      obtain ⟨hlo_mid, hmid_hi, harr_fr, htmp_fr, hat, hk_fr, hk_dt⟩ := hmv
      refine iterationSafe_of_stepInv _ _ w _
        (fun k st t ↦ d.lo ≤ st.1 ∧ st.1 ≤ d.mid ∧ d.mid ≤ st.2.1 ∧ st.2.1 ≤ d.hi ∧
          st.2.2 = st.1 + st.2.1 - d.mid ∧ st.2.2 + k = d.hi ∧
          ModifiesRange (d.tmp + d.lo) (d.hi - d.lo) s t)
        (fun k st t ⟨hli, him, hmj, hjh, hdst, hdk, hmod⟩ ↦ ?_)
        ⟨le_rfl, hlo_mid, le_rfl, hmid_hi, by dsimp only; omega, by dsimp only; omega,
          ModifiesRange.refl _ _ _⟩
      dsimp only [mergeRunStep]
      have hvi_eq : ∀ x, d.lo ≤ x → x < d.hi → t.mem (d.arr + x) = s.mem (d.arr + x) :=
        fun x h1 h2 ↦ hmod.2 _ (by omega)
      refine ⟨?_, ?_⟩
      · by_cases hi_end : st.1 = d.mid
        · simp only [hi_end, ↓reduceIte]
          exact ⟨harrF.of_le (by omega), htmpF.of_le (by omega), harrF.of_le (by omega),
            htmpF.of_le (by omega)⟩
        · by_cases hj_end : st.2.1 = d.hi
          · simp only [hi_end, hj_end, ↓reduceIte]
            exact ⟨harrF.of_le (by omega), htmpF.of_le (by omega), harrF.of_le (by omega),
              htmpF.of_le (by omega)⟩
          · simp only [hi_end, hj_end, ↓reduceIte]
            have hki_fit : Fits w (d.keys + t.mem (d.arr + st.1)) := by
              rw [hvi_eq st.1 hli (by omega)]
              exact hmem.1.of_le (le_of_lt (hk_fr st.1 hli (by omega)))
            have hkj_fit : Fits w (d.keys + t.mem (d.arr + st.2.1)) := by
              rw [hvi_eq st.2.1 (by omega) (by omega)]
              exact hmem.1.of_le (le_of_lt (hk_fr st.2.1 (by omega) (by omega)))
            refine ⟨harrF.of_le (by omega), hki_fit, harrF.of_le (by omega), hkj_fit,
              ⟨⟨by omega, h2⟩, ?_⟩⟩
            split_ifs <;>
              repeat (first | constructor | exact h2 | exact h2.of_le (by omega) |
                exact harrF.of_le (by omega) | exact htmpF.of_le (by omega) | omega)
      · by_cases hi_end : st.1 = d.mid
        · simp only [hi_end, ↓reduceIte]
          rw [clientResult_bind_read, clientResult_bind_write,
            StateTransitionSpec.clientResult_pure, clientState_bind_read, clientState_bind_write,
            StateTransitionSpec.clientState_pure]
          dsimp only
          exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
            hmod.trans (ModifiesRange.write (by omega) (by omega))⟩
        · by_cases hj_end : st.2.1 = d.hi
          · simp only [hi_end, hj_end, ↓reduceIte]
            rw [clientResult_bind_read, clientResult_bind_write,
              StateTransitionSpec.clientResult_pure, clientState_bind_read, clientState_bind_write,
              StateTransitionSpec.clientState_pure]
            dsimp only
            exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
              hmod.trans (ModifiesRange.write (by omega) (by omega))⟩
          · simp only [hi_end, hj_end, ↓reduceIte]
            rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
              clientResult_bind_read, clientState_bind_read, clientState_bind_read,
              clientState_bind_read, clientState_bind_read]
            split_ifs <;>
              rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure,
                clientState_bind_write, StateTransitionSpec.clientState_pure] <;>
              dsimp only <;>
              exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
                hmod.trans (ModifiesRange.write (by omega) (by omega))⟩
    · dsimp only; simp only [iterationWork_zero, le_refl]
  exact Realizes.With.mono_mul hraw (fun hT h ↦ h.mono hT) 1 fun args s ↦ by
    have := mergeRunProg_cost_ge args s
    omega

/-- Arguments `(keys, arr, tmp, n)` for bottom-up iterative merge sort of `arr[0..n)` by
`signedLe` on `keys[·]`. -/
structure MergeSortArgs where
  /-- Key array base address. -/
  keys : ℕ
  /-- In/out index array base address (length `n`). -/
  arr : ℕ
  /-- Scratch index array base address (length `n`). -/
  tmp : ℕ
  /-- Length `n`. -/
  n : ℕ

/-- Word-encoding equivalence for `MergeSortArgs`. -/
@[expose] def MergeSortArgs.equiv : MergeSortArgs ≃ ((ℕ × ℕ) × ℕ) × ℕ where
  toFun a := (((a.keys, a.arr), a.tmp), a.n)
  invFun := fun (((k, a), t), n) ↦ ⟨k, a, t, n⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : WordEncoding MergeSortArgs := .ofEquiv MergeSortArgs.equiv

private def mergeBlockStep (env : (MergeSortArgs × ℕ) × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  let args := env.1.1
  let width := env.1.2
  let lo := env.2
  let mid := if lo + width ≤ args.n then lo + width else args.n
  let hi := if lo + 2 * width ≤ args.n then lo + 2 * width else args.n
  mergeRunProg ⟨args.keys, args.arr, args.tmp, lo, mid, hi⟩
  pure hi

private def mergePassStep (env : MergeSortArgs × ℕ) : Memory.Prog ℕ := do
  let _ ← Memory.read 0
  let args := env.1
  let width := env.2
  let _ ← boundedWhile (fun (e : MergeSortArgs × ℕ) (lo : ℕ) ↦ lo < e.1.n)
    mergeBlockStep (args, width) args.n 0
  copyRangeProg ⟨args.tmp, args.arr, args.n⟩
  pure (2 * width)

/-- Bottom-up merge sort of `args.arr[0..args.n)` in `signedLe` order on `args.keys[·]`. -/
def mergeSortProg (args : MergeSortArgs) : Memory.Prog Unit := do
  let _ ← boundedWhile (fun (a : MergeSortArgs) (w : ℕ) ↦ w < a.n) mergePassStep args args.n 1
  pure ()

/-- Entry preconditions for `mergeSortProg`. -/
@[expose] def MergeSortValid (args : MergeSortArgs) (s : Memory.State) : Prop :=
  0 < s.frontier ∧
  args.arr + args.n ≤ s.frontier ∧
  args.tmp + args.n ≤ s.frontier ∧
  (args.arr + args.n ≤ args.tmp ∨ args.tmp + args.n ≤ args.arr) ∧
  (∀ i < args.n, args.keys + s.mem (args.arr + i) < s.frontier) ∧
  (∀ i < args.n,
    args.keys + s.mem (args.arr + i) < args.arr ∨
    args.arr + args.n ≤ args.keys + s.mem (args.arr + i)) ∧
  (∀ i < args.n,
    args.keys + s.mem (args.arr + i) < args.tmp ∨
    args.tmp + args.n ≤ args.keys + s.mem (args.arr + i))

private theorem list_perm_mem_iff {xs ys : List ℕ} (h : List.Perm xs ys) {v : ℕ} :
    v ∈ xs ↔ v ∈ ys :=
  h.mem_iff

theorem memSlice_mem {mem : ℕ → ℕ} {base lo hi i : ℕ} (h1 : lo ≤ i) (h2 : i < hi) :
    mem (base + i) ∈ memSlice mem base lo hi := by
  have hsub : i - lo < hi - lo := by omega
  have hget := memSlice_getElem mem base lo hi (i - lo) hsub
  have hadd : lo + (i - lo) = i := by omega
  rw [hadd] at hget
  rw [← hget]
  exact List.getElem_mem _

theorem exists_of_mem_memSlice {mem : ℕ → ℕ} {base lo hi v : ℕ}
    (hv : v ∈ memSlice mem base lo hi) : ∃ i, lo ≤ i ∧ i < hi ∧ mem (base + i) = v := by
  obtain ⟨⟨k, hk⟩, hget⟩ := List.mem_iff_get.mp hv
  rw [memSlice_length] at hk
  have h := memSlice_getElem mem base lo hi k hk
  refine ⟨lo + k, by omega, by omega, ?_⟩
  rw [← h]
  exact hget

/-- Specification of one bottom-up merge pass at run width `width ≥ 1`. -/
private theorem mergePassStep_spec {w : ℕ} (args : MergeSortArgs) {s t : Memory.State}
    (hv : MergeSortValid args s) (hwf_t : Memory.WellFormed w t)
    (hmod : ModifiesTwoRanges args.arr args.n args.tmp args.n s t)
    (hperm : List.Perm (memSlice t.mem args.arr 0 args.n) (memSlice s.mem args.arr 0 args.n))
    {width : ℕ} (hw_pos : 1 ≤ width)
    (hruns : ∀ b p q, b * width ≤ p → p < q → q < min ((b + 1) * width) args.n →
      signedLe (s.mem (args.keys + t.mem (args.arr + p)))
        (s.mem (args.keys + t.mem (args.arr + q)))) :
    let t' := (Memory.spec 0).clientState t (mergePassStep (args, width))
    (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (mergePassStep (args, width))) ∧
    (Memory.spec 0).clientResult t (mergePassStep (args, width)) = 2 * width ∧
    ModifiesTwoRanges args.arr args.n args.tmp args.n s t' ∧
    Memory.WellFormed w t' ∧
    List.Perm (memSlice t'.mem args.arr 0 args.n) (memSlice s.mem args.arr 0 args.n) ∧
    (∀ b p q, b * (2 * width) ≤ p → p < q → q < min ((b + 1) * (2 * width)) args.n →
      signedLe (s.mem (args.keys + t'.mem (args.arr + p)))
        (s.mem (args.keys + t'.mem (args.arr + q)))) ∧
    memoryCost (mergePassStep (args, width)) t ≤ 8 * args.n + 1 := by
  obtain ⟨hfr0, harr_fr, htmp_fr, hat, hk_fr, hk_da, hk_dt⟩ := hv
  have hmem_in_orig : ∀ i < args.n, ∃ j < args.n, t.mem (args.arr + i) = s.mem (args.arr + j) := by
    intro i hi
    have hmem_t : t.mem (args.arr + i) ∈ memSlice t.mem args.arr 0 args.n :=
      memSlice_mem (Nat.zero_le _) hi
    have hmem_s : t.mem (args.arr + i) ∈ memSlice s.mem args.arr 0 args.n :=
      hperm.subset hmem_t
    obtain ⟨j, _, hj, hjeq⟩ := exists_of_mem_memSlice hmem_s
    exact ⟨j, hj, hjeq.symm⟩
  -- Inner loop over blocks `lo = b * (2 * width)`.
  have hblocks : ∀ fuel b t₁,
      b * (2 * width) ≤ args.n → args.n - b * (2 * width) ≤ fuel →
      ModifiesRange args.tmp args.n t t₁ →
      Memory.WellFormed w t₁ →
      List.Perm (memSlice t₁.mem args.tmp 0 (b * (2 * width)))
        (memSlice t.mem args.arr 0 (b * (2 * width))) →
      (∀ b' p q, b' < b → b' * (2 * width) ≤ p → p < q →
        q < min ((b' + 1) * (2 * width)) args.n →
        signedLe (s.mem (args.keys + t₁.mem (args.tmp + p)))
          (s.mem (args.keys + t₁.mem (args.tmp + q)))) →
      let t₂ := (Memory.spec 0).clientState t₁
        (boundedWhile (fun (e : MergeSortArgs × ℕ) (x : ℕ) ↦ x < e.1.n)
          mergeBlockStep (args, width) fuel (b * (2 * width)))
      (Memory.spec w).ValidHistory t₁
        ((Memory.spec w).clientHistory t₁
          (boundedWhile (fun (e : MergeSortArgs × ℕ) (x : ℕ) ↦ x < e.1.n)
            mergeBlockStep (args, width) fuel (b * (2 * width)))) ∧
      ModifiesRange args.tmp args.n t t₂ ∧
      Memory.WellFormed w t₂ ∧
      List.Perm (memSlice t₂.mem args.tmp 0 args.n) (memSlice t.mem args.arr 0 args.n) ∧
      (∀ b' p q, b' * (2 * width) ≤ p → p < q → q < min ((b' + 1) * (2 * width)) args.n →
        signedLe (s.mem (args.keys + t₂.mem (args.tmp + p)))
          (s.mem (args.keys + t₂.mem (args.tmp + q)))) ∧
      memoryCost (boundedWhile (fun (e : MergeSortArgs × ℕ) (x : ℕ) ↦ x < e.1.n)
        mergeBlockStep (args, width) fuel (b * (2 * width))) t₁ ≤
        6 * (args.n - b * (2 * width)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro b t₁ hlo hrem hmod1 hwf1 hperm1 hst1
      have hlo_eq : b * (2 * width) = args.n := by omega
      refine ⟨validHistory_pure w t₁ _, hmod1, hwf1, by rw [← hlo_eq]; exact hperm1, ?_,
        by simp [boundedWhile]⟩
      intro b' p q hp hpq hq
      have hb' : b' < b := by
        by_contra hge
        have : b * (2 * width) ≤ b' * (2 * width) := Nat.mul_le_mul_right _ (not_lt.mp hge)
        omega
      exact hst1 b' p q hb' hp hpq hq
    | succ fuel ih =>
      intro b t₁ hlo hrem hmod1 hwf1 hperm1 hst1
      let lo := b * (2 * width)
      by_cases hcond : lo < args.n
      · let mid := if lo + width ≤ args.n then lo + width else args.n
        let hi := if lo + 2 * width ≤ args.n then lo + 2 * width else args.n
        have hlo_mid : lo ≤ mid := by dsimp only [mid]; split_ifs <;> omega
        have hmid_hi : mid ≤ hi := by dsimp only [mid, hi]; split_ifs <;> omega
        have hhi_le : hi ≤ args.n := by dsimp only [hi]; split_ifs <;> omega
        have hlo_lt_hi : lo < hi := by dsimp only [hi]; split_ifs <;> omega
        have hmod_s : ModifiesTwoRanges args.arr args.n args.tmp args.n s t₁ :=
          hmod.trans hmod1.toTwoRight
        have harr_t1 : ∀ x < args.n, t₁.mem (args.arr + x) = t.mem (args.arr + x) :=
          fun x hx ↦ hmod1.2 _ (by omega)
        have hkey_t1 : ∀ x < args.n,
            t₁.mem (args.keys + t₁.mem (args.arr + x)) =
              s.mem (args.keys + t.mem (args.arr + x)) := by
          intro x hx
          rw [harr_t1 x hx]
          obtain ⟨j, hj, hjeq⟩ := hmem_in_orig x hx
          rw [hjeq]
          exact hmod_s.2 _ (hk_da j hj) (hk_dt j hj)
        have hmv : MergeRunValid ⟨args.keys, args.arr, args.tmp, lo, mid, hi⟩ t₁ := by
          refine ⟨hlo_mid, hmid_hi, by dsimp only; rw [hmod_s.1]; omega,
            by dsimp only; rw [hmod_s.1]; omega,
            by dsimp only; rcases hat with h | h <;> [left; right] <;> omega, ?_, ?_⟩
          · intro x hx1 hx2
            dsimp only at hx1 hx2 ⊢
            rw [harr_t1 x (by omega), hmod_s.1]
            obtain ⟨j, hj, hjeq⟩ := hmem_in_orig x (by omega)
            rw [hjeq]; exact hk_fr j hj
          · intro x hx1 hx2
            dsimp only at hx1 hx2 ⊢
            rw [harr_t1 x (by omega)]
            obtain ⟨j, hj, hjeq⟩ := hmem_in_orig x (by omega)
            rw [hjeq]
            rcases hk_dt j hj with h | h <;> [left; right] <;> omega
        have hsortL : ∀ p q, lo ≤ p → p < q → q < mid →
            signedLe (t₁.mem (args.keys + t₁.mem (args.arr + p)))
              (t₁.mem (args.keys + t₁.mem (args.arr + q))) := by
          intro p q hp hpq hq
          rw [hkey_t1 p (by omega), hkey_t1 q (by omega)]
          have hlo_eq : lo = (2 * b) * width := by dsimp only [lo]; ring
          have hmid_le : mid ≤ min ((2 * b + 1) * width) args.n := by
            dsimp only [mid]
            have : (2 * b + 1) * width = lo + width := by dsimp only [lo]; ring
            rw [this]; split_ifs <;> omega
          exact hruns (2 * b) p q (by omega) hpq (by omega)
        have hsortR : ∀ p q, mid ≤ p → p < q → q < hi →
            signedLe (t₁.mem (args.keys + t₁.mem (args.arr + p)))
              (t₁.mem (args.keys + t₁.mem (args.arr + q))) := by
          intro p q hp hpq hq
          rw [hkey_t1 p (by omega), hkey_t1 q (by omega)]
          have hmid_ge : (2 * b + 1) * width ≤ p := by
            have : (2 * b + 1) * width = lo + width := by dsimp only [lo]; ring
            dsimp only [mid] at hp; split_ifs at hp <;> omega
          have hhi_le' : hi ≤ min ((2 * b + 2) * width) args.n := by
            have : (2 * b + 2) * width = lo + 2 * width := by dsimp only [lo]; ring
            dsimp only [hi]; rw [this]; split_ifs <;> omega
          have hq_min : q < min ((2 * b + 1 + 1) * width) args.n := by
            have : (2 * b + 1 + 1) * width = (2 * b + 2) * width := by ring
            rw [this]; omega
          exact hruns (2 * b + 1) p q hmid_ge hpq hq_min
        obtain ⟨hv_mr, hmod_mr, hperm_mr, hst_mr, hcost_mr⟩ :=
          mergeRunProg_spec (w := w) ⟨args.keys, args.arr, args.tmp, lo, mid, hi⟩ hmv hwf1
            hsortL hsortR
        dsimp only at hmod_mr hperm_mr hst_mr hcost_mr
        let t₂ := (Memory.spec 0).clientState t₁
          (mergeRunProg ⟨args.keys, args.arr, args.tmp, lo, mid, hi⟩)
        have hwf2 : Memory.WellFormed w t₂ := wellFormed_clientState _ hwf1 hv_mr
        have hmod_t2 : ModifiesRange args.tmp args.n t t₂ := by
          refine hmod1.trans ⟨hmod_mr.1, fun a ha ↦ hmod_mr.2 a (by omega)⟩
        have hstep_val : (Memory.spec w).ValidHistory t₁
            ((Memory.spec w).clientHistory t₁ (mergeBlockStep ((args, width), lo))) := by
          unfold mergeBlockStep; dsimp only
          refine validHistory_read_bind (by rw [hmod_s.1]; exact hfr0) ?_
          exact validHistory_bind_step hv_mr (validHistory_pure w _ _)
        have hstep_st :
            (Memory.spec 0).clientState t₁ (mergeBlockStep ((args, width), lo)) = t₂ := by
          unfold mergeBlockStep
          rw [clientState_bind_read, StateTransitionSpec.clientState_bind,
            StateTransitionSpec.clientState_pure]
        have hstep_res :
            (Memory.spec 0).clientResult t₁ (mergeBlockStep ((args, width), lo)) = hi := by
          unfold mergeBlockStep
          rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind,
            StateTransitionSpec.clientResult_pure]
        have hstep_cost : memoryCost (mergeBlockStep ((args, width), lo)) t₁ ≤ 6 * (hi - lo) := by
          unfold mergeBlockStep; dsimp only
          rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
            memoryCost_pure]
          change 1 + (memoryCost (mergeRunProg ⟨args.keys, args.arr, args.tmp, lo, mid, hi⟩) t₁ + 0)
            ≤ 6 * (hi - lo)
          omega
        have hslice_lo : memSlice t₂.mem args.tmp 0 lo = memSlice t₁.mem args.tmp 0 lo :=
          memSlice_eq_of_agree (fun x h1 h2 ↦ hmod_mr.2 _ (by omega))
        have hslice_arr : memSlice t₁.mem args.arr lo hi = memSlice t.mem args.arr lo hi :=
          memSlice_eq_of_agree (fun x h1 h2 ↦ harr_t1 x (by omega))
        have hperm_t2 : List.Perm (memSlice t₂.mem args.tmp 0 hi)
            (memSlice t.mem args.arr 0 hi) := by
          rw [memSlice_append t₂.mem args.tmp 0 lo hi (Nat.zero_le _) (by omega),
            memSlice_append t.mem args.arr 0 lo hi (Nat.zero_le _) (by omega),
            hslice_lo, ← hslice_arr]
          exact hperm1.append hperm_mr
        have hst_t2 : ∀ b' p q, b' < b + 1 → b' * (2 * width) ≤ p → p < q →
            q < min ((b' + 1) * (2 * width)) args.n →
            signedLe (s.mem (args.keys + t₂.mem (args.tmp + p)))
              (s.mem (args.keys + t₂.mem (args.tmp + q))) := by
          intro b' p q hb' hp hpq hq
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt | hb_eq
          · have hq_lo : q < lo := by
              have : (b' + 1) * (2 * width) ≤ b * (2 * width) := Nat.mul_le_mul_right _ hlt
              omega
            rw [hmod_mr.2 _ (by omega), hmod_mr.2 _ (by omega)]
            exact hst1 b' p q hlt hp hpq hq
          · subst hb_eq
            have hlo_b' : lo = b' * (2 * width) := rfl
            have hhi_eq : hi = min ((b' + 1) * (2 * width)) args.n := by
              have : (b' + 1) * (2 * width) = lo + 2 * width := by dsimp only [lo]; ring
              dsimp only [hi]; rw [this]; split_ifs <;> omega
            have hp_mem : t₂.mem (args.tmp + p) ∈ memSlice t.mem args.arr lo hi := by
              rw [← hslice_arr]
              exact hperm_mr.subset (memSlice_mem (by omega) (by omega))
            have hq_mem : t₂.mem (args.tmp + q) ∈ memSlice t.mem args.arr lo hi := by
              rw [← hslice_arr]
              exact hperm_mr.subset (memSlice_mem (by omega) (by omega))
            obtain ⟨xp, hxp1, hxp2, hxp_eq⟩ := exists_of_mem_memSlice hp_mem
            obtain ⟨xq, hxq1, hxq2, hxq_eq⟩ := exists_of_mem_memSlice hq_mem
            obtain ⟨jp, hjp, hjp_eq⟩ := hmem_in_orig xp (by omega)
            obtain ⟨jq, hjq, hjq_eq⟩ := hmem_in_orig xq (by omega)
            have hkp_eq : t₁.mem (args.keys + t₂.mem (args.tmp + p)) =
                s.mem (args.keys + t₂.mem (args.tmp + p)) := by
              rw [← hxp_eq, hjp_eq]; exact hmod_s.2 _ (hk_da jp hjp) (hk_dt jp hjp)
            have hkq_eq : t₁.mem (args.keys + t₂.mem (args.tmp + q)) =
                s.mem (args.keys + t₂.mem (args.tmp + q)) := by
              rw [← hxq_eq, hjq_eq]; exact hmod_s.2 _ (hk_da jq hjq) (hk_dt jq hjq)
            rw [← hkp_eq, ← hkq_eq]
            exact hst_mr p q (by omega) hpq (by omega)
        have hcond' : b * (2 * width) < args.n := hcond
        simp only [boundedWhile, hcond', ↓reduceIte]
        by_cases hhi_end : hi = args.n
        · -- Loop terminates at the next step because `¬ hi < args.n`.
          have hnot_hi : ¬ hi < args.n := by omega
          have hterm : boundedWhile (fun (e : MergeSortArgs × ℕ) (x : ℕ) ↦ x < e.1.n)
              mergeBlockStep (args, width) fuel hi = pure hi := by
            cases fuel <;> simp [boundedWhile, hnot_hi]
          refine ⟨(validHistory_bind w _ _ t₁).mpr
              ⟨hstep_val, by
                rw [clientResult_width, clientState_width, hstep_res, hstep_st, hterm]
                exact validHistory_pure w _ _⟩,
            by rw [StateTransitionSpec.clientState_bind, hstep_res, hstep_st, hterm]; exact hmod_t2,
            by rw [StateTransitionSpec.clientState_bind, hstep_res, hstep_st, hterm]; exact hwf2,
            by rw [StateTransitionSpec.clientState_bind, hstep_res, hstep_st, hterm,
              StateTransitionSpec.clientState_pure, ← hhi_end]; exact hperm_t2, ?_, ?_⟩
          · rw [StateTransitionSpec.clientState_bind, hstep_res, hstep_st, hterm,
              StateTransitionSpec.clientState_pure]
            intro b' p q hp hpq hq
            have hb' : b' < b + 1 := by
              by_contra hge
              have h1 : (b + 1) * (2 * width) ≤ b' * (2 * width) :=
                Nat.mul_le_mul_right _ (not_lt.mp hge)
              have h2 : args.n ≤ (b + 1) * (2 * width) := by
                have : (b + 1) * (2 * width) = lo + 2 * width := by dsimp only [lo]; ring
                dsimp only [hi] at hhi_end; split_ifs at hhi_end <;> omega
              omega
            exact hst_t2 b' p q hb' hp hpq hq
          · rw [memoryCost_bind', hstep_res, hstep_st, hterm, memoryCost_pure, Nat.add_zero]
            change memoryCost (mergeBlockStep ((args, width), lo)) t₁ ≤ 6 * (args.n - lo)
            omega
        · -- `hi = (b + 1) * (2 * width) < args.n`: apply IH to `b + 1`.
          have hhi_next : hi = (b + 1) * (2 * width) := by
            have : (b + 1) * (2 * width) = lo + 2 * width := by dsimp only [lo]; ring
            dsimp only [hi] at hhi_end ⊢; split_ifs at hhi_end ⊢ <;> omega
          obtain ⟨hv3, hm3, hwf3, hp3, hs3, hc3⟩ :=
            ih (b + 1) t₂ (by omega) (by omega) hmod_t2 hwf2
              (by rw [← hhi_next]; exact hperm_t2) hst_t2
          rw [← hhi_next] at hv3 hm3 hwf3 hp3 hs3 hc3
          refine ⟨(validHistory_bind w _ _ t₁).mpr
              ⟨hstep_val, by
                rw [clientResult_width, clientState_width, hstep_res, hstep_st]; exact hv3⟩,
            by rw [StateTransitionSpec.clientState_bind, hstep_res, hstep_st]; exact hm3,
            by rw [StateTransitionSpec.clientState_bind, hstep_res, hstep_st]; exact hwf3,
            by rw [StateTransitionSpec.clientState_bind, hstep_res, hstep_st]; exact hp3,
            by rw [StateTransitionSpec.clientState_bind, hstep_res, hstep_st]; exact hs3, ?_⟩
          rw [memoryCost_bind', hstep_res, hstep_st]
          change memoryCost (mergeBlockStep ((args, width), lo)) t₁ +
            memoryCost (boundedWhile (fun (e : MergeSortArgs × ℕ) (x : ℕ) ↦ x < e.1.n)
              mergeBlockStep (args, width) fuel hi) t₂ ≤ 6 * (args.n - lo)
          omega
      · have hlo_eq : b * (2 * width) = args.n := by omega
        have hnot_cond : ¬ b * (2 * width) < args.n := hcond
        simp only [boundedWhile, hnot_cond, ↓reduceIte]
        refine ⟨validHistory_pure w t₁ _, hmod1, hwf1, by rw [← hlo_eq]; exact hperm1, ?_,
          by simp [memoryCost_pure]⟩
        intro b' p q hp hpq hq
        have hb' : b' < b := by
          by_contra hge
          have : b * (2 * width) ≤ b' * (2 * width) := Nat.mul_le_mul_right _ (not_lt.mp hge)
          omega
        exact hst1 b' p q hb' hp hpq hq
  obtain ⟨hv_blk, hmod_blk, hwf_blk, hperm_blk, hst_blk, hcost_blk⟩ :=
    hblocks args.n 0 t (by simp) (by simp) (ModifiesRange.refl _ _ _) hwf_t
      (by simp [memSlice_empty])
      (fun _ _ _ h ↦ by omega)
  rw [Nat.zero_mul] at hv_blk hmod_blk hwf_blk hperm_blk hst_blk hcost_blk
  rw [Nat.sub_zero] at hcost_blk
  let t₁ := (Memory.spec 0).clientState t
    (boundedWhile (fun (e : MergeSortArgs × ℕ) (x : ℕ) ↦ x < e.1.n)
      mergeBlockStep (args, width) args.n 0)
  have hcp := copyRangeProg_spec (w := w) ⟨args.tmp, args.arr, args.n⟩ (s := t₁)
    (by dsimp only; rw [hmod_blk.1, hmod.1]; exact htmp_fr)
    (by dsimp only; rw [hmod_blk.1, hmod.1]; exact harr_fr) (Or.symm hat) hwf_blk
  obtain ⟨hv_cp, hmod_cp, hdst_cp, hcost_cp⟩ := hcp
  dsimp only at hmod_cp hdst_cp hcost_cp
  have hval : (Memory.spec w).ValidHistory t
      ((Memory.spec w).clientHistory t (mergePassStep (args, width))) := by
    unfold mergePassStep; dsimp only
    refine validHistory_read_bind (by rw [hmod.1]; exact hfr0) ?_
    refine validHistory_bind_step hv_blk ?_
    rw [clientState_width]
    exact validHistory_bind_step hv_cp (validHistory_pure w _ _)
  have hst : (Memory.spec 0).clientState t (mergePassStep (args, width)) =
      (Memory.spec 0).clientState t₁ (copyRangeProg ⟨args.tmp, args.arr, args.n⟩) := by
    unfold mergePassStep
    rw [clientState_bind_read, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  have hres : (Memory.spec 0).clientResult t (mergePassStep (args, width)) = 2 * width := by
    unfold mergePassStep
    rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  have hmod' : ModifiesTwoRanges args.arr args.n args.tmp args.n s
      ((Memory.spec 0).clientState t (mergePassStep (args, width))) := by
    rw [hst]
    exact (hmod.trans hmod_blk.toTwoRight).trans hmod_cp.toTwoLeft
  have hwf' : Memory.WellFormed w ((Memory.spec 0).clientState t (mergePassStep (args, width))) :=
    wellFormed_clientState _ hwf_t hval
  have hperm' : List.Perm
      (memSlice ((Memory.spec 0).clientState t (mergePassStep (args, width))).mem args.arr 0 args.n)
      (memSlice s.mem args.arr 0 args.n) := by
    rw [hst]
    have heq_slice :
        memSlice ((Memory.spec 0).clientState t₁ (copyRangeProg ⟨args.tmp, args.arr, args.n⟩)).mem
          args.arr 0 args.n = memSlice t₁.mem args.tmp 0 args.n := by
      apply List.ext_getElem (by simp [memSlice_length])
      intro k hk _
      rw [memSlice_length] at hk
      rw [memSlice_getElem _ _ _ _ _ hk, memSlice_getElem _ _ _ _ _ hk, Nat.zero_add]
      exact hdst_cp k (by omega)
    rw [heq_slice]
    exact hperm_blk.trans hperm
  have hruns' : ∀ b p q, b * (2 * width) ≤ p → p < q → q < min ((b + 1) * (2 * width)) args.n →
      signedLe
        (s.mem (args.keys +
          ((Memory.spec 0).clientState t (mergePassStep (args, width))).mem (args.arr + p)))
        (s.mem (args.keys +
          ((Memory.spec 0).clientState t (mergePassStep (args, width))).mem (args.arr + q))) := by
    intro b p q hp hpq hq
    rw [hst, hdst_cp p (by omega), hdst_cp q (by omega)]
    exact hst_blk b p q hp hpq hq
  have hcost : memoryCost (mergePassStep (args, width)) t ≤ 8 * args.n + 1 := by
    unfold mergePassStep; dsimp only
    rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_bind',
      memoryCost_bind', memoryCost_pure]
    change 1 + (memoryCost
      (boundedWhile (fun (e : MergeSortArgs × ℕ) (x : ℕ) ↦ x < e.1.n)
        mergeBlockStep (args, width) args.n 0) t +
      (memoryCost (copyRangeProg ⟨args.tmp, args.arr, args.n⟩) t₁ + 0)) ≤ 8 * args.n + 1
    omega
  exact ⟨hval, hres, hmod', hwf', hperm', hruns', hcost⟩

/-- Exact correctness, permutation, sortedness, framing, and `O(n log n)` cost of
`mergeSortProg`. -/
theorem mergeSortProg_spec {w : ℕ} (args : MergeSortArgs) {s : Memory.State}
    (hv : MergeSortValid args s) (hwf : Memory.WellFormed w s) :
    let s' := (Memory.spec 0).clientState s (mergeSortProg args)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (mergeSortProg args)) ∧
    ModifiesTwoRanges args.arr args.n args.tmp args.n s s' ∧
    List.Perm (memSlice s'.mem args.arr 0 args.n) (memSlice s.mem args.arr 0 args.n) ∧
    (∀ p q, p < q → q < args.n →
      signedLe (s.mem (args.keys + s'.mem (args.arr + p)))
        (s.mem (args.keys + s'.mem (args.arr + q)))) ∧
    memoryCost (mergeSortProg args) s ≤ (Nat.log 2 (args.n + 1) + 1) * (8 * args.n + 1) := by
  have houter : ∀ fuel width t, 1 ≤ width → args.n ≤ width + fuel →
      Memory.WellFormed w t →
      ModifiesTwoRanges args.arr args.n args.tmp args.n s t →
      List.Perm (memSlice t.mem args.arr 0 args.n) (memSlice s.mem args.arr 0 args.n) →
      (∀ b p q, b * width ≤ p → p < q → q < min ((b + 1) * width) args.n →
        signedLe (s.mem (args.keys + t.mem (args.arr + p)))
          (s.mem (args.keys + t.mem (args.arr + q)))) →
      let t' := (Memory.spec 0).clientState t
        (boundedWhile (fun (a : MergeSortArgs) (x : ℕ) ↦ x < a.n) mergePassStep args fuel width)
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t
          (boundedWhile (fun (a : MergeSortArgs) (x : ℕ) ↦ x < a.n)
            mergePassStep args fuel width)) ∧
      ModifiesTwoRanges args.arr args.n args.tmp args.n s t' ∧
      List.Perm (memSlice t'.mem args.arr 0 args.n) (memSlice s.mem args.arr 0 args.n) ∧
      (∀ p q, p < q → q < args.n →
        signedLe (s.mem (args.keys + t'.mem (args.arr + p)))
          (s.mem (args.keys + t'.mem (args.arr + q)))) ∧
      memoryCost (boundedWhile (fun (a : MergeSortArgs) (x : ℕ) ↦ x < a.n)
        mergePassStep args fuel width) t ≤
        (if args.n ≤ width then 0 else (Nat.log 2 (args.n / width) + 1) * (8 * args.n + 1)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro width t _ hle _ hmod hperm hruns
      refine ⟨validHistory_pure w t _, hmod, hperm, ?_, by simp [boundedWhile]⟩
      intro p q hpq hq
      exact hruns 0 p q (by simp) hpq (by simp only [zero_add, one_mul]; omega)
    | succ fuel ih =>
      intro width t hw_pos hle hwf_t hmod hperm hruns
      by_cases hcond : width < args.n
      · obtain ⟨hv1, hres1, hmod1, hwf1, hperm1, hruns1, hcost1⟩ :=
          mergePassStep_spec (w := w) args hv hwf_t hmod hperm hw_pos hruns
        let t₁ := (Memory.spec 0).clientState t (mergePassStep (args, width))
        obtain ⟨hv2, hmod2, hperm2, hsort2, hcost2⟩ :=
          ih (2 * width) t₁ (by omega) (by omega) hwf1 hmod1 hperm1 hruns1
        simp only [boundedWhile, hcond, ↓reduceIte]
        refine ⟨(validHistory_bind w _ _ t).mpr
            ⟨hv1, by rw [clientResult_width, clientState_width, hres1]; exact hv2⟩,
          by rw [StateTransitionSpec.clientState_bind, hres1]; exact hmod2,
          by rw [StateTransitionSpec.clientState_bind, hres1]; exact hperm2,
          by rw [StateTransitionSpec.clientState_bind, hres1]; exact hsort2, ?_⟩
        rw [memoryCost_bind', hres1]
        have hnotle : ¬ args.n ≤ width := by omega
        simp only [hnotle, ↓reduceIte]
        by_cases hdone2 : args.n ≤ 2 * width
        · simp only [hdone2, ↓reduceIte] at hcost2
          have hpos_m : 1 * (8 * args.n + 1) ≤
              (Nat.log 2 (args.n / width) + 1) * (8 * args.n + 1) :=
            Nat.mul_le_mul_right _ (Nat.succ_pos _)
          dsimp only [t₁] at hcost2
          omega
        · simp only [hdone2, ↓reduceIte] at hcost2
          have hdiv_pos : args.n / (2 * width) ≠ 0 := by
            have : 1 ≤ args.n / (2 * width) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
            omega
          have hlog_step : Nat.log 2 (args.n / (2 * width)) + 1 ≤ Nat.log 2 (args.n / width) := by
            have hmul : args.n / (2 * width) * 2 ≤ args.n / width := by
              rw [show 2 * width = width * 2 by ring, ← Nat.div_div_eq_div_mul]
              omega
            have h1 := Nat.log_mono_right hmul (b := 2)
            rw [Nat.log_mul_base (by omega) hdiv_pos] at h1
            exact h1
          have hmul := Nat.mul_le_mul_right (8 * args.n + 1) (Nat.add_le_add_right hlog_step 1)
          rw [Nat.add_mul, one_mul] at hmul
          dsimp only [t₁] at hcost2
          omega
      · simp only [boundedWhile, hcond, ↓reduceIte]
        refine ⟨validHistory_pure w t _, hmod, hperm, ?_, by simp [memoryCost_pure]⟩
        intro p q hpq hq
        exact hruns 0 p q (by simp) hpq (by simp only [zero_add, one_mul]; omega)
  obtain ⟨hv_all, hmod_all, hperm_all, hsort_all, hcost_all⟩ :=
    houter args.n 1 s le_rfl (by omega) hwf (ModifiesRange.refl _ _ _).toTwoLeft (List.Perm.refl _)
      (fun b p q hp hpq hq ↦ by omega)
  unfold mergeSortProg
  refine ⟨validHistory_bind_step hv_all (validHistory_pure w _ _),
    by rw [StateTransitionSpec.clientState_bind]; exact hmod_all,
    by rw [StateTransitionSpec.clientState_bind]; exact hperm_all,
    by rw [StateTransitionSpec.clientState_bind]; exact hsort_all, ?_⟩
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  refine hcost_all.trans ?_
  split_ifs
  · exact Nat.zero_le _
  · have hlog : Nat.log 2 (args.n / 1) ≤ Nat.log 2 (args.n + 1) := by
      rw [Nat.div_one]; exact Nat.log_mono_right (by omega)
    exact Nat.mul_le_mul_right _ (by omega)

private theorem mergePassStep_realizesBounded :
    RealizesBounded .exact mergePassStep WordEncoding.encode WordEncoding.encode
      (fun w env s ↦
        1 ≤ env.2 ∧ env.2 < env.1.n ∧
        Fits w 2 ∧
        Fits w (env.1.arr + env.1.n) ∧
        Fits w (env.1.tmp + env.1.n) ∧
        Fits w (3 * env.1.n) ∧
        MergeSortValid env.1 s)
      (fun _ _ ↦ 0) := by
  have hmr := mergeRunProg_realizesBounded
  have hcp := copyRangeProg_realizesBounded
  unfold mergePassStep
  realize
  · obtain ⟨hw_pos, hw_lt, h2, harrF, htmpF, h3nF, hmv⟩ := h
    have ⟨hfr0, harr_fr, htmp_fr, hat, hk_fr, hk_da, hk_dt⟩ := hmv
    intro hv
    refine whileSafe_of_measure _ _ _ w d
      (fun (lo : ℕ) (t : Memory.State) ↦ lo ≤ d.1.n ∧ ModifiesRange d.1.tmp d.1.n s t)
      (fun (lo : ℕ) (_ : Memory.State) ↦ d.1.n - lo)
      (fun lo _ ⟨_, _⟩ h0 ↦ by omega)
      (fun lo t ⟨hlo_le, hmod⟩ hguard _ ↦ ?_)
      ⟨Nat.zero_le _, ModifiesRange.refl _ _ _⟩ (by omega) hv
    dsimp only [mergeBlockStep] at hguard ⊢
    let mid := if lo + d.2 ≤ d.1.n then lo + d.2 else d.1.n
    let hi := if lo + 2 * d.2 ≤ d.1.n then lo + 2 * d.2 else d.1.n
    have hmid_le : mid ≤ d.1.n := by dsimp only [mid]; split_ifs <;> omega
    have hhi_le : hi ≤ d.1.n := by dsimp only [hi]; split_ifs <;> omega
    have hlo_mid : lo ≤ mid := by dsimp only [mid]; split_ifs <;> omega
    have hmid_hi : mid ≤ hi := by dsimp only [mid, hi]; split_ifs <;> omega
    have hlo_lt_hi : lo < hi := by dsimp only [hi]; split_ifs <;> omega
    have hmr_valid : MergeRunValid ⟨d.1.keys, d.1.arr, d.1.tmp, lo, mid, hi⟩ t := by
      refine ⟨hlo_mid, hmid_hi, by dsimp only; rw [hmod.1]; omega,
        by dsimp only; rw [hmod.1]; omega,
        by dsimp only; rcases hat with h | h <;> [left; right] <;> omega, ?_, ?_⟩
      · intro x hx1 hx2
        dsimp only at hx1 hx2 ⊢
        rw [hmod.2 _ (by omega), hmod.1]; exact hk_fr x (by omega)
      · intro x hx1 hx2
        dsimp only at hx1 hx2 ⊢
        rw [hmod.2 _ (by omega)]
        rcases hk_dt x (by omega) with h | h <;> [left; right] <;> omega
    have hmr_mod : ModifiesRange (d.1.tmp + lo) (hi - lo) t
        ((Memory.spec 0).clientState t
          (mergeRunProg ⟨d.1.keys, d.1.arr, d.1.tmp, lo, mid, hi⟩)) := by
      -- Only framing is needed here (true for any run of `mergeRunProg`).
      have hloop_mod : ∀ k st u,
          lo ≤ st.2.2 → st.2.2 + k = hi →
          ModifiesRange (d.1.tmp + lo) (hi - lo) t u →
          ModifiesRange (d.1.tmp + lo) (hi - lo) t
            ((Memory.spec 0).clientState u (iterate mergeRunStep
              ⟨d.1.keys, d.1.arr, d.1.tmp, lo, mid, hi⟩ k st)) := by
        intro k; induction k with
        | zero => intro st u _ _ hm; exact hm
        | succ k ihk =>
          intro st u hst1 hst2 hm
          rw [clientState_iterate_succ]
          apply ihk
          · unfold mergeRunStep; dsimp only
            split_ifs
            · rw [clientResult_bind_read, clientResult_bind_write,
                StateTransitionSpec.clientResult_pure]; dsimp only; omega
            · rw [clientResult_bind_read, clientResult_bind_write,
                StateTransitionSpec.clientResult_pure]; dsimp only; omega
            · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
                clientResult_bind_read]
              split_ifs <;>
                rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure] <;>
                dsimp only <;> omega
          · unfold mergeRunStep; dsimp only
            split_ifs
            · rw [clientResult_bind_read, clientResult_bind_write,
                StateTransitionSpec.clientResult_pure]; dsimp only; omega
            · rw [clientResult_bind_read, clientResult_bind_write,
                StateTransitionSpec.clientResult_pure]; dsimp only; omega
            · rw [clientResult_bind_read, clientResult_bind_read, clientResult_bind_read,
                clientResult_bind_read]
              split_ifs <;>
                rw [clientResult_bind_write, StateTransitionSpec.clientResult_pure] <;>
                dsimp only <;> omega
          · unfold mergeRunStep; dsimp only
            split_ifs
            · rw [clientState_bind_read, clientState_bind_write,
                StateTransitionSpec.clientState_pure]
              exact hm.trans (ModifiesRange.write (by omega) (by omega))
            · rw [clientState_bind_read, clientState_bind_write,
                StateTransitionSpec.clientState_pure]
              exact hm.trans (ModifiesRange.write (by omega) (by omega))
            · rw [clientState_bind_read, clientState_bind_read, clientState_bind_read,
                clientState_bind_read]
              split_ifs <;>
                rw [clientState_bind_write, StateTransitionSpec.clientState_pure] <;>
                exact hm.trans (ModifiesRange.write (by omega) (by omega))
      unfold mergeRunProg
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
      exact hloop_mod _ _ t le_rfl (by dsimp only; omega) (ModifiesRange.refl _ _ _)
    refine ⟨?_, ?_, ?_⟩
    · repeat (first | exact hmr_valid | exact h2 | exact harrF.of_le (by omega) |
        exact htmpF.of_le (by omega) | exact h3nF.of_le (by omega) | constructor |
        (split_ifs; repeat (first | trivial | exact h3nF.of_le (by omega) | constructor)))
    · rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_pure, clientState_bind_read,
        StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
      refine ⟨hhi_le, hmod.trans ⟨hmr_mod.1, fun a ha ↦ hmr_mod.2 a (by omega)⟩⟩
    · rw [clientResult_bind_read, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_pure]
      omega
  · exact h.2.2.2.2.1
  · exact h.2.2.2.1
  · exact h.2.2.1.of_le (by omega)
  · exact h.2.2.2.2.2.1.of_le (by omega)
  · exact h.2.2.1

/-- Frontier-bounded Word-RAM realization certificate for `mergeSortProg`. -/
theorem mergeSortProg_realizesBounded :
    RealizesBounded .exact mergeSortProg WordEncoding.encode WordEncoding.encode
      (fun w args s ↦
        Fits w 2 ∧
        Fits w (args.arr + args.n) ∧
        Fits w (args.tmp + args.n) ∧
        Fits w (3 * args.n) ∧
        MergeSortValid args s)
      (fun _ _ ↦ 0) := by
  have hp := mergePassStep_realizesBounded
  unfold mergeSortProg
  realize
  · exact h.1.of_le (by omega)
  · obtain ⟨h2, harrF, htmpF, h3nF, hmv⟩ := h
    have ⟨hfr0, harr_fr, htmp_fr, hat, hk_fr, hk_da, hk_dt⟩ := hmv
    intro hv
    refine whileSafe_of_measure _ _ _ w d
      (fun (width : ℕ) (t : Memory.State) ↦ 1 ≤ width ∧ Memory.WellFormed w t ∧
        ModifiesTwoRanges d.arr d.n d.tmp d.n s t ∧
        List.Perm (memSlice t.mem d.arr 0 d.n) (memSlice s.mem d.arr 0 d.n) ∧
        ∀ b p q, b * width ≤ p → p < q → q < min ((b + 1) * width) d.n →
          signedLe (s.mem (d.keys + t.mem (d.arr + p)))
            (s.mem (d.keys + t.mem (d.arr + q))))
      (fun (width : ℕ) (_ : Memory.State) ↦ d.n - width)
      (fun width _ ⟨_, _, _, _, _⟩ h0 ↦ by omega)
      (fun width t ⟨hw_pos, hwf_t, hmod, hperm, hruns⟩ hguard _ ↦ ?_)
      ⟨le_rfl, hmem, (ModifiesRange.refl _ _ _).toTwoLeft, List.Perm.refl _,
        fun b p q hp hpq hq ↦ by omega⟩ (by omega) hv
    have hmv_t : MergeSortValid d t := by
      refine ⟨by rw [hmod.1]; exact hfr0, by rw [hmod.1]; exact harr_fr,
        by rw [hmod.1]; exact htmp_fr, hat, ?_, ?_, ?_⟩
      · intro i hi
        have hmem_s : t.mem (d.arr + i) ∈ memSlice s.mem d.arr 0 d.n :=
          hperm.subset (memSlice_mem (Nat.zero_le _) hi)
        obtain ⟨j, _, hj, hjeq⟩ := exists_of_mem_memSlice hmem_s
        rw [← hjeq, hmod.1]; exact hk_fr j hj
      · intro i hi
        have hmem_s : t.mem (d.arr + i) ∈ memSlice s.mem d.arr 0 d.n :=
          hperm.subset (memSlice_mem (Nat.zero_le _) hi)
        obtain ⟨j, _, hj, hjeq⟩ := exists_of_mem_memSlice hmem_s
        rw [← hjeq]; exact hk_da j hj
      · intro i hi
        have hmem_s : t.mem (d.arr + i) ∈ memSlice s.mem d.arr 0 d.n :=
          hperm.subset (memSlice_mem (Nat.zero_le _) hi)
        obtain ⟨j, _, hj, hjeq⟩ := exists_of_mem_memSlice hmem_s
        rw [← hjeq]; exact hk_dt j hj
    obtain ⟨_, hres1, hmod1, hwf1, hperm1, hruns1, _⟩ :=
      mergePassStep_spec (w := w) d hmv hwf_t hmod hperm hw_pos hruns
    refine ⟨⟨hw_pos, hguard, h2, harrF, htmpF, h3nF, hmv_t⟩, ?_, ?_⟩
    · rw [hres1]
      exact ⟨by omega, hwf1, hmod1, hperm1, hruns1⟩
    · rw [hres1]; omega


end Papers.arxiv_2112_14980
