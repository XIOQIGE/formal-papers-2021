module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew McGregor, David Tench, Hoa T. Vu,
   "Maximum Coverage in the Data Stream Model: Parameterized and Generalized", arXiv:2102.08476,
   https://arxiv.org/abs/2102.08476. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_08476.Defs
public import Papers.arxiv_2102_08476.Sketches
public import Papers.arxiv_2102_08476.TopKKernels
public import Papers.arxiv_2102_08476.L0Sampler
public import Papers.arxiv_2102_08476.TurnstileBuckets
public import CslibFrontier.Computability.Streaming.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Streaming.DistinctElements
import CslibFrontier.Probability.PairwiseIndependentHash
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Turnstile `(1 + ε)`-Approximation for `Max Coverage` (`arXiv:2102.08476`, Section 6.2)

This module formalizes Section 6.2 (`sec:deletion-streams-2`, `main.tex:672-685`) of McGregor,
Tench, and Vu (`arXiv:2102.08476`), extending the `r`-bounded-multiplicity `(1 + ε)`-approximation
algorithm for `Max Coverage` (Theorem `thm:alg6`) to insertion-deletion (turnstile) streams using
the geometric bucketing, `F₀`-sketch pool, and dyadic subsampling primitives from
`TurnstileBuckets.lean` and Count-Min sparse recovery from `L0Sampler.lean`.

## Main definitions

* `turnstileApproxDet`: one-pass deterministic turnstile streaming algorithm for a fixed seed.

## Main results

* `theorem_alg6_turnstile_mc`: one-pass randomized `Õ(r k² / ε⁴)`-space turnstile streaming
  algorithm achieving `(1 + ε)`-approximation to `Max Coverage` (`main.tex:672-685`).
-/

public section

namespace Papers.arxiv_2102_08476

open Finset Fintype Cslib.Streaming Cslib.Probability
open scoped BigOperators

/-! ### Turnstile `(1 + ε)`-Approximation Algorithm (`main.tex:672-685`) -/

section TurnstileApproxAlgorithm

/-- Deterministic one-pass turnstile `(1 + ε)`-approximation algorithm for `Max Coverage`
(`main.tex:672-685`), parameterized by a fixed seed `(ω, σ_sub, σ_cm)`. -/
noncomputable def turnstileApproxDet {ι : Type} (n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk : ℕ)
    (ε_b ε_f : ℝ) (h : ι → Fin n → Fin M)
    (eSk : SketchPool n t (2 * r_f0) ≃ Fin N_sk)
    (seed : TurnstileApproxSeed ι r_f0 B_sk R_sub D w q) :
    Algorithm (TurnstileApproxState G L_lvl R_sub D w q) (StreamUpdate (Fin n)) ℝ where
  init := fun _ => (cmSparseZero D w q, fun _ _ => cmSparseZero D w q)
  update st u := fun g =>
    if u.2.Nonempty ∧ sizeBucket ε_b G u.2 = g then
      let idx := eSk (encodeSk h t (2 * r_f0) seed.1 u.2)
      let sgn : ℤ := if u.1 then 1 else -1
      (cmSparseStep seed.2.2 (st g).1 sgn idx,
        fun ℓ rep =>
          if prefixAffineHash B_sk (clampedLevel B_sk ℓ) (seed.2.1 rep)
              (finToBits B_sk idx) = 0 then
            cmSparseStep seed.2.2 ((st g).2 ℓ rep) sgn idx
          else (st g).2 ℓ rep)
    else st g
  output st :=
    let Q_rec := greedyBucketRecover N_sk L G L_lvl R_sub D w q seed.2.2.2 st G ∅
    let F := Q_rec.powerset.filter fun J => J.card ≤ k
    have hFne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset Q_rec, by simp⟩⟩
    let est_raw := F.sup' hFne fun J =>
      f0Query M t (f0MergeFinset t (fun idx => decodeSk h seed.1 (eSk.symm idx)) J)
    est_raw / (1 + ε_f)

private theorem state_turnstileApproxDet {ι : Type}
    (n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk : ℕ)
    (ε_b ε_f : ℝ) (h : ι → Fin n → Fin M)
    (eSk : SketchPool n t (2 * r_f0) ≃ Fin N_sk)
    (seed : TurnstileApproxSeed ι r_f0 B_sk R_sub D w q)
    (s : List (StreamUpdate (Fin n))) (g : Fin (G + 1)) :
    let x_g (idx : Fin N_sk) : ℤ :=
      ∑ S ∈ (s.map Prod.snd).toFinset.filter (fun S =>
        S.Nonempty ∧ sizeBucket ε_b G S = g ∧ eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx),
        netMultiplicity s S
    ((turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk seed).state
        s g).1 =
      cmSparseEval seed.2.2 x_g ∧
    ∀ (ℓ : Fin L_lvl) (rep : Fin R_sub),
      ((turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk seed).state
          s g).2 ℓ rep =
        cmSparseEval seed.2.2 fun idx =>
          if prefixAffineHash B_sk (clampedLevel B_sk ℓ) (seed.2.1 rep) (finToBits B_sk idx) = 0
          then x_g idx else 0 := by
  classical
  intro x_g
  let alg := turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk seed
  let filt0 (u : List (StreamUpdate (Fin n))) : List (ℤ × Fin N_sk) :=
    u.filterMap fun x =>
      if x.2.Nonempty ∧ sizeBucket ε_b G x.2 = g then
        some (if x.1 then (1 : ℤ) else -1, eSk (encodeSk h t (2 * r_f0) seed.1 x.2))
      else none
  let filtS (ℓ : Fin L_lvl) (rep : Fin R_sub) (u : List (StreamUpdate (Fin n))) :
      List (ℤ × Fin N_sk) :=
    u.filterMap fun x =>
      let idx := eSk (encodeSk h t (2 * r_f0) seed.1 x.2)
      if x.2.Nonempty ∧ sizeBucket ε_b G x.2 = g ∧
          prefixAffineHash B_sk (clampedLevel B_sk ℓ) (seed.2.1 rep) (finToBits B_sk idx) = 0 then
        some (if x.1 then (1 : ℤ) else -1, idx)
      else none
  have hfold0 : (alg.state s g).1 =
      (filt0 s).foldl (fun st p => cmSparseStep seed.2.2 st p.1 p.2) (cmSparseZero D w q) := by
    induction s using List.reverseRecOn with
    | nil => simp [alg, Algorithm.state, Algorithm.stateFrom, turnstileApproxDet, filt0]
    | append_singleton xs u ih =>
      rw [Algorithm.state_append]
      simp only [Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
      change (if u.2.Nonempty ∧ sizeBucket ε_b G u.2 = g then
          (cmSparseStep seed.2.2 (alg.state xs g).1 (if u.1 then 1 else -1)
            (eSk (encodeSk h t (2 * r_f0) seed.1 u.2)), _)
        else alg.state xs g).1 = _
      simp only [filt0, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      by_cases hc : u.2.Nonempty ∧ sizeBucket ε_b G u.2 = g
      · rw [ite_eq_left hc, ite_eq_left hc, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      · rw [ite_eq_right hc, ite_eq_right hc, List.append_nil, ih]
  have hfoldS (ℓ : Fin L_lvl) (rep : Fin R_sub) : ∀ s' : List (StreamUpdate (Fin n)),
      (alg.state s' g).2 ℓ rep =
        (filtS ℓ rep s').foldl (fun st p => cmSparseStep seed.2.2 st p.1 p.2)
          (cmSparseZero D w q) := by
    intro s'
    induction s' using List.reverseRecOn with
    | nil => simp [alg, Algorithm.state, Algorithm.stateFrom, turnstileApproxDet, filtS]
    | append_singleton xs u ih =>
      rw [Algorithm.state_append]
      simp only [Algorithm.stateFrom_cons, Algorithm.stateFrom_nil]
      let idx := eSk (encodeSk h t (2 * r_f0) seed.1 u.2)
      change (if u.2.Nonempty ∧ sizeBucket ε_b G u.2 = g then
          (_, fun ℓ' rep' =>
            if prefixAffineHash B_sk (clampedLevel B_sk ℓ') (seed.2.1 rep') (finToBits B_sk idx) = 0
            then cmSparseStep seed.2.2 ((alg.state xs g).2 ℓ' rep') (if u.1 then 1 else -1) idx
            else (alg.state xs g).2 ℓ' rep')
        else alg.state xs g).2 ℓ rep = _
      simp only [filtS, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
      by_cases hc : u.2.Nonempty ∧ sizeBucket ε_b G u.2 = g
      · rw [ite_eq_left hc]
        dsimp only
        by_cases hh0 : prefixAffineHash B_sk (clampedLevel B_sk ℓ)
            (seed.2.1 rep) (finToBits B_sk idx) = 0
        · have hcAll : u.2.Nonempty ∧ sizeBucket ε_b G u.2 = g ∧
              prefixAffineHash B_sk (clampedLevel B_sk ℓ) (seed.2.1 rep) (finToBits B_sk idx) = 0 :=
            ⟨hc.1, hc.2, hh0⟩
          rw [ite_eq_left hh0, ite_eq_left hcAll, List.foldl_append, List.foldl_cons,
            List.foldl_nil, ih]
        · have hcNot : ¬(u.2.Nonempty ∧ sizeBucket ε_b G u.2 = g ∧
              prefixAffineHash B_sk (clampedLevel B_sk ℓ)
                (seed.2.1 rep) (finToBits B_sk idx) = 0) :=
            fun h' => hh0 h'.2.2
          rw [ite_eq_right hh0, ite_eq_right hcNot, List.append_nil, ih]
      · have hcNot : ¬(u.2.Nonempty ∧ sizeBucket ε_b G u.2 = g ∧
            prefixAffineHash B_sk (clampedLevel B_sk ℓ) (seed.2.1 rep) (finToBits B_sk idx) = 0) :=
          fun h' => hc ⟨h'.1, h'.2.1⟩
        rw [ite_eq_right hc, ite_eq_right hcNot, List.append_nil, ih]
  have hsum_filt0 (s' : List (StreamUpdate (Fin n))) (idx : Fin N_sk) :
      ((filt0 s').map fun p => if p.2 = idx then p.1 else 0).sum =
        ∑ S ∈ (s'.map Prod.snd).toFinset.filter (fun S =>
          S.Nonempty ∧ sizeBucket ε_b G S = g ∧ eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx),
          netMultiplicity s' S := by
    have hgen (U : Finset (Finset (Fin n))) : ∀ t' : List (StreamUpdate (Fin n)),
        (∀ x ∈ t', x.2 ∈ U) →
        ((filt0 t').map fun p => if p.2 = idx then p.1 else 0).sum =
          ∑ S ∈ U.filter (fun S => S.Nonempty ∧ sizeBucket ε_b G S = g ∧
            eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx), netMultiplicity t' S := by
      intro t'
      induction t' with
      | nil => intro _; simp [filt0, netMultiplicity_nil]
      | cons u xs ih =>
        intro hU
        have hUxs : ∀ x ∈ xs, x.2 ∈ U := fun x hx => hU x (List.mem_cons_of_mem u hx)
        have huU : u.2 ∈ U := hU u (List.mem_cons_self ..)
        simp only [filt0, List.filterMap_cons]
        have hsum_cons :
            ∑ S ∈ U.filter (fun S => S.Nonempty ∧ sizeBucket ε_b G S = g ∧
              eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx), netMultiplicity (u :: xs) S =
            (∑ S ∈ U.filter (fun S => S.Nonempty ∧ sizeBucket ε_b G S = g ∧
              eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx),
                if u.2 = S then (if u.1 then (1 : ℤ) else -1) else 0) +
            ∑ S ∈ U.filter (fun S => S.Nonempty ∧ sizeBucket ε_b G S = g ∧
              eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx), netMultiplicity xs S := by
          simp_rw [netMultiplicity_cons, sum_add_distrib]
        rw [hsum_cons, ← ih hUxs]
        by_cases hc : u.2.Nonempty ∧ sizeBucket ε_b G u.2 = g
        · rw [ite_eq_left hc, List.map_cons, List.sum_cons]
          congr 1
          rw [Finset.sum_ite_eq]
          by_cases hidx : eSk (encodeSk h t (2 * r_f0) seed.1 u.2) = idx
          · have hmem : u.2 ∈ U.filter (fun S => S.Nonempty ∧ sizeBucket ε_b G S = g ∧
                eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx) :=
              mem_filter.mpr ⟨huU, hc.1, hc.2, hidx⟩
            rw [ite_eq_left hidx, ite_eq_left hmem]
          · have hnot : u.2 ∉ U.filter (fun S => S.Nonempty ∧ sizeBucket ε_b G S = g ∧
                eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx) :=
              fun hm => hidx (mem_filter.mp hm).2.2.2
            rw [ite_eq_right hidx, ite_eq_right hnot]
        · rw [ite_eq_right hc]
          have hnot : u.2 ∉ U.filter (fun S => S.Nonempty ∧ sizeBucket ε_b G S = g ∧
              eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx) :=
            fun hm => hc ⟨(mem_filter.mp hm).2.1, (mem_filter.mp hm).2.2.1⟩
          rw [Finset.sum_ite_eq, ite_eq_right hnot, zero_add]
    exact hgen (s'.map Prod.snd).toFinset s' fun x hx =>
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hsum_filtS (ℓ : Fin L_lvl) (rep : Fin R_sub) (idx : Fin N_sk) :
      ∀ s' : List (StreamUpdate (Fin n)),
      ((filtS ℓ rep s').map fun p => if p.2 = idx then p.1 else 0).sum =
        if prefixAffineHash B_sk (clampedLevel B_sk ℓ) (seed.2.1 rep) (finToBits B_sk idx) = 0
        then ((filt0 s').map fun p => if p.2 = idx then p.1 else 0).sum else 0 := by
    intro s'
    induction s' with
    | nil => simp [filtS, filt0]
    | cons u xs ih =>
      simp only [filtS, filt0, List.filterMap_cons]
      by_cases hc : u.2.Nonempty ∧ sizeBucket ε_b G u.2 = g
      · rw [ite_eq_left hc, List.map_cons, List.sum_cons]
        by_cases hhh : prefixAffineHash B_sk (clampedLevel B_sk ℓ) (seed.2.1 rep)
            (finToBits B_sk (eSk (encodeSk h t (2 * r_f0) seed.1 u.2))) = 0
        · rw [ite_eq_left ⟨hc.1, hc.2, hhh⟩, List.map_cons, List.sum_cons, ih]
          dsimp only
          by_cases hidx : eSk (encodeSk h t (2 * r_f0) seed.1 u.2) = idx
          · have hhh' : prefixAffineHash B_sk (clampedLevel B_sk ℓ) (seed.2.1 rep)
                (finToBits B_sk idx) = 0 := hidx ▸ hhh
            simp only [ite_eq_left hidx, ite_eq_left hhh']; rfl
          · simp only [ite_eq_right hidx, zero_add]; rfl
        · have hnot : ¬(u.2.Nonempty ∧ sizeBucket ε_b G u.2 = g ∧
              prefixAffineHash B_sk (clampedLevel B_sk ℓ) (seed.2.1 rep)
                (finToBits B_sk (eSk (encodeSk h t (2 * r_f0) seed.1 u.2))) = 0) :=
            fun h' => hhh h'.2.2
          rw [ite_eq_right hnot, ih]
          dsimp only
          by_cases hidx : eSk (encodeSk h t (2 * r_f0) seed.1 u.2) = idx
          · have hhh' : prefixAffineHash B_sk (clampedLevel B_sk ℓ) (seed.2.1 rep)
                (finToBits B_sk idx) ≠ 0 := hidx ▸ hhh
            simp only [ite_eq_right hhh']
          · simp only [ite_eq_right hidx, zero_add]; rfl
      · have hnot : ¬(u.2.Nonempty ∧ sizeBucket ε_b G u.2 = g ∧
            prefixAffineHash B_sk (clampedLevel B_sk ℓ) (seed.2.1 rep)
              (finToBits B_sk (eSk (encodeSk h t (2 * r_f0) seed.1 u.2))) = 0) :=
          fun h' => hc ⟨h'.1, h'.2.1⟩
        rw [ite_eq_right hc, ite_eq_right hnot, ih]
  refine ⟨?_, fun ℓ rep => ?_⟩
  · rw [hfold0, foldl_cmSparseStep_eq_eval]
    congr 1; funext idx; exact hsum_filt0 s idx
  · rw [hfoldS ℓ rep s, foldl_cmSparseStep_eq_eval]
    congr 1; funext idx; rw [hsum_filtS ℓ rep idx s, hsum_filt0 s idx]

private theorem sum_abs_netMultiplicity_toFinset_le {α : Type*} [DecidableEq α]
    (s : List (StreamUpdate α)) :
    ∑ S ∈ (s.map Prod.snd).toFinset, |netMultiplicity s S| ≤ (s.length : ℤ) := by
  have hgen (U : Finset (Finset α)) (hU : ∀ x ∈ s, x.2 ∈ U) :
      ∑ S ∈ U, |netMultiplicity s S| ≤ (s.length : ℤ) := by
    induction s with
    | nil => simp [netMultiplicity_nil]
    | cons u xs ih =>
      have hUxs : ∀ x ∈ xs, x.2 ∈ U := fun x hx => hU x (List.mem_cons_of_mem u hx)
      have huU : u.2 ∈ U := hU u (List.mem_cons_self ..)
      have hstep (S : Finset α) : |netMultiplicity (u :: xs) S| ≤
          |netMultiplicity xs S| + if u.2 = S then (1 : ℤ) else 0 := by
        rw [netMultiplicity_cons]
        refine (abs_add_le _ _).trans ?_
        have h1 : |if u.2 = S then (if u.1 then (1 : ℤ) else -1) else 0| =
            if u.2 = S then (1 : ℤ) else 0 := by split_ifs <;> norm_num
        linarith
      calc ∑ S ∈ U, |netMultiplicity (u :: xs) S|
          ≤ ∑ S ∈ U, (|netMultiplicity xs S| + if u.2 = S then (1 : ℤ) else 0) :=
            sum_le_sum fun S _ => hstep S
        _ = (∑ S ∈ U, |netMultiplicity xs S|) + ∑ S ∈ U, (if u.2 = S then (1 : ℤ) else 0) :=
            sum_add_distrib
        _ = (∑ S ∈ U, |netMultiplicity xs S|) + 1 := by rw [Finset.sum_ite_eq, ite_eq_left huU]
        _ ≤ (xs.length : ℤ) + 1 := by linarith [ih hUxs]
        _ = ((u :: xs).length : ℤ) := by simp
  exact hgen (s.map Prod.snd).toFinset fun x hx =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)

private theorem card_Icc_neg_nat_approx (a : ℕ) :
    (Finset.Icc (-(a : ℤ)) (a : ℤ)).card = 2 * a + 1 := by
  rw [Int.card_Icc]; omega

private theorem spaceLE_turnstileApproxDet {ι : Type}
    (n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk : ℕ) [NeZero q]
    (hN_le : N_sk ≤ (n + 1) ^ (2 * r_f0 * t))
    (ε_b ε_f : ℝ) (h : ι → Fin n → Fin M)
    (eSk : SketchPool n t (2 * r_f0) ≃ Fin N_sk)
    (seed : TurnstileApproxSeed ι r_f0 B_sk R_sub D w q) {m b : ℕ}
    (hb : ((2 * m + 1) * (2 * m * (n + 1) ^ (2 * r_f0 * t) + 1) * q) ^
      ((G + 1) * (1 + L_lvl * R_sub) * D * 2 ^ w) ≤ 2 ^ b) :
    (turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk seed).SpaceLE
      m b := by
  classical
  let rngA : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
  let rngB : Finset ℤ := Finset.Icc (-((m * N_sk : ℕ) : ℤ)) ((m * N_sk : ℕ) : ℤ)
  let oneSlot : Finset (SlotState q) := rngA ×ˢ (rngB ×ˢ (Finset.univ : Finset (ZMod q)))
  let oneCM : Finset (CMSparseState D w q) :=
    Fintype.piFinset fun _ : Fin D => Fintype.piFinset fun _ : Fin (2 ^ w) => oneSlot
  let oneBucket : Finset (CMSparseState D w q × (Fin L_lvl → Fin R_sub → CMSparseState D w q)) :=
    oneCM ×ˢ (Fintype.piFinset fun _ : Fin L_lvl => Fintype.piFinset fun _ : Fin R_sub => oneCM)
  let Tset : Finset (TurnstileApproxState G L_lvl R_sub D w q) :=
    Fintype.piFinset fun _ : Fin (G + 1) => oneBucket
  have hcm_mem (s : List (StreamUpdate (Fin n))) (hs : s.length ≤ m) (x : Fin N_sk → ℤ)
      (hx_abs : ∑ idx : Fin N_sk, |x idx| ≤ (s.length : ℤ)) :
      cmSparseEval seed.2.2 x ∈ oneCM := by
    refine Fintype.mem_piFinset.mpr fun d => Fintype.mem_piFinset.mpr fun col => ?_
    rw [cmSparseEval_apply]
    let W : Finset (Fin N_sk) := Finset.univ.filter fun i =>
      Cslib.DataStructure.CountMin.indexedHash (seed.2.2.1 d) (finToBitString B_sk i) = col
    have hA : |∑ i ∈ W, x i| ≤ (m : ℤ) := by
      calc |∑ i ∈ W, x i| ≤ ∑ i ∈ W, |x i| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N_sk, |x i| := sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
        _ ≤ (s.length : ℤ) := hx_abs
        _ ≤ (m : ℤ) := by exact_mod_cast hs
    have hB : |∑ i ∈ W, x i * (i.val : ℤ)| ≤ ((m * N_sk : ℕ) : ℤ) := by
      calc |∑ i ∈ W, x i * (i.val : ℤ)| ≤ ∑ i ∈ W, |x i * (i.val : ℤ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ W, |x i| * (N_sk : ℤ) := by
            refine sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt.le) (abs_nonneg _)
        _ = (∑ i ∈ W, |x i|) * (N_sk : ℤ) := (sum_mul W _ _).symm
        _ ≤ (m : ℤ) * (N_sk : ℤ) := by
            refine mul_le_mul_of_nonneg_right ?_ (Int.natCast_nonneg _)
            exact (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _).trans
              (hx_abs.trans (by exact_mod_cast hs))
        _ = ((m * N_sk : ℕ) : ℤ) := by push_cast; rfl
    refine mem_product.mpr ⟨?_, mem_product.mpr ⟨?_, mem_univ _⟩⟩
    · rw [slotEval_fst]; exact mem_Icc.mpr (abs_le.mp hA)
    · rw [slotEval_snd_fst]; exact mem_Icc.mpr (abs_le.mp hB)
  refine Algorithm.spaceLE_of_subset_finset (T := Tset) ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩
    refine Fintype.mem_piFinset.mpr fun g => ?_
    obtain ⟨hst0, hstS⟩ :=
      state_turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk seed s g
    set x_g : Fin N_sk → ℤ := fun idx =>
      ∑ S ∈ (s.map Prod.snd).toFinset.filter (fun S =>
        S.Nonempty ∧ sizeBucket ε_b G S = g ∧ eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx),
        netMultiplicity s S
    have hxg_abs : ∑ idx : Fin N_sk, |x_g idx| ≤ (s.length : ℤ) := by
      have h1 : ∑ idx : Fin N_sk, |x_g idx| ≤
          ∑ idx : Fin N_sk, ∑ S ∈ (s.map Prod.snd).toFinset.filter (fun S =>
            S.Nonempty ∧ sizeBucket ε_b G S = g ∧
              eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx), |netMultiplicity s S| :=
        sum_le_sum fun idx _ => abs_sum_le_sum_abs _ _
      have h2 : (∑ idx : Fin N_sk, ∑ S ∈ (s.map Prod.snd).toFinset.filter (fun S =>
          S.Nonempty ∧ sizeBucket ε_b G S = g ∧
            eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx), |netMultiplicity s S|) ≤
          ∑ S ∈ (s.map Prod.snd).toFinset, |netMultiplicity s S| := by
        have hrew : ∀ idx : Fin N_sk,
            ∑ S ∈ (s.map Prod.snd).toFinset.filter (fun S =>
              S.Nonempty ∧ sizeBucket ε_b G S = g ∧
                eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx), |netMultiplicity s S| =
            ∑ S ∈ (s.map Prod.snd).toFinset,
              if S.Nonempty ∧ sizeBucket ε_b G S = g ∧
                eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx then |netMultiplicity s S| else 0 :=
          fun idx => sum_filter _ _
        simp_rw [hrew]
        rw [sum_comm]
        refine sum_le_sum fun S _ => ?_
        by_cases hc : S.Nonempty ∧ sizeBucket ε_b G S = g
        · rw [Finset.sum_eq_single (eSk (encodeSk h t (2 * r_f0) seed.1 S))]
          · simp [hc]
          · intro idx _ hne; simp [hne.symm]
          · intro hnot; exact absurd (mem_univ _) hnot
        · rw [Finset.sum_eq_zero fun idx _ => ite_eq_right fun h' => hc ⟨h'.1, h'.2.1⟩]
          exact abs_nonneg _
      exact (h1.trans h2).trans (sum_abs_netMultiplicity_toFinset_le s)
    refine mem_product.mpr ⟨?_, Fintype.mem_piFinset.mpr fun ℓ =>
      Fintype.mem_piFinset.mpr fun rep => ?_⟩
    · rw [hst0]; exact hcm_mem s hs x_g hxg_abs
    · rw [hstS ℓ rep]
      refine hcm_mem s hs _ ?_
      refine (sum_le_sum fun idx _ => ?_).trans hxg_abs
      split_ifs <;> simp
  · have hA_card : rngA.card = 2 * m + 1 := card_Icc_neg_nat_approx m
    have hB_card : rngB.card ≤ 2 * m * (n + 1) ^ (2 * r_f0 * t) + 1 := by
      rw [card_Icc_neg_nat_approx (m * N_sk), ← mul_assoc]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left (2 * m) hN_le) 1
    have hslot : oneSlot.card ≤ (2 * m + 1) * (2 * m * (n + 1) ^ (2 * r_f0 * t) + 1) * q := by
      simp only [oneSlot, card_product, card_univ, ZMod.card, hA_card]
      calc (2 * m + 1) * (rngB.card * q) = (2 * m + 1) * rngB.card * q := by ring
        _ ≤ (2 * m + 1) * (2 * m * (n + 1) ^ (2 * r_f0 * t) + 1) * q :=
            Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ hB_card)
    have hcm : oneCM.card ≤
        ((2 * m + 1) * (2 * m * (n + 1) ^ (2 * r_f0 * t) + 1) * q) ^ (D * 2 ^ w) := by
      have h1 : oneCM.card = (oneSlot.card ^ (2 ^ w)) ^ D := by
        simp [oneCM, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      rw [h1, ← pow_mul, mul_comm (2 ^ w) D]
      exact Nat.pow_le_pow_left hslot _
    have hbuck : oneBucket.card = oneCM.card ^ (1 + L_lvl * R_sub) := by
      simp only [oneBucket, card_product, Fintype.card_piFinset, prod_const, card_univ,
        Fintype.card_fin, ← pow_mul, mul_comm R_sub L_lvl, pow_add, pow_one]
    calc Tset.card = oneBucket.card ^ (G + 1) := by
          simp [Tset, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
      _ = (oneCM.card ^ (1 + L_lvl * R_sub)) ^ (G + 1) := by rw [hbuck]
      _ ≤ ((((2 * m + 1) * (2 * m * (n + 1) ^ (2 * r_f0 * t) + 1) * q) ^ (D * 2 ^ w)) ^
            (1 + L_lvl * R_sub)) ^ (G + 1) :=
          Nat.pow_le_pow_left (Nat.pow_le_pow_left hcm _) _
      _ = ((2 * m + 1) * (2 * m * (n + 1) ^ (2 * r_f0 * t) + 1) * q) ^
            ((G + 1) * (1 + L_lvl * R_sub) * D * 2 ^ w) := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ 2 ^ b := hb

private theorem turnstileApprox_good_seed {ι : Type}
    (n M k r t r_f0 G L R_sub D w q L_lvl B_sk N_sk : ℕ)
    (h : ι → Fin n → Fin M)
    (eSk : SketchPool n t (2 * r_f0) ≃ Fin N_sk)
    {ε ε_b ε_f ε_k : ℝ} (hε : 0 < ε) (hεb : 0 < ε_b) (hεf : 0 < ε_f) (hεf1 : ε_f < 1)
    (hεk : 0 < ε_k) (hεk1 : ε_k < 1)
    (happrox : (1 + ε_f) * (1 + ε_b) / ((1 - ε_f) * (1 - ε_k)) ≤ 1 + ε)
    (hG : (n : ℝ) ≤ (1 + ε_b) ^ G)
    (hLk : k ≤ L) (hLr : (r : ℝ) * k / ε_k ≤ L)
    (s : List (StreamUpdate (Fin n))) (hmult : ∀ x, multiplicity (activeSets s) x ≤ r)
    (seed : TurnstileApproxSeed ι r_f0 B_sk R_sub D w q)
    (supp : Fin (G + 1) → Finset (Fin N_sk))
    (hsupp_iff : ∀ (g : Fin (G + 1)) (idx : Fin N_sk),
      idx ∈ supp g ↔ ∃ S ∈ activeSets s, S.Nonempty ∧ sizeBucket ε_b G S = g ∧
        eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx)
    (hfp0 : ∀ g : Fin (G + 1),
      cmSparseRecover N_sk seed.2.2.2
        ((turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk seed).state
          s g).1 ⊆ supp g)
    (hfpS : ∀ (g : Fin (G + 1)) (ℓ : Fin L_lvl) (rep : Fin R_sub),
      cmSparseRecover N_sk seed.2.2.2
        (((turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk seed).state
          s g).2 ℓ rep) ⊆ supp g)
    (hexact : ∀ g : Fin (G + 1),
      cmSparseRecover N_sk seed.2.2.2
        ((turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk seed).state
          s g).1 = supp g ∨
      ∃ p : Fin L_lvl × Fin R_sub,
        L ≤ (cmSparseRecover N_sk seed.2.2.2
          (((turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk
            seed).state s g).2 p.1 p.2)).card)
    (hF0_ok : ∀ C ∈ (activeSets s).powerset.filter fun J => J.card ≤ k,
      |f0Query M t (f0MergeFinset t (fun S => f0SketchOfSet h t (2 * r_f0) seed.1 S) C) -
        (covered C).card| ≤ ε_f * (covered C).card) :
    TurnstileMaxCoverageValApproxRel k (1 + ε) (TurnstileMultLE r) s
      ((turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk seed).run
        s) := by
  classical
  intro _ _
  let Mset := activeSets s
  let det := turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk
  set st := (det seed).state s
  set Q_rec := greedyBucketRecover N_sk L G L_lvl R_sub D w q seed.2.2.2 st G ∅
  obtain ⟨hQ_supp, hQ_case⟩ := greedyBucketRecover_spec N_sk L G L_lvl R_sub D w q
    seed.2.2.2 st supp hfp0 hfpS hexact G (Nat.lt_succ_self G) ∅
    (by simp) (fun g hg => absurd hg (not_lt_of_ge (Nat.le_of_lt_succ g.isLt)))
  have hQ_rep (idx : Fin N_sk) (hidx : idx ∈ Q_rec) :
      ∃ S ∈ Mset, S.Nonempty ∧ eSk (encodeSk h t (2 * r_f0) seed.1 S) = idx := by
    obtain ⟨g, hg⟩ := hQ_supp idx hidx
    obtain ⟨S, hSM, hne, _, hsk⟩ := (hsupp_iff g idx).mp hg
    exact ⟨S, hSM, hne, hsk⟩
  set F := Q_rec.powerset.filter fun J => J.card ≤ k
  have hFne : F.Nonempty := ⟨∅, mem_filter.mpr ⟨empty_mem_powerset Q_rec, by simp⟩⟩
  have hrun_eq : (det seed).run s =
      (F.sup' hFne fun J =>
        f0Query M t (f0MergeFinset t (fun idx => decodeSk h seed.1 (eSk.symm idx)) J)) /
        (1 + ε_f) := rfl
  rw [hrun_eq]
  have hJ_to_C (J : Finset (Fin N_sk)) (hJF : J ∈ F) :
      ∃ C ∈ Mset.powerset.filter fun C' => C'.card ≤ k,
        f0MergeFinset t (fun idx => decodeSk h seed.1 (eSk.symm idx)) J =
          f0MergeFinset t (fun S => f0SketchOfSet h t (2 * r_f0) seed.1 S) C := by
    obtain ⟨hJQ, hJk⟩ := mem_filter.mp hJF
    rw [mem_powerset] at hJQ
    let rep (idx : Fin N_sk) : Finset (Fin n) :=
      if h : idx ∈ Q_rec then Classical.choose (hQ_rep idx h) else ∅
    let C := J.image rep
    have hCM : C ⊆ Mset := by
      intro S hS
      obtain ⟨idx, hidxJ, rfl⟩ := mem_image.mp hS
      have hidxQ : idx ∈ Q_rec := hJQ hidxJ
      simp only [rep, dite_eq_left hidxQ]
      exact (Classical.choose_spec (hQ_rep idx hidxQ)).1
    have hCk : C.card ≤ k := card_image_le.trans hJk
    have hrep_sk (idx : Fin N_sk) (hidxQ : idx ∈ Q_rec) :
        decodeSk h seed.1 (eSk.symm idx) = f0SketchOfSet h t (2 * r_f0) seed.1 (rep idx) := by
      have h1 : rep idx = Classical.choose (hQ_rep idx hidxQ) := by
        simp only [rep, dite_eq_left hidxQ]
      have hsk := (Classical.choose_spec (hQ_rep idx hidxQ)).2.2
      rw [h1]
      conv_lhs => rw [← hsk]
      rw [eSk.symm_apply_apply, decodeSk_encodeSk]
    refine ⟨C, mem_filter.mpr ⟨mem_powerset.mpr hCM, hCk⟩, ?_⟩
    funext i; rw [f0MergeFinset_apply, f0MergeFinset_apply]; congr 1; ext p
    simp only [mem_biUnion, C, mem_image]
    constructor
    · rintro ⟨idx, hidxJ, hp⟩
      exact ⟨rep idx, ⟨idx, hidxJ, rfl⟩, hrep_sk idx (hJQ hidxJ) ▸ hp⟩
    · rintro ⟨S, ⟨idx, hidxJ, rfl⟩, hp⟩
      exact ⟨idx, hidxJ, (hrep_sk idx (hJQ hidxJ)).symm ▸ hp⟩
  have hub : (F.sup' hFne fun J =>
      f0Query M t (f0MergeFinset t (fun idx => decodeSk h seed.1 (eSk.symm idx)) J)) /
        (1 + ε_f) ≤ maxCoverage k Mset := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + ε_f), sup'_le_iff]
    intro J hJF
    obtain ⟨C, hCF, hEq⟩ := hJ_to_C J hJF
    rw [hEq]
    have hok := (abs_le.mp (hF0_ok C hCF)).2
    obtain ⟨hCM, hCk⟩ := mem_filter.mp hCF
    have hcov_le : ((covered C).card : ℝ) ≤ maxCoverage k Mset := by
      exact_mod_cast card_covered_le_maxCoverage (mem_powerset.mp hCM) hCk
    nlinarith
  have hK_exists : ∃ K_sets ⊆ Mset,
      (∀ S ∈ K_sets, eSk (encodeSk h t (2 * r_f0) seed.1 S) ∈ Q_rec) ∧
      ((1 - ε_k) / (1 + ε_b)) * (maxCoverage k Mset : ℝ) ≤ maxCoverage k K_sets := by
    let M_ne : Finset (Finset (Fin n)) := Mset.filter Finset.Nonempty
    have hmc_ne : maxCoverage k Mset = maxCoverage k M_ne := by
      refine le_antisymm ?_ (maxCoverage_mono (filter_subset _ _))
      obtain ⟨O, hOM, hOk, hOeq⟩ := exists_opt_maxCoverage k Mset
      rw [← hOeq]
      have hcov_eq : covered (O.filter Finset.Nonempty) = covered O := by
        ext x; simp only [mem_covered, mem_filter]
        exact ⟨fun ⟨S, ⟨hSO, _⟩, hxS⟩ => ⟨S, hSO, hxS⟩,
          fun ⟨S, hSO, hxS⟩ => ⟨S, ⟨hSO, ⟨x, hxS⟩⟩, hxS⟩⟩
      rw [← hcov_eq]
      exact card_covered_le_maxCoverage (filter_subset_filter _ hOM)
        ((card_filter_le _ _).trans hOk)
    rcases hQ_case with hall | ⟨gstar, hQL, hQge, hQgt⟩
    · refine ⟨M_ne, filter_subset _ _, fun S hS => ?_, ?_⟩
      · obtain ⟨hSM, hne⟩ := mem_filter.mp hS
        exact hall (sizeBucket ε_b G S)
          ((hsupp_iff (sizeBucket ε_b G S) _).mpr ⟨S, hSM, hne, rfl, rfl⟩)
      · rw [hmc_ne]
        have hfrac : (1 - ε_k) / (1 + ε_b) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        nlinarith [Nat.cast_nonneg (α := ℝ) (maxCoverage k M_ne)]
    · let K_sets : Finset (Finset (Fin n)) := M_ne.filter fun S =>
        gstar ≤ sizeBucket ε_b G S ∧ eSk (encodeSk h t (2 * r_f0) seed.1 S) ∈ Q_rec
      have hKsub : K_sets ⊆ M_ne := filter_subset _ _
      have hKcard_ge : L ≤ K_sets.card := by
        have hsurj : Q_rec ⊆ K_sets.image fun S => eSk (encodeSk h t (2 * r_f0) seed.1 S) := by
          intro idx hidx
          obtain ⟨g, hg_ge, hg_mem⟩ := hQge idx hidx
          obtain ⟨S, hSM, hne, hbg, hsk⟩ := (hsupp_iff g idx).mp hg_mem
          refine mem_image.mpr ⟨S, mem_filter.mpr
            ⟨mem_filter.mpr ⟨hSM, hne⟩, hbg ▸ hg_ge, hsk.symm ▸ hidx⟩, hsk⟩
        exact hQL.trans ((card_le_card hsurj).trans card_image_le)
      have hlarge : ∀ S ∈ K_sets, ∀ T ∈ M_ne \ K_sets,
          (T.card : ℝ) ≤ (1 + ε_b) * (S.card : ℝ) := by
        intro S hS T hT
        obtain ⟨hSMne, hSge, _⟩ := mem_filter.mp hS
        obtain ⟨_, hSne⟩ := mem_filter.mp hSMne
        obtain ⟨hTMne, hTnotK⟩ := mem_sdiff.mp hT
        obtain ⟨hTM, hTne⟩ := mem_filter.mp hTMne
        have hTle : sizeBucket ε_b G T ≤ gstar := by
          by_contra hgt; push Not at hgt
          have hTQ : eSk (encodeSk h t (2 * r_f0) seed.1 T) ∈ Q_rec :=
            hQgt (sizeBucket ε_b G T) hgt
              ((hsupp_iff (sizeBucket ε_b G T) _).mpr ⟨T, hTM, hTne, rfl, rfl⟩)
          exact hTnotK (mem_filter.mpr ⟨hTMne, hgt.le, hTQ⟩)
        exact sizeBucket_ratio_le hεb hG hSne (hTle.trans hSge)
      have hmult_ne : ∀ x, indexedMultiplicity id M_ne x ≤ r := fun x => by
        rw [indexedMultiplicity_eq_card_filter]
        dsimp only [id_eq]
        refine (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans ?_
        rw [← multiplicity_eq_card_filter]
        exact hmult x
      have hker := topK_mc_approx_kernel (S := id) (Ω := M_ne) (K := K_sets)
        (k := k) (r := r) (ε := ε_k) (c := 1 + ε_b) hεk (by linarith) hKsub hmult_ne hlarge
        (Or.inr ⟨hLr.trans (by exact_mod_cast hKcard_ge), hLk.trans hKcard_ge⟩)
      refine ⟨K_sets, hKsub.trans (filter_subset _ _), fun S hS => (mem_filter.mp hS).2.2, ?_⟩
      rw [hmc_ne]
      rw [indexedMaxCoverage_eq_maxCoverage_image, indexedMaxCoverage_eq_maxCoverage_image,
        Finset.image_id, Finset.image_id] at hker
      exact hker
  obtain ⟨K_sets, hK_Mset, hK_Q, hK_mc⟩ := hK_exists
  obtain ⟨O_K, hOKsub, hOKk, hOKeq⟩ := exists_opt_maxCoverage k K_sets
  let J_O : Finset (Fin N_sk) := O_K.image fun S => eSk (encodeSk h t (2 * r_f0) seed.1 S)
  have hJO_F : J_O ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, card_image_le.trans hOKk⟩
    intro idx hidx
    obtain ⟨S, hSO, rfl⟩ := mem_image.mp hidx
    exact hK_Q S (hOKsub hSO)
  have hmerge_JO :
      f0MergeFinset t (fun idx => decodeSk h seed.1 (eSk.symm idx)) J_O =
        f0MergeFinset t (fun S => f0SketchOfSet h t (2 * r_f0) seed.1 S) O_K := by
    funext i; rw [f0MergeFinset_apply, f0MergeFinset_apply]; congr 1; ext p
    simp only [mem_biUnion, J_O, mem_image]
    constructor
    · rintro ⟨idx, ⟨S, hSO, rfl⟩, hp⟩
      rw [eSk.symm_apply_apply, decodeSk_encodeSk] at hp
      exact ⟨S, hSO, hp⟩
    · rintro ⟨S, hSO, hp⟩
      refine ⟨eSk (encodeSk h t (2 * r_f0) seed.1 S), ⟨S, hSO, rfl⟩, ?_⟩
      rwa [eSk.symm_apply_apply, decodeSk_encodeSk]
  have hOK_M : O_K ∈ Mset.powerset.filter fun J => J.card ≤ k :=
    mem_filter.mpr ⟨mem_powerset.mpr (hOKsub.trans hK_Mset), hOKk⟩
  have hlo_JO : (1 - ε_f) * ((covered O_K).card : ℝ) ≤
      f0Query M t (f0MergeFinset t (fun idx => decodeSk h seed.1 (eSk.symm idx)) J_O) := by
    rw [hmerge_JO]
    linarith [(abs_le.mp (hF0_ok O_K hOK_M)).1]
  have hsup_ge : (1 - ε_f) * (maxCoverage k K_sets : ℝ) ≤
      F.sup' hFne fun J =>
        f0Query M t (f0MergeFinset t (fun idx => decodeSk h seed.1 (eSk.symm idx)) J) := by
    rw [← hOKeq]
    exact hlo_JO.trans (le_sup' (f := fun J =>
      f0Query M t (f0MergeFinset t (fun idx => decodeSk h seed.1 (eSk.symm idx)) J)) hJO_F)
  have hlb : (maxCoverage k Mset : ℝ) ≤
      (1 + ε) * ((F.sup' hFne fun J =>
        f0Query M t (f0MergeFinset t (fun idx => decodeSk h seed.1 (eSk.symm idx)) J)) /
        (1 + ε_f)) := by
    have h1f : 0 < 1 - ε_f := by linarith
    have h1k : 0 < 1 - ε_k := by linarith
    have h1b : 0 < 1 + ε_b := by linarith
    have h1fp : 0 < 1 + ε_f := by linarith
    have hcomb : ((1 - ε_f) * (1 - ε_k) / ((1 + ε_f) * (1 + ε_b))) *
        (maxCoverage k Mset : ℝ) ≤
        (F.sup' hFne fun J =>
          f0Query M t (f0MergeFinset t (fun idx => decodeSk h seed.1 (eSk.symm idx)) J)) /
          (1 + ε_f) := by
      rw [le_div_iff₀ h1fp]
      have h1 : (1 - ε_f) * (((1 - ε_k) / (1 + ε_b)) * (maxCoverage k Mset : ℝ)) ≤
          (1 - ε_f) * (maxCoverage k K_sets : ℝ) :=
        mul_le_mul_of_nonneg_left hK_mc h1f.le
      have h2 := h1.trans hsup_ge
      have hEq : ((1 - ε_f) * (1 - ε_k) / ((1 + ε_f) * (1 + ε_b))) *
          (maxCoverage k Mset : ℝ) * (1 + ε_f) =
          (1 - ε_f) * (((1 - ε_k) / (1 + ε_b)) * (maxCoverage k Mset : ℝ)) := by
        field_simp [h1fp.ne', h1b.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by linarith : (0 : ℝ) ≤ 1 + ε)
    have hcoeff : 1 ≤ (1 + ε) * ((1 - ε_f) * (1 - ε_k) / ((1 + ε_f) * (1 + ε_b))) := by
      have hpos := mul_pos h1f h1k
      have hpos2 := mul_pos h1fp h1b
      rw [div_le_iff₀ hpos] at happrox
      rw [mul_div_assoc', one_le_div hpos2]
      linarith
    have hopt_nn : 0 ≤ (maxCoverage k Mset : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact ⟨hlb, hub⟩

private theorem turnstileApprox_core {ι : Type} [Fintype ι] [Nonempty ι]
    (n M m k r t r_f0 G L R_sub D w q b L_lvl B_sk N_sk : ℕ) [Fact (Nat.Prime q)]
    (h : ι → Fin n → Fin M) (hnM : n ≤ M) (hh : IsPairwiseIndependentHash h)
    (hLvl : L_lvl = Nat.clog 2 (max 1 m))
    (hN_le : N_sk ≤ (n + 1) ^ (2 * r_f0 * t)) (hNB : N_sk ≤ 2 ^ B_sk)
    (eSk : SketchPool n t (2 * r_f0) ≃ Fin N_sk)
    {ε ε_b ε_f ε_k δ : ℝ} (hε : 0 < ε) (hεb : 0 < ε_b) (hεf : 0 < ε_f) (hεf1 : ε_f < 1)
    (hεk : 0 < ε_k) (hεk1 : ε_k < 1)
    (happrox : (1 + ε_f) * (1 + ε_b) / ((1 - ε_f) * (1 - ε_k)) ≤ 1 + ε)
    (ht : 6 ≤ t * ε_f ^ 2)
    (hG : (n : ℝ) ≤ (1 + ε_b) ^ G)
    (hL8 : 8 ≤ L) (hLk : k ≤ L) (hLr : (r : ℝ) * k / ε_k ≤ L)
    (hw : 32 * L ≤ 2 ^ w) (hmq : m < q)
    (hδ :
      ((m + 1 : ℕ) : ℝ) ^ k * (8 / 9 : ℝ) ^ r_f0 +
      ((G + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ R_sub +
      ((G + 1 : ℕ) : ℝ) * ((8 * L : ℕ) : ℝ) * (1 / 4 : ℝ) ^ D +
      ((G + 1 : ℕ) : ℝ) * ((2 + L_lvl * R_sub : ℕ) : ℝ) *
        ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q ≤ δ)
    (hb :
      ((2 * m + 1) * (2 * m * (n + 1) ^ (2 * r_f0 * t) + 1) * q) ^
        ((G + 1) * (1 + L_lvl * R_sub) * D * 2 ^ w) ≤ 2 ^ b) :
    ∃ (σ : Type) (μ : Randomized σ (StreamUpdate (Fin n)) ℝ),
      μ.SpaceLE m b ∧
      μ.Solves δ (TurnstileMaxCoverageValApproxRel k (1 + ε) (TurnstileMultLE r)) m := by
  classical
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  let det := turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk
  let μ : Randomized (TurnstileApproxState G L_lvl R_sub D w q) (StreamUpdate (Fin n)) ℝ :=
    (PMF.uniformOfFintype (TurnstileApproxSeed ι r_f0 B_sk R_sub D w q)).map det
  refine ⟨_, μ, ?_, ?_⟩
  · intro A hA
    rw [PMF.support_map] at hA
    obtain ⟨seed, -, rfl⟩ := hA
    exact spaceLE_turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk hN_le ε_b ε_f h
      eSk seed hb
  · intro s hs
    rw [Randomized.errorProb_map_uniformOfFintype]
    by_cases hvalid : ValidTurnstileStream s ∧ TurnstileMultLE r s
    · obtain ⟨hval, hmult⟩ := hvalid
      set Mset : Finset (Finset (Fin n)) := activeSets s
      have hMsub : Mset ⊆ (s.map Prod.snd).toFinset := by
        intro S hSM
        have hpos : 0 < netMultiplicity s S := mem_activeSets_iff.mp hSM
        by_contra hnot
        have hzero : netMultiplicity s S = 0 :=
          netMultiplicity_eq_zero_of_forall_ne fun u hu hEq =>
            hnot (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, hEq⟩))
        omega
      have hMcard : Mset.card ≤ m := by
        have h1 : Mset.card ≤ (s.map Prod.snd).toFinset.card := card_le_card hMsub
        have h2 : (s.map Prod.snd).toFinset.card ≤ (s.map Prod.snd).length :=
          List.toFinset_card_le _
        rw [List.length_map] at h2
        exact (h1.trans h2).trans hs
      let xOf (ω : Fin (2 * r_f0) → ι) (g : Fin (G + 1)) (idx : Fin N_sk) : ℤ :=
        ∑ S ∈ (s.map Prod.snd).toFinset.filter (fun S =>
          S.Nonempty ∧ sizeBucket ε_b G S = g ∧ eSk (encodeSk h t (2 * r_f0) ω S) = idx),
          netMultiplicity s S
      let xSub (ω : Fin (2 * r_f0) → ι) (σ_sub : Fin R_sub → PrefixSeed B_sk)
          (g : Fin (G + 1)) (ℓ : Fin L_lvl) (rep : Fin R_sub) (idx : Fin N_sk) : ℤ :=
        if prefixAffineHash B_sk (clampedLevel B_sk ℓ) (σ_sub rep) (finToBits B_sk idx) = 0
        then xOf ω g idx else 0
      have hx0 (ω : Fin (2 * r_f0) → ι) (g : Fin (G + 1)) (idx : Fin N_sk) :
          0 ≤ xOf ω g idx := sum_nonneg fun S _ => hval S
      have hxSub0 (ω : Fin (2 * r_f0) → ι) (σ_sub : Fin R_sub → PrefixSeed B_sk)
          (g : Fin (G + 1)) (ℓ : Fin L_lvl) (rep : Fin R_sub) (idx : Fin N_sk) :
          0 ≤ xSub ω σ_sub g ℓ rep idx := by
        simp only [xSub]; split_ifs
        · exact hx0 ω g idx
        · exact le_rfl
      have hsum_x_lt (ω : Fin (2 * r_f0) → ι) (g : Fin (G + 1)) :
          ∑ idx : Fin N_sk, xOf ω g idx < (q : ℤ) := by
        have hle1 : ∑ idx : Fin N_sk, xOf ω g idx ≤ ∑ idx : Fin N_sk, |xOf ω g idx| :=
          sum_le_sum fun _ _ => le_abs_self _
        have hle2 : ∑ idx : Fin N_sk, |xOf ω g idx| ≤ (s.length : ℤ) := by
          have h1 : ∑ idx : Fin N_sk, |xOf ω g idx| ≤
              ∑ idx : Fin N_sk, ∑ S ∈ (s.map Prod.snd).toFinset.filter (fun S =>
                S.Nonempty ∧ sizeBucket ε_b G S = g ∧ eSk (encodeSk h t (2 * r_f0) ω S) = idx),
                |netMultiplicity s S| := sum_le_sum fun idx _ => abs_sum_le_sum_abs _ _
          have h2 : (∑ idx : Fin N_sk, ∑ S ∈ (s.map Prod.snd).toFinset.filter (fun S =>
              S.Nonempty ∧ sizeBucket ε_b G S = g ∧ eSk (encodeSk h t (2 * r_f0) ω S) = idx),
              |netMultiplicity s S|) ≤
              ∑ S ∈ (s.map Prod.snd).toFinset, |netMultiplicity s S| := by
            have hrew (idx : Fin N_sk) :
                ∑ S ∈ (s.map Prod.snd).toFinset.filter (fun S =>
                  S.Nonempty ∧ sizeBucket ε_b G S = g ∧ eSk (encodeSk h t (2 * r_f0) ω S) = idx),
                  |netMultiplicity s S| =
                ∑ S ∈ (s.map Prod.snd).toFinset,
                  if S.Nonempty ∧ sizeBucket ε_b G S = g ∧
                    eSk (encodeSk h t (2 * r_f0) ω S) = idx then |netMultiplicity s S| else 0 :=
              sum_filter _ _
            simp_rw [hrew]
            rw [sum_comm]
            refine sum_le_sum fun S _ => ?_
            by_cases hc : S.Nonempty ∧ sizeBucket ε_b G S = g
            · rw [Finset.sum_eq_single (eSk (encodeSk h t (2 * r_f0) ω S))]
              · simp [hc]
              · intro idx _ hne; simp [hne.symm]
              · intro hnot; exact absurd (mem_univ _) hnot
            · rw [Finset.sum_eq_zero fun idx _ => ite_eq_right fun h' => hc ⟨h'.1, h'.2.1⟩]
              exact abs_nonneg _
          exact (h1.trans h2).trans (sum_abs_netMultiplicity_toFinset_le s)
        have hqgt : (s.length : ℤ) < (q : ℤ) := by exact_mod_cast hs.trans_lt hmq
        linarith
      have hsum_xSub_lt (ω : Fin (2 * r_f0) → ι) (σ_sub : Fin R_sub → PrefixSeed B_sk)
          (g : Fin (G + 1)) (ℓ : Fin L_lvl) (rep : Fin R_sub) :
          ∑ idx : Fin N_sk, xSub ω σ_sub g ℓ rep idx < (q : ℤ) := by
        have hle : ∑ idx : Fin N_sk, xSub ω σ_sub g ℓ rep idx ≤ ∑ idx : Fin N_sk, xOf ω g idx := by
          refine sum_le_sum fun idx _ => ?_
          simp only [xSub]; split_ifs
          · exact le_rfl
          · exact hx0 ω g idx
        linarith [hsum_x_lt ω g]
      have hsupp_iff (ω : Fin (2 * r_f0) → ι) (g : Fin (G + 1)) (idx : Fin N_sk) :
          0 < xOf ω g idx ↔
            ∃ S ∈ Mset, S.Nonempty ∧ sizeBucket ε_b G S = g ∧
              eSk (encodeSk h t (2 * r_f0) ω S) = idx := by
        constructor
        · intro hpos
          by_contra hnot; push Not at hnot
          have hz : xOf ω g idx = 0 := sum_eq_zero fun S hS => by
            obtain ⟨_, hne, hbg, hsk⟩ := mem_filter.mp hS
            have hnotM : S ∉ Mset := fun hM => hnot S hM hne hbg hsk
            have hle : netMultiplicity s S ≤ 0 :=
              not_lt.mp fun hp => hnotM (mem_activeSets_iff.mpr hp)
            linarith [hval S]
          omega
        · rintro ⟨S, hSM, hne, hbg, hsk⟩
          have hSpos : 0 < netMultiplicity s S := mem_activeSets_iff.mp hSM
          have hSmem : S ∈ (s.map Prod.snd).toFinset.filter (fun S =>
              S.Nonempty ∧ sizeBucket ε_b G S = g ∧ eSk (encodeSk h t (2 * r_f0) ω S) = idx) :=
            mem_filter.mpr ⟨hMsub hSM, hne, hbg, hsk⟩
          have hle : netMultiplicity s S ≤ xOf ω g idx :=
            single_le_sum (fun T _ => hval T) hSmem
          omega
      have hsupp_card_le_m (ω : Fin (2 * r_f0) → ι) (g : Fin (G + 1)) :
          (Finset.univ.filter fun idx : Fin N_sk => 0 < xOf ω g idx).card ≤ m := by
        have hsub : (Finset.univ.filter fun idx : Fin N_sk => 0 < xOf ω g idx) ⊆
            Mset.image fun S => eSk (encodeSk h t (2 * r_f0) ω S) := by
          intro idx hidx
          obtain ⟨S, hSM, _, _, hsk⟩ := (hsupp_iff ω g idx).mp (mem_filter.mp hidx).2
          exact mem_image.mpr ⟨S, hSM, hsk⟩
        exact ((card_le_card hsub).trans card_image_le).trans hMcard
      -- Event 1: `F₀` sketch accuracy on all `≤ k`-subsets of `Mset`
      let badF0_ω : Finset (Fin (2 * r_f0) → ι) := Finset.univ.filter fun ω =>
        ∃ C ∈ Mset.powerset.filter fun J => J.card ≤ k,
          ε_f * (C.biUnion id).card <
            |f0Query M t (f0MergeFinset t (fun S => f0SketchOfSet h t (2 * r_f0) ω S) C) -
              (C.biUnion id).card|
      let badF0 : Finset (TurnstileApproxSeed ι r_f0 B_sk R_sub D w q) :=
        Finset.univ.filter fun seed => seed.1 ∈ badF0_ω
      have hbadF0_le : (dens badF0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k * (8 / 9 : ℝ) ^ r_f0 := by
        have h1 := f0Sketch_all_k_subsets_error_le hh hεf hεf1.le ht r_f0 k id Mset
          (fun C _ => (card_le_univ _).trans (by simpa using hnM))
        have hmono : ((Mset.card + 1 : ℕ) : ℝ) ^ k * (8 / 9 : ℝ) ^ r_f0 ≤
            ((m + 1 : ℕ) : ℝ) ^ k * (8 / 9 : ℝ) ^ r_f0 := by
          gcongr
        have hbadF0ω : (dens badF0_ω : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ k * (8 / 9 : ℝ) ^ r_f0 := by
          refine (le_of_eq (congrArg (fun F => (dens F : ℝ)) ?_)).trans
            ((h1.trans_eq (by push_cast; rfl)).trans hmono)
          ext ω; simp only [badF0_ω, mem_filter, mem_univ, true_and]
          rfl
        have hprod : badF0 = badF0_ω ×ˢ (Finset.univ :
            Finset ((Fin R_sub → PrefixSeed B_sk) × CMSparseSeed B_sk D w q)) := by
          ext seed; simp [badF0]
        have hcard_tot : Fintype.card (TurnstileApproxSeed ι r_f0 B_sk R_sub D w q) =
            Fintype.card (Fin (2 * r_f0) → ι) *
              Fintype.card ((Fin R_sub → PrefixSeed B_sk) × CMSparseSeed B_sk D w q) := by
          change Fintype.card ((Fin (2 * r_f0) → ι) × _) = _; rw [Fintype.card_prod]
        have hpos2 : (0 : ℝ) <
            Fintype.card ((Fin R_sub → PrefixSeed B_sk) × CMSparseSeed B_sk D w q) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have heq_dens : (dens badF0 : ℝ) = (dens badF0_ω : ℝ) := by
          rw [Finset.nnratCast_dens, Finset.nnratCast_dens, hprod, card_product, card_univ,
            hcard_tot, Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hpos2.ne']
        rwa [heq_dens]
      -- Event 2: Dyadic subsampling finds a `[L, 8 * L]` sample for every dense bucket
      let badSub : Finset (TurnstileApproxSeed ι r_f0 B_sk R_sub D w q) :=
        Finset.univ.filter fun seed =>
          ∃ g : Fin (G + 1),
            8 * L < (Finset.univ.filter fun idx : Fin N_sk => 0 < xOf seed.1 g idx).card ∧
            ∀ (ℓ : Fin L_lvl) (rep : Fin R_sub),
              let sub := Finset.univ.filter fun idx : Fin N_sk =>
                0 < xSub seed.1 seed.2.1 g ℓ rep idx
              ¬(L ≤ sub.card ∧ sub.card ≤ 8 * L)
      have hbadSub_le : (dens badSub : ℝ) ≤ ((G + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ R_sub := by
        have hper_ω (ω : Fin (2 * r_f0) → ι) :
            (dens (Finset.univ.filter fun σ_sub : Fin R_sub → PrefixSeed B_sk =>
              ∃ g : Fin (G + 1),
                8 * L < (Finset.univ.filter fun idx : Fin N_sk => 0 < xOf ω g idx).card ∧
                ∀ (ℓ : Fin L_lvl) (rep : Fin R_sub),
                  let sub := Finset.univ.filter fun idx : Fin N_sk =>
                    0 < xSub ω σ_sub g ℓ rep idx
                  ¬(L ≤ sub.card ∧ sub.card ≤ 8 * L)) : ℝ) ≤
              ((G + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ R_sub := by
          let badG (g : Fin (G + 1)) : Finset (Fin R_sub → PrefixSeed B_sk) :=
            Finset.univ.filter fun σ_sub =>
              8 * L < (Finset.univ.filter fun idx : Fin N_sk => 0 < xOf ω g idx).card ∧
              ∀ (ℓ : Fin L_lvl) (rep : Fin R_sub),
                let sub := Finset.univ.filter fun idx : Fin N_sk =>
                  0 < xSub ω σ_sub g ℓ rep idx
                ¬(L ≤ sub.card ∧ sub.card ≤ 8 * L)
          have hsubG : (Finset.univ.filter fun σ_sub : Fin R_sub → PrefixSeed B_sk =>
              ∃ g : Fin (G + 1),
                8 * L < (Finset.univ.filter fun idx : Fin N_sk => 0 < xOf ω g idx).card ∧
                ∀ (ℓ : Fin L_lvl) (rep : Fin R_sub),
                  let sub := Finset.univ.filter fun idx : Fin N_sk =>
                    0 < xSub ω σ_sub g ℓ rep idx
                  ¬(L ≤ sub.card ∧ sub.card ≤ 8 * L)) ⊆
              (Finset.univ : Finset (Fin (G + 1))).biUnion badG := by
            intro σ_sub hσ
            obtain ⟨g, h1, h2⟩ := (mem_filter.mp hσ).2
            exact mem_biUnion.mpr ⟨g, mem_univ _, mem_filter.mpr ⟨mem_univ _, h1, h2⟩⟩
          have hperG (g : Fin (G + 1)) : (dens (badG g) : ℝ) ≤ (1 / 2 : ℝ) ^ R_sub := by
            set S_g := Finset.univ.filter fun idx : Fin N_sk => 0 < xOf ω g idx
            by_cases hgt : 8 * L < S_g.card
            · obtain ⟨ℓstar, hltB, hdyad⟩ :=
                dyadic_subsample_error_le (R_sub := R_sub) hNB hL8 hLvl.ge hgt
                  (hsupp_card_le_m ω g)
              have hcl : clampedLevel B_sk ℓstar = ⟨ℓstar.val, hltB⟩ := by
                ext; rw [clampedLevel_val]; dsimp only; omega
              have hsub1 : badG g ⊆ Finset.univ.filter fun σ_sub : Fin R_sub → PrefixSeed B_sk =>
                  ∀ rep : Fin R_sub,
                    let sub := S_g.filter fun i =>
                      prefixAffineHash B_sk ⟨ℓstar.val, hltB⟩ (σ_sub rep) (finToBits B_sk i) = 0
                    ¬(L ≤ sub.card ∧ sub.card ≤ 8 * L) := by
                intro σ_sub hσ
                refine mem_filter.mpr ⟨mem_univ _, fun rep => ?_⟩
                have h2 := (mem_filter.mp hσ).2.2 ℓstar rep
                have hfil_eq : (S_g.filter fun i =>
                    prefixAffineHash B_sk ⟨ℓstar.val, hltB⟩ (σ_sub rep) (finToBits B_sk i) = 0) =
                    Finset.univ.filter fun idx : Fin N_sk =>
                      0 < xSub ω σ_sub g ℓstar rep idx := by
                  ext idx
                  simp only [S_g, mem_filter, mem_univ, true_and, xSub]
                  rw [hcl]
                  by_cases hh0 : prefixAffineHash B_sk ⟨ℓstar.val, hltB⟩
                      (σ_sub rep) (finToBits B_sk idx) = 0
                  · rw [ite_eq_left hh0]; simp [hh0]
                  · rw [ite_eq_right hh0]; simp [hh0]
                simpa only [hfil_eq] using h2
              exact (NNRat.cast_le.mpr (dens_le_dens hsub1)).trans hdyad
            · have hemp : badG g = ∅ := by
                rw [filter_eq_empty_iff]; intro _ _ h1; exact hgt h1.1
              rw [hemp, dens_empty, NNRat.cast_zero]; positivity
          calc _ ≤ (dens ((Finset.univ : Finset (Fin (G + 1))).biUnion badG) : ℝ) := by
                exact_mod_cast dens_le_dens hsubG
            _ ≤ ∑ g : Fin (G + 1), (dens (badG g) : ℝ) := dens_biUnion_le_sum _ badG
            _ ≤ ∑ _g : Fin (G + 1), (1 / 2 : ℝ) ^ R_sub := sum_le_sum fun g _ => hperG g
            _ = ((G + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ R_sub := by
                rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
        have hcard_bad : badSub.card =
            (∑ ω : Fin (2 * r_f0) → ι,
              (Finset.univ.filter fun σ_sub : Fin R_sub → PrefixSeed B_sk =>
                ∃ g : Fin (G + 1),
                  8 * L < (Finset.univ.filter fun idx : Fin N_sk => 0 < xOf ω g idx).card ∧
                  ∀ (ℓ : Fin L_lvl) (rep : Fin R_sub),
                    let sub := Finset.univ.filter fun idx : Fin N_sk =>
                      0 < xSub ω σ_sub g ℓ rep idx
                    ¬(L ≤ sub.card ∧ sub.card ≤ 8 * L)).card) *
              Fintype.card (CMSparseSeed B_sk D w q) := by
          rw [card_filter, Fintype.sum_prod_type, sum_mul]
          refine sum_congr rfl fun ω _ => ?_
          rw [Fintype.sum_prod_type, card_filter, sum_mul]
          refine sum_congr rfl fun σ_sub _ => ?_
          have hpt (x : CMSparseSeed B_sk D w q) :
              (if ∃ g, 8 * L < (Finset.univ.filter fun idx : Fin N_sk =>
                    0 < xOf (ω, σ_sub, x).1 g idx).card ∧
                  ∀ (ℓ : Fin L_lvl) (rep : Fin R_sub),
                    let sub := Finset.univ.filter fun idx : Fin N_sk =>
                      0 < xSub (ω, σ_sub, x).1 (ω, σ_sub, x).2.1 g ℓ rep idx
                    ¬(L ≤ sub.card ∧ sub.card ≤ 8 * L) then (1 : ℕ) else 0) =
              (if ∃ g, 8 * L < (Finset.univ.filter fun idx : Fin N_sk =>
                    0 < xOf ω g idx).card ∧
                  ∀ (ℓ : Fin L_lvl) (rep : Fin R_sub),
                    let sub := Finset.univ.filter fun idx : Fin N_sk =>
                      0 < xSub ω σ_sub g ℓ rep idx
                    ¬(L ≤ sub.card ∧ sub.card ≤ 8 * L) then (1 : ℕ) else 0) :=
            if_congr Iff.rfl rfl rfl
          rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_const, Finset.card_univ,
            smul_eq_mul, mul_comm]
        have hcard_tot : Fintype.card (TurnstileApproxSeed ι r_f0 B_sk R_sub D w q) =
            Fintype.card (Fin (2 * r_f0) → ι) *
              Fintype.card (Fin R_sub → PrefixSeed B_sk) *
              Fintype.card (CMSparseSeed B_sk D w q) := by
          change Fintype.card ((Fin (2 * r_f0) → ι) ×
            (Fin R_sub → PrefixSeed B_sk) × CMSparseSeed B_sk D w q) = _
          rw [Fintype.card_prod, Fintype.card_prod, mul_assoc]
        have hP1 : (0 : ℝ) < Fintype.card (Fin (2 * r_f0) → ι) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hP2 : (0 : ℝ) < Fintype.card (Fin R_sub → PrefixSeed B_sk) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hP3 : (0 : ℝ) < Fintype.card (CMSparseSeed B_sk D w q) :=
          Nat.cast_pos.mpr Fintype.card_pos
        rw [Finset.nnratCast_dens, hcard_bad, hcard_tot, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sum, mul_div_mul_right _ _ hP3.ne', div_le_iff₀ (mul_pos hP1 hP2)]
        calc ∑ ω : Fin (2 * r_f0) → ι,
              ((Finset.univ.filter fun σ_sub : Fin R_sub → PrefixSeed B_sk => _).card : ℝ)
            ≤ ∑ _ω : Fin (2 * r_f0) → ι,
                (((G + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ R_sub *
                  Fintype.card (Fin R_sub → PrefixSeed B_sk)) := by
              refine sum_le_sum fun ω _ => ?_
              have h := hper_ω ω
              rw [Finset.nnratCast_dens, div_le_iff₀ hP2] at h
              exact h
          _ = ((G + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ R_sub *
                ((Fintype.card (Fin (2 * r_f0) → ι) : ℝ) *
                  Fintype.card (Fin R_sub → PrefixSeed B_sk)) := by
              rw [sum_const, nsmul_eq_mul, card_univ]; ring
      -- Event 3: Count-Min exact recovery on the `G + 1` critical tables + zero false positives
      let critVec (ω : Fin (2 * r_f0) → ι) (σ_sub : Fin R_sub → PrefixSeed B_sk)
          (g : Fin (G + 1)) : Fin N_sk → ℤ :=
        if (Finset.univ.filter fun idx : Fin N_sk => 0 < xOf ω g idx).card ≤ 8 * L then
          xOf ω g
        else if hex : ∃ p : Fin L_lvl × Fin R_sub,
            let sub := Finset.univ.filter fun idx : Fin N_sk =>
              0 < xSub ω σ_sub g p.1 p.2 idx
            L ≤ sub.card ∧ sub.card ≤ 8 * L then
          let p := Classical.choose hex
          xSub ω σ_sub g p.1 p.2
        else fun _ => 0
      let badCM : Finset (TurnstileApproxSeed ι r_f0 B_sk R_sub D w q) :=
        Finset.univ.filter fun seed =>
          (∃ g : Fin (G + 1),
            cmSparseRecover N_sk seed.2.2.2
              (cmSparseEval seed.2.2 (critVec seed.1 seed.2.1 g)) ≠
              Finset.univ.filter fun idx : Fin N_sk => 0 < critVec seed.1 seed.2.1 g idx) ∨
          (∃ g : Fin (G + 1),
            ¬cmSparseRecover N_sk seed.2.2.2 (cmSparseEval seed.2.2 (xOf seed.1 g)) ⊆
              Finset.univ.filter fun idx : Fin N_sk => 0 < xOf seed.1 g idx) ∨
          (∃ (g : Fin (G + 1)) (ℓ : Fin L_lvl) (rep : Fin R_sub),
            ¬cmSparseRecover N_sk seed.2.2.2
              (cmSparseEval seed.2.2 (xSub seed.1 seed.2.1 g ℓ rep)) ⊆
              Finset.univ.filter fun idx : Fin N_sk => 0 < xSub seed.1 seed.2.1 g ℓ rep idx)
      have hbadCM_le : (dens badCM : ℝ) ≤
          ((G + 1 : ℕ) : ℝ) * ((8 * L : ℕ) : ℝ) * (1 / 4 : ℝ) ^ D +
          ((G + 1 : ℕ) : ℝ) * ((2 + L_lvl * R_sub : ℕ) : ℝ) *
            ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q := by
        have hN_mono : ((D * 2 ^ w * N_sk : ℕ) : ℝ) / q ≤
            ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q := by
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact_mod_cast Nat.mul_le_mul_left (D * 2 ^ w) hN_le
        have hper (ω : Fin (2 * r_f0) → ι) (σ_sub : Fin R_sub → PrefixSeed B_sk) :
            (dens (Finset.univ.filter fun σ_cm : CMSparseSeed B_sk D w q =>
              (∃ g : Fin (G + 1),
                cmSparseRecover N_sk σ_cm.2 (cmSparseEval σ_cm (critVec ω σ_sub g)) ≠
                  Finset.univ.filter fun idx : Fin N_sk => 0 < critVec ω σ_sub g idx) ∨
              (∃ g : Fin (G + 1),
                ¬cmSparseRecover N_sk σ_cm.2 (cmSparseEval σ_cm (xOf ω g)) ⊆
                  Finset.univ.filter fun idx : Fin N_sk => 0 < xOf ω g idx) ∨
              (∃ (g : Fin (G + 1)) (ℓ : Fin L_lvl) (rep : Fin R_sub),
                ¬cmSparseRecover N_sk σ_cm.2 (cmSparseEval σ_cm (xSub ω σ_sub g ℓ rep)) ⊆
                  Finset.univ.filter fun idx : Fin N_sk => 0 < xSub ω σ_sub g ℓ rep idx)) : ℝ) ≤
              ((G + 1 : ℕ) : ℝ) * ((8 * L : ℕ) : ℝ) * (1 / 4 : ℝ) ^ D +
              ((G + 1 : ℕ) : ℝ) * ((2 + L_lvl * R_sub : ℕ) : ℝ) *
                ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q := by
          let b1 (g : Fin (G + 1)) : Finset (CMSparseSeed B_sk D w q) :=
            Finset.univ.filter fun σ_cm =>
              cmSparseRecover N_sk σ_cm.2 (cmSparseEval σ_cm (critVec ω σ_sub g)) ≠
                Finset.univ.filter fun idx : Fin N_sk => 0 < critVec ω σ_sub g idx
          let b2 (g : Fin (G + 1)) : Finset (CMSparseSeed B_sk D w q) :=
            Finset.univ.filter fun σ_cm =>
              ¬cmSparseRecover N_sk σ_cm.2 (cmSparseEval σ_cm (xOf ω g)) ⊆
                Finset.univ.filter fun idx : Fin N_sk => 0 < xOf ω g idx
          let b3 (p : Fin (G + 1) × Fin L_lvl × Fin R_sub) : Finset (CMSparseSeed B_sk D w q) :=
            Finset.univ.filter fun σ_cm =>
              ¬cmSparseRecover N_sk σ_cm.2 (cmSparseEval σ_cm (xSub ω σ_sub p.1 p.2.1 p.2.2)) ⊆
                Finset.univ.filter fun idx : Fin N_sk => 0 < xSub ω σ_sub p.1 p.2.1 p.2.2 idx
          let E : Finset (CMSparseSeed B_sk D w q) :=
            Finset.univ.filter fun σ_cm =>
              (∃ g : Fin (G + 1),
                cmSparseRecover N_sk σ_cm.2 (cmSparseEval σ_cm (critVec ω σ_sub g)) ≠
                  Finset.univ.filter fun idx : Fin N_sk => 0 < critVec ω σ_sub g idx) ∨
              (∃ g : Fin (G + 1),
                ¬cmSparseRecover N_sk σ_cm.2 (cmSparseEval σ_cm (xOf ω g)) ⊆
                  Finset.univ.filter fun idx : Fin N_sk => 0 < xOf ω g idx) ∨
              (∃ (g : Fin (G + 1)) (ℓ : Fin L_lvl) (rep : Fin R_sub),
                ¬cmSparseRecover N_sk σ_cm.2 (cmSparseEval σ_cm (xSub ω σ_sub g ℓ rep)) ⊆
                  Finset.univ.filter fun idx : Fin N_sk =>
                    0 < xSub ω σ_sub g ℓ rep idx)
          have hcard_le : E.card ≤
              (∑ g : Fin (G + 1), (b1 g).card) +
              (∑ g : Fin (G + 1), (b2 g).card) +
              (∑ p : Fin (G + 1) × Fin L_lvl × Fin R_sub, (b3 p).card) := by
            have h1 : ∑ g : Fin (G + 1), (b1 g).card =
                ∑ σ : CMSparseSeed B_sk D w q,
                  ∑ g : Fin (G + 1), if σ ∈ b1 g then (1 : ℕ) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              exact congrArg Finset.card (by ext σ; simp)
            have h2 : ∑ g : Fin (G + 1), (b2 g).card =
                ∑ σ : CMSparseSeed B_sk D w q,
                  ∑ g : Fin (G + 1), if σ ∈ b2 g then (1 : ℕ) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              exact congrArg Finset.card (by ext σ; simp)
            have h3 : ∑ p : Fin (G + 1) × Fin L_lvl × Fin R_sub, (b3 p).card =
                ∑ σ : CMSparseSeed B_sk D w q,
                  ∑ p : Fin (G + 1) × Fin L_lvl × Fin R_sub,
                    if σ ∈ b3 p then (1 : ℕ) else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              exact congrArg Finset.card (by ext σ; simp)
            have hE : E.card = ∑ σ : CMSparseSeed B_sk D w q, if σ ∈ E then (1 : ℕ) else 0 := by
              rw [Finset.sum_boole, Nat.cast_id]
              exact congrArg Finset.card (by ext σ; simp)
            rw [hE, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun σ _ => ?_
            split_ifs with hσ
            · rcases (mem_filter.mp hσ).2 with ⟨g, hg⟩ | ⟨g, hg⟩ | ⟨g, ℓ, rep, hgl⟩
              · have hmem : σ ∈ b1 g := mem_filter.mpr ⟨mem_univ _, hg⟩
                have hge : 1 ≤ ∑ g' : Fin (G + 1), if σ ∈ b1 g' then (1 : ℕ) else 0 :=
                  (le_of_eq (by rw [ite_eq_left hmem])).trans
                    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ g))
                omega
              · have hmem : σ ∈ b2 g := mem_filter.mpr ⟨mem_univ _, hg⟩
                have hge : 1 ≤ ∑ g' : Fin (G + 1), if σ ∈ b2 g' then (1 : ℕ) else 0 :=
                  (le_of_eq (by rw [ite_eq_left hmem])).trans
                    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ g))
                omega
              · have hmem : σ ∈ b3 (g, ℓ, rep) := mem_filter.mpr ⟨mem_univ _, hgl⟩
                have hge : 1 ≤ ∑ p : Fin (G + 1) × Fin L_lvl × Fin R_sub,
                    if σ ∈ b3 p then (1 : ℕ) else 0 :=
                  (le_of_eq (by rw [ite_eq_left hmem])).trans
                    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ (g, ℓ, rep)))
                omega
            · exact Nat.zero_le _
          have hb1_le (g : Fin (G + 1)) :
              (dens (b1 g) : ℝ) ≤ ((8 * L : ℕ) : ℝ) * (1 / 4 : ℝ) ^ D +
                ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q := by
            have hcv0 : ∀ idx, 0 ≤ critVec ω σ_sub g idx := fun idx => by
              simp only [critVec]; split_ifs
              · exact hx0 ω g idx
              · exact hxSub0 ω σ_sub g _ _ idx
              · exact le_rfl
            have hcv_lt : ∑ idx : Fin N_sk, critVec ω σ_sub g idx < (q : ℤ) := by
              simp only [critVec]; split_ifs
              · exact hsum_x_lt ω g
              · exact hsum_xSub_lt ω σ_sub g _ _
              · simp only [sum_const_zero, Int.natCast_pos]
                exact (Fact.out : Nat.Prime q).pos
            have hcv_sp : (Finset.univ.filter fun idx : Fin N_sk =>
                0 < critVec ω σ_sub g idx).card ≤ 8 * L := by
              simp only [critVec]; split_ifs with h1 h2
              · exact h1
              · exact (Classical.choose_spec h2).2
              · simp
            have hcm := cmSparseRecover_exact_error_le (D := D) (w := w) (q := q) (L := 8 * L)
              hNB (by omega) hcv0 hcv_lt hcv_sp
            linarith
          have hb2_le (g : Fin (G + 1)) :
              (dens (b2 g) : ℝ) ≤ ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q :=
            (cmSparseRecover_subset_supp_error_le (hx0 ω g) (hsum_x_lt ω g)).trans hN_mono
          have hb3_le (p : Fin (G + 1) × Fin L_lvl × Fin R_sub) :
              (dens (b3 p) : ℝ) ≤ ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q :=
            (cmSparseRecover_subset_supp_error_le (hxSub0 ω σ_sub p.1 p.2.1 p.2.2)
              (hsum_xSub_lt ω σ_sub p.1 p.2.1 p.2.2)).trans hN_mono
          have htot : (dens E : ℝ) ≤
              (∑ g : Fin (G + 1), (dens (b1 g) : ℝ)) +
              (∑ g : Fin (G + 1), (dens (b2 g) : ℝ)) +
              (∑ p : Fin (G + 1) × Fin L_lvl × Fin R_sub, (dens (b3 p) : ℝ)) := by
            simp only [Finset.nnratCast_dens, ← Finset.sum_div, ← add_div]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (Nat.cast_nonneg _)
          have h1s : (∑ g : Fin (G + 1), (dens (b1 g) : ℝ)) ≤
              ((G + 1 : ℕ) : ℝ) * (((8 * L : ℕ) : ℝ) * (1 / 4 : ℝ) ^ D +
                ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q) := by
            refine (sum_le_sum fun g _ => hb1_le g).trans ?_
            rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
          have h2s : (∑ g : Fin (G + 1), (dens (b2 g) : ℝ)) ≤
              ((G + 1 : ℕ) : ℝ) * (((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q) := by
            refine (sum_le_sum fun g _ => hb2_le g).trans ?_
            rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
          have h3s : (∑ p : Fin (G + 1) × Fin L_lvl × Fin R_sub, (dens (b3 p) : ℝ)) ≤
              ((G + 1 : ℕ) : ℝ) * ((L_lvl * R_sub : ℕ) : ℝ) *
                (((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q) := by
            refine (sum_le_sum fun p _ => hb3_le p).trans ?_
            rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_prod,
              Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
            push_cast; ring_nf; rfl
          have hcomb : ((G + 1 : ℕ) : ℝ) * (((8 * L : ℕ) : ℝ) * (1 / 4 : ℝ) ^ D +
                ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q) +
              ((G + 1 : ℕ) : ℝ) * (((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q) +
              ((G + 1 : ℕ) : ℝ) * ((L_lvl * R_sub : ℕ) : ℝ) *
                (((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q) =
              ((G + 1 : ℕ) : ℝ) * ((8 * L : ℕ) : ℝ) * (1 / 4 : ℝ) ^ D +
              ((G + 1 : ℕ) : ℝ) * ((2 + L_lvl * R_sub : ℕ) : ℝ) *
                ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q := by
            push_cast; ring
          change (dens E : ℝ) ≤ _
          linarith
        have hsum_card : badCM.card =
            ∑ ω : Fin (2 * r_f0) → ι, ∑ σ_sub : Fin R_sub → PrefixSeed B_sk,
              (Finset.univ.filter fun σ_cm : CMSparseSeed B_sk D w q =>
                (∃ g : Fin (G + 1),
                  cmSparseRecover N_sk σ_cm.2 (cmSparseEval σ_cm (critVec ω σ_sub g)) ≠
                    Finset.univ.filter fun idx : Fin N_sk => 0 < critVec ω σ_sub g idx) ∨
                (∃ g : Fin (G + 1),
                  ¬cmSparseRecover N_sk σ_cm.2 (cmSparseEval σ_cm (xOf ω g)) ⊆
                    Finset.univ.filter fun idx : Fin N_sk => 0 < xOf ω g idx) ∨
                (∃ (g : Fin (G + 1)) (ℓ : Fin L_lvl) (rep : Fin R_sub),
                  ¬cmSparseRecover N_sk σ_cm.2 (cmSparseEval σ_cm (xSub ω σ_sub g ℓ rep)) ⊆
                    Finset.univ.filter fun idx : Fin N_sk =>
                      0 < xSub ω σ_sub g ℓ rep idx)).card := by
          rw [card_filter, Fintype.sum_prod_type]
          refine sum_congr rfl fun ω _ => ?_
          rw [Fintype.sum_prod_type]
          simp_rw [card_filter]
        have hcard_tot : Fintype.card (TurnstileApproxSeed ι r_f0 B_sk R_sub D w q) =
            Fintype.card (Fin (2 * r_f0) → ι) *
              Fintype.card (Fin R_sub → PrefixSeed B_sk) *
              Fintype.card (CMSparseSeed B_sk D w q) := by
          change Fintype.card ((Fin (2 * r_f0) → ι) ×
            (Fin R_sub → PrefixSeed B_sk) × CMSparseSeed B_sk D w q) = _
          rw [Fintype.card_prod, Fintype.card_prod, mul_assoc]
        have hP1 : (0 : ℝ) < Fintype.card (Fin (2 * r_f0) → ι) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hP2 : (0 : ℝ) < Fintype.card (Fin R_sub → PrefixSeed B_sk) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hP3 : (0 : ℝ) < Fintype.card (CMSparseSeed B_sk D w q) :=
          Nat.cast_pos.mpr Fintype.card_pos
        set B_cm : ℝ := ((G + 1 : ℕ) : ℝ) * ((8 * L : ℕ) : ℝ) * (1 / 4 : ℝ) ^ D +
          ((G + 1 : ℕ) : ℝ) * ((2 + L_lvl * R_sub : ℕ) : ℝ) *
            ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q
        rw [Finset.nnratCast_dens, hsum_card, hcard_tot, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_sum, div_le_iff₀ (mul_pos (mul_pos hP1 hP2) hP3)]
        calc ∑ ω : Fin (2 * r_f0) → ι, ((∑ σ_sub : Fin R_sub → PrefixSeed B_sk,
                (Finset.univ.filter fun σ_cm : CMSparseSeed B_sk D w q => _).card : ℕ) : ℝ)
            = ∑ ω : Fin (2 * r_f0) → ι, ∑ σ_sub : Fin R_sub → PrefixSeed B_sk,
                ((Finset.univ.filter fun σ_cm : CMSparseSeed B_sk D w q => _).card : ℝ) :=
              sum_congr rfl fun _ _ => Nat.cast_sum _ _
          _ ≤ ∑ _ω : Fin (2 * r_f0) → ι, ∑ _σ_sub : Fin R_sub → PrefixSeed B_sk,
                (B_cm * Fintype.card (CMSparseSeed B_sk D w q)) := by
              refine sum_le_sum fun ω _ => sum_le_sum fun σ_sub _ => ?_
              have h := hper ω σ_sub
              rw [Finset.nnratCast_dens, div_le_iff₀ hP3] at h
              exact h
          _ = B_cm * ((Fintype.card (Fin (2 * r_f0) → ι) : ℝ) *
                Fintype.card (Fin R_sub → PrefixSeed B_sk) *
                Fintype.card (CMSparseSeed B_sk D w q)) := by
              simp only [sum_const, nsmul_eq_mul, card_univ]; ring
      -- Deterministic correctness whenever `seed ∉ badF0 ∪ badSub ∪ badCM`
      have hgood (seed : TurnstileApproxSeed ι r_f0 B_sk R_sub D w q)
          (hnotF0 : seed ∉ badF0) (hnotSub : seed ∉ badSub) (hnotCM : seed ∉ badCM) :
          TurnstileMaxCoverageValApproxRel k (1 + ε) (TurnstileMultLE r) s ((det seed).run s) := by
        let supp (g : Fin (G + 1)) : Finset (Fin N_sk) :=
          Finset.univ.filter fun idx : Fin N_sk => 0 < xOf seed.1 g idx
        have hst_eq (g : Fin (G + 1)) :
            ((det seed).state s g).1 = cmSparseEval seed.2.2 (xOf seed.1 g) ∧
            ∀ ℓ rep, ((det seed).state s g).2 ℓ rep =
              cmSparseEval seed.2.2 (xSub seed.1 seed.2.1 g ℓ rep) :=
          state_turnstileApproxDet n M k t r_f0 B_sk G L L_lvl R_sub D w q N_sk ε_b ε_f h eSk
            seed s g
        have hfp0 (g : Fin (G + 1)) :
            cmSparseRecover N_sk seed.2.2.2 ((det seed).state s g).1 ⊆ supp g := by
          rw [(hst_eq g).1]
          by_contra hc
          exact hnotCM (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl ⟨g, hc⟩)⟩)
        have hfpS (g : Fin (G + 1)) (ℓ : Fin L_lvl) (rep : Fin R_sub) :
            cmSparseRecover N_sk seed.2.2.2 (((det seed).state s g).2 ℓ rep) ⊆ supp g := by
          rw [(hst_eq g).2 ℓ rep]
          have h1 : cmSparseRecover N_sk seed.2.2.2
              (cmSparseEval seed.2.2 (xSub seed.1 seed.2.1 g ℓ rep)) ⊆
              Finset.univ.filter fun idx : Fin N_sk => 0 < xSub seed.1 seed.2.1 g ℓ rep idx := by
            by_contra hc
            exact hnotCM (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr ⟨g, ℓ, rep, hc⟩)⟩)
          refine h1.trans fun idx hidx => ?_
          have hp := (mem_filter.mp hidx).2
          simp only [xSub] at hp
          split_ifs at hp
          · exact mem_filter.mpr ⟨mem_univ _, hp⟩
          · omega
        have hexact (g : Fin (G + 1)) :
            cmSparseRecover N_sk seed.2.2.2 ((det seed).state s g).1 = supp g ∨
            ∃ p : Fin L_lvl × Fin R_sub,
              L ≤ (cmSparseRecover N_sk seed.2.2.2 (((det seed).state s g).2 p.1 p.2)).card := by
          have hcrit_ok :
              cmSparseRecover N_sk seed.2.2.2 (cmSparseEval seed.2.2 (critVec seed.1 seed.2.1 g)) =
                Finset.univ.filter fun idx : Fin N_sk => 0 < critVec seed.1 seed.2.1 g idx := by
            by_contra hc
            exact hnotCM (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨g, hc⟩⟩)
          by_cases hle8 : (supp g).card ≤ 8 * L
          · left
            rw [(hst_eq g).1]
            have hcv : critVec seed.1 seed.2.1 g = xOf seed.1 g := by
              dsimp only [critVec]; exact ite_eq_left hle8
            rwa [hcv] at hcrit_ok
          · right
            have hgt8 : 8 * L < (supp g).card := Nat.lt_of_not_ge hle8
            have hex_sub : ∃ p : Fin L_lvl × Fin R_sub,
                let sub := Finset.univ.filter fun idx : Fin N_sk =>
                  0 < xSub seed.1 seed.2.1 g p.1 p.2 idx
                L ≤ sub.card ∧ sub.card ≤ 8 * L := by
              by_contra hno; push Not at hno
              exact hnotSub (mem_filter.mpr ⟨mem_univ _, g, hgt8, fun ℓ rep => hno (ℓ, rep)⟩)
            let p := Classical.choose hex_sub
            have hcv : critVec seed.1 seed.2.1 g = xSub seed.1 seed.2.1 g p.1 p.2 := by
              dsimp only [critVec]; rw [ite_eq_right hle8, dite_eq_left hex_sub]
            rw [hcv] at hcrit_ok
            refine ⟨p, ?_⟩
            rw [(hst_eq g).2 p.1 p.2, hcrit_ok]
            exact (Classical.choose_spec hex_sub).1
        have hF0_ok : ∀ C ∈ Mset.powerset.filter fun J => J.card ≤ k,
            |f0Query M t (f0MergeFinset t (fun S => f0SketchOfSet h t (2 * r_f0) seed.1 S) C) -
              (covered C).card| ≤ ε_f * (covered C).card := by
          intro C hC
          have hnotbad : ¬(ε_f * (C.biUnion id).card <
              |f0Query M t (f0MergeFinset t (fun S => f0SketchOfSet h t (2 * r_f0) seed.1 S) C) -
                (C.biUnion id).card|) := by
            intro hgt
            have hmemω : seed.1 ∈ badF0_ω := by
              simp only [badF0_ω, mem_filter, mem_univ, true_and]
              exact ⟨C, mem_filter.mp hC, hgt⟩
            exact hnotF0 (mem_filter.mpr ⟨mem_univ _, hmemω⟩)
          have hcov_eq : C.biUnion id = covered C := by ext x; simp [mem_covered]
          rw [hcov_eq] at hnotbad
          exact not_lt.mp hnotbad
        exact turnstileApprox_good_seed n M k r t r_f0 G L R_sub D w q L_lvl B_sk N_sk h eSk
          hε hεb hεf hεf1 hεk hεk1 happrox hG hLk hLr s hmult seed supp
          (fun g idx => (mem_filter.trans (by simp)).trans (hsupp_iff seed.1 g idx))
          hfp0 hfpS hexact hF0_ok
      -- Final union bound without `Finset.union` (avoids `DecidableEq` synthesis on compound seeds)
      have hcard_as_sum (A : Finset (TurnstileApproxSeed ι r_f0 B_sk R_sub D w q)) :
          A.card = ∑ seed : TurnstileApproxSeed ι r_f0 B_sk R_sub D w q,
            if seed ∈ A then 1 else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul, mul_one]
      have hcard_err : (Finset.univ.filter fun seed : TurnstileApproxSeed ι r_f0 B_sk R_sub D w q =>
          ¬TurnstileMaxCoverageValApproxRel k (1 + ε) (TurnstileMultLE r) s
            ((det seed).run s)).card ≤
          badF0.card + badSub.card + badCM.card := by
        rw [hcard_as_sum, hcard_as_sum badF0, hcard_as_sum badSub, hcard_as_sum badCM,
          ← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun seed _ => ?_
        by_cases h1 : seed ∈ badF0
        · simp only [ite_eq_left h1]; split_ifs <;> omega
        · by_cases h2 : seed ∈ badSub
          · simp only [ite_eq_right h1, ite_eq_left h2]; split_ifs <;> omega
          · by_cases h3 : seed ∈ badCM
            · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; split_ifs <;> omega
            · have hg := hgood seed h1 h2 h3
              simp [h1, h2, h3, hg]
      have htot : (dens (Finset.univ.filter fun seed :
          TurnstileApproxSeed ι r_f0 B_sk R_sub D w q =>
          ¬TurnstileMaxCoverageValApproxRel k (1 + ε) (TurnstileMultLE r) s
            ((det seed).run s)) : ℝ) ≤
          (dens badF0 : ℝ) + (dens badSub : ℝ) + (dens badCM : ℝ) := by
        rw [Finset.nnratCast_dens, Finset.nnratCast_dens, Finset.nnratCast_dens,
          Finset.nnratCast_dens, ← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard_err) (Nat.cast_nonneg _)
      exact htot.trans (by linarith only [hbadF0_le, hbadSub_le, hbadCM_le, hδ])
    · refine (le_of_eq (congrArg (fun F => (dens F : ℝ)) (?_ : _ = ∅))).trans ?_
      · ext seed
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_not]
        intro h1 h2; exact absurd ⟨h1, h2⟩ hvalid
      · rw [dens_empty, NNRat.cast_zero]
        have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ k * (8 / 9 : ℝ) ^ r_f0 +
            ((G + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ R_sub +
            ((G + 1 : ℕ) : ℝ) * ((8 * L : ℕ) : ℝ) * (1 / 4 : ℝ) ^ D +
            ((G + 1 : ℕ) : ℝ) * ((2 + L_lvl * R_sub : ℕ) : ℝ) *
              ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q := by positivity
        linarith only [hnn, hδ]

/-- **Section 6.2 Main Theorem (`main.tex:672-685`)**: There exists a one-pass randomized
`Õ(r k² / ε⁴)`-space turnstile streaming algorithm achieving a `(1 + ε)`-approximation to
`Max Coverage` on valid insert-delete streams with element multiplicity at most `r`. -/
theorem theorem_alg6_turnstile_mc (n m k r t r_f0 G L R_sub D w q b : ℕ) [Fact (Nat.Prime q)]
    {ε ε_b ε_f ε_k δ : ℝ} (hε : 0 < ε) (hεb : 0 < ε_b) (hεf : 0 < ε_f) (hεf1 : ε_f < 1)
    (hεk : 0 < ε_k) (hεk1 : ε_k < 1)
    (happrox : (1 + ε_f) * (1 + ε_b) / ((1 - ε_f) * (1 - ε_k)) ≤ 1 + ε)
    (ht : 6 ≤ t * ε_f ^ 2)
    (hG : (n : ℝ) ≤ (1 + ε_b) ^ G)
    (hL8 : 8 ≤ L) (hLk : k ≤ L) (hLr : (r : ℝ) * k / ε_k ≤ L)
    (hw : 32 * L ≤ 2 ^ w) (hmq : m < q)
    (hδ :
      let L_lvl := Nat.clog 2 (max 1 m)
      ((m + 1 : ℕ) : ℝ) ^ k * (8 / 9 : ℝ) ^ r_f0 +
      ((G + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ R_sub +
      ((G + 1 : ℕ) : ℝ) * ((8 * L : ℕ) : ℝ) * (1 / 4 : ℝ) ^ D +
      ((G + 1 : ℕ) : ℝ) * ((2 + L_lvl * R_sub : ℕ) : ℝ) *
        ((D * 2 ^ w * (n + 1) ^ (2 * r_f0 * t) : ℕ) : ℝ) / q ≤ δ)
    (hb :
      let L_lvl := Nat.clog 2 (max 1 m)
      ((2 * m + 1) * (2 * m * (n + 1) ^ (2 * r_f0 * t) + 1) * q) ^
        ((G + 1) * (1 + L_lvl * R_sub) * D * 2 ^ w) ≤ 2 ^ b) :
    ∃ (σ : Type) (μ : Randomized σ (StreamUpdate (Fin n)) ℝ),
      μ.SpaceLE m b ∧
      μ.Solves δ (TurnstileMaxCoverageValApproxRel k (1 + ε) (TurnstileMultLE r)) m := by
  classical
  obtain ⟨M, ι, _, _, h, hnM, hh⟩ := exists_pairwiseIndependentHash_fin n
  have hN := card_sketchPool_le n t (2 * r_f0)
  exact turnstileApprox_core n M m k r t r_f0 G L R_sub D w q b
    (Nat.clog 2 (max 1 m)) (Nat.clog 2 ((n + 1) ^ (2 * r_f0 * t)))
    (Fintype.card (SketchPool n t (2 * r_f0))) h hnM hh rfl hN
    (hN.trans (Nat.le_pow_clog (by decide : 1 < 2) _)) (Fintype.equivFin _)
    hε hεb hεf hεf1 hεk hεk1 happrox ht hG hL8 hLk hLr hw hmq hδ hb

end TurnstileApproxAlgorithm

end Papers.arxiv_2102_08476

end
