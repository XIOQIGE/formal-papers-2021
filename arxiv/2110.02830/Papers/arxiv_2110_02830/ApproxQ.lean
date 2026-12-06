module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sugyani Mahapatra, Manikandan Narayanan, N
   S Narayanaswamy, "Parameterized Algorithms for the Steiner Arborescence Problem on a
   Hypercube", arXiv:2110.02830, https://arxiv.org/abs/2110.02830. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02830.PenaltyTrial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Tactic.Linarith

/-!
# Penalty-Parameterized Approximation Algorithm (`thm:q:approx`)

This module proves Theorem `thm:q:approx` (`main.tex:246-253`): there exists a deterministic
polynomial-time `(1 + 2 * q_opt)`-approximation algorithm for the Minimum Steiner Arborescence
problem on a directed hypercube under Assumption 1, where `q_opt = optPenalty m R`.

## Algorithm

1. Compute a greedy maximal matching `approxConflictMatch` on `conflictGraph R` and take all its
   endpoints `approxConflictVC`, yielding a `2`-approximation vertex cover `VC` of size
   `|VC| ≤ 2 * MVC(CG(R)) ≤ 2 * q_opt` (`lemma_q_opt_ge_mvc`).
2. Zero out all coordinates in `VC` across all terminals to form the conflict-free projected
   instance `R_I`. Build an optimal conflict-free arborescence on `R_I` of cost `≤ m` via the
   laminar prefix vertices `laminarVerts`.
3. For each terminal `t ∈ R`, attach the OSE directed path (`osePathVertsList`) from its
   projection `t_I` to `t`, adding at most `|VC|` arcs per non-root terminal.

Total cost is at most `m + |R \ {0^m}| * |VC| ≤ (1 + 2 * q_opt) * optCost m R`.

## Main definitions

* `approxConflictMatch`, `approxConflictVC`: greedy maximal-matching 2-approximate vertex cover
  of the conflict graph.
* `projBitList`, `laminarVerts`, `osePathVertsList`, `qApproxVerts`: polynomial-time executable
  algorithm returning a parent-closed vertex list containing `0^m` and all terminals.

## Main results

* `computableInPolyTime_qApproxVerts`: `qApproxVerts` is computable in polynomial time.
* `qApproxVerts_spec`: on any well-formed Assumption-1 instance `x`, `qApproxVerts x` yields a
  valid `SteinerArborescence` of cost `≤ (1 + 2 * optPenalty m R) * optCost m R`.
* `thm_q_approx`: existence of a `SteinerArborescence` achieving cost
  `≤ (1 + 2 * optPenalty m R) * optCost m R` for every Assumption-1 terminal set `R`.
-/

public section

namespace Papers.arxiv_2110_02830

open Turing Turing.MultiTapeTM

/-! ### Greedy Maximal-Matching `2`-Approximate Vertex Cover on `conflictGraph R` -/

/-- One step of the greedy maximal matching on coordinate pairs of `conflictGraph R`. -/
@[expose] def conflictMatchStep (m : ℕ) (ts : List (List Bool)) (acc : List (ℕ × ℕ))
    (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  if decide (e.1 < e.2) && decide (e.2 < m) &&
      !(acc.any fun p ↦ decide (p.1 = e.1) || decide (p.2 = e.1) ||
        decide (p.1 = e.2) || decide (p.2 = e.2)) &&
      subHasConflict ts e.1 e.2 then
    e :: acc
  else
    acc

/-- Greedy maximal matching on `conflictGraph R` over all coordinate pairs `(u, v)`. -/
@[expose] def approxConflictMatch (m : ℕ) (ts : List (List Bool)) : List (ℕ × ℕ) :=
  let pairs := (List.range m).flatMap fun u ↦ (List.range m).map fun v ↦ (u, v)
  pairs.foldl (conflictMatchStep m ts) []

/-- `2`-approximate vertex cover of `conflictGraph R` given by the endpoints of
`approxConflictMatch`. -/
@[expose] def approxConflictVC (m : ℕ) (ts : List (List Bool)) : List ℕ :=
  (approxConflictMatch m ts).flatMap fun p ↦ [p.1, p.2]

private def MatchInv (m : ℕ) (ts : List (List Bool)) (M : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ M, p.1 < p.2 ∧ p.2 < m ∧ subHasConflict ts p.1 p.2 = true) ∧
    M.Pairwise (fun p q ↦ p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)

private theorem matchInv_step {m : ℕ} {ts : List (List Bool)} {M : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (hM : MatchInv m ts M) :
    MatchInv m ts (conflictMatchStep m ts M e) ∧
      (∀ p ∈ M, p ∈ conflictMatchStep m ts M e) ∧
      (e.1 < e.2 → e.2 < m → subHasConflict ts e.1 e.2 = true →
        ∃ p ∈ conflictMatchStep m ts M e, p.1 = e.1 ∨ p.2 = e.1 ∨ p.1 = e.2 ∨ p.2 = e.2) := by
  unfold conflictMatchStep
  by_cases hcond : (decide (e.1 < e.2) && decide (e.2 < m) &&
      !(M.any fun p ↦ decide (p.1 = e.1) || decide (p.2 = e.1) ||
        decide (p.1 = e.2) || decide (p.2 = e.2)) &&
      subHasConflict ts e.1 e.2) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false] at hcond
    obtain ⟨⟨⟨hlt, hm⟩, hdisj⟩, hconf⟩ := hcond
    refine ⟨⟨?_, ?_⟩, fun p hp ↦ List.mem_cons_of_mem _ hp,
      fun _ _ _ ↦ ⟨e, List.mem_cons_self, Or.inl rfl⟩⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨hlt, hm, hconf⟩
      · exact hM.1 p hp'
    · refine List.pairwise_cons.mpr ⟨fun q hq ↦ ?_, hM.2⟩
      have hq' := hdisj q hq
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hq'
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hq'
      exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4⟩
  · have hf : (decide (e.1 < e.2) && decide (e.2 < m) &&
        !(M.any fun p ↦ decide (p.1 = e.1) || decide (p.2 = e.1) ||
          decide (p.1 = e.2) || decide (p.2 = e.2)) &&
        subHasConflict ts e.1 e.2) = false := by
      cases h : decide (e.1 < e.2) && decide (e.2 < m) &&
        !(M.any fun p ↦ decide (p.1 = e.1) || decide (p.2 = e.1) ||
          decide (p.1 = e.2) || decide (p.2 = e.2)) &&
        subHasConflict ts e.1 e.2 <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hM, fun _ hp ↦ hp, fun hlt hm hconf ↦ ?_⟩
    simp only [decide_eq_true hlt, decide_eq_true hm, hconf, Bool.true_and, Bool.and_true,
      Bool.not_eq_false', List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
    obtain ⟨p, hp, hcase⟩ := hf
    rcases hcase with ((h1 | h2) | h3) | h4
    · exact ⟨p, hp, Or.inl h1⟩
    · exact ⟨p, hp, Or.inr (Or.inl h2)⟩
    · exact ⟨p, hp, Or.inr (Or.inr (Or.inl h3))⟩
    · exact ⟨p, hp, Or.inr (Or.inr (Or.inr h4))⟩

private theorem matchInv_foldl {m : ℕ} {ts : List (List Bool)} :
    ∀ (L : List (ℕ × ℕ)) (M : List (ℕ × ℕ)), MatchInv m ts M →
      MatchInv m ts (L.foldl (conflictMatchStep m ts) M) ∧
        (∀ p ∈ M, p ∈ L.foldl (conflictMatchStep m ts) M) ∧
        (∀ e ∈ L, e.1 < e.2 → e.2 < m → subHasConflict ts e.1 e.2 = true →
          ∃ p ∈ L.foldl (conflictMatchStep m ts) M,
            p.1 = e.1 ∨ p.2 = e.1 ∨ p.1 = e.2 ∨ p.2 = e.2)
  | [], M, hM => ⟨hM, fun _ hp ↦ hp, fun _ he ↦ by simp at he⟩
  | e :: es, M, hM => by
    simp only [List.foldl_cons]
    obtain ⟨hM1, hsub1, hcov1⟩ := matchInv_step hM (e := e)
    obtain ⟨hM2, hsub2, hcov2⟩ := matchInv_foldl es _ hM1
    refine ⟨hM2, fun p hp ↦ hsub2 p (hsub1 p hp), fun x hx hlt hm hconf ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · obtain ⟨p, hp, hhit⟩ := hcov1 hlt hm hconf
      exact ⟨p, hsub2 p hp, hhit⟩
    · exact hcov2 x hx' hlt hm hconf

/-- The endpoints of `approxConflictMatch` form a vertex cover of `conflictGraph (subFinset m ts)`
of size at most `2 * optPenalty m (subFinset m ts)` (under Assumption 1). -/
theorem approxConflictVC_spec {m : ℕ} {ts : List (List Bool)}
    (hA : HasAssumption1 (subFinset m ts)) :
    (∀ u v : Fin m, (conflictGraph (subFinset m ts)).Adj u v →
      u.val ∈ approxConflictVC m ts ∨ v.val ∈ approxConflictVC m ts) ∧
    (approxConflictVC m ts).length ≤ 2 * optPenalty m (subFinset m ts) := by
  set R := subFinset m ts
  set pairs := (List.range m).flatMap fun u ↦ (List.range m).map fun v ↦ (u, v)
  obtain ⟨hinv, _, hcov⟩ := matchInv_foldl (m := m) (ts := ts) pairs [] ⟨by simp, List.Pairwise.nil⟩
  set M := approxConflictMatch m ts
  have hmem_vc : ∀ c : ℕ, c ∈ approxConflictVC m ts ↔ ∃ p ∈ M, p.1 = c ∨ p.2 = c := by
    intro c
    simp only [approxConflictVC, M, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨p, hp, rfl | rfl⟩
      · exact ⟨p, hp, Or.inl rfl⟩
      · exact ⟨p, hp, Or.inr rfl⟩
    · rintro ⟨p, hp, rfl | rfl⟩
      · exact ⟨p, hp, Or.inl rfl⟩
      · exact ⟨p, hp, Or.inr rfl⟩
  constructor
  · -- Vertex cover property
    intro u v hadj
    have hne : u ≠ v := (conflictGraph R).ne_of_adj hadj
    have h3 : HasThreeGametes R u v := ((conflictGraph_adj_iff hA).mp hadj).2
    have h3' : HasThreeGametes R v u := ((conflictGraph_adj_iff hA).mp hadj.symm).2
    rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
    · have hsub : subHasConflict ts u.val v.val = true :=
        subHasConflict_eq_true_iff.mpr ⟨hne.symm, h3⟩
      have hpair : (u.val, v.val) ∈ pairs :=
        List.mem_flatMap.mpr ⟨u.val, List.mem_range.mpr u.isLt,
          List.mem_map.mpr ⟨v.val, List.mem_range.mpr v.isLt, rfl⟩⟩
      obtain ⟨p, hp, hhit⟩ := hcov (u.val, v.val) hpair hlt v.isLt hsub
      rcases hhit with h1 | h2 | h3c | h4
      · exact Or.inl ((hmem_vc _).mpr ⟨p, hp, Or.inl h1⟩)
      · exact Or.inl ((hmem_vc _).mpr ⟨p, hp, Or.inr h2⟩)
      · exact Or.inr ((hmem_vc _).mpr ⟨p, hp, Or.inl h3c⟩)
      · exact Or.inr ((hmem_vc _).mpr ⟨p, hp, Or.inr h4⟩)
    · have hsub : subHasConflict ts v.val u.val = true :=
        subHasConflict_eq_true_iff.mpr ⟨hne, h3'⟩
      have hpair : (v.val, u.val) ∈ pairs :=
        List.mem_flatMap.mpr ⟨v.val, List.mem_range.mpr v.isLt,
          List.mem_map.mpr ⟨u.val, List.mem_range.mpr u.isLt, rfl⟩⟩
      obtain ⟨p, hp, hhit⟩ := hcov (v.val, u.val) hpair hgt u.isLt hsub
      rcases hhit with h1 | h2 | h3c | h4
      · exact Or.inr ((hmem_vc _).mpr ⟨p, hp, Or.inl h1⟩)
      · exact Or.inr ((hmem_vc _).mpr ⟨p, hp, Or.inr h2⟩)
      · exact Or.inl ((hmem_vc _).mpr ⟨p, hp, Or.inl h3c⟩)
      · exact Or.inl ((hmem_vc _).mpr ⟨p, hp, Or.inr h4⟩)
  · -- `2`-approximation size bound via `T.badChars` of an optimal Steiner arborescence `T`.
    obtain ⟨T, hT⟩ := exists_opt_arborescence m R
    have hvc_T : (conflictGraph R).IsVertexCover (T.badChars : Set (Fin m)) :=
      lemma_vc_cg_relation_forward T
    have hbad_le : T.badChars.card ≤ optPenalty m R := by
      rw [optPenalty_eq_sub, ← hT]
      exact obs_param_char_penalty hA T
    have hlen_vc : (approxConflictVC m ts).length = 2 * M.length := by
      simp [approxConflictVC, M, List.length_flatMap, mul_comm]
    -- Every edge in `M` has an endpoint in `T.badChars`, and distinct entries of `M` are disjoint.
    have hM_le : M.length ≤ T.badChars.card := by
      have hhit_M : ∀ i : Fin M.length,
          ∃ c ∈ T.badChars, c.val = (M[i.val]).1 ∨ c.val = (M[i.val]).2 := by
        intro i
        have hpi := hinv.1 M[i.val] (List.getElem_mem i.isLt)
        obtain ⟨hlt, hm, hconf⟩ := hpi
        let u : Fin m := ⟨(M[i.val]).1, lt_trans hlt hm⟩
        let v : Fin m := ⟨(M[i.val]).2, hm⟩
        have hadj : (conflictGraph R).Adj u v := by
          rw [conflictGraph_adj_iff hA]
          obtain ⟨hvu, h3g⟩ := (subHasConflict_eq_true_iff (c := u) (w := v)).mp hconf
          exact ⟨hvu.symm, h3g⟩
        rcases hvc_T hadj with hu | hv
        · exact ⟨u, hu, Or.inl rfl⟩
        · exact ⟨v, hv, Or.inr rfl⟩
      choose f hf_mem hf_eq using hhit_M
      have hinj : Function.Injective f := by
        intro i j heq
        by_contra hne
        have hdisj : (M[i.val]).1 ≠ (M[j.val]).1 ∧ (M[i.val]).1 ≠ (M[j.val]).2 ∧
            (M[i.val]).2 ≠ (M[j.val]).1 ∧ (M[i.val]).2 ≠ (M[j.val]).2 := by
          rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
          · exact (List.pairwise_iff_getElem.mp hinv.2) i.val j.val i.isLt j.isLt hlt
          · have h := (List.pairwise_iff_getElem.mp hinv.2) j.val i.val j.isLt i.isLt hgt
            exact ⟨Ne.symm h.1, Ne.symm h.2.2.1, Ne.symm h.2.1, Ne.symm h.2.2.2⟩
        have hval_eq : (f i).val = (f j).val := congrArg Fin.val heq
        rcases hf_eq i with hi1 | hi2 <;> rcases hf_eq j with hj1 | hj2
        · exact hdisj.1 (hi1.symm.trans (hval_eq.trans hj1))
        · exact hdisj.2.1 (hi1.symm.trans (hval_eq.trans hj2))
        · exact hdisj.2.2.1 (hi2.symm.trans (hval_eq.trans hj1))
        · exact hdisj.2.2.2 (hi2.symm.trans (hval_eq.trans hj2))
      have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) f
        (fun i _ ↦ Finset.mem_coe.mpr (hf_mem i)) (fun i _ j _ h ↦ hinj h)
      simpa using hcard
    omega

/-! ### Conflict-Free Laminar Arborescence and OSE Path Extension -/

/-- Zero out all coordinates belonging to `vc` in a length-`m` bitstring `t`. -/
@[expose] def projBitList (m : ℕ) (vc : List ℕ) (t : List Bool) : List Bool :=
  (List.range m).map fun j ↦ if vc.any (fun c ↦ decide (c = j)) then false else t.getD j false

/-- Support count of coordinate `c` in a deduplicated terminal list `tsI`. -/
@[expose] def coordSupportCount (tsI : List (List Bool)) (c : ℕ) : ℕ :=
  (tsI.filter fun t ↦ t.getD c false).length

/-- Laminar prefix vertex for coordinate `c` in a conflict-free terminal list `tsI`. -/
@[expose] def laminarVertex (m : ℕ) (tsI : List (List Bool)) (c : ℕ) : List Bool :=
  let cc := coordSupportCount tsI c
  (List.range m).map fun w ↦
    (tsI.all fun t ↦ !t.getD c false || t.getD w false) &&
      (decide (cc < coordSupportCount tsI w) ||
        (decide (cc = coordSupportCount tsI w) && decide (w ≤ c)))

/-- All non-zero vertices of the conflict-free laminar arborescence on `tsI`. -/
@[expose] def laminarVerts (m : ℕ) (tsI : List (List Bool)) : List (List Bool) :=
  ((List.range m).filter fun c ↦ decide (0 < coordSupportCount tsI c)).map (laminarVertex m tsI)

/-- Directed OSE path vertices from ancestor `u` to descendant `v` (all non-`u` vertices along
the path, flipping differing coordinates one by one in increasing coordinate order). -/
@[expose] def osePathVertsList (m : ℕ) (u v : List Bool) : List (List Bool) :=
  let diffs := (List.range m).filter fun j ↦ !u.getD j false && v.getD j false
  (diffs.foldl (fun (acc : List Bool × List (List Bool)) j ↦
    let nxt := (List.range m).map fun i ↦ if decide (i = j) then true else acc.1.getD i false
    (nxt, nxt :: acc.2)) (u, [])).2

/-- Executable `(1 + 2 * q_opt)`-approximation algorithm outputting a parent-closed list of
hypercube vertices containing `0^m` and all terminals of `x`. -/
@[expose] def qApproxVerts (x : MSAInstance) : List (List Bool) :=
  let m := x.dim
  let vc := approxConflictVC m x.terminals
  let tsDedup := x.terminals.eraseDupsBy fun a b ↦ decide (a = b)
  let tsI := (tsDedup.map (projBitList m vc)).eraseDupsBy fun a b ↦ decide (a = b)
  zeroBitList m :: (laminarVerts m tsI ++
    tsDedup.flatMap fun t ↦ osePathVertsList m (projBitList m vc t) t)

/-! ### Correctness of `laminarVerts`, `osePathVertsList`, and `qApproxVerts` -/

private theorem laminarVerts_spec {m : ℕ} {tsI : List (List Bool)}
    (hwf : ∀ t ∈ tsI, t.length = m) (hnd : tsI.Nodup)
    (hcf : ∀ c w : Fin m, ¬HasThreeGametes (subFinset m tsI) c w) :
    let V : Finset (QVertex m) :=
      ((zeroBitList m :: laminarVerts m tsI).map (toQVertex m)).toFinset
    zeroVertex m ∈ V ∧
    subFinset m tsI ⊆ V ∧
    V.card ≤ m + 1 ∧
    ∀ v ∈ V, v ≠ zeroVertex m → ∃ u ∈ V, (directedHypercube m).Adj u v := by
  set R := subFinset m tsI
  set V : Finset (QVertex m) := ((zeroBitList m :: laminarVerts m tsI).map (toQVertex m)).toFinset
  have hmem_V : ∀ v, v ∈ V ↔ v = zeroVertex m ∨
      ∃ c : Fin m, 0 < coordSupportCount tsI c.val ∧
        toQVertex m (laminarVertex m tsI c.val) = v := by
    intro v
    simp only [V, laminarVerts, List.mem_toFinset, List.mem_map, List.mem_cons, List.mem_filter,
      List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨bs, rfl | ⟨c, ⟨hc_lt, hc_pos⟩, rfl⟩, rfl⟩
      · exact Or.inl (toQVertex_zeroBitList m)
      · exact Or.inr ⟨⟨c, hc_lt⟩, hc_pos, rfl⟩
    · rintro (rfl | ⟨c, hc_pos, rfl⟩)
      · exact ⟨zeroBitList m, Or.inl rfl, toQVertex_zeroBitList m⟩
      · exact ⟨laminarVertex m tsI c.val, Or.inr ⟨c.val, ⟨c.isLt, hc_pos⟩, rfl⟩, rfl⟩
  -- Support finset `S c = {t ∈ R | t c = true}` has `card = coordSupportCount tsI c.val`.
  let S : Fin m → Finset (QVertex m) := fun c ↦ R.filter fun t ↦ t c = true
  have hcard_S : ∀ c : Fin m, (S c).card = coordSupportCount tsI c.val := by
    intro c
    have hnd_f : ((tsI.filter fun t ↦ t.getD c.val false).map (toQVertex m)).Nodup := by
      refine (hnd.filter _).map_on ?_
      intro a ha b hb heq
      have ha' := (List.mem_filter.mp ha).1
      have hb' := (List.mem_filter.mp hb).1
      rw [← toBitList_toQVertex (hwf a ha'), ← toBitList_toQVertex (hwf b hb'), heq]
    have hset : S c = ((tsI.filter fun t ↦ t.getD c.val false).map (toQVertex m)).toFinset := by
      ext v
      simp only [S, R, Finset.mem_filter, mem_subFinset_iff, List.mem_toFinset, List.mem_map,
        List.mem_filter]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, htc⟩; exact ⟨t, ⟨ht, htc⟩, rfl⟩
      · rintro ⟨t, ⟨ht, htc⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, htc⟩
    rw [hset, List.toFinset_card_of_nodup hnd_f, List.length_map, coordSupportCount]
  have hsub_iff : ∀ c w : Fin m,
      (tsI.all fun t ↦ !t.getD c.val false || t.getD w.val false) = true ↔ S c ⊆ S w := by
    intro c w
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Finset.subset_iff, S,
      Finset.mem_filter, R, mem_subFinset_iff]
    constructor
    · rintro h v ⟨⟨t, ht, rfl⟩, htc⟩
      refine ⟨⟨t, ht, rfl⟩, ?_⟩
      rcases h t ht with h0 | h1
      · exact absurd (h0.symm.trans htc) (by decide)
      · exact h1
    · intro h t ht
      cases htc : t.getD c.val false
      · exact Or.inl rfl
      · exact Or.inr (h ⟨⟨t, ht, rfl⟩, htc⟩).2
  -- Total linear order `leOrd c w` on `Fin m`: `|S w| > |S c|` or (`|S w| = |S c|` and `w ≤ c`),
  -- i.e. `w` precedes `c` in `(|S| descending, index ascending)`.
  let leOrd : Fin m → Fin m → Prop := fun w c ↦
    (S c).card < (S w).card ∨ ((S c).card = (S w).card ∧ w.val ≤ c.val)
  have hleOrd_total : ∀ a b : Fin m, leOrd a b ∨ leOrd b a := by
    intro a b; dsimp only [leOrd]; omega
  have hleOrd_antisymm : ∀ {a b : Fin m}, leOrd a b → leOrd b a → a = b := by
    intro a b h1 h2; dsimp only [leOrd] at h1 h2; exact Fin.ext (by omega)
  have hleOrd_trans : ∀ {a b c : Fin m}, leOrd a b → leOrd b c → leOrd a c := by
    intro a b c h1 h2; dsimp only [leOrd] at h1 h2 ⊢; omega
  -- Laminarity: if `S a ∩ S b` is nonempty and `leOrd b a`, then `S a ⊆ S b`!
  have hlaminar : ∀ {a b : Fin m}, (∃ t ∈ S a, t ∈ S b) → leOrd b a → S a ⊆ S b := by
    intro a b ⟨t11, h11a, h11b⟩ hord
    by_contra hnsub
    obtain ⟨t10, h10a, h10nb⟩ := Finset.not_subset.mp hnsub
    have hcard_le : (S a).card ≤ (S b).card := by dsimp only [leOrd] at hord; omega
    -- Since `t10 ∈ S a \ S b` and `|S a| ≤ |S b|`, `S b` cannot be a subset of `S a`.
    have hnsub2 : ¬ (S b ⊆ S a) := by
      intro hba
      have hss : S b ⊂ S a := Finset.ssubset_iff_subset_ne.mpr ⟨hba, fun heq ↦ h10nb (heq ▸ h10a)⟩
      have := Finset.card_lt_card hss
      omega
    obtain ⟨t01, h01b, h01na⟩ := Finset.not_subset.mp hnsub2
    have ht11R : t11 ∈ R := (Finset.mem_filter.mp h11a).1
    have ht10R : t10 ∈ R := (Finset.mem_filter.mp h10a).1
    have ht01R : t01 ∈ R := (Finset.mem_filter.mp h01b).1
    have h01a_f : t01 a = false := by
      cases h : t01 a
      · rfl
      · exact absurd (Finset.mem_filter.mpr ⟨ht01R, h⟩) h01na
    have h10b_f : t10 b = false := by
      cases h : t10 b
      · rfl
      · exact absurd (Finset.mem_filter.mpr ⟨ht10R, h⟩) h10nb
    exact hcf a b ⟨⟨t01, ht01R, h01a_f, (Finset.mem_filter.mp h01b).2⟩,
      ⟨t10, ht10R, (Finset.mem_filter.mp h10a).2, h10b_f⟩,
      ⟨t11, ht11R, (Finset.mem_filter.mp h11a).2, (Finset.mem_filter.mp h11b).2⟩⟩
  -- Explicit formula for `toQVertex m (laminarVertex m tsI c.val) w`.
  have hlam_apply : ∀ (c w : Fin m),
      toQVertex m (laminarVertex m tsI c.val) w = true ↔ S c ⊆ S w ∧ leOrd w c := by
    intro c w
    rw [toQVertex_apply, laminarVertex, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range w.isLt, Option.map_some, Option.getD_some]
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hsub_iff, ← hcard_S]
    rfl
  -- Helper: any nonempty `Finset (Fin m)` has a unique `leOrd`-maximum element.
  have exists_max_ord : ∀ (A : Finset (Fin m)), A.Nonempty →
      ∃ c ∈ A, ∀ w ∈ A, leOrd w c := by
    intro A hAne
    induction A using Finset.induction with
    | empty => simp at hAne
    | @insert a s has ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨c, hc, hmax⟩ := ih hs
        rcases hleOrd_total a c with hac | hca
        · refine ⟨c, Finset.mem_insert_of_mem hc, fun w hw ↦ ?_⟩
          rcases Finset.mem_insert.mp hw with rfl | hws
          · exact hac
          · exact hmax w hws
        · refine ⟨a, Finset.mem_insert_self _ _, fun w hw ↦ ?_⟩
          rcases Finset.mem_insert.mp hw with rfl | hws
          · exact Or.inr ⟨rfl, le_refl _⟩
          · exact hleOrd_trans (hmax w hws) hca
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        exact ⟨a, Finset.mem_singleton_self a, fun w hw ↦ by
          rw [Finset.mem_singleton.mp hw]; exact Or.inr ⟨rfl, le_refl _⟩⟩
  refine ⟨(hmem_V _).mpr (Or.inl rfl), ?_, ?_, ?_⟩
  · -- `R ⊆ V`: every non-zero `t ∈ R` equals `laminarVertex c*` for the `leOrd`-max `1`-bit `c*`.
    intro t htR
    by_cases ht0 : t = zeroVertex m
    · exact (hmem_V t).mpr (Or.inl ht0)
    · have hones_ne : (Finset.univ.filter fun w : Fin m ↦ t w = true).Nonempty := by
        by_contra hmt
        rw [Finset.not_nonempty_iff_eq_empty] at hmt
        apply ht0; funext w
        cases h : t w
        · rfl
        · have : w ∈ Finset.univ.filter (fun w : Fin m ↦ t w = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩
          rw [hmt] at this; simp at this
      obtain ⟨c, hc, hmax⟩ := exists_max_ord _ hones_ne
      have htc : t c = true := (Finset.mem_filter.mp hc).2
      have hc_pos : 0 < coordSupportCount tsI c.val := by
        rw [← hcard_S]
        exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htR, htc⟩⟩
      refine (hmem_V t).mpr (Or.inr ⟨c, hc_pos, funext fun w ↦ ?_⟩)
      apply Bool.eq_iff_iff.mpr
      rw [hlam_apply c w]
      constructor
      · rintro ⟨hsub, _⟩
        exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨htR, htc⟩))).2
      · intro htw
        have hw_mem : w ∈ Finset.univ.filter (fun j : Fin m ↦ t j = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ w, htw⟩
        have hord := hmax w hw_mem
        exact ⟨hlaminar ⟨t, Finset.mem_filter.mpr ⟨htR, htc⟩,
          Finset.mem_filter.mpr ⟨htR, htw⟩⟩ hord, hord⟩
  · -- `V.card ≤ m + 1`
    calc V.card ≤ ((zeroBitList m :: laminarVerts m tsI).map (toQVertex m)).length :=
          List.toFinset_card_le _
      _ = 1 + (laminarVerts m tsI).length := by simp [add_comm]
      _ ≤ 1 + m := Nat.add_le_add_left
          (by simpa [laminarVerts] using List.length_filter_le _ (List.range m)) 1
      _ = m + 1 := add_comm 1 m
  · -- Parent-closed: flipping `c` off in `laminarVertex c` yields `0^m` or `laminarVertex w*`.
    intro v hv hne0
    rcases (hmem_V v).mp hv with rfl | ⟨c, hc_pos, rfl⟩
    · exact absurd rfl hne0
    · set vc := toQVertex m (laminarVertex m tsI c.val)
      have hvc_c : vc c = true :=
        (hlam_apply c c).mpr ⟨Finset.Subset.refl _, Or.inr ⟨rfl, le_refl _⟩⟩
      let u : QVertex m := Function.update vc c false
      have hadj : (directedHypercube m).Adj u vc := by
        rw [directedHypercube_adj_iff_exists_update]
        refine ⟨c, by simp [u], funext fun j ↦ ?_⟩
        by_cases hjc : j = c
        · subst hjc; simp [hvc_c]
        · simp [u, hjc]
      refine ⟨u, ?_, hadj⟩
      by_cases hu0 : u = zeroVertex m
      · exact (hmem_V u).mpr (Or.inl hu0)
      · have hones_ne : (Finset.univ.filter fun w : Fin m ↦ u w = true).Nonempty := by
          by_contra hmt
          rw [Finset.not_nonempty_iff_eq_empty] at hmt
          apply hu0; funext w
          cases h : u w
          · rfl
          · have : w ∈ Finset.univ.filter (fun w : Fin m ↦ u w = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩
            rw [hmt] at this; simp at this
        obtain ⟨wstar, hwstar, hmax⟩ := exists_max_ord _ hones_ne
        have hustar : u wstar = true := (Finset.mem_filter.mp hwstar).2
        have hne_wc : wstar ≠ c := by
          intro h; subst h; simp [u] at hustar
        have hvc_wstar : vc wstar = true := by simpa [u, hne_wc] using hustar
        obtain ⟨hSc_sub, hord_wc⟩ := (hlam_apply c wstar).mp hvc_wstar
        have hSc_ne : (S c).Nonempty := Finset.card_pos.mp (by rw [hcard_S]; exact hc_pos)
        obtain ⟨t₀, ht₀c⟩ := hSc_ne
        have hwstar_pos : 0 < coordSupportCount tsI wstar.val := by
          rw [← hcard_S]; exact Finset.card_pos.mpr ⟨t₀, hSc_sub ht₀c⟩
        refine (hmem_V u).mpr (Or.inr ⟨wstar, hwstar_pos, funext fun w ↦ ?_⟩)
        apply Bool.eq_iff_iff.mpr
        rw [hlam_apply wstar w]
        constructor
        · rintro ⟨hSw_sub, hord_ww⟩
          have hne_c : w ≠ c := by
            intro h; subst h
            exact hne_wc (hleOrd_antisymm hord_wc hord_ww)
          have hvc_w : vc w = true :=
            (hlam_apply c w).mpr ⟨hSc_sub.trans hSw_sub, hleOrd_trans hord_ww hord_wc⟩
          simpa [u, hne_c] using hvc_w
        · intro huw
          have hne_c : w ≠ c := by intro h; subst h; simp [u] at huw
          have hvc_w : vc w = true := by simpa [u, hne_c] using huw
          obtain ⟨hSc_w, _⟩ := (hlam_apply c w).mp hvc_w
          have hord_ww := hmax w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, huw⟩)
          exact ⟨hlaminar ⟨t₀, hSc_sub ht₀c, hSc_w ht₀c⟩ hord_ww, hord_ww⟩

/-- Exact specification of `osePathVertsList`: if `u` is an ancestor of `v` (both length `m`),
every returned vertex has length `m`, the list has length `hammingDist u v`,
contains `v` (whenever `u ≠ v`), and every vertex has a parent in `u :: osePathVertsList m u v`. -/
theorem osePathVertsList_spec {m : ℕ} {u v : List Bool}
    (hu : u.length = m) (hv : v.length = m) (hanc : IsAncestor (toQVertex m u) (toQVertex m v)) :
    (osePathVertsList m u v).length = hammingDist (toQVertex m u) (toQVertex m v) ∧
    (∀ w ∈ osePathVertsList m u v, w.length = m) ∧
    (toQVertex m u ≠ toQVertex m v → v ∈ osePathVertsList m u v) ∧
    (∀ w ∈ osePathVertsList m u v,
      ∃ p ∈ u :: osePathVertsList m u v,
        (directedHypercube m).Adj (toQVertex m p) (toQVertex m w)) := by
  unfold osePathVertsList
  set diffs := (List.range m).filter fun j ↦ !u.getD j false && v.getD j false
  -- Generalize the foldl over any nodup list `ds` of coordinates `< m` where `cur` is `false`.
  have hfold : ∀ (ds : List ℕ) (cur : List Bool) (acc : List (List Bool)),
      cur.length = m →
      ds.Nodup →
      (∀ j ∈ ds, j < m ∧ cur.getD j false = false) →
      (∀ w ∈ acc, w.length = m) →
      (∀ w ∈ acc, ∃ p ∈ u :: acc, (directedHypercube m).Adj (toQVertex m p) (toQVertex m w)) →
      (cur ∈ u :: acc) →
      let res := ds.foldl (fun (a : List Bool × List (List Bool)) j ↦
        let nxt := (List.range m).map fun i ↦ if decide (i = j) then true else a.1.getD i false
        (nxt, nxt :: a.2)) (cur, acc)
      res.2.length = acc.length + ds.length ∧
      res.1.length = m ∧
      (∀ i < m, res.1.getD i false = (cur.getD i false || decide (i ∈ ds))) ∧
      (∀ w ∈ res.2, w.length = m) ∧
      (ds ≠ [] → res.1 ∈ res.2) ∧
      (∀ w ∈ res.2, ∃ p ∈ u :: res.2,
        (directedHypercube m).Adj (toQVertex m p) (toQVertex m w)) := by
    intro ds
    induction ds with
    | nil =>
      intro cur acc hcur _ _ hacc_len hacc_par _
      refine ⟨by simp, hcur, fun i _ ↦ by simp, hacc_len, fun h ↦ absurd rfl h, hacc_par⟩
    | cons j js ih =>
      intro cur acc hcur hnd hds hacc_len hacc_par hcur_mem
      obtain ⟨hj_not_js, hjs_nd⟩ := List.nodup_cons.mp hnd
      obtain ⟨hj_lt, hj_f⟩ := hds j List.mem_cons_self
      let nxt := (List.range m).map fun i ↦ if decide (i = j) then true else cur.getD i false
      have hnxt_len : nxt.length = m := by simp [nxt]
      have hnxt_get : ∀ i < m, nxt.getD i false = if i = j then true else cur.getD i false := by
        intro i hi
        simp [nxt, List.getD_eq_getElem?_getD, hi]
      have hadj : (directedHypercube m).Adj (toQVertex m cur) (toQVertex m nxt) := by
        rw [directedHypercube_adj_iff_exists_update]
        refine ⟨⟨j, hj_lt⟩, hj_f, funext fun i ↦ ?_⟩
        by_cases hij : i = ⟨j, hj_lt⟩
        · subst hij
          change nxt.getD j false = Function.update (toQVertex m cur) ⟨j, hj_lt⟩ true ⟨j, hj_lt⟩
          rw [Function.update_self, hnxt_get j hj_lt]
          simp
        · have hne : i.val ≠ j := fun h ↦ hij (Fin.ext h)
          change nxt.getD i.val false = Function.update (toQVertex m cur) ⟨j, hj_lt⟩ true i
          rw [Function.update_of_ne hij, hnxt_get i.val i.isLt, ite_eq_right (fun h ↦ absurd h hne)]
          rfl
      have hjs_spec : ∀ k ∈ js, k < m ∧ nxt.getD k false = false := by
        intro k hk
        obtain ⟨hk_lt, hk_f⟩ := hds k (List.mem_cons_of_mem _ hk)
        have hne : k ≠ j := fun h ↦ hj_not_js (h ▸ hk)
        refine ⟨hk_lt, ?_⟩
        rw [hnxt_get k hk_lt, ite_eq_right (fun h ↦ absurd h hne), hk_f]
      have hpar' : ∀ w ∈ nxt :: acc,
          ∃ p ∈ u :: nxt :: acc, (directedHypercube m).Adj (toQVertex m p) (toQVertex m w) := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · refine ⟨cur, ?_, hadj⟩
          rcases List.mem_cons.mp hcur_mem with rfl | hcur'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hcur')
        · obtain ⟨p, hp, hp_adj⟩ := hacc_par w hw'
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact ⟨p, List.mem_cons_self, hp_adj⟩
          · exact ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp'), hp_adj⟩
      have hlen' : ∀ w ∈ nxt :: acc, w.length = m := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hnxt_len
        · exact hacc_len w hw'
      have hsub := ih nxt (nxt :: acc) hnxt_len hjs_nd hjs_spec hlen' hpar'
        (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [List.foldl_cons]
      refine ⟨by have h := hsub.1; dsimp only [nxt, List.length_cons] at h ⊢; omega,
        hsub.2.1, fun i hi ↦ ?_, hsub.2.2.2.1, fun _ ↦ ?_, hsub.2.2.2.2.2⟩
      · rw [hsub.2.2.1 i hi, hnxt_get i hi]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      · cases js with
        | nil => exact List.mem_cons_self
        | cons _ _ => exact hsub.2.2.2.2.1 (List.cons_ne_nil _ _)
  have hdiffs_nd : diffs.Nodup := (List.nodup_range).filter _
  have hdiffs_spec : ∀ j ∈ diffs, j < m ∧ u.getD j false = false := by
    intro j hj
    obtain ⟨hj_r, hj_p⟩ := List.mem_filter.mp hj
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hj_p
    exact ⟨List.mem_range.mp hj_r, hj_p.1⟩
  have hdiffs_len : diffs.length = hammingDist (toQVertex m u) (toQVertex m v) := by
    have hmap : List.range m = (List.finRange m).map Fin.val :=
      List.ext_getElem (by simp) fun i hi _ ↦ by simp
    dsimp only [diffs]
    rw [hmap, List.filter_map, List.length_map]
    have hnd := (List.nodup_finRange m).filter
      ((fun j ↦ !u.getD j false && v.getD j false) ∘ Fin.val)
    rw [← List.toFinset_card_of_nodup hnd, hammingDist]
    congr 1; ext j
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Function.comp_apply, Bool.and_eq_true, Bool.not_eq_true', Finset.mem_filter, Finset.mem_univ]
    constructor
    · rintro ⟨h0, h1⟩
      change u.getD j.val false ≠ v.getD j.val false
      rw [h0, h1]; decide
    · intro hne
      cases hu_j : u.getD j.val false
      · cases hv_j : v.getD j.val false
        · exfalso; apply hne
          change u.getD j.val false = v.getD j.val false
          rw [hu_j, hv_j]
        · exact ⟨rfl, rfl⟩
      · have hv_j := hanc j hu_j
        exfalso; apply hne
        change u.getD j.val false = v.getD j.val false
        rw [hu_j]; exact hv_j.symm
  have hres := hfold diffs u [] hu hdiffs_nd hdiffs_spec (by simp) (by simp) List.mem_cons_self
  refine ⟨by simpa [hdiffs_len] using hres.1, hres.2.2.2.1, fun hne ↦ ?_, hres.2.2.2.2.2⟩
  have hdiffs_ne : diffs ≠ [] := by
    intro hnil
    have hd0 : hammingDist (toQVertex m u) (toQVertex m v) = 0 := by
      rw [← hdiffs_len, hnil]; rfl
    exact hne ((hammingDist_eq_zero).mp hd0)
  have heq_v : (diffs.foldl (fun (a : List Bool × List (List Bool)) j ↦
      let nxt := (List.range m).map fun i ↦ if decide (i = j) then true else a.1.getD i false
      (nxt, nxt :: a.2)) (u, [])).1 = v := by
    refine List.ext_getElem (by rw [hres.2.1, hv]) fun i hi _ ↦ ?_
    have hi_m : i < m := by rw [← hres.2.1]; exact hi
    have hget_eq : ∀ (l : List Bool) (hl : i < l.length), l.getD i false = l[i]'hl := fun l hl ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    have hg := hres.2.2.1 i hi_m
    rw [hget_eq _ hi, hget_eq u (by rw [hu]; exact hi_m)] at hg
    rw [hg]
    by_cases hmem : i ∈ diffs
    · simp only [hmem, decide_true, Bool.or_true]
      have hp := (List.mem_filter.mp hmem).2
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      rw [hget_eq v (by rw [hv]; exact hi_m)] at hp
      exact hp.2.symm
    · simp only [hmem, decide_false, Bool.or_false]
      cases hu_i : u[i]'(by rw [hu]; exact hi_m)
      · cases hv_i : v[i]'(by rw [hv]; exact hi_m)
        · rfl
        · exfalso; apply hmem
          refine List.mem_filter.mpr ⟨List.mem_range.mpr hi_m, ?_⟩
          rw [Bool.and_eq_true, Bool.not_eq_true',
            hget_eq u (by rw [hu]; exact hi_m), hget_eq v (by rw [hv]; exact hi_m), hu_i, hv_i]
          exact ⟨rfl, rfl⟩
      · have hanc_i : v.getD i false = true := hanc ⟨i, hi_m⟩ (by
          change u.getD i false = true; rw [hget_eq u (by rw [hu]; exact hi_m)]; exact hu_i)
        rw [hget_eq v (by rw [hv]; exact hi_m)] at hanc_i
        exact hanc_i.symm
  rw [← heq_v]
  exact hres.2.2.2.2.1 hdiffs_ne

/-- **Correctness and `(1 + 2 * q_opt)` Approximation Ratio of `qApproxVerts`**: on any well-formed
Assumption-1 instance `x`, `qApproxVerts x` induces a valid Steiner arborescence of cost at most
`(1 + 2 * optPenalty m R) * optCost m R`. -/
theorem qApproxVerts_spec {x : MSAInstance}
    (hwf : ∀ t ∈ x.terminals, t.length = x.dim)
    (hA : HasAssumption1 (toTerminalFinset x)) :
    let m := x.dim
    let R := toTerminalFinset x
    let V : Finset (QVertex m) := ((qApproxVerts x).map (toQVertex m)).toFinset
    zeroVertex m ∈ V ∧
    R ⊆ V ∧
    (∀ v ∈ V, v ≠ zeroVertex m → ∃ u ∈ V, (directedHypercube m).Adj u v) ∧
    V.card - 1 ≤ (1 + 2 * optPenalty m R) * optCost m R ∧
    ∃ T : SteinerArborescence m (zeroVertex m) R,
      T.cost ≤ (1 + 2 * optPenalty m R) * optCost m R := by
  set m := x.dim
  set R := toTerminalFinset x
  set vc := approxConflictVC m x.terminals
  set tsDedup := x.terminals.eraseDupsBy fun a b ↦ decide (a = b)
  set tsI := (tsDedup.map (projBitList m vc)).eraseDupsBy fun a b ↦ decide (a = b)
  have hR_eq : subFinset m x.terminals = R := subFinset_eq_toTerminalFinset x
  obtain ⟨hvc_cov, hvc_len⟩ := approxConflictVC_spec (m := m) (ts := x.terminals) (hR_eq.symm ▸ hA)
  rw [hR_eq] at hvc_cov hvc_len
  have hdedup_wf : ∀ t ∈ tsDedup, t.length = m := fun t ht ↦ hwf t (List.mem_eraseDupsBy_eq.mp ht)
  have htsI_wf : ∀ t ∈ tsI, t.length = m := by
    intro t ht
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp ht)
    simp [projBitList]
  have htsI_nd : tsI.Nodup := List.nodup_eraseDupsBy_eq _
  have hproj_apply : ∀ (t : List Bool) (j : Fin m),
      toQVertex m (projBitList m vc t) j =
        if j.val ∈ vc then false else toQVertex m t j := by
    intro t j
    simp only [toQVertex_apply, projBitList, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range j.isLt, Option.map_some, Option.getD_some]
    by_cases hj : j.val ∈ vc
    · have hany : vc.any (fun c ↦ decide (c = j.val)) = true :=
        List.any_eq_true.mpr ⟨j.val, hj, decide_eq_true rfl⟩
      simp [hj, hany]
    · have hany : vc.any (fun c ↦ decide (c = j.val)) = false := by
        rw [List.any_eq_false]; intro c hc
        simp only [decide_eq_true_eq]; exact fun heq ↦ hj (heq ▸ hc)
      simp [hj, hany]
  -- `tsI` is conflict-free because `vc` is a vertex cover of `conflictGraph R`!
  have hcf : ∀ c w : Fin m, ¬HasThreeGametes (subFinset m tsI) c w := by
    intro c w h3
    by_cases hne : c = w
    · subst hne
      obtain ⟨⟨t, _, h0, h1⟩, _, _⟩ := h3
      exact Bool.noConfusion (h0.symm.trans h1)
    · have hmem_tsI : ∀ v ∈ subFinset m tsI, ∃ t ∈ tsDedup,
          toQVertex m (projBitList m vc t) = v := by
        intro v hv
        obtain ⟨bs, hbs, rfl⟩ := mem_subFinset_iff.mp hv
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_eraseDupsBy_eq.mp hbs)
        exact ⟨t, ht, rfl⟩
      obtain ⟨⟨v01, hv01, h01c, h01w⟩, ⟨v10, hv10, h10c, h10w⟩, ⟨v11, hv11, h11c, h11w⟩⟩ := h3
      obtain ⟨t01, ht01, rfl⟩ := hmem_tsI v01 hv01
      obtain ⟨t10, ht10, rfl⟩ := hmem_tsI v10 hv10
      obtain ⟨t11, ht11, rfl⟩ := hmem_tsI v11 hv11
      rw [hproj_apply] at h11c h11w
      have hc_not : c.val ∉ vc := by
        intro hc; simp [hc] at h11c
      have hw_not : w.val ∉ vc := by
        intro hw; simp [hw] at h11w
      rw [hproj_apply, ite_eq_right (fun h ↦ absurd h hc_not)] at h01c h10c
      rw [hproj_apply, ite_eq_right (fun h ↦ absurd h hw_not)] at h01w h10w
      simp only [ite_eq_right (fun h ↦ absurd h hc_not)] at h11c
      simp only [ite_eq_right (fun h ↦ absurd h hw_not)] at h11w
      have h3R : HasThreeGametes R c w :=
        ⟨⟨toQVertex m t01,
            List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_eraseDupsBy_eq.mp ht01)),
            h01c, h01w⟩,
         ⟨toQVertex m t10,
            List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_eraseDupsBy_eq.mp ht10)),
            h10c, h10w⟩,
         ⟨toQVertex m t11,
            List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_eraseDupsBy_eq.mp ht11)),
            h11c, h11w⟩⟩
      have hadj : (conflictGraph R).Adj c w := (conflictGraph_adj_iff hA).mpr ⟨hne, h3R⟩
      rcases hvc_cov c w hadj with hc | hw
      · exact hc_not hc
      · exact hw_not hw
  obtain ⟨h0_VI, hRI_sub_VI, hVI_card, hVI_par⟩ := laminarVerts_spec htsI_wf htsI_nd hcf
  set VI : Finset (QVertex m) := ((zeroBitList m :: laminarVerts m tsI).map (toQVertex m)).toFinset
  set V : Finset (QVertex m) := ((qApproxVerts x).map (toQVertex m)).toFinset
  have hVI_sub_V : VI ⊆ V := by
    intro v hv
    simp only [VI, V, qApproxVerts, List.mem_toFinset, List.mem_map, List.mem_cons,
      List.mem_append] at hv ⊢
    obtain ⟨bs, rfl | hbs, rfl⟩ := hv
    · exact ⟨zeroBitList m, Or.inl rfl, rfl⟩
    · exact ⟨bs, Or.inr (Or.inl hbs), rfl⟩
  have hanc_proj : ∀ t : List Bool,
      IsAncestor (toQVertex m (projBitList m vc t)) (toQVertex m t) := by
    intro t j hj
    rw [hproj_apply] at hj
    by_cases hvc_j : j.val ∈ vc
    · simp [hvc_j] at hj
    · simpa [hvc_j] using hj
  have hproj_dist : ∀ t : List Bool,
      hammingDist (toQVertex m (projBitList m vc t)) (toQVertex m t) ≤ vc.length := by
    intro t
    rw [hammingDist]
    have hsub : (Finset.univ.filter fun j : Fin m ↦
        toQVertex m (projBitList m vc t) j ≠ toQVertex m t j) ⊆
        (vc.filter fun x ↦ decide (x < m)).toFinset.attach.image fun j ↦
          ⟨j.1, by simpa using (List.mem_filter.mp (List.mem_toFinset.mp j.2)).2⟩ := by
      intro j hj
      have hne := (Finset.mem_filter.mp hj).2
      rw [hproj_apply] at hne
      have hjvc : j.val ∈ vc := by
        by_contra hnot; simp [hnot] at hne
      refine Finset.mem_image.mpr ⟨⟨j.val, List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨hjvc, decide_eq_true j.isLt⟩)⟩, Finset.mem_attach _ _, rfl⟩
    calc (Finset.univ.filter fun j : Fin m ↦
            toQVertex m (projBitList m vc t) j ≠ toQVertex m t j).card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ (vc.filter (· < m)).toFinset.card := Finset.card_image_le.trans (by simp)
      _ ≤ (vc.filter (· < m)).length := List.toFinset_card_le _
      _ ≤ vc.length := List.length_filter_le _ _
  have h0_V : zeroVertex m ∈ V := hVI_sub_V h0_VI
  have hR_sub_V : R ⊆ V := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have htD : t ∈ tsDedup := List.mem_eraseDupsBy_eq.mpr ht
    have hproj_mem : toQVertex m (projBitList m vc t) ∈ VI :=
      hRI_sub_VI (mem_subFinset_iff.mpr ⟨projBitList m vc t,
        List.mem_eraseDupsBy_eq.mpr (List.mem_map_of_mem htD), rfl⟩)
    by_cases heq : toQVertex m (projBitList m vc t) = toQVertex m t
    · exact hVI_sub_V (heq ▸ hproj_mem)
    · have hose := (osePathVertsList_spec (by simp [projBitList]) (hdedup_wf t htD)
        (hanc_proj t)).2.2.1 heq
      simp only [V, qApproxVerts, List.mem_toFinset, List.mem_map, List.mem_cons,
        List.mem_append, List.mem_flatMap]
      exact ⟨t, Or.inr (Or.inr ⟨t, htD, hose⟩), rfl⟩
  have hV_par : ∀ v ∈ V, v ≠ zeroVertex m → ∃ u ∈ V, (directedHypercube m).Adj u v := by
    intro v hv hne0
    simp only [V, qApproxVerts, List.mem_toFinset, List.mem_map, List.mem_cons,
      List.mem_append, List.mem_flatMap] at hv
    obtain ⟨bs, hbs, rfl⟩ := hv
    rcases hbs with rfl | hbs_lam | ⟨t, htD, hbs_ose⟩
    · exact absurd (toQVertex_zeroBitList m) hne0
    · have hvI : toQVertex m bs ∈ VI :=
        List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_cons_of_mem _ hbs_lam))
      obtain ⟨u, huI, hadj⟩ := hVI_par _ hvI hne0
      exact ⟨u, hVI_sub_V huI, hadj⟩
    · obtain ⟨p, hp, hadj⟩ := (osePathVertsList_spec (by simp [projBitList]) (hdedup_wf t htD)
        (hanc_proj t)).2.2.2 bs hbs_ose
      refine ⟨toQVertex m p, ?_, hadj⟩
      rcases List.mem_cons.mp hp with rfl | hp_ose
      · exact hVI_sub_V (hRI_sub_VI (mem_subFinset_iff.mpr ⟨projBitList m vc t,
          List.mem_eraseDupsBy_eq.mpr (List.mem_map_of_mem htD), rfl⟩))
      · simp only [V, qApproxVerts, List.mem_toFinset, List.mem_map, List.mem_cons,
          List.mem_append, List.mem_flatMap]
        exact ⟨p, Or.inr (Or.inr ⟨t, htD, hp_ose⟩), rfl⟩
  -- Size bound: `V.card ≤ VI.card + |R \ {0^m}| * vc.length`.
  have hV_card : V.card - 1 ≤ (1 + 2 * optPenalty m R) * optCost m R := by
    have hV_union : V = VI ∪ ((tsDedup.flatMap fun t ↦
        osePathVertsList m (projBitList m vc t) t).map (toQVertex m)).toFinset := by
      ext v
      simp only [V, VI, qApproxVerts, Finset.mem_union, List.mem_toFinset, List.mem_map,
        List.mem_cons, List.mem_append]
      constructor
      · rintro ⟨bs, rfl | hlam | hose, rfl⟩
        · exact Or.inl ⟨zeroBitList m, Or.inl rfl, rfl⟩
        · exact Or.inl ⟨bs, Or.inr hlam, rfl⟩
        · exact Or.inr ⟨bs, hose, rfl⟩
      · rintro (⟨bs, rfl | hlam, rfl⟩ | ⟨bs, hose, rfl⟩)
        · exact ⟨zeroBitList m, Or.inl rfl, rfl⟩
        · exact ⟨bs, Or.inr (Or.inl hlam), rfl⟩
        · exact ⟨bs, Or.inr (Or.inr hose), rfl⟩
    have hflat_le : (tsDedup.flatMap fun t ↦
        osePathVertsList m (projBitList m vc t) t).length ≤
        (R.erase (zeroVertex m)).card * vc.length := by
      have htsD_nd : (tsDedup.map (toQVertex m)).Nodup := by
        refine (List.nodup_eraseDupsBy_eq x.terminals).map_on ?_
        intro a ha b hb heq
        rw [← toBitList_toQVertex (hdedup_wf a ha), ← toBitList_toQVertex (hdedup_wf b hb), heq]
      have htsD_nz_card : (tsDedup.filter fun t ↦ decide (toQVertex m t ≠ zeroVertex m)).length =
          (R.erase (zeroVertex m)).card := by
        have hnd' : ((tsDedup.filter fun t ↦ decide (toQVertex m t ≠ zeroVertex m)).map
            (toQVertex m)).Nodup := by
          refine ((List.nodup_eraseDupsBy_eq x.terminals).filter _).map_on ?_
          intro a ha b hb heq
          have ha' := (List.mem_filter.mp ha).1
          have hb' := (List.mem_filter.mp hb).1
          rw [← toBitList_toQVertex (hdedup_wf a ha'), ← toBitList_toQVertex (hdedup_wf b hb'), heq]
        have hset : R.erase (zeroVertex m) =
            ((tsDedup.filter fun t ↦ decide (toQVertex m t ≠ zeroVertex m)).map
              (toQVertex m)).toFinset := by
          ext v
          simp only [Finset.mem_erase, R, mem_toTerminalFinset_iff, List.mem_toFinset, List.mem_map,
            List.mem_filter, decide_eq_true_eq, tsDedup, List.mem_eraseDupsBy_eq]
          constructor
          · rintro ⟨hne, t, ht, rfl⟩; exact ⟨t, ⟨ht, hne⟩, rfl⟩
          · rintro ⟨t, ⟨ht, hne⟩, rfl⟩; exact ⟨hne, t, ht, rfl⟩
        rw [hset, List.toFinset_card_of_nodup hnd', List.length_map]
      rw [List.length_flatMap, ← htsD_nz_card]
      -- Each `t` with `toQVertex m t = 0^m` adds `0`; each other `t` adds `≤ vc.length`.
      have hsum_le : ∀ (l : List (List Bool)),
          (l.map fun t ↦ (osePathVertsList m (projBitList m vc t) t).length).sum ≤
            (l.filter fun t ↦ decide (toQVertex m t ≠ zeroVertex m)).length * vc.length := by
        intro l
        induction l with
        | nil => simp
        | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases ht0 : toQVertex m t = zeroVertex m
          · have hdist0 : (osePathVertsList m (projBitList m vc t) t).length = 0 := by
              have hle : hammingDist (toQVertex m (projBitList m vc t)) (toQVertex m t) = 0 := by
                rw [hammingDist_eq_zero]; funext j
                rw [hproj_apply, ht0, zeroVertex_apply]; split_ifs <;> rfl
              have heq_l : (osePathVertsList m (projBitList m vc t) t).length =
                  ((List.range m).filter fun j ↦
                    !(projBitList m vc t).getD j false && t.getD j false).length := by
                have hgen : ∀ (ds : List ℕ) (cur : List Bool) (acc : List (List Bool)),
                    (ds.foldl (fun (a : List Bool × List (List Bool)) j ↦
                      let nxt := (List.range m).map fun i ↦
                        if decide (i = j) then true else a.1.getD i false
                      (nxt, nxt :: a.2)) (cur, acc)).2.length = acc.length + ds.length := by
                  intro ds; induction ds with
                  | nil => intro _ _; simp
                  | cons j js ih2 =>
                    intro cur acc; simp only [List.foldl_cons, ih2, List.length_cons]; omega
                simpa [osePathVertsList] using hgen _ _ []
              rw [heq_l]
              have hmt : ((List.range m).filter fun j ↦
                  !(projBitList m vc t).getD j false && t.getD j false) = [] := by
                rw [List.filter_eq_nil_iff]
                intro j hj
                have hlt := List.mem_range.mp hj
                have ht_f : t.getD j false = false := congrFun ht0 ⟨j, hlt⟩
                rw [Bool.and_eq_true, ht_f]
                simp
              rw [hmt]; rfl
            simp only [ht0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
              hdist0, zero_add]
            exact ih
          · have hbound : (osePathVertsList m (projBitList m vc t) t).length ≤ vc.length := by
              have hgen : ∀ (ds : List ℕ) (cur : List Bool) (acc : List (List Bool)),
                  (ds.foldl (fun (a : List Bool × List (List Bool)) j ↦
                    let nxt := (List.range m).map fun i ↦
                      if decide (i = j) then true else a.1.getD i false
                    (nxt, nxt :: a.2)) (cur, acc)).2.length = acc.length + ds.length := by
                intro ds; induction ds with
                | nil => intro _ _; simp
                | cons j js ih2 =>
                  intro cur acc; simp only [List.foldl_cons, ih2, List.length_cons]; omega
              have hlen1 : (osePathVertsList m (projBitList m vc t) t).length =
                  ((List.range m).filter fun j ↦
                    !(projBitList m vc t).getD j false && t.getD j false).length := by
                simpa [osePathVertsList] using hgen _ _ []
              rw [hlen1]
              have hsub_len : ((List.range m).filter fun j ↦
                  !(projBitList m vc t).getD j false && t.getD j false).length ≤ vc.length := by
                have hmap : List.range m = (List.finRange m).map Fin.val :=
                  List.ext_getElem (by simp) fun i hi _ ↦ by simp
                rw [hmap, List.filter_map, List.length_map]
                have hnd := (List.nodup_finRange m).filter
                  ((fun j ↦ !(projBitList m vc t).getD j false && t.getD j false) ∘ Fin.val)
                rw [← List.toFinset_card_of_nodup hnd]
                have hsub : ((List.finRange m).filter ((fun j ↦
                    !(projBitList m vc t).getD j false && t.getD j false) ∘ Fin.val)).toFinset ⊆
                    Finset.univ.filter fun j : Fin m ↦
                      toQVertex m (projBitList m vc t) j ≠ toQVertex m t j := by
                  intro j hj
                  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
                    Function.comp_apply, Bool.and_eq_true, Bool.not_eq_true'] at hj
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
                  change (projBitList m vc t).getD j.val false ≠ t.getD j.val false
                  rw [hj.1, hj.2]; decide
                exact (Finset.card_le_card hsub).trans (hproj_dist t)
              exact hsub_len
            simp only [decide_eq_true ht0, ↓reduceIte, List.length_cons, Nat.add_mul, one_mul]
            omega
      exact hsum_le tsDedup
    have hcard_le : V.card ≤ m + 1 + (R.erase (zeroVertex m)).card * vc.length := by
      rw [hV_union]
      have h1 := Finset.card_union_le VI (((tsDedup.flatMap fun t ↦
        osePathVertsList m (projBitList m vc t) t).map (toQVertex m)).toFinset)
      have h2 : (((tsDedup.flatMap fun t ↦
          osePathVertsList m (projBitList m vc t) t).map (toQVertex m)).toFinset).card ≤
          (R.erase (zeroVertex m)).card * vc.length := by
        calc _ ≤ ((tsDedup.flatMap fun t ↦
              osePathVertsList m (projBitList m vc t) t).map (toQVertex m)).length :=
              List.toFinset_card_le _
          _ = (tsDedup.flatMap fun t ↦ osePathVertsList m (projBitList m vc t) t).length :=
              List.length_map _
          _ ≤ (R.erase (zeroVertex m)).card * vc.length := hflat_le
      omega
    have hm_le : m ≤ optCost m R := (le_max_right _ _).trans (lemma_optCost hA)
    have hR_le : (R.erase (zeroVertex m)).card ≤ optCost m R := by
      obtain ⟨T, hT⟩ := exists_opt_arborescence m R
      rw [← hT, T.cost_eq_verts_card_sub_one]
      have hsub : R.erase (zeroVertex m) ⊆ T.verts.erase (zeroVertex m) :=
        Finset.erase_subset_erase _ T.terminals_subset
      have hcard_er := Finset.card_erase_of_mem T.root_mem
      have hle := Finset.card_le_card hsub
      omega
    have hmul : (R.erase (zeroVertex m)).card * vc.length ≤
        optCost m R * (2 * optPenalty m R) :=
      Nat.mul_le_mul hR_le hvc_len
    have hring : (1 + 2 * optPenalty m R) * optCost m R =
        optCost m R + optCost m R * (2 * optPenalty m R) := by ring
    omega
  -- Construct the genuine `SteinerArborescence` from the parent-closed vertex set `V`.
  have hT : ∃ T : SteinerArborescence m (zeroVertex m) R, T.cost ≤ V.card - 1 := by
    have hchoose : ∀ v : V, v.1 ≠ zeroVertex m → ∃ u ∈ V, (directedHypercube m).Adj u v.1 :=
      fun v hv ↦ hV_par v.1 v.2 hv
    classical
    let parArcs : Finset (QVertex m × QVertex m) :=
      (V.erase (zeroVertex m)).attach.image fun v ↦
        (Classical.choose (hV_par v.1 (Finset.mem_of_mem_erase v.2) (Finset.ne_of_mem_erase v.2)),
          v.1)
    have hdir : ∀ e ∈ parArcs, (directedHypercube m).Adj e.1 e.2 := by
      intro e he
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      exact (Classical.choose_spec
        (hV_par v.1 (Finset.mem_of_mem_erase v.2) (Finset.ne_of_mem_erase v.2))).2
    have hreach : ∀ v ∈ V, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ parArcs) (zeroVertex m) v := by
      intro v hv
      induction hlev : level v using Nat.strong_induction_on generalizing v with
      | _ k ih =>
        by_cases hv0 : v = zeroVertex m
        · subst hv0; exact Relation.ReflTransGen.refl
        · have hv_er : v ∈ V.erase (zeroVertex m) := Finset.mem_erase.mpr ⟨hv0, hv⟩
          let u := Classical.choose (hV_par v hv hv0)
          have hu_spec := Classical.choose_spec (hV_par v hv hv0)
          have hu_lev : level u < k := by
            have := level_eq_add_one_of_adj hu_spec.2
            dsimp only [u]
            omega
          have hru := ih (level u) hu_lev u hu_spec.1 rfl
          have harc : (u, v) ∈ parArcs :=
            Finset.mem_image.mpr ⟨⟨v, hv_er⟩, Finset.mem_attach _ _, rfl⟩
          exact Relation.ReflTransGen.tail hru harc
    obtain ⟨T, hsub, _⟩ :=
      exists_arborescence_of_arcs parArcs hdir (fun t ht ↦ hreach t (hR_sub_V ht))
    refine ⟨T, ?_⟩
    calc T.cost ≤ parArcs.card := Finset.card_le_card hsub
      _ ≤ (V.erase (zeroVertex m)).attach.card := Finset.card_image_le
      _ = V.card - 1 := by rw [Finset.card_attach, Finset.card_erase_of_mem h0_V]
  obtain ⟨T, hT_le⟩ := hT
  exact ⟨h0_V, hR_sub_V, hV_par, hV_card, T, hT_le.trans hV_card⟩

/-! ### Polynomial-Time Computability of `qApproxVerts` -/

open ComputableInPolyTime in
private theorem computableInPolyTime_approxConflictMatch :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ approxConflictMatch p.1 p.2)
      (encPair encUnary (encList encBits)) (encList (encPair encUnary encUnary)) := by
  unfold approxConflictMatch
  let encP := encPair encUnary (encList encBits)
  let encE := encPair encUnary encUnary
  let encS := encPair (encPair encP (encList encE)) encE
  have hm : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.1) encP encUnary := fst _ _
  have hts : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.2) encP (encList encBits) :=
    snd _ _
  have hpairs : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦
        (List.range p.1).flatMap fun u ↦ (List.range p.1).map fun v ↦ (u, v))
      encP (encList encE) := by
    let encQ := encPair encUnary encUnary
    have hrow : ComputableInPolyTime
        (fun q : ℕ × ℕ ↦ (List.range q.1).map fun v ↦ (q.2, v)) encQ (encList encE) :=
      mapWith (id' (encIn := encPair encUnary encUnary))
        (snd encUnary encUnary) (range.comp (fst encUnary encUnary))
    exact flatMapWith hrow hm (range.comp hm)
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        conflictMatchStep q.1.1.1 q.1.1.2 q.1.2 q.2)
      encS (encList encE) := by
    unfold conflictMatchStep
    have hmS : ComputableInPolyTime (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        q.1.1.1) encS encUnary := hm.comp ((fst encP _).comp (fst _ _))
    have htsS : ComputableInPolyTime (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        q.1.1.2) encS (encList encBits) := hts.comp ((fst encP _).comp (fst _ _))
    have hacc : ComputableInPolyTime (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        q.1.2) encS (encList encE) := (snd encP _).comp (fst _ _)
    have he : ComputableInPolyTime (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        q.2) encS encE := snd _ _
    have he1 : ComputableInPolyTime (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        q.2.1) encS encUnary := (fst encUnary encUnary).comp he
    have he2 : ComputableInPolyTime (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        q.2.2) encS encUnary := (snd encUnary encUnary).comp he
    have hlt1 : ComputableInPolyTime (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        decide (q.2.1 < q.2.2)) encS encBool := unary_lt' he1 he2
    have hlt2 : ComputableInPolyTime (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
        decide (q.2.2 < q.1.1.1)) encS encBool := unary_lt' he2 hmS
    have hany : ComputableInPolyTime
        (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
          q.1.2.any fun p ↦ decide (p.1 = q.2.1) || decide (p.2 = q.2.1) ||
            decide (p.1 = q.2.2) || decide (p.2 = q.2.2))
        encS encBool := by
      let encT := encPair encS encE
      have hp1 : ComputableInPolyTime (fun r : _ × (ℕ × ℕ) ↦ r.2.1) encT encUnary :=
        (fst encUnary encUnary).comp (snd encS encE)
      have hp2 : ComputableInPolyTime (fun r : _ × (ℕ × ℕ) ↦ r.2.2) encT encUnary :=
        (snd encUnary encUnary).comp (snd encS encE)
      have hq1 : ComputableInPolyTime (fun r : _ × (ℕ × ℕ) ↦ r.1.2.1) encT encUnary :=
        he1.comp (fst encS encE)
      have hq2 : ComputableInPolyTime (fun r : _ × (ℕ × ℕ) ↦ r.1.2.2) encT encUnary :=
        he2.comp (fst encS encE)
      have htest : ComputableInPolyTime
          (fun r : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ) ↦
            decide (r.2.1 = r.1.2.1) || decide (r.2.2 = r.1.2.1) ||
              decide (r.2.1 = r.1.2.2) || decide (r.2.2 = r.1.2.2))
          (encPair encS encE) encBool :=
        bool_or.comp ((bool_or.comp ((bool_or.comp
          ((hp1.decide_eq' hq1).prod (hp2.decide_eq' hq1))).prod (hp1.decide_eq' hq2))).prod
          (hp2.decide_eq' hq2))
      exact anyWithInput hacc htest
    have hconf : ComputableInPolyTime
        (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
          subHasConflict q.1.1.2 q.2.1 q.2.2) encS encBool := by
      let encT := encPair encS encBits
      have hne : ComputableInPolyTime
          (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
            decide (q.2.1 ≠ q.2.2)) encS encBool := by
        have h : (fun q : ((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ) ↦
            decide (q.2.1 ≠ q.2.2)) = fun q ↦ !decide (q.2.1 = q.2.2) := by funext q; simp
        rw [h]; exact bool_not.comp (he1.decide_eq' he2)
      have hb1 : ComputableInPolyTime
          (fun r : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ)) × List Bool ↦
            r.2.getD r.1.2.1 false) encT encBool :=
        bitsGetDWithInput (snd encS encBits) (he1.comp (fst encS encBits)) false
      have hb2 : ComputableInPolyTime
          (fun r : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ)) × List Bool ↦
            r.2.getD r.1.2.2 false) encT encBool :=
        bitsGetDWithInput (snd encS encBits) (he2.comp (fst encS encBits)) false
      have ht1 : ComputableInPolyTime
          (fun r : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ)) × List Bool ↦
            !r.2.getD r.1.2.1 false && r.2.getD r.1.2.2 false) (encPair encS encBits) encBool :=
        bool_and.comp ((bool_not.comp hb1).prod hb2)
      have ht2 : ComputableInPolyTime
          (fun r : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ)) × List Bool ↦
            r.2.getD r.1.2.1 false && !r.2.getD r.1.2.2 false) (encPair encS encBits) encBool :=
        bool_and.comp (hb1.prod (bool_not.comp hb2))
      have ht3 : ComputableInPolyTime
          (fun r : (((ℕ × List (List Bool)) × List (ℕ × ℕ)) × (ℕ × ℕ)) × List Bool ↦
            r.2.getD r.1.2.1 false && r.2.getD r.1.2.2 false) (encPair encS encBits) encBool :=
        bool_and.comp (hb1.prod hb2)
      have ha1 := anyWithInput (test := fun q t ↦ !t.getD q.2.1 false && t.getD q.2.2 false)
        htsS ht1
      have ha2 := anyWithInput (test := fun q t ↦ t.getD q.2.1 false && !t.getD q.2.2 false)
        htsS ht2
      have ha3 := anyWithInput (test := fun q t ↦ t.getD q.2.1 false && t.getD q.2.2 false)
        htsS ht3
      exact bool_and.comp ((bool_and.comp ((bool_and.comp (hne.prod ha1)).prod ha2)).prod ha3)
    exact ite' (bool_and.comp ((bool_and.comp ((bool_and.comp (hlt1.prod hlt2)).prod
        (bool_not.comp hany))).prod hconf))
      ((cons encE).comp (he.prod hacc)) hacc
  refine foldlWithInput_of_bounded_growth (encA := encE) (encL := encList encE)
    (const []) ⟨hpairs, hstep, inferInstance, inferInstance⟩
    (growth := fun p ↦ 6 * p.1 + 4) ⟨?_, fun p acc e _ ↦ ?_⟩
  · refine PolyBounded.of_forall_le 6 1 fun p ↦ ?_
    simp only [length_encPair, encUnary_apply, List.length_replicate, pow_one]
    omega
  · unfold conflictMatchStep
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨⟨hlt, hm_e⟩, _⟩, _⟩ := hcond
      simp only [length_encList, List.map_cons, List.sum_cons, length_encPair,
        encUnary_apply, List.length_replicate]
      omega
    · omega

open ComputableInPolyTime in
private theorem computableInPolyTime_approxConflictVC :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ approxConflictVC p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encUnary) := by
  unfold approxConflictVC
  have hpair : ComputableInPolyTime (fun p : ℕ × ℕ ↦ [p.1, p.2])
      (encPair encUnary encUnary) (encList encUnary) :=
    (cons encUnary).comp ((fst encUnary encUnary).prod
      ((cons encUnary).comp ((snd encUnary encUnary).prod (const []))))
  exact flatMapWith (hpair.comp (snd encBool _)) (const false)
    computableInPolyTime_approxConflictMatch

open ComputableInPolyTime in
private theorem computableInPolyTime_projBitList :
    ComputableInPolyTime (fun p : (ℕ × List ℕ) × List Bool ↦ projBitList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList encUnary)) encBits) encBits := by
  unfold projBitList
  let encP := encPair (encPair encUnary (encList encUnary)) encBits
  let encQ := encPair encP encUnary
  have hm : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List Bool ↦ p.1.1) encP encUnary :=
    (fst encUnary _).comp (fst _ _)
  have hvc : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List Bool ↦ p.1.2)
      encP (encList encUnary) := (snd encUnary _).comp (fst _ _)
  have ht : ComputableInPolyTime (fun p : (ℕ × List ℕ) × List Bool ↦ p.2) encP encBits :=
    snd _ _
  have hany : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List Bool) × ℕ ↦ q.1.1.2.any fun c ↦ decide (c = q.2))
      (encPair encP encUnary) encBool := by
    have htest : ComputableInPolyTime
        (fun r : (((ℕ × List ℕ) × List Bool) × ℕ) × ℕ ↦ decide (r.2 = r.1.2))
        (encPair (encPair encP encUnary) encUnary) encBool :=
      (snd (encPair encP encUnary) encUnary).decide_eq'
        ((snd encP encUnary).comp (fst (encPair encP encUnary) encUnary))
    exact anyWithInput (hvc.comp (fst encP encUnary)) htest
  have hbody : ComputableInPolyTime
      (fun q : ((ℕ × List ℕ) × List Bool) × ℕ ↦
        if q.1.1.2.any (fun c ↦ decide (c = q.2)) then false else q.1.2.getD q.2 false)
      encQ encBool :=
    ite' hany (const false)
      (bitsGetDWithInput (ht.comp (fst encP encUnary)) (snd encP encUnary) false)
  exact (bits_encList_polyTime encBool).2.comp (mapWith hbody id' (range.comp hm))

open ComputableInPolyTime in
private theorem computableInPolyTime_coordSupportCount :
    ComputableInPolyTime (fun p : List (List Bool) × ℕ ↦ coordSupportCount p.1 p.2)
      (encPair (encList encBits) encUnary) encUnary := by
  unfold coordSupportCount
  let encP := encPair (encList encBits) encUnary
  exact (length_list encBits).comp
    (filterWithInput (fst _ _)
      (bitsGetDWithInput (snd encP encBits) ((snd _ _).comp (fst encP encBits)) false))

open ComputableInPolyTime in
private theorem computableInPolyTime_laminarVerts :
    ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ laminarVerts p.1 p.2)
      (encPair encUnary (encList encBits)) (encList encBits) := by
  unfold laminarVerts laminarVertex
  let encP := encPair encUnary (encList encBits)
  let encQ := encPair encP encUnary
  let encR := encPair encQ encUnary
  have hm : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.1) encP encUnary := fst _ _
  have hts : ComputableInPolyTime (fun p : ℕ × List (List Bool) ↦ p.2) encP (encList encBits) :=
    snd _ _
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × List (List Bool) ↦
        (List.range p.1).filter fun c ↦ decide (0 < coordSupportCount p.2 c))
      encP (encList encUnary) :=
    filterWithInput (range.comp hm)
      (unary_lt' (const 0)
        (computableInPolyTime_coordSupportCount.comp
          ((hts.comp (fst encP encUnary)).prod (snd encP encUnary))))
  have htsR : ComputableInPolyTime (fun r : ((ℕ × List (List Bool)) × ℕ) × ℕ ↦ r.1.1.2)
      encR (encList encBits) := hts.comp ((fst encP encUnary).comp (fst encQ encUnary))
  have hcR : ComputableInPolyTime (fun r : ((ℕ × List (List Bool)) × ℕ) × ℕ ↦ r.1.2)
      encR encUnary := (snd encP encUnary).comp (fst encQ encUnary)
  have hwR : ComputableInPolyTime (fun r : ((ℕ × List (List Bool)) × ℕ) × ℕ ↦ r.2)
      encR encUnary := snd encQ encUnary
  have hall : ComputableInPolyTime
      (fun r : ((ℕ × List (List Bool)) × ℕ) × ℕ ↦
        r.1.1.2.all fun t ↦ !t.getD r.1.2 false || t.getD r.2 false)
      encR encBool := by
    have htest : ComputableInPolyTime
        (fun q : (((ℕ × List (List Bool)) × ℕ) × ℕ) × List Bool ↦
          !q.2.getD q.1.1.2 false || q.2.getD q.1.2 false)
        (encPair encR encBits) encBool :=
      bool_or.comp
        ((bool_not.comp
            (bitsGetDWithInput (snd encR encBits) (hcR.comp (fst encR encBits)) false)).prod
          (bitsGetDWithInput (snd encR encBits) (hwR.comp (fst encR encBits)) false))
    exact allWithInput htsR htest
  have hcc : ComputableInPolyTime
      (fun r : ((ℕ × List (List Bool)) × ℕ) × ℕ ↦ coordSupportCount r.1.1.2 r.1.2)
      encR encUnary := computableInPolyTime_coordSupportCount.comp (htsR.prod hcR)
  have hcw : ComputableInPolyTime
      (fun r : ((ℕ × List (List Bool)) × ℕ) × ℕ ↦ coordSupportCount r.1.1.2 r.2)
      encR encUnary := computableInPolyTime_coordSupportCount.comp (htsR.prod hwR)
  have hbit : ComputableInPolyTime
      (fun r : ((ℕ × List (List Bool)) × ℕ) × ℕ ↦
        (r.1.1.2.all fun t ↦ !t.getD r.1.2 false || t.getD r.2 false) &&
          (decide (coordSupportCount r.1.1.2 r.1.2 < coordSupportCount r.1.1.2 r.2) ||
            (decide (coordSupportCount r.1.1.2 r.1.2 = coordSupportCount r.1.1.2 r.2) &&
              decide (r.2 ≤ r.1.2))))
      encR encBool :=
    bool_and.comp (hall.prod (bool_or.comp ((unary_lt' hcc hcw).prod
      (bool_and.comp ((hcc.decide_eq' hcw).prod (unary_le' hwR hcR))))))
  have hvtx : ComputableInPolyTime
      (fun q : (ℕ × List (List Bool)) × ℕ ↦
        (List.range q.1.1).map fun w ↦
          (q.1.2.all fun t ↦ !t.getD q.2 false || t.getD w false) &&
            (decide (coordSupportCount q.1.2 q.2 < coordSupportCount q.1.2 w) ||
              (decide (coordSupportCount q.1.2 q.2 = coordSupportCount q.1.2 w) &&
                decide (w ≤ q.2))))
      encQ encBits :=
    (bits_encList_polyTime encBool).2.comp
      (mapWith hbit id' (range.comp (hm.comp (fst encP encUnary))))
  exact mapWith hvtx id' hfilt

open ComputableInPolyTime in
/-- `osePathVertsList` is polynomial-time computable. -/
theorem computableInPolyTime_osePathVertsList :
    ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ osePathVertsList p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encBits) encBits) (encList encBits) := by
  unfold osePathVertsList
  let encP := encPair (encPair encUnary encBits) encBits
  let encSt := encPair encBits (encList encBits)
  let encS := encPair (encPair encP encSt) encUnary
  have hm : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.1) encP encUnary :=
    (fst encUnary encBits).comp (fst _ _)
  have hu : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.2) encP encBits :=
    (snd encUnary encBits).comp (fst _ _)
  have hv : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.2) encP encBits :=
    snd _ _
  have hdiffs : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool ↦
        (List.range p.1.1).filter fun j ↦ !p.1.2.getD j false && p.2.getD j false)
      encP (encList encUnary) :=
    filterWithInput (range.comp hm)
      (bool_and.comp
        ((bool_not.comp
            (bitsGetDWithInput (hu.comp (fst encP encUnary)) (snd encP encUnary) false)).prod
          (bitsGetDWithInput (hv.comp (fst encP encUnary)) (snd encP encUnary) false)))
  have hstep : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × List Bool) × (List Bool × List (List Bool))) × ℕ ↦
        let nxt := (List.range q.1.1.1.1).map fun i ↦
          if decide (i = q.2) then true else q.1.2.1.getD i false
        (nxt, nxt :: q.1.2.2))
      encS encSt := by
    let encR := encPair encS encUnary
    have hmS : ComputableInPolyTime (fun q : _ × ℕ ↦ q.1.1.1.1) encS encUnary :=
      hm.comp ((fst encP encSt).comp (fst _ _))
    have hcur : ComputableInPolyTime (fun q : _ × ℕ ↦ q.1.2.1) encS encBits :=
      (fst encBits _).comp ((snd encP encSt).comp (fst _ _))
    have hacc : ComputableInPolyTime (fun q : _ × ℕ ↦ q.1.2.2) encS (encList encBits) :=
      (snd encBits _).comp ((snd encP encSt).comp (fst _ _))
    have hj : ComputableInPolyTime (fun q : _ × ℕ ↦ q.2) encS encUnary := snd _ _
    have hbit : ComputableInPolyTime
        (fun r : ((((ℕ × List Bool) × List Bool) × (List Bool × List (List Bool))) × ℕ) × ℕ ↦
          if decide (r.2 = r.1.2) then true else r.1.1.2.1.getD r.2 false)
        encR encBool :=
      ite' ((snd encS encUnary).decide_eq' (hj.comp (fst encS encUnary))) (const true)
        (bitsGetDWithInput (hcur.comp (fst encS encUnary)) (snd encS encUnary) false)
    have hnxt : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × List Bool) × (List Bool × List (List Bool))) × ℕ ↦
          (List.range q.1.1.1.1).map fun i ↦
            if decide (i = q.2) then true else q.1.2.1.getD i false)
        encS encBits :=
      (bits_encList_polyTime encBool).2.comp (mapWith hbit id' (range.comp hmS))
    exact hnxt.prod ((cons encBits).comp (hnxt.prod hacc))
  have hfold : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool ↦
        ((List.range p.1.1).filter fun j ↦ !p.1.2.getD j false && p.2.getD j false).foldl
          (fun (acc : List Bool × List (List Bool)) j ↦
            let nxt := (List.range p.1.1).map fun i ↦
              if decide (i = j) then true else acc.1.getD i false
            (nxt, nxt :: acc.2)) (p.1.2, []))
      encP encSt := by
    refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
      (hu.prod (const [])) ⟨hdiffs, hstep, inferInstance, inferInstance⟩
      (growth := fun p ↦ 4 * p.1.1 + 4) ⟨?_, fun p st j _ ↦ ?_⟩
    · refine PolyBounded.of_forall_le 4 1 fun p ↦ ?_
      simp only [encP, length_encPair, encUnary_apply, List.length_replicate, pow_one]
      omega
    · simp only [encSt, length_encPair, encBits_apply, length_encList, List.map_cons,
        List.sum_cons, List.length_map, List.length_range]
      omega
  exact (snd encBits (encList encBits)).comp hfold

open ComputableInPolyTime in
/-- `qApproxVerts` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_qApproxVerts :
    ComputableInPolyTime qApproxVerts encMSAInstance (encList encBits) := by
  unfold qApproxVerts
  have hm := computableInPolyTime_msaDim
  have hts := computableInPolyTime_msaTerminals
  have hvc : ComputableInPolyTime (fun x : MSAInstance ↦ approxConflictVC x.dim x.terminals)
      encMSAInstance (encList encUnary) :=
    computableInPolyTime_approxConflictVC.comp (hm.prod hts)
  have hdedup : ComputableInPolyTime
      (fun x : MSAInstance ↦ x.terminals.eraseDupsBy fun a b ↦ decide (a = b))
      encMSAInstance (encList encBits) :=
    eraseDupsByWithInput hts
      (((snd encMSAInstance encBits).comp (fst _ _)).decide_eq'
        (snd (encPair encMSAInstance encBits) encBits))
  have hprojList : ComputableInPolyTime
      (fun x : MSAInstance ↦
        (x.terminals.eraseDupsBy fun a b ↦ decide (a = b)).map
          (projBitList x.dim (approxConflictVC x.dim x.terminals)))
      encMSAInstance (encList encBits) :=
    mapWith computableInPolyTime_projBitList (hm.prod hvc) hdedup
  have htsI : ComputableInPolyTime
      (fun x : MSAInstance ↦
        ((x.terminals.eraseDupsBy fun a b ↦ decide (a = b)).map
          (projBitList x.dim (approxConflictVC x.dim x.terminals))).eraseDupsBy
          fun a b ↦ decide (a = b))
      encMSAInstance (encList encBits) :=
    eraseDupsByWithInput hprojList
      (((snd encMSAInstance encBits).comp (fst _ _)).decide_eq'
        (snd (encPair encMSAInstance encBits) encBits))
  have hlam : ComputableInPolyTime
      (fun x : MSAInstance ↦
        laminarVerts x.dim
          (((x.terminals.eraseDupsBy fun a b ↦ decide (a = b)).map
            (projBitList x.dim (approxConflictVC x.dim x.terminals))).eraseDupsBy
            fun a b ↦ decide (a = b)))
      encMSAInstance (encList encBits) :=
    computableInPolyTime_laminarVerts.comp (hm.prod htsI)
  have hose : ComputableInPolyTime
      (fun x : MSAInstance ↦
        (x.terminals.eraseDupsBy fun a b ↦ decide (a = b)).flatMap fun t ↦
          osePathVertsList x.dim (projBitList x.dim (approxConflictVC x.dim x.terminals) t) t)
      encMSAInstance (encList encBits) := by
    let encPar := encPair encUnary (encList encUnary)
    let encQ := encPair encPar encBits
    have hbody : ComputableInPolyTime
        (fun q : (ℕ × List ℕ) × List Bool ↦
          osePathVertsList q.1.1 (projBitList q.1.1 q.1.2 q.2) q.2)
        encQ (encList encBits) :=
      computableInPolyTime_osePathVertsList.comp
        ((((fst encUnary _).comp (fst encPar encBits)).prod
          computableInPolyTime_projBitList).prod (snd encPar encBits))
    exact flatMapWith hbody (hm.prod hvc) hdedup
  exact (cons encBits).comp
    ((computableInPolyTime_zeroBitList.comp hm).prod
      ((listAppend encBits).comp (hlam.prod hose)))

/-- **Theorem (`thm:q:approx`, `main.tex:246-253`)**:
For every hypercube dimension `m` and terminal set `R ⊆ V(Q⃗_m)` satisfying Assumption 1, there
exists a Steiner arborescence `T` (constructed by the deterministic polynomial-time algorithm
`qApproxVerts`) with cost at most `(1 + 2 * optPenalty m R) * optCost m R`. -/
theorem thm_q_approx {m : ℕ} {R : Finset (QVertex m)} (hA : HasAssumption1 R) :
    ∃ T : SteinerArborescence m (zeroVertex m) R,
      T.cost ≤ (1 + 2 * optPenalty m R) * optCost m R := by
  let x : MSAInstance := ⟨m, R.toList.map toBitList, 0⟩
  have hwf : ∀ t ∈ x.terminals, t.length = x.dim := by
    intro t ht
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
    exact length_toBitList v
  have hR_eq : toTerminalFinset x = R := by
    ext v
    rw [mem_toTerminalFinset_iff (x := x)]
    simp only [x, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [toQVertex_toBitList] using hu
    · intro hv; exact ⟨toBitList v, ⟨v, hv, rfl⟩, toQVertex_toBitList v⟩
  have hspec := qApproxVerts_spec (x := x) hwf (by rwa [hR_eq])
  exact hR_eq ▸ hspec.2.2.2.2

end Papers.arxiv_2110_02830
