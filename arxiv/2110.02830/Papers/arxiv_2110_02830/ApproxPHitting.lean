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

public import Papers.arxiv_2110_02830.ApproxQ
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Candidate Builders and Hitting-Set Analysis for `thm:p:approx`

This module defines the four polynomial-time candidate Steiner-arborescence vertex-set builders
used in the Steiner-node-parameterized approximation algorithm (`thm:p:approx`,
`main.tex:256-263`) and proves their structural correctness and cost bounds:

1. `pApproxExactP0`: exact solver for `p_opt = 0`.
2. `pApproxExactP1`: exact solver for `p_opt = 1`.
3. `pApproxNearAnc`: nearest-terminal-ancestor OSE path builder (cost `≤ (p_opt + 1) * (|R| - 1)`
   and exact for `|R| = 2`).
4. `pApproxHittingSet`: combined maximal-disjoint (`ℓ`-approx) and greedy (`(ln |R| + 1)`-approx)
   parent hitting-set builder achieving cost
   `≤ (|R| - 1) + (ℓ - 1) * min ℓ (ln |R| + 1) * p_opt`.

## Main definitions

* `bitListParents`, `isClosedVertsList`: directed hypercube parent enumeration and parent-closure
  test.
* `pApproxExactP0`, `pApproxExactP1`, `isProperAncBitList`, `bestTerminalAnc`, `pApproxNearAnc`:
  exact small-parameter and nearest-ancestor OSE candidates.
* `hittingSetDisjoint`, `greedyHitStep`, `hittingSetGreedy`, `pApproxHittingSet`: hitting-set
  candidate builders.
* `pickBetterVerts`, `pApproxVerts`: full executable candidate-selection algorithm.

## Main results

* `mem_bitListParents_iff`, `isClosedVertsList_eq_true_iff`,
  `exists_steinerArborescence_of_closed_finset`: parent enumeration and vertex-set closure bridges.
* `pApproxExactP0_spec`, `pApproxExactP1_spec`, `pApproxNearAnc_spec`, `pApproxHittingSet_spec`:
  correctness and cost guarantees of all four candidates.
-/

public section

namespace Papers.arxiv_2110_02830

/-! ### Executable Candidate Builders for `thm:p:approx` -/

/-- All directed hypercube parents of a length-`m` bitstring `t` (flipping one `1`-bit to `0`). -/
@[expose] def bitListParents (m : ℕ) (t : List Bool) : List (List Bool) :=
  ((List.range m).filter fun j ↦ t.getD j false).map fun j ↦
    (List.range m).map fun i ↦ if decide (i = j) then false else t.getD i false

/-- Executable test that a vertex list `V` is parent-closed (every non-zero `v ∈ V` has a parent
`u ∈ V` with `(u, v)` a directed hypercube arc). -/
@[expose] def isClosedVertsList (m : ℕ) (V : List (List Bool)) : Bool :=
  V.all fun v ↦ decide (v = zeroBitList m) || V.any fun u ↦ isDirArcBool m u v

/-- Candidate 0: `0^m :: ts` (exact whenever `p_opt = 0`). -/
@[expose] def pApproxExactP0 (m : ℕ) (ts : List (List Bool)) : List (List Bool) :=
  zeroBitList m :: ts

/-- Candidate 1: search for a single Steiner node `s ∈ ⋃_{t ∈ ts} parents(t)` making
`s :: 0^m :: ts` parent-closed (exact whenever `p_opt = 1`). -/
@[expose] def pApproxExactP1 (m : ℕ) (ts : List (List Bool)) : List (List Bool) :=
  let allPars := ts.flatMap (bitListParents m)
  let good := allPars.filter fun s ↦ isClosedVertsList m (s :: zeroBitList m :: ts)
  if !good.isEmpty then good.headD (zeroBitList m) :: zeroBitList m :: ts
  else zeroBitList m :: ts

/-- Executable test that `a` is a proper hypercube ancestor of `t`. -/
@[expose] def isProperAncBitList (m : ℕ) (a t : List Bool) : Bool :=
  (List.range m).all (fun j ↦ !a.getD j false || t.getD j false) &&
    decide (bitListLevel a < bitListLevel t)

/-- Maximum-level proper ancestor of `t` in `0^m :: ts`. -/
@[expose] def bestTerminalAnc (m : ℕ) (ts : List (List Bool)) (t : List Bool) : List Bool :=
  let ancs := (zeroBitList m :: ts).filter fun a ↦ isProperAncBitList m a t
  ancs.foldl (fun best a ↦ if decide (bitListLevel best < bitListLevel a) then a else best)
    (zeroBitList m)

/-- Candidate 2: connect every non-zero terminal `t ∈ ts` to `bestTerminalAnc m ts t` by an OSE
path (cost `≤ (p_opt + 1) * (|R| - 1)` and exact when `|R| = 2`). -/
@[expose] def pApproxNearAnc (m : ℕ) (ts : List (List Bool)) : List (List Bool) :=
  zeroBitList m :: ts.flatMap fun t ↦
    if decide (t = zeroBitList m) then [] else osePathVertsList m (bestTerminalAnc m ts t) t

/-- Maximal-disjoint-parent-sets `ℓ`-approximate hitting set of `tsNeed`. -/
@[expose] def hittingSetDisjoint (m : ℕ) (tsNeed : List (List Bool)) : List (List Bool) :=
  tsNeed.foldl (fun H t ↦
    let pars := bitListParents m t
    if pars.any (fun u ↦ H.any fun h ↦ decide (h = u)) then H else pars ++ H) []

/-- One greedy hitting-set step: choose `u ∈ candPars` hitting the most remaining terminals in
`rem`, remove all terminals hit by `u`, and prepend `u` to `H`. -/
@[expose] def greedyHitStep (m : ℕ) (candPars : List (List Bool))
    (st : List (List Bool) × List (List Bool)) : List (List Bool) × List (List Bool) :=
  let rem := st.1
  let H := st.2
  if rem.isEmpty then st
  else
    let best := candPars.foldl (fun b u ↦
      if decide ((rem.filter fun t ↦ isDirArcBool m b t).length <
          (rem.filter fun t ↦ isDirArcBool m u t).length) then u else b)
      (candPars.headD (zeroBitList m))
    (rem.filter fun t ↦ !isDirArcBool m best t, best :: H)

/-- Greedy `(ln |R| + 1)`-approximate hitting set of `tsNeed`. -/
@[expose] def hittingSetGreedy (m : ℕ) (tsNeed : List (List Bool)) : List (List Bool) :=
  let candPars := (tsNeed.flatMap (bitListParents m)).eraseDupsBy fun a b ↦ decide (a = b)
  ((List.range tsNeed.length).foldl (fun st _ ↦ greedyHitStep m candPars st) (tsNeed, [])).2

/-- Candidate 3: hitting-set Steiner arborescence using the smaller of `hittingSetDisjoint` and
`hittingSetGreedy`, connecting each chosen Steiner parent `u` to `0^m` by an OSE path. -/
@[expose] def pApproxHittingSet (m : ℕ) (ts : List (List Bool)) : List (List Bool) :=
  let tsNeed := ts.filter fun t ↦
    !(decide (t = zeroBitList m)) && !(ts.any fun u ↦ isDirArcBool m u t)
  let hDisj := hittingSetDisjoint m tsNeed
  let hGrd := hittingSetGreedy m tsNeed
  let H := if decide (hDisj.length ≤ hGrd.length) then hDisj else hGrd
  zeroBitList m :: (ts ++ H.flatMap fun u ↦ osePathVertsList m (zeroBitList m) u)

/-- Choose the smaller deduplicated parent-closed candidate between `a` and `b`. -/
@[expose] def pickBetterVerts (m : ℕ) (a b : List (List Bool)) : List (List Bool) :=
  let da := a.eraseDupsBy fun u v ↦ decide (u = v)
  let db := b.eraseDupsBy fun u v ↦ decide (u = v)
  if isClosedVertsList m da && (!isClosedVertsList m db || decide (da.length ≤ db.length)) then da
  else db

/-- Full executable approximation algorithm for `thm:p:approx`: runs all 4 polynomial-time
candidates (`pApproxExactP0`, `pApproxExactP1`, `pApproxNearAnc`, `pApproxHittingSet`) and
returns the minimum-size valid parent-closed vertex list. -/
@[expose] def pApproxVerts (x : MSAInstance) : List (List Bool) :=
  let m := x.dim
  let ts := x.terminals.eraseDupsBy fun a b ↦ decide (a = b)
  let c0 := pApproxExactP0 m ts
  let c1 := pApproxExactP1 m ts
  let c2 := pApproxNearAnc m ts
  let c3 := pApproxHittingSet m ts
  pickBetterVerts m c0 (pickBetterVerts m c1 (pickBetterVerts m c3 c2))

/-! ### Helper Lemmas on Parents, Closure, and Harmonic Numbers -/

/-- `subFinset m ts` equals the mapped finset `(ts.map (toQVertex m)).toFinset`. -/
theorem subFinset_eq_toFinset_map (m : ℕ) (ts : List (List Bool)) :
    subFinset m ts = (ts.map (toQVertex m)).toFinset := by
  ext v
  simp [mem_subFinset_iff]

/-- Characterization of `bitListParents m t` as all length-`m` directed hypercube parents of `t`. -/
theorem mem_bitListParents_iff {m : ℕ} {t u : List Bool} :
    u ∈ bitListParents m t ↔
      u.length = m ∧ (directedHypercube m).Adj (toQVertex m u) (toQVertex m t) := by
  simp only [bitListParents, List.mem_map, List.mem_filter, List.mem_range,
    directedHypercube_adj_iff_exists_update]
  constructor
  · rintro ⟨j, ⟨hj_lt, hj_t⟩, rfl⟩
    refine ⟨by simp, ⟨j, hj_lt⟩, ?_, ?_⟩
    · simp [toQVertex_apply, List.getD_eq_getElem?_getD, hj_lt]
    · funext i
      by_cases hij : i = ⟨j, hj_lt⟩
      · subst hij
        simpa [toQVertex_apply] using hj_t
      · have hne : i.val ≠ j := fun h ↦ hij (Fin.ext h)
        simp [toQVertex_apply, Function.update_of_ne hij, List.getD_eq_getElem?_getD, i.isLt, hne]
  · rintro ⟨hu_len, c, hc0, hupd⟩
    have hct : t.getD c.val false = true := by
      have h1 : toQVertex m t c = true := by rw [hupd]; simp
      exact h1
    refine ⟨c.val, ⟨c.isLt, hct⟩, ?_⟩
    refine List.ext_getElem (by simp [hu_len]) fun i hi _ ↦ ?_
    have hi_m : i < m := by simpa using hi
    have hget_u : u[i]'(by rw [hu_len]; exact hi_m) = toQVertex m u ⟨i, hi_m⟩ := by
      simp [toQVertex_apply, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : i < u.length)]
    simp only [List.getElem_map, List.getElem_range]
    by_cases hij : i = c.val
    · have hi_eq : (⟨i, hi_m⟩ : Fin m) = c := Fin.ext hij
      rw [hget_u, hi_eq, hc0]
      simp [hij]
    · have hne_fin : (⟨i, hi_m⟩ : Fin m) ≠ c := fun h ↦ hij (congrArg Fin.val h)
      simp only [hij, decide_false, Bool.false_eq_true, ↓reduceIte]
      have heq_t : toQVertex m t ⟨i, hi_m⟩ = toQVertex m u ⟨i, hi_m⟩ := by
        rw [hupd, Function.update_of_ne hne_fin]
      rw [hget_u, ← heq_t]; rfl

private theorem length_bitListParents_eq {m : ℕ} (t : List Bool) :
    (bitListParents m t).length = level (toQVertex m t) := by
  rw [bitListParents, List.length_map, level_eq_hammingDist_zero, hammingDist]
  have hmap : List.range m = (List.finRange m).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  have hnd := (List.nodup_finRange m).filter ((fun j ↦ t.getD j false) ∘ Fin.val)
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext j
  simp [toQVertex_apply, zeroVertex_apply]

/-- `bitListParents m t` has length at most `m`. -/
theorem length_bitListParents_le (m : ℕ) (t : List Bool) : (bitListParents m t).length ≤ m := by
  simpa [bitListParents] using List.length_filter_le _ (List.range m)

/-- Equivalence between executable `isClosedVertsList m V = true` and hypercube parent-closure of
the corresponding vertex finset. -/
theorem isClosedVertsList_eq_true_iff {m : ℕ} {V : List (List Bool)}
    (hwf : ∀ v ∈ V, v.length = m) :
    isClosedVertsList m V = true ↔
      ∀ v ∈ (V.map (toQVertex m)).toFinset, v ≠ zeroVertex m →
        ∃ u ∈ (V.map (toQVertex m)).toFinset, (directedHypercube m).Adj u v := by
  simp only [isClosedVertsList, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, isDirArcBool_eq_true_iff, List.mem_toFinset, List.mem_map]
  constructor
  · rintro h _ ⟨v, hv, rfl⟩ hne
    rcases h v hv with rfl | ⟨u, hu, _, _, hadj⟩
    · exact absurd (toQVertex_zeroBitList m) hne
    · exact ⟨toQVertex m u, ⟨u, hu, rfl⟩, hadj⟩
  · intro h v hv
    by_cases hv0 : v = zeroBitList m
    · exact Or.inl hv0
    · right
      have hne : toQVertex m v ≠ zeroVertex m := by
        intro heq
        apply hv0
        rw [← toBitList_toQVertex (hwf v hv), heq, toBitList_zeroVertex]
      obtain ⟨_, ⟨u, hu, rfl⟩, hadj⟩ := h _ ⟨v, hv, rfl⟩ hne
      exact ⟨u, hu, hwf u hu, hwf v hv, hadj⟩

/-- Construct a `SteinerArborescence` of cost `≤ V.card - 1` from any parent-closed finset `V`
containing `0^m` and `R`. -/
theorem exists_steinerArborescence_of_closed_finset {m : ℕ} {R V : Finset (QVertex m)}
    (h0 : zeroVertex m ∈ V) (hR : R ⊆ V)
    (hpar : ∀ v ∈ V, v ≠ zeroVertex m → ∃ u ∈ V, (directedHypercube m).Adj u v) :
    ∃ T : SteinerArborescence m (zeroVertex m) R, T.cost ≤ V.card - 1 := by
  classical
  let parArcs : Finset (QVertex m × QVertex m) :=
    (V.erase (zeroVertex m)).attach.image fun v ↦
      (Classical.choose (hpar v.1 (Finset.mem_of_mem_erase v.2) (Finset.ne_of_mem_erase v.2)), v.1)
  have hdir : ∀ e ∈ parArcs, (directedHypercube m).Adj e.1 e.2 := by
    intro e he
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    exact (Classical.choose_spec
      (hpar v.1 (Finset.mem_of_mem_erase v.2) (Finset.ne_of_mem_erase v.2))).2
  have hreach : ∀ v ∈ V, Relation.ReflTransGen (fun a b ↦ (a, b) ∈ parArcs) (zeroVertex m) v := by
    intro v hv
    induction hlev : level v using Nat.strong_induction_on generalizing v with
    | _ k ih =>
      by_cases hv0 : v = zeroVertex m
      · subst hv0; exact Relation.ReflTransGen.refl
      · have hv_er : v ∈ V.erase (zeroVertex m) := Finset.mem_erase.mpr ⟨hv0, hv⟩
        let u := Classical.choose (hpar v hv hv0)
        have hu_spec := Classical.choose_spec (hpar v hv hv0)
        have hu_lev : level u < k := by
          have := level_eq_add_one_of_adj hu_spec.2
          dsimp only [u]
          omega
        have hru := ih (level u) hu_lev u hu_spec.1 rfl
        exact Relation.ReflTransGen.tail hru
          (Finset.mem_image.mpr ⟨⟨v, hv_er⟩, Finset.mem_attach _ _, rfl⟩)
  obtain ⟨T, hsub, _⟩ := exists_arborescence_of_arcs parArcs hdir (fun t ht ↦ hreach t (hR ht))
  refine ⟨T, ?_⟩
  calc T.cost ≤ parArcs.card := Finset.card_le_card hsub
    _ ≤ (V.erase (zeroVertex m)).attach.card := Finset.card_image_le
    _ = V.card - 1 := by rw [Finset.card_attach, Finset.card_erase_of_mem h0]

/-- Harmonic sum `H_n = ∑_{j=0}^{n-1} 1 / (j + 1)`. -/
private noncomputable def harmSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 : ℝ) / ((j : ℝ) + 1)

private theorem harmSum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    harmSum n ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [harmSum]
    | succ k' =>
      have hk_pos : (0 : ℝ) < (k' + 1 : ℕ) := by positivity
      have hk1_pos : (0 : ℝ) < (k' + 2 : ℕ) := by positivity
      have hih := ih (by omega)
      have hstep : harmSum (k' + 2) = harmSum (k' + 1) + 1 / ((k' + 1 : ℝ) + 1) := by
        simp [harmSum, Finset.sum_range_succ]
      have hlog_step : (1 : ℝ) / ((k' + 1 : ℝ) + 1) ≤
          Real.log ((k' + 2 : ℕ) : ℝ) - Real.log ((k' + 1 : ℕ) : ℝ) := by
        have hexp := Real.add_one_le_exp (-(1 / ((k' + 1 : ℝ) + 1)))
        have hpos_frac : (0 : ℝ) < ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ) := by positivity
        have hEq : -(1 / ((k' + 1 : ℝ) + 1)) + 1 = ((k' + 1 : ℕ) : ℝ) / ((k' + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rw [hEq] at hexp
        have hlog := Real.log_le_log hpos_frac hexp
        rw [Real.log_exp, Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
        linarith
      rw [hstep]
      linarith

private theorem harmSum_sub_ge_div {m k : ℕ} (hk : k ≤ m) :
    (k : ℝ) / (m : ℝ) ≤ harmSum m - harmSum (m - k) := by
  have hm_eq : m = (m - k) + k := by omega
  have hsplit : harmSum m = harmSum (m - k) +
      ∑ i ∈ Finset.range k, (1 : ℝ) / (((m - k + i : ℕ) : ℝ) + 1) := by
    conv_lhs => rw [hm_eq]
    unfold harmSum
    rw [Finset.sum_range_add]
  rw [hsplit, add_sub_cancel_left]
  have hterm : ∀ i ∈ Finset.range k,
      (1 : ℝ) / (m : ℝ) ≤ (1 : ℝ) / (((m - k + i : ℕ) : ℝ) + 1) := by
    intro i hi
    have hi_lt : i < k := Finset.mem_range.mp hi
    have hle : (((m - k + i : ℕ) : ℝ) + 1) ≤ (m : ℝ) := by
      exact_mod_cast (show m - k + i + 1 ≤ m by omega)
    exact one_div_le_one_div_of_le (by positivity) hle
  calc (k : ℝ) / (m : ℝ) = ∑ _i ∈ Finset.range k, ((1 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ ∑ i ∈ Finset.range k, (1 : ℝ) / (((m - k + i : ℕ) : ℝ) + 1) := Finset.sum_le_sum hterm

/-! ### Candidate Correctness and Cost Bounds -/

/-- Exactness of `pApproxExactP0` whenever `optSteinerNodes m (subFinset m ts) = 0`. -/
theorem pApproxExactP0_spec {m : ℕ} {ts : List (List Bool)}
    (hwf : ∀ t ∈ ts, t.length = m) (h0 : zeroVertex m ∈ subFinset m ts)
    (hp0 : optSteinerNodes m (subFinset m ts) = 0) :
    let V : Finset (QVertex m) := ((pApproxExactP0 m ts).map (toQVertex m)).toFinset
    isClosedVertsList m (pApproxExactP0 m ts) = true ∧
    V.card - 1 ≤ optCost m (subFinset m ts) := by
  set R := subFinset m ts
  obtain ⟨T, hT⟩ := exists_opt_arborescence m R
  have hcardT : T.verts.card = R.card := by
    have hp := optSteinerNodes_eq_sub m R
    rw [← hT, T.cost_eq_verts_card_sub_one] at hp
    have hge := Finset.card_le_card T.terminals_subset
    have hpos : 1 ≤ R.card := Finset.one_le_card.mpr ⟨zeroVertex m, h0⟩
    omega
  have hVR : T.verts = R := (Finset.eq_of_subset_of_card_le T.terminals_subset hcardT.le).symm
  have hset : ((pApproxExactP0 m ts).map (toQVertex m)).toFinset = R := by
    ext v
    simp only [pApproxExactP0, List.mem_toFinset, List.mem_map, List.mem_cons]
    constructor
    · rintro ⟨bs, rfl | hbs, rfl⟩
      · rw [toQVertex_zeroBitList]; exact h0
      · exact mem_subFinset_iff.mpr ⟨bs, hbs, rfl⟩
    · intro hv
      obtain ⟨t, ht, rfl⟩ := mem_subFinset_iff.mp hv
      exact ⟨t, Or.inr ht, rfl⟩
  have hwf0 : ∀ v ∈ pApproxExactP0 m ts, v.length = m := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact length_zeroBitList m
    · exact hwf v hv'
  refine ⟨(isClosedVertsList_eq_true_iff hwf0).mpr ?_, ?_⟩
  · intro v hv hne
    rw [hset] at hv ⊢
    rw [← hVR] at hv ⊢
    obtain ⟨u, hu, _⟩ := T.existsUnique_parent hv hne
    exact ⟨u, (T.edges_mem_verts (u, v) hu).1, T.edges_directed (u, v) hu⟩
  · have hcard_eq : ((pApproxExactP0 m ts).map (toQVertex m)).toFinset.card - 1 = optCost m R := by
      rw [hset, ← hT, T.cost_eq_verts_card_sub_one, hVR]
    exact hcard_eq.le

/-- Exactness of `pApproxExactP1` whenever `optSteinerNodes m (subFinset m ts) = 1`. -/
theorem pApproxExactP1_spec {m : ℕ} {ts : List (List Bool)}
    (hwf : ∀ t ∈ ts, t.length = m) (h0 : zeroVertex m ∈ subFinset m ts)
    (hp1 : optSteinerNodes m (subFinset m ts) = 1) :
    let V : Finset (QVertex m) := ((pApproxExactP1 m ts).map (toQVertex m)).toFinset
    isClosedVertsList m (pApproxExactP1 m ts) = true ∧
    V.card - 1 ≤ optCost m (subFinset m ts) := by
  set R := subFinset m ts
  obtain ⟨T, hT⟩ := exists_opt_arborescence m R
  have hpos : 1 ≤ R.card := Finset.one_le_card.mpr ⟨zeroVertex m, h0⟩
  have hcardT : T.verts.card = R.card + 1 := by
    have hp := optSteinerNodes_eq_sub m R
    rw [← hT, T.cost_eq_verts_card_sub_one] at hp
    have hge := Finset.card_le_card T.terminals_subset
    omega
  have hdiff_card : (T.verts \ R).card = 1 := by
    rw [Finset.card_sdiff_of_subset T.terminals_subset]; omega
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hs_in : s ∈ T.verts \ R := by rw [hs_eq]; exact Finset.mem_singleton_self s
  have hsV : s ∈ T.verts := (Finset.mem_sdiff.mp hs_in).1
  have hs_notR : s ∉ R := (Finset.mem_sdiff.mp hs_in).2
  have hT_eq : T.verts = insert s R := by
    ext v
    by_cases hv : v ∈ R
    · simp [hv, T.terminals_subset hv]
    · constructor
      · intro hvT
        have : v ∈ T.verts \ R := Finset.mem_sdiff.mpr ⟨hvT, hv⟩
        rw [hs_eq, Finset.mem_singleton] at this
        simp [this]
      · intro hvI
        rcases Finset.mem_insert.mp hvI with rfl | hvR
        · exact hsV
        · exact absurd hvR hv
  have hs_has_child : ∃ t ∈ R, (directedHypercube m).Adj s t := by
    by_contra hno
    push Not at hno
    have hclosed : ∀ v ∈ R, v ≠ zeroVertex m → ∃ u ∈ R, (directedHypercube m).Adj u v := by
      intro v hv hne
      obtain ⟨u, huE, _⟩ := T.existsUnique_parent (T.terminals_subset hv) hne
      have huV : u ∈ T.verts := (T.edges_mem_verts (u, v) huE).1
      have hadj : (directedHypercube m).Adj u v := T.edges_directed (u, v) huE
      rw [hT_eq] at huV
      rcases Finset.mem_insert.mp huV with rfl | huR
      · exact absurd hadj (hno v hv)
      · exact ⟨u, huR, hadj⟩
    obtain ⟨T', hT'⟩ :=
      exists_steinerArborescence_of_closed_finset h0 (Finset.Subset.refl R) hclosed
    have hle := (optCost_le T').trans hT'
    rw [← hT, T.cost_eq_verts_card_sub_one, hcardT] at hle
    omega
  obtain ⟨t, htR, hadj_st⟩ := hs_has_child
  obtain ⟨tb, htb, rfl⟩ := mem_subFinset_iff.mp htR
  have hs_mem_pars : toBitList s ∈ ts.flatMap (bitListParents m) := by
    refine List.mem_flatMap.mpr ⟨tb, htb, mem_bitListParents_iff.mpr ?_⟩
    exact ⟨length_toBitList s, by rwa [toQVertex_toBitList]⟩
  have hwf_s : ∀ v ∈ toBitList s :: zeroBitList m :: ts, v.length = m := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact length_toBitList s
    · rcases List.mem_cons.mp hv' with rfl | hv''
      · exact length_zeroBitList m
      · exact hwf v hv''
  have hset_s : ((toBitList s :: zeroBitList m :: ts).map (toQVertex m)).toFinset = T.verts := by
    rw [hT_eq]; ext v
    simp only [List.mem_toFinset, List.mem_map, List.mem_cons, Finset.mem_insert]
    constructor
    · rintro ⟨bs, rfl | rfl | hbs, rfl⟩
      · exact Or.inl (toQVertex_toBitList s)
      · rw [toQVertex_zeroBitList]; exact Or.inr h0
      · exact Or.inr (mem_subFinset_iff.mpr ⟨bs, hbs, rfl⟩)
    · rintro (hvs | hvR)
      · rw [hvs]; exact ⟨toBitList s, Or.inl rfl, toQVertex_toBitList s⟩
      · obtain ⟨u, hu, rfl⟩ := mem_subFinset_iff.mp hvR
        exact ⟨u, Or.inr (Or.inr hu), rfl⟩
  have hs_closed : isClosedVertsList m (toBitList s :: zeroBitList m :: ts) = true := by
    rw [isClosedVertsList_eq_true_iff hwf_s, hset_s]
    intro v hv hne
    obtain ⟨u, huE, _⟩ := T.existsUnique_parent hv hne
    exact ⟨u, (T.edges_mem_verts (u, v) huE).1, T.edges_directed (u, v) huE⟩
  unfold pApproxExactP1
  dsimp only
  set good := (ts.flatMap (bitListParents m)).filter fun s ↦
    isClosedVertsList m (s :: zeroBitList m :: ts)
  have hgood_ne : good.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]
    intro hnil
    have hmem : toBitList s ∈ good := List.mem_filter.mpr ⟨hs_mem_pars, hs_closed⟩
    rw [hnil] at hmem; simp at hmem
  have hp1_eq : (if !good.isEmpty then good.headD (zeroBitList m) :: zeroBitList m :: ts
      else zeroBitList m :: ts) = good.headD (zeroBitList m) :: zeroBitList m :: ts := by
    simp [hgood_ne]
  rw [hp1_eq]
  have hhead_mem : good.headD (zeroBitList m) ∈ good := by
    cases hl : good with
    | nil => simp [hl] at hgood_ne
    | cons a as => simp
  have hhead_closed : isClosedVertsList m (good.headD (zeroBitList m) :: zeroBitList m :: ts) =
      true := (List.mem_filter.mp hhead_mem).2
  refine ⟨hhead_closed, ?_⟩
  have hset_hd : ((good.headD (zeroBitList m) :: zeroBitList m :: ts).map (toQVertex m)).toFinset =
      insert (toQVertex m (good.headD (zeroBitList m))) R := by
    ext v
    simp only [List.mem_toFinset, List.mem_map, List.mem_cons, Finset.mem_insert]
    constructor
    · rintro ⟨bs, rfl | rfl | hbs, rfl⟩
      · exact Or.inl rfl
      · rw [toQVertex_zeroBitList]; exact Or.inr h0
      · exact Or.inr (mem_subFinset_iff.mpr ⟨bs, hbs, rfl⟩)
    · rintro (rfl | hvR)
      · exact ⟨good.headD (zeroBitList m), Or.inl rfl, rfl⟩
      · obtain ⟨u, hu, rfl⟩ := mem_subFinset_iff.mp hvR
        exact ⟨u, Or.inr (Or.inr hu), rfl⟩
  rw [hset_hd]
  have hcard_le : (insert (toQVertex m (good.headD (zeroBitList m))) R).card ≤ R.card + 1 :=
    Finset.card_insert_le _ _
  rw [← hT, T.cost_eq_verts_card_sub_one, hcardT]
  omega

/-- Specification of `pApproxNearAnc`: parent-closed, spans `R`, achieves cost
`≤ (p_opt + 1) * (|R| - 1)`, and is exact when `|R| = 2`. -/
theorem pApproxNearAnc_spec {m : ℕ} {ts : List (List Bool)}
    (hwf : ∀ t ∈ ts, t.length = m) (hnd : ts.Nodup) (h0 : zeroVertex m ∈ subFinset m ts) :
    let R := subFinset m ts
    let V : Finset (QVertex m) := ((pApproxNearAnc m ts).map (toQVertex m)).toFinset
    (∀ v ∈ pApproxNearAnc m ts, v.length = m) ∧
    zeroVertex m ∈ V ∧
    R ⊆ V ∧
    isClosedVertsList m (pApproxNearAnc m ts) = true ∧
    V.card - 1 ≤ (optSteinerNodes m R + 1) * (R.card - 1) ∧
    (R.card = 2 → V.card - 1 ≤ optCost m R) := by
  set R := subFinset m ts
  obtain ⟨T, hT⟩ := exists_opt_arborescence m R
  have hanc_spec : ∀ t ∈ ts, t ≠ zeroBitList m →
      bestTerminalAnc m ts t ∈ zeroBitList m :: ts ∧
      (bestTerminalAnc m ts t).length = m ∧
      IsAncestor (toQVertex m (bestTerminalAnc m ts t)) (toQVertex m t) ∧
      level (toQVertex m (bestTerminalAnc m ts t)) < level (toQVertex m t) ∧
      ∀ a ∈ R, IsAncestor a (toQVertex m t) → a ≠ toQVertex m t →
        level a ≤ level (toQVertex m (bestTerminalAnc m ts t)) := by
    intro t ht htne0
    have ht_len : t.length = m := hwf t ht
    have ht_vne0 : toQVertex m t ≠ zeroVertex m := by
      intro heq; apply htne0; rw [← toBitList_toQVertex ht_len, heq, toBitList_zeroVertex]
    have ht_lev_pos : 0 < level (toQVertex m t) := by
      by_contra h0l
      have : level (toQVertex m t) = 0 := by omega
      exact ht_vne0 (level_eq_zero_iff.mp this)
    have hprop_iff : ∀ a ∈ zeroBitList m :: ts,
        isProperAncBitList m a t = true ↔
          IsAncestor (toQVertex m a) (toQVertex m t) ∧
            level (toQVertex m a) < level (toQVertex m t) := by
      intro a ha
      have ha_len : a.length = m := by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact length_zeroBitList m
        · exact hwf a ha'
      simp only [isProperAncBitList, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        bitListLevel_eq_level ha_len, bitListLevel_eq_level ht_len]
      constructor
      · rintro ⟨hall, hlt⟩
        refine ⟨fun j hj ↦ ?_, hlt⟩
        rcases hall j.val j.isLt with h0a | h1t
        · exact absurd (h0a.symm.trans hj) (by decide)
        · exact h1t
      · rintro ⟨hanc, hlt⟩
        refine ⟨fun j hj ↦ ?_, hlt⟩
        cases ha_j : a.getD j false
        · exact Or.inl rfl
        · exact Or.inr (hanc ⟨j, hj⟩ ha_j)
    have hfold_max : ∀ (L : List (List Bool)) (acc : List Bool),
        acc ∈ zeroBitList m :: ts → acc.length = m →
        (IsAncestor (toQVertex m acc) (toQVertex m t) ∧
          level (toQVertex m acc) < level (toQVertex m t)) →
        (∀ a ∈ L, a ∈ zeroBitList m :: ts ∧
          IsAncestor (toQVertex m a) (toQVertex m t) ∧
          level (toQVertex m a) < level (toQVertex m t)) →
        let res := L.foldl (fun best a ↦
          if decide (bitListLevel best < bitListLevel a) then a else best) acc
        res ∈ zeroBitList m :: ts ∧ res.length = m ∧
        IsAncestor (toQVertex m res) (toQVertex m t) ∧
        level (toQVertex m res) < level (toQVertex m t) ∧
        level (toQVertex m acc) ≤ level (toQVertex m res) ∧
        ∀ a ∈ L, level (toQVertex m a) ≤ level (toQVertex m res) := by
      intro L
      induction L with
      | nil =>
        intro acc ha hl hp _
        exact ⟨ha, hl, hp.1, hp.2, le_refl _, by simp⟩
      | cons x xs ih =>
        intro acc ha hl hp hL
        obtain ⟨hx_mem, hx_anc, hx_lt⟩ := hL x List.mem_cons_self
        have hx_len : x.length = m := by
          rcases List.mem_cons.mp hx_mem with rfl | hx'
          · exact length_zeroBitList m
          · exact hwf x hx'
        simp only [List.foldl_cons]
        split_ifs with hlt
        · have hres := ih x hx_mem hx_len ⟨hx_anc, hx_lt⟩
            (fun a ha' ↦ hL a (List.mem_cons_of_mem _ ha'))
          have hlt' : level (toQVertex m acc) < level (toQVertex m x) := by
            rw [← bitListLevel_eq_level hl, ← bitListLevel_eq_level hx_len]
            exact decide_eq_true_eq.mp hlt
          refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1,
            le_trans (le_of_lt hlt') hres.2.2.2.2.1, fun a ha' ↦ ?_⟩
          rcases List.mem_cons.mp ha' with rfl | ha''
          · exact hres.2.2.2.2.1
          · exact hres.2.2.2.2.2 a ha''
        · have hres := ih acc ha hl hp (fun a ha' ↦ hL a (List.mem_cons_of_mem _ ha'))
          have hge : level (toQVertex m x) ≤ level (toQVertex m acc) := by
            rw [← bitListLevel_eq_level hl, ← bitListLevel_eq_level hx_len]
            have : ¬ (bitListLevel acc < bitListLevel x) := by simpa using hlt
            omega
          refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2.1, fun a ha' ↦ ?_⟩
          rcases List.mem_cons.mp ha' with rfl | ha''
          · exact le_trans hge hres.2.2.2.2.1
          · exact hres.2.2.2.2.2 a ha''
    have hres := hfold_max ((zeroBitList m :: ts).filter fun a ↦ isProperAncBitList m a t)
      (zeroBitList m) List.mem_cons_self (length_zeroBitList m)
      ⟨by rw [toQVertex_zeroBitList]; exact isAncestor_zero _,
        by rw [toQVertex_zeroBitList, level_zero]; exact ht_lev_pos⟩
      (fun a ha ↦ by
        obtain ⟨ha1, ha2⟩ := List.mem_filter.mp ha
        exact ⟨ha1, (hprop_iff a ha1).mp ha2⟩)
    refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun a haR ha_anc ha_ne ↦ ?_⟩
    obtain ⟨ab, hab, rfl⟩ := mem_subFinset_iff.mp haR
    have hlt_ab : level (toQVertex m ab) < level (toQVertex m t) := by
      have hle := level_le_of_isAncestor ha_anc
      have hne_lev : level (toQVertex m ab) ≠ level (toQVertex m t) := by
        intro heq
        have hd0 : hammingDist (toQVertex m ab) (toQVertex m t) = 0 := by
          rw [hammingDist_eq_level_sub_of_isAncestor ha_anc]; omega
        exact ha_ne (hammingDist_eq_zero.mp hd0)
      omega
    have hab_in : ab ∈ (zeroBitList m :: ts).filter fun u ↦ isProperAncBitList m u t :=
      List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hab,
        (hprop_iff ab (List.mem_cons_of_mem _ hab)).mpr ⟨ha_anc, hlt_ab⟩⟩
    exact hres.2.2.2.2.2 ab hab_in
  have hdist_le : ∀ t ∈ ts, t ≠ zeroBitList m →
      hammingDist (toQVertex m (bestTerminalAnc m ts t)) (toQVertex m t) ≤
        optSteinerNodes m R + 1 := by
    intro t ht htne0
    have htR : toQVertex m t ∈ R := mem_subFinset_iff.mpr ⟨t, ht, rfl⟩
    have hspec := hanc_spec t ht htne0
    have hwalk : ∀ (v : QVertex m), v ∈ T.verts → v ≠ zeroVertex m →
        ∃ (b : QVertex m) (S : Finset (QVertex m)),
          b ∈ R ∧ IsAncestor b v ∧ b ≠ v ∧ S ⊆ T.verts \ R ∧
            (∀ w ∈ S, level w < level v) ∧ hammingDist b v ≤ S.card + 1 := by
      intro v hv hvne0
      induction hlev : level v using Nat.strong_induction_on generalizing v with
      | _ k ih =>
        obtain ⟨u, huE, _⟩ := T.existsUnique_parent hv hvne0
        have huV : u ∈ T.verts := (T.edges_mem_verts (u, v) huE).1
        have hadj : (directedHypercube m).Adj u v := T.edges_directed (u, v) huE
        have hu_lev : level u < k := by have := level_eq_add_one_of_adj hadj; omega
        by_cases huR : u ∈ R
        · refine ⟨u, ∅, huR, isAncestor_of_adj hadj,
            fun h ↦ by have := level_eq_add_one_of_adj hadj; rw [h] at this; omega,
            Finset.empty_subset _, by simp, by rw [hammingDist_eq_one_of_adj hadj]; simp⟩
        · have hune0 : u ≠ zeroVertex m := fun h ↦ huR (h ▸ h0)
          obtain ⟨b, S, hbR, hb_anc, _, hS_sub, hS_lev, hdist_bu⟩ :=
            ih (level u) hu_lev u huV hune0 rfl
          have hu_notS : u ∉ S := fun huS ↦ lt_irrefl (level u) (hS_lev u huS)
          refine ⟨b, insert u S, hbR, isAncestor_trans hb_anc (isAncestor_of_adj hadj),
            fun h ↦ by
              have h1 := level_le_of_isAncestor hb_anc
              have h2 := level_eq_add_one_of_adj hadj
              rw [h] at h1; omega,
            Finset.insert_subset (Finset.mem_sdiff.mpr ⟨huV, huR⟩) hS_sub,
            fun w hw ↦ by
              rcases Finset.mem_insert.mp hw with rfl | hwS
              · have := level_eq_add_one_of_adj hadj; omega
              · have := hS_lev w hwS; have := level_eq_add_one_of_adj hadj; omega,
            ?_⟩
          have h1 := hammingDist_eq_level_sub_of_isAncestor
            (isAncestor_trans hb_anc (isAncestor_of_adj hadj))
          have h2 := hammingDist_eq_level_sub_of_isAncestor hb_anc
          have h3 := level_eq_add_one_of_adj hadj
          have h4 := Finset.card_insert_of_notMem hu_notS
          omega
    have ht_vne0 : toQVertex m t ≠ zeroVertex m := by
      intro heq; apply htne0; rw [← toBitList_toQVertex (hwf t ht), heq, toBitList_zeroVertex]
    obtain ⟨b, S, hbR, hb_anc, hb_ne, hS_sub, _, hdist_bt⟩ :=
      hwalk (toQVertex m t) (T.terminals_subset htR) ht_vne0
    have hble := hspec.2.2.2.2 b hbR hb_anc hb_ne
    have hS_le : S.card ≤ optSteinerNodes m R := by
      have h1 := Finset.card_le_card hS_sub
      rw [Finset.card_sdiff_of_subset T.terminals_subset] at h1
      have hp := optSteinerNodes_eq_sub m R
      rw [← hT, T.cost_eq_verts_card_sub_one] at hp
      have hpos : 1 ≤ R.card := Finset.one_le_card.mpr ⟨zeroVertex m, h0⟩
      have hge := Finset.card_le_card T.terminals_subset
      omega
    have h1 := hammingDist_eq_level_sub_of_isAncestor hspec.2.2.1
    have h2 := hammingDist_eq_level_sub_of_isAncestor hb_anc
    omega
  set V : Finset (QVertex m) := ((pApproxNearAnc m ts).map (toQVertex m)).toFinset
  have hwfV : ∀ v ∈ pApproxNearAnc m ts, v.length = m := by
    intro v hv
    simp only [pApproxNearAnc, List.mem_cons, List.mem_flatMap] at hv
    rcases hv with rfl | ⟨t, ht, hvt⟩
    · exact length_zeroBitList m
    · by_cases ht0 : t = zeroBitList m
      · simp [ht0] at hvt
      · simp only [decide_eq_false ht0, Bool.false_eq_true, ↓reduceIte] at hvt
        exact (osePathVertsList_spec (hanc_spec t ht ht0).2.1 (hwf t ht)
          (hanc_spec t ht ht0).2.2.1).2.1 v hvt
  have h0_V : zeroVertex m ∈ V := by
    rw [← toQVertex_zeroBitList m]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)
  have hR_sub_V : R ⊆ V := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_subFinset_iff.mp hv
    by_cases ht0 : t = zeroBitList m
    · subst ht0; rw [toQVertex_zeroBitList]; exact h0_V
    · have hspec := hanc_spec t ht ht0
      have hne_a : toQVertex m (bestTerminalAnc m ts t) ≠ toQVertex m t := by
        intro heq; have := hspec.2.2.2.1; rw [heq] at this; exact lt_irrefl _ this
      have ht_in := (osePathVertsList_spec hspec.2.1 (hwf t ht) hspec.2.2.1).2.2.1 hne_a
      exact List.mem_toFinset.mpr (List.mem_map_of_mem
        (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
          ⟨t, ht, by simp [ht0, ht_in]⟩)))
  have hclosed : isClosedVertsList m (pApproxNearAnc m ts) = true := by
    rw [isClosedVertsList_eq_true_iff hwfV]
    intro v hv hne0
    obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    simp only [pApproxNearAnc, List.mem_cons, List.mem_flatMap] at hbs
    rcases hbs with rfl | ⟨t, ht, hbs_ose⟩
    · exact absurd (toQVertex_zeroBitList m) hne0
    · by_cases ht0 : t = zeroBitList m
      · simp [ht0] at hbs_ose
      · simp only [decide_eq_false ht0, Bool.false_eq_true, ↓reduceIte] at hbs_ose
        have hspec := hanc_spec t ht ht0
        obtain ⟨p, hp, hadj⟩ := (osePathVertsList_spec hspec.2.1 (hwf t ht) hspec.2.2.1).2.2.2
          bs hbs_ose
        refine ⟨toQVertex m p, ?_, hadj⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · rcases List.mem_cons.mp hspec.1 with heq | hmem
          · rw [heq, toQVertex_zeroBitList]; exact h0_V
          · exact hR_sub_V (mem_subFinset_iff.mpr ⟨_, hmem, rfl⟩)
        · exact List.mem_toFinset.mpr (List.mem_map_of_mem
            (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨t, ht, by simp [ht0, hp']⟩)))
  have hcard_flat : ∀ (B : ℕ),
      (∀ t ∈ ts, t ≠ zeroBitList m →
        hammingDist (toQVertex m (bestTerminalAnc m ts t)) (toQVertex m t) ≤ B) →
      V.card - 1 ≤ B * (R.card - 1) := by
    intro B hB
    have hts_nz_card : (ts.filter fun t ↦ !decide (t = zeroBitList m)).length = R.card - 1 := by
      have hnd' : ((ts.filter fun t ↦ !decide (t = zeroBitList m)).map (toQVertex m)).Nodup := by
        refine (hnd.filter _).map_on ?_
        intro a ha b hb heq
        rw [← toBitList_toQVertex (hwf a (List.mem_filter.mp ha).1),
          ← toBitList_toQVertex (hwf b (List.mem_filter.mp hb).1), heq]
      have hset : R.erase (zeroVertex m) =
          ((ts.filter fun t ↦ !decide (t = zeroBitList m)).map (toQVertex m)).toFinset := by
        ext v
        simp only [Finset.mem_erase, R, mem_subFinset_iff, List.mem_toFinset, List.mem_map,
          List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · rintro ⟨hne, t, ht, rfl⟩
          exact ⟨t, ⟨ht, fun h ↦ hne (by rw [h, toQVertex_zeroBitList])⟩, rfl⟩
        · rintro ⟨t, ⟨ht, hne⟩, rfl⟩
          refine ⟨fun heq ↦ hne ?_, t, ht, rfl⟩
          rw [← toBitList_toQVertex (hwf t ht), heq, toBitList_zeroVertex]
      rw [← Finset.card_erase_of_mem h0, hset, List.toFinset_card_of_nodup hnd', List.length_map]
    have hflat_le : (ts.flatMap fun t ↦
        if decide (t = zeroBitList m) then [] else
          osePathVertsList m (bestTerminalAnc m ts t) t).length ≤ B * (R.card - 1) := by
      rw [List.length_flatMap, ← hts_nz_card]
      have hgen : ∀ l : List (List Bool), (∀ t ∈ l, t ∈ ts) →
          (l.map fun t ↦ (if decide (t = zeroBitList m) then [] else
            osePathVertsList m (bestTerminalAnc m ts t) t).length).sum ≤
            B * (l.filter fun t ↦ !decide (t = zeroBitList m)).length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons t l' ih =>
          intro hl
          have ht := hl t List.mem_cons_self
          have ih' := ih (fun u hu ↦ hl u (List.mem_cons_of_mem _ hu))
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          by_cases ht0 : t = zeroBitList m
          · simp only [ht0, decide_true, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
              List.length_nil, zero_add]
            exact ih'
          · simp only [decide_eq_false ht0, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
              List.length_cons, Nat.mul_succ]
            have hspec := hanc_spec t ht ht0
            have hlen := (osePathVertsList_spec hspec.2.1 (hwf t ht) hspec.2.2.1).1
            have hbt := hB t ht ht0
            omega
      exact hgen ts fun _ h ↦ h
    have hV_le : V.card ≤ 1 + B * (R.card - 1) := by
      calc V.card ≤ ((pApproxNearAnc m ts).map (toQVertex m)).length := List.toFinset_card_le _
        _ = 1 + (ts.flatMap fun t ↦ if decide (t = zeroBitList m) then [] else
            osePathVertsList m (bestTerminalAnc m ts t) t).length := by
            simp [pApproxNearAnc, add_comm]
        _ ≤ 1 + B * (R.card - 1) := Nat.add_le_add_left hflat_le 1
    omega
  refine ⟨hwfV, h0_V, hR_sub_V, hclosed, hcard_flat _ hdist_le, fun hR2 ↦ ?_⟩
  have hR2_le : V.card - 1 ≤ optCost m R * (R.card - 1) := by
    refine hcard_flat (optCost m R) fun t ht htne0 ↦ ?_
    have hspec := hanc_spec t ht htne0
    have htR : toQVertex m t ∈ R := mem_subFinset_iff.mpr ⟨t, ht, rfl⟩
    have h1 := hammingDist_eq_level_sub_of_isAncestor hspec.2.2.1
    have h2 : level (toQVertex m t) ≤ optCost m R := by
      rw [← hT]
      have hpath_le : ∀ v ∈ T.verts, level v ≤ T.cost := by
        intro v hv
        have hrec := T.reachable_of_mem_verts hv
        have hlev_card : ∀ (w : QVertex m), Relation.ReflTransGen (fun a b ↦ (a, b) ∈ T.edges)
            (zeroVertex m) w → ∀ k ≤ level w, ∃ u ∈ T.verts, level u = k := by
          intro w hw
          induction hw with
          | refl =>
            intro k hk
            rw [level_zero] at hk
            exact ⟨zeroVertex m, T.root_mem, by rw [level_zero]; omega⟩
          | @tail a b _ hab ih =>
            intro k hk
            have hstep : level b = level a + 1 :=
              level_eq_add_one_of_adj (T.edges_directed (a, b) hab)
            by_cases hkeq : k = level b
            · exact ⟨b, (T.edges_mem_verts (a, b) hab).2, hkeq.symm⟩
            · exact ih k (by omega)
        have hsub_img : Finset.range (level v + 1) ⊆ T.verts.image level := by
          intro k hk
          obtain ⟨u, huV, rfl⟩ := hlev_card v hrec k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          exact Finset.mem_image_of_mem level huV
        have hle1 : level v + 1 ≤ (T.verts.image level).card := by
          simpa using Finset.card_le_card hsub_img
        have hle2 := Finset.card_image_le (f := level) (s := T.verts)
        rw [T.cost_eq_verts_card_sub_one]
        omega
      exact hpath_le (toQVertex m t) (T.terminals_subset htR)
    omega
  rw [hR2] at hR2_le
  simpa using hR2_le

/-! ### Hitting-Set Approximation Bounds (`hittingSetDisjoint` and `hittingSetGreedy`) -/

private theorem hittingSetDisjoint_spec {m : ℕ} {ts tsNeed : List (List Bool)}
    (hwf : ∀ t ∈ ts, t.length = m) (h0 : zeroVertex m ∈ subFinset m ts)
    (hneed_sub : ∀ t ∈ tsNeed, t ∈ ts ∧ t ≠ zeroBitList m ∧ ∀ u ∈ ts, isDirArcBool m u t = false) :
    let R := subFinset m ts
    let H := hittingSetDisjoint m tsNeed
    (∀ u ∈ H, u.length = m ∧
      ∃ t ∈ tsNeed, (directedHypercube m).Adj (toQVertex m u) (toQVertex m t)) ∧
    (∀ t ∈ tsNeed, ∃ u ∈ H, (directedHypercube m).Adj (toQVertex m u) (toQVertex m t)) ∧
    H.length ≤ maxLevel R * optSteinerNodes m R := by
  set R := subFinset m ts
  obtain ⟨T, hT⟩ := exists_opt_arborescence m R
  have hSopt_card : (T.verts \ R).card = optSteinerNodes m R := by
    rw [Finset.card_sdiff_of_subset T.terminals_subset]
    have hp := optSteinerNodes_eq_sub m R
    rw [← hT, T.cost_eq_verts_card_sub_one] at hp
    have hpos : 1 ≤ R.card := Finset.one_le_card.mpr ⟨zeroVertex m, h0⟩
    have hge := Finset.card_le_card T.terminals_subset
    omega
  have hopt_par : ∀ t ∈ tsNeed, ∃ s ∈ T.verts \ R, (directedHypercube m).Adj s (toQVertex m t) := by
    intro t ht
    obtain ⟨ht_ts, htne0, hno_par⟩ := hneed_sub t ht
    have htR : toQVertex m t ∈ R := mem_subFinset_iff.mpr ⟨t, ht_ts, rfl⟩
    have ht_vne0 : toQVertex m t ≠ zeroVertex m := by
      intro heq; apply htne0; rw [← toBitList_toQVertex (hwf t ht_ts), heq, toBitList_zeroVertex]
    obtain ⟨s, hsE, _⟩ := T.existsUnique_parent (T.terminals_subset htR) ht_vne0
    have hsV : s ∈ T.verts := (T.edges_mem_verts (s, toQVertex m t) hsE).1
    have hadj : (directedHypercube m).Adj s (toQVertex m t) :=
      T.edges_directed (s, toQVertex m t) hsE
    have hs_notR : s ∉ R := by
      intro hsR
      obtain ⟨ub, hub, rfl⟩ := mem_subFinset_iff.mp hsR
      have htrue := isDirArcBool_eq_true_iff.mpr ⟨hwf ub hub, hwf t ht_ts, hadj⟩
      exact Bool.noConfusion ((hno_par ub hub).symm.trans htrue)
    exact ⟨s, Finset.mem_sdiff.mpr ⟨hsV, hs_notR⟩, hadj⟩
  have hfold : ∀ (L H : List (List Bool)),
      (∀ t ∈ L, t ∈ tsNeed) →
      (∀ u ∈ H, u.length = m ∧ ∃ t ∈ tsNeed,
        (directedHypercube m).Adj (toQVertex m u) (toQVertex m t)) →
      H.length ≤ maxLevel R * ((T.verts \ R).filter fun s ↦ toBitList s ∈ H).card →
      let H' := L.foldl (fun acc t ↦
        let pars := bitListParents m t
        if pars.any (fun u ↦ acc.any fun h ↦ decide (h = u)) then acc else pars ++ acc) H
      (∀ u ∈ H', u.length = m ∧ ∃ t ∈ tsNeed,
        (directedHypercube m).Adj (toQVertex m u) (toQVertex m t)) ∧
      (∀ h ∈ H, h ∈ H') ∧
      (∀ t ∈ L, ∃ u ∈ H', (directedHypercube m).Adj (toQVertex m u) (toQVertex m t)) ∧
      H'.length ≤ maxLevel R * (T.verts \ R).card := by
    intro L
    induction L with
    | nil =>
      intro H _ hH hlen
      exact ⟨hH, fun _ h ↦ h, by simp,
        hlen.trans (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))⟩
    | cons t L' ih =>
      intro H hL hH hlen
      have ht_need := hL t List.mem_cons_self
      have ht_ts := (hneed_sub t ht_need).1
      simp only [List.foldl_cons]
      by_cases hhit : ((bitListParents m t).any fun u ↦ H.any fun h ↦ decide (h = u)) = true
      · simp only [hhit, ↓reduceIte]
        obtain ⟨u, hu_par, hu_in⟩ := List.any_eq_true.mp hhit
        obtain ⟨h, hhH, heq⟩ := List.any_eq_true.mp hu_in
        have heq' : h = u := decide_eq_true_eq.mp heq
        subst heq'
        have hu_adj := (mem_bitListParents_iff.mp hu_par).2
        have hres := ih H (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)) hH hlen
        refine ⟨hres.1, hres.2.1, fun x hx ↦ ?_, hres.2.2.2⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨h, hres.2.1 h hhH, hu_adj⟩
        · exact hres.2.2.1 x hx'
      · have hf : ((bitListParents m t).any fun u ↦ H.any fun h ↦ decide (h = u)) = false := by
          cases h : (bitListParents m t).any fun u ↦ H.any fun h ↦ decide (h = u) <;> simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨s, hs_S, hs_adj⟩ := hopt_par t ht_need
        have hs_par : toBitList s ∈ bitListParents m t :=
          mem_bitListParents_iff.mpr ⟨length_toBitList s, by rwa [toQVertex_toBitList]⟩
        have hs_notH : toBitList s ∉ H := by
          intro hmem
          have htrue : ((bitListParents m t).any fun u ↦ H.any fun h ↦ decide (h = u)) = true :=
            List.any_eq_true.mpr ⟨toBitList s, hs_par,
              List.any_eq_true.mpr ⟨toBitList s, hmem, decide_eq_true rfl⟩⟩
          exact Bool.noConfusion (hf.symm.trans htrue)
        have hH' : ∀ u ∈ bitListParents m t ++ H,
            u.length = m ∧ ∃ x ∈ tsNeed,
              (directedHypercube m).Adj (toQVertex m u) (toQVertex m x) := by
          intro u hu
          rcases List.mem_append.mp hu with hup | huH
          · obtain ⟨hul, huadj⟩ := mem_bitListParents_iff.mp hup
            exact ⟨hul, t, ht_need, huadj⟩
          · exact hH u huH
        have hcard_inc : ((T.verts \ R).filter fun v ↦ toBitList v ∈ H).card + 1 ≤
            ((T.verts \ R).filter fun v ↦ toBitList v ∈ bitListParents m t ++ H).card := by
          have hsub : insert s ((T.verts \ R).filter fun v ↦ toBitList v ∈ H) ⊆
              (T.verts \ R).filter fun v ↦ toBitList v ∈ bitListParents m t ++ H := by
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv'
            · exact Finset.mem_filter.mpr ⟨hs_S, List.mem_append_left _ hs_par⟩
            · obtain ⟨hvS, hvH⟩ := Finset.mem_filter.mp hv'
              exact Finset.mem_filter.mpr ⟨hvS, List.mem_append_right _ hvH⟩
          have hs_not_f : s ∉ (T.verts \ R).filter fun v ↦ toBitList v ∈ H :=
            fun h ↦ hs_notH (Finset.mem_filter.mp h).2
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hs_not_f] at h1
          exact h1
        have hlev_t : level (toQVertex m t) ≤ maxLevel R :=
          level_le_maxLevel (mem_subFinset_iff.mpr ⟨t, ht_ts, rfl⟩)
        have hlen' : (bitListParents m t ++ H).length ≤ maxLevel R *
            ((T.verts \ R).filter fun v ↦ toBitList v ∈ bitListParents m t ++ H).card := by
          rw [List.length_append, length_bitListParents_eq]
          calc level (toQVertex m t) + H.length
              ≤ maxLevel R + maxLevel R * ((T.verts \ R).filter fun v ↦ toBitList v ∈ H).card :=
                Nat.add_le_add hlev_t hlen
            _ = maxLevel R * (((T.verts \ R).filter fun v ↦ toBitList v ∈ H).card + 1) := by ring
            _ ≤ maxLevel R * ((T.verts \ R).filter fun v ↦
                toBitList v ∈ bitListParents m t ++ H).card := Nat.mul_le_mul_left _ hcard_inc
        have hres := ih (bitListParents m t ++ H) (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
          hH' hlen'
        refine ⟨hres.1, fun h hhH ↦ hres.2.1 h (List.mem_append_right _ hhH), fun x hx ↦ ?_,
          hres.2.2.2⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨toBitList s, hres.2.1 _ (List.mem_append_left _ hs_par),
            by rwa [toQVertex_toBitList]⟩
        · exact hres.2.2.1 x hx'
  have hres := hfold tsNeed [] (fun _ h ↦ h) (by simp) (by simp)
  exact ⟨hres.1, hres.2.2.1, by simpa [hittingSetDisjoint, hSopt_card] using hres.2.2.2⟩

private theorem hittingSetGreedy_spec {m : ℕ} {ts tsNeed : List (List Bool)}
    (hwf : ∀ t ∈ ts, t.length = m) (h0 : zeroVertex m ∈ subFinset m ts)
    (hneed_sub : ∀ t ∈ tsNeed, t ∈ ts ∧ t ≠ zeroBitList m ∧ ∀ u ∈ ts, isDirArcBool m u t = false)
    (hneed_len : tsNeed.length ≤ (subFinset m ts).card) :
    let R := subFinset m ts
    let H := hittingSetGreedy m tsNeed
    (∀ u ∈ H, u.length = m ∧
      ∃ t ∈ tsNeed, (directedHypercube m).Adj (toQVertex m u) (toQVertex m t)) ∧
    (∀ t ∈ tsNeed, ∃ u ∈ H, (directedHypercube m).Adj (toQVertex m u) (toQVertex m t)) ∧
    (H.length : ℝ) ≤ (Real.log (R.card : ℝ) + 1) * (optSteinerNodes m R : ℝ) := by
  set R := subFinset m ts
  obtain ⟨T, hT⟩ := exists_opt_arborescence m R
  have hSopt_card : (T.verts \ R).card = optSteinerNodes m R := by
    rw [Finset.card_sdiff_of_subset T.terminals_subset]
    have hp := optSteinerNodes_eq_sub m R
    rw [← hT, T.cost_eq_verts_card_sub_one] at hp
    have hpos : 1 ≤ R.card := Finset.one_le_card.mpr ⟨zeroVertex m, h0⟩
    have hge := Finset.card_le_card T.terminals_subset
    omega
  have hopt_par : ∀ t ∈ tsNeed, ∃ s ∈ T.verts \ R, (directedHypercube m).Adj s (toQVertex m t) := by
    intro t ht
    obtain ⟨ht_ts, htne0, hno_par⟩ := hneed_sub t ht
    have htR : toQVertex m t ∈ R := mem_subFinset_iff.mpr ⟨t, ht_ts, rfl⟩
    have ht_vne0 : toQVertex m t ≠ zeroVertex m := by
      intro heq; apply htne0; rw [← toBitList_toQVertex (hwf t ht_ts), heq, toBitList_zeroVertex]
    obtain ⟨s, hsE, _⟩ := T.existsUnique_parent (T.terminals_subset htR) ht_vne0
    have hsV : s ∈ T.verts := (T.edges_mem_verts (s, toQVertex m t) hsE).1
    have hadj : (directedHypercube m).Adj s (toQVertex m t) :=
      T.edges_directed (s, toQVertex m t) hsE
    have hs_notR : s ∉ R := by
      intro hsR
      obtain ⟨ub, hub, rfl⟩ := mem_subFinset_iff.mp hsR
      have htrue := isDirArcBool_eq_true_iff.mpr ⟨hwf ub hub, hwf t ht_ts, hadj⟩
      exact Bool.noConfusion ((hno_par ub hub).symm.trans htrue)
    exact ⟨s, Finset.mem_sdiff.mpr ⟨hsV, hs_notR⟩, hadj⟩
  set candPars := (tsNeed.flatMap (bitListParents m)).eraseDupsBy fun a b ↦ decide (a = b)
  have hcand_spec : ∀ u ∈ candPars,
      u.length = m ∧ ∃ t ∈ tsNeed, (directedHypercube m).Adj (toQVertex m u) (toQVertex m t) := by
    intro u hu
    obtain ⟨t, ht, hup⟩ := List.mem_flatMap.mp (List.mem_eraseDupsBy_eq.mp hu)
    obtain ⟨hul, huadj⟩ := mem_bitListParents_iff.mp hup
    exact ⟨hul, t, ht, huadj⟩
  have hpigeon : ∀ (rem : List (List Bool)), (∀ t ∈ rem, t ∈ tsNeed) → rem ≠ [] →
      candPars ≠ [] ∧
      ∃ u ∈ candPars,
        1 ≤ (rem.filter fun t ↦ isDirArcBool m u t).length ∧
        rem.length ≤ (T.verts \ R).card * (rem.filter fun t ↦ isDirArcBool m u t).length := by
    intro rem hrem hrem_ne
    have hhit_s : ∀ t ∈ rem, ∃ s ∈ T.verts \ R,
        toBitList s ∈ candPars ∧ isDirArcBool m (toBitList s) t = true := by
      intro t ht
      have htn := hrem t ht
      obtain ⟨s, hsS, hadj⟩ := hopt_par t htn
      have hs_par : toBitList s ∈ bitListParents m t :=
        mem_bitListParents_iff.mpr ⟨length_toBitList s, by rwa [toQVertex_toBitList]⟩
      refine ⟨s, hsS, List.mem_eraseDupsBy_eq.mpr (List.mem_flatMap.mpr ⟨t, htn, hs_par⟩), ?_⟩
      exact isDirArcBool_eq_true_iff.mpr
        ⟨length_toBitList s, hwf t (hneed_sub t htn).1, by rwa [toQVertex_toBitList]⟩
    have hsum_ge : rem.length ≤
        ∑ s ∈ T.verts \ R, (rem.filter fun t ↦ isDirArcBool m (toBitList s) t).length := by
      have hgen : ∀ l : List (List Bool), (∀ t ∈ l, t ∈ rem) →
          l.length ≤
            ∑ s ∈ T.verts \ R, (l.filter fun t ↦ isDirArcBool m (toBitList s) t).length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons t l' ih =>
          intro hl
          have ih' := ih (fun u hu ↦ hl u (List.mem_cons_of_mem _ hu))
          obtain ⟨s₀, hs₀, _, hhit0⟩ := hhit_s t (hl t List.mem_cons_self)
          have hstep : ∑ s ∈ T.verts \ R,
              ((t :: l').filter fun x ↦ isDirArcBool m (toBitList s) x).length ≥
              (∑ s ∈ T.verts \ R,
                (l'.filter fun x ↦ isDirArcBool m (toBitList s) x).length) + 1 := by
            have hdecomp : ∀ s ∈ T.verts \ R,
                ((t :: l').filter fun x ↦ isDirArcBool m (toBitList s) x).length =
                  (l'.filter fun x ↦ isDirArcBool m (toBitList s) x).length +
                    if isDirArcBool m (toBitList s) t then 1 else 0 := by
              intro s _; rw [List.filter_cons]; split_ifs <;> simp
            rw [Finset.sum_congr rfl hdecomp, Finset.sum_add_distrib]
            have hone : 1 ≤ ∑ s ∈ T.verts \ R, if isDirArcBool m (toBitList s) t then 1 else 0 := by
              have hle := Finset.single_le_sum (f := fun s ↦
                if isDirArcBool m (toBitList s) t then 1 else 0) (fun _ _ ↦ Nat.zero_le _) hs₀
              simpa [hhit0] using hle
            omega
          simp only [List.length_cons]; omega
      exact hgen rem fun _ h ↦ h
    have hS_ne : (T.verts \ R).Nonempty := by
      cases rem with
      | nil => exact absurd rfl hrem_ne
      | cons t _ =>
        obtain ⟨s, hs, _, _⟩ := hhit_s t List.mem_cons_self
        exact ⟨s, hs⟩
    obtain ⟨sMax, hsMax, hmax⟩ := Finset.exists_max_image (T.verts \ R)
      (fun s ↦ (rem.filter fun t ↦ isDirArcBool m (toBitList s) t).length) hS_ne
    have hmul : rem.length ≤
        (T.verts \ R).card * (rem.filter fun t ↦ isDirArcBool m (toBitList sMax) t).length := by
      calc rem.length ≤ ∑ s ∈ T.verts \ R,
              (rem.filter fun t ↦ isDirArcBool m (toBitList s) t).length := hsum_ge
        _ ≤ ∑ _s ∈ T.verts \ R, (rem.filter fun t ↦ isDirArcBool m (toBitList sMax) t).length :=
            Finset.sum_le_sum fun s hs ↦ hmax s hs
        _ = (T.verts \ R).card * (rem.filter fun t ↦ isDirArcBool m (toBitList sMax) t).length := by
            rw [Finset.sum_const, smul_eq_mul]
    have hcnt_pos : 1 ≤ (rem.filter fun t ↦ isDirArcBool m (toBitList sMax) t).length := by
      have hrem_pos : 1 ≤ rem.length := by
        cases rem with | nil => exact absurd rfl hrem_ne | cons _ _ => simp
      by_contra h0c
      have : (rem.filter fun t ↦ isDirArcBool m (toBitList sMax) t).length = 0 := by omega
      rw [this, mul_zero] at hmul; omega
    obtain ⟨t₀, ht₀⟩ : ∃ t₀, t₀ ∈ rem.filter fun t ↦ isDirArcBool m (toBitList sMax) t := by
      cases hfl : rem.filter fun t ↦ isDirArcBool m (toBitList sMax) t with
      | nil => rw [hfl] at hcnt_pos; simp at hcnt_pos
      | cons a as => exact ⟨a, List.mem_cons_self⟩
    obtain ⟨ht₀_rem, ht₀_arc⟩ := List.mem_filter.mp ht₀
    have hsMax_cand : toBitList sMax ∈ candPars := by
      have htn := hrem t₀ ht₀_rem
      have hadj := (isDirArcBool_eq_true_iff.mp ht₀_arc).2.2
      rw [toQVertex_toBitList] at hadj
      exact List.mem_eraseDupsBy_eq.mpr (List.mem_flatMap.mpr
        ⟨t₀, htn, mem_bitListParents_iff.mpr ⟨length_toBitList sMax, by rwa [toQVertex_toBitList]⟩⟩)
    refine ⟨fun hnil ↦ by rw [hnil] at hsMax_cand; simp at hsMax_cand,
      toBitList sMax, hsMax_cand, hcnt_pos, hmul⟩
  have hfold : ∀ (steps : ℕ) (rem H : List (List Bool)),
      rem.length ≤ steps →
      (∀ t ∈ rem, t ∈ tsNeed) →
      (∀ t ∈ tsNeed, t ∈ rem ∨
        ∃ u ∈ H, (directedHypercube m).Adj (toQVertex m u) (toQVertex m t)) →
      (∀ u ∈ H, u ∈ candPars) →
      let fin := (List.range steps).foldl (fun st _ ↦ greedyHitStep m candPars st) (rem, H)
      fin.1 = [] ∧
      (∀ u ∈ fin.2, u ∈ candPars) ∧
      (∀ t ∈ tsNeed, ∃ u ∈ fin.2, (directedHypercube m).Adj (toQVertex m u) (toQVertex m t)) ∧
      ((fin.2.length : ℝ) - (H.length : ℝ)) ≤
        ((T.verts \ R).card : ℝ) * harmSum rem.length := by
    intro steps
    induction steps with
    | zero =>
      intro rem H hlen _ hcov hH
      have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hnil
      refine ⟨rfl, hH, fun t ht ↦ ?_, by simp [harmSum]⟩
      rcases hcov t ht with h | h
      · simp at h
      · exact h
    | succ k ih =>
      intro rem H hlen hrem hcov hH
      rw [List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      dsimp only [Function.comp_apply]
      by_cases hmt : rem.isEmpty = true
      · have hstep0 : greedyHitStep m candPars (rem, H) = (rem, H) := by
          simp [greedyHitStep, hmt]
        rw [hstep0]
        have hnil : rem = [] := List.isEmpty_iff.mp hmt
        subst hnil
        exact ih [] H (Nat.zero_le k) (by simp) hcov hH
      · have hmt_f : rem.isEmpty = false := by cases h : rem.isEmpty <;> simp_all
        have hrem_ne : rem ≠ [] := List.isEmpty_eq_false_iff.mp hmt_f
        obtain ⟨hcand_ne, u₀, hu₀, hcnt0, hmul0⟩ := hpigeon rem hrem hrem_ne
        set best := candPars.foldl (fun b u ↦
          if decide ((rem.filter fun t ↦ isDirArcBool m b t).length <
              (rem.filter fun t ↦ isDirArcBool m u t).length) then u else b)
          (candPars.headD (zeroBitList m))
        have hstep1 : greedyHitStep m candPars (rem, H) =
            (rem.filter fun t ↦ !isDirArcBool m best t, best :: H) := by
          simp only [greedyHitStep, hmt_f, Bool.false_eq_true, ↓reduceIte, best]
        rw [hstep1]
        have hfold_best : ∀ (L : List (List Bool)) (acc : List Bool),
            acc ∈ candPars → (∀ u ∈ L, u ∈ candPars) →
            let res := L.foldl (fun b u ↦
              if decide ((rem.filter fun t ↦ isDirArcBool m b t).length <
                  (rem.filter fun t ↦ isDirArcBool m u t).length) then u else b) acc
            res ∈ candPars ∧
            (rem.filter fun t ↦ isDirArcBool m acc t).length ≤
              (rem.filter fun t ↦ isDirArcBool m res t).length ∧
            ∀ u ∈ L, (rem.filter fun t ↦ isDirArcBool m u t).length ≤
              (rem.filter fun t ↦ isDirArcBool m res t).length := by
          intro L
          induction L with
          | nil => intro acc ha _; exact ⟨ha, le_refl _, by simp⟩
          | cons x xs ihb =>
            intro acc ha hL
            simp only [List.foldl_cons]
            split_ifs with hlt
            · have hr := ihb x (hL x List.mem_cons_self)
                (fun u hu ↦ hL u (List.mem_cons_of_mem _ hu))
              have hlt' : (rem.filter fun t ↦ isDirArcBool m acc t).length <
                  (rem.filter fun t ↦ isDirArcBool m x t).length := decide_eq_true_eq.mp hlt
              refine ⟨hr.1, le_trans (le_of_lt hlt') hr.2.1, fun u hu ↦ ?_⟩
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact hr.2.1
              · exact hr.2.2 u hu'
            · have hr := ihb acc ha (fun u hu ↦ hL u (List.mem_cons_of_mem _ hu))
              have hge : (rem.filter fun t ↦ isDirArcBool m x t).length ≤
                  (rem.filter fun t ↦ isDirArcBool m acc t).length := by
                have : ¬ ((rem.filter fun t ↦ isDirArcBool m acc t).length <
                    (rem.filter fun t ↦ isDirArcBool m x t).length) := by simpa using hlt
                omega
              refine ⟨hr.1, hr.2.1, fun u hu ↦ ?_⟩
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact le_trans hge hr.2.1
              · exact hr.2.2 u hu'
        have hhead_in : candPars.headD (zeroBitList m) ∈ candPars := by
          cases hl : candPars with
          | nil => exact absurd hl hcand_ne
          | cons a as => simp
        have hbest_spec := hfold_best candPars (candPars.headD (zeroBitList m)) hhead_in
          (fun _ h ↦ h)
        have hbest_in : best ∈ candPars := hbest_spec.1
        have hbest_ge : (rem.filter fun t ↦ isDirArcBool m u₀ t).length ≤
            (rem.filter fun t ↦ isDirArcBool m best t).length := hbest_spec.2.2 u₀ hu₀
        set rem' := rem.filter fun t ↦ !isDirArcBool m best t
        set hit := rem.filter fun t ↦ isDirArcBool m best t
        have hpart : rem'.length + hit.length = rem.length := by
          have hgen : ∀ l : List (List Bool),
              (l.filter fun t ↦ !isDirArcBool m best t).length +
                (l.filter fun t ↦ isDirArcBool m best t).length = l.length := by
            intro l
            induction l with
            | nil => rfl
            | cons a as ihl =>
              rw [List.filter_cons, List.filter_cons]
              cases isDirArcBool m best a <;>
                simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                  List.length_cons] <;> omega
          exact hgen rem
        have hhit_pos : 1 ≤ hit.length := le_trans hcnt0 hbest_ge
        have hrem'_le : rem'.length ≤ k := by omega
        have hrem'_sub : ∀ t ∈ rem', t ∈ tsNeed := fun t ht ↦ hrem t (List.mem_filter.mp ht).1
        have hcov' : ∀ t ∈ tsNeed, t ∈ rem' ∨
            ∃ u ∈ best :: H, (directedHypercube m).Adj (toQVertex m u) (toQVertex m t) := by
          intro t ht
          rcases hcov t ht with htr | ⟨u, hu, hadj⟩
          · cases ha : isDirArcBool m best t
            · exact Or.inl (List.mem_filter.mpr ⟨htr, by simp [ha]⟩)
            · exact Or.inr ⟨best, List.mem_cons_self, (isDirArcBool_eq_true_iff.mp ha).2.2⟩
          · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, hadj⟩
        have hH' : ∀ u ∈ best :: H, u ∈ candPars := by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hbest_in
          · exact hH u hu'
        have hres := ih rem' (best :: H) hrem'_le hrem'_sub hcov' hH'
        refine ⟨hres.1, hres.2.1, hres.2.2.1, ?_⟩
        have hres_bnd := hres.2.2.2
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hres_bnd
        have hrem_pos : 0 < rem.length := by omega
        have hrem_eq : rem'.length = rem.length - hit.length := by omega
        have hstep_harm :=
          harmSum_sub_ge_div (m := rem.length) (k := hit.length) (by omega)
        rw [← hrem_eq] at hstep_harm
        have hmul_best : (rem.length : ℝ) ≤ ((T.verts \ R).card : ℝ) * (hit.length : ℝ) := by
          have hnat : rem.length ≤ (T.verts \ R).card * hit.length :=
            hmul0.trans (Nat.mul_le_mul_left _ hbest_ge)
          exact_mod_cast hnat
        have hone_le : (1 : ℝ) ≤
            ((T.verts \ R).card : ℝ) * ((hit.length : ℝ) / (rem.length : ℝ)) := by
          have hposR : (0 : ℝ) < (rem.length : ℝ) := by positivity
          rw [mul_div_assoc', le_div_iff₀ hposR, one_mul]
          exact hmul_best
        have hstep_le : (1 : ℝ) ≤
            ((T.verts \ R).card : ℝ) * (harmSum rem.length - harmSum rem'.length) :=
          hone_le.trans (mul_le_mul_of_nonneg_left hstep_harm (by positivity))
        linarith
  have hres := hfold tsNeed.length tsNeed [] (le_refl _) (fun _ h ↦ h) (fun t ht ↦ Or.inl ht)
    (by simp)
  refine ⟨fun u hu ↦ hcand_spec u (hres.2.1 u hu), hres.2.2.1, ?_⟩
  have hbnd := hres.2.2.2
  simp only [List.length_nil, Nat.cast_zero, sub_zero, hSopt_card] at hbnd
  cases hlen0 : tsNeed.length with
  | zero =>
    have hh0 : harmSum 0 = 0 := by simp [harmSum]
    rw [hlen0, hh0, mul_zero] at hbnd
    have hRpos : (1 : ℝ) ≤ (R.card : ℝ) := by
      exact_mod_cast Finset.one_le_card.mpr ⟨zeroVertex m, h0⟩
    have hlog_nn : 0 ≤ Real.log (R.card : ℝ) := Real.log_nonneg hRpos
    have hrhs_nn : 0 ≤ (Real.log (R.card : ℝ) + 1) * (optSteinerNodes m R : ℝ) := by positivity
    unfold hittingSetGreedy
    dsimp only
    rw [hlen0]
    exact hbnd.trans hrhs_nn
  | succ k =>
    have h1 : harmSum tsNeed.length ≤ 1 + Real.log (tsNeed.length : ℝ) :=
      harmSum_le_one_add_log (by omega)
    have h2 : Real.log (tsNeed.length : ℝ) ≤ Real.log (R.card : ℝ) :=
      Real.log_le_log (by rw [hlen0]; positivity) (by exact_mod_cast hneed_len)
    calc ((hittingSetGreedy m tsNeed).length : ℝ)
        ≤ (optSteinerNodes m R : ℝ) * harmSum tsNeed.length := hbnd
      _ ≤ (optSteinerNodes m R : ℝ) * (1 + Real.log (R.card : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (Real.log (R.card : ℝ) + 1) * (optSteinerNodes m R : ℝ) := by ring

/-- Specification of `pApproxHittingSet`: parent-closed, spans `R`, and achieves cost at most
`(|R| - 1) + (ℓ - 1) * min ℓ (ln |R| + 1) * p_opt`. -/
theorem pApproxHittingSet_spec {m : ℕ} {ts : List (List Bool)}
    (hwf : ∀ t ∈ ts, t.length = m) (hnd : ts.Nodup) (h0 : zeroVertex m ∈ subFinset m ts) :
    let R := subFinset m ts
    let V : Finset (QVertex m) := ((pApproxHittingSet m ts).map (toQVertex m)).toFinset
    (∀ v ∈ pApproxHittingSet m ts, v.length = m) ∧
    zeroVertex m ∈ V ∧
    R ⊆ V ∧
    isClosedVertsList m (pApproxHittingSet m ts) = true ∧
    ((V.card - 1 : ℕ) : ℝ) ≤
      ((R.card - 1 : ℕ) : ℝ) +
        ((maxLevel R - 1 : ℕ) : ℝ) *
          min (maxLevel R : ℝ) (Real.log (R.card : ℝ) + 1) * (optSteinerNodes m R : ℝ) := by
  set R := subFinset m ts
  set tsNeed := ts.filter fun t ↦
    !(decide (t = zeroBitList m)) && !(ts.any fun u ↦ isDirArcBool m u t)
  have hneed_sub : ∀ t ∈ tsNeed,
      t ∈ ts ∧ t ≠ zeroBitList m ∧ ∀ u ∈ ts, isDirArcBool m u t = false := by
    intro t ht
    obtain ⟨ht_ts, hp⟩ := List.mem_filter.mp ht
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      List.any_eq_false] at hp
    exact ⟨ht_ts, hp.1, fun u hu ↦ by cases h : isDirArcBool m u t <;> simp_all⟩
  have hts_len_eq : ts.length = R.card := by
    have hnd_m : (ts.map (toQVertex m)).Nodup := by
      refine hnd.map_on fun a ha b hb heq ↦ ?_
      rw [← toBitList_toQVertex (hwf a ha), ← toBitList_toQVertex (hwf b hb), heq]
    rw [show R = (ts.map (toQVertex m)).toFinset from subFinset_eq_toFinset_map m ts,
      List.toFinset_card_of_nodup hnd_m, List.length_map]
  have hneed_len : tsNeed.length ≤ R.card := (List.length_filter_le _ ts).trans hts_len_eq.le
  obtain ⟨hd_wf, hd_cov, hd_len⟩ := hittingSetDisjoint_spec hwf h0 hneed_sub
  obtain ⟨hg_wf, hg_cov, hg_len⟩ := hittingSetGreedy_spec hwf h0 hneed_sub hneed_len
  set hDisj := hittingSetDisjoint m tsNeed
  set hGrd := hittingSetGreedy m tsNeed
  set H := if decide (hDisj.length ≤ hGrd.length) then hDisj else hGrd
  have hH_wf : ∀ u ∈ H,
      u.length = m ∧ ∃ t ∈ tsNeed, (directedHypercube m).Adj (toQVertex m u) (toQVertex m t) := by
    dsimp only [H]; split_ifs
    · exact hd_wf
    · exact hg_wf
  have hH_cov : ∀ t ∈ tsNeed,
      ∃ u ∈ H, (directedHypercube m).Adj (toQVertex m u) (toQVertex m t) := by
    dsimp only [H]; split_ifs
    · exact hd_cov
    · exact hg_cov
  have hH_len : (H.length : ℝ) ≤
      min (maxLevel R : ℝ) (Real.log (R.card : ℝ) + 1) * (optSteinerNodes m R : ℝ) := by
    have h1 : (H.length : ℝ) ≤ (maxLevel R : ℝ) * (optSteinerNodes m R : ℝ) := by
      have hnat : H.length ≤ hDisj.length := by
        dsimp only [H]
        split_ifs with h
        · exact le_refl _
        · simp only [decide_eq_true_eq] at h; omega
      exact_mod_cast hnat.trans hd_len
    have h2 : (H.length : ℝ) ≤ (Real.log (R.card : ℝ) + 1) * (optSteinerNodes m R : ℝ) := by
      have hnat : H.length ≤ hGrd.length := by
        dsimp only [H]; split_ifs with h
        · exact decide_eq_true_eq.mp h
        · exact le_refl _
      exact (Nat.cast_le.mpr hnat).trans hg_len
    rw [min_mul_of_nonneg _ _ (by positivity)]
    exact le_min h1 h2
  set V : Finset (QVertex m) := ((pApproxHittingSet m ts).map (toQVertex m)).toFinset
  have hwfV : ∀ v ∈ pApproxHittingSet m ts, v.length = m := by
    intro v hv
    simp only [pApproxHittingSet, List.mem_cons, List.mem_append, List.mem_flatMap] at hv
    rcases hv with rfl | hv_ts | ⟨u, huH, hv_ose⟩
    · exact length_zeroBitList m
    · exact hwf v hv_ts
    · exact (osePathVertsList_spec (length_zeroBitList m) (hH_wf u huH).1
        (by rw [toQVertex_zeroBitList]; exact isAncestor_zero _)).2.1 v hv_ose
  have h0_V : zeroVertex m ∈ V := by
    rw [← toQVertex_zeroBitList m]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)
  have hR_sub_V : R ⊆ V := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_subFinset_iff.mp hv
    exact List.mem_toFinset.mpr (List.mem_map_of_mem
      (List.mem_cons_of_mem _ (List.mem_append_left _ ht)))
  have hH_sub_V : ∀ u ∈ H, toQVertex m u ∈ V := by
    intro u huH
    by_cases hu0 : toQVertex m u = zeroVertex m
    · rw [hu0]; exact h0_V
    · have hu_in := (osePathVertsList_spec (u := zeroBitList m) (length_zeroBitList m)
        (hH_wf u huH).1 (by rw [toQVertex_zeroBitList]; exact isAncestor_zero _)).2.2.1
          (by rw [toQVertex_zeroBitList]; exact Ne.symm hu0)
      exact List.mem_toFinset.mpr (List.mem_map_of_mem
        (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, huH, hu_in⟩))))
  have hclosed : isClosedVertsList m (pApproxHittingSet m ts) = true := by
    rw [isClosedVertsList_eq_true_iff hwfV]
    intro v hv hne0
    obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    simp only [pApproxHittingSet, List.mem_cons, List.mem_append, List.mem_flatMap] at hbs
    rcases hbs with rfl | hbs_ts | ⟨u, huH, hbs_ose⟩
    · exact absurd (toQVertex_zeroBitList m) hne0
    · by_cases hpar_ts : ts.any (fun u ↦ isDirArcBool m u bs) = true
      · obtain ⟨u, hu_ts, harc⟩ := List.any_eq_true.mp hpar_ts
        exact ⟨toQVertex m u, hR_sub_V (mem_subFinset_iff.mpr ⟨u, hu_ts, rfl⟩),
          (isDirArcBool_eq_true_iff.mp harc).2.2⟩
      · have hpar_f : ts.any (fun u ↦ isDirArcBool m u bs) = false := by
          cases h : ts.any (fun u ↦ isDirArcBool m u bs) <;> simp_all
        have hbs_ne0 : bs ≠ zeroBitList m := by
          intro h; exact hne0 (by rw [h, toQVertex_zeroBitList])
        have hbs_need : bs ∈ tsNeed := List.mem_filter.mpr ⟨hbs_ts, by simp [hbs_ne0, hpar_f]⟩
        obtain ⟨u, huH, hadj⟩ := hH_cov bs hbs_need
        exact ⟨toQVertex m u, hH_sub_V u huH, hadj⟩
    · obtain ⟨p, hp, hadj⟩ := (osePathVertsList_spec (u := zeroBitList m) (length_zeroBitList m)
        (hH_wf u huH).1 (by rw [toQVertex_zeroBitList]; exact isAncestor_zero _)).2.2.2 bs hbs_ose
      refine ⟨toQVertex m p, ?_, hadj⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · rw [toQVertex_zeroBitList]; exact h0_V
      · exact List.mem_toFinset.mpr (List.mem_map_of_mem
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, huH, hp'⟩))))
  have hV_card_nat : V.card - 1 ≤ (R.card - 1) + (maxLevel R - 1) * H.length := by
    have hV_sub : V ⊆ R ∪ ((H.flatMap fun u ↦ osePathVertsList m (zeroBitList m) u).map
        (toQVertex m)).toFinset := by
      intro v hv
      obtain ⟨bs, hbs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      simp only [pApproxHittingSet, List.mem_cons, List.mem_append] at hbs
      rcases hbs with rfl | h1 | h2
      · rw [toQVertex_zeroBitList]; exact Finset.mem_union_left _ h0
      · exact Finset.mem_union_left _ (mem_subFinset_iff.mpr ⟨bs, h1, rfl⟩)
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map_of_mem h2))
    have hflat_le : (H.flatMap fun u ↦ osePathVertsList m (zeroBitList m) u).length ≤
        (maxLevel R - 1) * H.length := by
      rw [List.length_flatMap]
      have hgen : ∀ l : List (List Bool), (∀ u ∈ l, u ∈ H) →
          (l.map fun u ↦ (osePathVertsList m (zeroBitList m) u).length).sum ≤
            (maxLevel R - 1) * l.length := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons u l' ih =>
          intro hl
          have huH := hl u List.mem_cons_self
          have ih' := ih (fun w hw ↦ hl w (List.mem_cons_of_mem _ hw))
          obtain ⟨hu_len, t, ht_need, hadj⟩ := hH_wf u huH
          have hlen_u := (osePathVertsList_spec (u := zeroBitList m) (length_zeroBitList m) hu_len
            (by rw [toQVertex_zeroBitList]; exact isAncestor_zero _)).1
          rw [toQVertex_zeroBitList, ← level_eq_hammingDist_zero] at hlen_u
          have hlev_u : level (toQVertex m u) ≤ maxLevel R - 1 := by
            have hstep := level_eq_add_one_of_adj hadj
            have hle : level (toQVertex m t) ≤ maxLevel R :=
              level_le_maxLevel (mem_subFinset_iff.mpr ⟨t, (hneed_sub t ht_need).1, rfl⟩)
            omega
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
          omega
      exact hgen H fun _ h ↦ h
    have h1 := (Finset.card_le_card hV_sub).trans (Finset.card_union_le _ _)
    have h2 : (((H.flatMap fun u ↦ osePathVertsList m (zeroBitList m) u).map
        (toQVertex m)).toFinset).card ≤ (maxLevel R - 1) * H.length :=
      (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hflat_le)
    have hpos : 1 ≤ R.card := Finset.one_le_card.mpr ⟨zeroVertex m, h0⟩
    omega
  refine ⟨hwfV, h0_V, hR_sub_V, hclosed, ?_⟩
  have hcast : ((V.card - 1 : ℕ) : ℝ) ≤
      ((R.card - 1 : ℕ) : ℝ) + ((maxLevel R - 1 : ℕ) : ℝ) * (H.length : ℝ) := by
    exact_mod_cast hV_card_nat
  calc ((V.card - 1 : ℕ) : ℝ)
      ≤ ((R.card - 1 : ℕ) : ℝ) + ((maxLevel R - 1 : ℕ) : ℝ) * (H.length : ℝ) := hcast
    _ ≤ ((R.card - 1 : ℕ) : ℝ) + ((maxLevel R - 1 : ℕ) : ℝ) *
          (min (maxLevel R : ℝ) (Real.log (R.card : ℝ) + 1) * (optSteinerNodes m R : ℝ)) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hH_len (Nat.cast_nonneg _))
    _ = ((R.card - 1 : ℕ) : ℝ) + ((maxLevel R - 1 : ℕ) : ℝ) *
          min (maxLevel R : ℝ) (Real.log (R.card : ℝ) + 1) * (optSteinerNodes m R : ℝ) := by ring

/-- Basic well-formedness and terminal-containment properties of `pApproxExactP1`. -/
theorem pApproxExactP1_mem_props {m : ℕ} {ts : List (List Bool)}
    (hwf : ∀ t ∈ ts, t.length = m) :
    (∀ v ∈ pApproxExactP1 m ts, v.length = m) ∧
    zeroVertex m ∈ ((pApproxExactP1 m ts).map (toQVertex m)).toFinset ∧
    subFinset m ts ⊆ ((pApproxExactP1 m ts).map (toQVertex m)).toFinset := by
  have hc0 : ∀ v ∈ zeroBitList m :: ts, v.length = m := fun v hv ↦ by
    rcases List.mem_cons.mp hv with rfl | hv'
    · exact length_zeroBitList m
    · exact hwf v hv'
  refine ⟨?_, ?_, ?_⟩
  · intro v hv; simp only [pApproxExactP1] at hv; split_ifs at hv with hne
    · rcases List.mem_cons.mp hv with rfl | hv'
      · set g := (ts.flatMap (bitListParents m)).filter fun s ↦
          isClosedVertsList m (s :: zeroBitList m :: ts)
        have hmem : g.headD (zeroBitList m) ∈ g := by
          cases hl : g with | nil => simp [hl] at hne | cons a as => simp
        obtain ⟨t, _, htp⟩ := List.mem_flatMap.mp (List.mem_filter.mp hmem).1
        exact (mem_bitListParents_iff.mp htp).1
      · exact hc0 v hv'
    · exact hc0 v hv
  · rw [← toQVertex_zeroBitList m]; simp only [pApproxExactP1]; split_ifs
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)
  · intro v hv; obtain ⟨t, ht, rfl⟩ := mem_subFinset_iff.mp hv
    simp only [pApproxExactP1]; split_ifs
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
    · exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_cons_of_mem _ ht))

/-- Size-growth invariant of one `greedyHitStep`: `st.1` shrinks to a sublist and `st.2` grows by
at most one length-`m` bitstring. -/
theorem greedyHitStep_sublist_and_len {m : ℕ} {cand : List (List Bool)}
    (st : List (List Bool) × List (List Bool)) (hcand : ∀ u ∈ cand, u.length = m) :
    (greedyHitStep m cand st).1.Sublist st.1 ∧
    ((greedyHitStep m cand st).2 = st.2 ∨
      ∃ b : List Bool, b.length = m ∧ (greedyHitStep m cand st).2 = b :: st.2) := by
  unfold greedyHitStep; dsimp only
  split_ifs
  · exact ⟨List.Sublist.refl _, Or.inl rfl⟩
  · have hbest_len : ∀ (L : List (List Bool)) (acc : List Bool),
        acc.length = m → (∀ u ∈ L, u.length = m) →
        (L.foldl (fun b u ↦
          if decide ((st.1.filter fun t ↦ isDirArcBool m b t).length <
              (st.1.filter fun t ↦ isDirArcBool m u t).length) then u else b) acc).length = m := by
      intro L; induction L with
      | nil => intro acc h _; exact h
      | cons x xs ih =>
        intro acc h hL; simp only [List.foldl_cons]; split_ifs
        · exact ih x (hL x List.mem_cons_self) (fun u hu ↦ hL u (List.mem_cons_of_mem _ hu))
        · exact ih acc h (fun u hu ↦ hL u (List.mem_cons_of_mem _ hu))
    have hhd : (cand.headD (zeroBitList m)).length = m := by
      cases hl : cand with
      | nil => exact length_zeroBitList m
      | cons a as => exact hcand a (by simp [hl])
    exact ⟨List.filter_sublist, Or.inr ⟨_, hbest_len cand _ hhd hcand, rfl⟩⟩

/-- Specification of `pickBetterVerts`: given well-formed candidates `a, b` spanning `R ∪ {0^m}`
with `b` parent-closed, `pickBetterVerts m a b` returns a well-formed, parent-closed candidate
spanning `R ∪ {0^m}` with cardinality at most `|V(b)|` and (when `a` is closed) at most `|V(a)|`. -/
theorem pickBetterVerts_spec {m : ℕ} {R : Finset (QVertex m)} {a b : List (List Bool)}
    (ha_wf : ∀ v ∈ a, v.length = m) (hb_wf : ∀ v ∈ b, v.length = m)
    (ha_0 : zeroVertex m ∈ (a.map (toQVertex m)).toFinset)
    (hb_0 : zeroVertex m ∈ (b.map (toQVertex m)).toFinset)
    (ha_R : R ⊆ (a.map (toQVertex m)).toFinset) (hb_R : R ⊆ (b.map (toQVertex m)).toFinset)
    (hb_cl : isClosedVertsList m b = true) :
    let res := pickBetterVerts m a b
    let Va := (a.map (toQVertex m)).toFinset
    let Vb := (b.map (toQVertex m)).toFinset
    let Vr := (res.map (toQVertex m)).toFinset
    (∀ v ∈ res, v.length = m) ∧ zeroVertex m ∈ Vr ∧ R ⊆ Vr ∧
    isClosedVertsList m res = true ∧ Vr.card ≤ Vb.card ∧
    (isClosedVertsList m a = true → Vr.card ≤ Va.card) := by
  have hdeq : ∀ l : List (List Bool),
      ((l.eraseDupsBy fun u v ↦ decide (u = v)).map (toQVertex m)).toFinset =
        (l.map (toQVertex m)).toFinset := fun l ↦ by ext v; simp [List.mem_eraseDupsBy_eq]
  have hdwf : ∀ l : List (List Bool), (∀ v ∈ l, v.length = m) →
      ∀ v ∈ l.eraseDupsBy fun u v ↦ decide (u = v), v.length = m :=
    fun l h v hv ↦ h v (List.mem_eraseDupsBy_eq.mp hv)
  have hdlen : ∀ l : List (List Bool), (∀ v ∈ l, v.length = m) →
      (l.eraseDupsBy fun u v ↦ decide (u = v)).length = (l.map (toQVertex m)).toFinset.card := by
    intro l h
    have hnd : ((l.eraseDupsBy fun u v ↦ decide (u = v)).map (toQVertex m)).Nodup := by
      refine (List.nodup_eraseDupsBy_eq l).map_on fun x hx y hy heq ↦ ?_
      rw [← toBitList_toQVertex (hdwf l h x hx), ← toBitList_toQVertex (hdwf l h y hy), heq]
    rw [← hdeq l, List.toFinset_card_of_nodup hnd, List.length_map]
  have hda_wf := hdwf a ha_wf; have hdb_wf := hdwf b hb_wf
  have hdb_cl : isClosedVertsList m (b.eraseDupsBy fun u v ↦ decide (u = v)) = true := by
    rw [isClosedVertsList_eq_true_iff hdb_wf, hdeq b]
    exact (isClosedVertsList_eq_true_iff hb_wf).mp hb_cl
  unfold pickBetterVerts; dsimp only; rw [hdlen a ha_wf, hdlen b hb_wf, hdb_cl]
  cases hcond : (isClosedVertsList m (a.eraseDupsBy fun u v ↦ decide (u = v)) &&
      (!true || decide ((a.map (toQVertex m)).toFinset.card ≤ (b.map (toQVertex m)).toFinset.card)))
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hdeq b]
    refine ⟨hdb_wf, hb_0, hb_R, hdb_cl, le_refl _, fun ha_cl ↦ ?_⟩
    have hda_cl : isClosedVertsList m (a.eraseDupsBy fun u v ↦ decide (u = v)) = true := by
      rw [isClosedVertsList_eq_true_iff hda_wf, hdeq a]
      exact (isClosedVertsList_eq_true_iff ha_wf).mp ha_cl
    simp only [hda_cl, Bool.true_and, Bool.not_true, Bool.false_or,
      decide_eq_false_iff_not] at hcond
    omega
  · simp only [↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hcond
    rw [hdeq a]; exact ⟨hda_wf, ha_0, ha_R, hcond.1, hcond.2, fun _ ↦ le_refl _⟩

end Papers.arxiv_2110_02830
