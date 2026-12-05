module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Marta Piecyk, Paweł
   Rzążewski, "Faster 3-coloring of small-diameter graphs", arXiv:2104.13860,
   https://arxiv.org/abs/2104.13860. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.TwoSAT.PolyTime
public import Papers.arxiv_2104_13860.Defs
public import Papers.arxiv_2104_13860.Edwards
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Papers.arxiv_2104_13860.LayerStructure

/-!
# Polynomial-time 2-SAT base solvers for Section 5.1

This module implements polynomial-time 2-SAT reductions for the four base target-graph families
needed in Section 5.1 of Dębski, Piecyk, and Rzążewski (`arXiv:2104.13860`): graphs on at most
`2` vertices, `C₄`, loopless paths `P_k`, and single-loop paths `P_k^{\text{loop}}`.

## Main results

* `Papers.arxiv_2104_13860.listHColoringDiamLe_mem_P_of_card_le_two`,
  `listHColoringDiamEq_mem_P_of_card_le_two`: polynomial-time decidability when `|V(H)| ≤ 2`.
* `Papers.arxiv_2104_13860.listHColoringDiamLe_C4_mem_P`,
  `listHColoringDiamEq_C4_mem_P`: polynomial-time decidability for `H = C₄`.
* `Papers.arxiv_2104_13860.listHColoringDiamLe_path_mem_P`,
  `listHColoringDiamEq_path_mem_P`: polynomial-time decidability for `H = P_k`.
* `Papers.arxiv_2104_13860.listHColoringDiamLe_oneLoopPath_mem_P`,
  `listHColoringDiamEq_oneLoopPath_mem_P`: polynomial-time decidability for `H = P_k^{\text{loop}}`.
-/

public section

namespace Papers.arxiv_2104_13860

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Part 3: Polynomial-time 2-SAT base solvers for Section 5.1 (`|V| ≤ 2`, `C₄`, `P_k`,
`P_k^{\text{loop}}`) -/

section BasePolySolvers

open FinListGraph

private def rawCols (q : ℕ) (r : RawInstance) (u : ℕ) : List ℕ :=
  (List.range q).filter (fun c => rawHasColor q r u c)

private def rawC0 (q : ℕ) (r : RawInstance) (u : ℕ) : ℕ :=
  (rawCols q r u).headD 0

private def rawC1 (q : ℕ) (r : RawInstance) (u : ℕ) : ℕ :=
  ((rawCols q r u).drop 1).headD 0

private def rawPickColor (q : ℕ) (r : RawInstance) (u : ℕ) (b : Bool) : ℕ :=
  if b then rawC1 q r u else rawC0 q r u

private def rawEdwardsCNF {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) : CNF ℕ :=
  ((List.range r.1).flatMap fun u =>
    if rawListSize q r u == 0 then [[]]
    else if rawListSize q r u == 1 then [[(u, false)]]
    else []) ++
  ((List.range r.1).flatMap fun u =>
    (List.range r.1).flatMap fun v =>
      if rawAdj r u v then
        ([(false, false), (false, true), (true, false), (true, true)] : List (Bool × Bool)).flatMap
          fun p =>
            if !(rawHAdj H (rawPickColor q r u p.1) (rawPickColor q r v p.2)) then
              [[(u, !p.1), (v, !p.2)]]
            else []
      else [])

/-- Fixed-`H` executable 2-list homomorphism solver (`TwoSAT.solve (rawEdwardsCNF H r)`). -/
def rawEdwardsSolveH {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) : Bool :=
  TwoSAT.solve (rawEdwardsCNF H r)

@[fun_prop]
theorem computableInPolyTime_rawEdwardsSolveH {q : ℕ} (H : LoopGraph (Fin q))
    [DecidableRel H.Adj] :
    ComputableInPolyTime (rawEdwardsSolveH H) encRaw encBool := by
  unfold rawEdwardsSolveH
  have hcols : ComputableInPolyTime (fun p : RawInstance × ℕ => rawCols q p.1 p.2)
      (encPair encRaw encUnary) (encList encUnary) := by
    unfold rawCols
    exact ComputableInPolyTime.filterWithInput (encA := encUnary)
      (ComputableInPolyTime.const (List.range q)) (by fun_prop)
  have hc0 : ComputableInPolyTime (fun p : RawInstance × ℕ => rawC0 q p.1 p.2)
      (encPair encRaw encUnary) encUnary :=
    (ComputableInPolyTime.headD 0).comp hcols
  have hc1 : ComputableInPolyTime (fun p : RawInstance × ℕ => rawC1 q p.1 p.2)
      (encPair encRaw encUnary) encUnary :=
    (ComputableInPolyTime.headD 0).comp
      (ComputableInPolyTime.listDropWithInput hcols (ComputableInPolyTime.const 1))
  have hpick : ComputableInPolyTime
      (fun p : (RawInstance × ℕ) × Bool => rawPickColor q p.1.1 p.1.2 p.2)
      (encPair (encPair encRaw encUnary) encBool) encUnary := by
    unfold rawPickColor
    exact ComputableInPolyTime.ite' (by fun_prop) (hc1.comp (by fun_prop)) (hc0.comp (by fun_prop))
  have hconv : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary
  have hvcl : ComputableInPolyTime
      (fun r : RawInstance =>
        (List.range r.1).flatMap fun u =>
          if rawListSize q r u == 0 then [[]]
          else if rawListSize q r u == 1 then [[(u, false)]]
          else []) encRaw encCNF := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by fun_prop) ?_
    have hunit : ComputableInPolyTime (fun p : RawInstance × ℕ => [[(p.2, false)]])
        (encPair encRaw encUnary) encCNF := by fun_prop
    exact ComputableInPolyTime.ite' (by fun_prop) (ComputableInPolyTime.const [[]])
      (ComputableInPolyTime.ite' (by fun_prop) hunit (ComputableInPolyTime.const []))
  have hecl : ComputableInPolyTime
      (fun r : RawInstance =>
        (List.range r.1).flatMap fun u =>
          (List.range r.1).flatMap fun v =>
            if rawAdj r u v then
              ([(false, false), (false, true), (true, false), (true, true)] :
                  List (Bool × Bool)).flatMap
                fun p =>
                  if !(rawHAdj H (rawPickColor q r u p.1) (rawPickColor q r v p.2)) then
                    [[(u, !p.1), (v, !p.2)]]
                  else []
            else []) encRaw encCNF := by
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by fun_prop) ?_
    refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by fun_prop) ?_
    refine ComputableInPolyTime.ite' (by fun_prop) ?_ (ComputableInPolyTime.const [])
    refine ComputableInPolyTime.flatMapConst
      [(false, false), (false, true), (true, false), (true, true)] fun p _ => ?_
    have hcu : ComputableInPolyTime
        (fun x : (RawInstance × ℕ) × ℕ => rawPickColor q x.1.1 x.1.2 p.1)
        (encPair (encPair encRaw encUnary) encUnary) encUnary :=
      hpick.comp ((ComputableInPolyTime.fst _ _).prod (ComputableInPolyTime.const p.1))
    have hcv : ComputableInPolyTime
        (fun x : (RawInstance × ℕ) × ℕ => rawPickColor q x.1.1 x.2 p.2)
        (encPair (encPair encRaw encUnary) encUnary) encUnary :=
      hpick.comp
        ((((ComputableInPolyTime.fst encRaw encUnary).comp
          (ComputableInPolyTime.fst (encPair encRaw encUnary) encUnary)).prod
          (ComputableInPolyTime.snd (encPair encRaw encUnary) encUnary)).prod
          (ComputableInPolyTime.const p.2))
    have hcond : ComputableInPolyTime
        (fun x : (RawInstance × ℕ) × ℕ =>
          !(rawHAdj H (rawPickColor q x.1.1 x.1.2 p.1) (rawPickColor q x.1.1 x.2 p.2)))
        (encPair (encPair encRaw encUnary) encUnary) encBool :=
      ComputableInPolyTime.bool_not.comp (computableInPolyTime_rawHAdj' H hcu hcv)
    have hcl : ComputableInPolyTime
        (fun x : (RawInstance × ℕ) × ℕ => [[(x.1.2, !p.1), (x.2, !p.2)]])
        (encPair (encPair encRaw encUnary) encUnary) encCNF := by fun_prop
    exact ComputableInPolyTime.ite' hcond hcl (ComputableInPolyTime.const [])
  have hcnf : ComputableInPolyTime (rawEdwardsCNF H) encRaw encCNF := by
    unfold rawEdwardsCNF
    exact (ComputableInPolyTime.listAppend _).comp (hvcl.prod hecl)
  exact TwoSAT.computableInPolyTime_solve.comp hcnf

/-- Semantic correctness of `rawEdwardsSolveH H r` whenever every vertex has list size `≤ 2`. -/
theorem rawEdwardsSolveH_eq_true_iff {q : ℕ} (H : LoopGraph (Fin q)) [DecidableRel H.Adj]
    (r : RawInstance) (hr : RawValid q r)
    (hle2 : ∀ u : Fin r.1, ((rawToFinListGraph r hr).listFinset u).card ≤ 2) :
    rawEdwardsSolveH H r = true ↔
      HasListHomomorphism (rawToFinListGraph r hr).toSimpleGraph H
        (rawToFinListGraph r hr).listFinset := by
  unfold rawEdwardsSolveH
  rw [TwoSAT.solve_eq_true_iff, hasListHomomorphism_iff]
  have hw : ∀ c ∈ rawEdwardsCNF H r, c.length ≤ 2 := by
    intro c hc
    simp only [rawEdwardsCNF, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ⟨u, _, hc⟩ | ⟨u, _, v, _, hc⟩
    · split_ifs at hc
      · simp only [List.mem_singleton] at hc; subst hc; simp
      · simp only [List.mem_singleton] at hc; subst hc; simp
      · simp at hc
    · split_ifs at hc
      · simp only [List.mem_flatMap] at hc
        obtain ⟨p, _, hc⟩ := hc
        split_ifs at hc
        · simp only [List.mem_singleton] at hc; subst hc; simp
        · simp at hc
      · simp at hc
  rw [and_iff_right hw]
  have hcols_len : ∀ u : Fin r.1, (rawCols q r u.val).length = rawListSize q r u.val :=
    fun u => by simp [rawCols, rawListSize_eq_countP, List.countP_eq_length_filter]
  have hcols_nodup : ∀ u, (rawCols q r u).Nodup := fun u => (List.nodup_range).filter _
  have hcols_mem : ∀ u c, c ∈ rawCols q r u ↔ c < q ∧ rawHasColor q r u c = true :=
    fun u c => by simp [rawCols]
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    have hpos : ∀ u : Fin r.1, 0 < (rawCols q r u.val).length := by
      intro u
      rw [hcols_len]
      by_contra h0
      have hz : rawListSize q r u.val = 0 := by omega
      have hmem : [] ∈ rawEdwardsCNF H r := by
        simp only [rawEdwardsCNF, List.mem_append, List.mem_flatMap]
        left; exact ⟨u.val, List.mem_range.mpr u.isLt, by simp [hz]⟩
      have := hσ [] hmem; simp at this
    have hidx : ∀ u : Fin r.1, rawPickColor q r u.val (σ u.val) ∈ rawCols q r u.val := by
      intro u
      have hp := hpos u
      unfold rawPickColor rawC0 rawC1
      cases hcl : rawCols q r u.val with
      | nil => simp [hcl] at hp
      | cons a rest =>
        cases hσu : σ u.val with
        | false => simp
        | true =>
          cases rest with
          | nil =>
            exfalso
            have hsz1 : rawListSize q r u.val = 1 := by
              rw [← hcols_len u, hcl]; rfl
            have hmem : [(u.val, false)] ∈ rawEdwardsCNF H r := by
              simp only [rawEdwardsCNF, List.mem_append, List.mem_flatMap]
              left; exact ⟨u.val, List.mem_range.mpr u.isLt, by simp [hsz1]⟩
            have hcl' := hσ _ hmem
            simp [hσu] at hcl'
          | cons b rest' => simp
    let φ : Fin r.1 → Fin q := fun u =>
      ⟨rawPickColor q r u.val (σ u.val), ((hcols_mem u.val _).mp (hidx u)).1⟩
    refine ⟨φ, isListHomomorphism_iff.mpr ⟨?_, ?_⟩⟩
    · intro u v hadj
      by_contra hnadj
      have hmem : [(u.val, !(σ u.val)), (v.val, !(σ v.val))] ∈ rawEdwardsCNF H r := by
        simp only [rawEdwardsCNF, List.mem_append, List.mem_flatMap]
        right
        refine ⟨u.val, List.mem_range.mpr u.isLt, v.val, List.mem_range.mpr v.isLt, ?_⟩
        have hadj' : rawAdj r u.val v.val = true := hadj
        simp only [hadj', ite_true, List.mem_flatMap]
        refine ⟨(σ u.val, σ v.val), by cases σ u.val <;> cases σ v.val <;> decide, ?_⟩
        have hfalse : rawHAdj H (φ u).val (φ v).val = false := by
          cases h : rawHAdj H (φ u).val (φ v).val
          · rfl
          · exact absurd ((rawHAdj_eq_true_iff H (φ u) (φ v)).mp h) hnadj
        have hcond : (!(rawHAdj H (rawPickColor q r u.val (σ u.val))
            (rawPickColor q r v.val (σ v.val)))) = true := by
          simpa [φ] using congrArg not hfalse
        simp [hcond]
      have hcl := hσ _ hmem
      simp at hcl
    · intro u
      rw [FinListGraph.mem_listFinset]
      exact ((hcols_mem u.val _).mp (hidx u)).2
  · rintro ⟨φ, hφ⟩
    rw [isListHomomorphism_iff] at hφ
    let φ' : Fin r.1 → Fin q := φ
    let σ : ℕ → Bool := fun u =>
      if hu : u < r.1 then decide ((φ' ⟨u, hu⟩).val ≠ rawC0 q r u) else false
    have hval : ∀ u : Fin r.1, rawPickColor q r u.val (σ u.val) = (φ' u).val := by
      intro u
      have hmem : (φ' u).val ∈ rawCols q r u.val :=
        (hcols_mem u.val (φ' u).val).mpr
          ⟨(φ' u).isLt, (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 u)⟩
      have hlen2 : (rawCols q r u.val).length ≤ 2 := by
        rw [hcols_len u, rawListSize_eq_card r hr u]; exact hle2 u
      unfold rawPickColor rawC0 rawC1
      cases hcl : rawCols q r u.val with
      | nil => simp [hcl] at hmem
      | cons a rest =>
        rw [hcl] at hmem hlen2
        cases rest with
        | nil =>
          simp only [List.mem_singleton] at hmem
          simp [σ, u.isLt, rawC0, hcl, hmem]
        | cons b rest' =>
          cases rest' with
          | nil =>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with h | h
            · simp [σ, u.isLt, rawC0, hcl, h]
            · have hab : b ≠ a := by
                have hnd := hcols_nodup u.val
                rw [hcl, List.nodup_cons] at hnd
                intro heq; exact hnd.1 (heq ▸ List.mem_cons_self)
              simp [σ, u.isLt, rawC0, hcl, h, hab]
          | cons _ _ => simp at hlen2
    refine ⟨σ, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
    simp only [rawEdwardsCNF, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ⟨u, hu, hc⟩ | ⟨u, hu, v, hv, hc⟩
    · have hul : u < r.1 := List.mem_range.mp hu
      have hmem : (φ' ⟨u, hul⟩).val ∈ rawCols q r u :=
        (hcols_mem u _).mpr
          ⟨(φ' ⟨u, hul⟩).isLt, (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 ⟨u, hul⟩)⟩
      have hsz_pos : 0 < rawListSize q r u := by
        rw [← hcols_len ⟨u, hul⟩]
        exact List.length_pos_of_mem hmem
      have hne0 : (rawListSize q r u == 0) = false := by
        simp [Nat.ne_of_gt hsz_pos]
      simp only [hne0, Bool.false_eq_true, ite_false] at hc
      split_ifs at hc with hsz1
      · simp only [List.mem_singleton] at hc
        subst hc
        have hlen1 : (rawCols q r u).length = 1 := by
          rw [hcols_len ⟨u, hul⟩]; exact beq_iff_eq.mp hsz1
        cases hcl : rawCols q r u with
        | nil => simp [hcl] at hlen1
        | cons a rest =>
          cases rest with
          | nil =>
            rw [hcl, List.mem_singleton] at hmem
            simp [σ, hul, rawC0, hcl, hmem]
          | cons _ _ => simp [hcl] at hlen1
      · simp at hc
    · have hul : u < r.1 := List.mem_range.mp hu
      have hvl : v < r.1 := List.mem_range.mp hv
      split_ifs at hc with hadj
      · simp only [List.mem_flatMap] at hc
        obtain ⟨⟨bu, bv⟩, _, hc⟩ := hc
        split_ifs at hc with hnot
        · simp only [List.mem_singleton] at hc
          subst hc
          rw [Clause.eval_eq_true_iff]
          by_cases hbu : σ u = !bu
          · exact ⟨(u, !bu), by simp, hbu⟩
          · refine ⟨(v, !bv), by simp, ?_⟩
            have hsu : σ u = bu := by cases h : σ u <;> cases bu <;> simp_all
            by_contra hbv
            have hsv : σ v = bv := by cases h : σ v <;> cases bv <;> simp_all
            have hadjH : H.Adj (φ' ⟨u, hul⟩) (φ' ⟨v, hvl⟩) :=
              hφ.1 ⟨u, hul⟩ ⟨v, hvl⟩ hadj
            have htrue := (rawHAdj_eq_true_iff H (φ' ⟨u, hul⟩) (φ' ⟨v, hvl⟩)).mpr hadjH
            have hv1 : rawPickColor q r u bu = (φ' ⟨u, hul⟩).val := by
              simpa [hsu] using hval ⟨u, hul⟩
            have hv2 : rawPickColor q r v bv = (φ' ⟨v, hvl⟩).val := by
              simpa [hsv] using hval ⟨v, hvl⟩
            rw [hv1, hv2, htrue] at hnot
            exact absurd hnot (by decide)
        · simp at hc
      · simp at hc


/-- When `q ≤ 2`, every vertex list has size at most `2`, so `List H-Coloring` is in `P`
(both for `ediam ≤ d` and `ediam = d`, `d ≤ 3`). -/
theorem listHColoringDiamLe_mem_P_of_card_le_two {q : ℕ} (hq : q ≤ 2)
    (H : LoopGraph (Fin q)) {d : ℕ} (hd : d ≤ 3) :
    ListHColoringDiamLe H d ∈ P (FinListGraph.enc q) := by
  classical
  refine mem_P_of_raw (f := fun r => rawCheckDiamLe d r && rawEdwardsSolveH H r) (by fun_prop) ?_
  intro I
  rw [mem_listHColoringDiamLe, Bool.and_eq_true, rawCheckDiamLe_eq_true_iff I hd]
  have hle2 : ∀ u : Fin I.toRaw.1,
      ((rawToFinListGraph I.toRaw (rawValid_toRaw I)).listFinset u).card ≤ 2 := fun u =>
    (Finset.card_le_univ _).trans (by simp [hq])
  rw [rawEdwardsSolveH_eq_true_iff H I.toRaw (rawValid_toRaw I) hle2, rawToFinListGraph_toRaw]

/-- Exact-diameter version of `listHColoringDiamLe_mem_P_of_card_le_two`. -/
theorem listHColoringDiamEq_mem_P_of_card_le_two {q : ℕ} (hq : q ≤ 2)
    (H : LoopGraph (Fin q)) {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ListHColoringDiamEq H d ∈ P (FinListGraph.enc q) := by
  classical
  refine mem_P_of_raw (f := fun r => rawCheckDiamEq d r && rawEdwardsSolveH H r) (by fun_prop) ?_
  intro I
  rw [mem_listHColoringDiamEq, Bool.and_eq_true, rawCheckDiamEq_eq_true_iff I hd1 hd3]
  have hle2 : ∀ u : Fin I.toRaw.1,
      ((rawToFinListGraph I.toRaw (rawValid_toRaw I)).listFinset u).card ≤ 2 := fun u =>
    (Finset.card_le_univ _).trans (by simp [hq])
  rw [rawEdwardsSolveH_eq_true_iff H I.toRaw (rawValid_toRaw I) hle2, rawToFinListGraph_toRaw]

private def rawC4CNF (r : RawInstance) : CNF ℕ :=
  ((List.range r.1).flatMap fun u =>
    (if !(rawHasColor 4 r u 0 || rawHasColor 4 r u 2) then [[(u, true)]] else []) ++
    (if !(rawHasColor 4 r u 1 || rawHasColor 4 r u 3) then [[(u, false)]] else [])) ++
  ((List.range r.1).flatMap fun u =>
    (List.range r.1).flatMap fun v =>
      if rawAdj r u v then [[(u, true), (v, true)], [(u, false), (v, false)]] else [])

/-- Polynomial-time solver for `List C₄-Coloring` on `RawInstance`. -/
def rawSolveC4 (r : RawInstance) : Bool :=
  TwoSAT.solve (rawC4CNF r)

@[fun_prop]
theorem computableInPolyTime_rawSolveC4 : ComputableInPolyTime rawSolveC4 encRaw encBool := by
  unfold rawSolveC4
  have hconv : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary
  have hcnf : ComputableInPolyTime rawC4CNF encRaw encCNF := by
    unfold rawC4CNF; fun_prop
  exact TwoSAT.computableInPolyTime_solve.comp hcnf

theorem rawSolveC4_eq_true_iff (I : FinListGraph 4) :
    rawSolveC4 I.toRaw = true ↔
      HasListHomomorphism I.toSimpleGraph (LoopGraph.cycle 4) I.listFinset := by
  unfold rawSolveC4
  rw [TwoSAT.solve_eq_true_iff, hasListHomomorphism_iff]
  have hw : ∀ c ∈ rawC4CNF I.toRaw, c.length ≤ 2 := by
    intro c hc
    simp only [rawC4CNF, List.mem_append, List.mem_flatMap] at hc
    rcases hc with ⟨u, _, hc⟩ | ⟨u, _, v, _, hc⟩
    · rcases hc with hc | hc
      · split_ifs at hc
        · simp only [List.mem_singleton] at hc; subst hc; simp
        · simp at hc
      · split_ifs at hc
        · simp only [List.mem_singleton] at hc; subst hc; simp
        · simp at hc
    · split_ifs at hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp
      · simp at hc
  rw [and_iff_right hw]
  have hC4 : ∀ a b : Fin 4, (LoopGraph.cycle 4).Adj a b ↔ a.val % 2 ≠ b.val % 2 := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    let φ : Fin I.n → Fin 4 := fun u =>
      if σ u.val then (if I.list u 1 then 1 else 3) else (if I.list u 0 then 0 else 2)
    refine ⟨φ, isListHomomorphism_iff.mpr ⟨?_, ?_⟩⟩
    · intro u v hadj
      rw [hC4]
      have hne : σ u.val ≠ σ v.val := by
        have ha : rawAdj I.toRaw u.val v.val = true :=
          (FinListGraph.toRaw_adj_getD I u v).trans hadj
        have hmem1 : [(u.val, true), (v.val, true)] ∈ rawC4CNF I.toRaw := by
          simp only [rawC4CNF, List.mem_append, List.mem_flatMap, toRaw_fst]
          right
          refine ⟨u.val, List.mem_range.mpr u.isLt, v.val, List.mem_range.mpr v.isLt, ?_⟩
          simp [ha]
        have hmem2 : [(u.val, false), (v.val, false)] ∈ rawC4CNF I.toRaw := by
          simp only [rawC4CNF, List.mem_append, List.mem_flatMap, toRaw_fst]
          right
          refine ⟨u.val, List.mem_range.mpr u.isLt, v.val, List.mem_range.mpr v.isLt, ?_⟩
          simp [ha]
        have h1 := hσ _ hmem1
        have h2 := hσ _ hmem2
        simp at h1 h2
        cases hsu : σ u.val <;> cases hsv : σ v.val <;> simp_all
      dsimp only [φ]
      cases hsu : σ u.val <;> cases hsv : σ v.val
      · exact absurd (hsu.trans hsv.symm) hne
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        cases I.list u 0 <;> cases I.list v 1 <;> decide
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        cases I.list u 1 <;> cases I.list v 0 <;> decide
      · exact absurd (hsu.trans hsv.symm) hne
    · intro u
      rw [FinListGraph.mem_listFinset]
      dsimp only [φ]
      cases hsu : σ u.val with
      | false =>
        by_cases h0 : I.list u 0 = true
        · simp [h0]
        · simp only [h0]
          by_contra h2
          have he : (rawHasColor 4 I.toRaw u.val 0 || rawHasColor 4 I.toRaw u.val 2) = false := by
            simp only [rawHasColor_eq_getD]
            have g0 : I.toRaw.2.2.getD (u.val * 4 + 0) false = I.list u 0 :=
              FinListGraph.toRaw_list_getD I u 0
            have g2 : I.toRaw.2.2.getD (u.val * 4 + 2) false = I.list u 2 :=
              FinListGraph.toRaw_list_getD I u 2
            rw [g0, g2]
            cases hc0 : I.list u 0 <;> cases hc2 : I.list u 2 <;> simp_all
          have hmem : [(u.val, true)] ∈ rawC4CNF I.toRaw := by
            simp only [rawC4CNF, List.mem_append, List.mem_flatMap, toRaw_fst]
            left; exact ⟨u.val, List.mem_range.mpr u.isLt, by simp [he]⟩
          have hcl := hσ _ hmem
          simp [hsu] at hcl
      | true =>
        by_cases h1 : I.list u 1 = true
        · simp [h1]
        · simp only [h1]
          by_contra h3
          have ho : (rawHasColor 4 I.toRaw u.val 1 || rawHasColor 4 I.toRaw u.val 3) = false := by
            simp only [rawHasColor_eq_getD]
            have g1 : I.toRaw.2.2.getD (u.val * 4 + 1) false = I.list u 1 :=
              FinListGraph.toRaw_list_getD I u 1
            have g3 : I.toRaw.2.2.getD (u.val * 4 + 3) false = I.list u 3 :=
              FinListGraph.toRaw_list_getD I u 3
            rw [g1, g3]
            cases hc1 : I.list u 1 <;> cases hc3 : I.list u 3 <;> simp_all
          have hmem : [(u.val, false)] ∈ rawC4CNF I.toRaw := by
            simp only [rawC4CNF, List.mem_append, List.mem_flatMap, toRaw_fst]
            left; exact ⟨u.val, List.mem_range.mpr u.isLt, by simp [ho]⟩
          have hcl := hσ _ hmem
          simp [hsu] at hcl
  · rintro ⟨φ, hφ⟩
    rw [isListHomomorphism_iff] at hφ
    let σ : ℕ → Bool := fun u =>
      if hu : u < I.n then decide ((φ ⟨u, hu⟩).val % 2 = 1) else false
    refine ⟨σ, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
    simp only [rawC4CNF, List.mem_append, List.mem_flatMap, toRaw_fst] at hc
    rcases hc with ⟨u, hu, hc⟩ | ⟨u, hu, v, hv, hc⟩
    · have hul : u < I.n := List.mem_range.mp hu
      have hmem : I.list ⟨u, hul⟩ (φ ⟨u, hul⟩) = true :=
        (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 ⟨u, hul⟩)
      rcases hc with hc | hc
      · split_ifs at hc with hne
        · simp only [List.mem_singleton] at hc; subst hc
          simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left, σ, hul,
            dite_true, decide_eq_true_eq]
          have g0 : rawHasColor 4 I.toRaw u 0 = I.list ⟨u, hul⟩ 0 :=
            FinListGraph.toRaw_list_getD I ⟨u, hul⟩ 0
          have g2 : rawHasColor 4 I.toRaw u 2 = I.list ⟨u, hul⟩ 2 :=
            FinListGraph.toRaw_list_getD I ⟨u, hul⟩ 2
          rw [g0, g2] at hne
          generalize hφu : φ ⟨u, hul⟩ = c at hmem ⊢
          fin_cases c <;> simp_all
        · simp at hc
      · split_ifs at hc with hno
        · simp only [List.mem_singleton] at hc; subst hc
          simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left, σ, hul,
            dite_true, decide_eq_false_iff_not]
          have g1 : rawHasColor 4 I.toRaw u 1 = I.list ⟨u, hul⟩ 1 :=
            FinListGraph.toRaw_list_getD I ⟨u, hul⟩ 1
          have g3 : rawHasColor 4 I.toRaw u 3 = I.list ⟨u, hul⟩ 3 :=
            FinListGraph.toRaw_list_getD I ⟨u, hul⟩ 3
          rw [g1, g3] at hno
          generalize hφu : φ ⟨u, hul⟩ = c at hmem ⊢
          fin_cases c <;> simp_all
        · simp at hc
    · have hul : u < I.n := List.mem_range.mp hu
      have hvl : v < I.n := List.mem_range.mp hv
      split_ifs at hc with hadj
      · have hadj' : I.toSimpleGraph.Adj ⟨u, hul⟩ ⟨v, hvl⟩ :=
          (FinListGraph.toRaw_adj_getD I ⟨u, hul⟩ ⟨v, hvl⟩).symm.trans hadj
        have hpar : (φ ⟨u, hul⟩).val % 2 ≠ (φ ⟨v, hvl⟩).val % 2 :=
          (hC4 _ _).mp (hφ.1 _ _ hadj')
        have hmod : ∀ x : ℕ, x % 2 = 0 ∨ x % 2 = 1 := fun x => by omega
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;>
          simp only [Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
            exists_eq_or_imp, exists_eq_left, σ, hul, hvl, dite_true, decide_eq_true_eq,
            decide_eq_false_iff_not] <;>
          rcases hmod (φ ⟨u, hul⟩).val with h1 | h1 <;>
          rcases hmod (φ ⟨v, hvl⟩).val with h2 | h2 <;> omega
      · simp at hc

/-- `List C₄-Coloring` on graphs of diameter at most `d` (`d ≤ 3`) is in `P`. -/
theorem listHColoringDiamLe_C4_mem_P {d : ℕ} (hd : d ≤ 3) :
    ListHColoringDiamLe (LoopGraph.cycle 4) d ∈ P (FinListGraph.enc 4) :=
  mem_P_of_raw (f := fun r => rawCheckDiamLe d r && rawSolveC4 r) (by fun_prop) fun I => by
    rw [mem_listHColoringDiamLe, Bool.and_eq_true, rawCheckDiamLe_eq_true_iff I hd,
      rawSolveC4_eq_true_iff I]

/-- `List C₄-Coloring` on graphs of exact diameter `d` (`1 ≤ d ≤ 3`) is in `P`. -/
theorem listHColoringDiamEq_C4_mem_P {d : ℕ} (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ListHColoringDiamEq (LoopGraph.cycle 4) d ∈ P (FinListGraph.enc 4) :=
  mem_P_of_raw (f := fun r => rawCheckDiamEq d r && rawSolveC4 r) (by fun_prop) fun I => by
    rw [mem_listHColoringDiamEq, Bool.and_eq_true, rawCheckDiamEq_eq_true_iff I hd1 hd3,
      rawSolveC4_eq_true_iff I]

/-! #### Zigzag 2-SAT encoding for `P_k` and `P_k^{\text{loop}}` (`k ≥ 1`) -/

/-- Zigzag rank of a vertex `c < k` in `P_k` / `P_k^{\text{loop}}`:
even vertices `0, 2, 4, …` descend from `r₀ = (k - 1) / 2` to `0`, while odd vertices
`1, 3, 5, …` ascend from `r₀ + 1` to `k - 1`. -/
@[expose] def zigzagRank (k c : ℕ) : ℕ :=
  if c % 2 = 0 then (k - 1) / 2 - c / 2 else (k - 1) / 2 + 1 + c / 2

/-- Inverse of `zigzagRank k` on `{0, …, k - 1}`. -/
@[expose] def zigzagUnrank (k r : ℕ) : ℕ :=
  if r ≤ (k - 1) / 2 then 2 * ((k - 1) / 2 - r) else 2 * (r - (k - 1) / 2 - 1) + 1

private theorem zigzagRank_lt {k c : ℕ} (hc : c < k) : zigzagRank k c < k := by
  unfold zigzagRank; split_ifs <;> omega

private theorem zigzagUnrank_lt {k r : ℕ} (hr : r < k) : zigzagUnrank k r < k := by
  unfold zigzagUnrank; split_ifs <;> omega

private theorem zigzagUnrank_rank {k c : ℕ} (hc : c < k) :
    zigzagUnrank k (zigzagRank k c) = c := by
  unfold zigzagUnrank zigzagRank; split_ifs <;> omega

private theorem zigzagRank_unrank {k r : ℕ} :
    zigzagRank k (zigzagUnrank k r) = r := by
  unfold zigzagRank zigzagUnrank; split_ifs <;> omega

private theorem oneLoopPath_adj_iff_zigzag {k : ℕ} (u v : Fin k) :
    (LoopGraph.oneLoopPath k).Adj u v ↔
      2 * ((k - 1) / 2) ≤ zigzagRank k u.val + zigzagRank k v.val ∧
        zigzagRank k u.val + zigzagRank k v.val ≤ 2 * ((k - 1) / 2) + 1 := by
  rw [LoopGraph.oneLoopPath_adj]
  unfold zigzagRank
  have hu := u.isLt; have hv := v.isLt
  split_ifs <;> omega

private theorem path_adj_iff_zigzag {k : ℕ} (hk : 2 ≤ k) (u v : Fin k) :
    (LoopGraph.path k).Adj u v ↔
      2 * ((k - 1) / 2) ≤ zigzagRank k u.val + zigzagRank k v.val ∧
        zigzagRank k u.val + zigzagRank k v.val ≤ 2 * ((k - 1) / 2) + 1 ∧
        ((k - 1) / 2 + 1 ≤ zigzagRank k u.val ∨ (k - 1) / 2 + 1 ≤ zigzagRank k v.val) := by
  rw [LoopGraph.path_adj]
  unfold zigzagRank
  have hu := u.isLt; have hv := v.isLt
  split_ifs <;> omega

private def rawPathMonoClauses (k : ℕ) (r : RawInstance) : List (Clause ℕ) :=
  (List.range r.1).flatMap fun u =>
    (List.range (k - 2)).map fun j =>
      [(u * k + (j + 2), false), (u * k + (j + 1), true)]

private def rawPathListClauses (k : ℕ) (r : RawInstance) : List (Clause ℕ) :=
  (List.range r.1).flatMap fun u =>
    (List.range k).flatMap fun rk =>
      if !(rawHasColor k r u (zigzagUnrank k rk)) then
        if k == 1 then [[]]
        else if rk == 0 then [[(u * k + 1, true)]]
        else if rk == k - 1 then [[(u * k + (k - 1), false)]]
        else [[(u * k + rk, false), (u * k + (rk + 1), true)]]
      else []

private def rawPathEdgePairClauses (k : ℕ) (loopless : Bool) (u v : ℕ) : List (Clause ℕ) :=
  if k == 1 then (if loopless then [[]] else [])
  else
    ((List.range (k - 1)).flatMap fun a =>
      (List.range (k - 1)).flatMap fun b =>
        if a + 1 + (b + 1) == 2 * ((k - 1) / 2) + 2 then
          [[(u * k + (a + 1), false), (v * k + (b + 1), false)]]
        else []) ++
    ((List.range (k - 1)).flatMap fun a =>
      (List.range (k - 1)).flatMap fun b =>
        if a + 1 + (b + 1) == 2 * ((k - 1) / 2) + 1 then
          [[(u * k + (a + 1), true), (v * k + (b + 1), true)]]
        else []) ++
    (if loopless then
      [[(u * k + ((k - 1) / 2 + 1), true), (v * k + ((k - 1) / 2 + 1), true)]]
    else [])

private def rawPathEdgeClauses (k : ℕ) (loopless : Bool) (r : RawInstance) : List (Clause ℕ) :=
  (List.range r.1).flatMap fun u =>
    (List.range r.1).flatMap fun v =>
      if rawAdj r u v then rawPathEdgePairClauses k loopless u v else []

private def rawPathCNF (k : ℕ) (loopless : Bool) (r : RawInstance) : CNF ℕ :=
  rawPathMonoClauses k r ++ rawPathListClauses k r ++ rawPathEdgeClauses k loopless r

/-- Executable polynomial-time solver for `List P_k-Coloring` (`loopless = true`) and
`List P_k^{\text{loop}}-Coloring` (`loopless = false`). -/
def rawSolvePathFamily (k : ℕ) (loopless : Bool) (r : RawInstance) : Bool :=
  TwoSAT.solve (rawPathCNF k loopless r)

private theorem computableInPolyTime_rawPathMonoClauses (k : ℕ) :
    ComputableInPolyTime (rawPathMonoClauses k) encRaw
      (encList (encList (encPair encNat encBool))) := by
  unfold rawPathMonoClauses
  have hconv : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by fun_prop) ?_
  refine ComputableInPolyTime.mapConst (List.range (k - 2)) fun j _ => by fun_prop

private theorem computableInPolyTime_rawPathListClauses (k : ℕ) :
    ComputableInPolyTime (rawPathListClauses k) encRaw
      (encList (encList (encPair encNat encBool))) := by
  unfold rawPathListClauses
  have hconv : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary
  refine ComputableInPolyTime.flatMapWithInput (encA := encUnary) (by fun_prop) ?_
  refine ComputableInPolyTime.flatMapConst (List.range k) fun rk _ => ?_
  have hcond : ComputableInPolyTime
      (fun p : RawInstance × ℕ => !(rawHasColor k p.1 p.2 (zigzagUnrank k rk)))
      (encPair encRaw encUnary) encBool :=
    ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_rawHasColor' k (ComputableInPolyTime.fst encRaw encUnary)
        (ComputableInPolyTime.snd encRaw encUnary)
        (ComputableInPolyTime.const (zigzagUnrank k rk)))
  have hthen : ComputableInPolyTime
      (fun p : RawInstance × ℕ =>
        if k == 1 then [[]]
        else if rk == 0 then [[(p.2 * k + 1, true)]]
        else if rk == k - 1 then [[(p.2 * k + (k - 1), false)]]
        else [[(p.2 * k + rk, false), (p.2 * k + (rk + 1), true)]])
      (encPair encRaw encUnary) (encList (encList (encPair encNat encBool))) := by
    by_cases hk1 : (k == 1) = true
    · simp only [hk1, ite_true]; exact ComputableInPolyTime.const [[]]
    · simp only [hk1]
      by_cases h0 : (rk == 0) = true
      · simp only [h0, ite_true]; fun_prop
      · simp only [h0]
        by_cases hm : (rk == k - 1) = true
        · simp only [hm, ite_true]; fun_prop
        · simp only [hm]; fun_prop
  exact ComputableInPolyTime.ite' hcond hthen (ComputableInPolyTime.const [])

private theorem computableInPolyTime_rawPathEdgePairClauses (k : ℕ) (loopless : Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => rawPathEdgePairClauses k loopless p.1 p.2)
      (encPair encUnary encUnary) (encList (encList (encPair encNat encBool))) := by
  unfold rawPathEdgePairClauses
  have hconv : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary
  have mkTwo : ∀ (i j : ℕ) (bu bv : Bool),
      ComputableInPolyTime (fun p : ℕ × ℕ => [[(p.1 * k + i, bu), (p.2 * k + j, bv)]])
        (encPair encUnary encUnary) (encList (encList (encPair encNat encBool))) :=
    fun i j bu bv => by fun_prop
  by_cases hk1 : (k == 1) = true
  · simp only [hk1, ite_true]; exact ComputableInPolyTime.const _
  · simp only [hk1]
    have hup : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          (List.range (k - 1)).flatMap fun a =>
            (List.range (k - 1)).flatMap fun b =>
              if a + 1 + (b + 1) == 2 * ((k - 1) / 2) + 2 then
                [[(p.1 * k + (a + 1), false), (p.2 * k + (b + 1), false)]]
              else [])
        (encPair encUnary encUnary) (encList (encList (encPair encNat encBool))) := by
      refine ComputableInPolyTime.flatMapConst (List.range (k - 1)) fun a _ =>
        ComputableInPolyTime.flatMapConst (List.range (k - 1)) fun b _ => ?_
      by_cases hs : (a + 1 + (b + 1) == 2 * ((k - 1) / 2) + 2) = true
      · simp only [hs, ite_true]; exact mkTwo (a + 1) (b + 1) false false
      · simp only [hs]; exact ComputableInPolyTime.const []
    have hlo : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          (List.range (k - 1)).flatMap fun a =>
            (List.range (k - 1)).flatMap fun b =>
              if a + 1 + (b + 1) == 2 * ((k - 1) / 2) + 1 then
                [[(p.1 * k + (a + 1), true), (p.2 * k + (b + 1), true)]]
              else [])
        (encPair encUnary encUnary) (encList (encList (encPair encNat encBool))) := by
      refine ComputableInPolyTime.flatMapConst (List.range (k - 1)) fun a _ =>
        ComputableInPolyTime.flatMapConst (List.range (k - 1)) fun b _ => ?_
      by_cases hs : (a + 1 + (b + 1) == 2 * ((k - 1) / 2) + 1) = true
      · simp only [hs, ite_true]; exact mkTwo (a + 1) (b + 1) true true
      · simp only [hs]; exact ComputableInPolyTime.const []
    have hnl : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          if loopless then
            [[(p.1 * k + ((k - 1) / 2 + 1), true), (p.2 * k + ((k - 1) / 2 + 1), true)]]
          else [])
        (encPair encUnary encUnary) (encList (encList (encPair encNat encBool))) := by
      cases loopless
      · exact ComputableInPolyTime.const []
      · exact mkTwo ((k - 1) / 2 + 1) ((k - 1) / 2 + 1) true true
    exact (ComputableInPolyTime.listAppend _).comp
      (((ComputableInPolyTime.listAppend _).comp (hup.prod hlo)).prod hnl)

private theorem computableInPolyTime_edgeFlatMap (f : ℕ → ℕ → List (Clause ℕ))
    (hf : ComputableInPolyTime (fun p : ℕ × ℕ => f p.1 p.2)
      (encPair encUnary encUnary) (encList (encList (encPair encNat encBool)))) :
    ComputableInPolyTime
      (fun r : RawInstance =>
        (List.range r.1).flatMap fun u =>
          (List.range r.1).flatMap fun v =>
            if rawAdj r u v then f u v else []) encRaw
      (encList (encList (encPair encNat encBool))) := by
  have hrng : ComputableInPolyTime (fun r : RawInstance => List.range r.1)
      encRaw (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary (encPair encBits encBits))
  have huv : ComputableInPolyTime
      (fun x : (RawInstance × ℕ) × ℕ => (x.1.2, x.2))
      (encPair (encPair encRaw encUnary) encUnary) (encPair encUnary encUnary) := by fun_prop
  have hthen : ComputableInPolyTime
      (fun x : (RawInstance × ℕ) × ℕ => f x.1.2 x.2)
      (encPair (encPair encRaw encUnary) encUnary)
      (encList (encList (encPair encNat encBool))) := hf.comp huv
  have hbody : ComputableInPolyTime
      (fun x : (RawInstance × ℕ) × ℕ => if rawAdj x.1.1 x.1.2 x.2 then f x.1.2 x.2 else [])
      (encPair (encPair encRaw encUnary) encUnary)
      (encList (encList (encPair encNat encBool))) :=
    ComputableInPolyTime.ite' (by fun_prop) hthen (ComputableInPolyTime.const [])
  have hinner : ComputableInPolyTime
      (fun p : RawInstance × ℕ =>
        (List.range p.1.1).flatMap fun v => if rawAdj p.1 p.2 v then f p.2 v else [])
      (encPair encRaw encUnary) (encList (encList (encPair encNat encBool))) :=
    ComputableInPolyTime.flatMapWithInput (encA := encUnary)
      (hrng.comp (ComputableInPolyTime.fst encRaw encUnary)) hbody
  exact ComputableInPolyTime.flatMapWithInput (encA := encUnary) hrng hinner

private theorem computableInPolyTime_rawPathEdgeClauses (k : ℕ) (loopless : Bool) :
    ComputableInPolyTime (rawPathEdgeClauses k loopless) encRaw
      (encList (encList (encPair encNat encBool))) :=
  computableInPolyTime_edgeFlatMap (rawPathEdgePairClauses k loopless)
    (computableInPolyTime_rawPathEdgePairClauses k loopless)

@[fun_prop]
theorem computableInPolyTime_rawSolvePathFamily (k : ℕ) (loopless : Bool) :
    ComputableInPolyTime (rawSolvePathFamily k loopless) encRaw encBool := by
  unfold rawSolvePathFamily
  have hcnf : ComputableInPolyTime (rawPathCNF k loopless) encRaw encCNF := by
    rw [encCNF]
    unfold rawPathCNF
    have h1 := computableInPolyTime_rawPathMonoClauses k
    have h2 := computableInPolyTime_rawPathListClauses k
    have h3 := computableInPolyTime_rawPathEdgeClauses k loopless
    exact (ComputableInPolyTime.listAppend _).comp
      (((ComputableInPolyTime.listAppend _).comp (h1.prod h2)).prod h3)
  exact TwoSAT.computableInPolyTime_solve.comp hcnf

private theorem mem_rawPathEdgePairClauses_of_ne_one {k : ℕ} (hk1 : k ≠ 1) (loopless : Bool)
    (u v : ℕ) {c : Clause ℕ} (hc : c ∈ rawPathEdgePairClauses k loopless u v) :
    (∃ a < k - 1, ∃ b < k - 1, a + 1 + (b + 1) = 2 * ((k - 1) / 2) + 2 ∧
      c = [(u * k + (a + 1), false), (v * k + (b + 1), false)]) ∨
    (∃ a < k - 1, ∃ b < k - 1, a + 1 + (b + 1) = 2 * ((k - 1) / 2) + 1 ∧
      c = [(u * k + (a + 1), true), (v * k + (b + 1), true)]) ∨
    (loopless = true ∧
      c = [(u * k + ((k - 1) / 2 + 1), true), (v * k + ((k - 1) / 2 + 1), true)]) := by
  unfold rawPathEdgePairClauses at hc
  simp only [show (k == 1) = false by simp [hk1], Bool.false_eq_true, ite_false] at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (⟨a, ha, b, hb, hc⟩ | ⟨a, ha, b, hb, hc⟩) | hc
  · left
    split_ifs at hc with hs
    · simp only [List.mem_singleton] at hc
      exact ⟨a, ha, b, hb, beq_iff_eq.mp hs, hc⟩
    · simp at hc
  · right; left
    split_ifs at hc with hs
    · simp only [List.mem_singleton] at hc
      exact ⟨a, ha, b, hb, beq_iff_eq.mp hs, hc⟩
    · simp at hc
  · right; right
    split_ifs at hc with hloop
    · simp only [List.mem_singleton] at hc
      exact ⟨hloop, hc⟩
    · simp at hc

private theorem rawPathCNF_width_le_two (k : ℕ) (loopless : Bool) (r : RawInstance) :
    ∀ c ∈ rawPathCNF k loopless r, c.length ≤ 2 := by
  intro c hc
  simp only [rawPathCNF, rawPathMonoClauses, rawPathListClauses, rawPathEdgeClauses,
    List.mem_append, List.mem_flatMap, List.mem_map] at hc
  rcases hc with (⟨u, _, j, _, rfl⟩ | ⟨u, _, rk, _, hc⟩) | ⟨u, _, v, _, hc⟩
  · simp
  · split_ifs at hc
    · simp only [List.mem_singleton] at hc; subst hc; simp
    · simp only [List.mem_singleton] at hc; subst hc; simp
    · simp only [List.mem_singleton] at hc; subst hc; simp
    · simp only [List.mem_singleton] at hc; subst hc; simp
    · simp at hc
  · by_cases hadj : rawAdj r u v = true
    · simp only [hadj, ite_true] at hc
      by_cases hk1 : k = 1
      · simp only [rawPathEdgePairClauses, hk1, beq_self_eq_true, ite_true] at hc
        split_ifs at hc
        · simp only [List.mem_singleton] at hc; subst hc; simp
        · simp at hc
      · rcases mem_rawPathEdgePairClauses_of_ne_one hk1 loopless u v hc with
          ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;> simp
    · simp only [hadj] at hc; simp at hc

private theorem monotone_threshold_exists (m : ℕ) (f : ℕ → Bool)
    (hmono : ∀ j < m - 1, f (j + 2) = true → f (j + 1) = true) :
    ∃ r ≤ m, ∀ i, 1 ≤ i → i ≤ m → (f i = true ↔ i ≤ r) := by
  induction m with
  | zero => exact ⟨0, le_rfl, fun i hi1 hi0 => by omega⟩
  | succ m ih =>
    by_cases htop : f (m + 1) = true
    · refine ⟨m + 1, le_rfl, fun i hi1 him => ?_⟩
      simp only [him, iff_true]
      have hdown : ∀ d, d ≤ m → f (m + 1 - d) = true := by
        intro d
        induction d with
        | zero => intro _; simpa using htop
        | succ d ihd =>
          intro hd
          have hprev := ihd (by omega)
          have hstep := hmono (m - 1 - d) (by omega)
          have heq1 : m - 1 - d + 2 = m + 1 - d := by omega
          have heq2 : m - 1 - d + 1 = m + 1 - (d + 1) := by omega
          rw [heq1, heq2] at hstep
          exact hstep hprev
      have := hdown (m + 1 - i) (by omega)
      have heq : m + 1 - (m + 1 - i) = i := by omega
      rwa [heq] at this
    · obtain ⟨r, hr, hiff⟩ := ih (fun j hj => hmono j (by omega))
      refine ⟨r, by omega, fun i hi1 him => ?_⟩
      by_cases htop_i : i = m + 1
      · subst htop_i
        have hf : f (m + 1) = false := by cases h : f (m + 1) <;> simp_all
        simp [hf]; omega
      · exact hiff i hi1 (by omega)

theorem rawSolvePathFamily_eq_true_iff {k : ℕ} (hk : 1 ≤ k) (loopless : Bool)
    (I : FinListGraph k) :
    rawSolvePathFamily k loopless I.toRaw = true ↔
      HasListHomomorphism I.toSimpleGraph
        (if loopless then LoopGraph.path k else LoopGraph.oneLoopPath k) I.listFinset := by
  unfold rawSolvePathFamily
  rw [TwoSAT.solve_eq_true_iff, and_iff_right (rawPathCNF_width_le_two k loopless I.toRaw),
    hasListHomomorphism_iff]
  let r0 := (k - 1) / 2
  let var (u i : ℕ) : ℕ := u * k + i
  have hvar_inj : ∀ u₁ u₂ i₁ i₂, 1 ≤ i₁ → i₁ < k → 1 ≤ i₂ → i₂ < k →
      var u₁ i₁ = var u₂ i₂ → u₁ = u₂ ∧ i₁ = i₂ := by
    intro u₁ u₂ i₁ i₂ hi1 hi1' hi2 hi2' h
    have hmod : i₁ = i₂ := by
      have := congrArg (· % k) h
      simp only [var, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi1',
        Nat.mod_eq_of_lt hi2'] at this
      exact this
    subst hmod
    have hmul : u₁ * k = u₂ * k := by dsimp [var] at h; omega
    exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) hmul, rfl⟩
  constructor
  · rintro ⟨σ, hσ⟩
    rw [CNF.eval_eq_true_iff] at hσ
    have hrank_ex : ∀ u : Fin I.n,
        ∃ rk < k, ∀ i, 1 ≤ i → i ≤ k - 1 → (σ (var u.val i) = true ↔ i ≤ rk) := by
      intro u
      obtain ⟨rk, hrk, hiff⟩ := monotone_threshold_exists (k - 1) (fun i => σ (var u.val i))
        (fun j hj htrue => by
          have hmem : [(var u.val (j + 2), false), (var u.val (j + 1), true)] ∈
              rawPathCNF k loopless I.toRaw := by
            simp only [rawPathCNF, rawPathMonoClauses, List.mem_append, List.mem_flatMap,
              List.mem_map, toRaw_fst]
            left; left
            exact ⟨u.val, List.mem_range.mpr u.isLt, j, List.mem_range.mpr (by omega), rfl⟩
          have hcl := hσ _ hmem
          simpa [htrue] using hcl)
      exact ⟨rk, by omega, hiff⟩
    choose rk hrk_lt hrk_iff using hrank_ex
    let φ : Fin I.n → Fin k := fun u => ⟨zigzagUnrank k (rk u), zigzagUnrank_lt (hrk_lt u)⟩
    have hφ_rank : ∀ u : Fin I.n, zigzagRank k (φ u).val = rk u := fun u =>
      zigzagRank_unrank
    refine ⟨φ, isListHomomorphism_iff.mpr ⟨?_, ?_⟩⟩
    · intro u v hadj
      have hadj' : rawAdj I.toRaw u.val v.val = true :=
        (FinListGraph.toRaw_adj_getD I u v).trans hadj
      by_cases hk1 : k = 1
      · cases loopless with
        | true =>
          exfalso
          have hmem : [] ∈ rawPathCNF k true I.toRaw := by
            simp only [rawPathCNF, rawPathEdgeClauses, rawPathEdgePairClauses, List.mem_append,
              List.mem_flatMap, toRaw_fst]
            right
            refine ⟨u.val, List.mem_range.mpr u.isLt, v.val, List.mem_range.mpr v.isLt, ?_⟩
            simp [hadj', hk1]
          have := hσ [] hmem; simp at this
        | false =>
          simp only [Bool.false_eq_true, ite_false, LoopGraph.oneLoopPath_adj]
          right
          have h1 : (φ u).val = 0 := by have := (φ u).isLt; omega
          have h2 : (φ v).val = 0 := by have := (φ v).isLt; omega
          exact ⟨h1, h2⟩
      · have hk2 : 2 ≤ k := by omega
        have hup : rk u + rk v ≤ 2 * r0 + 1 := by
          by_contra hgt
          push Not at hgt
          have h2r0_ge : k ≤ 2 * r0 + 2 := by omega
          have hi_ge : 1 ≤ 2 * r0 + 2 - rk v := by have := hrk_lt v; omega
          have hi_le : 2 * r0 + 2 - rk v ≤ rk u := by omega
          have hj_ge : 1 ≤ rk v := by have := hrk_lt u; omega
          have hj_le : rk v ≤ k - 1 := by have := hrk_lt v; omega
          let i := 2 * r0 + 2 - rk v
          let j := rk v
          have hi_ub : i ≤ k - 1 := by have := hrk_lt u; omega
          have hmem : [(var u.val i, false), (var v.val j, false)] ∈
              rawPathCNF k loopless I.toRaw := by
            simp only [rawPathCNF, rawPathEdgeClauses, rawPathEdgePairClauses, List.mem_append,
              List.mem_flatMap, toRaw_fst]
            right
            refine ⟨u.val, List.mem_range.mpr u.isLt, v.val, List.mem_range.mpr v.isLt, ?_⟩
            simp only [hadj', ite_true, show (k == 1) = false by simp [hk1], Bool.false_eq_true,
              ite_false, List.mem_append, List.mem_flatMap]
            left; left
            refine ⟨i - 1, List.mem_range.mpr (by omega), j - 1,
              List.mem_range.mpr (by omega), ?_⟩
            have hsum : (i - 1 + 1 + (j - 1 + 1) == 2 * ((k - 1) / 2) + 2) = true := by
              simp only [beq_iff_eq]; omega
            simp only [hsum, ite_true, List.mem_singleton]
            dsimp only [var]
            rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]
          have hcl := hσ _ hmem
          have htu : σ (var u.val i) = true := (hrk_iff u i hi_ge hi_ub).mpr hi_le
          have htv : σ (var v.val j) = true := (hrk_iff v j hj_ge hj_le).mpr le_rfl
          simp [htu, htv] at hcl
        have hlo : 2 * r0 ≤ rk u + rk v := by
          by_contra hlt
          push Not at hlt
          have hi_ge : 1 ≤ rk u + 1 := by omega
          have hi_le : rk u + 1 ≤ k - 1 := by omega
          let i := rk u + 1
          let j := 2 * r0 - rk u
          have hj_ge : 1 ≤ j := by omega
          have hj_le : j ≤ k - 1 := by omega
          have hj_gt : rk v < j := by omega
          have hmem : [(var u.val i, true), (var v.val j, true)] ∈
              rawPathCNF k loopless I.toRaw := by
            simp only [rawPathCNF, rawPathEdgeClauses, rawPathEdgePairClauses, List.mem_append,
              List.mem_flatMap, toRaw_fst]
            right
            refine ⟨u.val, List.mem_range.mpr u.isLt, v.val, List.mem_range.mpr v.isLt, ?_⟩
            simp only [hadj', ite_true, show (k == 1) = false by simp [hk1], Bool.false_eq_true,
              ite_false, List.mem_append, List.mem_flatMap]
            left; right
            refine ⟨i - 1, List.mem_range.mpr (by omega), j - 1,
              List.mem_range.mpr (by omega), ?_⟩
            have hsum : (i - 1 + 1 + (j - 1 + 1) == 2 * ((k - 1) / 2) + 1) = true := by
              simp only [beq_iff_eq]; omega
            simp only [hsum, ite_true, List.mem_singleton]
            dsimp only [var]
            rw [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]
          have hcl := hσ _ hmem
          have hfu : σ (var u.val i) = false := by
            cases h : σ (var u.val i)
            · rfl
            · have := (hrk_iff u i hi_ge hi_le).mp h; omega
          have hfv : σ (var v.val j) = false := by
            cases h : σ (var v.val j)
            · rfl
            · have := (hrk_iff v j hj_ge hj_le).mp h; omega
          simp [hfu, hfv] at hcl
        cases loopless with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [oneLoopPath_adj_iff_zigzag, hφ_rank, hφ_rank]
          exact ⟨hlo, hup⟩
        | true =>
          simp only [ite_true]
          rw [path_adj_iff_zigzag hk2, hφ_rank, hφ_rank]
          have hmem : [(var u.val (r0 + 1), true), (var v.val (r0 + 1), true)] ∈
              rawPathCNF k true I.toRaw := by
            simp only [rawPathCNF, rawPathEdgeClauses, rawPathEdgePairClauses, List.mem_append,
              List.mem_flatMap, toRaw_fst]
            right
            refine ⟨u.val, List.mem_range.mpr u.isLt, v.val, List.mem_range.mpr v.isLt, ?_⟩
            simp only [hadj', ite_true, show (k == 1) = false by simp [hk1], Bool.false_eq_true,
              ite_false, List.mem_append, List.mem_singleton]
            right; rfl
          have hcl := hσ _ hmem
          simp only [Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
            exists_eq_or_imp, exists_eq_left] at hcl
          have hr0_ub : r0 + 1 ≤ k - 1 := by omega
          refine ⟨hlo, hup, ?_⟩
          rcases hcl with h1 | h2
          · exact Or.inl ((hrk_iff u (r0 + 1) (by omega) hr0_ub).mp h1)
          · exact Or.inr ((hrk_iff v (r0 + 1) (by omega) hr0_ub).mp h2)
    · intro u
      rw [FinListGraph.mem_listFinset]
      by_contra hnot
      have hfalse : rawHasColor k I.toRaw u.val (zigzagUnrank k (rk u)) = false := by
        have hg : rawHasColor k I.toRaw u.val (φ u).val = I.list u (φ u) :=
          FinListGraph.toRaw_list_getD I u (φ u)
        cases h : I.list u (φ u)
        · exact hg.trans h
        · exact absurd h hnot
      by_cases hk1 : k = 1
      · have hmem : [] ∈ rawPathCNF k loopless I.toRaw := by
          simp only [rawPathCNF, rawPathListClauses, List.mem_append, List.mem_flatMap, toRaw_fst]
          left; right
          refine ⟨u.val, List.mem_range.mpr u.isLt, rk u, List.mem_range.mpr (hrk_lt u), ?_⟩
          rw [hfalse]; simp [hk1]
        have := hσ [] hmem; simp at this
      · by_cases hrk0 : rk u = 0
        · have hmem : [(var u.val 1, true)] ∈ rawPathCNF k loopless I.toRaw := by
            simp only [rawPathCNF, rawPathListClauses, List.mem_append, List.mem_flatMap, toRaw_fst]
            left; right
            refine ⟨u.val, List.mem_range.mpr u.isLt, rk u, List.mem_range.mpr (hrk_lt u), ?_⟩
            rw [hfalse]; simp [hk1, hrk0, var]
          have hcl := hσ _ hmem
          simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left] at hcl
          have := (hrk_iff u 1 le_rfl (by omega)).mp hcl
          omega
        · by_cases hrkm : rk u = k - 1
          · have hmem : [(var u.val (k - 1), false)] ∈ rawPathCNF k loopless I.toRaw := by
              simp only [rawPathCNF, rawPathListClauses, List.mem_append, List.mem_flatMap,
                toRaw_fst]
              left; right
              refine ⟨u.val, List.mem_range.mpr u.isLt, rk u, List.mem_range.mpr (hrk_lt u), ?_⟩
              have hk2 : k - 1 ≠ 0 := by omega
              rw [hfalse]
              simp [hk1, hk2, hrkm, var]
            have hcl := hσ _ hmem
            simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left] at hcl
            have htrue := (hrk_iff u (k - 1) (by omega) le_rfl).mpr (by omega)
            rw [htrue] at hcl; exact absurd hcl (by decide)
          · have hmem : [(var u.val (rk u), false), (var u.val (rk u + 1), true)] ∈
                rawPathCNF k loopless I.toRaw := by
              simp only [rawPathCNF, rawPathListClauses, List.mem_append, List.mem_flatMap,
                toRaw_fst]
              left; right
              refine ⟨u.val, List.mem_range.mpr u.isLt, rk u, List.mem_range.mpr (hrk_lt u), ?_⟩
              rw [hfalse]
              simp [hk1, hrk0, hrkm, var]
            have hcl := hσ _ hmem
            have hlt := hrk_lt u
            have ht1 : σ (var u.val (rk u)) = true :=
              (hrk_iff u (rk u) (by omega) (by omega)).mpr le_rfl
            have hf2 : σ (var u.val (rk u + 1)) = false := by
              cases h : σ (var u.val (rk u + 1))
              · rfl
              · have := (hrk_iff u (rk u + 1) (by omega) (by omega)).mp h; omega
            simp [ht1, hf2] at hcl
  · rintro ⟨φ, hφ⟩
    rw [isListHomomorphism_iff] at hφ
    let σ : ℕ → Bool := fun x =>
      if h : x / k < I.n then decide (x % k ≤ zigzagRank k (φ ⟨x / k, h⟩).val) else false
    have hσ_var : ∀ (u : Fin I.n) (i : ℕ), 1 ≤ i → i < k →
        σ (var u.val i) = decide (i ≤ zigzagRank k (φ u).val) := by
      intro u i hi1 hik
      have hdiv : var u.val i / k = u.val := by
        dsimp [var]
        rw [Nat.mul_comm u.val k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hik, add_zero]
      have hmod : var u.val i % k = i := by
        dsimp [var]
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hik]
      simp [σ, hdiv, hmod, u.isLt]
    refine ⟨σ, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
    simp only [rawPathCNF, rawPathMonoClauses, rawPathListClauses, rawPathEdgeClauses,
      List.mem_append, List.mem_flatMap, List.mem_map, toRaw_fst] at hc
    rcases hc with (⟨u, hu, j, hj, rfl⟩ | ⟨u, hu, rk, hrk, hc⟩) | ⟨u, hu, v, hv, hc⟩
    · have hul : u < I.n := List.mem_range.mp hu
      have hjl : j < k - 2 := List.mem_range.mp hj
      simp only [Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left]
      have h1 := hσ_var ⟨u, hul⟩ (j + 2) (by omega) (by omega)
      have h2 := hσ_var ⟨u, hul⟩ (j + 1) (by omega) (by omega)
      dsimp only [var] at h1 h2
      rw [h1, h2]
      by_cases hle : j + 2 ≤ zigzagRank k (φ ⟨u, hul⟩).val
      · right; simp; omega
      · left; simp [hle]
    · have hul : u < I.n := List.mem_range.mp hu
      have hrkl : rk < k := List.mem_range.mp hrk
      split_ifs at hc with hnot hk1 hrk0 hrkm
      · simp only [List.mem_singleton] at hc; subst hc
        exfalso
        have hmem := (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 ⟨u, hul⟩)
        have hk1' : k = 1 := beq_iff_eq.mp hk1
        have heq : (φ ⟨u, hul⟩).val = zigzagUnrank k rk := by
          have := (φ ⟨u, hul⟩).isLt
          have := zigzagUnrank_lt hrkl
          omega
        have hg : rawHasColor k I.toRaw u (zigzagUnrank k rk) =
            I.list ⟨u, hul⟩ (φ ⟨u, hul⟩) := by
          rw [← heq]; exact FinListGraph.toRaw_list_getD I ⟨u, hul⟩ (φ ⟨u, hul⟩)
        rw [hg, hmem] at hnot; simp at hnot
      · simp only [List.mem_singleton] at hc; subst hc
        have hne : zigzagRank k (φ ⟨u, hul⟩).val ≠ 0 := by
          intro h0
          have hmem := (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 ⟨u, hul⟩)
          have heq : zigzagUnrank k rk = (φ ⟨u, hul⟩).val := by
            rw [beq_iff_eq.mp hrk0, ← h0]; exact zigzagUnrank_rank (φ ⟨u, hul⟩).isLt
          have hg : rawHasColor k I.toRaw u (zigzagUnrank k rk) =
              I.list ⟨u, hul⟩ (φ ⟨u, hul⟩) := by
            rw [heq]; exact FinListGraph.toRaw_list_getD I ⟨u, hul⟩ (φ ⟨u, hul⟩)
          rw [hg, hmem] at hnot; simp at hnot
        simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left]
        have hne1 : k ≠ 1 := fun h => hk1 (beq_iff_eq.mpr h)
        have h1 := hσ_var ⟨u, hul⟩ 1 le_rfl (by omega)
        dsimp only [var] at h1
        rw [h1]; simp; omega
      · simp only [List.mem_singleton] at hc; subst hc
        have hne : zigzagRank k (φ ⟨u, hul⟩).val ≠ k - 1 := by
          intro hm
          have hmem := (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 ⟨u, hul⟩)
          have heq : zigzagUnrank k rk = (φ ⟨u, hul⟩).val := by
            rw [beq_iff_eq.mp hrkm, ← hm]; exact zigzagUnrank_rank (φ ⟨u, hul⟩).isLt
          have hg : rawHasColor k I.toRaw u (zigzagUnrank k rk) =
              I.list ⟨u, hul⟩ (φ ⟨u, hul⟩) := by
            rw [heq]; exact FinListGraph.toRaw_list_getD I ⟨u, hul⟩ (φ ⟨u, hul⟩)
          rw [hg, hmem] at hnot; simp at hnot
        have hlt := zigzagRank_lt (φ ⟨u, hul⟩).isLt
        have hne1 : k ≠ 1 := fun h => hk1 (beq_iff_eq.mpr h)
        simp only [Clause.eval_eq_true_iff, List.mem_singleton, exists_eq_left]
        have h1 := hσ_var ⟨u, hul⟩ (k - 1) (by omega) (by omega)
        dsimp only [var] at h1
        rw [h1]; simp; omega
      · simp only [List.mem_singleton] at hc; subst hc
        have hne : zigzagRank k (φ ⟨u, hul⟩).val ≠ rk := by
          intro hEq
          have hmem := (FinListGraph.mem_listFinset _ _ _).mp (hφ.2 ⟨u, hul⟩)
          have heq : zigzagUnrank k rk = (φ ⟨u, hul⟩).val := by
            rw [← hEq]; exact zigzagUnrank_rank (φ ⟨u, hul⟩).isLt
          have hg : rawHasColor k I.toRaw u (zigzagUnrank k rk) =
              I.list ⟨u, hul⟩ (φ ⟨u, hul⟩) := by
            rw [heq]; exact FinListGraph.toRaw_list_getD I ⟨u, hul⟩ (φ ⟨u, hul⟩)
          rw [hg, hmem] at hnot; simp at hnot
        have hrk_pos : 1 ≤ rk := by
          have : rk ≠ 0 := fun h => hrk0 (beq_iff_eq.mpr h); omega
        have hrk_ub : rk + 1 < k := by
          have : rk ≠ k - 1 := fun h => hrkm (beq_iff_eq.mpr h); omega
        simp only [Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
          exists_eq_or_imp, exists_eq_left]
        have h1 := hσ_var ⟨u, hul⟩ rk hrk_pos (by omega)
        have h2 := hσ_var ⟨u, hul⟩ (rk + 1) (by omega) hrk_ub
        dsimp only [var] at h1 h2
        rw [h1, h2]
        by_cases hle : rk ≤ zigzagRank k (φ ⟨u, hul⟩).val
        · right; simp; omega
        · left; simp [hle]
      · simp at hc
    · have hul : u < I.n := List.mem_range.mp hu
      have hvl : v < I.n := List.mem_range.mp hv
      by_cases hadj : rawAdj I.toRaw u v = true
      · simp only [hadj, ite_true] at hc
        have hadj' : I.toSimpleGraph.Adj ⟨u, hul⟩ ⟨v, hvl⟩ :=
          (FinListGraph.toRaw_adj_getD I ⟨u, hul⟩ ⟨v, hvl⟩).symm.trans hadj
        have hH := hφ.1 ⟨u, hul⟩ ⟨v, hvl⟩ hadj'
        by_cases hk1 : k = 1
        · simp only [rawPathEdgePairClauses, hk1, beq_self_eq_true, ite_true] at hc
          split_ifs at hc with hloop
          · simp only [List.mem_singleton] at hc; subst hc
            exfalso
            simp only [hloop, ite_true, LoopGraph.path_adj] at hH
            have h1 := (φ ⟨u, hul⟩).isLt; have h2 := (φ ⟨v, hvl⟩).isLt
            omega
          · simp at hc
        · have hk2 : 2 ≤ k := by omega
          have hsum_bounds :
              2 * r0 ≤ zigzagRank k (φ ⟨u, hul⟩).val + zigzagRank k (φ ⟨v, hvl⟩).val ∧
              zigzagRank k (φ ⟨u, hul⟩).val + zigzagRank k (φ ⟨v, hvl⟩).val ≤
                2 * r0 + 1 := by
            cases loopless with
            | true =>
              simp only [ite_true] at hH
              have h := (path_adj_iff_zigzag hk2 _ _).mp hH
              exact ⟨h.1, h.2.1⟩
            | false =>
              simp only [Bool.false_eq_true, ite_false] at hH
              exact (oneLoopPath_adj_iff_zigzag _ _).mp hH
          rcases mem_rawPathEdgePairClauses_of_ne_one hk1 loopless u v hc with
            ⟨a, hal, b, hbl, hsum', rfl⟩ | ⟨a, hal, b, hbl, hsum', rfl⟩ | ⟨hloop, rfl⟩
          · simp only [Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
              exists_eq_or_imp, exists_eq_left]
            have h1 := hσ_var ⟨u, hul⟩ (a + 1) (by omega) (by omega)
            have h2 := hσ_var ⟨v, hvl⟩ (b + 1) (by omega) (by omega)
            dsimp only [var] at h1 h2
            rw [h1, h2]
            by_cases hlt : a + 1 ≤ zigzagRank k (φ ⟨u, hul⟩).val
            · right; simp; omega
            · left; simp [hlt]
          · simp only [Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
              exists_eq_or_imp, exists_eq_left]
            have h1 := hσ_var ⟨u, hul⟩ (a + 1) (by omega) (by omega)
            have h2 := hσ_var ⟨v, hvl⟩ (b + 1) (by omega) (by omega)
            dsimp only [var] at h1 h2
            rw [h1, h2]
            by_cases hlt : a + 1 ≤ zigzagRank k (φ ⟨u, hul⟩).val
            · left; simp [hlt]
            · right; simp; omega
          · simp only [hloop, ite_true] at hH
            have hodd := ((path_adj_iff_zigzag hk2 _ _).mp hH).2.2
            simp only [Clause.eval_eq_true_iff, List.mem_cons, List.not_mem_nil, or_false,
              exists_eq_or_imp, exists_eq_left]
            have h1 := hσ_var ⟨u, hul⟩ (r0 + 1) (by omega) (by omega)
            have h2 := hσ_var ⟨v, hvl⟩ (r0 + 1) (by omega) (by omega)
            dsimp only [var, r0] at h1 h2
            rw [h1, h2]
            rcases hodd with h1' | h2'
            · left; simp [h1']
            · right; simp [h2']
      · simp only [hadj] at hc; simp at hc

/-- `List P_k-Coloring` on graphs of diameter at most `d` (`d ≤ 3`, `k ≥ 1`) is in `P`. -/
theorem listHColoringDiamLe_path_mem_P {k : ℕ} (hk : 1 ≤ k) {d : ℕ} (hd : d ≤ 3) :
    ListHColoringDiamLe (LoopGraph.path k) d ∈ P (FinListGraph.enc k) :=
  mem_P_of_raw (f := fun r => rawCheckDiamLe d r && rawSolvePathFamily k true r) (by fun_prop)
    fun I => by
      rw [mem_listHColoringDiamLe, Bool.and_eq_true]
      exact and_congr (rawCheckDiamLe_eq_true_iff I hd).symm
        (by simpa only [ite_true] using (rawSolvePathFamily_eq_true_iff hk true I).symm)

/-- `List P_k-Coloring` on graphs of exact diameter `d` (`1 ≤ d ≤ 3`, `k ≥ 1`) is in `P`. -/
theorem listHColoringDiamEq_path_mem_P {k : ℕ} (hk : 1 ≤ k) {d : ℕ}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ListHColoringDiamEq (LoopGraph.path k) d ∈ P (FinListGraph.enc k) :=
  mem_P_of_raw (f := fun r => rawCheckDiamEq d r && rawSolvePathFamily k true r) (by fun_prop)
    fun I => by
      rw [mem_listHColoringDiamEq, Bool.and_eq_true]
      exact and_congr (rawCheckDiamEq_eq_true_iff I hd1 hd3).symm
        (by simpa only [ite_true] using (rawSolvePathFamily_eq_true_iff hk true I).symm)

/-- `List P_k^{\text{loop}}-Coloring` on graphs of diameter at most `d` (`d ≤ 3`, `k ≥ 1`) is in
`P`. -/
theorem listHColoringDiamLe_oneLoopPath_mem_P {k : ℕ} (hk : 1 ≤ k) {d : ℕ} (hd : d ≤ 3) :
    ListHColoringDiamLe (LoopGraph.oneLoopPath k) d ∈ P (FinListGraph.enc k) :=
  mem_P_of_raw (f := fun r => rawCheckDiamLe d r && rawSolvePathFamily k false r)
    (by fun_prop) fun I => by
      rw [mem_listHColoringDiamLe, Bool.and_eq_true]
      exact and_congr (rawCheckDiamLe_eq_true_iff I hd).symm
        (by simpa only [Bool.false_eq_true, ite_false] using
          (rawSolvePathFamily_eq_true_iff hk false I).symm)

/-- `List P_k^{\text{loop}}-Coloring` on graphs of exact diameter `d` (`1 ≤ d ≤ 3`, `k ≥ 1`)
is in `P`. -/
theorem listHColoringDiamEq_oneLoopPath_mem_P {k : ℕ} (hk : 1 ≤ k) {d : ℕ}
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) :
    ListHColoringDiamEq (LoopGraph.oneLoopPath k) d ∈ P (FinListGraph.enc k) :=
  mem_P_of_raw (f := fun r => rawCheckDiamEq d r && rawSolvePathFamily k false r)
    (by fun_prop) fun I => by
      rw [mem_listHColoringDiamEq, Bool.and_eq_true]
      exact and_congr (rawCheckDiamEq_eq_true_iff I hd1 hd3).symm
        (by simpa only [Bool.false_eq_true, ite_false] using
          (rawSolvePathFamily_eq_true_iff hk false I).symm)

end BasePolySolvers

end Papers.arxiv_2104_13860
