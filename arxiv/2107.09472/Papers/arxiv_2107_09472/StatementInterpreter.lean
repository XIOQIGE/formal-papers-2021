module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Franceschino, David Pichardie,
   Jean-Pierre Talpin, "Verified Functional Programming of an Abstract Interpreter",
   arXiv:2107.09472, https://arxiv.org/abs/2107.09472, DOI:
   https://doi.org/10.1007/978-3-030-88806-0_6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_09472.AbstractMemory
public import Papers.arxiv_2107_09472.Intervals

/-!
# Statement Abstract Interpretation and Concrete Interval Analyzer Witnesses

Formalizes Section 8 of Lucas Franceschino, David Pichardie, and Jean-Pierre Talpin,
*Verified Functional Programming of an Abstract Interpreter* (`arXiv:2107.09472`,
`main.tex:1479-1562`), together with end-to-end non-vacuity and precision witnesses instantiating
the statement interpreter on the weakly-relational interval abstract memory `AMem (Itv M)`.

## Main definitions

* `Papers.arxiv_2107_09472.asemStmt`: Generic abstract interpreter for IMP statements
  parametrized over any `MemAdom M μ` (`asem_stmt`, `main.tex:1537-1550`).
* `Papers.arxiv_2107_09472.intervalAsemStmt`: Complete abstract interpreter instantiated on
  `AMem (Itv M)`.

## Main results

* `Papers.arxiv_2107_09472.asemStmt_sound`: Soundness of `asemStmt` with respect to `osemStmt`
  for every `MemAdom M μ` (`main.tex:1538`).
* `Papers.arxiv_2107_09472.intervalAsemStmt_sound`: End-to-end soundness of the interval
  abstract interpreter on `AMem (Itv M)`.
* `Papers.arxiv_2107_09472.asemStmt_loop_nonvacuity` and `asemStmt_choice_precision_witness`:
  Joint non-vacuity and non-trivial precision witnesses on concrete IMP programs over
  `AMem (Itv 127)`.
-/

public section

namespace Papers.arxiv_2107_09472

universe u

/-- Abstract interpretation of IMP statements parametrized over any `MemAdom M μ`
(`asem_stmt`, `main.tex:1537-1550`). -/
def asemStmt {M : ℕ} [NeZero M] {μ : Type u} [PartialOrder μ] [DecidableLE μ]
    [AbsLattice μ] [Adom μ (Mem (IntM M))] [MemAdom M μ] (s : Stmt M) (m0 : μ) : μ :=
  if m0 ≤ AbsLattice.bot then
    AbsLattice.bot
  else
    match s with
    | .assign v e => MemAdom.assignOp m0 v e
    | .assume e => MemAdom.assumeOp m0 e
    | .seq s1 s2 => asemStmt s2 (asemStmt s1 m0)
    | .choice a b => AbsLattice.join (asemStmt a m0) (asemStmt b m0)
    | .loop body =>
        postfixpoint Adom.orderMeasure
          (fun m ↦ Adom.widen m (asemStmt body m))
          (fun m ↦ Adom.le_widen_left m (asemStmt body m))
          m0

/-- Soundness of statement abstract interpretation (`asem_stmt` refinement, `main.tex:1538`). -/
theorem asemStmt_sound {M : ℕ} [NeZero M] {μ : Type u} [PartialOrder μ] [DecidableLE μ]
    [AbsLattice μ] [Adom μ (Mem (IntM M))] [MemAdom M μ] (s : Stmt M) (m0 : μ) :
    ∀ {m m' : Mem (IntM M)},
      m ∈ Adom.gamma m0 → m' ∈ osemStmt s m → m' ∈ Adom.gamma (asemStmt s m0) := by
  induction s generalizing m0 with
  | assign v e =>
    intro m m' hm hstep
    unfold asemStmt
    dsimp only
    split_ifs with hbot
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · exact MemAdom.assignOp_sound m0 v e m hm hstep
  | assume e =>
    intro m m' hm hstep
    unfold asemStmt
    dsimp only
    split_ifs with hbot
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · exact MemAdom.assumeOp_sound m0 e m hm hstep
  | seq a b iha ihb =>
    intro m m' hm hstep
    unfold asemStmt
    dsimp only
    split_ifs with hbot
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · rw [mem_osemStmt_seq] at hstep
      rcases hstep with ⟨m1, hm1, hm'⟩
      exact ihb (asemStmt a m0) (iha m0 hm hm1) hm'
  | choice a b iha ihb =>
    intro m m' hm hstep
    unfold asemStmt
    dsimp only
    split_ifs with hbot
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · rw [mem_osemStmt_choice] at hstep
      rcases hstep with ha | hb
      · exact Adom.join_lemma _ _ (Or.inl (iha m0 hm ha))
      · exact Adom.join_lemma _ _ (Or.inr (ihb m0 hm hb))
  | loop body ih =>
    intro m m' hm hstep
    unfold asemStmt
    dsimp only
    split_ifs with hbot
    · exact absurd hm (Adom.not_mem_gamma_of_le_bot hbot)
    · rw [mem_osemStmt_loop] at hstep
      let stepFn : μ → μ := fun mAbs ↦ Adom.widen mAbs (asemStmt body mAbs)
      have hinc : ∀ mAbs : μ, mAbs ≤ stepFn mAbs :=
        fun mAbs ↦ Adom.le_widen_left mAbs (asemStmt body mAbs)
      let m1 : μ := postfixpoint Adom.orderMeasure stepFn hinc m0
      have hm0_le : m0 ≤ m1 := postfixpoint_le Adom.orderMeasure stepFn hinc m0
      have hfix : stepFn m1 = m1 := postfixpoint_fix Adom.orderMeasure stepFn hinc m0
      have hstable : ∀ ⦃x y : Mem (IntM M)⦄,
          x ∈ Adom.gamma m1 → y ∈ osemStmt body x → y ∈ Adom.gamma m1 := by
        intro x y hx hxy
        have hy_body : y ∈ Adom.gamma (asemStmt body m1) := ih m1 hx hxy
        have hbody_le : asemStmt body m1 ≤ m1 := by
          have hw : asemStmt body m1 ≤ stepFn m1 := Adom.le_widen_right m1 (asemStmt body m1)
          rwa [hfix] at hw
        exact Adom.gamma_mono hbody_le hy_body
      exact stable_on_closure (fun m1 m2 ↦ m2 ∈ osemStmt body m1) (Adom.gamma m1) hstable
        (Adom.gamma_mono hm0_le hm) hstep

/-- Complete verified abstract interpreter instantiated on the weakly-relational interval memory
`AMem (Itv M)`. -/
def intervalAsemStmt {M : ℕ} [NeZero M] (s : Stmt M) (m0 : AMem (Itv M)) : AMem (Itv M) :=
  asemStmt s m0

/-- End-to-end soundness of the interval abstract interpreter on `AMem (Itv M)`. -/
theorem intervalAsemStmt_sound {M : ℕ} [NeZero M] (s : Stmt M) (m0 : AMem (Itv M)) :
    ∀ {m m' : Mem (IntM M)},
      m ∈ Adom.gamma m0 → m' ∈ osemStmt s m → m' ∈ Adom.gamma (intervalAsemStmt s m0) :=
  asemStmt_sound s m0

/-- Joint non-vacuity witness for `asemStmt_sound` on a concrete looping IMP program over
`AMem (Itv 127)`: `VA := 0; Loop (Assume (VA < 10); VA := VA + 1)` executes two concrete
iterations reaching `VA = 2`, and the resulting memory belongs to the concretization of
`intervalAsemStmt`. -/
theorem asemStmt_loop_nonvacuity :
    ∃ (prog : Stmt 127) (m0 mf : Mem (IntM 127)),
      m0 ∈ Adom.gamma (AbsLattice.top : AMem (Itv 127)) ∧
      mf ∈ osemStmt prog m0 ∧
      mf .VA = ⟨2, by omega, by omega⟩ ∧
      mf ∈ Adom.gamma (intervalAsemStmt prog AbsLattice.top) := by
  let c0 : IntM 127 := 0
  let c1 : IntM 127 := 1
  let c2 : IntM 127 := ⟨2, by omega, by omega⟩
  let c10 : IntM 127 := ⟨10, by omega, by omega⟩
  let body : Stmt 127 :=
    .seq (.assume (.binOp .lt (.var .VA) (.const c10)))
      (.assign .VA (.binOp .plus (.var .VA) (.const c1)))
  let prog : Stmt 127 := .seq (.assign .VA (.const c0)) (.loop body)
  let m0 : Mem (IntM 127) := fun _ ↦ c0
  let m1 : Mem (IntM 127) := fun v ↦ if v = .VA then c1 else c0
  let m2 : Mem (IntM 127) := fun v ↦ if v = .VA then c2 else c0
  have hm0_top : m0 ∈ Adom.gamma (AbsLattice.top : AMem (Itv 127)) := Adom.top_law m0
  have hstep_assign : m0 ∈ osemStmt (.assign .VA (.const c0)) m0 := by
    rw [mem_osemStmt_assign]
    exact ⟨by simp [m0], fun _ _ ↦ rfl⟩
  have hstep1 : m1 ∈ osemStmt body m0 := by
    rw [mem_osemStmt_seq]
    refine ⟨m0, ?_, ?_⟩
    · rw [mem_osemStmt_assume]
      refine ⟨rfl, c1, IntM.one_ne_zero 127, ?_⟩
      rw [osemExpr_binOp]
      refine ⟨c0, by simp [m0], c10, by simp, ?_⟩
      rw [concreteBinOp_lt]
      have h010 : c0 < c10 := by
        rw [IntM.lt_iff, IntM.val_zero]
        decide
      exact IntM.ltM_of_lt h010
    · rw [mem_osemStmt_assign]
      refine ⟨?_, fun w hw ↦ by simp [m1, m0, hw]⟩
      rw [osemExpr_binOp]
      refine ⟨c0, by simp [m0], c1, by simp, ?_⟩
      rw [concreteBinOp_plus]
      ext
      rw [IntM.val_nAdd, IntM.val_zero, IntM.val_one]
      have h01 : IntM.inbounds 127 (0 + 1) := IntM.inbounds_iff.mpr ⟨by omega, by omega⟩
      rw [IntM.wrapVal_eq_self h01]
      simp [m1, c1]
  have hstep2 : m2 ∈ osemStmt body m1 := by
    rw [mem_osemStmt_seq]
    refine ⟨m1, ?_, ?_⟩
    · rw [mem_osemStmt_assume]
      refine ⟨rfl, c1, IntM.one_ne_zero 127, ?_⟩
      rw [osemExpr_binOp]
      refine ⟨c1, by simp [m1], c10, by simp, ?_⟩
      rw [concreteBinOp_lt]
      have h110 : c1 < c10 := by
        rw [IntM.lt_iff, IntM.val_one]
        decide
      exact IntM.ltM_of_lt h110
    · rw [mem_osemStmt_assign]
      refine ⟨?_, fun w hw ↦ by simp [m2, m1, hw]⟩
      rw [osemExpr_binOp]
      refine ⟨c1, by simp [m1], c1, by simp, ?_⟩
      rw [concreteBinOp_plus]
      ext
      rw [IntM.val_nAdd, IntM.val_one]
      have h11 : IntM.inbounds 127 (1 + 1) := IntM.inbounds_iff.mpr ⟨by omega, by omega⟩
      rw [IntM.wrapVal_eq_self h11]
      simp [m2, c2]
  have hloop : m2 ∈ osemStmt (.loop body) m0 := by
    rw [mem_osemStmt_loop]
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single hstep1) hstep2
  have hprog : m2 ∈ osemStmt prog m0 := by
    rw [mem_osemStmt_seq]
    exact ⟨m0, hstep_assign, hloop⟩
  exact ⟨prog, m0, m2, hm0_top, hprog, rfl,
    intervalAsemStmt_sound prog AbsLattice.top hm0_top hprog⟩

/-- Precision witness on `AMem (Itv 127)`: analyzing `Choice (VA := 2) (VA := 5)` from `⊤`
produces a non-trivial invariant strictly below `⊤` in which `VA` is bounded to `[2, 5]`. -/
theorem asemStmt_choice_precision_witness :
    let c2 : IntM 127 := ⟨2, by omega, by omega⟩
    let c5 : IntM 127 := ⟨5, by omega, by omega⟩
    let c6 : IntM 127 := ⟨6, by omega, by omega⟩
    let prog : Stmt 127 := .choice (.assign .VA (.const c2)) (.assign .VA (.const c5))
    let res := intervalAsemStmt prog AbsLattice.top
    (∀ m : Mem (IntM 127), m ∈ Adom.gamma res → c2 ≤ m .VA ∧ m .VA ≤ c5) ∧
      ∃ m : Mem (IntM 127), m .VA = c6 ∧ m ∉ Adom.gamma res := by
  intro c2 c5 c6 prog res
  have htop_not_le : ¬ (AbsLattice.top : AMem (Itv 127)) ≤ AbsLattice.bot := by
    rw [absLattice_top_amem, absLattice_bot_amem]
    exact WithBot.not_coe_le_bot _
  have hc2_not_le : ¬ (itvBeta c2 : Itv 127) ≤ AbsLattice.bot := by
    intro hle
    exact Adom.not_mem_gamma_of_le_bot hle (mem_itvBeta c2)
  have hc5_not_le : ¬ (itvBeta c5 : Itv 127) ≤ AbsLattice.bot := by
    intro hle
    exact Adom.not_mem_gamma_of_le_bot hle (mem_itvBeta c5)
  have hres : res = (memMap2 AbsLattice.join
      (memMapI (fun k' v' ↦ if k' = .VA then itvBeta c2 else v') (fun _ ↦ (⊤ : Itv 127)))
      (memMapI (fun k' v' ↦ if k' = .VA then itvBeta c5 else v') (fun _ ↦ (⊤ : Itv 127))) :
      AMem (Itv 127)) := by
    change asemStmt (.choice (.assign .VA (.const c2)) (.assign .VA (.const c5))) AbsLattice.top = _
    unfold asemStmt
    simp only [htop_not_le, ↓reduceIte]
    unfold asemStmt
    simp only [htop_not_le, ↓reduceIte]
    rw [memAdom_assignOp_amem, memAdom_assignOp_amem]
    rw [asemExpr_const_of_not_le_bot htop_not_le c2, asemExpr_const_of_not_le_bot htop_not_le c5]
    change AbsLattice.join
        (if itvBeta c2 ≤ AbsLattice.bot then ⊥ else amemUpdate .VA (itvBeta c2) AbsLattice.top)
        (if itvBeta c5 ≤ AbsLattice.bot then ⊥ else amemUpdate .VA (itvBeta c5) AbsLattice.top) = _
    simp only [hc2_not_le, hc5_not_le, ↓reduceIte]
    rw [absLattice_top_amem, amemUpdate_coe, amemUpdate_coe, absLattice_join_amem_coe]
    simp only [absLattice_top_itv]
  have hmem_va : ∀ m : Mem (IntM 127), m ∈ Adom.gamma res → c2 ≤ m .VA ∧ m .VA ≤ c5 := by
    intro m hm
    rw [hres, adom_gamma_amem, mem_amemGamma_coe] at hm
    have hva := hm .VA
    simp only [memMap2_apply, memMapI_apply, ↓reduceIte, absLattice_join_itv, adom_gamma_itv] at hva
    change (min c2 c5) ≤ m .VA ∧ m .VA ≤ (max c2 c5) at hva
    have hle25 : c2 ≤ c5 := by rw [IntM.le_iff]; decide
    rw [min_eq_left hle25, max_eq_right hle25] at hva
    exact hva
  refine ⟨hmem_va, fun _ ↦ c6, rfl, fun hmem ↦ ?_⟩
  have hle := (hmem_va (fun _ ↦ c6) hmem).2
  rw [IntM.le_iff] at hle
  exact absurd hle (by decide)

end Papers.arxiv_2107_09472
