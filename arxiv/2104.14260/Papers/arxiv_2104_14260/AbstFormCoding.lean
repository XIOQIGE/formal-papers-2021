module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence C. Paulson, "A Machine-Assisted
   Proof of G\"odel's Incompleteness Theorems for the Theory of Hereditarily Finite Sets",
   arXiv:2104.14260, https://arxiv.org/abs/2104.14260, DOI:
   https://doi.org/10.1017/S1755020314000112. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14260.FormulaCoding

/-!
# Formula Abstraction Coding (`AbstFormIn`, `abstFormForm`)

Formalizes the semantic and first-order coding predicates for de Bruijn abstraction over formulas
(`AbstFormIn`, `abstFormForm`), together with single-valuedness (`AbstFormIn.unique`,
`abstFormForm_unique_hfthm`) and exact correspondence with de Bruijn formula abstraction and
free variable occurrence (`abstFormIn_dbFormula`, `abstFormIn_not_isVarCodeIn`,
`abstFormIn_notMem_fvars_iff`, `abstFormIn_notMem_supp_iff`).

## Main declarations

* `Papers.arxiv_2104_14260.AbstFormIn`, `Papers.arxiv_2104_14260.abstFormForm`,
  `Papers.arxiv_2104_14260.AbstFormIn.unique`,
  `Papers.arxiv_2104_14260.abstFormForm_unique_hfthm`,
  `Papers.arxiv_2104_14260.abstFormIn_dbFormula`,
  `Papers.arxiv_2104_14260.abstFormIn_not_isVarCodeIn`,
  `Papers.arxiv_2104_14260.abstFormIn_notMem_fvars_iff`,
  `Papers.arxiv_2104_14260.abstFormIn_notMem_supp_iff`:
  formula-level de Bruijn abstraction, single-valuedness, and free-variable characterization.

## Source correspondence

* `logic-paper.tex`: Section 4 (``,
  lines 448--455, 468, 471).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Internal De Bruijn, Sequence, and Subformula Helpers -/

section InternalHelpers

private lemma dbTerm_abst_of_notMem {t : HFTerm} {z : HFName} (hz : z ∉ t.supp) (d : ℕ) :
    (DBTerm.ofHFTerm t).abst z d = .ofHFTerm t := by induction t <;> simp_all

private lemma dbTerm_abst_freshN4_1 (t₁ t₂ t₃ t₄ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₁).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ (t₃.supp ∪ t₄.supp))) n) d =
      .ofHFTerm t₁ :=
  dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_left _ h)) d

private lemma dbTerm_abst_freshN4_2 (t₁ t₂ t₃ t₄ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₂).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ (t₃.supp ∪ t₄.supp))) n) d =
      .ofHFTerm t₂ :=
  dbTerm_abst_of_notMem
    (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ (Finset.mem_union_left _ h))) d

private lemma dbTerm_abst_freshN4_3 (t₁ t₂ t₃ t₄ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₃).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ (t₃.supp ∪ t₄.supp))) n) d =
      .ofHFTerm t₃ :=
  dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h)))) d

private lemma dbTerm_abst_freshN4_4 (t₁ t₂ t₃ t₄ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₄).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ (t₃.supp ∪ t₄.supp))) n) d =
      .ofHFTerm t₄ :=
  dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ h)))) d

private def shiftBVar (k : ℕ) : DBTerm → DBTerm
  | .zero => .zero
  | .fvar i => .fvar i
  | .bvar n => .bvar (n + k)
  | .eats t₁ t₂ => .eats (shiftBVar k t₁) (shiftBVar k t₂)

@[simp] private lemma shiftBVar_ofHFTerm (k : ℕ) (t : HFTerm) :
    shiftBVar k (.ofHFTerm t) = .ofHFTerm t := by induction t <;> simp_all [shiftBVar]

@[simp] private lemma fvars_shiftBVar (k : ℕ) (t : DBTerm) : (shiftBVar k t).fvars = t.fvars := by
  induction t <;> simp_all [shiftBVar]

@[simp] private lemma abst_shiftBVar (k : ℕ) (t : DBTerm) (i : HFName) (d : ℕ) :
    (shiftBVar k t).abst i (d + k) = shiftBVar k (t.abst i d) := by
  induction t with
  | fvar j => by_cases hij : i = j <;> simp [shiftBVar, hij, Nat.add_comm]
  | _ => simp_all [shiftBVar]

@[simp] private lemma substFVar_shiftBVar (k : ℕ) (t : DBTerm) (i : HFName) (x : HFTerm) :
    (shiftBVar k t).substFVar i x = shiftBVar k (t.substFVar i x) := by
  induction t with
  | fvar j => by_cases hij : i = j <;> simp [shiftBVar, hij]
  | _ => simp_all [shiftBVar]

private abbrev dbImp (φ ψ : DBFormula) : DBFormula := .disj (.neg φ) ψ
private abbrev dbConj (φ ψ : DBFormula) : DBFormula := .neg (.disj (.neg φ) (.neg ψ))
private abbrev dbAll (φ : DBFormula) : DBFormula := .neg (.ex (.neg φ))
private abbrev dbEx2 (dt : DBTerm) (φ : DBFormula) : DBFormula :=
  .ex (dbConj (.mem (.bvar 0) dt) φ)
private abbrev dbAll2 (dt : DBTerm) (φ : DBFormula) : DBFormula :=
  dbAll (dbImp (.mem (.bvar 0) dt) φ)

private abbrev dbSucc (a : DBTerm) : DBTerm := .eats a a
private abbrev dbPair (a b : DBTerm) : DBTerm :=
  .eats (.eats .zero (.eats .zero a)) (.eats (.eats .zero a) b)
private abbrev dbTuple3 (a b c : DBTerm) : DBTerm := dbPair a (dbPair b c)

private def dbOfNat : ℕ → DBTerm
  | 0 => .zero
  | n + 1 => dbSucc (dbOfNat n)

@[simp] private lemma fvars_dbOfNat (n : ℕ) : (dbOfNat n).fvars = ∅ := by
  induction n <;> simp [dbOfNat, *]

@[simp] private lemma abst_dbOfNat (n : ℕ) (i : HFName) (d : ℕ) :
    (dbOfNat n).abst i d = dbOfNat n := by induction n <;> simp [dbOfNat, *]

@[simp] private lemma substFVar_dbOfNat (n : ℕ) (i : HFName) (x : HFTerm) :
    (dbOfNat n).substFVar i x = dbOfNat n := by induction n <;> simp [dbOfNat, *]

private abbrev dbQBVar (n : DBTerm) : DBTerm := dbPair .zero n
private abbrev dbQEats (t₁ t₂ : DBTerm) : DBTerm := dbTuple3 (dbOfNat 1) t₁ t₂
private abbrev dbQMem (t₁ t₂ : DBTerm) : DBTerm := dbTuple3 (dbOfNat 2) t₁ t₂
private abbrev dbQEq (t₁ t₂ : DBTerm) : DBTerm := dbTuple3 (dbOfNat 3) t₁ t₂
private abbrev dbQDisj (u w : DBTerm) : DBTerm := dbTuple3 (dbOfNat 4) u w
private abbrev dbQNeg (u : DBTerm) : DBTerm := dbPair (dbOfNat 5) u
private abbrev dbQEx (u' : DBTerm) : DBTerm := dbPair (dbOfNat 6) u'

private def dbTrans (dt : DBTerm) : DBFormula :=
  dbAll2 (shiftBVar 1 dt) (dbAll2 (.bvar 1) (.mem (.bvar 0) (shiftBVar 2 dt)))

@[simp] private lemma fvars_dbTrans (dt : DBTerm) : (dbTrans dt).fvars = dt.fvars := by
  ext; simp [dbTrans]

@[simp] private lemma abst_dbTrans (dt : DBTerm) (i : HFName) (d : ℕ) :
    (dbTrans dt).abst i d = dbTrans (dt.abst i d) := by simp [dbTrans, Nat.add_assoc]

@[simp] private lemma substFVar_dbTrans (dt : DBTerm) (i : HFName) (x : HFTerm) :
    (dbTrans dt).substFVar i x = dbTrans (dt.substFVar i x) := by simp [dbTrans]

private lemma toDB_isTransForm (t : HFTerm) :
    (isTransForm t).toDB = dbTrans (.ofHFTerm t) := by
  have hz : HFName.fresh (insert (HFName.fresh t.supp) t.supp) ≠ HFName.fresh t.supp := fun h ↦ by
    have hm := HFName.fresh_notMem (insert (HFName.fresh t.supp) t.supp)
    rw [h] at hm; exact hm (Finset.mem_insert_self _ _)
  rw [isTransForm_def, HFFormula.subset_def]
  simp [dbTrans, HFFormula.all2_def, HFFormula.all_def, HFFormula.imp_def, hz,
    dbTerm_abst_of_notMem (HFName.fresh_notMem t.supp),
    dbTerm_abst_of_notMem (fun h ↦ HFName.fresh_notMem _ (Finset.mem_insert_of_mem h))]

private def dbOrd (dt : DBTerm) : DBFormula :=
  dbConj (dbTrans dt) (dbAll2 (shiftBVar 1 dt) (dbTrans (.bvar 0)))

@[simp] private lemma fvars_dbOrd (dt : DBTerm) : (dbOrd dt).fvars = dt.fvars := by
  ext; simp [dbOrd]

@[simp] private lemma abst_dbOrd (dt : DBTerm) (i : HFName) (d : ℕ) :
    (dbOrd dt).abst i d = dbOrd (dt.abst i d) := by simp [dbOrd]

@[simp] private lemma substFVar_dbOrd (dt : DBTerm) (i : HFName) (x : HFTerm) :
    (dbOrd dt).substFVar i x = dbOrd (dt.substFVar i x) := by simp [dbOrd]

private lemma toDB_isOrdForm (t : HFTerm) : (isOrdForm t).toDB = dbOrd (.ofHFTerm t) := by
  rw [isOrdForm_def]
  simp [dbOrd, toDB_isTransForm, HFFormula.conj_def, HFFormula.all2_def, HFFormula.all_def,
    HFFormula.imp_def, dbTerm_abst_of_notMem (HFName.fresh_notMem t.supp)]

private def dbVarCode (dt : DBTerm) : DBFormula :=
  .ex (dbConj (dbOrd (.bvar 0)) (.eq (shiftBVar 1 dt) (dbSucc (.bvar 0))))

@[simp] private lemma fvars_dbVarCode (dt : DBTerm) : (dbVarCode dt).fvars = dt.fvars := by
  ext; simp [dbVarCode]

@[simp] private lemma abst_dbVarCode (dt : DBTerm) (i : HFName) (d : ℕ) :
    (dbVarCode dt).abst i d = dbVarCode (dt.abst i d) := by simp [dbVarCode]

@[simp] private lemma substFVar_dbVarCode (dt : DBTerm) (i : HFName) (x : HFTerm) :
    (dbVarCode dt).substFVar i x = dbVarCode (dt.substFVar i x) := by simp [dbVarCode]

private lemma toDB_isVarCodeForm (t : HFTerm) :
    (isVarCodeForm t).toDB = dbVarCode (.ofHFTerm t) := by
  rw [isVarCodeForm_def]
  simp [dbVarCode, toDB_isOrdForm, HFFormula.conj_def, HFTerm.succ_def,
    dbTerm_abst_of_notMem (HFName.fresh_notMem t.supp)]

private def dbSeq (ds dtk : DBTerm) : DBFormula :=
  dbConj (dbOrd dtk) (dbConj
    (dbAll2 (shiftBVar 1 ds) (dbEx2 (shiftBVar 2 dtk)
      (.ex (.eq (.bvar 2) (dbPair (.bvar 1) (.bvar 0))))))
    (dbConj (dbAll2 (shiftBVar 1 dtk)
        (.ex (.mem (dbPair (.bvar 1) (.bvar 0)) (shiftBVar 2 ds))))
      (dbAll2 (shiftBVar 1 ds) (dbAll2 (shiftBVar 2 ds) (dbAll2 (shiftBVar 3 dtk)
        (dbImp (dbConj (.mem (.eats .zero (.bvar 0)) (.bvar 2))
            (.mem (.eats .zero (.bvar 0)) (.bvar 1)))
          (.eq (.bvar 2) (.bvar 1))))))))

@[simp] private lemma fvars_dbSeq (ds dtk : DBTerm) :
    (dbSeq ds dtk).fvars = ds.fvars ∪ dtk.fvars := by
  ext; simp [dbSeq]

@[simp] private lemma abst_dbSeq (ds dtk : DBTerm) (i : HFName) (d : ℕ) :
    (dbSeq ds dtk).abst i d = dbSeq (ds.abst i d) (dtk.abst i d) := by
  simp [dbSeq, Nat.add_assoc]

@[simp] private lemma substFVar_dbSeq (ds dtk : DBTerm) (i : HFName) (x : HFTerm) :
    (dbSeq ds dtk).substFVar i x = dbSeq (ds.substFVar i x) (dtk.substFVar i x) := by
  simp [dbSeq]

private lemma toDB_isSeqForm (s t_k : HFTerm) :
    (isSeqForm s t_k).toDB = dbSeq (.ofHFTerm s) (.ofHFTerm t_k) := by
  rw [isSeqForm_def]
  have hs : ∀ n d, (DBTerm.ofHFTerm s).abst (HFName.freshN (s.supp ∪ t_k.supp) n) d =
      .ofHFTerm s := fun n d ↦
    dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_left _ h)) d
  have ht : ∀ n d, (DBTerm.ofHFTerm t_k).abst (HFName.freshN (s.supp ∪ t_k.supp) n) d =
      .ofHFTerm t_k := fun n d ↦
    dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ h)) d
  simp [dbSeq, toDB_isOrdForm, HFFormula.conj_def, HFFormula.all2_def, HFFormula.ex2_def,
    HFFormula.all_def, HFFormula.imp_def, HFTerm.pair_def, HFTerm.upair_def, HFTerm.singleton_def,
    hs, ht]

private def dbAbstTerm (dtv dtk dtt dtt' : DBTerm) : DBFormula :=
  .ex (.ex (dbConj (dbSeq (.bvar 0) (dbSucc (.bvar 1)))
    (dbConj (.mem (dbPair (.bvar 1) (dbPair (shiftBVar 2 dtt) (shiftBVar 2 dtt'))) (.bvar 0))
      (dbAll2 (dbSucc (.bvar 2)) (.ex (.ex (dbConj
        (.mem (dbPair (.bvar 2) (dbPair (.bvar 1) (.bvar 0))) (.bvar 3))
        (.disj (dbConj (.eq (.bvar 1) .zero) (.eq (.bvar 0) .zero))
          (.disj (dbConj (dbVarCode (.bvar 1))
              (dbConj (.eq (.bvar 1) (shiftBVar 5 dtv))
                (.eq (.bvar 0) (dbQBVar (shiftBVar 5 dtk)))))
            (.disj (dbConj (dbVarCode (.bvar 1))
                (dbConj (.neg (.eq (.bvar 1) (shiftBVar 5 dtv))) (.eq (.bvar 0) (.bvar 1))))
              (.disj (.ex (dbConj (dbOrd (.bvar 0))
                  (dbConj (.eq (.bvar 2) (dbQBVar (.bvar 0)))
                    (.eq (.bvar 1) (dbQBVar (.bvar 0))))))
                (dbEx2 (.bvar 3) (dbEx2 (.bvar 4) (.ex (.ex (.ex (.ex
                  (dbConj (.mem (dbPair (.bvar 5) (dbPair (.bvar 3) (.bvar 1))) (.bvar 9))
                    (dbConj (.mem (dbPair (.bvar 4) (dbPair (.bvar 2) (.bvar 0))) (.bvar 9))
                      (dbConj (.eq (.bvar 7) (dbQEats (.bvar 3) (.bvar 2)))
                        (.eq (.bvar 6) (dbQEats (.bvar 1) (.bvar 0)))))))))))))))))))))))

@[simp] private lemma fvars_dbAbstTerm (dtv dtk dtt dtt' : DBTerm) :
    (dbAbstTerm dtv dtk dtt dtt').fvars = dtv.fvars ∪ dtk.fvars ∪ dtt.fvars ∪ dtt'.fvars := by
  ext a; simp [dbAbstTerm]; tauto

@[simp] private lemma abst_dbAbstTerm (dtv dtk dtt dtt' : DBTerm) (i : HFName) (d : ℕ) :
    (dbAbstTerm dtv dtk dtt dtt').abst i d =
      dbAbstTerm (dtv.abst i d) (dtk.abst i d) (dtt.abst i d) (dtt'.abst i d) := by
  simp [dbAbstTerm, Nat.add_assoc]

@[simp] private lemma substFVar_dbAbstTerm (dtv dtk dtt dtt' : DBTerm) (i : HFName) (x : HFTerm) :
    (dbAbstTerm dtv dtk dtt dtt').substFVar i x =
      dbAbstTerm (dtv.substFVar i x) (dtk.substFVar i x)
        (dtt.substFVar i x) (dtt'.substFVar i x) := by
  simp [dbAbstTerm]

private lemma toDB_abstTermForm (tv tk tt tt' : HFTerm) :
    (abstTermForm tv tk tt tt').toDB =
      dbAbstTerm (.ofHFTerm tv) (.ofHFTerm tk) (.ofHFTerm tt) (.ofHFTerm tt') := by
  rw [abstTermForm_def]
  simp [dbAbstTerm, dbTerm_abst_freshN4_1, dbTerm_abst_freshN4_2, dbTerm_abst_freshN4_3,
    dbTerm_abst_freshN4_4, toDB_isVarCodeForm, toDB_isOrdForm, toDB_isSeqForm,
    HFFormula.conj_def, HFFormula.all2_def, HFFormula.ex2_def, HFFormula.all_def,
    HFFormula.imp_def, HFTerm.pair_def, HFTerm.upair_def, HFTerm.singleton_def, HFTerm.succ_def,
    HFTerm.tuple3_def, qBVar_def, qEats_def, dbOfNat]

private lemma evalIn_update_freshN {M : Type*} [HFStructure M] (e : HFName → M)
    {av : Finset HFName} {t : HFTerm} (ht : t.supp ⊆ av) (k : ℕ) (a : M) :
    t.evalIn M (Function.update e (HFName.freshN av k) a) = t.evalIn M e :=
  HFTerm.evalIn_congr M fun _ hx ↦
    Function.update_of_ne (ne_of_mem_of_not_mem (ht hx) (HFName.freshN_notMem av k)) a e

private def seqOfFin (M : Type*) [HFStructure M] : ℕ → (ℕ → M) → M
  | 0, _ => HFStructure.zero
  | n + 1, f => HFStructure.eats (seqOfFin M n f) (pairIn (ofNatIn M n) (f n))

private lemma isSeqIn_seqOfFin {M : Type*} [HFStructure M] [IsHFModel M] (n : ℕ) (f : ℕ → M) :
    IsSeqIn M (seqOfFin M n f) (ofNatIn M n) := by
  induction n with
  | zero => simp only [seqOfFin, ofNatIn_zero]; exact isSeqIn_zero
  | succ m ih => simpa [seqOfFin] using ih.snoc (f m)

private lemma mem_pairIn_seqOfFin_iff {M : Type*} [HFStructure M] [IsHFModel M]
    (n : ℕ) (f : ℕ → M) (a b : M) :
    HFStructure.mem (pairIn a b) (seqOfFin M n f) ↔
      ∃ idx < n, a = ofNatIn M idx ∧ b = f idx := by
  induction n with
  | zero => simp [seqOfFin]
  | succ m ih =>
    simp only [seqOfFin, mem_eats_iff, ih, pairIn_inj]
    refine ⟨?_, ?_⟩
    · rintro (⟨idx, hlt, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨idx, Nat.lt_succ_of_lt hlt, rfl, rfl⟩
      · exact ⟨m, Nat.lt_succ_self m, rfl, rfl⟩
    · rintro ⟨idx, hlt, rfl, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | rfl
      · exact Or.inl ⟨idx, hlt', rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

private lemma mem_ofNatIn_iff {M : Type*} [HFStructure M] [IsHFModel M] {i j : ℕ} :
    HFStructure.mem (ofNatIn M i) (ofNatIn M j) ↔ i < j := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [ofNatIn_succ, mem_succIn_iff, ih, ofNatIn_inj, Nat.lt_succ_iff_lt_or_eq]

private lemma mem_succIn_ofNatIn_iff {M : Type*} [HFStructure M] [IsHFModel M] {a : M} {n : ℕ} :
    HFStructure.mem a (succIn (ofNatIn M n)) ↔ ∃ idx < n + 1, a = ofNatIn M idx := by
  induction n generalizing a with
  | zero => rw [ofNatIn_zero, mem_succIn_iff]; simp
  | succ m ih =>
    rw [mem_succIn_iff, ofNatIn_succ, ih]
    refine ⟨?_, ?_⟩
    · rintro (⟨idx, hlt, rfl⟩ | rfl)
      · exact ⟨idx, Nat.lt_succ_of_lt hlt, rfl⟩
      · exact ⟨m + 1, Nat.lt_succ_self _, (ofNatIn_succ M m).symm⟩
    · rintro ⟨idx, hlt, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with hlt' | rfl
      · exact Or.inl ⟨idx, hlt', rfl⟩
      · exact Or.inr (ofNatIn_succ M m)

private def dbFormulaAbstTrace : DBFormula → ℕ → List (ℕ × DBFormula)
  | .mem t₁ t₂, d => [(d, .mem t₁ t₂)]
  | .eq t₁ t₂, d => [(d, .eq t₁ t₂)]
  | .disj φ ψ, d =>
    dbFormulaAbstTrace φ d ++ dbFormulaAbstTrace ψ d ++ [(d, .disj φ ψ)]
  | .neg φ, d => dbFormulaAbstTrace φ d ++ [(d, .neg φ)]
  | .ex φ, d => dbFormulaAbstTrace φ (d + 1) ++ [(d, .ex φ)]

private lemma dbFormulaAbstTrace_length_pos (φ : DBFormula) (d : ℕ) :
    0 < (dbFormulaAbstTrace φ d).length := by
  cases φ <;> simp [dbFormulaAbstTrace]

private lemma dbFormulaAbstTrace_last (φ : DBFormula) (d : ℕ) :
    (dbFormulaAbstTrace φ d)[(dbFormulaAbstTrace φ d).length - 1]?.getD (0, .mem .zero .zero) =
      (d, φ) := by
  cases φ <;> simp [dbFormulaAbstTrace]

private lemma dbFormulaAbstTrace_step (φ : DBFormula) (d : ℕ) :
    ∀ idx < (dbFormulaAbstTrace φ d).length,
      let entry := (dbFormulaAbstTrace φ d)[idx]?.getD (0, .mem .zero .zero)
      (∃ t₁ t₂ : DBTerm, entry.2 = .mem t₁ t₂) ∨
      (∃ t₁ t₂ : DBTerm, entry.2 = .eq t₁ t₂) ∨
      (∃ idx₁ < idx, ∃ idx₂ < idx,
        let e₁ := (dbFormulaAbstTrace φ d)[idx₁]?.getD (0, .mem .zero .zero)
        let e₂ := (dbFormulaAbstTrace φ d)[idx₂]?.getD (0, .mem .zero .zero)
        e₁.1 = entry.1 ∧ e₂.1 = entry.1 ∧ entry.2 = .disj e₁.2 e₂.2) ∨
      (∃ idx₁ < idx,
        let e₁ := (dbFormulaAbstTrace φ d)[idx₁]?.getD (0, .mem .zero .zero)
        e₁.1 = entry.1 ∧ entry.2 = .neg e₁.2) ∨
      (∃ idx₁ < idx,
        let e₁ := (dbFormulaAbstTrace φ d)[idx₁]?.getD (0, .mem .zero .zero)
        e₁.1 = entry.1 + 1 ∧ entry.2 = .ex e₁.2) := by
  induction φ generalizing d with
  | mem t₁ t₂ =>
    intro idx hlt
    have hidx : idx = 0 := by simp only [dbFormulaAbstTrace, List.length_singleton] at hlt; omega
    subst hidx; exact Or.inl ⟨t₁, t₂, rfl⟩
  | eq t₁ t₂ =>
    intro idx hlt
    have hidx : idx = 0 := by simp only [dbFormulaAbstTrace, List.length_singleton] at hlt; omega
    subst hidx; exact Or.inr (Or.inl ⟨t₁, t₂, rfl⟩)
  | disj φ₁ φ₂ ih₁ ih₂ =>
    intro idx hlt
    have hp₁ := dbFormulaAbstTrace_length_pos φ₁ d
    have hp₂ := dbFormulaAbstTrace_length_pos φ₂ d
    have hlast₁ := dbFormulaAbstTrace_last φ₁ d
    have hlast₂ := dbFormulaAbstTrace_last φ₂ d
    set l₁ := dbFormulaAbstTrace φ₁ d; set l₂ := dbFormulaAbstTrace φ₂ d
    change idx < (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)]).length at hlt
    simp only [List.length_append, List.length_singleton] at hlt
    have hgetL : ∀ k < l₁.length, (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[k]? = l₁[k]? := fun k hk ↦ by
      rw [List.append_assoc, List.getElem?_append_left hk]
    have hgetM : ∀ k, l₁.length ≤ k → k < l₁.length + l₂.length →
        (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[k]? = l₂[k - l₁.length]? := fun k hk₁ hk₂ ↦ by
      rw [List.getElem?_append_left (by simp [hk₂]), List.getElem?_append_right hk₁]
    by_cases h₁ : idx < l₁.length
    · dsimp only
      rw [show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[idx]? =
            (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[idx]? from rfl, hgetL idx h₁]
      rcases ih₁ d idx h₁ with hm | he | ⟨i₁, hi₁, i₂, hi₂, h⟩ | ⟨i₁, hi₁, h⟩ | ⟨i₁, hi₁, h⟩
      · exact Or.inl hm
      · exact Or.inr (Or.inl he)
      · refine Or.inr (Or.inr (Or.inl ⟨i₁, hi₁, i₂, hi₂, ?_⟩))
        rw [show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[i₁]? =
              (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[i₁]? from rfl,
            show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[i₂]? =
              (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[i₂]? from rfl,
            hgetL i₁ (hi₁.trans h₁), hgetL i₂ (hi₂.trans h₁)]
        exact h
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨i₁, hi₁, ?_⟩)))
        rw [show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[i₁]? =
              (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[i₁]? from rfl,
            hgetL i₁ (hi₁.trans h₁)]
        exact h
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i₁, hi₁, ?_⟩)))
        rw [show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[i₁]? =
              (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[i₁]? from rfl,
            hgetL i₁ (hi₁.trans h₁)]
        exact h
    · by_cases h₂ : idx < l₁.length + l₂.length
      · dsimp only
        have hlt₂ : idx - l₁.length < l₂.length := by omega
        rw [show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[idx]? =
              (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[idx]? from rfl,
            hgetM idx (Nat.le_of_not_lt h₁) h₂]
        rcases ih₂ d (idx - l₁.length) hlt₂ with
          hm | he | ⟨i₁, hi₁, i₂, hi₂, h⟩ | ⟨i₁, hi₁, h⟩ | ⟨i₁, hi₁, h⟩
        · exact Or.inl hm
        · exact Or.inr (Or.inl he)
        · refine Or.inr (Or.inr (Or.inl ⟨l₁.length + i₁, by omega, l₁.length + i₂, by omega, ?_⟩))
          rw [show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[l₁.length + i₁]? =
                (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[l₁.length + i₁]? from rfl,
              show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[l₁.length + i₂]? =
                (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[l₁.length + i₂]? from rfl,
              hgetM (l₁.length + i₁) (by omega) (by omega),
              hgetM (l₁.length + i₂) (by omega) (by omega)]
          simpa using h
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨l₁.length + i₁, by omega, ?_⟩)))
          rw [show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[l₁.length + i₁]? =
                (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[l₁.length + i₁]? from rfl,
              hgetM (l₁.length + i₁) (by omega) (by omega)]
          simpa using h
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨l₁.length + i₁, by omega, ?_⟩)))
          rw [show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[l₁.length + i₁]? =
                (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[l₁.length + i₁]? from rfl,
              hgetM (l₁.length + i₁) (by omega) (by omega)]
          simpa using h
      · have hidx : idx = l₁.length + l₂.length := by omega
        subst idx; dsimp only
        have hend :
            (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[l₁.length + l₂.length]? = some (d, φ₁.disj φ₂) := by
          have heq : l₁.length + l₂.length = (l₁ ++ l₂).length := by simp
          rw [heq, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[l₁.length + l₂.length]? =
              (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[l₁.length + l₂.length]? from rfl,
            hend, Option.getD_some]
        refine Or.inr (Or.inr (Or.inl ⟨l₁.length - 1, by omega, l₁.length + (l₂.length - 1),
          by omega, ?_⟩))
        rw [show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[l₁.length - 1]? =
              (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[l₁.length - 1]? from rfl,
            show (dbFormulaAbstTrace (.disj φ₁ φ₂) d)[l₁.length + (l₂.length - 1)]? =
              (l₁ ++ l₂ ++ [(d, φ₁.disj φ₂)])[l₁.length + (l₂.length - 1)]? from rfl,
            hgetL (l₁.length - 1) (by omega), hlast₁,
            hgetM (l₁.length + (l₂.length - 1)) (by omega) (by omega)]
        have hsub : l₁.length + (l₂.length - 1) - l₁.length = l₂.length - 1 := by omega
        rw [hsub, hlast₂]; exact ⟨rfl, rfl, rfl⟩
  | neg φ₁ ih =>
    intro idx hlt
    have hp := dbFormulaAbstTrace_length_pos φ₁ d
    have hlast := dbFormulaAbstTrace_last φ₁ d
    set l := dbFormulaAbstTrace φ₁ d
    change idx < (l ++ [(d, φ₁.neg)]).length at hlt
    simp only [List.length_append, List.length_singleton] at hlt
    by_cases h₁ : idx < l.length
    · dsimp only
      rw [show (dbFormulaAbstTrace (.neg φ₁) d)[idx]? = (l ++ [(d, φ₁.neg)])[idx]? from rfl,
          List.getElem?_append_left h₁]
      rcases ih d idx h₁ with hm | he | ⟨i₁, hi₁, i₂, hi₂, h⟩ | ⟨i₁, hi₁, h⟩ | ⟨i₁, hi₁, h⟩
      · exact Or.inl hm
      · exact Or.inr (Or.inl he)
      · refine Or.inr (Or.inr (Or.inl ⟨i₁, hi₁, i₂, hi₂, ?_⟩))
        rw [show (dbFormulaAbstTrace (.neg φ₁) d)[i₁]? = (l ++ [(d, φ₁.neg)])[i₁]? from rfl,
            show (dbFormulaAbstTrace (.neg φ₁) d)[i₂]? = (l ++ [(d, φ₁.neg)])[i₂]? from rfl,
            List.getElem?_append_left (hi₁.trans h₁), List.getElem?_append_left (hi₂.trans h₁)]
        exact h
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨i₁, hi₁, ?_⟩)))
        rw [show (dbFormulaAbstTrace (.neg φ₁) d)[i₁]? = (l ++ [(d, φ₁.neg)])[i₁]? from rfl,
            List.getElem?_append_left (hi₁.trans h₁)]
        exact h
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i₁, hi₁, ?_⟩)))
        rw [show (dbFormulaAbstTrace (.neg φ₁) d)[i₁]? = (l ++ [(d, φ₁.neg)])[i₁]? from rfl,
            List.getElem?_append_left (hi₁.trans h₁)]
        exact h
    · have hidx : idx = l.length := by omega
      subst idx; dsimp only
      have hend : (l ++ [(d, φ₁.neg)])[l.length]? = some (d, φ₁.neg) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      rw [show (dbFormulaAbstTrace (.neg φ₁) d)[l.length]? =
            (l ++ [(d, φ₁.neg)])[l.length]? from rfl, hend, Option.getD_some]
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨l.length - 1, by omega, ?_⟩)))
      rw [show (dbFormulaAbstTrace (.neg φ₁) d)[l.length - 1]? =
            (l ++ [(d, φ₁.neg)])[l.length - 1]? from rfl,
          List.getElem?_append_left (by omega), hlast]
      exact ⟨rfl, rfl⟩
  | ex φ₁ ih =>
    intro idx hlt
    have hp := dbFormulaAbstTrace_length_pos φ₁ (d + 1)
    have hlast := dbFormulaAbstTrace_last φ₁ (d + 1)
    set l := dbFormulaAbstTrace φ₁ (d + 1)
    change idx < (l ++ [(d, φ₁.ex)]).length at hlt
    simp only [List.length_append, List.length_singleton] at hlt
    by_cases h₁ : idx < l.length
    · dsimp only
      rw [show (dbFormulaAbstTrace (.ex φ₁) d)[idx]? = (l ++ [(d, φ₁.ex)])[idx]? from rfl,
          List.getElem?_append_left h₁]
      rcases ih (d + 1) idx h₁ with hm | he | ⟨i₁, hi₁, i₂, hi₂, h⟩ | ⟨i₁, hi₁, h⟩ | ⟨i₁, hi₁, h⟩
      · exact Or.inl hm
      · exact Or.inr (Or.inl he)
      · refine Or.inr (Or.inr (Or.inl ⟨i₁, hi₁, i₂, hi₂, ?_⟩))
        rw [show (dbFormulaAbstTrace (.ex φ₁) d)[i₁]? = (l ++ [(d, φ₁.ex)])[i₁]? from rfl,
            show (dbFormulaAbstTrace (.ex φ₁) d)[i₂]? = (l ++ [(d, φ₁.ex)])[i₂]? from rfl,
            List.getElem?_append_left (hi₁.trans h₁), List.getElem?_append_left (hi₂.trans h₁)]
        exact h
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨i₁, hi₁, ?_⟩)))
        rw [show (dbFormulaAbstTrace (.ex φ₁) d)[i₁]? = (l ++ [(d, φ₁.ex)])[i₁]? from rfl,
            List.getElem?_append_left (hi₁.trans h₁)]
        exact h
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨i₁, hi₁, ?_⟩)))
        rw [show (dbFormulaAbstTrace (.ex φ₁) d)[i₁]? = (l ++ [(d, φ₁.ex)])[i₁]? from rfl,
            List.getElem?_append_left (hi₁.trans h₁)]
        exact h
    · have hidx : idx = l.length := by omega
      subst idx; dsimp only
      have hend : (l ++ [(d, φ₁.ex)])[l.length]? = some (d, φ₁.ex) := by
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      rw [show (dbFormulaAbstTrace (.ex φ₁) d)[l.length]? =
            (l ++ [(d, φ₁.ex)])[l.length]? from rfl, hend, Option.getD_some]
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨l.length - 1, by omega, ?_⟩)))
      rw [show (dbFormulaAbstTrace (.ex φ₁) d)[l.length - 1]? =
            (l ++ [(d, φ₁.ex)])[l.length - 1]? from rfl,
          List.getElem?_append_left (by omega), hlast]
      exact ⟨rfl, rfl⟩

end InternalHelpers

/-! ### Formula De Bruijn Abstraction (`AbstFormIn`, `abstFormForm`) -/

/-- Semantic de Bruijn formula-abstraction relation `AbstFormIn M v k x y`: replacing free
variable code `v` by bound variable index `k` (incremented under `qExIn`) in `x` yields `y`. -/
def AbstFormIn (M : Type*) [HFStructure M] (v k x y : M) : Prop :=
  ∃ n s : M, IsSeqIn M s (succIn n) ∧ HFStructure.mem (pairIn n (tuple3In k x y)) s ∧
    ∀ m : M, HFStructure.mem m (succIn n) →
      ∃ j u u' : M, HFStructure.mem (pairIn m (tuple3In j u u')) s ∧ IsOrdIn M j ∧
        ((∃ t₁ t₂ t₁' t₂' : M, AbstTermIn M v j t₁ t₁' ∧ AbstTermIn M v j t₂ t₂' ∧
            u = qMemIn t₁ t₂ ∧ u' = qMemIn t₁' t₂') ∨
         (∃ t₁ t₂ t₁' t₂' : M, AbstTermIn M v j t₁ t₁' ∧ AbstTermIn M v j t₂ t₂' ∧
            u = qEqIn t₁ t₂ ∧ u' = qEqIn t₁' t₂') ∨
         (∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
            HFStructure.mem (pairIn m₁ (tuple3In j u₁ u₁')) s ∧
            HFStructure.mem (pairIn m₂ (tuple3In j u₂ u₂')) s ∧
            u = qDisjIn u₁ u₂ ∧ u' = qDisjIn u₁' u₂') ∨
         (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m ∧
            HFStructure.mem (pairIn m₁ (tuple3In j u₁ u₁')) s ∧
            u = qNegIn u₁ ∧ u' = qNegIn u₁') ∨
         (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m ∧
            HFStructure.mem (pairIn m₁ (tuple3In (succIn j) u₁ u₁')) s ∧
            u = qExIn u₁ ∧ u' = qExIn u₁'))

theorem abstFormIn_def (M : Type*) [HFStructure M] (v k x y : M) :
    AbstFormIn M v k x y ↔
      ∃ n s : M, IsSeqIn M s (succIn n) ∧ HFStructure.mem (pairIn n (tuple3In k x y)) s ∧
        ∀ m : M, HFStructure.mem m (succIn n) →
          ∃ j u u' : M, HFStructure.mem (pairIn m (tuple3In j u u')) s ∧ IsOrdIn M j ∧
            ((∃ t₁ t₂ t₁' t₂' : M, AbstTermIn M v j t₁ t₁' ∧ AbstTermIn M v j t₂ t₂' ∧
                u = qMemIn t₁ t₂ ∧ u' = qMemIn t₁' t₂') ∨
             (∃ t₁ t₂ t₁' t₂' : M, AbstTermIn M v j t₁ t₁' ∧ AbstTermIn M v j t₂ t₂' ∧
                u = qEqIn t₁ t₂ ∧ u' = qEqIn t₁' t₂') ∨
             (∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
                HFStructure.mem (pairIn m₁ (tuple3In j u₁ u₁')) s ∧
                HFStructure.mem (pairIn m₂ (tuple3In j u₂ u₂')) s ∧
                u = qDisjIn u₁ u₂ ∧ u' = qDisjIn u₁' u₂') ∨
             (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m ∧
                HFStructure.mem (pairIn m₁ (tuple3In j u₁ u₁')) s ∧
                u = qNegIn u₁ ∧ u' = qNegIn u₁') ∨
             (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m ∧
                HFStructure.mem (pairIn m₁ (tuple3In (succIn j) u₁ u₁')) s ∧
                u = qExIn u₁ ∧ u' = qExIn u₁')) := Iff.rfl

/-- First-order Σ-formula expressing `AbstFormIn` on `(tv, tk, tx, ty)`. -/
def abstFormForm (tv tk tx ty : HFTerm) : HFFormula :=
  let av := tv.supp ∪ tk.supp ∪ tx.supp ∪ ty.supp
  let vn := HFName.freshN av 1; let vs := HFName.freshN av 2
  let vm := HFName.freshN av 3; let vj := HFName.freshN av 4
  let vu := HFName.freshN av 5; let vu' := HFName.freshN av 6
  let vt₁ := HFName.freshN av 7; let vt₂ := HFName.freshN av 8
  let vt₁' := HFName.freshN av 9; let vt₂' := HFName.freshN av 10
  let vm₁ := HFName.freshN av 11; let vm₂ := HFName.freshN av 12
  let vu₁ := HFName.freshN av 13; let vu₂ := HFName.freshN av 14
  let vu₁' := HFName.freshN av 15; let vu₂' := HFName.freshN av 16
  .ex vn (.ex vs
    (.conj (isSeqForm (.var vs) (HFTerm.var vn).succ)
      (.conj (.mem ((HFTerm.var vn).pair (tk.tuple3 tx ty)) (.var vs))
        (.all2 vm (HFTerm.var vn).succ (.ex vj (.ex vu (.ex vu'
          (.conj (.mem ((HFTerm.var vm).pair ((HFTerm.var vj).tuple3 (.var vu) (.var vu')))
              (.var vs))
            (.conj (isOrdForm (.var vj))
              (.disj (.ex vt₁ (.ex vt₂ (.ex vt₁' (.ex vt₂'
                  (.conj (abstTermForm tv (.var vj) (.var vt₁) (.var vt₁'))
                    (.conj (abstTermForm tv (.var vj) (.var vt₂) (.var vt₂'))
                      (.conj (.eq (.var vu) (qMem (.var vt₁) (.var vt₂)))
                        (.eq (.var vu') (qMem (.var vt₁') (.var vt₂'))))))))))
                (.disj (.ex vt₁ (.ex vt₂ (.ex vt₁' (.ex vt₂'
                    (.conj (abstTermForm tv (.var vj) (.var vt₁) (.var vt₁'))
                      (.conj (abstTermForm tv (.var vj) (.var vt₂) (.var vt₂'))
                        (.conj (.eq (.var vu) (qEq (.var vt₁) (.var vt₂)))
                          (.eq (.var vu') (qEq (.var vt₁') (.var vt₂'))))))))))
                  (.disj (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm)
                      (.ex vu₁ (.ex vu₂ (.ex vu₁' (.ex vu₂'
                        (.conj (.mem ((HFTerm.var vm₁).pair
                            ((HFTerm.var vj).tuple3 (.var vu₁) (.var vu₁'))) (.var vs))
                          (.conj (.mem ((HFTerm.var vm₂).pair
                              ((HFTerm.var vj).tuple3 (.var vu₂) (.var vu₂'))) (.var vs))
                            (.conj (.eq (.var vu) (qDisj (.var vu₁) (.var vu₂)))
                              (.eq (.var vu') (qDisj (.var vu₁') (.var vu₂'))))))))))))
                    (.disj (.ex2 vm₁ (.var vm) (.ex vu₁ (.ex vu₁'
                        (.conj (.mem ((HFTerm.var vm₁).pair
                            ((HFTerm.var vj).tuple3 (.var vu₁) (.var vu₁'))) (.var vs))
                          (.conj (.eq (.var vu) (qNeg (.var vu₁)))
                            (.eq (.var vu') (qNeg (.var vu₁'))))))))
                      (.ex2 vm₁ (.var vm) (.ex vu₁ (.ex vu₁'
                        (.conj (.mem ((HFTerm.var vm₁).pair
                            ((HFTerm.var vj).succ.tuple3 (.var vu₁) (.var vu₁'))) (.var vs))
                          (.conj (.eq (.var vu) (qEx (.var vu₁)))
                            (.eq (.var vu') (qEx (.var vu₁')))))))))))))))))))))

theorem abstFormForm_def (tv tk tx ty : HFTerm) :
    abstFormForm tv tk tx ty =
      let av := tv.supp ∪ tk.supp ∪ tx.supp ∪ ty.supp
      let vn := HFName.freshN av 1; let vs := HFName.freshN av 2
      let vm := HFName.freshN av 3; let vj := HFName.freshN av 4
      let vu := HFName.freshN av 5; let vu' := HFName.freshN av 6
      let vt₁ := HFName.freshN av 7; let vt₂ := HFName.freshN av 8
      let vt₁' := HFName.freshN av 9; let vt₂' := HFName.freshN av 10
      let vm₁ := HFName.freshN av 11; let vm₂ := HFName.freshN av 12
      let vu₁ := HFName.freshN av 13; let vu₂ := HFName.freshN av 14
      let vu₁' := HFName.freshN av 15; let vu₂' := HFName.freshN av 16
      .ex vn (.ex vs
        (.conj (isSeqForm (.var vs) (HFTerm.var vn).succ)
          (.conj (.mem ((HFTerm.var vn).pair (tk.tuple3 tx ty)) (.var vs))
            (.all2 vm (HFTerm.var vn).succ (.ex vj (.ex vu (.ex vu'
              (.conj (.mem ((HFTerm.var vm).pair ((HFTerm.var vj).tuple3 (.var vu) (.var vu')))
                  (.var vs))
                (.conj (isOrdForm (.var vj))
                  (.disj (.ex vt₁ (.ex vt₂ (.ex vt₁' (.ex vt₂'
                      (.conj (abstTermForm tv (.var vj) (.var vt₁) (.var vt₁'))
                        (.conj (abstTermForm tv (.var vj) (.var vt₂) (.var vt₂'))
                          (.conj (.eq (.var vu) (qMem (.var vt₁) (.var vt₂)))
                            (.eq (.var vu') (qMem (.var vt₁') (.var vt₂'))))))))))
                    (.disj (.ex vt₁ (.ex vt₂ (.ex vt₁' (.ex vt₂'
                        (.conj (abstTermForm tv (.var vj) (.var vt₁) (.var vt₁'))
                          (.conj (abstTermForm tv (.var vj) (.var vt₂) (.var vt₂'))
                            (.conj (.eq (.var vu) (qEq (.var vt₁) (.var vt₂)))
                              (.eq (.var vu') (qEq (.var vt₁') (.var vt₂'))))))))))
                      (.disj (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm)
                          (.ex vu₁ (.ex vu₂ (.ex vu₁' (.ex vu₂'
                            (.conj (.mem ((HFTerm.var vm₁).pair
                                ((HFTerm.var vj).tuple3 (.var vu₁) (.var vu₁'))) (.var vs))
                              (.conj (.mem ((HFTerm.var vm₂).pair
                                  ((HFTerm.var vj).tuple3 (.var vu₂) (.var vu₂'))) (.var vs))
                                (.conj (.eq (.var vu) (qDisj (.var vu₁) (.var vu₂)))
                                  (.eq (.var vu') (qDisj (.var vu₁') (.var vu₂'))))))))))))
                        (.disj (.ex2 vm₁ (.var vm) (.ex vu₁ (.ex vu₁'
                            (.conj (.mem ((HFTerm.var vm₁).pair
                                ((HFTerm.var vj).tuple3 (.var vu₁) (.var vu₁'))) (.var vs))
                              (.conj (.eq (.var vu) (qNeg (.var vu₁)))
                                (.eq (.var vu') (qNeg (.var vu₁'))))))))
                          (.ex2 vm₁ (.var vm) (.ex vu₁ (.ex vu₁'
                            (.conj (.mem ((HFTerm.var vm₁).pair
                                ((HFTerm.var vj).succ.tuple3 (.var vu₁) (.var vu₁'))) (.var vs))
                              (.conj (.eq (.var vu) (qEx (.var vu₁)))
                                (.eq (.var vu') (qEx (.var vu₁'))))))))))))))))))))) := by rfl

private def abstFormDB (dtv dtk dtx dty : DBTerm) : DBFormula :=
  .ex (.ex (dbConj (dbSeq (.bvar 0) (dbSucc (.bvar 1)))
    (dbConj (.mem (dbPair (.bvar 1) (dbTuple3 (shiftBVar 2 dtk) (shiftBVar 2 dtx)
        (shiftBVar 2 dty))) (.bvar 0))
      (dbAll2 (dbSucc (.bvar 2)) (.ex (.ex (.ex (dbConj
        (.mem (dbPair (.bvar 3) (dbTuple3 (.bvar 2) (.bvar 1) (.bvar 0))) (.bvar 4))
        (dbConj (dbOrd (.bvar 2))
          (.disj (.ex (.ex (.ex (.ex
              (dbConj (dbAbstTerm (shiftBVar 10 dtv) (.bvar 6) (.bvar 3) (.bvar 1))
                (dbConj (dbAbstTerm (shiftBVar 10 dtv) (.bvar 6) (.bvar 2) (.bvar 0))
                  (dbConj (.eq (.bvar 5) (dbQMem (.bvar 3) (.bvar 2)))
                    (.eq (.bvar 4) (dbQMem (.bvar 1) (.bvar 0))))))))))
            (.disj (.ex (.ex (.ex (.ex
                (dbConj (dbAbstTerm (shiftBVar 10 dtv) (.bvar 6) (.bvar 3) (.bvar 1))
                  (dbConj (dbAbstTerm (shiftBVar 10 dtv) (.bvar 6) (.bvar 2) (.bvar 0))
                    (dbConj (.eq (.bvar 5) (dbQEq (.bvar 3) (.bvar 2)))
                      (.eq (.bvar 4) (dbQEq (.bvar 1) (.bvar 0))))))))))
              (.disj (dbEx2 (.bvar 4) (dbEx2 (.bvar 5) (.ex (.ex (.ex (.ex
                  (dbConj (.mem (dbPair (.bvar 5) (dbTuple3 (.bvar 8) (.bvar 3) (.bvar 1)))
                      (.bvar 10))
                    (dbConj (.mem (dbPair (.bvar 4) (dbTuple3 (.bvar 8) (.bvar 2) (.bvar 0)))
                        (.bvar 10))
                      (dbConj (.eq (.bvar 7) (dbQDisj (.bvar 3) (.bvar 2)))
                        (.eq (.bvar 6) (dbQDisj (.bvar 1) (.bvar 0))))))))))))
                (.disj (dbEx2 (.bvar 4) (.ex (.ex
                    (dbConj (.mem (dbPair (.bvar 2) (dbTuple3 (.bvar 5) (.bvar 1) (.bvar 0)))
                        (.bvar 7))
                      (dbConj (.eq (.bvar 4) (dbQNeg (.bvar 1)))
                        (.eq (.bvar 3) (dbQNeg (.bvar 0))))))))
                  (dbEx2 (.bvar 4) (.ex (.ex
                    (dbConj (.mem (dbPair (.bvar 2)
                          (dbTuple3 (dbSucc (.bvar 5)) (.bvar 1) (.bvar 0))) (.bvar 7))
                      (dbConj (.eq (.bvar 4) (dbQEx (.bvar 1)))
                        (.eq (.bvar 3) (dbQEx (.bvar 0)))))))))))))))))))))

private lemma fvars_abstFormDB (dtv dtk dtx dty : DBTerm) :
    (abstFormDB dtv dtk dtx dty).fvars = dtv.fvars ∪ dtk.fvars ∪ dtx.fvars ∪ dty.fvars := by
  ext a; simp [abstFormDB]; tauto

private lemma abst_abstFormDB (dtv dtk dtx dty : DBTerm) (i : HFName) (d : ℕ) :
    (abstFormDB dtv dtk dtx dty).abst i d =
      abstFormDB (dtv.abst i d) (dtk.abst i d) (dtx.abst i d) (dty.abst i d) := by
  simp [abstFormDB, Nat.add_assoc]

private lemma substFVar_abstFormDB (dtv dtk dtx dty : DBTerm) (i : HFName) (x : HFTerm) :
    (abstFormDB dtv dtk dtx dty).substFVar i x =
      abstFormDB (dtv.substFVar i x) (dtk.substFVar i x)
        (dtx.substFVar i x) (dty.substFVar i x) := by
  simp [abstFormDB]

private lemma toDB_abstFormForm (tv tk tx ty : HFTerm) :
    (abstFormForm tv tk tx ty).toDB =
      abstFormDB (.ofHFTerm tv) (.ofHFTerm tk) (.ofHFTerm tx) (.ofHFTerm ty) := by
  rw [abstFormForm_def]
  simp [abstFormDB, dbTerm_abst_freshN4_1, dbTerm_abst_freshN4_2, dbTerm_abst_freshN4_3,
    dbTerm_abst_freshN4_4, toDB_abstTermForm, toDB_isOrdForm, toDB_isSeqForm,
    HFFormula.conj_def, HFFormula.all2_def, HFFormula.ex2_def, HFFormula.all_def,
    HFFormula.imp_def, HFTerm.pair_def, HFTerm.upair_def, HFTerm.singleton_def, HFTerm.succ_def,
    HFTerm.tuple3_def, qMem_def, qEq_def, qDisj_def, qNeg_def, qEx_def, dbOfNat]

@[simp, grind =] theorem supp_abstFormForm (tv tk tx ty : HFTerm) :
    (abstFormForm tv tk tx ty).supp = tv.supp ∪ tk.supp ∪ tx.supp ∪ ty.supp := by
  rw [HFFormula.supp_def, toDB_abstFormForm, fvars_abstFormDB]; simp

@[simp, grind =] theorem subst_abstFormForm (tv tk tx ty : HFTerm) (i : HFName) (x : HFTerm) :
    (abstFormForm tv tk tx ty).subst i x =
      abstFormForm (tv.subst i x) (tk.subst i x) (tx.subst i x) (ty.subst i x) := by
  ext; rw [HFFormula.toDB_subst, toDB_abstFormForm, toDB_abstFormForm, substFVar_abstFormDB]
  simp

section AbstFormTheory

variable {M : Type*} [HFStructure M] [IsHFModel M]

@[simp, grind =] theorem evalIn_abstFormForm (e : HFName → M) (tv tk tx ty : HFTerm) :
    (abstFormForm tv tk tx ty).evalIn M e ↔
      AbstFormIn M (tv.evalIn M e) (tk.evalIn M e) (tx.evalIn M e) (ty.evalIn M e) := by
  have htv : tv.supp ⊆ tv.supp ∪ tk.supp ∪ tx.supp ∪ ty.supp :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have htk : tk.supp ⊆ tv.supp ∪ tk.supp ∪ tx.supp ∪ ty.supp :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have htx : tx.supp ⊆ tv.supp ∪ tk.supp ∪ tx.supp ∪ ty.supp :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hty : ty.supp ⊆ tv.supp ∪ tk.supp ∪ tx.supp ∪ ty.supp := Finset.subset_union_right
  rw [abstFormForm_def, abstFormIn_def]
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isSeqForm, HFFormula.evalIn_mem,
    HFTerm.evalIn_pair, HFTerm.evalIn_tuple3, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var,
    Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte,
    evalIn_update_freshN _ htk, evalIn_update_freshN _ htx, evalIn_update_freshN _ hty]
  refine exists_congr fun n ↦ exists_congr fun s ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp)]
  simp only [HFFormula.evalIn_ex, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var,
    Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦
    exists_congr fun j ↦ exists_congr fun u ↦ exists_congr fun u' ↦ ?_
  simp only [HFFormula.evalIn_conj, HFFormula.evalIn_disj, HFFormula.evalIn_mem,
    HFFormula.evalIn_eq, HFFormula.evalIn_ex, evalIn_isOrdForm, evalIn_abstTermForm,
    evalIn_qMem, evalIn_qEq, HFTerm.evalIn_pair, HFTerm.evalIn_tuple3, HFTerm.evalIn_var,
    Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte,
    evalIn_update_freshN _ htv]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    or_congr_right (or_congr_right ?_)
  refine or_congr ?_ (or_congr ?_ ?_)
  · simp only [HFFormula.evalIn_ex2, HFFormula.evalIn_ex, HFFormula.evalIn_conj,
      HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair, HFTerm.evalIn_tuple3,
      evalIn_qDisj, HFTerm.evalIn_var, Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff,
      ↓reduceIte]
    exact ⟨fun ⟨m₁, hm₁, m₂, hm₂, u₁, u₂, u₁', u₂', h⟩ ↦
        ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁, hm₂, h⟩,
      fun ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁, hm₂, h⟩ ↦
        ⟨m₁, hm₁, m₂, hm₂, u₁, u₂, u₁', u₂', h⟩⟩
  · simp only [HFFormula.evalIn_ex2, HFFormula.evalIn_ex, HFFormula.evalIn_conj,
      HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair, HFTerm.evalIn_tuple3,
      evalIn_qNeg, HFTerm.evalIn_var, Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff,
      ↓reduceIte]
    exact ⟨fun ⟨m₁, hm₁, u₁, u₁', h⟩ ↦ ⟨m₁, u₁, u₁', hm₁, h⟩,
      fun ⟨m₁, u₁, u₁', hm₁, h⟩ ↦ ⟨m₁, hm₁, u₁, u₁', h⟩⟩
  · simp only [HFFormula.evalIn_ex2, HFFormula.evalIn_ex, HFFormula.evalIn_conj,
      HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair, HFTerm.evalIn_tuple3,
      HFTerm.evalIn_succ_eq_succIn, evalIn_qEx, HFTerm.evalIn_var, Function.update_apply,
      HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨fun ⟨m₁, hm₁, u₁, u₁', h⟩ ↦ ⟨m₁, u₁, u₁', hm₁, h⟩,
      fun ⟨m₁, u₁, u₁', hm₁, h⟩ ↦ ⟨m₁, hm₁, u₁, u₁', h⟩⟩

/-- Single-valuedness of `AbstFormIn` in any `IsHFModel M`. -/
theorem AbstFormIn.unique {v k x y₁ y₂ : M}
    (h₁ : AbstFormIn M v k x y₁) (h₂ : AbstFormIn M v k x y₂) : y₁ = y₂ := by
  obtain ⟨n₁, s₁, hs₁, hmem₁, hstep₁⟩ := h₁
  obtain ⟨n₂, s₂, hs₂, hmem₂, hstep₂⟩ := h₂
  have hdef : IsDefinablePred M (fun m₁ ↦ HFStructure.mem m₁ (succIn n₁) →
      ∀ j u u₁' : M, HFStructure.mem (pairIn m₁ (tuple3In j u u₁')) s₁ →
        ∀ m₂ : M, HFStructure.mem m₂ (succIn n₂) →
          ∀ u₂' : M, HFStructure.mem (pairIn m₂ (tuple3In j u u₂')) s₂ → u₁' = u₂') := by
    let e : HFName → M := fun a ↦
      match a.idx with | 1 => succIn n₁ | 2 => s₁ | 3 => succIn n₂ | _ => s₂
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 5) (.all (.ofNat 6)
      (.all (.ofNat 7) (.imp (.mem ((fv 0).pair ((fv 5).tuple3 (fv 6) (fv 7))) (fv 2))
        (.all (.ofNat 8) (.imp (.mem (fv 8) (fv 3)) (.all (.ofNat 9)
          (.imp (.mem ((fv 8).pair ((fv 5).tuple3 (fv 6) (fv 9))) (fv 4))
            (.eq (fv 7) (fv 9)))))))))), .ofNat 0, e, fun _ ↦ ?_⟩
    simp only [HFFormula.evalIn_imp, HFFormula.evalIn_mem, HFFormula.evalIn_all,
      HFFormula.evalIn_eq, HFTerm.evalIn_pair, HFTerm.evalIn_tuple3, HFTerm.evalIn_var, fv,
      Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte, e, HFName.idx_ofNat]
  have hs₁d := (isSeqIn_def M s₁ (succIn n₁)).1 hs₁
  have hs₂d := (isSeqIn_def M s₂ (succIn n₂)).1 hs₂
  have hn₁ : IsOrdIn M n₁ := hs₁d.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))
  have hs₁_sub : ∀ {a b : M}, HFStructure.mem a (succIn n₁) →
      HFStructure.mem b a → HFStructure.mem b (succIn n₁) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 _ ha) _ hb
  have hs₂_sub : ∀ {a b : M}, HFStructure.mem a (succIn n₂) →
      HFStructure.mem b a → HFStructure.mem b (succIn n₂) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 _ ha) _ hb
  have hagree : ∀ m₁ : M, IsOrdIn M m₁ → HFStructure.mem m₁ (succIn n₁) →
      ∀ j u u₁' : M, HFStructure.mem (pairIn m₁ (tuple3In j u u₁')) s₁ →
        ∀ m₂ : M, HFStructure.mem m₂ (succIn n₂) →
          ∀ u₂' : M, HFStructure.mem (pairIn m₂ (tuple3In j u u₂')) s₂ → u₁' = u₂' :=
    fun m₁ hm₁ ↦ IsOrdIn.strong_induction_of_definable hdef
      (fun m₁ _ ih hm₁_mem j u u₁' hp₁ m₂ hm₂_mem u₂' hp₂ ↦ by
        obtain ⟨ja, ua, ua', hpa, _, hca⟩ := hstep₁ m₁ hm₁_mem
        obtain ⟨jb, ub, ub', hpb, _, hcb⟩ := hstep₂ m₂ hm₂_mem
        obtain ⟨rfl, rfl, rfl⟩ := tuple3In_inj.1 (hs₁.unique_val hp₁ hpa)
        obtain ⟨hjab, rfl, rfl⟩ := tuple3In_inj.1 (hs₂.unique_val hp₂ hpb)
        subst hjab
        rcases hca with
          ⟨a₁, a₂, a₁', a₂', ha₁, ha₂, rfl, rfl⟩ |
          ⟨a₁, a₂, a₁', a₂', ha₁, ha₂, rfl, rfl⟩ |
          ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁m, hp₂m, hsp₁, hsp₂, rfl, rfl⟩ |
          ⟨p₁, a₁, a₁', hp₁m, hsp₁, rfl, rfl⟩ |
          ⟨p₁, a₁, a₁', hp₁m, hsp₁, rfl, rfl⟩
        · rcases hcb with
            ⟨b₁, b₂, b₁', b₂', hb₁, hb₂, hq, rfl⟩ |
            ⟨_, _, _, _, _, _, hq, _⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, hq, _⟩ |
            ⟨_, _, _, _, _, hq, _⟩ |
            ⟨_, _, _, _, _, hq, _⟩
          · obtain ⟨rfl, rfl⟩ := qMemIn_inj.1 hq
            rw [ha₁.unique hb₁, ha₂.unique hb₂]
          · exact absurd hq (qMemIn_ne_qEqIn _ _ _ _)
          · exact absurd hq (qMemIn_ne_qDisjIn _ _ _ _)
          · exact absurd hq (qMemIn_ne_qNegIn _ _ _)
          · exact absurd hq (qMemIn_ne_qExIn _ _ _)
        · rcases hcb with
            ⟨_, _, _, _, _, _, hq, _⟩ |
            ⟨b₁, b₂, b₁', b₂', hb₁, hb₂, hq, rfl⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, hq, _⟩ |
            ⟨_, _, _, _, _, hq, _⟩ |
            ⟨_, _, _, _, _, hq, _⟩
          · exact absurd hq.symm (qMemIn_ne_qEqIn _ _ _ _)
          · obtain ⟨rfl, rfl⟩ := qEqIn_inj.1 hq
            rw [ha₁.unique hb₁, ha₂.unique hb₂]
          · exact absurd hq (qEqIn_ne_qDisjIn _ _ _ _)
          · exact absurd hq (qEqIn_ne_qNegIn _ _ _)
          · exact absurd hq (qEqIn_ne_qExIn _ _ _)
        · rcases hcb with
            ⟨_, _, _, _, _, _, hq, _⟩ |
            ⟨_, _, _, _, _, _, hq, _⟩ |
            ⟨q₁, q₂, b₁, b₂, b₁', b₂', hq₁m, hq₂m, hsq₁, hsq₂, hq, rfl⟩ |
            ⟨_, _, _, _, _, hq, _⟩ |
            ⟨_, _, _, _, _, hq, _⟩
          · exact absurd hq.symm (qMemIn_ne_qDisjIn _ _ _ _)
          · exact absurd hq.symm (qEqIn_ne_qDisjIn _ _ _ _)
          · obtain ⟨rfl, rfl⟩ := qDisjIn_inj.1 hq
            have e₁ := ih p₁ hp₁m (hs₁_sub hm₁_mem hp₁m) j a₁ a₁' hsp₁ q₁
              (hs₂_sub hm₂_mem hq₁m) b₁' hsq₁
            have e₂ := ih p₂ hp₂m (hs₁_sub hm₁_mem hp₂m) j a₂ a₂' hsp₂ q₂
              (hs₂_sub hm₂_mem hq₂m) b₂' hsq₂
            rw [e₁, e₂]
          · exact absurd hq (qDisjIn_ne_qNegIn _ _ _)
          · exact absurd hq (qDisjIn_ne_qExIn _ _ _)
        · rcases hcb with
            ⟨_, _, _, _, _, _, hq, _⟩ |
            ⟨_, _, _, _, _, _, hq, _⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, hq, _⟩ |
            ⟨q₁, b₁, b₁', hq₁m, hsq₁, hq, rfl⟩ |
            ⟨_, _, _, _, _, hq, _⟩
          · exact absurd hq.symm (qMemIn_ne_qNegIn _ _ _)
          · exact absurd hq.symm (qEqIn_ne_qNegIn _ _ _)
          · exact absurd hq.symm (qDisjIn_ne_qNegIn _ _ _)
          · obtain rfl := qNegIn_inj.1 hq
            have e₁ := ih p₁ hp₁m (hs₁_sub hm₁_mem hp₁m) j a₁ a₁' hsp₁ q₁
              (hs₂_sub hm₂_mem hq₁m) b₁' hsq₁
            rw [e₁]
          · exact absurd hq (qNegIn_ne_qExIn _ _)
        · rcases hcb with
            ⟨_, _, _, _, _, _, hq, _⟩ |
            ⟨_, _, _, _, _, _, hq, _⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, hq, _⟩ |
            ⟨_, _, _, _, _, hq, _⟩ |
            ⟨q₁, b₁, b₁', hq₁m, hsq₁, hq, rfl⟩
          · exact absurd hq.symm (qMemIn_ne_qExIn _ _ _)
          · exact absurd hq.symm (qEqIn_ne_qExIn _ _ _)
          · exact absurd hq.symm (qDisjIn_ne_qExIn _ _ _)
          · exact absurd hq.symm (qNegIn_ne_qExIn _ _)
          · obtain rfl := qExIn_inj.1 hq
            have e₁ := ih p₁ hp₁m (hs₁_sub hm₁_mem hp₁m) (succIn j) a₁ a₁' hsp₁ q₁
              (hs₂_sub hm₂_mem hq₁m) b₁' hsq₁
            rw [e₁]) hm₁
  exact hagree n₁ hn₁ (mem_succIn_iff.2 (Or.inr rfl)) k x y₁ hmem₁ n₂
    (mem_succIn_iff.2 (Or.inr rfl)) y₂ hmem₂

/-- Uniqueness of `abstFormForm` derivable in `HFThm`. -/
theorem abstFormForm_unique_hfthm (extraAxiom : HFFormula) (tv tk tx ty₁ ty₂ : HFTerm) :
    HFThm extraAxiom {abstFormForm tv tk tx ty₁, abstFormForm tv tk tx ty₂} (.eq ty₁ ty₂) := by
  have h : HFThm extraAxiom ∅
      ((abstFormForm tv tk tx ty₂).imp ((abstFormForm tv tk tx ty₁).imp (.eq ty₁ ty₂))) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, evalIn_abstFormForm, HFFormula.evalIn_eq]
    exact fun h₂ h₁ ↦ h₁.unique h₂
  have h1 : HFThm extraAxiom {abstFormForm tv tk tx ty₂}
      ((abstFormForm tv tk tx ty₁).imp (.eq ty₁ ty₂)) :=
    (HFThm.undeduction h).mono fun _ hx ↦ by simpa using hx
  exact HFThm.undeduction h1

private def dbTermSubterms : DBTerm → List DBTerm
  | .zero => [.zero]
  | .fvar i => [.fvar i]
  | .bvar k => [.bvar k]
  | .eats t₁ t₂ => dbTermSubterms t₁ ++ dbTermSubterms t₂ ++ [.eats t₁ t₂]

private lemma dbTermSubterms_length_pos (t : DBTerm) : 0 < (dbTermSubterms t).length := by
  cases t <;> simp [dbTermSubterms]

private lemma dbTermSubterms_last (t : DBTerm) :
    (dbTermSubterms t)[(dbTermSubterms t).length - 1]?.getD .zero = t := by
  cases t with
  | zero | fvar _ | bvar _ => rfl
  | eats t₁ t₂ => simp [dbTermSubterms]

private lemma dbTermSubterms_step (t : DBTerm) :
    ∀ idx < (dbTermSubterms t).length,
      let u := (dbTermSubterms t)[idx]?.getD .zero
      u = .zero ∨ (∃ i : HFName, u = .fvar i) ∨ (∃ k : ℕ, u = .bvar k) ∨
        ∃ idx₁ < idx, ∃ idx₂ < idx,
          u = .eats ((dbTermSubterms t)[idx₁]?.getD .zero)
            ((dbTermSubterms t)[idx₂]?.getD .zero) := by
  induction t with
  | zero =>
    intro idx hlt
    have hidx : idx = 0 := by simp only [dbTermSubterms, List.length_singleton] at hlt; omega
    subst hidx; exact Or.inl rfl
  | fvar i =>
    intro idx hlt
    have hidx : idx = 0 := by simp only [dbTermSubterms, List.length_singleton] at hlt; omega
    subst hidx; exact Or.inr (Or.inl ⟨i, rfl⟩)
  | bvar k =>
    intro idx hlt
    have hidx : idx = 0 := by simp only [dbTermSubterms, List.length_singleton] at hlt; omega
    subst hidx; exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))
  | eats t₁ t₂ ih₁ ih₂ =>
    intro idx hlt
    have hp₁ := dbTermSubterms_length_pos t₁; have hp₂ := dbTermSubterms_length_pos t₂
    have hlast₁ := dbTermSubterms_last t₁; have hlast₂ := dbTermSubterms_last t₂
    set l₁ := dbTermSubterms t₁; set l₂ := dbTermSubterms t₂
    change idx < (l₁ ++ l₂ ++ [t₁.eats t₂]).length at hlt
    simp only [List.length_append, List.length_singleton] at hlt
    have hgetL : ∀ k < l₁.length, (l₁ ++ l₂ ++ [t₁.eats t₂])[k]? = l₁[k]? := fun k hk ↦ by
      rw [List.append_assoc, List.getElem?_append_left hk]
    have hgetM : ∀ k, l₁.length ≤ k → k < l₁.length + l₂.length →
        (l₁ ++ l₂ ++ [t₁.eats t₂])[k]? = l₂[k - l₁.length]? := fun k hk₁ hk₂ ↦ by
      rw [List.getElem?_append_left (by simp [hk₂]), List.getElem?_append_right hk₁]
    by_cases h₁ : idx < l₁.length
    · dsimp only
      rw [show (dbTermSubterms (.eats t₁ t₂))[idx]? = (l₁ ++ l₂ ++ [t₁.eats t₂])[idx]? from rfl,
        hgetL idx h₁]
      rcases ih₁ idx h₁ with h0 | hv | hb | ⟨i₁, hi₁, i₂, hi₂, heq⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hv)
      · exact Or.inr (Or.inr (Or.inl hb))
      · refine Or.inr (Or.inr (Or.inr ⟨i₁, hi₁, i₂, hi₂, ?_⟩))
        rw [show (dbTermSubterms (.eats t₁ t₂))[i₁]? = (l₁ ++ l₂ ++ [t₁.eats t₂])[i₁]? from rfl,
          show (dbTermSubterms (.eats t₁ t₂))[i₂]? = (l₁ ++ l₂ ++ [t₁.eats t₂])[i₂]? from rfl,
          hgetL i₁ (hi₁.trans h₁), hgetL i₂ (hi₂.trans h₁)]
        exact heq
    · by_cases h₂ : idx < l₁.length + l₂.length
      · dsimp only
        have hlt₂ : idx - l₁.length < l₂.length := by omega
        rw [show (dbTermSubterms (.eats t₁ t₂))[idx]? = (l₁ ++ l₂ ++ [t₁.eats t₂])[idx]? from rfl,
          hgetM idx (Nat.le_of_not_lt h₁) h₂]
        rcases ih₂ (idx - l₁.length) hlt₂ with h0 | hv | hb | ⟨i₁, hi₁, i₂, hi₂, heq⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hv)
        · exact Or.inr (Or.inr (Or.inl hb))
        · refine Or.inr (Or.inr (Or.inr ⟨l₁.length + i₁, by omega, l₁.length + i₂, by omega, ?_⟩))
          rw [show (dbTermSubterms (.eats t₁ t₂))[l₁.length + i₁]? =
              (l₁ ++ l₂ ++ [t₁.eats t₂])[l₁.length + i₁]? from rfl,
            show (dbTermSubterms (.eats t₁ t₂))[l₁.length + i₂]? =
              (l₁ ++ l₂ ++ [t₁.eats t₂])[l₁.length + i₂]? from rfl,
            hgetM (l₁.length + i₁) (by omega) (by omega),
            hgetM (l₁.length + i₂) (by omega) (by omega)]
          simpa using heq
      · have hidx : idx = l₁.length + l₂.length := by omega
        subst idx; dsimp only
        have hend : (l₁ ++ l₂ ++ [t₁.eats t₂])[l₁.length + l₂.length]? = some (.eats t₁ t₂) := by
          have heq : l₁.length + l₂.length = (l₁ ++ l₂).length := by simp
          rw [heq, List.getElem?_append_right (Nat.le_refl _)]; simp
        rw [show (dbTermSubterms (.eats t₁ t₂))[l₁.length + l₂.length]? =
            (l₁ ++ l₂ ++ [t₁.eats t₂])[l₁.length + l₂.length]? from rfl,
          hend, Option.getD_some]
        refine Or.inr (Or.inr (Or.inr ⟨l₁.length - 1, by omega, l₁.length + (l₂.length - 1),
          by omega, ?_⟩))
        rw [show (dbTermSubterms (.eats t₁ t₂))[l₁.length - 1]? =
            (l₁ ++ l₂ ++ [t₁.eats t₂])[l₁.length - 1]? from rfl,
          show (dbTermSubterms (.eats t₁ t₂))[l₁.length + (l₂.length - 1)]? =
            (l₁ ++ l₂ ++ [t₁.eats t₂])[l₁.length + (l₂.length - 1)]? from rfl,
          hgetL (l₁.length - 1) (by omega), hlast₁,
          hgetM (l₁.length + (l₂.length - 1)) (by omega) (by omega)]
        have hsub : l₁.length + (l₂.length - 1) - l₁.length = l₂.length - 1 := by omega
        rw [hsub, hlast₂]

private lemma abstTermIn_not_isVarCodeIn_local (e : HFName → M) {v : M} (hv : ¬ IsVarCodeIn M v)
    (dt : DBTerm) (d : ℕ) :
    AbstTermIn M v (ofNatIn M d)
      ((vquotDBTerm ∅ dt).evalIn M e) ((vquotDBTerm ∅ dt).evalIn M e) := by
  have hpos : 0 < (dbTermSubterms dt).length := dbTermSubterms_length_pos dt
  let n := (dbTermSubterms dt).length - 1
  have hn : n + 1 = (dbTermSubterms dt).length := Nat.sub_add_cancel hpos
  let f : ℕ → M := fun idx ↦
    let u := (dbTermSubterms dt)[idx]?.getD .zero
    pairIn ((vquotDBTerm ∅ u).evalIn M e) ((vquotDBTerm ∅ u).evalIn M e)
  rw [abstTermIn_def]
  refine ⟨ofNatIn M n, seqOfFin M (n + 1) f, ?_, ?_, ?_⟩
  · simpa [ofNatIn_succ] using isSeqIn_seqOfFin (n + 1) f
  · rw [mem_pairIn_seqOfFin_iff]
    exact ⟨n, Nat.lt_succ_self n, rfl, by dsimp [f]; rw [dbTermSubterms_last dt]⟩
  · intro m hm
    obtain ⟨idx, hlt, rfl⟩ := mem_succIn_ofNatIn_iff.1 hm
    refine ⟨_, _, (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨idx, hlt, rfl, rfl⟩, ?_⟩
    have hlt_l : idx < (dbTermSubterms dt).length := by simpa [← hn] using hlt
    rcases dbTermSubterms_step dt idx hlt_l with
      h0 | ⟨j, hvar⟩ | ⟨k, hb⟩ | ⟨i₁, hi₁, i₂, hi₂, heats⟩
    · left; rw [h0]; simp
    · right; right; left; rw [hvar]
      have hvc : IsVarCodeIn M ((vquotDBTerm ∅ (.fvar j)).evalIn M e) := by
        simpa [quotTerm_var] using isVarCodeIn_evalIn_quotTerm_var e j
      exact ⟨hvc, fun heq ↦ hv (heq ▸ hvc), rfl⟩
    · right; right; right; left; rw [hb]
      exact ⟨ofNatIn M k, isOrdIn_ofNatIn k, by simp [evalIn_qBVar], by simp [evalIn_qBVar]⟩
    · right; right; right; right; rw [heats]
      exact ⟨ofNatIn M i₁, ofNatIn M i₂, _, _, _, _, mem_ofNatIn_iff.2 hi₁,
        mem_ofNatIn_iff.2 hi₂, (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₁, by omega, rfl, rfl⟩,
        (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₂, by omega, rfl, rfl⟩,
        by simp [evalIn_qEats], by simp [evalIn_qEats]⟩

/-- `AbstFormIn` holds on the Gödel code of any `DBFormula` and its de Bruijn abstraction
`φ.abst i d`. -/
theorem abstFormIn_dbFormula (e : HFName → M) (φ : DBFormula) (i : HFName) (d : ℕ) :
    AbstFormIn M ((quotTerm (.var i)).evalIn M e) (ofNatIn M d)
      ((vquotDBFormula ∅ φ).evalIn M e) ((vquotDBFormula ∅ (φ.abst i d)).evalIn M e) := by
  let tr := dbFormulaAbstTrace φ d
  have hpos : 0 < tr.length := dbFormulaAbstTrace_length_pos φ d
  let n := tr.length - 1
  have hn : n + 1 = tr.length := Nat.sub_add_cancel hpos
  let f : ℕ → M := fun idx ↦
    let entry := tr[idx]?.getD (0, .mem .zero .zero)
    tuple3In (ofNatIn M entry.1)
      ((vquotDBFormula ∅ entry.2).evalIn M e)
      ((vquotDBFormula ∅ (entry.2.abst i entry.1)).evalIn M e)
  refine ⟨ofNatIn M n, seqOfFin M (n + 1) f, ?_, ?_, ?_⟩
  · simpa [ofNatIn_succ] using isSeqIn_seqOfFin (n + 1) f
  · rw [mem_pairIn_seqOfFin_iff]
    refine ⟨n, Nat.lt_succ_self n, rfl, ?_⟩
    dsimp only [f, tr]
    rw [dbFormulaAbstTrace_last φ d]
  · intro m hm
    obtain ⟨idx, hlt, rfl⟩ := mem_succIn_ofNatIn_iff.1 hm
    let entry := tr[idx]?.getD (0, .mem .zero .zero)
    refine ⟨ofNatIn M entry.1, (vquotDBFormula ∅ entry.2).evalIn M e,
      (vquotDBFormula ∅ (entry.2.abst i entry.1)).evalIn M e,
      (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨idx, hlt, rfl, rfl⟩,
      isOrdIn_ofNatIn entry.1, ?_⟩
    have hlt_l : idx < tr.length := by simpa [← hn] using hlt
    rcases dbFormulaAbstTrace_step φ d idx hlt_l with
      ⟨t₁, t₂, hmem⟩ | ⟨t₁, t₂, heq⟩ | ⟨i₁, hi₁, i₂, hi₂, hd₁, hd₂, hdisj⟩ |
      ⟨i₁, hi₁, hd₁, hneg⟩ | ⟨i₁, hi₁, hd₁, hex⟩
    · left
      refine ⟨(vquotDBTerm ∅ t₁).evalIn M e, (vquotDBTerm ∅ t₂).evalIn M e,
        (vquotDBTerm ∅ (t₁.abst i entry.1)).evalIn M e,
        (vquotDBTerm ∅ (t₂.abst i entry.1)).evalIn M e,
        abstTermIn_dbTerm e t₁ i entry.1, abstTermIn_dbTerm e t₂ i entry.1, ?_, ?_⟩
      · rw [hmem]; simp [evalIn_qMem]
      · rw [hmem]; simp [evalIn_qMem]
    · right; left
      refine ⟨(vquotDBTerm ∅ t₁).evalIn M e, (vquotDBTerm ∅ t₂).evalIn M e,
        (vquotDBTerm ∅ (t₁.abst i entry.1)).evalIn M e,
        (vquotDBTerm ∅ (t₂.abst i entry.1)).evalIn M e,
        abstTermIn_dbTerm e t₁ i entry.1, abstTermIn_dbTerm e t₂ i entry.1, ?_, ?_⟩
      · rw [heq]; simp [evalIn_qEq]
      · rw [heq]; simp [evalIn_qEq]
    · right; right; left
      refine ⟨ofNatIn M i₁, ofNatIn M i₂,
        (vquotDBFormula ∅ (tr[i₁]?.getD (0, .mem .zero .zero)).2).evalIn M e,
        (vquotDBFormula ∅ (tr[i₂]?.getD (0, .mem .zero .zero)).2).evalIn M e,
        (vquotDBFormula ∅ ((tr[i₁]?.getD (0, .mem .zero .zero)).2.abst i entry.1)).evalIn M e,
        (vquotDBFormula ∅ ((tr[i₂]?.getD (0, .mem .zero .zero)).2.abst i entry.1)).evalIn M e,
        mem_ofNatIn_iff.2 hi₁, mem_ofNatIn_iff.2 hi₂, ?_, ?_, ?_, ?_⟩
      · rw [← hd₁]
        exact (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₁, by omega, rfl, rfl⟩
      · rw [← hd₂]
        exact (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₂, by omega, rfl, rfl⟩
      · dsimp only [entry, tr]; rw [hdisj]; simp [evalIn_qDisj]
      · dsimp only [entry, tr]; rw [hdisj]; simp [evalIn_qDisj]
    · right; right; right; left
      refine ⟨ofNatIn M i₁,
        (vquotDBFormula ∅ (tr[i₁]?.getD (0, .mem .zero .zero)).2).evalIn M e,
        (vquotDBFormula ∅ ((tr[i₁]?.getD (0, .mem .zero .zero)).2.abst i entry.1)).evalIn M e,
        mem_ofNatIn_iff.2 hi₁, ?_, ?_, ?_⟩
      · rw [← hd₁]
        exact (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₁, by omega, rfl, rfl⟩
      · dsimp only [entry, tr]; rw [hneg]; simp [evalIn_qNeg]
      · dsimp only [entry, tr]; rw [hneg]; simp [evalIn_qNeg]
    · right; right; right; right
      refine ⟨ofNatIn M i₁,
        (vquotDBFormula ∅ (tr[i₁]?.getD (0, .mem .zero .zero)).2).evalIn M e,
        (vquotDBFormula ∅ ((tr[i₁]?.getD (0, .mem .zero .zero)).2.abst i (entry.1 + 1))).evalIn M e,
        mem_ofNatIn_iff.2 hi₁, ?_, ?_, ?_⟩
      · rw [← ofNatIn_succ, ← hd₁]
        exact (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₁, by omega, rfl, rfl⟩
      · dsimp only [entry, tr]; rw [hex]; simp [evalIn_qEx]
      · dsimp only [entry, tr]; rw [hex]; simp [evalIn_qEx]

/-- If `v` is not a variable code in `M`, `AbstFormIn M v d` acts as the identity on any
coded `DBFormula`. -/
theorem abstFormIn_not_isVarCodeIn (e : HFName → M) {v : M} (hv : ¬ IsVarCodeIn M v)
    (φ : DBFormula) (d : ℕ) :
    AbstFormIn M v (ofNatIn M d)
      ((vquotDBFormula ∅ φ).evalIn M e) ((vquotDBFormula ∅ φ).evalIn M e) := by
  let tr := dbFormulaAbstTrace φ d
  have hpos : 0 < tr.length := dbFormulaAbstTrace_length_pos φ d
  let n := tr.length - 1
  have hn : n + 1 = tr.length := Nat.sub_add_cancel hpos
  let f : ℕ → M := fun idx ↦
    let entry := tr[idx]?.getD (0, .mem .zero .zero)
    tuple3In (ofNatIn M entry.1)
      ((vquotDBFormula ∅ entry.2).evalIn M e)
      ((vquotDBFormula ∅ entry.2).evalIn M e)
  refine ⟨ofNatIn M n, seqOfFin M (n + 1) f, ?_, ?_, ?_⟩
  · simpa [ofNatIn_succ] using isSeqIn_seqOfFin (n + 1) f
  · rw [mem_pairIn_seqOfFin_iff]
    refine ⟨n, Nat.lt_succ_self n, rfl, ?_⟩
    dsimp only [f, tr]
    rw [dbFormulaAbstTrace_last φ d]
  · intro m hm
    obtain ⟨idx, hlt, rfl⟩ := mem_succIn_ofNatIn_iff.1 hm
    let entry := tr[idx]?.getD (0, .mem .zero .zero)
    refine ⟨ofNatIn M entry.1, (vquotDBFormula ∅ entry.2).evalIn M e,
      (vquotDBFormula ∅ entry.2).evalIn M e,
      (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨idx, hlt, rfl, rfl⟩,
      isOrdIn_ofNatIn entry.1, ?_⟩
    have hlt_l : idx < tr.length := by simpa [← hn] using hlt
    rcases dbFormulaAbstTrace_step φ d idx hlt_l with
      ⟨t₁, t₂, hmem⟩ | ⟨t₁, t₂, heq⟩ | ⟨i₁, hi₁, i₂, hi₂, hd₁, hd₂, hdisj⟩ |
      ⟨i₁, hi₁, hd₁, hneg⟩ | ⟨i₁, hi₁, hd₁, hex⟩
    · left
      refine ⟨(vquotDBTerm ∅ t₁).evalIn M e, (vquotDBTerm ∅ t₂).evalIn M e,
        (vquotDBTerm ∅ t₁).evalIn M e, (vquotDBTerm ∅ t₂).evalIn M e,
        abstTermIn_not_isVarCodeIn_local e hv t₁ entry.1,
        abstTermIn_not_isVarCodeIn_local e hv t₂ entry.1, ?_, ?_⟩
      · rw [hmem]; simp [evalIn_qMem]
      · rw [hmem]; simp [evalIn_qMem]
    · right; left
      refine ⟨(vquotDBTerm ∅ t₁).evalIn M e, (vquotDBTerm ∅ t₂).evalIn M e,
        (vquotDBTerm ∅ t₁).evalIn M e, (vquotDBTerm ∅ t₂).evalIn M e,
        abstTermIn_not_isVarCodeIn_local e hv t₁ entry.1,
        abstTermIn_not_isVarCodeIn_local e hv t₂ entry.1, ?_, ?_⟩
      · rw [heq]; simp [evalIn_qEq]
      · rw [heq]; simp [evalIn_qEq]
    · right; right; left
      refine ⟨ofNatIn M i₁, ofNatIn M i₂,
        (vquotDBFormula ∅ (tr[i₁]?.getD (0, .mem .zero .zero)).2).evalIn M e,
        (vquotDBFormula ∅ (tr[i₂]?.getD (0, .mem .zero .zero)).2).evalIn M e,
        (vquotDBFormula ∅ (tr[i₁]?.getD (0, .mem .zero .zero)).2).evalIn M e,
        (vquotDBFormula ∅ (tr[i₂]?.getD (0, .mem .zero .zero)).2).evalIn M e,
        mem_ofNatIn_iff.2 hi₁, mem_ofNatIn_iff.2 hi₂, ?_, ?_, ?_, ?_⟩
      · rw [← hd₁]
        exact (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₁, by omega, rfl, rfl⟩
      · rw [← hd₂]
        exact (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₂, by omega, rfl, rfl⟩
      · dsimp only [entry, tr]; rw [hdisj]; simp [evalIn_qDisj]
      · dsimp only [entry, tr]; rw [hdisj]; simp [evalIn_qDisj]
    · right; right; right; left
      refine ⟨ofNatIn M i₁,
        (vquotDBFormula ∅ (tr[i₁]?.getD (0, .mem .zero .zero)).2).evalIn M e,
        (vquotDBFormula ∅ (tr[i₁]?.getD (0, .mem .zero .zero)).2).evalIn M e,
        mem_ofNatIn_iff.2 hi₁, ?_, ?_, ?_⟩
      · rw [← hd₁]
        exact (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₁, by omega, rfl, rfl⟩
      · dsimp only [entry, tr]; rw [hneg]; simp [evalIn_qNeg]
      · dsimp only [entry, tr]; rw [hneg]; simp [evalIn_qNeg]
    · right; right; right; right
      refine ⟨ofNatIn M i₁,
        (vquotDBFormula ∅ (tr[i₁]?.getD (0, .mem .zero .zero)).2).evalIn M e,
        (vquotDBFormula ∅ (tr[i₁]?.getD (0, .mem .zero .zero)).2).evalIn M e,
        mem_ofNatIn_iff.2 hi₁, ?_, ?_, ?_⟩
      · rw [← ofNatIn_succ, ← hd₁]
        exact (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₁, by omega, rfl, rfl⟩
      · dsimp only [entry, tr]; rw [hex]; simp [evalIn_qEx]
      · dsimp only [entry, tr]; rw [hex]; simp [evalIn_qEx]

private lemma evalIn_vquotDBTerm_abst_ne (e : HFName → M) {i : HFName} {dt : DBTerm}
    (hi : i ∈ dt.fvars) (d : ℕ) :
    (vquotDBTerm ∅ (dt.abst i d)).evalIn M e ≠ (vquotDBTerm ∅ dt).evalIn M e := by
  induction dt with
  | zero | bvar _ => simp at hi
  | fvar j =>
    have hij : i = j := by simpa using hi
    subst hij; intro h
    rw [show (DBTerm.fvar i).abst i d = .bvar d from by simp] at h
    simp only [vquotDBTerm_bvar, evalIn_qBVar, HFTerm.evalIn_ofNat, vquotDBTerm_fvar,
      Finset.notMem_empty, ↓reduceIte] at h
    exact absurd (h ▸ isOrdIn_ofNatIn (M := M) (i.idx + 1)) (not_isOrdIn_qBVarIn _)
  | eats t₁ t₂ ih₁ ih₂ =>
    intro h
    rw [show (DBTerm.eats t₁ t₂).abst i d = .eats (t₁.abst i d) (t₂.abst i d) from rfl] at h
    simp only [vquotDBTerm_eats, evalIn_qEats, qEatsIn_inj] at h
    rcases Finset.mem_union.1 hi with h₁ | h₂
    · exact ih₁ h₁ h.1
    · exact ih₂ h₂ h.2

private lemma evalIn_vquotDBFormula_abst_ne (e : HFName → M) {i : HFName} {φ : DBFormula}
    (hi : i ∈ φ.fvars) (d : ℕ) :
    (vquotDBFormula ∅ (φ.abst i d)).evalIn M e ≠ (vquotDBFormula ∅ φ).evalIn M e := by
  induction φ generalizing d with
  | mem t₁ t₂ =>
    intro h
    rw [show (DBFormula.mem t₁ t₂).abst i d = .mem (t₁.abst i d) (t₂.abst i d) from rfl] at h
    simp only [vquotDBFormula_mem, evalIn_qMem, qMemIn_inj] at h
    rcases Finset.mem_union.1 (by simpa using hi) with h₁ | h₂
    · exact evalIn_vquotDBTerm_abst_ne e h₁ d h.1
    · exact evalIn_vquotDBTerm_abst_ne e h₂ d h.2
  | eq t₁ t₂ =>
    intro h
    rw [show (DBFormula.eq t₁ t₂).abst i d = .eq (t₁.abst i d) (t₂.abst i d) from rfl] at h
    simp only [vquotDBFormula_eq, evalIn_qEq, qEqIn_inj] at h
    rcases Finset.mem_union.1 (by simpa using hi) with h₁ | h₂
    · exact evalIn_vquotDBTerm_abst_ne e h₁ d h.1
    · exact evalIn_vquotDBTerm_abst_ne e h₂ d h.2
  | disj φ₁ φ₂ ih₁ ih₂ =>
    intro h
    rw [show (DBFormula.disj φ₁ φ₂).abst i d = .disj (φ₁.abst i d) (φ₂.abst i d) from rfl] at h
    simp only [vquotDBFormula_disj, evalIn_qDisj, qDisjIn_inj] at h
    rcases Finset.mem_union.1 (by simpa using hi) with h₁ | h₂
    · exact ih₁ h₁ d h.1
    · exact ih₂ h₂ d h.2
  | neg φ₁ ih =>
    intro h
    rw [show (DBFormula.neg φ₁).abst i d = .neg (φ₁.abst i d) from rfl] at h
    simp only [vquotDBFormula_neg, evalIn_qNeg, qNegIn_inj] at h
    exact ih (by simpa using hi) d h
  | ex φ₁ ih =>
    intro h
    rw [show (DBFormula.ex φ₁).abst i d = .ex (φ₁.abst i (d + 1)) from rfl] at h
    simp only [vquotDBFormula_ex, evalIn_qEx, qExIn_inj] at h
    exact ih (by simpa using hi) (d + 1) h

private lemma dbTerm_abst_of_notMem_fvars {t : DBTerm} {i : HFName} (hi : i ∉ t.fvars) (d : ℕ) :
    t.abst i d = t := by induction t <;> simp_all

private lemma dbFormula_abst_of_notMem {φ : DBFormula} {i : HFName} (hi : i ∉ φ.fvars) (d : ℕ) :
    φ.abst i d = φ := by
  induction φ generalizing d with
  | mem t₁ t₂ =>
    rw [show (DBFormula.mem t₁ t₂).fvars = t₁.fvars ∪ t₂.fvars from rfl,
      Finset.mem_union, not_or] at hi
    simp [dbTerm_abst_of_notMem_fvars hi.1, dbTerm_abst_of_notMem_fvars hi.2]
  | eq t₁ t₂ =>
    rw [show (DBFormula.eq t₁ t₂).fvars = t₁.fvars ∪ t₂.fvars from rfl,
      Finset.mem_union, not_or] at hi
    simp [dbTerm_abst_of_notMem_fvars hi.1, dbTerm_abst_of_notMem_fvars hi.2]
  | disj φ₁ φ₂ ih₁ ih₂ =>
    rw [show (DBFormula.disj φ₁ φ₂).fvars = φ₁.fvars ∪ φ₂.fvars from rfl,
      Finset.mem_union, not_or] at hi
    simp [ih₁ hi.1 d, ih₂ hi.2 d]
  | neg φ₁ ih => simp [ih hi d]
  | ex φ₁ ih => simp [ih hi (d + 1)]

/-- A free variable `i` is absent from `φ.fvars` iff `AbstFormIn` fixes `vquotDBFormula ∅ φ`. -/
theorem abstFormIn_notMem_fvars_iff (e : HFName → M) (i : HFName) (φ : DBFormula) :
    i ∉ φ.fvars ↔
      AbstFormIn M ((quotTerm (.var i)).evalIn M e) (ofNatIn M 0)
        ((vquotDBFormula ∅ φ).evalIn M e) ((vquotDBFormula ∅ φ).evalIn M e) := by
  refine ⟨fun hi ↦ ?_, fun h ↦ ?_⟩
  · have hab : φ.abst i 0 = φ := dbFormula_abst_of_notMem hi 0
    simpa [hab] using abstFormIn_dbFormula e φ i 0
  · intro hi
    exact evalIn_vquotDBFormula_abst_ne e hi 0 ((abstFormIn_dbFormula e φ i 0).unique h)

/-- A variable `i` is absent from `A.supp` iff `AbstFormIn` fixes `quotFm A`. -/
theorem abstFormIn_notMem_supp_iff (e : HFName → M) (i : HFName) (A : HFFormula) :
    i ∉ A.supp ↔
      AbstFormIn M ((quotTerm (.var i)).evalIn M e) (ofNatIn M 0)
        ((quotFm A).evalIn M e) ((quotFm A).evalIn M e) := by
  simpa [HFFormula.supp_def, quotFm_def, vquotFm_def] using
    abstFormIn_notMem_fvars_iff e i A.toDB

end AbstFormTheory

end Papers.arxiv_2104_14260
