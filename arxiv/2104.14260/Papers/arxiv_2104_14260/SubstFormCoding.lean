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

public import Papers.arxiv_2104_14260.SubstitutionCoding
public import Papers.arxiv_2104_14260.SigmaCompleteness

/-!
# Coded Formula Substitution (`SubstFormIn`, `substFormForm`) and $\Sigma$-Status

Formalizes the semantic and first-order coding predicates for formula-level substitution
(`SubstFormIn`, `substFormForm`), constructor and structural rules (`SubstFormIn.qMem`,
`SubstFormIn.qEq`, `SubstFormIn.qDisj`, `SubstFormIn.qNeg`, `SubstFormIn.qEx`,
`SubstFormIn.qTru`, `SubstFormIn.qFls`, `SubstFormIn.qImp`, `SubstFormIn.qConj`,
`SubstFormIn.qIff`, `SubstFormIn.qAll`), single-valuedness (`SubstFormIn.unique`,
`substFormForm_unique_hfthm`), exact agreement with `vquotDBFormula`, `quotFm`, and `vquotFm`
(`substFormIn_vquotDBFormula_quotTerm`, `substFormIn_quotFm`, `substFormIn_vquotDBFormula_var`,
`substFormIn_vquotFm_var`), non-occurrence invariance (`substFormIn_self_of_notMem_fvars`,
`substFormIn_self_of_notMem_supp`, `substFormIn_not_isVarCodeIn`), and `IsSigma` status
(`isSigma_substTermForm`, `isSigma_substFormForm`).

## Main declarations

* `Papers.arxiv_2104_14260.SubstFormIn`, `Papers.arxiv_2104_14260.substFormForm`:
  semantic and first-order coded substitution predicates on formulas.
* `Papers.arxiv_2104_14260.SubstFormIn.unique`,
  `Papers.arxiv_2104_14260.substFormForm_unique_hfthm`:
  single-valuedness of coded formula substitution in any `IsHFModel` and inside `HFThm`.
* `Papers.arxiv_2104_14260.substFormIn_vquotDBFormula_quotTerm`,
  `Papers.arxiv_2104_14260.substFormIn_quotFm`,
  `Papers.arxiv_2104_14260.substFormIn_vquotDBFormula_var`,
  `Papers.arxiv_2104_14260.substFormIn_vquotFm_var`:
  exact agreement of `SubstFormIn` with `DBFormula.substFVar`, `HFFormula.subst`, and
  pseudo-coding.
* `Papers.arxiv_2104_14260.substFormIn_self_of_notMem_fvars`,
  `Papers.arxiv_2104_14260.substFormIn_self_of_notMem_supp`,
  `Papers.arxiv_2104_14260.substFormIn_not_isVarCodeIn`:
  invariance of coded formula substitution when the variable does not occur or `v` is not a
  variable code.
* `Papers.arxiv_2104_14260.isSigma_substTermForm`,
  `Papers.arxiv_2104_14260.isSigma_substFormForm`:
  $\Sigma$-status of `substTermForm` and `substFormForm`.

## Source correspondence

* `logic-paper.tex`:
  - Section 4 (``, lines 430–474): coded formula substitution.
  - Section 5 (``, lines 480–487): $\Sigma$-status of coded substitution.
  - Section 6 (``, lines 600–665): pseudo-coded substitution with constant
    variables.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Internal De Bruijn, Evaluation, and Sequence Helpers -/

section InternalHelpers

private lemma dbTerm_abst_of_notMem {t : HFTerm} {z : HFName} (hz : z ∉ t.supp) (d : ℕ) :
    (DBTerm.ofHFTerm t).abst z d = .ofHFTerm t := by induction t <;> simp_all

private lemma dbTerm_abst_freshN4_1 (t₁ t₂ t₃ t₄ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₁).abst
        (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ (t₃.supp ∪ t₄.supp))) n) d = .ofHFTerm t₁ :=
  dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_left _ h)) d

private lemma dbTerm_abst_freshN4_2 (t₁ t₂ t₃ t₄ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₂).abst
        (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ (t₃.supp ∪ t₄.supp))) n) d = .ofHFTerm t₂ :=
  dbTerm_abst_of_notMem
    (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ (Finset.mem_union_left _ h))) d

private lemma dbTerm_abst_freshN4_3 (t₁ t₂ t₃ t₄ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₃).abst
        (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ (t₃.supp ∪ t₄.supp))) n) d = .ofHFTerm t₃ :=
  dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h)))) d

private lemma dbTerm_abst_freshN4_4 (t₁ t₂ t₃ t₄ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₄).abst
        (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ (t₃.supp ∪ t₄.supp))) n) d = .ofHFTerm t₄ :=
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
    (dbSeq ds dtk).fvars = ds.fvars ∪ dtk.fvars := by ext; simp [dbSeq]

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

private def substTermDB (dtv dtx dtt dtt' : DBTerm) : DBFormula :=
  .ex (.ex (dbConj (dbSeq (.bvar 0) (dbSucc (.bvar 1)))
    (dbConj (.mem (dbPair (.bvar 1) (dbPair (shiftBVar 2 dtt) (shiftBVar 2 dtt'))) (.bvar 0))
      (dbAll2 (dbSucc (.bvar 2)) (.ex (.ex (dbConj
        (.mem (dbPair (.bvar 2) (dbPair (.bvar 1) (.bvar 0))) (.bvar 3))
        (.disj (dbConj (.eq (.bvar 1) .zero) (.eq (.bvar 0) .zero))
          (.disj (dbConj (dbVarCode (.bvar 1))
              (dbConj (.eq (.bvar 1) (shiftBVar 5 dtv)) (.eq (.bvar 0) (shiftBVar 5 dtx))))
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

@[simp] private lemma fvars_substTermDB (dtv dtx dtt dtt' : DBTerm) :
    (substTermDB dtv dtx dtt dtt').fvars = dtv.fvars ∪ dtx.fvars ∪ dtt.fvars ∪ dtt'.fvars := by
  ext a; simp [substTermDB]; tauto

@[simp] private lemma abst_substTermDB (dtv dtx dtt dtt' : DBTerm) (i : HFName) (d : ℕ) :
    (substTermDB dtv dtx dtt dtt').abst i d =
      substTermDB (dtv.abst i d) (dtx.abst i d) (dtt.abst i d) (dtt'.abst i d) := by
  simp [substTermDB, Nat.add_assoc]

@[simp] private lemma substFVar_substTermDB (dtv dtx dtt dtt' : DBTerm)
    (i : HFName) (x : HFTerm) :
    (substTermDB dtv dtx dtt dtt').substFVar i x =
      substTermDB (dtv.substFVar i x) (dtx.substFVar i x)
        (dtt.substFVar i x) (dtt'.substFVar i x) := by
  simp [substTermDB]

private lemma toDB_substTermForm (tv tx tt tt' : HFTerm) :
    (substTermForm tv tx tt tt').toDB =
      substTermDB (.ofHFTerm tv) (.ofHFTerm tx) (.ofHFTerm tt) (.ofHFTerm tt') := by
  rw [substTermForm_def]
  simp [substTermDB, dbTerm_abst_freshN4_1, dbTerm_abst_freshN4_2, dbTerm_abst_freshN4_3,
    dbTerm_abst_freshN4_4, toDB_isVarCodeForm, toDB_isOrdForm, toDB_isSeqForm,
    HFFormula.conj_def, HFFormula.all2_def, HFFormula.ex2_def, HFFormula.all_def,
    HFFormula.imp_def, HFTerm.pair_def, HFTerm.upair_def, HFTerm.singleton_def, HFTerm.succ_def,
    HFTerm.tuple3_def, qBVar_def, qEats_def, dbOfNat]

private lemma evalIn_update_freshN {M : Type*} [HFStructure M] (e : HFName → M)
    {av : Finset HFName} {t : HFTerm} (ht : t.supp ⊆ av) (k : ℕ) (a : M) :
    t.evalIn M (Function.update e (HFName.freshN av k) a) = t.evalIn M e :=
  HFTerm.evalIn_congr M fun _ hx ↦
    Function.update_of_ne (ne_of_mem_of_not_mem (ht hx) (HFName.freshN_notMem av k)) a e

private lemma seq_of_ordAddIn_cases {M : Type*} [HFStructure M] [IsHFModel M]
    {n₁ n₂ sum m : M} (hadd : OrdAddIn M n₁ n₂ sum) (hm : HFStructure.mem m sum) :
    HFStructure.mem m n₁ ∨ ∃ j : M, HFStructure.mem j n₂ ∧ OrdAddIn M n₁ j m := by
  have hdef : IsDefinablePred M (fun b ↦ ∀ s : M, OrdAddIn M n₁ b s →
      HFStructure.mem m s →
        HFStructure.mem m n₁ ∨ ∃ j : M, HFStructure.mem j b ∧ OrdAddIn M n₁ j m) := by
    let e : HFName → M := fun k ↦ if k.idx = 1 then n₁ else m
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.all (.ofNat 3) (.imp (ordAddForm (fv 1) (fv 0) (fv 3))
      (.imp (.mem (fv 2) (fv 3)) (.disj (.mem (fv 2) (fv 1))
        (.ex2 (.ofNat 4) (fv 0) (ordAddForm (fv 1) (fv 4) (fv 2)))))),
      .ofNat 0, e, fun _ ↦ by simp [e, fv]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun b hb ih s hs hms ↦ ?_)
    hadd.isOrdIn_right sum hadd hm
  rcases hb.eq_zero_or_exists_succIn with rfl | ⟨k, hk, rfl⟩
  · exact Or.inl ((hs.unique (ordAddIn_zero hadd.isOrdIn_left)) ▸ hms)
  · obtain ⟨sk, hsk⟩ := exists_ordAddIn hadd.isOrdIn_left hk
    obtain rfl : s = succIn sk := hs.unique hsk.succ_right
    rcases mem_succIn_iff.1 hms with hmsk | rfl
    · exact (ih k (mem_succIn_iff.2 (Or.inr rfl)) sk hsk hmsk).imp id
        fun ⟨j, hj, hjd⟩ ↦ ⟨j, mem_succIn_iff.2 (Or.inl hj), hjd⟩
    · exact Or.inr ⟨k, mem_succIn_iff.2 (Or.inr rfl), hsk⟩

private lemma exists_seq_concat {M : Type*} [HFStructure M] [IsHFModel M]
    {seq₁ n₁ seq₂ n₂ : M} (hs₁ : IsSeqIn M seq₁ n₁) (hs₂ : IsSeqIn M seq₂ n₂) :
    ∃ seq sum : M, OrdAddIn M n₁ n₂ sum ∧ IsSeqIn M seq sum ∧
      (∀ m : M, HFStructure.mem m n₁ → ∀ v : M,
        (HFStructure.mem (pairIn m v) seq ↔ HFStructure.mem (pairIn m v) seq₁)) ∧
      (∀ j : M, HFStructure.mem j n₂ → ∀ m v : M, OrdAddIn M n₁ j m →
        (HFStructure.mem (pairIn m v) seq ↔ HFStructure.mem (pairIn j v) seq₂)) := by
  have hs₁d := (isSeqIn_def M seq₁ n₁).1 hs₁
  have hs₂d := (isSeqIn_def M seq₂ n₂).1 hs₂
  have hdef : IsDefinablePred M (fun b ↦ subsetIn M b n₂ →
      ∃ seq sum : M, OrdAddIn M n₁ b sum ∧ IsSeqIn M seq sum ∧
        (∀ m : M, HFStructure.mem m n₁ → ∀ v : M,
          (HFStructure.mem (pairIn m v) seq ↔ HFStructure.mem (pairIn m v) seq₁)) ∧
        (∀ j : M, HFStructure.mem j b → ∀ m v : M, OrdAddIn M n₁ j m →
          (HFStructure.mem (pairIn m v) seq ↔ HFStructure.mem (pairIn j v) seq₂))) := by
    let e : HFName → M := fun k ↦ match k.idx with | 1 => n₁ | 2 => n₂ | 3 => seq₁ | _ => seq₂
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.subset (fv 0) (fv 2))
      (.ex (.ofNat 5) (.ex (.ofNat 6)
      (.conj (ordAddForm (fv 1) (fv 0) (fv 6)) (.conj (isSeqForm (fv 5) (fv 6))
        (.conj (.all2 (.ofNat 7) (fv 1) (.all (.ofNat 8)
            (.iff (.mem ((fv 7).pair (fv 8)) (fv 5)) (.mem ((fv 7).pair (fv 8)) (fv 3)))))
          (.all2 (.ofNat 7) (fv 0) (.all2 (.ofNat 9) (fv 6) (.all (.ofNat 8)
            (.imp (ordAddForm (fv 1) (fv 7) (fv 9))
              (.iff (.mem ((fv 9).pair (fv 8)) (fv 5))
                (.mem ((fv 7).pair (fv 8)) (fv 4)))))))))))),
      .ofNat 0, e, fun b ↦ by
        simp only [HFFormula.evalIn_imp, HFFormula.evalIn_subset, ← subsetIn_def,
          HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_ordAddForm, evalIn_isSeqForm,
          HFFormula.evalIn_all2, HFFormula.evalIn_all, HFFormula.evalIn_iff,
          HFFormula.evalIn_mem, HFTerm.evalIn_pair, HFTerm.evalIn_var, fv,
          Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte, e,
          HFName.idx_ofNat]
        exact imp_congr_right fun _ ↦ exists_congr fun seq ↦ exists_congr fun sum ↦
          and_congr_right fun hsum ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
            forall_congr' fun j ↦ imp_congr_right fun hj ↦
              ⟨fun h m _ v hadd ↦ h m v hadd,
               fun h m v hadd ↦ h m (hsum.lt_right hadd hj) v hadd⟩⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun b hb ih hb_sub ↦ ?_)
    hs₂d.1 (subsetIn_refl n₂)
  rcases hb.eq_zero_or_exists_succIn with rfl | ⟨k, hk, rfl⟩
  · exact ⟨seq₁, n₁, ordAddIn_zero hs₁d.1, hs₁, fun _ _ _ ↦ Iff.rfl,
      fun j hj _ _ _ ↦ False.elim (not_mem_zero j hj)⟩
  · have hk_sub : subsetIn M k n₂ :=
      subsetIn_trans (eats_subsetIn_iff.1 (by simpa [succIn_def] using hb_sub)).1
        (subsetIn_refl n₂)
    have hk_n₂ : HFStructure.mem k n₂ :=
      ((subsetIn_def M _ _).1 hb_sub) k (mem_succIn_iff.2 (Or.inr rfl))
    obtain ⟨seq_k, sum_k, hsum_k, hs_k, hleft_k, hright_k⟩ :=
      ih k (mem_succIn_iff.2 (Or.inr rfl)) hk_sub
    obtain ⟨vk, hvk⟩ := hs₂d.2.2.1 k hk_n₂
    refine ⟨HFStructure.eats seq_k (pairIn sum_k vk), succIn sum_k, hsum_k.succ_right,
      hs_k.snoc vk, fun m hm v ↦ ?_, fun j hj m v hadd ↦ ?_⟩
    · have hne : m ≠ sum_k := fun heq ↦ by
        have hle : subsetIn M n₁ sum_k := by
          rcases hk.eq_zero_or_exists_succIn with rfl | ⟨j0, hj0, rfl⟩
          · rw [hsum_k.unique (ordAddIn_zero hs₁d.1)]; exact subsetIn_refl n₁
          · have hz0 : HFStructure.mem HFStructure.zero (succIn j0) :=
              ((isOrdIn_zero.subsetIn_iff_mem_or_eq hj0.succIn).1 (zero_subsetIn _)).resolve_right
                (succIn_ne_zero j0).symm
            exact (isTransIn_def M _).1 ((isOrdIn_def M _).1 hsum_k.isOrdIn_sum).1 _
              (hsum_k.lt_right (ordAddIn_zero hs₁d.1) hz0)
        exact not_mem_self sum_k ((subsetIn_def M _ _).1 hle sum_k (heq ▸ hm))
      rw [mem_eats_iff, pairIn_inj, hleft_k m hm v]
      exact ⟨fun h ↦ h.resolve_right fun h' ↦ hne h'.1, Or.inl⟩
    · rcases mem_succIn_iff.1 hj with hjk | rfl
      · have hlt : HFStructure.mem m sum_k := hsum_k.lt_right hadd hjk
        have hne : m ≠ sum_k := fun heq ↦ not_mem_self m (heq ▸ hlt)
        rw [mem_eats_iff, pairIn_inj, hright_k j hjk m v hadd]
        exact ⟨fun h ↦ h.resolve_right fun h' ↦ hne h'.1, Or.inl⟩
      · obtain rfl : m = sum_k := hadd.unique hsum_k
        rw [mem_eats_iff, pairIn_inj]
        exact ⟨fun h ↦ h.elim (fun hseq ↦ False.elim (hs_k.not_mem_pairIn_self hseq))
            (fun ⟨_, rfl⟩ ↦ hvk),
          fun h ↦ Or.inr ⟨rfl, hs₂.unique_val h hvk⟩⟩

end InternalHelpers

/-! ### Part 1: Coded Formula Substitution (`SubstFormIn`, `substFormForm`) -/

/-- Semantic coded formula-substitution relation `SubstFormIn M v x p p'`: replacing free
variable code `v` by `x` inside coded formula `p` yields `p'`. -/
def SubstFormIn (M : Type*) [HFStructure M] (v x p p' : M) : Prop :=
  ∃ n s : M, IsSeqIn M s (succIn n) ∧ HFStructure.mem (pairIn n (pairIn p p')) s ∧
    ∀ m : M, HFStructure.mem m (succIn n) →
      ∃ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s ∧
        ((∃ t₁ t₂ t₁' t₂' : M, SubstTermIn M v x t₁ t₁' ∧ SubstTermIn M v x t₂ t₂' ∧
            u = qMemIn t₁ t₂ ∧ u' = qMemIn t₁' t₂') ∨
         (∃ t₁ t₂ t₁' t₂' : M, SubstTermIn M v x t₁ t₁' ∧ SubstTermIn M v x t₂ t₂' ∧
            u = qEqIn t₁ t₂ ∧ u' = qEqIn t₁' t₂') ∨
         (∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
            HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
            HFStructure.mem (pairIn m₂ (pairIn u₂ u₂')) s ∧
            u = qDisjIn u₁ u₂ ∧ u' = qDisjIn u₁' u₂') ∨
         (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m ∧
            HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
            u = qNegIn u₁ ∧ u' = qNegIn u₁') ∨
         (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m ∧
            HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
            u = qExIn u₁ ∧ u' = qExIn u₁'))

/-- Equational characterization of `SubstFormIn`. -/
theorem substFormIn_def (M : Type*) [HFStructure M] (v x p p' : M) :
    SubstFormIn M v x p p' ↔
      ∃ n s : M, IsSeqIn M s (succIn n) ∧ HFStructure.mem (pairIn n (pairIn p p')) s ∧
        ∀ m : M, HFStructure.mem m (succIn n) →
          ∃ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s ∧
            ((∃ t₁ t₂ t₁' t₂' : M, SubstTermIn M v x t₁ t₁' ∧ SubstTermIn M v x t₂ t₂' ∧
                u = qMemIn t₁ t₂ ∧ u' = qMemIn t₁' t₂') ∨
             (∃ t₁ t₂ t₁' t₂' : M, SubstTermIn M v x t₁ t₁' ∧ SubstTermIn M v x t₂ t₂' ∧
                u = qEqIn t₁ t₂ ∧ u' = qEqIn t₁' t₂') ∨
             (∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
                HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
                HFStructure.mem (pairIn m₂ (pairIn u₂ u₂')) s ∧
                u = qDisjIn u₁ u₂ ∧ u' = qDisjIn u₁' u₂') ∨
             (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m ∧
                HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
                u = qNegIn u₁ ∧ u' = qNegIn u₁') ∨
             (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m ∧
                HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
                u = qExIn u₁ ∧ u' = qExIn u₁')) := Iff.rfl

/-- First-order $\Sigma$-formula expressing `SubstFormIn` on `(tv, tx, tp, tp')`. -/
def substFormForm (tv tx tp tp' : HFTerm) : HFFormula :=
  let av := tv.supp ∪ tx.supp ∪ tp.supp ∪ tp'.supp
  let vn := HFName.freshN av 1; let vs := HFName.freshN av 2
  let vm := HFName.freshN av 3; let vu := HFName.freshN av 4
  let vu' := HFName.freshN av 5; let vt₁ := HFName.freshN av 6
  let vt₂ := HFName.freshN av 7; let vt₁' := HFName.freshN av 8
  let vt₂' := HFName.freshN av 9; let vm₁ := HFName.freshN av 10
  let vm₂ := HFName.freshN av 11; let vu₁ := HFName.freshN av 12
  let vu₂ := HFName.freshN av 13; let vu₁' := HFName.freshN av 14
  let vu₂' := HFName.freshN av 15
  .ex vn (.ex vs
    (.conj (isSeqForm (.var vs) (HFTerm.var vn).succ)
      (.conj (.mem ((HFTerm.var vn).pair (tp.pair tp')) (.var vs))
        (.all2 vm (HFTerm.var vn).succ (.ex vu (.ex vu'
          (.conj (.mem ((HFTerm.var vm).pair ((HFTerm.var vu).pair (.var vu'))) (.var vs))
            (.disj (.ex vt₁ (.ex vt₂ (.ex vt₁' (.ex vt₂'
                (.conj (substTermForm tv tx (.var vt₁) (.var vt₁'))
                  (.conj (substTermForm tv tx (.var vt₂) (.var vt₂'))
                    (.conj (.eq (.var vu) (qMem (.var vt₁) (.var vt₂)))
                      (.eq (.var vu') (qMem (.var vt₁') (.var vt₂'))))))))))
              (.disj (.ex vt₁ (.ex vt₂ (.ex vt₁' (.ex vt₂'
                  (.conj (substTermForm tv tx (.var vt₁) (.var vt₁'))
                    (.conj (substTermForm tv tx (.var vt₂) (.var vt₂'))
                      (.conj (.eq (.var vu) (qEq (.var vt₁) (.var vt₂)))
                        (.eq (.var vu') (qEq (.var vt₁') (.var vt₂'))))))))))
                (.disj (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm)
                    (.ex vu₁ (.ex vu₂ (.ex vu₁' (.ex vu₂'
                      (.conj (.mem ((HFTerm.var vm₁).pair
                          ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                        (.conj (.mem ((HFTerm.var vm₂).pair
                            ((HFTerm.var vu₂).pair (.var vu₂'))) (.var vs))
                          (.conj (.eq (.var vu) (qDisj (.var vu₁) (.var vu₂)))
                            (.eq (.var vu') (qDisj (.var vu₁') (.var vu₂'))))))))))))
                  (.disj (.ex2 vm₁ (.var vm) (.ex vu₁ (.ex vu₁'
                      (.conj (.mem ((HFTerm.var vm₁).pair
                          ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                        (.conj (.eq (.var vu) (qNeg (.var vu₁)))
                          (.eq (.var vu') (qNeg (.var vu₁'))))))))
                    (.ex2 vm₁ (.var vm) (.ex vu₁ (.ex vu₁'
                      (.conj (.mem ((HFTerm.var vm₁).pair
                          ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                        (.conj (.eq (.var vu) (qEx (.var vu₁)))
                          (.eq (.var vu') (qEx (.var vu₁')))))))))))))))))))

/-- Equational definition of `substFormForm`. -/
theorem substFormForm_def (tv tx tp tp' : HFTerm) :
    substFormForm tv tx tp tp' =
      let av := tv.supp ∪ tx.supp ∪ tp.supp ∪ tp'.supp
      let vn := HFName.freshN av 1; let vs := HFName.freshN av 2
      let vm := HFName.freshN av 3; let vu := HFName.freshN av 4
      let vu' := HFName.freshN av 5; let vt₁ := HFName.freshN av 6
      let vt₂ := HFName.freshN av 7; let vt₁' := HFName.freshN av 8
      let vt₂' := HFName.freshN av 9; let vm₁ := HFName.freshN av 10
      let vm₂ := HFName.freshN av 11; let vu₁ := HFName.freshN av 12
      let vu₂ := HFName.freshN av 13; let vu₁' := HFName.freshN av 14
      let vu₂' := HFName.freshN av 15
      .ex vn (.ex vs
        (.conj (isSeqForm (.var vs) (HFTerm.var vn).succ)
          (.conj (.mem ((HFTerm.var vn).pair (tp.pair tp')) (.var vs))
            (.all2 vm (HFTerm.var vn).succ (.ex vu (.ex vu'
              (.conj (.mem ((HFTerm.var vm).pair ((HFTerm.var vu).pair (.var vu'))) (.var vs))
                (.disj (.ex vt₁ (.ex vt₂ (.ex vt₁' (.ex vt₂'
                    (.conj (substTermForm tv tx (.var vt₁) (.var vt₁'))
                      (.conj (substTermForm tv tx (.var vt₂) (.var vt₂'))
                        (.conj (.eq (.var vu) (qMem (.var vt₁) (.var vt₂)))
                          (.eq (.var vu') (qMem (.var vt₁') (.var vt₂'))))))))))
                  (.disj (.ex vt₁ (.ex vt₂ (.ex vt₁' (.ex vt₂'
                      (.conj (substTermForm tv tx (.var vt₁) (.var vt₁'))
                        (.conj (substTermForm tv tx (.var vt₂) (.var vt₂'))
                          (.conj (.eq (.var vu) (qEq (.var vt₁) (.var vt₂)))
                            (.eq (.var vu') (qEq (.var vt₁') (.var vt₂'))))))))))
                    (.disj (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm)
                        (.ex vu₁ (.ex vu₂ (.ex vu₁' (.ex vu₂'
                          (.conj (.mem ((HFTerm.var vm₁).pair
                              ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                            (.conj (.mem ((HFTerm.var vm₂).pair
                                ((HFTerm.var vu₂).pair (.var vu₂'))) (.var vs))
                              (.conj (.eq (.var vu) (qDisj (.var vu₁) (.var vu₂)))
                                (.eq (.var vu') (qDisj (.var vu₁') (.var vu₂'))))))))))))
                      (.disj (.ex2 vm₁ (.var vm) (.ex vu₁ (.ex vu₁'
                          (.conj (.mem ((HFTerm.var vm₁).pair
                              ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                            (.conj (.eq (.var vu) (qNeg (.var vu₁)))
                              (.eq (.var vu') (qNeg (.var vu₁'))))))))
                        (.ex2 vm₁ (.var vm) (.ex vu₁ (.ex vu₁'
                          (.conj (.mem ((HFTerm.var vm₁).pair
                              ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                            (.conj (.eq (.var vu) (qEx (.var vu₁)))
                              (.eq (.var vu') (qEx (.var vu₁'))))))))))))))))))) :=
  by rfl

private def substFormDB (dtv dtx dtp dtp' : DBTerm) : DBFormula :=
  .ex (.ex (dbConj (dbSeq (.bvar 0) (dbSucc (.bvar 1)))
    (dbConj (.mem (dbPair (.bvar 1) (dbPair (shiftBVar 2 dtp) (shiftBVar 2 dtp'))) (.bvar 0))
      (dbAll2 (dbSucc (.bvar 2)) (.ex (.ex (dbConj
        (.mem (dbPair (.bvar 2) (dbPair (.bvar 1) (.bvar 0))) (.bvar 3))
        (.disj (.ex (.ex (.ex (.ex
            (dbConj (substTermDB (shiftBVar 9 dtv) (shiftBVar 9 dtx) (.bvar 3) (.bvar 1))
              (dbConj (substTermDB (shiftBVar 9 dtv) (shiftBVar 9 dtx) (.bvar 2) (.bvar 0))
                (dbConj (.eq (.bvar 5) (dbQMem (.bvar 3) (.bvar 2)))
                  (.eq (.bvar 4) (dbQMem (.bvar 1) (.bvar 0))))))))))
          (.disj (.ex (.ex (.ex (.ex
              (dbConj (substTermDB (shiftBVar 9 dtv) (shiftBVar 9 dtx) (.bvar 3) (.bvar 1))
                (dbConj (substTermDB (shiftBVar 9 dtv) (shiftBVar 9 dtx) (.bvar 2) (.bvar 0))
                  (dbConj (.eq (.bvar 5) (dbQEq (.bvar 3) (.bvar 2)))
                    (.eq (.bvar 4) (dbQEq (.bvar 1) (.bvar 0))))))))))
            (.disj (dbEx2 (.bvar 3) (dbEx2 (.bvar 4) (.ex (.ex (.ex (.ex
                (dbConj (.mem (dbPair (.bvar 5) (dbPair (.bvar 3) (.bvar 1))) (.bvar 9))
                  (dbConj (.mem (dbPair (.bvar 4) (dbPair (.bvar 2) (.bvar 0))) (.bvar 9))
                    (dbConj (.eq (.bvar 7) (dbQDisj (.bvar 3) (.bvar 2)))
                      (.eq (.bvar 6) (dbQDisj (.bvar 1) (.bvar 0))))))))))))
              (.disj (dbEx2 (.bvar 3) (.ex (.ex
                  (dbConj (.mem (dbPair (.bvar 2) (dbPair (.bvar 1) (.bvar 0))) (.bvar 6))
                    (dbConj (.eq (.bvar 4) (dbQNeg (.bvar 1)))
                      (.eq (.bvar 3) (dbQNeg (.bvar 0))))))))
                (dbEx2 (.bvar 3) (.ex (.ex
                  (dbConj (.mem (dbPair (.bvar 2) (dbPair (.bvar 1) (.bvar 0))) (.bvar 6))
                    (dbConj (.eq (.bvar 4) (dbQEx (.bvar 1)))
                      (.eq (.bvar 3) (dbQEx (.bvar 0)))))))))))))))))))

private lemma fvars_substFormDB (dtv dtx dtp dtp' : DBTerm) :
    (substFormDB dtv dtx dtp dtp').fvars = dtv.fvars ∪ dtx.fvars ∪ dtp.fvars ∪ dtp'.fvars := by
  ext a; simp [substFormDB]; tauto

private lemma substFVar_substFormDB (dtv dtx dtp dtp' : DBTerm) (i : HFName) (x : HFTerm) :
    (substFormDB dtv dtx dtp dtp').substFVar i x =
      substFormDB (dtv.substFVar i x) (dtx.substFVar i x)
        (dtp.substFVar i x) (dtp'.substFVar i x) := by
  simp [substFormDB]

private lemma toDB_substFormForm (tv tx tp tp' : HFTerm) :
    (substFormForm tv tx tp tp').toDB =
      substFormDB (.ofHFTerm tv) (.ofHFTerm tx) (.ofHFTerm tp) (.ofHFTerm tp') := by
  rw [substFormForm_def]
  simp [substFormDB, dbTerm_abst_freshN4_1, dbTerm_abst_freshN4_2, dbTerm_abst_freshN4_3,
    dbTerm_abst_freshN4_4, toDB_substTermForm, toDB_isSeqForm,
    HFFormula.conj_def, HFFormula.all2_def, HFFormula.ex2_def, HFFormula.all_def,
    HFFormula.imp_def, HFTerm.pair_def, HFTerm.upair_def, HFTerm.singleton_def, HFTerm.succ_def,
    HFTerm.tuple3_def, qMem_def, qEq_def, qDisj_def, qNeg_def, qEx_def, dbOfNat]

@[simp, grind =] theorem supp_substFormForm (tv tx tp tp' : HFTerm) :
    (substFormForm tv tx tp tp').supp = tv.supp ∪ tx.supp ∪ tp.supp ∪ tp'.supp := by
  rw [HFFormula.supp_def, toDB_substFormForm, fvars_substFormDB]; simp

@[simp, grind =] theorem subst_substFormForm (tv tx tp tp' : HFTerm) (i : HFName) (x : HFTerm) :
    (substFormForm tv tx tp tp').subst i x =
      substFormForm (tv.subst i x) (tx.subst i x) (tp.subst i x) (tp'.subst i x) := by
  ext; rw [HFFormula.toDB_subst, toDB_substFormForm, toDB_substFormForm, substFVar_substFormDB]
  simp

section SubstFormTheory

variable {M : Type*} [HFStructure M] [IsHFModel M]

@[simp, grind =] theorem evalIn_substFormForm (e : HFName → M) (tv tx tp tp' : HFTerm) :
    (substFormForm tv tx tp tp').evalIn M e ↔
      SubstFormIn M (tv.evalIn M e) (tx.evalIn M e) (tp.evalIn M e) (tp'.evalIn M e) := by
  have htv : tv.supp ⊆ tv.supp ∪ tx.supp ∪ tp.supp ∪ tp'.supp :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have htx : tx.supp ⊆ tv.supp ∪ tx.supp ∪ tp.supp ∪ tp'.supp :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have htp : tp.supp ⊆ tv.supp ∪ tx.supp ∪ tp.supp ∪ tp'.supp :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have htp' : tp'.supp ⊆ tv.supp ∪ tx.supp ∪ tp.supp ∪ tp'.supp := Finset.subset_union_right
  rw [substFormForm_def, substFormIn_def]
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isSeqForm, HFFormula.evalIn_mem,
    HFTerm.evalIn_pair, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var,
    Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte,
    evalIn_update_freshN _ htp, evalIn_update_freshN _ htp']
  refine exists_congr fun n ↦ exists_congr fun s ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp)]
  simp only [HFFormula.evalIn_ex, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var,
    Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦
    exists_congr fun u ↦ exists_congr fun u' ↦ ?_
  simp only [HFFormula.evalIn_conj, HFFormula.evalIn_disj, HFFormula.evalIn_mem,
    HFFormula.evalIn_eq, HFFormula.evalIn_ex, evalIn_substTermForm, evalIn_qMem, evalIn_qEq,
    HFTerm.evalIn_pair, HFTerm.evalIn_var, Function.update_apply, HFName.freshN_inj,
    Nat.reduceEqDiff, ↓reduceIte, evalIn_update_freshN _ htv, evalIn_update_freshN _ htx]
  refine and_congr_right fun _ ↦ or_congr_right (or_congr_right ?_)
  refine or_congr ?_ (or_congr ?_ ?_)
  · simp only [HFFormula.evalIn_ex2, HFFormula.evalIn_ex, HFFormula.evalIn_conj,
      HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair, evalIn_qDisj,
      HFTerm.evalIn_var, Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨fun ⟨m₁, hm₁, m₂, hm₂, u₁, u₂, u₁', u₂', h⟩ ↦
        ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁, hm₂, h⟩,
      fun ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁, hm₂, h⟩ ↦
        ⟨m₁, hm₁, m₂, hm₂, u₁, u₂, u₁', u₂', h⟩⟩
  · simp only [HFFormula.evalIn_ex2, HFFormula.evalIn_ex, HFFormula.evalIn_conj,
      HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair, evalIn_qNeg,
      HFTerm.evalIn_var, Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨fun ⟨m₁, hm₁, u₁, u₁', h⟩ ↦ ⟨m₁, u₁, u₁', hm₁, h⟩,
      fun ⟨m₁, u₁, u₁', hm₁, h⟩ ↦ ⟨m₁, hm₁, u₁, u₁', h⟩⟩
  · simp only [HFFormula.evalIn_ex2, HFFormula.evalIn_ex, HFFormula.evalIn_conj,
      HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair, evalIn_qEx,
      HFTerm.evalIn_var, Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨fun ⟨m₁, hm₁, u₁, u₁', h⟩ ↦ ⟨m₁, u₁, u₁', hm₁, h⟩,
      fun ⟨m₁, u₁, u₁', hm₁, h⟩ ↦ ⟨m₁, hm₁, u₁, u₁', h⟩⟩

/-! ### Part 2: Single-Valuedness (`SubstFormIn.unique`, `substFormForm_unique_hfthm`) -/

/-- Single-valuedness of `SubstFormIn` in any `IsHFModel M`. -/
theorem SubstFormIn.unique {v x p p₁' p₂' : M}
    (h₁ : SubstFormIn M v x p p₁') (h₂ : SubstFormIn M v x p p₂') : p₁' = p₂' := by
  obtain ⟨n₁, s₁, hs₁, hmem₁, hstep₁⟩ := h₁
  obtain ⟨n₂, s₂, hs₂, hmem₂, hstep₂⟩ := h₂
  have hdef : IsDefinablePred M (fun m₁ ↦ HFStructure.mem m₁ (succIn n₁) →
      ∀ u u₁' : M, HFStructure.mem (pairIn m₁ (pairIn u u₁')) s₁ →
        ∀ m₂ : M, HFStructure.mem m₂ (succIn n₂) →
          ∀ u₂' : M, HFStructure.mem (pairIn m₂ (pairIn u u₂')) s₂ → u₁' = u₂') := by
    let e : HFName → M := fun a ↦
      match a.idx with | 1 => succIn n₁ | 2 => s₁ | 3 => succIn n₂ | _ => s₂
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.mem (fv 0) (fv 1))
      (.all (.ofNat 5) (.all (.ofNat 6)
      (.imp (.mem ((fv 0).pair ((fv 5).pair (fv 6))) (fv 2))
        (.all (.ofNat 7) (.imp (.mem (fv 7) (fv 3)) (.all (.ofNat 8)
          (.imp (.mem ((fv 7).pair ((fv 5).pair (fv 8))) (fv 4))
            (.eq (fv 6) (fv 8))))))))), .ofNat 0, e, fun z ↦ by
      simp [HFFormula.evalIn_imp, HFFormula.evalIn_mem, HFFormula.evalIn_all, HFFormula.evalIn_eq,
        HFTerm.evalIn_pair, HFTerm.evalIn_var, fv, e]⟩
  have hs₁d := (isSeqIn_def M s₁ (succIn n₁)).1 hs₁
  have hs₂d := (isSeqIn_def M s₂ (succIn n₂)).1 hs₂
  have hs₁_sub : ∀ {a b : M}, HFStructure.mem a (succIn n₁) →
      HFStructure.mem b a → HFStructure.mem b (succIn n₁) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 _ ha) _ hb
  have hs₂_sub : ∀ {a b : M}, HFStructure.mem a (succIn n₂) →
      HFStructure.mem b a → HFStructure.mem b (succIn n₂) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 _ ha) _ hb
  have hagree : ∀ m₁ : M, IsOrdIn M m₁ → HFStructure.mem m₁ (succIn n₁) →
      ∀ u u₁' : M, HFStructure.mem (pairIn m₁ (pairIn u u₁')) s₁ →
        ∀ m₂ : M, HFStructure.mem m₂ (succIn n₂) →
          ∀ u₂' : M, HFStructure.mem (pairIn m₂ (pairIn u u₂')) s₂ → u₁' = u₂' :=
    fun m₁ hm₁ ↦ IsOrdIn.strong_induction_of_definable hdef
      (fun m₁ _ ih hm₁_mem u u₁' hp₁ m₂ hm₂_mem u₂' hp₂ ↦ by
        obtain ⟨ua, ua', hpa, hca⟩ := hstep₁ m₁ hm₁_mem
        obtain ⟨ub, ub', hpb, hcb⟩ := hstep₂ m₂ hm₂_mem
        obtain ⟨rfl, rfl⟩ := pairIn_inj.1 (hs₁.unique_val hp₁ hpa)
        obtain ⟨rfl, rfl⟩ := pairIn_inj.1 (hs₂.unique_val hp₂ hpb)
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
            have e₁ := ih p₁ hp₁m (hs₁_sub hm₁_mem hp₁m) a₁ a₁' hsp₁ q₁
              (hs₂_sub hm₂_mem hq₁m) b₁' hsq₁
            have e₂ := ih p₂ hp₂m (hs₁_sub hm₁_mem hp₂m) a₂ a₂' hsp₂ q₂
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
            have e₁ := ih p₁ hp₁m (hs₁_sub hm₁_mem hp₁m) a₁ a₁' hsp₁ q₁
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
            have e₁ := ih p₁ hp₁m (hs₁_sub hm₁_mem hp₁m) a₁ a₁' hsp₁ q₁
              (hs₂_sub hm₂_mem hq₁m) b₁' hsq₁
            rw [e₁]) hm₁
  exact hagree n₁ (hs₁d.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))) (mem_succIn_iff.2 (Or.inr rfl))
    p p₁' hmem₁ n₂ (mem_succIn_iff.2 (Or.inr rfl)) p₂' hmem₂

/-- Uniqueness of `substFormForm` derivable in `HFThm`. -/
theorem substFormForm_unique_hfthm (extraAxiom : HFFormula) (tv tx tp tp₁' tp₂' : HFTerm) :
    HFThm extraAxiom {substFormForm tv tx tp tp₁', substFormForm tv tx tp tp₂'}
      (.eq tp₁' tp₂') := by
  have h : HFThm extraAxiom ∅
      ((substFormForm tv tx tp tp₂').imp
        ((substFormForm tv tx tp tp₁').imp (.eq tp₁' tp₂'))) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, evalIn_substFormForm, HFFormula.evalIn_eq]
    exact fun h₂ h₁ ↦ h₁.unique h₂
  exact HFThm.undeduction ((HFThm.undeduction h).mono fun _ hx ↦ by simpa using hx)

/-! ### Part 3: Constructor and Structural Rules for `SubstTermIn` and `SubstFormIn` -/

/-- `SubstTermIn` sends `0` to `0`. -/
theorem SubstTermIn.zero (v x : M) : SubstTermIn M v x HFStructure.zero HFStructure.zero := by
  rw [substTermIn_def]
  refine ⟨HFStructure.zero, singletonIn
      (pairIn HFStructure.zero (pairIn HFStructure.zero HFStructure.zero)),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl, fun m hm ↦ ?_⟩
  obtain rfl : m = HFStructure.zero :=
    (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id
  exact ⟨HFStructure.zero, HFStructure.zero, mem_singletonIn_iff.2 rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- `SubstTermIn` replaces matching variable code `v` by `x`. -/
theorem SubstTermIn.var_eq {v : M} (hv : IsVarCodeIn M v) (x : M) : SubstTermIn M v x v x := by
  rw [substTermIn_def]
  refine ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero (pairIn v x)),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl, fun m hm ↦ ?_⟩
  obtain rfl : m = HFStructure.zero :=
    (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id
  exact ⟨v, x, mem_singletonIn_iff.2 rfl, Or.inr (Or.inl ⟨hv, rfl, rfl⟩)⟩

/-- `SubstTermIn` fixes any variable code `u ≠ v`. -/
theorem SubstTermIn.var_ne {v u : M} (hu : IsVarCodeIn M u) (hne : u ≠ v) (x : M) :
    SubstTermIn M v x u u := by
  rw [substTermIn_def]
  refine ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero (pairIn u u)),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl, fun m hm ↦ ?_⟩
  obtain rfl : m = HFStructure.zero :=
    (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id
  exact ⟨u, u, mem_singletonIn_iff.2 rfl, Or.inr (Or.inr (Or.inl ⟨hu, hne, rfl⟩))⟩

/-- `SubstTermIn` fixes any coded bound variable `qBVarIn j` (`IsOrdIn M j`). -/
theorem SubstTermIn.qBVar (v x : M) {j : M} (hj : IsOrdIn M j) :
    SubstTermIn M v x (qBVarIn j) (qBVarIn j) := by
  rw [substTermIn_def]
  refine ⟨HFStructure.zero,
    singletonIn (pairIn HFStructure.zero (pairIn (qBVarIn j) (qBVarIn j))),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl, fun m hm ↦ ?_⟩
  obtain rfl : m = HFStructure.zero :=
    (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id
  exact ⟨qBVarIn j, qBVarIn j, mem_singletonIn_iff.2 rfl,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩)))⟩

/-- `SubstTermIn` is congruent under `qEatsIn`. -/
theorem SubstTermIn.qEats {v x t₁ t₁' t₂ t₂' : M}
    (h₁ : SubstTermIn M v x t₁ t₁') (h₂ : SubstTermIn M v x t₂ t₂') :
    SubstTermIn M v x (qEatsIn t₁ t₂) (qEatsIn t₁' t₂') := by
  rw [substTermIn_def] at h₁ h₂ ⊢
  obtain ⟨n₁, s₁, hs₁, hmem₁, hstep₁⟩ := h₁
  obtain ⟨n₂, s₂, hs₂, hmem₂, hstep₂⟩ := h₂
  obtain ⟨s₁₂, sum, hadd, hs₁₂, hleft, hright⟩ := exists_seq_concat hs₁ hs₂
  have hs₁d := (isSeqIn_def M s₁ (succIn n₁)).1 hs₁
  have hs₂d := (isSeqIn_def M s₂ (succIn n₂)).1 hs₂
  have hn₂_ord : IsOrdIn M n₂ := hs₂d.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))
  obtain ⟨m₂, hm₂_add⟩ := exists_ordAddIn hs₁d.1 hn₂_ord
  have hm₂_mem : HFStructure.mem m₂ sum := hadd.lt_right hm₂_add (mem_succIn_iff.2 (Or.inr rfl))
  have hm₁_mem : HFStructure.mem n₁ (succIn n₁) := mem_succIn_iff.2 (Or.inr rfl)
  refine ⟨sum, HFStructure.eats s₁₂ (pairIn sum (pairIn (qEatsIn t₁ t₂) (qEatsIn t₁' t₂'))),
    hs₁₂.snoc _, mem_eats_self _ _, fun m hm ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmsum | hmsum_eq
  · rcases seq_of_ordAddIn_cases hadd hmsum with hm₁ | ⟨j, hj, hjm⟩
    · obtain ⟨u, u', hpu, hcase⟩ := hstep₁ m hm₁
      refine ⟨u, u', mem_eats_of_mem _ ((hleft m hm₁ (pairIn u u')).2 hpu), ?_⟩
      rcases hcase with h0 | hv1 | hv2 | hb |
        ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂, hsp₁, hsp₂, rfl, rfl⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hv1)
      · exact Or.inr (Or.inr (Or.inl hv2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
      · have hp₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) p₁ hp₁
        have hp₂s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) p₂ hp₂
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂,
          mem_eats_of_mem _ ((hleft p₁ hp₁s _).2 hsp₁),
          mem_eats_of_mem _ ((hleft p₂ hp₂s _).2 hsp₂), rfl, rfl⟩)))
    · obtain ⟨u, u', hpu, hcase⟩ := hstep₂ j hj
      refine ⟨u, u', mem_eats_of_mem _ ((hright j hj m (pairIn u u') hjm).2 hpu), ?_⟩
      rcases hcase with h0 | hv1 | hv2 | hb |
        ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂, hsp₁, hsp₂, rfl, rfl⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hv1)
      · exact Or.inr (Or.inr (Or.inl hv2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
      · have hp₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) p₁ hp₁
        have hp₂s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) p₂ hp₂
        obtain ⟨q₁, hq₁_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hp₁s)
        obtain ⟨q₂, hq₂_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hp₂s)
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q₁, q₂, a₁, a₂, a₁', a₂',
          hjm.lt_right hq₁_add hp₁, hjm.lt_right hq₂_add hp₂,
          mem_eats_of_mem _ ((hright p₁ hp₁s q₁ _ hq₁_add).2 hsp₁),
          mem_eats_of_mem _ ((hright p₂ hp₂s q₂ _ hq₂_add).2 hsp₂), rfl, rfl⟩)))
  · have hm₁_sum : HFStructure.mem n₁ sum := by
      have hz0 : HFStructure.mem HFStructure.zero (succIn n₂) :=
        ((isOrdIn_zero.subsetIn_iff_mem_or_eq hs₂d.1).1 (zero_subsetIn _)).resolve_right
          (succIn_ne_zero n₂).symm
      have hsuc : HFStructure.mem (succIn n₁) sum := hadd.lt_right (ordAddIn_zero hs₁d.1) hz0
      exact (subsetIn_def M _ _).1
        ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hadd.isOrdIn_sum).1 (succIn n₁) hsuc)
        n₁ hm₁_mem
    exact ⟨qEatsIn t₁ t₂, qEatsIn t₁' t₂', hmsum_eq.symm ▸ mem_eats_self _ _,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨n₁, m₂, t₁, t₂, t₁', t₂',
        hmsum_eq.symm ▸ hm₁_sum, hmsum_eq.symm ▸ hm₂_mem,
        mem_eats_of_mem _ ((hleft n₁ hm₁_mem _).2 hmem₁),
        mem_eats_of_mem _ ((hright n₂ (mem_succIn_iff.2 (Or.inr rfl)) m₂ _ hm₂_add).2 hmem₂),
        rfl, rfl⟩)))⟩

/-- `SubstFormIn` constructor for coded atomic membership `qMemIn t₁ t₂`. -/
theorem SubstFormIn.qMem {v x t₁ t₁' t₂ t₂' : M}
    (h₁ : SubstTermIn M v x t₁ t₁') (h₂ : SubstTermIn M v x t₂ t₂') :
    SubstFormIn M v x (qMemIn t₁ t₂) (qMemIn t₁' t₂') := by
  refine ⟨HFStructure.zero, singletonIn
      (pairIn HFStructure.zero (pairIn (qMemIn t₁ t₂) (qMemIn t₁' t₂'))),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl, fun m hm ↦ ?_⟩
  obtain rfl : m = HFStructure.zero :=
    (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id
  exact ⟨qMemIn t₁ t₂, qMemIn t₁' t₂', mem_singletonIn_iff.2 rfl,
    Or.inl ⟨t₁, t₂, t₁', t₂', h₁, h₂, rfl, rfl⟩⟩

/-- `SubstFormIn` constructor for coded atomic equality `qEqIn t₁ t₂`. -/
theorem SubstFormIn.qEq {v x t₁ t₁' t₂ t₂' : M}
    (h₁ : SubstTermIn M v x t₁ t₁') (h₂ : SubstTermIn M v x t₂ t₂') :
    SubstFormIn M v x (qEqIn t₁ t₂) (qEqIn t₁' t₂') := by
  refine ⟨HFStructure.zero, singletonIn
      (pairIn HFStructure.zero (pairIn (qEqIn t₁ t₂) (qEqIn t₁' t₂'))),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl, fun m hm ↦ ?_⟩
  obtain rfl : m = HFStructure.zero :=
    (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id
  exact ⟨qEqIn t₁ t₂, qEqIn t₁' t₂', mem_singletonIn_iff.2 rfl,
    Or.inr (Or.inl ⟨t₁, t₂, t₁', t₂', h₁, h₂, rfl, rfl⟩)⟩

/-- `SubstFormIn` constructor for coded disjunction `qDisjIn u₁ u₂`. -/
theorem SubstFormIn.qDisj {v x u₁ u₁' u₂ u₂' : M}
    (h₁ : SubstFormIn M v x u₁ u₁') (h₂ : SubstFormIn M v x u₂ u₂') :
    SubstFormIn M v x (qDisjIn u₁ u₂) (qDisjIn u₁' u₂') := by
  obtain ⟨n₁, s₁, hs₁, hmem₁, hstep₁⟩ := h₁
  obtain ⟨n₂, s₂, hs₂, hmem₂, hstep₂⟩ := h₂
  obtain ⟨s₁₂, sum, hadd, hs₁₂, hleft, hright⟩ := exists_seq_concat hs₁ hs₂
  have hs₁d := (isSeqIn_def M s₁ (succIn n₁)).1 hs₁
  have hs₂d := (isSeqIn_def M s₂ (succIn n₂)).1 hs₂
  have hn₂_ord : IsOrdIn M n₂ := hs₂d.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))
  obtain ⟨m₂, hm₂_add⟩ := exists_ordAddIn hs₁d.1 hn₂_ord
  have hm₂_mem : HFStructure.mem m₂ sum := hadd.lt_right hm₂_add (mem_succIn_iff.2 (Or.inr rfl))
  have hm₁_mem : HFStructure.mem n₁ (succIn n₁) := mem_succIn_iff.2 (Or.inr rfl)
  refine ⟨sum, HFStructure.eats s₁₂ (pairIn sum (pairIn (qDisjIn u₁ u₂) (qDisjIn u₁' u₂'))),
    hs₁₂.snoc _, mem_eats_self _ _, fun m hm ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmsum | hmsum_eq
  · rcases seq_of_ordAddIn_cases hadd hmsum with hm₁ | ⟨j, hj, hjm⟩
    · obtain ⟨u, u', hpu, hcase⟩ := hstep₁ m hm₁
      refine ⟨u, u', mem_eats_of_mem _ ((hleft m hm₁ (pairIn u u')).2 hpu), ?_⟩
      rcases hcase with hcmem | hceq |
        ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂, hsp₁, hsp₂, rfl, rfl⟩ |
        ⟨p₁, a₁, a₁', hp₁, hsp₁, rfl, rfl⟩ |
        ⟨p₁, a₁, a₁', hp₁, hsp₁, rfl, rfl⟩
      · exact Or.inl hcmem
      · exact Or.inr (Or.inl hceq)
      · have hp₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) p₁ hp₁
        have hp₂s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) p₂ hp₂
        exact Or.inr (Or.inr (Or.inl ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂,
          mem_eats_of_mem _ ((hleft p₁ hp₁s _).2 hsp₁),
          mem_eats_of_mem _ ((hleft p₂ hp₂s _).2 hsp₂), rfl, rfl⟩))
      · have hp₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) p₁ hp₁
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p₁, a₁, a₁', hp₁,
          mem_eats_of_mem _ ((hleft p₁ hp₁s _).2 hsp₁), rfl, rfl⟩)))
      · have hp₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) p₁ hp₁
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p₁, a₁, a₁', hp₁,
          mem_eats_of_mem _ ((hleft p₁ hp₁s _).2 hsp₁), rfl, rfl⟩)))
    · obtain ⟨u, u', hpu, hcase⟩ := hstep₂ j hj
      refine ⟨u, u', mem_eats_of_mem _ ((hright j hj m (pairIn u u') hjm).2 hpu), ?_⟩
      rcases hcase with hcmem | hceq |
        ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂, hsp₁, hsp₂, rfl, rfl⟩ |
        ⟨p₁, a₁, a₁', hp₁, hsp₁, rfl, rfl⟩ |
        ⟨p₁, a₁, a₁', hp₁, hsp₁, rfl, rfl⟩
      · exact Or.inl hcmem
      · exact Or.inr (Or.inl hceq)
      · have hp₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) p₁ hp₁
        have hp₂s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) p₂ hp₂
        obtain ⟨q₁, hq₁_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hp₁s)
        obtain ⟨q₂, hq₂_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hp₂s)
        exact Or.inr (Or.inr (Or.inl ⟨q₁, q₂, a₁, a₂, a₁', a₂',
          hjm.lt_right hq₁_add hp₁, hjm.lt_right hq₂_add hp₂,
          mem_eats_of_mem _ ((hright p₁ hp₁s q₁ _ hq₁_add).2 hsp₁),
          mem_eats_of_mem _ ((hright p₂ hp₂s q₂ _ hq₂_add).2 hsp₂), rfl, rfl⟩))
      · have hp₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) p₁ hp₁
        obtain ⟨q₁, hq₁_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hp₁s)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q₁, a₁, a₁', hjm.lt_right hq₁_add hp₁,
          mem_eats_of_mem _ ((hright p₁ hp₁s q₁ _ hq₁_add).2 hsp₁), rfl, rfl⟩)))
      · have hp₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) p₁ hp₁
        obtain ⟨q₁, hq₁_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hp₁s)
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q₁, a₁, a₁', hjm.lt_right hq₁_add hp₁,
          mem_eats_of_mem _ ((hright p₁ hp₁s q₁ _ hq₁_add).2 hsp₁), rfl, rfl⟩)))
  · have hm₁_sum : HFStructure.mem n₁ sum := by
      have hz0 : HFStructure.mem HFStructure.zero (succIn n₂) :=
        ((isOrdIn_zero.subsetIn_iff_mem_or_eq hs₂d.1).1 (zero_subsetIn _)).resolve_right
          (succIn_ne_zero n₂).symm
      have hsuc : HFStructure.mem (succIn n₁) sum := hadd.lt_right (ordAddIn_zero hs₁d.1) hz0
      exact (subsetIn_def M _ _).1
        ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hadd.isOrdIn_sum).1 (succIn n₁) hsuc)
        n₁ hm₁_mem
    exact ⟨qDisjIn u₁ u₂, qDisjIn u₁' u₂', hmsum_eq.symm ▸ mem_eats_self _ _,
      Or.inr (Or.inr (Or.inl ⟨n₁, m₂, u₁, u₂, u₁', u₂',
        hmsum_eq.symm ▸ hm₁_sum, hmsum_eq.symm ▸ hm₂_mem,
        mem_eats_of_mem _ ((hleft n₁ hm₁_mem _).2 hmem₁),
        mem_eats_of_mem _ ((hright n₂ (mem_succIn_iff.2 (Or.inr rfl)) m₂ _ hm₂_add).2 hmem₂),
        rfl, rfl⟩))⟩

/-- `SubstFormIn` constructor for coded negation `qNegIn u`. -/
theorem SubstFormIn.qNeg {v x u u' : M} (h : SubstFormIn M v x u u') :
    SubstFormIn M v x (qNegIn u) (qNegIn u') := by
  obtain ⟨n, s, hs, hmem, hstep⟩ := h
  refine ⟨succIn n, HFStructure.eats s (pairIn (succIn n) (pairIn (qNegIn u) (qNegIn u'))),
    hs.snoc _, mem_eats_self _ _, fun m hm ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmn | rfl
  · obtain ⟨a, a', hpa, hcase⟩ := hstep m hmn
    refine ⟨a, a', mem_eats_of_mem _ hpa, ?_⟩
    rcases hcase with hm0 | he0 |
      ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂, hsp₁, hsp₂, rfl, rfl⟩ |
      ⟨p₁, a₁, a₁', hp₁, hsp₁, rfl, rfl⟩ |
      ⟨p₁, a₁, a₁', hp₁, hsp₁, rfl, rfl⟩
    · exact Or.inl hm0
    · exact Or.inr (Or.inl he0)
    · exact Or.inr (Or.inr (Or.inl ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂,
        mem_eats_of_mem _ hsp₁, mem_eats_of_mem _ hsp₂, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p₁, a₁, a₁', hp₁,
        mem_eats_of_mem _ hsp₁, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p₁, a₁, a₁', hp₁,
        mem_eats_of_mem _ hsp₁, rfl, rfl⟩)))
  · exact ⟨qNegIn u, qNegIn u', mem_eats_self _ _, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨n, u, u', mem_succIn_iff.2 (Or.inr rfl), mem_eats_of_mem _ hmem, rfl, rfl⟩)))⟩

/-- `SubstFormIn` constructor for coded existential quantification `qExIn u`. -/
theorem SubstFormIn.qEx {v x u u' : M} (h : SubstFormIn M v x u u') :
    SubstFormIn M v x (qExIn u) (qExIn u') := by
  obtain ⟨n, s, hs, hmem, hstep⟩ := h
  refine ⟨succIn n, HFStructure.eats s (pairIn (succIn n) (pairIn (qExIn u) (qExIn u'))),
    hs.snoc _, mem_eats_self _ _, fun m hm ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmn | rfl
  · obtain ⟨a, a', hpa, hcase⟩ := hstep m hmn
    refine ⟨a, a', mem_eats_of_mem _ hpa, ?_⟩
    rcases hcase with hm0 | he0 |
      ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂, hsp₁, hsp₂, rfl, rfl⟩ |
      ⟨p₁, a₁, a₁', hp₁, hsp₁, rfl, rfl⟩ |
      ⟨p₁, a₁, a₁', hp₁, hsp₁, rfl, rfl⟩
    · exact Or.inl hm0
    · exact Or.inr (Or.inl he0)
    · exact Or.inr (Or.inr (Or.inl ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁, hp₂,
        mem_eats_of_mem _ hsp₁, mem_eats_of_mem _ hsp₂, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p₁, a₁, a₁', hp₁,
        mem_eats_of_mem _ hsp₁, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p₁, a₁, a₁', hp₁,
        mem_eats_of_mem _ hsp₁, rfl, rfl⟩)))
  · exact ⟨qExIn u, qExIn u', mem_eats_self _ _, Or.inr (Or.inr (Or.inr (Or.inr
      ⟨n, u, u', mem_succIn_iff.2 (Or.inr rfl), mem_eats_of_mem _ hmem, rfl, rfl⟩)))⟩

/-- `SubstFormIn` fixes coded truth `qTruIn M`. -/
theorem SubstFormIn.qTru (v x : M) : SubstFormIn M v x (qTruIn M) (qTruIn M) :=
  qTruIn_def M ▸ SubstFormIn.qEq (.zero v x) (.zero v x)

/-- `SubstFormIn` fixes coded falsity `qFlsIn M`. -/
theorem SubstFormIn.qFls (v x : M) : SubstFormIn M v x (qFlsIn M) (qFlsIn M) :=
  qFlsIn_def M ▸ (SubstFormIn.qTru v x).qNeg

/-- `SubstFormIn` constructor for coded implication `qImpIn u₁ u₂`. -/
theorem SubstFormIn.qImp {v x u₁ u₁' u₂ u₂' : M}
    (h₁ : SubstFormIn M v x u₁ u₁') (h₂ : SubstFormIn M v x u₂ u₂') :
    SubstFormIn M v x (qImpIn u₁ u₂) (qImpIn u₁' u₂') := by
  rw [qImpIn_def, qImpIn_def]; exact h₁.qNeg.qDisj h₂

/-- `SubstFormIn` constructor for coded conjunction `qConjIn u₁ u₂`. -/
theorem SubstFormIn.qConj {v x u₁ u₁' u₂ u₂' : M}
    (h₁ : SubstFormIn M v x u₁ u₁') (h₂ : SubstFormIn M v x u₂ u₂') :
    SubstFormIn M v x (qConjIn u₁ u₂) (qConjIn u₁' u₂') := by
  rw [qConjIn_def, qConjIn_def]; exact (h₁.qNeg.qDisj h₂.qNeg).qNeg

/-- `SubstFormIn` constructor for coded biconditional `qIffIn u₁ u₂`. -/
theorem SubstFormIn.qIff {v x u₁ u₁' u₂ u₂' : M}
    (h₁ : SubstFormIn M v x u₁ u₁') (h₂ : SubstFormIn M v x u₂ u₂') :
    SubstFormIn M v x (qIffIn u₁ u₂) (qIffIn u₁' u₂') := by
  rw [qIffIn_def, qIffIn_def]; exact (h₁.qImp h₂).qConj (h₂.qImp h₁)

/-- `SubstFormIn` constructor for coded universal quantification `qAllIn u`. -/
theorem SubstFormIn.qAll {v x u u' : M} (h : SubstFormIn M v x u u') :
    SubstFormIn M v x (qAllIn u) (qAllIn u') := by
  rw [qAllIn_def, qAllIn_def]; exact h.qNeg.qEx.qNeg

/-! ### Part 4: Trace Correspondence and Non-Occurrence Invariance -/

/-- Semantic coded formula substitution agrees with `DBFormula.substFVar` on `vquotDBFormula ∅ φ`
when substituting a quoted term `⌜s⌝`. -/
theorem substFormIn_vquotDBFormula_quotTerm (e : HFName → M) (φ : DBFormula) (i : HFName)
    (s : HFTerm) :
    SubstFormIn M ((quotTerm (.var i)).evalIn M e) ((quotTerm s).evalIn M e)
      ((vquotDBFormula ∅ φ).evalIn M e) ((vquotDBFormula ∅ (φ.substFVar i s)).evalIn M e) := by
  induction φ with
  | mem t₁ t₂ =>
    rw [show (DBFormula.mem t₁ t₂).substFVar i s =
      .mem (t₁.substFVar i s) (t₂.substFVar i s) from rfl]
    simpa only [vquotDBFormula_mem, evalIn_qMem] using
      SubstFormIn.qMem (substTermIn_vquotDBTerm_quotTerm e t₁ i s)
        (substTermIn_vquotDBTerm_quotTerm e t₂ i s)
  | eq t₁ t₂ =>
    rw [show (DBFormula.eq t₁ t₂).substFVar i s =
      .eq (t₁.substFVar i s) (t₂.substFVar i s) from rfl]
    simpa only [vquotDBFormula_eq, evalIn_qEq] using
      SubstFormIn.qEq (substTermIn_vquotDBTerm_quotTerm e t₁ i s)
        (substTermIn_vquotDBTerm_quotTerm e t₂ i s)
  | disj φ₁ φ₂ ih₁ ih₂ =>
    rw [show (DBFormula.disj φ₁ φ₂).substFVar i s =
      .disj (φ₁.substFVar i s) (φ₂.substFVar i s) from rfl]
    simpa only [vquotDBFormula_disj, evalIn_qDisj] using ih₁.qDisj ih₂
  | neg φ₁ ih =>
    rw [show (DBFormula.neg φ₁).substFVar i s = .neg (φ₁.substFVar i s) from rfl]
    simpa only [vquotDBFormula_neg, evalIn_qNeg] using ih.qNeg
  | ex φ₁ ih =>
    rw [show (DBFormula.ex φ₁).substFVar i s = .ex (φ₁.substFVar i s) from rfl]
    simpa only [vquotDBFormula_ex, evalIn_qEx] using ih.qEx

/-- Semantic coded formula substitution agrees with `HFFormula.subst` on quoted formulas `⌜A⌝`. -/
theorem substFormIn_quotFm (e : HFName → M) (A : HFFormula) (i : HFName) (s : HFTerm) :
    SubstFormIn M ((quotTerm (.var i)).evalIn M e) ((quotTerm s).evalIn M e)
      ((quotFm A).evalIn M e) ((quotFm (A.subst i s)).evalIn M e) := by
  simpa [quotFm_def, vquotFm_def] using substFormIn_vquotDBFormula_quotTerm e A.toDB i s

/-- Pseudo-coded formula substitution on `vquotDBFormula V φ` when variables in `V` evaluate to
constant-term codes and `i ∉ V`, replacing `i` by a fresh variable `x'` (`x' ∉ φ.fvars`). -/
theorem substFormIn_vquotDBFormula_var (e : HFName → M) {V : Finset HFName} {i : HFName}
    (hi : i ∉ V) (φ : DBFormula) {x' : HFName} (hx' : x' ∉ φ.fvars)
    (hconst : ∀ j ∈ V, IsConstTermIn M (e j)) :
    SubstFormIn M ((quotTerm (.var i)).evalIn M e) (e x')
      ((vquotDBFormula V φ).evalIn M e)
      ((vquotDBFormula (insert x' V) (φ.substFVar i (.var x'))).evalIn M e) := by
  induction φ with
  | mem t₁ t₂ =>
    have hx'₁ : x' ∉ t₁.fvars := fun h ↦ hx' (by simp [h])
    have hx'₂ : x' ∉ t₂.fvars := fun h ↦ hx' (by simp [h])
    rw [show (DBFormula.mem t₁ t₂).substFVar i (.var x') =
      .mem (t₁.substFVar i (.var x')) (t₂.substFVar i (.var x')) from rfl]
    simpa only [vquotDBFormula_mem, evalIn_qMem] using
      SubstFormIn.qMem (substTermIn_vquotDBTerm_var e hi t₁ hx'₁ hconst)
        (substTermIn_vquotDBTerm_var e hi t₂ hx'₂ hconst)
  | eq t₁ t₂ =>
    have hx'₁ : x' ∉ t₁.fvars := fun h ↦ hx' (by simp [h])
    have hx'₂ : x' ∉ t₂.fvars := fun h ↦ hx' (by simp [h])
    rw [show (DBFormula.eq t₁ t₂).substFVar i (.var x') =
      .eq (t₁.substFVar i (.var x')) (t₂.substFVar i (.var x')) from rfl]
    simpa only [vquotDBFormula_eq, evalIn_qEq] using
      SubstFormIn.qEq (substTermIn_vquotDBTerm_var e hi t₁ hx'₁ hconst)
        (substTermIn_vquotDBTerm_var e hi t₂ hx'₂ hconst)
  | disj φ₁ φ₂ ih₁ ih₂ =>
    have hx'₁ : x' ∉ φ₁.fvars := fun h ↦ hx' (by simp [h])
    have hx'₂ : x' ∉ φ₂.fvars := fun h ↦ hx' (by simp [h])
    rw [show (DBFormula.disj φ₁ φ₂).substFVar i (.var x') =
      .disj (φ₁.substFVar i (.var x')) (φ₂.substFVar i (.var x')) from rfl]
    simpa only [vquotDBFormula_disj, evalIn_qDisj] using (ih₁ hx'₁).qDisj (ih₂ hx'₂)
  | neg φ₁ ih =>
    have hx'₁ : x' ∉ φ₁.fvars := fun h ↦ hx' (by simp [h])
    rw [show (DBFormula.neg φ₁).substFVar i (.var x') = .neg (φ₁.substFVar i (.var x')) from rfl]
    simpa only [vquotDBFormula_neg, evalIn_qNeg] using (ih hx'₁).qNeg
  | ex φ₁ ih =>
    have hx'₁ : x' ∉ φ₁.fvars := fun h ↦ hx' (by simp [h])
    rw [show (DBFormula.ex φ₁).substFVar i (.var x') = .ex (φ₁.substFVar i (.var x')) from rfl]
    simpa only [vquotDBFormula_ex, evalIn_qEx] using (ih hx'₁).qEx

/-- Pseudo-coded formula substitution on `vquotFm V A` when variables in `V` evaluate to
constant-term codes and `i ∉ V`, replacing `i` by a fresh variable `x'` (`x' ∉ A.supp`). -/
theorem substFormIn_vquotFm_var (e : HFName → M) {V : Finset HFName} {i : HFName}
    (hi : i ∉ V) (A : HFFormula) {x' : HFName} (hx' : x' ∉ A.supp)
    (hconst : ∀ j ∈ V, IsConstTermIn M (e j)) :
    SubstFormIn M ((quotTerm (.var i)).evalIn M e) (e x')
      ((vquotFm V A).evalIn M e)
      ((vquotFm (insert x' V) (A.subst i (.var x'))).evalIn M e) := by
  have hx'db : x' ∉ A.toDB.fvars := by rwa [← HFFormula.supp_def]
  simpa [vquotFm_def] using substFormIn_vquotDBFormula_var e hi A.toDB hx'db hconst

private lemma substTermIn_self_of_notMem_fvars (e : HFName → M) {i : HFName} {dt : DBTerm}
    (hi : i ∉ dt.fvars) (x : M) :
    SubstTermIn M ((quotTerm (.var i)).evalIn M e) x
      ((vquotDBTerm ∅ dt).evalIn M e) ((vquotDBTerm ∅ dt).evalIn M e) := by
  induction dt with
  | zero => simpa using SubstTermIn.zero ((quotTerm (.var i)).evalIn M e) x
  | bvar k =>
    simpa only [vquotDBTerm_bvar, evalIn_qBVar, HFTerm.evalIn_ofNat] using
      SubstTermIn.qBVar ((quotTerm (.var i)).evalIn M e) x (isOrdIn_ofNatIn k)
  | fvar j =>
    have hij : j ≠ i := fun h ↦ hi (by simp [h])
    have hvc : IsVarCodeIn M ((vquotDBTerm ∅ (.fvar j)).evalIn M e) := by
      simpa [quotTerm_var] using isVarCodeIn_evalIn_quotTerm_var e j
    have hne : (vquotDBTerm ∅ (.fvar j)).evalIn M e ≠ (quotTerm (.var i)).evalIn M e := by
      simp only [vquotDBTerm_fvar, Finset.notMem_empty, ↓reduceIte, HFTerm.evalIn_ofNat,
        quotTerm_var, ne_eq, ofNatIn_inj, Nat.add_right_cancel_iff]
      exact fun h ↦ hij (HFName.ext h)
    exact SubstTermIn.var_ne hvc hne x
  | eats t₁ t₂ ih₁ ih₂ =>
    have hi₁ : i ∉ t₁.fvars := fun h ↦ hi (by simp [h])
    have hi₂ : i ∉ t₂.fvars := fun h ↦ hi (by simp [h])
    simpa only [vquotDBTerm_eats, evalIn_qEats] using SubstTermIn.qEats (ih₁ hi₁) (ih₂ hi₂)

/-- Substituting anything for a variable `i ∉ φ.fvars` leaves `vquotDBFormula ∅ φ` unchanged. -/
theorem substFormIn_self_of_notMem_fvars (e : HFName → M) {i : HFName} {φ : DBFormula}
    (hi : i ∉ φ.fvars) (x : M) :
    SubstFormIn M ((quotTerm (.var i)).evalIn M e) x
      ((vquotDBFormula ∅ φ).evalIn M e) ((vquotDBFormula ∅ φ).evalIn M e) := by
  induction φ with
  | mem t₁ t₂ =>
    have hi₁ : i ∉ t₁.fvars := fun h ↦ hi (by simp [h])
    have hi₂ : i ∉ t₂.fvars := fun h ↦ hi (by simp [h])
    simpa only [vquotDBFormula_mem, evalIn_qMem] using
      SubstFormIn.qMem (substTermIn_self_of_notMem_fvars e hi₁ x)
        (substTermIn_self_of_notMem_fvars e hi₂ x)
  | eq t₁ t₂ =>
    have hi₁ : i ∉ t₁.fvars := fun h ↦ hi (by simp [h])
    have hi₂ : i ∉ t₂.fvars := fun h ↦ hi (by simp [h])
    simpa only [vquotDBFormula_eq, evalIn_qEq] using
      SubstFormIn.qEq (substTermIn_self_of_notMem_fvars e hi₁ x)
        (substTermIn_self_of_notMem_fvars e hi₂ x)
  | disj φ₁ φ₂ ih₁ ih₂ =>
    have hi₁ : i ∉ φ₁.fvars := fun h ↦ hi (by simp [h])
    have hi₂ : i ∉ φ₂.fvars := fun h ↦ hi (by simp [h])
    simpa only [vquotDBFormula_disj, evalIn_qDisj] using (ih₁ hi₁).qDisj (ih₂ hi₂)
  | neg φ₁ ih =>
    have hi₁ : i ∉ φ₁.fvars := fun h ↦ hi (by simp [h])
    simpa only [vquotDBFormula_neg, evalIn_qNeg] using (ih hi₁).qNeg
  | ex φ₁ ih =>
    have hi₁ : i ∉ φ₁.fvars := fun h ↦ hi (by simp [h])
    simpa only [vquotDBFormula_ex, evalIn_qEx] using (ih hi₁).qEx

/-- Substituting anything for a variable `i ∉ A.supp` leaves `quotFm A` unchanged. -/
theorem substFormIn_self_of_notMem_supp (e : HFName → M) {i : HFName} {A : HFFormula}
    (hi : i ∉ A.supp) (x : M) :
    SubstFormIn M ((quotTerm (.var i)).evalIn M e) x
      ((quotFm A).evalIn M e) ((quotFm A).evalIn M e) := by
  have hidb : i ∉ A.toDB.fvars := by rwa [← HFFormula.supp_def]
  simpa [quotFm_def, vquotFm_def] using substFormIn_self_of_notMem_fvars e hidb x

private lemma substTermIn_not_isVarCodeIn (e : HFName → M) {v : M} (hv : ¬ IsVarCodeIn M v)
    (dt : DBTerm) (x : M) :
    SubstTermIn M v x ((vquotDBTerm ∅ dt).evalIn M e) ((vquotDBTerm ∅ dt).evalIn M e) := by
  induction dt with
  | zero => simpa using SubstTermIn.zero v x
  | bvar k =>
    simpa only [vquotDBTerm_bvar, evalIn_qBVar, HFTerm.evalIn_ofNat] using
      SubstTermIn.qBVar v x (isOrdIn_ofNatIn k)
  | fvar j =>
    have hvc : IsVarCodeIn M ((vquotDBTerm ∅ (.fvar j)).evalIn M e) := by
      simpa [quotTerm_var] using isVarCodeIn_evalIn_quotTerm_var e j
    have hne : (vquotDBTerm ∅ (.fvar j)).evalIn M e ≠ v := fun heq ↦ hv (heq ▸ hvc)
    exact SubstTermIn.var_ne hvc hne x
  | eats _ _ ih₁ ih₂ =>
    simpa only [vquotDBTerm_eats, evalIn_qEats] using SubstTermIn.qEats ih₁ ih₂

/-- If `v` is not a variable code in `M`, `SubstFormIn M v x` fixes any coded `DBFormula`. -/
theorem substFormIn_not_isVarCodeIn (e : HFName → M) {v : M} (hv : ¬ IsVarCodeIn M v)
    (φ : DBFormula) (x : M) :
    SubstFormIn M v x ((vquotDBFormula ∅ φ).evalIn M e) ((vquotDBFormula ∅ φ).evalIn M e) := by
  induction φ with
  | mem t₁ t₂ =>
    simpa only [vquotDBFormula_mem, evalIn_qMem] using
      SubstFormIn.qMem (substTermIn_not_isVarCodeIn e hv t₁ x)
        (substTermIn_not_isVarCodeIn e hv t₂ x)
  | eq t₁ t₂ =>
    simpa only [vquotDBFormula_eq, evalIn_qEq] using
      SubstFormIn.qEq (substTermIn_not_isVarCodeIn e hv t₁ x)
        (substTermIn_not_isVarCodeIn e hv t₂ x)
  | disj _ _ ih₁ ih₂ =>
    simpa only [vquotDBFormula_disj, evalIn_qDisj] using ih₁.qDisj ih₂
  | neg _ ih =>
    simpa only [vquotDBFormula_neg, evalIn_qNeg] using ih.qNeg
  | ex _ ih =>
    simpa only [vquotDBFormula_ex, evalIn_qEx] using ih.qEx

end SubstFormTheory

/-! ### Part 5: `IsSigma` Status (`isSigma_substTermForm`, `isSigma_substFormForm`) -/

/-- `substTermForm tv tx tt tt'` is a $\Sigma$-formula. -/
theorem isSigma_substTermForm (extraAxiom : HFFormula) (tv tx tt tt' : HFTerm) :
    IsSigma extraAxiom (substTermForm tv tx tt tt') := by
  let av := tv.supp ∪ tx.supp ∪ tt.supp ∪ tt'.supp
  have hvm : HFName.freshN av 3 ∉ ((HFTerm.var (HFName.freshN av 1)).succ).supp := by
    simp [HFName.freshN_inj]
  rw [substTermForm_def]
  exact IsSigma.ex _ (IsSigma.ex _ ((isSigma_isSeqForm extraAxiom _ _).conj
    ((isSigma_mem extraAxiom _ _).conj (IsSigma.all2 hvm (IsSigma.ex _ (IsSigma.ex _
      ((isSigma_mem extraAxiom _ _).conj
        (((isSigma_eq extraAxiom _ _).conj (isSigma_eq extraAxiom _ _)).disj
          (((isSigma_isVarCodeForm extraAxiom _).conj
              ((isSigma_eq extraAxiom _ _).conj (isSigma_eq extraAxiom _ _))).disj
            (((isSigma_isVarCodeForm extraAxiom _).conj
                ((isSigma_neg_eq extraAxiom _ _).conj (isSigma_eq extraAxiom _ _))).disj
              ((IsSigma.ex _ ((isSigma_isOrdForm extraAxiom _).conj
                  ((isSigma_eq extraAxiom _ _).conj (isSigma_eq extraAxiom _ _)))).disj
                (IsSigma.ex2 _ _ (IsSigma.ex2 _ _ (IsSigma.ex _ (IsSigma.ex _ (IsSigma.ex _
                  (IsSigma.ex _ ((isSigma_mem extraAxiom _ _).conj
                    ((isSigma_mem extraAxiom _ _).conj
                    ((isSigma_eq extraAxiom _ _).conj
                      (isSigma_eq extraAxiom _ _)))))))))))))))))))))

/-- `substFormForm tv tx tp tp'` is a $\Sigma$-formula. -/
theorem isSigma_substFormForm (extraAxiom : HFFormula) (tv tx tp tp' : HFTerm) :
    IsSigma extraAxiom (substFormForm tv tx tp tp') := by
  let av := tv.supp ∪ tx.supp ∪ tp.supp ∪ tp'.supp
  have hvm : HFName.freshN av 3 ∉ ((HFTerm.var (HFName.freshN av 1)).succ).supp := by
    simp [HFName.freshN_inj]
  rw [substFormForm_def]
  exact IsSigma.ex _ (IsSigma.ex _ ((isSigma_isSeqForm extraAxiom _ _).conj
    ((isSigma_mem extraAxiom _ _).conj (IsSigma.all2 hvm (IsSigma.ex _ (IsSigma.ex _
      ((isSigma_mem extraAxiom _ _).conj
        ((IsSigma.ex _ (IsSigma.ex _ (IsSigma.ex _ (IsSigma.ex _
            ((isSigma_substTermForm extraAxiom _ _ _ _).conj
              ((isSigma_substTermForm extraAxiom _ _ _ _).conj
                ((isSigma_eq extraAxiom _ _).conj (isSigma_eq extraAxiom _ _)))))))).disj
          ((IsSigma.ex _ (IsSigma.ex _ (IsSigma.ex _ (IsSigma.ex _
              ((isSigma_substTermForm extraAxiom _ _ _ _).conj
                ((isSigma_substTermForm extraAxiom _ _ _ _).conj
                  ((isSigma_eq extraAxiom _ _).conj (isSigma_eq extraAxiom _ _)))))))).disj
            ((IsSigma.ex2 _ _ (IsSigma.ex2 _ _ (IsSigma.ex _ (IsSigma.ex _ (IsSigma.ex _
                (IsSigma.ex _ ((isSigma_mem extraAxiom _ _).conj
                  ((isSigma_mem extraAxiom _ _).conj
                  ((isSigma_eq extraAxiom _ _).conj (isSigma_eq extraAxiom _ _)))))))))).disj
              ((IsSigma.ex2 _ _ (IsSigma.ex _ (IsSigma.ex _ ((isSigma_mem extraAxiom _ _).conj
                  ((isSigma_eq extraAxiom _ _).conj (isSigma_eq extraAxiom _ _)))))).disj
                (IsSigma.ex2 _ _ (IsSigma.ex _ (IsSigma.ex _ ((isSigma_mem extraAxiom _ _).conj
                  ((isSigma_eq extraAxiom _ _).conj
                    (isSigma_eq extraAxiom _ _)))))))))))))))))

end Papers.arxiv_2104_14260
