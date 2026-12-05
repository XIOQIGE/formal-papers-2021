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

public import Papers.arxiv_2104_14260.SigmaCompleteness

/-!
# Quotation Relations (`QRSeqIn`, `QRIn`, `HQIn`) and First-Order Coding

Formalizes Paulson's Sections 6–7 unrestricted and restricted quotation relations under standard
Lean axioms:
1. The length-indexed quotation sequence relation `QRSeqIn` (`qrSeqForm`) and unrestricted
   quotation relation `QRIn` (`qrForm`) encoding $Q(0) = 0$ and
   $Q(x \lhd y) = \langle \ulcorner \lhd \urcorner, Q(x), Q(y) \rangle$.
2. Key properties of `QRSeqIn` and `QRIn`: totality (`exists_qrIn`), length-decreasing case
   decomposition (`QRSeqIn.cases`), constancy (`QRIn.isConstTermIn`, `QRIn.not_isVarCodeIn`),
   standard-model denotation (`qrIn_hfSet_denotes`, `qrIn_toConstTerm`), and explicit
   non-functionality (`qrIn_multi_valued` from `HFSet.eats_zero_eats_succ_zero_eq`).
3. The restricted single-valued quotation relation `HQIn` (`hqForm`, Paulson's $H$ relation on
   `0`, ordinal successors `succIn`, and ordered pairs `pairIn`), with `HQIn.unique`, `HQIn.qrIn`,
   `HQIn.isConstTermIn`, `hqIn_quotTerm`, `hqIn_quotFm`, `isSigma_qrSeqForm`, `isSigma_qrForm`,
   and `isSigma_hqForm`.

## Main declarations

* `Papers.arxiv_2104_14260.QRSeqIn`, `Papers.arxiv_2104_14260.QRIn`,
  `Papers.arxiv_2104_14260.qrSeqForm`, `Papers.arxiv_2104_14260.qrForm`:
  unrestricted length-indexed and existential quotation relations and their $\Sigma$-formulas.
* `Papers.arxiv_2104_14260.QRSeqIn.eats`, `Papers.arxiv_2104_14260.QRSeqIn.cases`,
  `Papers.arxiv_2104_14260.exists_qrIn`, `Papers.arxiv_2104_14260.QRIn.isConstTermIn`,
  `Papers.arxiv_2104_14260.qrIn_hfSet_denotes`, `Papers.arxiv_2104_14260.qrIn_multi_valued`:
  recursion laws, totality, constancy, denotation, and non-functionality of `QRIn`.
* `Papers.arxiv_2104_14260.HQIn`, `Papers.arxiv_2104_14260.hqForm`,
  `Papers.arxiv_2104_14260.HQIn.unique`, `Papers.arxiv_2104_14260.HQIn.qrIn`,
  `Papers.arxiv_2104_14260.hqIn_vquotDBTerm`, `Papers.arxiv_2104_14260.hqIn_quotTerm`,
  `Papers.arxiv_2104_14260.hqIn_vquotDBFormula`, `Papers.arxiv_2104_14260.hqIn_quotFm`:
  single-valued restricted quotation relation, soundness into `QRIn`, and exact coding agreement.

## Source correspondence

* `logic-paper.tex`:
  - Section 6 (``, lines 587–624, 655–665, `eqn:Q0`, `eqn:Q1`): `QRIn` and
    constancy on constant-term codes.
  - Section 7 (``, lines 680–697, 722–735): `HQIn` (`H`), `qrIn_multi_valued`,
    and length-indexed `QRSeqIn` decomposition.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Internal De Bruijn, Freshness, and Sequence-Concatenation Helpers -/

section InternalHelpers

private lemma dbTerm_abst_of_notMem {t : HFTerm} {z : HFName} (hz : z ∉ t.supp) (d : ℕ) :
    (DBTerm.ofHFTerm t).abst z d = .ofHFTerm t := by
  induction t <;> simp_all

private lemma dbTerm_abst_freshN3_1 (t₁ t₂ t₃ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₁).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ t₃.supp)) n) d =
      .ofHFTerm t₁ :=
  dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_left _ h)) d

private lemma dbTerm_abst_freshN3_2 (t₁ t₂ t₃ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₂).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ t₃.supp)) n) d =
      .ofHFTerm t₂ :=
  dbTerm_abst_of_notMem
    (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ (Finset.mem_union_left _ h))) d

private lemma dbTerm_abst_freshN3_3 (t₁ t₂ t₃ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₃).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ t₃.supp)) n) d =
      .ofHFTerm t₃ :=
  dbTerm_abst_of_notMem
    (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ (Finset.mem_union_right _ h))) d

private lemma dbTerm_abst_freshN2_1 (t₁ t₂ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₁).abst (HFName.freshN (t₁.supp ∪ t₂.supp) n) d = .ofHFTerm t₁ :=
  dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_left _ h)) d

private lemma dbTerm_abst_freshN2_2 (t₁ t₂ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₂).abst (HFName.freshN (t₁.supp ∪ t₂.supp) n) d = .ofHFTerm t₂ :=
  dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ h)) d

private def shiftBVar (k : ℕ) : DBTerm → DBTerm
  | .zero => .zero
  | .fvar i => .fvar i
  | .bvar n => .bvar (n + k)
  | .eats t₁ t₂ => .eats (shiftBVar k t₁) (shiftBVar k t₂)

private lemma shiftBVar_ofHFTerm (k : ℕ) (t : HFTerm) :
    shiftBVar k (.ofHFTerm t) = .ofHFTerm t := by
  induction t <;> simp_all [shiftBVar]

private lemma fvars_shiftBVar (k : ℕ) (t : DBTerm) : (shiftBVar k t).fvars = t.fvars := by
  induction t <;> simp_all [shiftBVar]

private lemma abst_shiftBVar (k : ℕ) (t : DBTerm) (i : HFName) (d : ℕ) :
    (shiftBVar k t).abst i (d + k) = shiftBVar k (t.abst i d) := by
  induction t with
  | fvar j => by_cases hij : i = j <;> simp [shiftBVar, hij, Nat.add_comm]
  | _ => simp_all [shiftBVar]

private lemma substFVar_shiftBVar (k : ℕ) (t : DBTerm) (i : HFName) (x : HFTerm) :
    (shiftBVar k t).substFVar i x = shiftBVar k (t.substFVar i x) := by
  induction t with
  | fvar j => by_cases hij : i = j <;> simp [shiftBVar, hij, shiftBVar_ofHFTerm]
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

private lemma fvars_dbOfNat (n : ℕ) : (dbOfNat n).fvars = ∅ := by
  induction n <;> simp [dbOfNat, *]

private lemma abst_dbOfNat (n : ℕ) (i : HFName) (d : ℕ) :
    (dbOfNat n).abst i d = dbOfNat n := by
  induction n <;> simp [dbOfNat, *]

private lemma substFVar_dbOfNat (n : ℕ) (i : HFName) (x : HFTerm) :
    (dbOfNat n).substFVar i x = dbOfNat n := by
  induction n <;> simp [dbOfNat, *]

private abbrev dbQEats (t₁ t₂ : DBTerm) : DBTerm := dbTuple3 (dbOfNat 1) t₁ t₂
private abbrev dbQSucc (t : DBTerm) : DBTerm := dbQEats t t
private abbrev dbQSingleton (t : DBTerm) : DBTerm := dbQEats .zero t
private abbrev dbQUpair (t u : DBTerm) : DBTerm := dbQEats (dbQSingleton t) u
private abbrev dbQPair (t u : DBTerm) : DBTerm := dbQUpair (dbQSingleton t) (dbQUpair t u)

private def dbTrans (dt : DBTerm) : DBFormula :=
  dbAll2 (shiftBVar 1 dt) (dbAll2 (.bvar 1) (.mem (.bvar 0) (shiftBVar 2 dt)))

private lemma fvars_dbTrans (dt : DBTerm) : (dbTrans dt).fvars = dt.fvars := by
  ext; simp [dbTrans, fvars_shiftBVar]

private lemma abst_dbTrans (dt : DBTerm) (i : HFName) (d : ℕ) :
    (dbTrans dt).abst i d = dbTrans (dt.abst i d) := by
  simp [dbTrans, abst_shiftBVar, Nat.add_assoc]

private lemma substFVar_dbTrans (dt : DBTerm) (i : HFName) (x : HFTerm) :
    (dbTrans dt).substFVar i x = dbTrans (dt.substFVar i x) := by
  simp [dbTrans, substFVar_shiftBVar]

private lemma toDB_isTransForm (t : HFTerm) :
    (isTransForm t).toDB = dbTrans (.ofHFTerm t) := by
  have hz : HFName.fresh (insert (HFName.fresh t.supp) t.supp) ≠ HFName.fresh t.supp := fun h ↦ by
    have hm := HFName.fresh_notMem (insert (HFName.fresh t.supp) t.supp)
    rw [h] at hm; exact hm (Finset.mem_insert_self _ _)
  rw [isTransForm_def, HFFormula.subset_def]
  simp [dbTrans, HFFormula.all2_def, HFFormula.all_def, HFFormula.imp_def, hz,
    shiftBVar_ofHFTerm, dbTerm_abst_of_notMem (HFName.fresh_notMem t.supp),
    dbTerm_abst_of_notMem (fun h ↦ HFName.fresh_notMem _ (Finset.mem_insert_of_mem h))]

private def dbOrd (dt : DBTerm) : DBFormula :=
  dbConj (dbTrans dt) (dbAll2 (shiftBVar 1 dt) (dbTrans (.bvar 0)))

private lemma fvars_dbOrd (dt : DBTerm) : (dbOrd dt).fvars = dt.fvars := by
  ext; simp [dbOrd, fvars_dbTrans, fvars_shiftBVar]

private lemma abst_dbOrd (dt : DBTerm) (i : HFName) (d : ℕ) :
    (dbOrd dt).abst i d = dbOrd (dt.abst i d) := by
  simp [dbOrd, abst_dbTrans, abst_shiftBVar]

private lemma substFVar_dbOrd (dt : DBTerm) (i : HFName) (x : HFTerm) :
    (dbOrd dt).substFVar i x = dbOrd (dt.substFVar i x) := by
  simp [dbOrd, substFVar_dbTrans, substFVar_shiftBVar]

private lemma toDB_isOrdForm (t : HFTerm) : (isOrdForm t).toDB = dbOrd (.ofHFTerm t) := by
  rw [isOrdForm_def]
  simp [dbOrd, toDB_isTransForm, abst_dbTrans, HFFormula.conj_def, HFFormula.all2_def,
    HFFormula.all_def, HFFormula.imp_def, shiftBVar_ofHFTerm,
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

private lemma fvars_dbSeq (ds dtk : DBTerm) :
    (dbSeq ds dtk).fvars = ds.fvars ∪ dtk.fvars := by
  ext; simp [dbSeq, fvars_dbOrd, fvars_shiftBVar]

private lemma abst_dbSeq (ds dtk : DBTerm) (i : HFName) (d : ℕ) :
    (dbSeq ds dtk).abst i d = dbSeq (ds.abst i d) (dtk.abst i d) := by
  simp [dbSeq, abst_dbOrd, abst_shiftBVar, Nat.add_assoc]

private lemma substFVar_dbSeq (ds dtk : DBTerm) (i : HFName) (x : HFTerm) :
    (dbSeq ds dtk).substFVar i x = dbSeq (ds.substFVar i x) (dtk.substFVar i x) := by
  simp [dbSeq, substFVar_dbOrd, substFVar_shiftBVar]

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
    HFFormula.all_def, HFFormula.imp_def, HFTerm.pair_def, HFTerm.upair_def,
    HFTerm.singleton_def, shiftBVar_ofHFTerm, hs, ht]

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
    refine (isDefinablePred_def M _).2 ⟨.imp (.subset (fv 0) (fv 2)) (.ex (.ofNat 5) (.ex (.ofNat 6)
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
      subsetIn_trans (eats_subsetIn_iff.1 (by simpa [succIn_def] using hb_sub)).1 (subsetIn_refl n₂)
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

/-! ### Part 1: Unrestricted Quotation Sequence and Relation (`QRSeqIn`, `QRIn`) -/

/-- Length-indexed semantic quotation sequence `QRSeqIn M k x x'` witnessing that `x'` codes a
ground term denoting `x` via a `(succIn k)`-length derivation sequence `s`. -/
def QRSeqIn (M : Type*) [HFStructure M] (k x x' : M) : Prop :=
  ∃ s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k (pairIn x x')) s ∧
    ∀ m : M, HFStructure.mem m (succIn k) →
      ∃ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s ∧
        ((u = HFStructure.zero ∧ u' = HFStructure.zero) ∨
         ∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
           HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
           HFStructure.mem (pairIn m₂ (pairIn u₂ u₂')) s ∧
           u = HFStructure.eats u₁ u₂ ∧ u' = qEatsIn u₁' u₂')

theorem qrSeqIn_def (M : Type*) [HFStructure M] (k x x' : M) :
    QRSeqIn M k x x' ↔
      ∃ s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k (pairIn x x')) s ∧
        ∀ m : M, HFStructure.mem m (succIn k) →
          ∃ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s ∧
            ((u = HFStructure.zero ∧ u' = HFStructure.zero) ∨
             ∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
               HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
               HFStructure.mem (pairIn m₂ (pairIn u₂ u₂')) s ∧
               u = HFStructure.eats u₁ u₂ ∧ u' = qEatsIn u₁' u₂') := Iff.rfl

/-- Unrestricted semantic quotation relation `QRIn M x x'` holding when some sequence `QRSeqIn M k`
relates `x` to a constant-term code `x'`. -/
def QRIn (M : Type*) [HFStructure M] (x x' : M) : Prop :=
  ∃ k : M, QRSeqIn M k x x'

theorem qrIn_def (M : Type*) [HFStructure M] (x x' : M) :
    QRIn M x x' ↔ ∃ k : M, QRSeqIn M k x x' := Iff.rfl

/-- First-order $\Sigma$-formula expressing `QRSeqIn` on `(tk, tx, tx')`. -/
def qrSeqForm (tk tx tx' : HFTerm) : HFFormula :=
  let av := tk.supp ∪ (tx.supp ∪ tx'.supp)
  let vs := HFName.freshN av 1; let vm := HFName.freshN av 2
  let vu := HFName.freshN av 3; let vu' := HFName.freshN av 4
  let vm₁ := HFName.freshN av 5; let vm₂ := HFName.freshN av 6
  let vu₁ := HFName.freshN av 7; let vu₂ := HFName.freshN av 8
  let vu₁' := HFName.freshN av 9; let vu₂' := HFName.freshN av 10
  .ex vs
    (.conj (isSeqForm (.var vs) tk.succ)
      (.conj (.mem (tk.pair (tx.pair tx')) (.var vs))
        (.all2 vm tk.succ (.ex vu (.ex vu'
          (.conj (.mem ((HFTerm.var vm).pair ((HFTerm.var vu).pair (.var vu'))) (.var vs))
            (.disj (.conj (.eq (.var vu) .zero) (.eq (.var vu') .zero))
              (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm)
                (.ex vu₁ (.ex vu₂ (.ex vu₁' (.ex vu₂'
                  (.conj (.mem ((HFTerm.var vm₁).pair
                      ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                    (.conj (.mem ((HFTerm.var vm₂).pair
                        ((HFTerm.var vu₂).pair (.var vu₂'))) (.var vs))
                      (.conj (.eq (.var vu) ((HFTerm.var vu₁).eats (.var vu₂)))
                        (.eq (.var vu') (qEats (.var vu₁') (.var vu₂')))))))))))))))))))

theorem qrSeqForm_def (tk tx tx' : HFTerm) :
    qrSeqForm tk tx tx' =
      let av := tk.supp ∪ (tx.supp ∪ tx'.supp)
      let vs := HFName.freshN av 1; let vm := HFName.freshN av 2
      let vu := HFName.freshN av 3; let vu' := HFName.freshN av 4
      let vm₁ := HFName.freshN av 5; let vm₂ := HFName.freshN av 6
      let vu₁ := HFName.freshN av 7; let vu₂ := HFName.freshN av 8
      let vu₁' := HFName.freshN av 9; let vu₂' := HFName.freshN av 10
      .ex vs
        (.conj (isSeqForm (.var vs) tk.succ)
          (.conj (.mem (tk.pair (tx.pair tx')) (.var vs))
            (.all2 vm tk.succ (.ex vu (.ex vu'
              (.conj (.mem ((HFTerm.var vm).pair ((HFTerm.var vu).pair (.var vu'))) (.var vs))
                (.disj (.conj (.eq (.var vu) .zero) (.eq (.var vu') .zero))
                  (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm)
                    (.ex vu₁ (.ex vu₂ (.ex vu₁' (.ex vu₂'
                      (.conj (.mem ((HFTerm.var vm₁).pair
                          ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                        (.conj (.mem ((HFTerm.var vm₂).pair
                            ((HFTerm.var vu₂).pair (.var vu₂'))) (.var vs))
                          (.conj (.eq (.var vu) ((HFTerm.var vu₁).eats (.var vu₂)))
                            (.eq (.var vu')
                              (qEats (.var vu₁') (.var vu₂'))))))))))))))))))) := by rfl

/-- First-order $\Sigma$-formula expressing `QRIn` on `(tx, tx')`. -/
def qrForm (tx tx' : HFTerm) : HFFormula :=
  let vk := HFName.fresh (tx.supp ∪ tx'.supp)
  .ex vk (qrSeqForm (.var vk) tx tx')

theorem qrForm_def (tx tx' : HFTerm) :
    qrForm tx tx' =
      let vk := HFName.fresh (tx.supp ∪ tx'.supp)
      .ex vk (qrSeqForm (.var vk) tx tx') := by rfl

private def dbQRSeq (dtk dtx dtx' : DBTerm) : DBFormula :=
  .ex (dbConj (dbSeq (.bvar 0) (dbSucc (shiftBVar 1 dtk)))
    (dbConj (.mem (dbPair (shiftBVar 1 dtk) (dbPair (shiftBVar 1 dtx) (shiftBVar 1 dtx')))
        (.bvar 0))
      (dbAll2 (dbSucc (shiftBVar 2 dtk)) (.ex (.ex (dbConj
        (.mem (dbPair (.bvar 2) (dbPair (.bvar 1) (.bvar 0))) (.bvar 3))
        (.disj (dbConj (.eq (.bvar 1) .zero) (.eq (.bvar 0) .zero))
          (dbEx2 (.bvar 3) (dbEx2 (.bvar 4) (.ex (.ex (.ex (.ex
            (dbConj (.mem (dbPair (.bvar 5) (dbPair (.bvar 3) (.bvar 1))) (.bvar 9))
              (dbConj (.mem (dbPair (.bvar 4) (dbPair (.bvar 2) (.bvar 0))) (.bvar 9))
                (dbConj (.eq (.bvar 7) (.eats (.bvar 3) (.bvar 2)))
                  (.eq (.bvar 6) (dbQEats (.bvar 1) (.bvar 0)))))))))))))))))))

private lemma fvars_dbQRSeq (dtk dtx dtx' : DBTerm) :
    (dbQRSeq dtk dtx dtx').fvars = dtk.fvars ∪ dtx.fvars ∪ dtx'.fvars := by
  ext a
  simp [dbQRSeq, fvars_dbSeq, fvars_shiftBVar, fvars_dbOfNat]

private lemma abst_dbQRSeq (dtk dtx dtx' : DBTerm) (i : HFName) (d : ℕ) :
    (dbQRSeq dtk dtx dtx').abst i d =
      dbQRSeq (dtk.abst i d) (dtx.abst i d) (dtx'.abst i d) := by
  simp [dbQRSeq, abst_dbSeq, abst_shiftBVar, abst_dbOfNat, Nat.add_assoc]

private lemma substFVar_dbQRSeq (dtk dtx dtx' : DBTerm) (i : HFName) (x : HFTerm) :
    (dbQRSeq dtk dtx dtx').substFVar i x =
      dbQRSeq (dtk.substFVar i x) (dtx.substFVar i x) (dtx'.substFVar i x) := by
  simp [dbQRSeq, substFVar_dbSeq, substFVar_shiftBVar, substFVar_dbOfNat]

private lemma toDB_qrSeqForm (tk tx tx' : HFTerm) :
    (qrSeqForm tk tx tx').toDB =
      dbQRSeq (.ofHFTerm tk) (.ofHFTerm tx) (.ofHFTerm tx') := by
  rw [qrSeqForm_def]
  simp [dbQRSeq, dbTerm_abst_freshN3_1, dbTerm_abst_freshN3_2, dbTerm_abst_freshN3_3,
    toDB_isSeqForm, abst_dbSeq, HFFormula.conj_def, HFFormula.all2_def, HFFormula.ex2_def,
    HFFormula.all_def, HFFormula.imp_def, HFTerm.pair_def, HFTerm.upair_def,
    HFTerm.singleton_def, HFTerm.succ_def, HFTerm.tuple3_def, qEats_def, dbOfNat,
    shiftBVar_ofHFTerm]

@[simp, grind =] theorem supp_qrSeqForm (tk tx tx' : HFTerm) :
    (qrSeqForm tk tx tx').supp = tk.supp ∪ tx.supp ∪ tx'.supp := by
  rw [HFFormula.supp_def, toDB_qrSeqForm, fvars_dbQRSeq]; simp

@[simp, grind =] theorem subst_qrSeqForm (tk tx tx' : HFTerm) (i : HFName) (x : HFTerm) :
    (qrSeqForm tk tx tx').subst i x =
      qrSeqForm (tk.subst i x) (tx.subst i x) (tx'.subst i x) := by
  ext
  rw [HFFormula.toDB_subst, toDB_qrSeqForm, toDB_qrSeqForm, substFVar_dbQRSeq]
  simp

private def dbQR (dtx dtx' : DBTerm) : DBFormula :=
  .ex (dbQRSeq (.bvar 0) (shiftBVar 1 dtx) (shiftBVar 1 dtx'))

private lemma fvars_dbQR (dtx dtx' : DBTerm) :
    (dbQR dtx dtx').fvars = dtx.fvars ∪ dtx'.fvars := by
  ext a
  simp [dbQR, fvars_dbQRSeq, fvars_shiftBVar]

private lemma substFVar_dbQR (dtx dtx' : DBTerm) (i : HFName) (x : HFTerm) :
    (dbQR dtx dtx').substFVar i x = dbQR (dtx.substFVar i x) (dtx'.substFVar i x) := by
  simp [dbQR, substFVar_dbQRSeq, substFVar_shiftBVar]

private lemma toDB_qrForm (tx tx' : HFTerm) :
    (qrForm tx tx').toDB = dbQR (.ofHFTerm tx) (.ofHFTerm tx') := by
  have h1 : (DBTerm.ofHFTerm tx).abst (HFName.fresh (tx.supp ∪ tx'.supp)) 0 = .ofHFTerm tx :=
    dbTerm_abst_of_notMem (fun h ↦ HFName.fresh_notMem _ (Finset.mem_union_left _ h)) 0
  have h2 : (DBTerm.ofHFTerm tx').abst (HFName.fresh (tx.supp ∪ tx'.supp)) 0 = .ofHFTerm tx' :=
    dbTerm_abst_of_notMem (fun h ↦ HFName.fresh_notMem _ (Finset.mem_union_right _ h)) 0
  rw [qrForm_def, HFFormula.toDB_ex, toDB_qrSeqForm, abst_dbQRSeq]
  simp [dbQR, h1, h2, shiftBVar_ofHFTerm]

@[simp, grind =] theorem supp_qrForm (tx tx' : HFTerm) :
    (qrForm tx tx').supp = tx.supp ∪ tx'.supp := by
  rw [HFFormula.supp_def, toDB_qrForm, fvars_dbQR]; simp

@[simp, grind =] theorem subst_qrForm (tx tx' : HFTerm) (i : HFName) (x : HFTerm) :
    (qrForm tx tx').subst i x = qrForm (tx.subst i x) (tx'.subst i x) := by
  ext
  rw [HFFormula.toDB_subst, toDB_qrForm, toDB_qrForm, substFVar_dbQR]
  simp

section QRFormSemantics

variable {M : Type*} [HFStructure M] [IsHFModel M]

@[simp, grind =] theorem evalIn_qrSeqForm (e : HFName → M) (tk tx tx' : HFTerm) :
    (qrSeqForm tk tx tx').evalIn M e ↔
      QRSeqIn M (tk.evalIn M e) (tx.evalIn M e) (tx'.evalIn M e) := by
  have htk : tk.supp ⊆ tk.supp ∪ (tx.supp ∪ tx'.supp) := Finset.subset_union_left
  have htx : tx.supp ⊆ tk.supp ∪ (tx.supp ∪ tx'.supp) :=
    Finset.subset_union_left.trans Finset.subset_union_right
  have htx' : tx'.supp ⊆ tk.supp ∪ (tx.supp ∪ tx'.supp) :=
    Finset.subset_union_right.trans Finset.subset_union_right
  rw [qrSeqForm_def, qrSeqIn_def]
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isSeqForm, HFFormula.evalIn_mem,
    HFTerm.evalIn_pair, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var,
    Function.update_self, evalIn_update_freshN _ htk, evalIn_update_freshN _ htx,
    evalIn_update_freshN _ htx']
  refine exists_congr fun s ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hvm : HFName.freshN (tk.supp ∪ (tx.supp ∪ tx'.supp)) 2 ∉ tk.succ.supp := by
    simpa [HFTerm.supp_succ] using fun h ↦ HFName.freshN_notMem _ 2 (htk h)
  rw [HFFormula.evalIn_all2_of_notMem_supp M _ hvm]
  simp only [HFFormula.evalIn_ex, HFTerm.evalIn_succ_eq_succIn, evalIn_update_freshN _ htk]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦
    exists_congr fun u ↦ exists_congr fun u' ↦ ?_
  simp only [HFFormula.evalIn_conj, HFFormula.evalIn_disj, HFFormula.evalIn_mem,
    HFFormula.evalIn_eq, HFTerm.evalIn_zero, HFTerm.evalIn_pair, HFTerm.evalIn_var,
    Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
  refine and_congr_right fun _ ↦ or_congr_right ?_
  simp only [HFFormula.evalIn_ex2, HFFormula.evalIn_ex, HFFormula.evalIn_conj,
    HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair, HFTerm.evalIn_eats,
    evalIn_qEats, HFTerm.evalIn_var, Function.update_apply, HFName.freshN_inj,
    Nat.reduceEqDiff, ↓reduceIte]
  exact ⟨fun ⟨m₁, hm₁, m₂, hm₂, u₁, u₂, u₁', u₂', h⟩ ↦ ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁, hm₂, h⟩,
    fun ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁, hm₂, h⟩ ↦ ⟨m₁, hm₁, m₂, hm₂, u₁, u₂, u₁', u₂', h⟩⟩

@[simp, grind =] theorem evalIn_qrForm (e : HFName → M) (tx tx' : HFTerm) :
    (qrForm tx tx').evalIn M e ↔ QRIn M (tx.evalIn M e) (tx'.evalIn M e) := by
  let vk := HFName.fresh (tx.supp ∪ tx'.supp)
  have hvk : vk ∉ tx.supp ∧ vk ∉ tx'.supp := by
    simpa [vk] using HFName.fresh_notMem (tx.supp ∪ tx'.supp)
  rw [qrForm_def, HFFormula.evalIn_ex, qrIn_def]
  refine exists_congr fun k ↦ ?_
  rw [evalIn_qrSeqForm, HFTerm.evalIn_var, Function.update_self,
    HFTerm.evalIn_congr M fun a ha ↦ Function.update_of_ne (fun h : a = vk ↦ hvk.1 (h ▸ ha)) k e,
    HFTerm.evalIn_congr M fun a ha ↦ Function.update_of_ne (fun h : a = vk ↦ hvk.2 (h ▸ ha)) k e]

end QRFormSemantics

/-- `qrSeqForm tk tx tx'` is a $\Sigma$-formula. -/
theorem isSigma_qrSeqForm (extraAxiom : HFFormula) (tk tx tx' : HFTerm) :
    IsSigma extraAxiom (qrSeqForm tk tx tx') := by
  have hvm : HFName.freshN (tk.supp ∪ (tx.supp ∪ tx'.supp)) 2 ∉ tk.succ.supp := by
    simpa [HFTerm.supp_succ] using
      fun h ↦ HFName.freshN_notMem (tk.supp ∪ (tx.supp ∪ tx'.supp)) 2 (Finset.subset_union_left h)
  rw [qrSeqForm_def]
  exact IsSigma.ex _ ((isSigma_isSeqForm extraAxiom _ _).conj ((isSigma_mem extraAxiom _ _).conj
    (IsSigma.all2 hvm (IsSigma.ex _ (IsSigma.ex _
      ((isSigma_mem extraAxiom _ _).conj (((isSigma_eq extraAxiom _ _).conj
        (isSigma_eq extraAxiom _ _)).disj
          (IsSigma.ex2 _ _ (IsSigma.ex2 _ _ (IsSigma.ex _ (IsSigma.ex _ (IsSigma.ex _
            (IsSigma.ex _ ((isSigma_mem extraAxiom _ _).conj
              ((isSigma_mem extraAxiom _ _).conj
                ((isSigma_eq extraAxiom _ _).conj (isSigma_eq extraAxiom _ _)))))))))))))))))

/-- `qrForm tx tx'` is a $\Sigma$-formula. -/
theorem isSigma_qrForm (extraAxiom : HFFormula) (tx tx' : HFTerm) :
    IsSigma extraAxiom (qrForm tx tx') := by
  rw [qrForm_def]
  exact IsSigma.ex _ (isSigma_qrSeqForm extraAxiom _ tx tx')

/-! ### Part 2: Properties of `QRSeqIn` and `QRIn` -/

section QRTheory

variable {M : Type*} [HFStructure M] [IsHFModel M]

/-- The index `k` of any `QRSeqIn M k x x'` derivation is an internal von Neumann ordinal. -/
theorem QRSeqIn.isOrdIn {k x x' : M} (h : QRSeqIn M k x x') : IsOrdIn M k := by
  obtain ⟨s, hs, _⟩ := h
  exact ((isSeqIn_def M s (succIn k)).1 hs).1.of_mem (mem_succIn_iff.2 (Or.inr rfl))

/-- Base quotation derivation `QRSeqIn M 0 0 0` (`eqn:Q0`). -/
theorem qrSeqIn_zero : QRSeqIn M HFStructure.zero HFStructure.zero HFStructure.zero := by
  refine ⟨singletonIn (pairIn HFStructure.zero (pairIn HFStructure.zero HFStructure.zero)),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl, fun m hm ↦ ?_⟩
  obtain rfl : m = HFStructure.zero :=
    (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id
  exact ⟨HFStructure.zero, HFStructure.zero, mem_singletonIn_iff.2 rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- Base case of the unrestricted quotation relation: `QRIn M 0 0` (`eqn:Q0`). -/
theorem qrIn_zero : QRIn M HFStructure.zero HFStructure.zero :=
  ⟨HFStructure.zero, qrSeqIn_zero⟩

/-- Augmentation closure for `QRSeqIn` along internal ordinal addition (`eqn:Q1`). -/
theorem QRSeqIn.eats {k₁ k₂ x₁ x₁' x₂ x₂' sum : M}
    (h₁ : QRSeqIn M k₁ x₁ x₁') (h₂ : QRSeqIn M k₂ x₂ x₂')
    (hadd : OrdAddIn M (succIn k₁) (succIn k₂) sum) :
    QRSeqIn M sum (HFStructure.eats x₁ x₂) (qEatsIn x₁' x₂') := by
  obtain ⟨s₁, hs₁, hmem₁, hstep₁⟩ := h₁
  obtain ⟨s₂, hs₂, hmem₂, hstep₂⟩ := h₂
  obtain ⟨s₁₂, sum', hadd', hs₁₂, hleft, hright⟩ := exists_seq_concat hs₁ hs₂
  have hsum_eq : sum' = sum := hadd'.unique hadd
  subst sum'
  have hs₁d := (isSeqIn_def M s₁ (succIn k₁)).1 hs₁
  have hs₂d := (isSeqIn_def M s₂ (succIn k₂)).1 hs₂
  have hk₂_ord : IsOrdIn M k₂ := hs₂d.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))
  obtain ⟨m₂, hm₂_add⟩ := exists_ordAddIn hs₁d.1 hk₂_ord
  have hm₂_mem : HFStructure.mem m₂ sum := hadd.lt_right hm₂_add (mem_succIn_iff.2 (Or.inr rfl))
  have hk₁_mem : HFStructure.mem k₁ (succIn k₁) := mem_succIn_iff.2 (Or.inr rfl)
  refine ⟨HFStructure.eats s₁₂
      (pairIn sum (pairIn (HFStructure.eats x₁ x₂) (qEatsIn x₁' x₂'))),
    hs₁₂.snoc _, mem_eats_self _ _, fun m hm ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmsum | hmeq
  · rcases seq_of_ordAddIn_cases hadd hmsum with hm₁ | ⟨j, hj, hjm⟩
    · obtain ⟨u, u', hpu, hcase⟩ := hstep₁ m hm₁
      refine ⟨u, u', mem_eats_of_mem _ ((hleft m hm₁ (pairIn u u')).2 hpu), ?_⟩
      rcases hcase with h0 | ⟨m₁, m₂', u₁, u₂, u₁', u₂', hm₁m, hm₂m, hsp₁, hsp₂, rfl, rfl⟩
      · exact Or.inl h0
      · have hm₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) m₁ hm₁m
        have hm₂s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) m₂' hm₂m
        exact Or.inr ⟨m₁, m₂', u₁, u₂, u₁', u₂', hm₁m, hm₂m,
          mem_eats_of_mem _ ((hleft m₁ hm₁s _).2 hsp₁),
          mem_eats_of_mem _ ((hleft m₂' hm₂s _).2 hsp₂), rfl, rfl⟩
    · obtain ⟨u, u', hpu, hcase⟩ := hstep₂ j hj
      refine ⟨u, u', mem_eats_of_mem _ ((hright j hj m (pairIn u u') hjm).2 hpu), ?_⟩
      rcases hcase with h0 | ⟨m₁, m₂', u₁, u₂, u₁', u₂', hm₁m, hm₂m, hsp₁, hsp₂, rfl, rfl⟩
      · exact Or.inl h0
      · have hm₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) m₁ hm₁m
        have hm₂s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) m₂' hm₂m
        obtain ⟨q₁, hq₁_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hm₁s)
        obtain ⟨q₂, hq₂_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hm₂s)
        exact Or.inr ⟨q₁, q₂, u₁, u₂, u₁', u₂', hjm.lt_right hq₁_add hm₁m,
          hjm.lt_right hq₂_add hm₂m,
          mem_eats_of_mem _ ((hright m₁ hm₁s q₁ _ hq₁_add).2 hsp₁),
          mem_eats_of_mem _ ((hright m₂' hm₂s q₂ _ hq₂_add).2 hsp₂), rfl, rfl⟩
  · rw [hmeq]
    have hk₁_sum : HFStructure.mem k₁ sum := by
      have hz0 : HFStructure.mem HFStructure.zero (succIn k₂) :=
        ((isOrdIn_zero.subsetIn_iff_mem_or_eq hs₂d.1).1 (zero_subsetIn _)).resolve_right
          (succIn_ne_zero k₂).symm
      have hsuc : HFStructure.mem (succIn k₁) sum := hadd.lt_right (ordAddIn_zero hs₁d.1) hz0
      exact (subsetIn_def M _ _).1
        ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hadd.isOrdIn_sum).1 (succIn k₁) hsuc)
        k₁ hk₁_mem
    exact ⟨HFStructure.eats x₁ x₂, qEatsIn x₁' x₂', mem_eats_self _ _, Or.inr ⟨k₁, m₂, x₁, x₂, x₁',
      x₂', hk₁_sum, hm₂_mem, mem_eats_of_mem _ ((hleft k₁ hk₁_mem _).2 hmem₁),
      mem_eats_of_mem _ ((hright k₂ (mem_succIn_iff.2 (Or.inr rfl)) m₂ _ hm₂_add).2 hmem₂),
      rfl, rfl⟩⟩

/-- Augmentation closure of `QRIn` (`eqn:Q1`). -/
theorem QRIn.eats {x₁ x₁' x₂ x₂' : M} (h₁ : QRIn M x₁ x₁') (h₂ : QRIn M x₂ x₂') :
    QRIn M (HFStructure.eats x₁ x₂) (qEatsIn x₁' x₂') := by
  obtain ⟨k₁, hk₁⟩ := h₁
  obtain ⟨k₂, hk₂⟩ := h₂
  obtain ⟨sum, hadd⟩ := exists_ordAddIn hk₁.isOrdIn.succIn hk₂.isOrdIn.succIn
  exact ⟨sum, hk₁.eats hk₂ hadd⟩

private lemma qrSeqIn_of_mem_seq {k s j y y' : M}
    (hs : IsSeqIn M s (succIn k))
    (hstep : ∀ m : M, HFStructure.mem m (succIn k) →
      ∃ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s ∧
        ((u = HFStructure.zero ∧ u' = HFStructure.zero) ∨
         ∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
           HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
           HFStructure.mem (pairIn m₂ (pairIn u₂ u₂')) s ∧
           u = HFStructure.eats u₁ u₂ ∧ u' = qEatsIn u₁' u₂'))
    (hjk : HFStructure.mem j k) (hjmem : HFStructure.mem (pairIn j (pairIn y y')) s) :
    QRSeqIn M j y y' := by
  have hsd := (isSeqIn_def M s (succIn k)).1 hs
  have hk_ord : IsOrdIn M k := hsd.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))
  have hsj_mem : HFStructure.mem (succIn j) (succIn k) := hk_ord.succIn_mem_succIn hjk
  obtain ⟨s', hs'_sub, hs', hmp⟩ := hs.restrict hsj_mem
  have hs'd := (isSeqIn_def M s' (succIn j)).1 hs'
  have hs'_sub_mem : ∀ {a b : M}, HFStructure.mem a (succIn j) →
      HFStructure.mem b a → HFStructure.mem b (succIn j) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs'd.1).1 _ ha) _ hb
  refine ⟨s', hs', (hmp j _ (mem_succIn_iff.2 (Or.inr rfl))).2 hjmem, fun m hm ↦ ?_⟩
  have hm_sk : HFStructure.mem m (succIn k) :=
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hsd.1).1 _ hsj_mem) _ hm
  obtain ⟨u, u', hpu, hcase⟩ := hstep m hm_sk
  refine ⟨u, u', (hmp m _ hm).2 hpu, ?_⟩
  rcases hcase with h0 | ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁m, hm₂m, hsp₁, hsp₂, rfl, rfl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁m, hm₂m,
      (hmp m₁ _ (hs'_sub_mem hm hm₁m)).2 hsp₁,
      (hmp m₂ _ (hs'_sub_mem hm hm₂m)).2 hsp₂, rfl, rfl⟩

/-- Length-decreasing case analysis for `QRSeqIn M k x x'` via sequence restriction. -/
theorem QRSeqIn.cases {k x x' : M} (h : QRSeqIn M k x x') :
    (x = HFStructure.zero ∧ x' = HFStructure.zero) ∨
    ∃ k₁ k₂ x₁ x₂ x₁' x₂' : M,
      HFStructure.mem k₁ k ∧ HFStructure.mem k₂ k ∧
      QRSeqIn M k₁ x₁ x₁' ∧ QRSeqIn M k₂ x₂ x₂' ∧
      x = HFStructure.eats x₁ x₂ ∧ x' = qEatsIn x₁' x₂' := by
  obtain ⟨s, hs, hmem, hstep⟩ := h
  obtain ⟨u, u', hpu, hcase⟩ := hstep k (mem_succIn_iff.2 (Or.inr rfl))
  obtain ⟨rfl, rfl⟩ := pairIn_inj.1 (hs.unique_val hmem hpu)
  rcases hcase with h0 | ⟨k₁, k₂, x₁, x₂, x₁', x₂', hk₁, hk₂, hsp₁, hsp₂, rfl, rfl⟩
  · exact Or.inl h0
  · exact Or.inr ⟨k₁, k₂, x₁, x₂, x₁', x₂', hk₁, hk₂,
      qrSeqIn_of_mem_seq hs hstep hk₁ hsp₁, qrSeqIn_of_mem_seq hs hstep hk₂ hsp₂, rfl, rfl⟩

/-- Totality of the unrestricted quotation relation: every element `x : M` has a code `x'` with
`QRIn M x x'`. -/
theorem exists_qrIn (x : M) : ∃ x' : M, QRIn M x x' := by
  let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
  have hdef : IsDefinablePred M (fun u ↦ ∃ u' : M, QRIn M u u') :=
    (isDefinablePred_def M _).2 ⟨.ex (.ofNat 1) (qrForm (fv 0) (fv 1)), .ofNat 0,
      fun _ ↦ HFStructure.zero, fun _ ↦ by simp [fv]⟩
  exact IsHFModel.induction_on_definable hdef ⟨HFStructure.zero, qrIn_zero⟩
    (fun _ _ ⟨x₁', hx₁⟩ ⟨x₂', hx₂⟩ ↦ ⟨qEatsIn x₁' x₂', hx₁.eats hx₂⟩) x

/-- Every output `x'` of `QRIn M x x'` is a constant-term code (`IsConstTermIn M x'`). -/
theorem QRIn.isConstTermIn {x x' : M} (h : QRIn M x x') : IsConstTermIn M x' := by
  obtain ⟨k, s, hs, hmem, hstep⟩ := h
  have hsd := (isSeqIn_def M s (succIn k)).1 hs
  have hs_sub : ∀ {a b : M}, HFStructure.mem a (succIn k) →
      HFStructure.mem b a → HFStructure.mem b (succIn k) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hsd.1).1 _ ha) _ hb
  let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
  let e' : HFName → M := fun a ↦ if a.idx = 1 then succIn k else s
  have hdef : IsDefinablePred M (fun b ↦ subsetIn M b (succIn k) →
      ∃ s' : M, IsSeqIn M s' b ∧ ∀ m u u' : M, HFStructure.mem m b →
        HFStructure.mem (pairIn m (pairIn u u')) s → HFStructure.mem (pairIn m u') s') :=
    (isDefinablePred_def M _).2
      ⟨.imp (.subset (fv 0) (fv 1)) (.ex (.ofNat 3) (.conj (isSeqForm (fv 3) (fv 0))
        (.all2 (.ofNat 4) (fv 0) (.all (.ofNat 5) (.all (.ofNat 6)
          (.imp (.mem ((fv 4).pair ((fv 5).pair (fv 6))) (fv 2))
            (.mem ((fv 4).pair (fv 6)) (fv 3)))))))),
        .ofNat 0, e', fun _ ↦ by
          simp only [HFFormula.evalIn_imp, HFFormula.evalIn_subset, ← subsetIn_def,
            HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isSeqForm, HFFormula.evalIn_all2,
            HFFormula.evalIn_all, HFFormula.evalIn_mem, HFTerm.evalIn_pair, HFTerm.evalIn_var,
            Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte, fv, e',
            HFName.idx_ofNat]
          exact imp_congr_right fun _ ↦ exists_congr fun s' ↦ and_congr_right fun _ ↦
            forall_congr' fun m ↦
              ⟨fun h hm u u' hu ↦ h u u' hm hu, fun h u u' hm hu ↦ h hm u u' hu⟩⟩
  obtain ⟨s', hs', hs'_mem⟩ := IsOrdIn.strong_induction_of_definable hdef
    (fun b hb ih hb_sub ↦ by
      rcases hb.eq_zero_or_exists_succIn with rfl | ⟨m, _, rfl⟩
      · exact ⟨HFStructure.zero, isSeqIn_zero, fun p _ _ hpm _ ↦ False.elim (not_mem_zero p hpm)⟩
      · have hm_sub : subsetIn M m (succIn k) :=
          subsetIn_trans (eats_subsetIn_iff.1 (by simpa [succIn_def] using hb_sub)).1
            (subsetIn_refl _)
        have hm_mem : HFStructure.mem m (succIn k) :=
          ((subsetIn_def M _ _).1 hb_sub) m (mem_succIn_iff.2 (Or.inr rfl))
        obtain ⟨sm, hsm, hstepm⟩ := ih m (mem_succIn_iff.2 (Or.inr rfl)) hm_sub
        obtain ⟨um, um', hum, _⟩ := hstep m hm_mem
        refine ⟨HFStructure.eats sm (pairIn m um'), hsm.snoc _, fun q v v' hq hqv ↦ ?_⟩
        rcases mem_succIn_iff.1 hq with hqm | rfl
        · exact mem_eats_of_mem _ (hstepm q v v' hqm hqv)
        · obtain ⟨_, rfl⟩ := pairIn_inj.1 (hs.unique_val hqv hum)
          exact mem_eats_self _ _)
    hsd.1 (subsetIn_refl _)
  refine (isConstTermIn_def M x').2
    ⟨k, s', hs', hs'_mem k x x' (mem_succIn_iff.2 (Or.inr rfl)) hmem, fun m u' hm hu' ↦ ?_⟩
  obtain ⟨u, ua', hpu, hcase⟩ := hstep m hm
  obtain rfl : u' = ua' := hs'.unique_val hu' (hs'_mem m u ua' hm hpu)
  rcases hcase with ⟨_, rfl⟩ | ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁m, hm₂m, hsp₁, hsp₂, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨m₁, m₂, u₁', u₂', hm₁m, hm₂m,
      hs'_mem m₁ u₁ u₁' (hs_sub hm hm₁m) hsp₁,
      hs'_mem m₂ u₂ u₂' (hs_sub hm hm₂m) hsp₂, rfl⟩

private lemma isConstTermIn_not_isVarCodeIn {t : M} (ht : IsConstTermIn M t) :
    ¬ IsVarCodeIn M t := by
  obtain ⟨k, s, hs, hmem, hstep⟩ := (isConstTermIn_def M t).1 ht
  have hsd := (isSeqIn_def M s (succIn k)).1 hs
  let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
  let e : HFName → M := fun a ↦ if a.idx = 1 then succIn k else s
  have hdef : IsDefinablePred M (fun m ↦ HFStructure.mem m (succIn k) →
      ∀ u : M, HFStructure.mem (pairIn m u) s → ¬ IsVarCodeIn M u) :=
    (isDefinablePred_def M _).2
      ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 3)
        (.imp (.mem ((fv 0).pair (fv 3)) (fv 2)) (.neg (isVarCodeForm (fv 3))))),
      .ofNat 0, e, fun _ ↦ by
        simp [HFFormula.evalIn_imp, HFFormula.evalIn_mem, HFFormula.evalIn_all,
          HFFormula.evalIn_neg, evalIn_isVarCodeForm, HFTerm.evalIn_pair, HFTerm.evalIn_var,
          fv, e]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun m _ _ hm_mem u hpu hvc ↦ ?_)
    (hsd.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))) (mem_succIn_iff.2 (Or.inr rfl)) t hmem
  rcases hstep m u hm_mem hpu with rfl | ⟨_, _, _, _, _, _, _, _, rfl⟩
  · exact hvc.ne_zero rfl
  · exact not_isOrdIn_qEatsIn _ _ hvc.isOrdIn

/-- No output `x'` of `QRIn M x x'` is a variable code. -/
theorem QRIn.not_isVarCodeIn {x x' : M} (h : QRIn M x x') : ¬ IsVarCodeIn M x' :=
  isConstTermIn_not_isVarCodeIn h.isConstTermIn

/-- Any closed `HFTerm` satisfies `QRIn M (t.evalIn M e) ((quotTerm t).evalIn M e)`. -/
theorem qrIn_of_isClosed (e : HFName → M) {t : HFTerm} (ht : t.IsClosed) :
    QRIn M (t.evalIn M e) ((quotTerm t).evalIn M e) := by
  induction t with
  | zero => simpa using qrIn_zero
  | var i =>
    exfalso
    rw [HFTerm.isClosed_iff, HFTerm.supp_var] at ht
    exact Finset.notMem_empty i (ht ▸ Finset.mem_singleton_self i)
  | eats t₁ t₂ ih₁ ih₂ =>
    rw [HFTerm.isClosed_iff, HFTerm.supp_eats, Finset.union_eq_empty] at ht
    simpa [quotTerm_eats, evalIn_qEats] using
      (ih₁ ((HFTerm.isClosed_iff t₁).2 ht.1)).eats (ih₂ ((HFTerm.isClosed_iff t₂).2 ht.2))

/-- For every `x : HFSet`, `QRIn M` relates `x.toConstTerm.evalIn M e` to
`(quotTerm x.toConstTerm).evalIn M e`. -/
theorem qrIn_toConstTerm (e : HFName → M) (x : HFSet) :
    QRIn M ((x.toConstTerm).evalIn M e) ((quotTerm x.toConstTerm).evalIn M e) :=
  qrIn_of_isClosed e (HFSet.isClosed_toConstTerm x)

end QRTheory

/-- In the standard model `HFSet`, every pair `(x, x')` in `QRIn HFSet` comes from an actual
closed `HFTerm` `t` denoting `x` with `x' = (quotTerm t).evalIn HFSet defaultEnv`. -/
theorem qrIn_hfSet_denotes {x x' : HFSet} (h : QRIn HFSet x x') :
    ∃ t : HFTerm, t.IsClosed ∧ t.evalIn HFSet defaultEnv = x ∧
      x' = (quotTerm t).evalIn HFSet defaultEnv := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨n, rfl⟩ := HFSet.isOrd_iff_exists_ofNat.1 ((isOrdIn_hfSet k).1 hk.isOrdIn)
  induction n using Nat.strong_induction_on generalizing x x' with
  | ind n ih =>
    rcases hk.cases with ⟨rfl, rfl⟩ | ⟨k₁, k₂, x₁, x₂, x₁', x₂', hk₁, hk₂, hq₁, hq₂, rfl, rfl⟩
    · exact ⟨.zero, by simp, by simp, by simp⟩
    · obtain ⟨n₁, hn₁, rfl⟩ := HFSet.mem_ofNat_iff.1 hk₁
      obtain ⟨n₂, hn₂, rfl⟩ := HFSet.mem_ofNat_iff.1 hk₂
      obtain ⟨t₁, ht₁_cl, ht₁_ev, ht₁_q⟩ := ih n₁ hn₁ hq₁
      obtain ⟨t₂, ht₂_cl, ht₂_ev, ht₂_q⟩ := ih n₂ hn₂ hq₂
      refine ⟨.eats t₁ t₂, ?_, ?_, ?_⟩
      · rw [HFTerm.isClosed_iff, HFTerm.supp_eats, (HFTerm.isClosed_iff t₁).1 ht₁_cl,
          (HFTerm.isClosed_iff t₂).1 ht₂_cl, Finset.empty_union]
      · simp [HFTerm.evalIn_eats, ht₁_ev, ht₂_ev]
      · simp [quotTerm_eats, evalIn_qEats, ht₁_q, ht₂_q]

/-- Explicit multi-valuedness witness for `QRIn` in `HFSet` (`logic-paper.tex` lines 594–595,
680): `{0, 1} = (0 ◁ 0) ◁ succ 0 = (0 ◁ succ 0) ◁ 0` admits two distinct `QRIn` outputs. -/
theorem qrIn_multi_valued :
    ∃ x y₁ y₂ : HFSet, QRIn HFSet x y₁ ∧ QRIn HFSet x y₂ ∧ y₁ ≠ y₂ := by
  let t₁ : HFTerm := (HFTerm.zero.eats .zero).eats (HFTerm.zero.eats .zero)
  let t₂ : HFTerm := (HFTerm.zero.eats (HFTerm.zero.eats .zero)).eats .zero
  let x : HFSet := t₁.evalIn HFSet defaultEnv
  have ht₁_cl : t₁.IsClosed := by simp [t₁]
  have ht₂_cl : t₂.IsClosed := by simp [t₂]
  have hx₂ : t₂.evalIn HFSet defaultEnv = x := by
    simp only [x, t₁, t₂, HFTerm.evalIn_eats, HFTerm.evalIn_zero, hfStructure_zero_hfSet,
      hfStructure_eats_hfSet]
    have h := HFSet.eats_zero_eats_succ_zero_eq
    rw [HFSet.succ_def] at h
    exact h.symm
  have hne_tm : t₁ ≠ t₂ := by simp [t₁, t₂]
  refine ⟨x, (quotTerm t₁).evalIn HFSet defaultEnv, (quotTerm t₂).evalIn HFSet defaultEnv,
    qrIn_of_isClosed defaultEnv ht₁_cl, hx₂ ▸ qrIn_of_isClosed defaultEnv ht₂_cl, ?_⟩
  exact (evalIn_quotTerm_inj HFSet defaultEnv).not.2 hne_tm

/-! ### Part 3: Restricted Single-Valued Quotation Relation (`HQIn`, `hqForm`) -/

/-- Restricted quotation relation `HQIn M x x'` (Paulson's `H` relation) defined inductively on
`0`, ordinal successors `succIn`, and ordered pairs `pairIn`. -/
def HQIn (M : Type*) [HFStructure M] (x x' : M) : Prop :=
  ∃ k s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k (pairIn x x')) s ∧
    ∀ m : M, HFStructure.mem m (succIn k) →
      ∃ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s ∧
        ((u = HFStructure.zero ∧ u' = HFStructure.zero) ∨
         (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m ∧ IsOrdIn M u₁ ∧
           HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
           u = succIn u₁ ∧ u' = qSuccIn u₁') ∨
         (∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
           HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
           HFStructure.mem (pairIn m₂ (pairIn u₂ u₂')) s ∧
           u = pairIn u₁ u₂ ∧ u' = qPairIn u₁' u₂'))

theorem hqIn_def (M : Type*) [HFStructure M] (x x' : M) :
    HQIn M x x' ↔
      ∃ k s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k (pairIn x x')) s ∧
        ∀ m : M, HFStructure.mem m (succIn k) →
          ∃ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s ∧
            ((u = HFStructure.zero ∧ u' = HFStructure.zero) ∨
             (∃ m₁ u₁ u₁' : M, HFStructure.mem m₁ m ∧ IsOrdIn M u₁ ∧
               HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
               u = succIn u₁ ∧ u' = qSuccIn u₁') ∨
             (∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
               HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
               HFStructure.mem (pairIn m₂ (pairIn u₂ u₂')) s ∧
               u = pairIn u₁ u₂ ∧ u' = qPairIn u₁' u₂')) := Iff.rfl

/-- First-order $\Sigma$-formula expressing `HQIn` on `(tx, tx')`. -/
def hqForm (tx tx' : HFTerm) : HFFormula :=
  let av := tx.supp ∪ tx'.supp
  let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
  let vm := HFName.freshN av 3; let vu := HFName.freshN av 4
  let vu' := HFName.freshN av 5; let vm₁ := HFName.freshN av 6
  let vm₂ := HFName.freshN av 7; let vu₁ := HFName.freshN av 8
  let vu₂ := HFName.freshN av 9; let vu₁' := HFName.freshN av 10
  let vu₂' := HFName.freshN av 11
  .ex vk (.ex vs
    (.conj (isSeqForm (.var vs) (HFTerm.var vk).succ)
      (.conj (.mem ((HFTerm.var vk).pair (tx.pair tx')) (.var vs))
        (.all2 vm (HFTerm.var vk).succ (.ex vu (.ex vu'
          (.conj (.mem ((HFTerm.var vm).pair ((HFTerm.var vu).pair (.var vu'))) (.var vs))
            (.disj (.conj (.eq (.var vu) .zero) (.eq (.var vu') .zero))
              (.disj
                (.ex2 vm₁ (.var vm) (.ex vu₁ (.ex vu₁'
                  (.conj (isOrdForm (.var vu₁))
                    (.conj (.mem ((HFTerm.var vm₁).pair
                        ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                      (.conj (.eq (.var vu) (HFTerm.var vu₁).succ)
                        (.eq (.var vu') (qSucc (.var vu₁')))))))))
                (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm)
                  (.ex vu₁ (.ex vu₂ (.ex vu₁' (.ex vu₂'
                    (.conj (.mem ((HFTerm.var vm₁).pair
                        ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                      (.conj (.mem ((HFTerm.var vm₂).pair
                          ((HFTerm.var vu₂).pair (.var vu₂'))) (.var vs))
                        (.conj (.eq (.var vu) ((HFTerm.var vu₁).pair (.var vu₂)))
                          (.eq (.var vu') (qPair (.var vu₁') (.var vu₂')))))))))))))))))))))

theorem hqForm_def (tx tx' : HFTerm) :
    hqForm tx tx' =
      let av := tx.supp ∪ tx'.supp
      let vk := HFName.freshN av 1; let vs := HFName.freshN av 2
      let vm := HFName.freshN av 3; let vu := HFName.freshN av 4
      let vu' := HFName.freshN av 5; let vm₁ := HFName.freshN av 6
      let vm₂ := HFName.freshN av 7; let vu₁ := HFName.freshN av 8
      let vu₂ := HFName.freshN av 9; let vu₁' := HFName.freshN av 10
      let vu₂' := HFName.freshN av 11
      .ex vk (.ex vs
        (.conj (isSeqForm (.var vs) (HFTerm.var vk).succ)
          (.conj (.mem ((HFTerm.var vk).pair (tx.pair tx')) (.var vs))
            (.all2 vm (HFTerm.var vk).succ (.ex vu (.ex vu'
              (.conj (.mem ((HFTerm.var vm).pair ((HFTerm.var vu).pair (.var vu'))) (.var vs))
                (.disj (.conj (.eq (.var vu) .zero) (.eq (.var vu') .zero))
                  (.disj
                    (.ex2 vm₁ (.var vm) (.ex vu₁ (.ex vu₁'
                      (.conj (isOrdForm (.var vu₁))
                        (.conj (.mem ((HFTerm.var vm₁).pair
                            ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                          (.conj (.eq (.var vu) (HFTerm.var vu₁).succ)
                            (.eq (.var vu') (qSucc (.var vu₁')))))))))
                    (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm)
                      (.ex vu₁ (.ex vu₂ (.ex vu₁' (.ex vu₂'
                        (.conj (.mem ((HFTerm.var vm₁).pair
                            ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                          (.conj (.mem ((HFTerm.var vm₂).pair
                              ((HFTerm.var vu₂).pair (.var vu₂'))) (.var vs))
                            (.conj (.eq (.var vu) ((HFTerm.var vu₁).pair (.var vu₂)))
                              (.eq (.var vu')
                                (qPair (.var vu₁') (.var vu₂'))))))))))))))))))))) := by rfl

private def dbHQ (dtx dtx' : DBTerm) : DBFormula :=
  .ex (.ex (dbConj (dbSeq (.bvar 0) (dbSucc (.bvar 1)))
    (dbConj (.mem (dbPair (.bvar 1) (dbPair (shiftBVar 2 dtx) (shiftBVar 2 dtx'))) (.bvar 0))
      (dbAll2 (dbSucc (.bvar 2)) (.ex (.ex (dbConj
        (.mem (dbPair (.bvar 2) (dbPair (.bvar 1) (.bvar 0))) (.bvar 3))
        (.disj (dbConj (.eq (.bvar 1) .zero) (.eq (.bvar 0) .zero))
          (.disj
            (dbEx2 (.bvar 3) (.ex (.ex
              (dbConj (dbOrd (.bvar 1))
                (dbConj (.mem (dbPair (.bvar 2) (dbPair (.bvar 1) (.bvar 0))) (.bvar 6))
                  (dbConj (.eq (.bvar 4) (dbSucc (.bvar 1)))
                    (.eq (.bvar 3) (dbQSucc (.bvar 0)))))))))
            (dbEx2 (.bvar 3) (dbEx2 (.bvar 4) (.ex (.ex (.ex (.ex
              (dbConj (.mem (dbPair (.bvar 5) (dbPair (.bvar 3) (.bvar 1))) (.bvar 9))
                (dbConj (.mem (dbPair (.bvar 4) (dbPair (.bvar 2) (.bvar 0))) (.bvar 9))
                  (dbConj (.eq (.bvar 7) (dbPair (.bvar 3) (.bvar 2)))
                    (.eq (.bvar 6) (dbQPair (.bvar 1) (.bvar 0)))))))))))))))))))))

private lemma fvars_dbHQ (dtx dtx' : DBTerm) :
    (dbHQ dtx dtx').fvars = dtx.fvars ∪ dtx'.fvars := by
  ext a
  simp [dbHQ, fvars_dbSeq, fvars_dbOrd, fvars_shiftBVar, fvars_dbOfNat]

private lemma substFVar_dbHQ (dtx dtx' : DBTerm) (i : HFName) (x : HFTerm) :
    (dbHQ dtx dtx').substFVar i x = dbHQ (dtx.substFVar i x) (dtx'.substFVar i x) := by
  simp [dbHQ, substFVar_dbSeq, substFVar_dbOrd, substFVar_shiftBVar, substFVar_dbOfNat]

private lemma toDB_hqForm (tx tx' : HFTerm) :
    (hqForm tx tx').toDB = dbHQ (.ofHFTerm tx) (.ofHFTerm tx') := by
  rw [hqForm_def]
  simp [dbHQ, dbTerm_abst_freshN2_1, dbTerm_abst_freshN2_2, toDB_isOrdForm, toDB_isSeqForm,
    abst_dbSeq, abst_dbOrd, HFFormula.conj_def, HFFormula.all2_def, HFFormula.ex2_def,
    HFFormula.all_def, HFFormula.imp_def, HFTerm.pair_def, HFTerm.upair_def,
    HFTerm.singleton_def, HFTerm.succ_def, HFTerm.tuple3_def, qPair_def, qUpair_def,
    qSingleton_def, qSucc_def, qEats_def, dbOfNat, shiftBVar_ofHFTerm]

@[simp, grind =] theorem supp_hqForm (tx tx' : HFTerm) :
    (hqForm tx tx').supp = tx.supp ∪ tx'.supp := by
  rw [HFFormula.supp_def, toDB_hqForm, fvars_dbHQ]; simp

@[simp, grind =] theorem subst_hqForm (tx tx' : HFTerm) (i : HFName) (x : HFTerm) :
    (hqForm tx tx').subst i x = hqForm (tx.subst i x) (tx'.subst i x) := by
  ext
  rw [HFFormula.toDB_subst, toDB_hqForm, toDB_hqForm, substFVar_dbHQ]
  simp

section HQFormSemantics

variable {M : Type*} [HFStructure M] [IsHFModel M]

@[simp, grind =] theorem evalIn_hqForm (e : HFName → M) (tx tx' : HFTerm) :
    (hqForm tx tx').evalIn M e ↔ HQIn M (tx.evalIn M e) (tx'.evalIn M e) := by
  have htx : tx.supp ⊆ tx.supp ∪ tx'.supp := Finset.subset_union_left
  have htx' : tx'.supp ⊆ tx.supp ∪ tx'.supp := Finset.subset_union_right
  rw [hqForm_def, hqIn_def]
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isSeqForm, HFFormula.evalIn_mem,
    HFTerm.evalIn_pair, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var, Function.update_apply,
    HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte, evalIn_update_freshN _ htx,
    evalIn_update_freshN _ htx']
  refine exists_congr fun k ↦ exists_congr fun s ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp)]
  simp only [HFFormula.evalIn_ex, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var,
    Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦
    exists_congr fun u ↦ exists_congr fun u' ↦ ?_
  simp only [HFFormula.evalIn_conj, HFFormula.evalIn_disj, HFFormula.evalIn_mem,
    HFFormula.evalIn_eq, HFTerm.evalIn_zero, HFTerm.evalIn_pair, HFTerm.evalIn_var,
    Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
  refine and_congr_right fun _ ↦ or_congr_right (or_congr ?_ ?_)
  · simp only [HFFormula.evalIn_ex2, HFFormula.evalIn_ex, HFFormula.evalIn_conj,
      evalIn_isOrdForm, HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair,
      HFTerm.evalIn_succ_eq_succIn, evalIn_qSucc, HFTerm.evalIn_var, Function.update_apply,
      HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨fun ⟨m₁, hm₁, u₁, u₁', h⟩ ↦ ⟨m₁, u₁, u₁', hm₁, h⟩,
      fun ⟨m₁, u₁, u₁', hm₁, h⟩ ↦ ⟨m₁, hm₁, u₁, u₁', h⟩⟩
  · simp only [HFFormula.evalIn_ex2, HFFormula.evalIn_ex, HFFormula.evalIn_conj,
      HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair, evalIn_qPair,
      HFTerm.evalIn_var, Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
    exact ⟨fun ⟨m₁, hm₁, m₂, hm₂, u₁, u₂, u₁', u₂', h⟩ ↦ ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁, hm₂, h⟩,
      fun ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁, hm₂, h⟩ ↦ ⟨m₁, hm₁, m₂, hm₂, u₁, u₂, u₁', u₂', h⟩⟩

end HQFormSemantics

/-- `hqForm tx tx'` is a $\Sigma$-formula. -/
theorem isSigma_hqForm (extraAxiom : HFFormula) (tx tx' : HFTerm) :
    IsSigma extraAxiom (hqForm tx tx') := by
  rw [hqForm_def]
  refine IsSigma.ex _ (IsSigma.ex _ ((isSigma_isSeqForm extraAxiom _ _).conj
    ((isSigma_mem extraAxiom _ _).conj (IsSigma.all2 (by simp [HFName.freshN_inj])
      (IsSigma.ex _ (IsSigma.ex _
      ((isSigma_mem extraAxiom _ _).conj (((isSigma_eq extraAxiom _ _).conj
        (isSigma_eq extraAxiom _ _)).disj
          ((IsSigma.ex2 _ _ (IsSigma.ex _ (IsSigma.ex _ ((isSigma_isOrdForm extraAxiom _).conj
            ((isSigma_mem extraAxiom _ _).conj
              ((isSigma_eq extraAxiom _ _).conj (isSigma_eq extraAxiom _ _))))))).disj
            (IsSigma.ex2 _ _ (IsSigma.ex2 _ _ (IsSigma.ex _ (IsSigma.ex _ (IsSigma.ex _
              (IsSigma.ex _ ((isSigma_mem extraAxiom _ _).conj
                ((isSigma_mem extraAxiom _ _).conj
                  ((isSigma_eq extraAxiom _ _).conj
                    (isSigma_eq extraAxiom _ _)))))))))))))))))))

section HQTheory

variable {M : Type*} [HFStructure M] [IsHFModel M]

/-- Single-valuedness (functionality) of `HQIn` in any `IsHFModel M`. -/
theorem HQIn.unique {x y₁ y₂ : M} (h₁ : HQIn M x y₁) (h₂ : HQIn M x y₂) : y₁ = y₂ := by
  obtain ⟨k₁, s₁, hs₁, hmem₁, hstep₁⟩ := h₁
  obtain ⟨k₂, s₂, hs₂, hmem₂, hstep₂⟩ := h₂
  have hdef : IsDefinablePred M (fun m₁ ↦ HFStructure.mem m₁ (succIn k₁) →
      ∀ u u₁' : M, HFStructure.mem (pairIn m₁ (pairIn u u₁')) s₁ →
        ∀ m₂ : M, HFStructure.mem m₂ (succIn k₂) →
          ∀ u₂' : M, HFStructure.mem (pairIn m₂ (pairIn u u₂')) s₂ → u₁' = u₂') := by
    let e : HFName → M := fun a ↦
      match a.idx with | 1 => succIn k₁ | 2 => s₁ | 3 => succIn k₂ | _ => s₂
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 5) (.all (.ofNat 6)
      (.imp (.mem ((fv 0).pair ((fv 5).pair (fv 6))) (fv 2))
        (.all (.ofNat 7) (.imp (.mem (fv 7) (fv 3)) (.all (.ofNat 8)
          (.imp (.mem ((fv 7).pair ((fv 5).pair (fv 8))) (fv 4))
            (.eq (fv 6) (fv 8))))))))), .ofNat 0, e, fun z ↦ by
      simp [HFFormula.evalIn_imp, HFFormula.evalIn_mem, HFFormula.evalIn_all, HFFormula.evalIn_eq,
        HFTerm.evalIn_pair, HFTerm.evalIn_var, fv, e]⟩
  have hs₁d := (isSeqIn_def M s₁ (succIn k₁)).1 hs₁
  have hs₂d := (isSeqIn_def M s₂ (succIn k₂)).1 hs₂
  have hs₁_sub : ∀ {a b : M}, HFStructure.mem a (succIn k₁) →
      HFStructure.mem b a → HFStructure.mem b (succIn k₁) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 _ ha) _ hb
  have hs₂_sub : ∀ {a b : M}, HFStructure.mem a (succIn k₂) →
      HFStructure.mem b a → HFStructure.mem b (succIn k₂) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 _ ha) _ hb
  have hagree : ∀ m₁ : M, IsOrdIn M m₁ → HFStructure.mem m₁ (succIn k₁) →
      ∀ u u₁' : M, HFStructure.mem (pairIn m₁ (pairIn u u₁')) s₁ →
        ∀ m₂ : M, HFStructure.mem m₂ (succIn k₂) →
          ∀ u₂' : M, HFStructure.mem (pairIn m₂ (pairIn u u₂')) s₂ → u₁' = u₂' :=
    fun m₁ hm₁ ↦ IsOrdIn.strong_induction_of_definable hdef
      (fun m₁ _ ih hm₁_mem u u₁' hp₁ m₂ hm₂_mem u₂' hp₂ ↦ by
        obtain ⟨ua, ua', hpa, hca⟩ := hstep₁ m₁ hm₁_mem
        obtain ⟨ub, ub', hpb, hcb⟩ := hstep₂ m₂ hm₂_mem
        obtain ⟨rfl, rfl⟩ := pairIn_inj.1 (hs₁.unique_val hp₁ hpa)
        obtain ⟨rfl, rfl⟩ := pairIn_inj.1 (hs₂.unique_val hp₂ hpb)
        rcases hca with ⟨rfl, rfl⟩ | ⟨p₁, a₁, a₁', hp₁m, ha₁, hsp₁, rfl, rfl⟩ |
          ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁m, hp₂m, hsp₁, hsp₂, rfl, rfl⟩
        · rcases hcb with ⟨_, rfl⟩ | ⟨_, b₁, _, _, _, _, h0, _⟩ |
            ⟨_, _, b₁, b₂, _, _, _, _, _, _, h0, _⟩
          · rfl
          · exact absurd h0.symm (succIn_ne_zero b₁)
          · exact absurd h0.symm (pairIn_ne_zero b₁ b₂)
        · rcases hcb with ⟨h0, _⟩ | ⟨q₁, b₁, b₁', hq₁m, _, hsq₁, hsu, rfl⟩ |
            ⟨_, _, b₁, b₂, _, _, _, _, _, _, hp, _⟩
          · exact absurd h0 (succIn_ne_zero a₁)
          · obtain rfl : a₁ = b₁ := succIn_inj.1 hsu
            rw [ih p₁ hp₁m (hs₁_sub hm₁_mem hp₁m) a₁ a₁' hsp₁ q₁
              (hs₂_sub hm₂_mem hq₁m) b₁' hsq₁]
          · exact absurd (hp ▸ ha₁.succIn) (not_isOrdIn_pairIn b₁ b₂)
        · rcases hcb with ⟨h0, _⟩ | ⟨_, b₁, _, _, hb₁, _, hs, _⟩ |
            ⟨q₁, q₂, b₁, b₂, b₁', b₂', hq₁m, hq₂m, hsq₁, hsq₂, hp, rfl⟩
          · exact absurd h0 (pairIn_ne_zero a₁ a₂)
          · exact absurd (hs.symm ▸ hb₁.succIn) (not_isOrdIn_pairIn a₁ a₂)
          · obtain ⟨rfl, rfl⟩ := pairIn_inj.1 hp
            have e₁ := ih p₁ hp₁m (hs₁_sub hm₁_mem hp₁m) a₁ a₁' hsp₁ q₁
              (hs₂_sub hm₂_mem hq₁m) b₁' hsq₁
            have e₂ := ih p₂ hp₂m (hs₁_sub hm₁_mem hp₂m) a₂ a₂' hsp₂ q₂
              (hs₂_sub hm₂_mem hq₂m) b₂' hsq₂
            rw [e₁, e₂]) hm₁
  exact hagree k₁ (hs₁d.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))) (mem_succIn_iff.2 (Or.inr rfl))
    x y₁ hmem₁ k₂ (mem_succIn_iff.2 (Or.inr rfl)) y₂ hmem₂

/-- Base case of `HQIn`: `HQIn M 0 0`. -/
theorem HQIn.zero : HQIn M HFStructure.zero HFStructure.zero := by
  refine ⟨HFStructure.zero,
    singletonIn (pairIn HFStructure.zero (pairIn HFStructure.zero HFStructure.zero)),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl, fun m hm ↦ ?_⟩
  obtain rfl : m = HFStructure.zero :=
    (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id
  exact ⟨HFStructure.zero, HFStructure.zero, mem_singletonIn_iff.2 rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- Successor step of `HQIn`: for any internal ordinal `u`, `HQIn M u u'` implies
`HQIn M (succIn u) (qSuccIn u')`. -/
theorem HQIn.succ {u u' : M} (hu : IsOrdIn M u) (h : HQIn M u u') :
    HQIn M (succIn u) (qSuccIn u') := by
  obtain ⟨k, s, hs, hmem, hstep⟩ := h
  refine ⟨succIn k, HFStructure.eats s (pairIn (succIn k) (pairIn (succIn u) (qSuccIn u'))),
    hs.snoc _, mem_eats_self _ _, fun m hm ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmk | rfl
  · obtain ⟨v, v', hpv, hcase⟩ := hstep m hmk
    refine ⟨v, v', mem_eats_of_mem _ hpv, ?_⟩
    rcases hcase with h0 | ⟨m₁, u₁, u₁', hm₁m, hu₁, hsm₁, rfl, rfl⟩ |
      ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁m, hm₂m, hsm₁, hsm₂, rfl, rfl⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl ⟨m₁, u₁, u₁', hm₁m, hu₁, mem_eats_of_mem _ hsm₁, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁m, hm₂m,
        mem_eats_of_mem _ hsm₁, mem_eats_of_mem _ hsm₂, rfl, rfl⟩)
  · exact ⟨succIn u, qSuccIn u', mem_eats_self _ _, Or.inr (Or.inl
      ⟨k, u, u', mem_succIn_iff.2 (Or.inr rfl), hu, mem_eats_of_mem _ hmem, rfl, rfl⟩)⟩

/-- Ordered-pair step of `HQIn`: `HQIn M u₁ u₁'` and `HQIn M u₂ u₂'` imply
`HQIn M (pairIn u₁ u₂) (qPairIn u₁' u₂')`. -/
theorem HQIn.pair {u₁ u₂ u₁' u₂' : M} (h₁ : HQIn M u₁ u₁') (h₂ : HQIn M u₂ u₂') :
    HQIn M (pairIn u₁ u₂) (qPairIn u₁' u₂') := by
  obtain ⟨k₁, s₁, hs₁, hmem₁, hstep₁⟩ := h₁
  obtain ⟨k₂, s₂, hs₂, hmem₂, hstep₂⟩ := h₂
  obtain ⟨s₁₂, sum, hadd, hs₁₂, hleft, hright⟩ := exists_seq_concat hs₁ hs₂
  have hs₁d := (isSeqIn_def M s₁ (succIn k₁)).1 hs₁
  have hs₂d := (isSeqIn_def M s₂ (succIn k₂)).1 hs₂
  have hk₂_ord : IsOrdIn M k₂ := hs₂d.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))
  obtain ⟨m₂, hm₂_add⟩ := exists_ordAddIn hs₁d.1 hk₂_ord
  have hm₂_mem : HFStructure.mem m₂ sum := hadd.lt_right hm₂_add (mem_succIn_iff.2 (Or.inr rfl))
  have hk₁_mem : HFStructure.mem k₁ (succIn k₁) := mem_succIn_iff.2 (Or.inr rfl)
  refine ⟨sum, HFStructure.eats s₁₂ (pairIn sum (pairIn (pairIn u₁ u₂) (qPairIn u₁' u₂'))),
    hs₁₂.snoc _, mem_eats_self _ _, fun m hm ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmsum | hmeq
  · rcases seq_of_ordAddIn_cases hadd hmsum with hm₁ | ⟨j, hj, hjm⟩
    · obtain ⟨v, v', hpv, hcase⟩ := hstep₁ m hm₁
      refine ⟨v, v', mem_eats_of_mem _ ((hleft m hm₁ (pairIn v v')).2 hpv), ?_⟩
      rcases hcase with h0 | ⟨m₁, a₁, a₁', hm₁m, ha₁, hsm₁, rfl, rfl⟩ |
        ⟨m₁, m₂', a₁, a₂, a₁', a₂', hm₁m, hm₂m, hsm₁, hsm₂, rfl, rfl⟩
      · exact Or.inl h0
      · have hm₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) m₁ hm₁m
        exact Or.inr (Or.inl ⟨m₁, a₁, a₁', hm₁m, ha₁,
          mem_eats_of_mem _ ((hleft m₁ hm₁s _).2 hsm₁), rfl, rfl⟩)
      · have hm₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) m₁ hm₁m
        have hm₂s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) m₂' hm₂m
        exact Or.inr (Or.inr ⟨m₁, m₂', a₁, a₂, a₁', a₂', hm₁m, hm₂m,
          mem_eats_of_mem _ ((hleft m₁ hm₁s _).2 hsm₁),
          mem_eats_of_mem _ ((hleft m₂' hm₂s _).2 hsm₂), rfl, rfl⟩)
    · obtain ⟨v, v', hpv, hcase⟩ := hstep₂ j hj
      refine ⟨v, v', mem_eats_of_mem _ ((hright j hj m (pairIn v v') hjm).2 hpv), ?_⟩
      rcases hcase with h0 | ⟨m₁, a₁, a₁', hm₁m, ha₁, hsm₁, rfl, rfl⟩ |
        ⟨m₁, m₂', a₁, a₂, a₁', a₂', hm₁m, hm₂m, hsm₁, hsm₂, rfl, rfl⟩
      · exact Or.inl h0
      · have hm₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) m₁ hm₁m
        obtain ⟨q₁, hq₁_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hm₁s)
        exact Or.inr (Or.inl ⟨q₁, a₁, a₁', hjm.lt_right hq₁_add hm₁m, ha₁,
          mem_eats_of_mem _ ((hright m₁ hm₁s q₁ _ hq₁_add).2 hsm₁), rfl, rfl⟩)
      · have hm₁s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) m₁ hm₁m
        have hm₂s := (subsetIn_def M _ _).1
          ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) m₂' hm₂m
        obtain ⟨q₁, hq₁_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hm₁s)
        obtain ⟨q₂, hq₂_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hm₂s)
        exact Or.inr (Or.inr ⟨q₁, q₂, a₁, a₂, a₁', a₂',
          hjm.lt_right hq₁_add hm₁m, hjm.lt_right hq₂_add hm₂m,
          mem_eats_of_mem _ ((hright m₁ hm₁s q₁ _ hq₁_add).2 hsm₁),
          mem_eats_of_mem _ ((hright m₂' hm₂s q₂ _ hq₂_add).2 hsm₂), rfl, rfl⟩)
  · rw [hmeq]
    have hk₁_sum : HFStructure.mem k₁ sum := by
      have hz0 : HFStructure.mem HFStructure.zero (succIn k₂) :=
        ((isOrdIn_zero.subsetIn_iff_mem_or_eq hs₂d.1).1 (zero_subsetIn _)).resolve_right
          (succIn_ne_zero k₂).symm
      have hsuc : HFStructure.mem (succIn k₁) sum := hadd.lt_right (ordAddIn_zero hs₁d.1) hz0
      exact (subsetIn_def M _ _).1
        ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hadd.isOrdIn_sum).1 (succIn k₁) hsuc)
        k₁ hk₁_mem
    exact ⟨pairIn u₁ u₂, qPairIn u₁' u₂', mem_eats_self _ _, Or.inr (Or.inr ⟨k₁, m₂, u₁, u₂, u₁',
      u₂', hk₁_sum, hm₂_mem, mem_eats_of_mem _ ((hleft k₁ hk₁_mem _).2 hmem₁),
      mem_eats_of_mem _ ((hright k₂ (mem_succIn_iff.2 (Or.inr rfl)) m₂ _ hm₂_add).2 hmem₂),
      rfl, rfl⟩)⟩

/-- Ordered-triple step of `HQIn`. -/
theorem HQIn.tuple3 {u₁ u₂ u₃ u₁' u₂' u₃' : M}
    (h₁ : HQIn M u₁ u₁') (h₂ : HQIn M u₂ u₂') (h₃ : HQIn M u₃ u₃') :
    HQIn M (tuple3In u₁ u₂ u₃) (qTuple3In u₁' u₂' u₃') := by
  rw [tuple3In_def, qTuple3In_def]
  exact h₁.pair (h₂.pair h₃)

/-- `HQIn` agrees with canonical numeral quoting `(quotTerm (.ofNat n)).evalIn M e`. -/
theorem HQIn.ofNat (e : HFName → M) (n : ℕ) :
    HQIn M (ofNatIn M n) ((quotTerm (.ofNat n)).evalIn M e) := by
  induction n with
  | zero => simpa using HQIn.zero
  | succ n ih =>
    rw [ofNatIn_succ, quotTerm_ofNat, evalIn_qSucc]
    exact ih.succ (isOrdIn_ofNatIn n)

/-- Soundness of `HQIn` into `QRIn`: every restricted quotation pair `(x, x')` satisfies
`QRIn M x x'`. -/
theorem HQIn.qrIn {x x' : M} (h : HQIn M x x') : QRIn M x x' := by
  obtain ⟨k, s, hs, hmem, hstep⟩ := h
  have hsd := (isSeqIn_def M s (succIn k)).1 hs
  have hs_sub : ∀ {a b : M}, HFStructure.mem a (succIn k) →
      HFStructure.mem b a → HFStructure.mem b (succIn k) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hsd.1).1 _ ha) _ hb
  let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
  let e : HFName → M := fun a ↦ if a.idx = 1 then succIn k else s
  have hdef : IsDefinablePred M (fun m ↦ HFStructure.mem m (succIn k) →
      ∀ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s → QRIn M u u') :=
    (isDefinablePred_def M _).2
      ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 3) (.all (.ofNat 4)
        (.imp (.mem ((fv 0).pair ((fv 3).pair (fv 4))) (fv 2)) (qrForm (fv 3) (fv 4))))),
      .ofNat 0, e, fun _ ↦ by
        simp [HFFormula.evalIn_imp, HFFormula.evalIn_mem, HFFormula.evalIn_all,
          evalIn_qrForm, HFTerm.evalIn_pair, HFTerm.evalIn_var, fv, e]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun m _ ih hm u u' hpu ↦ ?_)
    (hsd.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))) (mem_succIn_iff.2 (Or.inr rfl)) x x' hmem
  obtain ⟨ua, ua', hpua, hcase⟩ := hstep m hm
  obtain ⟨rfl, rfl⟩ := pairIn_inj.1 (hs.unique_val hpu hpua)
  rcases hcase with ⟨rfl, rfl⟩ | ⟨m₁, u₁, u₁', hm₁m, _, hsp₁, rfl, rfl⟩ |
    ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁m, hm₂m, hsp₁, hsp₂, rfl, rfl⟩
  · exact qrIn_zero
  · have h₁ := ih m₁ hm₁m (hs_sub hm hm₁m) u₁ u₁' hsp₁
    rw [succIn_def, qSuccIn_def]
    exact h₁.eats h₁
  · have h₁ := ih m₁ hm₁m (hs_sub hm hm₁m) u₁ u₁' hsp₁
    have h₂ := ih m₂ hm₂m (hs_sub hm hm₂m) u₂ u₂' hsp₂
    have hsing : QRIn M (singletonIn u₁) (qEatsIn HFStructure.zero u₁') := by
      rw [singletonIn_def]; exact qrIn_zero.eats h₁
    have hsing₂ : QRIn M (singletonIn (singletonIn u₁))
        (qEatsIn HFStructure.zero (qEatsIn HFStructure.zero u₁')) := by
      rw [singletonIn_def]; exact qrIn_zero.eats hsing
    have hup : QRIn M (upairIn u₁ u₂) (qEatsIn (qEatsIn HFStructure.zero u₁') u₂') := by
      rw [upairIn_def]; exact hsing.eats h₂
    rw [pairIn_def, upairIn_def, qPairIn_def, qUpairIn_def, qSingletonIn_def, qSingletonIn_def,
      qUpairIn_def, qSingletonIn_def]
    exact hsing₂.eats hup

/-- Every output `x'` of `HQIn M x x'` is a constant-term code. -/
theorem HQIn.isConstTermIn {x x' : M} (h : HQIn M x x') : IsConstTermIn M x' :=
  h.qrIn.isConstTermIn

/-- No output `x'` of `HQIn M x x'` is a variable code. -/
theorem HQIn.not_isVarCodeIn {x x' : M} (h : HQIn M x x') : ¬ IsVarCodeIn M x' :=
  h.qrIn.not_isVarCodeIn

/-- Exact coding agreement of `HQIn` on closed de Bruijn term codes `vquotDBTerm ∅ dt`. -/
theorem hqIn_vquotDBTerm (e : HFName → M) (dt : DBTerm) :
    HQIn M ((vquotDBTerm ∅ dt).evalIn M e) ((quotTerm (vquotDBTerm ∅ dt)).evalIn M e) := by
  induction dt with
  | zero => simpa using HQIn.zero
  | fvar i =>
    simp only [vquotDBTerm_fvar, Finset.notMem_empty, ↓reduceIte, HFTerm.evalIn_ofNat]
    exact HQIn.ofNat e (i.idx + 1)
  | bvar n =>
    rw [vquotDBTerm_bvar, qBVar_def, HFTerm.evalIn_pair, HFTerm.evalIn_zero, HFTerm.evalIn_ofNat,
      quotTerm_pair, quotTerm_zero, evalIn_qPair, HFTerm.evalIn_zero]
    exact HQIn.zero.pair (HQIn.ofNat e n)
  | eats t₁ t₂ ih₁ ih₂ =>
    rw [vquotDBTerm_eats, qEats_def, HFTerm.evalIn_tuple3, HFTerm.evalIn_ofNat, quotTerm_tuple3,
      evalIn_qTuple3]
    exact (HQIn.ofNat e 1).tuple3 ih₁ ih₂

/-- Exact coding agreement of `HQIn` on quoted terms `quotTerm t`. -/
theorem hqIn_quotTerm (e : HFName → M) (t : HFTerm) :
    HQIn M ((quotTerm t).evalIn M e) ((quotTerm (quotTerm t)).evalIn M e) := by
  rw [quotTerm_def, vquotTerm_def]
  exact hqIn_vquotDBTerm e (.ofHFTerm t)

/-- Exact coding agreement of `HQIn` on closed de Bruijn formula codes `vquotDBFormula ∅ φ`. -/
theorem hqIn_vquotDBFormula (e : HFName → M) (φ : DBFormula) :
    HQIn M ((vquotDBFormula ∅ φ).evalIn M e) ((quotTerm (vquotDBFormula ∅ φ)).evalIn M e) := by
  induction φ with
  | mem t₁ t₂ =>
    rw [vquotDBFormula_mem, qMem_def, HFTerm.evalIn_tuple3, HFTerm.evalIn_ofNat, quotTerm_tuple3,
      evalIn_qTuple3]
    exact (HQIn.ofNat e 2).tuple3 (hqIn_vquotDBTerm e t₁) (hqIn_vquotDBTerm e t₂)
  | eq t₁ t₂ =>
    rw [vquotDBFormula_eq, qEq_def, HFTerm.evalIn_tuple3, HFTerm.evalIn_ofNat, quotTerm_tuple3,
      evalIn_qTuple3]
    exact (HQIn.ofNat e 3).tuple3 (hqIn_vquotDBTerm e t₁) (hqIn_vquotDBTerm e t₂)
  | disj _ _ ih₁ ih₂ =>
    rw [vquotDBFormula_disj, qDisj_def, HFTerm.evalIn_tuple3, HFTerm.evalIn_ofNat, quotTerm_tuple3,
      evalIn_qTuple3]
    exact (HQIn.ofNat e 4).tuple3 ih₁ ih₂
  | neg _ ih =>
    rw [vquotDBFormula_neg, qNeg_def, HFTerm.evalIn_pair, HFTerm.evalIn_ofNat, quotTerm_pair,
      evalIn_qPair]
    exact (HQIn.ofNat e 5).pair ih
  | ex _ ih =>
    rw [vquotDBFormula_ex, qEx_def, HFTerm.evalIn_pair, HFTerm.evalIn_ofNat, quotTerm_pair,
      evalIn_qPair]
    exact (HQIn.ofNat e 6).pair ih

/-- Exact coding agreement of `HQIn` on quoted formulas `quotFm A`. -/
theorem hqIn_quotFm (e : HFName → M) (A : HFFormula) :
    HQIn M ((quotFm A).evalIn M e) ((quotTerm (quotFm A)).evalIn M e) := by
  rw [quotFm_def, vquotFm_def]
  exact hqIn_vquotDBFormula e A.toDB

/-- Single-valuedness of `hqForm` derivable in `HFThm`. -/
theorem hqForm_unique_hfthm (extraAxiom : HFFormula) (tx ty₁ ty₂ : HFTerm) :
    HFThm extraAxiom {hqForm tx ty₁, hqForm tx ty₂} (.eq ty₁ ty₂) := by
  have h : HFThm extraAxiom ∅ ((hqForm tx ty₂).imp ((hqForm tx ty₁).imp (.eq ty₁ ty₂))) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, evalIn_hqForm, HFFormula.evalIn_eq]
    exact fun h₂ h₁ ↦ h₁.unique h₂
  exact HFThm.undeduction ((HFThm.undeduction h).mono fun _ hx ↦ by simpa using hx)

/-- Implication from `qrForm tx tx'` to `isConstTermForm tx'` derivable in `HFThm`. -/
theorem qrForm_imp_isConstTermForm_hfthm (extraAxiom : HFFormula) (tx tx' : HFTerm) :
    HFThm extraAxiom {qrForm tx tx'} (isConstTermForm tx') := by
  refine (HFThm.undeduction (HFThm.complete fun M _ _ _ e ↦ ?_)).mono fun _ hx ↦ by
    simpa using hx
  simp only [HFFormula.evalIn_imp, evalIn_qrForm, evalIn_isConstTermForm]
  exact QRIn.isConstTermIn

/-- Implication from `hqForm tx tx'` to `qrForm tx tx'` derivable in `HFThm`. -/
theorem hqForm_imp_qrForm_hfthm (extraAxiom : HFFormula) (tx tx' : HFTerm) :
    HFThm extraAxiom {hqForm tx tx'} (qrForm tx tx') := by
  refine (HFThm.undeduction (HFThm.complete fun M _ _ _ e ↦ ?_)).mono fun _ hx ↦ by
    simpa using hx
  simp only [HFFormula.evalIn_imp, evalIn_hqForm, evalIn_qrForm]
  exact HQIn.qrIn

end HQTheory

end Papers.arxiv_2104_14260
