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

public import Papers.arxiv_2104_14260.Completeness
public import Papers.arxiv_2104_14260.SyntaxCoding

/-!
# Coded Term Substitution (`SubstTermIn`, `substTermForm`) and Capture Counterexample

Formalizes the semantic and first-order coding predicates for term-level substitution
(`SubstTermIn`, `substTermForm`), single-valuedness (`SubstTermIn.unique`,
`substTermForm_unique_hfthm`), constancy on constant-term codes (`IsConstTermIn.not_isVarCodeIn`,
`SubstTermIn.eq_of_isConstTermIn`, `substTermForm_const_hfthm`), exact agreement with
`vquotDBTerm` and `quotTerm` (`substTermIn_vquotDBTerm_quotTerm`, `substTermIn_quotTerm`,
`substTermIn_vquotDBTerm_var`), and Paulson's Section 6 pseudo-function capture counterexample
(`sec6_capture_counterexample`).

## Main declarations

* `Papers.arxiv_2104_14260.SubstTermIn`, `Papers.arxiv_2104_14260.substTermForm`:
  semantic and first-order coded substitution predicates on terms.
* `Papers.arxiv_2104_14260.SubstTermIn.unique`,
  `Papers.arxiv_2104_14260.substTermForm_unique_hfthm`:
  single-valuedness of coded term substitution in any `IsHFModel` and inside `HFThm`.
* `Papers.arxiv_2104_14260.IsConstTermIn.not_isVarCodeIn`,
  `Papers.arxiv_2104_14260.SubstTermIn.eq_of_isConstTermIn`,
  `Papers.arxiv_2104_14260.substTermForm_const_hfthm`:
  constant terms contain no variable codes and are invariant under coded substitution.
* `Papers.arxiv_2104_14260.substTermIn_vquotDBTerm_quotTerm`,
  `Papers.arxiv_2104_14260.substTermIn_quotTerm`,
  `Papers.arxiv_2104_14260.substTermIn_vquotDBTerm_var`:
  exact agreement of `SubstTermIn` with `DBTerm.substFVar`, `HFTerm.subst`, and pseudo-coding.
* `Papers.arxiv_2104_14260.sec6_capture_counterexample`:
  explicit `HFSet` counterexample showing why leaving unguarded variables free under pseudo-coding
  allows variable capture when `x = ⌜y⌝`.

## Source correspondence

* `logic-paper.tex`:
  - Section 4 (``, lines 430–474): coded term substitution.
  - Section 6 (``, lines 621–665): constancy on constant terms and pseudo-function
    capture counterexample.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Internal `DBTerm`, Evaluation, and Sequence Helpers -/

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
    (dbSeq ds dtk).abst i d = dbSeq (ds.abst i d) (dtk.abst i d) := by simp [dbSeq, Nat.add_assoc]
@[simp] private lemma substFVar_dbSeq (ds dtk : DBTerm) (i : HFName) (x : HFTerm) :
    (dbSeq ds dtk).substFVar i x = dbSeq (ds.substFVar i x) (dtk.substFVar i x) := by simp [dbSeq]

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
    have : idx = 0 := by simp only [dbTermSubterms, List.length_singleton] at hlt; omega
    subst this; exact Or.inl rfl
  | fvar i =>
    intro idx hlt
    have : idx = 0 := by simp only [dbTermSubterms, List.length_singleton] at hlt; omega
    subst this; exact Or.inr (Or.inl ⟨i, rfl⟩)
  | bvar k =>
    intro idx hlt
    have : idx = 0 := by simp only [dbTermSubterms, List.length_singleton] at hlt; omega
    subst this; exact Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))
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
        rw [show (dbTermSubterms (.eats t₁ t₂))[idx]? = (l₁ ++ l₂ ++ [t₁.eats t₂])[idx]? from rfl,
          hgetM idx (Nat.le_of_not_lt h₁) h₂]
        rcases ih₂ (idx - l₁.length) (by omega) with h0 | hv | hb | ⟨i₁, hi₁, i₂, hi₂, heq⟩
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
          rw [show l₁.length + l₂.length = (l₁ ++ l₂).length by simp,
            List.getElem?_append_right (Nat.le_refl _)]
          simp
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
          hgetM (l₁.length + (l₂.length - 1)) (by omega) (by omega),
          show l₁.length + (l₂.length - 1) - l₁.length = l₂.length - 1 by omega, hlast₂]

end InternalHelpers

/-! ### Part 1: Coded Term Substitution (`SubstTermIn`, `substTermForm`) -/

/-- Semantic coded term-substitution relation `SubstTermIn M v x t t'`: replacing free
variable code `v` by `x` inside coded term `t` yields `t'`. -/
def SubstTermIn (M : Type*) [HFStructure M] (v x t t' : M) : Prop :=
  ∃ n s : M, IsSeqIn M s (succIn n) ∧ HFStructure.mem (pairIn n (pairIn t t')) s ∧
    ∀ m : M, HFStructure.mem m (succIn n) →
      ∃ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s ∧
        ((u = HFStructure.zero ∧ u' = HFStructure.zero) ∨
         (IsVarCodeIn M u ∧ u = v ∧ u' = x) ∨
         (IsVarCodeIn M u ∧ u ≠ v ∧ u' = u) ∨
         (∃ j : M, IsOrdIn M j ∧ u = qBVarIn j ∧ u' = qBVarIn j) ∨
         (∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
           HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
           HFStructure.mem (pairIn m₂ (pairIn u₂ u₂')) s ∧
           u = qEatsIn u₁ u₂ ∧ u' = qEatsIn u₁' u₂'))

theorem substTermIn_def (M : Type*) [HFStructure M] (v x t t' : M) :
    SubstTermIn M v x t t' ↔
      ∃ n s : M, IsSeqIn M s (succIn n) ∧ HFStructure.mem (pairIn n (pairIn t t')) s ∧
        ∀ m : M, HFStructure.mem m (succIn n) →
          ∃ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s ∧
            ((u = HFStructure.zero ∧ u' = HFStructure.zero) ∨
             (IsVarCodeIn M u ∧ u = v ∧ u' = x) ∨
             (IsVarCodeIn M u ∧ u ≠ v ∧ u' = u) ∨
             (∃ j : M, IsOrdIn M j ∧ u = qBVarIn j ∧ u' = qBVarIn j) ∨
             (∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
               HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
               HFStructure.mem (pairIn m₂ (pairIn u₂ u₂')) s ∧
               u = qEatsIn u₁ u₂ ∧ u' = qEatsIn u₁' u₂')) := Iff.rfl

/-- First-order formula expressing `SubstTermIn` on `(tv, tx, tt, tt')`. -/
def substTermForm (tv tx tt tt' : HFTerm) : HFFormula :=
  let av := tv.supp ∪ tx.supp ∪ tt.supp ∪ tt'.supp
  let vn := HFName.freshN av 1; let vs := HFName.freshN av 2
  let vm := HFName.freshN av 3; let vu := HFName.freshN av 4
  let vu' := HFName.freshN av 5; let vj := HFName.freshN av 6
  let vm₁ := HFName.freshN av 7; let vm₂ := HFName.freshN av 8
  let vu₁ := HFName.freshN av 9; let vu₂ := HFName.freshN av 10
  let vu₁' := HFName.freshN av 11; let vu₂' := HFName.freshN av 12
  .ex vn (.ex vs
    (.conj (isSeqForm (.var vs) (HFTerm.var vn).succ)
      (.conj (.mem ((HFTerm.var vn).pair (tt.pair tt')) (.var vs))
        (.all2 vm (HFTerm.var vn).succ (.ex vu (.ex vu'
          (.conj (.mem ((HFTerm.var vm).pair ((HFTerm.var vu).pair (.var vu'))) (.var vs))
            (.disj (.conj (.eq (.var vu) .zero) (.eq (.var vu') .zero))
              (.disj (.conj (isVarCodeForm (.var vu))
                  (.conj (.eq (.var vu) tv) (.eq (.var vu') tx)))
                (.disj (.conj (isVarCodeForm (.var vu))
                    (.conj (.neg (.eq (.var vu) tv)) (.eq (.var vu') (.var vu))))
                  (.disj (.ex vj (.conj (isOrdForm (.var vj))
                      (.conj (.eq (.var vu) (qBVar (.var vj)))
                        (.eq (.var vu') (qBVar (.var vj))))))
                    (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm)
                      (.ex vu₁ (.ex vu₂ (.ex vu₁' (.ex vu₂'
                        (.conj (.mem ((HFTerm.var vm₁).pair
                            ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                          (.conj (.mem ((HFTerm.var vm₂).pair
                              ((HFTerm.var vu₂).pair (.var vu₂'))) (.var vs))
                            (.conj (.eq (.var vu) (qEats (.var vu₁) (.var vu₂)))
                              (.eq (.var vu') (qEats (.var vu₁') (.var vu₂')))))))))))))))))))))))

theorem substTermForm_def (tv tx tt tt' : HFTerm) :
    substTermForm tv tx tt tt' =
      let av := tv.supp ∪ tx.supp ∪ tt.supp ∪ tt'.supp
      let vn := HFName.freshN av 1; let vs := HFName.freshN av 2
      let vm := HFName.freshN av 3; let vu := HFName.freshN av 4
      let vu' := HFName.freshN av 5; let vj := HFName.freshN av 6
      let vm₁ := HFName.freshN av 7; let vm₂ := HFName.freshN av 8
      let vu₁ := HFName.freshN av 9; let vu₂ := HFName.freshN av 10
      let vu₁' := HFName.freshN av 11; let vu₂' := HFName.freshN av 12
      .ex vn (.ex vs
        (.conj (isSeqForm (.var vs) (HFTerm.var vn).succ)
          (.conj (.mem ((HFTerm.var vn).pair (tt.pair tt')) (.var vs))
            (.all2 vm (HFTerm.var vn).succ (.ex vu (.ex vu'
              (.conj (.mem ((HFTerm.var vm).pair ((HFTerm.var vu).pair (.var vu'))) (.var vs))
                (.disj (.conj (.eq (.var vu) .zero) (.eq (.var vu') .zero))
                  (.disj (.conj (isVarCodeForm (.var vu))
                      (.conj (.eq (.var vu) tv) (.eq (.var vu') tx)))
                    (.disj (.conj (isVarCodeForm (.var vu))
                        (.conj (.neg (.eq (.var vu) tv)) (.eq (.var vu') (.var vu))))
                      (.disj (.ex vj (.conj (isOrdForm (.var vj))
                          (.conj (.eq (.var vu) (qBVar (.var vj)))
                            (.eq (.var vu') (qBVar (.var vj))))))
                        (.ex2 vm₁ (.var vm) (.ex2 vm₂ (.var vm)
                          (.ex vu₁ (.ex vu₂ (.ex vu₁' (.ex vu₂'
                            (.conj (.mem ((HFTerm.var vm₁).pair
                                ((HFTerm.var vu₁).pair (.var vu₁'))) (.var vs))
                              (.conj (.mem ((HFTerm.var vm₂).pair
                                  ((HFTerm.var vu₂).pair (.var vu₂'))) (.var vs))
                                (.conj (.eq (.var vu) (qEats (.var vu₁) (.var vu₂)))
                                  (.eq (.var vu')
                                    (qEats (.var vu₁') (.var vu₂'))))))))))))))))))))))) :=
  by rfl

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

private lemma fvars_substTermDB (dtv dtx dtt dtt' : DBTerm) :
    (substTermDB dtv dtx dtt dtt').fvars = dtv.fvars ∪ dtx.fvars ∪ dtt.fvars ∪ dtt'.fvars := by
  ext a; simp [substTermDB]; tauto

private lemma substFVar_substTermDB (dtv dtx dtt dtt' : DBTerm) (i : HFName) (x : HFTerm) :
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

@[simp, grind =] theorem supp_substTermForm (tv tx tt tt' : HFTerm) :
    (substTermForm tv tx tt tt').supp = tv.supp ∪ tx.supp ∪ tt.supp ∪ tt'.supp := by
  rw [HFFormula.supp_def, toDB_substTermForm, fvars_substTermDB]; simp

@[simp, grind =] theorem subst_substTermForm (tv tx tt tt' : HFTerm) (i : HFName) (x : HFTerm) :
    (substTermForm tv tx tt tt').subst i x =
      substTermForm (tv.subst i x) (tx.subst i x) (tt.subst i x) (tt'.subst i x) := by
  ext; rw [HFFormula.toDB_subst, toDB_substTermForm, toDB_substTermForm, substFVar_substTermDB]
  simp

section SubstTermTheory

variable {M : Type*} [HFStructure M] [IsHFModel M]

@[simp, grind =] theorem evalIn_substTermForm (e : HFName → M) (tv tx tt tt' : HFTerm) :
    (substTermForm tv tx tt tt').evalIn M e ↔
      SubstTermIn M (tv.evalIn M e) (tx.evalIn M e) (tt.evalIn M e) (tt'.evalIn M e) := by
  have htv : tv.supp ⊆ tv.supp ∪ tx.supp ∪ tt.supp ∪ tt'.supp :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have htx : tx.supp ⊆ tv.supp ∪ tx.supp ∪ tt.supp ∪ tt'.supp :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have htt : tt.supp ⊆ tv.supp ∪ tx.supp ∪ tt.supp ∪ tt'.supp :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have htt' : tt'.supp ⊆ tv.supp ∪ tx.supp ∪ tt.supp ∪ tt'.supp := Finset.subset_union_right
  rw [substTermForm_def, substTermIn_def]
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isSeqForm, HFFormula.evalIn_mem,
    HFTerm.evalIn_pair, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var,
    Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte,
    evalIn_update_freshN _ htt, evalIn_update_freshN _ htt']
  refine exists_congr fun n ↦ exists_congr fun s ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp)]
  simp only [HFFormula.evalIn_ex, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var,
    Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦
    exists_congr fun u ↦ exists_congr fun u' ↦ ?_
  simp only [HFFormula.evalIn_conj, HFFormula.evalIn_disj, HFFormula.evalIn_mem,
    HFFormula.evalIn_eq, HFFormula.evalIn_neg, HFFormula.evalIn_ex, evalIn_isVarCodeForm,
    evalIn_isOrdForm, evalIn_qBVar, HFTerm.evalIn_zero, HFTerm.evalIn_pair,
    HFTerm.evalIn_var, evalIn_update_freshN _ htv, evalIn_update_freshN _ htx,
    Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
  refine and_congr_right fun _ ↦
    or_congr_right (or_congr_right (or_congr_right (or_congr_right ?_)))
  simp only [HFFormula.evalIn_ex2, HFFormula.evalIn_ex, HFFormula.evalIn_conj,
    HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair, evalIn_qEats,
    HFTerm.evalIn_var, Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
  exact ⟨fun ⟨m₁, hm₁, m₂, hm₂, u₁, u₂, u₁', u₂', h⟩ ↦ ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁, hm₂, h⟩,
    fun ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁, hm₂, h⟩ ↦ ⟨m₁, hm₁, m₂, hm₂, u₁, u₂, u₁', u₂', h⟩⟩

/-! ### Part 2: Single-Valuedness (`SubstTermIn.unique`, `substTermForm_unique_hfthm`) -/

/-- Single-valuedness of `SubstTermIn` in any `IsHFModel M`. -/
theorem SubstTermIn.unique {v x t t₁' t₂' : M}
    (h₁ : SubstTermIn M v x t t₁') (h₂ : SubstTermIn M v x t t₂') : t₁' = t₂' := by
  obtain ⟨n₁, s₁, hs₁, hmem₁, hstep₁⟩ := h₁
  obtain ⟨n₂, s₂, hs₂, hmem₂, hstep₂⟩ := h₂
  have hdef : IsDefinablePred M (fun m₁ ↦ HFStructure.mem m₁ (succIn n₁) →
      ∀ u u₁' : M, HFStructure.mem (pairIn m₁ (pairIn u u₁')) s₁ →
        ∀ m₂ : M, HFStructure.mem m₂ (succIn n₂) →
          ∀ u₂' : M, HFStructure.mem (pairIn m₂ (pairIn u u₂')) s₂ → u₁' = u₂') := by
    let e : HFName → M := fun a ↦
      match a.idx with | 1 => succIn n₁ | 2 => s₁ | 3 => succIn n₂ | _ => s₂
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 5) (.all (.ofNat 6)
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
        rcases hca with ⟨rfl, rfl⟩ | ⟨hva, rfl, rfl⟩ | ⟨hva, hne₁, rfl⟩ | ⟨j₁, _, rfl, rfl⟩ |
          ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁m, hp₂m, hsp₁, hsp₂, rfl, rfl⟩
        · rcases hcb with ⟨_, rfl⟩ | ⟨hvb, h0, _⟩ | ⟨hvb, _, _⟩ | ⟨j₂, _, h0, _⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, h0, _⟩
          · rfl
          · exact absurd rfl hvb.ne_zero
          · exact absurd rfl hvb.ne_zero
          · exact absurd h0.symm (qBVarIn_ne_zero _)
          · exact absurd h0.symm (qEatsIn_ne_zero _ _)
        · rcases hcb with ⟨h0, _⟩ | ⟨_, _, rfl⟩ | ⟨_, hne₂, _⟩ | ⟨j₂, _, hq, _⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, hq, _⟩
          · exact absurd h0 hva.ne_zero
          · rfl
          · exact absurd rfl hne₂
          · exact absurd (hq ▸ hva.isOrdIn) (not_isOrdIn_qBVarIn _)
          · exact absurd (hq ▸ hva.isOrdIn) (not_isOrdIn_qEatsIn _ _)
        · rcases hcb with ⟨h0, _⟩ | ⟨_, hveq, _⟩ | ⟨_, _, rfl⟩ | ⟨j₂, _, hq, _⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, hq, _⟩
          · exact absurd h0 hva.ne_zero
          · exact absurd hveq hne₁
          · rfl
          · exact absurd (hq ▸ hva.isOrdIn) (not_isOrdIn_qBVarIn _)
          · exact absurd (hq ▸ hva.isOrdIn) (not_isOrdIn_qEatsIn _ _)
        · rcases hcb with ⟨h0, _⟩ | ⟨hvb, _, _⟩ | ⟨hvb, _, _⟩ | ⟨j₂, _, hq, rfl⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, hq, _⟩
          · exact absurd h0 (qBVarIn_ne_zero _)
          · exact absurd hvb.isOrdIn (not_isOrdIn_qBVarIn _)
          · exact absurd hvb.isOrdIn (not_isOrdIn_qBVarIn _)
          · rw [qBVarIn_inj.1 hq]
          · exact absurd hq (qBVarIn_ne_qEatsIn _ _ _)
        · rcases hcb with ⟨h0, _⟩ | ⟨hvb, _, _⟩ | ⟨hvb, _, _⟩ | ⟨j₂, _, hq, _⟩ |
            ⟨q₁, q₂, b₁, b₂, b₁', b₂', hq₁m, hq₂m, hsq₁, hsq₂, hq, rfl⟩
          · exact absurd h0 (qEatsIn_ne_zero _ _)
          · exact absurd hvb.isOrdIn (not_isOrdIn_qEatsIn _ _)
          · exact absurd hvb.isOrdIn (not_isOrdIn_qEatsIn _ _)
          · exact absurd hq.symm (qBVarIn_ne_qEatsIn _ _ _)
          · obtain ⟨rfl, rfl⟩ := qEatsIn_inj.1 hq
            have e₁ := ih p₁ hp₁m (hs₁_sub hm₁_mem hp₁m) a₁ a₁' hsp₁ q₁
              (hs₂_sub hm₂_mem hq₁m) b₁' hsq₁
            have e₂ := ih p₂ hp₂m (hs₁_sub hm₁_mem hp₂m) a₂ a₂' hsp₂ q₂
              (hs₂_sub hm₂_mem hq₂m) b₂' hsq₂
            rw [e₁, e₂]) hm₁
  exact hagree n₁ (hs₁d.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))) (mem_succIn_iff.2 (Or.inr rfl))
    t t₁' hmem₁ n₂ (mem_succIn_iff.2 (Or.inr rfl)) t₂' hmem₂

/-- Uniqueness of `substTermForm` derivable in `HFThm`. -/
theorem substTermForm_unique_hfthm (extraAxiom : HFFormula) (tv tx tt tt₁' tt₂' : HFTerm) :
    HFThm extraAxiom {substTermForm tv tx tt tt₁', substTermForm tv tx tt tt₂'}
      (.eq tt₁' tt₂') := by
  have h : HFThm extraAxiom ∅
      ((substTermForm tv tx tt tt₂').imp ((substTermForm tv tx tt tt₁').imp (.eq tt₁' tt₂'))) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, evalIn_substTermForm, HFFormula.evalIn_eq]
    exact fun h₂ h₁ ↦ h₁.unique h₂
  exact HFThm.undeduction ((HFThm.undeduction h).mono fun _ hx ↦ by simpa using hx)

/-! ### Part 3: Constancy on Constant Terms (`logic-paper.tex` lines 621–624, 663–664) -/

/-- No constant-term code is a variable code in any `IsHFModel M`. -/
theorem IsConstTermIn.not_isVarCodeIn {t : M} (ht : IsConstTermIn M t) : ¬ IsVarCodeIn M t := by
  rw [isConstTermIn_def] at ht
  obtain ⟨k, s, hs, hmem, hstep⟩ := ht
  have hsd := (isSeqIn_def M s (succIn k)).1 hs
  have hdef : IsDefinablePred M (fun m ↦ HFStructure.mem m (succIn k) →
      ∀ u : M, HFStructure.mem (pairIn m u) s → ¬ IsVarCodeIn M u) := by
    let e : HFName → M := fun a ↦ if a.idx = 1 then succIn k else s
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 3)
      (.imp (.mem ((fv 0).pair (fv 3)) (fv 2)) (.neg (isVarCodeForm (fv 3))))),
      .ofNat 0, e, fun _ ↦ by simp [HFFormula.evalIn_imp, HFFormula.evalIn_mem,
        HFFormula.evalIn_all, HFFormula.evalIn_neg, evalIn_isVarCodeForm, HFTerm.evalIn_pair,
        HFTerm.evalIn_var, fv, e]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun m _ _ hm_mem u hpu hvc ↦ ?_)
    (hsd.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))) (mem_succIn_iff.2 (Or.inr rfl)) t hmem
  rcases hstep m u hm_mem hpu with rfl | ⟨_, _, _, _, _, _, _, _, rfl⟩
  · exact hvc.ne_zero rfl
  · exact not_isOrdIn_qEatsIn _ _ hvc.isOrdIn

/-- Every constant-term code `t` is left unchanged by `SubstTermIn` for any `(v, x)`. -/
theorem SubstTermIn.eq_of_isConstTermIn {v x t t' : M}
    (ht : IsConstTermIn M t) (hsub : SubstTermIn M v x t t') : t' = t := by
  rw [isConstTermIn_def] at ht
  obtain ⟨k, sc, hsc, hmemc, hstepc⟩ := ht
  obtain ⟨n, s, hs, hms, hsteps⟩ := hsub
  have hscd := (isSeqIn_def M sc (succIn k)).1 hsc
  have hsd := (isSeqIn_def M s (succIn n)).1 hs
  have hdef : IsDefinablePred M (fun m ↦ HFStructure.mem m (succIn k) →
      ∀ u : M, HFStructure.mem (pairIn m u) sc →
        ∀ p : M, HFStructure.mem p (succIn n) →
          ∀ u' : M, HFStructure.mem (pairIn p (pairIn u u')) s → u' = u) := by
    let e : HFName → M := fun a ↦
      match a.idx with | 1 => succIn k | 2 => sc | 3 => succIn n | _ => s
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 5)
      (.imp (.mem ((fv 0).pair (fv 5)) (fv 2)) (.all (.ofNat 6)
        (.imp (.mem (fv 6) (fv 3)) (.all (.ofNat 7)
          (.imp (.mem ((fv 6).pair ((fv 5).pair (fv 7))) (fv 4)) (.eq (fv 7) (fv 5)))))))),
      .ofNat 0, e, fun _ ↦ by simp [HFFormula.evalIn_imp, HFFormula.evalIn_mem,
        HFFormula.evalIn_all, HFFormula.evalIn_eq, HFTerm.evalIn_pair, HFTerm.evalIn_var, fv, e]⟩
  have hsc_sub : ∀ {a b : M}, HFStructure.mem a (succIn k) →
      HFStructure.mem b a → HFStructure.mem b (succIn k) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hscd.1).1 _ ha) _ hb
  have hs_sub : ∀ {a b : M}, HFStructure.mem a (succIn n) →
      HFStructure.mem b a → HFStructure.mem b (succIn n) := fun ha hb ↦
    (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hsd.1).1 _ ha) _ hb
  refine IsOrdIn.strong_induction_of_definable hdef (fun m _ ih hm_mem u hpu p hp_mem u' hspu ↦ ?_)
    (hscd.1.of_mem (mem_succIn_iff.2 (Or.inr rfl)))
    (mem_succIn_iff.2 (Or.inr rfl)) t hmemc n (mem_succIn_iff.2 (Or.inr rfl)) t' hms
  obtain ⟨ua, ua', hpua, hc⟩ := hsteps p hp_mem
  obtain ⟨rfl, rfl⟩ := pairIn_inj.1 (hs.unique_val hspu hpua)
  rcases hstepc m u hm_mem hpu with rfl | ⟨m₁, m₂, u₁, u₂, hm₁m, hm₂m, hpu₁, hpu₂, rfl⟩
  · rcases hc with ⟨_, rfl⟩ | ⟨hva, h0, _⟩ | ⟨hva, _, _⟩ | ⟨j, _, h0, _⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h0, _⟩
    · rfl
    · exact absurd rfl hva.ne_zero
    · exact absurd rfl hva.ne_zero
    · exact absurd h0.symm (qBVarIn_ne_zero _)
    · exact absurd h0.symm (qEatsIn_ne_zero _ _)
  · rcases hc with ⟨h0, _⟩ | ⟨hva, _, _⟩ | ⟨hva, _, _⟩ | ⟨j, _, hq, _⟩ |
      ⟨p₁, p₂, a₁, a₂, a₁', a₂', hp₁m, hp₂m, hsp₁, hsp₂, hq, rfl⟩
    · exact absurd h0 (qEatsIn_ne_zero _ _)
    · exact absurd hva.isOrdIn (not_isOrdIn_qEatsIn _ _)
    · exact absurd hva.isOrdIn (not_isOrdIn_qEatsIn _ _)
    · exact absurd hq.symm (qBVarIn_ne_qEatsIn _ _ _)
    · obtain ⟨rfl, rfl⟩ := qEatsIn_inj.1 hq
      have e₁ := ih m₁ hm₁m (hsc_sub hm_mem hm₁m) u₁ hpu₁ p₁ (hs_sub hp_mem hp₁m) a₁' hsp₁
      have e₂ := ih m₂ hm₂m (hsc_sub hm_mem hm₂m) u₂ hpu₂ p₂ (hs_sub hp_mem hp₂m) a₂' hsp₂
      rw [e₁, e₂]

/-- Constancy of `substTermForm` on constant-term codes derivable in `HFThm`. -/
theorem substTermForm_const_hfthm (extraAxiom : HFFormula) (tv tx tt tt' : HFTerm) :
    HFThm extraAxiom {isConstTermForm tt, substTermForm tv tx tt tt'} (.eq tt' tt) := by
  have h : HFThm extraAxiom ∅
      ((substTermForm tv tx tt tt').imp ((isConstTermForm tt).imp (.eq tt' tt))) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, evalIn_substTermForm, evalIn_isConstTermForm,
      HFFormula.evalIn_eq]
    exact fun hsub hc ↦ hsub.eq_of_isConstTermIn hc
  have h1 : HFThm extraAxiom {substTermForm tv tx tt tt'}
      ((isConstTermForm tt).imp (.eq tt' tt)) :=
    (HFThm.undeduction h).mono fun _ hx ↦ by simpa using hx
  exact (HFThm.undeduction h1).mono fun _ hx ↦ by
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm] using hx

/-! ### Part 4: Exact Agreement with `vquotDBTerm` and `quotTerm` -/

omit [IsHFModel M] in
private lemma evalIn_vquotDBTerm_ofHFTerm (e : HFName → M) (s : HFTerm) :
    (vquotDBTerm ∅ (DBTerm.ofHFTerm s)).evalIn M e = (quotTerm s).evalIn M e := by
  induction s with
  | zero => rw [show DBTerm.ofHFTerm .zero = .zero from rfl, vquotDBTerm_zero, quotTerm_zero]
  | var k => simp [quotTerm_var]
  | eats s₁ s₂ ih₁ ih₂ =>
    rw [show DBTerm.ofHFTerm (s₁.eats s₂) = .eats (.ofHFTerm s₁) (.ofHFTerm s₂) from rfl,
      vquotDBTerm_eats, quotTerm_eats, evalIn_qEats, evalIn_qEats, ih₁, ih₂]

/-- Semantic coded substitution agrees with `DBTerm.substFVar` on `vquotDBTerm ∅ dt` when
substituting a quoted term `⌜s⌝`. -/
theorem substTermIn_vquotDBTerm_quotTerm (e : HFName → M) (dt : DBTerm) (i : HFName) (s : HFTerm) :
    SubstTermIn M ((quotTerm (.var i)).evalIn M e) ((quotTerm s).evalIn M e)
      ((vquotDBTerm ∅ dt).evalIn M e) ((vquotDBTerm ∅ (dt.substFVar i s)).evalIn M e) := by
  have hpos : 0 < (dbTermSubterms dt).length := dbTermSubterms_length_pos dt
  let n := (dbTermSubterms dt).length - 1
  have hn : n + 1 = (dbTermSubterms dt).length := Nat.sub_add_cancel hpos
  let f : ℕ → M := fun idx ↦
    let u := (dbTermSubterms dt)[idx]?.getD .zero
    pairIn ((vquotDBTerm ∅ u).evalIn M e) ((vquotDBTerm ∅ (u.substFVar i s)).evalIn M e)
  refine ⟨ofNatIn M n, seqOfFin M (n + 1) f,
    by simpa [ofNatIn_succ] using isSeqIn_seqOfFin (n + 1) f, ?_, fun m hm ↦ ?_⟩
  · rw [mem_pairIn_seqOfFin_iff]
    exact ⟨n, Nat.lt_succ_self n, rfl, by dsimp [f]; rw [dbTermSubterms_last dt]⟩
  · obtain ⟨idx, hlt, rfl⟩ := mem_succIn_ofNatIn_iff.1 hm
    refine ⟨_, _, (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨idx, hlt, rfl, rfl⟩, ?_⟩
    have hlt_l : idx < (dbTermSubterms dt).length := by simpa [← hn] using hlt
    rcases dbTermSubterms_step dt idx hlt_l with
      h0 | ⟨j, hvar⟩ | ⟨k, hb⟩ | ⟨i₁, hi₁, i₂, hi₂, heats⟩
    · left; rw [h0]; simp
    · rw [hvar]
      by_cases hij : i = j
      · subst hij; right; left
        refine ⟨by simpa [quotTerm_var] using isVarCodeIn_evalIn_quotTerm_var e i,
          by simp [quotTerm_var], ?_⟩
        rw [show (DBTerm.fvar i).substFVar i s = .ofHFTerm s from by simp]
        exact evalIn_vquotDBTerm_ofHFTerm e s
      · right; right; left
        refine ⟨by simpa [quotTerm_var] using isVarCodeIn_evalIn_quotTerm_var e j, ?_,
          by rw [show (DBTerm.fvar j).substFVar i s = .fvar j from by simp [hij]]⟩
        simp only [vquotDBTerm_fvar, Finset.notMem_empty, ↓reduceIte, HFTerm.evalIn_ofNat,
          quotTerm_var, ne_eq, ofNatIn_inj, Nat.add_right_cancel_iff]
        exact fun h ↦ hij (HFName.ext h.symm)
    · right; right; right; left; rw [hb]
      exact ⟨ofNatIn M k, isOrdIn_ofNatIn k, by simp [evalIn_qBVar], by simp [evalIn_qBVar]⟩
    · right; right; right; right; rw [heats]
      refine ⟨ofNatIn M i₁, ofNatIn M i₂, _, _, _, _, mem_ofNatIn_iff.2 hi₁,
        mem_ofNatIn_iff.2 hi₂, (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₁, by omega, rfl, rfl⟩,
        (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₂, by omega, rfl, rfl⟩, by simp [evalIn_qEats],
        ?_⟩
      rw [show (DBTerm.eats ((dbTermSubterms dt)[i₁]?.getD .zero)
            ((dbTermSubterms dt)[i₂]?.getD .zero)).substFVar i s =
          .eats (((dbTermSubterms dt)[i₁]?.getD .zero).substFVar i s)
            (((dbTermSubterms dt)[i₂]?.getD .zero).substFVar i s) from rfl]
      simp [evalIn_qEats]

/-- Semantic coded substitution agrees with `HFTerm.subst` on quoted terms `⌜t⌝`. -/
theorem substTermIn_quotTerm (e : HFName → M) (t s : HFTerm) (i : HFName) :
    SubstTermIn M ((quotTerm (.var i)).evalIn M e) ((quotTerm s).evalIn M e)
      ((quotTerm t).evalIn M e) ((quotTerm (t.subst i s)).evalIn M e) := by
  simpa [quotTerm_def, vquotTerm_def, DBTerm.substFVar_ofHFTerm] using
    substTermIn_vquotDBTerm_quotTerm e (.ofHFTerm t) i s

private lemma seq_of_ordAddIn_cases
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

private lemma exists_seq_concat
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

private lemma substTermIn_eats {v x t₁ t₁' t₂ t₂' : M}
    (h₁ : SubstTermIn M v x t₁ t₁') (h₂ : SubstTermIn M v x t₂ t₂') :
    SubstTermIn M v x (qEatsIn t₁ t₂) (qEatsIn t₁' t₂') := by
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

/-- Pseudo-coded substitution lemma on `vquotDBTerm V dt` when variables in `V` evaluate to
constant-term codes and `i ∉ V`, replacing `i` by a variable `x'` (`x' ∉ dt.fvars`). -/
theorem substTermIn_vquotDBTerm_var (e : HFName → M) {V : Finset HFName} {i : HFName}
    (hi : i ∉ V) (dt : DBTerm) {x' : HFName} (hx' : x' ∉ dt.fvars)
    (hconst : ∀ j ∈ V, IsConstTermIn M (e j)) :
    SubstTermIn M ((quotTerm (.var i)).evalIn M e) (e x')
      ((vquotDBTerm V dt).evalIn M e)
      ((vquotDBTerm (insert x' V) (dt.substFVar i (.var x'))).evalIn M e) := by
  induction dt with
  | zero =>
    rw [show DBTerm.substFVar i (.var x') .zero = .zero from rfl]
    simp only [vquotDBTerm_zero, HFTerm.evalIn_zero]
    refine ⟨HFStructure.zero, singletonIn
        (pairIn HFStructure.zero (pairIn HFStructure.zero HFStructure.zero)),
      by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl, fun m hm ↦ ?_⟩
    obtain rfl : m = HFStructure.zero :=
      (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id
    exact ⟨HFStructure.zero, HFStructure.zero, mem_singletonIn_iff.2 rfl, Or.inl ⟨rfl, rfl⟩⟩
  | bvar k =>
    refine ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero
        (pairIn (qBVarIn (ofNatIn M k)) (qBVarIn (ofNatIn M k)))),
      by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, by simp [evalIn_qBVar], fun m hm ↦ ?_⟩
    obtain rfl : m = HFStructure.zero :=
      (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id
    exact ⟨qBVarIn (ofNatIn M k), qBVarIn (ofNatIn M k), mem_singletonIn_iff.2 rfl,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨ofNatIn M k, isOrdIn_ofNatIn k, rfl, rfl⟩)))⟩
  | fvar j =>
    by_cases hij : i = j
    · subst hij
      rw [show (DBTerm.fvar i).substFVar i (.var x') = .fvar x' from by
        rw [show DBTerm.substFVar i (.var x') (.fvar i) =
          if i = i then DBTerm.ofHFTerm (.var x') else .fvar i from rfl]
        simp]
      simp only [vquotDBTerm_fvar, hi, ↓reduceIte, Finset.mem_insert_self, HFTerm.evalIn_ofNat,
        HFTerm.evalIn_var]
      refine ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero
          (pairIn (ofNatIn M (i.idx + 1)) (e x'))),
        by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl,
        fun m hm ↦ ?_⟩
      obtain rfl : m = HFStructure.zero :=
        (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id
      refine ⟨ofNatIn M (i.idx + 1), e x', mem_singletonIn_iff.2 rfl,
        Or.inr (Or.inl ⟨isVarCodeIn_ofNatIn_succ i.idx, ?_, rfl⟩)⟩
      simp [quotTerm_var, succIn_def]
    · have hx'j : j ≠ x' := fun h ↦ hx' (by simp [h])
      rw [show (DBTerm.fvar j).substFVar i (.var x') = .fvar j from by simp [hij]]
      by_cases hjV : j ∈ V
      · simp only [vquotDBTerm_fvar, hjV, ↓reduceIte, Finset.mem_insert_of_mem, HFTerm.evalIn_var]
        obtain ⟨k, sc, hsc, hmemc, hstepc⟩ := (isConstTermIn_def M _).1 (hconst j hjV)
        have hscd := (isSeqIn_def M sc (succIn k)).1 hsc
        have hsc_sub : ∀ {a b : M}, HFStructure.mem a (succIn k) →
            HFStructure.mem b a → HFStructure.mem b (succIn k) := fun ha hb ↦
          (subsetIn_def M _ _).1 ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hscd.1).1 _ ha) _ hb
        have hdef2 : IsDefinablePred M (fun b ↦ subsetIn M b (succIn k) →
            ∃ s' : M, IsSeqIn M s' b ∧
              ∀ m : M, HFStructure.mem m b → ∀ u : M, HFStructure.mem (pairIn m u) sc →
                HFStructure.mem (pairIn m (pairIn u u)) s') := by
          let e' : HFName → M := fun a ↦ if a.idx = 1 then succIn k else sc
          let fv (n : ℕ) : HFTerm := .var (HFName.ofNat n)
          refine (isDefinablePred_def M _).2 ⟨.imp (.subset (fv 0) (fv 1)) (.ex (.ofNat 3)
            (.conj (isSeqForm (fv 3) (fv 0)) (.all2 (.ofNat 4) (fv 0) (.all (.ofNat 5)
              (.imp (.mem ((fv 4).pair (fv 5)) (fv 2))
                (.mem ((fv 4).pair ((fv 5).pair (fv 5))) (fv 3))))))), .ofNat 0, e', fun _ ↦ by
            simp [subsetIn_def, HFFormula.evalIn_imp, HFFormula.evalIn_subset,
              HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isSeqForm,
              HFFormula.evalIn_all2, HFFormula.evalIn_all, HFFormula.evalIn_mem,
              HFTerm.evalIn_pair, HFTerm.evalIn_var, fv, e']⟩
        have hs' : ∃ s' : M, IsSeqIn M s' (succIn k) ∧
            ∀ m : M, HFStructure.mem m (succIn k) → ∀ u : M, HFStructure.mem (pairIn m u) sc →
              HFStructure.mem (pairIn m (pairIn u u)) s' := by
          refine IsOrdIn.strong_induction_of_definable hdef2 (fun b hb ih hb_sub ↦ ?_)
            hscd.1 (subsetIn_refl _)
          rcases hb.eq_zero_or_exists_succIn with rfl | ⟨m, _, rfl⟩
          · exact ⟨HFStructure.zero, isSeqIn_zero, fun p hp _ _ ↦ False.elim (not_mem_zero p hp)⟩
          · have hm_sub : subsetIn M m (succIn k) :=
              subsetIn_trans (eats_subsetIn_iff.1 (by simpa [succIn_def] using hb_sub)).1
                (subsetIn_refl _)
            have hm_mem : HFStructure.mem m (succIn k) :=
              ((subsetIn_def M _ _).1 hb_sub) m (mem_succIn_iff.2 (Or.inr rfl))
            obtain ⟨sm, hsm, hstepm⟩ := ih m (mem_succIn_iff.2 (Or.inr rfl)) hm_sub
            obtain ⟨um, hum⟩ := hscd.2.2.1 m hm_mem
            refine ⟨HFStructure.eats sm (pairIn m (pairIn um um)), hsm.snoc _, fun q hq v hqv ↦ ?_⟩
            rcases mem_succIn_iff.1 hq with hqm | rfl
            · exact mem_eats_of_mem _ (hstepm q hqm v hqv)
            · obtain rfl : v = um := hsc.unique_val hqv hum
              exact mem_eats_self _ _
        obtain ⟨s', hs', hs'_mem⟩ := hs'
        refine ⟨k, s', hs', hs'_mem k (mem_succIn_iff.2 (Or.inr rfl)) (e j) hmemc, fun m hm ↦ ?_⟩
        obtain ⟨u, hu⟩ := hscd.2.2.1 m hm
        refine ⟨u, u, hs'_mem m hm u hu, ?_⟩
        rcases hstepc m u hm hu with rfl | ⟨m₁, m₂, u₁, u₂, hm₁m, hm₂m, hu₁, hu₂, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m₁, m₂, u₁, u₂, u₁, u₂, hm₁m, hm₂m,
            hs'_mem m₁ (hsc_sub hm hm₁m) u₁ hu₁, hs'_mem m₂ (hsc_sub hm hm₂m) u₂ hu₂,
            rfl, rfl⟩)))
      · simp only [vquotDBTerm_fvar, hjV, ↓reduceIte, Finset.mem_insert, hx'j, false_or,
          HFTerm.evalIn_ofNat]
        refine ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero
            (pairIn (ofNatIn M (j.idx + 1)) (ofNatIn M (j.idx + 1)))),
          by rw [singletonIn_def]; exact isSeqIn_zero.snoc _, mem_singletonIn_iff.2 rfl,
          fun m hm ↦ ?_⟩
        obtain rfl : m = HFStructure.zero :=
          (mem_succIn_iff.1 hm).elim (fun h ↦ absurd h (not_mem_zero m)) id
        refine ⟨ofNatIn M (j.idx + 1), ofNatIn M (j.idx + 1), mem_singletonIn_iff.2 rfl,
          Or.inr (Or.inr (Or.inl ⟨isVarCodeIn_ofNatIn_succ j.idx, ?_, rfl⟩))⟩
        simp only [quotTerm_var, HFTerm.evalIn_ofNat, ne_eq, ofNatIn_inj,
          Nat.add_right_cancel_iff]
        exact fun h ↦ hij (HFName.ext h.symm)
  | eats t₁ t₂ ih₁ ih₂ =>
    have hx'₁ : x' ∉ t₁.fvars := fun h ↦ hx' (by simp [h])
    have hx'₂ : x' ∉ t₂.fvars := fun h ↦ hx' (by simp [h])
    rw [show (DBTerm.eats t₁ t₂).substFVar i (.var x') =
      .eats (t₁.substFVar i (.var x')) (t₂.substFVar i (.var x')) from rfl]
    simpa only [vquotDBTerm_eats, evalIn_qEats] using
      substTermIn_eats (ih₁ hx'₁) (ih₂ hx'₂)

end SubstTermTheory

/-! ### Part 5: Section 6 Counterexample (`logic-paper.tex` lines 633–653) -/

/-- Paulson's Section 6 counterexample (`logic-paper.tex` lines 633–653): leaving unguarded
variables free under pseudo-coding `vquotTerm {x}` fails to preserve invariance under coded
substitution for `y`, because an unrestricted assignment `e` can satisfy `e x = ⌜y⌝`. -/
theorem sec6_capture_counterexample :
    ∃ (x y y' : HFName) (V : Finset HFName) (e : HFName → HFSet),
      x ≠ y ∧ y ≠ y' ∧ x ≠ y' ∧
      V = ({x} : Finset HFName) ∧
      e x = (quotTerm (.var y)).evalIn HFSet defaultEnv ∧
      e y' ≠ e x ∧
      (HFTerm.var x).subst y (.var y') = .var x ∧
      SubstTermIn HFSet ((quotTerm (.var y)).evalIn HFSet e) (e y')
        ((vquotTerm V (.var x)).evalIn HFSet e) (e y') := by
  let x := HFName.ofNat 0; let y := HFName.ofNat 1; let y' := HFName.ofNat 2
  let V : Finset HFName := {x}
  let qy : HFSet := (quotTerm (.var y)).evalIn HFSet defaultEnv
  let e : HFName → HFSet := fun a ↦ if a = x then qy else 0
  have hxy : x ≠ y := fun h ↦ by have hi := congrArg HFName.idx h; simp [x, y] at hi
  have hyy' : y ≠ y' := fun h ↦ by have hi := congrArg HFName.idx h; simp [y, y'] at hi
  have hxy' : x ≠ y' := fun h ↦ by have hi := congrArg HFName.idx h; simp [x, y'] at hi
  refine ⟨x, y, y', V, e, hxy, hyy', hxy', rfl, by simp [e, qy], ?_, ?_, ?_⟩
  · have hqy_ne : qy ≠ 0 := by simp [qy, quotTerm_var, y]
    simp [e, hxy'.symm, hqy_ne.symm]
  · simp [HFTerm.subst_var, hxy.symm]
  · rw [vquotTerm_def, show DBTerm.ofHFTerm (.var x) = .fvar x from rfl]
    simp only [V, vquotDBTerm_fvar, Finset.mem_singleton, ↓reduceIte, HFTerm.evalIn_var, e, qy,
      quotTerm_var]
    refine ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero
        (pairIn (ofNatIn HFSet 2) HFStructure.zero)),
      by rw [singletonIn_def]; exact isSeqIn_zero.snoc _,
      by simp [hxy'.symm, y, HFSet.succ_def], fun m hm ↦ ?_⟩
    obtain rfl : m = HFStructure.zero :=
      (mem_succIn_iff.1 hm).elim (fun hlt ↦ absurd hlt (not_mem_zero m)) id
    refine ⟨ofNatIn HFSet 2, HFStructure.zero, mem_singletonIn_iff.2 rfl,
      Or.inr (Or.inl ⟨isVarCodeIn_ofNatIn_succ 1, ?_, by simp [hxy'.symm]⟩)⟩
    simp [y, HFSet.succ_def]

end Papers.arxiv_2104_14260
