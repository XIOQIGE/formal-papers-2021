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
# Term Abstraction Coding (`AbstTermIn`, `abstTermForm`)

Formalizes the semantic and first-order coding predicates for de Bruijn abstraction over terms
(`AbstTermIn`, `abstTermForm`), together with single-valuedness (`AbstTermIn.unique`,
`abstTermForm_unique_hfthm`) and exact correspondence with de Bruijn term abstraction and free
variable occurrence (`abstTermIn_dbTerm`, `abstTermIn_notMem_fvars_iff`).

## Main declarations

* `Papers.arxiv_2104_14260.AbstTermIn`, `Papers.arxiv_2104_14260.abstTermForm`,
  `Papers.arxiv_2104_14260.AbstTermIn.unique`,
  `Papers.arxiv_2104_14260.abstTermForm_unique_hfthm`,
  `Papers.arxiv_2104_14260.abstTermIn_dbTerm`,
  `Papers.arxiv_2104_14260.abstTermIn_notMem_fvars_iff`:
  term-level de Bruijn abstraction, single-valuedness, and free-variable characterization.

## Source correspondence

* `logic-paper.tex`: Section 4 (``,
  lines 430–474).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Internal `toDB`, Evaluation, and Sequence Helpers -/

section InternalHelpers

private lemma dbTerm_abst_of_notMem {t : HFTerm} {z : HFName} (hz : z ∉ t.supp) (d : ℕ) :
    (DBTerm.ofHFTerm t).abst z d = .ofHFTerm t := by induction t <;> simp_all

@[simp] private lemma dbTerm_abst_freshN1 (t : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t).abst (HFName.freshN t.supp n) d = .ofHFTerm t :=
  dbTerm_abst_of_notMem (HFName.freshN_notMem t.supp n) d

@[simp] private lemma dbTerm_abst_freshN4_1 (t₁ t₂ t₃ t₄ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₁).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ (t₃.supp ∪ t₄.supp))) n) d =
      .ofHFTerm t₁ :=
  dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_left _ h)) d

@[simp] private lemma dbTerm_abst_freshN4_2 (t₁ t₂ t₃ t₄ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₂).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ (t₃.supp ∪ t₄.supp))) n) d =
      .ofHFTerm t₂ :=
  dbTerm_abst_of_notMem
    (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ (Finset.mem_union_left _ h))) d

@[simp] private lemma dbTerm_abst_freshN4_3 (t₁ t₂ t₃ t₄ : HFTerm) (n d : ℕ) :
    (DBTerm.ofHFTerm t₃).abst (HFName.freshN (t₁.supp ∪ (t₂.supp ∪ (t₃.supp ∪ t₄.supp))) n) d =
      .ofHFTerm t₃ :=
  dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n
    (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ h)))) d

@[simp] private lemma dbTerm_abst_freshN4_4 (t₁ t₂ t₃ t₄ : HFTerm) (n d : ℕ) :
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

@[simp] private lemma ofHFTerm_ofNat (n : ℕ) : DBTerm.ofHFTerm (.ofNat n) = dbOfNat n := by
  induction n <;> simp [dbOfNat, HFTerm.succ_def, *]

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

@[simp] private lemma toDB_isTransForm (t : HFTerm) :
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

@[simp] private lemma toDB_isOrdForm (t : HFTerm) : (isOrdForm t).toDB = dbOrd (.ofHFTerm t) := by
  rw [isOrdForm_def]
  simp [dbOrd, HFFormula.conj_def, HFFormula.all2_def, HFFormula.all_def, HFFormula.imp_def,
    dbTerm_abst_of_notMem (HFName.fresh_notMem t.supp)]

private def dbVarCode (dt : DBTerm) : DBFormula :=
  .ex (dbConj (dbOrd (.bvar 0)) (.eq (shiftBVar 1 dt) (dbSucc (.bvar 0))))

@[simp] private lemma fvars_dbVarCode (dt : DBTerm) : (dbVarCode dt).fvars = dt.fvars := by
  ext; simp [dbVarCode]

@[simp] private lemma abst_dbVarCode (dt : DBTerm) (i : HFName) (d : ℕ) :
    (dbVarCode dt).abst i d = dbVarCode (dt.abst i d) := by simp [dbVarCode]

@[simp] private lemma substFVar_dbVarCode (dt : DBTerm) (i : HFName) (x : HFTerm) :
    (dbVarCode dt).substFVar i x = dbVarCode (dt.substFVar i x) := by simp [dbVarCode]

@[simp] private lemma toDB_isVarCodeForm (t : HFTerm) :
    (isVarCodeForm t).toDB = dbVarCode (.ofHFTerm t) := by
  rw [isVarCodeForm_def]
  simp [dbVarCode, HFFormula.conj_def, HFTerm.succ_def,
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

@[simp] private lemma toDB_isSeqForm (s t_k : HFTerm) :
    (isSeqForm s t_k).toDB = dbSeq (.ofHFTerm s) (.ofHFTerm t_k) := by
  rw [isSeqForm_def]
  have hs : ∀ n d, (DBTerm.ofHFTerm s).abst (HFName.freshN (s.supp ∪ t_k.supp) n) d =
      .ofHFTerm s := fun n d ↦
    dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_left _ h)) d
  have ht : ∀ n d, (DBTerm.ofHFTerm t_k).abst (HFName.freshN (s.supp ∪ t_k.supp) n) d =
      .ofHFTerm t_k := fun n d ↦
    dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ h)) d
  simp [dbSeq, HFFormula.conj_def, HFFormula.all2_def, HFFormula.ex2_def, HFFormula.all_def,
    HFFormula.imp_def, HFTerm.pair_def, HFTerm.upair_def, HFTerm.singleton_def, hs, ht]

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

end InternalHelpers

/-! ### Part 1: Term De Bruijn Abstraction (`AbstTermIn`, `abstTermForm`) -/

/-- Semantic de Bruijn term-abstraction relation `AbstTermIn M v k t t'`: replacing free
variable code `v` by bound variable code `qBVarIn k` in `t` yields `t'`. -/
def AbstTermIn (M : Type*) [HFStructure M] (v k t t' : M) : Prop :=
  ∃ n s : M, IsSeqIn M s (succIn n) ∧ HFStructure.mem (pairIn n (pairIn t t')) s ∧
    ∀ m : M, HFStructure.mem m (succIn n) →
      ∃ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s ∧
        ((u = HFStructure.zero ∧ u' = HFStructure.zero) ∨
         (IsVarCodeIn M u ∧ u = v ∧ u' = qBVarIn k) ∨
         (IsVarCodeIn M u ∧ u ≠ v ∧ u' = u) ∨
         (∃ j : M, IsOrdIn M j ∧ u = qBVarIn j ∧ u' = qBVarIn j) ∨
         (∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
           HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
           HFStructure.mem (pairIn m₂ (pairIn u₂ u₂')) s ∧
           u = qEatsIn u₁ u₂ ∧ u' = qEatsIn u₁' u₂'))

theorem abstTermIn_def (M : Type*) [HFStructure M] (v k t t' : M) :
    AbstTermIn M v k t t' ↔
      ∃ n s : M, IsSeqIn M s (succIn n) ∧ HFStructure.mem (pairIn n (pairIn t t')) s ∧
        ∀ m : M, HFStructure.mem m (succIn n) →
          ∃ u u' : M, HFStructure.mem (pairIn m (pairIn u u')) s ∧
            ((u = HFStructure.zero ∧ u' = HFStructure.zero) ∨
             (IsVarCodeIn M u ∧ u = v ∧ u' = qBVarIn k) ∨
             (IsVarCodeIn M u ∧ u ≠ v ∧ u' = u) ∨
             (∃ j : M, IsOrdIn M j ∧ u = qBVarIn j ∧ u' = qBVarIn j) ∨
             (∃ m₁ m₂ u₁ u₂ u₁' u₂' : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
               HFStructure.mem (pairIn m₁ (pairIn u₁ u₁')) s ∧
               HFStructure.mem (pairIn m₂ (pairIn u₂ u₂')) s ∧
               u = qEatsIn u₁ u₂ ∧ u' = qEatsIn u₁' u₂')) := Iff.rfl

/-- First-order Σ-formula expressing `AbstTermIn` on `(tv, tk, tt, tt')`. -/
def abstTermForm (tv tk tt tt' : HFTerm) : HFFormula :=
  let av := tv.supp ∪ tk.supp ∪ tt.supp ∪ tt'.supp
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
                  (.conj (.eq (.var vu) tv) (.eq (.var vu') (qBVar tk))))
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

theorem abstTermForm_def (tv tk tt tt' : HFTerm) :
    abstTermForm tv tk tt tt' =
      let av := tv.supp ∪ tk.supp ∪ tt.supp ∪ tt'.supp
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
                      (.conj (.eq (.var vu) tv) (.eq (.var vu') (qBVar tk))))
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

private def abstTermDB (dtv dtk dtt dtt' : DBTerm) : DBFormula :=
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

private lemma fvars_abstTermDB (dtv dtk dtt dtt' : DBTerm) :
    (abstTermDB dtv dtk dtt dtt').fvars = dtv.fvars ∪ dtk.fvars ∪ dtt.fvars ∪ dtt'.fvars := by
  ext a; simp [abstTermDB]; tauto

private lemma abst_abstTermDB (dtv dtk dtt dtt' : DBTerm) (i : HFName) (d : ℕ) :
    (abstTermDB dtv dtk dtt dtt').abst i d =
      abstTermDB (dtv.abst i d) (dtk.abst i d) (dtt.abst i d) (dtt'.abst i d) := by
  simp [abstTermDB, Nat.add_assoc]

private lemma substFVar_abstTermDB (dtv dtk dtt dtt' : DBTerm) (i : HFName) (x : HFTerm) :
    (abstTermDB dtv dtk dtt dtt').substFVar i x =
      abstTermDB (dtv.substFVar i x) (dtk.substFVar i x)
        (dtt.substFVar i x) (dtt'.substFVar i x) := by
  simp [abstTermDB]

private lemma toDB_abstTermForm (tv tk tt tt' : HFTerm) :
    (abstTermForm tv tk tt tt').toDB =
      abstTermDB (.ofHFTerm tv) (.ofHFTerm tk) (.ofHFTerm tt) (.ofHFTerm tt') := by
  rw [abstTermForm_def]
  simp [abstTermDB, HFFormula.conj_def, HFFormula.all2_def, HFFormula.ex2_def,
    HFFormula.all_def, HFFormula.imp_def, HFTerm.pair_def, HFTerm.upair_def, HFTerm.singleton_def,
    HFTerm.succ_def, HFTerm.tuple3_def, qBVar_def, qEats_def, dbOfNat]

@[simp, grind =] theorem supp_abstTermForm (tv tk tt tt' : HFTerm) :
    (abstTermForm tv tk tt tt').supp = tv.supp ∪ tk.supp ∪ tt.supp ∪ tt'.supp := by
  rw [HFFormula.supp_def, toDB_abstTermForm, fvars_abstTermDB]; simp

@[simp, grind =] theorem subst_abstTermForm (tv tk tt tt' : HFTerm) (i : HFName) (x : HFTerm) :
    (abstTermForm tv tk tt tt').subst i x =
      abstTermForm (tv.subst i x) (tk.subst i x) (tt.subst i x) (tt'.subst i x) := by
  ext; rw [HFFormula.toDB_subst, toDB_abstTermForm, toDB_abstTermForm, substFVar_abstTermDB]
  simp

section AbstTermTheory

variable {M : Type*} [HFStructure M] [IsHFModel M]

@[simp, grind =] theorem evalIn_abstTermForm (e : HFName → M) (tv tk tt tt' : HFTerm) :
    (abstTermForm tv tk tt tt').evalIn M e ↔
      AbstTermIn M (tv.evalIn M e) (tk.evalIn M e) (tt.evalIn M e) (tt'.evalIn M e) := by
  have htv : tv.supp ⊆ tv.supp ∪ tk.supp ∪ tt.supp ∪ tt'.supp :=
    (Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left
  have htk : tk.supp ⊆ tv.supp ∪ tk.supp ∪ tt.supp ∪ tt'.supp :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left
  have htt : tt.supp ⊆ tv.supp ∪ tk.supp ∪ tt.supp ∪ tt'.supp :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have htt' : tt'.supp ⊆ tv.supp ∪ tk.supp ∪ tt.supp ∪ tt'.supp := Finset.subset_union_right
  rw [abstTermForm_def, abstTermIn_def]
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
    HFTerm.evalIn_var, evalIn_update_freshN _ htv, evalIn_update_freshN _ htk,
    Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
  refine and_congr_right fun _ ↦
    or_congr_right (or_congr_right (or_congr_right (or_congr_right ?_)))
  simp only [HFFormula.evalIn_ex2, HFFormula.evalIn_ex, HFFormula.evalIn_conj,
    HFFormula.evalIn_mem, HFFormula.evalIn_eq, HFTerm.evalIn_pair, evalIn_qEats,
    HFTerm.evalIn_var, Function.update_apply, HFName.freshN_inj, Nat.reduceEqDiff, ↓reduceIte]
  exact ⟨fun ⟨m₁, hm₁, m₂, hm₂, u₁, u₂, u₁', u₂', h⟩ ↦
      ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁, hm₂, h⟩,
    fun ⟨m₁, m₂, u₁, u₂, u₁', u₂', hm₁, hm₂, h⟩ ↦
      ⟨m₁, hm₁, m₂, hm₂, u₁, u₂, u₁', u₂', h⟩⟩

/-- Single-valuedness of `AbstTermIn` in any `IsHFModel M`. -/
theorem AbstTermIn.unique {v k t t₁' t₂' : M}
    (h₁ : AbstTermIn M v k t t₁') (h₂ : AbstTermIn M v k t t₂') : t₁' = t₂' := by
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
            (.eq (fv 6) (fv 8))))))))), .ofNat 0, e, fun x ↦ ?_⟩
    simp only [HFFormula.evalIn_imp, HFFormula.evalIn_mem, HFFormula.evalIn_all,
      HFFormula.evalIn_eq, HFTerm.evalIn_pair, HFTerm.evalIn_var, fv, Function.update_apply,
      HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte, e, HFName.idx_ofNat]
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
  exact hagree n₁ hn₁ (mem_succIn_iff.2 (Or.inr rfl)) t t₁' hmem₁ n₂
    (mem_succIn_iff.2 (Or.inr rfl)) t₂' hmem₂

/-- Uniqueness of `abstTermForm` derivable in `HFThm`. -/
theorem abstTermForm_unique_hfthm (extraAxiom : HFFormula) (tv tk tt tu₁ tu₂ : HFTerm) :
    HFThm extraAxiom {abstTermForm tv tk tt tu₁, abstTermForm tv tk tt tu₂} (.eq tu₁ tu₂) := by
  have h : HFThm extraAxiom ∅
      ((abstTermForm tv tk tt tu₂).imp ((abstTermForm tv tk tt tu₁).imp (.eq tu₁ tu₂))) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, evalIn_abstTermForm, HFFormula.evalIn_eq]
    exact fun h₂ h₁ ↦ h₁.unique h₂
  have h1 : HFThm extraAxiom {abstTermForm tv tk tt tu₂}
      ((abstTermForm tv tk tt tu₁).imp (.eq tu₁ tu₂)) :=
    (HFThm.undeduction h).mono fun _ hx ↦ by simpa using hx
  exact HFThm.undeduction h1

/-- `AbstTermIn` holds on the Gödel code of any `DBTerm` and its de Bruijn abstraction
`dt.abst i d`. -/
theorem abstTermIn_dbTerm (e : HFName → M) (dt : DBTerm) (i : HFName) (d : ℕ) :
    AbstTermIn M ((quotTerm (.var i)).evalIn M e) (ofNatIn M d)
      ((vquotDBTerm ∅ dt).evalIn M e) ((vquotDBTerm ∅ (dt.abst i d)).evalIn M e) := by
  have hpos : 0 < (dbTermSubterms dt).length := dbTermSubterms_length_pos dt
  let n := (dbTermSubterms dt).length - 1
  have hn : n + 1 = (dbTermSubterms dt).length := Nat.sub_add_cancel hpos
  let f : ℕ → M := fun idx ↦
    let u := (dbTermSubterms dt)[idx]?.getD .zero
    pairIn ((vquotDBTerm ∅ u).evalIn M e) ((vquotDBTerm ∅ (u.abst i d)).evalIn M e)
  refine ⟨ofNatIn M n, seqOfFin M (n + 1) f, ?_, ?_, ?_⟩
  · simpa [ofNatIn_succ] using isSeqIn_seqOfFin (n + 1) f
  · rw [mem_pairIn_seqOfFin_iff]
    refine ⟨n, Nat.lt_succ_self n, rfl, ?_⟩
    dsimp only [f]
    rw [dbTermSubterms_last dt]
  · intro m hm
    obtain ⟨idx, hlt, rfl⟩ := mem_succIn_ofNatIn_iff.1 hm
    refine ⟨_, _, (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨idx, hlt, rfl, rfl⟩, ?_⟩
    have hlt_l : idx < (dbTermSubterms dt).length := by simpa [← hn] using hlt
    rcases dbTermSubterms_step dt idx hlt_l with
      h0 | ⟨j, hvar⟩ | ⟨k, hb⟩ | ⟨i₁, hi₁, i₂, hi₂, heats⟩
    · left; rw [h0]; simp
    · rw [hvar]
      by_cases hij : i = j
      · subst hij; right; left
        refine ⟨by simpa [quotTerm_var] using isVarCodeIn_evalIn_quotTerm_var e i, ?_, ?_⟩
        · simp [quotTerm_var]
        · rw [show (DBTerm.fvar i).abst i d = .bvar d from by simp]
          simp [evalIn_qBVar]
      · right; right; left
        refine ⟨by simpa [quotTerm_var] using isVarCodeIn_evalIn_quotTerm_var e j, ?_, ?_⟩
        · simp only [vquotDBTerm_fvar, Finset.notMem_empty, ↓reduceIte,
            HFTerm.evalIn_ofNat, quotTerm_var, ne_eq, ofNatIn_inj, Nat.add_right_cancel_iff]
          exact fun h ↦ hij (HFName.ext h.symm)
        · rw [show (DBTerm.fvar j).abst i d = .fvar j from by simp [hij]]
    · right; right; right; left; rw [hb]
      refine ⟨ofNatIn M k, isOrdIn_ofNatIn k, ?_, ?_⟩ <;> simp [evalIn_qBVar]
    · right; right; right; right; rw [heats]
      refine ⟨ofNatIn M i₁, ofNatIn M i₂, _, _, _, _, mem_ofNatIn_iff.2 hi₁,
        mem_ofNatIn_iff.2 hi₂, (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₁, by omega, rfl, rfl⟩,
        (mem_pairIn_seqOfFin_iff (n + 1) f _ _).2 ⟨i₂, by omega, rfl, rfl⟩, ?_, ?_⟩
      · simp [evalIn_qEats]
      · rw [show (DBTerm.eats ((dbTermSubterms dt)[i₁]?.getD .zero)
            ((dbTermSubterms dt)[i₂]?.getD .zero)).abst i d =
          .eats (((dbTermSubterms dt)[i₁]?.getD .zero).abst i d)
            (((dbTermSubterms dt)[i₂]?.getD .zero).abst i d) from rfl]
        simp [evalIn_qEats]

private lemma abstTermIn_not_isVarCodeIn (e : HFName → M) {v : M} (hv : ¬ IsVarCodeIn M v)
    (dt : DBTerm) (d : ℕ) :
    AbstTermIn M v (ofNatIn M d)
      ((vquotDBTerm ∅ dt).evalIn M e) ((vquotDBTerm ∅ dt).evalIn M e) := by
  have hpos : 0 < (dbTermSubterms dt).length := dbTermSubterms_length_pos dt
  let n := (dbTermSubterms dt).length - 1
  have hn : n + 1 = (dbTermSubterms dt).length := Nat.sub_add_cancel hpos
  let f : ℕ → M := fun idx ↦
    let u := (dbTermSubterms dt)[idx]?.getD .zero
    pairIn ((vquotDBTerm ∅ u).evalIn M e) ((vquotDBTerm ∅ u).evalIn M e)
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

/-- A free variable `i` is absent from `dt.fvars` iff `AbstTermIn` fixes `vquotDBTerm ∅ dt`. -/
theorem abstTermIn_notMem_fvars_iff (e : HFName → M) (i : HFName) (dt : DBTerm) :
    i ∉ dt.fvars ↔
      AbstTermIn M ((quotTerm (.var i)).evalIn M e) (ofNatIn M 0)
        ((vquotDBTerm ∅ dt).evalIn M e) ((vquotDBTerm ∅ dt).evalIn M e) := by
  refine ⟨fun hi ↦ ?_, fun h ↦ ?_⟩
  · have hab : dt.abst i 0 = dt := by induction dt <;> simp_all
    simpa [hab] using abstTermIn_dbTerm e dt i 0
  · intro hi
    exact evalIn_vquotDBTerm_abst_ne e hi 0 ((abstTermIn_dbTerm e dt i 0).unique h)

end AbstTermTheory

end Papers.arxiv_2104_14260
