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

public import Papers.arxiv_2104_14260.AxiomCoding

/-!
# Coded Provability Predicate (`PfIn`, `pfForm`) and Derivability Conditions

Formalizes Paulson's internal provability predicate `PfIn` (`Pf`) and its first-order
$\Sigma$-formula `pfForm` (`PfP`), proves well-formedness (`PfIn.isFormIn`), sequence closure
rules (`PfIn.of_axiom`, `PfIn.mp`, `PfIn.exists_intro`, `PfIn.of_tru`, `PfIn.of_linearHFThm`,
`PfIn.of_hfthm`), exact correspondence with `HFThm` in the standard model `HFSet`
(`pfIn_hfSet_iff`), the first two Hilbert–Bernays derivability conditions (`hbl1`, `hbl2`,
`hbl2_quot`), the proof formalisation condition (`proved_iff_proved_Pf`,
`proved_iff_proved_Pf_tru`), derived Hilbert rules inside `PfIn`, and coded substitution
(`PfIn.subst`, `pfForm_subst_hfthm`).

## Main declarations

* `Papers.arxiv_2104_14260.PfIn`, `Papers.arxiv_2104_14260.pfSchema`,
  `Papers.arxiv_2104_14260.pfForm`, `Papers.arxiv_2104_14260.isSigma_pfForm`:
  semantic internal provability predicate, first-order $\Sigma$-representation, and evaluation laws.
* `Papers.arxiv_2104_14260.IsFormIn.right_of_qImpIn`, `Papers.arxiv_2104_14260.PfIn.isFormIn`:
  well-formedness soundness of `PfIn` into `IsFormIn`.
* `Papers.arxiv_2104_14260.PfIn.of_hfthm`, `Papers.arxiv_2104_14260.pfIn_hfSet_iff`:
  model-universal soundness of `HFThm` into `PfIn` and exact agreement in `HFSet`.
* `Papers.arxiv_2104_14260.hbl1`, `Papers.arxiv_2104_14260.pf_quot_imp_hfthm`,
  `Papers.arxiv_2104_14260.proved_iff_proved_Pf`,
  `Papers.arxiv_2104_14260.proved_iff_proved_Pf_tru`,
  `Papers.arxiv_2104_14260.hbl2`, `Papers.arxiv_2104_14260.hbl2_quot`:
  Hilbert–Bernays derivability conditions (HBL1 and HBL2) and proof formalisation condition.
* `Papers.arxiv_2104_14260.PfIn.subst`, `Papers.arxiv_2104_14260.pfForm_subst_hfthm`:
  internal substitution rule inside `PfIn` and its formalized Hilbert-calculus counterpart.

## Source correspondence

* `logic-paper.tex`:
  - Section 4 (``, lines 417–429): `PfIn`, `pfForm` (`PfP`), and
    `proved_iff_proved_Pf`.
  - Section 5 (``, lines 545–550): `pf_quot_imp_hfthm` (`Pf_quot_imp_is_proved`).
  - Section 6 (``, lines 570–620): `hbl2`, `PfIn.subst`, and
    `pfForm_subst_hfthm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Part 1: Internal Substitution and Sequence-Concatenation Helpers -/

section InternalHelpers

private lemma dbTerm_substFVar_substFVar_of_subset {dt : DBTerm} {j : HFName}
    (h : dt.fvars ⊆ {j}) (t : HFTerm) (i : HFName) (x : HFTerm) :
    (dt.substFVar j t).substFVar i x = dt.substFVar j (t.subst i x) := by
  induction dt with
  | zero | bvar _ => rfl
  | fvar k =>
    have hkj : k = j := Finset.mem_singleton.1 (h (by simp))
    subst hkj
    simp [DBTerm.substFVar_ofHFTerm]
  | eats t₁ t₂ ih₁ ih₂ =>
    change t₁.fvars ∪ t₂.fvars ⊆ {j} at h
    rw [Finset.union_subset_iff] at h
    simp [ih₁ h.1, ih₂ h.2]

private lemma dbFormula_substFVar_substFVar_of_subset {φ : DBFormula} {j : HFName}
    (h : φ.fvars ⊆ {j}) (t : HFTerm) (i : HFName) (x : HFTerm) :
    (φ.substFVar j t).substFVar i x = φ.substFVar j (t.subst i x) := by
  induction φ with
  | mem t₁ t₂ | eq t₁ t₂ =>
    change t₁.fvars ∪ t₂.fvars ⊆ {j} at h
    rw [Finset.union_subset_iff] at h
    simp [dbTerm_substFVar_substFVar_of_subset h.1,
      dbTerm_substFVar_substFVar_of_subset h.2]
  | disj φ₁ φ₂ ih₁ ih₂ =>
    change φ₁.fvars ∪ φ₂.fvars ⊆ {j} at h
    rw [Finset.union_subset_iff] at h
    simp [ih₁ h.1, ih₂ h.2]
  | neg φ₁ ih | ex φ₁ ih =>
    simp [ih h]

private lemma subst_subst_of_supp_subset {A : HFFormula} {j : HFName} (h : A.supp ⊆ {j})
    (t : HFTerm) (i : HFName) (x : HFTerm) :
    (A.subst j t).subst i x = A.subst j (t.subst i x) := by
  ext
  simp only [HFFormula.toDB_subst]
  rw [HFFormula.supp_def] at h
  exact dbFormula_substFVar_substFVar_of_subset h t i x

private lemma supp_subst_of_supp_eq {A : HFFormula} {j : HFName} (h : A.supp = {j})
    (t : HFTerm) : (A.subst j t).supp = t.supp := by
  rw [HFFormula.supp_subst, h]
  simp

private lemma quotFm_all (k : HFName) (C : HFFormula) :
    quotFm (.all k C) = qAll (vquotDBFormula ∅ (C.toDB.abst k 0)) := by
  rw [HFFormula.all_def, quotFm_neg, quotFm_ex, HFFormula.toDB_neg]
  simp [vquotDBFormula_neg, qAll_def]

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

private lemma exists_seq_join {M : Type*} [HFStructure M] [IsHFModel M]
    {k₁ s₁ k₂ s₂ : M} (hs₁ : IsSeqIn M s₁ (succIn k₁)) (hs₂ : IsSeqIn M s₂ (succIn k₂))
    (val : M) :
    ∃ sum s m₂ : M, IsSeqIn M s (succIn sum) ∧
      HFStructure.mem k₁ sum ∧ HFStructure.mem m₂ sum ∧
      HFStructure.mem (pairIn sum val) s ∧
      (∀ v : M, HFStructure.mem (pairIn k₁ v) s₁ → HFStructure.mem (pairIn k₁ v) s) ∧
      (∀ v : M, HFStructure.mem (pairIn k₂ v) s₂ → HFStructure.mem (pairIn m₂ v) s) ∧
      (∀ m : M, HFStructure.mem m sum →
        (HFStructure.mem m (succIn k₁) ∧
          (∀ v : M, HFStructure.mem (pairIn m v) s → HFStructure.mem (pairIn m v) s₁) ∧
          (∀ v : M, HFStructure.mem (pairIn m v) s₁ → HFStructure.mem (pairIn m v) s) ∧
          ∀ p w : M, HFStructure.mem p m → HFStructure.mem (pairIn p w) s₁ →
            HFStructure.mem (pairIn p w) s) ∨
        (∃ j : M, HFStructure.mem j (succIn k₂) ∧
          (∀ v : M, HFStructure.mem (pairIn m v) s → HFStructure.mem (pairIn j v) s₂) ∧
          (∀ v : M, HFStructure.mem (pairIn j v) s₂ → HFStructure.mem (pairIn m v) s) ∧
          ∀ p w : M, HFStructure.mem p j → HFStructure.mem (pairIn p w) s₂ →
            ∃ q : M, HFStructure.mem q m ∧ HFStructure.mem (pairIn q w) s)) := by
  obtain ⟨s₁₂, sum, hadd, hs₁₂, hleft, hright⟩ := exists_seq_concat hs₁ hs₂
  have hs₁d := (isSeqIn_def M s₁ (succIn k₁)).1 hs₁
  have hs₂d := (isSeqIn_def M s₂ (succIn k₂)).1 hs₂
  have hk₂_ord : IsOrdIn M k₂ := hs₂d.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))
  obtain ⟨m₂, hm₂_add⟩ := exists_ordAddIn hs₁d.1 hk₂_ord
  have hm₂_mem : HFStructure.mem m₂ sum := hadd.lt_right hm₂_add (mem_succIn_iff.2 (Or.inr rfl))
  have hm₁_mem : HFStructure.mem k₁ (succIn k₁) := mem_succIn_iff.2 (Or.inr rfl)
  have hk₁_sum : HFStructure.mem k₁ sum := by
    have hz0 : HFStructure.mem HFStructure.zero (succIn k₂) :=
      ((isOrdIn_zero.subsetIn_iff_mem_or_eq hs₂d.1).1 (zero_subsetIn _)).resolve_right
        (succIn_ne_zero k₂).symm
    have hsuc : HFStructure.mem (succIn k₁) sum := hadd.lt_right (ordAddIn_zero hs₁d.1) hz0
    exact (subsetIn_def M _ _).1
      ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hadd.isOrdIn_sum).1 (succIn k₁) hsuc)
      k₁ hm₁_mem
  refine ⟨sum, HFStructure.eats s₁₂ (pairIn sum val), m₂, hs₁₂.snoc _, hk₁_sum, hm₂_mem,
    mem_eats_self _ _,
    fun v hv ↦ mem_eats_of_mem _ ((hleft k₁ hm₁_mem v).2 hv),
    fun v hv ↦ mem_eats_of_mem _ ((hright k₂ (mem_succIn_iff.2 (Or.inr rfl)) m₂ v hm₂_add).2 hv),
    fun m hmsum ↦ ?_⟩
  have hne_sum : m ≠ sum := fun heq ↦ not_mem_self sum (heq ▸ hmsum)
  rcases seq_of_ordAddIn_cases hadd hmsum with hm₁ | ⟨j, hj, hjm⟩
  · refine Or.inl ⟨hm₁,
      fun v hv ↦ (hleft m hm₁ v).1
        ((mem_eats_iff.1 hv).resolve_right fun h ↦ hne_sum (pairIn_inj.1 h).1),
      fun v hv ↦ mem_eats_of_mem _ ((hleft m hm₁ v).2 hv),
      fun p w hp hw ↦ ?_⟩
    have hps := (subsetIn_def M _ _).1
      ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₁d.1).1 m hm₁) p hp
    exact mem_eats_of_mem _ ((hleft p hps w).2 hw)
  · refine Or.inr ⟨j, hj,
      fun v hv ↦ (hright j hj m v hjm).1
        ((mem_eats_iff.1 hv).resolve_right fun h ↦ hne_sum (pairIn_inj.1 h).1),
      fun v hv ↦ mem_eats_of_mem _ ((hright j hj m v hjm).2 hv),
      fun p w hp hw ↦ ?_⟩
    have hps := (subsetIn_def M _ _).1
      ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hs₂d.1).1 j hj) p hp
    obtain ⟨q, hq_add⟩ := exists_ordAddIn hs₁d.1 (hs₂d.1.of_mem hps)
    exact ⟨q, hjm.lt_right hq_add hp, mem_eats_of_mem _ ((hright p hps q w hq_add).2 hw)⟩

end InternalHelpers

/-! ### Part 2: Semantic Provability Predicate `PfIn` and $\Sigma$-Formula `pfForm` -/

/-- Semantic internal provability predicate `PfIn extraAxiom M p` (`Pf` in Paulson): `p` is the
last entry of a finite internal derivation sequence whose entries are coded axioms
`IsAxiomIn extraAxiom M`, Modus Ponens applications, or existential introductions. -/
def PfIn (extraAxiom : HFFormula) (M : Type*) [HFStructure M] (p : M) : Prop :=
  ∃ k s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k p) s ∧
    ∀ m y : M, HFStructure.mem m (succIn k) → HFStructure.mem (pairIn m y) s →
      IsAxiomIn extraAxiom M y ∨
      (∃ m₁ m₂ a : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
        HFStructure.mem (pairIn m₁ (qImpIn a y)) s ∧ HFStructure.mem (pairIn m₂ a) s) ∨
      (∃ m₁ v a b a' : M, HFStructure.mem m₁ m ∧
        IsVarCodeIn M v ∧ IsFormIn M a ∧ IsFormIn M b ∧
        AbstFormIn M v HFStructure.zero a a' ∧
        AbstFormIn M v HFStructure.zero b b ∧
        HFStructure.mem (pairIn m₁ (qImpIn a b)) s ∧
        y = qImpIn (qExIn a') b)

theorem pfIn_def (extraAxiom : HFFormula) (M : Type*) [HFStructure M] (p : M) :
    PfIn extraAxiom M p ↔
      ∃ k s : M, IsSeqIn M s (succIn k) ∧ HFStructure.mem (pairIn k p) s ∧
        ∀ m y : M, HFStructure.mem m (succIn k) → HFStructure.mem (pairIn m y) s →
          IsAxiomIn extraAxiom M y ∨
          (∃ m₁ m₂ a : M, HFStructure.mem m₁ m ∧ HFStructure.mem m₂ m ∧
            HFStructure.mem (pairIn m₁ (qImpIn a y)) s ∧ HFStructure.mem (pairIn m₂ a) s) ∨
          (∃ m₁ v a b a' : M, HFStructure.mem m₁ m ∧
            IsVarCodeIn M v ∧ IsFormIn M a ∧ IsFormIn M b ∧
            AbstFormIn M v HFStructure.zero a a' ∧
            AbstFormIn M v HFStructure.zero b b ∧
            HFStructure.mem (pairIn m₁ (qImpIn a b)) s ∧
            y = qImpIn (qExIn a') b) := Iff.rfl

/-- Open schema formula in free variable `HFName.ofNat 0` expressing `PfIn extraAxiom`. -/
def pfSchema (extraAxiom : HFFormula) : HFFormula :=
  let vp := HFTerm.var (.ofNat 0)
  let vk := HFTerm.var (.ofNat 1); let vs := HFTerm.var (.ofNat 2)
  let vm := HFTerm.var (.ofNat 3); let vy := HFTerm.var (.ofNat 4)
  let vm₁ := HFTerm.var (.ofNat 5); let vm₂ := HFTerm.var (.ofNat 6)
  let va := HFTerm.var (.ofNat 7); let vv := HFTerm.var (.ofNat 8)
  let vb := HFTerm.var (.ofNat 9); let va' := HFTerm.var (.ofNat 10)
  .ex (.ofNat 1) (.ex (.ofNat 2)
    (.conj (isSeqForm vs vk.succ)
      (.conj (.mem (vk.pair vp) vs)
        (.all2 (.ofNat 3) vk.succ (.ex (.ofNat 4) (.conj
          (.mem (vm.pair vy) vs)
          (.disj (isAxiomForm extraAxiom vy)
            (.disj
              (.ex2 (.ofNat 5) vm (.ex2 (.ofNat 6) vm (.ex (.ofNat 7)
                (.conj (.mem (vm₁.pair (qImp va vy)) vs)
                  (.mem (vm₂.pair va) vs)))))
              (.ex2 (.ofNat 5) vm (.ex (.ofNat 8) (.ex (.ofNat 7) (.ex (.ofNat 9) (.ex (.ofNat 10)
                (.conj (isVarCodeForm vv)
                  (.conj (isFormForm va)
                    (.conj (isFormForm vb)
                      (.conj (abstFormForm vv .zero va va')
                        (.conj (abstFormForm vv .zero vb vb)
                          (.conj (.mem (vm₁.pair (qImp va vb)) vs)
                            (.eq vy (qImp (qEx va') vb)))))))))))))))))))))

theorem pfSchema_def (extraAxiom : HFFormula) :
    pfSchema extraAxiom =
      let vp := HFTerm.var (.ofNat 0)
      let vk := HFTerm.var (.ofNat 1); let vs := HFTerm.var (.ofNat 2)
      let vm := HFTerm.var (.ofNat 3); let vy := HFTerm.var (.ofNat 4)
      let vm₁ := HFTerm.var (.ofNat 5); let vm₂ := HFTerm.var (.ofNat 6)
      let va := HFTerm.var (.ofNat 7); let vv := HFTerm.var (.ofNat 8)
      let vb := HFTerm.var (.ofNat 9); let va' := HFTerm.var (.ofNat 10)
      .ex (.ofNat 1) (.ex (.ofNat 2)
        (.conj (isSeqForm vs vk.succ)
          (.conj (.mem (vk.pair vp) vs)
            (.all2 (.ofNat 3) vk.succ (.ex (.ofNat 4) (.conj
              (.mem (vm.pair vy) vs)
              (.disj (isAxiomForm extraAxiom vy)
                (.disj
                  (.ex2 (.ofNat 5) vm (.ex2 (.ofNat 6) vm (.ex (.ofNat 7)
                    (.conj (.mem (vm₁.pair (qImp va vy)) vs)
                      (.mem (vm₂.pair va) vs)))))
                  (.ex2 (.ofNat 5) vm
                    (.ex (.ofNat 8) (.ex (.ofNat 7) (.ex (.ofNat 9) (.ex (.ofNat 10)
                      (.conj (isVarCodeForm vv)
                        (.conj (isFormForm va)
                          (.conj (isFormForm vb)
                            (.conj (abstFormForm vv .zero va va')
                              (.conj (abstFormForm vv .zero vb vb)
                                (.conj (.mem (vm₁.pair (qImp va vb)) vs)
                                  (.eq vy (qImp (qEx va') vb))))))))))))))))))))) :=
  by rfl

/-- First-order $\Sigma$-formula expressing `PfIn extraAxiom` on `t` (`PfP` in `logic-paper.tex`
line 422). -/
def pfForm (extraAxiom : HFFormula) (t : HFTerm) : HFFormula :=
  (pfSchema extraAxiom).subst (.ofNat 0) t

theorem pfForm_def (extraAxiom : HFFormula) (t : HFTerm) :
    pfForm extraAxiom t = (pfSchema extraAxiom).subst (.ofNat 0) t := by rfl

private lemma supp_pfSchema (extraAxiom : HFFormula) :
    (pfSchema extraAxiom).supp = {HFName.ofNat 0} := by
  ext a
  simp only [pfSchema, HFFormula.supp_ex, HFFormula.supp_conj, supp_isSeqForm,
    HFFormula.supp_mem, HFTerm.supp_pair, HFTerm.supp_succ, HFTerm.supp_var,
    HFFormula.supp_all2, HFFormula.supp_disj, supp_isAxiomForm, HFFormula.supp_ex2,
    supp_isVarCodeForm, supp_isFormForm, supp_abstFormForm, HFFormula.supp_eq,
    supp_qImp, supp_qEx, HFTerm.supp_zero, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_singleton, Finset.notMem_empty, or_false]
  constructor
  · intro h
    by_contra h0
    rcases h with ⟨⟨h, h2⟩, h1⟩
    rcases h with h_seq | (h_mem | h_all)
    · rcases h_seq with rfl | rfl <;> simp at h2 h1
    · rcases h_mem with (rfl | rfl) | rfl <;> simp at h0 h1 h2
    · rcases h_all with ⟨rfl | ⟨h_y, h4⟩, h3⟩
      · simp at h1
      · rcases h_y with ((rfl | rfl) | rfl) |
            (h_ax |
              ⟨rfl | ⟨rfl | ⟨h_mp', h7⟩, h6⟩, h5⟩ |
              ⟨rfl | ⟨⟨⟨⟨h_ex, h10⟩, h9⟩, h7⟩, h8⟩, h5⟩)
        · simp at h3
        · simp at h4
        · simp at h2
        · simp [h_ax] at h4
        · simp at h3
        · simp at h3
        · rcases h_mp' with ((rfl | rfl | rfl) | rfl) | ((rfl | rfl) | rfl) <;>
            simp at h5 h7 h4 h2 h6
        · simp at h3
        · rcases h_ex with h_vc | h_fa | h_fb | h_aba | h_abb | h_m | h_eq
          · simp [h_vc] at h8
          · simp [h_fa] at h7
          · simp [h_fb] at h9
          · rcases h_aba with (rfl | rfl) | rfl <;> simp at h8 h7 h10
          · rcases h_abb with (rfl | rfl) | rfl <;> simp at h8 h9
          · rcases h_m with ((rfl | rfl | rfl) | rfl) <;> simp at h5 h7 h9 h2
          · rcases h_eq with rfl | rfl | rfl <;> simp at h4 h10 h9
  · rintro rfl
    simp [HFName.ofNat_inj]

@[simp, grind =] theorem supp_pfForm (extraAxiom : HFFormula) (t : HFTerm) :
    (pfForm extraAxiom t).supp = t.supp :=
  supp_subst_of_supp_eq (supp_pfSchema extraAxiom) t

@[simp, grind =] theorem subst_pfForm (extraAxiom : HFFormula) (t : HFTerm)
    (i : HFName) (x : HFTerm) :
    (pfForm extraAxiom t).subst i x = pfForm extraAxiom (t.subst i x) :=
  subst_subst_of_supp_subset (supp_pfSchema extraAxiom).subset t i x

private lemma evalIn_pfSchema {M : Type*} [HFStructure M] [IsHFModel M] (e : HFName → M)
    (extraAxiom : HFFormula) :
    (pfSchema extraAxiom).evalIn M e ↔ PfIn extraAxiom M (e (.ofNat 0)) := by
  rw [pfSchema_def, pfIn_def]
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, evalIn_isSeqForm, HFFormula.evalIn_mem,
    HFTerm.evalIn_pair, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var,
    Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte]
  refine exists_congr fun k ↦ exists_congr fun s ↦
    and_congr_right fun hs ↦ and_congr_right fun _ ↦ ?_
  rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp)]
  simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, HFFormula.evalIn_disj,
    HFFormula.evalIn_mem, evalIn_isAxiomForm, HFFormula.evalIn_ex2, evalIn_isVarCodeForm,
    evalIn_isFormForm, evalIn_abstFormForm, HFFormula.evalIn_eq, evalIn_qImp, evalIn_qEx,
    HFTerm.evalIn_pair, HFTerm.evalIn_succ_eq_succIn, HFTerm.evalIn_var, HFTerm.evalIn_zero,
    Function.update_apply, HFName.ofNat_inj, Nat.reduceEqDiff, ↓reduceIte]
  constructor
  · intro h m y hm hy
    obtain ⟨y', hy', hbody⟩ := h m hm
    obtain rfl : y = y' := hs.unique_val hy hy'
    rcases hbody with hax | ⟨m₁, hm₁, m₂, hm₂, a, ha1, ha2⟩ |
        ⟨m₁, hm₁, v, a, b, a', hv, ha, hb, haa', hbb, hab, heq⟩
    · exact Or.inl hax
    · exact Or.inr (Or.inl ⟨m₁, m₂, a, hm₁, hm₂, ha1, ha2⟩)
    · exact Or.inr (Or.inr ⟨m₁, v, a, b, a', hm₁, hv, ha, hb, haa', hbb, hab, heq⟩)
  · intro h m hm
    obtain ⟨y, hy⟩ := ((isSeqIn_def M s (succIn k)).1 hs).2.2.1 m hm
    refine ⟨y, hy, ?_⟩
    rcases h m y hm hy with hax | ⟨m₁, m₂, a, hm₁, hm₂, ha1, ha2⟩ |
        ⟨m₁, v, a, b, a', hm₁, hv, ha, hb, haa', hbb, hab, heq⟩
    · exact Or.inl hax
    · exact Or.inr (Or.inl ⟨m₁, hm₁, m₂, hm₂, a, ha1, ha2⟩)
    · exact Or.inr (Or.inr ⟨m₁, hm₁, v, a, b, a', hv, ha, hb, haa', hbb, hab, heq⟩)

@[simp, grind =] theorem evalIn_pfForm {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) (extraAxiom : HFFormula) (t : HFTerm) :
    (pfForm extraAxiom t).evalIn M e ↔ PfIn extraAxiom M (t.evalIn M e) := by
  rw [pfForm_def, HFFormula.evalIn_subst, evalIn_pfSchema, Function.update_self]

private lemma isSigma_pfSchema (outerExtra extraAxiom : HFFormula) :
    IsSigma outerExtra (pfSchema extraAxiom) := by
  rw [pfSchema_def]
  refine IsSigma.ex _ (IsSigma.ex _ ((isSigma_isSeqForm _ _ _).conj
    ((isSigma_mem _ _ _).conj (IsSigma.all2 (by simp [HFName.ofNat_inj]) (IsSigma.ex _
      ((isSigma_mem _ _ _).conj ((isSigma_isAxiomForm _ extraAxiom _).disj
        ((IsSigma.ex2 _ _ (IsSigma.ex2 _ _ (IsSigma.ex _
          ((isSigma_mem _ _ _).conj (isSigma_mem _ _ _))))).disj
        (IsSigma.ex2 _ _ (IsSigma.ex _ (IsSigma.ex _ (IsSigma.ex _ (IsSigma.ex _
          ((isSigma_isVarCodeForm _ _).conj ((isSigma_isFormForm _ _).conj
            ((isSigma_isFormForm _ _).conj ((isSigma_abstFormForm _ _ _ _ _).conj
              ((isSigma_abstFormForm _ _ _ _ _).conj ((isSigma_mem _ _ _).conj
                (isSigma_eq _ _ _))))))))))))))))))))

/-- `pfForm extraAxiom t` is a $\Sigma$-formula relative to any `outerExtra`. -/
theorem isSigma_pfForm (outerExtra extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma outerExtra (pfForm extraAxiom t) :=
  (isSigma_pfSchema outerExtra extraAxiom).subst (.ofNat 0) t

/-! ### Part 3: Well-Formedness Soundness and Basic `PfIn` Constructors -/

/-- If a coded implication `qImpIn a b` satisfies `IsFormIn M`, then so does its consequent `b`. -/
theorem IsFormIn.right_of_qImpIn {M : Type*} [HFStructure M] [IsHFModel M] {a b : M}
    (h : IsFormIn M (qImpIn a b)) : IsFormIn M b := by
  rw [isFormIn_def] at h
  obtain ⟨k, s, hs, hmem, hstep⟩ := h
  have hsd := (isSeqIn_def M s (succIn k)).1 hs
  have hsd_tr : IsTransIn M (succIn k) := ((isOrdIn_def M _).1 hsd.1).1
  have hk_ord : IsOrdIn M k := hsd.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))
  rcases hstep k (qImpIn a b) (mem_succIn_iff.2 (Or.inr rfl)) hmem with
    ⟨t₁, t₂, _, _, hmem_eq | heq_eq⟩ | ⟨_, m₂, _, w, _, hm₂, _, hw, hmk⟩
  · rw [qImpIn_def] at hmem_eq
    exact False.elim (qMemIn_ne_qDisjIn _ _ _ _ hmem_eq.symm)
  · rw [qImpIn_def] at heq_eq
    exact False.elim (qEqIn_ne_qDisjIn _ _ _ _ heq_eq.symm)
  · rw [qImpIn_def, makeFormIn_def] at hmk
    rcases hmk with hdisj | hneg | ⟨_, _, _, hex⟩
    · obtain ⟨_, rfl⟩ := qDisjIn_inj.1 hdisj
      have hsm₂ : HFStructure.mem (succIn m₂) (succIn k) := hk_ord.succIn_mem_succIn hm₂
      obtain ⟨s', _, hs', hs'_mp⟩ := hs.restrict hsm₂
      have hs'd := (isSeqIn_def M s' (succIn m₂)).1 hs'
      have hs'_tr : IsTransIn M (succIn m₂) := ((isOrdIn_def M _).1 hs'd.1).1
      rw [isFormIn_def]
      refine ⟨m₂, s', hs', (hs'_mp m₂ b (mem_succIn_iff.2 (Or.inr rfl))).2 hw, fun m y hm hy ↦ ?_⟩
      have hm_k : HFStructure.mem m (succIn k) :=
        (subsetIn_def M _ _).1 ((isTransIn_def M _).1 hsd_tr (succIn m₂) hsm₂) m hm
      have hy_s : HFStructure.mem (pairIn m y) s := (hs'_mp m y hm).1 hy
      rcases hstep m y hm_k hy_s with hatom | ⟨p₁, p₂, u', w', hp₁, hp₂, hu', hw', hmk'⟩
      · exact Or.inl hatom
      · refine Or.inr ⟨p₁, p₂, u', w', hp₁, hp₂, ?_, ?_, hmk'⟩
        · exact (hs'_mp p₁ u'
            ((subsetIn_def M _ _).1 ((isTransIn_def M _).1 hs'_tr m hm) p₁ hp₁)).2 hu'
        · exact (hs'_mp p₂ w'
            ((subsetIn_def M _ _).1 ((isTransIn_def M _).1 hs'_tr m hm) p₂ hp₂)).2 hw'
    · exact False.elim (qDisjIn_ne_qNegIn _ _ _ hneg)
    · exact False.elim (qDisjIn_ne_qExIn _ _ _ hex)

/-- Every internally provable formula code satisfies `IsFormIn`. -/
theorem PfIn.isFormIn {extraAxiom : HFFormula} {M : Type*} [HFStructure M] [IsHFModel M]
    {p : M} (hp : PfIn extraAxiom M p) : IsFormIn M p := by
  obtain ⟨k, s, hs, hmem, hstep⟩ := hp
  have hsd := (isSeqIn_def M s (succIn k)).1 hs
  have hs_sub : ∀ {a b : M}, HFStructure.mem a (succIn k) →
      HFStructure.mem b a → HFStructure.mem b (succIn k) :=
    fun ha hb ↦ (subsetIn_def M _ _).1
      ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hsd.1).1 _ ha) _ hb
  have hdef : IsDefinablePred M (fun m ↦ HFStructure.mem m (succIn k) →
      ∀ y : M, HFStructure.mem (pairIn m y) s → IsFormIn M y) := by
    let e : HFName → M := fun a ↦ if a.idx = 1 then succIn k else s
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 3)
      (.imp (.mem ((fv 0).pair (fv 3)) (fv 2)) (isFormForm (fv 3)))),
      .ofNat 0, e, fun _ ↦ by simp [fv, e]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun m _ ih hm y hy ↦ ?_)
    (hsd.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))) (mem_succIn_iff.2 (Or.inr rfl)) p hmem
  rcases hstep m y hm hy with hax | ⟨m₁, _, a, hm₁, _, ha, _⟩ |
      ⟨_, v, a, b, _, _, _, ha, hb, haa', _, _, rfl⟩
  · exact hax.isFormIn
  · exact (ih m₁ hm₁ (hs_sub hm hm₁) (qImpIn a y) ha).right_of_qImpIn
  · exact (ha.qEx v haa').qImp hb

section PfInConstructors

variable {extraAxiom : HFFormula} {M : Type*} [HFStructure M] [IsHFModel M]

/-- Every coded axiom `IsAxiomIn extraAxiom M p` is internally provable in `PfIn`. -/
theorem PfIn.of_axiom {p : M} (hp : IsAxiomIn extraAxiom M p) : PfIn extraAxiom M p :=
  ⟨HFStructure.zero, singletonIn (pairIn HFStructure.zero p),
    by rw [singletonIn_def]; exact isSeqIn_zero.snoc _,
    mem_singletonIn_iff.2 rfl, fun _ _ _ hy ↦
      Or.inl ((pairIn_inj.1 (mem_singletonIn_iff.1 hy)).2 ▸ hp)⟩

/-- Coded extra axiom rule for `PfIn`. -/
theorem PfIn.extra {p : M} (hp : IsExtraAxIn extraAxiom M p) : PfIn extraAxiom M p :=
  PfIn.of_axiom ((isAxiomIn_def extraAxiom M p).2 (Or.inl hp))

/-- Coded Boolean axiom rule for `PfIn`. -/
theorem PfIn.bool {p : M} (hp : IsBoolAxIn M p) : PfIn extraAxiom M p :=
  PfIn.of_axiom ((isAxiomIn_def extraAxiom M p).2 (Or.inr (Or.inl hp)))

/-- Coded equality axiom rule for `PfIn`. -/
theorem PfIn.eq {p : M} (hp : IsEqAxIn M p) : PfIn extraAxiom M p :=
  PfIn.of_axiom ((isAxiomIn_def extraAxiom M p).2 (Or.inr (Or.inr (Or.inl hp))))

/-- Coded special quantifier axiom rule for `PfIn`. -/
theorem PfIn.spec {p : M} (hp : IsSpecAxIn M p) : PfIn extraAxiom M p :=
  PfIn.of_axiom ((isAxiomIn_def extraAxiom M p).2 (Or.inr (Or.inr (Or.inr (Or.inl hp)))))

/-- Coded HF axiom rule for `PfIn`. -/
theorem PfIn.hf {p : M} (hp : IsHFAxIn M p) : PfIn extraAxiom M p :=
  PfIn.of_axiom ((isAxiomIn_def extraAxiom M p).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))

/-- Coded induction axiom rule for `PfIn`. -/
theorem PfIn.ind {p : M} (hp : IsIndAxIn M p) : PfIn extraAxiom M p :=
  PfIn.of_axiom ((isAxiomIn_def extraAxiom M p).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))

/-- Modus Ponens closure rule for `PfIn`. -/
theorem PfIn.mp {a b : M} (hab : PfIn extraAxiom M (qImpIn a b))
    (ha : PfIn extraAxiom M a) : PfIn extraAxiom M b := by
  obtain ⟨k₁, s₁, hs₁, hmem₁, hstep₁⟩ := hab
  obtain ⟨k₂, s₂, hs₂, hmem₂, hstep₂⟩ := ha
  obtain ⟨sum, s, m₂, hs, hk₁_sum, hm₂_sum, hval, hmap₁, hmap₂, hcases⟩ :=
    exists_seq_join hs₁ hs₂ b
  refine ⟨sum, s, hs, hval, fun m y hm hy ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmsum | rfl
  · rcases hcases m hmsum with ⟨hm₁, hfrom, _, hsub⟩ | ⟨j, hj, hfrom, _, hsub⟩
    · rcases hstep₁ m y hm₁ (hfrom y hy) with hax | ⟨p₁, p₂, c, hp₁, hp₂, hc₁, hc₂⟩ |
          ⟨p₁, v, c, d, c', hp₁, hv, hc, hd, hca, hdb, hcd, heq⟩
      · exact Or.inl hax
      · exact Or.inr (Or.inl ⟨p₁, p₂, c, hp₁, hp₂, hsub _ _ hp₁ hc₁, hsub _ _ hp₂ hc₂⟩)
      · exact Or.inr (Or.inr ⟨p₁, v, c, d, c', hp₁, hv, hc, hd, hca, hdb,
          hsub _ _ hp₁ hcd, heq⟩)
    · rcases hstep₂ j y hj (hfrom y hy) with hax | ⟨p₁, p₂, c, hp₁, hp₂, hc₁, hc₂⟩ |
          ⟨p₁, v, c, d, c', hp₁, hv, hc, hd, hca, hdb, hcd, heq⟩
      · exact Or.inl hax
      · obtain ⟨q₁, hq₁, hsq₁⟩ := hsub p₁ _ hp₁ hc₁
        obtain ⟨q₂, hq₂, hsq₂⟩ := hsub p₂ _ hp₂ hc₂
        exact Or.inr (Or.inl ⟨q₁, q₂, c, hq₁, hq₂, hsq₁, hsq₂⟩)
      · obtain ⟨q₁, hq₁, hsq₁⟩ := hsub p₁ _ hp₁ hcd
        exact Or.inr (Or.inr ⟨q₁, v, c, d, c', hq₁, hv, hc, hd, hca, hdb, hsq₁, heq⟩)
  · obtain rfl : y = b := hs.unique_val hy hval
    exact Or.inr (Or.inl ⟨k₁, m₂, a, hk₁_sum, hm₂_sum, hmap₁ _ hmem₁, hmap₂ _ hmem₂⟩)

/-- Existential introduction closure rule for `PfIn`. -/
theorem PfIn.exists_intro {v a b a' : M} (hv : IsVarCodeIn M v) (ha : IsFormIn M a)
    (hb : IsFormIn M b) (haa' : AbstFormIn M v HFStructure.zero a a')
    (hbb : AbstFormIn M v HFStructure.zero b b) (h : PfIn extraAxiom M (qImpIn a b)) :
    PfIn extraAxiom M (qImpIn (qExIn a') b) := by
  obtain ⟨k, s, hs, hmem, hstep⟩ := h
  refine ⟨succIn k, HFStructure.eats s (pairIn (succIn k) (qImpIn (qExIn a') b)),
    hs.snoc _, mem_eats_self _ _, fun m y hm hy ↦ ?_⟩
  rcases mem_succIn_iff.1 hm with hmk | rfl
  · have hne : m ≠ succIn k := fun heq ↦ not_mem_self (succIn k) (heq ▸ hmk)
    have hy_s : HFStructure.mem (pairIn m y) s :=
      (mem_eats_iff.1 hy).resolve_right fun heq ↦ hne (pairIn_inj.1 heq).1
    rcases hstep m y hmk hy_s with hax | ⟨m₁, m₂, c, hm₁, hm₂, hc₁, hc₂⟩ |
        ⟨m₁, w, c, d, c', hm₁, hw, hc, hd, hca, hdb, hcd, heq⟩
    · exact Or.inl hax
    · exact Or.inr (Or.inl ⟨m₁, m₂, c, hm₁, hm₂, mem_eats_of_mem _ hc₁, mem_eats_of_mem _ hc₂⟩)
    · exact Or.inr (Or.inr ⟨m₁, w, c, d, c', hm₁, hw, hc, hd, hca, hdb,
        mem_eats_of_mem _ hcd, heq⟩)
  · obtain rfl : y = qImpIn (qExIn a') b := (hs.snoc _).unique_val hy (mem_eats_self _ _)
    exact Or.inr (Or.inr ⟨k, v, a, b, a', mem_succIn_iff.2 (Or.inr rfl), hv, ha, hb,
      haa', hbb, mem_eats_of_mem _ hmem, rfl⟩)

/-- Internal Boolean axiom `K`: `PfIn` derives `a → (b → a)`. -/
theorem PfIn.axK {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b) :
    PfIn extraAxiom M (qImpIn a (qImpIn b a)) :=
  PfIn.bool ((isBoolAxIn_def M _).2 ⟨a, b, a, ha, hb, ha, Or.inl rfl⟩)

/-- Internal Boolean axiom `S`: `PfIn` derives `(a → (b → c)) → ((a → b) → (a → c))`. -/
theorem PfIn.axS {a b c : M} (ha : IsFormIn M a) (hb : IsFormIn M b) (hc : IsFormIn M c) :
    PfIn extraAxiom M (qImpIn (qImpIn a (qImpIn b c)) (qImpIn (qImpIn a b) (qImpIn a c))) :=
  PfIn.bool ((isBoolAxIn_def M _).2 ⟨a, b, c, ha, hb, hc, Or.inr (Or.inl rfl)⟩)

/-- Internal contraposition axiom: `PfIn` derives `(¬b → ¬a) → (a → b)`. -/
theorem PfIn.axContra {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b) :
    PfIn extraAxiom M (qImpIn (qImpIn (qNegIn b) (qNegIn a)) (qImpIn a b)) :=
  PfIn.bool ((isBoolAxIn_def M _).2 ⟨a, b, a, ha, hb, ha, Or.inr (Or.inr (Or.inl rfl))⟩)

/-- Internal identity implication: `PfIn` derives `a → a`. -/
theorem PfIn.imp_self {a : M} (ha : IsFormIn M a) : PfIn extraAxiom M (qImpIn a a) :=
  PfIn.mp (PfIn.mp (PfIn.axS ha (ha.qImp ha) ha) (PfIn.axK ha (ha.qImp ha))) (PfIn.axK ha ha)

/-- Internal prefixing with a hypothesis: `PfIn` derives `a → b` from `b`. -/
theorem PfIn.imp_of_right {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b)
    (h : PfIn extraAxiom M b) : PfIn extraAxiom M (qImpIn a b) :=
  PfIn.mp (PfIn.axK hb ha) h

/-- Internal implication transitivity in `PfIn`. -/
theorem PfIn.imp_trans {a b c : M} (ha : IsFormIn M a) (hb : IsFormIn M b) (hc : IsFormIn M c)
    (hbc : PfIn extraAxiom M (qImpIn b c)) (hab : PfIn extraAxiom M (qImpIn a b)) :
    PfIn extraAxiom M (qImpIn a c) :=
  PfIn.mp (PfIn.mp (PfIn.axS ha hb hc) (PfIn.imp_of_right ha (hb.qImp hc) hbc)) hab

/-- Internal antecedent permutation: `PfIn` derives `(a → (b → c)) → (b → (a → c))`. -/
theorem PfIn.imp_swap {a b c : M} (ha : IsFormIn M a) (hb : IsFormIn M b) (hc : IsFormIn M c) :
    PfIn extraAxiom M (qImpIn (qImpIn a (qImpIn b c)) (qImpIn b (qImpIn a c))) := by
  have hp : IsFormIn M (qImpIn (qImpIn a b) (qImpIn a c)) := (ha.qImp hb).qImp (ha.qImp hc)
  have h1 : PfIn extraAxiom M (qImpIn (qImpIn a (qImpIn b c)) (qImpIn (qImpIn a b) (qImpIn a c))) :=
    PfIn.axS ha hb hc
  have h2 : PfIn extraAxiom M
      (qImpIn (qImpIn (qImpIn a b) (qImpIn a c)) (qImpIn b (qImpIn a b))) :=
    PfIn.imp_of_right hp (hb.qImp (ha.qImp hb)) (PfIn.axK hb ha)
  have hQ : PfIn extraAxiom M
      (qImpIn (qImpIn (qImpIn a b) (qImpIn a c)) (qImpIn b (qImpIn (qImpIn a b) (qImpIn a c)))) :=
    PfIn.axK hp hb
  have hR : PfIn extraAxiom M
      (qImpIn (qImpIn (qImpIn a b) (qImpIn a c))
        (qImpIn (qImpIn b (qImpIn a b)) (qImpIn b (qImpIn a c)))) :=
    PfIn.imp_trans hp (hb.qImp ((ha.qImp hb).qImp (ha.qImp hc)))
      ((hb.qImp (ha.qImp hb)).qImp (hb.qImp (ha.qImp hc)))
      (PfIn.axS hb (ha.qImp hb) (ha.qImp hc)) hQ
  have h4 := PfIn.mp (PfIn.mp (PfIn.axS hp (hb.qImp (ha.qImp hb)) (hb.qImp (ha.qImp hc))) hR) h2
  exact PfIn.imp_trans (ha.qImp (hb.qImp hc)) hp (hb.qImp (ha.qImp hc)) h4 h1

/-- Internal negation-implication elimination: from `PfIn` deriving `a`, derive `¬a → b`. -/
theorem PfIn.neg_elim_imp {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b)
    (h : PfIn extraAxiom M a) : PfIn extraAxiom M (qImpIn (qNegIn a) b) := by
  have h1 : PfIn extraAxiom M (qImpIn (qNegIn a) (qImpIn a b)) :=
    PfIn.imp_trans ha.qNeg (hb.qNeg.qImp ha.qNeg) (ha.qImp hb)
      (PfIn.axContra ha hb) (PfIn.axK ha.qNeg hb.qNeg)
  exact PfIn.mp (PfIn.mp (PfIn.imp_swap ha.qNeg ha hb) h1) h

/-- Internal truth rule: `PfIn` derives `qTruIn M` (`0 = 0`) in every `IsHFModel M`. -/
theorem PfIn.tru : PfIn extraAxiom M (qTruIn M) := by
  let vx : M := (quotTerm (.var (.ofNat 0))).evalIn M (fun _ ↦ HFStructure.zero)
  have hv : IsVarCodeIn M vx :=
    isVarCodeIn_evalIn_quotTerm_var (fun _ ↦ HFStructure.zero) (.ofNat 0)
  let t₀ : M := qEqIn vx vx
  have ht₀ : PfIn extraAxiom M t₀ :=
    PfIn.eq ((isEqAxIn_def M t₀).2 ⟨vx, vx, vx, hv, hv, hv, Or.inl rfl⟩)
  have ht₀_form : IsFormIn M t₀ := IsFormIn.qEq hv.isTermIn hv.isTermIn
  let b : M := qTruIn M
  have hb_form : IsFormIn M b := IsFormIn.qTru
  have h1 : PfIn extraAxiom M (qImpIn (qNegIn t₀) b) := PfIn.neg_elim_imp ht₀_form hb_form ht₀
  let t₀' : M := qNegIn (qEqIn (qBVarIn HFStructure.zero) (qBVarIn HFStructure.zero))
  have habs_t₀ : AbstFormIn M vx HFStructure.zero (qNegIn t₀) t₀' :=
    (AbstFormIn.qEq isOrdIn_zero (AbstTermIn.var_eq hv HFStructure.zero)
      (AbstTermIn.var_eq hv HFStructure.zero)).qNeg
  have habs_b : AbstFormIn M vx HFStructure.zero b b := by
    dsimp only [b]; rw [qTruIn_def]
    exact AbstFormIn.qEq isOrdIn_zero (AbstTermIn.zero vx HFStructure.zero)
      (AbstTermIn.zero vx HFStructure.zero)
  have h2 : PfIn extraAxiom M (qImpIn (qExIn t₀') b) :=
    PfIn.exists_intro hv ht₀_form.qNeg hb_form habs_t₀ habs_b h1
  have hsub : SubstFormIn M vx HFStructure.zero (qNegIn t₀) (qNegIn b) := by
    dsimp only [t₀, b]; rw [qTruIn_def]
    exact (SubstFormIn.qEq (SubstTermIn.var_eq hv HFStructure.zero)
      (SubstTermIn.var_eq hv HFStructure.zero)).qNeg
  have hspec : PfIn extraAxiom M (qImpIn (qNegIn b) (qExIn t₀')) :=
    PfIn.spec ((isSpecAxIn_def M _).2 ⟨qNegIn t₀, vx, HFStructure.zero, qNegIn b, t₀',
      ht₀_form.qNeg, hb_form.qNeg, hv, isTermIn_zero, hsub, habs_t₀, rfl⟩)
  have hnb_b : PfIn extraAxiom M (qImpIn (qNegIn b) b) :=
    PfIn.imp_trans hb_form.qNeg (ht₀_form.qNeg.qEx vx habs_t₀) hb_form h2 hspec
  have hc : PfIn extraAxiom M (qImpIn (qNegIn b) (qImpIn b (qNegIn t₀))) :=
    PfIn.imp_trans hb_form.qNeg (ht₀_form.qNeg.qNeg.qImp hb_form.qNeg) (hb_form.qImp ht₀_form.qNeg)
      (PfIn.axContra hb_form ht₀_form.qNeg) (PfIn.axK hb_form.qNeg ht₀_form.qNeg.qNeg)
  have hnb_nt₀ : PfIn extraAxiom M (qImpIn (qNegIn b) (qNegIn t₀)) :=
    PfIn.mp (PfIn.mp (PfIn.axS hb_form.qNeg hb_form ht₀_form.qNeg) hc) hnb_b
  exact PfIn.mp (PfIn.mp (PfIn.axContra ht₀_form hb_form) hnb_nt₀) ht₀

/-- Pure-HF internal provability (`PfIn .tru`) lifts to any arbitrary `extraAxiom`. -/
theorem PfIn.of_tru {p : M} (hp : PfIn .tru M p) : PfIn extraAxiom M p := by
  obtain ⟨k, s, hs, hmem, hstep⟩ := hp
  have hsd := (isSeqIn_def M s (succIn k)).1 hs
  have hs_sub : ∀ {a b : M}, HFStructure.mem a (succIn k) →
      HFStructure.mem b a → HFStructure.mem b (succIn k) :=
    fun ha hb ↦ (subsetIn_def M _ _).1
      ((isTransIn_def M _).1 ((isOrdIn_def M _).1 hsd.1).1 _ ha) _ hb
  have hdef : IsDefinablePred M (fun m ↦ HFStructure.mem m (succIn k) →
      ∀ y : M, HFStructure.mem (pairIn m y) s → PfIn extraAxiom M y) := by
    let e : HFName → M := fun a ↦ if a.idx = 1 then succIn k else s
    let fv (j : ℕ) : HFTerm := .var (HFName.ofNat j)
    refine (isDefinablePred_def M _).2 ⟨.imp (.mem (fv 0) (fv 1)) (.all (.ofNat 3)
      (.imp (.mem ((fv 0).pair (fv 3)) (fv 2)) (pfForm extraAxiom (fv 3)))),
      .ofNat 0, e, fun _ ↦ by simp [fv, e]⟩
  refine IsOrdIn.strong_induction_of_definable hdef (fun m _ ih hm y hy ↦ ?_)
    (hsd.1.of_mem (mem_succIn_iff.2 (Or.inr rfl))) (mem_succIn_iff.2 (Or.inr rfl)) p hmem
  rcases hstep m y hm hy with hax | ⟨m₁, m₂, a, hm₁, hm₂, ha, hma⟩ |
      ⟨m₁, v, a, b, a', hm₁, hv, ha, hb, haa', hbb, hab, rfl⟩
  · rw [isAxiomIn_def] at hax
    rcases hax with hex | hb | heq | hsp | hhf | hind
    · rw [isExtraAxIn_def, quotFm_tru, evalIn_qTru] at hex
      exact hex ▸ PfIn.tru
    · exact PfIn.bool hb
    · exact PfIn.eq heq
    · exact PfIn.spec hsp
    · exact PfIn.hf hhf
    · exact PfIn.ind hind
  · exact PfIn.mp (ih m₁ hm₁ (hs_sub hm hm₁) (qImpIn a y) ha) (ih m₂ hm₂ (hs_sub hm hm₂) a hma)
  · exact PfIn.exists_intro hv ha hb haa' hbb (ih m₁ hm₁ (hs_sub hm hm₁) (qImpIn a b) hab)

/-- Every theorem of Świerczkowski's linear calculus `LinearHFThm extraAxiom A` is internally
provable (`PfIn extraAxiom M ⌜A⌝`) in every `IsHFModel M`, without needing `extraAxiom` valid
in `M`. -/
theorem PfIn.of_linearHFThm (e : HFName → M) {A : HFFormula} (h : LinearHFThm extraAxiom A) :
    PfIn extraAxiom M ((quotFm A).evalIn M e) := by
  induction h with
  | extra =>
    refine PfIn.extra ?_
    rw [isExtraAxIn_def]
    exact HFTerm.evalIn_eq_of_isClosed M (isClosed_quotFm extraAxiom) e _
  | @bool A hA =>
    rw [mem_booleanAxioms_iff] at hA
    obtain ⟨X, Y, Z, hdisj⟩ := hA
    refine PfIn.bool ((isBoolAxIn_def M _).2 ⟨(quotFm X).evalIn M e, (quotFm Y).evalIn M e,
      (quotFm Z).evalIn M e, isFormIn_quotFm e X, isFormIn_quotFm e Y, isFormIn_quotFm e Z, ?_⟩)
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [quotFm_imp, quotFm_neg, quotFm_disj, evalIn_qImp, evalIn_qNeg, evalIn_qDisj]
  | @eq A hA =>
    rw [mem_equalityAxioms_iff] at hA
    obtain ⟨x, y, z, hdisj⟩ := hA
    refine PfIn.eq ((isEqAxIn_def M _).2 ⟨(quotTerm (.var x)).evalIn M e,
      (quotTerm (.var y)).evalIn M e, (quotTerm (.var z)).evalIn M e,
      isVarCodeIn_evalIn_quotTerm_var e x, isVarCodeIn_evalIn_quotTerm_var e y,
      isVarCodeIn_evalIn_quotTerm_var e z, ?_⟩)
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [quotFm_imp, quotFm_eq, quotFm_mem, quotTerm_eats, evalIn_qImp, evalIn_qEq, evalIn_qMem,
        evalIn_qEats]
  | @spec A hA =>
    rw [mem_specialAxioms_iff] at hA
    obtain ⟨B, i, T, rfl⟩ := hA
    refine PfIn.spec ((isSpecAxIn_def M _).2 ⟨(quotFm B).evalIn M e,
      (quotTerm (.var i)).evalIn M e, (quotTerm T).evalIn M e,
      (quotFm (B.subst i T)).evalIn M e, (vquotDBFormula ∅ (B.toDB.abst i 0)).evalIn M e,
      isFormIn_quotFm e B, isFormIn_quotFm e (B.subst i T),
      isVarCodeIn_evalIn_quotTerm_var e i, isTermIn_quotTerm e T,
      substFormIn_quotFm e B i T,
      by simpa [quotFm_def, vquotFm_def] using abstFormIn_dbFormula e B.toDB i 0,
      by simp [quotFm_imp, quotFm_ex, evalIn_qImp, evalIn_qEx]⟩)
  | @hf A hA =>
    rw [mem_hfAxioms_iff] at hA
    refine PfIn.hf ((isHFAxIn_def M _).2 ?_)
    rcases hA with rfl | rfl
    · left; exact HFTerm.evalIn_eq_of_isClosed M (isClosed_quotFm hf1Axiom) e _
    · right; exact HFTerm.evalIn_eq_of_isClosed M (isClosed_quotFm hf2Axiom) e _
  | @ind A hA =>
    rw [mem_inductionAxioms_iff] at hA
    obtain ⟨A, i', vx', vy', hvx, hvxi, hvy, hvyi, hvyx, rfl⟩ := hA
    let B : HFFormula :=
      (A.subst i' (.var vx')).imp
        ((A.subst i' (.var vy')).imp (A.subst i' (.eats (.var vx') (.var vy'))))
    refine PfIn.ind ((isIndAxIn_def M _).2 ⟨(quotFm A).evalIn M e,
      (quotTerm (.var i')).evalIn M e,
      (quotTerm (.var vx')).evalIn M e,
      (quotTerm (.var vy')).evalIn M e,
      (quotFm (A.subst i' .zero)).evalIn M e,
      (quotFm (A.subst i' (.var vx'))).evalIn M e,
      (quotFm (A.subst i' (.var vy'))).evalIn M e,
      (quotFm (A.subst i' (.eats (.var vx') (.var vy')))).evalIn M e,
      (vquotDBFormula ∅ (B.toDB.abst vy' 0)).evalIn M e,
      (vquotDBFormula ∅ ((HFFormula.all vy' B).toDB.abst vx' 0)).evalIn M e,
      (vquotDBFormula ∅ (A.toDB.abst i' 0)).evalIn M e,
      isFormIn_quotFm e A, isFormIn_quotFm e _, isFormIn_quotFm e _,
      isFormIn_quotFm e _, isFormIn_quotFm e _,
      isVarCodeIn_evalIn_quotTerm_var e i',
      isVarCodeIn_evalIn_quotTerm_var e vx',
      isVarCodeIn_evalIn_quotTerm_var e vy',
      fun h ↦ hvxi (by simpa using (evalIn_quotTerm_inj M e).1 h),
      fun h ↦ hvyi (by simpa using (evalIn_quotTerm_inj M e).1 h),
      fun h ↦ hvyx (by simpa using (evalIn_quotTerm_inj M e).1 h),
      by simpa using (abstFormIn_notMem_supp_iff e vx' A).1 hvx,
      by simpa using (abstFormIn_notMem_supp_iff e vy' A).1 hvy,
      by simpa using substFormIn_quotFm e A i' .zero,
      substFormIn_quotFm e A i' (.var vx'),
      substFormIn_quotFm e A i' (.var vy'),
      by simpa [quotTerm_eats, evalIn_qEats] using
        substFormIn_quotFm e A i' (.eats (.var vx') (.var vy')),
      by
        have h := abstFormIn_dbFormula e B.toDB vy' 0
        rw [← vquotFm_def, ← quotFm_def] at h
        simpa [B, quotFm_imp, evalIn_qImp] using h,
      by
        have h := abstFormIn_dbFormula e (HFFormula.all vy' B).toDB vx' 0
        rw [← vquotFm_def, ← quotFm_def] at h
        simpa [quotFm_all, evalIn_qAll] using h,
      by simpa [quotFm_def, vquotFm_def] using abstFormIn_dbFormula e A.toDB i' 0,
      by simp [B, quotFm_imp, quotFm_conj, quotFm_all, evalIn_qImp, evalIn_qConj, evalIn_qAll]⟩)
  | mp _ _ ih₁ ih₂ =>
    rw [quotFm_imp, evalIn_qImp] at ih₁
    exact PfIn.mp ih₁ ih₂
  | @exists_intro C D i _ hiD ih =>
    rw [quotFm_imp, evalIn_qImp] at ih
    rw [quotFm_imp, quotFm_ex, evalIn_qImp, evalIn_qEx]
    exact PfIn.exists_intro (isVarCodeIn_evalIn_quotTerm_var e i) (isFormIn_quotFm e C)
      (isFormIn_quotFm e D)
      (by simpa [quotFm_def, vquotFm_def] using abstFormIn_dbFormula e C.toDB i 0)
      (by simpa using (abstFormIn_notMem_supp_iff e i D).1 hiD) ih

/-- Every theorem `HFThm extraAxiom ∅ A` is internally provable (`PfIn extraAxiom M ⌜A⌝`) in
every `IsHFModel M`, without needing `extraAxiom` valid in `M`. -/
theorem PfIn.of_hfthm (e : HFName → M) {A : HFFormula} (h : HFThm extraAxiom ∅ A) :
    PfIn extraAxiom M ((quotFm A).evalIn M e) :=
  PfIn.of_linearHFThm e (HFThm.empty_iff_linear.1 h)

end PfInConstructors

/-! ### Part 4: Standard-Model Equivalence and Derivability Conditions (`HBL1`, `HBL2`) -/

/-- A quoted formula `⌜F⌝` evaluates to `qImpIn a b` in `HFSet` iff `F = A.imp B` with
`a = ⌜A⌝` and `b = ⌜B⌝`. -/
theorem quotFm_eq_qImpIn_iff {F : HFFormula} {a b : HFSet} :
    (quotFm F).evalIn HFSet defaultEnv = qImpIn a b ↔
      ∃ A B : HFFormula, F = A.imp B ∧
        a = (quotFm A).evalIn HFSet defaultEnv ∧ b = (quotFm B).evalIn HFSet defaultEnv := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rw [quotFm_def, vquotFm_def, qImpIn_def] at h
    cases hφ : F.toDB with
    | mem t₁ t₂ =>
      rw [hφ, vquotDBFormula_mem, evalIn_qMem] at h
      exact False.elim (qMemIn_ne_qDisjIn _ _ _ _ h)
    | eq t₁ t₂ =>
      rw [hφ, vquotDBFormula_eq, evalIn_qEq] at h
      exact False.elim (qEqIn_ne_qDisjIn _ _ _ _ h)
    | neg φ =>
      rw [hφ, vquotDBFormula_neg, evalIn_qNeg] at h
      exact False.elim (qDisjIn_ne_qNegIn _ _ _ h.symm)
    | ex φ =>
      rw [hφ, vquotDBFormula_ex, evalIn_qEx] at h
      exact False.elim (qDisjIn_ne_qExIn _ _ _ h.symm)
    | disj φ₁ φ₂ =>
      rw [hφ, vquotDBFormula_disj, evalIn_qDisj, qDisjIn_inj] at h
      have hlc : (DBFormula.disj φ₁ φ₂).lcAt 0 := hφ ▸ F.toDB_lcAt
      cases hφ₁ : φ₁ with
      | mem t₁ t₂ =>
        rw [hφ₁, vquotDBFormula_mem, evalIn_qMem] at h
        exact False.elim (qMemIn_ne_qNegIn _ _ _ h.1)
      | eq t₁ t₂ =>
        rw [hφ₁, vquotDBFormula_eq, evalIn_qEq] at h
        exact False.elim (qEqIn_ne_qNegIn _ _ _ h.1)
      | disj ψ₁ ψ₂ =>
        rw [hφ₁, vquotDBFormula_disj, evalIn_qDisj] at h
        exact False.elim (qDisjIn_ne_qNegIn _ _ _ h.1)
      | ex ψ =>
        rw [hφ₁, vquotDBFormula_ex, evalIn_qEx] at h
        exact False.elim (qNegIn_ne_qExIn _ _ h.1.symm)
      | neg ψ =>
        rw [hφ₁, vquotDBFormula_neg, evalIn_qNeg, qNegIn_inj] at h
        have hlc₁ : (DBFormula.neg ψ).lcAt 0 := hφ₁ ▸ hlc.1
        let A := HFFormula.equivLocallyClosedDB.symm ⟨ψ, hlc₁⟩
        let B := HFFormula.equivLocallyClosedDB.symm ⟨φ₂, hlc.2⟩
        refine ⟨A, B, HFFormula.toDB_injective ?_, ?_, ?_⟩
        · rw [HFFormula.imp_def, HFFormula.toDB_disj, HFFormula.toDB_neg, hφ, hφ₁]
          simp [A, B]
        · simpa [A, quotFm_def, vquotFm_def] using h.1.symm
        · simpa [B, quotFm_def, vquotFm_def] using h.2.symm
  · rintro ⟨A, B, rfl, rfl, rfl⟩
    simp [quotFm_imp, evalIn_qImp]

/-- In the standard model `HFSet`, `PfIn extraAxiom HFSet p` holds iff `p` is the Gödel code
of a formula derivable in `HFThm extraAxiom ∅`. -/
theorem pfIn_hfSet_iff {extraAxiom : HFFormula} {p : HFSet} :
    PfIn extraAxiom HFSet p ↔
      ∃ A : HFFormula, HFThm extraAxiom ∅ A ∧ p = (quotFm A).evalIn HFSet defaultEnv := by
  refine ⟨fun hp ↦ ?_, fun ⟨A, hA, hEq⟩ ↦ hEq ▸ PfIn.of_hfthm defaultEnv hA⟩
  obtain ⟨k, s, hs, hmem, hstep⟩ := hp
  have hsd := (isSeqIn_def HFSet s (succIn k)).1 hs
  have htr : ∀ {a b : HFSet}, a ∈ succIn k → b ∈ a → b ∈ succIn k := fun ha hb ↦
    (subsetIn_def HFSet _ _).1 ((isTransIn_def HFSet _).1 ((isOrdIn_def HFSet _).1 hsd.1).1 _ ha)
      _ hb
  have hind : ∀ m : HFSet, m ∈ succIn k → ∀ y : HFSet, pairIn m y ∈ s →
      ∃ A : HFFormula, HFThm extraAxiom ∅ A ∧ y = (quotFm A).evalIn HFSet defaultEnv := by
    intro m
    induction m using HFSet.mem_induction with
    | h m ih =>
    intro hm y hy
    rcases hstep m y hm hy with hax | ⟨m₁, m₂, a, hm₁, hm₂, ha₁, ha₂⟩ |
        ⟨m₁, v, a, b, a', hm₁, hv, ha, hb, haa', hbb, hab, rfl⟩
    · obtain ⟨F, hF, rfl⟩ := isAxiomIn_hfSet_iff.1 hax
      refine ⟨F, ?_, rfl⟩
      rcases hF with rfl | hB | hE | hS | hH | hI
      · exact .extra ∅
      · exact .bool ∅ hB
      · exact .eq ∅ hE
      · exact .spec ∅ hS
      · exact .hf ∅ hH
      · exact .ind ∅ hI
    · obtain ⟨F, hF, hF_eq⟩ := ih m₁ hm₁ (htr hm hm₁) (qImpIn a y) ha₁
      obtain ⟨A₀, hA₀, rfl⟩ := ih m₂ hm₂ (htr hm hm₂) a ha₂
      obtain ⟨A, B, rfl, hA_eq, rfl⟩ := quotFm_eq_qImpIn_iff.1 hF_eq.symm
      obtain rfl : A₀ = A := (evalIn_quotFm_inj HFSet defaultEnv).1 hA_eq
      exact ⟨B, hF.mp' hA₀, rfl⟩
    · obtain ⟨i, rfl⟩ := isVarCodeIn_hfSet_iff.1 hv
      obtain ⟨A, rfl⟩ := isFormIn_hfSet_iff.1 ha
      obtain ⟨B, rfl⟩ := isFormIn_hfSet_iff.1 hb
      obtain ⟨F, hF, hF_eq⟩ := ih m₁ hm₁ (htr hm hm₁) (qImpIn _ _) hab
      have hF_imp : F = A.imp B := (evalIn_quotFm_inj HFSet defaultEnv).1 (by
        simpa [quotFm_imp, evalIn_qImp] using hF_eq.symm)
      subst hF_imp
      have ha'_eq : a' = (vquotDBFormula ∅ (A.toDB.abst i 0)).evalIn HFSet defaultEnv :=
        haa'.unique (by simpa [quotFm_def, vquotFm_def] using
          abstFormIn_dbFormula defaultEnv A.toDB i 0)
      have hiB : i ∉ B.supp := (abstFormIn_notMem_supp_iff defaultEnv i B).2 (by simpa using hbb)
      refine ⟨(HFFormula.ex i A).imp B,
        HFThm.exists_intro i hF hiB (fun _ hC ↦ False.elim (Set.notMem_empty _ hC)), ?_⟩
      simp [quotFm_imp, quotFm_ex, evalIn_qImp, evalIn_qEx, ha'_eq]
  exact hind k (by rw [← hfStructure_mem_hfSet]; exact mem_succIn_iff.2 (Or.inr rfl)) p hmem

/-- First Hilbert–Bernays derivability condition (`HBL1`): if `∅ ⊢ A`, then `∅ ⊢ PfP ⌜A⌝`,
without assuming `extraAxiom` holds in `HFSet`. -/
theorem hbl1 (extraAxiom A : HFFormula) (h : HFThm extraAxiom ∅ A) :
    HFThm extraAxiom ∅ (pfForm extraAxiom (quotFm A)) := by
  have hgr : (pfForm extraAxiom (quotFm A)).IsGround := by
    simp [HFFormula.isGround_iff]
  have hev : (pfForm extraAxiom (quotFm A)).evalIn HFSet defaultEnv := by
    rw [evalIn_pfForm]
    exact PfIn.of_hfthm defaultEnv h
  exact sigmaFm_imp_hfthm_of_tru (isSigma_pfForm .tru extraAxiom (quotFm A)) hgr hev

/-- Soundness converse of `hbl1`: when `extraAxiom` holds in `HFSet`, `∅ ⊢ PfP ⌜A⌝` implies
`∅ ⊢ A` (`Pf_quot_imp_is_proved` in `logic-paper.tex` line 550). -/
theorem pf_quot_imp_hfthm {extraAxiom : HFFormula}
    (hextra : ∀ e : HFName → HFSet, extraAxiom.evalIn HFSet e) {A : HFFormula}
    (h : HFThm extraAxiom ∅ (pfForm extraAxiom (quotFm A))) : HFThm extraAxiom ∅ A := by
  have hpf : PfIn extraAxiom HFSet ((quotFm A).evalIn HFSet defaultEnv) :=
    (evalIn_pfForm defaultEnv extraAxiom (quotFm A)).1
      (HFThm.sound (e := defaultEnv) hextra h fun _ hC ↦ False.elim (Set.notMem_empty _ hC))
  obtain ⟨B, hB, hEq⟩ := pfIn_hfSet_iff.1 hpf
  obtain rfl := (evalIn_quotFm_inj HFSet defaultEnv).1 hEq
  exact hB

/-- Proof formalisation condition (`proved_iff_proved_Pf` in `logic-paper.tex` lines 420–422):
when `extraAxiom` holds in `HFSet`, `∅ ⊢ A ↔ ∅ ⊢ PfP ⌜A⌝`. -/
theorem proved_iff_proved_Pf {extraAxiom : HFFormula}
    (hextra : ∀ e : HFName → HFSet, extraAxiom.evalIn HFSet e) (A : HFFormula) :
    HFThm extraAxiom ∅ A ↔ HFThm extraAxiom ∅ (pfForm extraAxiom (quotFm A)) :=
  ⟨hbl1 extraAxiom A, pf_quot_imp_hfthm hextra⟩

/-- Unconditional pure-HF proof formalisation condition (`extraAxiom = .tru`). -/
theorem proved_iff_proved_Pf_tru (A : HFFormula) :
    HFThm .tru ∅ A ↔ HFThm .tru ∅ (pfForm .tru (quotFm A)) :=
  proved_iff_proved_Pf (fun _ ↦ by simp) A

/-- Second Hilbert–Bernays derivability condition (`HBL2`) in schematic term form. -/
theorem hbl2 (outerExtra extraAxiom : HFFormula) (tA tB : HFTerm) :
    HFThm outerExtra ∅
      ((pfForm extraAxiom (qImp tA tB)).imp
        ((pfForm extraAxiom tA).imp (pfForm extraAxiom tB))) := by
  refine HFThm.complete fun M _ _ _ e ↦ ?_
  simp only [HFFormula.evalIn_imp, evalIn_pfForm, evalIn_qImp]
  exact fun hab ha ↦ PfIn.mp hab ha

/-- Second Hilbert–Bernays derivability condition (`HBL2`) on quoted formulas `⌜A⌝` and `⌜B⌝`. -/
theorem hbl2_quot (outerExtra extraAxiom : HFFormula) (A B : HFFormula) :
    HFThm outerExtra ∅
      ((pfForm extraAxiom (quotFm (A.imp B))).imp
        ((pfForm extraAxiom (quotFm A)).imp (pfForm extraAxiom (quotFm B)))) := by
  simpa only [quotFm_imp] using hbl2 outerExtra extraAxiom (quotFm A) (quotFm B)

/-! ### Part 5: Derived `PfIn` Hilbert Rules and Internal Substitution -/

section DerivedPfInRules

variable {extraAxiom : HFFormula} {M : Type*} [HFStructure M] [IsHFModel M]

/-- Double negation elimination inside `PfIn`: `PfIn` derives `¬¬a → a`. -/
theorem PfIn.dne {a : M} (ha : IsFormIn M a) :
    PfIn extraAxiom M (qImpIn (qNegIn (qNegIn a)) a) := by
  have h1 := PfIn.axK (extraAxiom := extraAxiom) ha.qNeg.qNeg ha.qNeg.qNeg.qNeg.qNeg
  have h2 := PfIn.axContra (extraAxiom := extraAxiom) ha.qNeg ha.qNeg.qNeg.qNeg
  have h3 := PfIn.axContra (extraAxiom := extraAxiom) ha.qNeg.qNeg ha
  have h12 := PfIn.imp_trans ha.qNeg.qNeg (ha.qNeg.qNeg.qNeg.qNeg.qImp ha.qNeg.qNeg)
    (ha.qNeg.qImp ha.qNeg.qNeg.qNeg) h2 h1
  have h123 := PfIn.imp_trans ha.qNeg.qNeg (ha.qNeg.qImp ha.qNeg.qNeg.qNeg)
    (ha.qNeg.qNeg.qImp ha) h3 h12
  exact PfIn.mp (PfIn.mp (PfIn.axS ha.qNeg.qNeg ha.qNeg.qNeg ha) h123) (PfIn.imp_self ha.qNeg.qNeg)

/-- Double negation introduction inside `PfIn`: `PfIn` derives `a → ¬¬a`. -/
theorem PfIn.dni {a : M} (ha : IsFormIn M a) :
    PfIn extraAxiom M (qImpIn a (qNegIn (qNegIn a))) :=
  PfIn.mp (PfIn.axContra ha ha.qNeg.qNeg) (PfIn.dne ha.qNeg)

/-- Proof by contradiction inside `PfIn`: from `¬a → ⊥` derive `a`. -/
theorem PfIn.by_contra {a : M} (ha : IsFormIn M a)
    (h : PfIn extraAxiom M (qImpIn (qNegIn a) (qFlsIn M))) : PfIn extraAxiom M a := by
  rw [qFlsIn_def] at h
  exact PfIn.mp (PfIn.mp (PfIn.axContra IsFormIn.qTru ha) h) PfIn.tru

/-- Contraposition inside `PfIn`: from `a → b` derive `¬b → ¬a`. -/
theorem PfIn.contrapos {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b)
    (h : PfIn extraAxiom M (qImpIn a b)) : PfIn extraAxiom M (qImpIn (qNegIn b) (qNegIn a)) :=
  PfIn.mp (PfIn.axContra hb.qNeg ha.qNeg)
    (PfIn.imp_trans ha.qNeg.qNeg hb hb.qNeg.qNeg (PfIn.dni hb)
      (PfIn.imp_trans ha.qNeg.qNeg ha hb h (PfIn.dne ha)))

/-- Conjunction introduction inside `PfIn`: from `a` and `b` derive `a ∧ b`. -/
theorem PfIn.conj_intro {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b)
    (hpa : PfIn extraAxiom M a) (hpb : PfIn extraAxiom M b) :
    PfIn extraAxiom M (qConjIn a b) := by
  rw [qConjIn_def]
  have ha_fls : PfIn extraAxiom M (qImpIn (qNegIn a) (qFlsIn M)) :=
    PfIn.neg_elim_imp ha IsFormIn.qFls hpa
  have hb_fls : PfIn extraAxiom M (qImpIn (qNegIn b) (qFlsIn M)) :=
    PfIn.neg_elim_imp hb IsFormIn.qFls hpb
  have hcase : PfIn extraAxiom M
      (qImpIn (qImpIn (qNegIn a) (qFlsIn M))
        (qImpIn (qImpIn (qNegIn b) (qFlsIn M))
          (qImpIn (qDisjIn (qNegIn a) (qNegIn b)) (qFlsIn M)))) :=
    PfIn.bool ((isBoolAxIn_def M _).2 ⟨qNegIn a, qNegIn b, qFlsIn M, ha.qNeg, hb.qNeg,
      IsFormIn.qFls, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩)
  have hdisj_fls : PfIn extraAxiom M (qImpIn (qDisjIn (qNegIn a) (qNegIn b)) (qFlsIn M)) :=
    PfIn.mp (PfIn.mp hcase ha_fls) hb_fls
  have hcon : PfIn extraAxiom M
      (qImpIn (qNegIn (qFlsIn M)) (qNegIn (qDisjIn (qNegIn a) (qNegIn b)))) :=
    PfIn.contrapos (ha.qNeg.qDisj hb.qNeg) IsFormIn.qFls hdisj_fls
  rw [qFlsIn_def] at hcon
  exact PfIn.mp hcon (PfIn.mp (PfIn.dni IsFormIn.qTru) PfIn.tru)

/-- Left conjunction projection inside `PfIn`: from `a ∧ b` derive `a`. -/
theorem PfIn.conj_left {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b)
    (hab : PfIn extraAxiom M (qConjIn a b)) : PfIn extraAxiom M a := by
  rw [qConjIn_def] at hab
  have hinl : PfIn extraAxiom M (qImpIn (qNegIn a) (qDisjIn (qNegIn a) (qNegIn b))) :=
    PfIn.bool ((isBoolAxIn_def M _).2 ⟨qNegIn a, qNegIn b, qNegIn a, ha.qNeg, hb.qNeg, ha.qNeg,
      Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)
  have hcon : PfIn extraAxiom M
      (qImpIn (qNegIn (qDisjIn (qNegIn a) (qNegIn b))) (qNegIn (qNegIn a))) :=
    PfIn.contrapos ha.qNeg (ha.qNeg.qDisj hb.qNeg) hinl
  exact PfIn.mp (PfIn.dne ha) (PfIn.mp hcon hab)

/-- Right conjunction projection inside `PfIn`: from `a ∧ b` derive `b`. -/
theorem PfIn.conj_right {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b)
    (hab : PfIn extraAxiom M (qConjIn a b)) : PfIn extraAxiom M b := by
  rw [qConjIn_def] at hab
  have hinr : PfIn extraAxiom M (qImpIn (qNegIn b) (qDisjIn (qNegIn a) (qNegIn b))) :=
    PfIn.bool ((isBoolAxIn_def M _).2 ⟨qNegIn a, qNegIn b, qNegIn a, ha.qNeg, hb.qNeg, ha.qNeg,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)
  have hcon : PfIn extraAxiom M
      (qImpIn (qNegIn (qDisjIn (qNegIn a) (qNegIn b))) (qNegIn (qNegIn b))) :=
    PfIn.contrapos hb.qNeg (ha.qNeg.qDisj hb.qNeg) hinr
  exact PfIn.mp (PfIn.dne hb) (PfIn.mp hcon hab)

/-- Biconditional introduction inside `PfIn`: from `a → b` and `b → a` derive `a ↔ b`. -/
theorem PfIn.iff_intro {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b)
    (hab : PfIn extraAxiom M (qImpIn a b)) (hba : PfIn extraAxiom M (qImpIn b a)) :
    PfIn extraAxiom M (qIffIn a b) := by
  rw [qIffIn_def]
  exact PfIn.conj_intro (ha.qImp hb) (hb.qImp ha) hab hba

/-- Forward direction of biconditional inside `PfIn`: from `a ↔ b` derive `a → b`. -/
theorem PfIn.iff_mp {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b)
    (hab : PfIn extraAxiom M (qIffIn a b)) : PfIn extraAxiom M (qImpIn a b) := by
  rw [qIffIn_def] at hab
  exact PfIn.conj_left (ha.qImp hb) (hb.qImp ha) hab

/-- Backward direction of biconditional inside `PfIn`: from `a ↔ b` derive `b → a`. -/
theorem PfIn.iff_mpr {a b : M} (ha : IsFormIn M a) (hb : IsFormIn M b)
    (hab : PfIn extraAxiom M (qIffIn a b)) : PfIn extraAxiom M (qImpIn b a) := by
  rw [qIffIn_def] at hab
  exact PfIn.conj_right (ha.qImp hb) (hb.qImp ha) hab

/-- Internal substitution rule inside `PfIn`: if `PfIn` derives a well-formed formula `a` and
`SubstFormIn M v t a a'`, then `PfIn` derives `a'`. -/
theorem PfIn.subst {a a' v t : M} (ha : IsFormIn M a) (ha' : IsFormIn M a')
    (hv : IsVarCodeIn M v) (ht : IsTermIn M t) (hsub : SubstFormIn M v t a a')
    (hpfa : PfIn extraAxiom M a) : PfIn extraAxiom M a' := by
  obtain ⟨a_abs, ha_abs⟩ := exists_abstFormIn_of_isFormIn ha v HFStructure.zero isOrdIn_zero
  have hna_fls : PfIn extraAxiom M (qImpIn (qNegIn a) (qFlsIn M)) :=
    PfIn.neg_elim_imp ha IsFormIn.qFls hpfa
  have hfls_abs : AbstFormIn M v HFStructure.zero (qFlsIn M) (qFlsIn M) := by
    rw [qFlsIn_def, qTruIn_def]
    exact (AbstFormIn.qEq isOrdIn_zero (AbstTermIn.zero v HFStructure.zero)
      (AbstTermIn.zero v HFStructure.zero)).qNeg
  have hex_fls : PfIn extraAxiom M (qImpIn (qExIn (qNegIn a_abs)) (qFlsIn M)) :=
    PfIn.exists_intro hv ha.qNeg IsFormIn.qFls ha_abs.qNeg hfls_abs hna_fls
  have hspec : PfIn extraAxiom M (qImpIn (qNegIn a') (qExIn (qNegIn a_abs))) :=
    PfIn.spec ((isSpecAxIn_def M _).2 ⟨qNegIn a, v, t, qNegIn a', qNegIn a_abs,
      ha.qNeg, ha'.qNeg, hv, ht, hsub.qNeg, ha_abs.qNeg, rfl⟩)
  have hna'_fls : PfIn extraAxiom M (qImpIn (qNegIn a') (qFlsIn M)) :=
    PfIn.imp_trans ha'.qNeg (ha.qNeg.qEx v ha_abs.qNeg) IsFormIn.qFls hex_fls hspec
  exact PfIn.by_contra ha' hna'_fls

end DerivedPfInRules

/-- Formalized Hilbert-calculus substitution implication for `pfForm`:
`isFormForm ta → isFormForm ta' → isVarCodeForm tv → isTermForm tt → substFormForm tv tt ta ta'`
`→ pfForm extraAxiom ta → pfForm extraAxiom ta'`. -/
theorem pfForm_subst_hfthm (outerExtra extraAxiom : HFFormula) (tv tt ta ta' : HFTerm) :
    HFThm outerExtra ∅ ((isFormForm ta).imp ((isFormForm ta').imp
      ((isVarCodeForm tv).imp ((isTermForm tt).imp
        ((substFormForm tv tt ta ta').imp
          ((pfForm extraAxiom ta).imp (pfForm extraAxiom ta'))))))) := by
  refine HFThm.complete fun M _ _ _ e ↦ ?_
  simp only [HFFormula.evalIn_imp, evalIn_isFormForm, evalIn_isVarCodeForm, evalIn_isTermForm,
    evalIn_substFormForm, evalIn_pfForm]
  exact fun ha ha' hv ht hsub hpfa ↦ PfIn.subst ha ha' hv ht hsub hpfa

end Papers.arxiv_2104_14260
