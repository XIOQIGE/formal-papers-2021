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

public import Papers.arxiv_2104_14260.Sigma

import Mathlib.Data.Nat.Bitwise

/-!
# Positive Negation, Δ-Closure, Model Predicates, Ground Terms, and Σ-Completeness

Formalizes negation-free positive $\Sigma$-formulas `neqForm` ($x \ne y$) and `nonMemForm`
($x \notin y$), full closure properties and atomic cases for Boolos's `IsDelta`, `IsSigma` status
of the core model and coding predicates (`isTransForm`, `isOrdForm`, `isVarCodeForm`, `isSeqForm`,
`ordAddForm`, `isConstTermForm`), canonical ground term encodings `HFSet.toConstTerm` with
model-invariant evaluation laws, and $\Sigma$-completeness (`sigmaFm_imp_hfthm`,
`sigmaFm_subst_imp_hfthm`, `deltaFm_subst_neg_imp_hfthm`).

## Main declarations

* `Papers.arxiv_2104_14260.neqForm`, `Papers.arxiv_2104_14260.nonMemForm`:
  negation-free $\Sigma$-formulas expressing `t₁ ≠ t₂` and `t₁ ∉ t₂` in every `IsHFModel`.
* `Papers.arxiv_2104_14260.IsDelta.neg`, `Papers.arxiv_2104_14260.IsDelta.disj`,
  `Papers.arxiv_2104_14260.IsDelta.conj`, `Papers.arxiv_2104_14260.IsDelta.imp`,
  `Papers.arxiv_2104_14260.IsDelta.iff`, `Papers.arxiv_2104_14260.IsDelta.ex2`,
  `Papers.arxiv_2104_14260.IsDelta.all2`, `Papers.arxiv_2104_14260.IsDelta.subst`:
  complete closure properties for `IsDelta`.
* `Papers.arxiv_2104_14260.isSigma_isTransForm`, `Papers.arxiv_2104_14260.isSigma_isOrdForm`,
  `Papers.arxiv_2104_14260.isSigma_isVarCodeForm`,
  `Papers.arxiv_2104_14260.isSigma_isSeqForm`,
  `Papers.arxiv_2104_14260.isSigma_ordAddForm`,
  `Papers.arxiv_2104_14260.isSigma_isConstTermForm`:
  $\Sigma$-status of internal model and coding predicates.
* `Papers.arxiv_2104_14260.HFSet.toConstTerm`,
  `Papers.arxiv_2104_14260.mem_toConstTerm_evalIn_iff`,
  `Papers.arxiv_2104_14260.toConstTerm_evalIn_inj`:
  canonical closed terms for `HFSet` and model-invariant evaluation properties.
* `Papers.arxiv_2104_14260.isStrictSigma_imp_hfthm`,
  `Papers.arxiv_2104_14260.sigmaFm_imp_hfthm`,
  `Papers.arxiv_2104_14260.sigmaFm_subst_imp_hfthm`,
  `Papers.arxiv_2104_14260.deltaFm_subst_neg_imp_hfthm`:
  $\Sigma$-completeness (`Sigma_fm_imp_thm`) and numeralwise expressibility.

## Source correspondence

* `logic-paper.tex`:
  - Section 1 (lines 96--104, 120): numeralwise expressibility (`eqn:true`, `eqn:false`) and
    `IsDelta`.
  - Section 3 (``, lines 375--410): `Sigma_fm_imp_thm` (`sigmaFm_imp_hfthm`) and
    positive $\Sigma$-representations of `neqForm` and `nonMemForm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Part 1: Negation-Free Positive `neqForm` and `nonMemForm` -/

section DBTranslationHelpers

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

private lemma dbTerm_abst_of_notMem {t : HFTerm} {z : HFName} (hz : z ∉ t.supp) (d : ℕ) :
    (DBTerm.ofHFTerm t).abst z d = .ofHFTerm t := by
  induction t <;> simp_all

private abbrev dbImp (φ ψ : DBFormula) : DBFormula := .disj (.neg φ) ψ
private abbrev dbConj (φ ψ : DBFormula) : DBFormula := .neg (.disj (.neg φ) (.neg ψ))
private abbrev dbAll (φ : DBFormula) : DBFormula := .neg (.ex (.neg φ))
private abbrev dbEx2 (dt : DBTerm) (φ : DBFormula) : DBFormula :=
  .ex (dbConj (.mem (.bvar 0) dt) φ)
private abbrev dbAll2 (dt : DBTerm) (φ : DBFormula) : DBFormula :=
  dbAll (dbImp (.mem (.bvar 0) dt) φ)
private abbrev dbPair (a b : DBTerm) : DBTerm :=
  .eats (.eats .zero (.eats .zero a)) (.eats (.eats .zero a) b)

end DBTranslationHelpers

/-- Negation-free positive formula expressing `t₁ ≠ t₂` via a hereditarily finite witness
relation `R` containing `⟨t₁, t₂⟩` where every `⟨x, y⟩ ∈ R` has a distinguishing witness. -/
def neqForm (t₁ t₂ : HFTerm) : HFFormula :=
  let av := t₁.supp ∪ t₂.supp
  let vR := HFName.freshN av 1
  let vp := HFName.freshN av 2
  let vx := HFName.freshN av 3
  let vy := HFName.freshN av 4
  let vu := HFName.freshN av 5
  let vv := HFName.freshN av 6
  .ex vR (.conj (.mem (t₁.pair t₂) (.var vR))
    (.all2 vp (.var vR) (.ex vx (.ex vy (.conj (.eq (.var vp) ((HFTerm.var vx).pair (.var vy)))
      (.disj
        (.ex2 vu (.var vx) (.all2 vv (.var vy)
          (.mem ((HFTerm.var vu).pair (.var vv)) (.var vR))))
        (.ex2 vv (.var vy) (.all2 vu (.var vx)
          (.mem ((HFTerm.var vv).pair (.var vu)) (.var vR))))))))))

theorem neqForm_def (t₁ t₂ : HFTerm) :
    neqForm t₁ t₂ =
      let av := t₁.supp ∪ t₂.supp
      let vR := HFName.freshN av 1
      let vp := HFName.freshN av 2
      let vx := HFName.freshN av 3
      let vy := HFName.freshN av 4
      let vu := HFName.freshN av 5
      let vv := HFName.freshN av 6
      .ex vR (.conj (.mem (t₁.pair t₂) (.var vR))
        (.all2 vp (.var vR) (.ex vx (.ex vy
          (.conj (.eq (.var vp) ((HFTerm.var vx).pair (.var vy)))
            (.disj
              (.ex2 vu (.var vx) (.all2 vv (.var vy)
                (.mem ((HFTerm.var vu).pair (.var vv)) (.var vR))))
              (.ex2 vv (.var vy) (.all2 vu (.var vx)
                (.mem ((HFTerm.var vv).pair (.var vu)) (.var vR)))))))))) := by
  rfl

private def dbNeq (dt₁ dt₂ : DBTerm) : DBFormula :=
  .ex (dbConj (.mem (dbPair (shiftBVar 1 dt₁) (shiftBVar 1 dt₂)) (.bvar 0))
    (dbAll2 (.bvar 1) (.ex (.ex (dbConj (.eq (.bvar 2) (dbPair (.bvar 1) (.bvar 0)))
      (.disj
        (dbEx2 (.bvar 2) (dbAll2 (.bvar 2) (.mem (dbPair (.bvar 1) (.bvar 0)) (.bvar 5))))
        (dbEx2 (.bvar 1) (dbAll2 (.bvar 3) (.mem (dbPair (.bvar 1) (.bvar 0)) (.bvar 5))))))))))

private lemma fvars_dbNeq (dt₁ dt₂ : DBTerm) :
    (dbNeq dt₁ dt₂).fvars = dt₁.fvars ∪ dt₂.fvars := by
  ext a
  simp [dbNeq, fvars_shiftBVar]

private lemma abst_dbNeq (dt₁ dt₂ : DBTerm) (i : HFName) (d : ℕ) :
    (dbNeq dt₁ dt₂).abst i d = dbNeq (dt₁.abst i d) (dt₂.abst i d) := by
  simp [dbNeq, abst_shiftBVar]

private lemma substFVar_dbNeq (dt₁ dt₂ : DBTerm) (i : HFName) (x : HFTerm) :
    (dbNeq dt₁ dt₂).substFVar i x = dbNeq (dt₁.substFVar i x) (dt₂.substFVar i x) := by
  simp [dbNeq, substFVar_shiftBVar]

private lemma toDB_neqForm (t₁ t₂ : HFTerm) :
    (neqForm t₁ t₂).toDB = dbNeq (.ofHFTerm t₁) (.ofHFTerm t₂) := by
  have h1 : ∀ n d, (DBTerm.ofHFTerm t₁).abst (HFName.freshN (t₁.supp ∪ t₂.supp) n) d =
      .ofHFTerm t₁ := fun n d ↦
    dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_left _ h)) d
  have h2 : ∀ n d, (DBTerm.ofHFTerm t₂).abst (HFName.freshN (t₁.supp ∪ t₂.supp) n) d =
      .ofHFTerm t₂ := fun n d ↦
    dbTerm_abst_of_notMem (fun h ↦ HFName.freshN_notMem _ n (Finset.mem_union_right _ h)) d
  rw [neqForm_def]
  simp [dbNeq, HFFormula.conj_def, HFFormula.all2_def, HFFormula.ex2_def,
    HFFormula.all_def, HFFormula.imp_def, HFTerm.pair_def, HFTerm.upair_def, HFTerm.singleton_def,
    h1, h2, shiftBVar_ofHFTerm]

@[simp, grind =] theorem supp_neqForm (t₁ t₂ : HFTerm) :
    (neqForm t₁ t₂).supp = t₁.supp ∪ t₂.supp := by
  rw [HFFormula.supp_def, toDB_neqForm, fvars_dbNeq, DBTerm.fvars_ofHFTerm, DBTerm.fvars_ofHFTerm]

@[simp, grind =] theorem subst_neqForm (t₁ t₂ : HFTerm) (i : HFName) (x : HFTerm) :
    (neqForm t₁ t₂).subst i x = neqForm (t₁.subst i x) (t₂.subst i x) := by
  ext
  rw [HFFormula.toDB_subst, toDB_neqForm, substFVar_dbNeq, toDB_neqForm,
    DBTerm.substFVar_ofHFTerm, DBTerm.substFVar_ofHFTerm]

section NeqFormInModel

private abbrev fv (n : ℕ) : HFTerm := .var (HFName.ofNat n)

private lemma exists_pairIn_image_left {M : Type*} [HFStructure M] [IsHFModel M] (a w : M) :
    ∃ S : M, ∀ z : M, HFStructure.mem z S ↔ ∃ b : M, HFStructure.mem b w ∧ z = pairIn a b := by
  have hdef : IsDefinablePred M
      (fun u ↦ ∃ S : M, ∀ z : M, HFStructure.mem z S ↔
        ∃ b : M, HFStructure.mem b u ∧ z = pairIn a b) := by
    let e : HFName → M := fun _ ↦ a
    refine (isDefinablePred_def _ _).2 ⟨.ex (.ofNat 2) (.all (.ofNat 3) (.iff (.mem (fv 3) (fv 2))
      (.ex2 (.ofNat 4) (fv 0) (.eq (fv 3) ((fv 1).pair (fv 4)))))), .ofNat 0, e, fun u ↦ ?_⟩
    simp only [HFFormula.evalIn_ex, HFFormula.evalIn_all, HFFormula.evalIn_iff,
      HFFormula.evalIn_mem, HFTerm.evalIn_var]
    refine exists_congr fun S ↦ forall_congr' fun z ↦ iff_congr (by simp) ?_
    rw [HFFormula.evalIn_ex2_of_notMem_supp M _ (by simp)]
    simp [e]
  refine IsHFModel.induction_on_definable hdef ⟨HFStructure.zero, fun z ↦ by simp⟩ ?_ w
  rintro x y ⟨Sx, hSx⟩ _
  refine ⟨HFStructure.eats Sx (pairIn a y), fun z ↦ ?_⟩
  rw [mem_eats_iff, hSx z]
  refine ⟨?_, ?_⟩
  · rintro (⟨b, hbx, rfl⟩ | rfl)
    · exact ⟨b, mem_eats_of_mem y hbx, rfl⟩
    · exact ⟨y, mem_eats_self x y, rfl⟩
  · rintro ⟨b, hbx, rfl⟩
    exact (mem_eats_iff.1 hbx).elim (fun h ↦ Or.inl ⟨b, h, rfl⟩) (fun h ↦ Or.inr (h ▸ rfl))

private lemma exists_pairIn_product {M : Type*} [HFStructure M] [IsHFModel M] (T w : M) :
    ∃ P : M, ∀ z : M, HFStructure.mem z P ↔
      ∃ a b : M, HFStructure.mem a w ∧ HFStructure.mem b T ∧ z = pairIn a b := by
  have hdef : IsDefinablePred M
      (fun u ↦ ∃ P : M, ∀ z : M, HFStructure.mem z P ↔
        ∃ a b : M, HFStructure.mem a u ∧ HFStructure.mem b T ∧ z = pairIn a b) := by
    let e : HFName → M := fun _ ↦ T
    refine (isDefinablePred_def _ _).2 ⟨.ex (.ofNat 2) (.all (.ofNat 3) (.iff (.mem (fv 3) (fv 2))
      (.ex2 (.ofNat 4) (fv 0) (.ex2 (.ofNat 5) (fv 1) (.eq (fv 3) ((fv 4).pair (fv 5))))))),
      .ofNat 0, e, fun u ↦ ?_⟩
    simp only [HFFormula.evalIn_ex, HFFormula.evalIn_all, HFFormula.evalIn_iff,
      HFFormula.evalIn_mem, HFTerm.evalIn_var]
    refine exists_congr fun P ↦ forall_congr' fun z ↦ iff_congr (by simp) ?_
    rw [HFFormula.evalIn_ex2_of_notMem_supp M _ (by simp)]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, ha, hb, rfl⟩
      refine ⟨a, by simpa using ha, ?_⟩
      rw [HFFormula.evalIn_ex2_of_notMem_supp M _ (by simp)]
      refine ⟨b, by simpa [e] using hb, ?_⟩
      simp
    · rintro ⟨a, ha, hrest⟩
      rw [HFFormula.evalIn_ex2_of_notMem_supp M _ (by simp)] at hrest
      obtain ⟨b, hb, hz⟩ := hrest
      simp only [HFFormula.evalIn_eq, HFTerm.evalIn_pair, HFTerm.evalIn_var,
        Function.update_apply] at hz
      exact ⟨a, b, by simpa using ha, by simpa [e] using hb, by simpa using hz⟩
  refine IsHFModel.induction_on_definable hdef ⟨HFStructure.zero, fun z ↦ by simp⟩ ?_ w
  rintro x y ⟨Px, hPx⟩ _
  obtain ⟨Sy, hSy⟩ := exists_pairIn_image_left y T
  obtain ⟨P, hP⟩ := exists_unionIn Px Sy
  refine ⟨P, fun z ↦ ?_⟩
  rw [hP z, hPx z, hSy z]
  refine ⟨?_, ?_⟩
  · rintro (⟨a, b, hax, hbT, rfl⟩ | ⟨b, hbT, rfl⟩)
    · exact ⟨a, b, mem_eats_of_mem y hax, hbT, rfl⟩
    · exact ⟨y, b, mem_eats_self x y, hbT, rfl⟩
  · rintro ⟨a, b, hax, hbT, rfl⟩
    exact (mem_eats_iff.1 hax).elim (fun h ↦ Or.inl ⟨a, b, h, hbT, rfl⟩)
      (fun h ↦ Or.inr ⟨b, hbT, h ▸ rfl⟩)

private lemma exists_neq_witness_rel {M : Type*} [HFStructure M] [IsHFModel M] {a₁ a₂ : M}
    (hne : a₁ ≠ a₂) :
    ∃ R : M, HFStructure.mem (pairIn a₁ a₂) R ∧
      ∀ p : M, HFStructure.mem p R → ∃ x y : M, p = pairIn x y ∧
        ((∃ u : M, HFStructure.mem u x ∧ ∀ v : M, HFStructure.mem v y →
            HFStructure.mem (pairIn u v) R) ∨
          (∃ v : M, HFStructure.mem v y ∧ ∀ u : M, HFStructure.mem u x →
            HFStructure.mem (pairIn v u) R)) := by
  obtain ⟨T, hT_trans, hT_sub⟩ := exists_isTransIn_superset (upairIn a₁ a₂)
  obtain ⟨TT, hTT⟩ := exists_pairIn_product T T
  have hdef : IsDefinablePred M (fun p ↦ ∃ a b : M, a ≠ b ∧ p = pairIn a b) :=
    (isDefinablePred_def _ _).2 ⟨.ex (.ofNat 1) (.ex (.ofNat 2) (.conj (.neg (.eq (fv 1) (fv 2)))
      (.eq (fv 0) ((fv 1).pair (fv 2))))), .ofNat 0, fun _ ↦ HFStructure.zero,
      fun p ↦ by simp⟩
  obtain ⟨R, hR⟩ := exists_sep_of_definable hdef TT
  have hmem_R : ∀ {a b : M}, HFStructure.mem (pairIn a b) R ↔
      HFStructure.mem a T ∧ HFStructure.mem b T ∧ a ≠ b := by
    intro a b
    rw [hR, hTT]
    constructor
    · rintro ⟨⟨a', b', ha', hb', h1⟩, ⟨a'', b'', hne', h2⟩⟩
      obtain ⟨rfl, rfl⟩ := pairIn_inj.1 h1
      obtain ⟨rfl, rfl⟩ := pairIn_inj.1 h2
      exact ⟨ha', hb', hne'⟩
    · rintro ⟨ha, hb, h⟩
      exact ⟨⟨a, b, ha, hb, rfl⟩, ⟨a, b, h, rfl⟩⟩
  refine ⟨R, hmem_R.2 ⟨(subsetIn_def _ _ _).1 hT_sub a₁ (mem_upairIn_iff.2 (Or.inl rfl)),
    (subsetIn_def _ _ _).1 hT_sub a₂ (mem_upairIn_iff.2 (Or.inr rfl)), hne⟩, fun p hpR ↦ ?_⟩
  obtain ⟨a, b, haT, hbT, hp_eq⟩ := (hTT p).1 ((hR p).1 hpR).1
  subst hp_eq
  have hab : a ≠ b := (hmem_R.1 hpR).2.2
  refine ⟨a, b, rfl, ?_⟩
  by_cases hsub : ∀ u : M, HFStructure.mem u a → HFStructure.mem u b
  · have hnot : ¬ ∀ v : M, HFStructure.mem v b → HFStructure.mem v a :=
      fun hb_sub ↦ hab (ext_mem fun u ↦ ⟨hsub u, hb_sub u⟩)
    push Not at hnot
    obtain ⟨v, hvb, hvna⟩ := hnot
    refine Or.inr ⟨v, hvb, fun u hua ↦ hmem_R.2
      ⟨(subsetIn_def _ _ _).1 ((isTransIn_def _ _).1 hT_trans b hbT) v hvb,
       (subsetIn_def _ _ _).1 ((isTransIn_def _ _).1 hT_trans a haT) u hua, ?_⟩⟩
    rintro rfl
    exact hvna hua
  · push Not at hsub
    obtain ⟨u, hua, hunb⟩ := hsub
    refine Or.inl ⟨u, hua, fun v hvb ↦ hmem_R.2
      ⟨(subsetIn_def _ _ _).1 ((isTransIn_def _ _).1 hT_trans a haT) u hua,
       (subsetIn_def _ _ _).1 ((isTransIn_def _ _).1 hT_trans b hbT) v hvb, ?_⟩⟩
    rintro rfl
    exact hunb hvb

end NeqFormInModel

@[simp, grind =] theorem evalIn_neqForm (M : Type*) [HFStructure M] [IsHFModel M]
    (e : HFName → M) (t₁ t₂ : HFTerm) :
    (neqForm t₁ t₂).evalIn M e ↔ t₁.evalIn M e ≠ t₂.evalIn M e := by
  set av := t₁.supp ∪ t₂.supp
  set vR := HFName.freshN av 1
  set vp := HFName.freshN av 2
  set vx := HFName.freshN av 3
  set vy := HFName.freshN av 4
  set vu := HFName.freshN av 5
  set vv := HFName.freshN av 6
  have hvR₁ : vR ∉ t₁.supp := fun h ↦ HFName.freshN_notMem av 1 (Finset.mem_union_left _ h)
  have hvR₂ : vR ∉ t₂.supp := fun h ↦ HFName.freshN_notMem av 1 (Finset.mem_union_right _ h)
  rw [neqForm_def, HFFormula.evalIn_ex]
  constructor
  · rintro ⟨R, hR⟩
    rw [HFFormula.evalIn_conj, HFFormula.evalIn_mem, HFTerm.evalIn_pair, HFTerm.evalIn_var,
      Function.update_self, HFTerm.evalIn_congr M fun k hk ↦
        Function.update_of_ne (fun h : k = vR ↦ hvR₁ (h ▸ hk)) R e,
      HFTerm.evalIn_congr M fun k hk ↦
        Function.update_of_ne (fun h : k = vR ↦ hvR₂ (h ▸ hk)) R e] at hR
    obtain ⟨hmem_init, hall_R⟩ := hR
    rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp)] at hall_R
    have hdef : IsDefinablePred M (fun a ↦ ∀ b : M, HFStructure.mem (pairIn a b) R → a ≠ b) := by
      let env : HFName → M := fun _ ↦ R
      refine (isDefinablePred_def _ _).2 ⟨HFFormula.all (.ofNat 1)
        (.imp (.mem ((fv 0).pair (fv 1)) (fv 2)) (.neg (.eq (fv 0) (fv 1)))),
        .ofNat 0, env, fun a ↦ ?_⟩
      simp [env]
    have hrec : ∀ a b : M, HFStructure.mem (pairIn a b) R → a ≠ b := by
      refine mem_induction_of_definable hdef (fun a ih b hab heq ↦ ?_)
      subst heq
      have hbody := hall_R (pairIn a a) (by simpa [vR] using hab)
      simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, HFFormula.evalIn_eq,
        HFFormula.evalIn_disj, HFTerm.evalIn_pair, HFTerm.evalIn_var] at hbody
      obtain ⟨x, y, hxy_eq, hdisj⟩ := hbody
      have hp_eq : pairIn a a = pairIn x y := by simpa [vp, vx, vy] using hxy_eq
      obtain ⟨rfl, rfl⟩ := pairIn_inj.1 hp_eq
      rcases hdisj with hex | hex
      · rw [HFFormula.evalIn_ex2_of_notMem_supp M _ (by simp)] at hex
        obtain ⟨u, hu, hall_u⟩ := hex
        have hu_mem : HFStructure.mem u a := by simpa [vx, vy] using hu
        rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp)] at hall_u
        have hmem_uu := hall_u u (by simpa [vy, vu] using hu_mem)
        have hmem_uu' : HFStructure.mem (pairIn u u) R := by simpa [vR, vu, vv] using hmem_uu
        exact ih u hu_mem u hmem_uu' rfl
      · rw [HFFormula.evalIn_ex2_of_notMem_supp M _ (by simp)] at hex
        obtain ⟨v, hv, hall_v⟩ := hex
        have hv_mem : HFStructure.mem v a := by simpa [vx, vy] using hv
        rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp)] at hall_v
        have hmem_vv := hall_v v (by simpa [vx, vv] using hv_mem)
        have hmem_vv' : HFStructure.mem (pairIn v v) R := by simpa [vR, vu, vv] using hmem_vv
        exact ih v hv_mem v hmem_vv' rfl
    exact hrec (t₁.evalIn M e) (t₂.evalIn M e) hmem_init
  · intro hne_eval
    obtain ⟨R, hinit, hstep⟩ := exists_neq_witness_rel hne_eval
    refine ⟨R, ?_⟩
    rw [HFFormula.evalIn_conj, HFFormula.evalIn_mem, HFTerm.evalIn_pair, HFTerm.evalIn_var,
      Function.update_self, HFTerm.evalIn_congr M fun k hk ↦
        Function.update_of_ne (fun h : k = vR ↦ hvR₁ (h ▸ hk)) R e,
      HFTerm.evalIn_congr M fun k hk ↦
        Function.update_of_ne (fun h : k = vR ↦ hvR₂ (h ▸ hk)) R e]
    refine ⟨hinit, ?_⟩
    rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp)]
    intro p hp
    have hpR : HFStructure.mem p R := by simpa [vR] using hp
    obtain ⟨x, y, rfl, hxy⟩ := hstep p hpR
    simp only [HFFormula.evalIn_ex, HFFormula.evalIn_conj, HFFormula.evalIn_eq,
      HFFormula.evalIn_disj, HFTerm.evalIn_pair, HFTerm.evalIn_var]
    refine ⟨x, y, by simp, ?_⟩
    rcases hxy with ⟨u, hu, hall⟩ | ⟨v, hv, hall⟩
    · left
      rw [HFFormula.evalIn_ex2_of_notMem_supp M _ (by simp)]
      refine ⟨u, by simpa [vx, vy] using hu, ?_⟩
      rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp)]
      intro v hv
      have hv_mem : HFStructure.mem v y := by simpa [vy, vu] using hv
      simpa [vR, vu, vv] using hall v hv_mem
    · right
      rw [HFFormula.evalIn_ex2_of_notMem_supp M _ (by simp)]
      refine ⟨v, by simpa [vx, vy] using hv, ?_⟩
      rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp)]
      intro u hu
      have hu_mem : HFStructure.mem u x := by simpa [vx, vv] using hu
      simpa [vR, vu, vv] using hall u hu_mem

/-- `neqForm t₁ t₂` is a $\Sigma$-formula. -/
theorem isSigma_neqForm (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsSigma extraAxiom (neqForm t₁ t₂) := by
  rw [neqForm_def]
  refine IsSigma.ex _ (IsSigma.conj (isSigma_mem extraAxiom _ _)
    (IsSigma.all2 (by simp)
      (IsSigma.ex _ (IsSigma.ex _ (IsSigma.conj (isSigma_eq extraAxiom _ _)
        (IsSigma.disj
          (IsSigma.ex2 _ _ (IsSigma.all2 (by simp) (isSigma_mem extraAxiom _ _)))
          (IsSigma.ex2 _ _ (IsSigma.all2 (by simp) (isSigma_mem extraAxiom _ _)))))))))

/-- Negated equality `(t₁ = t₂).neg` is a $\Sigma$-formula. -/
theorem isSigma_neg_eq (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsSigma extraAxiom (HFFormula.eq t₁ t₂).neg := by
  refine IsSigma.of_iff ?_ (by simp) (isSigma_neqForm extraAxiom t₁ t₂)
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
  simp

/-- Negation-free positive formula expressing `t₁ ∉ t₂` as `∀ z ∈ t₂, t₁ ≠ z`. -/
def nonMemForm (t₁ t₂ : HFTerm) : HFFormula :=
  let z := HFName.fresh (t₁.supp ∪ t₂.supp)
  .all2 z t₂ (neqForm t₁ (.var z))

theorem nonMemForm_def (t₁ t₂ : HFTerm) :
    nonMemForm t₁ t₂ =
      let z := HFName.fresh (t₁.supp ∪ t₂.supp)
      .all2 z t₂ (neqForm t₁ (.var z)) := by rfl

private def dbNonMem (dt₁ dt₂ : DBTerm) : DBFormula :=
  dbAll2 (shiftBVar 1 dt₂) (dbNeq (shiftBVar 1 dt₁) (.bvar 0))

private lemma fvars_dbNonMem (dt₁ dt₂ : DBTerm) :
    (dbNonMem dt₁ dt₂).fvars = dt₁.fvars ∪ dt₂.fvars := by
  ext a
  simp [dbNonMem, fvars_dbNeq, fvars_shiftBVar, or_comm]

private lemma abst_dbNonMem (dt₁ dt₂ : DBTerm) (i : HFName) (d : ℕ) :
    (dbNonMem dt₁ dt₂).abst i d = dbNonMem (dt₁.abst i d) (dt₂.abst i d) := by
  simp [dbNonMem, abst_shiftBVar, abst_dbNeq]

private lemma substFVar_dbNonMem (dt₁ dt₂ : DBTerm) (i : HFName) (x : HFTerm) :
    (dbNonMem dt₁ dt₂).substFVar i x = dbNonMem (dt₁.substFVar i x) (dt₂.substFVar i x) := by
  simp [dbNonMem, substFVar_shiftBVar, substFVar_dbNeq]

private lemma toDB_nonMemForm (t₁ t₂ : HFTerm) :
    (nonMemForm t₁ t₂).toDB = dbNonMem (.ofHFTerm t₁) (.ofHFTerm t₂) := by
  have hz₁ : HFName.fresh (t₁.supp ∪ t₂.supp) ∉ t₁.supp := fun h ↦
    HFName.fresh_notMem (t₁.supp ∪ t₂.supp) (Finset.mem_union_left _ h)
  have hz₂ : HFName.fresh (t₁.supp ∪ t₂.supp) ∉ t₂.supp := fun h ↦
    HFName.fresh_notMem (t₁.supp ∪ t₂.supp) (Finset.mem_union_right _ h)
  rw [nonMemForm_def]
  simp only [HFFormula.all2_def, HFFormula.all_def, HFFormula.imp_def, HFFormula.toDB_neg,
    HFFormula.toDB_ex, HFFormula.toDB_disj, HFFormula.toDB_mem, toDB_neqForm]
  simp [dbNonMem, abst_dbNeq, dbTerm_abst_of_notMem hz₁, dbTerm_abst_of_notMem hz₂,
    shiftBVar_ofHFTerm]

@[simp, grind =] theorem supp_nonMemForm (t₁ t₂ : HFTerm) :
    (nonMemForm t₁ t₂).supp = t₁.supp ∪ t₂.supp := by
  rw [HFFormula.supp_def, toDB_nonMemForm, fvars_dbNonMem, DBTerm.fvars_ofHFTerm,
    DBTerm.fvars_ofHFTerm]

@[simp, grind =] theorem subst_nonMemForm (t₁ t₂ : HFTerm) (i : HFName) (x : HFTerm) :
    (nonMemForm t₁ t₂).subst i x = nonMemForm (t₁.subst i x) (t₂.subst i x) := by
  ext
  rw [HFFormula.toDB_subst, toDB_nonMemForm, substFVar_dbNonMem, toDB_nonMemForm,
    DBTerm.substFVar_ofHFTerm, DBTerm.substFVar_ofHFTerm]

@[simp, grind =] theorem evalIn_nonMemForm (M : Type*) [HFStructure M] [IsHFModel M]
    (e : HFName → M) (t₁ t₂ : HFTerm) :
    (nonMemForm t₁ t₂).evalIn M e ↔ ¬ HFStructure.mem (t₁.evalIn M e) (t₂.evalIn M e) := by
  let z := HFName.fresh (t₁.supp ∪ t₂.supp)
  have hz₁ : z ∉ t₁.supp := fun h ↦ HFName.fresh_notMem (t₁.supp ∪ t₂.supp)
    (Finset.mem_union_left _ h)
  have hz₂ : z ∉ t₂.supp := fun h ↦ HFName.fresh_notMem (t₁.supp ∪ t₂.supp)
    (Finset.mem_union_right _ h)
  rw [show nonMemForm t₁ t₂ = .all2 z t₂ (neqForm t₁ (.var z)) from rfl,
    HFFormula.evalIn_all2_of_notMem_supp M e hz₂]
  have ht₁ : ∀ a : M, t₁.evalIn M (Function.update e z a) = t₁.evalIn M e := fun a ↦
    HFTerm.evalIn_congr M fun k hk ↦ Function.update_of_ne (fun h : k = z ↦ hz₁ (h ▸ hk)) a e
  simp only [evalIn_neqForm, HFTerm.evalIn_var, Function.update_self, ht₁]
  exact ⟨fun h hmem ↦ h _ hmem rfl, fun h a ha heq ↦ h (heq ▸ ha)⟩

/-- `nonMemForm t₁ t₂` is a $\Sigma$-formula. -/
theorem isSigma_nonMemForm (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsSigma extraAxiom (nonMemForm t₁ t₂) := by
  have hz₂ : HFName.fresh (t₁.supp ∪ t₂.supp) ∉ t₂.supp := fun h ↦
    HFName.fresh_notMem _ (Finset.mem_union_right _ h)
  rw [nonMemForm_def]
  exact IsSigma.all2 hz₂ (isSigma_neqForm extraAxiom t₁ _)

/-- Negated membership `(t₁ ∈ t₂).neg` is a $\Sigma$-formula. -/
theorem isSigma_neg_mem (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsSigma extraAxiom (HFFormula.mem t₁ t₂).neg := by
  refine IsSigma.of_iff ?_ (by simp) (isSigma_nonMemForm extraAxiom t₁ t₂)
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
  simp

/-- Negated subset inclusion `(t₁ ⊆ t₂).neg` is a $\Sigma$-formula. -/
theorem isSigma_neg_subset (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsSigma extraAxiom (HFFormula.subset t₁ t₂).neg := by
  let z := HFName.fresh (t₁.supp ∪ t₂.supp)
  have hz : z ∉ t₁.supp ∪ t₂.supp := HFName.fresh_notMem _
  simp only [Finset.mem_union, not_or] at hz
  let B : HFFormula := .ex2 z t₁ (HFFormula.mem (.var z) t₂).neg
  have hB : IsSigma extraAxiom B := IsSigma.ex2 z t₁ (isSigma_neg_mem extraAxiom (.var z) t₂)
  refine IsSigma.of_iff ?_ ?_ hB
  · refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
    simp only [B, HFFormula.evalIn_iff, HFFormula.evalIn_neg, HFFormula.evalIn_subset]
    rw [HFFormula.evalIn_ex2_of_notMem_supp M e hz.1]
    simp only [HFFormula.evalIn_neg, HFFormula.evalIn_mem, HFTerm.evalIn_var,
      Function.update_self, not_forall]
    refine exists_congr fun a ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ h2 ?_⟩⟩
    · rwa [HFTerm.evalIn_congr M fun k hk ↦ Function.update_of_ne (fun h' : k = z ↦ hz.2 (h' ▸ hk))
        a e] at h
    · rwa [HFTerm.evalIn_congr M fun k hk ↦ Function.update_of_ne (fun h' : k = z ↦ hz.2 (h' ▸ hk))
        a e]
  · intro k hk
    simp only [B, HFFormula.supp_ex2, HFFormula.supp_neg, HFFormula.supp_mem, HFTerm.supp_var,
      HFFormula.supp_subset, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hk ⊢
    rcases hk with ⟨hk₁ | rfl | hk₂, hkz⟩
    · exact Or.inl hk₁
    · exact absurd rfl hkz
    · exact Or.inr hk₂

/-- Negated `eqForm` is a $\Sigma$-formula. -/
theorem isSigma_neg_eqForm (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsSigma extraAxiom (eqForm t₁ t₂).neg := by
  let B : HFFormula := (HFFormula.subset t₁ t₂).neg.disj (HFFormula.subset t₂ t₁).neg
  have hB : IsSigma extraAxiom B :=
    (isSigma_neg_subset extraAxiom t₁ t₂).disj (isSigma_neg_subset extraAxiom t₂ t₁)
  refine IsSigma.of_iff ?_ ?_ hB
  · refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
    simp only [B, HFFormula.evalIn_iff, HFFormula.evalIn_neg, evalIn_eqForm,
      HFFormula.evalIn_disj, HFFormula.evalIn_subset]
    exact ⟨fun h ↦ by by_contra! hsub; exact h (ext_mem fun u ↦ ⟨hsub.1 u, hsub.2 u⟩),
      fun h heq ↦ h.elim (fun h1 ↦ h1 fun u hu ↦ heq ▸ hu) (fun h2 ↦ h2 fun u hu ↦ heq ▸ hu)⟩
  · intro k hk
    simp only [B, HFFormula.supp_disj, HFFormula.supp_neg, HFFormula.supp_subset,
      supp_eqForm, Finset.mem_union] at hk ⊢
    tauto

/-! ### Part 2: `IsDelta` Closure and Atomic/Negation-Free Cases -/

/-- Pure-HF $\Delta$-formulas (`extraAxiom = .tru`) are `IsDelta` for any `extraAxiom`. -/
theorem IsDelta.of_tru {extraAxiom A : HFFormula} (h : IsDelta .tru A) :
    IsDelta extraAxiom A :=
  let h' := (isDelta_def .tru A).1 h
  (isDelta_def extraAxiom A).2 ⟨IsSigma.of_tru h'.1, IsSigma.of_tru h'.2⟩

/-- `IsDelta` transfers backwards along provable equivalence provided supports shrink. -/
theorem IsDelta.of_iff {extraAxiom A B : HFFormula}
    (heq : HFThm extraAxiom ∅ (A.iff B)) (hsupp : B.supp ⊆ A.supp)
    (hB : IsDelta extraAxiom B) : IsDelta extraAxiom A := by
  obtain ⟨hB₁, hB₂⟩ := (isDelta_def extraAxiom B).1 hB
  refine (isDelta_def extraAxiom A).2
    ⟨IsSigma.of_iff heq hsupp hB₁, IsSigma.of_iff ?_ (by simpa using hsupp) hB₂⟩
  have hneg : HFThm extraAxiom ∅ ((A.iff B).imp (A.neg.iff B.neg)) := by
    refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
    simp only [HFFormula.evalIn_imp, HFFormula.evalIn_iff, HFFormula.evalIn_neg]
    tauto
  exact hneg.mp' heq

/-- `IsDelta` is closed under negation. -/
theorem IsDelta.neg {extraAxiom A : HFFormula} (hA : IsDelta extraAxiom A) :
    IsDelta extraAxiom A.neg := by
  obtain ⟨hA₁, hA₂⟩ := (isDelta_def extraAxiom A).1 hA
  refine (isDelta_def extraAxiom A.neg).2 ⟨hA₂, IsSigma.of_iff ?_ (by simp) hA₁⟩
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
  simp

/-- `IsDelta` is closed under disjunction. -/
theorem IsDelta.disj {extraAxiom A B : HFFormula}
    (hA : IsDelta extraAxiom A) (hB : IsDelta extraAxiom B) :
    IsDelta extraAxiom (A.disj B) := by
  obtain ⟨hA₁, hA₂⟩ := (isDelta_def extraAxiom A).1 hA
  obtain ⟨hB₁, hB₂⟩ := (isDelta_def extraAxiom B).1 hB
  refine (isDelta_def extraAxiom (A.disj B)).2
    ⟨hA₁.disj hB₁, IsSigma.of_iff ?_ (by simp) (hA₂.conj hB₂)⟩
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
  simp [not_or]

/-- `IsDelta` is closed under conjunction. -/
theorem IsDelta.conj {extraAxiom A B : HFFormula}
    (hA : IsDelta extraAxiom A) (hB : IsDelta extraAxiom B) :
    IsDelta extraAxiom (A.conj B) := by
  obtain ⟨hA₁, hA₂⟩ := (isDelta_def extraAxiom A).1 hA
  obtain ⟨hB₁, hB₂⟩ := (isDelta_def extraAxiom B).1 hB
  refine (isDelta_def extraAxiom (A.conj B)).2
    ⟨hA₁.conj hB₁, IsSigma.of_iff ?_ (by simp) (hA₂.disj hB₂)⟩
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
  simp only [HFFormula.evalIn_iff, HFFormula.evalIn_neg, HFFormula.evalIn_conj,
    HFFormula.evalIn_disj, not_and_or]

/-- `IsDelta` is closed under implication. -/
theorem IsDelta.imp {extraAxiom A B : HFFormula}
    (hA : IsDelta extraAxiom A) (hB : IsDelta extraAxiom B) :
    IsDelta extraAxiom (A.imp B) := by
  rw [HFFormula.imp_def]
  exact hA.neg.disj hB

/-- `IsDelta` is closed under biconditional equivalence. -/
theorem IsDelta.iff {extraAxiom A B : HFFormula}
    (hA : IsDelta extraAxiom A) (hB : IsDelta extraAxiom B) :
    IsDelta extraAxiom (A.iff B) := by
  rw [HFFormula.iff_def]
  exact (hA.imp hB).conj (hB.imp hA)

/-- `IsDelta` is closed under bounded existential quantification when `i ∉ t.supp`. -/
theorem IsDelta.ex2 {extraAxiom : HFFormula} {i : HFName} {t : HFTerm} {A : HFFormula}
    (hi : i ∉ t.supp) (hA : IsDelta extraAxiom A) : IsDelta extraAxiom (.ex2 i t A) := by
  obtain ⟨hA₁, hA₂⟩ := (isDelta_def extraAxiom A).1 hA
  refine (isDelta_def extraAxiom (.ex2 i t A)).2
    ⟨IsSigma.ex2 i t hA₁, IsSigma.of_iff ?_ (by simp) (IsSigma.all2 hi hA₂)⟩
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
  rw [HFFormula.evalIn_iff, HFFormula.evalIn_neg, HFFormula.evalIn_ex2_of_notMem_supp M e hi,
    HFFormula.evalIn_all2_of_notMem_supp M e hi]
  simp

/-- `IsDelta` is closed under bounded universal quantification when `i ∉ t.supp`. -/
theorem IsDelta.all2 {extraAxiom : HFFormula} {i : HFName} {t : HFTerm} {A : HFFormula}
    (hi : i ∉ t.supp) (hA : IsDelta extraAxiom A) : IsDelta extraAxiom (.all2 i t A) := by
  obtain ⟨hA₁, hA₂⟩ := (isDelta_def extraAxiom A).1 hA
  refine (isDelta_def extraAxiom (.all2 i t A)).2
    ⟨IsSigma.all2 hi hA₁, IsSigma.of_iff ?_ (by simp) (IsSigma.ex2 i t hA₂)⟩
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
  rw [HFFormula.evalIn_iff, HFFormula.evalIn_neg, HFFormula.evalIn_all2_of_notMem_supp M e hi,
    HFFormula.evalIn_ex2_of_notMem_supp M e hi]
  simp

/-- `IsDelta` is closed under arbitrary term substitution. -/
theorem IsDelta.subst {extraAxiom A : HFFormula} (hA : IsDelta extraAxiom A)
    (i : HFName) (t : HFTerm) : IsDelta extraAxiom (A.subst i t) :=
  let ⟨hA₁, hA₂⟩ := (isDelta_def extraAxiom A).1 hA
  (isDelta_def extraAxiom (A.subst i t)).2
    ⟨hA₁.subst i t, by rw [← HFFormula.subst_neg]; exact hA₂.subst i t⟩

/-- Falsity `⊥` is a $\Delta$-formula. -/
theorem isDelta_fls (extraAxiom : HFFormula) : IsDelta extraAxiom .fls := by
  refine (isDelta_def extraAxiom .fls).2
    ⟨isSigma_fls extraAxiom, IsSigma.of_iff ?_ (by simp) (isSigma_tru extraAxiom)⟩
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ by simp)

/-- Truth `⊤` is a $\Delta$-formula. -/
theorem isDelta_tru (extraAxiom : HFFormula) : IsDelta extraAxiom .tru := by
  refine (isDelta_def extraAxiom .tru).2
    ⟨isSigma_tru extraAxiom, IsSigma.of_iff ?_ (by simp) (isSigma_fls extraAxiom)⟩
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ by simp)

/-- Atomic membership `t₁ ∈ t₂` is a $\Delta$-formula. -/
theorem isDelta_mem (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsDelta extraAxiom (.mem t₁ t₂) :=
  (isDelta_def extraAxiom (.mem t₁ t₂)).2
    ⟨isSigma_mem extraAxiom t₁ t₂, isSigma_neg_mem extraAxiom t₁ t₂⟩

/-- Atomic equality `t₁ = t₂` is a $\Delta$-formula. -/
theorem isDelta_eq (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsDelta extraAxiom (.eq t₁ t₂) :=
  (isDelta_def extraAxiom (.eq t₁ t₂)).2
    ⟨isSigma_eq extraAxiom t₁ t₂, isSigma_neg_eq extraAxiom t₁ t₂⟩

/-- Subset inclusion `t₁ ⊆ t₂` is a $\Delta$-formula. -/
theorem isDelta_subset (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsDelta extraAxiom (.subset t₁ t₂) :=
  (isDelta_def extraAxiom (.subset t₁ t₂)).2
    ⟨isSigma_subset extraAxiom t₁ t₂, isSigma_neg_subset extraAxiom t₁ t₂⟩

/-- Positive equality `eqForm t₁ t₂` is a $\Delta$-formula. -/
theorem isDelta_eqForm (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsDelta extraAxiom (eqForm t₁ t₂) :=
  (isDelta_def extraAxiom (eqForm t₁ t₂)).2
    ⟨isSigma_eqForm extraAxiom t₁ t₂, isSigma_neg_eqForm extraAxiom t₁ t₂⟩

/-- Positive inequality `neqForm t₁ t₂` is a $\Delta$-formula. -/
theorem isDelta_neqForm (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsDelta extraAxiom (neqForm t₁ t₂) := by
  refine (isDelta_def extraAxiom (neqForm t₁ t₂)).2
    ⟨isSigma_neqForm extraAxiom t₁ t₂, IsSigma.of_iff ?_ (by simp) (isSigma_eq extraAxiom t₁ t₂)⟩
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ by simp)

/-- Positive non-membership `nonMemForm t₁ t₂` is a $\Delta$-formula. -/
theorem isDelta_nonMemForm (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsDelta extraAxiom (nonMemForm t₁ t₂) := by
  refine (isDelta_def extraAxiom (nonMemForm t₁ t₂)).2
    ⟨isSigma_nonMemForm extraAxiom t₁ t₂,
      IsSigma.of_iff ?_ (by simp) (isSigma_mem extraAxiom t₁ t₂)⟩
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ by simp)

/-! ### Part 3: `IsSigma` Status of Core Model and Coding Predicates -/

private lemma isSigma_neg_conj {extraAxiom A B : HFFormula}
    (hA : IsSigma extraAxiom A.neg) (hB : IsSigma extraAxiom B.neg) :
    IsSigma extraAxiom (A.conj B).neg := by
  refine IsSigma.of_iff ?_ (by simp) (hA.disj hB)
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
  simp only [HFFormula.evalIn_iff, HFFormula.evalIn_neg, HFFormula.evalIn_conj,
    HFFormula.evalIn_disj, not_and_or]

/-- `isTransForm t` is a $\Sigma$-formula. -/
theorem isSigma_isTransForm (extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma extraAxiom (isTransForm t) := by
  rw [isTransForm_def]
  exact IsSigma.all2 (HFName.fresh_notMem t.supp) (isSigma_subset extraAxiom _ t)

/-- `isOrdForm t` is a $\Sigma$-formula. -/
theorem isSigma_isOrdForm (extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma extraAxiom (isOrdForm t) := by
  rw [isOrdForm_def]
  exact (isSigma_isTransForm extraAxiom t).conj
    (IsSigma.all2 (HFName.fresh_notMem t.supp) (isSigma_isTransForm extraAxiom _))

/-- `isVarCodeForm t` is a $\Sigma$-formula. -/
theorem isSigma_isVarCodeForm (extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma extraAxiom (isVarCodeForm t) := by
  rw [isVarCodeForm_def]
  exact IsSigma.ex _ ((isSigma_isOrdForm extraAxiom _).conj (isSigma_eq extraAxiom _ _))

/-- `isSeqForm s t_k` is a $\Sigma$-formula. -/
theorem isSigma_isSeqForm (extraAxiom : HFFormula) (s t_k : HFTerm) :
    IsSigma extraAxiom (isSeqForm s t_k) := by
  let av := s.supp ∪ t_k.supp
  let p₁ := HFName.freshN av 1
  let p₂ := HFName.freshN av 2
  let i := HFName.freshN av 3
  have hp₁s : p₁ ∉ s.supp := fun h ↦ HFName.freshN_notMem av 1 (Finset.mem_union_left _ h)
  have hp₂s : p₂ ∉ s.supp := fun h ↦ HFName.freshN_notMem av 2 (Finset.mem_union_left _ h)
  have hit : i ∉ t_k.supp := fun h ↦ HFName.freshN_notMem av 3 (Finset.mem_union_right _ h)
  rw [isSeqForm_def]
  refine (isSigma_isOrdForm extraAxiom t_k).conj
    ((IsSigma.all2 hp₁s (IsSigma.ex2 _ _ (IsSigma.ex _ (isSigma_eq extraAxiom _ _)))).conj
      ((IsSigma.all2 hit (IsSigma.ex _ (isSigma_mem extraAxiom _ _))).conj
        (IsSigma.all2 hp₁s (IsSigma.all2 hp₂s (IsSigma.all2 hit
          (IsSigma.imp_of_isSigma_neg
            (isSigma_neg_conj (isSigma_neg_mem extraAxiom _ _) (isSigma_neg_mem extraAxiom _ _))
            (isSigma_eq extraAxiom _ _)))))))

/-- `ordAddForm t₁ t₂ t` is a $\Sigma$-formula. -/
theorem isSigma_ordAddForm (extraAxiom : HFFormula) (t₁ t₂ t : HFTerm) :
    IsSigma extraAxiom (ordAddForm t₁ t₂ t) := by
  let av := t₁.supp ∪ t₂.supp ∪ t.supp
  let vj := HFName.freshN av 2
  have hvj : vj ∉ t₂.supp := fun h ↦
    HFName.freshN_notMem av 2 (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  rw [ordAddForm_def]
  exact (isSigma_isOrdForm extraAxiom t₁).conj ((isSigma_isOrdForm extraAxiom t₂).conj
    (IsSigma.ex _ ((isSigma_isSeqForm extraAxiom _ _).conj
      ((isSigma_mem extraAxiom _ _).conj ((isSigma_mem extraAxiom _ _).conj
        (IsSigma.all2 hvj (IsSigma.ex _
          ((isSigma_mem extraAxiom _ _).conj (isSigma_mem extraAxiom _ _)))))))))

/-- `isConstTermForm t` is a $\Sigma$-formula. -/
theorem isSigma_isConstTermForm (extraAxiom : HFFormula) (t : HFTerm) :
    IsSigma extraAxiom (isConstTermForm t) := by
  let av := t.supp ∪ ({0, 1, 2, 3, 4, 5, 6, 7} : Finset ℕ).image HFName.ofNat
  let vk := HFName.freshN av 1
  have h0_mem : HFName.ofNat 0 ∈ av :=
    Finset.mem_union_right _ (Finset.mem_image.2 ⟨0, by decide, rfl⟩)
  have h0_not_vk : HFName.ofNat 0 ∉ (HFTerm.var vk).succ.supp := by
    simp only [HFTerm.supp_succ, HFTerm.supp_var, Finset.mem_singleton]
    exact fun h ↦ HFName.freshN_notMem av 1 (by simpa [vk, ← h] using h0_mem)
  rw [isConstTermForm_def]
  exact IsSigma.ex _ (IsSigma.ex _ ((isSigma_isSeqForm extraAxiom _ _).conj
    ((isSigma_mem extraAxiom _ _).conj (IsSigma.all2 h0_not_vk (IsSigma.ex _
      ((isSigma_mem extraAxiom _ _).conj ((isSigma_eq extraAxiom _ _).disj
        (IsSigma.ex2 _ _ (IsSigma.ex2 _ _ (IsSigma.ex _ (IsSigma.ex _
          ((isSigma_mem extraAxiom _ _).conj
            ((isSigma_mem extraAxiom _ _).conj (isSigma_eq extraAxiom _ _))))))))))))))

/-! ### Part 4: Canonical Ground Terms `HFSet.toConstTerm` and Evaluation -/

namespace HFSet

private noncomputable def toConstTermNat (n : ℕ) : HFTerm :=
  if hn : n = 0 then .zero
  else
    let k := Classical.choose (Nat.exists_most_significant_bit hn)
    let m := n ^^^ (2 ^ k)
    .eats (toConstTermNat m) (toConstTermNat k)
termination_by n
decreasing_by
  · have hk : n.testBit k = true := (Classical.choose_spec (Nat.exists_most_significant_bit hn)).1
    have hmk : (n ^^^ 2 ^ k).testBit k = false := by simp [hk]
    have hmj : ∀ j : ℕ, j ≠ k → (n ^^^ 2 ^ k).testBit j = n.testBit j := fun j hj ↦ by
      simp [hj.symm]
    exact Nat.lt_of_testBit k hmk hk fun j hj ↦ hmj j (Nat.ne_of_gt hj)
  · have hk : n.testBit k = true := (Classical.choose_spec (Nat.exists_most_significant_bit hn)).1
    exact Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit hk)

private lemma toConstTermNat_zero : toConstTermNat 0 = .zero := by
  rw [toConstTermNat]; simp

private lemma toConstTermNat_decomp {n : ℕ} (hn : n ≠ 0) :
    ∃ m k : ℕ, m < n ∧ k < n ∧ n = m ||| 2 ^ k ∧
      toConstTermNat n = .eats (toConstTermNat m) (toConstTermNat k) := by
  set k := Classical.choose (Nat.exists_most_significant_bit hn)
  have hk : n.testBit k = true := (Classical.choose_spec (Nat.exists_most_significant_bit hn)).1
  set m := n ^^^ 2 ^ k
  have hmk : m.testBit k = false := by simp [m, hk]
  have hmj : ∀ j : ℕ, j ≠ k → m.testBit j = n.testBit j := fun j hj ↦ by simp [m, hj.symm]
  refine ⟨m, k, Nat.lt_of_testBit k hmk hk fun j hj ↦ hmj j (Nat.ne_of_gt hj),
    Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit hk),
    Nat.eq_of_testBit_eq fun j ↦ ?_, ?_⟩
  · rcases eq_or_ne j k with rfl | hj
    · simp [hk]
    · simp [hmj j hj, hj.symm]
  · conv_lhs => rw [toConstTermNat]
    split_ifs with hn'
    · exact absurd hn' hn
    · rfl

private lemma supp_toConstTermNat (n : ℕ) : (toConstTermNat n).supp = ∅ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [toConstTermNat_zero]
    · obtain ⟨m, k, hm, hk, _, hterm⟩ := toConstTermNat_decomp hn
      rw [hterm, HFTerm.supp_eats, ih m hm, ih k hk, Finset.empty_union]

private lemma evalIn_toConstTermNat_hfSet (n : ℕ) (e : HFName → HFSet) :
    (toConstTermNat n).evalIn HFSet e = ofAckermann n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [toConstTermNat_zero]
    · obtain ⟨m, k, hm, hk, hbit, hterm⟩ := toConstTermNat_decomp hn
      rw [hterm, HFTerm.evalIn_eats, ih m hm, ih k hk, hfStructure_eats_hfSet,
        ← ofAckermann_lor_two_pow, ← hbit]

/-- Canonical closed `HFTerm` representing any hereditarily finite set `x : HFSet`. -/
noncomputable def toConstTerm (x : HFSet) : HFTerm :=
  toConstTermNat (ackermannCode x)

@[simp] theorem toConstTerm_zero : toConstTerm 0 = .zero := by
  rw [toConstTerm, ackermannCode_zero, toConstTermNat_zero]

@[simp, grind =] theorem supp_toConstTerm (x : HFSet) : x.toConstTerm.supp = ∅ :=
  supp_toConstTermNat (ackermannCode x)

/-- `x.toConstTerm` is a closed term for every `x : HFSet`. -/
theorem isClosed_toConstTerm (x : HFSet) : x.toConstTerm.IsClosed :=
  (HFTerm.isClosed_iff _).2 (supp_toConstTerm x)

@[simp, grind =] theorem subst_toConstTerm (x : HFSet) (i : HFName) (t : HFTerm) :
    x.toConstTerm.subst i t = x.toConstTerm :=
  HFTerm.subst_eq_self_of_notMem_supp (by simp) t

/-- Evaluating `x.toConstTerm` in the standard model `HFSet` returns `x`. -/
theorem evalIn_toConstTerm_hfSet (x : HFSet) (e : HFName → HFSet) :
    x.toConstTerm.evalIn HFSet e = x := by
  rw [toConstTerm, evalIn_toConstTermNat_hfSet, ofAckermann_ackermannCode]

end HFSet

private lemma mem_toConstTermNat_evalIn_iff (M : Type*) [HFStructure M] [IsHFModel M]
    (e : HFName → M) (n : ℕ) (z : M) :
    HFStructure.mem z ((HFSet.toConstTermNat n).evalIn M e) ↔
      ∃ u : HFSet, u ∈ HFSet.ofAckermann n ∧ z = u.toConstTerm.evalIn M e := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [HFSet.toConstTermNat_zero]
    · obtain ⟨m, k, hm, hk, hbit, hterm⟩ := HFSet.toConstTermNat_decomp hn
      rw [hterm, HFTerm.evalIn_eats, mem_eats_iff, ih m hm, hbit, HFSet.ofAckermann_lor_two_pow]
      constructor
      · rintro (⟨u, hum, rfl⟩ | rfl)
        · exact ⟨u, HFSet.mem_eats_of_mem _ hum, rfl⟩
        · exact ⟨HFSet.ofAckermann k, HFSet.mem_eats_self _ _,
            by rw [HFSet.toConstTerm, HFSet.ackermannCode_ofAckermann]⟩
      · rintro ⟨u, hu, rfl⟩
        rcases HFSet.mem_eats_iff.1 hu with hum | rfl
        · exact Or.inl ⟨u, hum, rfl⟩
        · exact Or.inr (by rw [HFSet.toConstTerm, HFSet.ackermannCode_ofAckermann])

/-- In any `IsHFModel M`, membership in `x.toConstTerm.evalIn M e` corresponds exactly to
membership in `x : HFSet`. -/
theorem mem_toConstTerm_evalIn_iff (M : Type*) [HFStructure M] [IsHFModel M]
    (e : HFName → M) (x : HFSet) (z : M) :
    HFStructure.mem z (x.toConstTerm.evalIn M e) ↔
      ∃ u ∈ x, z = u.toConstTerm.evalIn M e := by
  have h := mem_toConstTermNat_evalIn_iff M e (HFSet.ackermannCode x) z
  rwa [HFSet.ofAckermann_ackermannCode] at h

/-- In any `IsHFModel M`, `x ↦ x.toConstTerm.evalIn M e` is injective on `HFSet`. -/
theorem toConstTerm_evalIn_inj (M : Type*) [HFStructure M] [IsHFModel M]
    (e : HFName → M) {x y : HFSet} :
    x.toConstTerm.evalIn M e = y.toConstTerm.evalIn M e ↔ x = y := by
  suffices ∀ x y : HFSet, x.toConstTerm.evalIn M e = y.toConstTerm.evalIn M e → x = y from
    ⟨this x y, fun h ↦ h ▸ rfl⟩
  intro x
  induction x using HFSet.mem_induction with
  | h x ih =>
    intro y heq
    refine HFSet.ext_mem fun u ↦ ⟨fun hux ↦ ?_, fun huy ↦ ?_⟩
    · have hmem : HFStructure.mem (u.toConstTerm.evalIn M e) (y.toConstTerm.evalIn M e) := by
        rw [← heq]
        exact (mem_toConstTerm_evalIn_iff M e x _).2 ⟨u, hux, rfl⟩
      obtain ⟨v, hvy, hv⟩ := (mem_toConstTerm_evalIn_iff M e y _).1 hmem
      exact (ih u hux v hv).symm ▸ hvy
    · have hmem : HFStructure.mem (u.toConstTerm.evalIn M e) (x.toConstTerm.evalIn M e) := by
        rw [heq]
        exact (mem_toConstTerm_evalIn_iff M e y _).2 ⟨u, huy, rfl⟩
      obtain ⟨v, hvx, hv⟩ := (mem_toConstTerm_evalIn_iff M e x _).1 hmem
      exact (ih v hvx u hv.symm) ▸ hvx

/-- In any `IsHFModel M`, `mem` on evaluated `toConstTerm` terms matches `HFSet` membership. -/
theorem mem_toConstTerm_evalIn_hfSet_iff (M : Type*) [HFStructure M] [IsHFModel M]
    (e : HFName → M) {x y : HFSet} :
    HFStructure.mem (x.toConstTerm.evalIn M e) (y.toConstTerm.evalIn M e) ↔ x ∈ y := by
  rw [mem_toConstTerm_evalIn_iff]
  exact ⟨fun ⟨u, huy, hxu⟩ ↦ (toConstTerm_evalIn_inj M e).1 hxu ▸ huy, fun hxy ↦ ⟨x, hxy, rfl⟩⟩

/-! ### Part 5: $\Sigma$-Completeness and Numeralwise Expressibility -/

section SubstEnv

private def termSubstMap (σ : HFName → HFTerm) : HFTerm → HFTerm
  | .zero => .zero
  | .var i => σ i
  | .eats t₁ t₂ => .eats (termSubstMap σ t₁) (termSubstMap σ t₂)

private def dbTermSubstMap (σ : HFName → HFTerm) : DBTerm → DBTerm
  | .zero => .zero
  | .fvar i => .ofHFTerm (σ i)
  | .bvar k => .bvar k
  | .eats t₁ t₂ => .eats (dbTermSubstMap σ t₁) (dbTermSubstMap σ t₂)

private def dbFormulaSubstMap (σ : HFName → HFTerm) : DBFormula → DBFormula
  | .mem t₁ t₂ => .mem (dbTermSubstMap σ t₁) (dbTermSubstMap σ t₂)
  | .eq t₁ t₂ => .eq (dbTermSubstMap σ t₁) (dbTermSubstMap σ t₂)
  | .disj φ ψ => .disj (dbFormulaSubstMap σ φ) (dbFormulaSubstMap σ ψ)
  | .neg φ => .neg (dbFormulaSubstMap σ φ)
  | .ex φ => .ex (dbFormulaSubstMap σ φ)

private lemma dbTermSubstMap_ofHFTerm (σ : HFName → HFTerm) (t : HFTerm) :
    dbTermSubstMap σ (.ofHFTerm t) = .ofHFTerm (termSubstMap σ t) := by
  induction t <;> simp_all [dbTermSubstMap, termSubstMap]

private lemma dbTermSubstMap_lcAt (σ : HFName → HFTerm) (t : DBTerm) (d : ℕ) :
    (dbTermSubstMap σ t).lcAt d ↔ t.lcAt d := by
  induction t <;> simp_all [dbTermSubstMap]

private lemma dbFormulaSubstMap_lcAt (σ : HFName → HFTerm) (φ : DBFormula) (d : ℕ) :
    (dbFormulaSubstMap σ φ).lcAt d ↔ φ.lcAt d := by
  induction φ generalizing d <;> simp_all [dbFormulaSubstMap, dbTermSubstMap_lcAt]

private lemma dbTermSubstMap_congr_fvars {σ₁ σ₂ : HFName → HFTerm} {t : DBTerm}
    (h : ∀ k ∈ t.fvars, σ₁ k = σ₂ k) :
    dbTermSubstMap σ₁ t = dbTermSubstMap σ₂ t := by
  induction t with
  | fvar k => simp [dbTermSubstMap, h k (by simp)]
  | eats _ _ ih₁ ih₂ =>
    simp [dbTermSubstMap, ih₁ fun k hk ↦ h k (by simp [hk]),
      ih₂ fun k hk ↦ h k (by simp [hk])]
  | _ => rfl

private lemma dbFormulaSubstMap_congr_fvars {σ₁ σ₂ : HFName → HFTerm} {φ : DBFormula}
    (h : ∀ k ∈ φ.fvars, σ₁ k = σ₂ k) :
    dbFormulaSubstMap σ₁ φ = dbFormulaSubstMap σ₂ φ := by
  induction φ with
  | mem t₁ t₂ | eq t₁ t₂ =>
    simp only [dbFormulaSubstMap]
    congr 1
    · exact dbTermSubstMap_congr_fvars fun k hk ↦ h k (by simp [hk])
    · exact dbTermSubstMap_congr_fvars fun k hk ↦ h k (by simp [hk])
  | disj _ _ ih₁ ih₂ =>
    simp [dbFormulaSubstMap, ih₁ fun k hk ↦ h k (by simp [hk]),
      ih₂ fun k hk ↦ h k (by simp [hk])]
  | neg _ ih | ex _ ih => simp [dbFormulaSubstMap, ih h]

private lemma dbTermSubstMap_eq_self {σ : HFName → HFTerm} {t : DBTerm}
    (h : ∀ k ∈ t.fvars, σ k = .var k) : dbTermSubstMap σ t = t := by
  induction t with
  | fvar k => simp [dbTermSubstMap, h k (by simp)]
  | eats _ _ ih₁ ih₂ =>
    simp [dbTermSubstMap, ih₁ fun k hk ↦ h k (by simp [hk]),
      ih₂ fun k hk ↦ h k (by simp [hk])]
  | _ => rfl

private lemma dbFormulaSubstMap_eq_self {σ : HFName → HFTerm} {φ : DBFormula}
    (h : ∀ k ∈ φ.fvars, σ k = .var k) : dbFormulaSubstMap σ φ = φ := by
  induction φ with
  | mem t₁ t₂ | eq t₁ t₂ =>
    simp only [dbFormulaSubstMap]
    congr 1
    · exact dbTermSubstMap_eq_self fun k hk ↦ h k (by simp [hk])
    · exact dbTermSubstMap_eq_self fun k hk ↦ h k (by simp [hk])
  | disj _ _ ih₁ ih₂ =>
    simp [dbFormulaSubstMap, ih₁ fun k hk ↦ h k (by simp [hk]),
      ih₂ fun k hk ↦ h k (by simp [hk])]
  | neg _ ih | ex _ ih => simp [dbFormulaSubstMap, ih h]

private lemma abst_dbTermSubstMap_update {σ : HFName → HFTerm} (hσ : ∀ k, (σ k).IsClosed)
    (t : DBTerm) (i : HFName) (d : ℕ) :
    (dbTermSubstMap (Function.update σ i (.var i)) t).abst i d =
      dbTermSubstMap (Function.update σ i (.var i)) (t.abst i d) := by
  induction t with
  | zero | bvar _ => rfl
  | fvar k =>
    by_cases hki : k = i
    · subst hki; simp [dbTermSubstMap]
    · have hi_not : i ∉ (σ k).supp := (HFTerm.isClosed_iff _).1 (hσ k) ▸ Finset.notMem_empty i
      simp [dbTermSubstMap, hki, Ne.symm hki, dbTerm_abst_of_notMem hi_not]
  | eats _ _ ih₁ ih₂ => simp [dbTermSubstMap, ih₁, ih₂]

private lemma abst_dbFormulaSubstMap_update {σ : HFName → HFTerm} (hσ : ∀ k, (σ k).IsClosed)
    (φ : DBFormula) (i : HFName) (d : ℕ) :
    (dbFormulaSubstMap (Function.update σ i (.var i)) φ).abst i d =
      dbFormulaSubstMap (Function.update σ i (.var i)) (φ.abst i d) := by
  induction φ generalizing d <;> simp [dbFormulaSubstMap, abst_dbTermSubstMap_update hσ, *]

private lemma substFVar_dbTermSubstMap_update {σ : HFName → HFTerm} (hσ : ∀ k, (σ k).IsClosed)
    (t : DBTerm) (i : HFName) (x : HFTerm) :
    (dbTermSubstMap (Function.update σ i (.var i)) t).substFVar i x =
      dbTermSubstMap (Function.update σ i x) t := by
  induction t with
  | zero | bvar _ => rfl
  | fvar k =>
    by_cases hki : k = i
    · subst hki; simp [dbTermSubstMap]
    · have hi_not : i ∉ (σ k).supp := (HFTerm.isClosed_iff _).1 (hσ k) ▸ Finset.notMem_empty i
      simp [dbTermSubstMap, hki, DBTerm.substFVar_ofHFTerm,
        HFTerm.subst_eq_self_of_notMem_supp hi_not]
  | eats _ _ ih₁ ih₂ => simp [dbTermSubstMap, ih₁, ih₂]

private lemma substFVar_dbFormulaSubstMap_update {σ : HFName → HFTerm} (hσ : ∀ k, (σ k).IsClosed)
    (φ : DBFormula) (i : HFName) (x : HFTerm) :
    (dbFormulaSubstMap (Function.update σ i (.var i)) φ).substFVar i x =
      dbFormulaSubstMap (Function.update σ i x) φ := by
  induction φ <;> simp [dbFormulaSubstMap, substFVar_dbTermSubstMap_update hσ, *]

private def formulaSubstMap (σ : HFName → HFTerm) (A : HFFormula) : HFFormula :=
  HFFormula.equivLocallyClosedDB.symm
    ⟨dbFormulaSubstMap σ A.toDB, (dbFormulaSubstMap_lcAt σ A.toDB 0).2 A.toDB_lcAt⟩

private lemma toDB_formulaSubstMap (σ : HFName → HFTerm) (A : HFFormula) :
    (formulaSubstMap σ A).toDB = dbFormulaSubstMap σ A.toDB :=
  HFFormula.toDB_equivLocallyClosedDB_symm _

private lemma formulaSubstMap_mem (σ : HFName → HFTerm) (t₁ t₂ : HFTerm) :
    formulaSubstMap σ (.mem t₁ t₂) = .mem (termSubstMap σ t₁) (termSubstMap σ t₂) := by
  ext; simp [toDB_formulaSubstMap, dbFormulaSubstMap, dbTermSubstMap_ofHFTerm]

private lemma formulaSubstMap_disj (σ : HFName → HFTerm) (A B : HFFormula) :
    formulaSubstMap σ (A.disj B) = (formulaSubstMap σ A).disj (formulaSubstMap σ B) := by
  ext; simp [toDB_formulaSubstMap, dbFormulaSubstMap]

private lemma formulaSubstMap_neg (σ : HFName → HFTerm) (A : HFFormula) :
    formulaSubstMap σ A.neg = (formulaSubstMap σ A).neg := by
  ext; simp [toDB_formulaSubstMap, dbFormulaSubstMap]

private lemma formulaSubstMap_conj (σ : HFName → HFTerm) (A B : HFFormula) :
    formulaSubstMap σ (A.conj B) = (formulaSubstMap σ A).conj (formulaSubstMap σ B) := by
  simp only [HFFormula.conj_def, formulaSubstMap_neg, formulaSubstMap_disj]

private lemma formulaSubstMap_imp (σ : HFName → HFTerm) (A B : HFFormula) :
    formulaSubstMap σ (A.imp B) = (formulaSubstMap σ A).imp (formulaSubstMap σ B) := by
  simp only [HFFormula.imp_def, formulaSubstMap_disj, formulaSubstMap_neg]

private lemma formulaSubstMap_ex {σ : HFName → HFTerm} (hσ : ∀ k, (σ k).IsClosed)
    (i : HFName) (A : HFFormula) :
    formulaSubstMap σ (.ex i A) = .ex i (formulaSubstMap (Function.update σ i (.var i)) A) := by
  ext
  simp only [toDB_formulaSubstMap, HFFormula.toDB_ex, dbFormulaSubstMap, DBFormula.ex.injEq]
  have hcongr :
      dbFormulaSubstMap σ (A.toDB.abst i 0) =
        dbFormulaSubstMap (Function.update σ i (.var i)) (A.toDB.abst i 0) :=
    dbFormulaSubstMap_congr_fvars fun k hk ↦ by
      have hki : k ≠ i := Finset.notMem_singleton.1
        (Finset.mem_sdiff.1 (DBFormula.fvars_abst A.toDB i 0 ▸ hk)).2
      simp [Function.update_of_ne hki]
  rw [hcongr, abst_dbFormulaSubstMap_update hσ]

private lemma formulaSubstMap_all {σ : HFName → HFTerm} (hσ : ∀ k, (σ k).IsClosed)
    (i : HFName) (A : HFFormula) :
    formulaSubstMap σ (.all i A) = .all i (formulaSubstMap (Function.update σ i (.var i)) A) := by
  simp only [HFFormula.all_def, formulaSubstMap_neg, formulaSubstMap_ex hσ]

private lemma formulaSubstMap_all2 {σ : HFName → HFTerm} (hσ : ∀ k, (σ k).IsClosed)
    (i : HFName) (t : HFTerm) (A : HFFormula) :
    formulaSubstMap σ (.all2 i t A) =
      .all2 i (termSubstMap (Function.update σ i (.var i)) t)
        (formulaSubstMap (Function.update σ i (.var i)) A) := by
  simp only [HFFormula.all2_def, formulaSubstMap_all hσ, formulaSubstMap_imp,
    formulaSubstMap_mem, termSubstMap, Function.update_self]

private lemma subst_formulaSubstMap_update {σ : HFName → HFTerm} (hσ : ∀ k, (σ k).IsClosed)
    (A : HFFormula) (i : HFName) (x : HFTerm) :
    (formulaSubstMap (Function.update σ i (.var i)) A).subst i x =
      formulaSubstMap (Function.update σ i x) A := by
  ext
  simp only [HFFormula.toDB_subst, toDB_formulaSubstMap, substFVar_dbFormulaSubstMap_update hσ]

private lemma formulaSubstMap_of_isGround (σ : HFName → HFTerm) {A : HFFormula}
    (hA : A.IsGround) : formulaSubstMap σ A = A := by
  ext
  rw [toDB_formulaSubstMap]
  refine dbFormulaSubstMap_eq_self fun k hk ↦ ?_
  rw [← HFFormula.supp_def, (HFFormula.isGround_iff A).1 hA] at hk
  exact False.elim (Finset.notMem_empty k hk)

private noncomputable def envMap (e : HFName → HFSet) : HFName → HFTerm :=
  fun k ↦ (e k).toConstTerm

private lemma isClosed_envMap (e : HFName → HFSet) (k : HFName) : (envMap e k).IsClosed :=
  HFSet.isClosed_toConstTerm (e k)

private lemma envMap_update (e : HFName → HFSet) (i : HFName) (a : HFSet) :
    envMap (Function.update e i a) = Function.update (envMap e) i a.toConstTerm := by
  ext k
  by_cases hki : k = i <;> simp [envMap, hki]

private noncomputable def disjEqToConst (i : HFName) : List HFSet → HFFormula
  | [] => .fls
  | u :: us => (HFFormula.eq (.var i) u.toConstTerm).disj (disjEqToConst i us)

private lemma evalIn_disjEqToConst_of_mem {M : Type*} [HFStructure M] (env : HFName → M)
    (i : HFName) {u : HFSet} {l : List HFSet} (hu : u ∈ l)
    (heq : env i = u.toConstTerm.evalIn M env) :
    (disjEqToConst i l).evalIn M env := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hu)
  | cons a l ih =>
    rw [disjEqToConst, HFFormula.evalIn_disj, HFFormula.evalIn_eq, HFTerm.evalIn_var]
    rcases List.mem_cons.1 hu with rfl | hul
    · exact Or.inl heq
    · exact Or.inr (ih hul)

private lemma hfthm_mem_imp_disjEqToConst (extraAxiom : HFFormula) (i : HFName) (s : HFSet) :
    HFThm extraAxiom ∅ ((HFFormula.mem (.var i) s.toConstTerm).imp
      (disjEqToConst i s.elems.toList)) := by
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ env ↦ ?_)
  rw [HFFormula.evalIn_imp, HFFormula.evalIn_mem, HFTerm.evalIn_var]
  intro hmem
  obtain ⟨u, hus, heq⟩ := (mem_toConstTerm_evalIn_iff M env s (env i)).1 hmem
  exact evalIn_disjEqToConst_of_mem env i (Finset.mem_toList.2 (HFSet.mem_elems.2 hus)) heq

private lemma hfthm_eq_toConst_imp {extraAxiom : HFFormula} {i : HFName} {u : HFSet}
    {A : HFFormula} (hsub : HFThm extraAxiom ∅ (A.subst i u.toConstTerm)) :
    HFThm extraAxiom ∅ ((HFFormula.eq (.var i) u.toConstTerm).imp A) := by
  have hcongr : HFThm extraAxiom ∅
      ((A.subst i u.toConstTerm).imp ((HFFormula.eq (.var i) u.toConstTerm).imp A)) := by
    refine HFThm.of_tru (HFThm.complete fun M _ _ _ env ↦ ?_)
    simp only [HFFormula.evalIn_imp, HFFormula.evalIn_subst, HFFormula.evalIn_eq,
      HFTerm.evalIn_var]
    intro hA heq
    rwa [← heq, Function.update_eq_self] at hA
  exact hcongr.mp' hsub

private lemma hfthm_disjEqToConst_imp {extraAxiom : HFFormula} {i : HFName} {A : HFFormula}
    (l : List HFSet) (hl : ∀ u ∈ l, HFThm extraAxiom ∅ (A.subst i u.toConstTerm)) :
    HFThm extraAxiom ∅ ((disjEqToConst i l).imp A) := by
  induction l with
  | nil => exact HFThm.efq extraAxiom ∅ A
  | cons u l ih =>
    rw [disjEqToConst]
    refine HFThm.deduction (HFThm.disj_elim (.hyp (Set.mem_insert _ _)) ?_ ?_)
    · exact (hfthm_eq_toConst_imp (hl u List.mem_cons_self)).mono (Set.empty_subset _)
    · exact (ih fun v hv ↦ hl v (List.mem_cons_of_mem u hv)).mono (Set.empty_subset _)

private lemma isStrictSigma_subst_envMap {extraAxiom B : HFFormula} (hB : IsStrictSigma B) :
    ∀ e : HFName → HFSet, B.evalIn HFSet e → HFThm extraAxiom ∅ (formulaSubstMap (envMap e) B) := by
  induction hB with
  | mem i j =>
    intro e he
    rw [formulaSubstMap_mem, termSubstMap, termSubstMap]
    refine HFThm.of_tru (HFThm.complete fun M _ _ _ env ↦ ?_)
    simp only [envMap, HFFormula.evalIn_mem, mem_toConstTerm_evalIn_hfSet_iff]
    simpa using he
  | disj _ _ ih₁ ih₂ =>
    intro e he
    rw [formulaSubstMap_disj]
    rcases (HFFormula.evalIn_disj HFSet e _ _).1 he with h₁ | h₂
    · exact HFThm.disj_inl (ih₁ e h₁)
    · exact HFThm.disj_inr (ih₂ e h₂)
  | conj _ _ ih₁ ih₂ =>
    intro e he
    rw [formulaSubstMap_conj]
    obtain ⟨h₁, h₂⟩ := (HFFormula.evalIn_conj HFSet e _ _).1 he
    exact HFThm.conj_intro (ih₁ e h₁) (ih₂ e h₂)
  | ex i _ ih =>
    intro e he
    obtain ⟨a, ha⟩ := (HFFormula.evalIn_ex HFSet e i _).1 he
    have hthm := ih (Function.update e i a) ha
    rw [envMap_update, ← subst_formulaSubstMap_update (isClosed_envMap e) _ i a.toConstTerm]
      at hthm
    rw [formulaSubstMap_ex (isClosed_envMap e)]
    exact (HFThm.spec ∅ (mem_specialAxioms_iff.2 ⟨_, i, a.toConstTerm, rfl⟩)).mp' hthm
  | @all2 i j A _ hji _ ih =>
    intro e he
    rw [HFFormula.evalIn_all2_of_notMem_supp HFSet e (by simp [hji.symm])] at he
    have hall_u : ∀ u ∈ (e j).elems.toList, HFThm extraAxiom ∅
        ((formulaSubstMap (Function.update (envMap e) i (.var i)) A).subst i u.toConstTerm) := by
      intro u hu
      have hmem : u ∈ e j := HFSet.mem_elems.1 (Finset.mem_toList.1 hu)
      have hthm := ih (Function.update e i u) (he u (by simpa using hmem))
      rwa [envMap_update, ← subst_formulaSubstMap_update (isClosed_envMap e) A i u.toConstTerm]
        at hthm
    have himp : HFThm extraAxiom ∅
        ((HFFormula.mem (.var i) (e j).toConstTerm).imp
          (formulaSubstMap (Function.update (envMap e) i (.var i)) A)) :=
      HFThm.imp_trans_rule (hfthm_disjEqToConst_imp (e j).elems.toList hall_u)
        (hfthm_mem_imp_disjEqToConst extraAxiom i (e j))
    rw [formulaSubstMap_all2 (isClosed_envMap e), termSubstMap,
      Function.update_of_ne hji, HFFormula.all2_def]
    exact HFThm.all_intro i himp fun _ hC ↦ False.elim (Set.notMem_empty _ hC)

end SubstEnv

/-- $\Sigma$-completeness for strict $\Sigma$-sentences (`IsStrictSigma`). -/
theorem isStrictSigma_imp_hfthm {extraAxiom B : HFFormula} (hB : IsStrictSigma B)
    (hgr : B.IsGround) (hev : B.evalIn HFSet defaultEnv) : HFThm extraAxiom ∅ B := by
  have hthm := isStrictSigma_subst_envMap (extraAxiom := extraAxiom) hB defaultEnv hev
  rwa [formulaSubstMap_of_isGround _ hgr] at hthm

/-- $\Sigma$-completeness (`Sigma_fm_imp_thm` in `logic-paper.tex` line 397): every ground
$\Sigma$-sentence true in the standard model `HFSet` is derivable in `HFThm extraAxiom ∅` whenever
`extraAxiom` holds in `HFSet`. -/
theorem sigmaFm_imp_hfthm {extraAxiom A : HFFormula} (hA : IsSigma extraAxiom A)
    (hgr : A.IsGround) (hextra : ∀ e : HFName → HFSet, extraAxiom.evalIn HFSet e)
    (hev : A.evalIn HFSet defaultEnv) : HFThm extraAxiom ∅ A := by
  obtain ⟨B, hB_strict, hB_supp, hiff⟩ := (isSigma_def extraAxiom A).1 hA
  have hB_gr : B.IsGround :=
    (HFFormula.isGround_iff B).2
      (Finset.subset_empty.1 (hB_supp.trans ((HFFormula.isGround_iff A).1 hgr).le))
  have hsound := HFThm.sound (e := defaultEnv) hextra hiff fun _ hC ↦
    False.elim (Set.notMem_empty _ hC)
  have hB_ev : B.evalIn HFSet defaultEnv :=
    ((HFFormula.evalIn_iff HFSet defaultEnv A B).1 hsound).1 hev
  exact (HFThm.iff_mpr hiff).mp' (isStrictSigma_imp_hfthm hB_strict hB_gr hB_ev)

/-- $\Sigma$-completeness for pure-HF $\Sigma$-sentences (`extraAxiom = .tru`), lifting to any
arbitrary `extraAxiom` without assuming `extraAxiom` holds in `HFSet`. -/
theorem sigmaFm_imp_hfthm_of_tru {extraAxiom A : HFFormula} (hA : IsSigma .tru A)
    (hgr : A.IsGround) (hev : A.evalIn HFSet defaultEnv) : HFThm extraAxiom ∅ A :=
  HFThm.of_tru (sigmaFm_imp_hfthm hA hgr (fun _ ↦ by simp) hev)

/-- Numeralwise $\Sigma$-completeness for unary formulas (`eqn:true`, `logic-paper.tex` line 97):
if `A` is `IsSigma extraAxiom` with `A.supp ⊆ {v}` and holds at `x : HFSet`, then
`∅ ⊢ A[v := x.toConstTerm]`. -/
theorem sigmaFm_subst_imp_hfthm {extraAxiom A : HFFormula} {v : HFName} {x : HFSet}
    (hA : IsSigma extraAxiom A) (hsupp : A.supp ⊆ {v})
    (hextra : ∀ e : HFName → HFSet, extraAxiom.evalIn HFSet e)
    (hev : A.evalIn HFSet (Function.update defaultEnv v x)) :
    HFThm extraAxiom ∅ (A.subst v x.toConstTerm) := by
  have hgr : (A.subst v x.toConstTerm).IsGround := by
    rw [HFFormula.isGround_iff, Finset.eq_empty_iff_forall_notMem]
    intro k hk
    have hsub := HFFormula.supp_subst_subset A v x.toConstTerm hk
    simp only [HFSet.supp_toConstTerm, Finset.union_empty, Finset.mem_sdiff,
      Finset.mem_singleton] at hsub
    exact hsub.2 (Finset.mem_singleton.1 (hsupp hsub.1))
  have hev' : (A.subst v x.toConstTerm).evalIn HFSet defaultEnv := by
    rwa [HFFormula.evalIn_subst, HFSet.evalIn_toConstTerm_hfSet]
  exact sigmaFm_imp_hfthm (hA.subst v x.toConstTerm) hgr hextra hev'

/-- Numeralwise $\Sigma$-completeness for unary pure-HF $\Sigma$-formulas (`extraAxiom = .tru`). -/
theorem sigmaFm_subst_imp_hfthm_of_tru {extraAxiom A : HFFormula} {v : HFName} {x : HFSet}
    (hA : IsSigma .tru A) (hsupp : A.supp ⊆ {v})
    (hev : A.evalIn HFSet (Function.update defaultEnv v x)) :
    HFThm extraAxiom ∅ (A.subst v x.toConstTerm) :=
  HFThm.of_tru (sigmaFm_subst_imp_hfthm hA hsupp (fun _ ↦ by simp) hev)

/-- Refutation completeness for ground $\Delta$-sentences false in `HFSet`. -/
theorem deltaFm_neg_imp_hfthm {extraAxiom A : HFFormula} (hA : IsDelta extraAxiom A)
    (hgr : A.IsGround) (hextra : ∀ e : HFName → HFSet, extraAxiom.evalIn HFSet e)
    (hev : ¬ A.evalIn HFSet defaultEnv) : HFThm extraAxiom ∅ A.neg :=
  sigmaFm_imp_hfthm ((isDelta_def extraAxiom A).1 hA).2 (by simpa using hgr) hextra
    (by simpa using hev)

/-- Numeralwise $\Delta$-refutation completeness (`eqn:false`, `logic-paper.tex` line 98):
if `A` is `IsDelta extraAxiom` with `A.supp ⊆ {v}` and fails at `x : HFSet`, then
`∅ ⊢ ¬ A[v := x.toConstTerm]`. -/
theorem deltaFm_subst_neg_imp_hfthm {extraAxiom A : HFFormula} {v : HFName} {x : HFSet}
    (hA : IsDelta extraAxiom A) (hsupp : A.supp ⊆ {v})
    (hextra : ∀ e : HFName → HFSet, extraAxiom.evalIn HFSet e)
    (hev : ¬ A.evalIn HFSet (Function.update defaultEnv v x)) :
    HFThm extraAxiom ∅ (A.subst v x.toConstTerm).neg := by
  rw [← HFFormula.subst_neg]
  exact sigmaFm_subst_imp_hfthm ((isDelta_def extraAxiom A).1 hA).2 (by simpa using hsupp) hextra
    (by simpa using hev)

end Papers.arxiv_2104_14260
