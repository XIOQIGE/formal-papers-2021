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

public import Papers.arxiv_2104_14260.DiagonalKRP
public import Papers.arxiv_2104_14260.ProofPredicate

/-!
# Gödel's First Incompleteness Theorem and Section 6 Replacement Sequence

Formalizes Paulson's Section 5 First Incompleteness Theorem (`logic-paper.tex`, Figure 1,
``) and Section 6 `QR`-constrained replacement sequence (`logic-paper.tex`
lines 655–665), all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `goedel_I_half`: assuming only consistency `¬ HFThm extraAxiom ∅ .fls`, constructs a ground
   sentence `δ` such that `∅ ⊢ δ ↔ ¬ PfP ⌜δ⌝` and `¬ ∅ ⊢ δ`.
2. `evalIn_iff_not_pfIn_of_diag`: in every `IsHFModel M` validating `extraAxiom`, any fixed point
   `δ` of `¬ PfP ⌜-⌝` satisfies `δ.evalIn M e ↔ ¬ PfIn extraAxiom M ((quotFm δ).evalIn M e)`.
3. `goedel_I`, `not_hfthm_fls_of_sound`, `goedel_I_of_sound`, `goedel_I_tru`: Paulson's full
   Figure 1 First Incompleteness Theorem (under `hextra : ∀ e', extraAxiom.evalIn HFSet e'` per
   Footnote 2, since unrefutability `¬ ∅ ⊢ ¬δ` uses `pf_quot_imp_hfthm` and standard-model
   truth `δ.evalIn HFSet e` holds in `HFSet` — whereas a non-standard `IsHFModel M` may
   falsify `δ` if `M` contains a non-standard internal proof of `⌜δ⌝`), plus unconditional
   specializations without explicit consistency assumptions (`goedel_I_of_sound`, `goedel_I_tru`).
4. Section 6 `QR`-constrained replacement sequence (`sec6_base_hfthm`, `sec6_pf_quot_hfthm`,
   `sec6_pf_step1_hfthm`, `sec6_pf_step2_hfthm`): deriving
   `{qrForm (.var vx) (.var vx'), qrForm (.var vy) (.var vy')} ⊢`
   `pfForm extraAxiom (vquotFm {vx', vy'} (.mem (.var vy') (.eats (.var vx') (.var vy'))))`.

## Main declarations

* `Papers.arxiv_2104_14260.goedel_I_half`: unprovable Gödel sentence from consistency alone.
* `Papers.arxiv_2104_14260.evalIn_iff_not_pfIn_of_diag`: model-universal equivalence of a
  Gödel fixed point with internal unprovability.
* `Papers.arxiv_2104_14260.goedel_I`: Figure 1 First Incompleteness Theorem.
* `Papers.arxiv_2104_14260.not_hfthm_fls_of_model`,
  `Papers.arxiv_2104_14260.not_hfthm_fls_of_sound`,
  `Papers.arxiv_2104_14260.goedel_I_of_sound`,
  `Papers.arxiv_2104_14260.goedel_I_tru`: consistency from model soundness and unconditional
  pure-HF First Incompleteness Theorem.
* `Papers.arxiv_2104_14260.sec6_base_hfthm`, `Papers.arxiv_2104_14260.sec6_pf_quot_hfthm`,
  `Papers.arxiv_2104_14260.sec6_pf_step1_hfthm`,
  `Papers.arxiv_2104_14260.sec6_pf_step2_hfthm`: Section 6 `QR`-constrained pseudo-coding
  replacement sequence.

## Source correspondence

* `logic-paper.tex`:
  - Section 3 (``, lines 340–345, Footnote 2): truth assumption on
    `extraAxiom`.
  - Section 5 (``, lines 513–561 & Figure 1 ``): `goedel_I`.
  - Section 6 (``, lines 605–610 & 655–665): `sec6_base_hfthm`,
    `sec6_pf_quot_hfthm`, `sec6_pf_step1_hfthm`, `sec6_pf_step2_hfthm`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Part 1: Gödel's First Incompleteness Theorem (Section 5, Figure 1) -/

/-- First half of Gödel's First Incompleteness Theorem: assuming only consistency
`¬ HFThm extraAxiom ∅ .fls` (without requiring `extraAxiom` to be valid in `HFSet`), there
exists a sentence `δ` provably equivalent to `¬ pfForm extraAxiom (quotFm δ)` that is not
provable from `∅`. -/
theorem goedel_I_half {extraAxiom : HFFormula} (hcon : ¬ HFThm extraAxiom ∅ .fls) :
    ∃ δ : HFFormula,
      HFThm extraAxiom ∅ (δ.iff (pfForm extraAxiom (quotFm δ)).neg) ∧
      ¬ HFThm extraAxiom ∅ δ ∧
      δ.IsGround := by
  let i : HFName := HFName.ofNat 0
  let α : HFFormula := (pfForm extraAxiom (.var i)).neg
  have hsupp : α.supp ⊆ {i} := by
    simp only [α, HFFormula.supp_neg, supp_pfForm, HFTerm.supp_var]
    exact Finset.Subset.rfl
  obtain ⟨δ, hdiag, hground⟩ := diagonal_isGround extraAxiom hsupp
  have hsub : α.subst i (quotFm δ) = (pfForm extraAxiom (quotFm δ)).neg := by
    simp only [α, HFFormula.subst_neg, subst_pfForm, HFTerm.subst_var_self]
  rw [hsub] at hdiag
  refine ⟨δ, hdiag, fun hδ ↦ hcon ?_, hground⟩
  have hnpf : HFThm extraAxiom ∅ (pfForm extraAxiom (quotFm δ)).neg := (HFThm.iff_mp hdiag).mp' hδ
  have hpf : HFThm extraAxiom ∅ (pfForm extraAxiom (quotFm δ)) := hbl1 extraAxiom δ hδ
  exact HFThm.neg_elim hnpf hpf

/-- Model-universal equivalence of a Gödel fixed point: in every `IsHFModel M` validating
`extraAxiom`, any formula `δ` provably equivalent to `(pfForm extraAxiom (quotFm δ)).neg`
satisfies `δ.evalIn M e ↔ ¬ PfIn extraAxiom M ((quotFm δ).evalIn M e)`. (In a non-standard
model `M`, `δ` can fail if `M` contains a non-standard internal proof of `⌜δ⌝`; in the standard
model `HFSet`, `pfIn_hfSet_iff` gives `δ.evalIn HFSet e`.) -/
theorem evalIn_iff_not_pfIn_of_diag {extraAxiom δ : HFFormula}
    (hdiag : HFThm extraAxiom ∅ (δ.iff (pfForm extraAxiom (quotFm δ)).neg))
    (M : Type*) [HFStructure M] [IsHFModel M]
    (hexM : ∀ e' : HFName → M, extraAxiom.evalIn M e') (e : HFName → M) :
    δ.evalIn M e ↔ ¬ PfIn extraAxiom M ((quotFm δ).evalIn M e) := by
  have hs := HFThm.sound (M := M) (e := e) hexM hdiag fun _ hC ↦
    False.elim (Set.notMem_empty _ hC)
  simpa only [HFFormula.evalIn_iff, HFFormula.evalIn_neg, evalIn_pfForm] using hs

/-- Gödel's First Incompleteness Theorem (`Goedel_I` in `logic-paper.tex`, Figure 1, lines
533–556): assuming consistency `¬ HFThm extraAxiom ∅ .fls` and that `extraAxiom` holds in the
standard model `HFSet` (Paulson Footnote 2), there exists an undecidable true sentence `δ`
satisfying `∅ ⊢ δ ↔ ¬ PfP ⌜δ⌝`. -/
theorem goedel_I {extraAxiom : HFFormula}
    (hextra : ∀ e' : HFName → HFSet, extraAxiom.evalIn HFSet e')
    (hcon : ¬ HFThm extraAxiom ∅ .fls) :
    ∃ δ : HFFormula,
      HFThm extraAxiom ∅ (δ.iff (pfForm extraAxiom (quotFm δ)).neg) ∧
      ¬ HFThm extraAxiom ∅ δ ∧
      ¬ HFThm extraAxiom ∅ δ.neg ∧
      (∀ e : HFName → HFSet, δ.evalIn HFSet e) ∧
      δ.IsGround := by
  obtain ⟨δ, hdiag, hnδ, hgr⟩ := goedel_I_half hcon
  have hnnegδ : ¬ HFThm extraAxiom ∅ δ.neg := by
    intro hnδ_thm
    have hpf : HFThm extraAxiom ∅ (pfForm extraAxiom (quotFm δ)) := by
      refine HFThm.by_contra ?_
      have hmpr : HFThm extraAxiom (insert (pfForm extraAxiom (quotFm δ)).neg ∅)
          ((pfForm extraAxiom (quotFm δ)).neg.imp δ) :=
        (HFThm.iff_mpr hdiag).mono (Set.empty_subset _)
      have hδ' : HFThm extraAxiom (insert (pfForm extraAxiom (quotFm δ)).neg ∅) δ :=
        hmpr.mp' (HFThm.hyp (Set.mem_insert _ _))
      exact HFThm.neg_elim (hnδ_thm.mono (Set.empty_subset _)) hδ'
    exact hnδ (pf_quot_imp_hfthm hextra hpf)
  have hev : ∀ e : HFName → HFSet, δ.evalIn HFSet e := by
    intro e
    refine (evalIn_iff_not_pfIn_of_diag hdiag HFSet hextra e).2 fun hpf ↦ ?_
    rw [HFTerm.evalIn_eq_of_isClosed HFSet (isClosed_quotFm δ) e defaultEnv] at hpf
    obtain ⟨B, hB, hEq⟩ := pfIn_hfSet_iff.1 hpf
    obtain rfl : δ = B := (evalIn_quotFm_inj HFSet defaultEnv).1 hEq
    exact hnδ hB
  exact ⟨δ, hdiag, hnδ, hnnegδ, hev, hgr⟩

/-- Semantic consistency from model soundness: if `extraAxiom` holds in some `IsHFModel M`, then
`HFThm extraAxiom ∅` cannot derive `.fls`. -/
theorem not_hfthm_fls_of_model (M : Type*) [HFStructure M] [IsHFModel M]
    {extraAxiom : HFFormula} (hexM : ∀ e' : HFName → M, extraAxiom.evalIn M e') :
    ¬ HFThm extraAxiom ∅ .fls := by
  intro hfls
  exact (HFFormula.evalIn_fls M (fun _ ↦ HFStructure.zero)).1
    (HFThm.sound hexM hfls fun _ hC ↦ False.elim (Set.notMem_empty _ hC))

/-- Standard-model consistency: if `extraAxiom` holds in `HFSet`, then `¬ HFThm extraAxiom ∅ .fls`.
-/
theorem not_hfthm_fls_of_sound {extraAxiom : HFFormula}
    (hextra : ∀ e' : HFName → HFSet, extraAxiom.evalIn HFSet e') :
    ¬ HFThm extraAxiom ∅ .fls :=
  not_hfthm_fls_of_model HFSet hextra

/-- Unconditional form of `goedel_I` deriving consistency automatically from soundness in `HFSet`.
-/
theorem goedel_I_of_sound {extraAxiom : HFFormula}
    (hextra : ∀ e' : HFName → HFSet, extraAxiom.evalIn HFSet e') :
    ∃ δ : HFFormula,
      HFThm extraAxiom ∅ (δ.iff (pfForm extraAxiom (quotFm δ)).neg) ∧
      ¬ HFThm extraAxiom ∅ δ ∧
      ¬ HFThm extraAxiom ∅ δ.neg ∧
      (∀ e : HFName → HFSet, δ.evalIn HFSet e) ∧
      δ.IsGround :=
  goedel_I hextra (not_hfthm_fls_of_sound hextra)

/-- Pure-HF specialization of Gödel's First Incompleteness Theorem (`extraAxiom = .tru`), needing
no auxiliary hypotheses. -/
theorem goedel_I_tru :
    ∃ δ : HFFormula,
      HFThm .tru ∅ (δ.iff (pfForm .tru (quotFm δ)).neg) ∧
      ¬ HFThm .tru ∅ δ ∧
      ¬ HFThm .tru ∅ δ.neg ∧
      (∀ e : HFName → HFSet, δ.evalIn HFSet e) ∧
      δ.IsGround :=
  goedel_I_of_sound fun _ ↦ by simp

/-! ### Part 2: Section 6 `QR`-Constrained Replacement Sequence (`logic-paper.tex` lines 657–662) -/

section Sec6Helpers

private lemma isTermIn_vquotTerm {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) {V : Finset HFName} (hterm : ∀ j ∈ V, IsTermIn M (e j)) (t : HFTerm) :
    IsTermIn M ((vquotTerm V t).evalIn M e) := by
  induction t with
  | zero =>
    rw [vquotTerm_zero, HFTerm.evalIn_zero]
    exact isTermIn_zero
  | var i =>
    rw [vquotTerm_var]
    split_ifs with hi
    · rw [HFTerm.evalIn_var]
      exact hterm i hi
    · rw [HFTerm.evalIn_ofNat]
      exact (isVarCodeIn_ofNatIn_succ i.idx).isTermIn
  | eats t₁ t₂ ih₁ ih₂ =>
    rw [vquotTerm_eats, evalIn_qEats]
    exact ih₁.qEatsIn ih₂

private lemma isFormIn_vquotFm_mem {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) {V : Finset HFName} (hterm : ∀ j ∈ V, IsTermIn M (e j)) (t₁ t₂ : HFTerm) :
    IsFormIn M ((vquotFm V (.mem t₁ t₂)).evalIn M e) := by
  rw [vquotFm_mem, evalIn_qMem]
  exact IsFormIn.qMem (isTermIn_vquotTerm e hterm t₁) (isTermIn_vquotTerm e hterm t₂)

end Sec6Helpers

/-- Base HF theorem for Paulson's Section 6 example (`logic-paper.tex` line 605):
`∅ ⊢ vy ∈ vx ◁ vy`. -/
theorem sec6_base_hfthm (extraAxiom : HFFormula) (vx vy : HFName) :
    HFThm extraAxiom ∅ (.mem (.var vy) (.eats (.var vx) (.var vy))) :=
  (HFThm.iff_mpr (HFThm.mem_eats_iff_or_eq ∅ (.var vy) (.var vx) (.var vy))).mp'
    (HFThm.disj_inr (HFThm.eq_refl extraAxiom ∅ (.var vy)))

/-- Internalized provability of the Section 6 base theorem (`logic-paper.tex` line 658):
`∅ ⊢ PfP ⌜vy ∈ vx ◁ vy⌝`. -/
theorem sec6_pf_quot_hfthm (extraAxiom : HFFormula) (vx vy : HFName) :
    HFThm extraAxiom ∅
      (pfForm extraAxiom (quotFm (.mem (.var vy) (.eats (.var vx) (.var vy))))) :=
  hbl1 extraAxiom _ (sec6_base_hfthm extraAxiom vx vy)

private lemma sec6_pf_step1_in (extraAxiom : HFFormula) {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) {vx vy vx' : HFName} (hxy : vx ≠ vy) (hx'x : vx' ≠ vx) (hx'y : vx' ≠ vy)
    (hqr : QRIn M (e vx) (e vx')) :
    PfIn extraAxiom M
      ((vquotFm {vx'} (.mem (.var vy) (.eats (.var vx') (.var vy)))).evalIn M e) := by
  let base₀ : HFFormula := .mem (.var vy) (.eats (.var vx) (.var vy))
  let base₁ : HFFormula := .mem (.var vy) (.eats (.var vx') (.var vy))
  have hbase_subst : base₀.subst vx (.var vx') = base₁ := by
    simp only [base₀, base₁, HFFormula.subst_mem, HFTerm.subst_eats, HFTerm.subst_var_self,
      HFTerm.subst_var_of_ne hxy.symm]
  have ht₁ : IsTermIn M (e vx') := hqr.isConstTermIn.isTermIn
  have ha₀ : IsFormIn M ((quotFm base₀).evalIn M e) := isFormIn_quotFm e base₀
  have ha₁ : IsFormIn M ((vquotFm {vx'} base₁).evalIn M e) :=
    isFormIn_vquotFm_mem e (fun j hj ↦ (Finset.mem_singleton.1 hj) ▸ ht₁) _ _
  have hsub : SubstFormIn M ((quotTerm (.var vx)).evalIn M e) (e vx')
      ((quotFm base₀).evalIn M e) ((vquotFm {vx'} base₁).evalIn M e) := by
    have hx'b : vx' ∉ base₀.supp := by simp [base₀, hx'x, hx'y]
    have h := substFormIn_vquotFm_var e (Finset.notMem_empty vx) base₀ hx'b
      (fun _ hj ↦ False.elim (Finset.notMem_empty _ hj))
    have hset : insert vx' (∅ : Finset HFName) = {vx'} := by ext; simp
    rwa [← quotFm_def, hset, hbase_subst] at h
  exact PfIn.subst ha₀ ha₁ (isVarCodeIn_evalIn_quotTerm_var e vx) ht₁ hsub
    (PfIn.of_hfthm e (sec6_base_hfthm extraAxiom vx vy))

/-- First `QR`-constrained replacement step (`logic-paper.tex` line 659): replacing `vx` by a
fresh variable `vx'` constrained by `qrForm (.var vx) (.var vx')` yields
`{qrForm (.var vx) (.var vx')} ⊢ PfP ⌊vy ∈ vx' ◁ vy⌋_{vx'}`. -/
theorem sec6_pf_step1_hfthm (extraAxiom : HFFormula) {vx vy vx' : HFName}
    (hxy : vx ≠ vy) (hx'x : vx' ≠ vx) (hx'y : vx' ≠ vy) :
    HFThm extraAxiom {qrForm (.var vx) (.var vx')}
      (pfForm extraAxiom (vquotFm {vx'} (.mem (.var vy) (.eats (.var vx') (.var vy))))) := by
  have himp : HFThm .tru ∅
      ((qrForm (.var vx) (.var vx')).imp
        (pfForm extraAxiom (vquotFm {vx'} (.mem (.var vy) (.eats (.var vx') (.var vy)))))) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, evalIn_qrForm, HFTerm.evalIn_var, evalIn_pfForm]
    exact fun hqr ↦ sec6_pf_step1_in extraAxiom e hxy hx'x hx'y hqr
  exact (HFThm.undeduction (HFThm.of_tru (extraAxiom := extraAxiom) himp)).mono
    fun _ hx ↦ by simpa using hx

/-- Second `QR`-constrained replacement step (`logic-paper.tex` line 660): subsequently replacing
`vy` by `vy'` constrained by `qrForm (.var vy) (.var vy')` leaves `vx'` unchanged (since `vx'`
denotes a constant term code) and yields
`{qrForm (.var vx) (.var vx'), qrForm (.var vy) (.var vy')} ⊢`
`PfP ⌊vy' ∈ vx' ◁ vy'⌋_{vx', vy'}`. -/
theorem sec6_pf_step2_hfthm (extraAxiom : HFFormula) {vx vy vx' vy' : HFName}
    (hxy : vx ≠ vy) (hx'x : vx' ≠ vx) (hx'y : vx' ≠ vy)
    (hy'x' : vy' ≠ vx') (hy'y : vy' ≠ vy) :
    HFThm extraAxiom {qrForm (.var vx) (.var vx'), qrForm (.var vy) (.var vy')}
      (pfForm extraAxiom (vquotFm {vx', vy'} (.mem (.var vy') (.eats (.var vx') (.var vy'))))) := by
  let base₁ : HFFormula := .mem (.var vy) (.eats (.var vx') (.var vy))
  let base₂ : HFFormula := .mem (.var vy') (.eats (.var vx') (.var vy'))
  have hbase_subst₂ : base₁.subst vy (.var vy') = base₂ := by
    simp only [base₁, base₂, HFFormula.subst_mem, HFTerm.subst_eats, HFTerm.subst_var_self,
      HFTerm.subst_var_of_ne hx'y]
  have himp : HFThm .tru ∅
      ((qrForm (.var vy) (.var vy')).imp
        ((qrForm (.var vx) (.var vx')).imp
          (pfForm extraAxiom (vquotFm {vx', vy'} base₂)))) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, evalIn_qrForm, HFTerm.evalIn_var, evalIn_pfForm]
    intro hqr₂ hqr₁
    have hc₁ : IsConstTermIn M (e vx') := hqr₁.isConstTermIn
    have ht₁ : IsTermIn M (e vx') := hc₁.isTermIn
    have ht₂ : IsTermIn M (e vy') := hqr₂.isConstTermIn.isTermIn
    have ha₁ : IsFormIn M ((vquotFm {vx'} base₁).evalIn M e) :=
      isFormIn_vquotFm_mem e (fun j hj ↦ (Finset.mem_singleton.1 hj) ▸ ht₁) _ _
    have ha₂ : IsFormIn M ((vquotFm {vx', vy'} base₂).evalIn M e) :=
      isFormIn_vquotFm_mem e (fun j hj ↦ by
        rcases Finset.mem_insert.1 hj with rfl | hj'
        · exact ht₁
        · exact (Finset.mem_singleton.1 hj') ▸ ht₂) _ _
    have hpf₁ : PfIn extraAxiom M ((vquotFm {vx'} base₁).evalIn M e) :=
      sec6_pf_step1_in extraAxiom e hxy hx'x hx'y hqr₁
    have hsub₂ : SubstFormIn M ((quotTerm (.var vy)).evalIn M e) (e vy')
        ((vquotFm {vx'} base₁).evalIn M e) ((vquotFm {vx', vy'} base₂).evalIn M e) := by
      have hvy_not : vy ∉ ({vx'} : Finset HFName) := by simp [hx'y.symm]
      have hy'b : vy' ∉ base₁.supp := by simp [base₁, hy'x', hy'y]
      have hconst₁ : ∀ j ∈ ({vx'} : Finset HFName), IsConstTermIn M (e j) := fun j hj ↦
        (Finset.mem_singleton.1 hj) ▸ hc₁
      have h := substFormIn_vquotFm_var e hvy_not base₁ hy'b hconst₁
      have hset : insert vy' ({vx'} : Finset HFName) = {vx', vy'} := by ext; simp [or_comm]
      rwa [hset, hbase_subst₂] at h
    exact PfIn.subst ha₁ ha₂ (isVarCodeIn_evalIn_quotTerm_var e vy) ht₂ hsub₂ hpf₁
  exact (HFThm.undeduction (HFThm.undeduction (HFThm.of_tru (extraAxiom := extraAxiom) himp))).mono
    fun _ hx ↦ by simpa using hx

end Papers.arxiv_2104_14260
