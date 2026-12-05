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

public import Papers.arxiv_2104_14260.SubstFormCoding
public import Papers.arxiv_2104_14260.QuotationRel

/-!
# Diagonalization Pseudo-Function (`KRPIn`, `krpForm`) and Diagonal Lemma

Formalizes Paulson's Section 5 diagonalization pseudo-function `KRP` (`KRPIn`, `krpForm`), its
$\Sigma$-status (`isSigma_krpForm`), single-valuedness (`KRPIn.unique`, `krp_unique`,
`krp_unique_imp`), provability on quoted formulas (`krpIn_quotFm`, `prove_KRP`), and Gödel's
diagonalization fixed-point lemma (`diagonal`, `diagonal_isGround`), all under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2104_14260.KRPIn`, `Papers.arxiv_2104_14260.krpForm`,
  `Papers.arxiv_2104_14260.isSigma_krpForm`:
  semantic and first-order $\Sigma$-representation of the diagonalization relation
  $\exists qx,\, H(x, qx) \land \mathrm{SubstForm}(v, qx, x, y)$.
* `Papers.arxiv_2104_14260.KRPIn.unique`, `Papers.arxiv_2104_14260.krp_unique`,
  `Papers.arxiv_2104_14260.krp_unique_imp`:
  single-valuedness of `KRPIn` and `krpForm` in every `IsHFModel` and in `HFThm`.
* `Papers.arxiv_2104_14260.krpIn_quotFm`, `Papers.arxiv_2104_14260.prove_KRP`:
  semantic evaluation and Hilbert-calculus provability of `KRP` on quoted formulas.
* `Papers.arxiv_2104_14260.diagonal`, `Papers.arxiv_2104_14260.diagonal_isGround`:
  Gödel's diagonalization fixed-point lemma `∅ ⊢ δ ↔ α(i ::= ⌜δ⌝)` with exact support
  `δ.supp = α.supp \ {i}` and sentence specialization.

## Source correspondence

* `logic-paper.tex`:
  - Section 5 (``, lines 475–512): `KRPIn`, `krpForm`, `prove_KRP`, `krp_unique`
    (`KRP_unique`), and `diagonal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Internal Fresh-Binder and Substitution Helpers -/

section InternalHelpers

private lemma ex_congr_fresh {x y : HFName} {A B : HFFormula} (z : HFName)
    (hzA : z ∉ A.supp) (hzB : z ∉ B.supp) (h : A.subst x (.var z) = B.subst y (.var z)) :
    HFFormula.ex x A = HFFormula.ex y B := by
  rw [HFFormula.ex_eq_ex_of_notMem hzA, h, ← HFFormula.ex_eq_ex_of_notMem hzB]

private lemma term_subst_subst_var_of_notMem_supp {u : HFTerm} {vy : HFName} (hvy : vy ∉ u.supp)
    (i : HFName) (t : HFTerm) :
    (u.subst i (.var vy)).subst vy t = u.subst i t := by
  induction u with
  | zero => simp
  | var k =>
    have hne : k ≠ vy := fun h ↦ hvy (by simp [h])
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki, hne]
  | eats u₁ u₂ ih₁ ih₂ =>
    simp only [HFTerm.supp_eats, Finset.mem_union, not_or] at hvy
    simp [ih₁ hvy.1, ih₂ hvy.2]

private lemma subst_subst_var_of_notMem_supp {A : HFFormula} {vy : HFName} (hvy : vy ∉ A.supp)
    (i : HFName) (t : HFTerm) :
    (A.subst i (.var vy)).subst vy t = A.subst i t := by
  induction A using HFFormula.induction_on_fresh (avoid := {i, vy} ∪ t.supp) with
  | hmem t₁ t₂ =>
    simp only [HFFormula.supp_mem, Finset.mem_union, not_or] at hvy
    simp [term_subst_subst_var_of_notMem_supp hvy.1, term_subst_subst_var_of_notMem_supp hvy.2]
  | heq t₁ t₂ =>
    simp only [HFFormula.supp_eq, Finset.mem_union, not_or] at hvy
    simp [term_subst_subst_var_of_notMem_supp hvy.1, term_subst_subst_var_of_notMem_supp hvy.2]
  | hdisj A B ihA ihB =>
    simp only [HFFormula.supp_disj, Finset.mem_union, not_or] at hvy
    simp [ihA hvy.1, ihB hvy.2]
  | hneg A ihA =>
    simp only [HFFormula.supp_neg] at hvy
    simp [ihA hvy]
  | hex k A hk ihA =>
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have hvyA : vy ∉ A.supp := fun h ↦ by
      rw [HFFormula.supp_ex] at hvy
      exact hvy (Finset.mem_sdiff.2 ⟨h, Finset.mem_singleton.not.2 (Ne.symm hk.1.2)⟩)
    rw [HFFormula.subst_ex_of_fresh (Ne.symm hk.1.1) (by simp [hk.1.2]),
      HFFormula.subst_ex_of_fresh (Ne.symm hk.1.2) hk.2, ihA hvyA,
      ← HFFormula.subst_ex_of_fresh (Ne.symm hk.1.1) hk.2]

end InternalHelpers

/-! ### Part 1: Diagonalization Pseudo-Function (`KRPIn`, `krpForm`) -/

/-- Semantic diagonalization pseudo-function relation `KRPIn M v x y` (`KRP` in Paulson,
`logic-paper.tex` lines 478–493): `y` is obtained from formula code `x` by substituting the
quotation `qx` of `x` for variable code `v`. -/
def KRPIn (M : Type*) [HFStructure M] (v x y : M) : Prop :=
  ∃ qx : M, HQIn M x qx ∧ SubstFormIn M v qx x y

/-- Equational characterization of `KRPIn`. -/
theorem krpIn_def (M : Type*) [HFStructure M] (v x y : M) :
    KRPIn M v x y ↔ ∃ qx : M, HQIn M x qx ∧ SubstFormIn M v qx x y := Iff.rfl

/-- First-order $\Sigma$-formula expressing `KRPIn` on `(tv, tx, ty)`. -/
def krpForm (tv tx ty : HFTerm) : HFFormula :=
  let vqx := HFName.fresh (tv.supp ∪ tx.supp ∪ ty.supp)
  .ex vqx (.conj (hqForm tx (.var vqx)) (substFormForm tv (.var vqx) tx ty))

/-- Equational definition of `krpForm`. -/
theorem krpForm_def (tv tx ty : HFTerm) :
    krpForm tv tx ty =
      let vqx := HFName.fresh (tv.supp ∪ tx.supp ∪ ty.supp)
      .ex vqx (.conj (hqForm tx (.var vqx)) (substFormForm tv (.var vqx) tx ty)) := by rfl

private lemma krpForm_eq_ex_of_fresh {tv tx ty : HFTerm} {vqx : HFName}
    (hv : vqx ∉ tv.supp) (hx : vqx ∉ tx.supp) (hy : vqx ∉ ty.supp) :
    krpForm tv tx ty =
      .ex vqx (.conj (hqForm tx (.var vqx)) (substFormForm tv (.var vqx) tx ty)) := by
  rw [krpForm_def]
  dsimp only
  set v₀ := HFName.fresh (tv.supp ∪ tx.supp ∪ ty.supp)
  have hv₀ : v₀ ∉ tv.supp ∪ tx.supp ∪ ty.supp := HFName.fresh_notMem _
  simp only [Finset.mem_union, not_or] at hv₀
  let z := HFName.fresh (tv.supp ∪ tx.supp ∪ ty.supp ∪ {v₀, vqx})
  have hz : z ∉ tv.supp ∪ tx.supp ∪ ty.supp ∪ {v₀, vqx} := HFName.fresh_notMem _
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  refine ex_congr_fresh z ?_ ?_ ?_
  · simp [supp_hqForm, supp_substFormForm, hz.1.1.1, hz.1.1.2, hz.1.2, hz.2.1]
  · simp [supp_hqForm, supp_substFormForm, hz.1.1.1, hz.1.1.2, hz.1.2, hz.2.2]
  · simp [subst_hqForm, subst_substFormForm,
      HFTerm.subst_eq_self_of_notMem_supp hv₀.1.1, HFTerm.subst_eq_self_of_notMem_supp hv₀.1.2,
      HFTerm.subst_eq_self_of_notMem_supp hv₀.2, HFTerm.subst_eq_self_of_notMem_supp hv,
      HFTerm.subst_eq_self_of_notMem_supp hx, HFTerm.subst_eq_self_of_notMem_supp hy]

@[simp, grind =] theorem supp_krpForm (tv tx ty : HFTerm) :
    (krpForm tv tx ty).supp = tv.supp ∪ tx.supp ∪ ty.supp := by
  let vqx := HFName.fresh (tv.supp ∪ tx.supp ∪ ty.supp)
  have hvqx : vqx ∉ tv.supp ∪ tx.supp ∪ ty.supp := HFName.fresh_notMem _
  simp only [Finset.mem_union, not_or] at hvqx
  rw [krpForm_def]
  ext a
  simp only [HFFormula.supp_ex, HFFormula.supp_conj, supp_hqForm, supp_substFormForm,
    HFTerm.supp_var, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  have h1 : a ∈ tv.supp → a ≠ vqx := fun h heq ↦ hvqx.1.1 (heq ▸ h)
  have h2 : a ∈ tx.supp → a ≠ vqx := fun h heq ↦ hvqx.1.2 (heq ▸ h)
  have h3 : a ∈ ty.supp → a ≠ vqx := fun h heq ↦ hvqx.2 (heq ▸ h)
  tauto

@[simp, grind =] theorem subst_krpForm (tv tx ty : HFTerm) (i : HFName) (x : HFTerm) :
    (krpForm tv tx ty).subst i x = krpForm (tv.subst i x) (tx.subst i x) (ty.subst i x) := by
  let av := tv.supp ∪ tx.supp ∪ ty.supp ∪
    (tv.subst i x).supp ∪ (tx.subst i x).supp ∪ (ty.subst i x).supp ∪ {i} ∪ x.supp
  let z := HFName.fresh av
  have hz : z ∉ av := HFName.fresh_notMem av
  simp only [av, Finset.mem_union, Finset.mem_singleton, not_or] at hz
  rw [krpForm_eq_ex_of_fresh hz.1.1.1.1.1.1.1 hz.1.1.1.1.1.1.2 hz.1.1.1.1.1.2,
    krpForm_eq_ex_of_fresh hz.1.1.1.1.2 hz.1.1.1.2 hz.1.1.2,
    HFFormula.subst_ex_of_fresh (Ne.symm hz.1.2) hz.2,
    HFFormula.subst_conj, subst_hqForm, subst_substFormForm, HFTerm.subst_var_of_ne hz.1.2]

@[simp, grind =] theorem evalIn_krpForm {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) (tv tx ty : HFTerm) :
    (krpForm tv tx ty).evalIn M e ↔
      KRPIn M (tv.evalIn M e) (tx.evalIn M e) (ty.evalIn M e) := by
  let vqx := HFName.fresh (tv.supp ∪ tx.supp ∪ ty.supp)
  have hvqx : vqx ∉ tv.supp ∪ tx.supp ∪ ty.supp := HFName.fresh_notMem _
  simp only [Finset.mem_union, not_or] at hvqx
  rw [krpForm_def, HFFormula.evalIn_ex, krpIn_def]
  refine exists_congr fun qx ↦ ?_
  simp only [HFFormula.evalIn_conj, evalIn_hqForm, evalIn_substFormForm, HFTerm.evalIn_var,
    Function.update_self]
  rw [HFTerm.evalIn_congr M fun k hk ↦ Function.update_of_ne (fun h : k = vqx ↦ hvqx.1.1 (h ▸ hk))
      qx e,
    HFTerm.evalIn_congr M fun k hk ↦ Function.update_of_ne (fun h : k = vqx ↦ hvqx.1.2 (h ▸ hk))
      qx e,
    HFTerm.evalIn_congr M fun k hk ↦ Function.update_of_ne (fun h : k = vqx ↦ hvqx.2 (h ▸ hk))
      qx e]

/-- `krpForm tv tx ty` is a $\Sigma$-formula. -/
theorem isSigma_krpForm (extraAxiom : HFFormula) (tv tx ty : HFTerm) :
    IsSigma extraAxiom (krpForm tv tx ty) := by
  rw [krpForm_def]
  exact IsSigma.ex _
    ((isSigma_hqForm extraAxiom _ _).conj (isSigma_substFormForm extraAxiom _ _ _ _))

/-! ### Part 2: Single-Valuedness (`KRPIn.unique`, `krp_unique`, `krp_unique_imp`) -/

/-- Single-valuedness (functionality) of `KRPIn` in any `IsHFModel M`. -/
theorem KRPIn.unique {M : Type*} [HFStructure M] [IsHFModel M] {v x y₁ y₂ : M}
    (h₁ : KRPIn M v x y₁) (h₂ : KRPIn M v x y₂) : y₁ = y₂ := by
  obtain ⟨qx₁, hq₁, hs₁⟩ := h₁
  obtain ⟨qx₂, hq₂, hs₂⟩ := h₂
  obtain rfl : qx₁ = qx₂ := hq₁.unique hq₂
  exact hs₁.unique hs₂

/-- Implicational single-valuedness of `krpForm` in `HFThm extraAxiom ∅`. -/
theorem krp_unique_imp (extraAxiom : HFFormula) (tv tx ty₁ ty₂ : HFTerm) :
    HFThm extraAxiom ∅ ((krpForm tv tx ty₁).imp ((krpForm tv tx ty₂).imp (.eq ty₂ ty₁))) := by
  refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
  simp only [HFFormula.evalIn_imp, evalIn_krpForm, HFFormula.evalIn_eq]
  exact fun h₁ h₂ ↦ h₂.unique h₁

/-- Single-valuedness of `krpForm` in `HFThm` (`KRP_unique` in `logic-paper.tex` line 493). -/
theorem krp_unique (extraAxiom : HFFormula) (tv tx ty₁ ty₂ : HFTerm) :
    HFThm extraAxiom {krpForm tv tx ty₁, krpForm tv tx ty₂} (.eq ty₂ ty₁) :=
  (HFThm.undeduction (HFThm.undeduction (krp_unique_imp extraAxiom tv tx ty₁ ty₂))).mono
    fun _ hx ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; tauto

/-! ### Part 3: Evaluation and Provability of `KRP` (`krpIn_quotFm`, `prove_KRP`) -/

/-- Semantic agreement of `KRPIn` with substitution of a quoted formula for itself. -/
theorem krpIn_quotFm {M : Type*} [HFStructure M] [IsHFModel M]
    (e : HFName → M) (i : HFName) (A : HFFormula) :
    KRPIn M ((quotTerm (.var i)).evalIn M e) ((quotFm A).evalIn M e)
      ((quotFm (A.subst i (quotFm A))).evalIn M e) :=
  ⟨(quotTerm (quotFm A)).evalIn M e, hqIn_quotFm e A, substFormIn_quotFm e A i (quotFm A)⟩

/-- Provability of `krpForm` on quoted formulas (`prove_KRP` in `logic-paper.tex` line 485). -/
theorem prove_KRP (extraAxiom : HFFormula) (i : HFName) (A : HFFormula) :
    HFThm extraAxiom ∅
      (krpForm (quotTerm (.var i)) (quotFm A) (quotFm (A.subst i (quotFm A)))) := by
  refine sigmaFm_imp_hfthm_of_tru (isSigma_krpForm .tru _ _ _) ?_ ?_
  · rw [HFFormula.isGround_iff, supp_krpForm, supp_quotTerm, supp_quotFm, supp_quotFm]
    simp
  · rw [evalIn_krpForm]
    exact krpIn_quotFm defaultEnv i A

/-! ### Part 4: Gödel's Diagonalization Lemma (`diagonal`, `diagonal_isGround`) -/

/-- Gödel's diagonalization lemma (`diagonal` in `logic-paper.tex` lines 504–506): for any
formula `α` and variable `i`, there exists a formula `δ` such that `∅ ⊢ δ ↔ α(i ::= ⌜δ⌝)`
and `δ.supp = α.supp \ {i}`. -/
theorem diagonal (extraAxiom : HFFormula) (α : HFFormula) (i : HFName) :
    ∃ δ : HFFormula, HFThm extraAxiom ∅ (δ.iff (α.subst i (quotFm δ))) ∧
      δ.supp = α.supp \ {i} := by
  let vy := HFName.fresh (α.supp ∪ {i})
  have hvy_raw : vy ∉ α.supp ∪ {i} := HFName.fresh_notMem _
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hvy_raw
  have hvy_supp : vy ∉ α.supp := hvy_raw.1
  have hvy_ne : vy ≠ i := hvy_raw.2
  let B : HFFormula :=
    .ex vy (.conj (krpForm (quotTerm (.var i)) (.var i) (.var vy)) (α.subst i (.var vy)))
  let δ : HFFormula := B.subst i (quotFm B)
  let body : HFFormula :=
    .conj (krpForm (quotTerm (.var i)) (quotFm B) (.var vy)) (α.subst i (.var vy))
  have hi_not_subst : i ∉ (α.subst i (.var vy)).supp := by
    intro hm
    have hsub := HFFormula.supp_subst_subset α i (.var vy) hm
    simp only [HFTerm.supp_var, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hsub
    exact hsub.elim (fun h ↦ h.2 trivial) hvy_ne.symm
  have hδ_eq : δ = .ex vy body := by
    dsimp only [δ, B, body]
    rw [HFFormula.subst_ex_of_fresh hvy_ne.symm (by simp), HFFormula.subst_conj, subst_krpForm,
      HFTerm.subst_eq_self_of_notMem_supp (by simp), HFTerm.subst_var_self,
      HFTerm.subst_var_of_ne hvy_ne, HFFormula.subst_eq_self_of_notMem_supp hi_not_subst]
  have hδ_supp : δ.supp = α.supp \ {i} := by
    rw [hδ_eq]
    dsimp only [body]
    rw [HFFormula.supp_ex, HFFormula.supp_conj, supp_krpForm, supp_quotTerm, supp_quotFm,
      HFTerm.supp_var, HFFormula.supp_subst]
    by_cases hi : i ∈ α.supp
    · simp only [hi, ↓reduceIte, HFTerm.supp_var]
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.empty_union]
      constructor
      · rintro ⟨rfl | (⟨ha, hai⟩ | rfl), havy⟩
        · exact absurd rfl havy
        · exact ⟨ha, hai⟩
        · exact absurd rfl havy
      · rintro ⟨ha, hai⟩
        exact ⟨Or.inr (Or.inl ⟨ha, hai⟩), fun h ↦ hvy_supp (h ▸ ha)⟩
    · simp only [hi, ↓reduceIte]
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, Finset.empty_union]
      constructor
      · rintro ⟨rfl | ha, havy⟩
        · exact absurd rfl havy
        · exact ⟨ha, fun hai ↦ hi (hai ▸ ha)⟩
      · rintro ⟨ha, _⟩
        exact ⟨Or.inr ha, fun h ↦ hvy_supp (h ▸ ha)⟩
  have hkrp : HFThm extraAxiom ∅ (krpForm (quotTerm (.var i)) (quotFm B) (quotFm δ)) :=
    prove_KRP extraAxiom i B
  have hbody_subst :
      body.subst vy (quotFm δ) =
        .conj (krpForm (quotTerm (.var i)) (quotFm B) (quotFm δ)) (α.subst i (quotFm δ)) := by
    dsimp only [body]
    rw [HFFormula.subst_conj, subst_krpForm, HFTerm.subst_eq_self_of_notMem_supp (by simp),
      HFTerm.subst_eq_self_of_notMem_supp (by simp), HFTerm.subst_var_self,
      subst_subst_var_of_notMem_supp hvy_supp i (quotFm δ)]
  have hmpr : HFThm extraAxiom ∅ ((α.subst i (quotFm δ)).imp δ) := by
    refine HFThm.deduction ?_
    have h1 : HFThm extraAxiom (insert (α.subst i (quotFm δ)) ∅)
        (krpForm (quotTerm (.var i)) (quotFm B) (quotFm δ)) :=
      hkrp.mono (Set.empty_subset _)
    have h2 : HFThm extraAxiom (insert (α.subst i (quotFm δ)) ∅) (α.subst i (quotFm δ)) :=
      HFThm.hyp (Set.mem_insert _ _)
    have hconj : HFThm extraAxiom (insert (α.subst i (quotFm δ)) ∅) (body.subst vy (quotFm δ)) :=
      hbody_subst ▸ HFThm.conj_intro h1 h2
    have hspec : HFThm extraAxiom (insert (α.subst i (quotFm δ)) ∅)
        ((body.subst vy (quotFm δ)).imp (.ex vy body)) :=
      HFThm.spec _ (mem_specialAxioms_iff.2 ⟨body, vy, quotFm δ, rfl⟩)
    exact hδ_eq ▸ hspec.mp' hconj
  have himp_sem : HFThm extraAxiom ∅
      (body.imp ((krpForm (quotTerm (.var i)) (quotFm B) (quotFm δ)).imp
        (α.subst i (quotFm δ)))) := by
    refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
    simp only [body, HFFormula.evalIn_imp, HFFormula.evalIn_conj, evalIn_krpForm,
      HFTerm.evalIn_var, HFFormula.evalIn_subst]
    rintro ⟨hkrp₁, hα⟩ hkrp₂
    rw [hkrp₁.unique hkrp₂] at hα
    exact hα
  have hmp_ex : HFThm extraAxiom ∅ ((HFFormula.ex vy body).imp (α.subst i (quotFm δ))) := by
    refine HFThm.exists_intro vy ?_ ?_ (fun _ hC ↦ False.elim (Set.notMem_empty _ hC))
    · exact ((HFThm.imp_swap_rule extraAxiom ∅ _ _ _).mp' himp_sem).mp' hkrp
    · intro hm
      have hsub := HFFormula.supp_subst_subset α i (quotFm δ) hm
      simp only [supp_quotFm, Finset.union_empty, Finset.mem_sdiff, Finset.mem_singleton] at hsub
      exact hvy_supp hsub.1
  have hmp : HFThm extraAxiom ∅ (δ.imp (α.subst i (quotFm δ))) := hδ_eq ▸ hmp_ex
  exact ⟨δ, HFThm.iff_intro hmp hmpr, hδ_supp⟩

/-- Sentence specialization of `diagonal`: when `α.supp ⊆ {i}`, the fixed point `δ` is a
sentence (`δ.IsGround`). -/
theorem diagonal_isGround (extraAxiom : HFFormula) {α : HFFormula} {i : HFName}
    (hsupp : α.supp ⊆ {i}) :
    ∃ δ : HFFormula, HFThm extraAxiom ∅ (δ.iff (α.subst i (quotFm δ))) ∧ δ.IsGround := by
  obtain ⟨δ, hiff, hδ_supp⟩ := diagonal extraAxiom α i
  refine ⟨δ, hiff, (HFFormula.isGround_iff δ).2 ?_⟩
  rw [hδ_supp]
  exact Finset.sdiff_eq_empty_iff_subset.2 hsupp

end Papers.arxiv_2104_14260
