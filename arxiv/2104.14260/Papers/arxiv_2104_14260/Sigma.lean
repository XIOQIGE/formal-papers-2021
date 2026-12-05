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
# Strict Σ-Formulas, General Σ/Δ-Formulas, and Positive Closure Properties

Formalization of strict $\Sigma$-formulas (`IsStrictSigma`, corresponding to `ss_fm`), general
$\Sigma$-formulas (`IsSigma`, corresponding to `Sigma_fm`), Boolos's $\Delta$-formulas (`IsDelta`),
positive $\Sigma$-closure under connectives, bounded quantifiers, and arbitrary term substitution,
together with `eqForm` (`IsSigma` equality via mutual subset inclusion). Completeness for $\Sigma$-
sentences (`sigmaFm_imp_hfthm`) and positive `neqForm`/`nonMemForm` are formalized in
`SigmaCompleteness`.

## Main declarations

* `Papers.arxiv_2104_14260.IsStrictSigma`: inductive class of strict $\Sigma$-formulas (`ss_fm`),
  closed under injective renaming (`IsStrictSigma.rename`) and fresh variable substitution
  (`IsStrictSigma.subst_var_of_notMem`).
* `Papers.arxiv_2104_14260.IsSigma`, `Papers.arxiv_2104_14260.IsDelta`: formulas provably
  equivalent in `HFThm` (with `B.supp ⊆ A.supp`) to strict $\Sigma$-formulas and their negations.
* `Papers.arxiv_2104_14260.IsSigma.disj`, `Papers.arxiv_2104_14260.IsSigma.conj`,
  `Papers.arxiv_2104_14260.IsSigma.ex`, `Papers.arxiv_2104_14260.IsSigma.ex2`,
  `Papers.arxiv_2104_14260.IsSigma.all2`, `Papers.arxiv_2104_14260.IsSigma.subst`:
  closure of `IsSigma` under logical connectives, quantifiers, and arbitrary substitution.
* `Papers.arxiv_2104_14260.eqForm`, `Papers.arxiv_2104_14260.isSigma_eq`,
  `Papers.arxiv_2104_14260.isSigma_mem`, `Papers.arxiv_2104_14260.isSigma_subset`,
  `Papers.arxiv_2104_14260.isSigma_eqForm`: $\Sigma$-status of atomic formulas, `subset`, and
  positive equality `eqForm`.

## Source correspondence

* `logic-paper.tex`:
  - Section 1 (line 120): `IsDelta`.
  - Section 3 (``, lines 375--402): `IsStrictSigma` (`ss_fm`), `IsSigma`
    (`Sigma_fm`), and positive closure lemmas.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_14260

/-! ### Part 1: Strict Σ-Formulas (`IsStrictSigma`) -/

/-- Strict $\Sigma$-formulas (`ss_fm` in `logic-paper.tex` lines 380--388): atomic membership
between variables, closed under disjunction, conjunction, existential quantification, and bounded
universal quantification `∀ i ∈ Var j, A` where `j ≠ i` and `j ∉ A.supp`. -/
inductive IsStrictSigma : HFFormula → Prop where
  /-- Atomic membership between variable terms (`MemI`). -/
  | mem (i j : HFName) : IsStrictSigma (.mem (.var i) (.var j))
  /-- Disjunction of strict $\Sigma$-formulas (`DisjI`). -/
  | disj {A B : HFFormula} : IsStrictSigma A → IsStrictSigma B → IsStrictSigma (A.disj B)
  /-- Conjunction of strict $\Sigma$-formulas (`ConjI`). -/
  | conj {A B : HFFormula} : IsStrictSigma A → IsStrictSigma B → IsStrictSigma (A.conj B)
  /-- Existential quantification of a strict $\Sigma$-formula (`ExI`). -/
  | ex (i : HFName) {A : HFFormula} : IsStrictSigma A → IsStrictSigma (.ex i A)
  /-- Bounded universal quantification (`All2I`) with `j ≠ i` and `j ∉ A.supp`. -/
  | all2 {i j : HFName} {A : HFFormula} :
      IsStrictSigma A → j ≠ i → j ∉ A.supp → IsStrictSigma (.all2 i (.var j) A)

@[simp] theorem renameTerm_var (ρ : HFName → HFName) (i : HFName) :
    renameTerm ρ (.var i) = .var (ρ i) := by
  have hcongr :
      renameFormula ρ (.mem (.var i) (.var i)) =
        renameFormula (Function.update id i (ρ i)) (.mem (.var i) (.var i)) :=
    renameFormula_congr fun k hk ↦ by
      have hki : k = i := by simpa using hk
      subst hki; simp
  rw [renameFormula_mem, ← subst_var_eq_renameFormula, HFFormula.subst_mem,
    HFTerm.subst_var_self, HFFormula.mem_inj] at hcongr
  exact hcongr.1

theorem renameFormula_all2 (ρ : HFName → HFName) (hρ : Function.Injective ρ)
    (i : HFName) (t : HFTerm) (A : HFFormula) :
    renameFormula ρ (.all2 i t A) = .all2 (ρ i) (renameTerm ρ t) (renameFormula ρ A) := by
  simp [HFFormula.all2_def, renameFormula_all ρ hρ]

theorem renameFormula_ex2 (ρ : HFName → HFName) (hρ : Function.Injective ρ)
    (i : HFName) (t : HFTerm) (A : HFFormula) :
    renameFormula ρ (.ex2 i t A) = .ex2 (ρ i) (renameTerm ρ t) (renameFormula ρ A) := by
  simp [HFFormula.ex2_def, renameFormula_ex ρ hρ]

/-- Strict $\Sigma$-formulas are preserved under any injective variable renaming. -/
theorem IsStrictSigma.rename (ρ : HFName → HFName) (hρ : Function.Injective ρ)
    {A : HFFormula} (hA : IsStrictSigma A) : IsStrictSigma (renameFormula ρ A) := by
  induction hA with
  | mem i j => rw [renameFormula_mem, renameTerm_var, renameTerm_var]; exact .mem (ρ i) (ρ j)
  | disj _ _ ih₁ ih₂ => rw [renameFormula_disj]; exact .disj ih₁ ih₂
  | conj _ _ ih₁ ih₂ => rw [renameFormula_conj]; exact .conj ih₁ ih₂
  | ex i _ ih => rw [renameFormula_ex ρ hρ]; exact .ex (ρ i) ih
  | @all2 i j A _ hji hjA ih =>
    rw [renameFormula_all2 ρ hρ, renameTerm_var]
    refine .all2 ih (fun h ↦ hji (hρ h)) fun h ↦ ?_
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.1 (renameFormula_supp_subset ρ A h)
    exact hjA (hρ heq ▸ hu)

/-- Substituting a fresh variable `z ∉ A.supp` preserves `IsStrictSigma`. -/
theorem IsStrictSigma.subst_var_of_notMem {A : HFFormula} (hA : IsStrictSigma A)
    (i : HFName) {z : HFName} (hz : z ∉ A.supp) : IsStrictSigma (A.subst i (.var z)) := by
  rw [subst_var_eq_renameFormula]
  have hcongr : renameFormula (Function.update id i z) A = renameFormula (Equiv.swap i z) A := by
    refine renameFormula_congr fun k hk ↦ ?_
    by_cases hki : k = i
    · subst hki; simp
    · have hkz : k ≠ z := fun h ↦ hz (h ▸ hk)
      simp [Function.update_of_ne hki, Equiv.swap_apply_of_ne_of_ne hki hkz]
  rw [hcongr]
  exact hA.rename (Equiv.swap i z) (Equiv.swap i z).injective

/-! ### Part 2: General Σ- and Δ-Formulas (`IsSigma`, `IsDelta`) -/

/-- General $\Sigma$-formulas (`Sigma_fm` in `logic-paper.tex` lines 396--400): formulas provably
equivalent in `HFThm extraAxiom ∅` to a strict $\Sigma$-formula with no new free variables. -/
def IsSigma (extraAxiom A : HFFormula) : Prop :=
  ∃ B : HFFormula, IsStrictSigma B ∧ B.supp ⊆ A.supp ∧ HFThm extraAxiom ∅ (A.iff B)

theorem isSigma_def (extraAxiom A : HFFormula) :
    IsSigma extraAxiom A ↔
      ∃ B : HFFormula, IsStrictSigma B ∧ B.supp ⊆ A.supp ∧ HFThm extraAxiom ∅ (A.iff B) :=
  Iff.rfl

/-- Boolos's $\Delta$-formulas (`logic-paper.tex` line 120): $\Sigma$-formulas whose negation is
also a $\Sigma$-formula. -/
def IsDelta (extraAxiom A : HFFormula) : Prop :=
  IsSigma extraAxiom A ∧ IsSigma extraAxiom A.neg

theorem isDelta_def (extraAxiom A : HFFormula) :
    IsDelta extraAxiom A ↔ IsSigma extraAxiom A ∧ IsSigma extraAxiom A.neg := Iff.rfl

section IffHelpers

private lemma hfthm_iff_self (extraAxiom : HFFormula) (H : Set HFFormula) (A : HFFormula) :
    HFThm extraAxiom H (A.iff A) :=
  HFThm.iff_intro (HFThm.imp_self extraAxiom H A) (HFThm.imp_self extraAxiom H A)

private lemma hfthm_iff_symm {extraAxiom : HFFormula} {H : Set HFFormula} {A B : HFFormula}
    (h : HFThm extraAxiom H (A.iff B)) : HFThm extraAxiom H (B.iff A) :=
  HFThm.iff_intro (HFThm.iff_mpr h) (HFThm.iff_mp h)

private lemma hfthm_iff_trans {extraAxiom : HFFormula} {H : Set HFFormula} {A B C : HFFormula}
    (hab : HFThm extraAxiom H (A.iff B)) (hbc : HFThm extraAxiom H (B.iff C)) :
    HFThm extraAxiom H (A.iff C) :=
  HFThm.iff_intro (HFThm.imp_trans_rule (HFThm.iff_mp hbc) (HFThm.iff_mp hab))
    (HFThm.imp_trans_rule (HFThm.iff_mpr hab) (HFThm.iff_mpr hbc))

private lemma hfthm_iff_disj {extraAxiom : HFFormula} {H : Set HFFormula}
    {A₁ A₂ B₁ B₂ : HFFormula}
    (h₁ : HFThm extraAxiom H (A₁.iff A₂)) (h₂ : HFThm extraAxiom H (B₁.iff B₂)) :
    HFThm extraAxiom H ((A₁.disj B₁).iff (A₂.disj B₂)) := by
  have hvalid : HFThm extraAxiom ∅
      ((A₁.iff A₂).imp ((B₁.iff B₂).imp ((A₁.disj B₁).iff (A₂.disj B₂)))) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, HFFormula.evalIn_iff, HFFormula.evalIn_disj]
    tauto
  exact ((hvalid.mono (Set.empty_subset H)).mp' h₁).mp' h₂

private lemma hfthm_iff_conj {extraAxiom : HFFormula} {H : Set HFFormula}
    {A₁ A₂ B₁ B₂ : HFFormula}
    (h₁ : HFThm extraAxiom H (A₁.iff A₂)) (h₂ : HFThm extraAxiom H (B₁.iff B₂)) :
    HFThm extraAxiom H ((A₁.conj B₁).iff (A₂.conj B₂)) := by
  have hvalid : HFThm extraAxiom ∅
      ((A₁.iff A₂).imp ((B₁.iff B₂).imp ((A₁.conj B₁).iff (A₂.conj B₂)))) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, HFFormula.evalIn_iff, HFFormula.evalIn_conj]
    tauto
  exact ((hvalid.mono (Set.empty_subset H)).mp' h₁).mp' h₂

private lemma hfthm_iff_neg {extraAxiom : HFFormula} {H : Set HFFormula} {A B : HFFormula}
    (h : HFThm extraAxiom H (A.iff B)) : HFThm extraAxiom H (A.neg.iff B.neg) := by
  have hvalid : HFThm extraAxiom ∅ ((A.iff B).imp (A.neg.iff B.neg)) := by
    refine HFThm.complete fun M _ _ _ e ↦ ?_
    simp only [HFFormula.evalIn_imp, HFFormula.evalIn_iff, HFFormula.evalIn_neg]
    tauto
  exact (hvalid.mono (Set.empty_subset H)).mp' h

private lemma hfthm_iff_ex {extraAxiom : HFFormula} (i : HFName) {A B : HFFormula}
    (h : HFThm extraAxiom ∅ (A.iff B)) :
    HFThm extraAxiom ∅ ((HFFormula.ex i A).iff (HFFormula.ex i B)) := by
  have hmp : HFThm extraAxiom ∅ ((HFFormula.ex i A).imp (HFFormula.ex i B)) := by
    refine HFThm.exists_intro i ?_ (by simp) fun _ hC ↦ False.elim (Set.notMem_empty _ hC)
    have hsp : HFThm extraAxiom ∅ (B.imp (.ex i B)) := by
      have hspec :=
        HFThm.spec (extraAxiom := extraAxiom) ∅ (mem_specialAxioms_iff.2 ⟨B, i, .var i, rfl⟩)
      rwa [HFFormula.subst_var_self] at hspec
    exact HFThm.imp_trans_rule hsp (HFThm.iff_mp h)
  have hmpr : HFThm extraAxiom ∅ ((HFFormula.ex i B).imp (HFFormula.ex i A)) := by
    refine HFThm.exists_intro i ?_ (by simp) fun _ hC ↦ False.elim (Set.notMem_empty _ hC)
    have hsp : HFThm extraAxiom ∅ (A.imp (.ex i A)) := by
      have hspec :=
        HFThm.spec (extraAxiom := extraAxiom) ∅ (mem_specialAxioms_iff.2 ⟨A, i, .var i, rfl⟩)
      rwa [HFFormula.subst_var_self] at hspec
    exact HFThm.imp_trans_rule hsp (HFThm.iff_mpr h)
  exact HFThm.iff_intro hmp hmpr

private lemma hfthm_iff_all {extraAxiom : HFFormula} (i : HFName) {A B : HFFormula}
    (h : HFThm extraAxiom ∅ (A.iff B)) :
    HFThm extraAxiom ∅ ((HFFormula.all i A).iff (HFFormula.all i B)) := by
  rw [HFFormula.all_def, HFFormula.all_def]
  exact hfthm_iff_neg (hfthm_iff_ex i (hfthm_iff_neg h))

private lemma hfthm_iff_ex2 {extraAxiom : HFFormula} (i : HFName) (t : HFTerm)
    {A B : HFFormula} (h : HFThm extraAxiom ∅ (A.iff B)) :
    HFThm extraAxiom ∅ ((HFFormula.ex2 i t A).iff (HFFormula.ex2 i t B)) := by
  rw [HFFormula.ex2_def, HFFormula.ex2_def]
  exact hfthm_iff_ex i (hfthm_iff_conj (hfthm_iff_self extraAxiom ∅ (.mem (.var i) t)) h)

private lemma hfthm_iff_all2 {extraAxiom : HFFormula} (i : HFName) (t : HFTerm)
    {A B : HFFormula} (h : HFThm extraAxiom ∅ (A.iff B)) :
    HFThm extraAxiom ∅ ((HFFormula.all2 i t A).iff (HFFormula.all2 i t B)) := by
  rw [HFFormula.all2_def, HFFormula.all2_def]
  refine hfthm_iff_all i ?_
  rw [HFFormula.imp_def, HFFormula.imp_def]
  exact hfthm_iff_disj (hfthm_iff_self extraAxiom ∅ (HFFormula.mem (.var i) t).neg) h

end IffHelpers

/-- Every pure-HF $\Sigma$-formula (`extraAxiom = .tru`) is `IsSigma` for any `extraAxiom`. -/
theorem IsSigma.of_tru {extraAxiom A : HFFormula} (h : IsSigma .tru A) :
    IsSigma extraAxiom A :=
  let ⟨B, hB, hsupp, hiff⟩ := h
  ⟨B, hB, hsupp, HFThm.of_tru hiff⟩

/-- Every strict $\Sigma$-formula is a $\Sigma$-formula. -/
theorem IsSigma.of_isStrictSigma {extraAxiom : HFFormula} {A : HFFormula}
    (hA : IsStrictSigma A) : IsSigma extraAxiom A :=
  ⟨A, hA, Finset.Subset.rfl, hfthm_iff_self extraAxiom ∅ A⟩

/-- `IsSigma` transfers backwards along provable equivalence provided supports shrink. -/
theorem IsSigma.of_iff {extraAxiom A B : HFFormula}
    (heq : HFThm extraAxiom ∅ (A.iff B)) (hsupp : B.supp ⊆ A.supp)
    (hB : IsSigma extraAxiom B) : IsSigma extraAxiom A :=
  let ⟨C, hC, hCsupp, hBC⟩ := hB
  ⟨C, hC, hCsupp.trans hsupp, hfthm_iff_trans heq hBC⟩

/-- `IsSigma` is closed under disjunction. -/
theorem IsSigma.disj {extraAxiom A B : HFFormula}
    (hA : IsSigma extraAxiom A) (hB : IsSigma extraAxiom B) :
    IsSigma extraAxiom (A.disj B) := by
  obtain ⟨A', hA', hAsupp, hAA'⟩ := hA
  obtain ⟨B', hB', hBsupp, hBB'⟩ := hB
  refine ⟨A'.disj B', hA'.disj hB', ?_, hfthm_iff_disj hAA' hBB'⟩
  simpa [HFFormula.supp_disj] using Finset.union_subset_union hAsupp hBsupp

/-- `IsSigma` is closed under conjunction. -/
theorem IsSigma.conj {extraAxiom A B : HFFormula}
    (hA : IsSigma extraAxiom A) (hB : IsSigma extraAxiom B) :
    IsSigma extraAxiom (A.conj B) := by
  obtain ⟨A', hA', hAsupp, hAA'⟩ := hA
  obtain ⟨B', hB', hBsupp, hBB'⟩ := hB
  refine ⟨A'.conj B', hA'.conj hB', ?_, hfthm_iff_conj hAA' hBB'⟩
  simpa [HFFormula.supp_conj] using Finset.union_subset_union hAsupp hBsupp

/-- `IsSigma` is closed under existential quantification. -/
theorem IsSigma.ex {extraAxiom : HFFormula} (i : HFName) {A : HFFormula}
    (hA : IsSigma extraAxiom A) : IsSigma extraAxiom (.ex i A) := by
  obtain ⟨B, hB, hsupp, hAB⟩ := hA
  refine ⟨.ex i B, hB.ex i, ?_, hfthm_iff_ex i hAB⟩
  simpa [HFFormula.supp_ex] using Finset.sdiff_subset_sdiff hsupp (Finset.Subset.refl {i})

/-- `IsSigma` is closed under bounded existential quantification for arbitrary terms `t`. -/
theorem IsSigma.ex2_of_isSigma_mem {extraAxiom : HFFormula} (i : HFName) (t : HFTerm)
    {A : HFFormula} (hmem : IsSigma extraAxiom (.mem (.var i) t))
    (hA : IsSigma extraAxiom A) : IsSigma extraAxiom (.ex2 i t A) := by
  rw [HFFormula.ex2_def]
  exact IsSigma.ex i (hmem.conj hA)

/-- Falsity `⊥` is a $\Sigma$-formula (`∃ x, x ∈ x` is false in every `IsHFModel`). -/
theorem isSigma_fls (extraAxiom : HFFormula) : IsSigma extraAxiom .fls := by
  let x := HFName.ofNat 0
  let B : HFFormula := .ex x (.mem (.var x) (.var x))
  refine ⟨B, .ex x (.mem x x), by simp [B], HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)⟩
  simp only [B, HFFormula.evalIn_iff, HFFormula.evalIn_fls, HFFormula.evalIn_ex,
    HFFormula.evalIn_mem, HFTerm.evalIn_var, Function.update_self, false_iff, not_exists]
  exact not_mem_self

private def zeroVarForm (v : HFName) : HFFormula :=
  let u := HFName.fresh {v}
  .all2 u (.var v) (.ex (.ofNat 0) (.mem (.var (.ofNat 0)) (.var (.ofNat 0))))

private lemma isStrictSigma_zeroVarForm (v : HFName) : IsStrictSigma (zeroVarForm v) := by
  let u := HFName.fresh {v}
  have huv : v ≠ u := fun h ↦ HFName.fresh_notMem {v} (Finset.mem_singleton.2 h.symm)
  exact .all2 (.ex (.ofNat 0) (.mem (.ofNat 0) (.ofNat 0))) huv (by simp)

private lemma supp_zeroVarForm (v : HFName) : (zeroVarForm v).supp = {v} := by
  let u := HFName.fresh {v}
  have huv : u ≠ v := fun h ↦ HFName.fresh_notMem {v} (Finset.mem_singleton.2 h)
  dsimp only [zeroVarForm]
  rw [HFFormula.supp_all2, HFTerm.supp_var, HFFormula.supp_ex, HFFormula.supp_mem]
  ext a
  simp only [HFTerm.supp_var, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  exact ⟨fun ⟨h, _⟩ ↦ h.elim id fun ⟨h1, h2⟩ ↦ absurd (h1.elim id id) h2,
    fun h ↦ ⟨Or.inl h, fun ha ↦ huv (ha.symm.trans h)⟩⟩

private lemma evalIn_zeroVarForm (M : Type*) [HFStructure M] [IsHFModel M] (e : HFName → M)
    (v : HFName) : (zeroVarForm v).evalIn M e ↔ e v = HFStructure.zero := by
  let u := HFName.fresh {v}
  have huv : u ∉ (HFTerm.var v).supp := by
    simpa [u] using HFName.fresh_notMem ({v} : Finset HFName)
  rw [zeroVarForm, HFFormula.evalIn_all2_of_notMem_supp M e huv]
  simp only [HFTerm.evalIn_var, HFFormula.evalIn_ex, HFFormula.evalIn_mem, Function.update_self,
    eq_zero_iff_forall_not_mem]
  exact forall_congr' fun a ↦ ⟨fun h ha ↦ not_mem_self _ (h ha).choose_spec,
    fun h ha ↦ absurd ha h⟩

/-- Truth `⊤` is a $\Sigma$-formula (`∃ v, ∀ u ∈ v, ∃ x, x ∈ x`). -/
theorem isSigma_tru (extraAxiom : HFFormula) : IsSigma extraAxiom .tru := by
  let v := HFName.ofNat 0
  let B : HFFormula := .ex v (zeroVarForm v)
  refine ⟨B, .ex v (isStrictSigma_zeroVarForm v), ?_,
    HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)⟩
  · simp [B, supp_zeroVarForm]
  · simp only [B, HFFormula.evalIn_iff, HFFormula.evalIn_tru, HFFormula.evalIn_ex,
      evalIn_zeroVarForm, Function.update_self, true_iff]
    exact ⟨HFStructure.zero, rfl⟩

private lemma isSigma_eq_var_var (extraAxiom : HFFormula) (x y : HFName) :
    IsSigma extraAxiom (.eq (.var x) (.var y)) := by
  by_cases hxy : x = y
  · subst hxy
    refine IsSigma.of_iff (HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ by simp))
      (by simp) (isSigma_tru extraAxiom)
  · let z := HFName.fresh ({x, y} : Finset HFName)
    have hzx : z ≠ x := fun h ↦ HFName.fresh_notMem ({x, y} : Finset HFName)
      (Finset.mem_insert.2 (Or.inl h))
    have hzy : z ≠ y := fun h ↦ HFName.fresh_notMem ({x, y} : Finset HFName)
      (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))
    let B : HFFormula :=
      (HFFormula.all2 z (.var x) (.mem (.var z) (.var y))).conj
        (.all2 z (.var y) (.mem (.var z) (.var x)))
    have hB : IsStrictSigma B :=
      .conj (.all2 (.mem z y) hzx.symm (by simp [hzx.symm, hxy]))
        (.all2 (.mem z x) hzy.symm (by simp [hzy.symm, Ne.symm hxy]))
    refine ⟨B, hB, ?_, HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)⟩
    · intro a ha
      simp only [B, HFFormula.supp_conj, HFFormula.supp_all2, HFFormula.supp_mem,
        HFTerm.supp_var, HFFormula.supp_eq, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_singleton] at ha ⊢
      rcases ha with ⟨h | h, _⟩ | ⟨h | h, _⟩ <;> tauto
    · simp only [B, HFFormula.evalIn_iff, HFFormula.evalIn_eq, HFFormula.evalIn_conj,
        HFTerm.evalIn_var]
      rw [HFFormula.evalIn_all2_of_notMem_supp M e (by simp [hzx]),
        HFFormula.evalIn_all2_of_notMem_supp M e (by simp [hzy])]
      simp only [HFFormula.evalIn_mem, HFTerm.evalIn_var, Function.update_apply, hzx.symm,
        hzy.symm, ↓reduceIte]
      exact by simpa only [subsetIn_def] using eq_iff_subsetIn_and_subsetIn (M := M)

private lemma evalIn_update₂_of_notMem {M : Type*} [HFStructure M] (e : HFName → M)
    {v₁ v₂ : HFName} (a₁ a₂ : M) {t : HFTerm} (h₁ : v₁ ∉ t.supp) (h₂ : v₂ ∉ t.supp) :
    t.evalIn M (Function.update (Function.update e v₁ a₁) v₂ a₂) = t.evalIn M e :=
  HFTerm.evalIn_congr M fun _ hk ↦ by
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hk h₂),
      Function.update_of_ne (ne_of_mem_of_not_mem hk h₁)]

private lemma isSigma_eq_var_term (extraAxiom : HFFormula) (t : HFTerm) :
    ∀ v : HFName, IsSigma extraAxiom (.eq (.var v) t) := by
  induction t with
  | zero =>
    intro v
    refine ⟨zeroVarForm v, isStrictSigma_zeroVarForm v, by simp [supp_zeroVarForm],
      HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)⟩
    simp [evalIn_zeroVarForm]
  | var y =>
    intro v
    exact isSigma_eq_var_var extraAxiom v y
  | eats t₁ t₂ ih₁ ih₂ =>
    intro v
    let av := {v} ∪ t₁.supp ∪ t₂.supp
    let v₁ := HFName.freshN av 1
    let v₂ := HFName.freshN av 2
    let u := HFName.freshN av 3
    have hv₁ : v₁ ≠ v ∧ v₁ ∉ t₁.supp ∧ v₁ ∉ t₂.supp := by
      have h := HFName.freshN_notMem av 1
      simpa [v₁, av] using h
    have hv₂ : v₂ ≠ v ∧ v₂ ∉ t₁.supp ∧ v₂ ∉ t₂.supp := by
      have h := HFName.freshN_notMem av 2
      simpa [v₂, av] using h
    have hu : u ≠ v ∧ u ∉ t₁.supp ∧ u ∉ t₂.supp := by
      have h := HFName.freshN_notMem av 3
      simpa [u, av] using h
    have hv₁₂ : v₁ ≠ v₂ := (HFName.freshN_injective av).ne (by decide)
    have huv₁ : u ≠ v₁ := (HFName.freshN_injective av).ne (by decide)
    have huv₂ : u ≠ v₂ := (HFName.freshN_injective av).ne (by decide)
    have hmem_eats : IsSigma extraAxiom
        (.all2 u (.var v) ((HFFormula.mem (.var u) (.var v₁)).disj (.eq (.var u) (.var v₂)))) := by
      let z := HFName.fresh ({u, v₂} : Finset HFName)
      have hzu : z ≠ u := fun h ↦ HFName.fresh_notMem ({u, v₂} : Finset HFName)
        (Finset.mem_insert.2 (Or.inl h))
      have hzv₂ : z ≠ v₂ := fun h ↦ HFName.fresh_notMem ({u, v₂} : Finset HFName)
        (Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 h)))
      let eqF : HFFormula :=
        (HFFormula.all2 z (.var u) (.mem (.var z) (.var v₂))).conj
          (.all2 z (.var v₂) (.mem (.var z) (.var u)))
      let body : HFFormula := (HFFormula.mem (.var u) (.var v₁)).disj eqF
      have heqF : IsStrictSigma eqF :=
        .conj (.all2 (.mem z v₂) hzu.symm (by simp [hzu.symm, huv₂]))
          (.all2 (.mem z u) hzv₂.symm (by simp [hzv₂.symm, huv₂.symm]))
      have hv_not_body : v ∉ body.supp := by
        dsimp only [body, eqF]
        simp [hu.1.symm, hv₁.1.symm, hv₂.1.symm]
      refine ⟨.all2 u (.var v) body, .all2 (.disj (.mem u v₁) heqF) hu.1.symm hv_not_body, ?_,
        HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)⟩
      · intro a ha
        simp only [body, eqF, HFFormula.supp_all2, HFFormula.supp_disj, HFFormula.supp_mem,
          HFFormula.supp_conj, HFFormula.supp_eq, HFTerm.supp_var, Finset.mem_sdiff,
          Finset.mem_union, Finset.mem_singleton] at ha ⊢
        rcases ha with ⟨h | (h | h) | ⟨h | h, _⟩ | ⟨h | h, _⟩, hau⟩ <;> tauto
      · rw [HFFormula.evalIn_iff]
        rw [HFFormula.evalIn_all2_of_notMem_supp M e (by simp [hu.1]),
          HFFormula.evalIn_all2_of_notMem_supp M e (by simp [hu.1])]
        refine forall_congr' fun a ↦ imp_congr_right fun _ ↦ ?_
        simp only [body, eqF, HFFormula.evalIn_disj, HFFormula.evalIn_mem,
          HFFormula.evalIn_eq, HFFormula.evalIn_conj, HFTerm.evalIn_var]
        rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp [hzu]),
          HFFormula.evalIn_all2_of_notMem_supp M _ (by simp [hzv₂])]
        simp only [HFFormula.evalIn_mem, HFTerm.evalIn_var, Function.update_apply,
          hzu.symm, hzv₂.symm, ↓reduceIte]
        exact or_congr_right
          (by simpa only [subsetIn_def] using eq_iff_subsetIn_and_subsetIn (M := M))
    have hmem_v₁ : IsSigma extraAxiom (.all2 u (.var v₁) (.mem (.var u) (.var v))) :=
      IsSigma.of_isStrictSigma (.all2 (.mem u v) huv₁.symm (by simp [huv₁.symm, hv₁.1]))
    have hv₂v : IsSigma extraAxiom (.mem (.var v₂) (.var v)) :=
      IsSigma.of_isStrictSigma (.mem v₂ v)
    let eatsVar : HFFormula :=
      (HFFormula.all2 u (.var v)
          ((HFFormula.mem (.var u) (.var v₁)).disj (.eq (.var u) (.var v₂)))).conj
        ((HFFormula.all2 u (.var v₁) (.mem (.var u) (.var v))).conj (.mem (.var v₂) (.var v)))
    let H : HFFormula :=
      .ex v₁ (.ex v₂ (.conj (.eq (.var v₁) t₁) (.conj (.eq (.var v₂) t₂) eatsVar)))
    have hH_sig : IsSigma extraAxiom H :=
      .ex v₁ (.ex v₂ ((ih₁ v₁).conj ((ih₂ v₂).conj (hmem_eats.conj (hmem_v₁.conj hv₂v)))))
    refine IsSigma.of_iff ?_ ?_ hH_sig
    · refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
      rw [HFFormula.evalIn_iff, HFFormula.evalIn_eq, HFTerm.evalIn_var, HFTerm.evalIn_eats]
      simp only [H, eatsVar, HFFormula.evalIn_ex, HFFormula.evalIn_conj, HFFormula.evalIn_eq,
        HFTerm.evalIn_var]
      constructor
      · intro hv
        refine ⟨t₁.evalIn M e, t₂.evalIn M e, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Function.update_of_ne hv₁₂, Function.update_self,
            evalIn_update₂_of_notMem e _ _ hv₁.2.1 hv₂.2.1]
        · rw [Function.update_self, evalIn_update₂_of_notMem e _ _ hv₁.2.2 hv₂.2.2]
        · rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp [hu.1])]
          intro a ha
          simp only [HFTerm.evalIn_var, Function.update_apply, hv₂.1.symm, hv₁.1.symm,
            ↓reduceIte] at ha
          simp only [HFFormula.evalIn_disj, HFFormula.evalIn_mem, HFFormula.evalIn_eq,
            HFTerm.evalIn_var, Function.update_apply, huv₁.symm, huv₂.symm, hv₁₂, ↓reduceIte]
          exact mem_eats_iff.1 (hv ▸ ha)
        · rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp [huv₁])]
          intro a ha
          simp only [HFTerm.evalIn_var, Function.update_apply, hv₁₂, ↓reduceIte] at ha
          simp only [HFFormula.evalIn_mem, HFTerm.evalIn_var, Function.update_apply, hu.1.symm,
            hv₂.1.symm, hv₁.1.symm, ↓reduceIte, hv]
          exact mem_eats_of_mem _ ha
        · simp only [HFFormula.evalIn_mem, HFTerm.evalIn_var, Function.update_apply,
            hv₂.1.symm, hv₁.1.symm, ↓reduceIte, hv]
          exact mem_eats_self _ _
      · rintro ⟨a₁, a₂, h₁, h₂, ha, hb, hc⟩
        rw [Function.update_of_ne hv₁₂, Function.update_self,
          evalIn_update₂_of_notMem e _ _ hv₁.2.1 hv₂.2.1] at h₁
        rw [Function.update_self, evalIn_update₂_of_notMem e _ _ hv₁.2.2 hv₂.2.2] at h₂
        rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp [hu.1])] at ha
        rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp [huv₁])] at hb
        simp only [HFFormula.evalIn_mem, HFTerm.evalIn_var, Function.update_apply,
          hv₂.1.symm, hv₁.1.symm, ↓reduceIte] at hc
        rw [← h₁, ← h₂, IsHFModel.hf2]
        intro w
        constructor
        · intro hw
          have hwa := ha w (by
            simpa [HFTerm.evalIn_var, Function.update_apply, hv₂.1.symm, hv₁.1.symm] using hw)
          simpa [HFFormula.evalIn_disj, HFFormula.evalIn_mem, HFFormula.evalIn_eq,
            HFTerm.evalIn_var, Function.update_apply, huv₁.symm, huv₂.symm, hv₁₂] using hwa
        · rintro (hwa₁ | rfl)
          · have hwb := hb w (by
              simpa [HFTerm.evalIn_var, Function.update_apply, hv₁₂] using hwa₁)
            simpa [HFFormula.evalIn_mem, HFTerm.evalIn_var, Function.update_apply, hu.1.symm,
              hv₂.1.symm, hv₁.1.symm] using hwb
          · exact hc
    · intro k hk
      simp only [H, eatsVar, HFFormula.supp_ex, HFFormula.supp_conj, HFFormula.supp_eq,
        HFFormula.supp_all2, HFFormula.supp_disj, HFFormula.supp_mem, HFTerm.supp_var,
        HFTerm.supp_eats, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hk ⊢
      tauto

/-- Equality `t₁ = t₂` between arbitrary terms is a $\Sigma$-formula. -/
theorem isSigma_eq (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsSigma extraAxiom (.eq t₁ t₂) := by
  let v := HFName.fresh (t₁.supp ∪ t₂.supp)
  have hv : v ∉ t₁.supp ∧ v ∉ t₂.supp := by simpa [v] using HFName.fresh_notMem (t₁.supp ∪ t₂.supp)
  let B : HFFormula := .ex v ((HFFormula.eq (.var v) t₁).conj (.eq (.var v) t₂))
  have hB : IsSigma extraAxiom B :=
    .ex v ((isSigma_eq_var_term extraAxiom t₁ v).conj (isSigma_eq_var_term extraAxiom t₂ v))
  refine IsSigma.of_iff ?_ ?_ hB
  · refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
    simp only [B, HFFormula.evalIn_iff, HFFormula.evalIn_eq, HFFormula.evalIn_ex,
      HFFormula.evalIn_conj, HFTerm.evalIn_var, Function.update_self]
    have ht₁ : ∀ a : M, t₁.evalIn M (Function.update e v a) = t₁.evalIn M e := fun a ↦
      HFTerm.evalIn_congr M fun _ hk ↦ Function.update_of_ne (ne_of_mem_of_not_mem hk hv.1) a e
    have ht₂ : ∀ a : M, t₂.evalIn M (Function.update e v a) = t₂.evalIn M e := fun a ↦
      HFTerm.evalIn_congr M fun _ hk ↦ Function.update_of_ne (ne_of_mem_of_not_mem hk hv.2) a e
    simp only [ht₁, ht₂]
    exact ⟨fun h ↦ ⟨t₁.evalIn M e, rfl, h⟩, fun ⟨_, h₁, h₂⟩ ↦ h₁.symm.trans h₂⟩
  · intro k hk
    simp only [B, HFFormula.supp_ex, HFFormula.supp_conj, HFFormula.supp_eq, HFTerm.supp_var,
      Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hk ⊢
    tauto

/-- Membership `t₁ ∈ t₂` between arbitrary terms is a $\Sigma$-formula. -/
theorem isSigma_mem (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsSigma extraAxiom (.mem t₁ t₂) := by
  let av := t₁.supp ∪ t₂.supp
  let v₁ := HFName.freshN av 1
  let v₂ := HFName.freshN av 2
  have hv₁ : v₁ ∉ t₁.supp ∧ v₁ ∉ t₂.supp := by simpa [v₁, av] using HFName.freshN_notMem av 1
  have hv₂ : v₂ ∉ t₁.supp ∧ v₂ ∉ t₂.supp := by simpa [v₂, av] using HFName.freshN_notMem av 2
  have hv₁₂ : v₁ ≠ v₂ := (HFName.freshN_injective av).ne (by decide)
  let B : HFFormula :=
    .ex v₁ (.ex v₂ ((HFFormula.eq (.var v₁) t₁).conj
      ((HFFormula.eq (.var v₂) t₂).conj (.mem (.var v₁) (.var v₂)))))
  have hB : IsSigma extraAxiom B :=
    .ex v₁ (.ex v₂ ((isSigma_eq_var_term extraAxiom t₁ v₁).conj
      ((isSigma_eq_var_term extraAxiom t₂ v₂).conj (.of_isStrictSigma (.mem v₁ v₂)))))
  refine IsSigma.of_iff ?_ ?_ hB
  · refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
    simp only [B, HFFormula.evalIn_iff, HFFormula.evalIn_mem, HFFormula.evalIn_ex,
      HFFormula.evalIn_conj, HFFormula.evalIn_eq, HFTerm.evalIn_var]
    constructor
    · intro h
      refine ⟨t₁.evalIn M e, t₂.evalIn M e, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne hv₁₂, Function.update_self,
          evalIn_update₂_of_notMem e _ _ hv₁.1 hv₂.1]
      · rw [Function.update_self, evalIn_update₂_of_notMem e _ _ hv₁.2 hv₂.2]
      · simpa [Function.update_of_ne hv₁₂] using h
    · rintro ⟨a₁, a₂, h₁, h₂, hm⟩
      rw [Function.update_of_ne hv₁₂, Function.update_self,
        evalIn_update₂_of_notMem e _ _ hv₁.1 hv₂.1] at h₁
      rw [Function.update_self, evalIn_update₂_of_notMem e _ _ hv₁.2 hv₂.2] at h₂
      simpa [Function.update_of_ne hv₁₂, h₁, h₂] using hm
  · intro k hk
    simp only [B, HFFormula.supp_ex, HFFormula.supp_conj, HFFormula.supp_eq, HFFormula.supp_mem,
      HFTerm.supp_var, Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hk ⊢
    tauto

/-- `IsSigma` is closed under bounded existential quantification for arbitrary terms `t`. -/
theorem IsSigma.ex2 {extraAxiom : HFFormula} (i : HFName) (t : HFTerm) {A : HFFormula}
    (hA : IsSigma extraAxiom A) : IsSigma extraAxiom (.ex2 i t A) :=
  IsSigma.ex2_of_isSigma_mem i t (isSigma_mem extraAxiom (.var i) t) hA

/-- `IsSigma` is closed under bounded universal quantification `∀ i ∈ t, A` whenever
`i ∉ t.supp`. -/
theorem IsSigma.all2 {extraAxiom : HFFormula} {i : HFName} {t : HFTerm} {A : HFFormula}
    (hi : i ∉ t.supp) (hA : IsSigma extraAxiom A) : IsSigma extraAxiom (.all2 i t A) := by
  obtain ⟨B, hB_strict, hB_supp, hAB⟩ := hA
  let j' := HFName.fresh (A.supp ∪ t.supp ∪ {i})
  have hj' : j' ∉ A.supp ∪ t.supp ∪ {i} := HFName.fresh_notMem _
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hj'
  have hj'B : j' ∉ B.supp := fun h ↦ hj'.1.1 (hB_supp h)
  let F : HFFormula := .ex j' (.conj (.eq (.var j') t) (.all2 i (.var j') B))
  have hF : IsSigma extraAxiom F :=
    .ex j' ((isSigma_eq extraAxiom (.var j') t).conj
      (.of_isStrictSigma (.all2 hB_strict hj'.2 hj'B)))
  have hFB : HFThm extraAxiom ∅ ((HFFormula.all2 i t B).iff F) := by
    refine HFThm.of_tru (HFThm.complete fun M _ _ _ e ↦ ?_)
    rw [HFFormula.evalIn_iff, HFFormula.evalIn_all2_of_notMem_supp M e hi]
    simp only [F, HFFormula.evalIn_ex, HFFormula.evalIn_conj, HFFormula.evalIn_eq,
      HFTerm.evalIn_var, Function.update_self]
    refine ⟨fun h ↦ ⟨t.evalIn M e, ?_, ?_⟩, ?_⟩
    · exact (HFTerm.evalIn_congr M fun _ hk ↦
        Function.update_of_ne (ne_of_mem_of_not_mem hk hj'.1.2) _ e).symm
    · rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp [Ne.symm hj'.2])]
      intro a ha
      simp only [HFTerm.evalIn_var, Function.update_self] at ha
      refine (HFFormula.evalIn_congr M fun k hk ↦ ?_).2 (h a ha)
      by_cases hki : k = i
      · subst hki; simp
      · simp [Function.update_of_ne hki,
          Function.update_of_ne (show k ≠ j' from ne_of_mem_of_not_mem hk hj'B)]
    · rintro ⟨v, hv, hall⟩ a ha
      rw [HFTerm.evalIn_congr M fun _ hk ↦
        Function.update_of_ne (ne_of_mem_of_not_mem hk hj'.1.2) v e] at hv
      rw [HFFormula.evalIn_all2_of_notMem_supp M _ (by simp [Ne.symm hj'.2])] at hall
      have hall_a := hall a (by simpa [hv] using ha)
      refine (HFFormula.evalIn_congr M fun k hk ↦ ?_).1 hall_a
      by_cases hki : k = i
      · subst hki; simp
      · simp [Function.update_of_ne hki,
          Function.update_of_ne (show k ≠ j' from ne_of_mem_of_not_mem hk hj'B)]
  refine IsSigma.of_iff (hfthm_iff_trans (hfthm_iff_all2 i t hAB) hFB) ?_ hF
  intro k hk
  simp only [F, HFFormula.supp_ex, HFFormula.supp_conj, HFFormula.supp_eq, HFFormula.supp_all2,
    HFTerm.supp_var, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_singleton] at hk ⊢
  rcases hk with ⟨hkF, hkj'⟩
  rcases hkF with (rfl | hkt) | ⟨rfl | hkB, hki⟩
  · exact absurd rfl hkj'
  · exact ⟨Or.inl hkt, fun hki ↦ hi (hki ▸ hkt)⟩
  · exact absurd rfl hkj'
  · exact ⟨Or.inr (hB_supp hkB), hki⟩

/-- Subset inclusion `t₁ ⊆ t₂` is a $\Sigma$-formula. -/
theorem isSigma_subset (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsSigma extraAxiom (.subset t₁ t₂) := by
  let z := HFName.fresh (t₁.supp ∪ t₂.supp)
  have hz : z ∉ t₁.supp ∪ t₂.supp := HFName.fresh_notMem _
  simp only [Finset.mem_union, not_or] at hz
  rw [HFFormula.subset_eq_all2 hz.1 hz.2]
  exact IsSigma.all2 hz.1 (isSigma_mem extraAxiom (.var z) t₂)

/-- Positive equality formula `eqForm t₁ t₂` defined via mutual subset inclusion. -/
def eqForm (t₁ t₂ : HFTerm) : HFFormula := (HFFormula.subset t₁ t₂).conj (HFFormula.subset t₂ t₁)

theorem eqForm_def (t₁ t₂ : HFTerm) :
    eqForm t₁ t₂ = (HFFormula.subset t₁ t₂).conj (HFFormula.subset t₂ t₁) := by rfl

@[simp, grind =] theorem supp_eqForm (t₁ t₂ : HFTerm) :
    (eqForm t₁ t₂).supp = t₁.supp ∪ t₂.supp := by
  ext; simp [eqForm]

@[simp, grind =] theorem subst_eqForm (t₁ t₂ : HFTerm) (i : HFName) (x : HFTerm) :
    (eqForm t₁ t₂).subst i x = eqForm (t₁.subst i x) (t₂.subst i x) := by
  simp [eqForm]

@[simp, grind =] theorem evalIn_eqForm (M : Type*) [HFStructure M] [IsHFModel M]
    (e : HFName → M) (t₁ t₂ : HFTerm) :
    (eqForm t₁ t₂).evalIn M e ↔ t₁.evalIn M e = t₂.evalIn M e := by
  simp only [eqForm, HFFormula.evalIn_conj, HFFormula.evalIn_subset, ← subsetIn_def]
  exact (eq_iff_subsetIn_and_subsetIn (M := M)).symm

/-- `eqForm t₁ t₂` is a $\Sigma$-formula. -/
theorem isSigma_eqForm (extraAxiom : HFFormula) (t₁ t₂ : HFTerm) :
    IsSigma extraAxiom (eqForm t₁ t₂) :=
  (isSigma_subset extraAxiom t₁ t₂).conj (isSigma_subset extraAxiom t₂ t₁)

/-- `IsSigma` closure for implication when the antecedent's negation is `IsSigma`. -/
theorem IsSigma.imp_of_isSigma_neg {extraAxiom A B : HFFormula}
    (hA : IsSigma extraAxiom A.neg) (hB : IsSigma extraAxiom B) :
    IsSigma extraAxiom (A.imp B) := by
  rw [HFFormula.imp_def]
  exact hA.disj hB

private lemma toDB_depth_substFVar (φ : DBFormula) (i : HFName) (x : HFTerm) :
    (φ.substFVar i x).depth = φ.depth := by
  induction φ <;> simp [*]

private lemma toDB_depth_abst (φ : DBFormula) (i : HFName) (d : ℕ) :
    (φ.abst i d).depth = φ.depth := by
  induction φ generalizing d <;> simp [*]

private lemma toDB_depth_subst (A : HFFormula) (i : HFName) (x : HFTerm) :
    (A.subst i x).toDB.depth = A.toDB.depth := by
  rw [HFFormula.toDB_subst, toDB_depth_substFVar]

private lemma all2_eq_all2_of_notMem {i j : HFName} {t : HFTerm} {A : HFFormula}
    (hit : i ∉ t.supp) (hjt : j ∉ t.supp) (hjA : j ∉ A.supp) :
    HFFormula.all2 i t A = HFFormula.all2 j t (A.subst i (.var j)) := by
  by_cases hji : j = i
  · subst hji; rw [HFFormula.subst_var_self]
  · rw [HFFormula.all2_def, HFFormula.all2_def,
      HFFormula.all_eq_all_of_notMem (j := j) (by simp [hji, hjt, hjA])]
    simp [HFTerm.subst_eq_self_of_notMem_supp hit]

private lemma isStrictSigma_isSigma_subst (extraAxiom : HFFormula) :
    ∀ (n : ℕ) (B : HFFormula), B.toDB.depth ≤ n → IsStrictSigma B →
      ∀ (i : HFName) (t : HFTerm), IsSigma extraAxiom (B.subst i t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro B hn hB i t
    cases hB with
    | mem x y =>
      rw [HFFormula.subst_mem]
      exact isSigma_mem extraAxiom _ _
    | @disj A₁ B₁ hA₁ hA₂ =>
      rw [HFFormula.subst_disj]
      have hd₁ : A₁.toDB.depth < n := by
        have h : A₁.toDB.depth < (A₁.disj B₁).toDB.depth := by
          simp [HFFormula.toDB_disj, Nat.lt_succ_of_le (le_max_left _ _)]
        exact h.trans_le hn
      have hd₂ : B₁.toDB.depth < n := by
        have h : B₁.toDB.depth < (A₁.disj B₁).toDB.depth := by
          simp [HFFormula.toDB_disj, Nat.lt_succ_of_le (le_max_right _ _)]
        exact h.trans_le hn
      exact (ih _ hd₁ _ le_rfl hA₁ i t).disj (ih _ hd₂ _ le_rfl hA₂ i t)
    | @conj A₁ B₁ hA₁ hA₂ =>
      rw [HFFormula.subst_conj]
      have hd₁ : A₁.toDB.depth < n := by
        have h : A₁.toDB.depth < (A₁.conj B₁).toDB.depth := by
          simp [HFFormula.conj_def, HFFormula.toDB_neg, HFFormula.toDB_disj]
          omega
        exact h.trans_le hn
      have hd₂ : B₁.toDB.depth < n := by
        have h : B₁.toDB.depth < (A₁.conj B₁).toDB.depth := by
          simp [HFFormula.conj_def, HFFormula.toDB_neg, HFFormula.toDB_disj]
          omega
        exact h.trans_le hn
      exact (ih _ hd₁ _ le_rfl hA₁ i t).conj (ih _ hd₂ _ le_rfl hA₂ i t)
    | @ex k C hC =>
      by_cases hki : k = i
      · subst hki; rw [HFFormula.subst_ex_self]; exact .of_isStrictSigma (.ex k hC)
      · let z := HFName.fresh (C.supp ∪ {i, k} ∪ t.supp)
        have hz : z ∉ C.supp ∪ {i, k} ∪ t.supp := HFName.fresh_notMem _
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        let C' := C.subst k (.var z)
        have hC' : IsStrictSigma C' := hC.subst_var_of_notMem k hz.1.1
        have hceq : HFFormula.ex k C = HFFormula.ex z C' := HFFormula.ex_eq_ex_of_notMem hz.1.1
        rw [hceq, HFFormula.subst_ex_of_fresh (Ne.symm hz.1.2.1) hz.2]
        have hd : C'.toDB.depth < n := by
          have h1 : C'.toDB.depth = C.toDB.depth := toDB_depth_subst C k (.var z)
          have h2 : C.toDB.depth < (HFFormula.ex k C).toDB.depth := by
            simp [HFFormula.toDB_ex, toDB_depth_abst]
          exact (h1.symm ▸ h2).trans_le hn
        exact .ex z (ih _ hd C' le_rfl hC' i t)
    | @all2 k j C hC hjk hjC =>
      by_cases hki : k = i
      · subst hki; rw [HFFormula.subst_all2_self]; exact .of_isStrictSigma (.all2 hC hjk hjC)
      · let z := HFName.fresh (C.supp ∪ {i, j, k} ∪ t.supp)
        have hz : z ∉ C.supp ∪ {i, j, k} ∪ t.supp := HFName.fresh_notMem _
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        let C' := C.subst k (.var z)
        have hC' : IsStrictSigma C' := hC.subst_var_of_notMem k hz.1.1
        have hceq : HFFormula.all2 k (.var j) C = HFFormula.all2 z (.var j) C' :=
          all2_eq_all2_of_notMem (by simp [hjk.symm]) (by simp [hz.1.2.2.1]) hz.1.1
        rw [hceq, HFFormula.subst_all2_of_fresh (Ne.symm hz.1.2.1) hz.2]
        have hz_not_t : z ∉ ((HFTerm.var j).subst i t).supp := by
          intro hm
          have hsub := HFTerm.supp_subst_subset (.var j) i t hm
          simp only [HFTerm.supp_var, Finset.mem_union, Finset.mem_sdiff,
            Finset.mem_singleton] at hsub
          rcases hsub with ⟨hzj, _⟩ | hzt
          · exact hz.1.2.2.1 hzj
          · exact hz.2 hzt
        have hd : C'.toDB.depth < n := by
          have h1 : C'.toDB.depth = C.toDB.depth := toDB_depth_subst C k (.var z)
          have h2 : C.toDB.depth < (HFFormula.all2 k (.var j) C).toDB.depth := by
            simp [HFFormula.all2_def, HFFormula.all_def, HFFormula.imp_def, toDB_depth_abst]
            omega
          exact (h1.symm ▸ h2).trans_le hn
        exact .all2 hz_not_t (ih _ hd C' le_rfl hC' i t)

/-- `IsSigma` is preserved under substituting any term `t : HFTerm` for any variable `i`. -/
theorem IsSigma.subst {extraAxiom A : HFFormula} (hA : IsSigma extraAxiom A)
    (i : HFName) (t : HFTerm) : IsSigma extraAxiom (A.subst i t) := by
  obtain ⟨B, hB_strict, hB_supp, hAB⟩ := hA
  have hiff : HFThm extraAxiom ∅ ((A.subst i t).iff (B.subst i t)) := by
    have hsub := HFThm.subst i t hAB fun _ hC ↦ False.elim (Set.notMem_empty _ hC)
    simpa only [HFFormula.subst_iff] using hsub
  have hsupp : (B.subst i t).supp ⊆ (A.subst i t).supp := by
    intro k hk
    rw [HFFormula.supp_subst] at hk ⊢
    by_cases hiB : i ∈ B.supp
    · have hiA : i ∈ A.supp := hB_supp hiB
      simp only [hiB, ↓reduceIte, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton] at hk
      simp only [hiA, ↓reduceIte, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
      exact hk.elim (fun ⟨hkB, hki⟩ ↦ Or.inl ⟨hB_supp hkB, hki⟩) Or.inr
    · simp only [hiB, ↓reduceIte] at hk
      by_cases hiA : i ∈ A.supp
      · simp only [hiA, ↓reduceIte, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
        exact Or.inl ⟨hB_supp hk, fun h ↦ hiB (h ▸ hk)⟩
      · simp only [hiA, ↓reduceIte]; exact hB_supp hk
  exact IsSigma.of_iff hiff hsupp (isStrictSigma_isSigma_subst extraAxiom _ B le_rfl hB_strict i t)

end Papers.arxiv_2104_14260

