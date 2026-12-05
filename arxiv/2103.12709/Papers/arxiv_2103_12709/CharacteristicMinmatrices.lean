module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Soncodi, "Automorphisms of the
   Lattice of Classical Modal Logics", arXiv:2103.12709v1, https://arxiv.org/abs/2103.12709,
   DOI: https://doi.org/10.1007/s11225-015-9638-8. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Order
public import Papers.arxiv_2103_12709.ModalContexts

/-!
# Characteristic Minmatrices and Level-Zero Uniform Substitutions

Characteristic Minmatrices (CMMs) ${}_v^d\llbracket \mathbf{S} \rrbracket \in \mathbf{E}[v, d]$ of
classical modal logics, $\mathbf{E}[v, d]$ axiomatic systems, the complete lattice
$\mathbf{E}\llbracket v, d \rrbracket$ of CMMs with join/meet formulas and a strict meet-collapse
witness in context $(0, 2)$, and the level-$0$ uniform substitution monoid $\mathcal{S}(v, 0)$ of
cardinality $2^{v \cdot 2^v}$ with its right action on $\mathbf{E}[v, d]$, formalized under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_12709.cmm`, `Papers.arxiv_2103_12709.mem_toFinset_cmm_iff`,
  `Papers.arxiv_2103_12709.rep_mem_iff_cmm_le`, `Papers.arxiv_2103_12709.mem_iff_cmm_le`,
  `Papers.arxiv_2103_12709.cmm_eq_sInf`, `Papers.arxiv_2103_12709.cmm_inf`,
  `Papers.arxiv_2103_12709.cmm_sup_le`, `Papers.arxiv_2103_12709.cmm_succ_le_promote`,
  `Papers.arxiv_2103_12709.ext_cmm`: characteristic minmatrices and determination of logics.
- `Papers.arxiv_2103_12709.ModalContextE.IsCMM`,
  `Papers.arxiv_2103_12709.ModalContextE.logicOf`,
  `Papers.arxiv_2103_12709.ModalContextE.IsCMM.isLeast_logicOf`,
  `Papers.arxiv_2103_12709.cmm_logicOf_eq_extend_of_forall_inContext`,
  `Papers.arxiv_2103_12709.exists_cmm_logicOf_eq_extend_finset`,
  `Papers.arxiv_2103_12709.exists_finset_extend_iff_exists_cmm_logicOf_eq`,
  `Papers.arxiv_2103_12709.ContextCMM`,
  `Papers.arxiv_2103_12709.ContextCMM.val_sup`, `Papers.arxiv_2103_12709.ContextCMM.val_inf`,
  `Papers.arxiv_2103_12709.ContextCMM.val_inf_le`,
  `Papers.arxiv_2103_12709.ContextCMM.exists_val_inf_lt`: CMM systems, equivalence between
  finite axiomatizability and $\mathbf{E}[v, d]$ systems, the complete lattice
  $\mathbf{E}\llbracket v, d \rrbracket$, and strict meet collapse in context $(0, 2)$.
- `Papers.arxiv_2103_12709.equiv_bot_bindVar_of_equiv_bot`,
  `Papers.arxiv_2103_12709.equiv_bot_and_bindVar`, `Papers.arxiv_2103_12709.LevelZeroSubst`,
  `Papers.arxiv_2103_12709.LevelZeroSubst.toEndMulEquiv`,
  `Papers.arxiv_2103_12709.card_levelZeroSubst`,
  `Papers.arxiv_2103_12709.DCFMinterm.preimageSubst`,
  `Papers.arxiv_2103_12709.ModalContextE.applySubst`,
  `Papers.arxiv_2103_12709.ModalContextE.inf_ofMinterm_applySubst_eq_bot_of_ne`,
  `Papers.arxiv_2103_12709.ModalContextE.sup_univ_ofMinterm_applySubst`: uniform substitution
  monoid $\mathcal{S}(v, 0)$, right action on $\mathbf{E}[v, d]$, and minterm partition.

## Source correspondence

Formalizes Section 2 (*Characteristic minmatrix and $\mathbf{E}[v, d]$ systems*, Theorem 2, and
characterization of finitely axiomatizable extensions as $\mathbf{E}[v, d]$ systems, lines
564–656) and Section 3 (*Uniform substitutions*, `(US-1)`–`(US-12)`, $\mathcal{S}(v, 0)$, minterm
partition in Theorem 4, and CMM intersection collapse for Theorem 2(b), lines 669–755, 811–820,
1020–1058) of Adrian Soncodi, *Automorphisms of the Lattice of Classical Modal Logics*,
*Studia Logica* 104 (2015), `ModLogicE-arx-3.tex`
(`arXiv:2103.12709v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_12709

open ModalLogic

/-! ### Characteristic Minmatrices, $\mathbf{E}[v, d]$ Systems, and CMM Lattices -/

section CharacteristicMinmatrices

/-- Complete Boolean algebra structure on the finite context `ModalContextE v d`. -/
noncomputable instance ModalContextE.instCompleteBooleanAlgebra (v d : ℕ) :
    CompleteBooleanAlgebra (ModalContextE v d) := Fintype.toCompleteBooleanAlgebra _

/-- Characteristic minmatrix ${}_v^d\llbracket \mathbf{S} \rrbracket \in \mathbf{E}[v, d]$ of a
classical modal logic `S : ClassicalModalLogic ℕ` in context $(v, d)$. -/
noncomputable def cmm (v d : ℕ) (S : ClassicalModalLogic ℕ) : ModalContextE v d :=
  ModalContextE.ofFinset (@Finset.filter (DCFMinterm v d) (fun μ ↦ μ.toFormula.neg ∉ S)
    (fun _ ↦ Classical.propDecidable _) Finset.univ)
lemma cmm_def (v d : ℕ) (S : ClassicalModalLogic ℕ) :
    cmm v d S = ModalContextE.ofFinset (@Finset.filter (DCFMinterm v d)
      (fun μ ↦ μ.toFormula.neg ∉ S) (fun _ ↦ Classical.propDecidable _) Finset.univ) := by rfl

/-- Consistent-minterm characterization: `μ ∈ (cmm v d S).toFinset` iff `μ.toFormula.neg ∉ S`. -/
@[simp, grind =] theorem mem_toFinset_cmm_iff {v d : ℕ} {S : ClassicalModalLogic ℕ}
    {μ : DCFMinterm v d} : μ ∈ (cmm v d S).toFinset ↔ μ.toFormula.neg ∉ S := by
  rw [cmm_def, ModalContextE.toFinset_ofFinset,
    @Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _) _]
  exact and_iff_right (Finset.mem_univ μ)

private lemma notMem_neg_toFormula_iff_exists_canon {v d : ℕ} {S : ClassicalModalLogic ℕ}
    {μ : DCFMinterm v d} : μ.toFormula.neg ∉ S ↔
      ∃ w : {Γ : Set (ModalFormula ℕ) // ClassicalModalLogic.IsMaxConsistent S Γ},
        evalMinterm (v := v) d (ClassicalModalLogic.canonNbhd S)
          (ClassicalModalLogic.canonVal S) w = μ := by
  rw [ClassicalModalLogic.mem_iff_smValidInModel_canon, ModalFormula.smValidInModel_iff]
  simp only [ModalFormula.smSatisfies_neg, smSatisfies_dcfMinterm_toFormula]; push Not; rfl

/-- The canonical DCF representative `x.rep` of $x \in \mathbf{E}[v, d]$ is a theorem of `S` iff
`cmm v d S ≤ x`. -/
theorem rep_mem_iff_cmm_le {v d : ℕ} {S : ClassicalModalLogic ℕ} {x : ModalContextE v d} :
    x.rep ∈ S ↔ cmm v d S ≤ x := by
  rw [ModalContextE.rep_def, ClassicalModalLogic.mem_iff_smValidInModel_canon,
    ModalFormula.smValidInModel_iff, ModalContextE.le_iff_toFinset_subset, Finset.subset_iff]
  simp only [smSatisfies_dcfMinmatrixFormula, mem_toFinset_cmm_iff,
    notMem_neg_toFormula_iff_exists_canon]
  exact ⟨fun h _ ⟨w, hw⟩ ↦ hw ▸ h w, fun h w ↦ h ⟨w, rfl⟩⟩

/-- For every context $(v, d)$ and classical modal logic `S`, `(cmm v d S).rep ∈ S`. -/
theorem cmm_rep_mem {v d : ℕ} (S : ClassicalModalLogic ℕ) : (cmm v d S).rep ∈ S :=
  rep_mem_iff_cmm_le.mpr le_rfl
/-- Formula $\varphi \in \mathcal{F}(v, d)$ belongs to `S` iff `cmm v d S ≤ ofFormula φ hφ`. -/
theorem mem_iff_cmm_le {v d : ℕ} {S : ClassicalModalLogic ℕ} {φ : ModalFormula ℕ}
    (hφ : InContext v d φ) : φ ∈ S ↔ cmm v d S ≤ ModalContextE.ofFormula φ hφ := by
  rw [ModalContextE.mem_logic_iff_rep_mem S hφ, rep_mem_iff_cmm_le]
/-- Infimum presentation: `cmm v d S = sInf {x : ModalContextE v d | x.rep ∈ S}`. -/
theorem cmm_eq_sInf {v d : ℕ} (S : ClassicalModalLogic ℕ) :
    cmm v d S = sInf {x : ModalContextE v d | x.rep ∈ S} :=
  le_antisymm (le_sInf fun _ hx ↦ rep_mem_iff_cmm_le.mp hx) (sInf_le (cmm_rep_mem S))

/-- The characteristic minmatrix of minimal classical modal logic $\mathbf{E}$ (`⊥`) is `⊤`. -/
@[simp] theorem cmm_bot (v d : ℕ) : cmm v d ⊥ = ⊤ := by
  ext μ; rw [mem_toFinset_cmm_iff, ModalContextE.toFinset_top]
  simp only [Finset.mem_univ, iff_true]; intro hmem
  have hval := ModalFormula.smValid_iff.mp (ClassicalModalLogic.mem_bot_iff_smValid.mp hmem)
    (GradedWorld v d) (gradedNbhd v d) (gradedVal v d) ⟨⟨d, Nat.lt_succ_self d⟩, μ⟩
  exact (ModalFormula.smSatisfies_neg.mp hval) (exists_smSatisfies_dcfMinterm μ)

/-- The characteristic minmatrix of the inconsistent logic $\mathbf{F}$ (`⊤`) is `⊥`. -/
@[simp] theorem cmm_top (v d : ℕ) : cmm v d ⊤ = ⊥ := by
  ext μ; simp [mem_toFinset_cmm_iff, ClassicalModalLogic.mem_top]
/-- Taking the characteristic minmatrix in context $(v, d)$ is antitone in the logic. -/
theorem cmm_antitone (v d : ℕ) : Antitone (cmm v d) := by
  intro S₁ S₂ h μ hμ; rw [mem_toFinset_cmm_iff] at hμ ⊢; exact fun hmem ↦ hμ (h hmem)
/-- The CMM of $S_1 \sqcap S_2$ equals the join of their CMMs in `ModalContextE v d`. -/
theorem cmm_inf (v d : ℕ) (S₁ S₂ : ClassicalModalLogic ℕ) :
    cmm v d (S₁ ⊓ S₂) = cmm v d S₁ ⊔ cmm v d S₂ := by
  classical ext μ
  simp only [mem_toFinset_cmm_iff, ClassicalModalLogic.mem_inf, not_and_or,
    ModalContextE.toFinset_sup, Finset.mem_union]
/-- The CMM of $S_1 \sqcup S_2$ is bounded above by the meet of their CMMs. -/
theorem cmm_sup_le (v d : ℕ) (S₁ S₂ : ClassicalModalLogic ℕ) :
    cmm v d (S₁ ⊔ S₂) ≤ cmm v d S₁ ⊓ cmm v d S₂ :=
  le_inf (cmm_antitone v d le_sup_left) (cmm_antitone v d le_sup_right)

/-- Promoting `cmm v d S` to level $d + 1$ always includes `cmm v (d + 1) S`. -/
theorem cmm_succ_le_promote (v d : ℕ) (S : ClassicalModalLogic ℕ) :
    cmm v (d + 1) S ≤ (cmm v d S).promote := by
  have hctx := (cmm v d S).rep_inContext.mono le_rfl (Nat.le_succ d)
  have hle := (mem_iff_cmm_le hctx).mp (cmm_rep_mem S)
  rwa [← ModalContextE.promote_ofFormula _ (cmm v d S).rep_inContext,
    ModalContextE.ofFormula_rep] at hle

/-- Two classical modal logics coincide iff they have equal CMMs in every modal context $(v, d)$. -/
theorem ext_cmm {S₁ S₂ : ClassicalModalLogic ℕ}
    (h : ∀ v d : ℕ, cmm v d S₁ = cmm v d S₂) : S₁ = S₂ := by
  refine ClassicalModalLogic.ext_mem fun φ ↦ ?_
  obtain ⟨v, d, hφ⟩ := exists_inContext φ; rw [mem_iff_cmm_le hφ, mem_iff_cmm_le hφ, h v d]

namespace ModalContextE

/-- A modal context element $\xi \in \mathbf{E}[v, d]$ is a *Characteristic Minmatrix* (CMM) if it
is the context-$(v, d)$ CMM of some classical modal logic over $\mathbb{N}$. -/
def IsCMM (v d : ℕ) (ξ : ModalContextE v d) : Prop := ∃ S : ClassicalModalLogic ℕ, cmm v d S = ξ
lemma isCMM_def (v d : ℕ) (ξ : ModalContextE v d) :
    ξ.IsCMM v d = ∃ S : ClassicalModalLogic ℕ, cmm v d S = ξ := by rfl
@[grind =] theorem isCMM_iff {v d : ℕ} {ξ : ModalContextE v d} :
    ξ.IsCMM v d ↔ ∃ S : ClassicalModalLogic ℕ, cmm v d S = ξ := Iff.rfl
/-- Top `⊤` is a CMM in every modal context $(v, d)$. -/
@[simp] theorem isCMM_top (v d : ℕ) : (⊤ : ModalContextE v d).IsCMM v d := ⟨⊥, cmm_bot v d⟩
/-- Bottom `⊥` is a CMM in every modal context $(v, d)$. -/
@[simp] theorem isCMM_bot (v d : ℕ) : (⊥ : ModalContextE v d).IsCMM v d := ⟨⊤, cmm_top v d⟩
/-- For every logic `S` and context $(v, d)$, `cmm v d S` satisfies `IsCMM`. -/
theorem isCMM_cmm (v d : ℕ) (S : ClassicalModalLogic ℕ) : (cmm v d S).IsCMM v d := ⟨S, rfl⟩

/-- The $\mathbf{E}[v, d]$ axiomatic system $\mathbf{E} \oplus \{\xi.\mathrm{rep}\}$ associated to
$\xi \in \mathbf{E}[v, d]$. -/
noncomputable def logicOf (v d : ℕ) (ξ : ModalContextE v d) : ClassicalModalLogic ℕ :=
  ClassicalModalLogic.extend {ξ.rep}
lemma logicOf_def (v d : ℕ) (ξ : ModalContextE v d) :
    ξ.logicOf v d = ClassicalModalLogic.extend {ξ.rep} := by rfl
/-- Antitone Galois adjunction: `ξ.logicOf v d ≤ S ↔ cmm v d S ≤ ξ`. -/
theorem logicOf_le_iff {v d : ℕ} {ξ : ModalContextE v d} {S : ClassicalModalLogic ℕ} :
    ξ.logicOf v d ≤ S ↔ cmm v d S ≤ ξ := by
  rw [logicOf_def, ClassicalModalLogic.extend_le_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    rep_mem_iff_cmm_le]
/-- The CMM of `ξ.logicOf v d` is always bounded above by `ξ`. -/
theorem cmm_logicOf_le {v d : ℕ} (ξ : ModalContextE v d) : cmm v d (ξ.logicOf v d) ≤ ξ :=
  logicOf_le_iff.mp le_rfl

/-- An element $\xi \in \mathbf{E}[v, d]$ is a CMM iff `cmm v d (ξ.logicOf v d) = ξ`. -/
theorem isCMM_iff_cmm_logicOf_eq {v d : ℕ} {ξ : ModalContextE v d} :
    ξ.IsCMM v d ↔ cmm v d (ξ.logicOf v d) = ξ := by
  refine ⟨?_, fun h ↦ ⟨ξ.logicOf v d, h⟩⟩; rintro ⟨S, rfl⟩
  exact le_antisymm (cmm_logicOf_le _) (cmm_antitone v d (logicOf_le_iff.mpr le_rfl))
/-- If `ξ` is a CMM in context $(v, d)$, then `cmm v d (ξ.logicOf v d) = ξ`. -/
theorem IsCMM.cmm_logicOf_eq {v d : ℕ} {ξ : ModalContextE v d} (hξ : ξ.IsCMM v d) :
    cmm v d (ξ.logicOf v d) = ξ := isCMM_iff_cmm_logicOf_eq.mp hξ
/-- For any CMM `ξ` in context $(v, d)$, `ξ.logicOf v d` is the weakest classical modal logic whose
context-$(v, d)$ CMM equals `ξ`. -/
theorem IsCMM.isLeast_logicOf {v d : ℕ} {ξ : ModalContextE v d} (hξ : ξ.IsCMM v d) :
    IsLeast {S : ClassicalModalLogic ℕ | cmm v d S = ξ} (ξ.logicOf v d) :=
  ⟨hξ.cmm_logicOf_eq, fun _ hS ↦ logicOf_le_iff.mpr hS.le⟩
/-- Binary join of two CMMs in `ModalContextE v d` is again a CMM. -/
theorem IsCMM.sup {v d : ℕ} {ξ₁ ξ₂ : ModalContextE v d} (h₁ : ξ₁.IsCMM v d)
    (h₂ : ξ₂.IsCMM v d) : (ξ₁ ⊔ ξ₂).IsCMM v d := by
  obtain ⟨S₁, rfl⟩ := h₁; obtain ⟨S₂, rfl⟩ := h₂; exact ⟨S₁ ⊓ S₂, cmm_inf v d S₁ S₂⟩

/-- Every finite supremum of CMMs in `ModalContextE v d` is a CMM. -/
theorem isCMM_finset_sup {v d : ℕ} {α : Type*} (s : Finset α) (f : α → ModalContextE v d)
    (hf : ∀ a ∈ s, (f a).IsCMM v d) : (s.sup f).IsCMM v d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    exact (hf a (Finset.mem_insert_self a s)).sup
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma isPropTautology_bindVar_toFormula_zero {v : ℕ} (μ : DCFMinterm v 0) :
    let σ : ℕ → ModalFormula ℕ := fun k ↦
      if hk : k < v then (if μ.vars ⟨k, hk⟩ then .top else .bot) else .top
    ((μ.toFormula.neg.bindVar σ).imp .bot).IsPropTautology := by
  intro σ; refine ModalFormula.isPropTautology_iff.mpr fun vVar vBox vDia ↦ ?_
  have hconj : ∀ l : List (Fin v),
      ((ModalFormula.conjList (l.map fun k : Fin v ↦
        if μ.vars k then ModalFormula.var k.val else (ModalFormula.var k.val).neg)).bindVar
          σ).evalProp vVar vBox vDia = true := by
    intro l; induction l with
    | nil => simp
    | cons k tl ih =>
      have hk : σ k.val = if μ.vars k then .top else .bot := by simp [σ, k.isLt]
      rw [List.map_cons, ModalFormula.conjList_cons, ModalFormula.bindVar_and,
        ModalFormula.evalProp_and, ih, Bool.and_true]
      rcases hμ : μ.vars k with _ | _ <;> (rw [hμ] at hk; simp [hk])
  have hμt := hconj (Finset.univ : Finset (Fin v)).toList
  rw [← DCFMinterm.toFormula_zero] at hμt; simp [hμt]

/-- At modal degree $0$, the only CMMs in `ModalContextE v 0` are `⊥` and `⊤`. -/
theorem isCMM_zero_iff {v : ℕ} {ξ : ModalContextE v 0} : ξ.IsCMM v 0 ↔ ξ = ⊥ ∨ ξ = ⊤ := by
  refine ⟨fun ⟨S, hS⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  by_cases htop : ξ = ⊤
  · exact Or.inr htop
  · refine Or.inl ?_
    have hne : ¬ ∀ μ : DCFMinterm v 0, μ ∈ ξ.toFinset := fun hall ↦
      htop (ext ((Finset.eq_univ_iff_forall.mpr hall).trans (toFinset_top v 0).symm))
    push Not at hne; obtain ⟨μ, hμ⟩ := hne; rw [← hS, mem_toFinset_cmm_iff, not_not] at hμ
    let σ : ℕ → ModalFormula ℕ := fun k ↦
      if hk : k < v then (if μ.vars ⟨k, hk⟩ then .top else .bot) else .top
    have hbot := S.mp (S.prop_taut (isPropTautology_bindVar_toFormula_zero μ)) (S.subst σ hμ)
    rw [← hS, ClassicalModalLogic.bot_mem_iff_eq_top.mp hbot, cmm_top]

end ModalContextE

/-- Any classical modal logic generated over $\mathbf{E}$ by a finite set `s` of formulas in
$\mathcal{F}(v, d)$ coincides with the $\mathbf{E}[v, d]$ system of its context-$(v, d)$ CMM. -/
theorem cmm_logicOf_eq_extend_of_forall_inContext {v d : ℕ} {s : Finset (ModalFormula ℕ)}
    (hs : ∀ φ ∈ s, InContext v d φ) :
    (cmm v d (ClassicalModalLogic.extend (s : Set (ModalFormula ℕ)))).logicOf v d =
      ClassicalModalLogic.extend (s : Set (ModalFormula ℕ)) := by
  refine le_antisymm (ModalContextE.logicOf_le_iff.mpr le_rfl)
    (ClassicalModalLogic.extend_le_iff.mpr fun φ hφs ↦ ?_)
  have hφ : InContext v d φ := hs φ (Finset.mem_coe.mp hφs)
  exact (mem_iff_cmm_le hφ).mpr ((ModalContextE.cmm_logicOf_le _).trans
    ((mem_iff_cmm_le hφ).mp (ClassicalModalLogic.subset_extend _ hφs)))

/-- Every finitely axiomatizable classical modal logic `ClassicalModalLogic.extend ↑s` is the
$\mathbf{E}[v, d]$ system of its CMM in some modal context $(v, d)$. -/
theorem exists_cmm_logicOf_eq_extend_finset (s : Finset (ModalFormula ℕ)) :
    ∃ v d : ℕ, (cmm v d (ClassicalModalLogic.extend (s : Set (ModalFormula ℕ)))).logicOf v d =
      ClassicalModalLogic.extend (s : Set (ModalFormula ℕ)) := by
  obtain ⟨v, d, hvd⟩ := exists_inContext (ModalFormula.conjList s.toList)
  exact ⟨v, d, cmm_logicOf_eq_extend_of_forall_inContext fun φ hφ ↦
    (inContext_conjList.mp hvd) φ (Finset.mem_toList.mpr hφ)⟩

/-- A classical modal logic `S` is finitely axiomatizable over $\mathbf{E}$ if and only if it
coincides with the $\mathbf{E}[v, d]$ system `(cmm v d S).logicOf v d` in some context $(v, d)$. -/
theorem exists_finset_extend_iff_exists_cmm_logicOf_eq {S : ClassicalModalLogic ℕ} :
    (∃ s : Finset (ModalFormula ℕ), S = ClassicalModalLogic.extend (s : Set (ModalFormula ℕ))) ↔
      ∃ v d : ℕ, (cmm v d S).logicOf v d = S := by
  refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ exists_cmm_logicOf_eq_extend_finset s, fun ⟨v, d, hS⟩ ↦ ?_⟩
  refine ⟨{(cmm v d S).rep}, ?_⟩
  rw [Finset.coe_singleton, ← ModalContextE.logicOf_def, hS]

/-- Carrier $\mathbf{E}\llbracket v, d \rrbracket$ of Characteristic Minmatrices in context
$(v, d)$. -/
@[expose] def ContextCMM (v d : ℕ) : Type := {ξ : ModalContextE v d // ξ.IsCMM v d}
lemma contextCMM_def (v d : ℕ) : ContextCMM v d = {ξ : ModalContextE v d // ξ.IsCMM v d} := by rfl

namespace ContextCMM

/-- Extensionality for `ContextCMM v d` via the underlying `ModalContextE v d` element. -/
@[ext] theorem ext {v d : ℕ} {a b : ContextCMM v d} (h : a.val = b.val) : a = b := Subtype.ext h
/-- Decidable equality instance on `ContextCMM v d`. -/
instance instDecidableEq (v d : ℕ) : DecidableEq (ContextCMM v d) :=
  inferInstanceAs (DecidableEq {ξ : ModalContextE v d // ξ.IsCMM v d})
/-- Finite enumeration instance on `ContextCMM v d`. -/
noncomputable instance instFintype (v d : ℕ) : Fintype (ContextCMM v d) := by
  classical exact Subtype.fintype (fun ξ : ModalContextE v d ↦ ξ.IsCMM v d)
/-- Partial order on `ContextCMM v d` induced by inclusion in `ModalContextE v d`. -/
instance instPartialOrder (v d : ℕ) : PartialOrder (ContextCMM v d) :=
  inferInstanceAs (PartialOrder {ξ : ModalContextE v d // ξ.IsCMM v d})

@[simp, grind =] theorem val_le_val {v d : ℕ} {a b : ContextCMM v d} :
    a.val ≤ b.val ↔ a ≤ b := Iff.rfl
@[simp, grind =] theorem val_lt_val {v d : ℕ} {a b : ContextCMM v d} :
    a.val < b.val ↔ a < b := Iff.rfl

/-- Bounded order on `ContextCMM v d` with `⊤` ($\llbracket \mathbf{E} \rrbracket$) and `⊥`
($\llbracket \mathbf{F} \rrbracket$). -/
instance instBoundedOrder (v d : ℕ) : BoundedOrder (ContextCMM v d) where
  top := ⟨⊤, ModalContextE.isCMM_top v d⟩
  le_top _ := val_le_val.mp le_top
  bot := ⟨⊥, ModalContextE.isCMM_bot v d⟩
  bot_le _ := val_le_val.mp bot_le

/-- Default CMM `⊤` in `ContextCMM v d`. -/
instance instInhabited (v d : ℕ) : Inhabited (ContextCMM v d) := ⟨⊤⟩
@[simp] theorem val_top (v d : ℕ) : (⊤ : ContextCMM v d).val = ⊤ := by rfl
@[simp] theorem val_bot (v d : ℕ) : (⊥ : ContextCMM v d).val = ⊥ := by rfl

/-- Lattice structure on `ContextCMM v d`: join is union in `ModalContextE v d`, while meet is
`cmm v d (a.val.logicOf v d ⊔ b.val.logicOf v d)`. -/
noncomputable instance instLattice (v d : ℕ) : Lattice (ContextCMM v d) where
  __ := instPartialOrder v d
  sup a b := ⟨a.val ⊔ b.val, a.prop.sup b.prop⟩
  le_sup_left _ _ := val_le_val.mp le_sup_left
  le_sup_right _ _ := val_le_val.mp le_sup_right
  sup_le _ _ _ h₁ h₂ := val_le_val.mp (sup_le h₁ h₂)
  inf a b := ⟨cmm v d (a.val.logicOf v d ⊔ b.val.logicOf v d), ModalContextE.isCMM_cmm v d _⟩
  inf_le_left a b := val_le_val.mp
    ((cmm_antitone v d le_sup_left).trans (ModalContextE.cmm_logicOf_le a.val))
  inf_le_right a b := val_le_val.mp
    ((cmm_antitone v d le_sup_right).trans (ModalContextE.cmm_logicOf_le b.val))
  le_inf c a b hca hcb := val_le_val.mp <| by
    have ha : a.val.logicOf v d ≤ c.val.logicOf v d :=
      ModalContextE.logicOf_le_iff.mpr (c.prop.cmm_logicOf_eq.symm ▸ val_le_val.mpr hca)
    have hb : b.val.logicOf v d ≤ c.val.logicOf v d :=
      ModalContextE.logicOf_le_iff.mpr (c.prop.cmm_logicOf_eq.symm ▸ val_le_val.mpr hcb)
    exact c.prop.cmm_logicOf_eq ▸ cmm_antitone v d (sup_le ha hb)

/-- Complete lattice structure on the finite bounded lattice `ContextCMM v d`. -/
noncomputable instance instCompleteLattice (v d : ℕ) : CompleteLattice (ContextCMM v d) :=
  Fintype.toCompleteLattice (ContextCMM v d)
/-- The join of two CMMs in `ContextCMM v d` equals their Boolean join in `ModalContextE v d`. -/
@[simp] theorem val_sup {v d : ℕ} (a b : ContextCMM v d) : (a ⊔ b).val = a.val ⊔ b.val := by rfl
/-- The meet of two CMMs in `ContextCMM v d` equals the CMM of the join of their logics. -/
@[simp] theorem val_inf {v d : ℕ} (a b : ContextCMM v d) :
    (a ⊓ b).val = cmm v d (a.val.logicOf v d ⊔ b.val.logicOf v d) := by rfl
/-- The meet of two CMMs in `ContextCMM v d` is bounded above by their Boolean meet. -/
theorem val_inf_le {v d : ℕ} (a b : ContextCMM v d) : (a ⊓ b).val ≤ a.val ⊓ b.val :=
  le_inf (val_le_val.mpr inf_le_left) (val_le_val.mpr inf_le_right)

private def collapseWitnessNbhd₁ : Bool → Set (Set Bool)
  | false => {Set.univ, {true}}
  | true => {∅, Set.univ}
private lemma collapseWitnessNbhd₁_false : collapseWitnessNbhd₁ false = {Set.univ, {true}} := rfl
private lemma collapseWitnessNbhd₁_true : collapseWitnessNbhd₁ true = {∅, Set.univ} := rfl
private def collapseWitnessNbhd₂ : Bool → Set (Set Bool)
  | false => {Set.univ, {true}}
  | true => Set.univ
private lemma collapseWitnessNbhd₂_false : collapseWitnessNbhd₂ false = {Set.univ, {true}} := rfl
private lemma collapseWitnessNbhd₂_true : collapseWitnessNbhd₂ true = Set.univ := rfl

private lemma smTruthSet_dia_top_of_collapseWitness {N : Bool → Set (Set Bool)}
    (hf : N false = {Set.univ, {true}}) (ht : ∅ ∈ N true) (V : ℕ → Set Bool) :
    (ModalFormula.top : ModalFormula ℕ).dia.smTruthSet N V = {false} := by
  ext w; rw [← ModalFormula.smSatisfies_iff, ModalFormula.smSatisfies_dia,
    ModalFormula.smTruthSet_top]; cases w
  · simp only [Set.compl_univ, Set.mem_singleton_iff, iff_true, hf, Set.mem_insert_iff, not_or]
    exact ⟨Set.empty_ne_univ, fun h ↦ Set.notMem_empty true (h ▸ rfl)⟩
  · simp only [Set.compl_univ, Set.mem_singleton_iff, Bool.true_eq_false, iff_false, not_not]
    exact ht

private lemma compl_singleton_false_bool : ({false} : Set Bool)ᶜ = {true} := by
  ext b; cases b <;> simp

private lemma valid_collapseWitness₁ :
    ((ModalFormula.top : ModalFormula ℕ).dia.or
      (ModalFormula.top : ModalFormula ℕ).dia.dia).SmValidOnFrame collapseWitnessNbhd₁ := by
  refine ModalFormula.smValidOnFrame_iff.mpr fun V w ↦ ?_
  rw [ModalFormula.smSatisfies_or]
  have hts := smTruthSet_dia_top_of_collapseWitness (N := collapseWitnessNbhd₁)
    collapseWitnessNbhd₁_false (by rw [collapseWitnessNbhd₁_true]; exact Set.mem_insert _ _) V
  cases w
  · exact Or.inl (by rw [ModalFormula.smSatisfies_iff, hts]; rfl)
  · refine Or.inr ?_
    rw [ModalFormula.smSatisfies_dia, hts, compl_singleton_false_bool, collapseWitnessNbhd₁_true]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun hEq ↦ Set.notMem_empty true (hEq ▸ rfl), fun hEq ↦ ?_⟩
    have hf : false ∈ (Set.univ : Set Bool) := trivial; rw [← hEq] at hf; exact Bool.noConfusion hf

private lemma valid_collapseWitness₂ :
    (ModalFormula.top : ModalFormula ℕ).dia.dia.neg.SmValidOnFrame collapseWitnessNbhd₂ := by
  refine ModalFormula.smValidOnFrame_iff.mpr fun V w ↦ ?_
  rw [ModalFormula.smSatisfies_neg, ModalFormula.smSatisfies_dia,
    smTruthSet_dia_top_of_collapseWitness (N := collapseWitnessNbhd₂)
      collapseWitnessNbhd₂_false (by rw [collapseWitnessNbhd₂_true]; trivial) V,
    compl_singleton_false_bool]
  cases w <;> simp [collapseWitnessNbhd₂_false, collapseWitnessNbhd₂_true]

private lemma evalMinterm_two_collapseWitness_eq :
    evalMinterm (v := 0) 2 collapseWitnessNbhd₁ (fun _ ↦ ∅) false =
      evalMinterm (v := 0) 2 collapseWitnessNbhd₂ (fun _ ↦ ∅) false := by
  have heval0 : ∀ (N₁ N₂ : Bool → Set (Set Bool)) (x y : Bool),
      evalMinterm (v := 0) 0 N₁ (fun _ ↦ ∅) x = evalMinterm (v := 0) 0 N₂ (fun _ ↦ ∅) y :=
    fun _ _ _ _ ↦ DCFMinterm.ext_zero fun k ↦ Fin.elim0 k
  have heval1 : ∀ u : Bool, evalMinterm (v := 0) 1 collapseWitnessNbhd₁ (fun _ ↦ ∅) u =
      evalMinterm (v := 0) 1 collapseWitnessNbhd₂ (fun _ ↦ ∅) u := fun u ↦ by
    refine DCFMinterm.ext_succ (funext fun k ↦ Fin.elim0 k) (funext fun Ψ ↦ ?_)
    rw [Bool.eq_iff_iff, modals_evalMinterm_eq_true_iff, modals_evalMinterm_eq_true_iff]
    have hset0 : {x : Bool | evalMinterm (v := 0) 0 collapseWitnessNbhd₁ (fun _ ↦ ∅) x ∈ Ψ} =
        {x : Bool | evalMinterm (v := 0) 0 collapseWitnessNbhd₂ (fun _ ↦ ∅) x ∈ Ψ} := by
      ext x; simp only [Set.mem_ofPred_eq, heval0 collapseWitnessNbhd₁ collapseWitnessNbhd₂ x x]
    rw [hset0]
    have hs : {x : Bool | evalMinterm (v := 0) 0 collapseWitnessNbhd₂ (fun _ ↦ ∅) x ∈ Ψ} =
        Set.univ ∨ {x : Bool | evalMinterm (v := 0) 0 collapseWitnessNbhd₂ (fun _ ↦ ∅) x ∈ Ψ} =
          ∅ := by
      by_cases hΨ : evalMinterm (v := 0) 0 collapseWitnessNbhd₂ (fun _ ↦ ∅) false ∈ Ψ
      · exact Or.inl (Set.eq_univ_of_forall fun x ↦ by
          rw [Set.mem_ofPred_eq, heval0 _ _ x false]; exact hΨ)
      · exact Or.inr (Set.eq_empty_of_forall_notMem fun x hx ↦ hΨ (by
          rw [Set.mem_ofPred_eq] at hx; rwa [← heval0 _ _ x false]))
    rcases hs with hs | hs <;> (rw [hs]; cases u <;>
      simp [collapseWitnessNbhd₁_false, collapseWitnessNbhd₁_true,
        collapseWitnessNbhd₂_false, collapseWitnessNbhd₂_true])
  refine DCFMinterm.ext_succ (funext fun k ↦ Fin.elim0 k) (funext fun Ψ ↦ ?_)
  rw [Bool.eq_iff_iff, modals_evalMinterm_eq_true_iff, modals_evalMinterm_eq_true_iff]
  have hset1 : {u : Bool | evalMinterm (v := 0) 1 collapseWitnessNbhd₁ (fun _ ↦ ∅) u ∈ Ψ} =
      {u : Bool | evalMinterm (v := 0) 1 collapseWitnessNbhd₂ (fun _ ↦ ∅) u ∈ Ψ} := by
    ext u; simp only [Set.mem_ofPred_eq, heval1 u]
  rw [hset1, collapseWitnessNbhd₁_false, collapseWitnessNbhd₂_false]

/-- Strictness witness for CMM infima in context $(0, 2)$: there exist two CMMs
$a, b \in \mathbf{E}\llbracket 0, 2 \rrbracket$ with `(a ⊓ b).val < a.val ⊓ b.val`. -/
theorem exists_val_inf_lt : ∃ a b : ContextCMM 0 2, (a ⊓ b).val < a.val ⊓ b.val := by
  let φ₁ : ModalFormula ℕ := (ModalFormula.top.dia).or (ModalFormula.top.dia.dia)
  let φ₂ : ModalFormula ℕ := ModalFormula.top.dia.dia.neg
  have hφ₁ : InContext 0 2 φ₁ :=
    (((inContext_top 0 0).dia).mono le_rfl (Nat.le_succ 1)).or ((inContext_top 0 0).dia.dia)
  have hφ₂ : InContext 0 2 φ₂ := ((inContext_top 0 0).dia.dia).neg
  let S₁ : ClassicalModalLogic ℕ := ClassicalModalLogic.extend {φ₁}
  let S₂ : ClassicalModalLogic ℕ := ClassicalModalLogic.extend {φ₂}
  let a : ContextCMM 0 2 := ⟨cmm 0 2 S₁, ModalContextE.isCMM_cmm 0 2 S₁⟩
  let b : ContextCMM 0 2 := ⟨cmm 0 2 S₂, ModalContextE.isCMM_cmm 0 2 S₂⟩
  refine ⟨a, b, lt_of_le_of_ne (val_inf_le a b) ?_⟩
  let L := a.val.logicOf 0 2 ⊔ b.val.logicOf 0 2
  have hφ₁L : φ₁ ∈ L := (le_sup_left : a.val.logicOf 0 2 ≤ L)
    ((mem_iff_cmm_le hφ₁).mpr ((ModalContextE.cmm_logicOf_le a.val).trans
      ((mem_iff_cmm_le hφ₁).mp (ClassicalModalLogic.subset_extend {φ₁} rfl))))
  have hφ₂L : φ₂ ∈ L := (le_sup_right : b.val.logicOf 0 2 ≤ L)
    ((mem_iff_cmm_le hφ₂).mpr ((ModalContextE.cmm_logicOf_le b.val).trans
      ((mem_iff_cmm_le hφ₂).mp (ClassicalModalLogic.subset_extend {φ₂} rfl))))
  have hdiaL : (ModalFormula.top : ModalFormula ℕ).dia ∈ L := by
    refine L.mp (L.mp (L.prop_taut (ModalFormula.isPropTautology_iff.mpr
      fun vVar vBox vDia ↦ ?_)) hφ₁L) hφ₂L
    simp only [φ₁, φ₂]; simp; cases vDia .top <;> cases vDia (ModalFormula.top.dia) <;> simp
  have hbiffL : ((ModalFormula.top : ModalFormula ℕ).dia.biff .top) ∈ L :=
    L.mp (L.prop_taut (ModalFormula.isPropTautology_iff.mpr fun _ _ _ ↦ by simp)) hdiaL
  have hddL : (ModalFormula.top : ModalFormula ℕ).dia.dia ∈ L := by
    refine L.mp (L.mp (L.prop_taut (ModalFormula.isPropTautology_iff.mpr
      fun vVar vBox vDia ↦ ?_)) (L.re_dia hbiffL)) hdiaL
    simp; cases vDia (ModalFormula.top.dia) <;> cases vDia .top <;> simp
  have hbotL : ModalFormula.bot ∈ L := L.mp (L.mp (L.prop_taut
    (ModalFormula.isPropTautology_iff.mpr fun _ _ _ ↦ by simp [φ₂])) hddL) hφ₂L
  have hinf_bot : (a ⊓ b).val = ⊥ := by
    rw [val_inf, show a.val.logicOf 0 2 ⊔ b.val.logicOf 0 2 = L from rfl,
      ClassicalModalLogic.bot_mem_iff_eq_top.mp hbotL, cmm_top]
  rw [hinf_bot]; intro hEq
  let μ₀ : DCFMinterm 0 2 := evalMinterm (v := 0) 2 collapseWitnessNbhd₁ (fun _ ↦ ∅) false
  have hS₁le : S₁ ≤ ClassicalModalLogic.ofNbhdFrame collapseWitnessNbhd₁ :=
    ClassicalModalLogic.extend_le_iff.mpr (Set.singleton_subset_iff.mpr
      (ClassicalModalLogic.mem_ofNbhdFrame.mpr valid_collapseWitness₁))
  have hS₂le : S₂ ≤ ClassicalModalLogic.ofNbhdFrame collapseWitnessNbhd₂ :=
    ClassicalModalLogic.extend_le_iff.mpr (Set.singleton_subset_iff.mpr
      (ClassicalModalLogic.mem_ofNbhdFrame.mpr valid_collapseWitness₂))
  have hμ₁ : μ₀ ∈ a.val.toFinset := mem_toFinset_cmm_iff.mpr fun hneg ↦
    (ModalFormula.smSatisfies_neg.mp (ModalFormula.smValidOnFrame_iff.mp
      (ClassicalModalLogic.mem_ofNbhdFrame.mp (hS₁le hneg)) (fun _ ↦ ∅) false))
      (smSatisfies_dcfMinterm_toFormula.mpr rfl)
  have hμ₂ : μ₀ ∈ b.val.toFinset := mem_toFinset_cmm_iff.mpr fun hneg ↦
    (ModalFormula.smSatisfies_neg.mp (ModalFormula.smValidOnFrame_iff.mp
      (ClassicalModalLogic.mem_ofNbhdFrame.mp (hS₂le hneg)) (fun _ ↦ ∅) false))
      (smSatisfies_dcfMinterm_toFormula.mpr evalMinterm_two_collapseWitness_eq.symm)
  have hmem : μ₀ ∈ (a.val ⊓ b.val).toFinset :=
    (ModalContextE.toFinset_inf a.val b.val).symm ▸ Finset.mem_inter.mpr ⟨hμ₁, hμ₂⟩
  rw [← hEq, ModalContextE.toFinset_bot] at hmem; exact Finset.notMem_empty μ₀ hmem

end ContextCMM
end CharacteristicMinmatrices

/-! ### Uniform Substitutions, Level-$0$ Substitution Monoid $\mathcal{S}(v, 0)$, and Action -/

section UniformSubstitutions
universe u

/-- Equiprovability in minimal classical modal logic $\mathbf{E}$ is preserved under simultaneous
variable substitution `ModalFormula.bindVar`. -/
theorem equiv_bot_bindVar_of_equiv_bot {K : Type u} {φ ψ : ModalFormula K}
    (h : (⊥ : ClassicalModalLogic K).Equiv φ ψ) (σ : K → ModalFormula K) :
    (⊥ : ClassicalModalLogic K).Equiv (φ.bindVar σ) (ψ.bindVar σ) :=
  ClassicalModalLogic.equiv_iff.mpr ((⊥ : ClassicalModalLogic K).subst σ
    (ClassicalModalLogic.equiv_iff.mp h))

/-- Mutual inconsistency $\varphi \land \psi \equiv_{\mathbf{E}} \bot$ in minimal classical modal
logic $\mathbf{E}$ is preserved under simultaneous variable substitution `ModalFormula.bindVar`. -/
theorem equiv_bot_and_bindVar {K : Type u} {φ ψ : ModalFormula K}
    (h : (⊥ : ClassicalModalLogic K).Equiv (φ.and ψ) .bot) (σ : K → ModalFormula K) :
    (⊥ : ClassicalModalLogic K).Equiv ((φ.bindVar σ).and (ψ.bindVar σ)) .bot :=
  equiv_bot_bindVar_of_equiv_bot h σ

/-- A level-$0$ (context-preserving) uniform substitution $\sigma \in \mathcal{S}(v, 0)$ in $v$
propositional variables, assigning `σ.coord i : ModalContextE v 0` to each `i : Fin v`. -/
@[ext] structure LevelZeroSubst (v : ℕ) : Type where
  /-- Coordinate assignment mapping each variable `i : Fin v` to `ModalContextE v 0`. -/
  coord : Fin v → ModalContextE v 0

namespace LevelZeroSubst

/-- Equivalence between `LevelZeroSubst v` and `Fin v → ModalContextE v 0`. -/
def equivCoordFun (v : ℕ) : LevelZeroSubst v ≃ (Fin v → ModalContextE v 0) :=
  ⟨coord, fun f ↦ ⟨f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] theorem equivCoordFun_apply {v : ℕ} (σ : LevelZeroSubst v) :
    equivCoordFun v σ = σ.coord := by rfl
@[simp, grind =] theorem equivCoordFun_symm_coord {v : ℕ} (f : Fin v → ModalContextE v 0) :
    ((equivCoordFun v).symm f).coord = f := by rfl
/-- Decidable equality instance on `LevelZeroSubst v`. -/
instance instDecidableEq (v : ℕ) : DecidableEq (LevelZeroSubst v) :=
  fun σ₁ σ₂ ↦ decidable_of_iff (σ₁.coord = σ₂.coord) LevelZeroSubst.ext_iff.symm
/-- Finite enumeration instance on `LevelZeroSubst v`. -/
noncomputable instance instFintype (v : ℕ) : Fintype (LevelZeroSubst v) :=
  Fintype.ofEquiv (Fin v → ModalContextE v 0) (equivCoordFun v).symm
/-- Identity level-$0$ uniform substitution $\varsigma_0 \in \mathcal{S}(v, 0)$. -/
instance instOne (v : ℕ) : One (LevelZeroSubst v) :=
  ⟨⟨fun i ↦ ModalContextE.ofFormula (.var i.val) (InContext.var 0 i.isLt)⟩⟩
/-- Default element `1` of `LevelZeroSubst v`. -/
instance instInhabited (v : ℕ) : Inhabited (LevelZeroSubst v) := ⟨1⟩
lemma one_def (v : ℕ) : (1 : LevelZeroSubst v) =
    ⟨fun i ↦ ModalContextE.ofFormula (.var i.val) (InContext.var 0 i.isLt)⟩ := by rfl
@[simp, grind =] theorem coord_one {v : ℕ} (i : Fin v) : (1 : LevelZeroSubst v).coord i =
    ModalContextE.ofFormula (.var i.val) (InContext.var 0 i.isLt) := by rfl

/-- Syntactic variable substitution `ℕ → ModalFormula ℕ` realizing `σ : LevelZeroSubst v`, sending
$k < v$ to `(σ.coord ⟨k, hk⟩).rep` and fixing $k \ge v$. -/
noncomputable def toSubst {v : ℕ} (σ : LevelZeroSubst v) (k : ℕ) : ModalFormula ℕ :=
  if hk : k < v then (σ.coord ⟨k, hk⟩).rep else .var k
lemma toSubst_def {v : ℕ} (σ : LevelZeroSubst v) (k : ℕ) :
    σ.toSubst k = if hk : k < v then (σ.coord ⟨k, hk⟩).rep else .var k := by rfl
theorem toSubst_of_lt {v : ℕ} (σ : LevelZeroSubst v) {k : ℕ} (hk : k < v) :
    σ.toSubst k = (σ.coord ⟨k, hk⟩).rep := by rw [toSubst_def]; simp [hk]
@[simp, grind =] theorem toSubst_fin {v : ℕ} (σ : LevelZeroSubst v) (i : Fin v) :
    σ.toSubst i.val = (σ.coord i).rep := σ.toSubst_of_lt i.isLt
theorem toSubst_of_ge {v : ℕ} (σ : LevelZeroSubst v) {k : ℕ} (hk : v ≤ k) :
    σ.toSubst k = .var k := by rw [toSubst_def]; simp [Nat.not_lt.mpr hk]
/-- Every coordinate `σ.toSubst k` ($k < v$) belongs to $\mathcal{F}(v, 0)$. -/
theorem toSubst_inContext_zero {v : ℕ} (σ : LevelZeroSubst v) {k : ℕ} (hk : k < v) :
    InContext v 0 (σ.toSubst k) := by rw [σ.toSubst_of_lt hk]; exact (σ.coord ⟨k, hk⟩).rep_inContext
/-- Every formula `σ.toSubst k` ($k \in \mathbb{N}$) has modal depth $0$. -/
@[simp, grind =] theorem modalDepth_toSubst_eq_zero {v : ℕ} (σ : LevelZeroSubst v) (k : ℕ) :
    (σ.toSubst k).modalDepth = 0 := by
  by_cases hk : k < v
  · exact Nat.eq_zero_of_le_zero (inContext_iff.mp (σ.toSubst_inContext_zero hk)).2
  · rw [σ.toSubst_of_ge (Nat.le_of_not_lt hk)]; simp

/-- Dual Boolean endomorphism on level-$0$ DCF minterms induced by `σ : LevelZeroSubst v`. -/
def toEnd {v : ℕ} (σ : LevelZeroSubst v) (ε : DCFMinterm v 0) : DCFMinterm v 0 :=
  DCFMinterm.ofZero (fun i ↦ decide (ε ∈ (σ.coord i).toFinset))
lemma toEnd_def {v : ℕ} (σ : LevelZeroSubst v) (ε : DCFMinterm v 0) :
    σ.toEnd ε = DCFMinterm.ofZero (fun i ↦ decide (ε ∈ (σ.coord i).toFinset)) := by rfl
@[simp, grind =] theorem vars_toEnd {v : ℕ} (σ : LevelZeroSubst v) (ε : DCFMinterm v 0)
    (i : Fin v) : (σ.toEnd ε).vars i = decide (ε ∈ (σ.coord i).toFinset) := by
  rw [toEnd_def, DCFMinterm.vars_ofZero]

end LevelZeroSubst

/-- Simultaneous substitution along `σ.toSubst` preserves membership in $\mathcal{F}(v, d)$. -/
theorem InContext.bindVar_toSubst {v d : ℕ} {φ : ModalFormula ℕ}
    (hφ : InContext v d φ) (σ : LevelZeroSubst v) : InContext v d (φ.bindVar σ.toSubst) :=
  hφ.bindVar fun _ hk ↦ σ.toSubst_inContext_zero hk

namespace DCFMinterm

/-- Recursive contravariant pullback of DCF minterms at modal degree $d$ along `σ`. -/
def preimageSubst {v : ℕ} (σ : LevelZeroSubst v) : {d : ℕ} → DCFMinterm v d → DCFMinterm v d
  | 0, ε => σ.toEnd ε
  | d + 1, ν => mkSucc (σ.toEnd (ofZero ν.vars)).vars
      (fun Φ ↦ ν.modals (Finset.univ.filter fun τ : DCFMinterm v d ↦ preimageSubst σ τ ∈ Φ))
@[simp, grind =] theorem preimageSubst_zero {v : ℕ} (σ : LevelZeroSubst v) (ε : DCFMinterm v 0) :
    ε.preimageSubst σ = σ.toEnd ε := by rfl
theorem preimageSubst_succ {v d : ℕ} (σ : LevelZeroSubst v) (ν : DCFMinterm v (d + 1)) :
    ν.preimageSubst σ = mkSucc (σ.toEnd (ofZero ν.vars)).vars
      (fun Φ ↦ ν.modals (Finset.univ.filter fun τ : DCFMinterm v d ↦ τ.preimageSubst σ ∈ Φ)) := by
  rfl
@[simp, grind =] theorem vars_preimageSubst {v d : ℕ} (σ : LevelZeroSubst v)
    (ν : DCFMinterm v d) : (ν.preimageSubst σ).vars = (σ.toEnd (ofZero ν.vars)).vars := by
  cases d with
  | zero =>
    rw [preimageSubst_zero, show ofZero ν.vars = ν from ext_zero fun _ ↦ by rw [vars_ofZero]]
  | succ _ => rw [preimageSubst_succ, vars_mkSucc]
@[simp, grind =] theorem modals_preimageSubst {v d : ℕ} (σ : LevelZeroSubst v)
    (ν : DCFMinterm v (d + 1)) (Φ : Finset (DCFMinterm v d)) :
    (ν.preimageSubst σ).modals Φ =
      ν.modals (Finset.univ.filter fun τ : DCFMinterm v d ↦ τ.preimageSubst σ ∈ Φ) := by
  rw [preimageSubst_succ, modals_mkSucc]

end DCFMinterm

/-- Semantic pullback formula for `evalMinterm` under `LevelZeroSubst.toSubst`. -/
theorem evalMinterm_toSubst {v d : ℕ} (σ : LevelZeroSubst v) {W : Type*}
    (N : W → Set (Set W)) (V : ℕ → Set W) (w : W) :
    evalMinterm (v := v) d N (fun k ↦ (σ.toSubst k).smTruthSet N V) w =
      (evalMinterm (v := v) d N V w).preimageSubst σ := by
  induction d generalizing w with
  | zero =>
    refine DCFMinterm.ext_zero fun i ↦ ?_
    rw [DCFMinterm.preimageSubst_zero, LevelZeroSubst.vars_toEnd, Bool.eq_iff_iff,
      vars_evalMinterm_eq_true_iff, decide_eq_true_iff, ← ModalFormula.smSatisfies_iff,
      σ.toSubst_fin i, ModalContextE.rep_def, smSatisfies_dcfMinmatrixFormula]
  | succ d ih =>
    have heval0 : DCFMinterm.ofZero (evalMinterm (v := v) (d + 1) N V w).vars =
        evalMinterm (v := v) 0 N V w := DCFMinterm.ext_zero fun i ↦ by
      rw [DCFMinterm.vars_ofZero, Bool.eq_iff_iff, vars_evalMinterm_eq_true_iff,
        vars_evalMinterm_eq_true_iff]
    refine DCFMinterm.ext_succ (funext fun i ↦ ?_) (funext fun Φ ↦ ?_)
    · rw [DCFMinterm.vars_preimageSubst, heval0, LevelZeroSubst.vars_toEnd, Bool.eq_iff_iff,
        vars_evalMinterm_eq_true_iff, decide_eq_true_iff, ← ModalFormula.smSatisfies_iff,
        σ.toSubst_fin i, ModalContextE.rep_def, smSatisfies_dcfMinmatrixFormula]
    · rw [DCFMinterm.modals_preimageSubst, Bool.eq_iff_iff, modals_evalMinterm_eq_true_iff,
        modals_evalMinterm_eq_true_iff]
      have hset : {u : W | evalMinterm (v := v) d N (fun k ↦ (σ.toSubst k).smTruthSet N V) u ∈ Φ} =
          {u : W | evalMinterm (v := v) d N V u ∈
            Finset.univ.filter fun τ : DCFMinterm v d ↦ τ.preimageSubst σ ∈ Φ} := by
        ext u; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ih u, Finset.mem_filter]
        exact (and_iff_right (Finset.mem_univ _)).symm
      rw [hset]

namespace ModalContextE

/-- Right action $x \circ \sigma$ of `σ : LevelZeroSubst v` on $x \in \mathbf{E}[v, d]$. -/
noncomputable def applySubst {v d : ℕ} (x : ModalContextE v d) (σ : LevelZeroSubst v) :
    ModalContextE v d := ofFormula (x.rep.bindVar σ.toSubst) (x.rep_inContext.bindVar_toSubst σ)
lemma applySubst_def {v d : ℕ} (x : ModalContextE v d) (σ : LevelZeroSubst v) :
    x.applySubst σ = ofFormula (x.rep.bindVar σ.toSubst) (x.rep_inContext.bindVar_toSubst σ) := by
  rfl
/-- Applying `σ` to `ofFormula φ hφ` yields the class of `φ.bindVar σ.toSubst`. -/
@[simp, grind =] theorem ofFormula_applySubst {v d : ℕ} (φ : ModalFormula ℕ)
    (hφ : InContext v d φ) (σ : LevelZeroSubst v) :
    (ofFormula φ hφ).applySubst σ = ofFormula (φ.bindVar σ.toSubst) (hφ.bindVar_toSubst σ) :=
  ofFormula_eq_iff.mpr (equiv_bot_bindVar_of_equiv_bot (equiv_rep hφ).symm σ.toSubst)

/-- Minterm membership in `(x.applySubst σ).toFinset` is governed by `DCFMinterm.preimageSubst σ`.
-/
@[simp, grind =] theorem mem_toFinset_applySubst {v d : ℕ} {x : ModalContextE v d}
    {σ : LevelZeroSubst v} {ν : DCFMinterm v d} :
    ν ∈ (x.applySubst σ).toFinset ↔ ν.preimageSubst σ ∈ x.toFinset := by
  let w : GradedWorld v d := ⟨⟨d, Nat.lt_succ_self d⟩, ν⟩
  have hw : evalMinterm d (gradedNbhd v d) (gradedVal v d) w = ν :=
    (evalMinterm_graded_eq le_rfl w).trans (gradedEvalAt_self (Nat.lt_succ_self d) ν)
  rw [applySubst_def, toFinset_ofFormula, ← hw,
    mem_dcfOf_evalMinterm (x.rep_inContext.bindVar_toSubst σ), ModalFormula.smSatisfies_bindVar,
    ← evalMinterm_toSubst σ (gradedNbhd v d) (gradedVal v d) w, ← dcfOf_rep x,
    mem_dcfOf_evalMinterm x.rep_inContext]

/-- Explicit `Finset.filter` formula for `(x.applySubst σ).toFinset`. -/
theorem toFinset_applySubst {v d : ℕ} (x : ModalContextE v d) (σ : LevelZeroSubst v) :
    (x.applySubst σ).toFinset = Finset.univ.filter fun ν ↦ ν.preimageSubst σ ∈ x.toFinset := by
  ext ν; simp
/-- Action of `σ : LevelZeroSubst v` on `ModalContextE.ofFinset Φ`. -/
theorem ofFinset_applySubst {v d : ℕ} (Φ : Finset (DCFMinterm v d)) (σ : LevelZeroSubst v) :
    (ofFinset Φ).applySubst σ = ofFinset (Finset.univ.filter fun ν ↦ ν.preimageSubst σ ∈ Φ) := by
  ext ν; simp
@[simp, grind =] theorem top_applySubst {v d : ℕ} (σ : LevelZeroSubst v) :
    (⊤ : ModalContextE v d).applySubst σ = ⊤ := by ext; simp
@[simp, grind =] theorem bot_applySubst {v d : ℕ} (σ : LevelZeroSubst v) :
    (⊥ : ModalContextE v d).applySubst σ = ⊥ := by ext; simp
@[simp, grind =] theorem sup_applySubst {v d : ℕ} (x y : ModalContextE v d)
    (σ : LevelZeroSubst v) : (x ⊔ y).applySubst σ = x.applySubst σ ⊔ y.applySubst σ := by ext; simp
@[simp, grind =] theorem inf_applySubst {v d : ℕ} (x y : ModalContextE v d)
    (σ : LevelZeroSubst v) : (x ⊓ y).applySubst σ = x.applySubst σ ⊓ y.applySubst σ := by ext; simp
@[simp, grind =] theorem compl_applySubst {v d : ℕ} (x : ModalContextE v d)
    (σ : LevelZeroSubst v) : xᶜ.applySubst σ = (x.applySubst σ)ᶜ := by ext; simp
/-- Monotonicity of `ModalContextE.applySubst` in the context element. -/
theorem applySubst_mono {v d : ℕ} (σ : LevelZeroSubst v) :
    Monotone (fun x : ModalContextE v d ↦ x.applySubst σ) := by
  intro x y hxy ν hν; rw [mem_toFinset_applySubst] at hν ⊢; exact hxy hν

/-- Right-unit law for `ModalContextE.applySubst`: `x.applySubst 1 = x`. -/
@[simp, grind =] theorem applySubst_one {v d : ℕ} (x : ModalContextE v d) :
    x.applySubst 1 = x := by
  induction x using ModalContextE.ind with
  | h φ hφ =>
    rw [ofFormula_applySubst, ofFormula_eq_iff]
    have heq := ClassicalModalLogic.Equiv.bindVar_of_mem_varList (L := ⊥) (θ := φ)
      (σ₁ := (1 : LevelZeroSubst v).toSubst) (σ₂ := ModalFormula.var) fun k hk ↦ by
        have hkv : k < v := (inContext_iff.mp hφ).1 k hk
        rw [(1 : LevelZeroSubst v).toSubst_of_lt hkv, LevelZeroSubst.coord_one]
        exact (equiv_rep (InContext.var 0 hkv)).symm
    simpa only [ModalFormula.bindVar_var_left] using heq

end ModalContextE

namespace LevelZeroSubst

/-- Composition $\sigma \cdot \sigma'$ of level-$0$ uniform substitutions in $\mathcal{S}(v, 0)$. -/
noncomputable instance instMul (v : ℕ) : Mul (LevelZeroSubst v) :=
  ⟨fun σ σ' ↦ ⟨fun i ↦ (σ.coord i).applySubst σ'⟩⟩
lemma mul_def {v : ℕ} (σ σ' : LevelZeroSubst v) :
    σ * σ' = ⟨fun i ↦ (σ.coord i).applySubst σ'⟩ := by rfl
@[simp, grind =] theorem coord_mul {v : ℕ} (σ σ' : LevelZeroSubst v) (i : Fin v) :
    (σ * σ').coord i = (σ.coord i).applySubst σ' := by rfl

end LevelZeroSubst

/-- Right-action associativity: `(x.applySubst σ).applySubst σ' = x.applySubst (σ * σ')`. -/
@[simp, grind =] theorem ModalContextE.applySubst_mul {v d : ℕ} (x : ModalContextE v d)
    (σ σ' : LevelZeroSubst v) : (x.applySubst σ).applySubst σ' = x.applySubst (σ * σ') := by
  induction x using ModalContextE.ind with
  | h φ hφ =>
    rw [ofFormula_applySubst, ofFormula_applySubst, ofFormula_applySubst, ofFormula_eq_iff,
      ModalFormula.bindVar_comp]
    refine ClassicalModalLogic.Equiv.bindVar_of_mem_varList fun k hk ↦ ?_
    let i : Fin v := ⟨k, (inContext_iff.mp hφ).1 k hk⟩
    change (⊥ : ClassicalModalLogic ℕ).Equiv (((σ.toSubst i.val).bindVar σ'.toSubst))
      ((σ * σ').toSubst i.val)
    rw [σ.toSubst_fin i, (σ * σ').toSubst_fin i, LevelZeroSubst.coord_mul, applySubst_def]
    exact equiv_rep ((σ.coord i).rep_inContext.bindVar_toSubst σ')

namespace LevelZeroSubst

/-- Monoid structure on `LevelZeroSubst v` ($\mathcal{S}(v, 0)$). -/
noncomputable instance instMonoid (v : ℕ) : Monoid (LevelZeroSubst v) where
  one_mul σ := LevelZeroSubst.ext (funext fun i ↦ by
    rw [coord_mul, coord_one, ModalContextE.ofFormula_applySubst]; simp)
  mul_one σ := LevelZeroSubst.ext (funext fun i ↦ ModalContextE.applySubst_one (σ.coord i))
  mul_assoc σ₁ σ₂ σ₃ := LevelZeroSubst.ext (funext fun i ↦
    ModalContextE.applySubst_mul (σ₁.coord i) σ₂ σ₃)

@[simp, grind =] theorem toEnd_one (v : ℕ) : (1 : LevelZeroSubst v).toEnd = id := by
  funext ε; refine DCFMinterm.ext_zero fun i ↦ ?_
  rw [vars_toEnd, id_eq, Bool.eq_iff_iff, decide_eq_true_iff, coord_one,
    ModalContextE.toFinset_ofFormula, dcfOf_var_of_lt i.isLt, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ ε)

@[simp, grind =] theorem toEnd_mul {v : ℕ} (σ σ' : LevelZeroSubst v) :
    (σ * σ').toEnd = σ.toEnd ∘ σ'.toEnd := by
  funext ε; refine DCFMinterm.ext_zero fun i ↦ ?_
  rw [vars_toEnd, Function.comp_apply, vars_toEnd, Bool.eq_iff_iff, decide_eq_true_iff,
    decide_eq_true_iff, coord_mul, ModalContextE.mem_toFinset_applySubst,
    DCFMinterm.preimageSubst_zero]

/-- Monoid isomorphism $\mathcal{S}(v, 0) \simeq^* \mathrm{End}(\mathrm{DCFMinterm}(v, 0))$. -/
noncomputable def toEndMulEquiv (v : ℕ) : LevelZeroSubst v ≃* Function.End (DCFMinterm v 0) where
  toFun := toEnd
  invFun f := ⟨fun i ↦ ModalContextE.ofFinset
    (Finset.univ.filter fun ε : DCFMinterm v 0 ↦ (f ε).vars i = true)⟩
  left_inv σ := by
    ext i ε; rw [ModalContextE.toFinset_ofFinset, Finset.mem_filter, vars_toEnd, decide_eq_true_iff]
    exact and_iff_right (Finset.mem_univ ε)
  right_inv f := by
    funext ε; refine DCFMinterm.ext_zero fun i ↦ ?_
    rw [vars_toEnd, Bool.eq_iff_iff, decide_eq_true_iff, ModalContextE.toFinset_ofFinset,
      Finset.mem_filter]; exact and_iff_right (Finset.mem_univ ε)
  map_mul' := toEnd_mul

@[simp, grind =] theorem toEndMulEquiv_apply {v : ℕ} (σ : LevelZeroSubst v)
    (ε : DCFMinterm v 0) : toEndMulEquiv v σ ε = σ.toEnd ε := by rfl
@[simp, grind =] theorem coord_toEndMulEquiv_symm {v : ℕ} (f : Function.End (DCFMinterm v 0))
    (i : Fin v) : ((toEndMulEquiv v).symm f).coord i =
      ModalContextE.ofFinset (Finset.univ.filter fun ε : DCFMinterm v 0 ↦ (f ε).vars i = true) :=
  by rfl

end LevelZeroSubst

/-- There are $2^{v \cdot 2^v}$ level-$0$ uniform substitutions in `LevelZeroSubst v`. -/
theorem card_levelZeroSubst (v : ℕ) : Fintype.card (LevelZeroSubst v) = 2 ^ (v * 2 ^ v) := by
  let e : LevelZeroSubst v ≃ (DCFMinterm v 0 → DCFMinterm v 0) :=
    (LevelZeroSubst.toEndMulEquiv v).toEquiv
  rw [Fintype.card_congr e, Fintype.card_fun, card_dcfMinterm_zero, ← pow_mul]

namespace DCFMinterm

@[simp, grind =] theorem preimageSubst_one {v d : ℕ} (ν : DCFMinterm v d) :
    ν.preimageSubst 1 = ν := by
  have h : ν ∈ ((ModalContextE.ofMinterm ν).applySubst 1).toFinset := by
    rw [ModalContextE.applySubst_one, ModalContextE.toFinset_ofMinterm]
    exact Finset.mem_singleton_self ν
  rwa [ModalContextE.mem_toFinset_applySubst, ModalContextE.toFinset_ofMinterm,
    Finset.mem_singleton] at h

@[simp, grind =] theorem preimageSubst_mul {v d : ℕ} (σ₁ σ₂ : LevelZeroSubst v)
    (ν : DCFMinterm v d) : ν.preimageSubst (σ₁ * σ₂) = (ν.preimageSubst σ₂).preimageSubst σ₁ := by
  let μ := (ν.preimageSubst σ₂).preimageSubst σ₁
  have h : ν ∈ ((ModalContextE.ofMinterm μ).applySubst (σ₁ * σ₂)).toFinset := by
    rw [← ModalContextE.applySubst_mul, ModalContextE.mem_toFinset_applySubst,
      ModalContextE.mem_toFinset_applySubst, ModalContextE.toFinset_ofMinterm]
    exact Finset.mem_singleton_self μ
  rwa [ModalContextE.mem_toFinset_applySubst, ModalContextE.toFinset_ofMinterm,
    Finset.mem_singleton] at h

end DCFMinterm

namespace ModalContextE

/-- Disjointness of substituted DCF minterms: under any `σ : LevelZeroSubst v`, distinct DCF
minterms map to disjoint elements of `ModalContextE v d`. -/
theorem inf_ofMinterm_applySubst_eq_bot_of_ne {v d : ℕ} {μ₁ μ₂ : DCFMinterm v d}
    (hne : μ₁ ≠ μ₂) (σ : LevelZeroSubst v) :
    (ofMinterm μ₁).applySubst σ ⊓ (ofMinterm μ₂).applySubst σ = ⊥ := by
  ext ν; simp only [toFinset_inf, Finset.mem_inter, mem_toFinset_applySubst, toFinset_ofMinterm,
    Finset.mem_singleton, toFinset_bot, Finset.notMem_empty, iff_false, not_and]
  rintro rfl; exact hne

/-- Partition of `⊤` by substituted DCF minterms under any `σ : LevelZeroSubst v`. -/
theorem sup_univ_ofMinterm_applySubst {v d : ℕ} (σ : LevelZeroSubst v) :
    Finset.univ.sup (fun μ : DCFMinterm v d ↦ (ofMinterm μ).applySubst σ) = ⊤ :=
  top_unique fun ν _ ↦ (Finset.le_sup
    (f := fun μ : DCFMinterm v d ↦ (ofMinterm μ).applySubst σ)
    (Finset.mem_univ (ν.preimageSubst σ))) (by simp)

end ModalContextE
end UniformSubstitutions

end Papers.arxiv_2103_12709

end
